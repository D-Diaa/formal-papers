module

public import PaperLib.Probability.Martingale.Exponential.Defs

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Probability.Process.StochasticInterval

/-!
# Liptser–Shiryaev Jump-Measure Compensator Finiteness Equivalence

This module proves Liptser and Shiryaev's Theorem 2.6.1 on the almost-sure equivalence of
pathwise jump-integral finiteness (`jumpIntegralENN (jumpMeasure M) T B f < ⊤`) and
compensator finiteness (`jumpIntegralENN ν T B f < ⊤`) directly from the dual predictable
projection property `PaperLib.ProbabilityTheory.IsJumpCompensator`, under standard Lean axioms:

1. **Compensator finiteness implies pathwise finiteness**
   (`PaperLib.ProbabilityTheory.ae_jumpIntegralENN_jumpMeasure_lt_top_of_compensator`):
   holds unconditionally for every Borel set `B`, Borel measurable `f : ℝ → ℝ≥0∞`, and arbitrary
   stopping time `T : Ω → WithTop ℝ≥0` (including `T = ⊤`), via the predictable test function
   `1_{0 < s} 1_{Ã_s ≤ N} 1_{s ≤ T} 1_B(x) f(x)`.
2. **Pathwise finiteness implies compensator finiteness**
   (`PaperLib.ProbabilityTheory.ae_jumpIntegralENN_compensator_lt_top_of_jumpMeasure`):
   under right-continuity of `ℱ`, holds whenever `f(ΔM_σ) 1_{0 < σ < ⊤, ΔM_σ ∈ B \ {0}}` has
   finite `P`-integral for every stopping time `σ ≤ T`, proved via the predictable test function
   `1_{0 < s} 1_{A_{s-} ≤ N} 1_{s ≤ T} 1_B(x) f(x)` and the stopping time
   `σ_N = min (inf {u : A_u > N}) T`.
3. **Specialization corollaries** for bounded `f`, a.s.-finite `T` with `σ < ⊤` a.s.
   integrability, and arbitrary `T` with extended stopping-time integrability.

## Main results

* `PaperLib.ProbabilityTheory.ae_jumpIntegralENN_jumpMeasure_lt_top_of_compensator`:
  `{jumpIntegralENN ν T B f < ⊤} ⊆ {jumpIntegralENN (jumpMeasure M) T B f < ⊤}` a.s.
* `PaperLib.ProbabilityTheory.ae_jumpIntegralENN_compensator_lt_top_of_jumpMeasure`:
  `{jumpIntegralENN (jumpMeasure M) T B f < ⊤} ⊆ {jumpIntegralENN ν T B f < ⊤}` a.s.
* `PaperLib.ProbabilityTheory.ae_jumpIntegralENN_iff_of_bdd`,
  `PaperLib.ProbabilityTheory.ae_jumpIntegralENN_iff_of_ae_lt_top`,
  `PaperLib.ProbabilityTheory.ae_jumpIntegralENN_iff`: `P`-a.s. finiteness equivalences.

## References

* R. Sh. Liptser and A. N. Shiryayev, *Theory of Martingales*, Kluwer Academic Publishers (1989),
  doi:10.1007/978-94-009-2438-3.
* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, 2nd ed., Grundlehren
  Math. Wiss. 288, Springer (2003), doi:10.1007/978-3-662-05265-5.
* C. Doléans-Dade, *Quelques applications de la formule de changement de variables pour les
  semimartingales*, Z. Wahrsch. Verw. Gebiete 16 (1970), 181–194, doi:10.1007/bf00534595.
* A. Sokol and N. R. Hansen, *Exponential martingales and changes of measure for counting
  processes*, Stoch. Anal. Appl. 33 (2015), 823–843, doi:10.1080/07362994.2015.1040890.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

section LiptserShiryaev

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}

private lemma measurableSet_predictable_pos_time :
    MeasurableSet[ℱ.predictable] {p : ℝ≥0 × Ω | (0 : ℝ≥0) < p.1} :=
  measurableSet_lt measurable_const ℱ.measurable_fst_predictable

private lemma lintegral_compensator_cutoff_le
    {ν : Ω → Measure (ℝ≥0 × ℝ)}
    (T : Ω → WithTop ℝ≥0) {B : Set ℝ} (hB : MeasurableSet B) (f : ℝ → ℝ≥0∞)
    (N : ℕ) (ω : Ω) :
    (∫⁻ q, ({q : ℝ≥0 × ℝ | 0 < q.1 ∧
        jumpIntegralENN ν (fun _ ↦ (q.1 : WithTop ℝ≥0)) B f ω ≤ N ∧
        (q.1 : WithTop ℝ≥0) ≤ T ω ∧ q.2 ∈ B}.indicator (fun q ↦ f q.2) q) ∂(ν ω)) ≤ N := by
  classical
  let Atilde : ℝ≥0 → ℝ≥0∞ := fun t ↦ jumpIntegralENN ν (fun _ ↦ (t : WithTop ℝ≥0)) B f ω
  let U : Set ℝ≥0 := {s : ℝ≥0 | 0 < s ∧ (s : WithTop ℝ≥0) ≤ T ω ∧ Atilde s ≤ N}
  by_cases hU_ne : U.Nonempty
  · by_cases hmax : ∃ s_max ∈ U, ∀ u ∈ U, u ≤ s_max
    · obtain ⟨s_max, hs_max, hle⟩ := hmax
      have hSmax : MeasurableSet
          {q : ℝ≥0 × ℝ | 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) ≤ (s_max : WithTop ℝ≥0) ∧ q.2 ∈ B} := by
        have hs : {q : ℝ≥0 × ℝ | 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) ≤ (s_max : WithTop ℝ≥0) ∧
            q.2 ∈ B} = Set.Ioc 0 s_max ×ˢ B := by
          ext q; simp only [mem_ofPred_eq, mem_prod, mem_Ioc, WithTop.coe_le_coe]; tauto
        rw [hs]; exact measurableSet_Ioc.prod hB
      calc (∫⁻ q, ({q : ℝ≥0 × ℝ | 0 < q.1 ∧ Atilde q.1 ≤ N ∧
              (q.1 : WithTop ℝ≥0) ≤ T ω ∧ q.2 ∈ B}.indicator (fun q ↦ f q.2) q) ∂(ν ω))
          ≤ ∫⁻ q, {q : ℝ≥0 × ℝ | 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) ≤ (s_max : WithTop ℝ≥0) ∧
              q.2 ∈ B}.indicator (fun p ↦ f p.2) q ∂(ν ω) := by
            refine lintegral_mono fun q ↦ ?_
            by_cases hq : 0 < q.1 ∧ Atilde q.1 ≤ N ∧ (q.1 : WithTop ℝ≥0) ≤ T ω ∧ q.2 ∈ B
            · have hqU : q.1 ∈ U := ⟨hq.1, hq.2.2.1, hq.2.1⟩
              have hqs : (q.1 : WithTop ℝ≥0) ≤ (s_max : WithTop ℝ≥0) :=
                WithTop.coe_le_coe.mpr (hle q.1 hqU)
              rw [Set.indicator_of_mem hq, Set.indicator_of_mem
                (show q ∈ {q : ℝ≥0 × ℝ | 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) ≤ (s_max : WithTop ℝ≥0) ∧
                  q.2 ∈ B} from ⟨hq.1, hqs, hq.2.2.2⟩)]
            · rw [Set.indicator_of_notMem hq]
              exact bot_le
        _ = Atilde s_max := by rw [lintegral_indicator hSmax]; rfl
        _ ≤ N := hs_max.2.2
    · have hex_gt : ∀ u ∈ U, ∃ v ∈ U, u < v := by
        intro u hu
        by_contra! hnot
        exact hmax ⟨u, hu, hnot⟩
      have hex_seq : ∃ r : ℕ → ℝ≥0, Monotone r ∧ (∀ n, r n ∈ U) ∧
          ∀ u ∈ U, ∃ n, u ≤ r n := by
        by_cases hbdd : BddAbove U
        · let s₀ : ℝ≥0 := sSup U
          have hex_n (n : ℕ) : ∃ s ∈ U, (s₀ : ℝ) - 1 / (n + 1 : ℝ) < s := by
            have hlt : (s₀ : ℝ) - 1 / (n + 1 : ℝ) < (s₀ : ℝ) := by
              linarith [Nat.one_div_pos_of_nat (n := n) (α := ℝ)]
            by_cases hpos : 0 ≤ (s₀ : ℝ) - 1 / (n + 1 : ℝ)
            · let a : ℝ≥0 := ⟨(s₀ : ℝ) - 1 / (n + 1 : ℝ), hpos⟩
              have ha_lt : a < s₀ := NNReal.coe_lt_coe.mp hlt
              obtain ⟨s, hsU, has⟩ := (lt_csSup_iff hbdd hU_ne).mp ha_lt
              exact ⟨s, hsU, NNReal.coe_lt_coe.mpr has⟩
            · obtain ⟨s, hsU⟩ := hU_ne
              exact ⟨s, hsU, lt_of_lt_of_le (not_le.mp hpos) (NNReal.coe_nonneg s)⟩
          choose q hqU hq_gt using hex_n
          let r : ℕ → ℝ≥0 := Nat.rec (q 0) fun n prev ↦
            if prev ≤ q (n + 1) then q (n + 1) else prev
          have hr_mem (n : ℕ) : r n ∈ U := by
            induction n with
            | zero => exact hqU 0
            | succ n ih => dsimp only [r]; split_ifs <;> [exact hqU (n + 1); exact ih]
          have hr_mono : Monotone r := monotone_nat_of_le_succ fun n ↦ by
            dsimp only [r]; split_ifs with h <;> [exact h; exact le_rfl]
          have hr_ge (n : ℕ) : q n ≤ r n := by
            cases n with
            | zero => exact le_rfl
            | succ n => dsimp only [r]; split_ifs with h <;> [exact le_rfl; exact le_of_not_ge h]
          refine ⟨r, hr_mono, hr_mem, fun u hu ↦ ?_⟩
          obtain ⟨v, hvU, huv⟩ := hex_gt u hu
          have hv_le : v ≤ s₀ := le_csSup hbdd hvU
          have hdiff : 0 < (s₀ : ℝ) - (u : ℝ) :=
            sub_pos.mpr (by exact_mod_cast huv.trans_le hv_le)
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hdiff
          refine ⟨n, ?_⟩
          have hqu : (u : ℝ) < (q n : ℝ) := lt_trans (by linarith) (hq_gt n)
          exact (by exact_mod_cast hqu.le : u ≤ q n).trans (hr_ge n)
        · have hex_n (n : ℕ) : ∃ s ∈ U, (n : ℝ≥0) < s := by
            by_contra! hnot
            exact hbdd ⟨n, hnot⟩
          choose q hqU hq_gt using hex_n
          let r : ℕ → ℝ≥0 := Nat.rec (q 0) fun n prev ↦
            if prev ≤ q (n + 1) then q (n + 1) else prev
          have hr_mem (n : ℕ) : r n ∈ U := by
            induction n with
            | zero => exact hqU 0
            | succ n ih => dsimp only [r]; split_ifs <;> [exact hqU (n + 1); exact ih]
          have hr_mono : Monotone r := monotone_nat_of_le_succ fun n ↦ by
            dsimp only [r]; split_ifs with h <;> [exact h; exact le_rfl]
          have hr_ge (n : ℕ) : q n ≤ r n := by
            cases n with
            | zero => exact le_rfl
            | succ n => dsimp only [r]; split_ifs with h <;> [exact le_rfl; exact le_of_not_ge h]
          refine ⟨r, hr_mono, hr_mem, fun u _ ↦ ?_⟩
          obtain ⟨n, hn⟩ := exists_nat_gt u
          exact ⟨n, (hn.trans (hq_gt n)).le.trans (hr_ge n)⟩
      obtain ⟨r, hr_mono, hr_mem, hr_cov⟩ := hex_seq
      let S_n : ℕ → Set (ℝ≥0 × ℝ) := fun n ↦ Set.Ioc 0 (r n) ×ˢ B
      have hdir : Directed (· ⊆ ·) S_n := fun m n ↦
        ⟨max m n,
          Set.prod_mono (Set.Ioc_subset_Ioc_right (hr_mono (le_max_left _ _))) le_rfl,
          Set.prod_mono (Set.Ioc_subset_Ioc_right (hr_mono (le_max_right _ _))) le_rfl⟩
      have hS_meas (n : ℕ) : MeasurableSet (S_n n) := measurableSet_Ioc.prod hB
      have hU_meas : MeasurableSet (⋃ n, S_n n) := MeasurableSet.iUnion hS_meas
      calc (∫⁻ q, ({q : ℝ≥0 × ℝ | 0 < q.1 ∧ Atilde q.1 ≤ N ∧
              (q.1 : WithTop ℝ≥0) ≤ T ω ∧ q.2 ∈ B}.indicator (fun q ↦ f q.2) q) ∂(ν ω))
          ≤ ∫⁻ q, (⋃ n, S_n n).indicator (fun p ↦ f p.2) q ∂(ν ω) := by
            refine lintegral_mono fun q ↦ ?_
            by_cases hq : 0 < q.1 ∧ Atilde q.1 ≤ N ∧ (q.1 : WithTop ℝ≥0) ≤ T ω ∧ q.2 ∈ B
            · obtain ⟨n, hn⟩ := hr_cov q.1 ⟨hq.1, hq.2.2.1, hq.2.1⟩
              have hmem : q ∈ ⋃ n, S_n n := mem_iUnion.mpr ⟨n, ⟨hq.1, hn⟩, hq.2.2.2⟩
              rw [Set.indicator_of_mem hq, Set.indicator_of_mem hmem]
            · rw [Set.indicator_of_notMem hq]
              exact bot_le
        _ = ∫⁻ q in ⋃ n, S_n n, f q.2 ∂(ν ω) := lintegral_indicator hU_meas _
        _ = ⨆ n, ∫⁻ q in S_n n, f q.2 ∂(ν ω) := setLIntegral_iUnion_of_directed _ hdir
        _ = ⨆ n, Atilde (r n) := by
            refine iSup_congr fun n ↦ ?_
            dsimp only [Atilde]
            rw [jumpIntegralENN_def]
            have hset_eq : {p : ℝ≥0 × ℝ | 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ (r n : WithTop ℝ≥0) ∧
                p.2 ∈ B} = S_n n := by
              ext p; simp only [S_n, mem_ofPred_eq, mem_prod, mem_Ioc, WithTop.coe_le_coe]; tauto
            rw [hset_eq]
        _ ≤ N := iSup_le fun n ↦ (hr_mem n).2.2
  · have hzero : ({q : ℝ≥0 × ℝ | 0 < q.1 ∧ Atilde q.1 ≤ N ∧
        (q.1 : WithTop ℝ≥0) ≤ T ω ∧ q.2 ∈ B}.indicator
        (fun q : ℝ≥0 × ℝ ↦ f q.2)) = fun _ ↦ 0 := by
      ext q
      have hnmem : q ∉ {q : ℝ≥0 × ℝ | 0 < q.1 ∧ Atilde q.1 ≤ N ∧
          (q.1 : WithTop ℝ≥0) ≤ T ω ∧ q.2 ∈ B} :=
        fun hq ↦ hU_ne ⟨q.1, hq.1, hq.2.2.1, hq.2.1⟩
      rw [Set.indicator_of_notMem hnmem]
    rw [hzero, lintegral_zero]
    exact bot_le

private lemma measurable_jumpMeasure_predictable_slice
    {M : ℝ≥0 → Ω → ℝ} (hM_adp : StronglyAdapted ℱ M)
    (hM_cad : ∀ ω, IsCadlag (fun s ↦ M s ω)) (K : ℕ) {S : Set ℝ}
    (hS : MeasurableSet S) {ε : ℝ} (hε : 0 < ε)
    {E : Set (ℝ≥0 × Ω)} (hE : MeasurableSet[ℱ.predictable] E) :
    Measurable (fun ω ↦
      jumpMeasure M ω {q : ℝ≥0 × ℝ | 0 < q.1 ∧ q.1 ≤ (K : ℝ≥0) ∧
        (q.1, ω) ∈ E ∧ q.2 ∈ S ∩ {x : ℝ | ε ≤ |x|}}) := by
  let Sε : Set ℝ := S ∩ {x : ℝ | ε ≤ |x|}
  have hSε : MeasurableSet Sε :=
    hS.inter (measurableSet_le measurable_const continuous_abs.measurable)
  let μ_K : Ω → Measure (ℝ≥0 × ℝ) := fun ω ↦
    (jumpMeasure M ω).restrict (Set.Ioc 0 (K : ℝ≥0) ×ˢ Sε)
  have hμ_K_fin (ω : Ω) : μ_K ω Set.univ < ⊤ := by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact lt_of_le_of_lt
      (measure_mono (Set.prod_mono Set.Ioc_subset_Icc_self Set.inter_subset_right))
      (jumpMeasure_Icc_abs_ge_lt_top (hM_cad ω) (K : ℝ≥0) hε)
  have h_elem : ∀ U ∈ ℱ.elementarySets,
      Measurable (fun ω ↦ μ_K ω {q : ℝ≥0 × ℝ | (q.1, ω) ∈ U}) := by
    intro U hU
    rw [Filtration.mem_elementarySets_iff] at hU
    rcases hU with ⟨A, _hA, rfl⟩ | ⟨s, t, A, hA, rfl⟩
    · have hzero : ∀ ω, μ_K ω {q : ℝ≥0 × ℝ | (q.1, ω) ∈ ({(⊥ : ℝ≥0)} ×ˢ A)} = 0 := by
        intro ω
        rw [Measure.restrict_apply' (measurableSet_Ioc.prod hSε)]
        have hsub : {q : ℝ≥0 × ℝ | (q.1, ω) ∈ ({(⊥ : ℝ≥0)} ×ˢ A)} ∩
            (Set.Ioc 0 (K : ℝ≥0) ×ˢ Sε) ⊆ {(0 : ℝ≥0)} ×ˢ Set.univ := by
          intro q hq; exact ⟨hq.1.1, trivial⟩
        exact measure_mono_null hsub (jumpMeasure_apply_singleton_zero_prod M ω)
      have hfn : (fun ω ↦ μ_K ω {q : ℝ≥0 × ℝ | (q.1, ω) ∈ ({(⊥ : ℝ≥0)} ×ˢ A)}) = fun _ ↦ 0 :=
        funext hzero
      rw [hfn]
      exact measurable_const
    · have hA_meas : MeasurableSet A := ℱ.le s _ hA
      have h_bound (u : ℝ≥0) :
          Measurable (fun ω ↦ jumpMeasure M ω (Set.Ioc 0 (min u (K : ℝ≥0)) ×ˢ Sε)) := by
        have heq : (fun ω ↦ jumpMeasure M ω (Set.Ioc 0 (min u (K : ℝ≥0)) ×ˢ Sε)) =
            fun ω ↦ jumpIntegralENN (jumpMeasure M)
              (fun _ ↦ ((min u (K : ℝ≥0) : ℝ≥0) : WithTop ℝ≥0)) Sε 1 ω := by
          ext ω
          have hsl : {q : ℝ≥0 × ℝ | 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) ≤ ↑(min u (K : ℝ≥0)) ∧
              q.2 ∈ Sε} = Set.Ioc 0 (min u (K : ℝ≥0)) ×ˢ Sε := by
            ext q; simp only [mem_ofPred_eq, mem_prod, mem_Ioc, WithTop.coe_le_coe]; tauto
          rw [jumpIntegralENN_def, hsl]
          exact (setLIntegral_one _).symm
        rw [heq]
        exact (jumpIntegralENN_jumpMeasure_measurable hM_adp hM_cad
          (min u (K : ℝ≥0)) hSε measurable_const).mono (ℱ.le _) le_rfl
      have heval : (fun ω ↦ μ_K ω {q : ℝ≥0 × ℝ | (q.1, ω) ∈ Set.Ioc s t ×ˢ A}) =
          A.indicator fun ω ↦
            jumpMeasure M ω (Set.Ioc 0 (min t (K : ℝ≥0)) ×ˢ Sε) -
              jumpMeasure M ω (Set.Ioc 0 (min s (K : ℝ≥0)) ×ˢ Sε) := by
        ext ω
        by_cases hω : ω ∈ A
        · rw [Set.indicator_of_mem hω]
          have hm1 : MeasurableSet {q : ℝ≥0 × ℝ | (q.1, ω) ∈ Set.Ioc s t ×ˢ A} := by
            have hs : {q : ℝ≥0 × ℝ | (q.1, ω) ∈ Set.Ioc s t ×ˢ A} = Set.Ioc s t ×ˢ Set.univ := by
              ext q; simp [hω]
            rw [hs]; exact measurableSet_Ioc.prod MeasurableSet.univ
          rw [Measure.restrict_apply hm1]
          rcases le_total s t with hst | hts
          · have hset_eq : {q : ℝ≥0 × ℝ | (q.1, ω) ∈ Set.Ioc s t ×ˢ A} ∩
                (Set.Ioc 0 (K : ℝ≥0) ×ˢ Sε) =
                (Set.Ioc 0 (min t (K : ℝ≥0)) ×ˢ Sε) \ (Set.Ioc 0 (min s (K : ℝ≥0)) ×ˢ Sε) := by
              ext q
              simp only [mem_inter_iff, mem_prod, mem_Ioc, mem_ofPred_eq, hω, and_true,
                Set.mem_sdiff]
              constructor
              · rintro ⟨⟨hqs, hqt⟩, ⟨hq0, hqK⟩, hqS⟩
                exact ⟨⟨⟨hq0, le_min hqt hqK⟩, hqS⟩,
                  fun h ↦ hqs.not_ge (h.1.2.trans (min_le_left _ _))⟩
              · rintro ⟨⟨⟨hq0, hqtK⟩, hqS⟩, hnot⟩
                refine ⟨⟨?_, hqtK.trans (min_le_left _ _)⟩,
                  ⟨hq0, hqtK.trans (min_le_right _ _)⟩, hqS⟩
                by_contra! hle
                exact hnot ⟨⟨hq0, le_min hle (hqtK.trans (min_le_right _ _))⟩, hqS⟩
            have hsub : Set.Ioc 0 (min s (K : ℝ≥0)) ×ˢ Sε ⊆
                Set.Ioc 0 (min t (K : ℝ≥0)) ×ˢ Sε :=
              Set.prod_mono (Set.Ioc_subset_Ioc_right (min_le_min_right _ hst)) le_rfl
            have hfin : jumpMeasure M ω (Set.Ioc 0 (min s (K : ℝ≥0)) ×ˢ Sε) ≠ ⊤ :=
              ne_top_of_lt (lt_of_le_of_lt
                (measure_mono (Set.prod_mono
                  (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right (min_le_right _ _)))
                  Set.inter_subset_right))
                (jumpMeasure_Icc_abs_ge_lt_top (hM_cad ω) (K : ℝ≥0) hε))
            rw [hset_eq, measure_sdiff hsub (measurableSet_Ioc.prod hSε).nullMeasurableSet hfin]
          · have hempty : {q : ℝ≥0 × ℝ | (q.1, ω) ∈ Set.Ioc s t ×ˢ A} = ∅ := by
              ext q; simp only [mem_ofPred_eq, mem_prod, mem_Ioc, mem_empty_iff_false, iff_false,
                not_and]; rintro ⟨h1, h2⟩ _; exact (h1.trans_le h2).not_ge hts
            rw [hempty, Set.empty_inter, measure_empty, Eq.comm, tsub_eq_zero_iff_le]
            exact measure_mono (Set.prod_mono
              (Set.Ioc_subset_Ioc_right (min_le_min_right _ hts)) le_rfl)
        · rw [Set.indicator_of_notMem hω]
          have hempty : {q : ℝ≥0 × ℝ | (q.1, ω) ∈ Set.Ioc s t ×ˢ A} = ∅ := by
            ext q; simp [hω]
          rw [hempty, measure_empty]
      rw [heval]
      exact ((h_bound t).sub (h_bound s)).indicator hA_meas
  have hmeas_E : Measurable (fun ω ↦ μ_K ω {q : ℝ≥0 × ℝ | (q.1, ω) ∈ E}) := by
    induction E, hE using MeasurableSpace.induction_on_inter
      ℱ.predictable_eq_generateFrom_elementarySets ℱ.isPiSystem_elementarySets with
    | empty => simp [measurable_const]
    | basic U hU => exact h_elem U hU
    | compl F hF ih =>
      have hsub : (fun ω ↦ μ_K ω {q : ℝ≥0 × ℝ | (q.1, ω) ∈ Fᶜ}) =
          fun ω ↦ μ_K ω Set.univ - μ_K ω {q : ℝ≥0 × ℝ | (q.1, ω) ∈ F} := by
        ext ω
        have hm : MeasurableSet {q : ℝ≥0 × ℝ | (q.1, ω) ∈ F} :=
          (ℱ.predictable_le_prod F hF).preimage (measurable_fst.prodMk measurable_const)
        have hcomp_set : {q : ℝ≥0 × ℝ | (q.1, ω) ∈ Fᶜ} = {q : ℝ≥0 × ℝ | (q.1, ω) ∈ F}ᶜ := rfl
        have hfin_s : μ_K ω {q : ℝ≥0 × ℝ | (q.1, ω) ∈ F} ≠ ⊤ :=
          ne_top_of_le_ne_top (hμ_K_fin ω).ne (measure_mono (Set.subset_univ _))
        rw [hcomp_set, measure_compl hm hfin_s]
      rw [hsub]
      have huniv : Measurable (fun ω ↦ μ_K ω Set.univ) := by
        have heq : (fun ω ↦ μ_K ω Set.univ) =
            fun ω ↦ μ_K ω {q : ℝ≥0 × ℝ | (q.1, ω) ∈ Set.Ioc 0 (K : ℝ≥0) ×ˢ Set.univ} := by
          ext ω
          rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
            Measure.restrict_apply' (measurableSet_Ioc.prod hSε)]
          congr 1
          ext q
          simp only [mem_inter_iff, mem_prod, mem_Ioc, mem_ofPred_eq, mem_univ, and_true]; tauto
        rw [heq]
        exact h_elem _ (ℱ.Ioc_prod_mem_elementarySets 0 (K : ℝ≥0) MeasurableSet.univ)
      exact huniv.sub ih
    | iUnion g hdisj hg ih =>
      have hsum : (fun ω ↦ μ_K ω {q : ℝ≥0 × ℝ | (q.1, ω) ∈ ⋃ n, g n}) =
          fun ω ↦ ∑' n, μ_K ω {q : ℝ≥0 × ℝ | (q.1, ω) ∈ g n} := by
        ext ω
        have heq : {q : ℝ≥0 × ℝ | (q.1, ω) ∈ ⋃ n, g n} =
            ⋃ n, {q : ℝ≥0 × ℝ | (q.1, ω) ∈ g n} := by ext q; simp
        rw [heq]
        refine measure_iUnion (fun i j hij ↦ ?_) fun n ↦
          (ℱ.predictable_le_prod (g n) (hg n)).preimage (measurable_fst.prodMk measurable_const)
        exact Set.disjoint_left.mpr fun q hqi hqj ↦
          Set.disjoint_left.mp (hdisj hij) hqi hqj
      rw [hsum]
      exact Measurable.tsum ih
  have heq_out : (fun ω ↦
      jumpMeasure M ω {q : ℝ≥0 × ℝ | 0 < q.1 ∧ q.1 ≤ (K : ℝ≥0) ∧
        (q.1, ω) ∈ E ∧ q.2 ∈ Sε}) =
      fun ω ↦ μ_K ω {q : ℝ≥0 × ℝ | (q.1, ω) ∈ E} := by
    ext ω
    have hm : MeasurableSet {q : ℝ≥0 × ℝ | (q.1, ω) ∈ E} :=
      (ℱ.predictable_le_prod E hE).preimage (measurable_fst.prodMk measurable_const)
    rw [Measure.restrict_apply hm]
    congr 1
    ext q; simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_Ioc]; tauto
  rw [heq_out]
  exact hmeas_E

private lemma measurable_lintegral_jumpMeasure_predictable_set
    {M : ℝ≥0 → Ω → ℝ} (hM_adp : StronglyAdapted ℱ M)
    (hM_cad : ∀ ω, IsCadlag (fun s ↦ M s ω))
    {E : Set (ℝ≥0 × Ω)} (hE : MeasurableSet[ℱ.predictable] E)
    {B : Set ℝ} (hB : MeasurableSet B) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun ω ↦
      ∫⁻ q in {q : ℝ≥0 × ℝ | (q.1, ω) ∈ E ∧ q.2 ∈ B}, f q.2 ∂(jumpMeasure M ω)) := by
  have hset (S : Set ℝ) (hS : MeasurableSet S) :
      Measurable (fun ω ↦ jumpMeasure M ω {q : ℝ≥0 × ℝ | (q.1, ω) ∈ E ∧ q.2 ∈ S}) := by
    have hsup (ω : Ω) :
        jumpMeasure M ω {q : ℝ≥0 × ℝ | (q.1, ω) ∈ E ∧ q.2 ∈ S} =
          ⨆ K : ℕ, ⨆ k : ℕ, jumpMeasure M ω
            {q : ℝ≥0 × ℝ | 0 < q.1 ∧ q.1 ≤ (K : ℝ≥0) ∧
              (q.1, ω) ∈ E ∧ q.2 ∈ S ∩ {x : ℝ | (1 : ℝ) / (k + 1) ≤ |x|}} := by
      have hsub1 : {q : ℝ≥0 × ℝ | q.1 = 0 ∧ (q.1, ω) ∈ E ∧ q.2 ∈ S} ⊆
          {(0 : ℝ≥0)} ×ˢ Set.univ := fun q hq ↦ ⟨hq.1, trivial⟩
      have h0 : jumpMeasure M ω {q : ℝ≥0 × ℝ | q.1 = 0 ∧ (q.1, ω) ∈ E ∧ q.2 ∈ S} = 0 :=
        measure_mono_null hsub1 (jumpMeasure_apply_singleton_zero_prod M ω)
      have hsub2 : {q : ℝ≥0 × ℝ | (q.1, ω) ∈ E ∧ q.2 ∈ S ∧ q.2 = 0} ⊆
          Set.univ ×ˢ {(0 : ℝ)} := fun q hq ↦ ⟨trivial, hq.2.2⟩
      have hx0 : jumpMeasure M ω {q : ℝ≥0 × ℝ | (q.1, ω) ∈ E ∧ q.2 ∈ S ∧ q.2 = 0} = 0 :=
        measure_mono_null hsub2 (jumpMeasure_apply_univ_prod_singleton_zero M ω)
      let G : ℕ → ℕ → Set (ℝ≥0 × ℝ) := fun K k ↦
        {q : ℝ≥0 × ℝ | 0 < q.1 ∧ q.1 ≤ (K : ℝ≥0) ∧
          (q.1, ω) ∈ E ∧ q.2 ∈ S ∩ {x : ℝ | (1 : ℝ) / (k + 1) ≤ |x|}}
      have hcover : {q : ℝ≥0 × ℝ | (q.1, ω) ∈ E ∧ q.2 ∈ S} ⊆
          {q : ℝ≥0 × ℝ | q.1 = 0 ∧ (q.1, ω) ∈ E ∧ q.2 ∈ S} ∪
            ({q : ℝ≥0 × ℝ | (q.1, ω) ∈ E ∧ q.2 ∈ S ∧ q.2 = 0} ∪
              ⋃ K : ℕ, ⋃ k : ℕ, G K k) := by
        intro q ⟨hqE, hqS⟩
        by_cases hq1 : q.1 = 0
        · exact Or.inl ⟨hq1, hqE, hqS⟩
        · by_cases hq2 : q.2 = 0
          · exact Or.inr (Or.inl ⟨hqE, hqS, hq2⟩)
          · obtain ⟨K, hK⟩ := exists_nat_ge q.1
            obtain ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.mpr hq2)
            exact Or.inr (Or.inr (mem_iUnion.mpr ⟨K, mem_iUnion.mpr
              ⟨k, pos_iff_ne_zero.mpr hq1, hK, hqE, hqS, hk.le⟩⟩))
      have hsub_all : (⋃ K : ℕ, ⋃ k : ℕ, G K k) ⊆
          {q : ℝ≥0 × ℝ | (q.1, ω) ∈ E ∧ q.2 ∈ S} :=
        iUnion_subset fun K ↦ iUnion_subset fun k _ hq ↦ ⟨hq.2.2.1, hq.2.2.2.1⟩
      have heq_union : jumpMeasure M ω {q : ℝ≥0 × ℝ | (q.1, ω) ∈ E ∧ q.2 ∈ S} =
          jumpMeasure M ω (⋃ K : ℕ, ⋃ k : ℕ, G K k) := by
        refine le_antisymm ?_ (measure_mono hsub_all)
        calc jumpMeasure M ω {q : ℝ≥0 × ℝ | (q.1, ω) ∈ E ∧ q.2 ∈ S}
            ≤ jumpMeasure M ω ({q | q.1 = 0 ∧ (q.1, ω) ∈ E ∧ q.2 ∈ S} ∪
                ({q | (q.1, ω) ∈ E ∧ q.2 ∈ S ∧ q.2 = 0} ∪
                  ⋃ K : ℕ, ⋃ k : ℕ, G K k)) := measure_mono hcover
          _ ≤ jumpMeasure M ω {q | q.1 = 0 ∧ (q.1, ω) ∈ E ∧ q.2 ∈ S} +
                (jumpMeasure M ω {q | (q.1, ω) ∈ E ∧ q.2 ∈ S ∧ q.2 = 0} +
                  jumpMeasure M ω (⋃ K : ℕ, ⋃ k : ℕ, G K k)) :=
              (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
          _ = jumpMeasure M ω (⋃ K : ℕ, ⋃ k : ℕ, G K k) := by rw [h0, hx0, zero_add, zero_add]
      have hmono_k (K : ℕ) : Monotone (G K) := by
        intro m n hmn q ⟨h1, h2, h3, h4, h5⟩
        have hdiv : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (m + 1 : ℝ) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hmn 1)
        exact ⟨h1, h2, h3, h4, hdiv.trans h5⟩
      have hmono_K : Monotone (fun K : ℕ ↦ ⋃ k : ℕ, G K k) := by
        intro m n hmn
        refine iUnion_mono fun k q ⟨h1, h2, h3, h4, h5⟩ ↦
          ⟨h1, h2.trans (Nat.cast_le.mpr hmn), h3, h4, h5⟩
      rw [heq_union, hmono_K.measure_iUnion]
      exact iSup_congr fun K ↦ (hmono_k K).measure_iUnion
    rw [show (fun ω ↦ jumpMeasure M ω {q : ℝ≥0 × ℝ | (q.1, ω) ∈ E ∧ q.2 ∈ S}) =
        fun ω ↦ ⨆ K : ℕ, ⨆ k : ℕ, jumpMeasure M ω
          {q : ℝ≥0 × ℝ | 0 < q.1 ∧ q.1 ≤ (K : ℝ≥0) ∧
            (q.1, ω) ∈ E ∧ q.2 ∈ S ∩ {x : ℝ | (1 : ℝ) / (k + 1) ≤ |x|}} from funext hsup]
    exact Measurable.iSup fun K ↦ Measurable.iSup fun k ↦
      measurable_jumpMeasure_predictable_slice hM_adp hM_cad K hS (by positivity) hE
  have heq : (fun ω ↦ ∫⁻ q in {q : ℝ≥0 × ℝ | (q.1, ω) ∈ E ∧ q.2 ∈ B}, f q.2 ∂(jumpMeasure M ω)) =
      fun ω ↦ ⨆ n : ℕ, ∑ c ∈ (SimpleFunc.eapprox f n).range,
        c * jumpMeasure M ω {q : ℝ≥0 × ℝ | (q.1, ω) ∈ E ∧
          q.2 ∈ B ∩ (SimpleFunc.eapprox f n) ⁻¹' {c}} := by
    ext ω
    have h_eapprox : (fun p : ℝ≥0 × ℝ ↦ f p.2) =
        fun p ↦ ⨆ n : ℕ, ((SimpleFunc.eapprox f n : ℝ → ℝ≥0∞) p.2) := by
      ext p; exact (SimpleFunc.iSup_eapprox_apply hf p.2).symm
    have hsup_eq :
        (∫⁻ q in {q : ℝ≥0 × ℝ | (q.1, ω) ∈ E ∧ q.2 ∈ B}, f q.2 ∂(jumpMeasure M ω)) =
        ⨆ n : ℕ, ∫⁻ q in {q : ℝ≥0 × ℝ | (q.1, ω) ∈ E ∧ q.2 ∈ B},
          (SimpleFunc.eapprox f n) q.2 ∂(jumpMeasure M ω) := by
      rw [h_eapprox]
      exact lintegral_iSup' (fun n ↦ ((SimpleFunc.measurable _).comp measurable_snd).aemeasurable)
        (.of_forall fun p m n hmn ↦ SimpleFunc.monotone_eapprox f hmn p.2)
    rw [hsup_eq]
    refine iSup_congr fun n ↦ ?_
    let s : SimpleFunc (ℝ≥0 × ℝ) ℝ≥0∞ :=
      (SimpleFunc.eapprox f n).comp (Prod.snd : ℝ≥0 × ℝ → ℝ) measurable_snd
    change ∫⁻ q in {q : ℝ≥0 × ℝ | (q.1, ω) ∈ E ∧ q.2 ∈ B}, s q ∂(jumpMeasure M ω) = _
    rw [s.lintegral_eq_lintegral]
    have hrange : s.range ⊆ (SimpleFunc.eapprox f n).range := by
      intro c hc; obtain ⟨p, rfl⟩ := SimpleFunc.mem_range.mp hc
      exact SimpleFunc.mem_range.mpr ⟨p.2, rfl⟩
    rw [← Finset.sum_subset hrange]
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Measure.restrict_apply (s.measurableSet_fiber c)]
      congr 2
      ext q; simp only [s, SimpleFunc.coe_comp, Function.comp_apply, mem_inter_iff, mem_preimage,
        mem_singleton_iff, mem_ofPred_eq]; tauto
    · intro c hc hnot
      obtain ⟨x, rfl⟩ := SimpleFunc.mem_range.mp hc
      exact False.elim (hnot (SimpleFunc.mem_range.mpr ⟨(0, x), rfl⟩))
  rw [heq]
  exact Measurable.iSup fun n ↦ Finset.measurable_sum _ fun c _ ↦
    (hset _ (hB.inter ((SimpleFunc.eapprox f n).measurableSet_fiber c))).const_mul c

/-- **Liptser–Shiryaev Theorem 2.6.1 (Compensator finiteness implies pathwise finiteness)**:
for any adapted process `M` with jump compensator `ν`, arbitrary stopping time
`T : Ω → WithTop ℝ≥0`, Borel set `B`, and Borel measurable `f : ℝ → ℝ≥0∞`,
`{jumpIntegralENN ν T B f < ⊤} ⊆ {jumpIntegralENN (jumpMeasure M) T B f < ⊤}` `P`-almost surely. -/
theorem ae_jumpIntegralENN_jumpMeasure_lt_top_of_compensator [IsFiniteMeasure P]
    {M : ℝ≥0 → Ω → ℝ} (hM_adp : StronglyAdapted ℱ M)
    (hM_cad : ∀ ω, IsCadlag (fun t ↦ M t ω)) {ν : Ω → Measure (ℝ≥0 × ℝ)}
    (hν : IsJumpCompensator ℱ P M ν) {T : Ω → WithTop ℝ≥0} (hT : IsStoppingTime ℱ T)
    {B : Set ℝ} (hB : MeasurableSet B) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∀ᵐ ω ∂P, jumpIntegralENN ν T B f ω < ⊤ → jumpIntegralENN (jumpMeasure M) T B f ω < ⊤ := by
  classical
  let Atilde : ℝ≥0 → Ω → ℝ≥0∞ := fun t ω ↦
    jumpIntegralENN ν (fun _ ↦ (t : WithTop ℝ≥0)) B f ω
  have hAtilde_pred : Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ Atilde p.1 p.2) :=
    hν.measurable_predictable_jumpIntegralENN hB hf
  have hN (N : ℕ) :
      ∀ᵐ ω ∂P, jumpIntegralENN ν T B f ω ≤ N →
        jumpIntegralENN (jumpMeasure M) T B f ω < ⊤ := by
    let E_N : Set (ℝ≥0 × Ω) :=
      {p : ℝ≥0 × Ω | 0 < p.1 ∧ Atilde p.1 p.2 ≤ (N : ℝ≥0∞) ∧ (p.1 : WithTop ℝ≥0) ≤ T p.2}
    have hE_N : MeasurableSet[ℱ.predictable] E_N := by
      have hm1 : MeasurableSet[ℱ.predictable] {p : ℝ≥0 × Ω | 0 < p.1} :=
        measurableSet_predictable_pos_time
      have hm2 : MeasurableSet[ℱ.predictable] {p : ℝ≥0 × Ω | Atilde p.1 p.2 ≤ (N : ℝ≥0∞)} :=
        hAtilde_pred measurableSet_Iic
      have hm3 : MeasurableSet[ℱ.predictable] {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) ≤ T p.2} :=
        hT.measurableSet_predictable_ge
      have heq : E_N = ({p : ℝ≥0 × Ω | 0 < p.1} ∩ {p | Atilde p.1 p.2 ≤ (N : ℝ≥0∞)}) ∩
          {p | (p.1 : WithTop ℝ≥0) ≤ T p.2} := by
        ext p; simp only [E_N, mem_ofPred_eq, mem_inter_iff]; tauto
      rw [heq]; exact (hm1.inter hm2).inter hm3
    let W : (ℝ≥0 × Ω) × ℝ → ℝ≥0∞ := fun q ↦
      if q.1 ∈ E_N ∧ q.2 ∈ B then f q.2 else 0
    have hW_set : MeasurableSet[ℱ.predictable.prod inferInstance]
        {q : (ℝ≥0 × Ω) × ℝ | q.1 ∈ E_N ∧ q.2 ∈ B} := by
      have heq : {q : (ℝ≥0 × Ω) × ℝ | q.1 ∈ E_N ∧ q.2 ∈ B} = E_N ×ˢ B := rfl
      rw [heq]; exact hE_N.prod hB
    have hW : Measurable[ℱ.predictable.prod inferInstance] W :=
      Measurable.ite hW_set (hf.comp measurable_snd) (measurable_const (a := (0 : ℝ≥0∞)))
    have hcomp := (hν.2 W hW).2.2
    have hrhs : (∫⁻ ω, ∫⁻ q, W ((q.1, ω), q.2) ∂(ν ω) ∂P) ≤ (N : ℝ≥0∞) * P Set.univ := by
      calc (∫⁻ ω, ∫⁻ q, W ((q.1, ω), q.2) ∂(ν ω) ∂P)
          ≤ ∫⁻ _, (N : ℝ≥0∞) ∂P := lintegral_mono fun ω ↦ by
            have h_eq : (∫⁻ q, W ((q.1, ω), q.2) ∂(ν ω)) =
                ∫⁻ q, ({q : ℝ≥0 × ℝ | 0 < q.1 ∧
                  jumpIntegralENN ν (fun _ ↦ (q.1 : WithTop ℝ≥0)) B f ω ≤ N ∧
                  (q.1 : WithTop ℝ≥0) ≤ T ω ∧ q.2 ∈ B}.indicator (fun q ↦ f q.2) q) ∂(ν ω) := by
              congr 1; ext q
              simp only [W, E_N, Atilde, mem_ofPred_eq, Set.indicator_apply]
              split_ifs <;> tauto
            rw [h_eq]
            exact lintegral_compensator_cutoff_le (ν := ν) T hB f N ω
        _ = (N : ℝ≥0∞) * P Set.univ := by rw [lintegral_const]
    have hlt_top : (∫⁻ ω, ∫⁻ q, W ((q.1, ω), q.2) ∂(jumpMeasure M ω) ∂P) < ⊤ := by
      rw [hcomp]
      exact hrhs.trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top N) (measure_lt_top P _))
    have hmeas_lhs : Measurable (fun ω ↦ ∫⁻ q, W ((q.1, ω), q.2) ∂(jumpMeasure M ω)) := by
      have heq_set : (fun ω ↦ ∫⁻ q, W ((q.1, ω), q.2) ∂(jumpMeasure M ω)) =
          fun ω ↦ ∫⁻ q in {q : ℝ≥0 × ℝ | (q.1, ω) ∈ E_N ∧ q.2 ∈ B},
            f q.2 ∂(jumpMeasure M ω) := by
        ext ω
        have hm : MeasurableSet {q : ℝ≥0 × ℝ | (q.1, ω) ∈ E_N ∧ q.2 ∈ B} := by
          have heq : {q : ℝ≥0 × ℝ | (q.1, ω) ∈ E_N ∧ q.2 ∈ B} =
              {t : ℝ≥0 | (t, ω) ∈ E_N} ×ˢ B := by
            ext q; simp only [mem_ofPred_eq, mem_prod]
          rw [heq]
          exact ((ℱ.predictable_le_prod E_N hE_N).preimage
            (measurable_id.prodMk measurable_const)).prod hB
        rw [← lintegral_indicator hm]
        congr 1; ext q; simp [W, Set.indicator_apply]
      rw [heq_set]
      exact measurable_lintegral_jumpMeasure_predictable_set hM_adp hM_cad hE_N hB hf
    have hae : ∀ᵐ ω ∂P, (∫⁻ q, W ((q.1, ω), q.2) ∂(jumpMeasure M ω)) < ⊤ :=
      ae_lt_top' hmeas_lhs.aemeasurable hlt_top.ne
    filter_upwards [hae] with ω hω hle
    have heq : jumpIntegralENN (jumpMeasure M) T B f ω =
        ∫⁻ q, W ((q.1, ω), q.2) ∂(jumpMeasure M ω) := by
      have hslice : MeasurableSet
          {q : ℝ≥0 × ℝ | 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) ≤ T ω ∧ q.2 ∈ B} := by
        let s_t : Set ℝ≥0 := {t : ℝ≥0 | 0 < t ∧ (t : WithTop ℝ≥0) ≤ T ω}
        have hs : {q : ℝ≥0 × ℝ | 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) ≤ T ω ∧ q.2 ∈ B} = s_t ×ˢ B := by
          ext q; simp only [s_t, mem_ofPred_eq, mem_prod]; tauto
        rw [hs]
        exact ((measurableSet_lt measurable_const measurable_id).inter
          (measurableSet_le WithTop.continuous_coe.measurable measurable_const)).prod hB
      rw [jumpIntegralENN_def, ← lintegral_indicator hslice]
      congr 1
      ext q
      by_cases hq : 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) ≤ T ω ∧ q.2 ∈ B
      · have hAt : Atilde q.1 ω ≤ N :=
          (jumpIntegralENN_mono_time (fun _ ↦ hq.2.1) B f ω).trans hle
        simp only [W, E_N, Set.indicator_apply, mem_ofPred_eq, hq, hAt, and_self, ↓reduceIte]
      · have hnot : ¬ ((q.1, ω) ∈ E_N ∧ q.2 ∈ B) := by
          rintro ⟨⟨h1, _, h3⟩, h4⟩; exact hq ⟨h1, h3, h4⟩
        simp only [W, Set.indicator_apply, mem_ofPred_eq, hq, hnot, ↓reduceIte]
    rw [heq]
    exact hω
  filter_upwards [ae_all_iff.mpr hN] with ω hω hlt
  obtain ⟨N, hN_le⟩ := ENNReal.exists_nat_gt hlt.ne
  exact hω N hN_le.le

/-- **Liptser–Shiryaev Theorem 2.6.1 (Pathwise finiteness implies compensator finiteness)**:
under right-continuity of `ℱ`, if `M` is strongly adapted and càdlàg with jump compensator `ν`,
and `f (jumpAt M σ) 1_{0 < σ < ⊤, jumpAt M σ ∈ B \ {0}}` has finite `P`-integral for every
stopping time `σ ≤ T`, then
`{jumpIntegralENN (jumpMeasure M) T B f < ⊤} ⊆ {jumpIntegralENN ν T B f < ⊤}` `P`-almost surely. -/
theorem ae_jumpIntegralENN_compensator_lt_top_of_jumpMeasure [IsFiniteMeasure P]
    [ℱ.IsRightContinuous] {M : ℝ≥0 → Ω → ℝ} (hM_adp : StronglyAdapted ℱ M)
    (hM_cad : ∀ ω, IsCadlag (fun t ↦ M t ω)) {ν : Ω → Measure (ℝ≥0 × ℝ)}
    (hν : IsJumpCompensator ℱ P M ν) {T : Ω → WithTop ℝ≥0} (hT : IsStoppingTime ℱ T)
    {B : Set ℝ} (hB : MeasurableSet B) {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hjump_int : ∀ σ : Ω → WithTop ℝ≥0, IsStoppingTime ℱ σ → (∀ ω, σ ω ≤ T ω) →
      (∫⁻ ω, {ω' : Ω | (0 : WithTop ℝ≥0) < σ ω' ∧ σ ω' < ⊤ ∧
        jumpAt M σ ω' ∈ B \ {0}}.indicator (fun ω' ↦ f (jumpAt M σ ω')) ω ∂P) < ⊤) :
    ∀ᵐ ω ∂P, jumpIntegralENN (jumpMeasure M) T B f ω < ⊤ → jumpIntegralENN ν T B f ω < ⊤ := by
  classical
  let A : ℝ≥0 → Ω → ℝ≥0∞ := fun t ω ↦
    jumpIntegralENN (jumpMeasure M) (fun _ ↦ (t : WithTop ℝ≥0)) B f ω
  let A_left : ℝ≥0 → Ω → ℝ≥0∞ := fun s ω ↦
    ∫⁻ p in {p : ℝ≥0 × ℝ | 0 < p.1 ∧ p.1 < s ∧ p.2 ∈ B}, f p.2 ∂(jumpMeasure M ω)
  have hA_meas (t : ℝ≥0) : Measurable[ℱ t] (A t) :=
    jumpIntegralENN_jumpMeasure_measurable hM_adp hM_cad t hB hf
  have hA_mono (ω : Ω) : Monotone (fun t ↦ A t ω) := fun s t hst ↦
    jumpIntegralENN_mono_time (fun _ ↦ WithTop.coe_le_coe.mpr hst) B f ω
  have hA_left_eq (s : ℝ≥0) (ω : Ω) :
      A_left s ω = ⨆ (q : ℚ≥0) (_ : (q : ℝ≥0) < s), A (q : ℝ≥0) ω :=
    setLIntegral_Ioo_eq_iSup_rat (jumpMeasure M) B f s ω
  have : Countable ℚ≥0 :=
    Function.Injective.countable (f := fun q : ℚ≥0 ↦ (q : ℚ)) fun _ _ h ↦ NNRat.coe_injective h
  have hA_left_pred : Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ A_left p.1 p.2) := by
    refine measurable_of_Ioi fun c ↦ ?_
    have heq : (fun p : ℝ≥0 × Ω ↦ A_left p.1 p.2) ⁻¹' Set.Ioi c =
        ⋃ q : ℚ≥0, Set.Ioi (q : ℝ≥0) ×ˢ {ω : Ω | c < A (q : ℝ≥0) ω} := by
      ext p
      simp only [mem_preimage, mem_Ioi, hA_left_eq, lt_iSup_iff, mem_iUnion, mem_prod,
        mem_ofPred_eq, exists_prop]
    rw [heq]
    refine MeasurableSet.iUnion fun q ↦ measurableSet_predictable_Ioi_prod ?_
    exact (hA_meas (q : ℝ≥0)) measurableSet_Ioi
  have hN (N : ℕ) :
      ∀ᵐ ω ∂P, jumpIntegralENN (jumpMeasure M) T B f ω ≤ N →
        jumpIntegralENN ν T B f ω < ⊤ := by
    let τ : Ω → WithTop ℝ≥0 := fun ω ↦ ⨅ (u : ℝ≥0) (_ : (N : ℝ≥0∞) < A u ω), (u : WithTop ℝ≥0)
    have hτ_lt (t : ℝ≥0) (ω : Ω) :
        τ ω < (t : WithTop ℝ≥0) ↔ ∃ q : ℚ≥0, (q : ℝ≥0) < t ∧ (N : ℝ≥0∞) < A (q : ℝ≥0) ω := by
      constructor
      · intro hlt
        obtain ⟨u, hu⟩ := iInf_lt_iff.mp hlt
        obtain ⟨hNu, hut⟩ := iInf_lt_iff.mp hu
        have hut' : u < t := WithTop.coe_lt_coe.mp hut
        obtain ⟨q, huq, hqt⟩ := exists_rat_btwn (show (u : ℝ) < (t : ℝ) from hut')
        have hqnn : (0 : ℚ) ≤ q := by
          exact_mod_cast (NNReal.coe_nonneg u).trans huq.le
        refine ⟨⟨q, hqnn⟩, hqt, hNu.trans_le (hA_mono ω ?_)⟩
        exact_mod_cast huq.le
      · rintro ⟨q, hqt, hNq⟩
        refine (iInf_le_of_le (q : ℝ≥0) (iInf_le_of_le hNq le_rfl)).trans_lt ?_
        exact WithTop.coe_lt_coe.mpr hqt
    have hτ_stop : IsStoppingTime ℱ τ := by
      refine isStoppingTime_of_measurableSet_lt_of_isRightContinuous fun t ↦ ?_
      have heq : {ω | τ ω < (t : WithTop ℝ≥0)} =
          ⋃ (q : ℚ≥0) (_ : (q : ℝ≥0) < t), {ω | (N : ℝ≥0∞) < A (q : ℝ≥0) ω} := by
        ext ω; simp only [mem_ofPred_eq, mem_iUnion, exists_prop]; exact hτ_lt t ω
      rw [heq]
      exact MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun hqt ↦
        ℱ.mono hqt.le _ (hA_meas (q : ℝ≥0) measurableSet_Ioi)
    have hτ_iff (s : ℝ≥0) (ω : Ω) :
        A_left s ω ≤ N ↔ (s : WithTop ℝ≥0) ≤ τ ω := by
      constructor
      · intro hle
        refine le_iInf fun u ↦ le_iInf fun hNu ↦ ?_
        by_contra! hlt
        have hlt' : u < s := WithTop.coe_lt_coe.mp hlt
        have hAu : A u ω ≤ A_left s ω := by
          refine lintegral_mono_set fun p ⟨hp0, hpu, hpB⟩ ↦
            ⟨hp0, (WithTop.coe_le_coe.mp hpu).trans_lt hlt', hpB⟩
        exact (hNu.trans_le (hAu.trans hle)).false
      · intro hle
        rw [hA_left_eq]
        refine iSup₂_le fun q hqs ↦ ?_
        by_contra! hNq
        have hle' : τ ω ≤ (q : ℝ≥0) := iInf_le_of_le (q : ℝ≥0) (iInf_le_of_le hNq le_rfl)
        exact ((WithTop.coe_lt_coe.mpr hqs).trans_le (hle.trans hle')).false
    let σ : Ω → WithTop ℝ≥0 := fun ω ↦ min (τ ω) (T ω)
    have hσ_stop : IsStoppingTime ℱ σ := hτ_stop.min hT
    have hσ_le : ∀ ω, σ ω ≤ T ω := fun ω ↦ min_le_right _ _
    let E_N : Set (ℝ≥0 × Ω) :=
      {p : ℝ≥0 × Ω | 0 < p.1 ∧ A_left p.1 p.2 ≤ (N : ℝ≥0∞) ∧ (p.1 : WithTop ℝ≥0) ≤ T p.2}
    have hE_N : MeasurableSet[ℱ.predictable] E_N := by
      have hm1 : MeasurableSet[ℱ.predictable] {p : ℝ≥0 × Ω | 0 < p.1} :=
        measurableSet_predictable_pos_time
      have hm2 : MeasurableSet[ℱ.predictable] {p : ℝ≥0 × Ω | A_left p.1 p.2 ≤ (N : ℝ≥0∞)} :=
        hA_left_pred measurableSet_Iic
      have hm3 : MeasurableSet[ℱ.predictable] {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) ≤ T p.2} :=
        hT.measurableSet_predictable_ge
      have heq : E_N = ({p : ℝ≥0 × Ω | 0 < p.1} ∩ {p | A_left p.1 p.2 ≤ (N : ℝ≥0∞)}) ∩
          {p | (p.1 : WithTop ℝ≥0) ≤ T p.2} := by
        ext p; simp only [E_N, mem_ofPred_eq, mem_inter_iff]; tauto
      rw [heq]; exact (hm1.inter hm2).inter hm3
    let W : (ℝ≥0 × Ω) × ℝ → ℝ≥0∞ := fun q ↦
      if q.1 ∈ E_N ∧ q.2 ∈ B then f q.2 else 0
    have hW_set : MeasurableSet[ℱ.predictable.prod inferInstance]
        {q : (ℝ≥0 × Ω) × ℝ | q.1 ∈ E_N ∧ q.2 ∈ B} := by
      have heq : {q : (ℝ≥0 × Ω) × ℝ | q.1 ∈ E_N ∧ q.2 ∈ B} = E_N ×ˢ B := rfl
      rw [heq]; exact hE_N.prod hB
    have hW : Measurable[ℱ.predictable.prod inferInstance] W :=
      Measurable.ite hW_set (hf.comp measurable_snd) (measurable_const (a := (0 : ℝ≥0∞)))
    have hcomp := (hν.2 W hW).2.2
    have hpath_le (ω : Ω) :
        (∫⁻ q, W ((q.1, ω), q.2) ∂(jumpMeasure M ω)) ≤
          (N : ℝ≥0∞) +
            {ω' : Ω | (0 : WithTop ℝ≥0) < σ ω' ∧ σ ω' < ⊤ ∧
              jumpAt M σ ω' ∈ B \ {0}}.indicator
              (fun ω' ↦ f (jumpAt M σ ω')) ω := by
      have hdom :
          (∫⁻ q, W ((q.1, ω), q.2) ∂(jumpMeasure M ω)) =
            (∫⁻ q in {q : ℝ≥0 × ℝ | 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) < σ ω ∧ q.2 ∈ B},
              f q.2 ∂(jumpMeasure M ω)) +
            (∫⁻ q in {q : ℝ≥0 × ℝ | 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) = σ ω ∧ q.2 ∈ B},
              f q.2 ∂(jumpMeasure M ω)) := by
        let S₁ : Set (ℝ≥0 × ℝ) := {q | 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) < σ ω ∧ q.2 ∈ B}
        let S₂ : Set (ℝ≥0 × ℝ) := {q | 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) = σ ω ∧ q.2 ∈ B}
        have hS₁ : MeasurableSet S₁ := by
          have hs : S₁ = {t : ℝ≥0 | 0 < t ∧ (t : WithTop ℝ≥0) < σ ω} ×ˢ B := by
            ext q; simp only [S₁, mem_ofPred_eq, mem_prod]; tauto
          rw [hs]
          exact ((measurableSet_lt measurable_const measurable_id).inter
            (measurableSet_lt WithTop.continuous_coe.measurable measurable_const)).prod hB
        have hS₂ : MeasurableSet S₂ := by
          have hs : S₂ = {t : ℝ≥0 | 0 < t ∧ (t : WithTop ℝ≥0) = σ ω} ×ˢ B := by
            ext q; simp only [S₂, mem_ofPred_eq, mem_prod]; tauto
          rw [hs]
          exact ((measurableSet_lt measurable_const measurable_id).inter
            (measurableSet_eq_fun WithTop.continuous_coe.measurable measurable_const)).prod hB
        have hm_S₁ : Measurable (S₁.indicator fun q : ℝ≥0 × ℝ ↦ f q.2) :=
          (hf.comp measurable_snd).indicator hS₁
        rw [← lintegral_indicator hS₁, ← lintegral_indicator hS₂, ← lintegral_add_left hm_S₁]
        congr 1
        ext q
        by_cases h1 : q ∈ S₁ <;> by_cases h2 : q ∈ S₂
        · exact False.elim (h1.2.1.ne h2.2.1)
        · have hle_σ : (q.1 : WithTop ℝ≥0) ≤ σ ω := h1.2.1.le
          have hA_q : A_left q.1 ω ≤ N := (hτ_iff q.1 ω).mpr (hle_σ.trans (min_le_left _ _))
          have hT_q : (q.1 : WithTop ℝ≥0) ≤ T ω := hle_σ.trans (min_le_right _ _)
          rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, add_zero]
          exact ite_eq_left ⟨⟨h1.1, hA_q, hT_q⟩, h1.2.2⟩
        · have hle_σ : (q.1 : WithTop ℝ≥0) ≤ σ ω := h2.2.1.le
          have hA_q : A_left q.1 ω ≤ N := (hτ_iff q.1 ω).mpr (hle_σ.trans (min_le_left _ _))
          have hT_q : (q.1 : WithTop ℝ≥0) ≤ T ω := hle_σ.trans (min_le_right _ _)
          rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, zero_add]
          exact ite_eq_left ⟨⟨h2.1, hA_q, hT_q⟩, h2.2.2⟩
        · have hnot : ¬ ((q.1, ω) ∈ E_N ∧ q.2 ∈ B) := by
            rintro ⟨⟨hq0, hqA, hqT⟩, hqB⟩
            have hle_σ : (q.1 : WithTop ℝ≥0) ≤ σ ω :=
              le_min ((hτ_iff q.1 ω).mp hqA) hqT
            rcases lt_or_eq_of_le hle_σ with hlt | heq
            · exact h1 ⟨hq0, hlt, hqB⟩
            · exact h2 ⟨hq0, heq, hqB⟩
          simp [W, h1, h2, hnot]
      have hpart1 :
          (∫⁻ q in {q : ℝ≥0 × ℝ | 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) < σ ω ∧ q.2 ∈ B},
            f q.2 ∂(jumpMeasure M ω)) ≤ N := by
        cases hσ : σ ω with
        | coe t =>
          have ht_le : (t : WithTop ℝ≥0) ≤ τ ω := hσ ▸ min_le_left _ _
          have heq : {q : ℝ≥0 × ℝ | 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) < (t : WithTop ℝ≥0) ∧ q.2 ∈ B} =
              {q : ℝ≥0 × ℝ | 0 < q.1 ∧ q.1 < t ∧ q.2 ∈ B} := by
            ext q; simp only [mem_ofPred_eq, WithTop.coe_lt_coe]
          rw [heq]
          exact (hτ_iff t ω).mpr ht_le
        | top =>
          let S_n : ℕ → Set (ℝ≥0 × ℝ) := fun n ↦ Set.Ioc 0 (n : ℝ≥0) ×ˢ B
          have hdir : Directed (· ⊆ ·) S_n := fun m n ↦
            ⟨max m n,
              Set.prod_mono (Set.Ioc_subset_Ioc_right (by exact_mod_cast le_max_left _ _)) le_rfl,
              Set.prod_mono (Set.Ioc_subset_Ioc_right (by exact_mod_cast le_max_right _ _)) le_rfl⟩
          have hunion :
              {q : ℝ≥0 × ℝ | 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) < ⊤ ∧ q.2 ∈ B} = ⋃ n : ℕ, S_n n := by
            ext q
            simp only [mem_ofPred_eq, WithTop.coe_lt_top, true_and, mem_iUnion, S_n, mem_prod,
              mem_Ioc]
            constructor
            · rintro ⟨hq0, hqB⟩
              obtain ⟨n, hn⟩ := exists_nat_ge q.1
              exact ⟨n, ⟨hq0, hn⟩, hqB⟩
            · rintro ⟨n, ⟨hq0, _⟩, hqB⟩; exact ⟨hq0, hqB⟩
          rw [hunion, setLIntegral_iUnion_of_directed _ hdir]
          refine iSup_le fun n ↦ ?_
          have hle_τ : ((n : ℝ≥0) : WithTop ℝ≥0) < τ ω := by
            have htop : σ ω = ⊤ := hσ
            have hτtop : τ ω = ⊤ := top_le_iff.mp (htop ▸ min_le_left _ _)
            rw [hτtop]; exact WithTop.coe_lt_top _
          have hAn : A (n : ℝ≥0) ω ≤ N := by
            by_contra! hlt
            have hle : τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0) :=
              le_trans (iInf_le _ (n : ℝ≥0)) (iInf_le _ hlt)
            exact (hle_τ.trans_le hle).false
          refine le_trans ?_ hAn
          dsimp only [A]
          rw [jumpIntegralENN_def]
          refine lintegral_mono_set fun q ⟨hq1, hq2⟩ ↦ ⟨hq1.1, WithTop.coe_le_coe.mpr hq1.2, hq2⟩
      have hpart2 :
          (∫⁻ q in {q : ℝ≥0 × ℝ | 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) = σ ω ∧ q.2 ∈ B},
            f q.2 ∂(jumpMeasure M ω)) ≤
            {ω' : Ω | (0 : WithTop ℝ≥0) < σ ω' ∧ σ ω' < ⊤ ∧ jumpAt M σ ω' ∈ B \ {0}}.indicator
              (fun ω' ↦ f (jumpAt M σ ω')) ω := by
        cases hσ : σ ω with
        | top =>
          have hempty : {q : ℝ≥0 × ℝ | 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) = ⊤ ∧ q.2 ∈ B} = ∅ := by
            ext q; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
            intro _ h; exact False.elim (WithTop.coe_ne_top h)
          rw [hempty, Measure.restrict_empty, lintegral_zero_measure]
          exact bot_le
        | coe t =>
          let S_eq : Set (ℝ≥0 × ℝ) :=
            {q : ℝ≥0 × ℝ | 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) = (t : WithTop ℝ≥0) ∧ q.2 ∈ B}
          have hS_eq : MeasurableSet S_eq := by
            have hs : S_eq = {s : ℝ≥0 | 0 < s ∧ (s : WithTop ℝ≥0) = (t : WithTop ℝ≥0)} ×ˢ B := by
              ext q; simp only [S_eq, mem_ofPred_eq, mem_prod]; tauto
            rw [hs]
            exact ((measurableSet_lt measurable_const measurable_id).inter
              (measurableSet_eq_fun WithTop.continuous_coe.measurable measurable_const)).prod hB
          rw [← lintegral_indicator hS_eq, lintegral_jumpMeasure]
          by_cases hcond : 0 < t ∧ jumpProcess M t ω ∈ B \ {0}
          · have h0 : (0 : WithTop ℝ≥0) < (t : WithTop ℝ≥0) := WithTop.coe_lt_coe.mpr hcond.1
            have htop : (t : WithTop ℝ≥0) < ⊤ := WithTop.coe_lt_top _
            have hj : jumpAt M σ ω ∈ B \ {0} := by simpa [jumpAt_coe hσ] using hcond.2
            have hmem_ω : ω ∈ {ω' : Ω | (0 : WithTop ℝ≥0) < σ ω' ∧ σ ω' < ⊤ ∧
                jumpAt M σ ω' ∈ B \ {0}} := by
              simp only [mem_ofPred_eq, hσ]
              exact ⟨h0, htop, hj⟩
            rw [Set.indicator_of_mem hmem_ω, jumpAt_coe hσ]
            rw [tsum_eq_single ⟨t, hcond.1, hcond.2.2⟩]
            · have hmem : (t, jumpProcess M t ω) ∈ S_eq := ⟨hcond.1, rfl, hcond.2.1⟩
              change S_eq.indicator (fun q ↦ f q.2) (t, jumpProcess M t ω) ≤ f (jumpProcess M t ω)
              rw [Set.indicator_of_mem hmem]
            · intro s hs
              have hne : s.1 ≠ t := fun hst ↦ hs (Subtype.ext hst)
              have hnotmem : (s.1, jumpProcess M s.1 ω) ∉ S_eq := by
                rintro ⟨_, hst, _⟩; exact hne (WithTop.coe_inj.mp hst)
              exact Set.indicator_of_notMem hnotmem _
          · have hnot :
                ¬ ((0 : WithTop ℝ≥0) < (t : WithTop ℝ≥0) ∧ (t : WithTop ℝ≥0) < ⊤ ∧
                  jumpAt M σ ω ∈ B \ {0}) := by
              rintro ⟨h0, _, hj⟩
              rw [jumpAt_coe hσ] at hj
              exact hcond ⟨WithTop.coe_lt_coe.mp h0, hj⟩
            have hnmem_ω : ω ∉ {ω' : Ω | (0 : WithTop ℝ≥0) < σ ω' ∧ σ ω' < ⊤ ∧
                jumpAt M σ ω' ∈ B \ {0}} := by
              simp only [mem_ofPred_eq, hσ]
              exact hnot
            rw [Set.indicator_of_notMem hnmem_ω, nonpos_iff_eq_zero, tsum_eq_zero_iff]
            intro s
            have hnotmem : (s.1, jumpProcess M s.1 ω) ∉ S_eq := by
              rintro ⟨hs0, hst, hsB⟩
              have hst' : s.1 = t := WithTop.coe_inj.mp hst
              exact hcond ⟨hst' ▸ hs0, hst' ▸ hsB, hst' ▸ s.2.2⟩
            exact Set.indicator_of_notMem hnotmem _
      rw [hdom]
      exact add_le_add hpart1 hpart2
    have h_lhs_lt : (∫⁻ ω, ∫⁻ q, W ((q.1, ω), q.2) ∂(jumpMeasure M ω) ∂P) < ⊤ := by
      calc (∫⁻ ω, ∫⁻ q, W ((q.1, ω), q.2) ∂(jumpMeasure M ω) ∂P)
          ≤ ∫⁻ ω, ((N : ℝ≥0∞) +
              {ω' : Ω | (0 : WithTop ℝ≥0) < σ ω' ∧ σ ω' < ⊤ ∧
                jumpAt M σ ω' ∈ B \ {0}}.indicator
                (fun ω' ↦ f (jumpAt M σ ω')) ω) ∂P := lintegral_mono hpath_le
        _ = (∫⁻ _, (N : ℝ≥0∞) ∂P) +
              ∫⁻ ω, {ω' : Ω | (0 : WithTop ℝ≥0) < σ ω' ∧ σ ω' < ⊤ ∧
                jumpAt M σ ω' ∈ B \ {0}}.indicator
                (fun ω' ↦ f (jumpAt M σ ω')) ω ∂P :=
            lintegral_add_left measurable_const _
        _ < ⊤ := by
            refine ENNReal.add_lt_top.mpr ⟨?_, hjump_int σ hσ_stop hσ_le⟩
            rw [lintegral_const]
            exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top N) (measure_lt_top P _)
    have hrhs_lt : (∫⁻ ω, ∫⁻ q, W ((q.1, ω), q.2) ∂(ν ω) ∂P) < ⊤ := by
      rw [← hcomp]; exact h_lhs_lt
    have hae : ∀ᵐ ω ∂P, (∫⁻ q, W ((q.1, ω), q.2) ∂(ν ω)) < ⊤ :=
      ae_lt_top' (hν.2 W hW).1.aemeasurable hrhs_lt.ne
    filter_upwards [hae] with ω hω hle
    have hT_le_τ : T ω ≤ τ ω := by
      refine le_iInf fun u ↦ le_iInf fun hNu ↦ ?_
      by_contra! htu
      have hAu : A u ω ≤ jumpIntegralENN (jumpMeasure M) T B f ω :=
        jumpIntegralENN_mono_time (fun _ ↦ htu.le) B f ω
      exact (hNu.trans_le (hAu.trans hle)).false
    have heq : jumpIntegralENN ν T B f ω = ∫⁻ q, W ((q.1, ω), q.2) ∂(ν ω) := by
      have hslice : MeasurableSet
          {q : ℝ≥0 × ℝ | 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) ≤ T ω ∧ q.2 ∈ B} := by
        let s_t : Set ℝ≥0 := {t : ℝ≥0 | 0 < t ∧ (t : WithTop ℝ≥0) ≤ T ω}
        have hs : {q : ℝ≥0 × ℝ | 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) ≤ T ω ∧ q.2 ∈ B} = s_t ×ˢ B := by
          ext q; simp only [s_t, mem_ofPred_eq, mem_prod]; tauto
        rw [hs]
        exact ((measurableSet_lt measurable_const measurable_id).inter
          (measurableSet_le WithTop.continuous_coe.measurable measurable_const)).prod hB
      rw [jumpIntegralENN_def, ← lintegral_indicator hslice]
      congr 1
      ext q
      by_cases hq : 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) ≤ T ω ∧ q.2 ∈ B
      · have hAq : A_left q.1 ω ≤ N := (hτ_iff q.1 ω).mpr (hq.2.1.trans hT_le_τ)
        simp only [W, E_N, Set.indicator_apply, mem_ofPred_eq, hq, hAq, and_self, ↓reduceIte]
      · have hnot : ¬ ((q.1, ω) ∈ E_N ∧ q.2 ∈ B) := by
          rintro ⟨⟨h1, _, h3⟩, h4⟩; exact hq ⟨h1, h3, h4⟩
        simp only [W, Set.indicator_apply, mem_ofPred_eq, hq, hnot, ↓reduceIte]
    rw [heq]
    exact hω
  filter_upwards [ae_all_iff.mpr hN] with ω hω hlt
  obtain ⟨N, hN_le⟩ := ENNReal.exists_nat_gt hlt.ne
  exact hω N hN_le.le

/-- Almost-sure equivalence of finiteness (and hence divergence to `⊤`) of jump-measure and
compensator integrals when `f` is bounded on `B`. -/
theorem ae_jumpIntegralENN_iff_of_bdd [IsFiniteMeasure P] [ℱ.IsRightContinuous]
    {M : ℝ≥0 → Ω → ℝ} (hM_adp : StronglyAdapted ℱ M)
    (hM_cad : ∀ ω, IsCadlag (fun t ↦ M t ω)) {ν : Ω → Measure (ℝ≥0 × ℝ)}
    (hν : IsJumpCompensator ℱ P M ν) {T : Ω → WithTop ℝ≥0} (hT : IsStoppingTime ℱ T)
    {B : Set ℝ} (hB : MeasurableSet B) {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    {C : ℝ≥0} (hC : ∀ x ∈ B, f x ≤ C) :
    ∀ᵐ ω ∂P,
      jumpIntegralENN (jumpMeasure M) T B f ω < ⊤ ↔ jumpIntegralENN ν T B f ω < ⊤ := by
  have h1 := ae_jumpIntegralENN_jumpMeasure_lt_top_of_compensator hM_adp hM_cad hν hT hB hf
  have h2 := ae_jumpIntegralENN_compensator_lt_top_of_jumpMeasure hM_adp hM_cad hν hT hB hf
    fun σ _ _ ↦ by
      calc (∫⁻ ω, {ω' : Ω | (0 : WithTop ℝ≥0) < σ ω' ∧ σ ω' < ⊤ ∧
              jumpAt M σ ω' ∈ B \ {0}}.indicator (fun ω' ↦ f (jumpAt M σ ω')) ω ∂P)
          ≤ ∫⁻ _, (C : ℝ≥0∞) ∂P := lintegral_mono fun ω ↦ by
            by_cases h : (0 : WithTop ℝ≥0) < σ ω ∧ σ ω < ⊤ ∧ jumpAt M σ ω ∈ B \ {0}
            · have hmem : ω ∈ {ω' : Ω | (0 : WithTop ℝ≥0) < σ ω' ∧ σ ω' < ⊤ ∧
                  jumpAt M σ ω' ∈ B \ {0}} := h
              rw [Set.indicator_of_mem hmem]
              exact hC _ h.2.2.1
            · have hnmem : ω ∉ {ω' : Ω | (0 : WithTop ℝ≥0) < σ ω' ∧ σ ω' < ⊤ ∧
                  jumpAt M σ ω' ∈ B \ {0}} := h
              rw [Set.indicator_of_notMem hnmem]
              exact bot_le
        _ = (C : ℝ≥0∞) * P Set.univ := lintegral_const _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top P _)
  filter_upwards [h1, h2] with ω hω1 hω2
  exact ⟨hω2, hω1⟩

/-- Almost-sure equivalence of finiteness for `T < ⊤` `P`-a.s. under stopping-time jump
integrability for all `P`-a.s. finite stopping times `σ`. -/
theorem ae_jumpIntegralENN_iff_of_ae_lt_top [IsFiniteMeasure P] [ℱ.IsRightContinuous]
    {M : ℝ≥0 → Ω → ℝ} (hM_adp : StronglyAdapted ℱ M)
    (hM_cad : ∀ ω, IsCadlag (fun t ↦ M t ω)) {ν : Ω → Measure (ℝ≥0 × ℝ)}
    (hν : IsJumpCompensator ℱ P M ν) {T : Ω → WithTop ℝ≥0} (hT : IsStoppingTime ℱ T)
    (hT_fin : ∀ᵐ ω ∂P, T ω < ⊤) {B : Set ℝ} (hB : MeasurableSet B)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hjump_int : ∀ σ : Ω → WithTop ℝ≥0, IsStoppingTime ℱ σ → (∀ᵐ ω ∂P, σ ω < ⊤) →
      (∫⁻ ω, {ω' : Ω | (0 : WithTop ℝ≥0) < σ ω' ∧ σ ω' < ⊤ ∧
        jumpAt M σ ω' ∈ B \ {0}}.indicator (fun ω' ↦ f (jumpAt M σ ω')) ω ∂P) < ⊤) :
    ∀ᵐ ω ∂P,
      jumpIntegralENN (jumpMeasure M) T B f ω < ⊤ ↔ jumpIntegralENN ν T B f ω < ⊤ := by
  have h1 := ae_jumpIntegralENN_jumpMeasure_lt_top_of_compensator hM_adp hM_cad hν hT hB hf
  have h2 := ae_jumpIntegralENN_compensator_lt_top_of_jumpMeasure hM_adp hM_cad hν hT hB hf
    fun σ hσ hσ_le ↦ hjump_int σ hσ (hT_fin.mono fun ω hω ↦ (hσ_le ω).trans_lt hω)
  filter_upwards [h1, h2] with ω hω1 hω2
  exact ⟨hω2, hω1⟩

/-- Almost-sure equivalence of finiteness at any extended stopping time `T : Ω → WithTop ℝ≥0`
under jump integrability at all extended stopping times `σ : Ω → WithTop ℝ≥0`. -/
theorem ae_jumpIntegralENN_iff [IsFiniteMeasure P] [ℱ.IsRightContinuous]
    {M : ℝ≥0 → Ω → ℝ} (hM_adp : StronglyAdapted ℱ M)
    (hM_cad : ∀ ω, IsCadlag (fun t ↦ M t ω)) {ν : Ω → Measure (ℝ≥0 × ℝ)}
    (hν : IsJumpCompensator ℱ P M ν) {T : Ω → WithTop ℝ≥0} (hT : IsStoppingTime ℱ T)
    {B : Set ℝ} (hB : MeasurableSet B) {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hjump_int : ∀ σ : Ω → WithTop ℝ≥0, IsStoppingTime ℱ σ →
      (∫⁻ ω, {ω' : Ω | (0 : WithTop ℝ≥0) < σ ω' ∧ σ ω' < ⊤ ∧
        jumpAt M σ ω' ∈ B \ {0}}.indicator (fun ω' ↦ f (jumpAt M σ ω')) ω ∂P) < ⊤) :
    ∀ᵐ ω ∂P,
      jumpIntegralENN (jumpMeasure M) T B f ω < ⊤ ↔ jumpIntegralENN ν T B f ω < ⊤ := by
  have h1 := ae_jumpIntegralENN_jumpMeasure_lt_top_of_compensator hM_adp hM_cad hν hT hB hf
  have h2 := ae_jumpIntegralENN_compensator_lt_top_of_jumpMeasure hM_adp hM_cad hν hT hB hf
    fun σ hσ _ ↦ hjump_int σ hσ
  filter_upwards [h1, h2] with ω hω1 hω2
  exact ⟨hω2, hω1⟩

end LiptserShiryaev

end PaperLib.ProbabilityTheory
