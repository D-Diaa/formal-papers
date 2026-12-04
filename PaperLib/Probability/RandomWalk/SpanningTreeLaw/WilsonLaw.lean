module

public import PaperLib.Probability.RandomWalk.LoopErasedWalk
public import PaperLib.Probability.RandomWalk.SpanningTreeLaw.Kirchhoff

import PaperLib.Probability.CoveringHittingTimes.TailBounds

/-!
# Wilson's Loop-Erased Random Walk Spanning-Tree Path Law

Wilson's chronological loop-erased walk single-path marginal theorem and Lyons--Peres Corollary 4.3
on finite connected simple graphs `G : SimpleGraph V` with positive edge weights `w : Sym2 V → ℝ`
(Pemantle 1991; Wilson 1996; Lyons--Peres *Probability on Trees and Networks* §4.1--4.2, Cor. 4.3):
the chronological loop-erased trajectory `ProbabilityTheory.loopErasedTrajectory F ω` of the
conductance random walk started at `N` and stopped at `{F}` equals `p.support` for a simple path
`p : G.Walk N F` (`p.IsPath`) with probability `G.wustPathProb w p`, and its unordered edge set
`ProbabilityTheory.loopErasedEdges F ω` contains `e : Sym2 V` with probability
`G.wustPathEdgeProb w N F e`, accompanied by concrete `Fin 3` witnesses.

## Main declarations

- `SimpleGraph.markovChainLaw_loopErasedTrajectory_eq_wustPathProb`: Wilson's single-path law
  equating the law of `ProbabilityTheory.loopErasedTrajectory F ω` under `G.weightedConductance w`
  with `G.wustPathProb w p` for every simple path `p : G.Walk N F`.
- `SimpleGraph.markovChainLaw_mem_loopErasedEdges_eq_wustPathEdgeProb`: Lyons--Peres Corollary 4.3
  equating the edge-inclusion probability of `ProbabilityTheory.loopErasedEdges F ω` with the WUST
  path-edge marginal `G.wustPathEdgeProb w N F e`.
- `SimpleGraph.wustPathEdgeProb_top_fin_three_adj`,
  `SimpleGraph.wustPathEdgeProb_top_fin_three_indirect`: concrete `Fin 3` path-edge witnesses on
  `⊤ : SimpleGraph (Fin 3)` (`2 / 3` on direct edge `s(0, 2)` and `1 / 3` on indirect edge
  `s(0, 1)`).
-/

public section

open MeasureTheory ProbabilityTheory Set Matrix TauCeti.Probability
open scoped ENNReal NNReal

namespace SimpleGraph

section WilsonLoopErasedWalkLaw
variable {V : Type*}

private lemma loopErase_eq_singleton_of_head_last [DecidableEq V] {l : List V}
    {u : V} (hh : l.head? = some u) (hl : l.getLast? = some u) : l.loopErase = [u] := by
  have hnd := List.nodup_loopErase l
  have hhd := (List.head?_loopErase l).trans hh
  have hlt := (List.getLast?_loopErase l).trans hl
  cases h : l.loopErase with
  | nil => simp [h] at hhd
  | cons a t =>
    simp only [h, List.head?_cons, Option.some.injEq] at hhd; subst hhd
    cases t with
    | nil => rfl
    | cons b r =>
      rw [h, show (a :: b :: r).getLast? = some ((b :: r).getLast (List.cons_ne_nil b r)) by
        simp [List.getLast?_eq_some_getLast], Option.some.injEq] at hlt
      exact absurd (hlt ▸ List.getLast_mem (List.cons_ne_nil b r)) (List.nodup_cons.mp (h ▸ hnd)).1

private lemma foldl_loopEraseStep_cons_of_notMem [DecidableEq V] {u : V} :
    ∀ {acc l : List V}, u ∉ acc → u ∉ l →
      l.foldl List.loopEraseStep (u :: acc) = u :: l.foldl List.loopEraseStep acc
  | _, [], _, _ => rfl
  | acc, x :: r, hacc, hl => by
    have hxu : x ≠ u := fun h ↦ hl (h ▸ List.mem_cons_self)
    have hstep : List.loopEraseStep (u :: acc) x = u :: List.loopEraseStep acc x := by
      by_cases hx : x ∈ acc
      · rw [List.loopEraseStep_of_mem (List.mem_cons_of_mem u hx), List.loopEraseStep_of_mem hx,
          List.idxOf_cons_ne _ hxu.symm]; rfl
      · rw [List.loopEraseStep_of_notMem (by simp [hxu, hx]), List.loopEraseStep_of_notMem hx]; rfl
    simp only [List.foldl_cons, hstep]
    refine foldl_loopEraseStep_cons_of_notMem (fun h ↦ ?_) fun h ↦ hl (List.mem_cons_of_mem x h)
    rcases List.mem_loopEraseStep_subset acc x u h with hu | rfl
    · exact hacc hu
    · exact hxu.symm rfl

private lemma loopErase_range_cons_iff [DecidableEq V] {ω : ℕ → V} {m : ℕ} {u v : V} {r : List V}
    (h0 : ω 0 = u) (hm_ne : ω m ≠ u) :
    ((List.range (m + 1)).map ω).loopErase = u :: v :: r ↔
      ∃ L < m, ω L = u ∧ ω (L + 1) = v ∧ (∀ k, L < k → k ≤ m → ω k ≠ u) ∧
        (((List.range (m - (L + 1) + 1)).map ((shift V)^[L + 1] ω)).loopErase) = v :: r := by
  have hsplit : ∀ L < m, ω L = u → (∀ k, L < k → k ≤ m → ω k ≠ u) →
      ((List.range (m + 1)).map ω).loopErase =
        u :: ((List.range (m - (L + 1) + 1)).map ((shift V)^[L + 1] ω)).loopErase := by
    intro L hLm hLu hno
    have hcat : (List.range (m + 1)).map ω = (List.range (L + 1)).map ω ++
        (List.range (m - (L + 1) + 1)).map ((shift V)^[L + 1] ω) := by
      rw [show m + 1 = (L + 1) + (m - (L + 1) + 1) by omega, List.range_add, List.map_append,
        List.map_map]
      congr 1; exact List.map_congr_left fun k _ ↦ by simp [shift_iterate_apply, Nat.add_comm]
    have hl1 : ((List.range (L + 1)).map ω).loopErase = [u] := loopErase_eq_singleton_of_head_last
      (by rw [List.head?_map, List.range_succ_eq_map]; simp [h0])
      (by rw [List.getLast?_map, List.getLast?_range]; simp [hLu])
    have hu_not2 : u ∉ (List.range (m - (L + 1) + 1)).map ((shift V)^[L + 1] ω) := by
      rw [List.mem_map]; rintro ⟨j, hj, hju⟩; rw [List.mem_range] at hj
      exact hno (j + (L + 1)) (by omega) (by omega) (by simpa [shift_iterate_apply] using hju)
    rw [hcat, List.loopErase_def, List.foldl_append, ← List.loopErase_def, hl1,
      foldl_loopEraseStep_cons_of_notMem (by simp) hu_not2, ← List.loopErase_def]
  refine ⟨fun heq ↦ ?_, fun ⟨L, hLm, hLu, _, hno, hrest⟩ ↦ by rw [hsplit L hLm hLu hno, hrest]⟩
  let S := (Finset.range (m + 1)).filter (fun k ↦ ω k = u)
  have hS0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ m), h0⟩
  let L := S.max' ⟨0, hS0⟩
  have hLS := Finset.mem_filter.mp (S.max'_mem ⟨0, hS0⟩)
  have hLm : L < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hLS.1))
    fun h ↦ hm_ne (h ▸ hLS.2)
  have hno : ∀ k, L < k → k ≤ m → ω k ≠ u := fun k hkL hkm hku ↦
    not_le_of_gt hkL (S.le_max' k (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkm), hku⟩))
  rw [hsplit L hLm hLS.2 hno, List.cons.injEq] at heq
  have hhead : ((List.range (m - (L + 1) + 1)).map ((shift V)^[L + 1] ω)).head? = some v := by
    rw [← List.head?_loopErase, heq.2]; rfl
  rw [List.head?_map, List.range_succ_eq_map] at hhead
  exact ⟨L, hLm, hLS.2, by simpa [shift_iterate_apply] using hhead, hno, heq.2⟩

section WilsonProof
variable [MeasurableSpace V] [MeasurableSingletonClass V]

private def avoidVisit (B : Set V) (a : V) (L : ℕ) : Set (ℕ → V) :=
  {ω | (∀ k ≤ L, ω k ∉ B) ∧ ω L = a}

private lemma measurableSet_avoidVisit [Countable V] (B : Set V) (a : V) (L : ℕ) :
    MeasurableSet[Filtration.piLE L] (avoidVisit B a L) := by
  rw [Filtration.piLE_eq_comap_prefix]
  refine ⟨{u : Fin (L + 1) → V | (∀ i : Fin (L + 1), u i ∉ B) ∧ u (Fin.last L) = a},
    (Set.to_countable _).measurableSet, ?_⟩
  ext ω; simp only [avoidVisit, Set.mem_preimage, Set.mem_ofPred_eq, Fin.last]
  exact ⟨fun ⟨hB, ha⟩ ↦ ⟨fun k hk ↦ hB ⟨k, Nat.lt_succ_of_le hk⟩, ha⟩,
    fun ⟨hB, ha⟩ ↦ ⟨fun i ↦ hB i.1 (Nat.lt_succ_iff.mp i.2), ha⟩⟩

private lemma avoidVisit_measurableSet [Countable V] (B : Set V) (a : V) (L : ℕ) :
    MeasurableSet (avoidVisit B a L) := Filtration.le _ L _ (measurableSet_avoidVisit B a L)

private noncomputable def avoidExpect (κ : Kernel V V) [IsMarkovKernel κ] (B : Set V) (f : V → ℝ)
    (n : ℕ) (z : V) : ℝ :=
  ∫ ω, {ω | ∀ k < n, ω k ∉ B}.indicator (fun w ↦ f (w n)) ω ∂markovChainLaw (Measure.dirac z) κ

private lemma measurableSet_avoidBefore [Countable V] (B : Set V) (n : ℕ) :
    MeasurableSet {ω : ℕ → V | ∀ k < n, ω k ∉ B} := by
  rw [show {ω : ℕ → V | ∀ k < n, ω k ∉ B} = ⋂ j : Fin n, (fun ω : ℕ → V ↦ ω j.1) ⁻¹' Bᶜ by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff]
    exact ⟨fun h i ↦ h i.1 i.2, fun h j hj ↦ h ⟨j, hj⟩⟩]
  exact MeasurableSet.iInter fun _ ↦
    Bᶜ.to_countable.measurableSet.preimage (measurable_pi_apply _)

private lemma avoidExpect_zero (κ : Kernel V V) [IsMarkovKernel κ] (B : Set V) (f : V → ℝ)
    (z : V) : avoidExpect κ B f 0 z = f z := by
  have hae : (fun ω : ℕ → V ↦ {ω | ∀ k < 0, ω k ∉ B}.indicator (fun w ↦ f (w 0)) ω) =ᵐ[
      markovChainLaw (Measure.dirac z) κ] fun _ ↦ f z := by
    filter_upwards [κ.ae_eval_zero_eq_self z] with ω h0
    rw [Set.indicator_of_mem (fun _ hk ↦ absurd hk (Nat.not_lt_zero _)), h0]
  rw [avoidExpect, integral_congr_ae hae, integral_const, probReal_univ, one_smul]

private lemma avoidExpect_succ_of_mem (κ : Kernel V V) [IsMarkovKernel κ] {B : Set V} (f : V → ℝ)
    (n : ℕ) {z : V} (hzB : z ∈ B) : avoidExpect κ B f (n + 1) z = 0 := by
  have hae : (fun ω : ℕ → V ↦ {ω | ∀ k < n + 1, ω k ∉ B}.indicator (fun w ↦ f (w (n + 1))) ω) =ᵐ[
      markovChainLaw (Measure.dirac z) κ] 0 := by
    filter_upwards [κ.ae_eval_zero_eq_self z] with ω h0
    exact Set.indicator_of_notMem
      (fun (hA : ∀ k < n + 1, ω k ∉ B) ↦ hA 0 (Nat.zero_lt_succ n) (h0 ▸ hzB)) _
  rw [avoidExpect, integral_congr_ae hae, Pi.zero_def, integral_zero]

private lemma avoidExpect_succ_of_notMem [Fintype V] (κ : Kernel V V) [IsMarkovKernel κ]
    {B : Set V} (f : V → ℝ) (n : ℕ) {z : V} (hzB : z ∉ B) :
    avoidExpect κ B f (n + 1) z = ∑ y : V, (κ z).real {y} * avoidExpect κ B f n y := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨zmax, hM⟩ := Finite.exists_max fun y : V ↦ |f y|
  let fn : (ℕ → V) → ℝ := {ω | ∀ k < n, ω k ∉ B}.indicator (fun w ↦ f (w n))
  have hmeas : Measurable fn :=
    ((measurable_of_countable f).comp (measurable_pi_apply n)).indicator
      (measurableSet_avoidBefore B n)
  have hint : ∀ μ : Measure (ℕ → V), IsProbabilityMeasure μ → Integrable fn μ := fun μ _ ↦
    Integrable.of_bound hmeas.aestronglyMeasurable |f zmax|
      (Filter.Eventually.of_forall fun w ↦ by
        dsimp only [fn]; by_cases hw : ∀ k < n, w k ∉ B
        · rw [Set.indicator_of_mem hw, Real.norm_eq_abs]; exact hM (w n)
        · rw [Set.indicator_of_notMem hw, norm_zero]; exact abs_nonneg _)
  have hae : (fun ω ↦ {ω | ∀ k < n + 1, ω k ∉ B}.indicator (fun w ↦ f (w (n + 1))) ω) =ᵐ[
      markovChainLaw (Measure.dirac z) κ] (fun ω ↦ fn ((shift V)^[1] ω)) := by
    filter_upwards [κ.ae_eval_zero_eq_self z] with ω h0
    have hiff : (∀ k < n + 1, ω k ∉ B) ↔ ∀ k < n, shift V ω k ∉ B :=
      ⟨fun h k hk ↦ h (k + 1) (Nat.add_lt_add_right hk 1), fun h k hk ↦ by
        cases k with
        | zero => exact h0.symm ▸ hzB
        | succ j => exact h j (Nat.lt_of_succ_lt_succ hk)⟩
    dsimp only [fn]; rw [Function.iterate_one]
    by_cases hw : ∀ k < n, shift V ω k ∉ B
    · rw [Set.indicator_of_mem (hiff.mpr hw), Set.indicator_of_mem hw, shift_apply, Nat.add_comm]
    · rw [Set.indicator_of_notMem (mt hiff.mp hw), Set.indicator_of_notMem hw]
  rw [avoidExpect, integral_congr_ae hae,
    ← integral_map (measurable_shift_iterate 1).aemeasurable
      (hint _ (by rw [Measure.markovChainLaw_map_shift_iterate]; infer_instance)).1,
    Measure.markovChainLaw_map_shift_iterate, pow_one, Measure.dirac_bind κ.measurable,
    Measure.markovChainLaw_eq_comp,
    Measure.integral_bind κ.markovChainKernel.measurable.aemeasurable
      (hint _ (by rw [← Measure.markovChainLaw_eq_comp]; infer_instance)),
    integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun y _ ↦ by
    rw [smul_eq_mul, Kernel.markovChainKernel_apply, avoidExpect]

private lemma avoidVisit_real_eq_avoidExpect [Countable V] (κ : Kernel V V) [IsMarkovKernel κ]
    {B : Set V} {a : V} (haB : a ∉ B) (L : ℕ) (z : V) :
    (markovChainLaw (Measure.dirac z) κ).real (avoidVisit B a L) =
      avoidExpect κ B (fun y ↦ @ite ℝ (y = a) (Classical.propDecidable _) 1 0) L z := by
  have hind : ({ω : ℕ → V | ∀ k < L, ω k ∉ B}.indicator
      (fun w ↦ @ite ℝ (w L = a) (Classical.propDecidable _) 1 0)) =
      (avoidVisit B a L).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; by_cases hω : ω ∈ avoidVisit B a L
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (fun k hk ↦ hω.1 k hk.le),
        ite_eq_left hω.2]
    · rw [Set.indicator_of_notMem hω]
      by_cases hA : ∀ k < L, ω k ∉ B
      · rw [Set.indicator_of_mem hA]
        refine ite_eq_right fun hLa ↦ hω ⟨fun k hk ↦ ?_, hLa⟩
        exact (lt_or_eq_of_le hk).elim (hA k) fun h ↦ h ▸ hLa.symm ▸ haB
      · exact Set.indicator_of_notMem hA _
  rw [avoidExpect, hind, integral_indicator_const _ (avoidVisit_measurableSet B a L),
    smul_eq_mul, mul_one]

private lemma hasSum_avoidVisit_eq_inv_escape [Finite V] (κ : Kernel V V) [IsMarkovKernel κ]
    {B : Set V} {a : V} (haB : a ∉ B)
    (hhit : ∀ x, markovChainLaw (Measure.dirac x) κ
      {ω | hittingAfter (fun k ω ↦ ω k) B 0 ω ≠ ⊤} = 1)
    (hesc : 0 < (markovChainLaw (Measure.dirac a) κ).real
      {ω | hittingAfter (fun k ω ↦ ω k) B 0 ω < hittingAfter (fun k ω ↦ ω k) {a} 1 ω}) :
    HasSum (fun L : ℕ ↦ (markovChainLaw (Measure.dirac a) κ).real (avoidVisit B a L))
      ((markovChainLaw (Measure.dirac a) κ).real
        {ω | hittingAfter (fun k ω ↦ ω k) B 0 ω < hittingAfter (fun k ω ↦ ω k) {a} 1 ω})⁻¹ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  set esc := (markovChainLaw (Measure.dirac a) κ).real
    {ω | hittingAfter (fun k ω ↦ ω k) B 0 ω < hittingAfter (fun k ω ↦ ω k) {a} 1 ω}
  let u : V → ℝ := fun x ↦ κ.hitBeforeProb {a} B x / esc
  let δ : V → ℝ := fun y ↦ @ite ℝ (y = a) (Classical.propDecidable _) 1 0
  have hhitAB : ∀ x, markovChainLaw (Measure.dirac x) κ
      {ω | hittingAfter (fun k ω ↦ ω k) ({a} ∪ B) 0 ω ≠ ⊤} = 1 := fun x ↦
    le_antisymm prob_le_one ((hhit x).symm.le.trans (measure_mono fun ω hω ↦
      ne_top_of_le_ne_top hω (hittingAfter_apply_anti _ 0 ω Set.subset_union_right)))
  have hpoiss : ∀ z ∉ B, u z = δ z + ∑ y : V, (κ z).real {y} * u y := fun z hzB ↦ by
    rw [show ∑ y : V, (κ z).real {y} * u y =
      (∑ y : V, (κ z).real {y} * κ.hitBeforeProb {a} B y) / esc by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [u, mul_div_assoc]]
    by_cases hza : z = a
    · subst hza
      have ha1 := κ.hitBeforeProb_of_mem_left (measurableSet_singleton z)
        B.to_countable.measurableSet (Set.mem_singleton z) hzB
      have he := one_sub_sum_hitBeforeProb_eq_escape κ hzB hhitAB
      simp only [u, δ, ha1, ↓reduceIte]; field_simp [hesc.ne']; linarith
    · have hharm : κ.hitBeforeProb {a} B z = ∑ y : V, (κ z).real {y} * κ.hitBeforeProb {a} B y := by
        rw [κ.hitBeforeProb_eq_integral (measurableSet_singleton a) B.to_countable.measurableSet
          (by simp [hza, hzB]), integral_fintype Integrable.of_finite]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_eq_mul]
      simp [u, δ, hza, hharm]
  have htel : ∀ n z, u z = (∑ L ∈ Finset.range n, avoidExpect κ B δ L z) + avoidExpect κ B u n z :=
    fun n ↦ by
      induction n with
      | zero => intro z; simp [avoidExpect_zero]
      | succ n ih =>
        intro z; by_cases hzB : z ∈ B
        · have hδ0 : ∀ L, avoidExpect κ B δ L z = 0 := fun L ↦ by
            cases L with
            | zero => rw [avoidExpect_zero]; exact ite_eq_right fun (hza : z = a) ↦ haB (hza ▸ hzB)
            | succ k => exact avoidExpect_succ_of_mem κ δ k hzB
          simp [u, κ.hitBeforeProb_of_mem_right B.to_countable.measurableSet hzB, hδ0,
            avoidExpect_succ_of_mem κ u n hzB]
        · rw [Finset.sum_range_succ', avoidExpect_zero, avoidExpect_succ_of_notMem κ u n hzB]
          simp_rw [avoidExpect_succ_of_notMem κ δ _ hzB]
          rw [Finset.sum_comm, add_right_comm, ← Finset.sum_add_distrib,
            show (∑ y : V, ((∑ j ∈ Finset.range n, (κ z).real {y} * avoidExpect κ B δ j y) +
                (κ z).real {y} * avoidExpect κ B u n y)) = ∑ y : V, (κ z).real {y} * u y from
              Finset.sum_congr rfl fun y _ ↦ by rw [← Finset.mul_sum, ← mul_add, ← ih y],
            add_comm]
          exact hpoiss z hzB
  have : Nonempty V := ⟨a⟩
  obtain ⟨zmax, hM⟩ := Finite.exists_max fun y : V ↦ |u y|
  set M := |u zmax|
  have hua : u a = esc⁻¹ := by
    simp [u, κ.hitBeforeProb_of_mem_left (measurableSet_singleton a) B.to_countable.measurableSet
      (Set.mem_singleton a) haB, one_div]
  rw [show (fun L : ℕ ↦ (markovChainLaw (Measure.dirac a) κ).real (avoidVisit B a L)) =
      fun L ↦ avoidExpect κ B δ L a from funext fun L ↦ avoidVisit_real_eq_avoidExpect κ haB L a,
    ← hua, hasSum_iff_tendsto_nat_of_nonneg fun L ↦ by
      rw [← avoidVisit_real_eq_avoidExpect κ haB L a]; exact measureReal_nonneg,
    show (fun n : ℕ ↦ ∑ L ∈ Finset.range n, avoidExpect κ B δ L a) =
      fun n ↦ u a - avoidExpect κ B u n a from funext fun n ↦ by linarith [htel n a]]
  have hrem0 : Filter.Tendsto (fun n ↦ avoidExpect κ B u n a) Filter.atTop (nhds 0) := by
    let A : ℕ → Set (ℕ → V) := fun n ↦ {ω | ∀ k < n, ω k ∉ B}
    have hAm : ∀ n, MeasurableSet (A n) := measurableSet_avoidBefore B
    have hnull : markovChainLaw (Measure.dirac a) κ (⋂ n : ℕ, A n) = 0 := by
      rw [show (⋂ n : ℕ, A n) = {ω | hittingAfter (fun k ω ↦ ω k) B 0 ω ≠ ⊤}ᶜ by
        ext ω; simp only [A, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_compl_iff, not_not,
          hittingAfter_eq_top_iff]
        exact ⟨fun h j _ ↦ h (j + 1) j (Nat.lt_succ_self j), fun h _ k _ ↦ h k (Nat.zero_le k)⟩]
      exact (prob_compl_eq_zero_iff (((measurableSet_singleton (⊤ : WithTop ℕ)).compl).preimage
        (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
          B.to_countable.measurableSet).measurable')).mpr (hhit a)
    have htend : Filter.Tendsto (fun n ↦ (markovChainLaw (Measure.dirac a) κ).real (A n))
        Filter.atTop (nhds 0) := by
      have ht := tendsto_measure_iInter_atTop (fun n ↦ (hAm n).nullMeasurableSet)
        (fun _ _ hmn _ hω k hk ↦ hω k (lt_of_lt_of_le hk hmn))
        ⟨0, measure_ne_top (markovChainLaw (Measure.dirac a) κ) _⟩
      rw [hnull] at ht
      simpa [Measure.real, Function.comp_def] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    refine squeeze_zero_norm (fun n ↦ ?_) (by simpa [mul_zero] using htend.const_mul M)
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ norm_nonneg _) ((integrable_const M).indicator (hAm n))
      (ae_of_all _ fun ω ↦ ?_)).trans ?_)
    · dsimp only; by_cases hω : ω ∈ A n
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, Real.norm_eq_abs]; exact hM _
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, norm_zero]
    · rw [integral_indicator_const _ (hAm n), smul_eq_mul, mul_comm]
  simpa using tendsto_const_nhds.sub hrem0

private lemma avoidVisit_step_shift_prob_real [Countable V] (κ : Kernel V V) [IsMarkovKernel κ]
    {B : Set V} (a v : V) (L : ℕ) {E : Set (ℕ → V)} (hEm : MeasurableSet E) (x : V) :
    (markovChainLaw (Measure.dirac x) κ).real
        {ω | ω ∈ avoidVisit B a L ∧ ω (L + 1) = v ∧ (shift V)^[L + 1] ω ∈ E} =
      (markovChainLaw (Measure.dirac x) κ).real (avoidVisit B a L) *
        (κ a).real {v} * (markovChainLaw (Measure.dirac v) κ).real E := by
  let H_set : Set (Fin (L + 2) → V) :=
    {w | (∀ i : Fin (L + 1), w (Fin.castSucc i) ∉ B) ∧
      w (Fin.castSucc (Fin.last L)) = a ∧ w (Fin.last (L + 1)) = v}
  let pre : (ℕ → V) → (Fin (L + 2) → V) := fun ω i ↦ ω i.1
  have hpre_eq : pre ⁻¹' H_set = avoidVisit B a L ∩ (fun ω ↦ ω (L + 1)) ⁻¹' {v} := by
    ext ω; simp only [pre, H_set, avoidVisit, Set.mem_preimage, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.val_castSucc, Fin.val_last]
    exact ⟨fun ⟨hB, ha, hv⟩ ↦ ⟨⟨fun k hk ↦ hB ⟨k, Nat.lt_succ_of_le hk⟩, ha⟩, hv⟩,
      fun ⟨⟨hB, ha⟩, hv⟩ ↦ ⟨fun i ↦ hB i.1 (Nat.lt_succ_iff.mp i.2), ha, hv⟩⟩
  set P := markovChainLaw (Measure.dirac x) κ
  have hmap_v : ((P.restrict (pre ⁻¹' H_set)).map fun ω ↦ ω (L + 1)) =
      P (pre ⁻¹' H_set) • Measure.dirac v := by
    ext S hSm
    rw [Measure.map_apply (measurable_pi_apply (L + 1)) hSm, smul_apply, smul_eq_mul,
      Measure.dirac_apply' v hSm, Measure.restrict_apply ((measurable_pi_apply (L + 1)) hSm)]
    by_cases hvS : v ∈ S
    · rw [Set.indicator_of_mem hvS, Pi.one_apply, mul_one]
      refine congrArg P (Set.ext fun ω ↦ ?_)
      rw [hpre_eq]; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨And.right, fun h ↦ ⟨h.2.symm ▸ hvS, h⟩⟩
    · rw [Set.indicator_of_notMem hvS, mul_zero, show (fun ω : ℕ → V ↦ ω (L + 1)) ⁻¹' S ∩
          pre ⁻¹' H_set = ∅ by
        rw [hpre_eq]; ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false]; rintro ⟨hS, _, rfl⟩; exact hvS hS, measure_empty]
  have hfull_enn : P {ω | ω ∈ avoidVisit B a L ∧ ω (L + 1) = v ∧ (shift V)^[L + 1] ω ∈ E} =
      P (pre ⁻¹' H_set) * markovChainLaw (Measure.dirac v) κ E := by
    rw [show {ω | ω ∈ avoidVisit B a L ∧ ω (L + 1) = v ∧ (shift V)^[L + 1] ω ∈ E} =
        (shift V)^[L + 1] ⁻¹' E ∩ (pre ⁻¹' H_set) by
          rw [hpre_eq]; ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
          tauto,
      ← Measure.restrict_apply (hEm.preimage (measurable_shift_iterate (L + 1))),
      ← Measure.map_apply (measurable_shift_iterate (L + 1)) hEm,
      Measure.markovChainLaw_restrict_map_shift_iterate (Measure.dirac x) κ (L + 1)
        (Set.to_countable H_set).measurableSet,
      hmap_v, Measure.markovChainLaw_eq_comp, Measure.bind_apply hEm (Kernel.aemeasurable _),
      lintegral_smul_measure, lintegral_dirac' v (Kernel.measurable_coe _ hEm),
      Kernel.markovChainKernel_apply, smul_eq_mul]
  have hstep_enn : P (pre ⁻¹' H_set) = P (avoidVisit B a L) * κ a {v} := by
    rw [hpre_eq, Measure.markovChainLaw_inter_preimage_eval_succ (Measure.dirac x) κ L
        (measurableSet_avoidVisit B a L) (measurableSet_singleton v),
      setLIntegral_congr_fun (avoidVisit_measurableSet B a L) (fun _ hω ↦ by rw [hω.2]),
      setLIntegral_const, mul_comm]
  rw [Measure.real, hfull_enn, hstep_enn, ENNReal.toReal_mul, ENNReal.toReal_mul]; rfl

private def lerwAvoidEvent {S : Type*} [DecidableEq S] (B : Set S) (F : S) (l : List S) :
    Set (ℕ → S) :=
  {ω | ∃ m : ℕ, ω m = F ∧ (∀ k < m, ω k ≠ F) ∧ (∀ k ≤ m, ω k ∉ B) ∧
    ((List.range (m + 1)).map ω).loopErase = l}

private lemma measurableSet_lerwAvoidEvent [Countable V] [DecidableEq V] (B : Set V) (F : V)
    (l : List V) : MeasurableSet (lerwAvoidEvent B F l) := by
  rw [show lerwAvoidEvent B F l =
      ⋃ m : ℕ, (fun (ω : ℕ → V) (i : Fin (m + 1)) ↦ ω i.1) ⁻¹'
        {w : Fin (m + 1) → V | w (Fin.last m) = F ∧ (∀ i : Fin m, w i.castSucc ≠ F) ∧
          (∀ i : Fin (m + 1), w i ∉ B) ∧ ((List.finRange (m + 1)).map w).loopErase = l} by
    ext ω; simp only [lerwAvoidEvent, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage,
      Fin.val_last, Fin.val_castSucc]
    refine exists_congr fun m ↦ ?_
    rw [show (List.finRange (m + 1)).map (fun i : Fin (m + 1) ↦ ω i.1) =
        (List.range (m + 1)).map ω by rw [← List.map_coe_finRange_eq_range, List.map_map]; rfl]
    exact ⟨fun ⟨hm, hlt, hB, hl⟩ ↦ ⟨hm, fun i ↦ hlt i.1 i.2,
        fun i ↦ hB i.1 (Nat.lt_succ_iff.mp i.2), hl⟩,
      fun ⟨hm, hlt, hB, hl⟩ ↦ ⟨hm, fun k hk ↦ hlt ⟨k, hk⟩,
        fun k hk ↦ hB ⟨k, Nat.lt_succ_of_le hk⟩, hl⟩⟩]
  exact MeasurableSet.iUnion fun m ↦ (Set.to_countable _).measurableSet.preimage
    (Measurable.of_eval fun i : Fin (m + 1) ↦ measurable_pi_apply i.1)

private lemma lerwAvoidEvent_cons_decompose {S : Type*} [DecidableEq S] {u F : S} (v : S)
    (huF : u ≠ F) (B : Set S) (r : List S) {ω : ℕ → S} (h0 : ω 0 = u) :
    ω ∈ lerwAvoidEvent B F (u :: v :: r) ↔
      ∃ L : ℕ, ω ∈ avoidVisit (insert F B) u L ∧ ω (L + 1) = v ∧
        (shift S)^[L + 1] ω ∈ lerwAvoidEvent (insert u B) F (v :: r) := by
  simp only [lerwAvoidEvent, avoidVisit, Set.mem_ofPred_eq]
  refine ⟨fun ⟨m, hmF, hltF, hnoB, hfold⟩ ↦ ?_,
    fun ⟨L, ⟨hnoFB, hLu⟩, hLv, m', hm'F, hlt'F, hnoB', hfold'⟩ ↦ ?_⟩
  · obtain ⟨L, hLm, hLu, hLv, hnoU, hfold'⟩ :=
      (loopErase_range_cons_iff h0 (hmF.symm ▸ huF.symm)).mp hfold
    refine ⟨L, ⟨fun k hk ↦ ?_, hLu⟩, hLv, m - (L + 1), ?_, ?_, ?_, hfold'⟩
    · rintro (rfl | hkB)
      · exact hltF k (lt_of_le_of_lt hk hLm) rfl
      · exact hnoB k (le_trans hk hLm.le) hkB
    · rw [shift_iterate_apply, show m - (L + 1) + (L + 1) = m by omega]; exact hmF
    · intro k hk; rw [shift_iterate_apply]; exact hltF (k + (L + 1)) (by omega)
    · intro k hk; rw [shift_iterate_apply]
      exact fun h ↦ h.elim (hnoU (k + (L + 1)) (by omega) (by omega))
        (hnoB (k + (L + 1)) (by omega))
  · refine ⟨L + 1 + m', by simpa [shift_iterate_apply, Nat.add_comm] using hm'F, ?_, ?_, ?_⟩
    · intro k hk; by_cases hkL : k ≤ L
      · exact fun hF ↦ hnoFB k hkL (hF ▸ Set.mem_insert F B)
      · have := hlt'F (k - (L + 1)) (by omega)
        rwa [shift_iterate_apply, show k - (L + 1) + (L + 1) = k by omega] at this
    · intro k hk; by_cases hkL : k ≤ L
      · exact fun hkB ↦ hnoFB k hkL (Set.mem_insert_of_mem F hkB)
      · have := hnoB' (k - (L + 1)) (by omega)
        rw [shift_iterate_apply, show k - (L + 1) + (L + 1) = k by omega] at this
        exact fun hkB ↦ this (Set.mem_insert_of_mem u hkB)
    · refine (loopErase_range_cons_iff h0 ?_).mpr ⟨L, by omega, hLu, hLv, ?_,
        by simpa [show L + 1 + m' - (L + 1) = m' by omega] using hfold'⟩
      · have hF : ω (L + 1 + m') = F := by simpa [shift_iterate_apply, Nat.add_comm] using hm'F
        exact hF.symm ▸ huF.symm
      · intro k hkL hkm; have := hnoB' (k - (L + 1)) (by omega)
        rw [shift_iterate_apply, show k - (L + 1) + (L + 1) = k by omega] at this
        exact fun hku ↦ this (hku ▸ Set.mem_insert u B)

private lemma lerwAvoidEvent_prob_eq_det_ratio [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {u F : V} {p : G.Walk u F}
    (hp : p.IsPath) {B : Set V} [DecidablePred (· ∈ B)] (hdisj : Disjoint {x | x ∈ p.support} B) :
    let κ := conductanceKernel (G.weightedConductance w)
    (markovChainLaw (Measure.dirac u) κ).real (lerwAvoidEvent B F p.support) =
      (∏ e ∈ p.edges.toFinset, w e) *
        (G.groundedLapMatrix w ({x | x ∈ p.support} ∪ B)).det /
        (G.groundedLapMatrix w (insert F B)).det := by
  intro κ
  induction p generalizing B with
  | @nil a =>
    have haB : a ∉ B := Set.disjoint_left.mp hdisj (by simp)
    have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac a) κ, ω ∈ lerwAvoidEvent B a [a] := by
      filter_upwards [κ.ae_eval_zero_eq_self a] with ω h0
      exact ⟨0, h0, fun _ hk ↦ absurd hk (Nat.not_lt_zero _),
        fun k hk ↦ by rw [Nat.le_zero.mp hk, h0]; exact haB, by simp [h0]⟩
    have hprob1 : (markovChainLaw (Measure.dirac a) κ).real (lerwAvoidEvent B a [a]) = 1 := by
      simp [Measure.real, (prob_compl_eq_zero_iff (measurableSet_lerwAvoidEvent B a [a])).mp
        (ae_iff.mp hae)]
    have hdet_pos := det_groundedLapMatrix_pos hG hw ⟨a, Set.mem_insert a B⟩
    rw [groundedLapMatrix_det_congr G w
        (by ext x; simp : ({x : V | x ∈ (Walk.nil : G.Walk a a).support} ∪ B) = insert a B),
      Walk.support_nil, hprob1, Walk.edges_nil, List.toFinset_nil, Finset.prod_empty, one_mul,
      div_self hdet_pos.ne']
  | @cons u v F huv q ih =>
    have hu_not_q : u ∉ q.support := ((Walk.cons_isPath_iff huv q).mp hp).2
    have huF : u ≠ F := fun h ↦ hu_not_q (h ▸ q.end_mem_support)
    have huFB : u ∉ insert F B := fun h ↦
      (Set.mem_insert_iff.mp h).elim huF (Set.disjoint_left.mp hdisj (by simp))
    have hdisj_q : Disjoint {x | x ∈ q.support} (insert u B) :=
      Set.disjoint_left.mpr fun x hxq hx ↦ (Set.mem_insert_iff.mp hx).elim
        (fun hxu ↦ hu_not_q (hxu ▸ hxq)) (Set.disjoint_left.mp hdisj (List.mem_cons_of_mem u hxq))
    let E_L : ℕ → Set (ℕ → V) := fun L ↦
      {ω | ω ∈ avoidVisit (insert F B) u L ∧ ω (L + 1) = v ∧
        (shift V)^[L + 1] ω ∈ lerwAvoidEvent (insert u B) F q.support}
    have hdisj_pair : ∀ {L₁ L₂ : ℕ}, L₁ < L₂ → Disjoint (E_L L₁) (E_L L₂) := fun {L₁ L₂} hlt ↦
      Set.disjoint_left.mpr fun ω h₁ h₂ ↦ by
        obtain ⟨m, hmF, _, hB', _⟩ := h₁.2.2
        have hle : L₂ - (L₁ + 1) ≤ m := by
          by_contra! hgt'
          have hF : ω (L₁ + 1 + m) = F := by simpa [shift_iterate_apply, Nat.add_comm] using hmF
          exact h₂.1.1 (L₁ + 1 + m) (by omega) (hF ▸ Set.mem_insert F B)
        exact hB' (L₂ - (L₁ + 1)) hle (by
          rw [show ((shift V)^[L₁ + 1] ω) (L₂ - (L₁ + 1)) = ω L₂ by
            rw [shift_iterate_apply]; congr 1; omega, h₂.1.2]
          exact Set.mem_insert u B)
    have hdisj_E : Pairwise fun L₁ L₂ ↦ Disjoint (E_L L₁) (E_L L₂) := fun L₁ L₂ hne ↦
      (lt_or_gt_of_ne hne).elim hdisj_pair fun hgt ↦ (hdisj_pair hgt).symm
    have hEm : ∀ L, MeasurableSet (E_L L) := fun L ↦
      (avoidVisit_measurableSet (insert F B) u L).inter
        (((measurableSet_singleton v).preimage (measurable_pi_apply (L + 1))).inter
          ((measurableSet_lerwAvoidEvent (insert u B) F q.support).preimage
            (measurable_shift_iterate (L + 1))))
    have hae_union : lerwAvoidEvent B F (Walk.cons huv q).support =ᵐ[
        markovChainLaw (Measure.dirac u) κ] (⋃ L : ℕ, E_L L) := by
      filter_upwards [κ.ae_eval_zero_eq_self u] with ω h0
      have hr : q.support = v :: q.support.tail := by cases q <;> rfl
      have hdecomp := lerwAvoidEvent_cons_decompose v huF B q.support.tail h0
      rw [← hr] at hdecomp; rw [Walk.support_cons, hdecomp, Set.mem_iUnion]; rfl
    have hsum_real : HasSum (fun L : ℕ ↦ (markovChainLaw (Measure.dirac u) κ).real (E_L L))
        ((markovChainLaw (Measure.dirac u) κ).real
          (lerwAvoidEvent B F (Walk.cons huv q).support)) := by
      rw [measureReal_congr hae_union, Measure.real, measure_iUnion hdisj_E hEm,
        ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top (markovChainLaw (Measure.dirac u) κ) _)]
      refine ENNReal.hasSum_toReal ?_
      rw [← measure_iUnion hdisj_E hEm]; exact measure_ne_top (markovChainLaw (Measure.dirac u) κ) _
    have hpos_esc := vertexConductance_mul_escape_pos hG hw ⟨F, Set.mem_insert F B⟩ huFB
    have hdeg_pos : 0 < vertexConductance (G.weightedConductance w) u := by
      have hle := le_vertexConductance (G.weightedConductance w) u v
      rw [weightedConductance_of_adj huv,
        Real.coe_toNNReal _ (hw _ (G.mem_edgeSet.mpr huv)).le] at hle
      linarith [hw _ (G.mem_edgeSet.mpr huv)]
    let esc := (markovChainLaw (Measure.dirac u) (conductanceKernel (G.weightedConductance w))).real
      {ω | hittingAfter (fun k ω ↦ ω k) (insert F B) 0 ω < hittingAfter (fun k ω ↦ ω k) {u} 1 ω}
    have hesc_pos : 0 < esc := by dsimp only [esc]; nlinarith
    have hprob_eq : (markovChainLaw (Measure.dirac u) κ).real
          (lerwAvoidEvent B F (Walk.cons huv q).support) =
        esc⁻¹ * (κ u).real {v} *
          (markovChainLaw (Measure.dirac v) κ).real (lerwAvoidEvent (insert u B) F q.support) := by
      have h2 := ((hasSum_avoidVisit_eq_inv_escape κ huFB
        (fun x ↦ hittingAfter_ne_top_weightedConductance hG hw ⟨F, Set.mem_insert F B⟩ x)
        hesc_pos).mul_right ((κ u).real {v})).mul_right
        ((markovChainLaw (Measure.dirac v) κ).real (lerwAvoidEvent (insert u B) F q.support))
      have hfn_eq : (fun L : ℕ ↦
            (markovChainLaw (Measure.dirac u) κ).real (avoidVisit (insert F B) u L) *
              (κ u).real {v} *
              (markovChainLaw (Measure.dirac v) κ).real
                (lerwAvoidEvent (insert u B) F q.support)) =
          fun L : ℕ ↦ (markovChainLaw (Measure.dirac u) κ).real (E_L L) :=
        funext fun L ↦ (avoidVisit_step_shift_prob_real κ u v L
          (measurableSet_lerwAvoidEvent (insert u B) F q.support) u).symm
      rw [hfn_eq] at h2
      exact hsum_real.unique h2
    have hstep_w : (κ u).real {v} = w s(u, v) / vertexConductance (G.weightedConductance w) u := by
      rw [conductanceKernel_real_singleton_of_pos hdeg_pos, weightedConductance_of_adj huv,
        Real.coe_toNNReal _ (hw _ (G.mem_edgeSet.mpr huv)).le]
    have hfac : (G.groundedLapMatrix w (insert F B)).det =
        vertexConductance (G.weightedConductance w) u * esc *
          (G.groundedLapMatrix w (insert u (insert F B))).det :=
      det_groundedLapMatrix_insert hG hw ⟨F, Set.mem_insert F B⟩ huFB
    have hdet2_pos := det_groundedLapMatrix_pos hG hw
      ⟨F, Set.mem_insert_of_mem u (Set.mem_insert F B)⟩
    rw [hprob_eq, ih hp.of_cons hdisj_q, hstep_w,
      show (∏ e ∈ (Walk.cons huv q).edges.toFinset, w e) = w s(u, v) * ∏ e ∈ q.edges.toFinset, w e
        by rw [Walk.edges_cons, List.toFinset_cons, Finset.prod_insert fun h ↦
          hu_not_q (Walk.fst_mem_support_of_mem_edges q (List.mem_toFinset.mp h))],
      groundedLapMatrix_det_congr G w (by ext x; simp [or_left_comm, or_comm] :
        ({x : V | x ∈ q.support} ∪ insert u B) = ({x : V | x ∈ (Walk.cons huv q).support} ∪ B)),
      ← groundedLapMatrix_det_congr G w (Set.insert_comm u F B), hfac]
    field_simp [hdeg_pos.ne', hesc_pos.ne', hdet2_pos.ne']

private lemma loopErasedTrajectory_eq_iff_lerwAvoidEvent {S : Type*} [DecidableEq S]
    {G : SimpleGraph S} {N F : S} (p : G.Walk N F) (ω : ℕ → S) :
    loopErasedTrajectory F ω = p.support ↔ ω ∈ lerwAvoidEvent ∅ F p.support := by
  simp only [lerwAvoidEvent, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun ⟨m, hmF, hltF, _, hfold⟩ ↦ ?_⟩
  · have hne : hittingAfter (fun k ω ↦ ω k) {F} 0 ω ≠ ⊤ := fun htop ↦
      p.support_ne_nil ((loopErasedTrajectory_of_eq_top htop).symm.trans h).symm
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
    have hmF : ω m = F := by
      have := hittingAfter_mem_set_of_ne_top hne; rwa [← hm, Set.mem_singleton_iff] at this
    refine ⟨m, hmF, fun k hk hF ↦ ?_, fun _ _ ↦ Set.notMem_empty _, by
      rw [loopErasedTrajectory_of_eq_coe hm.symm] at h; exact h⟩
    have hle : hittingAfter (fun j w ↦ w j) {F} 0 ω ≤ (k : WithTop ℕ) :=
      hittingAfter_le_of_mem (Nat.zero_le k) (Set.mem_singleton_iff.mpr hF)
    rw [← hm] at hle; exact not_lt_of_ge (WithTop.coe_le_coe.mp hle) hk
  · have hle : hittingAfter (fun k ω ↦ ω k) {F} 0 ω ≤ (m : WithTop ℕ) :=
      hittingAfter_le_of_mem (Nat.zero_le m) (Set.mem_singleton_iff.mpr hmF)
    have hne : hittingAfter (fun k ω ↦ ω k) {F} 0 ω ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top hle
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
    have hkF : ω k = F := by
      have := hittingAfter_mem_set_of_ne_top hne; rwa [← hk, Set.mem_singleton_iff] at this
    have hkm : k = m := le_antisymm (WithTop.coe_le_coe.mp (hk ▸ hle))
      (not_lt.mp fun h ↦ hltF k h hkF)
    rw [loopErasedTrajectory_of_eq_coe (hkm ▸ hk.symm)]; exact hfold

/-- **Wilson's algorithm single-path marginal law**: on a finite connected simple graph `G` with
positive edge weights `w`, the chronological loop-erased trajectory
`ProbabilityTheory.loopErasedTrajectory F ω` of the conductance random walk started at `N` and
stopped at `{F}` equals `p.support` for a simple path `p : G.Walk N F` (`p.IsPath`) with probability
`G.wustPathProb w p`. -/
theorem markovChainLaw_loopErasedTrajectory_eq_wustPathProb [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e)
    {N F : V} {p : G.Walk N F} (hp : p.IsPath) :
    (markovChainLaw (Measure.dirac N) (conductanceKernel (G.weightedConductance w))).real
        {ω | loopErasedTrajectory F ω = p.support} = G.wustPathProb w p := by
  rw [show ({ω : ℕ → V | loopErasedTrajectory F ω = p.support} : Set (ℕ → V)) =
        lerwAvoidEvent ∅ F p.support from Set.ext (loopErasedTrajectory_eq_iff_lerwAvoidEvent p),
    lerwAvoidEvent_prob_eq_det_ratio hG hw hp (Set.disjoint_empty _),
    groundedLapMatrix_det_congr G w (Set.union_empty _),
    groundedLapMatrix_det_congr G w (by ext x; simp : insert F (∅ : Set V) = {F}),
    det_groundedLapMatrix_path G w hp, det_groundedLapMatrix_singleton, wustPathProb_def]

/-- **LERW--WUST marginal path-edge equivalence:** on a finite connected simple graph `G` with
positive edge weights `w`, the probability under `ℙ_N` that an edge `e : Sym2 V` belongs to
`ProbabilityTheory.loopErasedEdges F ω` equals `G.wustPathEdgeProb w N F e`. -/
theorem markovChainLaw_mem_loopErasedEdges_eq_wustPathEdgeProb [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e)
    (N F : V) (e : Sym2 V) :
    (markovChainLaw (Measure.dirac N) (conductanceKernel (G.weightedConductance w))).real
        {ω | e ∈ loopErasedEdges F ω} = G.wustPathEdgeProb w N F e := by
  classical
  let κ := conductanceKernel (G.weightedConductance w)
  let P := markovChainLaw (Measure.dirac N) κ
  by_cases hnt : Nontrivial V
  · have hae_step : ∀ᵐ ω ∂P, ∀ k : ℕ, G.Adj (ω k) (ω (k + 1)) := ae_all_iff.mpr fun k ↦ by
      have hbad0 : P {ω | ¬ G.Adj (ω k) (ω (k + 1))} = 0 := by
        refine measure_mono_null (fun ω hω ↦ Set.mem_iUnion.mpr ⟨ω k, Set.mem_iUnion.mpr
          ⟨ω (k + 1), Set.mem_iUnion.mpr ⟨hω, rfl, rfl⟩⟩⟩ :
          {ω : ℕ → V | ¬ G.Adj (ω k) (ω (k + 1))} ⊆
            ⋃ x : V, ⋃ y ∈ ({y : V | ¬ G.Adj x y} : Set V),
              {ω : ℕ → V | ω k = x ∧ ω (k + 1) = y})
          (measure_iUnion_null fun x ↦ measure_iUnion_null fun y ↦ measure_iUnion_null fun hxy ↦ ?_)
        have hm : MeasurableSet[Filtration.piLE k] {ω : ℕ → V | ω k = x} := by
          rw [Filtration.piLE_eq_comap_prefix]
          exact ⟨{u : Fin (k + 1) → V | u (Fin.last k) = x}, (Set.to_countable _).measurableSet,
            by ext ω; simp [Fin.last]⟩
        obtain ⟨z, hzx⟩ := exists_ne x
        have hdeg : 0 < vertexConductance (G.weightedConductance w) x := by
          obtain ⟨q⟩ := hG.preconnected x z
          cases q with
          | nil => exact absurd rfl hzx.symm
          | @cons _ b _ hxb _ =>
            have hle := le_vertexConductance (G.weightedConductance w) x b
            rw [weightedConductance_of_adj hxb,
              Real.coe_toNNReal _ (hw _ (G.mem_edgeSet.mpr hxb)).le] at hle
            linarith [hw _ (G.mem_edgeSet.mpr hxb)]
        rw [show {ω : ℕ → V | ω k = x ∧ ω (k + 1) = y} =
            {ω | ω k = x} ∩ (fun ω ↦ ω (k + 1)) ⁻¹' {y} from rfl,
          Measure.markovChainLaw_inter_preimage_eval_succ (Measure.dirac N) κ k hm
            (measurableSet_singleton y),
          setLIntegral_congr_fun (Filtration.le _ k _ hm) (fun _ hω ↦ by rw [hω]),
          setLIntegral_const, conductanceKernel_apply_singleton_of_pos hdeg,
          weightedConductance_of_not_adj hxy, NNReal.coe_zero, zero_div, ENNReal.ofReal_zero,
          zero_mul]
      exact ae_iff.mpr (by simpa using hbad0)
    have hhit_ae : ∀ᵐ ω ∂P, hittingAfter (fun k ω ↦ ω k) {F} 0 ω ≠ ⊤ :=
      ae_iff.mpr ((prob_compl_eq_zero_iff
        (((measurableSet_singleton (⊤ : WithTop ℕ)).compl).preimage
          (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
            (measurableSet_singleton F)).measurable')).mpr
        (hittingAfter_ne_top_weightedConductance hG hw (Set.singleton_nonempty F) N))
    let S : Finset (G.Path N F) := Finset.univ.filter fun p : G.Path N F ↦ e ∈ p.1.edges
    have hae_part : ({ω : ℕ → V | e ∈ loopErasedEdges F ω} : Set (ℕ → V)) =ᵐ[P]
        ⋃ p ∈ S, {ω | loopErasedTrajectory F ω = p.1.support} := by
      filter_upwards [κ.ae_eval_zero_eq_self N, hae_step, hhit_ae] with ω h0 hstep hne
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
      obtain ⟨p₀, hp₀, hp₀_supp, hp₀_edges⟩ :=
        exists_isPath_loopErasedEdges h0 hm.symm fun k _ ↦ hstep k
      let q₀ : G.Path N F := ⟨p₀, hp₀⟩
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      refine ⟨fun he ↦ ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hp₀_supp.symm⟩,
        fun ⟨p, hpS, hsupp⟩ ↦ ?_⟩
      · exact p₀.mem_edgeSet.mp (hp₀_edges.symm ▸ he)
      · rw [mem_loopErasedEdges_iff, hsupp, ← Walk.edges_eq_zipWith_support]
        exact (Finset.mem_filter.mp hpS).2
    have hdisj_p : (S : Set (G.Path N F)).PairwiseDisjoint
        (fun p ↦ {ω : ℕ → V | loopErasedTrajectory F ω = p.1.support}) := fun _ _ _ _ hne ↦
      Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (Subtype.ext (Walk.ext_support (h₁.symm.trans h₂)))
    have hmeas_p : ∀ p ∈ S, MeasurableSet {ω : ℕ → V | loopErasedTrajectory F ω = p.1.support} :=
      fun p _ ↦ measurableSet_loopErasedTrajectory_mem F {p.1.support}
    rw [measureReal_congr hae_part, measureReal_biUnion_finset hdisj_p hmeas_p,
      wustPathEdgeProb_eq_sum_wustPathProb]
    exact Finset.sum_congr rfl fun p _ ↦
      markovChainLaw_loopErasedTrajectory_eq_wustPathProb hG hw p.2
  · rw [not_nontrivial_iff_subsingleton] at hnt
    obtain rfl : N = F := Subsingleton.elim N F
    have hlhs : ({ω : ℕ → V | e ∈ loopErasedEdges N ω} : Set (ℕ → V)) = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have h0 : hittingAfter (fun k ω ↦ ω k) {N} 0 ω = ((0 : ℕ) : WithTop ℕ) :=
        le_bot_iff.mp (hittingAfter_le_of_mem (Nat.zero_le 0) (Subsingleton.elim (ω 0) N))
      rw [loopErasedEdges_of_eq_coe h0, List.range_one, List.map_singleton,
        List.loopErase_singleton]
      simp
    have hrhs : G.wustPathEdgeProb w N N e = 0 := by
      rw [wustPathEdgeProb_def]
      have hnum : (∑ T ∈ G.spanningTrees,
            @ite ℝ (∃ hT : T.IsTree, e ∈ (hT.existsUnique_path N N).choose.edges)
              (Classical.propDecidable _) (T.spanningTreeWeight w) 0) = 0 :=
        Finset.sum_eq_zero fun T _ ↦ ite_eq_right fun ⟨hT, he⟩ ↦ by
          rw [← (hT.existsUnique_path N N).choose_spec.2 Walk.nil Walk.IsPath.nil] at he; simp at he
      rw [hnum, zero_div]
    rw [hlhs, measureReal_empty, hrhs]

end WilsonProof
end WilsonLoopErasedWalkLaw

section Witnesses

private lemma path_zero_two_top_fin_three_cases (p : (⊤ : SimpleGraph (Fin 3)).Path 0 2) :
    p.1 = (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2).toWalk ∨
      p.1 = Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)
        (Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2) Walk.nil) := by
  obtain ⟨w, hw⟩ := p
  cases w with
  | @cons _ b _ h0b q =>
    have h0_not : (0 : Fin 3) ∉ q.support := ((Walk.cons_isPath_iff h0b q).mp hw).2
    have hq : q.IsPath := hw.of_cons
    fin_cases b
    · exact absurd rfl h0b.ne
    · cases q with
      | @cons _ c _ h1c r =>
        have hr : r.IsPath := hq.of_cons
        fin_cases c
        · simp [Walk.support_cons] at h0_not
        · exact absurd rfl h1c.ne
        · cases r with
          | nil => exact Or.inr rfl
          | @cons _ d _ h2d s =>
            exact absurd s.end_mem_support ((Walk.cons_isPath_iff h2d s).mp hr).2
    · cases q with
      | nil => exact Or.inl rfl
      | @cons _ c _ h2c r =>
        exact absurd r.end_mem_support ((Walk.cons_isPath_iff h2c r).mp hq).2

/-- Concrete witness: direct edge `s(0, 2)` lies on the `0`-to-`2` WUST path with prob `2 / 3`. -/
theorem wustPathEdgeProb_top_fin_three_adj :
    (⊤ : SimpleGraph (Fin 3)).wustPathEdgeProb (fun _ ↦ 1) 0 2 s(0, 2) = 2 / 3 := by
  have hadj : (⊤ : SimpleGraph (Fin 3)).Adj 0 2 := by decide
  rw [wustPathEdgeProb_eq_sum_wustPathProb]
  let p_dir : (⊤ : SimpleGraph (Fin 3)).Path 0 2 :=
    ⟨hadj.toWalk, Walk.IsPath.cons Walk.IsPath.nil (by decide)⟩
  have hfilt : (Finset.univ.filter fun p : (⊤ : SimpleGraph (Fin 3)).Path 0 2 ↦
      s(0, 2) ∈ p.1.edges) = {p_dir} := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun he ↦ Subtype.ext ?_, fun h ↦ by rw [h]; simp [p_dir]⟩
    rcases path_zero_two_top_fin_three_cases p with h1 | h2
    · exact h1
    · rw [h2] at he; simp at he
  rw [hfilt, Finset.sum_singleton, ← wustEdgeProb_eq_wustPathProb_adj _ hadj,
    wustEdgeProb_top_fin_three]

/-- Concrete witness: indirect edge `s(0, 1)` lies on the `0`-to-`2` WUST path with prob `1 / 3`. -/
theorem wustPathEdgeProb_top_fin_three_indirect :
    (⊤ : SimpleGraph (Fin 3)).wustPathEdgeProb (fun _ ↦ 1) 0 2 s(0, 1) = 1 / 3 := by
  have h01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
  have h12 : (⊤ : SimpleGraph (Fin 3)).Adj 1 2 := by decide
  rw [wustPathEdgeProb_eq_sum_wustPathProb]
  let w_ind : (⊤ : SimpleGraph (Fin 3)).Walk 0 2 := Walk.cons h01 (Walk.cons h12 Walk.nil)
  have hw_path : w_ind.IsPath :=
    Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp)) (by simp [Walk.support_cons])
  let p_ind : (⊤ : SimpleGraph (Fin 3)).Path 0 2 := ⟨w_ind, hw_path⟩
  have hfilt : (Finset.univ.filter fun p : (⊤ : SimpleGraph (Fin 3)).Path 0 2 ↦
      s(0, 1) ∈ p.1.edges) = {p_ind} := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun he ↦ Subtype.ext ?_, fun h ↦ by rw [h]; simp [p_ind, w_ind]⟩
    rcases path_zero_two_top_fin_three_cases p with h1 | h2
    · rw [h1] at he; simp at he
    · exact h2
  have hp := det_groundedLapMatrix_path (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) hw_path
  have _ : IsEmpty {x : Fin 3 // x ∉ ({x | x ∈ w_ind.support} : Set (Fin 3))} :=
    ⟨fun ⟨x, hx⟩ ↦ by fin_cases x <;> simp [w_ind] at hx⟩
  rw [hfilt, Finset.sum_singleton, wustPathProb_def, ← hp, Matrix.det_isEmpty,
    spanningTreePartitionFun_one, spanningTrees_top_fin_three_card]; simp [w_ind]

end Witnesses

end SimpleGraph

end
