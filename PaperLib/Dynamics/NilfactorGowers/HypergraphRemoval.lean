module

public import PaperLib.Dynamics.NilfactorGowers.GradedRemoval

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Internal and Finitary Hypergraph Removal Lemmas

This module proves inner/outer internal approximation of Loeb-measurable sets in `loebSigma k N e`,
combines it with `graded_removal` and `countable_saturation` to deduce the internal hypergraph
removal lemma on `UltraProd k N`, and transfers the result by compactness to the finitary
hypergraph removal lemma on finite grids `Fin k → Fin M`.

## Main declarations

* `Dynamics.internal_hypergraph_removal`: internal hypergraph removal on `UltraProd k N`.
* `Dynamics.finitary_hypergraph_removal`: finitary hypergraph removal on `Fin k → Fin M`.
-/

@[expose] public section

namespace Dynamics

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators

private lemma biUnion_iInter_of_antitone {α : Type*} (K : ℕ) (U : ℕ → ℕ → Set α)
    (hanti : ∀ n, Antitone (U n)) :
    (⋃ n ∈ Finset.range K, ⋂ m, U n m) = ⋂ m, ⋃ n ∈ Finset.range K, U n m := by
  ext ω
  simp only [Set.mem_iUnion, Set.mem_iInter, Finset.mem_range]
  constructor
  · rintro ⟨n, hnK, hω⟩ m
    exact ⟨n, hnK, hω m⟩
  · intro hall
    by_contra hnot
    push Not at hnot
    have hch : ∀ n : ℕ, n < K → ∃ m, ω ∉ U n m := hnot
    classical
    let Mfun : ℕ → ℕ := fun n ↦ if h : n < K then (hch n h).choose else 0
    let M : ℕ := (Finset.range K).sup Mfun
    rcases hall M with ⟨n, hnK, hUnM⟩
    have hle : Mfun n ≤ M := Finset.le_sup (f := Mfun) (Finset.mem_range.mpr hnK)
    have hsub : U n M ⊆ U n (Mfun n) := hanti n hle
    have hnot_mem : ω ∉ U n (Mfun n) := by
      simp only [Mfun, hnK, ↓reduceDIte]
      exact (hch n hnK).choose_spec
    exact hnot_mem (hsub hUnM)

/-- Every `loebSigma k N e`-measurable set can be sandwiched between a countable antitone
intersection and a countable monotone union of `e`-internal sets with arbitrarily small gap. -/
private lemma exists_inner_outer_internal_approx {k : ℕ} {N : ℕ → ℕ} (hN : ∀ m, 0 < N m)
    (e : Finset (Fin k)) {A : Set (UltraProd k N)}
    (hA : MeasurableSet[loebSigma k N e] A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (U_in U_out : ℕ → Set (UltraProd k N)),
      (∀ m, U_in m ∈ internalSets k N e) ∧ Antitone U_in ∧
      (∀ m, U_out m ∈ internalSets k N e) ∧ Monotone U_out ∧
      (⋂ m, U_in m) ⊆ A ∧ A ⊆ (⋃ m, U_out m) ∧
      loebMeasure k hN ((⋃ m, U_out m) \ (⋂ m, U_in m)) ≤ ENNReal.ofReal δ := by
  let μ := loebMeasure k hN
  let ℳ : MeasurableSpace (UltraProd k N) :=
    { MeasurableSet' := fun S ↦
        MeasurableSet[loebSigma k N e] S ∧
        ∀ η : ℝ, 0 < η →
          ∃ (U_in U_out : ℕ → Set (UltraProd k N)),
            (∀ m, U_in m ∈ internalSets k N e) ∧ Antitone U_in ∧
            (∀ m, U_out m ∈ internalSets k N e) ∧ Monotone U_out ∧
            (⋂ m, U_in m) ⊆ S ∧ S ⊆ (⋃ m, U_out m) ∧
            μ ((⋃ m, U_out m) \ (⋂ m, U_in m)) ≤ ENNReal.ofReal η
      measurableSet_empty := ⟨@MeasurableSet.empty _ (loebSigma k N e), fun η _ ↦
        ⟨fun _ ↦ ∅, fun _ ↦ ∅,
          fun _ ↦ empty_mem_internalSets e, fun _ _ _ ↦ Subset.rfl,
          fun _ ↦ empty_mem_internalSets e, fun _ _ _ ↦ Subset.rfl,
          by simp [Set.iInter_const], by simp,
          by simp [Set.iInter_const]⟩⟩
      measurableSet_compl := fun S hS ↦
        ⟨hS.1.compl, fun η hη ↦ by
          obtain ⟨U_in, U_out, h_in, h_anti, h_out, h_mono,
            hsub_in, hsub_out, hgap⟩ := hS.2 η hη
          refine ⟨fun m ↦ (U_out m)ᶜ, fun m ↦ (U_in m)ᶜ,
            fun m ↦ compl_mem_internalSets (h_out m),
            fun _ _ h ↦ Set.compl_subset_compl.mpr (h_mono h),
            fun m ↦ compl_mem_internalSets (h_in m),
            fun _ _ h ↦ Set.compl_subset_compl.mpr (h_anti h), ?_, ?_, ?_⟩
          · rw [← Set.compl_iUnion]; exact Set.compl_subset_compl.mpr hsub_out
          · rw [← Set.compl_iInter]; exact Set.compl_subset_compl.mpr hsub_in
          · have hEq : (⋃ m, (U_in m)ᶜ) \ (⋂ m, (U_out m)ᶜ) =
                (⋃ m, U_out m) \ (⋂ m, U_in m) := by
              ext ω
              simp only [Set.mem_sdiff, Set.mem_iUnion, Set.mem_iInter, Set.mem_compl_iff]
              push Not; tauto
            rw [hEq]; exact hgap⟩
      measurableSet_iUnion := fun F hF ↦ by
        refine ⟨MeasurableSet.iUnion fun n ↦ (hF n).1, fun η hη ↦ ?_⟩
        have hF_all : ∀ n, MeasurableSet[instMeasurableSpaceUltraProd k N] (F n) :=
          fun n ↦ loebSigma_le e _ (hF n).1
        obtain ⟨K, hK⟩ := exists_tail_sdiff_le hN F hF_all (half_pos hη)
        have hstep : ∀ n : ℕ, ∃ (U_in U_out : ℕ → Set (UltraProd k N)),
            (∀ m, U_in m ∈ internalSets k N e) ∧ Antitone U_in ∧
            (∀ m, U_out m ∈ internalSets k N e) ∧ Monotone U_out ∧
            (⋂ m, U_in m) ⊆ F n ∧ F n ⊆ (⋃ m, U_out m) ∧
            μ ((⋃ m, U_out m) \ (⋂ m, U_in m)) ≤
              ENNReal.ofReal ((η / 4) * (1 / 2 : ℝ) ^ n) :=
          fun n ↦ (hF n).2 _ (by positivity)
        choose U_in U_out h_in h_anti h_out h_mono hsub_in hsub_out hgap using hstep
        have hbiU_int : ∀ (I : Finset ℕ) (G : ℕ → Set (UltraProd k N)),
            (∀ i ∈ I, G i ∈ internalSets k N e) →
            (⋃ i ∈ I, G i) ∈ internalSets k N e := by
          intro I G hG
          classical
          induction I using Finset.induction_on with
          | empty => simpa using empty_mem_internalSets (k := k) (N := N) e
          | @insert a I' _ ih =>
            have hEq : (⋃ i ∈ insert a I', G i) = G a ∪ ⋃ i ∈ I', G i := by ext ω; simp
            rw [hEq]
            exact union_mem_internalSets (hG a (Finset.mem_insert_self a I'))
              (ih fun i hi ↦ hG i (Finset.mem_insert_of_mem hi))
        let V_in : ℕ → Set (UltraProd k N) := fun m ↦ ⋃ n ∈ Finset.range K, U_in n m
        let V_out : ℕ → Set (UltraProd k N) := fun M ↦
          ⋃ j ∈ Finset.range (M + 1), U_out (Nat.unpair j).1 (Nat.unpair j).2
        have hVin_eq : (⋂ m, V_in m) = ⋃ n ∈ Finset.range K, ⋂ m, U_in n m :=
          (biUnion_iInter_of_antitone K U_in h_anti).symm
        have hVout_eq : (⋃ M, V_out M) = ⋃ n, ⋃ m, U_out n m := by
          ext ω
          simp only [V_out, Set.mem_iUnion, Finset.mem_range]
          constructor
          · rintro ⟨M, j, _, hω⟩
            exact ⟨(Nat.unpair j).1, (Nat.unpair j).2, hω⟩
          · rintro ⟨n, m, hω⟩
            refine ⟨Nat.pair n m, Nat.pair n m, Nat.lt_succ_self _, ?_⟩
            simpa [Nat.unpair_pair] using hω
        refine ⟨V_in, V_out,
          fun m ↦ hbiU_int (Finset.range K) (fun n ↦ U_in n m) (fun n _ ↦ h_in n m),
          fun m₁ m₂ hm ↦ Set.iUnion₂_mono fun n _ ↦ h_anti n hm,
          fun M ↦ show (⋃ j ∈ Finset.range (M + 1),
              U_out (Nat.unpair j).1 (Nat.unpair j).2) ∈ internalSets k N e from
            hbiU_int (Finset.range (M + 1))
              (fun j ↦ U_out (Nat.unpair j).1 (Nat.unpair j).2)
              (fun j _ ↦ h_out (Nat.unpair j).1 (Nat.unpair j).2),
          fun M₁ M₂ hM ↦ Set.biUnion_subset_biUnion_left fun j hj ↦
            Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.succ_le_succ hM)),
          ?_, ?_, ?_⟩
        · rw [hVin_eq]
          exact Set.iUnion₂_subset fun n _ ↦ (hsub_in n).trans (Set.subset_iUnion F n)
        · rw [hVout_eq]
          exact Set.iUnion_subset fun n ↦
            (hsub_out n).trans (Set.subset_iUnion (fun i ↦ ⋃ m, U_out i m) n)
        · rw [hVout_eq, hVin_eq]
          have hsub : (⋃ n, ⋃ m, U_out n m) \ (⋃ n ∈ Finset.range K, ⋂ m, U_in n m) ⊆
              ((⋃ n, F n) \ ⋃ n ∈ Finset.range K, F n) ∪
              ⋃ n, ((⋃ m, U_out n m) \ (⋂ m, U_in n m)) := by
            intro ω hω
            simp only [Set.mem_sdiff, Set.mem_iUnion, Set.mem_iInter, Finset.mem_range,
              Set.mem_union, not_exists] at hω ⊢
            rcases hω with ⟨⟨n₀, m₀, hUout⟩, hnotVin⟩
            by_cases hFω : ∃ n, ω ∈ F n
            · by_cases hlt : ∃ n < K, ω ∈ F n
              · rcases hlt with ⟨n, hnK, hFn⟩
                have hUon : ∃ m, ω ∈ U_out n m := Set.mem_iUnion.mp (hsub_out n hFn)
                exact Or.inr ⟨n, hUon, hnotVin n hnK⟩
              · push Not at hlt
                exact Or.inl ⟨hFω, hlt⟩
            · push Not at hFω
              have hnotIn : ¬ ∀ m, ω ∈ U_in n₀ m :=
                fun hall ↦ hFω n₀ (hsub_in n₀ (Set.mem_iInter.mpr hall))
              exact Or.inr ⟨n₀, ⟨m₀, hUout⟩, hnotIn⟩
          have htsum_le : ∑' n : ℕ, μ ((⋃ m, U_out n m) \ (⋂ m, U_in n m)) ≤
              ENNReal.ofReal (η / 2) := by
            calc ∑' n : ℕ, μ ((⋃ m, U_out n m) \ (⋂ m, U_in n m))
                ≤ ∑' n : ℕ, ENNReal.ofReal ((η / 4) * (1 / 2 : ℝ) ^ n) :=
                  tsum_le_tsum hgap
              _ ≤ ENNReal.ofReal (η / 2) := by
                  rw [ENNReal.tsum_eq_iSup_nat]
                  refine iSup_le fun M ↦ ?_
                  rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ by positivity)]
                  refine ENNReal.ofReal_le_ofReal ?_
                  rw [← Finset.mul_sum]
                  have hgeo := sum_geometric_two_le M
                  nlinarith
          calc μ ((⋃ n, ⋃ m, U_out n m) \ (⋃ n ∈ Finset.range K, ⋂ m, U_in n m))
              ≤ μ (((⋃ n, F n) \ ⋃ n ∈ Finset.range K, F n) ∪
                  ⋃ n, ((⋃ m, U_out n m) \ (⋂ m, U_in n m))) := measure_mono hsub
            _ ≤ μ ((⋃ n, F n) \ ⋃ n ∈ Finset.range K, F n) +
                  μ (⋃ n, ((⋃ m, U_out n m) \ (⋂ m, U_in n m))) := measure_union_le _ _
            _ ≤ ENNReal.ofReal (η / 2) +
                  ∑' n : ℕ, μ ((⋃ m, U_out n m) \ (⋂ m, U_in n m)) :=
                add_le_add hK (measure_iUnion_le _)
            _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add le_rfl htsum_le
            _ = ENNReal.ofReal η := by
                rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] }
  have hle : loebSigma k N e ≤ ℳ := by
    refine MeasurableSpace.generateFrom_le fun S hS ↦ ?_
    refine ⟨measurableSet_of_mem_internalSets hS, fun η _ ↦
      ⟨fun _ ↦ S, fun _ ↦ S, fun _ ↦ hS, fun _ _ _ ↦ Subset.rfl,
        fun _ ↦ hS, fun _ _ _ ↦ Subset.rfl,
        by simp [Set.iInter_const], by simp [Set.iUnion_const],
        by simp [Set.iInter_const, Set.iUnion_const]⟩⟩
  exact (hle A hA).2 δ hδ

/-- **Internal Hypergraph Removal Lemma**: any finite family of internal sets `E i` depending only
on `supp i` whose intersection has Loeb measure zero can be shrunk to internal subsets
`E' i ⊆ E i` depending only on `supp i` with `μ (E i \ E' i) ≤ ENNReal.ofReal ε` and literally
empty intersection. -/
theorem internal_hypergraph_removal {k : ℕ} {N : ℕ → ℕ} (hN : ∀ m, 0 < N m)
    (n : ℕ) (supp : Fin n → Finset (Fin k))
    (E : Fin n → Set (UltraProd k N))
    (hE : ∀ i, E i ∈ internalSets k N (supp i))
    (hzero : loebMeasure k hN (⋂ i, E i) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ E' : Fin n → Set (UltraProd k N),
      (∀ i, E' i ⊆ E i) ∧
      (∀ i, E' i ∈ internalSets k N (supp i)) ∧
      (∀ i, loebMeasure k hN (E i \ E' i) ≤ ENNReal.ofReal ε) ∧
      (⋂ i, E' i) = ∅ := by
  let μ := loebMeasure k hN
  have hE_meas : ∀ i, MeasurableSet[loebLe k N (supp i) k] (E i) := fun i ↦ by
    have hcard : (supp i).card ≤ k := by
      simpa using Finset.card_le_univ (supp i)
    rw [loebLe_eq_loebSigma_of_card_le hcard]
    exact measurableSet_of_mem_internalSets (hE i)
  obtain ⟨E₁, hE₁_sub, hE₁_meas, hE₁_diff, hE₁_empty⟩ :=
    graded_removal hN k n supp E hE_meas hzero (ε / 2) (half_pos hε)
  have happrox : ∀ i : Fin n, ∃ U_in : ℕ → Set (UltraProd k N),
      (∀ m, U_in m ∈ internalSets k N (supp i)) ∧ Antitone U_in ∧
      (⋂ m, U_in m) ⊆ E₁ i ∧
      μ (E₁ i \ ⋂ m, U_in m) ≤ ENNReal.ofReal (ε / 2) := by
    intro i
    have hE₁_sig : MeasurableSet[loebSigma k N (supp i)] (E₁ i) :=
      loebLe_le_loebSigma (supp i) k _ (hE₁_meas i)
    obtain ⟨U_in, U_out, h_in, h_anti, _, _, hsub_in, hsub_out, hgap⟩ :=
      exists_inner_outer_internal_approx hN (supp i) hE₁_sig (half_pos hε)
    refine ⟨U_in, h_in, h_anti, hsub_in, ?_⟩
    exact (measure_mono (Set.sdiff_subset_sdiff_left hsub_out)).trans hgap
  choose U_in hU_int hU_anti hU_sub hU_diff using happrox
  let W : Fin n → ℕ → Set (UltraProd k N) := fun i m ↦ E i ∩ U_in i m
  let B : ℕ → Set (UltraProd k N) := fun m ↦ ⋂ i : Fin n, W i m
  have hB_int : ∀ m, B m ∈ internalSets k N Finset.univ := by
    intro m
    have hinter : ∀ (I : Finset (Fin n)),
        (⋂ i ∈ I, W i m) ∈ internalSets k N Finset.univ := by
      intro I
      classical
      induction I using Finset.induction_on with
      | empty => simpa using univ_mem_internalSets (k := k) (N := N) Finset.univ
      | @insert a I' _ ih =>
        have hEq : (⋂ i ∈ insert a I', W i m) = W a m ∩ ⋂ i ∈ I', W i m := by ext ω; simp
        rw [hEq]
        exact inter_mem_internalSets
          (internalSets_mono (Finset.subset_univ _)
            (inter_mem_internalSets (hE a) (hU_int a m))) ih
    have huniv : B m = ⋂ i ∈ (Finset.univ : Finset (Fin n)), W i m := by ext ω; simp [B]
    rw [huniv]
    exact hinter Finset.univ
  have hB_anti : Antitone B := fun m₁ m₂ hm ↦
    Set.iInter_mono fun i ↦ Set.inter_subset_inter_right (E i) (hU_anti i hm)
  have hB_empty : (⋂ m, B m) = ∅ := by
    refine Set.eq_empty_of_subset ?_ hE₁_empty
    intro ω hω
    refine Set.mem_iInter.mpr fun i ↦ hU_sub i (Set.mem_iInter.mpr fun m ↦ ?_)
    exact (Set.mem_iInter.mp (Set.mem_iInter.mp hω m) i).2
  obtain ⟨M, hBM⟩ := countable_saturation hN B hB_int hB_anti hB_empty
  refine ⟨fun i ↦ W i M, fun _ ↦ Set.inter_subset_left,
    fun i ↦ inter_mem_internalSets (hE i) (hU_int i M), ?_, hBM⟩
  intro i
  have hsub : E i \ W i M ⊆ (E i \ E₁ i) ∪ (E₁ i \ ⋂ m, U_in i m) := by
    intro ω hω
    by_cases h1 : ω ∈ E₁ i
    · refine Or.inr ⟨h1, fun hall ↦ hω.2 ⟨hω.1, Set.mem_iInter.mp hall M⟩⟩
    · exact Or.inl ⟨hω.1, h1⟩
  calc μ (E i \ W i M)
      ≤ μ ((E i \ E₁ i) ∪ (E₁ i \ ⋂ m, U_in i m)) := measure_mono hsub
    _ ≤ μ (E i \ E₁ i) + μ (E₁ i \ ⋂ m, U_in i m) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add (hE₁_diff i) (hU_diff i)
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- **Finitary Hypergraph Removal Lemma**: for any coordinate supports
`supp : Fin n → Finset (Fin k)` and `ε > 0`, there exists `δ > 0` such that any family of sets
`E i ⊆ Fin k → Fin M` depending only on `supp i` whose common intersection has density `< δ`
can be pruned to subsets `E' i ⊆ E i` depending only on `supp i` with
`|(E i \ E' i)| / M^k ≤ ε` and empty common intersection. -/
theorem finitary_hypergraph_removal (k n : ℕ) (supp : Fin n → Finset (Fin k))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {M : ℕ}, 0 < M → ∀ (E : Fin n → Finset (Fin k → Fin M)),
        (∀ i (x y : Fin k → Fin M),
          (∀ j ∈ supp i, x j = y j) → (x ∈ E i ↔ y ∈ E i)) →
        (((Finset.univ.filter fun x : Fin k → Fin M ↦ ∀ i, x ∈ E i).card : ℝ) /
          ((M : ℝ) ^ k)) < δ →
        ∃ E' : Fin n → Finset (Fin k → Fin M),
          (∀ i, E' i ⊆ E i) ∧
          (∀ i (x y : Fin k → Fin M),
            (∀ j ∈ supp i, x j = y j) → (x ∈ E' i ↔ y ∈ E' i)) ∧
          (∀ i, (((E i \ E' i).card : ℝ) / ((M : ℝ) ^ k)) ≤ ε) ∧
          (∀ x : Fin k → Fin M, ∃ i, x ∉ E' i) := by
  by_contra hno
  push Not at hno
  have hbad : ∀ m : ℕ, ∃ M : ℕ, 0 < M ∧ ∃ E : Fin n → Finset (Fin k → Fin M),
      (∀ i (x y : Fin k → Fin M),
        (∀ j ∈ supp i, x j = y j) → (x ∈ E i ↔ y ∈ E i)) ∧
      (((Finset.univ.filter fun x : Fin k → Fin M ↦ ∀ i, x ∈ E i).card : ℝ) /
        ((M : ℝ) ^ k)) < 1 / ((m : ℝ) + 1) ∧
      ∀ E' : Fin n → Finset (Fin k → Fin M),
        (∀ i, E' i ⊆ E i) →
        (∀ i (x y : Fin k → Fin M),
          (∀ j ∈ supp i, x j = y j) → (x ∈ E' i ↔ y ∈ E' i)) →
        (∀ i, (((E i \ E' i).card : ℝ) / ((M : ℝ) ^ k)) ≤ ε) →
        ∃ x : Fin k → Fin M, ∀ i, x ∈ E' i := by
    intro m
    exact hno (1 / ((m : ℝ) + 1)) (by positivity)
  choose N hN E_seq hE_dep hE_small hE_fail using hbad
  let E : Fin n → ∀ m : ℕ, Finset (Fin k → Fin (N m)) := fun i m ↦ E_seq m i
  let S : Fin n → Set (UltraProd k N) := fun i ↦ internalSet (E i)
  have hS_int : ∀ i, S i ∈ internalSets k N (supp i) := fun i ↦
    ⟨E i, fun m ↦ hE_dep m i, rfl⟩
  let I_fin : ∀ m : ℕ, Finset (Fin k → Fin (N m)) :=
    fun m ↦ Finset.univ.filter fun x ↦ ∀ i, x ∈ E i m
  have hI_eq : (⋂ i, S i) = internalSet I_fin := by
    ext ω
    simp only [Set.mem_iInter, S, mem_internalSet_iff, I_fin, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact Filter.eventually_all.symm
  have hI_zero : loebMeasure k hN (⋂ i, S i) = 0 := by
    rw [hI_eq, loebMeasure_internalSet hN I_fin]
    have hulim0 : ultraLim (finProb I_fin) = 0 := by
      have hnn : 0 ≤ ultraLim (finProb I_fin) :=
        (ultraLim_mem_Icc fun m ↦ ⟨finProb_nonneg I_fin m, finProb_le_one hN I_fin m⟩).1
      refine le_antisymm ?_ hnn
      by_contra hpos
      push Not at hpos
      obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt hpos
      have hge : ∀ᶠ m in (natUltra : Filter ℕ), M₀ ≤ m :=
        Nat.hyperfilter_le_atTop (Filter.eventually_ge_atTop M₀)
      have hev : ∀ᶠ m in (natUltra : Filter ℕ),
          finProb I_fin m ≤ 1 / ((M₀ : ℝ) + 1) := by
        refine hge.mono fun m hm ↦ ?_
        have hlt : finProb I_fin m < 1 / ((m : ℝ) + 1) := hE_small m
        have hle : 1 / ((m : ℝ) + 1) ≤ 1 / ((M₀ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
        exact hlt.le.trans hle
      have hle_lim : ultraLim (finProb I_fin) ≤ 1 / ((M₀ : ℝ) + 1) := by
        have hconst : ultraLim (fun _ ↦ (1 : ℝ) / ((M₀ : ℝ) + 1)) =
            1 / ((M₀ : ℝ) + 1) := ultraLim_const _
        rw [← hconst]
        exact ultraLim_mono
          (fun m ↦ ⟨finProb_nonneg I_fin m, finProb_le_one hN I_fin m⟩)
          (fun _ ↦ ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩)
          hev
      linarith
    rw [hulim0, ENNReal.ofReal_zero]
  obtain ⟨S', hS'_sub, hS'_int, hS'_diff, hS'_empty⟩ :=
    internal_hypergraph_removal hN n supp S hS_int hI_zero (half_pos hε)
  choose E' hE'_dep hS'_eq using hS'_int
  have hev_sub : ∀ᶠ m in (natUltra : Filter ℕ), ∀ i, E' i m ⊆ E i m := by
    refine Filter.eventually_all.mpr fun i ↦ ?_
    exact (internalSet_subset_iff hN (E' i) (E i)).mp (hS'_eq i ▸ hS'_sub i)
  have hev_empty : ∀ᶠ m in (natUltra : Filter ℕ),
      (Finset.univ.filter fun x : Fin k → Fin (N m) ↦ ∀ i, x ∈ E' i m) = ∅ := by
    have hEq : internalSet (fun m ↦ Finset.univ.filter fun x ↦ ∀ i, x ∈ E' i m) = ∅ := by
      rw [← hS'_empty]
      ext ω
      simp only [Set.mem_iInter, mem_internalSet_iff, Finset.mem_filter,
        Finset.mem_univ, true_and, hS'_eq]
      exact Filter.eventually_all
    exact (internalSet_eq_empty_iff hN _).mp hEq
  have hev_diff : ∀ᶠ m in (natUltra : Filter ℕ),
      ∀ i, (((E i m \ E' i m).card : ℝ) / ((N m : ℝ) ^ k)) ≤ ε := by
    refine Filter.eventually_all.mpr fun i ↦ ?_
    have hdiff_eq : S i \ S' i = internalSet (fun m ↦ E i m \ E' i m) := by
      rw [hS'_eq i]; exact internalSet_sdiff (E i) (E' i)
    have hlim_le : ultraLim (finProb (fun m ↦ E i m \ E' i m)) ≤ ε / 2 := by
      have hm := hS'_diff i
      rw [hdiff_eq, loebMeasure_internalSet hN] at hm
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hm
    have htend := tendsto_ultraLim_of_mem_Icc
      (fun m ↦ ⟨finProb_nonneg (fun r ↦ E i r \ E' i r) m,
        finProb_le_one hN (fun r ↦ E i r \ E' i r) m⟩)
    exact (htend.eventually (gt_mem_nhds (by linarith : ultraLim _ < ε))).mono
      fun m hm ↦ hm.le
  have hall : ∀ᶠ m in (natUltra : Filter ℕ),
      (∀ i, E' i m ⊆ E i m) ∧
      ((Finset.univ.filter fun x : Fin k → Fin (N m) ↦ ∀ i, x ∈ E' i m) = ∅) ∧
      (∀ i, (((E i m \ E' i m).card : ℝ) / ((N m : ℝ) ^ k)) ≤ ε) :=
    hev_sub.and (hev_empty.and hev_diff)
  have hne_bot : (natUltra : Filter ℕ).NeBot := Ultrafilter.neBot natUltra
  obtain ⟨m, hm_sub, hm_empty, hm_diff⟩ := hall.exists
  obtain ⟨x, hx⟩ := hE_fail m (fun i ↦ E' i m) hm_sub (fun i ↦ hE'_dep i m) hm_diff
  have hx_mem : x ∈ Finset.univ.filter (fun x : Fin k → Fin (N m) ↦ ∀ i, x ∈ E' i m) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
  rw [hm_empty] at hx_mem
  exact Finset.notMem_empty x hx_mem

end Dynamics
