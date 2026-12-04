module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi

import PaperLib.Combinatorics.HypergraphRegularity.DistributionalCoding
import PaperLib.Combinatorics.HypergraphRegularity.LoebRelIndependence
import PaperLib.Combinatorics.Hypergraph.HypergraphonLoebSpace
import PaperLib.Combinatorics.HypergraphRegularity.LoebNoise
import PaperLib.Combinatorics.HypergraphRegularity.ProductRemoval
import PaperLib.Combinatorics.HypergraphRegularity.SigmaCoding
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Infinitary Loeb Removal and Partite Hypergraph Removal

This module combines the Loeb ultraproduct measure (`HypergraphonLoebSpace`), relative
independence (`LoebRelIndependence`), countable σ-algebra coding and Doob–Dynkin factorization
(`SigmaCoding`), independent Loeb uniform noise (`LoebNoise`), conditional distributional coding
(`DistributionalCoding`), and dyadic martingale removal on finite product cubes (`ProductRemoval`)
to establish the Elek–Szegedy / Tao infinitary removal theorem and deduce the finitary
`r`-partite `r`-uniform hypergraph removal lemma for all `2 ≤ r`.

## Main declarations

* `TauCeti.UniformHypergraph.partite_hypergraph_removal`: finitary `r`-uniform partite hypergraph
  removal lemma (`2 ≤ r`), proved via ultraproduct contradiction and Loeb measure coding.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped Topology ENNReal

namespace TauCeti.UniformHypergraph

open PaperLib.UniformHypergraphon

/-! ### Lower coordinate index sets and sub-σ-algebra helpers -/

private abbrev LowerIdx (k r : ℕ) := {e : Finset (Fin k) // e.Nonempty ∧ #e < r}

private def subIdx {k r : ℕ} (S : Finset (Fin k)) : Finset (LowerIdx k r) :=
  Finset.univ.filter fun e : LowerIdx k r ↦ e.1 ⊂ S

private def subEqIdx {k r : ℕ} (S : Finset (Fin k)) : Finset (LowerIdx k r) :=
  Finset.univ.filter fun e : LowerIdx k r ↦ e.1 ⊆ S

private lemma subIdx_injective {k r : ℕ} (hr : 2 ≤ r) {S₁ S₂ : Finset (Fin k)}
    (hS₁ : #S₁ = r) (hS₂ : #S₂ = r) (heq : subIdx (r := r) S₁ = subIdx (r := r) S₂) :
    S₁ = S₂ := by
  ext a
  have ha : ∀ S : Finset (Fin k), #S = r → (a ∈ S ↔ ({a} : Finset (Fin k)) ⊂ S) := fun S hS ↦ by
    constructor
    · intro haS
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr haS, ?_⟩
      intro hEq
      have hc := congrArg Finset.card hEq
      simp [hS] at hc
      omega
    · intro hss
      exact Finset.singleton_subset_iff.mp hss.subset
  rw [ha S₁ hS₁, ha S₂ hS₂]
  let e : LowerIdx k r := ⟨{a}, Finset.singleton_nonempty a, by simp; omega⟩
  have h1 : e ∈ subIdx (r := r) S₁ ↔ ({a} : Finset (Fin k)) ⊂ S₁ := by simp [subIdx, e]
  have h2 : e ∈ subIdx (r := r) S₂ ↔ ({a} : Finset (Fin k)) ⊂ S₂ := by simp [subIdx, e]
  rw [← h1, ← h2, heq]

private lemma loebSub_empty {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) (k : ℕ) :
    loebSub n k ∅ = ⊥ := by
  rw [loebSub_eq]
  refine le_antisymm (MeasurableSpace.generateFrom_le ?_) bot_le
  rintro A hA
  rcases mem_internalAlgebra_iff.mp hA with ⟨C, rfl⟩
  have hdich : ∀ m, C m = ∅ ∨ C m = Finset.univ := fun m ↦ by
    by_cases hne : (C m).Nonempty
    · right
      rcases hne with ⟨u, hu⟩
      ext v
      simp only [Finset.mem_univ, iff_true]
      have huv : v = u := funext fun i ↦ (Finset.notMem_empty i.1 i.2).elim
      rwa [huv]
    · left
      exact Finset.not_nonempty_iff_eq_empty.mp hne
  have hunion : {m | C m = ∅} ∪ {m | C m = Finset.univ} ∈ (freeUltrafilter : Filter ℕ) := by
    have huniv : {m | C m = ∅} ∪ {m | C m = Finset.univ} = Set.univ := by
      ext m; exact ⟨fun _ ↦ trivial, fun _ ↦ hdich m⟩
    rw [huniv]
    exact Filter.univ_mem
  rcases Ultrafilter.union_mem_iff.mp hunion with hemp | huniv
  · have hEq : internalSet (∅ : Finset (Fin k)) C = ∅ :=
      (internalSet_eq_empty_iff hn ∅ C).mpr hemp
    rw [hEq]
    exact @MeasurableSet.empty _ ⊥
  · have hEq : internalSet (∅ : Finset (Fin k)) C = Set.univ := by
      rw [← internalSet_univ (n := n) (∅ : Finset (Fin k))]
      exact (internalSet_eq_iff hn ∅ C (fun _ ↦ Finset.univ)).mpr huniv
    rw [hEq]
    exact @MeasurableSet.univ _ ⊥

private lemma loebLower_eq_generateFrom_idx {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {k r : ℕ}
    {S : Finset (Fin k)} (hSr : #S ≤ r) :
    loebLower n k S =
      MeasurableSpace.generateFrom
        (⋃ (e : LowerIdx k r) (_ : e.1 ⊂ S), internalAlgebra n k e.1) := by
  refine le_antisymm ?_ ?_
  · rw [loebLower_eq]
    refine iSup₂_le fun T hT ↦ ?_
    have hTS : T ⊂ S := Finset.mem_ssubsets.mp hT
    by_cases hTne : T.Nonempty
    · have hTlt : #T < r := lt_of_lt_of_le (Finset.card_lt_card hTS) hSr
      let e : LowerIdx k r := ⟨T, hTne, hTlt⟩
      rw [loebSub_eq]
      refine MeasurableSpace.generateFrom_mono ?_
      intro A hA
      exact Set.mem_iUnion₂.mpr ⟨e, hTS, hA⟩
    · have hTemp : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hTne
      rw [hTemp, loebSub_empty hn k]
      exact bot_le
  · refine MeasurableSpace.generateFrom_le ?_
    intro A hA
    rcases Set.mem_iUnion₂.mp hA with ⟨e, heS, hAe⟩
    exact loebSub_le_loebLower heS A
      (by rw [loebSub_eq]; exact MeasurableSpace.measurableSet_generateFrom hAe)

private lemma extract_lower_generators {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {k r : ℕ}
    {S : Finset (Fin k)} (hSr : #S ≤ r) {f : LoebSpace n k → ℝ}
    (hf : Measurable[loebLower n k S] f) :
    ∃ G : LowerIdx k r → Set (Set (LoebSpace n k)),
      (∀ e, G e ⊆ internalAlgebra n k e.1) ∧
      (∀ e, (G e).Countable) ∧
      (∀ e, ¬ e.1 ⊂ S → G e = ∅) ∧
      Measurable[⨆ (e : LowerIdx k r) (_ : e.1 ⊂ S), MeasurableSpace.generateFrom (G e)] f := by
  classical
  rw [loebLower_eq_generateFrom_idx hn hSr] at hf
  obtain ⟨𝒢₀, h𝒢₀_sub, h𝒢₀_cnt, hf₀⟩ := exists_countable_subfamily_measurable hf
  let G : LowerIdx k r → Set (Set (LoebSpace n k)) := fun e ↦
    if e.1 ⊂ S then 𝒢₀ ∩ internalAlgebra n k e.1 else ∅
  refine ⟨G, fun e ↦ ?_, fun e ↦ ?_, fun e he ↦ by simp [G, he], ?_⟩
  · by_cases he : e.1 ⊂ S
    · simp only [G, he, ↓reduceIte]; exact Set.inter_subset_right
    · simp [G, he]
  · by_cases he : e.1 ⊂ S
    · simp only [G, he, ↓reduceIte]; exact h𝒢₀_cnt.mono Set.inter_subset_left
    · simp [G, he]
  · refine hf₀.mono (MeasurableSpace.generateFrom_le fun A hA ↦ ?_) le_rfl
    rcases Set.mem_iUnion₂.mp (h𝒢₀_sub hA) with ⟨e, heS, hAe⟩
    have hAG : A ∈ G e := by simp only [G, heS, ↓reduceIte]; exact ⟨hA, hAe⟩
    have hle : MeasurableSpace.generateFrom (G e) ≤
        ⨆ (d : LowerIdx k r) (_ : d.1 ⊂ S), MeasurableSpace.generateFrom (G d) :=
      le_iSup₂_of_le e heS le_rfl
    exact hle A (MeasurableSpace.measurableSet_generateFrom hAG)

private lemma exists_seq_of_countable_internal {n : ℕ → ℕ} {k : ℕ} (S : Finset (Fin k))
    {G : Set (Set (LoebSpace n k))} (hG_sub : G ⊆ internalAlgebra n k S)
    (hG_cnt : G.Countable) :
    ∃ C : ℕ → Set (LoebSpace n k),
      (∀ j, C j ∈ internalAlgebra n k S) ∧
      MeasurableSpace.generateFrom (Set.range C) = MeasurableSpace.generateFrom G := by
  by_cases hG : G = ∅
  · refine ⟨fun _ ↦ ∅,
      fun _ ↦ mem_internalAlgebra_iff.mpr ⟨fun _ ↦ ∅, (internalSet_empty S).symm⟩, ?_⟩
    rw [hG]
    refine le_antisymm (MeasurableSpace.generateFrom_le ?_) (MeasurableSpace.generateFrom_le ?_)
    · rintro _ ⟨_, rfl⟩; exact @MeasurableSet.empty _ (MeasurableSpace.generateFrom ∅)
    · rintro _ h; exact False.elim h
  · obtain ⟨C, hC_range⟩ := hG_cnt.exists_eq_range (Set.nonempty_iff_ne_empty.mpr hG)
    refine ⟨C, fun j ↦ hG_sub (hC_range ▸ ⟨j, rfl⟩), ?_⟩
    rw [← hC_range]

/-! ### Top-down countable σ-algebra coding hierarchy -/

private lemma exists_coded_sigma_level {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {k r : ℕ}
    (E_F : Finset (Finset (Fin k))) (hEF_card : ∀ S ∈ E_F, #S = r)
    (E : ∀ S : Finset (Fin k), ∀ m, Finset (S → Fin (n m))) :
    ∀ t : ℕ, t ≤ r →
      ∃ (G : LowerIdx k r → Set (Set (LoebSpace n k)))
        (𝒞 : LowerIdx k r → ℕ → Set (LoebSpace n k)),
        (∀ e, G e ⊆ internalAlgebra n k e.1) ∧
        (∀ e, (G e).Countable) ∧
        (∀ e j, 𝒞 e j ∈ internalAlgebra n k e.1) ∧
        (∀ e, MeasurableSpace.generateFrom (Set.range (𝒞 e)) =
          MeasurableSpace.generateFrom (G e)) ∧
        (∀ S ∈ E_F,
          Measurable[⨆ (e : LowerIdx k r) (_ : e.1 ⊂ S),
            MeasurableSpace.comap (cantorCode (𝒞 e)) inferInstance]
            ((loebMeasure n hn k)[(internalSet S (E S)).indicator (1 : LoebSpace n k → ℝ) |
              loebLower n k S])) ∧
        (∀ e : LowerIdx k r, r - t ≤ #e.1 → ∀ q : ℚ,
          Measurable[⨆ (d : LowerIdx k r) (_ : d.1 ⊂ e.1),
            MeasurableSpace.comap (cantorCode (𝒞 d)) inferInstance]
            ((loebMeasure n hn k)[(cantorCode (𝒞 e) ⁻¹' Set.Iic (q : ℝ)).indicator
              (1 : LoebSpace n k → ℝ) | loebLower n k e.1])) := by
  classical
  intro t
  induction t with
  | zero =>
    intro _
    have hS_gen : ∀ S : E_F, ∃ Gs : LowerIdx k r → Set (Set (LoebSpace n k)),
        (∀ e, Gs e ⊆ internalAlgebra n k e.1) ∧
        (∀ e, (Gs e).Countable) ∧
        (∀ e, ¬ e.1 ⊂ S.1 → Gs e = ∅) ∧
        Measurable[⨆ (e : LowerIdx k r) (_ : e.1 ⊂ S.1),
          MeasurableSpace.generateFrom (Gs e)]
          ((loebMeasure n hn k)[(internalSet S.1 (E S.1)).indicator (1 : LoebSpace n k → ℝ) |
            loebLower n k S.1]) := fun S ↦
      extract_lower_generators hn (hEF_card S.1 S.2).le stronglyMeasurable_condExp.measurable
    choose Gs hGs_sub hGs_cnt _ hGs_meas using hS_gen
    let G : LowerIdx k r → Set (Set (LoebSpace n k)) := fun e ↦ ⋃ S : E_F, Gs S e
    have hG_sub : ∀ e, G e ⊆ internalAlgebra n k e.1 := fun e ↦
      Set.iUnion_subset fun S ↦ hGs_sub S e
    have hG_cnt : ∀ e, (G e).Countable := fun e ↦ Set.countable_iUnion fun S ↦ hGs_cnt S e
    choose 𝒞 h𝒞_mem h𝒞_gen using fun e ↦
      exists_seq_of_countable_internal e.1 (hG_sub e) (hG_cnt e)
    refine ⟨G, 𝒞, hG_sub, hG_cnt, h𝒞_mem, h𝒞_gen, fun S hS ↦ ?_, fun e he _ ↦ ?_⟩
    · refine (hGs_meas ⟨S, hS⟩).mono ?_ le_rfl
      refine iSup₂_le fun e heS ↦ ?_
      have hle : MeasurableSpace.generateFrom (Gs ⟨S, hS⟩ e) ≤
          MeasurableSpace.comap (cantorCode (𝒞 e)) inferInstance := by
        rw [comap_cantorCode_eq_generateFrom, h𝒞_gen e]
        exact MeasurableSpace.generateFrom_mono (Set.subset_iUnion (fun T : E_F ↦ Gs T e) ⟨S, hS⟩)
      exact hle.trans (le_iSup₂_of_le (f := fun d _ ↦
        MeasurableSpace.comap (cantorCode (𝒞 d)) inferInstance) e heS le_rfl)
    · exfalso
      have := e.2.2
      omega
  | succ t ih =>
    intro ht
    obtain ⟨G, 𝒞, hG_sub, hG_cnt, h𝒞_mem, h𝒞_gen, hF_meas, hCDF_prev⟩ := ih (Nat.le_of_succ_le ht)
    let s : ℕ := r - (t + 1)
    have hH_ex : ∀ (e : LowerIdx k r) (q : ℚ),
        ∃ Heq : LowerIdx k r → Set (Set (LoebSpace n k)),
          (∀ d, Heq d ⊆ internalAlgebra n k d.1) ∧
          (∀ d, (Heq d).Countable) ∧
          (∀ d, ¬ d.1 ⊂ e.1 → Heq d = ∅) ∧
          Measurable[⨆ (d : LowerIdx k r) (_ : d.1 ⊂ e.1),
            MeasurableSpace.generateFrom (Heq d)]
            ((loebMeasure n hn k)[(cantorCode (𝒞 e) ⁻¹' Set.Iic (q : ℝ)).indicator
              (1 : LoebSpace n k → ℝ) | loebLower n k e.1]) := fun e q ↦
      extract_lower_generators hn e.2.2.le stronglyMeasurable_condExp.measurable
    choose H hH_sub hH_cnt hH_zero hH_meas using hH_ex
    let G' : LowerIdx k r → Set (Set (LoebSpace n k)) := fun d ↦
      G d ∪ ⋃ (e : LowerIdx k r) (_ : #e.1 = s) (q : ℚ), H e q d
    have hG'_sub : ∀ d, G' d ⊆ internalAlgebra n k d.1 := fun d ↦
      Set.union_subset (hG_sub d) (Set.iUnion₂_subset fun e _ ↦
        Set.iUnion_subset fun q ↦ hH_sub e q d)
    have hG'_cnt : ∀ d, (G' d).Countable := fun d ↦
      (hG_cnt d).union (Set.countable_iUnion fun e ↦
        Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun q ↦ hH_cnt e q d)
    have hG'_eq_ge : ∀ d : LowerIdx k r, s ≤ #d.1 → G' d = G d := fun d hd ↦ by
      ext A
      simp only [G', Set.mem_union, Set.mem_iUnion, exists_prop, or_iff_left_iff_imp]
      rintro ⟨e, hes, q, hA⟩
      have hnot : ¬ d.1 ⊂ e.1 := fun hde ↦ by
        have hlt := Finset.card_lt_card hde
        omega
      rw [hH_zero e q d hnot] at hA
      exact False.elim hA
    choose 𝒞_raw h𝒞_raw_mem h𝒞_raw_gen using fun d ↦
      exists_seq_of_countable_internal d.1 (hG'_sub d) (hG'_cnt d)
    let 𝒞' : LowerIdx k r → ℕ → Set (LoebSpace n k) := fun d ↦
      if s ≤ #d.1 then 𝒞 d else 𝒞_raw d
    have h𝒞'_mem : ∀ d j, 𝒞' d j ∈ internalAlgebra n k d.1 := fun d j ↦ by
      dsimp only [𝒞']
      split_ifs
      · exact h𝒞_mem d j
      · exact h𝒞_raw_mem d j
    have h𝒞'_gen : ∀ d, MeasurableSpace.generateFrom (Set.range (𝒞' d)) =
        MeasurableSpace.generateFrom (G' d) := fun d ↦ by
      dsimp only [𝒞']
      split_ifs with hd
      · rw [h𝒞_gen d, hG'_eq_ge d hd]
      · exact h𝒞_raw_gen d
    have hcomap_mono : ∀ d : LowerIdx k r,
        MeasurableSpace.comap (cantorCode (𝒞 d)) inferInstance ≤
          MeasurableSpace.comap (cantorCode (𝒞' d)) inferInstance := fun d ↦ by
      rw [comap_cantorCode_eq_generateFrom, comap_cantorCode_eq_generateFrom,
        h𝒞_gen d, h𝒞'_gen d]
      exact MeasurableSpace.generateFrom_mono Set.subset_union_left
    refine ⟨G', 𝒞', hG'_sub, hG'_cnt, h𝒞'_mem, h𝒞'_gen, fun S hS ↦ ?_, fun e he q ↦ ?_⟩
    · refine (hF_meas S hS).mono ?_ le_rfl
      refine iSup₂_le fun d hdS ↦ (hcomap_mono d).trans ?_
      exact le_iSup₂_of_le (f := fun x _ ↦
        MeasurableSpace.comap (cantorCode (𝒞' x)) inferInstance) d hdS le_rfl
    · have h𝒞'_eq : 𝒞' e = 𝒞 e := by simp only [𝒞', s, he, ↓reduceIte]
      rw [h𝒞'_eq]
      by_cases heq : #e.1 = s
      · refine (hH_meas e q).mono ?_ le_rfl
        refine iSup₂_le fun d hde ↦ ?_
        have hsub : H e q d ⊆ G' d := fun A hA ↦
          Or.inr (Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨heq, Set.mem_iUnion.mpr ⟨q, hA⟩⟩⟩)
        have hle : MeasurableSpace.generateFrom (H e q d) ≤
            MeasurableSpace.comap (cantorCode (𝒞' d)) inferInstance := by
          rw [comap_cantorCode_eq_generateFrom, h𝒞'_gen d]
          exact MeasurableSpace.generateFrom_mono hsub
        exact hle.trans (le_iSup₂_of_le (f := fun x _ ↦
          MeasurableSpace.comap (cantorCode (𝒞' x)) inferInstance) d hde le_rfl)
      · have hgt : r - t ≤ #e.1 := by omega
        refine (hCDF_prev e hgt q).mono ?_ le_rfl
        refine iSup₂_le fun d hde ↦ (hcomap_mono d).trans ?_
        exact le_iSup₂_of_le (f := fun x _ ↦
          MeasurableSpace.comap (cantorCode (𝒞' x)) inferInstance) d hde le_rfl

/-! ### Product distribution of independent Loeb uniform variables -/

private lemma joint_map_eq_pi {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {k r : ℕ}
    (U : LowerIdx k r → LoebSpace n k → ℝ)
    (hU_meas : ∀ e, Measurable[loebSub n k e.1] (U e))
    (hU_dist : ∀ e, (loebMeasure n hn k).map (U e) = unitIntervalMeasure)
    (hU_indep : ∀ e, Indep (MeasurableSpace.comap (U e) inferInstance)
      (loebLower n k e.1) (loebMeasure n hn k)) :
    (loebMeasure n hn k).map (fun x e ↦ U e x) =
      Measure.pi (fun _ : LowerIdx k r ↦ unitIntervalMeasure) := by
  classical
  let μ := loebMeasure n hn k
  let Φ : LoebSpace n k → (LowerIdx k r → ℝ) := fun x e ↦ U e x
  have hU_amb : ∀ e, Measurable (U e) := fun e ↦ (hU_meas e).mono (loebSub_le n k e.1) le_rfl
  have hΦ_meas : Measurable Φ := Measurable.of_eval hU_amb
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hΦ_meas (MeasurableSet.univ_pi hs)]
  have hpre : Φ ⁻¹' Set.univ.pi s = ⋂ e ∈ (Finset.univ : Finset (LowerIdx k r)), U e ⁻¹' s e := by
    ext x
    simp [Φ]
  rw [hpre]
  suffices hfin : ∀ F : Finset (LowerIdx k r),
      μ (⋂ e ∈ F, U e ⁻¹' s e) = ∏ e ∈ F, unitIntervalMeasure (s e) from
    hfin Finset.univ
  intro F
  induction hnF : #F using Nat.strong_induction_on generalizing F with
  | _ m ih =>
    by_cases hFne : F.Nonempty
    · obtain ⟨e₀, he₀F, he₀max⟩ := Finset.exists_max_image F (fun e ↦ #e.1) hFne
      let F' : Finset (LowerIdx k r) := F.erase e₀
      have hcard' : #F' < m := by
        rw [← hnF]
        exact Finset.card_erase_lt_of_mem he₀F
      let A : Set (LoebSpace n k) := U e₀ ⁻¹' s e₀
      let M : Set (LoebSpace n k) := ⋂ e ∈ F', U e ⁻¹' s e
      have hA_sub : MeasurableSet[loebSub n k e₀.1] A := hU_meas e₀ (hs e₀)
      have hA_amb : MeasurableSet A := loebSub_le n k e₀.1 A hA_sub
      have hA_comap : MeasurableSet[MeasurableSpace.comap (U e₀) inferInstance] A :=
        ⟨s e₀, hs e₀, rfl⟩
      let 𝒢 : Finset (Finset (Fin k)) := F'.image Subtype.val
      have h𝒢 : ∀ T ∈ 𝒢, ¬ e₀.1 ⊆ T := by
        intro T hT hsub
        rcases Finset.mem_image.mp hT with ⟨e, heF', rfl⟩
        have hne : e ≠ e₀ := (Finset.mem_erase.mp heF').1
        have hle : #e.1 ≤ #e₀.1 := he₀max e (Finset.mem_erase.mp heF').2
        exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub hle).symm)
      have hsup_le : (⨆ T ∈ 𝒢, loebSub n k T) ⊔ loebLower n k e₀.1 ≤
          (inferInstance : MeasurableSpace (LoebSpace n k)) :=
        sup_le (iSup₂_le fun T _ ↦ loebSub_le n k T) (loebLower_le n k e₀.1)
      have hM_sup : MeasurableSet[(⨆ T ∈ 𝒢, loebSub n k T) ⊔ loebLower n k e₀.1] M := by
        refine MeasurableSet.biInter (Finset.countable_toSet F') fun e heF' ↦ ?_
        have hle : loebSub n k e.1 ≤ (⨆ T ∈ 𝒢, loebSub n k T) ⊔ loebLower n k e₀.1 :=
          (le_iSup₂_of_le (f := fun T _ ↦ loebSub n k T) e.1
            (Finset.mem_image_of_mem _ heF') le_rfl).trans le_sup_left
        exact hle _ (hU_meas e (hs e))
      have hM_amb : MeasurableSet M := hsup_le M hM_sup
      have hIntA : Integrable (A.indicator (1 : LoebSpace n k → ℝ)) μ :=
        (integrable_const (1 : ℝ)).indicator hA_amb
      have hcond_const : μ[A.indicator (1 : LoebSpace n k → ℝ) | loebLower n k e₀.1] =ᵐ[μ]
          fun _ ↦ μ.real A := by
        refine (ae_eq_condExp_of_forall_setIntegral_eq (loebLower_le n k e₀.1) hIntA
          (fun _ _ _ ↦ (integrable_const _).integrableOn) ?_
          stronglyMeasurable_const.aestronglyMeasurable).symm
        intro B hB _
        rw [setIntegral_indicator hA_amb]
        simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
        have hind : μ (A ∩ B) = μ A * μ B := (Indep_iff _ _ _).mp (hU_indep e₀) A B hA_comap hB
        have hreal : μ.real (A ∩ B) = μ.real A * μ.real B := by
          rw [Measure.real_def, Measure.real_def, Measure.real_def, hind,
            ENNReal.toReal_mul]
        rw [Set.inter_comm, hreal, mul_comm]
      have hsplit : (⋂ e ∈ F, U e ⁻¹' s e) = M ∩ A := by
        ext x
        simp only [M, A, Set.mem_inter_iff, Set.mem_iInter, F', Finset.mem_erase]
        constructor
        · intro h
          exact ⟨fun e ⟨_, heF⟩ ↦ h e heF, h e₀ he₀F⟩
        · rintro ⟨h1, h2⟩ e heF
          by_cases he : e = e₀
          · subst he; exact h2
          · exact h1 e ⟨he, heF⟩
      have hreal_eq : μ.real (M ∩ A) = μ.real M * μ.real A := by
        have h1 : μ.real (M ∩ A) = ∫ x in M, A.indicator (1 : LoebSpace n k → ℝ) x ∂μ := by
          rw [setIntegral_indicator hA_amb]
          simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
        have h2 : ∫ x in M, A.indicator (1 : LoebSpace n k → ℝ) x ∂μ =
            ∫ x in M, μ[A.indicator (1 : LoebSpace n k → ℝ) |
              (⨆ T ∈ 𝒢, loebSub n k T) ⊔ loebLower n k e₀.1] x ∂μ :=
          (setIntegral_condExp hsup_le hIntA hM_sup).symm
        have h3 : ∫ x in M, μ[A.indicator (1 : LoebSpace n k → ℝ) |
              (⨆ T ∈ 𝒢, loebSub n k T) ⊔ loebLower n k e₀.1] x ∂μ =
            ∫ x in M, μ[A.indicator (1 : LoebSpace n k → ℝ) | loebLower n k e₀.1] x ∂μ :=
          setIntegral_congr_ae hM_amb
            ((condExp_loeb_eq_lower hn e₀.1 𝒢 h𝒢 hA_sub).mono fun _ hx _ ↦ hx)
        have h4 : ∫ x in M, μ[A.indicator (1 : LoebSpace n k → ℝ) | loebLower n k e₀.1] x ∂μ =
            ∫ x in M, μ.real A ∂μ :=
          setIntegral_congr_ae hM_amb (hcond_const.mono fun _ hx _ ↦ hx)
        rw [h1, h2, h3, h4, setIntegral_const, smul_eq_mul]
      have hmul : μ (M ∩ A) = μ M * μ A := by
        have htr : (μ (M ∩ A)).toReal = (μ M * μ A).toReal := by
          rw [ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def, ← Measure.real_def]
          exact hreal_eq
        exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _)
          (ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _))).mp htr
      have hμA : μ A = unitIntervalMeasure (s e₀) := by
        rw [← hU_dist e₀, Measure.map_apply (hU_amb e₀) (hs e₀)]
      rw [hsplit, hmul, hμA, ih #F' hcard' F' rfl, mul_comm]
      exact Finset.mul_prod_erase F (fun e ↦ unitIntervalMeasure (s e)) he₀F
    · have hFemp : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hFne
      subst hFemp
      simp [μ]

/-! ### Coordinate factorization via Doob–Dynkin -/

private lemma comap_prod_map_id {Ω α β : Type*} [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    (g : Ω → α) :
    @Prod.instMeasurableSpace Ω β (MeasurableSpace.comap g mα) mβ =
      MeasurableSpace.comap (Prod.map g id) (@Prod.instMeasurableSpace α β mα mβ) := by
  change (MeasurableSpace.comap g mα).prod mβ =
    MeasurableSpace.comap (Prod.map g id) (mα.prod mβ)
  simp only [MeasurableSpace.prod, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp]
  rfl

private lemma iSup_comap_eq_comap_pi {Ω ι : Type*} (f : ι → Ω → ℝ) :
    (⨆ i : ι, MeasurableSpace.comap (f i) inferInstance) =
      MeasurableSpace.comap (fun x i ↦ f i x) MeasurableSpace.pi := by
  change (⨆ i : ι, MeasurableSpace.comap (f i) inferInstance) =
    MeasurableSpace.comap (fun x i ↦ f i x)
      (⨆ i : ι, MeasurableSpace.comap (fun v : ι → ℝ ↦ v i) inferInstance)
  rw [MeasurableSpace.comap_iSup]
  refine iSup_congr fun i ↦ ?_
  rw [MeasurableSpace.comap_comp]
  rfl

private lemma iSup_ssubset_comap_eq {Ω : Type*} {k r : ℕ} (S : Finset (Fin k))
    (Y : LowerIdx k r → Ω → ℝ) :
    (⨆ (d : LowerIdx k r) (_ : d.1 ⊂ S), MeasurableSpace.comap (Y d) inferInstance) =
      MeasurableSpace.comap (fun x (d : subIdx (r := r) S) ↦ Y d.1 x) MeasurableSpace.pi := by
  rw [← iSup_comap_eq_comap_pi]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun d hdS ↦ ?_
    have hmem : d ∈ subIdx (r := r) S := by simp [subIdx, hdS]
    exact le_iSup (fun e : subIdx (r := r) S ↦
      MeasurableSpace.comap (Y e.1) inferInstance) ⟨d, hmem⟩
  · refine iSup_le fun e ↦ ?_
    have heS : e.1.1 ⊂ S := (Finset.mem_filter.mp e.2).2
    exact le_iSup₂_of_le (f := fun d _ ↦ MeasurableSpace.comap (Y d) inferInstance) e.1 heS le_rfl

private lemma exists_coord_representation {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {k r : ℕ}
    (Y U : LowerIdx k r → LoebSpace n k → ℝ)
    (Q : LowerIdx k r → LoebSpace n k → ℝ → ℝ)
    (hQ_meas : ∀ e : LowerIdx k r,
      Measurable[@Prod.instMeasurableSpace _ _
        (⨆ (d : LowerIdx k r) (_ : d.1 ⊂ e.1), MeasurableSpace.comap (Y d) inferInstance)
        inferInstance] (Function.uncurry (Q e)))
    (hY_eq : ∀ e : LowerIdx k r,
      Y e =ᵐ[loebMeasure n hn k] fun x ↦ Q e x (U e x)) :
    ∃ Ψ : LowerIdx k r → (LowerIdx k r → ℝ) → ℝ,
      (∀ e : LowerIdx k r, Measurable[coordSubAlgebra (subEqIdx (r := r) e.1)] (Ψ e)) ∧
      (∀ e : LowerIdx k r,
        Y e =ᵐ[loebMeasure n hn k] fun x ↦ Ψ e (fun d ↦ U d x)) := by
  classical
  let μ := loebMeasure n hn k
  let Φ : LoebSpace n k → (LowerIdx k r → ℝ) := fun x d ↦ U d x
  suffices h : ∀ s : ℕ, ∀ e : LowerIdx k r, #e.1 = s →
      ∃ Ψe : (LowerIdx k r → ℝ) → ℝ,
        Measurable[coordSubAlgebra (subEqIdx (r := r) e.1)] Ψe ∧
        Y e =ᵐ[μ] fun x ↦ Ψe (Φ x) by
    choose Ψ hΨ_meas hΨ_ae using fun e : LowerIdx k r ↦ h #e.1 e rfl
    exact ⟨Ψ, hΨ_meas, hΨ_ae⟩
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro e hes
    have hsub_ex : ∀ d : subIdx (r := r) e.1,
        ∃ Ψd : (LowerIdx k r → ℝ) → ℝ,
          Measurable[coordSubAlgebra (subEqIdx (r := r) d.1.1)] Ψd ∧
          Y d.1 =ᵐ[μ] fun x ↦ Ψd (Φ x) := fun d ↦ by
      have hdlt : #d.1.1 < s := by
        rw [← hes]
        exact Finset.card_lt_card (Finset.mem_filter.mp d.2).2
      exact ih #d.1.1 hdlt d.1 rfl
    choose Ψ_sub hΨ_sub_meas hΨ_sub_ae using hsub_ex
    let gY : LoebSpace n k → (subIdx (r := r) e.1 → ℝ) := fun x d ↦ Y d.1 x
    have hQ_comap : Measurable[MeasurableSpace.comap (Prod.map gY id) inferInstance]
        (Function.uncurry (Q e)) := by
      have hm := hQ_meas e
      rwa [iSup_ssubset_comap_eq e.1 Y, comap_prod_map_id gY] at hm
    obtain ⟨he, hhe_meas, hhe_eq⟩ := exists_measurable_comp_of_comap (Prod.map gY id) hQ_comap
    let Ψe : (LowerIdx k r → ℝ) → ℝ := fun ω ↦ he (fun d : subIdx (r := r) e.1 ↦ Ψ_sub d ω, ω e)
    refine ⟨Ψe, ?_, ?_⟩
    · have h1 : Measurable[coordSubAlgebra (subEqIdx (r := r) e.1)]
          (fun ω (d : subIdx (r := r) e.1) ↦ Ψ_sub d ω) := by
        refine @Measurable.of_eval _ _ _ (coordSubAlgebra (subEqIdx (r := r) e.1)) _ _ fun d ↦ ?_
        have hsub : subEqIdx (r := r) d.1.1 ⊆ subEqIdx (r := r) e.1 := by
          intro c hc
          simp only [subEqIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
          exact hc.trans (Finset.mem_filter.mp d.2).2.subset
        exact (hΨ_sub_meas d).mono (coordSubAlgebra_mono hsub) le_rfl
      have h2 : Measurable[coordSubAlgebra (subEqIdx (r := r) e.1)]
          (fun ω : LowerIdx k r → ℝ ↦ ω e) := by
        have he_mem : e ∈ subEqIdx (r := r) e.1 := by simp [subEqIdx]
        have heq : (fun ω : LowerIdx k r → ℝ ↦ ω e) =
            (fun v : subEqIdx (r := r) e.1 → ℝ ↦ v ⟨e, he_mem⟩) ∘
              coordProj (subEqIdx (r := r) e.1) := by
          ext ω; simp
        rw [heq, coordSubAlgebra_def]
        exact (measurable_pi_apply (⟨e, he_mem⟩ : subEqIdx (r := r) e.1)).comp
          (Measurable.of_comap_le le_rfl)
      exact hhe_meas.comp (h1.prodMk h2)
    · have hall : ∀ᵐ x ∂μ, ∀ d : subIdx (r := r) e.1, Y d.1 x = Ψ_sub d (Φ x) :=
        ae_all_iff.mpr hΨ_sub_ae
      filter_upwards [hY_eq e, hall] with x hxeq hallx
      have hQval : Q e x (U e x) = he (gY x, U e x) :=
        congrFun hhe_eq (x, U e x)
      rw [hxeq, hQval]
      dsimp only [Ψe]
      congr 1
      refine Prod.ext ?_ rfl
      ext d
      exact hallx d

/-! ### Conditional-expectation peeling of null intersections -/

private lemma measure_diff_pos_condExp_zero {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {k : ℕ}
    (S : Finset (Fin k)) {A : Set (LoebSpace n k)} (hA : MeasurableSet[loebSub n k S] A) :
    let f := (loebMeasure n hn k)[A.indicator (1 : LoebSpace n k → ℝ) | loebLower n k S]
    loebMeasure n hn k (A \ {x | 0 < f x}) = 0 := by
  intro f
  let μ := loebMeasure n hn k
  let M : Set (LoebSpace n k) := {x | f x ≤ 0}
  have hA_amb : MeasurableSet A := loebSub_le n k S A hA
  have hIntA : Integrable (A.indicator (1 : LoebSpace n k → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hA_amb
  have hM_low : MeasurableSet[loebLower n k S] M := by
    change MeasurableSet[loebLower n k S] (f ⁻¹' Set.Iic 0)
    exact stronglyMeasurable_condExp.measurable measurableSet_Iic
  have hM_amb : MeasurableSet M := loebLower_le n k S M hM_low
  have hEq : A \ {x | 0 < f x} = M ∩ A := by
    ext x; simp [M, Set.mem_sdiff, Set.mem_inter_iff, and_comm]
  have hnonpos : ∫ x in M, f x ∂μ ≤ 0 :=
    setIntegral_nonpos hM_amb fun x hx ↦ hx
  have hreal_eq : μ.real (M ∩ A) = ∫ x in M, f x ∂μ := by
    calc μ.real (M ∩ A)
        = ∫ x in M, A.indicator (1 : LoebSpace n k → ℝ) x ∂μ := by
          rw [setIntegral_indicator hA_amb]
          simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
      _ = ∫ x in M, f x ∂μ := (setIntegral_condExp (loebLower_le n k S) hIntA hM_low).symm
  have hreal_zero : μ.real (M ∩ A) = 0 :=
    le_antisymm (hreal_eq ▸ hnonpos) (by rw [Measure.real_def]; exact ENNReal.toReal_nonneg)
  rw [hEq]
  exact (ENNReal.toReal_eq_zero_iff _).mp hreal_zero |>.resolve_right (measure_ne_top μ _)

private lemma peel_inter_null {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {k r : ℕ}
    (E_F : Finset (Finset (Fin k))) (hEF_card : ∀ S ∈ E_F, #S = r)
    (A : Finset (Fin k) → Set (LoebSpace n k))
    (hA : ∀ S ∈ E_F, MeasurableSet[loebSub n k S] (A S))
    (hzero : loebMeasure n hn k (⋂ S ∈ E_F, A S) = 0) :
    loebMeasure n hn k (⋂ S ∈ E_F,
      {x | 0 < (loebMeasure n hn k)[(A S).indicator (1 : LoebSpace n k → ℝ) |
        loebLower n k S] x}) = 0 := by
  classical
  let μ := loebMeasure n hn k
  let f : Finset (Fin k) → LoebSpace n k → ℝ := fun S ↦
    μ[(A S).indicator (1 : LoebSpace n k → ℝ) | loebLower n k S]
  let B : Finset (Fin k) → Set (LoebSpace n k) := fun S ↦ {x | 0 < f S x}
  have hB_low : ∀ S, MeasurableSet[loebLower n k S] (B S) := fun S ↦ by
    change MeasurableSet[loebLower n k S] (f S ⁻¹' Set.Ioi 0)
    exact stronglyMeasurable_condExp.measurable measurableSet_Ioi
  suffices hT : ∀ T : Finset (Finset (Fin k)), T ⊆ E_F →
      μ ((⋂ S ∈ T, B S) ∩ (⋂ S ∈ E_F \ T, A S)) = 0 by
    simpa only [Finset.sdiff_self, Finset.bot_eq_empty, Finset.notMem_empty, Set.iInter_false,
      Set.iInter_univ, Set.inter_univ] using hT E_F Finset.Subset.rfl
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    simpa only [Finset.notMem_empty, Set.iInter_false, Set.iInter_univ, Set.univ_inter,
      Finset.sdiff_empty] using hzero
  | insert S₀ T hS₀T ih =>
    intro hsub
    have hS₀_mem : S₀ ∈ E_F := hsub (Finset.mem_insert_self S₀ T)
    have hT_sub : T ⊆ E_F := (Finset.subset_insert S₀ T).trans hsub
    let M : Set (LoebSpace n k) := (⋂ S ∈ T, B S) ∩ (⋂ S ∈ E_F \ insert S₀ T, A S)
    have hIH_eq : (⋂ S ∈ T, B S) ∩ (⋂ S ∈ E_F \ T, A S) = M ∩ A S₀ := by
      ext x
      simp only [M, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_sdiff, Finset.mem_insert,
        not_or]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun S ⟨hSE, _, hST⟩ ↦ h2 S ⟨hSE, hST⟩⟩, h2 S₀ ⟨hS₀_mem, hS₀T⟩⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, fun S ⟨hSE, hST⟩ ↦ ?_⟩
        by_cases hEq : S = S₀
        · subst hEq; exact h3
        · exact h2 S ⟨hSE, hEq, hST⟩
    have hGoal_eq : (⋂ S ∈ insert S₀ T, B S) ∩ (⋂ S ∈ E_F \ insert S₀ T, A S) = M ∩ B S₀ := by
      ext x
      simp only [M, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨fun S hST ↦ h1 S (Or.inr hST), h2⟩, h1 S₀ (Or.inl rfl)⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨fun S hS ↦ ?_, h2⟩
        rcases hS with rfl | hST
        · exact h3
        · exact h1 S hST
    have hMA_zero : μ (M ∩ A S₀) = 0 := by rw [← hIH_eq]; exact ih hT_sub
    let 𝒢 : Finset (Finset (Fin k)) := E_F.erase S₀
    have h𝒢 : ∀ S ∈ 𝒢, ¬ S₀ ⊆ S := by
      intro S hS hS₀S
      have hne : S ≠ S₀ := (Finset.mem_erase.mp hS).1
      have hSE : S ∈ E_F := (Finset.mem_erase.mp hS).2
      have hcard : #S ≤ #S₀ := by rw [hEF_card S hSE, hEF_card S₀ hS₀_mem]
      exact hne (Finset.eq_of_subset_of_card_le hS₀S hcard).symm
    have hsup_le : (⨆ S ∈ 𝒢, loebSub n k S) ⊔ loebLower n k S₀ ≤
        (inferInstance : MeasurableSpace (LoebSpace n k)) :=
      sup_le (iSup₂_le fun S _ ↦ loebSub_le n k S) (loebLower_le n k S₀)
    have hM_sup : MeasurableSet[(⨆ S ∈ 𝒢, loebSub n k S) ⊔ loebLower n k S₀] M := by
      refine MeasurableSet.inter ?_ ?_
      · refine MeasurableSet.biInter (Finset.countable_toSet T) fun S hST ↦ ?_
        have hS𝒢 : S ∈ 𝒢 := Finset.mem_erase.mpr ⟨fun hEq ↦ hS₀T (hEq ▸ hST), hT_sub hST⟩
        have hle : loebSub n k S ≤ (⨆ T' ∈ 𝒢, loebSub n k T') ⊔ loebLower n k S₀ :=
          (le_iSup₂_of_le (f := fun T' _ ↦ loebSub n k T') S hS𝒢 le_rfl).trans le_sup_left
        exact hle _ (loebLower_le_loebSub n k S _ (hB_low S))
      · refine MeasurableSet.biInter (Finset.countable_toSet (E_F \ insert S₀ T)) fun S hS ↦ ?_
        have hSE : S ∈ E_F := (Finset.mem_sdiff.mp hS).1
        have hne : S ≠ S₀ := fun hEq ↦
          (Finset.mem_sdiff.mp hS).2 (hEq ▸ Finset.mem_insert_self S₀ T)
        have hS𝒢 : S ∈ 𝒢 := Finset.mem_erase.mpr ⟨hne, hSE⟩
        have hle : loebSub n k S ≤ (⨆ T' ∈ 𝒢, loebSub n k T') ⊔ loebLower n k S₀ :=
          (le_iSup₂_of_le (f := fun T' _ ↦ loebSub n k T') S hS𝒢 le_rfl).trans le_sup_left
        exact hle _ (hA S hSE)
    have hMB_sup : MeasurableSet[(⨆ S ∈ 𝒢, loebSub n k S) ⊔ loebLower n k S₀] (M ∩ B S₀) :=
      hM_sup.inter ((le_sup_right : loebLower n k S₀ ≤ _) (B S₀) (hB_low S₀))
    have hMB_amb : MeasurableSet (M ∩ B S₀) := hsup_le _ hMB_sup
    have hA₀_amb : MeasurableSet (A S₀) := loebSub_le n k S₀ _ (hA S₀ hS₀_mem)
    have hIntA₀ : Integrable ((A S₀).indicator (1 : LoebSpace n k → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator hA₀_amb
    have hint_zero : ∫ x in M ∩ B S₀, f S₀ x ∂μ = 0 := by
      have h1 : ∫ x in M ∩ B S₀, f S₀ x ∂μ =
          ∫ x in M ∩ B S₀, μ[(A S₀).indicator (1 : LoebSpace n k → ℝ) |
            (⨆ S ∈ 𝒢, loebSub n k S) ⊔ loebLower n k S₀] x ∂μ :=
        setIntegral_congr_ae hMB_amb
          ((condExp_loeb_eq_lower hn S₀ 𝒢 h𝒢 (hA S₀ hS₀_mem)).symm.mono fun _ hx _ ↦ hx)
      have h2 : ∫ x in M ∩ B S₀, μ[(A S₀).indicator (1 : LoebSpace n k → ℝ) |
            (⨆ S ∈ 𝒢, loebSub n k S) ⊔ loebLower n k S₀] x ∂μ =
          ∫ x in M ∩ B S₀, (A S₀).indicator (1 : LoebSpace n k → ℝ) x ∂μ :=
        setIntegral_condExp hsup_le hIntA₀ hMB_sup
      have h3 : ∫ x in M ∩ B S₀, (A S₀).indicator (1 : LoebSpace n k → ℝ) x ∂μ =
          μ.real (M ∩ B S₀ ∩ A S₀) := by
        rw [setIntegral_indicator hA₀_amb]
        simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
      have hnull : μ (M ∩ B S₀ ∩ A S₀) = 0 :=
        measure_mono_null
          (show M ∩ B S₀ ∩ A S₀ ⊆ M ∩ A S₀ from fun _ ⟨⟨hxM, _⟩, hxA⟩ ↦ ⟨hxM, hxA⟩) hMA_zero
      rw [h1, h2, h3, Measure.real_def, hnull, ENNReal.toReal_zero]
    have hnonneg : 0 ≤ᵐ[μ.restrict (M ∩ B S₀)] f S₀ := by
      change ∀ᵐ x ∂μ.restrict (M ∩ B S₀), 0 ≤ f S₀ x
      rw [ae_restrict_iff' hMB_amb]
      exact Eventually.of_forall fun x ⟨_, hxB⟩ ↦ le_of_lt hxB
    have hae_zero : f S₀ =ᵐ[μ.restrict (M ∩ B S₀)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnonneg integrable_condExp.integrableOn).mp hint_zero
    have hae_zero' : ∀ᵐ x ∂μ, x ∈ M ∩ B S₀ → f S₀ x = 0 := by
      rw [← ae_restrict_iff' hMB_amb]
      exact hae_zero
    rw [hGoal_eq]
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae_zero')
    intro hfx
    exact ne_of_gt hx.2 (hfx hx)

/-! ### Infinitary Loeb hypergraph removal -/

private lemma infinitary_loeb_removal {n : ℕ → ℕ} (hn : ∀ m, 0 < n m)
    (hgrow : Tendsto n atTop atTop) {k r : ℕ} (hr : 2 ≤ r)
    (E_F : Finset (Finset (Fin k))) (hEF_card : ∀ S ∈ E_F, #S = r) (hEF_ne : E_F.Nonempty)
    (E : ∀ S : Finset (Fin k), ∀ m, Finset (S → Fin (n m)))
    (hzero : loebMeasure n hn k (⋂ S ∈ E_F, internalSet S (E S)) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ E' : ∀ S : Finset (Fin k), ∀ m, Finset (S → Fin (n m)),
      (∀ S ∈ E_F, ∀ m, E' S m ⊆ E S m) ∧
      (⋂ S ∈ E_F, internalSet S (E' S)) = ∅ ∧
      ∀ᶠ m in (freeUltrafilter : Filter ℕ),
        ∑ S ∈ E_F, (#(E S m \ E' S m) : ℝ) / (n m : ℝ) ^ r < ε := by
  classical
  let μ := loebMeasure n hn k
  -- Step 1: Extract the top-down countable internal σ-algebra coding hierarchy
  obtain ⟨_, 𝒞, _, _, h𝒞_mem, _, hF_meas, hCDF_meas⟩ :=
    exists_coded_sigma_level hn E_F hEF_card E r le_rfl
  let Y : LowerIdx k r → LoebSpace n k → ℝ := fun e ↦ cantorCode (𝒞 e)
  have hY_sub : ∀ e : LowerIdx k r, Measurable[loebSub n k e.1] (Y e) := fun e ↦ by
    refine (measurable_cantorCode (𝒞 e)).mono ?_ le_rfl
    rw [loebSub_eq]
    refine MeasurableSpace.generateFrom_mono ?_
    rintro _ ⟨j, rfl⟩
    exact h𝒞_mem e j
  -- Step 2: Generate independent Loeb uniform noise and apply distributional coding at each `e`
  have hUQ_ex : ∀ e : LowerIdx k r,
      ∃ (Ue : LoebSpace n k → ℝ) (Qe : LoebSpace n k → ℝ → ℝ),
        Measurable[loebSub n k e.1] Ue ∧
        μ.map Ue = unitIntervalMeasure ∧
        Indep (MeasurableSpace.comap Ue inferInstance) (loebLower n k e.1) μ ∧
        Measurable[@Prod.instMeasurableSpace _ _
          (⨆ (d : LowerIdx k r) (_ : d.1 ⊂ e.1), MeasurableSpace.comap (Y d) inferInstance)
          inferInstance] (Function.uncurry Qe) ∧
        Y e =ᵐ[μ] fun x ↦ Qe x (Ue x) := fun e ↦ by
    obtain ⟨We, hWe_meas, hWe_dist, hWe_indep⟩ :=
      exists_indep_uniform_loeb hn hgrow e.2.1 (𝒞 e) (h𝒞_mem e)
    rw [← comap_cantorCode_eq_generateFrom (𝒞 e)] at hWe_indep
    have hℳℬ : (⨆ (d : LowerIdx k r) (_ : d.1 ⊂ e.1),
        MeasurableSpace.comap (Y d) inferInstance) ≤ loebLower n k e.1 :=
      iSup₂_le fun d hde ↦ (hY_sub d).comap_le.trans (loebSub_le_loebLower hde)
    have hCDF_e : ∀ q : ℚ, ∃ F₀ : LoebSpace n k → ℝ,
        Measurable[⨆ (d : LowerIdx k r) (_ : d.1 ⊂ e.1),
          MeasurableSpace.comap (Y d) inferInstance] F₀ ∧
        F₀ =ᵐ[μ] μ[(Y e ⁻¹' Set.Iic (q : ℝ)).indicator (1 : LoebSpace n k → ℝ) |
          loebLower n k e.1] := fun q ↦
      ⟨_, hCDF_meas e (by omega) q, EventuallyEq.rfl⟩
    exact exists_distributional_transform hℳℬ (loebLower_le_loebSub n k e.1)
      (loebSub_le n k e.1) (hY_sub e) (cantorCode_mem_Icc (𝒞 e))
      hWe_meas hWe_dist hWe_indep hCDF_e
  choose U Q hU_meas hU_dist hU_indep hQ_meas hY_eq using hUQ_ex
  let Φ : LoebSpace n k → (LowerIdx k r → ℝ) := fun x e ↦ U e x
  have hΦ_meas : Measurable Φ :=
    Measurable.of_eval fun e ↦ (hU_meas e).mono (loebSub_le n k e.1) le_rfl
  have hΦ_map : μ.map Φ = Measure.pi (fun _ : LowerIdx k r ↦ unitIntervalMeasure) :=
    joint_map_eq_pi hn U hU_meas hU_dist hU_indep
  -- Step 3: Coordinate representation of `Y e` and top-level conditional expectations `f S`
  obtain ⟨Ψ, hΨ_meas, hΨ_ae⟩ := exists_coord_representation hn Y U Q hQ_meas hY_eq
  let f : Finset (Fin k) → LoebSpace n k → ℝ := fun S ↦
    μ[(internalSet S (E S)).indicator (1 : LoebSpace n k → ℝ) | loebLower n k S]
  let B : Finset (Fin k) → Set (LoebSpace n k) := fun S ↦ {x | 0 < f S x}
  have hg_ex : ∀ S : E_F, ∃ gS : (LowerIdx k r → ℝ) → ℝ,
      Measurable[coordSubAlgebra (subIdx (r := r) S.1)] gS ∧
      f S.1 =ᵐ[μ] fun x ↦ gS (Φ x) := fun S ↦ by
    let gY : LoebSpace n k → (subIdx (r := r) S.1 → ℝ) := fun x e ↦ Y e.1 x
    have hf_comap : Measurable[MeasurableSpace.comap gY inferInstance] (f S.1) := by
      have hm := hF_meas S.1 S.2
      rwa [iSup_ssubset_comap_eq S.1 Y] at hm
    obtain ⟨hS, hhS_meas, hhS_eq⟩ := exists_measurable_comp_of_comap gY hf_comap
    let gS : (LowerIdx k r → ℝ) → ℝ := fun ω ↦ hS (fun e : subIdx (r := r) S.1 ↦ Ψ e.1 ω)
    refine ⟨gS, ?_, ?_⟩
    · refine hhS_meas.comp (@Measurable.of_eval _ _ _
        (coordSubAlgebra (subIdx (r := r) S.1)) _ _ fun e ↦ ?_)
      have hsub : subEqIdx (r := r) e.1.1 ⊆ subIdx (r := r) S.1 := by
        intro c hc
        simp only [subEqIdx, subIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        exact lt_of_le_of_lt hc (Finset.mem_filter.mp e.2).2
      exact (hΨ_meas e.1).mono (coordSubAlgebra_mono hsub) le_rfl
    · have hall : ∀ᵐ x ∂μ, ∀ e : subIdx (r := r) S.1, Y e.1 x = Ψ e.1 (Φ x) :=
        ae_all_iff.mpr fun e ↦ hΨ_ae e.1
      filter_upwards [hall] with x hallx
      have hval : f S.1 x = hS (gY x) := congrFun hhS_eq x
      rw [hval]
      dsimp only [gS]
      congr 1
      ext e
      exact hallx e
  choose gTilde hgTilde_meas hgTilde_ae using hg_ex
  let BTilde : E_F → Set (LowerIdx k r → ℝ) := fun S ↦ {ω | 0 < gTilde S ω}
  have hBTilde_meas : ∀ S : E_F, MeasurableSet[coordSubAlgebra (subIdx (r := r) S.1)] (BTilde S) :=
    fun S ↦ hgTilde_meas S measurableSet_Ioi
  have hB_ae_eq : ∀ S : E_F, B S.1 =ᵐ[μ] Φ ⁻¹' BTilde S := fun S ↦ by
    filter_upwards [hgTilde_ae S] with x hx
    simp only [B, BTilde, Set.mem_ofPred_eq, Set.mem_preimage, hx]
  -- Step 4: Peel `internalSet S (E S)` to `B S` and transfer null intersection to the product cube
  have hpeel : μ (⋂ S ∈ E_F, B S) = 0 :=
    peel_inter_null hn E_F hEF_card (fun S ↦ internalSet S (E S))
      (fun S _ ↦ measurableSet_loebSub_internalSet S (E S)) hzero
  let ℱ : Finset (Finset (LowerIdx k r)) := E_F.image (subIdx (r := r))
  have hSOf_ex : ∀ T : ℱ, ∃ S : E_F, subIdx (r := r) S.1 = T.1 := fun T ↦ by
    rcases Finset.mem_image.mp T.2 with ⟨S, hSE, hST⟩
    exact ⟨⟨S, hSE⟩, hST⟩
  choose SOf hSOf using hSOf_ex
  have hSOf_subIdx : ∀ S : E_F,
      SOf ⟨subIdx (r := r) S.1, Finset.mem_image_of_mem _ S.2⟩ = S := fun S ↦ by
    let T : ℱ := ⟨subIdx (r := r) S.1, Finset.mem_image_of_mem _ S.2⟩
    have hEq := subIdx_injective hr (hEF_card (SOf T).1 (SOf T).2) (hEF_card S.1 S.2) (hSOf T)
    exact Subtype.ext hEq
  let Bprod : ℱ → Set (LowerIdx k r → ℝ) := fun T ↦ BTilde (SOf T)
  have hBprod_meas : ∀ T : ℱ, MeasurableSet[coordSubAlgebra T.1] (Bprod T) := fun T ↦ by
    rw [← hSOf T]
    exact hBTilde_meas (SOf T)
  have hBprod_inter_eq : (⋂ T : ℱ, Bprod T) = ⋂ S : E_F, BTilde S := by
    ext ω
    simp only [Set.mem_iInter, Bprod]
    constructor
    · intro h S
      have h1 := h ⟨subIdx (r := r) S.1, Finset.mem_image_of_mem _ S.2⟩
      rwa [hSOf_subIdx S] at h1
    · intro h T
      exact h (SOf T)
  have hBprod_zero : Measure.pi (fun _ : LowerIdx k r ↦ unitIntervalMeasure) (⋂ T : ℱ, Bprod T) =
      0 := by
    have hmeas_inter : MeasurableSet (⋂ T : ℱ, Bprod T) :=
      MeasurableSet.iInter fun T ↦ coordSubAlgebra_le T.1 _ (hBprod_meas T)
    rw [← hΦ_map, Measure.map_apply hΦ_meas hmeas_inter, hBprod_inter_eq, Set.preimage_iInter]
    have hae_inter : (⋂ S : E_F, Φ ⁻¹' BTilde S) =ᵐ[μ] ⋂ S ∈ E_F, B S := by
      have hall : ∀ᵐ x ∂μ, ∀ S : E_F, x ∈ Φ ⁻¹' BTilde S ↔ x ∈ B S.1 :=
        ae_all_iff.mpr fun S ↦ (hB_ae_eq S).symm
      filter_upwards [hall] with x hx
      simp only [Set.mem_iInter]
      exact ⟨fun h S hS ↦ (hx ⟨S, hS⟩).mp (h ⟨S, hS⟩), fun h S ↦ (hx S).mpr (h S.1 S.2)⟩
    rw [measure_congr hae_inter]
    exact hpeel
  -- Step 5: Apply product-space hypergraph removal and pull back to Loeb space
  obtain ⟨Fprod, hFprod_sub, hFprod_meas, hFprod_null, hFprod_emp⟩ :=
    product_hypergraph_removal ℱ Bprod hBprod_meas hBprod_zero
  let Fset : E_F → Set (LoebSpace n k) := fun S ↦
    Φ ⁻¹' Fprod ⟨subIdx (r := r) S.1, Finset.mem_image_of_mem _ S.2⟩
  have hFset_meas : ∀ S : E_F, MeasurableSet[loebSub n k S.1] (Fset S) := fun S ↦ by
    let T : ℱ := ⟨subIdx (r := r) S.1, Finset.mem_image_of_mem _ S.2⟩
    rcases (measurableSet_coordSubAlgebra_iff.mp (hFprod_meas T)) with ⟨K, hK_meas, hK_eq⟩
    have hpre : Fset S = (coordProj (subIdx (r := r) S.1) ∘ Φ) ⁻¹' K := by
      dsimp only [Fset]
      rw [← hK_eq]
      rfl
    rw [hpre]
    have hcomp_meas : Measurable[loebSub n k S.1] (coordProj (subIdx (r := r) S.1) ∘ Φ) := by
      refine @Measurable.of_eval _ _ _ (loebSub n k S.1) _ _ fun e ↦ ?_
      have hesub : e.1.1 ⊆ S.1 := (Finset.mem_filter.mp e.2).2.subset
      have heq : (fun x ↦ (coordProj (subIdx (r := r) S.1) ∘ Φ) x e) = U e.1 := by
        ext x; simp [Φ]
      rw [heq]
      exact (hU_meas e.1).mono (loebSub_mono hesub) le_rfl
    exact hcomp_meas hK_meas
  have hFset_null : ∀ S : E_F, μ (internalSet S.1 (E S.1) \ Fset S) = 0 := fun S ↦ by
    let T : ℱ := ⟨subIdx (r := r) S.1, Finset.mem_image_of_mem _ S.2⟩
    have h1 : μ (internalSet S.1 (E S.1) \ B S.1) = 0 :=
      measure_diff_pos_condExp_zero hn S.1 (measurableSet_loebSub_internalSet S.1 (E S.1))
    have h2 : μ (B S.1 \ Φ ⁻¹' BTilde S) = 0 := by
      refine measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) (ae_iff.mp (hB_ae_eq S))
      intro heq
      exact hx2 (heq.mp hx1)
    have h3 : μ (Φ ⁻¹' BTilde S \ Fset S) = 0 := by
      have hdiff : Φ ⁻¹' BTilde S \ Fset S = Φ ⁻¹' (Bprod T \ Fprod T) := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_preimage, Fset, Bprod, T, hSOf_subIdx S]
      have hmeas_diff : MeasurableSet (Bprod T \ Fprod T) :=
        (coordSubAlgebra_le T.1 _ (hBprod_meas T)).diff (coordSubAlgebra_le T.1 _ (hFprod_meas T))
      rw [hdiff, ← Measure.map_apply hΦ_meas hmeas_diff, hΦ_map]
      exact hFprod_null T
    have hsub : internalSet S.1 (E S.1) \ Fset S ⊆
        (internalSet S.1 (E S.1) \ B S.1) ∪ (B S.1 \ Φ ⁻¹' BTilde S) ∪
          (Φ ⁻¹' BTilde S \ Fset S) := by
      intro x ⟨hxE, hxnotF⟩
      by_cases hxB : x ∈ B S.1
      · by_cases hxBT : x ∈ Φ ⁻¹' BTilde S
        · exact Or.inr ⟨hxBT, hxnotF⟩
        · exact Or.inl (Or.inr ⟨hxB, hxBT⟩)
      · exact Or.inl (Or.inl ⟨hxE, hxB⟩)
    exact measure_mono_null hsub (measure_union_null (measure_union_null h1 h2) h3)
  have hFset_emp : (⋂ S : E_F, Fset S) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hx
    have hmem : Φ x ∈ ⋂ T : ℱ, Fprod T := by
      refine Set.mem_iInter.mpr fun T ↦ ?_
      have h1 := hx (SOf T)
      have hTeq : (⟨subIdx (r := r) (SOf T).1, Finset.mem_image_of_mem _ (SOf T).2⟩ : ℱ) = T :=
        Subtype.ext (hSOf T)
      simpa only [Fset, Set.mem_preimage, hTeq] using h1
    rw [hFprod_emp] at hmem
    exact hmem
  -- Step 6: Inner-approximate each `Fset S` by an internal subset `E' S ⊆ E S`
  have hη_pos : 0 < ε / (#E_F : ℝ) := by
    have hcard_pos : (0 : ℝ) < (#E_F : ℝ) := by exact_mod_cast hEF_ne.card_pos
    positivity
  choose E'_sub hE'_sub hE'_inF hE'_dens using fun S : E_F ↦
    exists_internal_subset_of_ae_subset hn S.1 (E S.1) (hFset_meas S) (hFset_null S) hη_pos
  let E' : ∀ S : Finset (Fin k), ∀ m, Finset (S → Fin (n m)) := fun S m ↦
    if h : S ∈ E_F then E'_sub ⟨S, h⟩ m else ∅
  refine ⟨E', fun S hS m ↦ by simpa only [E', hS, ↓reduceDIte] using hE'_sub ⟨S, hS⟩ m, ?_, ?_⟩
  · refine Set.eq_empty_of_subset ?_ hFset_emp
    intro x hx
    refine Set.mem_iInter.mpr fun S ↦ ?_
    have hxS := Set.mem_iInter₂.mp hx S.1 S.2
    have hEq : internalSet S.1 (E' S.1) = internalSet S.1 (E'_sub S) := by
      congr 1; ext m; simp [E', S.2]
    exact hE'_inF S (hEq ▸ hxS)
  · have hall : ∀ᶠ m in (freeUltrafilter : Filter ℕ),
        ∀ S ∈ E_F, (#(E S m \ E' S m) : ℝ) / (n m : ℝ) ^ r < ε / (#E_F : ℝ) := by
      refine Filter.eventually_all_finset E_F |>.mpr fun S hS ↦ ?_
      filter_upwards [hE'_dens ⟨S, hS⟩] with m hm
      have hEq : E' S m = E'_sub ⟨S, hS⟩ m := by simp [E', hS]
      rw [hEq, ← hEF_card S hS]
      exact hm
    filter_upwards [hall] with m hm
    calc ∑ S ∈ E_F, (#(E S m \ E' S m) : ℝ) / (n m : ℝ) ^ r
        < ∑ _S ∈ E_F, ε / (#E_F : ℝ) := Finset.sum_lt_sum_of_nonempty hEF_ne hm
      _ = (#E_F : ℝ) * (ε / (#E_F : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ε := mul_div_cancel₀ ε (by exact_mod_cast hEF_ne.card_pos.ne')

/-! ### Finitary `r`-uniform partite hypergraph removal (`2 ≤ r`) -/

/-- **Partite `r`-Uniform Hypergraph Removal Lemma (`2 ≤ r`)**: for every `2 ≤ r`, every nonempty
family `E_F` of `r`-subsets of `Fin k`, and every `ε > 0`, there exists `δ > 0` such that any
`k`-partite `r`-uniform hypergraph `H` on vertex classes `Fin N` (`N > 0`) with at most
`δ * N ^ k` partite copies of `E_F` can be made copy-free by deleting subsets `H S \ H' S` of
total normalized edge density at most `ε`. -/
theorem partite_hypergraph_removal {k r : ℕ} (hr : 2 ≤ r)
    (E_F : Finset (Finset (Fin k))) (hEF_card : ∀ S ∈ E_F, #S = r)
    (hEF_ne : E_F.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (N : ℕ), 0 < N →
      ∀ (H : ∀ S : Finset (Fin k), Finset (S → Fin N)),
        (#(Finset.univ.filter fun x : Fin k → Fin N ↦
          ∀ S ∈ E_F, (fun i : S ↦ x i.1) ∈ H S) : ℝ) ≤ δ * (N : ℝ) ^ k →
        ∃ H' : ∀ S : Finset (Fin k), Finset (S → Fin N),
          (∀ S ∈ E_F, H' S ⊆ H S) ∧
          (∑ S ∈ E_F, (#(H S \ H' S) : ℝ) / (N : ℝ) ^ r) ≤ ε ∧
          ∀ x : Fin k → Fin N, ¬ ∀ S ∈ E_F, (fun i : S ↦ x i.1) ∈ H' S := by
  by_contra hcontra
  push Not at hcontra
  choose n hn E_raw hcopy hno using fun m : ℕ ↦
    hcontra (1 / (2 * ((m : ℝ) + 1) ^ (k + 1))) (by positivity)
  have hn_gt : ∀ m : ℕ, m + 1 < n m := fun m ↦ by
    by_contra hle
    push Not at hle
    have hhas : ∃ x : Fin k → Fin (n m), ∀ S ∈ E_F, (fun i : S ↦ x i.1) ∈ E_raw m S :=
      hno m (E_raw m) (fun _ _ ↦ Finset.Subset.rfl) (by simp [hε.le])
    rcases hhas with ⟨x₀, hx₀⟩
    have hle_copy : (1 : ℝ) ≤ (1 / (2 * ((m : ℝ) + 1) ^ (k + 1))) * (n m : ℝ) ^ k := by
      refine le_trans ?_ (hcopy m)
      have hpos : ∀ (dp : DecidablePred fun x : Fin k → Fin (n m) ↦
          ∀ S ∈ E_F, (fun i : S ↦ x i.1) ∈ E_raw m S),
          1 ≤ #(@Finset.filter _ _ dp Finset.univ) := fun dp ↦
        Finset.card_pos.mpr ⟨x₀, (@Finset.mem_filter _ _ dp Finset.univ x₀).mpr
          ⟨Finset.mem_univ _, hx₀⟩⟩
      exact_mod_cast hpos _
    have hn_le : (n m : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hle
    have hpow_le : (n m : ℝ) ^ k ≤ ((m : ℝ) + 1) ^ k :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le k
    have hbound : (1 / (2 * ((m : ℝ) + 1) ^ (k + 1))) * (n m : ℝ) ^ k ≤ 1 / 2 := by
      calc (1 / (2 * ((m : ℝ) + 1) ^ (k + 1))) * (n m : ℝ) ^ k
          ≤ (1 / (2 * ((m : ℝ) + 1) ^ (k + 1))) * ((m : ℝ) + 1) ^ k :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = 1 / (2 * ((m : ℝ) + 1)) := by
            rw [pow_succ]
            have hpos : (0 : ℝ) < ((m : ℝ) + 1) ^ k := by positivity
            field_simp [hpos.ne']
        _ ≤ 1 / 2 := by
            have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
            exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    linarith [hle_copy, hbound]
  have hgrow : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun m ↦ Nat.le_of_lt (Nat.lt_of_succ_lt (hn_gt m))) tendsto_id
  let E : ∀ S : Finset (Fin k), ∀ m, Finset (S → Fin (n m)) := fun S m ↦ E_raw m S
  obtain ⟨D, hD_eq, hD_mem⟩ :=
    biInter_internalSet_eq_sub E_F (Finset.univ : Finset (Fin k)) (fun S ↦ S)
      (fun S _ ↦ Finset.subset_univ S) E
  have hD_card : ∀ (m : ℕ) (dp : DecidablePred fun x : Fin k → Fin (n m) ↦
      ∀ S ∈ E_F, (fun i : S ↦ x i.1) ∈ E_raw m S),
      #(D m) = #(@Finset.filter _ _ dp Finset.univ) := fun m dp ↦ by
    refine Finset.card_bij (fun u _ ↦ fun i : Fin k ↦ u ⟨i, Finset.mem_univ i⟩) ?_ ?_ ?_
    · intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun S hS ↦ (hD_mem m u).mp hu S hS⟩
    · intro u₁ _ u₂ _ hEq
      funext ⟨i, _⟩
      exact congrFun hEq i
    · intro x hx
      refine ⟨fun i ↦ x i.1, (hD_mem m _).mpr fun S hS ↦ (Finset.mem_filter.mp hx).2 S hS, rfl⟩
  have hzero : loebMeasure n hn k (⋂ S ∈ E_F, internalSet S (E S)) = 0 := by
    rw [hD_eq]
    have hdens_le : ∀ m, (#(D m) : ℝ) / (n m : ℝ) ^ #(Finset.univ : Finset (Fin k)) ≤
        1 / ((m : ℝ) + 1) := fun m ↦ by
      rw [Finset.card_univ, Fintype.card_fin]
      have hpos : (0 : ℝ) < (n m : ℝ) ^ k := by have := hn m; positivity
      rw [div_le_iff₀ hpos]
      have h1 : (#(D m) : ℝ) ≤ (1 / (2 * ((m : ℝ) + 1) ^ (k + 1))) * (n m : ℝ) ^ k := by
        refine le_trans ?_ (hcopy m)
        exact_mod_cast le_of_eq (hD_card m _)
      have hle_coeff : 1 / (2 * ((m : ℝ) + 1) ^ (k + 1)) ≤ 1 / ((m : ℝ) + 1) := by
        refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
        have h1ge : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ k :=
          one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
        rw [pow_succ']
        nlinarith [show (0 : ℝ) < (m : ℝ) + 1 by positivity]
      exact h1.trans (mul_le_mul_of_nonneg_right hle_coeff hpos.le)
    have htop_zero : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ
      refine ⟨M, fun m hm ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      have hle : (M : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hm
      exact (div_le_div_of_nonneg_left zero_le_one (by positivity) hle).trans_lt hM
    have hdens_tend : Tendsto (fun m ↦ (#(D m) : ℝ) / (n m : ℝ) ^ #(Finset.univ : Finset (Fin k)))
        (freeUltrafilter : Filter ℕ) (𝓝 0) :=
      squeeze_zero (fun m ↦ by positivity) hdens_le
        (htop_zero.mono_left freeUltrafilter_le_atTop)
    have hreal_zero : (loebMeasure n hn k).real (internalSet (Finset.univ : Finset (Fin k)) D) =
        0 := by
      rw [loebMeasure_real_internalSet]
      have hlim := (tendsto_ultraLim_of_bdd (Eventually.of_forall fun m ↦
        density_mem_Icc (hn m) Finset.univ (D m))).1
      exact tendsto_nhds_unique hlim hdens_tend
    exact (ENNReal.toReal_eq_zero_iff _).mp hreal_zero |>.resolve_right
      (measure_ne_top (loebMeasure n hn k) _)
  obtain ⟨E', hE'_sub, hE'_emp, hE'_dens⟩ :=
    infinitary_loeb_removal hn hgrow hr E_F hEF_card hEF_ne E hzero hε
  obtain ⟨D', hD'_eq, hD'_mem⟩ :=
    biInter_internalSet_eq_sub E_F (Finset.univ : Finset (Fin k)) (fun S ↦ S)
      (fun S _ ↦ Finset.subset_univ S) E'
  rw [hD'_eq, internalSet_eq_empty_iff hn] at hE'_emp
  obtain ⟨m, hm_emp, hm_dens⟩ := (hE'_emp.and hE'_dens).exists
  obtain ⟨x, hx⟩ := hno m (fun S ↦ E' S m) (fun S hS ↦ hE'_sub S hS m) hm_dens.le
  have hmem : (fun i : (Finset.univ : Finset (Fin k)) ↦ x i.1) ∈ D' m :=
    (hD'_mem m _).mpr fun S hS ↦ hx S hS
  rw [hm_emp] at hmem
  exact Finset.notMem_empty _ hmem

end TauCeti.UniformHypergraph
