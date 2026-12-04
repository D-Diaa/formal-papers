module

public import PaperLib.Dynamics.Ergodic.JewettKriegerFdn.CantorSubshiftModel
public import PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselCountableCompactification
public import PaperLib.Dynamics.Ergodic.JewettKriegerFdn.RokhlinTowerUniformPartitions

import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselStageInduction
import PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselUniformBridge
import PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselTowerLift
import PaperLib.Dynamics.Ergodic.JewettKriegerFdn.UniformBlockRefinement
import PaperLib.MeasureTheory.Constructions.StandardBorelProbability

/-!
# Hansel's Strictly Uniform Topological Model Theorem

This module proves Hansel's theorem (Hansel 1974, Theorem 1) unconditionally under standard Lean
axioms: every invertible measure-preserving transformation `e : X ≃ᵐ X` on a standard Borel
probability space `(X, μ)` — without any ergodicity or aperiodicity assumption — admits a compact
metric Borel space `Y` and a homeomorphism `S : Y ≃ₜ Y` that is a strictly uniform topological
model for `(X, μ, e)`.

## Main results

* `hansel_exists_uniformCauchy_posFreq_separating`: constructs a separating sequence of measurable
  binary observables `Q : ℕ → X → Bool` and a full-measure two-sided `e`-invariant Borel subset
  `X₀ ⊆ X` with uniformly Cauchy finite-prefix empirical word frequencies and uniform positive
  lower frequency bounds for every aperiodic invertible measure-preserving transformation on a
  standard Borel probability space.
* `hansel_exists_strictlyUniformModel_aperiodic`: strictly uniform compact metric Borel Cantor
  subshift model for every aperiodic invertible measure-preserving transformation.
* `hansel_exists_strictlyUniformModel`: full unconditional Hansel theorem combining the aperiodic
  construction with the periodic-component decomposition and countable one-point compactification.

## References

* G. Hansel, *Strict uniformity in ergodic theory*, Mathematische Zeitschrift 135 (1974),
  221–248. DOI: `10.1007/BF01215027`.
* G. Hansel and J.-P. Raoult, *Ergodicity, uniformity and unique ergodicity*, Indiana University
  Mathematics Journal 23 (1973), no. 3, 221–237. DOI: `10.1512/iumj.1974.23.23019`.
* W. Krieger, *On unique ergodicity*, in Proceedings of the Sixth Berkeley Symposium on
  Mathematical Statistics and Probability, Vol. II: Probability Theory, University of California
  Press, 1972, pp. 327–346. DOI: `10.1525/9780520423671-022`.
-/

public section

namespace PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselCapstone

open Filter Function MeasureTheory Set
open scoped Topology ENNReal
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.RokhlinTowerUniformPartitions
  (itineraryWord wordFreq wordFreq_eq_card_div)
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.BlockConcatenation
  (IsConcatOf abs_wordFreq_sub_le_of_subword_of_isConcatOf)
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.CantorSubshiftModel
  (cantorShiftMetricSpace cantorSubshiftHomeomorph prefixPartition)
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.UniformBlockRefinement
  (measurable_zpow_toEquiv pow_toEquiv_apply zpow_negSucc_toEquiv_apply)
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselTowerCore
  (HTowerStage)
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselTowerLift
  (exists_hStageZero_minHeight)
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselStageInduction
  (exists_next_hTowerStage)
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselUniformBridge
  (isStrictlyUniformModel_of_uniformCauchy_posFreq_sequence)
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselCountableCompactification
  (exists_strictlyUniformModel_of_aperiodic_model)

/-! ### 1. Separating Binary Observables, Projections, and Borel–Cantelli Stabilization -/

section Helpers

private lemma exists_measurable_injective_nat_bool
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] :
    ∃ f : X → ℕ → Bool, (∀ j, Measurable (fun x => f x j)) ∧ Function.Injective f := by
  classical
  let ι : X → ℝ := embeddingReal X
  have hι_meas : Measurable ι := measurable_embeddingReal X
  have hι_inj : Function.Injective ι := (measurableEmbedding_embeddingReal X).injective
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  let f : X → ℕ → Bool := fun x j => if ι x < (q j : ℝ) then true else false
  refine ⟨f, fun j => ?_, fun x y hxy => ?_⟩
  · exact Measurable.ite (measurableSet_Iio.preimage hι_meas) measurable_const measurable_const
  · by_contra hne
    have hsep : ∀ {a b : X}, ι a < ι b → f a ≠ f b := fun hlt heq => by
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
      obtain ⟨j, rfl⟩ := hq r
      have h := congrFun heq j
      simp only [f, hr1, ite_true, not_lt.mpr hr2.le, ite_false] at h
      exact Bool.noConfusion h
    rcases lt_or_gt_of_ne (fun h => hne (hι_inj h)) with hlt | hgt
    · exact hsep hlt hxy
    · exact hsep hgt hxy.symm

private def projFin {k n : ℕ} (hkn : k ≤ n) (v : Fin (n + 1) → Bool) : Fin (k + 1) → Bool :=
  fun i => v ⟨i.1, by omega⟩

private lemma summable_div_two_pow (c : ℝ) (k : ℕ) :
    Summable (fun j : ℕ => c / (2 : ℝ) ^ (k + j)) := by
  have h1 : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  refine (h1.mul_left (c / (2 : ℝ) ^ k)).congr fun j => ?_
  rw [pow_add, div_pow, one_pow]; field_simp

private lemma tsum_div_two_pow (c : ℝ) (k : ℕ) :
    ∑' j : ℕ, c / (2 : ℝ) ^ (k + j) = 2 * c / (2 : ℝ) ^ k := by
  have hts : ∑' j : ℕ, (1 / 2 : ℝ) ^ j = 2 := by
    rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]; norm_num
  calc ∑' j : ℕ, c / (2 : ℝ) ^ (k + j)
      = ∑' j : ℕ, (c / (2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ j := by
        congr 1; ext j; rw [pow_add, div_pow, one_pow]; field_simp
    _ = (c / (2 : ℝ) ^ k) * ∑' j : ℕ, (1 / 2 : ℝ) ^ j := tsum_mul_left
    _ = 2 * c / (2 : ℝ) ^ k := by rw [hts]; ring

private lemma wordFreq_nonneg {X α : Type*} [MeasurableSpace X]
    (e : X ≃ᵐ X) (π : X → α) (L : ℕ) (w : Fin L → α) (W : ℕ) (x : X) :
    0 ≤ wordFreq e π L w W x := by
  classical
  rw [wordFreq_eq_card_div]
  positivity

private lemma wordFreq_eq_sum_of_itinerary_eq {X α β : Type*} [MeasurableSpace X]
    [Fintype α] [DecidableEq β]
    (e : X ≃ᵐ X) (π₁ : X → β) (π₂ : X → α) (φ : α → β)
    (L W : ℕ) (w : Fin L → β) (x : X)
    (hmatch : itineraryWord e π₁ (W + L) x = φ ∘ itineraryWord e π₂ (W + L) x) :
    wordFreq e π₁ L w W x =
      ∑ v ∈ (Finset.univ : Finset (Fin L → α)).filter (fun v => φ ∘ v = w),
        wordFreq e π₂ L v W x := by
  classical
  have hstep : ∀ k : Fin W,
      itineraryWord e π₁ L (e^[k.1] x) = φ ∘ itineraryWord e π₂ L (e^[k.1] x) := fun k => by
    funext j
    have hkj := congrFun hmatch ⟨k.1 + j.1, by omega⟩
    change π₁ (e^[j.1] (e^[k.1] x)) = φ (π₂ (e^[j.1] (e^[k.1] x)))
    rw [← Function.iterate_add_apply, add_comm]
    exact hkj
  simp only [wordFreq_eq_card_div, ← Finset.sum_div, ← Nat.cast_sum]
  congr 1; norm_cast
  let F : Finset (Fin L → α) :=
    (Finset.univ : Finset (Fin L → α)).filter (fun v => φ ∘ v = w)
  let S : (Fin L → α) → Finset (Fin W) := fun v =>
    (Finset.univ : Finset (Fin W)).filter fun k => itineraryWord e π₂ L (e^[k.1] x) = v
  have hdisj : (F : Set (Fin L → α)).PairwiseDisjoint S := by
    intro v₁ _ v₂ _ hne
    change Disjoint (S v₁) (S v₂)
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
    exact hne (hk₁.symm.trans hk₂)
  have heq : ((Finset.univ : Finset (Fin W)).filter fun k =>
      itineraryWord e π₁ L (e^[k.1] x) = w) = F.biUnion S := by
    ext k
    simp only [F, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, hstep k]
    exact ⟨fun hk => ⟨itineraryWord e π₂ L (e^[k.1] x), hk, rfl⟩,
      fun ⟨v, hv, hkv⟩ => by rw [hkv, hv]⟩
  rw [heq, Finset.card_biUnion hdisj]

private lemma measurableSet_ne_of_countable {X α : Type*}
    [MeasurableSpace X] [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    {π₁ π₂ : X → α} (hπ₁ : Measurable π₁) (hπ₂ : Measurable π₂) :
    MeasurableSet {x : X | π₁ x ≠ π₂ x} := by
  have heq : {x : X | π₁ x ≠ π₂ x} = (⋃ a : α, π₁ ⁻¹' {a} ∩ π₂ ⁻¹' {a})ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_singleton_iff, not_exists, not_and]
    exact ⟨fun h a ha h2 => h (ha.trans h2.symm), fun h heq => h (π₁ x) rfl heq.symm⟩
  rw [heq]
  exact (MeasurableSet.iUnion fun a =>
    (hπ₁ (measurableSet_singleton a)).inter (hπ₂ (measurableSet_singleton a))).compl

private lemma ae_eventually_eq_of_summable_diff_bool {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (P : ℕ → X → Bool) (hP : ∀ n, Measurable (P n))
    (ε : ℝ) (hε : 0 < ε)
    (hdiff : ∀ n, μ.real {x | P (n + 1) x ≠ P n x} < ε / (2 : ℝ) ^ (n + 1)) :
    ∃ (Plim : X → Bool),
      Measurable Plim ∧
      (∀ᵐ x ∂μ, ∃ N : ℕ, ∀ n ≥ N, P n x = Plim x) ∧
      μ.real {x | Plim x ≠ P 0 x} ≤ ε := by
  classical
  let E : ℕ → Set X := fun n => {x | P (n + 1) x ≠ P n x}
  have hE_le : ∀ n, μ (E n) ≤ ENNReal.ofReal (ε / (2 : ℝ) ^ (1 + n)) := fun n => by
    rw [← ofReal_measureReal (s := E n), add_comm 1 n]
    exact ENNReal.ofReal_le_ofReal (hdiff n).le
  have hsum_le : ∑' n : ℕ, μ (E n) ≤ ENNReal.ofReal ε := by
    calc ∑' n : ℕ, μ (E n)
        ≤ ∑' n : ℕ, ENNReal.ofReal (ε / (2 : ℝ) ^ (1 + n)) := tsum_le_tsum hE_le
      _ = ENNReal.ofReal (∑' n : ℕ, ε / (2 : ℝ) ^ (1 + n)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (summable_div_two_pow ε 1)).symm
      _ = ENNReal.ofReal ε := by rw [tsum_div_two_pow]; ring_nf
  have hbc : μ (Filter.limsup E atTop) = 0 :=
    MeasureTheory.measure_limsup_atTop_eq_zero (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum_le)
  let Strue : Set X := ⋃ N : ℕ, ⋂ (n : ℕ) (_ : N ≤ n), P n ⁻¹' {true}
  have hStrue_meas : MeasurableSet Strue :=
    MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n =>
      MeasurableSet.iInter fun _ => hP n (measurableSet_singleton true)
  let Plim : X → Bool := fun x => if x ∈ Strue then true else false
  have hPlim_meas : Measurable Plim :=
    Measurable.ite hStrue_meas measurable_const measurable_const
  have hstab_pt : ∀ x, x ∉ Filter.limsup E atTop → ∃ N : ℕ, ∀ n ≥ N, P n x = Plim x := by
    intro x hx
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hx
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_ofPred_eq, E, not_forall, not_exists, not_not] at hx
    obtain ⟨N, hN⟩ := hx
    have hconst : ∀ n ≥ N, P n x = P N x := fun n hn => by
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ k hk ih => exact (hN k hk).trans ih
    refine ⟨N, fun n hn => ?_⟩
    rw [hconst n hn]
    cases hval : P N x with
    | true =>
      have hmem : x ∈ Strue := Set.mem_iUnion.mpr ⟨N, Set.mem_iInter.mpr fun m =>
        Set.mem_iInter.mpr fun hm => (hconst m hm).trans hval⟩
      simp [Plim, hmem]
    | false =>
      have hnmem : x ∉ Strue := fun hmem => by
        obtain ⟨N', hN'⟩ := Set.mem_iUnion.mp hmem
        have h1 : P (max N N') x = true :=
          Set.mem_iInter.mp (Set.mem_iInter.mp hN' (max N N')) (le_max_right _ _)
        exact Bool.noConfusion (h1.symm.trans ((hconst (max N N') (le_max_left _ _)).trans hval))
      simp [Plim, hnmem]
  have hae : ∀ᵐ x ∂μ, ∃ N : ℕ, ∀ n ≥ N, P n x = Plim x := by
    have hbc_ae : ∀ᵐ x ∂μ, x ∉ Filter.limsup E atTop := by rw [ae_iff]; simpa using hbc
    filter_upwards [hbc_ae] with x hx
    exact hstab_pt x hx
  have hdiff_sub : {x : X | Plim x ≠ P 0 x} ⊆ Filter.limsup E atTop ∪ ⋃ n : ℕ, E n := by
    intro x hx
    by_cases hlim : x ∈ Filter.limsup E atTop
    · exact Or.inl hlim
    · right
      by_contra hno
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, E, not_exists, not_not] at hno
      have hall : ∀ n : ℕ, P n x = P 0 x := fun n => by
        induction n with
        | zero => rfl
        | succ k ih => exact (hno k).trans ih
      obtain ⟨N, hN⟩ := hstab_pt x hlim
      exact hx ((hN N le_rfl).symm.trans (hall N))
  have hμ_le : μ {x : X | Plim x ≠ P 0 x} ≤ ENNReal.ofReal ε :=
    (measure_mono hdiff_sub).trans ((measure_union_le _ _).trans (by
      rw [hbc, zero_add]; exact (measure_iUnion_le _).trans hsum_le))
  refine ⟨Plim, hPlim_meas, hae, ?_⟩
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ_le).trans_eq (ENNReal.toReal_ofReal hε.le)

end Helpers

/-! ### 2. Inductive Multi-Cell Tower Sequence and Strictly Uniform Limit -/

section AperiodicHansel

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

private noncomputable def hStageErr (n : ℕ) : ℝ :=
  1 / (2 : ℝ) ^ ((n + 2) * (n + 2) + n + 5)

private def hStageHMin (n : ℕ) : ℕ :=
  max (n + 3) ((n + 2) * 2 ^ ((n + 2) * (n + 2) + n + 5))

private noncomputable def hStageDelta (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (2 : ℝ) ^ (n + 5))

private noncomputable def hStagePair
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving e μ μ)
    (haper : ∀ x : X, ∀ k : ℕ, 1 ≤ k → e^[k] x ≠ x)
    (A : ℕ → X → Bool) (hA : ∀ n, Measurable (A n)) :
    ∀ n : ℕ, { S : HTowerStage e μ n // n + 2 ≤ S.hMin }
  | 0 =>
    let h := exists_hStageZero_minHeight e μ hmp haper 2 (by omega)
    ⟨h.choose, h.choose_spec⟩
  | n + 1 =>
    let prev := hStagePair e μ hmp haper A hA n
    let h := exists_next_hTowerStage e μ hmp haper prev.1 prev.2
      (A (n + 1)) (hA (n + 1)) (hStageErr n) (by unfold hStageErr; positivity)
      (hStageDelta n) (ENNReal.ofReal_pos.mpr (by positivity))
      (hStageHMin n) (le_max_left _ _)
    ⟨h.choose, le_trans (le_max_left _ _) h.choose_spec.1⟩

private noncomputable def hStageSeq
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving e μ μ)
    (haper : ∀ x : X, ∀ k : ℕ, 1 ≤ k → e^[k] x ≠ x)
    (A : ℕ → X → Bool) (hA : ∀ n, Measurable (A n)) (n : ℕ) : HTowerStage e μ n :=
  (hStagePair e μ hmp haper A hA n).1

private lemma hStageSeq_spec
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving e μ μ)
    (haper : ∀ x : X, ∀ k : ℕ, 1 ≤ k → e^[k] x ≠ x)
    (A : ℕ → X → Bool) (hA : ∀ n, Measurable (A n)) (n : ℕ) :
    let S := hStageSeq e μ hmp haper A hA n
    let S' := hStageSeq e μ hmp haper A hA (n + 1)
    hStageHMin n ≤ S'.hMin ∧
    S'.errBound ≤ hStageErr n ∧
    S'.errBound ≤ S'.minFreq / 4 ∧
    ((n + 2 : ℕ) : ℝ) / (S'.hMin : ℝ) ≤ S'.minFreq / 4 ∧
    μ {x : X | Fin.init (S'.part x) ≠ S.part x} < hStageDelta n ∧
    μ {x : X | S'.part x (Fin.last (n + 1)) ≠ A (n + 1) x} < hStageDelta n ∧
    ∀ c' : Fin S'.numCells, ∃ c : Fin S.numCells,
      S'.cell c' ⊆ S.cell c ∧
      ∀ b ∈ S'.base c',
        IsConcatOf (S.columnSet c)
          (fun t : Fin (S'.ret c' b) =>
            Fin.init (itineraryWord e S'.part (S'.ret c' b) b t)) :=
  (exists_next_hTowerStage e μ hmp haper
    (hStagePair e μ hmp haper A hA n).1 (hStagePair e μ hmp haper A hA n).2
    (A (n + 1)) (hA (n + 1)) (hStageErr n) (by unfold hStageErr; positivity)
    (hStageDelta n) (ENNReal.ofReal_pos.mpr (by positivity))
    (hStageHMin n) (le_max_left _ _)).choose_spec

private lemma hStageSeq_cell_isConcatOf
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving e μ μ)
    (haper : ∀ x : X, ∀ k : ℕ, 1 ≤ k → e^[k] x ≠ x)
    (A : ℕ → X → Bool) (hA : ∀ n, Measurable (A n))
    {n m : ℕ} (hnm : n ≤ m)
    (c_m : Fin (hStageSeq e μ hmp haper A hA m).numCells) :
    ∃ c_n : Fin (hStageSeq e μ hmp haper A hA n).numCells,
      (hStageSeq e μ hmp haper A hA m).cell c_m ⊆
        (hStageSeq e μ hmp haper A hA n).cell c_n ∧
      ∀ b ∈ (hStageSeq e μ hmp haper A hA m).base c_m,
        IsConcatOf ((hStageSeq e μ hmp haper A hA n).columnSet c_n)
          (fun t : Fin ((hStageSeq e μ hmp haper A hA m).ret c_m b) =>
            projFin hnm
              (itineraryWord e (hStageSeq e μ hmp haper A hA m).part
                ((hStageSeq e μ hmp haper A hA m).ret c_m b) b t)) := by
  induction m, hnm using Nat.le_induction with
  | base =>
    refine ⟨c_m, Subset.rfl, fun b hb => ?_⟩
    exact IsConcatOf.single ⟨b, hb, rfl⟩
  | succ m hnm ih =>
    obtain ⟨c_m', hsub_step, hcat_step⟩ :=
      (hStageSeq_spec e μ hmp haper A hA m).2.2.2.2.2.2 c_m
    obtain ⟨c_n, hsub_ih, hcat_ih⟩ := ih c_m'
    refine ⟨c_n, hsub_step.trans hsub_ih, fun b hb => ?_⟩
    have hmap := (hcat_step b hb).map_letter (projFin hnm)
    refine hmap.trans ?_
    rintro _ ⟨p, ⟨b', hb', rfl⟩, rfl⟩
    exact hcat_ih b' hb'

private lemma hStageSeq_wordFreq_approx
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving e μ μ)
    (haper : ∀ x : X, ∀ k : ℕ, 1 ≤ k → e^[k] x ≠ x)
    (A : ℕ → X → Bool) (hA : ∀ n, Measurable (A n))
    {n m : ℕ} (hnm : n ≤ m)
    {c_n : Fin (hStageSeq e μ hmp haper A hA n).numCells}
    {c_m : Fin (hStageSeq e μ hmp haper A hA m).numCells}
    (hcat : ∀ b ∈ (hStageSeq e μ hmp haper A hA m).base c_m,
      IsConcatOf ((hStageSeq e μ hmp haper A hA n).columnSet c_n)
        (fun t : Fin ((hStageSeq e μ hmp haper A hA m).ret c_m b) =>
          projFin hnm
            (itineraryWord e (hStageSeq e μ hmp haper A hA m).part
              ((hStageSeq e μ hmp haper A hA m).ret c_m b) b t)))
    {x : X} (hx : x ∈ (hStageSeq e μ hmp haper A hA m).cell c_m)
    {L W : ℕ} (hL : L ≤ n + 1) (hW : 0 < W)
    (v : Fin L → (Fin (n + 1) → Bool)) :
    let Sn := hStageSeq e μ hmp haper A hA n
    let Sm := hStageSeq e μ hmp haper A hA m
    |wordFreq e (projFin hnm ∘ Sm.part) L v W x - Sn.targetFreq c_n L v| ≤
      Sn.errBound + (L : ℝ) / (Sn.hMin : ℝ) + (2 * (Sn.hMax : ℝ) + 2 * (L : ℝ)) / (W : ℝ) := by
  dsimp only
  obtain ⟨R, off, u_m, hu_m, hoff, hmatch_m⟩ :=
    (hStageSeq e μ hmp haper A hA m).itineraryWord_subword_of_isConcatOf c_m hx W
  let Sn := hStageSeq e μ hmp haper A hA n
  let Sm := hStageSeq e μ hmp haper A hA m
  have hu_n : IsConcatOf (Sn.columnSet c_n) (projFin hnm ∘ u_m) := by
    refine (hu_m.map_letter (projFin hnm)).trans ?_
    rintro _ ⟨p, ⟨b, hb, rfl⟩, rfl⟩
    exact hcat b hb
  exact abs_wordFreq_sub_le_of_subword_of_isConcatOf e (projFin hnm ∘ Sm.part)
    (Sn.columnSet c_n) L Sn.hMin Sn.hMax W v (Sn.targetFreq c_n L v) Sn.errBound
    Sn.hMin_pos hW (Sn.targetFreq_bounds c_n L v).1 (Sn.targetFreq_bounds c_n L v).2
    Sn.errBound_pos.le (fun _ hp => Sn.columnSet_bounds c_n hp)
    (fun _ hp => Sn.columnSet_uniform c_n hp hL v)
    x R off (projFin hnm ∘ u_m) hu_n hoff
    (fun i => congrArg (projFin hnm) (hmatch_m i))

/-- **Hansel Uniform-Cauchy Positive-Frequency Separating Sequence**: every aperiodic invertible
measure-preserving transformation `e : X ≃ᵐ X` on a standard Borel probability space `(X, μ)`
admits a sequence of measurable binary observables `Q : ℕ → X → Bool` and a full-measure
two-sided `e`-invariant Borel set `X₀ ⊆ X` satisfying the uniform Cauchy frequency condition,
uniform positive lower frequency bounds, and point separation. -/
theorem hansel_exists_uniformCauchy_posFreq_separating
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving e μ μ)
    (haper : ∀ x : X, ∀ k : ℕ, 1 ≤ k → e^[k] x ≠ x) :
    ∃ (Q : ℕ → X → Bool) (X₀ : Set X),
      (∀ k, Measurable (Q k)) ∧
      MeasurableSet X₀ ∧
      MapsTo e X₀ X₀ ∧
      MapsTo e.symm X₀ X₀ ∧
      μ X₀ᶜ = 0 ∧
      (∀ (k L : ℕ) (w : Fin L → (Fin (k + 1) → Bool)) (ε : ℝ), 0 < ε →
        ∃ W₀ : ℕ, ∀ W₁ ≥ W₀, ∀ W₂ ≥ W₀, ∀ x ∈ X₀,
          |wordFreq e (prefixPartition Q k) L w W₁ x -
            wordFreq e (prefixPartition Q k) L w W₂ x| < ε) ∧
      (∀ (k L : ℕ) (w : Fin L → (Fin (k + 1) → Bool)),
        ∃ η : ℝ, 0 < η ∧ ∃ W₀ : ℕ, ∀ x ∈ X₀,
          itineraryWord e (prefixPartition Q k) L x = w →
          ∀ W ≥ W₀, η ≤ wordFreq e (prefixPartition Q k) L w W x) ∧
      Set.InjOn (fun x k => Q k x) X₀ := by
  obtain ⟨f, hf_meas, hf_inj⟩ := exists_measurable_injective_nat_bool (X := X)
  let A : ℕ → X → Bool := fun n x =>
    if n = 0 then false else f x (Nat.unpair (n - 1)).1
  have hA : ∀ n, Measurable (A n) := fun n => by
    by_cases hn : n = 0
    · subst hn; exact measurable_const
    · simpa [A, hn] using hf_meas (Nat.unpair (n - 1)).1
  set S := hStageSeq e μ hmp haper A hA
  -- 1. Stabilize each coordinate `k` via Borel–Cantelli
  have hQ_exists : ∀ k : ℕ, ∃ q : X → Bool,
      Measurable q ∧
      (∀ᵐ x ∂μ, ∃ N : ℕ, ∀ r ≥ N, (S (k + r)).part x ⟨k, by omega⟩ = q x) ∧
      μ.real {x | q x ≠ (S k).part x ⟨k, by omega⟩} ≤ 1 / (2 : ℝ) ^ (k + 4) := fun k => by
    let P : ℕ → X → Bool := fun r x => (S (k + r)).part x ⟨k, by omega⟩
    have hP_meas : ∀ r, Measurable (P r) := fun r =>
      (measurable_pi_apply (⟨k, by omega⟩ : Fin (k + r + 1))).comp (S (k + r)).measurable_part
    have hP_diff : ∀ r, μ.real {x | P (r + 1) x ≠ P r x} <
        (1 / (2 : ℝ) ^ (k + 4)) / (2 : ℝ) ^ (r + 1) := fun r => by
      have hspec := (hStageSeq_spec e μ hmp haper A hA (k + r)).2.2.2.2.1
      have hsub : {x : X | P (r + 1) x ≠ P r x} ⊆
          {x : X | Fin.init ((S (k + r + 1)).part x) ≠ (S (k + r)).part x} := by
        intro x hx heq; apply hx
        exact congrFun heq ⟨k, by omega⟩
      have hlt : μ {x : X | P (r + 1) x ≠ P r x} <
          ENNReal.ofReal (1 / (2 : ℝ) ^ (k + r + 5)) :=
        lt_of_le_of_lt (measure_mono hsub) hspec
      have hreal : μ.real {x : X | P (r + 1) x ≠ P r x} < 1 / (2 : ℝ) ^ (k + r + 5) := by
        rw [measureReal_def]
        have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt
        rwa [ENNReal.toReal_ofReal (by positivity)] at h1
      have hpow : (1 / (2 : ℝ) ^ (k + r + 5)) =
          (1 / (2 : ℝ) ^ (k + 4)) / (2 : ℝ) ^ (r + 1) := by
        rw [show k + r + 5 = (k + 4) + (r + 1) by omega, pow_add]; field_simp
      rwa [← hpow]
    exact ae_eventually_eq_of_summable_diff_bool μ P hP_meas (1 / (2 : ℝ) ^ (k + 4))
      (by positivity) hP_diff
  choose Q hQ_meas hQ_stab hQ_dist using hQ_exists
  -- 2. Full-measure stabilization and point-separation sets
  let X_stab : Set X :=
    ⋂ j : ℕ, ⋃ N : ℕ, ⋂ (r : ℕ) (_ : N ≤ r), {x : X | (S (j + r)).part x ⟨j, by omega⟩ = Q j x}
  have hX_stab_meas : MeasurableSet X_stab :=
    MeasurableSet.iInter fun j => MeasurableSet.iUnion fun N =>
      MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ =>
        (measurableSet_ne_of_countable
          ((measurable_pi_apply (⟨j, by omega⟩ : Fin (j + r + 1))).comp
            (S (j + r)).measurable_part)
          (hQ_meas j)).compl.congr (by ext x; simp)
  have hX_stab_null : μ X_stabᶜ = 0 := by
    have hae : ∀ᵐ x ∂μ, x ∈ X_stab := by
      filter_upwards [ae_all_iff.mpr hQ_stab] with x hx
      simpa only [X_stab, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq] using hx
    exact ae_iff.mp hae
  have hQ_close_A : ∀ k : ℕ,
      μ.real {x : X | Q (k + 1) x ≠ A (k + 1) x} ≤ 1 / (2 : ℝ) ^ (k + 4) := fun k => by
    have hSA_enn := (hStageSeq_spec e μ hmp haper A hA k).2.2.2.2.2.1
    have hSA : μ.real {x : X | (S (k + 1)).part x ⟨k + 1, by omega⟩ ≠ A (k + 1) x} ≤
        1 / (2 : ℝ) ^ (k + 5) := by
      rw [measureReal_def]
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hSA_enn.le
      rwa [ENNReal.toReal_ofReal (by positivity)] at h1
    have hsub : {x : X | Q (k + 1) x ≠ A (k + 1) x} ⊆
        {x : X | Q (k + 1) x ≠ (S (k + 1)).part x ⟨k + 1, by omega⟩} ∪
        {x : X | (S (k + 1)).part x ⟨k + 1, by omega⟩ ≠ A (k + 1) x} := fun x hx =>
      if h1 : Q (k + 1) x = (S (k + 1)).part x ⟨k + 1, by omega⟩ then
        Or.inr fun h2 => hx (h1.trans h2)
      else Or.inl h1
    calc μ.real {x : X | Q (k + 1) x ≠ A (k + 1) x}
        ≤ μ.real {x : X | Q (k + 1) x ≠ (S (k + 1)).part x ⟨k + 1, by omega⟩} +
            μ.real {x : X | (S (k + 1)).part x ⟨k + 1, by omega⟩ ≠ A (k + 1) x} :=
          (measureReal_mono hsub).trans (measureReal_union_le _ _)
      _ ≤ 1 / (2 : ℝ) ^ (k + 5) + 1 / (2 : ℝ) ^ (k + 5) := add_le_add (hQ_dist (k + 1)) hSA
      _ = 1 / (2 : ℝ) ^ (k + 4) := by
          rw [show k + 5 = (k + 4) + 1 by omega, pow_succ]; ring
  let X_sep : Set X :=
    ⋂ j : ℕ, ⋃ R : ℕ, ⋂ (r : ℕ) (_ : R ≤ r), {x : X | Q (Nat.pair j r + 1) x = f x j}
  have hX_sep_meas : MeasurableSet X_sep :=
    MeasurableSet.iInter fun j => MeasurableSet.iUnion fun R =>
      MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ =>
        (measurableSet_ne_of_countable (hQ_meas (Nat.pair j r + 1)) (hf_meas j)).compl.congr
          (by ext x; simp)
  have hX_sep_null : μ X_sepᶜ = 0 := by
    have hae_j : ∀ j : ℕ, ∀ᵐ x ∂μ, ∃ R : ℕ, ∀ r ≥ R, Q (Nat.pair j r + 1) x = f x j :=
      fun j => by
        let B : ℕ → Set X := fun r => {x : X | Q (Nat.pair j r + 1) x ≠ f x j}
        have hB_le : ∀ r : ℕ, μ (B r) ≤ ENNReal.ofReal (1 / (2 : ℝ) ^ (4 + r)) := fun r => by
          have hpair_ge : r ≤ Nat.pair j r := Nat.right_le_pair j r
          have hA_pair : A (Nat.pair j r + 1) = fun x => f x j := by
            funext x; simp only [A, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel, Nat.unpair_pair]
          have hreal : μ.real (B r) ≤ 1 / (2 : ℝ) ^ (4 + r) := by
            calc μ.real (B r) = μ.real {x : X | Q (Nat.pair j r + 1) x ≠ A (Nat.pair j r + 1) x} :=
                  by simp only [B, hA_pair]
              _ ≤ 1 / (2 : ℝ) ^ (Nat.pair j r + 4) := hQ_close_A (Nat.pair j r)
              _ ≤ 1 / (2 : ℝ) ^ (4 + r) :=
                one_div_le_one_div_of_le (by positivity)
                  (pow_le_pow_right₀ (by norm_num) (by omega))
          rw [← ofReal_measureReal (s := B r)]
          exact ENNReal.ofReal_le_ofReal hreal
        have hsum_ne_top : ∑' r : ℕ, μ (B r) ≠ ∞ :=
          ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' r : ℕ, (1 / (2 : ℝ) ^ (4 + r))))
            ((tsum_le_tsum hB_le).trans_eq
              (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
                (summable_div_two_pow 1 4)).symm)
        have hbc_ae : ∀ᵐ x ∂μ, x ∉ Filter.limsup B atTop := by
          rw [ae_iff]; simpa using MeasureTheory.measure_limsup_atTop_eq_zero hsum_ne_top
        filter_upwards [hbc_ae] with x hx
        rw [Filter.limsup_eq_iInf_iSup_of_nat] at hx
        simpa only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
          Set.mem_ofPred_eq, B, not_forall, not_exists, not_not] using hx
    have hae : ∀ᵐ x ∂μ, x ∈ X_sep := by
      filter_upwards [ae_all_iff.mpr hae_j] with x hx
      simpa only [X_sep, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq] using hx
    exact ae_iff.mp hae
  -- 3. Full-measure two-sided invariant domain `X₀`
  let X₀ : Set X := (⋂ n : ℕ, (S n).dom) ∩ ⋂ t : ℤ, (e.toEquiv ^ t) ⁻¹' (X_stab ∩ X_sep)
  have hX₀_meas : MeasurableSet X₀ :=
    (MeasurableSet.iInter fun n => (S n).measurableSet_dom).inter
      (MeasurableSet.iInter fun t =>
        (measurable_zpow_toEquiv e t) (hX_stab_meas.inter hX_sep_meas))
  have hX₀_fwd : MapsTo e X₀ X₀ := fun x hx =>
    ⟨Set.mem_iInter.mpr fun n => (S n).mapsTo_dom (Set.mem_iInter.mp hx.1 n),
      Set.mem_iInter.mpr fun t => by
        have ht := Set.mem_iInter.mp hx.2 (t + 1)
        change (e.toEquiv ^ t) (e x) ∈ X_stab ∩ X_sep
        rwa [show (e.toEquiv ^ t) (e x) = (e.toEquiv ^ (t + 1)) x by rw [zpow_add_one]; rfl]⟩
  have hX₀_bwd : MapsTo e.symm X₀ X₀ := fun x hx =>
    ⟨Set.mem_iInter.mpr fun n => (S n).mapsTo_symm_dom (Set.mem_iInter.mp hx.1 n),
      Set.mem_iInter.mpr fun t => by
        have ht := Set.mem_iInter.mp hx.2 (t - 1)
        change (e.toEquiv ^ t) (e.symm x) ∈ X_stab ∩ X_sep
        rwa [show (e.toEquiv ^ t) (e.symm x) = (e.toEquiv ^ (t - 1)) x by
          rw [sub_eq_add_neg, zpow_add, zpow_neg_one]; rfl]⟩
  have hX₀_null : μ X₀ᶜ = 0 := by
    rw [show X₀ᶜ = (⋃ n : ℕ, (S n).domᶜ) ∪ ⋃ t : ℤ, (e.toEquiv ^ t) ⁻¹' (X_stab ∩ X_sep)ᶜ by
      ext x; simp only [X₀, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union,
        Set.mem_iUnion, Set.mem_preimage, not_and_or, not_forall]]
    refine measure_union_null (measure_iUnion_null fun n => (S n).measure_dom_compl)
      (measure_iUnion_null fun t => ?_)
    have hmp_t : MeasurePreserving (e.toEquiv ^ t) μ μ := by
      cases t with
      | ofNat k =>
        rw [show (⇑(e.toEquiv ^ (Int.ofNat k)) : X → X) = e^[k] by
          ext x; exact pow_toEquiv_apply e k x]
        exact hmp.iterate k
      | negSucc k =>
        rw [show (⇑(e.toEquiv ^ (Int.negSucc k)) : X → X) = e.symm^[k + 1] by
          ext x; exact zpow_negSucc_toEquiv_apply e k x]
        exact (hmp.symm e).iterate (k + 1)
    rw [hmp_t.measure_preimage (hX_stab_meas.inter hX_sep_meas).compl.nullMeasurableSet,
      Set.compl_inter]
    exact measure_union_null hX_stab_null hX_sep_null
  have hinj : Set.InjOn (fun x k => Q k x) X₀ := fun x hx y hy hxy => by
    refine hf_inj (funext fun j => ?_)
    obtain ⟨Rx, hRx⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hx.2 0).2 j)
    obtain ⟨Ry, hRy⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hy.2 0).2 j)
    have h1 : Q (Nat.pair j (max Rx Ry) + 1) x = f x j :=
      Set.mem_iInter.mp (Set.mem_iInter.mp hRx (max Rx Ry)) (le_max_left _ _)
    have h2 : Q (Nat.pair j (max Rx Ry) + 1) y = f y j :=
      Set.mem_iInter.mp (Set.mem_iInter.mp hRy (max Rx Ry)) (le_max_right _ _)
    rw [← h1, ← h2]; exact congrFun hxy (Nat.pair j (max Rx Ry) + 1)
  -- Helper: on any finite prefix `[0, W)`, `Q` agrees with `S m` for sufficiently large `m ≥ n`
  have hmatch_exists : ∀ (x : X), x ∈ X₀ → ∀ (k n W : ℕ) (hkn : k ≤ n),
      ∃ m : ℕ, ∃ hnm : n ≤ m,
        itineraryWord e (prefixPartition Q k) W x =
          projFin hkn ∘ itineraryWord e (projFin hnm ∘ (S m).part) W x := by
    intro x hx k n W hkn
    have hstab_all : ∀ (i : Fin W) (j : Fin (k + 1)),
        ∃ N : ℕ, ∀ r ≥ N, (S (j.1 + r)).part (e^[i.1] x) ⟨j.1, by omega⟩ = Q j.1 (e^[i.1] x) :=
      fun i j => by
        have hxi : e^[i.1] x ∈ X_stab := by
          have hmem := (Set.mem_iInter.mp hx.2 (i.1 : ℤ)).1
          rwa [← pow_toEquiv_apply e i.1 x]
        obtain ⟨N, hN⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hxi j.1)
        exact ⟨N, fun r hr => Set.mem_iInter.mp (Set.mem_iInter.mp hN r) hr⟩
    choose Nfin hNfin using hstab_all
    let m : ℕ := max n
      ((Finset.univ : Finset (Fin W × Fin (k + 1))).sup fun p => p.2.1 + Nfin p.1 p.2)
    have hnm : n ≤ m := le_max_left _ _
    refine ⟨m, hnm, funext fun i => funext fun j => ?_⟩
    have hle_m : j.1 + Nfin i j ≤ m :=
      le_trans (Finset.le_sup (f := fun p : Fin W × Fin (k + 1) => p.2.1 + Nfin p.1 p.2)
        (Finset.mem_univ (i, j))) (le_max_right _ _)
    have hEq := hNfin i j (m - j.1) (by omega)
    have hj_add : j.1 + (m - j.1) = m := by omega
    have hcast_fn : ∀ t : ℕ, (ht : j.1 < t + 1) → t = m →
        (S t).part (e^[i.1] x) ⟨j.1, ht⟩ = (S m).part (e^[i.1] x) ⟨j.1, by omega⟩ := by
      intro t ht heq; subst heq; rfl
    exact hEq.symm.trans (hcast_fn _ _ hj_add)
  -- 4. Uniform Cauchy property of empirical word frequencies
  have hcauchy : ∀ (k L : ℕ) (w : Fin L → (Fin (k + 1) → Bool)) (ε : ℝ), 0 < ε →
      ∃ W₀ : ℕ, ∀ W₁ ≥ W₀, ∀ W₂ ≥ W₀, ∀ x ∈ X₀,
        |wordFreq e (prefixPartition Q k) L w W₁ x -
          wordFreq e (prefixPartition Q k) L w W₂ x| < ε := by
    intro k L w ε hε
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (6 / ε)
    let m₀ : ℕ := max (max k L) N₁
    let n : ℕ := m₀ + 1
    have hkn : k ≤ n := by omega
    have hLn : L ≤ n + 1 := by omega
    have hpow_lt : 1 / (2 : ℝ) ^ (m₀ + 5) < ε / 6 := by
      have h1 : (N₁ : ℝ) < (2 : ℝ) ^ (m₀ + 5) := by
        exact_mod_cast lt_of_le_of_lt (le_max_right (max k L) N₁)
          (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega)))
      have h2 : 6 / ε < (2 : ℝ) ^ (m₀ + 5) := lt_trans hN₁ h1
      have h3 : 6 < (2 : ℝ) ^ (m₀ + 5) * ε := (div_lt_iff₀ hε).mp h2
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hspec_n := hStageSeq_spec e μ hmp haper A hA m₀
    have hcard_bound : ∀ F : Finset (Fin L → (Fin (n + 1) → Bool)),
        (F.card : ℝ) ≤ (2 : ℝ) ^ ((n + 1) * (n + 1)) := fun F => by
      have h1 : F.card ≤ 2 ^ ((n + 1) * (n + 1)) := by
        calc F.card ≤ (Finset.univ : Finset (Fin L → (Fin (n + 1) → Bool))).card :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = 2 ^ ((n + 1) * L) := by simp [← pow_mul]
          _ ≤ 2 ^ ((n + 1) * (n + 1)) :=
              Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left (n + 1) hLn)
      exact_mod_cast h1
    have herr_term : (2 : ℝ) ^ ((n + 1) * (n + 1)) * (S n).errBound < ε / 6 := by
      have h1 : (2 : ℝ) ^ ((n + 1) * (n + 1)) * (S n).errBound ≤
          (2 : ℝ) ^ ((n + 1) * (n + 1)) * hStageErr m₀ :=
        mul_le_mul_of_nonneg_left hspec_n.2.1 (by positivity)
      have h2 : (2 : ℝ) ^ ((n + 1) * (n + 1)) * hStageErr m₀ = 1 / (2 : ℝ) ^ (m₀ + 5) := by
        dsimp only [hStageErr, n]
        rw [show (m₀ + 1 + 1) * (m₀ + 1 + 1) = (m₀ + 2) * (m₀ + 2) by ring,
          add_assoc ((m₀ + 2) * (m₀ + 2)), pow_add]
        field_simp
      linarith
    have hhmin_term : (2 : ℝ) ^ ((n + 1) * (n + 1)) * ((L : ℝ) / ((S n).hMin : ℝ)) < ε / 6 := by
      have hSmin_ge : ((m₀ + 2 : ℕ) : ℝ) * (2 : ℝ) ^ ((m₀ + 2) * (m₀ + 2) + m₀ + 5) ≤
          ((S n).hMin : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) hspec_n.1
      have hSmin_pos : (0 : ℝ) < ((S n).hMin : ℝ) := Nat.cast_pos.mpr (S n).hMin_pos
      have hL_le : (L : ℝ) ≤ ((m₀ + 2 : ℕ) : ℝ) := by exact_mod_cast hLn
      have hfrac : (L : ℝ) / ((S n).hMin : ℝ) ≤
          1 / (2 : ℝ) ^ ((m₀ + 2) * (m₀ + 2) + m₀ + 5) := by
        rw [div_le_div_iff₀ hSmin_pos (by positivity), one_mul]
        calc (L : ℝ) * (2 : ℝ) ^ ((m₀ + 2) * (m₀ + 2) + m₀ + 5)
            ≤ ((m₀ + 2 : ℕ) : ℝ) * (2 : ℝ) ^ ((m₀ + 2) * (m₀ + 2) + m₀ + 5) :=
              mul_le_mul_of_nonneg_right hL_le (by positivity)
          _ ≤ ((S n).hMin : ℝ) := hSmin_ge
      have h2 : (2 : ℝ) ^ ((n + 1) * (n + 1)) *
          (1 / (2 : ℝ) ^ ((m₀ + 2) * (m₀ + 2) + m₀ + 5)) = 1 / (2 : ℝ) ^ (m₀ + 5) := by
        dsimp only [n]
        rw [show (m₀ + 1 + 1) * (m₀ + 1 + 1) = (m₀ + 2) * (m₀ + 2) by ring,
          add_assoc ((m₀ + 2) * (m₀ + 2)), pow_add]
        field_simp
      have h3 := mul_le_mul_of_nonneg_left hfrac
        (show (0 : ℝ) ≤ (2 : ℝ) ^ ((n + 1) * (n + 1)) by positivity)
      linarith
    obtain ⟨W₁, hW₁⟩ := exists_nat_gt
      ((2 : ℝ) ^ ((n + 1) * (n + 1)) * (2 * ((S n).hMax : ℝ) + 2 * (L : ℝ)) / (ε / 6))
    refine ⟨max 1 W₁, fun Wa hWa Wb hWb x hx => ?_⟩
    have hx_dom_n : x ∈ (S n).dom := Set.mem_iInter.mp hx.1 n
    rw [← (S n).iUnion_cell] at hx_dom_n
    obtain ⟨c_n, hc_n⟩ := Set.mem_iUnion.mp hx_dom_n
    let F : Finset (Fin L → (Fin (n + 1) → Bool)) :=
      (Finset.univ : Finset (Fin L → (Fin (n + 1) → Bool))).filter (fun v => projFin hkn ∘ v = w)
    let T_n : ℝ := ∑ v ∈ F, (S n).targetFreq c_n L v
    have hclose : ∀ W ≥ max 1 W₁,
        |wordFreq e (prefixPartition Q k) L w W x - T_n| < ε / 2 := fun W hW => by
      have hW_pos : 0 < W := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left _ _) hW)
      have hW_term : (2 : ℝ) ^ ((n + 1) * (n + 1)) *
          ((2 * ((S n).hMax : ℝ) + 2 * (L : ℝ)) / (W : ℝ)) < ε / 6 := by
        have hW_gt : (2 : ℝ) ^ ((n + 1) * (n + 1)) *
            (2 * ((S n).hMax : ℝ) + 2 * (L : ℝ)) / (ε / 6) < (W : ℝ) :=
          lt_of_lt_of_le hW₁ (by exact_mod_cast le_trans (le_max_right 1 W₁) hW)
        have hW_gt' := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε / 6)).mp hW_gt
        rw [← mul_div_assoc, div_lt_iff₀ (Nat.cast_pos.mpr hW_pos)]
        linarith
      obtain ⟨m, hnm, hmatch⟩ := hmatch_exists x hx k n (W + L) hkn
      have hx_dom_m : x ∈ (S m).dom := Set.mem_iInter.mp hx.1 m
      rw [← (S m).iUnion_cell] at hx_dom_m
      obtain ⟨c_m, hc_m⟩ := Set.mem_iUnion.mp hx_dom_m
      obtain ⟨c_n', hsub_cn, hcat_cn⟩ := hStageSeq_cell_isConcatOf e μ hmp haper A hA hnm c_m
      have hc_eq : c_n' = c_n := by
        by_contra hne
        exact Set.disjoint_left.mp ((S n).pairwise_disjoint_cell hne) (hsub_cn hc_m) hc_n
      subst hc_eq
      have hwf_eq : wordFreq e (prefixPartition Q k) L w W x =
          ∑ v ∈ F, wordFreq e (projFin hnm ∘ (S m).part) L v W x :=
        wordFreq_eq_sum_of_itinerary_eq e (prefixPartition Q k) (projFin hnm ∘ (S m).part)
          (projFin hkn) L W w x hmatch
      rw [hwf_eq]
      dsimp only [T_n]
      rw [← Finset.sum_sub_distrib]
      have hsum_le : ∑ v ∈ F,
          |wordFreq e (projFin hnm ∘ (S m).part) L v W x - (S n).targetFreq c_n' L v| ≤
          (F.card : ℝ) * ((S n).errBound + (L : ℝ) / ((S n).hMin : ℝ) +
            (2 * ((S n).hMax : ℝ) + 2 * (L : ℝ)) / (W : ℝ)) := by
        calc ∑ v ∈ F,
              |wordFreq e (projFin hnm ∘ (S m).part) L v W x - (S n).targetFreq c_n' L v|
            ≤ ∑ _v ∈ F, ((S n).errBound + (L : ℝ) / ((S n).hMin : ℝ) +
                (2 * ((S n).hMax : ℝ) + 2 * (L : ℝ)) / (W : ℝ)) :=
              Finset.sum_le_sum fun v _ =>
                hStageSeq_wordFreq_approx e μ hmp haper A hA hnm hcat_cn hc_m hLn hW_pos v
          _ = (F.card : ℝ) * ((S n).errBound + (L : ℝ) / ((S n).hMin : ℝ) +
                (2 * ((S n).hMax : ℝ) + 2 * (L : ℝ)) / (W : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hnonneg : 0 ≤ (S n).errBound + (L : ℝ) / ((S n).hMin : ℝ) +
          (2 * ((S n).hMax : ℝ) + 2 * (L : ℝ)) / (W : ℝ) := by
        have := (S n).errBound_pos
        positivity
      calc |∑ v ∈ F, (wordFreq e (projFin hnm ∘ (S m).part) L v W x - (S n).targetFreq c_n' L v)|
          ≤ ∑ v ∈ F,
              |wordFreq e (projFin hnm ∘ (S m).part) L v W x - (S n).targetFreq c_n' L v| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ (F.card : ℝ) * ((S n).errBound + (L : ℝ) / ((S n).hMin : ℝ) +
              (2 * ((S n).hMax : ℝ) + 2 * (L : ℝ)) / (W : ℝ)) := hsum_le
        _ ≤ (2 : ℝ) ^ ((n + 1) * (n + 1)) * ((S n).errBound + (L : ℝ) / ((S n).hMin : ℝ) +
              (2 * ((S n).hMax : ℝ) + 2 * (L : ℝ)) / (W : ℝ)) :=
            mul_le_mul_of_nonneg_right (hcard_bound F) hnonneg
        _ < ε / 6 + ε / 6 + ε / 6 := by
            rw [mul_add, mul_add]; linarith
        _ = ε / 2 := by ring
    have ha := hclose Wa hWa
    have hb := hclose Wb hWb
    calc |wordFreq e (prefixPartition Q k) L w Wa x - wordFreq e (prefixPartition Q k) L w Wb x|
        = |(wordFreq e (prefixPartition Q k) L w Wa x - T_n) -
            (wordFreq e (prefixPartition Q k) L w Wb x - T_n)| := by ring_nf
      _ ≤ |wordFreq e (prefixPartition Q k) L w Wa x - T_n| +
            |wordFreq e (prefixPartition Q k) L w Wb x - T_n| := abs_sub _ _
      _ < ε / 2 + ε / 2 := add_lt_add ha hb
      _ = ε := by ring
  -- 5. Uniform positive lower frequency bound for observed words
  have hpos : ∀ (k L : ℕ) (w : Fin L → (Fin (k + 1) → Bool)),
      ∃ η : ℝ, 0 < η ∧ ∃ W₀ : ℕ, ∀ x ∈ X₀,
        itineraryWord e (prefixPartition Q k) L x = w →
        ∀ W ≥ W₀, η ≤ wordFreq e (prefixPartition Q k) L w W x := by
    intro k L w
    let m₀ : ℕ := max k L
    let n : ℕ := m₀ + 1
    have hkn : k ≤ n := by omega
    have hLn : L ≤ n + 1 := by omega
    have hspec_n := hStageSeq_spec e μ hmp haper A hA m₀
    let η : ℝ := (S n).minFreq / 4
    have hη_pos : 0 < η := by
      have := (S n).minFreq_pos; positivity
    obtain ⟨W₁, hW₁⟩ := exists_nat_gt ((2 * ((S n).hMax : ℝ) + 2 * (L : ℝ)) / η)
    refine ⟨η, hη_pos, max (max 1 L) W₁, fun x hx hxw W hW => ?_⟩
    have hW_pos : 0 < W := lt_of_lt_of_le Nat.zero_lt_one
      (le_trans (le_max_left 1 L) (le_trans (le_max_left _ _) hW))
    have hL_le_W : L ≤ W := le_trans (le_max_right 1 L) (le_trans (le_max_left _ _) hW)
    have hW_err : (2 * ((S n).hMax : ℝ) + 2 * (L : ℝ)) / (W : ℝ) ≤ η := by
      have hgt : (2 * ((S n).hMax : ℝ) + 2 * (L : ℝ)) / η < (W : ℝ) :=
        lt_of_lt_of_le hW₁ (by exact_mod_cast le_trans (le_max_right _ _) hW)
      have hgt' := (div_lt_iff₀ hη_pos).mp hgt
      rw [div_le_iff₀ (Nat.cast_pos.mpr hW_pos)]
      linarith
    obtain ⟨m, hnm, hmatch⟩ := hmatch_exists x hx k n (W + L) hkn
    have hx_dom_m : x ∈ (S m).dom := Set.mem_iInter.mp hx.1 m
    rw [← (S m).iUnion_cell] at hx_dom_m
    obtain ⟨c_m, hc_m⟩ := Set.mem_iUnion.mp hx_dom_m
    obtain ⟨c_n, _, hcat_cn⟩ := hStageSeq_cell_isConcatOf e μ hmp haper A hA hnm c_m
    obtain ⟨R, off, u_m, hu_m, hoff, hmatch_m⟩ :=
      (S m).itineraryWord_subword_of_isConcatOf c_m hc_m W
    have hu_n : IsConcatOf ((S n).columnSet c_n) (projFin hnm ∘ u_m) := by
      refine (hu_m.map_letter (projFin hnm)).trans ?_
      rintro _ ⟨p, ⟨b, hb, rfl⟩, rfl⟩
      exact hcat_cn b hb
    let v : Fin L → (Fin (n + 1) → Bool) := itineraryWord e (projFin hnm ∘ (S m).part) L x
    have hv_occ : ∃ (i : ℕ) (_ : i + L ≤ R),
        ∀ j : Fin L, (projFin hnm ∘ u_m) ⟨i + j.1, by omega⟩ = v j := by
      refine ⟨off, by omega, fun j => ?_⟩
      exact (congrArg (projFin hnm) (hmatch_m ⟨j.1, by omega⟩)).symm
    have htarget_ge : (S n).minFreq ≤ (S n).targetFreq c_n L v :=
      (S n).concat_pos_targetFreq c_n (projFin hnm ∘ u_m) hu_n L hLn v hv_occ
    have hv_proj : projFin hkn ∘ v = w := by
      funext j
      have hj := congrFun hmatch ⟨j.1, by omega⟩
      have hxw_j := congrFun hxw j
      exact hj.symm.trans hxw_j
    have happrox := hStageSeq_wordFreq_approx e μ hmp haper A hA hnm hcat_cn hc_m hLn hW_pos v
    have hL_div_le : (L : ℝ) / ((S n).hMin : ℝ) ≤ η := by
      have h1 : (L : ℝ) / ((S n).hMin : ℝ) ≤ ((m₀ + 2 : ℕ) : ℝ) / ((S n).hMin : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hLn) (Nat.cast_nonneg _)
      exact h1.trans hspec_n.2.2.2.1
    have herr_le : (S n).errBound ≤ η := hspec_n.2.2.1
    have hv_freq_ge : η ≤ wordFreq e (projFin hnm ∘ (S m).part) L v W x := by
      have habs := (abs_le.mp happrox).1
      dsimp only [η] at habs hL_div_le herr_le hW_err ⊢
      linarith
    have hwf_eq : wordFreq e (prefixPartition Q k) L w W x =
        ∑ v' ∈ (Finset.univ : Finset (Fin L → (Fin (n + 1) → Bool))).filter
          (fun v' => projFin hkn ∘ v' = w),
          wordFreq e (projFin hnm ∘ (S m).part) L v' W x :=
      wordFreq_eq_sum_of_itinerary_eq e (prefixPartition Q k) (projFin hnm ∘ (S m).part)
        (projFin hkn) L W w x hmatch
    rw [hwf_eq]
    have hv_mem : v ∈ (Finset.univ : Finset (Fin L → (Fin (n + 1) → Bool))).filter
        (fun v' => projFin hkn ∘ v' = w) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_proj⟩
    exact hv_freq_ge.trans (Finset.single_le_sum (f := fun v' =>
      wordFreq e (projFin hnm ∘ (S m).part) L v' W x)
      (fun v' _ => wordFreq_nonneg e (projFin hnm ∘ (S m).part) L v' W x) hv_mem)
  exact ⟨Q, X₀, hQ_meas, hX₀_meas, hX₀_fwd, hX₀_bwd, hX₀_null, hcauchy, hpos, hinj⟩

/-- **Hansel's Theorem (Aperiodic Case)**: every aperiodic invertible measure-preserving
transformation `e : X ≃ᵐ X` on a standard Borel probability space `(X, μ)` admits a compact metric
Borel space `Y` and a homeomorphism `S : Y ≃ₜ Y` that is a strictly uniform topological model for
`(X, μ, e)`. -/
theorem hansel_exists_strictlyUniformModel_aperiodic
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving e μ μ)
    (haper : ∀ x : X, ∀ k : ℕ, 1 ≤ k → e^[k] x ≠ x) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : MeasurableSpace Y)
      (_ : BorelSpace Y) (S : Y ≃ₜ Y),
      IsStrictlyUniformModel (e : X → X) μ (S : Y → Y) := by
  obtain ⟨Q, X₀, hQ, hX₀_m, hX₀_fwd, hX₀_bwd, hX₀_null, hcauchy, hpos, hinj⟩ :=
    hansel_exists_uniformCauchy_posFreq_separating e μ hmp haper
  obtain ⟨_, hK_closed, hK_fwd, hK_bwd, _, _, hModel⟩ :=
    isStrictlyUniformModel_of_uniformCauchy_posFreq_sequence e μ hmp Q hQ X₀ hX₀_m
      hX₀_fwd hX₀_bwd hX₀_null hcauchy hpos hinj
  let _ : MetricSpace (ℤ → ℕ → Bool) := cantorShiftMetricSpace
  have : CompactSpace (μ.map (CantorSubshiftModel.cantorItinerary e Q)).support :=
    isCompact_iff_compactSpace.mp hK_closed.isCompact
  exact ⟨_, inferInstance, inferInstance, inferInstance, inferInstance,
    cantorSubshiftHomeomorph _ hK_fwd hK_bwd, hModel⟩

end AperiodicHansel

/-! ### 3. Unconditional Hansel Strictly Uniform Model Theorem -/

section MainTheorem

/-- **Hansel's Theorem** (Hansel 1974, Theorem 1): unconditionally under standard Lean axioms,
every invertible measure-preserving transformation `e : X ≃ᵐ X` on a standard Borel probability
space `(X, μ)` admits a compact metric Borel space `Y` and a homeomorphism `S : Y ≃ₜ Y` that is a
strictly uniform topological model for `(X, μ, e)`. -/
theorem hansel_exists_strictlyUniformModel {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving e μ μ) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : MeasurableSpace Y)
      (_ : BorelSpace Y) (S : Y ≃ₜ Y),
      IsStrictlyUniformModel (e : X → X) μ (S : Y → Y) :=
  exists_strictlyUniformModel_of_aperiodic_model
    (fun T ν _ hmpT haperT => hansel_exists_strictlyUniformModel_aperiodic T ν hmpT haperT)
    e μ hmp

end MainTheorem

end PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselCapstone
