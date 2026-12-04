module

public import PaperLib.Dynamics.Ergodic.JewettKriegerFdn.CantorSubshiftModel

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Dynamics.Ergodic.JewettKriegerFdn.NestedAlpernTowers
import PaperLib.MeasureTheory.Constructions.StandardBorelProbability

/-!
# The Jewett–Krieger–Hansel Strictly Ergodic Model Theorem

This module proves the Jewett–Krieger–Hansel strictly ergodic model theorem unconditionally under
standard Lean axioms: every invertible ergodic measure-preserving transformation `(X, μ, e)` on a
standard Borel probability space admits a strictly ergodic topological model on a compact, totally
disconnected, metrizable space, realized explicitly as a nonempty closed two-sided shift-invariant
Cantor subshift `K ⊆ (ℤ → ℕ → Bool)`.

## Main results

* `exists_uniform_separating_partitions`: constructs a sequence of measurable binary observables
  `Q : ℕ → X → Bool` and a full-measure two-sided `e`-invariant Borel subset `X₀` on which `Q`
  separates points and has uniform finite-prefix empirical word frequencies for any ergodic
  aperiodic automorphism of a standard Borel probability space.
* `jewettKrieger_cantorSubshift_aperiodic`: strictly ergodic Cantor subshift model in the
  aperiodic ergodic regime.
* `jewettKrieger_cantorSubshift`: unconditional Jewett–Krieger–Hansel theorem on a Cantor subshift
  in `ℤ → ℕ → Bool` (covering both aperiodic and periodic systems).
* `jewettKrieger_exists_strictlyErgodicModel`: unconditional existence of a compact, totally
  disconnected, metrizable Borel strictly ergodic model.
* `jewettKrieger_exists_uniquelyErgodicModel`: unconditional existence of a compact, totally
  disconnected, metrizable Borel uniquely ergodic model.

## References

* E. Glasner, *Ergodic Theory via Joinings*, Mathematical Surveys and Monographs, vol. 101,
  American Mathematical Society, Providence, RI, 2003. DOI: `10.1090/surv/101`.
* G. Hansel, *Strict uniformity in ergodic theory*, Mathematische Zeitschrift 135 (1974),
  221–248. DOI: `10.1007/BF01215027`.
* W. Krieger, *On unique ergodicity*, in Proceedings of the Sixth Berkeley Symposium on
  Mathematical Statistics and Probability, Vol. II: Probability Theory, University of California
  Press, 1972, pp. 327–346. DOI: `10.1525/9780520423671-022`.
* K. Petersen, *Ergodic Theory*, Cambridge Studies in Advanced Mathematics, vol. 2, Cambridge
  University Press, 1983. DOI: `10.1017/CBO9780511608728`.
* B. Weiss, *Strictly ergodic models for dynamical systems*, Bulletin of the American Mathematical
  Society (N.S.) 13 (1985), no. 2, 143–147. DOI: `10.1090/S0273-0979-1985-15399-6`.
-/

public section

namespace PaperLib.Dynamics.Ergodic.JewettKriegerFdn.StrictlyErgodicCapstone

open Filter Function MeasureTheory Set
open scoped Topology ENNReal
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.RokhlinTowerUniformPartitions
  (itineraryWord wordCylinder wordFreq subwordFreq measurableSet_wordCylinder)
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.BlockConcatenation
  (IsConcatOf abs_wordFreq_sub_le_of_subword_of_isConcatOf)
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.NestedAlpernTowers
  (TowerStage stageZero stageZero_part exists_next_towerStage)
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.UniformBlockRefinement
  (measurable_zpow_toEquiv pow_toEquiv_apply zpow_negSucc_toEquiv_apply)
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.CantorSubshiftModel
  (cantorShiftMetricSpace cantorShiftMetricSpace_toTopologicalSpace
   cantorShiftHomeomorph cantorSubshiftHomeomorph prefixPartition
   isStrictlyErgodicModel_of_uniform_separating_sequence
   exists_strictlyErgodic_cantorSubshift_of_not_isAperiodic)

/-! ### 1. Separating Measurable Binary Observables and Coordinate Projections -/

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

private lemma subwordFreq_eq {α : Type*} [DecidableEq α] {N L : ℕ}
    (u : Fin N → α) (w : Fin L → α) :
    subwordFreq u w =
      (((Finset.univ : Finset (Fin N)).filter fun k =>
          ∃ h : k.1 + L ≤ N, ∀ i : Fin L, u ⟨k.1 + i.1, by omega⟩ = w i).card : ℝ) / (N : ℝ) :=
  rfl

private lemma mem_wordCylinder_iff {X α : Type*} [MeasurableSpace X]
    (e : X ≃ᵐ X) (π : X → α) (L : ℕ) (w : Fin L → α) (x : X) :
    x ∈ wordCylinder e π L w ↔ itineraryWord e π L x = w := Iff.rfl

private lemma subwordFreq_comp_eq_sum {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    {N L : ℕ} (φ : α → β) (u : Fin N → α) (w : Fin L → β) :
    subwordFreq (φ ∘ u) w =
      ∑ w' ∈ (Finset.univ : Finset (Fin L → α)).filter (fun w' => φ ∘ w' = w),
        subwordFreq u w' := by
  classical
  simp only [subwordFreq_eq, ← Finset.sum_div, ← Nat.cast_sum]
  congr 1; norm_cast
  let F : Finset (Fin L → α) :=
    (Finset.univ : Finset (Fin L → α)).filter (fun w' => φ ∘ w' = w)
  let S : (Fin L → α) → Finset (Fin N) := fun w' =>
    (Finset.univ : Finset (Fin N)).filter fun k =>
      ∃ h : k.1 + L ≤ N, ∀ i : Fin L, u ⟨k.1 + i.1, by omega⟩ = w' i
  have hdisj : (F : Set (Fin L → α)).PairwiseDisjoint S := by
    intro w₁ _ w₂ _ hne
    change Disjoint (S w₁) (S w₂)
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
    exact hne (funext fun i => (hk₁.2 i).symm.trans (hk₂.2 i))
  have heq :
      ((Finset.univ : Finset (Fin N)).filter fun k =>
        ∃ h : k.1 + L ≤ N, ∀ i : Fin L, (φ ∘ u) ⟨k.1 + i.1, by omega⟩ = w i) =
      F.biUnion S := by
    ext k
    simp only [F, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨hk, hw⟩
      exact ⟨fun i => u ⟨k.1 + i.1, by omega⟩, funext hw, hk, fun _ => rfl⟩
    · rintro ⟨w', hw', hk, hu⟩
      refine ⟨hk, fun i => ?_⟩
      change φ (u ⟨k.1 + i.1, by omega⟩) = w i
      rw [hu i]
      exact congrFun hw' i
  rw [heq, Finset.card_biUnion hdisj]

private lemma measureReal_wordCylinder_comp_eq_sum {X α β : Type*}
    [MeasurableSpace X] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype α] [DecidableEq β]
    (e : X ≃ᵐ X) (μ : Measure X) [IsFiniteMeasure μ]
    (π : X → α) (hπ : Measurable π) (φ : α → β) (L : ℕ) (w : Fin L → β) :
    μ.real (wordCylinder e (φ ∘ π) L w) =
      ∑ w' ∈ (Finset.univ : Finset (Fin L → α)).filter (fun w' => φ ∘ w' = w),
        μ.real (wordCylinder e π L w') := by
  classical
  let F : Finset (Fin L → α) :=
    (Finset.univ : Finset (Fin L → α)).filter (fun w' => φ ∘ w' = w)
  have hunion : wordCylinder e (φ ∘ π) L w = ⋃ w' ∈ F, wordCylinder e π L w' := by
    ext x
    simp only [F, mem_wordCylinder_iff, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun hx => ⟨itineraryWord e π L x, hx, rfl⟩,
      fun ⟨_, hw', h⟩ => by rw [← h] at hw'; exact hw'⟩
  have hdisj : (F : Set (Fin L → α)).PairwiseDisjoint (fun w' => wordCylinder e π L w') := by
    intro w₁ _ w₂ _ hne
    change Disjoint (wordCylinder e π L w₁) (wordCylinder e π L w₂)
    rw [Set.disjoint_left]
    exact fun _ hx₁ hx₂ => hne (hx₁.symm.trans hx₂)
  rw [hunion]
  exact measureReal_biUnion_finset hdisj (fun w' _ => measurableSet_wordCylinder e hπ L w')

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

private lemma abs_measureReal_wordCylinder_sub_le {X α : Type*} [MeasurableSpace X]
    (e : X ≃ᵐ X) (μ : Measure X) [IsFiniteMeasure μ] (hmp : MeasurePreserving e μ μ)
    (π₁ π₂ : X → α) (L : ℕ) (w : Fin L → α) :
    |μ.real (wordCylinder e π₁ L w) - μ.real (wordCylinder e π₂ L w)| ≤
      (L : ℝ) * μ.real {x : X | π₁ x ≠ π₂ x} := by
  have hbound : ∀ (f₁ f₂ : X → α),
      μ.real (wordCylinder e f₁ L w) - μ.real (wordCylinder e f₂ L w) ≤
        (L : ℝ) * μ.real {x : X | f₁ x ≠ f₂ x} := by
    intro f₁ f₂
    let C₁ := wordCylinder e f₁ L w
    let C₂ := wordCylinder e f₂ L w
    let D' : Set X := {x : X | f₁ x ≠ f₂ x}
    have hsub : C₁ ⊆ C₂ ∪ ⋃ i : Fin L, (e^[i.1]) ⁻¹' D' := by
      intro x hx₁
      by_cases hx₂ : x ∈ C₂
      · exact Or.inl hx₂
      · right
        have hne : itineraryWord e f₁ L x ≠ itineraryWord e f₂ L x :=
          fun heq => hx₂ (heq.symm.trans hx₁)
        obtain ⟨i, hi⟩ : ∃ i : Fin L, f₁ (e^[i.1] x) ≠ f₂ (e^[i.1] x) := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        exact Set.mem_iUnion.mpr ⟨i, hi⟩
    have h1 : μ.real C₁ ≤ μ.real C₂ + μ.real (⋃ i : Fin L, (e^[i.1]) ⁻¹' D') :=
      (measureReal_mono hsub).trans (measureReal_union_le _ _)
    have h2 : μ.real (⋃ i : Fin L, (e^[i.1]) ⁻¹' D') ≤
        ∑ i : Fin L, μ.real ((e^[i.1]) ⁻¹' D') := measureReal_iUnion_fintype_le _
    have h3 : ∀ i : Fin L, μ.real ((e^[i.1]) ⁻¹' D') = μ.real D' := fun i => by
      simp only [measureReal_def]; congr 1
      have hemb : MeasurableEmbedding (e^[i.1]) := by
        induction i.1 with
        | zero => exact MeasurableEmbedding.id
        | succ k ih => rw [Function.iterate_succ']; exact e.measurableEmbedding.comp ih
      exact (hmp.iterate i.1).measure_preimage_emb hemb D'
    simp only [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    linarith
  rw [abs_le]
  refine ⟨?_, hbound π₁ π₂⟩
  have hsym := hbound π₂ π₁
  rw [show {x : X | π₂ x ≠ π₁ x} = {x : X | π₁ x ≠ π₂ x} by ext x; exact ne_comm] at hsym
  linarith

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

/-! ### 2. Inductive Nested Alpern Tower Sequence and Uniform Separating Limit -/

section UniformSeparatingConstruction

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

private noncomputable def stageSeq
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (herg : Ergodic e μ) (hap : RokhlinTowerUniformPartitions.IsAperiodic e μ)
    (A : ℕ → X → Bool) (hA : ∀ n, Measurable (A n)) : ∀ n : ℕ, TowerStage e μ n
  | 0 => stageZero e μ (A 0) (hA 0)
  | n + 1 =>
    Classical.choose
      (exists_next_towerStage e μ herg hap (stageSeq e μ herg hap A hA n)
        (A (n + 1)) (hA (n + 1)) (2 ^ (n + 2))
        (1 / (2 : ℝ) ^ ((n + 2) * (n + 3))) (1 / (2 : ℝ) ^ (n + 4))
        (by positivity) (by positivity))

private lemma stageSeq_spec
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (herg : Ergodic e μ) (hap : RokhlinTowerUniformPartitions.IsAperiodic e μ)
    (A : ℕ → X → Bool) (hA : ∀ n, Measurable (A n)) (n : ℕ) :
    let S := stageSeq e μ herg hap A hA n
    let S' := stageSeq e μ herg hap A hA (n + 1)
    let π_tilde : X → (Fin (n + 2) → Bool) := fun x => Fin.snoc (S.part x) (A (n + 1) x)
    S'.dom ⊆ S.dom ∧
    S'.base ⊆ S.base ∧
    2 ^ (n + 2) ≤ S'.hMin ∧
    S'.errBound = 1 / (2 : ℝ) ^ ((n + 2) * (n + 3)) ∧
    S'.targetFreq = (fun L w => μ.real (wordCylinder e π_tilde L w)) ∧
    μ.real {x | S'.part x ≠ π_tilde x} < 1 / (2 : ℝ) ^ (n + 4) ∧
    ∀ b ∈ S'.base,
      IsConcatOf S.columnSet
        (fun i : Fin (S'.ret b) => Fin.init (itineraryWord e S'.part (S'.ret b) b i)) :=
  Classical.choose_spec
    (exists_next_towerStage e μ herg hap (stageSeq e μ herg hap A hA n)
      (A (n + 1)) (hA (n + 1)) (2 ^ (n + 2))
      (1 / (2 : ℝ) ^ ((n + 2) * (n + 3))) (1 / (2 : ℝ) ^ (n + 4))
      (by positivity) (by positivity))

private lemma stageSeq_column_isConcatOf
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (herg : Ergodic e μ) (hap : RokhlinTowerUniformPartitions.IsAperiodic e μ)
    (A : ℕ → X → Bool) (hA : ∀ n, Measurable (A n))
    {n m : ℕ} (hnm : n ≤ m) :
    ∀ b ∈ (stageSeq e μ herg hap A hA m).base,
      IsConcatOf (stageSeq e μ herg hap A hA n).columnSet
        (fun i : Fin ((stageSeq e μ herg hap A hA m).ret b) =>
          projFin hnm
            (itineraryWord e (stageSeq e μ herg hap A hA m).part
              ((stageSeq e μ herg hap A hA m).ret b) b i)) := by
  induction m, hnm using Nat.le_induction with
  | base =>
    intro b hb
    exact IsConcatOf.single ⟨b, hb, rfl⟩
  | succ m hnm ih =>
    intro b hb
    have hstep := (stageSeq_spec e μ herg hap A hA m).2.2.2.2.2.2 b hb
    have hmap := hstep.map_letter (projFin hnm)
    refine hmap.trans ?_
    rintro _ ⟨p, ⟨b', hb', rfl⟩, rfl⟩
    exact ih b' hb'

private lemma stageSeq_projected_column_uniform
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (herg : Ergodic e μ) (hap : RokhlinTowerUniformPartitions.IsAperiodic e μ)
    (A : ℕ → X → Bool) (hA : ∀ n, Measurable (A n))
    (m : ℕ) {k : ℕ} (hk : k ≤ m + 1) {L : ℕ} (hL : L ≤ m + 2)
    (w : Fin L → (Fin (k + 1) → Bool))
    {p : Σ d : ℕ, Fin d → (Fin (m + 2) → Bool)}
    (hp : p ∈ (stageSeq e μ herg hap A hA (m + 1)).columnSet) :
    let π_tilde : X → (Fin (m + 2) → Bool) :=
      fun x => Fin.snoc ((stageSeq e μ herg hap A hA m).part x) (A (m + 1) x)
    |subwordFreq (projFin hk ∘ p.2) w -
      μ.real (wordCylinder e (projFin hk ∘ π_tilde) L w)| ≤
      1 / (2 : ℝ) ^ (m + 2) := by
  classical
  set S := stageSeq e μ herg hap A hA m
  set S' := stageSeq e μ herg hap A hA (m + 1)
  set π_tilde : X → (Fin (m + 2) → Bool) := fun x => Fin.snoc (S.part x) (A (m + 1) x)
  have hspec := stageSeq_spec e μ herg hap A hA m
  have herr : S'.errBound = 1 / (2 : ℝ) ^ ((m + 2) * (m + 3)) := hspec.2.2.2.1
  have htarg : S'.targetFreq = fun L w => μ.real (wordCylinder e π_tilde L w) := hspec.2.2.2.2.1
  have hπ_meas : Measurable π_tilde := Measurable.of_eval fun i =>
    Fin.lastCases (by simpa [π_tilde] using hA (m + 1)) (fun j => by
      have hfn :
          (fun x => π_tilde x j.castSucc) = (fun v : Fin (m + 1) → Bool => v j) ∘ S.part :=
        funext fun x => Fin.snoc_castSucc (α := fun _ => Bool) (A (m + 1) x) (S.part x) j
      rw [hfn]; exact (measurable_pi_apply j).comp S.measurable_part) i
  dsimp only
  rw [subwordFreq_comp_eq_sum (projFin hk) p.2 w,
    measureReal_wordCylinder_comp_eq_sum e μ π_tilde hπ_meas (projFin hk) L w,
    ← Finset.sum_sub_distrib]
  set F : Finset (Fin L → (Fin (m + 2) → Bool)) :=
    (Finset.univ : Finset (Fin L → (Fin (m + 2) → Bool))).filter (fun w' => projFin hk ∘ w' = w)
  have hsum : ∑ w' ∈ F, |subwordFreq p.2 w' - μ.real (wordCylinder e π_tilde L w')| ≤
      (F.card : ℝ) * (1 / (2 : ℝ) ^ ((m + 2) * (m + 3))) := by
    calc ∑ w' ∈ F, |subwordFreq p.2 w' - μ.real (wordCylinder e π_tilde L w')|
        ≤ ∑ _w' ∈ F, (1 / (2 : ℝ) ^ ((m + 2) * (m + 3))) :=
          Finset.sum_le_sum fun w' _ => by
            have hu := S'.columnSet_uniform hp hL w'; rw [herr, htarg] at hu; exact hu
      _ = (F.card : ℝ) * (1 / (2 : ℝ) ^ ((m + 2) * (m + 3))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : F.card ≤ 2 ^ ((m + 2) * (m + 2)) := by
    calc F.card ≤ (Finset.univ : Finset (Fin L → (Fin (m + 2) → Bool))).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = 2 ^ ((m + 2) * L) := by simp [← pow_mul]
      _ ≤ 2 ^ ((m + 2) * (m + 2)) :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left (m + 2) hL)
  have hpow_eq : (2 : ℝ) ^ ((m + 2) * (m + 2)) * (1 / (2 : ℝ) ^ ((m + 2) * (m + 3))) =
      1 / (2 : ℝ) ^ (m + 2) := by
    rw [show (m + 2) * (m + 3) = (m + 2) * (m + 2) + (m + 2) by ring, pow_add]; field_simp
  calc |∑ w' ∈ F, (subwordFreq p.2 w' - μ.real (wordCylinder e π_tilde L w'))|
      ≤ (F.card : ℝ) * (1 / (2 : ℝ) ^ ((m + 2) * (m + 3))) :=
        (Finset.abs_sum_le_sum_abs _ _).trans hsum
    _ ≤ (2 : ℝ) ^ ((m + 2) * (m + 2)) * (1 / (2 : ℝ) ^ ((m + 2) * (m + 3))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = 1 / (2 : ℝ) ^ (m + 2) := hpow_eq

private lemma stageSeq_part_eq_of_eq
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (herg : Ergodic e μ) (hap : RokhlinTowerUniformPartitions.IsAperiodic e μ)
    (A : ℕ → X → Bool) (hA : ∀ n, Measurable (A n))
    {a b : ℕ} (hab : a = b) (x : X) (j : ℕ) (ha : j < a + 1) :
    (stageSeq e μ herg hap A hA a).part x ⟨j, ha⟩ =
      (stageSeq e μ herg hap A hA b).part x ⟨j, hab ▸ ha⟩ := by
  subst hab; rfl

private lemma stageSeq_diff_tail_bound
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (herg : Ergodic e μ) (hap : RokhlinTowerUniformPartitions.IsAperiodic e μ)
    (A : ℕ → X → Bool) (hA : ∀ n, Measurable (A n))
    (Q : ℕ → X → Bool) (X_stab : Set X) (hX_stab_null : μ X_stabᶜ = 0)
    (hstab : ∀ x ∈ X_stab, ∀ j : ℕ, ∃ N : ℕ, ∀ r ≥ N,
      (stageSeq e μ herg hap A hA (j + r)).part x ⟨j, by omega⟩ = Q j x)
    (m k : ℕ) (hkm : k ≤ m) :
    let π_tilde : X → (Fin (m + 2) → Bool) :=
      fun x => Fin.snoc ((stageSeq e μ herg hap A hA m).part x) (A (m + 1) x)
    μ.real {x : X | prefixPartition Q k x ≠ projFin (Nat.le_succ_of_le hkm) (π_tilde x)} ≤
      1 / (2 : ℝ) ^ (m + 3) := by
  set S := stageSeq e μ herg hap A hA
  set π_tilde : X → (Fin (m + 2) → Bool) := fun x => Fin.snoc ((S m).part x) (A (m + 1) x)
  let E : ℕ → Set X := fun j =>
    {x : X | (S (m + j + 1)).part x ≠
      (Fin.snoc ((S (m + j)).part x) (A (m + j + 1) x) : Fin (m + j + 2) → Bool)}
  have hsub : {x : X | prefixPartition Q k x ≠ projFin (Nat.le_succ_of_le hkm) (π_tilde x)} ⊆
      X_stabᶜ ∪ ⋃ j : ℕ, E j := by
    intro x hx
    by_cases hxs : x ∈ X_stab
    · right
      have hcoord : ∃ i : Fin (k + 1), Q i.1 x ≠ (S m).part x ⟨i.1, by omega⟩ := by
        by_contra hall; push Not at hall; apply hx; funext i
        change Q i.1 x = π_tilde x ⟨i.1, by omega⟩
        exact (hall i).trans
          (Fin.snoc_castSucc (α := fun _ => Bool) (A (m + 1) x)
            ((S m).part x) ⟨i.1, by omega⟩).symm
      obtain ⟨i, hi⟩ := hcoord
      obtain ⟨N, hN⟩ := hstab x hxs i.1
      set t : ℕ := max m (i.1 + N)
      have hmt : m ≤ t := le_max_left _ _
      have hNt : i.1 + N ≤ t := le_max_right _ _
      have hSt : (S t).part x ⟨i.1, by omega⟩ = Q i.1 x :=
        (stageSeq_part_eq_of_eq e μ herg hap A hA (show i.1 + (t - i.1) = t by omega)
          x i.1 (by omega)).symm.trans (hN (t - i.1) (by omega))
      have hstep_exists : ∀ d : ℕ,
          (S (m + d)).part x ⟨i.1, by omega⟩ ≠ (S m).part x ⟨i.1, by omega⟩ →
          ∃ j < d, (S (m + j + 1)).part x ⟨i.1, by omega⟩ ≠
            (S (m + j)).part x ⟨i.1, by omega⟩ := fun d => by
        induction d with
        | zero => intro h; exact absurd rfl h
        | succ d ih =>
          intro hne
          by_cases hprev : (S (m + d)).part x ⟨i.1, by omega⟩ = (S m).part x ⟨i.1, by omega⟩
          · exact ⟨d, Nat.lt_succ_self d, by rwa [hprev]⟩
          · obtain ⟨j, hj, hjn⟩ := ih hprev; exact ⟨j, Nat.lt_succ_of_lt hj, hjn⟩
      have hdiff_t : (S (m + (t - m))).part x ⟨i.1, by omega⟩ ≠
          (S m).part x ⟨i.1, by omega⟩ := by
        rw [stageSeq_part_eq_of_eq e μ herg hap A hA (show m + (t - m) = t by omega)
          x i.1 (by omega), hSt]
        exact hi
      obtain ⟨j, _, hj⟩ := hstep_exists (t - m) hdiff_t
      refine Set.mem_iUnion.mpr ⟨j, fun heq => hj ?_⟩
      exact (congrFun heq ⟨i.1, by omega⟩).trans
        (Fin.snoc_castSucc (α := fun _ => Bool) (A (m + j + 1) x)
          ((S (m + j)).part x) ⟨i.1, by omega⟩)
    · exact Or.inl hxs
  have hE_meas : ∀ j : ℕ, μ (E j) ≤ ENNReal.ofReal (1 / (2 : ℝ) ^ ((m + 4) + j)) := fun j => by
    have hlt := (stageSeq_spec e μ herg hap A hA (m + j)).2.2.2.2.2.1
    rw [← ofReal_measureReal (s := E j), show m + 4 + j = m + j + 4 by omega]
    exact ENNReal.ofReal_le_ofReal hlt.le
  have hμ_le : μ {x : X | prefixPartition Q k x ≠ projFin (Nat.le_succ_of_le hkm) (π_tilde x)} ≤
      ENNReal.ofReal (1 / (2 : ℝ) ^ (m + 3)) := by
    calc μ {x : X | prefixPartition Q k x ≠ projFin (Nat.le_succ_of_le hkm) (π_tilde x)}
        ≤ μ (X_stabᶜ ∪ ⋃ j : ℕ, E j) := measure_mono hsub
      _ ≤ μ X_stabᶜ + μ (⋃ j : ℕ, E j) := measure_union_le _ _
      _ = μ (⋃ j : ℕ, E j) := by rw [hX_stab_null, zero_add]
      _ ≤ ∑' j : ℕ, μ (E j) := measure_iUnion_le _
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (1 / (2 : ℝ) ^ ((m + 4) + j)) := tsum_le_tsum hE_meas
      _ = ENNReal.ofReal (∑' j : ℕ, (1 / (2 : ℝ) ^ ((m + 4) + j))) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
          (summable_div_two_pow 1 (m + 4))).symm
      _ = ENNReal.ofReal (1 / (2 : ℝ) ^ (m + 3)) := by
        rw [tsum_div_two_pow, show m + 4 = (m + 3) + 1 by omega, pow_succ]
        congr 1; field_simp
  dsimp only; rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ_le).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- **Uniform Separating Partitions Theorem**: every invertible ergodic aperiodic
measure-preserving transformation `(X, μ, e)` on a standard Borel probability space admits a
sequence of measurable binary observables `Q : ℕ → X → Bool` and a full-measure two-sided
`e`-invariant Borel subset `X₀ ⊆ X` on which `Q` separates points and has uniform finite-prefix
empirical word frequencies. -/
theorem exists_uniform_separating_partitions
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving e μ μ) (herg : Ergodic e μ)
    (hap : RokhlinTowerUniformPartitions.IsAperiodic e μ) :
    ∃ (Q : ℕ → X → Bool) (X₀ : Set X),
      (∀ k, Measurable (Q k)) ∧
      MeasurableSet X₀ ∧
      MapsTo e X₀ X₀ ∧
      MapsTo e.symm X₀ X₀ ∧
      μ X₀ᶜ = 0 ∧
      (∀ (k L : ℕ) (w : Fin L → (Fin (k + 1) → Bool)) (ε : ℝ), 0 < ε →
        ∃ W₀ : ℕ, ∀ W ≥ W₀, ∀ x ∈ X₀,
          |wordFreq e (prefixPartition Q k) L w W x -
            μ.real (wordCylinder e (prefixPartition Q k) L w)| < ε) ∧
      Set.InjOn (fun x k => Q k x) X₀ := by
  obtain ⟨f, hf_meas, hf_inj⟩ := exists_measurable_injective_nat_bool (X := X)
  let A : ℕ → X → Bool := fun n x => f x (Nat.unpair n).1
  have hA : ∀ n, Measurable (A n) := fun n => hf_meas (Nat.unpair n).1
  set S := stageSeq e μ herg hap A hA
  have hQ_exists : ∀ k : ℕ, ∃ q : X → Bool,
      Measurable q ∧
      (∀ᵐ x ∂μ, ∃ N : ℕ, ∀ r ≥ N, (S (k + r)).part x ⟨k, by omega⟩ = q x) ∧
      μ.real {x | q x ≠ (S k).part x ⟨k, by omega⟩} ≤ 1 / (2 : ℝ) ^ (k + 3) := fun k => by
    let P : ℕ → X → Bool := fun r x => (S (k + r)).part x ⟨k, by omega⟩
    have hP_meas : ∀ r, Measurable (P r) := fun r =>
      (measurable_pi_apply (⟨k, by omega⟩ : Fin (k + r + 1))).comp (S (k + r)).measurable_part
    have hP_diff : ∀ r, μ.real {x | P (r + 1) x ≠ P r x} <
        (1 / (2 : ℝ) ^ (k + 3)) / (2 : ℝ) ^ (r + 1) := fun r => by
      have hspec := (stageSeq_spec e μ herg hap A hA (k + r)).2.2.2.2.2.1
      have hsub : {x : X | P (r + 1) x ≠ P r x} ⊆
          {x : X | (S (k + r + 1)).part x ≠
            (Fin.snoc ((S (k + r)).part x) (A (k + r + 1) x) : Fin (k + r + 2) → Bool)} := by
        intro x hx heq; apply hx
        have hval := congrFun heq ⟨k, by omega⟩
        have hsnoc : (Fin.snoc ((S (k + r)).part x) (A (k + r + 1) x) : Fin (k + r + 2) → Bool)
              ⟨k, by omega⟩ = (S (k + r)).part x ⟨k, by omega⟩ :=
          Fin.snoc_castSucc (α := fun _ => Bool) (A (k + r + 1) x)
            ((S (k + r)).part x) ⟨k, by omega⟩
        exact hval.trans hsnoc
      have hpow : (1 / (2 : ℝ) ^ (k + r + 4)) = (1 / (2 : ℝ) ^ (k + 3)) / (2 : ℝ) ^ (r + 1) := by
        rw [show k + r + 4 = (k + 3) + (r + 1) by omega, pow_add]; field_simp
      rw [← hpow]
      exact lt_of_le_of_lt (measureReal_mono hsub) hspec
    exact ae_eventually_eq_of_summable_diff_bool μ P hP_meas (1 / (2 : ℝ) ^ (k + 3))
      (by positivity) hP_diff
  choose Q hQ_meas hQ_stab hQ_dist using hQ_exists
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
  have hQ_close_A : ∀ k : ℕ, μ.real {x : X | Q k x ≠ A k x} ≤ 1 / (2 : ℝ) ^ (k + 2) := fun k => by
    have hSA : μ.real {x : X | (S k).part x ⟨k, by omega⟩ ≠ A k x} ≤ 1 / (2 : ℝ) ^ (k + 3) := by
      cases k with
      | zero =>
        rw [show {x : X | (S 0).part x ⟨0, by omega⟩ ≠ A 0 x} = ∅ by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
          exact stageZero_part e μ (A 0) (hA 0) x ⟨0, by omega⟩, measureReal_empty]
        positivity
      | succ k =>
        have hspec := (stageSeq_spec e μ herg hap A hA k).2.2.2.2.2.1
        have hsub : {x : X | (S (k + 1)).part x ⟨k + 1, by omega⟩ ≠ A (k + 1) x} ⊆
            {x : X | (S (k + 1)).part x ≠
              (Fin.snoc ((S k).part x) (A (k + 1) x) : Fin (k + 2) → Bool)} := fun x hx heq =>
          hx ((congrFun heq (Fin.last (k + 1))).trans
            (Fin.snoc_last (α := fun _ => Bool) (A (k + 1) x) ((S k).part x)))
        exact (measureReal_mono hsub).trans hspec.le
    have hsub : {x : X | Q k x ≠ A k x} ⊆ {x : X | Q k x ≠ (S k).part x ⟨k, by omega⟩} ∪
        {x : X | (S k).part x ⟨k, by omega⟩ ≠ A k x} := fun x hx =>
      if h1 : Q k x = (S k).part x ⟨k, by omega⟩ then Or.inr fun h2 => hx (h1.trans h2)
      else Or.inl h1
    calc μ.real {x : X | Q k x ≠ A k x}
        ≤ μ.real {x : X | Q k x ≠ (S k).part x ⟨k, by omega⟩} +
            μ.real {x : X | (S k).part x ⟨k, by omega⟩ ≠ A k x} :=
          (measureReal_mono hsub).trans (measureReal_union_le _ _)
      _ ≤ 1 / (2 : ℝ) ^ (k + 3) + 1 / (2 : ℝ) ^ (k + 3) := add_le_add (hQ_dist k) hSA
      _ = 1 / (2 : ℝ) ^ (k + 2) := by rw [show k + 3 = (k + 2) + 1 by omega, pow_succ]; ring
  let X_sep : Set X :=
    ⋂ j : ℕ, ⋃ R : ℕ, ⋂ (r : ℕ) (_ : R ≤ r), {x : X | Q (Nat.pair j r) x = f x j}
  have hX_sep_meas : MeasurableSet X_sep :=
    MeasurableSet.iInter fun j => MeasurableSet.iUnion fun R =>
      MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ =>
        (measurableSet_ne_of_countable (hQ_meas (Nat.pair j r)) (hf_meas j)).compl.congr
          (by ext x; simp)
  have hX_sep_null : μ X_sepᶜ = 0 := by
    have hae_j : ∀ j : ℕ, ∀ᵐ x ∂μ, ∃ R : ℕ, ∀ r ≥ R, Q (Nat.pair j r) x = f x j := fun j => by
      let B : ℕ → Set X := fun r => {x : X | Q (Nat.pair j r) x ≠ f x j}
      have hB_le : ∀ r : ℕ, μ (B r) ≤ ENNReal.ofReal (1 / (2 : ℝ) ^ (2 + r)) := fun r => by
        have hpair_ge : r ≤ Nat.pair j r := Nat.right_le_pair j r
        have hA_pair : A (Nat.pair j r) = fun x => f x j := by
          funext x; simp only [A, Nat.unpair_pair]
        have hreal : μ.real (B r) ≤ 1 / (2 : ℝ) ^ (2 + r) := by
          calc μ.real (B r) = μ.real {x : X | Q (Nat.pair j r) x ≠ A (Nat.pair j r) x} := by
                simp only [B, hA_pair]
            _ ≤ 1 / (2 : ℝ) ^ (Nat.pair j r + 2) := hQ_close_A (Nat.pair j r)
            _ ≤ 1 / (2 : ℝ) ^ (2 + r) :=
              one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
        rw [← ofReal_measureReal (s := B r)]
        exact ENNReal.ofReal_le_ofReal hreal
      have hsum_ne_top : ∑' r : ℕ, μ (B r) ≠ ∞ :=
        ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' r : ℕ, (1 / (2 : ℝ) ^ (2 + r))))
          ((tsum_le_tsum hB_le).trans_eq
            (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
              (summable_div_two_pow 1 2)).symm)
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
  let X₀ : Set X := (⋂ n : ℕ, (S n).dom) ∩ ⋂ t : ℤ, (e.toEquiv ^ t) ⁻¹' (X_stab ∩ X_sep)
  have hX₀_meas : MeasurableSet X₀ :=
    (MeasurableSet.iInter fun n => (S n).measurableSet_dom).inter
      (MeasurableSet.iInter fun t => (measurable_zpow_toEquiv e t) (hX_stab_meas.inter hX_sep_meas))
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
    have h1 : Q (Nat.pair j (max Rx Ry)) x = f x j :=
      Set.mem_iInter.mp (Set.mem_iInter.mp hRx (max Rx Ry)) (le_max_left _ _)
    have h2 : Q (Nat.pair j (max Rx Ry)) y = f y j :=
      Set.mem_iInter.mp (Set.mem_iInter.mp hRy (max Rx Ry)) (le_max_right _ _)
    rw [← h1, ← h2]; exact congrFun hxy (Nat.pair j (max Rx Ry))
  have hunif : ∀ (k L : ℕ) (w : Fin L → (Fin (k + 1) → Bool)) (ε : ℝ), 0 < ε →
      ∃ W₀ : ℕ, ∀ W ≥ W₀, ∀ x ∈ X₀,
        |wordFreq e (prefixPartition Q k) L w W x -
          μ.real (wordCylinder e (prefixPartition Q k) L w)| < ε := by
    intro k L w ε hε
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((1 + 2 * (L : ℝ)) / (ε / 2))
    set m₀ : ℕ := max (max k L) N₁
    set n : ℕ := m₀ + 1
    have hkm₀ : k ≤ m₀ := le_trans (le_max_left _ _) (le_max_left _ _)
    have hkn : k ≤ n := Nat.le_succ_of_le hkm₀
    have hLn : L ≤ n + 1 := by omega
    have hn_err : (1 + 2 * (L : ℝ)) / (2 : ℝ) ^ (n + 1) < ε / 2 := by
      have hpow_gt : (m₀ : ℝ) < (2 : ℝ) ^ (n + 1) := by
        exact_mod_cast lt_of_lt_of_le Nat.lt_two_pow_self
          (Nat.pow_le_pow_right (by omega) (by omega))
      have hgt : (1 + 2 * (L : ℝ)) / (ε / 2) < (2 : ℝ) ^ (n + 1) :=
        lt_of_lt_of_le hN₁ (le_trans (by exact_mod_cast le_max_right (max k L) N₁) hpow_gt.le)
      rw [div_lt_iff₀ (by positivity)]
      have hgt' := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε / 2)).mp hgt; linarith
    obtain ⟨W₁, hW₁⟩ := exists_nat_gt ((2 * ((S n).hMax : ℝ) + 2 * (L : ℝ)) / (ε / 2))
    refine ⟨max 1 W₁, fun W hW x hx => ?_⟩
    have hW_pos : 0 < W := lt_of_lt_of_le (by positivity : 0 < 1) (le_trans (le_max_left _ _) hW)
    have hW_err : (2 * ((S n).hMax : ℝ) + 2 * (L : ℝ)) / (W : ℝ) < ε / 2 := by
      have hgt : (2 * ((S n).hMax : ℝ) + 2 * (L : ℝ)) / (ε / 2) < (W : ℝ) :=
        lt_of_lt_of_le hW₁ (by exact_mod_cast le_trans (le_max_right 1 W₁) hW)
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hW_pos)]
      have hgt' := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε / 2)).mp hgt; linarith
    have hstab_all : ∀ (i : Fin W) (j : Fin (k + 1)),
        ∃ N : ℕ, ∀ r ≥ N, (S (j.1 + r)).part (e^[i.1] x) ⟨j.1, by omega⟩ = Q j.1 (e^[i.1] x) :=
      fun i j => by
        have hxi : e^[i.1] x ∈ X_stab := by
          have hmem := (Set.mem_iInter.mp hx.2 (i.1 : ℤ)).1
          rwa [← pow_toEquiv_apply e i.1 x]
        obtain ⟨N, hN⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hxi j.1)
        exact ⟨N, fun r hr => Set.mem_iInter.mp (Set.mem_iInter.mp hN r) hr⟩
    choose Nfin hNfin using hstab_all
    set m : ℕ := max n
      ((Finset.univ : Finset (Fin W × Fin (k + 1))).sup fun p => p.2.1 + Nfin p.1 p.2)
    have hnm : n ≤ m := le_max_left _ _
    have hkm : k ≤ m := le_trans hkn hnm
    have hmatch_Q : ∀ i : Fin W,
        itineraryWord e (prefixPartition Q k) W x i =
          projFin hkm (itineraryWord e (S m).part W x i) := fun i => funext fun j => by
      have hle_m : j.1 + Nfin i j ≤ m :=
        le_trans (Finset.le_sup (f := fun p : Fin W × Fin (k + 1) => p.2.1 + Nfin p.1 p.2)
          (Finset.mem_univ (i, j))) (le_max_right _ _)
      exact (hNfin i j (m - j.1) (by omega)).symm.trans
        (stageSeq_part_eq_of_eq e μ herg hap A hA (by omega) (e^[i.1] x) j.1 (by omega))
    obtain ⟨R, off, u, hu_cat, hoff, hu_match⟩ :=
      (S m).itineraryWord_subword_of_isConcatOf (Set.mem_iInter.mp hx.1 m) W
    have hu_n : IsConcatOf (S n).columnSet (projFin hnm ∘ u) :=
      (hu_cat.map_letter (projFin hnm)).trans (by
        rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
        exact stageSeq_column_isConcatOf e μ herg hap A hA hnm b hb)
    let 𝒲 : Set (Σ d : ℕ, Fin d → (Fin (k + 1) → Bool)) :=
      (fun p : Σ d : ℕ, Fin d → (Fin (n + 1) → Bool) => ⟨p.1, projFin hkn ∘ p.2⟩) ''
        (S n).columnSet
    have hu_k : IsConcatOf 𝒲 (projFin hkm ∘ u) := by
      rw [show projFin hkm ∘ u = projFin hkn ∘ (projFin hnm ∘ u) from rfl]
      exact hu_n.map_letter (projFin hkn)
    have hmatch_u : ∀ i : Fin W,
        itineraryWord e (prefixPartition Q k) W x i = (projFin hkm ∘ u) ⟨off + i.1, by omega⟩ :=
      fun i => by rw [hmatch_Q i, hu_match i]; rfl
    set π_tilde_n : X → (Fin (n + 1) → Bool) := fun y => Fin.snoc ((S m₀).part y) (A (m₀ + 1) y)
    set c : ℝ := μ.real (wordCylinder e (projFin hkn ∘ π_tilde_n) L w)
    have hc1 : c ≤ 1 := by
      change μ.real (wordCylinder e (projFin hkn ∘ π_tilde_n) L w) ≤ 1
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top
        ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)).trans (by simp)
    have hwf := abs_wordFreq_sub_le_of_subword_of_isConcatOf e (prefixPartition Q k) 𝒲 L
      (S n).hMin (S n).hMax W w c (1 / (2 : ℝ) ^ (n + 1)) (S n).hMin_pos hW_pos
      measureReal_nonneg hc1 (by positivity)
      (by rintro _ ⟨p, hp, rfl⟩; exact (S n).columnSet_bounds hp)
      (by rintro _ ⟨p, hp, rfl⟩
          exact stageSeq_projected_column_uniform e μ herg hap A hA m₀ hkn hLn w hp)
      x R off (projFin hkm ∘ u) hu_k hoff hmatch_u
    have hL_hmin : (L : ℝ) / ((S n).hMin : ℝ) ≤ (L : ℝ) / (2 : ℝ) ^ (n + 1) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg L) (by positivity)
        (by exact_mod_cast (stageSeq_spec e μ herg hap A hA m₀).2.2.1)
    have hcyl_diff : |c - μ.real (wordCylinder e (prefixPartition Q k) L w)| ≤
        (L : ℝ) / (2 : ℝ) ^ (n + 2) := by
      rw [abs_sub_comm]
      calc |μ.real (wordCylinder e (prefixPartition Q k) L w) - c|
          ≤ (L : ℝ) * μ.real {y : X | prefixPartition Q k y ≠ projFin hkn (π_tilde_n y)} :=
            abs_measureReal_wordCylinder_sub_le e μ hmp (prefixPartition Q k)
              (projFin hkn ∘ π_tilde_n) L w
        _ ≤ (L : ℝ) * (1 / (2 : ℝ) ^ (n + 2)) :=
            mul_le_mul_of_nonneg_left
              (stageSeq_diff_tail_bound e μ herg hap A hA Q X_stab hX_stab_null
                (fun y hy j => by
                  obtain ⟨N, hN⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hy j)
                  exact ⟨N, fun r hr => Set.mem_iInter.mp (Set.mem_iInter.mp hN r) hr⟩)
                m₀ k hkm₀)
              (Nat.cast_nonneg L)
        _ = (L : ℝ) / (2 : ℝ) ^ (n + 2) := by ring
    have hL_pow : (L : ℝ) / (2 : ℝ) ^ (n + 2) ≤ (L : ℝ) / (2 : ℝ) ^ (n + 1) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg L) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have htri := abs_sub_le (wordFreq e (prefixPartition Q k) L w W x) c
      (μ.real (wordCylinder e (prefixPartition Q k) L w))
    have hsum_err : 1 / (2 : ℝ) ^ (n + 1) + (L : ℝ) / (2 : ℝ) ^ (n + 1) +
        (L : ℝ) / (2 : ℝ) ^ (n + 1) = (1 + 2 * (L : ℝ)) / (2 : ℝ) ^ (n + 1) := by ring
    linarith
  exact ⟨Q, X₀, hQ_meas, hX₀_meas, hX₀_fwd, hX₀_bwd, hX₀_null, hunif, hinj⟩

end UniformSeparatingConstruction

/-! ### 3. The Unconditional Jewett–Krieger–Hansel Capstone Theorems -/

section CapstoneTheorems

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

/-- **Jewett–Krieger–Hansel Theorem on a Cantor Subshift (Aperiodic Case)**: every invertible
ergodic aperiodic measure-preserving transformation `(X, μ, e)` on a standard Borel probability
space admits a strictly ergodic Cantor subshift model `K ⊆ (ℤ → ℕ → Bool)`. -/
theorem jewettKrieger_cantorSubshift_aperiodic
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving e μ μ) (herg : Ergodic e μ)
    (hap : RokhlinTowerUniformPartitions.IsAperiodic e μ) :
    ∃ (K : Set (ℤ → ℕ → Bool)) (_hK_ne : K.Nonempty) (_hK_closed : IsClosed K)
      (hK_fwd : MapsTo cantorShiftHomeomorph K K)
      (hK_bwd : MapsTo cantorShiftHomeomorph.symm K K),
      let S : K ≃ₜ K := cantorSubshiftHomeomorph K hK_fwd hK_bwd
      MeasureTheory.IsStrictlyErgodic (S : K → K) ∧
        MeasureTheory.IsStrictlyErgodicModel (e : X → X) μ (S : K → K) := by
  obtain ⟨Q, X₀, hQ, hX₀_m, hX₀_fwd, hX₀_bwd, hX₀_null, hunif, hinj⟩ :=
    exists_uniform_separating_partitions e μ hmp herg hap
  obtain ⟨hK_ne, hK_closed, hK_fwd, hK_bwd, hSE, _, hModel⟩ :=
    isStrictlyErgodicModel_of_uniform_separating_sequence e μ hmp Q hQ X₀ hX₀_m
      hX₀_fwd hX₀_bwd hX₀_null hunif hinj
  exact ⟨_, hK_ne, hK_closed, hK_fwd, hK_bwd, hSE, hModel⟩

/-- **Jewett–Krieger–Hansel Theorem on a Cantor Subshift**: unconditionally under standard Lean
axioms, every invertible ergodic measure-preserving transformation `(X, μ, e)` on a standard Borel
probability space (whether aperiodic or periodic) admits a strictly ergodic Cantor subshift model
`K ⊆ (ℤ → ℕ → Bool)`. -/
theorem jewettKrieger_cantorSubshift
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving e μ μ) (herg : Ergodic e μ) :
    ∃ (K : Set (ℤ → ℕ → Bool)) (_hK_ne : K.Nonempty) (_hK_closed : IsClosed K)
      (hK_fwd : MapsTo cantorShiftHomeomorph K K)
      (hK_bwd : MapsTo cantorShiftHomeomorph.symm K K),
      let S : K ≃ₜ K := cantorSubshiftHomeomorph K hK_fwd hK_bwd
      MeasureTheory.IsStrictlyErgodic (S : K → K) ∧
        MeasureTheory.IsStrictlyErgodicModel (e : X → X) μ (S : K → K) := by
  by_cases hap : RokhlinTowerUniformPartitions.IsAperiodic e μ
  · exact jewettKrieger_cantorSubshift_aperiodic e μ hmp herg hap
  · exact exists_strictlyErgodic_cantorSubshift_of_not_isAperiodic e μ hmp herg hap

/-- **Jewett–Krieger–Hansel Strictly Ergodic Model Theorem**: unconditionally under standard Lean
axioms, every invertible ergodic measure-preserving transformation `(X, μ, e)` on a standard Borel
probability space admits a strictly ergodic model `(Y, S)` on a compact, totally disconnected,
metrizable Borel space `Y`. -/
theorem jewettKrieger_exists_strictlyErgodicModel
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving e μ μ) (herg : Ergodic e μ) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : TotallyDisconnectedSpace Y)
      (_ : MeasurableSpace Y) (_ : BorelSpace Y) (S : Y ≃ₜ Y),
      MeasureTheory.IsStrictlyErgodicModel (e : X → X) μ (S : Y → Y) := by
  obtain ⟨K, _, hK_closed, hK_fwd, hK_bwd, _, hModel⟩ :=
    jewettKrieger_cantorSubshift e μ hmp herg
  let _ : MetricSpace (ℤ → ℕ → Bool) := cantorShiftMetricSpace
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_closed.isCompact
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    cantorSubshiftHomeomorph K hK_fwd hK_bwd, hModel⟩

/-- **Jewett–Krieger–Hansel Uniquely Ergodic Model Theorem**: unconditionally under standard Lean
axioms, every invertible ergodic measure-preserving transformation `(X, μ, e)` on a standard Borel
probability space admits a uniquely ergodic model `(Y, S)` on a compact, totally disconnected,
metrizable Borel space `Y`. -/
theorem jewettKrieger_exists_uniquelyErgodicModel
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving e μ μ) (herg : Ergodic e μ) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : TotallyDisconnectedSpace Y)
      (_ : MeasurableSpace Y) (_ : BorelSpace Y) (S : Y ≃ₜ Y),
      MeasureTheory.IsUniquelyErgodicModel (e : X → X) μ (S : Y → Y) := by
  obtain ⟨Y, hM, hC, hTD, hMS, hB, S, hModel⟩ :=
    jewettKrieger_exists_strictlyErgodicModel e μ hmp herg
  exact ⟨Y, hM, hC, hTD, hMS, hB, S, hModel.isUniquelyErgodicModel⟩

end CapstoneTheorems

/-! ### 4. Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

section NonVacuityWitnesses

private def boolSwapEquiv : Bool ≃ᵐ Bool :=
  ⟨⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩, Measurable.of_discrete, Measurable.of_discrete⟩

private example :
    let μ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
    ∃ (K : Set (ℤ → ℕ → Bool)) (_ : K.Nonempty) (_ : IsClosed K)
      (hK_fwd : MapsTo cantorShiftHomeomorph K K)
      (hK_bwd : MapsTo cantorShiftHomeomorph.symm K K),
      let S : K ≃ₜ K := cantorSubshiftHomeomorph K hK_fwd hK_bwd
      MeasureTheory.IsStrictlyErgodic (S : K → K) ∧
        MeasureTheory.IsStrictlyErgodicModel (boolSwapEquiv : Bool → Bool) μ (S : K → K) := by
  let μ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have : IsProbabilityMeasure μ := ⟨by
    change ((2 : ℝ≥0∞)⁻¹ • Measure.count) Set.univ = 1
    rw [smul_apply, smul_eq_mul, Measure.count_apply_finite _ Set.finite_univ,
      show ((Set.finite_univ (α := Bool)).toFinset.card : ℝ≥0∞) = 2 by simp,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩
  have hmp : MeasurePreserving boolSwapEquiv μ μ :=
    ⟨boolSwapEquiv.measurable, Measure.ext_of_singleton fun b => by
      rw [Measure.map_apply boolSwapEquiv.measurable (measurableSet_singleton b),
        show (boolSwapEquiv : Bool → Bool) ⁻¹' {b} = {!b} by
          ext x; cases x <;> cases b <;> simp [boolSwapEquiv]]
      simp [μ]⟩
  have herg : Ergodic boolSwapEquiv μ :=
    { toMeasurePreserving := hmp
      aeconst_set := fun s _ hs => by
        have hpt : ∀ b : Bool, ((!b) ∈ s) ↔ (b ∈ s) := fun b => by
          by_contra hne
          have hsub : {b} ⊆ {x : Bool | ¬ ((x ∈ (boolSwapEquiv : Bool → Bool) ⁻¹' s) ↔
              (x ∈ s))} := fun x hx => by
            rw [Set.mem_singleton_iff] at hx; subst hx; simpa [boolSwapEquiv] using hne
          have h0 : μ {b} = 0 := measure_mono_null hsub (ae_iff.mp hs)
          simp [μ] at h0
        by_cases hf : false ∈ s
        · have ht : true ∈ s := (hpt true).mp hf
          have huniv : s = Set.univ := by ext b; cases b <;> simp [hf, ht]
          rw [huniv]
          exact Filter.eventuallyEmptyOrUniv_iff.mpr
            (Or.inl (Eventually.of_forall fun _ => trivial))
        · have ht : true ∉ s := fun h => hf ((hpt true).mpr h)
          have hempty : s = ∅ := by ext b; cases b <;> simp [hf, ht]
          rw [hempty]
          exact Filter.eventuallyEmptyOrUniv_iff.mpr
            (Or.inr (Eventually.of_forall fun _ => id)) }
  exact jewettKrieger_cantorSubshift boolSwapEquiv μ hmp herg

private lemma fourier_sqrt_two_ne_one {n : ℤ} (hn : n ≠ 0) :
    fourier (T := (1 : ℝ)) (-n) ((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)) ≠ 1 := by
  intro h
  rw [fourier_coe_apply, Complex.ofReal_one, div_one, Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hceq : ((-n : ℤ) : ℂ) * (Real.sqrt 2 : ℂ) = (k : ℂ) :=
    mul_left_cancel₀ hpi (by linear_combination hk)
  have hreq : ((-n : ℤ) : ℝ) * Real.sqrt 2 = (k : ℝ) := by exact_mod_cast hceq
  have hn' : -(n : ℝ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast hn)
  have hrat : (((k : ℚ) / ((-n : ℤ) : ℚ) : ℚ) : ℝ) = Real.sqrt 2 := by
    push_cast; rw [div_eq_iff hn', mul_comm]; simpa using hreq.symm
  exact irrational_sqrt_two ⟨(k : ℚ) / ((-n : ℤ) : ℚ), hrat⟩

private lemma isAperiodic_addLeft_sqrt_two :
    let α : AddCircle (1 : ℝ) := (Real.sqrt 2 : ℝ)
    RokhlinTowerUniformPartitions.IsAperiodic
      ((Homeomorph.addLeft α).toMeasurableEquiv : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))
      AddCircle.haarAddCircle := by
  intro α n hn
  have hiter : ∀ k (x : AddCircle (1 : ℝ)),
      ((Homeomorph.addLeft α).toMeasurableEquiv : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))^[k] x =
        k • α + x := fun k x => by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih]; change α + (k • α + x) = _; module
  have hempty : {x : AddCircle (1 : ℝ) |
      ((Homeomorph.addLeft α).toMeasurableEquiv : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))^[n] x =
        x} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, hiter n x]
    intro heq
    have h0 : n • α = 0 := add_eq_right.mp heq
    have hcoe : (((n : ℝ) * Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      simpa [α, nsmul_eq_mul, QuotientAddGroup.mk_zsmul] using h0
    rw [QuotientAddGroup.eq_zero_iff] at hcoe
    obtain ⟨k, hk⟩ := hcoe
    have hrat : (((k : ℚ) / (n : ℚ) : ℚ) : ℝ) = Real.sqrt 2 := by
      push_cast
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      rw [div_eq_iff hn_ne, mul_comm]; simpa [zsmul_eq_mul] using hk
    exact irrational_sqrt_two ⟨(k : ℚ) / (n : ℚ), hrat⟩
  rw [hempty, measure_empty]

private lemma ergodic_addLeft_sqrt_two :
    let α : AddCircle (1 : ℝ) := (Real.sqrt 2 : ℝ)
    Ergodic ((Homeomorph.addLeft α).toMeasurableEquiv : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))
      AddCircle.haarAddCircle := by
  intro α
  let μ : Measure (AddCircle (1 : ℝ)) := AddCircle.haarAddCircle
  have hmp : MeasurePreserving (fun x : AddCircle (1 : ℝ) => α + x) μ μ :=
    measurePreserving_add_left μ α
  refine { toMeasurePreserving := hmp, aeconst_set := fun s hs_m hs_inv => ?_ }
  obtain ⟨s₀, _, hs₀_meas, hs₀_ae⟩ := hs_m.exists_measurable_subset_ae_eq
  have hs₀_inv : (fun x : AddCircle (1 : ℝ) => α + x) ⁻¹' s₀ =ᵐ[μ] s₀ :=
    ((hmp.quasiMeasurePreserving.preimage_ae_eq hs₀_ae).trans hs_inv).trans hs₀_ae.symm
  let f : Lp ℂ 2 μ := indicatorConstLp 2 hs₀_meas (measure_ne_top μ s₀) (1 : ℂ)
  have hf_ae : (f : AddCircle (1 : ℝ) → ℂ) =ᵐ[μ] s₀.indicator (1 : AddCircle (1 : ℝ) → ℂ) :=
    indicatorConstLp_coeFn
  have hf_inv : (fun x => (f : AddCircle (1 : ℝ) → ℂ) (α + x)) =ᵐ[μ]
      (f : AddCircle (1 : ℝ) → ℂ) := by
    have h1 := hmp.quasiMeasurePreserving.ae_eq_comp hf_ae
    have h2 : (fun x => s₀.indicator (1 : AddCircle (1 : ℝ) → ℂ) (α + x)) =ᵐ[μ]
        s₀.indicator (1 : AddCircle (1 : ℝ) → ℂ) := by
      filter_upwards [hs₀_inv] with x hx
      by_cases hxs : x ∈ s₀
      · have hxa : α + x ∈ s₀ := hx.mpr hxs
        simp [Set.indicator_of_mem hxs, Set.indicator_of_mem hxa]
      · have hxa : α + x ∉ s₀ := fun h => hxs (hx.mp h)
        simp [Set.indicator_of_notMem hxs, Set.indicator_of_notMem hxa]
    exact (h1.trans h2).trans hf_ae.symm
  have hcoeff : ∀ n : ℤ, n ≠ 0 → fourierCoeff (f : AddCircle (1 : ℝ) → ℂ) n = 0 := fun n hn => by
    have hfourier_add : ∀ x : AddCircle (1 : ℝ),
        fourier (T := (1 : ℝ)) (-n) (α + x) =
          fourier (T := (1 : ℝ)) (-n) α * fourier (T := (1 : ℝ)) (-n) x := fun x => by
      refine QuotientAddGroup.induction_on x fun r => ?_
      change fourier (T := (1 : ℝ)) (-n) ((Real.sqrt 2 + r : ℝ) : AddCircle (1 : ℝ)) =
        fourier (T := (1 : ℝ)) (-n) ((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)) *
          fourier (T := (1 : ℝ)) (-n) ((r : ℝ) : AddCircle (1 : ℝ))
      rw [fourier_coe_apply, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
      congr 1; push_cast; ring
    have htr : fourierCoeff (f : AddCircle (1 : ℝ) → ℂ) n =
        fourier (T := (1 : ℝ)) (-n) α * fourierCoeff (f : AddCircle (1 : ℝ) → ℂ) n := by
      change ∫ x, fourier (-n) x • (f : AddCircle (1 : ℝ) → ℂ) x ∂μ =
        fourier (-n) α * ∫ x, fourier (-n) x • (f : AddCircle (1 : ℝ) → ℂ) x ∂μ
      calc ∫ x, fourier (-n) x • (f : AddCircle (1 : ℝ) → ℂ) x ∂μ
          = ∫ x, fourier (-n) (α + x) • (f : AddCircle (1 : ℝ) → ℂ) (α + x) ∂μ :=
            (MeasureTheory.integral_add_left_eq_self _ α).symm
        _ = ∫ x, fourier (-n) α * (fourier (-n) x • (f : AddCircle (1 : ℝ) → ℂ) x) ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [hf_inv] with x hx
            rw [hx, hfourier_add x, smul_eq_mul, smul_eq_mul, mul_assoc]
        _ = fourier (-n) α * ∫ x, fourier (-n) x • (f : AddCircle (1 : ℝ) → ℂ) x ∂μ :=
            integral_const_mul _ _
    have hne : (1 - fourier (T := (1 : ℝ)) (-n) α) ≠ 0 := fun h0 =>
      fourier_sqrt_two_ne_one hn (sub_eq_zero.mp h0).symm
    exact (mul_eq_zero.mp (by linear_combination htr)).resolve_left hne
  let c : ℂ := fourierCoeff (f : AddCircle (1 : ℝ) → ℂ) 0
  let g : Lp ℂ 2 μ := c • fourierBasis (T := (1 : ℝ)) 0
  have hfg : f = g := by
    apply (fourierBasis (T := (1 : ℝ))).repr.injective
    ext n
    rw [fourierBasis_repr, map_smul, lp.coeFn_smul, Pi.smul_apply, HilbertBasis.repr_self,
      lp.single_apply, smul_eq_mul]
    by_cases hn : n = 0
    · subst hn; simp [c]
    · simp [hn, hcoeff n hn]
  have hg_ae : (g : AddCircle (1 : ℝ) → ℂ) =ᵐ[μ] fun _ => c := by
    have h1 := Lp.coeFn_smul c (fourierBasis (T := (1 : ℝ)) 0)
    have h2 : (fourierBasis (T := (1 : ℝ)) 0 : AddCircle (1 : ℝ) → ℂ) =ᵐ[μ]
        ⇑(fourier (T := (1 : ℝ)) 0) := by
      rw [coe_fourierBasis]; exact coeFn_fourierLp 2 0
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, Pi.smul_apply, hx2, fourier_zero, smul_eq_mul, mul_one]
  have hind_const : s₀.indicator (1 : AddCircle (1 : ℝ) → ℂ) =ᵐ[μ] fun _ => c :=
    (hf_ae.symm.trans (hfg ▸ EventuallyEq.rfl)).trans hg_ae
  rw [Filter.eventuallyEmptyOrUniv_iff]
  by_cases hc : c = 0
  · right
    filter_upwards [hind_const, hs₀_ae] with x hxc hxs hx
    simp [Set.indicator_of_mem (hxs.mpr hx), hc] at hxc
  · left
    filter_upwards [hind_const, hs₀_ae] with x hxc hxs
    by_contra hx
    simp [Set.indicator_of_notMem (fun h => hx (hxs.mp h))] at hxc
    exact hc hxc.symm

private example :
    let α : AddCircle (1 : ℝ) := (Real.sqrt 2 : ℝ)
    let e : AddCircle (1 : ℝ) ≃ᵐ AddCircle (1 : ℝ) := (Homeomorph.addLeft α).toMeasurableEquiv
    ∃ (K : Set (ℤ → ℕ → Bool)) (_ : K.Nonempty) (_ : IsClosed K)
      (hK_fwd : MapsTo cantorShiftHomeomorph K K)
      (hK_bwd : MapsTo cantorShiftHomeomorph.symm K K),
      let S : K ≃ₜ K := cantorSubshiftHomeomorph K hK_fwd hK_bwd
      MeasureTheory.IsStrictlyErgodic (S : K → K) ∧
        MeasureTheory.IsStrictlyErgodicModel (e : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))
          AddCircle.haarAddCircle (S : K → K) := by
  let α : AddCircle (1 : ℝ) := (Real.sqrt 2 : ℝ)
  exact jewettKrieger_cantorSubshift_aperiodic (Homeomorph.addLeft α).toMeasurableEquiv
    AddCircle.haarAddCircle (measurePreserving_add_left _ α)
    ergodic_addLeft_sqrt_two isAperiodic_addLeft_sqrt_two

end NonVacuityWitnesses

end PaperLib.Dynamics.Ergodic.JewettKriegerFdn.StrictlyErgodicCapstone
