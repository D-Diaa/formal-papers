module

public import PaperLib.Probability.MarkovProcess.SequencePathMeasure
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Independent-Site Factorization of Sequence Jump-Path Measures

This module defines the per-site projection maps `siteProjection` and `allSitesProjection` from
the single-site sequence jump-path space `SeqJumpPath α n` to single-site CTMC jump paths
`CTMCJumpPath α`. For any context-dependent sequence evolution model
`M : ContextDependentRates α n`, we prove that the independent-site path density factorizes
pointwise across sites on the ordered time simplex, establish the simplex-interleaving
measure-preservation theorem pushing forward the restricted sequence reference measure to the
product of restricted single-site reference measures, and deduce that under the independent-site
endpoint-conditioned path measure `ismSeqPathMeasure`, the per-site jump-path projections are
jointly independent with marginals equal to the single-site endpoint-conditioned Markov bridge laws
`endpointCondPathMeasure (ismSiteRateMatrix M i)`. All theorems are proved under standard Lean
axioms.

## Main declarations

* `ProbabilityTheory.siteProjection`, `ProbabilityTheory.allSitesProjection`,
  `ProbabilityTheory.measurable_siteProjection`, `ProbabilityTheory.measurable_allSitesProjection`,
  `ProbabilityTheory.sum_siteProjection_length`: per-site jump-path projections, measurability,
  and jump-count conservation.
* `ProbabilityTheory.seqJumpPathAdmissible_iff_forall_siteProjection`,
  `ProbabilityTheory.ismSeqPathDensity_eq_prod`: sitewise admissibility characterization and
  pointwise factorization of the independent-site path density.
* `ProbabilityTheory.map_allSitesProjection_seqPathRefMeasure_restrict`,
  `ProbabilityTheory.map_allSitesProjection_ismSeqPathMeasure`,
  `ProbabilityTheory.integral_prod_siteProjection_ismSeqPathMeasure`: simplex-interleaving
  pushforward identity, measure-theoretic site independence under `ismSeqPathMeasure`, and
  product expectation factorization.
* `ProbabilityTheory.map_allSitesProjection_ismSeqPathMeasure_twoSiteBoolModel`: concrete two-site
  binary witness.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

universe u

private lemma measurable_sigmaMk_aux {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (i : ι) : Measurable (Sigma.mk i : β i → Sigma β) :=
  fun _ hs ↦ MeasurableSpace.measurableSet_iInf.mp hs i

private lemma measurableEmbedding_sigmaMk_aux {ι : Type*} {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] (i : ι) :
    MeasurableEmbedding (Sigma.mk i : β i → Sigma β) where
  injective := sigma_mk_injective
  measurable := measurable_sigmaMk_aux i
  measurableSet_image' := by
    intro s hs
    refine MeasurableSpace.measurableSet_iInf.mpr fun j ↦ ?_
    by_cases hji : j = i
    · subst hji
      change MeasurableSet ((Sigma.mk j : β j → Sigma β) ⁻¹' (Sigma.mk j '' s))
      rw [Set.preimage_image_eq s sigma_mk_injective]
      exact hs
    · change MeasurableSet ((Sigma.mk j : β j → Sigma β) ⁻¹' (Sigma.mk i '' s))
      have hpre : (Sigma.mk j : β j → Sigma β) ⁻¹' (Sigma.mk i '' s) = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false]
        rintro ⟨y, _, hy⟩
        exact hji (congrArg Sigma.fst hy).symm
      rw [hpre]
      exact MeasurableSet.empty

private lemma measurable_from_sigma_aux {ι γ : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    [MeasurableSpace γ] {f : Sigma β → γ} (hf : ∀ i, Measurable fun x ↦ f ⟨i, x⟩) :
    Measurable f :=
  fun _ hs ↦ MeasurableSpace.measurableSet_iInf.mpr fun i ↦ hf i hs

/-! ### 1. Site-Projection Maps and Jump-Count Conservation -/

section SiteProjection

variable {α : Type u} {n : ℕ}

/-- Projection of a sequence jump path `P` onto site `i : Fin n`, extracting the time-ordered
subsequence of jumps `(t j, b j)` occurring at site `s j = i`. -/
def siteProjection (i : Fin n) (P : SeqJumpPath α n) : CTMCJumpPath α :=
  let S : Finset (Fin P.1) := Finset.univ.filter fun j : Fin P.1 ↦ P.2.2.1 j = i
  let idx : Fin S.card ↪o Fin P.1 := S.orderEmbOfFin rfl
  ⟨S.card, fun k ↦ P.2.1 (idx k), fun k ↦ P.2.2.2 (idx k)⟩

/-- Definitional unfolding of `siteProjection`. -/
theorem siteProjection_def (i : Fin n) (P : SeqJumpPath α n) :
    siteProjection i P =
      ⟨(Finset.univ.filter fun j : Fin P.1 ↦ P.2.2.1 j = i).card,
        fun k ↦ P.2.1 ((Finset.univ.filter fun j : Fin P.1 ↦ P.2.2.1 j = i).orderEmbOfFin rfl k),
        fun k ↦ P.2.2.2
          ((Finset.univ.filter fun j : Fin P.1 ↦ P.2.2.1 j = i).orderEmbOfFin rfl k)⟩ := by
  rfl

/-- Simultaneous projection of a sequence jump path onto all `n` sites. -/
def allSitesProjection (P : SeqJumpPath α n) : Fin n → CTMCJumpPath α :=
  fun i ↦ siteProjection i P

/-- Definitional unfolding of `allSitesProjection`. -/
theorem allSitesProjection_def (P : SeqJumpPath α n) :
    allSitesProjection P = fun i ↦ siteProjection i P := by rfl

/-- Evaluation of `allSitesProjection` at site `i`. -/
@[simp]
theorem allSitesProjection_apply (P : SeqJumpPath α n) (i : Fin n) :
    allSitesProjection P i = siteProjection i P := by rfl

/-- The site projection `siteProjection i` is measurable on `SeqJumpPath α n`. -/
theorem measurable_siteProjection [MeasurableSpace α] (i : Fin n) :
    Measurable (siteProjection (α := α) i) := by
  refine measurable_from_sigma_aux fun m ↦ ?_
  intro E hE
  have hpre : (fun p : (Fin m → ℝ) × (Fin m → Fin n) × (Fin m → α) ↦
        siteProjection i ⟨m, p⟩) ⁻¹' E =
      ⋃ s : Fin m → Fin n,
        {p : (Fin m → ℝ) × (Fin m → Fin n) × (Fin m → α) | p.2.1 = s} ∩
          (fun p : (Fin m → ℝ) × (Fin m → Fin n) × (Fin m → α) ↦
            siteProjection i ⟨m, p.1, s, p.2.2⟩) ⁻¹' E := by
    ext ⟨t, s, b⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hmem
      exact ⟨s, rfl, hmem⟩
    · rintro ⟨s', hs', hmem⟩
      rw [Set.mem_ofPred] at hs'
      dsimp only at hs'
      subst hs'
      exact hmem
  rw [hpre]
  refine MeasurableSet.iUnion fun s ↦ ?_
  have hs_meas : MeasurableSet
      {p : (Fin m → ℝ) × (Fin m → Fin n) × (Fin m → α) | p.2.1 = s} :=
    (MeasurableSet.of_discrete (s := {s})).preimage (measurable_fst.comp measurable_snd)
  have hslice_meas : Measurable fun p : (Fin m → ℝ) × (Fin m → Fin n) × (Fin m → α) ↦
      siteProjection i ⟨m, p.1, s, p.2.2⟩ := by
    let S : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ s j = i
    let idx : Fin S.card ↪o Fin m := S.orderEmbOfFin rfl
    have heq : (fun p : (Fin m → ℝ) × (Fin m → Fin n) × (Fin m → α) ↦
        siteProjection i ⟨m, p.1, s, p.2.2⟩) =
        (Sigma.mk S.card : _ → CTMCJumpPath α) ∘
          (fun p ↦ (fun k ↦ p.1 (idx k), fun k ↦ p.2.2 (idx k))) := by
      funext p
      exact siteProjection_def i ⟨m, p.1, s, p.2.2⟩
    rw [heq]
    refine (measurable_sigmaMk_aux S.card).comp (Measurable.prodMk ?_ ?_)
    · exact Measurable.of_eval fun k ↦ (measurable_pi_apply (idx k)).comp measurable_fst
    · exact Measurable.of_eval fun k ↦
        (measurable_pi_apply (idx k)).comp (measurable_snd.comp measurable_snd)
  exact hs_meas.inter (hslice_meas hE)

/-- The simultaneous site projection `allSitesProjection` is measurable. -/
theorem measurable_allSitesProjection [MeasurableSpace α] :
    Measurable (allSitesProjection (α := α) (n := n)) :=
  Measurable.of_eval fun i ↦ measurable_siteProjection i

/-- The sum of the per-site jump counts equals the total jump count of `P`. -/
theorem sum_siteProjection_length (P : SeqJumpPath α n) :
    ∑ i : Fin n, (siteProjection i P).1 = P.1 := by
  rcases P with ⟨m, t, s, b⟩
  simp_rw [siteProjection_def]
  have hcard := Finset.card_eq_sum_card_fiberwise (f := s) (s := Finset.univ)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  simpa using hcard.symm

end SiteProjection

/-! ### 2. Pointwise Factorization of the Independent-Site Path Density -/

section PointwiseFactorization

variable {α : Type u} {n : ℕ}

/-- Cardinality of `{r : Fin m | r < idx k ∧ s r = i}` equals `k.val`. -/
private lemma card_filter_lt_orderEmbOfFin {m : ℕ} (s : Fin m → Fin n) (i : Fin n)
    (k : Fin (Finset.univ.filter fun j : Fin m ↦ s j = i).card) :
    let S : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ s j = i
    (Finset.univ.filter fun r : Fin m ↦ r < S.orderEmbOfFin rfl k ∧ s r = i).card = k.val := by
  intro S
  let idx := S.orderEmbOfFin rfl
  let A := Finset.univ.filter fun r : Fin m ↦ r < idx k ∧ s r = i
  let B := Finset.univ.filter fun k' : Fin S.card ↦ k' < k
  have himg : B.image idx = A := by
    ext r
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, A, B]
    constructor
    · rintro ⟨k', hk', rfl⟩
      exact ⟨idx.strictMono hk',
        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl k')).2⟩
    · rintro ⟨hrlt, hrs⟩
      have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrs⟩
      have hrrng : r ∈ Set.range idx := by
        rw [Finset.range_orderEmbOfFin]
        exact hrS
      rcases hrrng with ⟨k', hk'⟩
      refine ⟨k', ?_, hk'⟩
      exact idx.strictMono.lt_iff_lt.mp (hk'.symm ▸ hrlt)
  change A.card = k.val
  rw [← himg, Finset.card_image_of_injective _ idx.injective]
  have hB : B = Finset.univ.filter fun k' : Fin S.card ↦ k'.val < k.val := rfl
  rw [hB]
  have hbij : (Finset.univ.filter fun k' : Fin S.card ↦ k'.val < k.val).card =
      (Finset.range k.val).card := by
    refine Finset.card_bij (fun k' _ ↦ k'.val) ?_ ?_ ?_
    · intro k' hk'
      rw [Finset.mem_range]
      exact (Finset.mem_filter.mp hk').2
    · intro a _ b _ hab
      exact Fin.ext hab
    · intro v hv
      rw [Finset.mem_range] at hv
      refine ⟨⟨v, lt_trans hv k.isLt⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hv⟩
  rw [hbij, Finset.card_range]

/-- Coordinate `i` of `seqState x s b j` equals the corresponding entry of the site-`i`
trajectory `Fin.cons (x i) (b ∘ idx)` at index equal to the number of jumps at site `i` strictly
before step `j`. -/
private lemma seqState_site_eq (x : Fin n → α) {m : ℕ} (s : Fin m → Fin n) (b : Fin m → α)
    (i : Fin n) (j : Fin (m + 1)) :
    let S : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ s r = i
    let idx : Fin S.card ↪o Fin m := S.orderEmbOfFin rfl
    let c : ℕ := (Finset.univ.filter fun r : Fin m ↦ r.castSucc < j ∧ s r = i).card
    have hc : c < S.card + 1 := Nat.lt_succ_of_le (Finset.card_le_card fun r hr ↦ by
      rw [Finset.mem_filter] at hr ⊢
      exact ⟨Finset.mem_univ r, hr.2.2⟩)
    seqState x s b j i = Fin.cons (α := fun _ ↦ α) (x i) (fun k ↦ b (idx k)) ⟨c, hc⟩ := by
  intro S idx
  refine Fin.induction ?_ ?_ j
  · simp only [seqState_zero]
    have hc0 : (Finset.univ.filter fun r : Fin m ↦ r.castSucc < (0 : Fin (m + 1)) ∧ s r = i).card =
        0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _ h
      exact (Fin.not_lt_zero r.castSucc) h.1
    have hfin0 : ∀ h : (Finset.univ.filter fun r : Fin m ↦
        r.castSucc < (0 : Fin (m + 1)) ∧ s r = i).card < S.card + 1,
        (⟨(Finset.univ.filter fun r : Fin m ↦
          r.castSucc < (0 : Fin (m + 1)) ∧ s r = i).card, h⟩ : Fin (S.card + 1)) = 0 :=
      fun _ ↦ Fin.ext hc0
    rw [hfin0, Fin.cons_zero]
  · intro q ih
    rw [seqState_succ]
    by_cases hsq : s q = i
    · rw [hsq, Function.update_self]
      have hqS : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hsq⟩
      have hqrng : q ∈ Set.range idx := by
        rw [Finset.range_orderEmbOfFin]
        exact hqS
      rcases hqrng with ⟨k, hk⟩
      have hfilt : (Finset.univ.filter fun r : Fin m ↦ r.castSucc < q.succ ∧ s r = i) =
          insert q (Finset.univ.filter fun r : Fin m ↦ r.castSucc < q.castSucc ∧ s r = i) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hrlt, hrs⟩
          by_cases hrq : r = q
          · exact Or.inl hrq
          · right
            refine ⟨?_, hrs⟩
            rw [Fin.lt_def] at hrlt ⊢
            simp only [Fin.val_castSucc, Fin.val_succ] at hrlt ⊢
            have hne : r.val ≠ q.val := fun hv ↦ hrq (Fin.ext hv)
            omega
        · rintro (rfl | ⟨hrlt, hrs⟩)
          · exact ⟨Fin.castSucc_lt_succ, hsq⟩
          · exact ⟨lt_trans hrlt Fin.castSucc_lt_succ, hrs⟩
      have hnotmem : q ∉ Finset.univ.filter fun r : Fin m ↦
          r.castSucc < q.castSucc ∧ s r = i := by
        rw [Finset.mem_filter]
        exact fun h ↦ (lt_irrefl q.castSucc) h.2.1
      have hcard_prev : (Finset.univ.filter fun r : Fin m ↦
          r.castSucc < q.castSucc ∧ s r = i).card = k.val := by
        have hfeq : (Finset.univ.filter fun r : Fin m ↦ r.castSucc < q.castSucc ∧ s r = i) =
            Finset.univ.filter fun r : Fin m ↦ r < idx k ∧ s r = i := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSucc_lt_castSucc_iff, hk]
        rw [hfeq]
        exact card_filter_lt_orderEmbOfFin s i k
      have hcard_succ : (Finset.univ.filter fun r : Fin m ↦
          r.castSucc < q.succ ∧ s r = i).card = k.val + 1 := by
        rw [hfilt, Finset.card_insert_of_notMem hnotmem, hcard_prev]
      have hfin_eq : ∀ h : (Finset.univ.filter fun r : Fin m ↦
          r.castSucc < q.succ ∧ s r = i).card < S.card + 1,
          (⟨(Finset.univ.filter fun r : Fin m ↦
            r.castSucc < q.succ ∧ s r = i).card, h⟩ : Fin (S.card + 1)) = k.succ :=
        fun _ ↦ Fin.ext hcard_succ
      dsimp only
      rw [hfin_eq, Fin.cons_succ, hk]
    · rw [Function.update_of_ne (Ne.symm hsq), ih]
      have hfilt : (Finset.univ.filter fun r : Fin m ↦ r.castSucc < q.succ ∧ s r = i) =
          Finset.univ.filter fun r : Fin m ↦ r.castSucc < q.castSucc ∧ s r = i := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hrlt, hrs⟩
          have hrq : r ≠ q := fun heq ↦ hsq (heq ▸ hrs)
          refine ⟨?_, hrs⟩
          rw [Fin.lt_def] at hrlt ⊢
          simp only [Fin.val_castSucc, Fin.val_succ] at hrlt ⊢
          have hne : r.val ≠ q.val := fun hv ↦ hrq (Fin.ext hv)
          omega
        · rintro ⟨hrlt, hrs⟩
          exact ⟨lt_trans hrlt Fin.castSucc_lt_succ, hrs⟩
      congr 1
      exact Fin.ext (congrArg Finset.card hfilt.symm)

private lemma seqState_last_site_eq (x : Fin n → α) {m : ℕ} (s : Fin m → Fin n) (b : Fin m → α)
    (i : Fin n) :
    let S : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ s r = i
    let idx : Fin S.card ↪o Fin m := S.orderEmbOfFin rfl
    seqState x s b (Fin.last m) i =
      Fin.cons (α := fun _ ↦ α) (x i) (fun k ↦ b (idx k)) (Fin.last S.card) := by
  intro S idx
  rw [seqState_site_eq x s b i (Fin.last m)]
  congr 1
  refine Fin.ext ?_
  have hfilt : (Finset.univ.filter fun r : Fin m ↦ r.castSucc < Fin.last m ∧ s r = i) = S := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSucc_lt_last, S]
  simp only [Fin.val_last, hfilt]

private lemma seqState_castSucc_site_eq (x : Fin n → α) {m : ℕ} (s : Fin m → Fin n)
    (b : Fin m → α) (i : Fin n)
    (k : Fin (Finset.univ.filter fun r : Fin m ↦ s r = i).card) :
    let S : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ s r = i
    let idx : Fin S.card ↪o Fin m := S.orderEmbOfFin rfl
    seqState x s b (idx k).castSucc i =
      Fin.cons (α := fun _ ↦ α) (x i) (fun r ↦ b (idx r)) k.castSucc := by
  intro S idx
  rw [seqState_site_eq x s b i (idx k).castSucc]
  congr 1
  refine Fin.ext ?_
  have hfilt : (Finset.univ.filter fun r : Fin m ↦ r.castSucc < (idx k).castSucc ∧ s r = i) =
      Finset.univ.filter fun r : Fin m ↦ r < idx k ∧ s r = i := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSucc_lt_castSucc_iff]
  simp only [Fin.val_castSucc, hfilt]
  exact card_filter_lt_orderEmbOfFin s i k

/-- A sequence jump path is admissible from `x` to `y` if and only if each site projection is
admissible from `x i` to `y i`. -/
theorem seqJumpPathAdmissible_iff_forall_siteProjection (x y : Fin n → α) (P : SeqJumpPath α n) :
    SeqJumpPathAdmissible x y P.2.2.1 P.2.2.2 ↔
      ∀ i : Fin n, JumpStatesAdmissible (x i) (y i) (siteProjection i P).2.2 := by
  rcases P with ⟨m, t, s, b⟩
  rw [seqJumpPathAdmissible_def]
  have hsite_adm : ∀ i : Fin n,
      JumpStatesAdmissible (x i) (y i) (siteProjection i ⟨m, t, s, b⟩).2.2 ↔
        let S : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ s r = i
        let idx : Fin S.card ↪o Fin m := S.orderEmbOfFin rfl
        (∀ k : Fin S.card,
          Fin.cons (α := fun _ ↦ α) (x i) (fun r ↦ b (idx r)) k.succ ≠
            Fin.cons (α := fun _ ↦ α) (x i) (fun r ↦ b (idx r)) k.castSucc) ∧
        Fin.cons (α := fun _ ↦ α) (x i) (fun r ↦ b (idx r)) (Fin.last S.card) = y i := by
    intro i
    rw [siteProjection_def, jumpStatesAdmissible_def]
  simp_rw [hsite_adm]
  constructor
  · rintro ⟨hstep, hlast⟩ i
    let S : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ s r = i
    let idx : Fin S.card ↪o Fin m := S.orderEmbOfFin rfl
    refine ⟨fun k ↦ ?_, ?_⟩
    · rw [Fin.cons_succ, ← seqState_castSucc_site_eq x s b i k]
      have hsi : s (idx k) = i := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl k)).2
      exact (hsi ▸ hstep (idx k)).symm
    · rw [← seqState_last_site_eq x s b i, hlast]
  · intro hall
    refine ⟨fun j ↦ ?_, ?_⟩
    · let i := s j
      let S : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ s r = i
      let idx : Fin S.card ↪o Fin m := S.orderEmbOfFin rfl
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩
      have hjrng : j ∈ Set.range idx := by
        rw [Finset.range_orderEmbOfFin]
        exact hjS
      rcases hjrng with ⟨k, hk⟩
      have hne := (hall i).1 k
      rw [Fin.cons_succ, ← seqState_castSucc_site_eq x s b i k, hk] at hne
      exact hne.symm
    · funext i
      rw [seqState_last_site_eq x s b i]
      exact (hall i).2

/-- Holding-time exponent identity for site `i` under the independent-site model: summing the
inter-arrival times against site `i`'s ISM exit rate along the full sequence path equals the
single-site holding-time integral along `siteProjection i`. -/
private lemma neg_sum_jumpInterArrival_siteExitRate_ismModel [Fintype α] [DecidableEq α]
    (M : ContextDependentRates α n) (T : ℝ) (x : Fin n → α) {m : ℕ}
    (t : Fin m → ℝ) (s : Fin m → Fin n) (b : Fin m → α) (i : Fin n) :
    let S : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ s r = i
    let idx : Fin S.card ↪o Fin m := S.orderEmbOfFin rfl
    (-(∑ j : Fin (m + 1),
        jumpInterArrival T t j * siteExitRate (ismModel M) i (seqState x s b j))) =
      -(∑ k : Fin (S.card + 1),
        jumpInterArrival T (fun r ↦ t (idx r)) k *
          Matrix.departureRate (ismSiteRateMatrix M i)
            (Fin.cons (α := fun _ ↦ α) (x i) (fun r ↦ b (idx r)) k)) := by
  intro S idx
  let d : α → ℝ := Matrix.departureRate (ismSiteRateMatrix M i)
  have hrate : ∀ u : Fin n → α, siteExitRate (ismModel M) i u = d (u i) := fun u ↦ by
    dsimp only [d]
    rw [siteExitRate_ismModel, departureRate_ismSiteRateMatrix]
  simp_rw [hrate]
  have hcons : seqState x s b =
      Fin.cons (α := fun _ ↦ Fin n → α) x (fun j ↦ seqState x s b j.succ) := by
    funext k
    refine Fin.cases ?_ ?_ k <;> simp
  have hLHS := neg_sum_jumpInterArrival_mul_eq T (fun u : Fin n → α ↦ d (u i)) x t
    (fun j ↦ seqState x s b j.succ)
  rw [← hcons] at hLHS
  have hRHS := neg_sum_jumpInterArrival_mul_eq T d (x i) (fun r ↦ t (idx r)) (fun r ↦ b (idx r))
  rw [hLHS, hRHS]
  congr 1
  · have hfilt :
        ∑ j : Fin m, t j * (d (seqState x s b j.succ i) - d (seqState x s b j.castSucc i)) =
        ∑ j ∈ S, t j * (d (seqState x s b j.succ i) - d (seqState x s b j.castSucc i)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with h
      · rfl
      · rw [seqState_succ, Function.update_of_ne (Ne.symm h), sub_self, mul_zero]
    rw [hfilt]
    have hmap : S = Finset.univ.map idx.toEmbedding := by
      ext r
      simp only [Finset.mem_map, Finset.mem_univ, true_and]
      constructor
      · intro hr
        have hr' : r ∈ Set.range idx := by
          rw [Finset.range_orderEmbOfFin]
          exact hr
        rcases hr' with ⟨k, hk⟩
        exact ⟨k, hk⟩
      · rintro ⟨k, rfl⟩
        exact Finset.orderEmbOfFin_mem S rfl k
    conv_lhs => rw [hmap]
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsi : s (idx k) = i := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl k)).2
    change t (idx k) *
        (d (seqState x s b (idx k).succ i) - d (seqState x s b (idx k).castSucc i)) = _
    rw [seqState_succ, hsi, Function.update_self, seqState_castSucc_site_eq x s b i k,
      Fin.cons_succ]
  · rw [seqState_last_site_eq x s b i]

/-- Pointwise factorization of the independent-site path density across sites on the ordered time
simplex. -/
theorem ismSeqPathDensity_eq_prod [Fintype α] [DecidableEq α]
    (M : ContextDependentRates α n) (T : ℝ) (x y : Fin n → α) (P : SeqJumpPath α n)
    (ht : P.2.1 ∈ orderedTimeSimplex T P.1) :
    ismSeqPathDensity M T x y P =
      ∏ i : Fin n, ctmcPathDensity (ismSiteRateMatrix M i) T (x i) (y i) (siteProjection i P) := by
  rcases P with ⟨m, t, s, b⟩
  have ht_site : ∀ i : Fin n, (siteProjection i ⟨m, t, s, b⟩).2.1 ∈
      orderedTimeSimplex T (siteProjection i ⟨m, t, s, b⟩).1 := by
    intro i
    rw [siteProjection_def, mem_orderedTimeSimplex_iff]
    rw [mem_orderedTimeSimplex_iff] at ht
    let S : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ s r = i
    let idx : Fin S.card ↪o Fin m := S.orderEmbOfFin rfl
    exact ⟨fun k ↦ ht.1 (idx k), ht.2.comp idx.strictMono⟩
  by_cases hadm : SeqJumpPathAdmissible x y s b
  · have hadm_site : ∀ i : Fin n,
        JumpStatesAdmissible (x i) (y i) (siteProjection i ⟨m, t, s, b⟩).2.2 :=
      (seqJumpPathAdmissible_iff_forall_siteProjection x y ⟨m, t, s, b⟩).mp hadm
    rw [ismSeqPathDensity_def, dsmSeqPathDensity_def]
    classical
    rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot ⟨ht, hadm⟩).elim]
    have hRHS_eq : ∀ i : Fin n,
        ctmcPathDensity (ismSiteRateMatrix M i) T (x i) (y i) (siteProjection i ⟨m, t, s, b⟩) =
          let S : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ s r = i
          let idx : Fin S.card ↪o Fin m := S.orderEmbOfFin rfl
          (∏ k : Fin S.card,
              ismSiteRateMatrix M i
                (Fin.cons (α := fun _ ↦ α) (x i) (fun r ↦ b (idx r)) k.castSucc)
                (Fin.cons (α := fun _ ↦ α) (x i) (fun r ↦ b (idx r)) k.succ)) *
            Real.exp (-∑ k : Fin (S.card + 1),
              jumpInterArrival T (fun r ↦ t (idx r)) k *
                Matrix.departureRate (ismSiteRateMatrix M i)
                  (Fin.cons (α := fun _ ↦ α) (x i) (fun r ↦ b (idx r)) k)) := by
      intro i
      have hht_i := ht_site i
      have hha_i := hadm_site i
      rw [siteProjection_def] at hht_i hha_i ⊢
      rw [ctmcPathDensity_def]
      exact ite_eq_left_iff.mpr fun hnot ↦ (hnot ⟨hht_i, hha_i⟩).elim
    simp_rw [hRHS_eq, Finset.prod_mul_distrib, ← Real.exp_sum]
    congr 1
    · have hfiber : ∏ j : Fin m,
          tgamma (ismModel M) (s j) (seqState x s b j.castSucc) (b j) =
          ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun r : Fin m ↦ s r = i),
            tgamma (ismModel M) (s j) (seqState x s b j.castSucc) (b j) :=
        (Finset.prod_fiberwise_of_maps_to (g := s) (s := Finset.univ) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _) _).symm
      rw [hfiber]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      let S : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ s r = i
      let idx : Fin S.card ↪o Fin m := S.orderEmbOfFin rfl
      have hprod_idx : ∏ j ∈ S, tgamma (ismModel M) (s j) (seqState x s b j.castSucc) (b j) =
          ∏ k : Fin S.card,
            tgamma (ismModel M) (s (idx k)) (seqState x s b (idx k).castSucc) (b (idx k)) := by
        have hmap : S = Finset.univ.map idx.toEmbedding := by
          ext r
          simp only [Finset.mem_map, Finset.mem_univ, true_and]
          constructor
          · intro hr
            have hr' : r ∈ Set.range idx := by
              rw [Finset.range_orderEmbOfFin]
              exact hr
            rcases hr' with ⟨k, hk⟩
            exact ⟨k, hk⟩
          · rintro ⟨k, rfl⟩
            exact Finset.orderEmbOfFin_mem S rfl k
        conv_lhs => rw [hmap]
        rw [Finset.prod_map]
        rfl
      rw [hprod_idx]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hsi : s (idx k) = i := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl k)).2
      rw [hsi, tgamma_ismModel, seqState_castSucc_site_eq x s b i k, Fin.cons_succ,
        ismSiteRateMatrix_apply]
      have hne : Fin.cons (α := fun _ ↦ α) (x i) (fun r ↦ b (idx r)) k.castSucc ≠ b (idx k) := by
        have hha := hadm_site i
        rw [siteProjection_def] at hha
        have hstep := ((jumpStatesAdmissible_def (x i) (y i) _).mp hha).1 k
        simpa [Fin.cons_succ] using hstep.symm
      exact (ite_eq_right_iff.mpr fun heq ↦ (hne heq).elim).symm
    · rw [Real.exp_eq_exp]
      have hsum_exit : (-(∑ j : Fin (m + 1),
          jumpInterArrival T t j * seqExitRate (ismModel M) (seqState x s b j))) =
          ∑ i : Fin n, -(∑ j : Fin (m + 1),
            jumpInterArrival T t j * siteExitRate (ismModel M) i (seqState x s b j)) := by
        simp_rw [seqExitRate_def, Finset.mul_sum]
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      rw [hsum_exit]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact neg_sum_jumpInterArrival_siteExitRate_ismModel M T x t s b i
  · have hLHS0 : ismSeqPathDensity M T x y ⟨m, t, s, b⟩ = 0 := by
      rw [ismSeqPathDensity_def, dsmSeqPathDensity_def]
      classical
      exact ite_eq_right_iff.mpr fun hmem ↦ (hadm hmem.2).elim
    have hex :
        ∃ i : Fin n, ¬JumpStatesAdmissible (x i) (y i) (siteProjection i ⟨m, t, s, b⟩).2.2 := by
      by_contra hall
      push Not at hall
      exact hadm ((seqJumpPathAdmissible_iff_forall_siteProjection x y ⟨m, t, s, b⟩).mpr hall)
    rcases hex with ⟨i, hi⟩
    have hfac0 : ctmcPathDensity (ismSiteRateMatrix M i) T (x i) (y i)
        (siteProjection i ⟨m, t, s, b⟩) = 0 := by
      rw [ctmcPathDensity_def]
      classical
      exact ite_eq_right_iff.mpr fun hmem ↦ (hi hmem.2).elim
    rw [hLHS0]
    exact (Finset.prod_eq_zero (f := fun i : Fin n ↦
      ctmcPathDensity (ismSiteRateMatrix M i) T (x i) (y i) (siteProjection i ⟨m, t, s, b⟩))
      (Finset.mem_univ i) hfac0).symm

end PointwiseFactorization

/-! ### 3. Simplex-Interleaving Measure Preservation and Site Independence -/

section MeasureFactorizationAux

variable {n : ℕ}

/-- Product of countable `ℝ≥0∞` sums over `Fin d`. -/
private lemma ennreal_prod_tsum_fin : ∀ {d : ℕ} (F : Fin d → ℕ → ℝ≥0∞),
    (∏ i : Fin d, ∑' m : ℕ, F i m) = ∑' k : Fin d → ℕ, ∏ i : Fin d, F i (k i)
  | 0, F => by
    rw [Finset.univ_eq_empty, Finset.prod_empty, tsum_fintype]
    simp
  | d + 1, F => by
    rw [Fin.prod_univ_succ, ennreal_prod_tsum_fin (fun i ↦ F i.succ), ← ENNReal.tsum_mul_right]
    simp_rw [← ENNReal.tsum_mul_left]
    rw [← tsum_prod' (f := fun p : ℕ × (Fin d → ℕ) ↦ F 0 p.1 * ∏ i : Fin d, F i.succ (p.2 i))]
    let e : (ℕ × (Fin d → ℕ)) ≃ (Fin (d + 1) → ℕ) := Fin.consEquiv (fun _ ↦ ℕ)
    rw [← e.tsum_eq]
    refine tsum_congr fun p ↦ ?_
    rw [Fin.prod_univ_succ]
    simp [e]

/-- Product of `ctmcPathRefMeasure α` across `Fin n` decomposes as a `Measure.sum` over jump-count
tuples `k : Fin n → ℕ`. -/
private lemma pi_ctmcPathRefMeasure_eq_sum {α : Type u} [Finite α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] :
    Measure.pi (fun _ : Fin n ↦ ctmcPathRefMeasure α) =
      Measure.sum fun k : Fin n → ℕ ↦
        Measure.pi fun i : Fin n ↦
          ((volume : Measure (Fin (k i) → ℝ)).prod
            (Measure.count : Measure (Fin (k i) → α))).map
              (Sigma.mk (k i) : _ → CTMCJumpPath α) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.sum_apply _ (MeasurableSet.univ_pi hs)]
  have hpi_k : ∀ k : Fin n → ℕ,
      (Measure.pi fun i : Fin n ↦
          ((volume : Measure (Fin (k i) → ℝ)).prod
            (Measure.count : Measure (Fin (k i) → α))).map
              (Sigma.mk (k i) : _ → CTMCJumpPath α)) (Set.univ.pi s) =
        ∏ i : Fin n,
          (((volume : Measure (Fin (k i) → ℝ)).prod
            (Measure.count : Measure (Fin (k i) → α))).map
              (Sigma.mk (k i) : _ → CTMCJumpPath α)) (s i) := fun k ↦ by
    have _ : ∀ i : Fin n, SigmaFinite
        (((volume : Measure (Fin (k i) → ℝ)).prod
          (Measure.count : Measure (Fin (k i) → α))).map
            (Sigma.mk (k i) : _ → CTMCJumpPath α)) := fun i ↦
      (measurableEmbedding_sigmaMk_aux (k i)).sigmaFinite_map
    exact Measure.pi_pi _ s
  simp_rw [hpi_k]
  let F : Fin n → ℕ → ℝ≥0∞ := fun i m ↦
    (((volume : Measure (Fin m → ℝ)).prod
      (Measure.count : Measure (Fin m → α))).map
        (Sigma.mk m : _ → CTMCJumpPath α)) (s i)
  rw [← ennreal_prod_tsum_fin F]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ctmcPathRefMeasure_def, Measure.sum_apply _ (hs i)]

/-- Lebesgue integral decomposition with respect to `Measure.pi (fun _ ↦ ctmcPathRefMeasure α)`. -/
private lemma lintegral_pi_ctmcPathRefMeasure {α : Type u} [Fintype α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {g : (Fin n → CTMCJumpPath α) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ Q, g Q ∂(Measure.pi fun _ : Fin n ↦ ctmcPathRefMeasure α) =
      ∑' k : Fin n → ℕ, ∑ b : ∀ i : Fin n, Fin (k i) → α,
        ∫⁻ u : ∀ i : Fin n, Fin (k i) → ℝ, g (fun i ↦ ⟨k i, u i, b i⟩) := by
  rw [pi_ctmcPathRefMeasure_eq_sum, lintegral_sum_measure]
  congr 1
  ext k
  have _ : ∀ i : Fin n, SigmaFinite
      (((volume : Measure (Fin (k i) → ℝ)).prod
        (Measure.count : Measure (Fin (k i) → α))).map
          (Sigma.mk (k i) : _ → CTMCJumpPath α)) := fun i ↦
    (measurableEmbedding_sigmaMk_aux (k i)).sigmaFinite_map
  have hpi_map : (Measure.pi fun i : Fin n ↦
      ((volume : Measure (Fin (k i) → ℝ)).prod
        (Measure.count : Measure (Fin (k i) → α))).map
          (Sigma.mk (k i) : _ → CTMCJumpPath α)) =
      (Measure.pi fun i : Fin n ↦
        (volume : Measure (Fin (k i) → ℝ)).prod
          (Measure.count : Measure (Fin (k i) → α))).map
        (fun p i ↦ (⟨k i, p i⟩ : CTMCJumpPath α)) :=
    (Measure.pi_map_pi (fun i ↦ (measurable_sigmaMk_aux (k i)).aemeasurable)).symm
  have hmk_meas : Measurable (fun (p : ∀ i : Fin n, (Fin (k i) → ℝ) × (Fin (k i) → α)) (i : Fin n) ↦
      (⟨k i, p i⟩ : CTMCJumpPath α)) :=
    Measurable.of_eval fun i ↦ (measurable_sigmaMk_aux (k i)).comp (measurable_pi_apply i)
  rw [hpi_map, lintegral_map hg hmk_meas]
  let eSplit : ((∀ i : Fin n, Fin (k i) → ℝ) × (∀ i : Fin n, Fin (k i) → α)) ≃ᵐ
      (∀ i : Fin n, (Fin (k i) → ℝ) × (Fin (k i) → α)) :=
    { toFun := fun p i ↦ (p.1 i, p.2 i)
      invFun := fun q ↦ (fun i ↦ (q i).1, fun i ↦ (q i).2)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := Measurable.of_eval fun i ↦
        ((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd)
      measurable_invFun :=
        (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
          (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i)) }
  have hpi_prod : Measure.pi (fun i : Fin n ↦
      (volume : Measure (Fin (k i) → ℝ)).prod (Measure.count : Measure (Fin (k i) → α))) =
      ((Measure.pi fun i : Fin n ↦ (volume : Measure (Fin (k i) → ℝ))).prod
        (Measure.count : Measure (∀ i : Fin n, Fin (k i) → α))).map eSplit := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply eSplit.measurable (MeasurableSet.univ_pi hs)]
    have hmeas_ind : Measurable ((eSplit ⁻¹' Set.univ.pi s).indicator
        (1 : ((∀ i : Fin n, Fin (k i) → ℝ) × (∀ i : Fin n, Fin (k i) → α)) → ℝ≥0∞)) :=
      measurable_const.indicator (eSplit.measurable (MeasurableSet.univ_pi hs))
    rw [← lintegral_indicator_one (eSplit.measurable (MeasurableSet.univ_pi hs)),
      lintegral_prod_symm _ hmeas_ind.aemeasurable, lintegral_count, tsum_fintype]
    have hslice : ∀ b : ∀ i : Fin n, Fin (k i) → α,
        ∫⁻ u, (eSplit ⁻¹' Set.univ.pi s).indicator
            (1 : ((∀ i : Fin n, Fin (k i) → ℝ) × (∀ i : Fin n, Fin (k i) → α)) → ℝ≥0∞) (u, b)
            ∂(Measure.pi fun i : Fin n ↦ (volume : Measure (Fin (k i) → ℝ))) =
          ∏ i : Fin n, volume {u_i : Fin (k i) → ℝ | (u_i, b i) ∈ s i} := by
      intro b
      have hset : (fun u : ∀ i : Fin n, Fin (k i) → ℝ ↦
            (eSplit ⁻¹' Set.univ.pi s).indicator
              (1 : ((∀ i : Fin n, Fin (k i) → ℝ) × (∀ i : Fin n, Fin (k i) → α)) → ℝ≥0∞) (u, b)) =
          (Set.univ.pi fun i ↦ {u_i : Fin (k i) → ℝ | (u_i, b i) ∈ s i}).indicator
            (1 : (∀ i : Fin n, Fin (k i) → ℝ) → ℝ≥0∞) := by
        funext u
        by_cases hu : ∀ i, (u i, b i) ∈ s i
        · have h1 : (u, b) ∈ eSplit ⁻¹' Set.univ.pi s := fun i _ ↦ hu i
          have h2 : u ∈ Set.univ.pi fun i ↦ {u_i | (u_i, b i) ∈ s i} := fun i _ ↦ hu i
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
          rfl
        · have h1 : (u, b) ∉ eSplit ⁻¹' Set.univ.pi s := fun hm ↦ hu fun i ↦ hm i trivial
          have h2 : u ∉ Set.univ.pi fun i ↦ {u_i | (u_i, b i) ∈ s i} :=
            fun hm ↦ hu fun i ↦ hm i trivial
          rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      have hms : ∀ i, MeasurableSet {u_i : Fin (k i) → ℝ | (u_i, b i) ∈ s i} := fun i ↦
        (hs i).preimage (measurable_id.prodMk measurable_const)
      rw [hset, lintegral_indicator_one (MeasurableSet.univ_pi hms), Measure.pi_pi]
    simp_rw [hslice]
    have hRHS_i : ∀ i : Fin n,
        ((volume : Measure (Fin (k i) → ℝ)).prod (Measure.count : Measure (Fin (k i) → α))) (s i) =
          ∑ b_i : Fin (k i) → α, volume {u_i : Fin (k i) → ℝ | (u_i, b_i) ∈ s i} := by
      intro i
      have hms_ind_i : Measurable ((s i).indicator
          (1 : ((Fin (k i) → ℝ) × (Fin (k i) → α)) → ℝ≥0∞)) :=
        measurable_const.indicator (hs i)
      rw [← lintegral_indicator_one (hs i),
        lintegral_prod_symm _ hms_ind_i.aemeasurable,
        lintegral_count, tsum_fintype]
      refine Finset.sum_congr rfl fun b_i _ ↦ ?_
      have hms : MeasurableSet {u_i : Fin (k i) → ℝ | (u_i, b_i) ∈ s i} :=
        (hs i).preimage (measurable_id.prodMk measurable_const)
      rw [← lintegral_indicator_one hms]
      refine lintegral_congr fun u_i ↦ ?_
      by_cases h : (u_i, b_i) ∈ s i
      · have h' : u_i ∈ {u_i : Fin (k i) → ℝ | (u_i, b_i) ∈ s i} := h
        rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
        rfl
      · have h' : u_i ∉ {u_i : Fin (k i) → ℝ | (u_i, b_i) ∈ s i} := h
        rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
    simp_rw [hRHS_i]
    exact (Fintype.prod_sum fun i b_i ↦ volume {u_i : Fin (k i) → ℝ | (u_i, b_i) ∈ s i}).symm
  have hgmk : Measurable fun a : ∀ i : Fin n, (Fin (k i) → ℝ) × (Fin (k i) → α) ↦
      g (fun i ↦ ⟨k i, a i⟩) := hg.comp hmk_meas
  rw [hpi_prod, lintegral_map hgmk eSplit.measurable]
  have hcomp_meas : Measurable fun p : (∀ i : Fin n, Fin (k i) → ℝ) ×
      (∀ i : Fin n, Fin (k i) → α) ↦ g (fun i ↦ ⟨k i, p.1 i, p.2 i⟩) :=
    hg.comp (Measurable.of_eval fun i ↦
      (measurable_sigmaMk_aux (k i)).comp
        (((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd)))
  change (∫⁻ p : (∀ i : Fin n, Fin (k i) → ℝ) × (∀ i : Fin n, Fin (k i) → α),
      g (fun i ↦ ⟨k i, p.1 i, p.2 i⟩)
      ∂((Measure.pi fun i : Fin n ↦ (volume : Measure (Fin (k i) → ℝ))).prod Measure.count)) = _
  rw [lintegral_prod_symm _ hcomp_meas.aemeasurable, lintegral_count, tsum_fintype]
  rfl

/-- Currying `(p : Σ i : Fin n, Fin (k i)) → ℝ` to `∀ i : Fin n, Fin (k i) → ℝ` preserves
Lebesgue measure. -/
private lemma volume_measurePreserving_piCurry (k : Fin n → ℕ) :
    MeasurePreserving (MeasurableEquiv.piCurry (fun (i : Fin n) (_ : Fin (k i)) ↦ ℝ))
      volume volume := by
  refine ⟨(MeasurableEquiv.piCurry _).measurable, ?_⟩
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hmap : Measure.map (MeasurableEquiv.piCurry (fun (i : Fin n) (_ : Fin (k i)) ↦ ℝ))
      (volume : Measure ((Σ i : Fin n, Fin (k i)) → ℝ)) (Set.univ.pi s) =
      (volume : Measure ((Σ i : Fin n, Fin (k i)) → ℝ))
        ((MeasurableEquiv.piCurry (fun (i : Fin n) (_ : Fin (k i)) ↦ ℝ)) ⁻¹' Set.univ.pi s) :=
    Measure.map_apply (MeasurableEquiv.piCurry _).measurable (MeasurableSet.univ_pi hs)
  rw [hmap]
  have hpi_symm : (volume : Measure ((Σ i : Fin n, Fin (k i)) → ℝ)) =
      (volume : Measure (∀ i : Fin n, Fin (k i) → ℝ)).map
        (MeasurableEquiv.piCurry (fun (i : Fin n) (_ : Fin (k i)) ↦ ℝ)).symm := by
    refine Measure.pi_eq fun t ht ↦ ?_
    rw [Measure.map_apply (MeasurableEquiv.piCurry _).symm.measurable (MeasurableSet.univ_pi ht)]
    have hpre_t : (MeasurableEquiv.piCurry (fun (i : Fin n) (_ : Fin (k i)) ↦ ℝ)).symm ⁻¹'
        Set.univ.pi t =
        Set.univ.pi fun i : Fin n ↦ Set.univ.pi fun r : Fin (k i) ↦ t ⟨i, r⟩ := by
      ext u
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const,
        MeasurableEquiv.piCurry_symm_apply, Sigma.uncurry, Sigma.forall]
    rw [hpre_t, volume_pi_pi]
    simp_rw [volume_pi_pi]
    exact (Fintype.prod_sigma (fun p : Σ i : Fin n, Fin (k i) ↦ volume (t p))).symm
  rw [hpi_symm, Measure.map_apply (MeasurableEquiv.piCurry _).symm.measurable
      ((MeasurableEquiv.piCurry _).measurable (MeasurableSet.univ_pi hs))]
  have hcomp : (MeasurableEquiv.piCurry (fun (i : Fin n) (_ : Fin (k i)) ↦ ℝ)).symm ⁻¹'
      ((MeasurableEquiv.piCurry (fun (i : Fin n) (_ : Fin (k i)) ↦ ℝ)) ⁻¹' Set.univ.pi s) =
      Set.univ.pi s := by
    ext u
    simp
  rw [hcomp, volume_pi_pi]

/-- For distinct coordinates `p ≠ q` in a finite product `ι → ℝ`, the hyperplane `{x | x p = x q}`
has Lebesgue measure zero. -/
private lemma volume_coord_eq_zero {ι : Type*} [Fintype ι] {p q : ι} (hpq : p ≠ q) :
    (volume : Measure (ι → ℝ)) {x : ι → ℝ | x p = x q} = 0 := by
  classical
  let S : Submodule ℝ (ι → ℝ) :=
    LinearMap.ker ((LinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) p) -
      (LinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) q))
  have hset : ({x : ι → ℝ | x p = x q} : Set (ι → ℝ)) = (S : Set (ι → ℝ)) := by
    ext x
    simp [S, LinearMap.mem_ker, sub_eq_zero]
  have hne : S ≠ ⊤ := by
    intro htop
    have hmem : Pi.single p (1 : ℝ) ∈ S := htop.symm ▸ Submodule.mem_top
    have heq : (Pi.single p (1 : ℝ) : ι → ℝ) p = (Pi.single p (1 : ℝ) : ι → ℝ) q := by
      simpa [S, LinearMap.mem_ker, sub_eq_zero] using hmem
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hpq.symm] at heq
    exact one_ne_zero heq
  rw [hset]
  exact Measure.addHaar_submodule volume S hne

/-- Auxiliary lemma: replacing `S.card` by an equal `r` in a `CTMCJumpPath` built via
`Finset.orderEmbOfFin` produces the exact same path. -/
private lemma ctmcJumpPath_orderEmbOfFin_eq {α : Type u} {m r : ℕ} {S : Finset (Fin m)}
    (h : S.card = r) (t : Fin m → ℝ) (b : Fin m → α) :
    (⟨S.card, fun k ↦ t (S.orderEmbOfFin rfl k), fun k ↦ b (S.orderEmbOfFin rfl k)⟩ :
        CTMCJumpPath α) =
      ⟨r, fun k ↦ t (S.orderEmbOfFin h k), fun k ↦ b (S.orderEmbOfFin h k)⟩ := by
  subst h
  rfl

/-- Given a site-assignment `s : Fin (∑ i, k i) → Fin n` whose fibers have cardinalities `k i`,
the map `⟨i, r⟩ ↦ (filter (s · = i)).orderEmbOfFin (hs i) r` is a bijection
`(Σ i : Fin n, Fin (k i)) ≃ Fin (∑ i, k i)`. -/
private noncomputable def siteAssignmentEquiv {k : Fin n → ℕ}
    {s : Fin (∑ i : Fin n, k i) → Fin n}
    (hs : ∀ i : Fin n, (Finset.univ.filter fun j : Fin (∑ i, k i) ↦ s j = i).card = k i) :
    (Σ i : Fin n, Fin (k i)) ≃ Fin (∑ i : Fin n, k i) :=
  Equiv.ofBijective
    (fun p ↦ (Finset.univ.filter fun j ↦ s j = p.1).orderEmbOfFin (hs p.1) p.2)
    (by
      have hinj : Function.Injective
          (fun p : Σ i : Fin n, Fin (k i) ↦
            (Finset.univ.filter fun j ↦ s j = p.1).orderEmbOfFin (hs p.1) p.2) := by
        rintro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ heq
        have hm₁ : s ((Finset.univ.filter fun j ↦ s j = i₁).orderEmbOfFin (hs i₁) r₁) = i₁ :=
          (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ (hs i₁) r₁)).2
        have hm₂ : s ((Finset.univ.filter fun j ↦ s j = i₂).orderEmbOfFin (hs i₂) r₂) = i₂ :=
          (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ (hs i₂) r₂)).2
        have hi : i₁ = i₂ := by
          rw [← hm₁, ← hm₂]
          exact congrArg s heq
        subst hi
        have hr : r₁ = r₂ := (Finset.orderEmbOfFin _ (hs i₁)).injective heq
        subst hr
        rfl
      exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩)

/-- Simplex-interleaving Lebesgue integral identity for fixed per-site jump counts `k : Fin n → ℕ`:
integrating over the product of per-site ordered simplices splits into the finite sum over all
site-assignments `s` with fiber counts `k` of the integral over the joint ordered simplex of
length `m = ∑ i, k i`. -/
private lemma lintegral_interleave_simplex (T : ℝ) (k : Fin n → ℕ)
    (F : (∀ i : Fin n, Fin (k i) → ℝ) → ℝ≥0∞) :
    let m : ℕ := ∑ i : Fin n, k i
    ∫⁻ u in {u : ∀ i : Fin n, Fin (k i) → ℝ | ∀ i, u i ∈ orderedTimeSimplex T (k i)}, F u =
      ∑ s : {s : Fin m → Fin n //
          ∀ i : Fin n, (Finset.univ.filter fun j ↦ s j = i).card = k i},
        ∫⁻ t in orderedTimeSimplex T m,
          F (fun i r ↦ t (siteAssignmentEquiv s.2 ⟨i, r⟩)) := by
  intro m
  let SType := {s : Fin m → Fin n //
    ∀ i : Fin n, (Finset.univ.filter fun j ↦ s j = i).card = k i}
  let B : Set (∀ i : Fin n, Fin (k i) → ℝ) := {u | ∀ i, u i ∈ orderedTimeSimplex T (k i)}
  let U : Set (∀ i : Fin n, Fin (k i) → ℝ) :=
    {u | (∀ i, u i ∈ orderedTimeSimplex T (k i)) ∧
      Function.Injective (fun p : Σ i : Fin n, Fin (k i) ↦ u p.1 p.2)}
  let eCurry : ((Σ i : Fin n, Fin (k i)) → ℝ) ≃ᵐ (∀ i : Fin n, Fin (k i) → ℝ) :=
    MeasurableEquiv.piCurry (fun (i : Fin n) (_ : Fin (k i)) ↦ ℝ)
  have hCurry_mp : MeasurePreserving eCurry volume volume := volume_measurePreserving_piCurry k
  let Φ : SType → (Fin m → ℝ) ≃ᵐ (∀ i : Fin n, Fin (k i) → ℝ) := fun s ↦
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (siteAssignmentEquiv s.2).symm).trans eCurry
  have hΦ_apply : ∀ (s : SType) (t : Fin m → ℝ) (i : Fin n) (r : Fin (k i)),
      Φ s t i r = t (siteAssignmentEquiv s.2 ⟨i, r⟩) := by
    intro s t i r
    change Equiv.piCongrLeft (fun _ ↦ ℝ) (siteAssignmentEquiv s.2).symm t ⟨i, r⟩ =
      t (siteAssignmentEquiv s.2 ⟨i, r⟩)
    rw [Equiv.piCongrLeft_apply_eq_cast]
    simp
  have hΦ_mp : ∀ s : SType, MeasurePreserving (Φ s) volume volume := fun s ↦
    hCurry_mp.comp (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (siteAssignmentEquiv s.2).symm)
  let V : SType → Set (∀ i : Fin n, Fin (k i) → ℝ) := fun s ↦ Φ s '' orderedTimeSimplex T m
  have hV_meas : ∀ s : SType, MeasurableSet (V s) := fun s ↦
    (Φ s).measurableEmbedding.measurableSet_image.mpr (measurableSet_orderedTimeSimplex T m)
  have hV_disj : Pairwise fun s₁ s₂ : SType ↦ Disjoint (V s₁) (V s₂) := by
    intro s₁ s₂ hne
    rw [Set.disjoint_left]
    rintro u ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
    have ht₁_sm : StrictMono t₁ := (mem_orderedTimeSimplex_iff.mp ht₁).2
    have ht₂_sm : StrictMono t₂ := (mem_orderedTimeSimplex_iff.mp ht₂).2
    have hrange : Set.range t₁ = Set.range t₂ := by
      ext y
      constructor
      · rintro ⟨j, rfl⟩
        let p := (siteAssignmentEquiv s₁.2).symm j
        refine ⟨siteAssignmentEquiv s₂.2 p, ?_⟩
        have hval := congrFun (congrFun heq p.1) p.2
        rw [hΦ_apply, hΦ_apply] at hval
        simpa [p] using hval
      · rintro ⟨j, rfl⟩
        let p := (siteAssignmentEquiv s₂.2).symm j
        refine ⟨siteAssignmentEquiv s₁.2 p, ?_⟩
        have hval := congrFun (congrFun heq p.1) p.2
        rw [hΦ_apply, hΦ_apply] at hval
        simpa [p] using hval.symm
    have ht_eq : t₁ = t₂ := by
      let S₁ : Finset ℝ := Finset.univ.image t₁
      have hS₁_eq : S₁ = Finset.univ.image t₂ := by
        ext y
        simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and]
        exact Set.ext_iff.mp hrange y
      have hcard₁ : S₁.card = m := by
        rw [Finset.card_image_of_injective _ ht₁_sm.injective, Finset.card_fin]
      have h1 : t₁ = S₁.orderEmbOfFin hcard₁ :=
        congrArg DFunLike.coe (Finset.orderEmbOfFin_unique' hcard₁
          (f := OrderEmbedding.ofStrictMono t₁ ht₁_sm)
          fun j ↦ Finset.mem_image_of_mem t₁ (Finset.mem_univ j))
      have h2 : t₂ = S₁.orderEmbOfFin hcard₁ :=
        congrArg DFunLike.coe (Finset.orderEmbOfFin_unique' hcard₁
          (f := OrderEmbedding.ofStrictMono t₂ ht₂_sm)
          fun j ↦ by rw [hS₁_eq]; exact Finset.mem_image_of_mem t₂ (Finset.mem_univ j))
      rw [h1, h2]
    subst ht_eq
    have hequiv_eq : ∀ p : Σ i : Fin n, Fin (k i),
        siteAssignmentEquiv s₁.2 p = siteAssignmentEquiv s₂.2 p := by
      intro p
      have hval := congrFun (congrFun heq p.1) p.2
      rw [hΦ_apply, hΦ_apply] at hval
      exact ht₁_sm.injective hval.symm
    apply hne
    apply Subtype.ext
    funext j
    let p := (siteAssignmentEquiv s₁.2).symm j
    have hj₁ : siteAssignmentEquiv s₁.2 p = j := (siteAssignmentEquiv s₁.2).apply_symm_apply j
    have hj₂ : siteAssignmentEquiv s₂.2 p = j := by rw [← hequiv_eq p, hj₁]
    have hm₁ : s₁.1 (siteAssignmentEquiv s₁.2 p) = p.1 :=
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ (s₁.2 p.1) p.2)).2
    have hm₂ : s₂.1 (siteAssignmentEquiv s₂.2 p) = p.1 :=
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ (s₂.2 p.1) p.2)).2
    rw [← hj₁, hm₁, ← hm₂, hj₂, hj₁]
  have hU_eq : U = ⋃ s : SType, V s := by
    ext u
    simp only [Set.mem_iUnion, V, Set.mem_image]
    constructor
    · rintro ⟨hu_simp, hu_inj⟩
      let vals : Finset ℝ := Finset.univ.image fun p : Σ i : Fin n, Fin (k i) ↦ u p.1 p.2
      have hcard : vals.card = m := by
        rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ]
        simp [m]
      let tEmb : Fin m ↪o ℝ := vals.orderEmbOfFin hcard
      have ht_mem : ∀ j : Fin m, ∃ p : Σ i : Fin n, Fin (k i), u p.1 p.2 = tEmb j := fun j ↦ by
        have hm : tEmb j ∈ vals := Finset.orderEmbOfFin_mem vals hcard j
        simpa [vals] using hm
      let pOf : Fin m → Σ i : Fin n, Fin (k i) := fun j ↦ (ht_mem j).choose
      have hpOf_eq : ∀ j : Fin m, u (pOf j).1 (pOf j).2 = tEmb j := fun j ↦ (ht_mem j).choose_spec
      have hpOf_bij : Function.Bijective pOf := by
        have hinj : Function.Injective pOf := by
          intro j₁ j₂ heq
          have hv : tEmb j₁ = tEmb j₂ := by rw [← hpOf_eq j₁, ← hpOf_eq j₂, heq]
          exact tEmb.injective hv
        exact (Fintype.bijective_iff_injective_and_card pOf).mpr ⟨hinj, by simp [m]⟩
      let sRaw : Fin m → Fin n := fun j ↦ (pOf j).1
      have hs_card : ∀ i : Fin n, (Finset.univ.filter fun j ↦ sRaw j = i).card = k i := by
        intro i
        rw [← Finset.card_fin (k i)]
        refine Finset.card_bij (fun j hj ↦ ?_) ?_ ?_ ?_
        · exact (Fin.cast (congrArg k (Finset.mem_filter.mp hj).2)) (pOf j).2
        · intro _ _
          exact Finset.mem_univ _
        · intro j₁ hj₁ j₂ hj₂ heq
          have h1 : (pOf j₁).1 = i := (Finset.mem_filter.mp hj₁).2
          have h2 : (pOf j₂).1 = i := (Finset.mem_filter.mp hj₂).2
          have hv : (pOf j₁).2.val = (pOf j₂).2.val := by
            have := congrArg Fin.val heq
            simpa using this
          have hp_eq : pOf j₁ = pOf j₂ := by
            generalize pOf j₁ = q₁ at h1 hv ⊢
            generalize pOf j₂ = q₂ at h2 hv ⊢
            rcases q₁ with ⟨a₁, b₁⟩
            rcases q₂ with ⟨a₂, b₂⟩
            dsimp only at h1 h2 hv
            subst h1
            subst h2
            exact Sigma.ext rfl (heq_of_eq (Fin.ext hv))
          exact hpOf_bij.1 hp_eq
        · intro r _
          rcases hpOf_bij.2 ⟨i, r⟩ with ⟨j, hj⟩
          refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simp [sRaw, hj]⟩, ?_⟩
          refine Fin.ext ?_
          simp only [Fin.val_cast]
          exact congrArg (fun p : Σ i' : Fin n, Fin (k i') ↦ p.2.val) hj
      let s : SType := ⟨sRaw, hs_card⟩
      refine ⟨s, tEmb, ?_, ?_⟩
      · rw [mem_orderedTimeSimplex_iff]
        refine ⟨fun j ↦ ?_, tEmb.strictMono⟩
        rw [← hpOf_eq j]
        exact (mem_orderedTimeSimplex_iff.mp (hu_simp (pOf j).1)).1 (pOf j).2
      · funext i r
        rw [hΦ_apply]
        have heq_emb : ∀ i' : Fin n,
            (Finset.univ.filter fun j ↦ sRaw j = i').orderEmbOfFin (hs_card i') =
              OrderEmbedding.ofStrictMono
                (fun r' : Fin (k i') ↦ (Equiv.ofBijective pOf hpOf_bij).symm ⟨i', r'⟩)
                (by
                  intro r₁ r₂ hlt
                  let j₁ := (Equiv.ofBijective pOf hpOf_bij).symm ⟨i', r₁⟩
                  let j₂ := (Equiv.ofBijective pOf hpOf_bij).symm ⟨i', r₂⟩
                  have hj₁ : pOf j₁ = ⟨i', r₁⟩ :=
                    (Equiv.ofBijective pOf hpOf_bij).apply_symm_apply _
                  have hj₂ : pOf j₂ = ⟨i', r₂⟩ :=
                    (Equiv.ofBijective pOf hpOf_bij).apply_symm_apply _
                  have ht_lt : tEmb j₁ < tEmb j₂ := by
                    rw [← hpOf_eq j₁, ← hpOf_eq j₂, hj₁, hj₂]
                    exact (mem_orderedTimeSimplex_iff.mp (hu_simp i')).2 hlt
                  exact tEmb.strictMono.lt_iff_lt.mp ht_lt) := by
          intro i'
          exact (Finset.orderEmbOfFin_unique' (hs_card i') fun r' ↦ by
            have hj : pOf ((Equiv.ofBijective pOf hpOf_bij).symm ⟨i', r'⟩) = ⟨i', r'⟩ :=
              (Equiv.ofBijective pOf hpOf_bij).apply_symm_apply ⟨i', r'⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              change (pOf ((Equiv.ofBijective pOf hpOf_bij).symm ⟨i', r'⟩)).1 = i'
              rw [hj]⟩).symm
        have hsite_eq : siteAssignmentEquiv s.2 ⟨i, r⟩ =
            (Equiv.ofBijective pOf hpOf_bij).symm ⟨i, r⟩ := by
          change (Finset.univ.filter fun j ↦ sRaw j = i).orderEmbOfFin (hs_card i) r = _
          rw [heq_emb i]
          rfl
        rw [hsite_eq, ← hpOf_eq]
        have hj : pOf ((Equiv.ofBijective pOf hpOf_bij).symm ⟨i, r⟩) = ⟨i, r⟩ :=
          (Equiv.ofBijective pOf hpOf_bij).apply_symm_apply ⟨i, r⟩
        rw [hj]
    · rintro ⟨s, t, ht, rfl⟩
      rw [mem_orderedTimeSimplex_iff] at ht
      refine ⟨fun i ↦ ?_, ?_⟩
      · rw [mem_orderedTimeSimplex_iff]
        refine ⟨fun r ↦ ?_, fun r₁ r₂ hlt ↦ ?_⟩
        · rw [hΦ_apply]
          exact ht.1 _
        · rw [hΦ_apply, hΦ_apply]
          exact ht.2 ((Finset.orderEmbOfFin _ (s.2 i)).strictMono hlt)
      · intro p₁ p₂ heq
        dsimp only at heq
        rw [hΦ_apply, hΦ_apply] at heq
        exact (siteAssignmentEquiv s.2).injective (ht.2.injective heq)
  have hB_diff_zero : (volume : Measure (∀ i : Fin n, Fin (k i) → ℝ)) (B \ U) = 0 := by
    have hsub : B \ U ⊆
        ⋃ (p : Σ i : Fin n, Fin (k i)) (q : Σ i : Fin n, Fin (k i)) (_ : p ≠ q),
          {u : ∀ i : Fin n, Fin (k i) → ℝ | u p.1 p.2 = u q.1 q.2} := by
      intro u hu
      have hnot_inj : ¬Function.Injective (fun p : Σ i : Fin n, Fin (k i) ↦ u p.1 p.2) :=
        fun hinj ↦ hu.2 ⟨hu.1, hinj⟩
      simp only [Function.Injective, not_forall] at hnot_inj
      rcases hnot_inj with ⟨p, q, heq, hpq⟩
      exact Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hpq, heq⟩⟩⟩
    refine measure_mono_null hsub ?_
    refine measure_iUnion_null fun p ↦ measure_iUnion_null fun q ↦ measure_iUnion_null fun hpq ↦ ?_
    have hpre : eCurry ⁻¹' {u : ∀ i : Fin n, Fin (k i) → ℝ | u p.1 p.2 = u q.1 q.2} =
        {x : (Σ i : Fin n, Fin (k i)) → ℝ | x p = x q} := by
      ext x
      rfl
    have hms : MeasurableSet {u : ∀ i : Fin n, Fin (k i) → ℝ | u p.1 p.2 = u q.1 q.2} :=
      measurableSet_eq_fun ((measurable_pi_apply p.2).comp (measurable_pi_apply p.1))
        ((measurable_pi_apply q.2).comp (measurable_pi_apply q.1))
    rw [← hCurry_mp.measure_preimage hms.nullMeasurableSet, hpre]
    exact volume_coord_eq_zero hpq
  have hU_sub_B : U ⊆ B := fun _ hu ↦ hu.1
  have hBU_ae : B =ᵐ[volume] U :=
    ae_eq_set.mpr ⟨hB_diff_zero, by rw [Set.sdiff_eq_empty.mpr hU_sub_B, measure_empty]⟩
  rw [setLIntegral_congr hBU_ae, hU_eq, lintegral_iUnion hV_meas hV_disj, tsum_fintype]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hmp_res := (hΦ_mp s).setLIntegral_comp_preimage_emb (Φ s).measurableEmbedding F (V s)
  have hpre_V : (Φ s) ⁻¹' V s = orderedTimeSimplex T m :=
    Set.preimage_image_eq _ (Φ s).injective
  rw [hpre_V] at hmp_res
  rw [← hmp_res]
  refine setLIntegral_congr_fun (measurableSet_orderedTimeSimplex T m) fun t _ ↦ ?_
  congr 1
  funext i r
  exact hΦ_apply s t i r

private lemma sigma_fin_eq {m₁ m₂ : ℕ} {f₁ : Fin m₁ → Fin n} {f₂ : Fin m₂ → Fin n}
    (hm : m₁ = m₂) (hf : ∀ j : Fin m₁, f₁ j = f₂ (j.cast hm)) :
    (⟨m₁, f₁⟩ : Σ m : ℕ, Fin m → Fin n) = ⟨m₂, f₂⟩ := by
  subst hm
  exact Sigma.ext rfl (heq_of_eq (funext hf))

private lemma sigma_sType_eq {k₁ k₂ : Fin n → ℕ}
    {s₁ : {s : Fin (∑ i : Fin n, k₁ i) → Fin n //
      ∀ i : Fin n, (Finset.univ.filter fun j ↦ s j = i).card = k₁ i}}
    {s₂ : {s : Fin (∑ i : Fin n, k₂ i) → Fin n //
      ∀ i : Fin n, (Finset.univ.filter fun j ↦ s j = i).card = k₂ i}}
    (hk : k₁ = k₂)
    (hs : ∀ j : Fin (∑ i : Fin n, k₁ i),
      s₁.1 j = s₂.1 (j.cast (congrArg (fun k : Fin n → ℕ ↦ ∑ i : Fin n, k i) hk))) :
    (⟨k₁, s₁⟩ : Σ k : Fin n → ℕ, {s : Fin (∑ i : Fin n, k i) → Fin n //
      ∀ i : Fin n, (Finset.univ.filter fun j ↦ s j = i).card = k i}) = ⟨k₂, s₂⟩ := by
  subst hk
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (funext hs)))

/-- **Simplex-interleaving pushforward theorem**: pushing forward `seqPathRefMeasure α n`
restricted to the ordered time simplex along `allSitesProjection` yields the product of
single-site reference measures `ctmcPathRefMeasure α` restricted to the product of single-site
ordered time simplices. -/
theorem map_allSitesProjection_seqPathRefMeasure_restrict {α : Type u} [Finite α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (T : ℝ) :
    ((seqPathRefMeasure α n).restrict {P : SeqJumpPath α n | P.2.1 ∈ orderedTimeSimplex T P.1}).map
        allSitesProjection =
      (Measure.pi fun _ : Fin n ↦ ctmcPathRefMeasure α).restrict
        {Q : Fin n → CTMCJumpPath α | ∀ i : Fin n, (Q i).2.1 ∈ orderedTimeSimplex T (Q i).1} := by
  have _ : Fintype α := Fintype.ofFinite α
  classical
  let D : Set (SeqJumpPath α n) := {P | P.2.1 ∈ orderedTimeSimplex T P.1}
  let E : Set (Fin n → CTMCJumpPath α) := {Q | ∀ i, (Q i).2.1 ∈ orderedTimeSimplex T (Q i).1}
  have hD_meas : MeasurableSet D :=
    MeasurableSpace.measurableSet_iInf.mpr fun m ↦
      (measurableSet_orderedTimeSimplex T m).preimage measurable_fst
  have hE_meas : MeasurableSet E := by
    have hEi : ∀ i : Fin n, MeasurableSet {Q : Fin n → CTMCJumpPath α |
        (Q i).2.1 ∈ orderedTimeSimplex T (Q i).1} := fun i ↦ by
      have hsingle : MeasurableSet {q : CTMCJumpPath α | q.2.1 ∈ orderedTimeSimplex T q.1} :=
        MeasurableSpace.measurableSet_iInf.mpr fun m ↦
          (measurableSet_orderedTimeSimplex T m).preimage measurable_fst
      exact hsingle.preimage (measurable_pi_apply i)
    have hE_eq : E = ⋂ i : Fin n, {Q : Fin n → CTMCJumpPath α |
        (Q i).2.1 ∈ orderedTimeSimplex T (Q i).1} := by
      ext Q; simp [E]
    rw [hE_eq]
    exact MeasurableSet.iInter hEi
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply measurable_allSitesProjection hA,
    Measure.restrict_apply (measurable_allSitesProjection hA),
    Measure.restrict_apply hA,
    ← lintegral_indicator_one ((measurable_allSitesProjection hA).inter hD_meas),
    ← lintegral_indicator_one (hA.inter hE_meas)]
  let g : (Fin n → CTMCJumpPath α) → ℝ≥0∞ := A.indicator 1
  have hg : Measurable g := measurable_const.indicator hA
  have hLHS_ind : ((allSitesProjection ⁻¹' A) ∩ D).indicator (1 : SeqJumpPath α n → ℝ≥0∞) =
      fun P ↦ D.indicator (fun P ↦ g (allSitesProjection P)) P := by
    funext P
    by_cases hP : P ∈ D <;> by_cases hA' : allSitesProjection P ∈ A <;>
      simp [g, Set.indicator, hP, hA']
  have hRHS_ind : (A ∩ E).indicator (1 : (Fin n → CTMCJumpPath α) → ℝ≥0∞) = E.indicator g := by
    funext Q
    by_cases hQ : Q ∈ E <;> by_cases hAQ : Q ∈ A <;> simp [g, Set.indicator, hQ, hAQ]
  rw [hLHS_ind, hRHS_ind]
  have hmeas_L : Measurable fun P : SeqJumpPath α n ↦
      D.indicator (fun P ↦ g (allSitesProjection P)) P :=
    (hg.comp measurable_allSitesProjection).indicator hD_meas
  have hmeas_R : Measurable (E.indicator g) := hg.indicator hE_meas
  rw [lintegral_seqPathRefMeasure hmeas_L, lintegral_pi_ctmcPathRefMeasure hmeas_R]
  have hL_simpl : ∀ m s b,
      (∫⁻ t : Fin m → ℝ, D.indicator (fun P ↦ g (allSitesProjection P)) ⟨m, t, s, b⟩) =
        ∫⁻ t in orderedTimeSimplex T m, g (allSitesProjection ⟨m, t, s, b⟩) := by
    intro m s b
    rw [← lintegral_indicator (measurableSet_orderedTimeSimplex T m)]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ orderedTimeSimplex T m
    · have hm : (⟨m, t, s, b⟩ : SeqJumpPath α n) ∈ D := ht
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem ht]
    · have hm : (⟨m, t, s, b⟩ : SeqJumpPath α n) ∉ D := ht
      rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem ht]
  simp_rw [hL_simpl]
  have hR_simpl : ∀ (k : Fin n → ℕ) (b : ∀ i : Fin n, Fin (k i) → α),
      (∫⁻ u : ∀ i : Fin n, Fin (k i) → ℝ, E.indicator g (fun i ↦ ⟨k i, u i, b i⟩)) =
        ∫⁻ u in {u : ∀ i : Fin n, Fin (k i) → ℝ | ∀ i, u i ∈ orderedTimeSimplex T (k i)},
          g (fun i ↦ ⟨k i, u i, b i⟩) := by
    intro k b
    have hms : MeasurableSet
        {u : ∀ i : Fin n, Fin (k i) → ℝ | ∀ i, u i ∈ orderedTimeSimplex T (k i)} := by
      have heq : {u : ∀ i : Fin n, Fin (k i) → ℝ | ∀ i, u i ∈ orderedTimeSimplex T (k i)} =
          Set.univ.pi fun i : Fin n ↦ orderedTimeSimplex T (k i) := by
        ext u; simp
      rw [heq]
      exact MeasurableSet.univ_pi fun i ↦ measurableSet_orderedTimeSimplex T (k i)
    rw [← lintegral_indicator hms]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : ∀ i, u i ∈ orderedTimeSimplex T (k i)
    · have hm : (fun i : Fin n ↦ (⟨k i, u i, b i⟩ : CTMCJumpPath α)) ∈ E := hu
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hu]
    · have hm : (fun i : Fin n ↦ (⟨k i, u i, b i⟩ : CTMCJumpPath α)) ∉ E := hu
      rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hu]
  simp_rw [hR_simpl]
  let SType : (Fin n → ℕ) → Type := fun k ↦
    {s : Fin (∑ i : Fin n, k i) → Fin n //
      ∀ i : Fin n, (Finset.univ.filter fun j ↦ s j = i).card = k i}
  let eIdx : (Σ m : ℕ, Fin m → Fin n) ≃ (Σ k : Fin n → ℕ, SType k) :=
    { toFun := fun ⟨m, s⟩ ↦
        let k : Fin n → ℕ := fun i ↦ (Finset.univ.filter fun j : Fin m ↦ s j = i).card
        have hm : ∑ i : Fin n, k i = m := by
          have hc := Finset.card_eq_sum_card_fiberwise (f := s) (s := Finset.univ)
            (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
          simpa [k] using hc.symm
        ⟨k, ⟨fun j ↦ s (j.cast hm), fun i ↦ by
          refine Finset.card_bij (fun j _ ↦ j.cast hm) ?_ ?_ ?_
          · intro j hj
            rw [Finset.mem_filter] at hj ⊢
            exact ⟨Finset.mem_univ _, hj.2⟩
          · intro j₁ _ j₂ _ heq
            exact Fin.ext (by simpa using congrArg Fin.val heq)
          · intro j hj
            rw [Finset.mem_filter] at hj
            refine ⟨j.cast hm.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hj.2⟩,
              by simp⟩⟩⟩
      invFun := fun ⟨k, s⟩ ↦ ⟨∑ i : Fin n, k i, s.1⟩
      left_inv := fun ⟨m, s⟩ ↦
        sigma_fin_eq
          (by
            have hc := Finset.card_eq_sum_card_fiberwise (f := s) (s := Finset.univ)
              (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
            simpa using hc.symm)
          (fun _ ↦ rfl)
      right_inv := fun ⟨k, ⟨s, hs⟩⟩ ↦
        sigma_sType_eq (funext hs) (fun _ ↦ rfl) }
  have hL_sigma :
      (∑' m : ℕ, ∑ s : Fin m → Fin n, ∑ b : Fin m → α,
        ∫⁻ t in orderedTimeSimplex T m, g (allSitesProjection ⟨m, t, s, b⟩)) =
      ∑' p : Σ m : ℕ, Fin m → Fin n, ∑ b : Fin p.1 → α,
        ∫⁻ t in orderedTimeSimplex T p.1, g (allSitesProjection ⟨p.1, t, p.2, b⟩) := by
    rw [tsum_sigma']
    congr 1
    ext m
    exact (tsum_fintype _).symm
  rw [hL_sigma, ← eIdx.symm.tsum_eq, tsum_sigma']
  congr 1
  ext k
  rw [tsum_fintype]
  have hRHS_k :
      (∑ b : ∀ i : Fin n, Fin (k i) → α,
        ∫⁻ u in {u : ∀ i : Fin n, Fin (k i) → ℝ | ∀ i, u i ∈ orderedTimeSimplex T (k i)},
          g (fun i ↦ ⟨k i, u i, b i⟩)) =
      ∑ b : ∀ i : Fin n, Fin (k i) → α, ∑ s : SType k,
        ∫⁻ t in orderedTimeSimplex T (∑ i : Fin n, k i),
          g (fun i ↦ ⟨k i, fun r ↦ t (siteAssignmentEquiv s.2 ⟨i, r⟩), b i⟩) := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    exact lintegral_interleave_simplex T k fun u ↦ g (fun i ↦ ⟨k i, u i, b i⟩)
  rw [hRHS_k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  let eB : (Fin (∑ i : Fin n, k i) → α) ≃ (∀ i : Fin n, Fin (k i) → α) :=
    (Equiv.arrowCongr (siteAssignmentEquiv s.2).symm (Equiv.refl α)).trans
      (Equiv.piCurry fun (i : Fin n) (_ : Fin (k i)) ↦ α)
  refine Fintype.sum_equiv eB _ _ fun b ↦ ?_
  refine setLIntegral_congr_fun (measurableSet_orderedTimeSimplex T _) fun t _ ↦ ?_
  congr 1
  funext i
  rw [allSitesProjection_apply, siteProjection_def]
  have heB_fun : eB b i = fun r : Fin (k i) ↦ b (siteAssignmentEquiv s.2 ⟨i, r⟩) := by
    funext r
    change b ((siteAssignmentEquiv s.2).symm.symm ⟨i, r⟩) = _
    rw [Equiv.symm_symm]
  rw [heB_fun]
  exact ctmcJumpPath_orderEmbOfFin_eq (s.2 i) t b

end MeasureFactorizationAux

section MeasureFactorization

variable {α : Type u} [Fintype α] [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
variable {n : ℕ}

/-- **Measure-theoretic ISM site-independence theorem**: under the independent-site
endpoint-conditioned path measure `ismSeqPathMeasure M T x y`, the joint law of the per-site jump
paths `allSitesProjection` equals the product of the single-site endpoint-conditioned Markov
bridge laws `endpointCondPathMeasure (ismSiteRateMatrix M i) T (x i) (y i)`. -/
theorem map_allSitesProjection_ismSeqPathMeasure (M : ContextDependentRates α n)
    {T : ℝ} (hT : 0 ≤ T) {x y : Fin n → α} (hxy : 0 < T ∨ x = y) :
    (ismSeqPathMeasure M T x y).map allSitesProjection =
      Measure.pi fun i : Fin n ↦ endpointCondPathMeasure (ismSiteRateMatrix M i) T (x i) (y i) := by
  let Z : ℝ := NormedSpace.exp (T • ismRateMatrix M) x y
  let Zi : Fin n → ℝ := fun i ↦ NormedSpace.exp (T • ismSiteRateMatrix M i) (x i) (y i)
  have hZ_eq : Z = ∏ i : Fin n, Zi i := exp_smul_ismRateMatrix_eq_prod M T x y
  have hZi_pos : ∀ i : Fin n, 0 < Zi i := by
    intro i
    rcases hxy with hTpos | rfl
    · exact exp_smul_pos_of_pos_offDiag (isMarkovGenerator_ismSiteRateMatrix M i) hTpos
        (fun a b hab ↦ by
          rw [ismSiteRateMatrix_apply]
          rw [ite_eq_right_iff.mpr fun h ↦ (hab h).elim]
          exact M.gamma_pos i a b hab) (x i) (y i)
    · exact exp_smul_diag_pos (isMarkovGenerator_ismSiteRateMatrix M i) hT (x i)
  have hZ_pos : 0 < Z := hZ_eq ▸ Finset.prod_pos fun i _ ↦ hZi_pos i
  have hprob_i : ∀ i : Fin n,
      IsProbabilityMeasure (endpointCondPathMeasure (ismSiteRateMatrix M i) T (x i) (y i)) :=
    fun i ↦ isProbabilityMeasure_endpointCondPathMeasure
      (isMarkovGenerator_ismSiteRateMatrix M i) hT (hZi_pos i)
  let w : (i : Fin n) → CTMCJumpPath α → ℝ≥0∞ := fun i Q_i ↦
    ENNReal.ofReal (ctmcPathDensity (ismSiteRateMatrix M i) T (x i) (y i) Q_i / Zi i)
  have hw_meas : ∀ i : Fin n, Measurable (w i) := fun i ↦
    ENNReal.measurable_ofReal.comp ((measurable_ctmcPathDensity _ _ _ _).div_const _)
  have hRHS_pi : (Measure.pi fun i : Fin n ↦
        endpointCondPathMeasure (ismSiteRateMatrix M i) T (x i) (y i)) =
      (Measure.pi fun _ : Fin n ↦ ctmcPathRefMeasure α).withDensity
        (fun Q ↦ ∏ i : Fin n, w i (Q i)) := by
    have h_eq_wd : (fun i : Fin n ↦
        endpointCondPathMeasure (ismSiteRateMatrix M i) T (x i) (y i)) =
        fun i ↦ (ctmcPathRefMeasure α).withDensity (w i) := by
      funext i
      exact endpointCondPathMeasure_def (ismSiteRateMatrix M i) T (x i) (y i)
    rw [h_eq_wd]
    have _ : ∀ i : Fin n, SigmaFinite ((ctmcPathRefMeasure α).withDensity (w i)) := fun i ↦ by
      rw [← endpointCondPathMeasure_def]
      exact inferInstance
    exact TauCeti.pi_withDensity (fun _ : Fin n ↦ ctmcPathRefMeasure α) hw_meas
  rw [hRHS_pi]
  let D : Set (SeqJumpPath α n) := {P | P.2.1 ∈ orderedTimeSimplex T P.1}
  let E : Set (Fin n → CTMCJumpPath α) := {Q | ∀ i, (Q i).2.1 ∈ orderedTimeSimplex T (Q i).1}
  have hD_meas : MeasurableSet D :=
    MeasurableSpace.measurableSet_iInf.mpr fun m ↦
      (measurableSet_orderedTimeSimplex T m).preimage measurable_fst
  have hE_meas : MeasurableSet E := by
    have hE_eq : E = ⋂ i : Fin n, {Q : Fin n → CTMCJumpPath α |
        (Q i).2.1 ∈ orderedTimeSimplex T (Q i).1} := by
      ext Q; simp [E]
    rw [hE_eq]
    refine MeasurableSet.iInter fun i ↦ ?_
    have hsingle : MeasurableSet {q : CTMCJumpPath α | q.2.1 ∈ orderedTimeSimplex T q.1} :=
      MeasurableSpace.measurableSet_iInf.mpr fun m ↦
        (measurableSet_orderedTimeSimplex T m).preimage measurable_fst
    exact hsingle.preimage (measurable_pi_apply i)
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply measurable_allSitesProjection hA,
    ismSeqPathMeasure_def, dsmSeqPathMeasure_def, normalizedMeasure_def,
    integral_dsmSeqPathDensity_eq_exp_smul (ismModel M) hT x y,
    withDensity_apply _ (measurable_allSitesProjection hA),
    withDensity_apply _ hA]
  have hZ_ism : NormedSpace.exp (T • dsmRateMatrix (ismModel M)) x y = Z := by
    rw [← ismRateMatrix_def]
  rw [hZ_ism]
  have hLHS_D : (∫⁻ P in allSitesProjection ⁻¹' A,
      ENNReal.ofReal (dsmSeqPathDensity (ismModel M) T x y P / Z) ∂(seqPathRefMeasure α n)) =
      ∫⁻ P in D, A.indicator (fun Q ↦ ∏ i : Fin n, w i (Q i)) (allSitesProjection P)
        ∂(seqPathRefMeasure α n) := by
    rw [← lintegral_indicator (measurable_allSitesProjection hA), ← lintegral_indicator hD_meas]
    refine lintegral_congr fun P ↦ ?_
    by_cases hP : P ∈ D
    · rw [Set.indicator_of_mem hP]
      by_cases hPA : allSitesProjection P ∈ A
      · have hpre : P ∈ allSitesProjection ⁻¹' A := hPA
        rw [Set.indicator_of_mem hpre, Set.indicator_of_mem hPA]
        rw [← ismSeqPathDensity_def, ismSeqPathDensity_eq_prod M T x y P hP, hZ_eq,
          ← Finset.prod_div_distrib, ENNReal.ofReal_prod_of_nonneg fun i _ ↦
            div_nonneg (ctmcPathDensity_nonneg (isMarkovGenerator_ismSiteRateMatrix M i) T _ _ _)
              (hZi_pos i).le]
        rfl
      · have hpre : P ∉ allSitesProjection ⁻¹' A := hPA
        rw [Set.indicator_of_notMem hpre, Set.indicator_of_notMem hPA]
    · rw [Set.indicator_of_notMem hP]
      by_cases hPA : P ∈ allSitesProjection ⁻¹' A
      · rw [Set.indicator_of_mem hPA]
        have h0 : dsmSeqPathDensity (ismModel M) T x y P = 0 :=
          (dsmSeqPathDensity_eq_zero_iff (ismModel M) T x y P).mpr fun hm ↦ hP hm.1
        rw [h0, zero_div, ENNReal.ofReal_zero]
      · rw [Set.indicator_of_notMem hPA]
  rw [hLHS_D]
  have hind_meas : Measurable
      (A.indicator fun Q : Fin n → CTMCJumpPath α ↦ ∏ i : Fin n, w i (Q i)) :=
    (Finset.measurable_prod _ fun i _ ↦ (hw_meas i).comp (measurable_pi_apply i)).indicator hA
  have hpush := lintegral_map hind_meas measurable_allSitesProjection
    (μ := (seqPathRefMeasure α n).restrict D)
  rw [← hpush, map_allSitesProjection_seqPathRefMeasure_restrict T,
    ← lintegral_indicator hE_meas, ← lintegral_indicator hA]
  refine lintegral_congr fun Q ↦ ?_
  by_cases hQ : Q ∈ E
  · rw [Set.indicator_of_mem hQ]
  · rw [Set.indicator_of_notMem hQ]
    by_cases hQA : Q ∈ A
    · rw [Set.indicator_of_mem hQA]
      have hex : ∃ i : Fin n, (Q i).2.1 ∉ orderedTimeSimplex T (Q i).1 := by
        by_contra hall
        push Not at hall
        exact hQ hall
      rcases hex with ⟨i, hi⟩
      have hwi0 : w i (Q i) = 0 := by
        simp only [w]
        rcases hQi : Q i with ⟨m_i, t_i, z_i⟩
        rw [hQi] at hi
        rw [ctmcPathDensity_eq_zero_of_notMem_orderedTimeSimplex _ _ _ _ hi, zero_div,
          ENNReal.ofReal_zero]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) hwi0).symm
    · rw [Set.indicator_of_notMem hQA]

/-- **Product expectation factorization under `ismSeqPathMeasure`**: for site functions
`f : Fin n → CTMCJumpPath α → ℝ` that are a.e. strongly measurable under the respective
single-site endpoint-conditioned bridge laws, the expectation of the product
`∏ i, f i (siteProjection i P)` under `ismSeqPathMeasure M T x y` equals the product of the
single-site expectations. -/
theorem integral_prod_siteProjection_ismSeqPathMeasure (M : ContextDependentRates α n)
    {T : ℝ} (hT : 0 ≤ T) {x y : Fin n → α} (hxy : 0 < T ∨ x = y)
    (f : Fin n → CTMCJumpPath α → ℝ)
    (hf : ∀ i : Fin n, AEStronglyMeasurable (f i)
      (endpointCondPathMeasure (ismSiteRateMatrix M i) T (x i) (y i))) :
    ∫ P, (∏ i : Fin n, f i (siteProjection i P)) ∂(ismSeqPathMeasure M T x y) =
      ∏ i : Fin n, ∫ Q, f i Q ∂(endpointCondPathMeasure (ismSiteRateMatrix M i) T (x i) (y i)) := by
  let μi : Fin n → Measure (CTMCJumpPath α) := fun i ↦
    endpointCondPathMeasure (ismSiteRateMatrix M i) T (x i) (y i)
  have hZi_pos : ∀ i : Fin n, 0 < NormedSpace.exp (T • ismSiteRateMatrix M i) (x i) (y i) := by
    intro i
    rcases hxy with hTpos | rfl
    · exact exp_smul_pos_of_pos_offDiag (isMarkovGenerator_ismSiteRateMatrix M i) hTpos
        (fun a b hab ↦ by
          rw [ismSiteRateMatrix_apply]
          rw [ite_eq_right_iff.mpr fun h ↦ (hab h).elim]
          exact M.gamma_pos i a b hab) (x i) (y i)
    · exact exp_smul_diag_pos (isMarkovGenerator_ismSiteRateMatrix M i) hT (x i)
  have _ : ∀ i : Fin n, IsProbabilityMeasure (μi i) := fun i ↦
    isProbabilityMeasure_endpointCondPathMeasure (isMarkovGenerator_ismSiteRateMatrix M i) hT
      (hZi_pos i)
  have hmap := map_allSitesProjection_ismSeqPathMeasure M hT hxy
  have hprod_meas : AEStronglyMeasurable (fun Q : Fin n → CTMCJumpPath α ↦ ∏ i : Fin n, f i (Q i))
      ((ismSeqPathMeasure M T x y).map allSitesProjection) := by
    rw [hmap]
    refine Finset.aestronglyMeasurable_fun_prod Finset.univ fun i _ ↦ ?_
    exact (hf i).comp_measurePreserving (measurePreserving_eval μi i)
  have hchange := integral_map measurable_allSitesProjection.aemeasurable hprod_meas
  rw [hmap] at hchange
  simp_rw [← allSitesProjection_apply]
  rw [← hchange]
  exact integral_fintype_prod_eq_prod f

end MeasureFactorization

/-! ### 4. Concrete Two-Site Binary Witness -/

section Witness

/-- For the two-site binary context-dependent model `twoSiteBoolModel` at horizon `T = 1`, the
pushforward of `ismSeqPathMeasure` along `allSitesProjection` factorizes as the product of the
two single-site endpoint-conditioned Markov bridge laws. -/
theorem map_allSitesProjection_ismSeqPathMeasure_twoSiteBoolModel (x y : Fin 2 → Bool) :
    (ismSeqPathMeasure twoSiteBoolModel 1 x y).map allSitesProjection =
      Measure.pi fun i : Fin 2 ↦
        endpointCondPathMeasure (ismSiteRateMatrix twoSiteBoolModel i) 1 (x i) (y i) :=
  map_allSitesProjection_ismSeqPathMeasure twoSiteBoolModel zero_le_one (Or.inl zero_lt_one)

end Witness

end ProbabilityTheory
