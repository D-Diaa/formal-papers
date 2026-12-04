module

public import PaperLib.Order.Partition.Mobius
public import PaperLib.Probability.Moments.Cumulant
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic

import PaperLib.Combinatorics.Enumerative.Twelvefold
import PaperLib.Order.MobiusInversion.Inversion
import PaperLib.Probability.Moments.CumulantSeries
import TauCeti.Probability.Moments.Determinacy

/-!
# Partition Moment–Cumulant Formulae, Cumulant Uniqueness, and Compound Poisson Cumulants

This module develops Rota's classical partition moment–cumulant formulae on finite set-partition
lattices `Finpartition s`, proves fourth-order bidirectional moment–cumulant polynomial identities
and MGF-neighborhood cumulant uniqueness for Borel probability measures on `ℝ`, and establishes the
compound Poisson cumulant identity `cumulant id n (compoundPoissonMeasure r μ) = r * moment id n μ`
together with its Touchard partition-sum specialization to the real Poisson law.

## Main declarations

- `ProbabilityTheory.partitionMoment`, `ProbabilityTheory.partitionMoment_def`,
  `ProbabilityTheory.partitionMoment_empty`, `ProbabilityTheory.partitionMoment_top`,
  `ProbabilityTheory.partitionMoment_bot`, `ProbabilityTheory.partitionMoment_orderIsoOfSetEquiv`,
  `ProbabilityTheory.partitionMoment_disjUnionCompl`: multiplicative extension of raw moments
  across blocks of a finite partition `P : Finpartition s`.
- `ProbabilityTheory.partitionCumulant`, `ProbabilityTheory.partitionCumulant_def`,
  `ProbabilityTheory.partitionCumulant_empty`, `ProbabilityTheory.partitionCumulant_top`,
  `ProbabilityTheory.partitionCumulant_bot`,
  `ProbabilityTheory.partitionCumulant_orderIsoOfSetEquiv`,
  `ProbabilityTheory.partitionCumulant_disjUnionCompl`: multiplicative extension of classical
  cumulants across blocks of `P : Finpartition s`.
- `ProbabilityTheory.moment_eq_sum_partitionCumulant`,
  `ProbabilityTheory.moment_eq_sum_fin_partitionCumulant`,
  `ProbabilityTheory.partitionMoment_eq_sum_Iic_partitionCumulant`,
  `ProbabilityTheory.partitionCumulant_eq_sum_Iic_mu_mul_partitionMoment`,
  `ProbabilityTheory.cumulant_eq_sum_mu_mul_partitionMoment`,
  `ProbabilityTheory.cumulant_eq_sum_fin_mu_mul_partitionMoment`: Rota's moment–cumulant and
  Möbius-inversion formulae over `Finpartition s`.
- `ProbabilityTheory.cumulant_four_eq_moment`, `ProbabilityTheory.moment_one_eq_cumulant`,
  `ProbabilityTheory.moment_two_eq_cumulant`, `ProbabilityTheory.moment_three_eq_cumulant`,
  `ProbabilityTheory.moment_four_eq_cumulant`,
  `ProbabilityTheory.eq_of_forall_cumulant_id_eq`: explicit bidirectional polynomial relations up
  to order `4` and uniqueness of probability laws from their cumulant sequence under exponential
  integrability around `0`.
- `ProbabilityTheory.integrableExpSet_subset_compoundPoissonMeasure`,
  `ProbabilityTheory.zero_mem_interior_integrableExpSet_compoundPoissonMeasure`,
  `ProbabilityTheory.mgf_id_compoundPoissonMeasure`,
  `ProbabilityTheory.cgf_id_compoundPoissonMeasure`,
  `ProbabilityTheory.cumulant_id_compoundPoissonMeasure`,
  `ProbabilityTheory.cumulant_id_map_cast_poissonMeasure`,
  `ProbabilityTheory.moment_id_map_cast_poissonMeasure_eq_sum_finpartition`: compound Poisson MGF,
  CGF, cumulant identity `κₙ(p_{r, μ}) = r mₙ(μ)` (`n ≥ 1`), and Touchard partition-moment formula
  for real-cast Poisson laws.
-/

public section

open Finset MeasureTheory Real TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Block-multiplicative partition moments and cumulants -/

section PartitionDefs

variable {Ω α β : Type*} {mΩ : MeasurableSpace Ω} [DecidableEq α] [DecidableEq β]

/-- Partition-multiplicative raw moment `M_P(X; μ) = ∏_{B ∈ P.parts} moment X #B μ` associated to a
finite set partition `P : Finpartition s`. -/
noncomputable def partitionMoment (X : Ω → ℝ) (μ : Measure Ω) {s : Finset α}
    (P : Finpartition s) : ℝ :=
  ∏ B ∈ P.parts, moment X #B μ

/-- Definitional unfolding of `ProbabilityTheory.partitionMoment`. -/
theorem partitionMoment_def (X : Ω → ℝ) (μ : Measure Ω) {s : Finset α} (P : Finpartition s) :
    partitionMoment X μ P = ∏ B ∈ P.parts, moment X #B μ := by
  rfl

/-- Partition-multiplicative classical cumulant `κ_P(X; μ) = ∏_{B ∈ P.parts} cumulant X #B μ`
associated to a finite set partition `P : Finpartition s`. -/
noncomputable def partitionCumulant (X : Ω → ℝ) (μ : Measure Ω) {s : Finset α}
    (P : Finpartition s) : ℝ :=
  ∏ B ∈ P.parts, cumulant X #B μ

/-- Definitional unfolding of `ProbabilityTheory.partitionCumulant`. -/
theorem partitionCumulant_def (X : Ω → ℝ) (μ : Measure Ω) {s : Finset α} (P : Finpartition s) :
    partitionCumulant X μ P = ∏ B ∈ P.parts, cumulant X #B μ := by
  rfl

@[simp, grind =]
theorem partitionMoment_empty (X : Ω → ℝ) (μ : Measure Ω)
    (P : Finpartition (∅ : Finset α)) :
    partitionMoment X μ P = 1 := by
  have hempty : P.parts = ∅ := Finpartition.parts_eq_empty_iff.mpr rfl
  simp [partitionMoment_def, hempty]

@[simp, grind =]
theorem partitionCumulant_empty (X : Ω → ℝ) (μ : Measure Ω)
    (P : Finpartition (∅ : Finset α)) :
    partitionCumulant X μ P = 1 := by
  have hempty : P.parts = ∅ := Finpartition.parts_eq_empty_iff.mpr rfl
  simp [partitionCumulant_def, hempty]

@[simp]
theorem partitionMoment_top (X : Ω → ℝ) (μ : Measure Ω) {s : Finset α} (hs : s.Nonempty) :
    partitionMoment X μ (⊤ : Finpartition s) = moment X #s μ := by
  rw [partitionMoment_def, Finpartition.parts_top hs.ne_empty, prod_singleton]

@[simp]
theorem partitionCumulant_top (X : Ω → ℝ) (μ : Measure Ω) {s : Finset α} (hs : s.Nonempty) :
    partitionCumulant X μ (⊤ : Finpartition s) = cumulant X #s μ := by
  rw [partitionCumulant_def, Finpartition.parts_top hs.ne_empty, prod_singleton]

@[simp]
theorem partitionMoment_bot (X : Ω → ℝ) (μ : Measure Ω) (s : Finset α) :
    partitionMoment X μ (⊥ : Finpartition s) = moment X 1 μ ^ #s := by
  simp [partitionMoment_def, Finpartition.parts_bot]

@[simp]
theorem partitionCumulant_bot (X : Ω → ℝ) (μ : Measure Ω) (s : Finset α) :
    partitionCumulant X μ (⊥ : Finpartition s) = cumulant X 1 μ ^ #s := by
  simp [partitionCumulant_def, Finpartition.parts_bot]

private lemma card_mapBlock_eq {s : Finset α} {t : Finset β} (e : s ≃ t) {B : Finset α}
    (hBs : B ⊆ s) :
    #(Finpartition.mapBlock e B) = #B := by
  refine Finset.card_bij (fun y hy ↦ (e.symm ⟨y, ((Finpartition.mem_mapBlock e).mp hy).1⟩).1)
    (fun y hy ↦ ((Finpartition.mem_mapBlock e).mp hy).2)
    (fun y₁ hy₁ y₂ hy₂ hEq ↦ congrArg Subtype.val (e.symm.injective (Subtype.ext hEq)))
    fun x hxB ↦ ?_
  have hxs : x ∈ s := hBs hxB
  refine ⟨(e ⟨x, hxs⟩).1, (Finpartition.mem_mapBlock e).mpr ⟨(e ⟨x, hxs⟩).2, ?_⟩, by simp⟩
  simpa using hxB

/-- Bijections between ground sets preserve `partitionMoment`. -/
theorem partitionMoment_orderIsoOfSetEquiv (X : Ω → ℝ) (μ : Measure Ω) {s : Finset α}
    {t : Finset β} (e : s ≃ t) (P : Finpartition s) :
    partitionMoment X μ (Finpartition.orderIsoOfSetEquiv e P) = partitionMoment X μ P := by
  rw [partitionMoment_def, partitionMoment_def, Finpartition.orderIsoOfSetEquiv_apply,
    Finpartition.mapSetEquiv_def]
  symm
  refine Finset.prod_bij (fun B _ ↦ Finpartition.mapBlock e B)
    (fun B hB ↦ mem_image_of_mem _ hB) ?_ ?_ ?_
  · intro B₁ hB₁ B₂ hB₂ hEq
    have h₁ := Finpartition.mapBlock_symm_self e (P.le hB₁)
    have h₂ := Finpartition.mapBlock_symm_self e (P.le hB₂)
    rw [← h₁, ← h₂, hEq]
  · intro C hC
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hC
    exact ⟨B, hB, rfl⟩
  · intro B hB
    rw [card_mapBlock_eq e (P.le hB)]

/-- Bijections between ground sets preserve `partitionCumulant`. -/
theorem partitionCumulant_orderIsoOfSetEquiv (X : Ω → ℝ) (μ : Measure Ω) {s : Finset α}
    {t : Finset β} (e : s ≃ t) (P : Finpartition s) :
    partitionCumulant X μ (Finpartition.orderIsoOfSetEquiv e P) = partitionCumulant X μ P := by
  rw [partitionCumulant_def, partitionCumulant_def, Finpartition.orderIsoOfSetEquiv_apply,
    Finpartition.mapSetEquiv_def]
  symm
  refine Finset.prod_bij (fun B _ ↦ Finpartition.mapBlock e B)
    (fun B hB ↦ mem_image_of_mem _ hB) ?_ ?_ ?_
  · intro B₁ hB₁ B₂ hB₂ hEq
    have h₁ := Finpartition.mapBlock_symm_self e (P.le hB₁)
    have h₂ := Finpartition.mapBlock_symm_self e (P.le hB₂)
    rw [← h₁, ← h₂, hEq]
  · intro C hC
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hC
    exact ⟨B, hB, rfl⟩
  · intro B hB
    rw [card_mapBlock_eq e (P.le hB)]

/-- Multiplicativity of `partitionMoment` across disjoint-union complement partitions. -/
theorem partitionMoment_disjUnionCompl (X : Ω → ℝ) (μ : Measure Ω) {s u : Finset α}
    (hu : u ⊆ s) (P : Finpartition u) (Q : Finpartition (s \ u)) :
    partitionMoment X μ (Finpartition.disjUnionCompl hu P Q) =
      partitionMoment X μ P * partitionMoment X μ Q := by
  rw [partitionMoment_def, partitionMoment_def, partitionMoment_def,
    Finpartition.parts_disjUnionCompl, prod_union (Finpartition.disjoint_parts_compl P Q)]

/-- Multiplicativity of `partitionCumulant` across disjoint-union complement partitions. -/
theorem partitionCumulant_disjUnionCompl (X : Ω → ℝ) (μ : Measure Ω) {s u : Finset α}
    (hu : u ⊆ s) (P : Finpartition u) (Q : Finpartition (s \ u)) :
    partitionCumulant X μ (Finpartition.disjUnionCompl hu P Q) =
      partitionCumulant X μ P * partitionCumulant X μ Q := by
  rw [partitionCumulant_def, partitionCumulant_def, partitionCumulant_def,
    Finpartition.parts_disjUnionCompl, prod_union (Finpartition.disjoint_parts_compl P Q)]

end PartitionDefs

/-! ### 2. Rota's moment–cumulant and Möbius-inversion formulae -/

section RotaMomentCumulant

variable {Ω α : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} [DecidableEq α]

private lemma sum_partitionCumulant_part_eq_insert {s' t : Finset α} {a : α} (ha : a ∉ s')
    (ht : t ⊆ s') (f : ℕ → ℝ) :
    ∑ P ∈ univ.filter (fun P : Finpartition (insert a s') ↦ P.part a = insert a t),
        (∏ B ∈ P.parts, f #B) =
      f (#t + 1) * ∑ Q : Finpartition (s' \ t), ∏ B ∈ Q.parts, f #B := by
  have hat : a ∉ t := fun h ↦ ha (ht h)
  have hdisj : Disjoint (s' \ t) (insert a t) :=
    disjoint_insert_right.mpr ⟨fun h ↦ ha (sdiff_subset h), sdiff_disjoint⟩
  have hsup : (s' \ t) ⊔ insert a t = insert a s' := by
    rw [union_insert, sdiff_union_of_subset ht]
  have hsub : s' \ t ≤ insert a s' := sdiff_subset.trans (subset_insert a s')
  let extT : Finpartition (s' \ t) → Finpartition (insert a s') := fun Q ↦
    Q.extend (insert_ne_empty a t) hdisj hsup
  rw [mul_sum]
  symm
  refine Finset.sum_bij (fun Q _ ↦ extT Q) ?_ ?_ ?_ ?_
  · intro Q _
    have hpart : (extT Q).part a = insert a t :=
      Finpartition.part_eq_of_mem _
        (by rw [Finpartition.extend_parts]; exact mem_insert_self _ _)
        (mem_insert_self a t)
    simp [hpart]
  · intro Q₁ _ Q₂ _ hEq
    exact (Finpartition.restrict_extend Q₁ _ hdisj hsup hsub).symm.trans
      ((congrArg (fun P ↦ P.restrict hsub) hEq).trans
        (Finpartition.restrict_extend Q₂ _ hdisj hsup hsub))
  · intro P hP
    have hPa : P.part a = insert a t := (mem_filter.mp hP).2
    have hPa_mem : insert a t ∈ P.parts := hPa ▸ P.part_mem.mpr (mem_insert_self a s')
    have hDst : ∀ {D : Finset α}, D ∈ P.parts → D ≠ insert a t → D ⊆ s' \ t := by
      intro D hD hDne x hxD
      have hxnot : x ∉ insert a t := disjoint_left.mp (P.disjoint hD hPa_mem hDne) hxD
      exact mem_sdiff.mpr ⟨(mem_insert.mp (P.le hD hxD)).resolve_left
        (fun h ↦ hxnot (h ▸ mem_insert_self a t)),
        fun h ↦ hxnot (mem_insert_of_mem h)⟩
    have hQparts : (P.restrict hsub).parts = P.parts.erase (insert a t) := by
      ext B
      simp only [Finpartition.parts_restrict, mem_erase, mem_image, bot_eq_empty]
      refine ⟨?_, fun ⟨hBne, hB⟩ ↦ ⟨P.ne_empty hB, B, hB, inter_eq_left.mpr (hDst hB hBne)⟩⟩
      rintro ⟨hBne, D, hD, rfl⟩
      rcases eq_or_ne D (insert a t) with rfl | hDne
      · refine absurd (eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_) hBne
        rcases mem_insert.mp (mem_inter.mp hx).1 with rfl | hxt
        · exact ha (mem_sdiff.mp (mem_inter.mp hx).2).1
        · exact (mem_sdiff.mp (mem_inter.mp hx).2).2 hxt
      · change D ∩ (s' \ t) ≠ insert a t ∧ D ∩ (s' \ t) ∈ P.parts
        rw [inter_eq_left.mpr (hDst hD hDne)]
        exact ⟨hDne, hD⟩
    exact ⟨P.restrict hsub, mem_univ _,
      Finpartition.ext (by simp only [extT, Finpartition.extend_parts, hQparts,
        insert_erase hPa_mem])⟩
  · intro Q _
    have hnotMem : insert a t ∉ Q.parts := fun h ↦
      (disjoint_left.mp hdisj) (Q.le h (mem_insert_self a t)) (mem_insert_self a t)
    dsimp only [extT]
    rw [Finpartition.extend_parts, prod_insert hnotMem, card_insert_of_notMem hat]

private lemma moment_eq_sum_partitionCumulant_aux
    (hX : 0 ∈ interior (integrableExpSet X μ)) :
    ∀ (n : ℕ) (s : Finset α), #s = n →
      moment X n μ = ∑ P : Finpartition s, partitionCumulant X μ P := by
  intro n
  refine Nat.strong_induction_on n fun n ih s hs ↦ ?_
  cases n with
  | zero =>
    obtain rfl := card_eq_zero.mp hs
    have : Unique (Finpartition (∅ : Finset α)) := bot_eq_empty ▸ inferInstance
    simp [moment_def]
  | succ n =>
    obtain ⟨a, ha_mem⟩ := card_pos.mp (by omega : 0 < #s)
    set s' := s.erase a with hs'_def
    have ha : a ∉ s' := notMem_erase a s
    have hs' : #s' = n := by
      have h := card_erase_add_one ha_mem
      rw [← hs'_def] at h
      omega
    rw [← insert_erase ha_mem, ← hs'_def]
    have hmaps : ∀ P ∈ (univ : Finset (Finpartition (insert a s'))),
        P.part a \ {a} ∈ s'.powerset := fun P _ ↦ mem_powerset.mpr fun x hx ↦
      (mem_insert.mp (P.part_subset a (mem_sdiff.mp hx).1)).resolve_left
        (notMem_singleton.mp (mem_sdiff.mp hx).2)
    rw [← sum_fiberwise_of_maps_to hmaps]
    have hfiber : ∀ t ∈ s'.powerset,
        (∑ P ∈ univ.filter (fun P : Finpartition (insert a s') ↦ P.part a \ {a} = t),
          partitionCumulant X μ P) =
          moment X (n - #t) μ * cumulant X (#t + 1) μ := by
      intro t ht
      rw [mem_powerset] at ht
      have hat : a ∉ t := fun h ↦ ha (ht h)
      have heq_f :
          univ.filter (fun P : Finpartition (insert a s') ↦ P.part a \ {a} = t) =
            univ.filter (fun P : Finpartition (insert a s') ↦ P.part a = insert a t) := by
        ext P
        have haP : a ∈ P.part a := P.mem_part (mem_insert_self a s')
        simp only [mem_filter, mem_univ, true_and]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rw [← h]
          ext x
          simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
          exact ⟨fun hx ↦ if hxa : x = a then Or.inl hxa else Or.inr ⟨hx, hxa⟩,
            by rintro (rfl | ⟨hx, _⟩); exacts [haP, hx]⟩
        · rw [h]
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hx, hxa⟩ ↦ hx.resolve_left hxa,
            fun hxt ↦ ⟨Or.inr hxt, fun hxa ↦ hat (hxa ▸ hxt)⟩⟩
      have hcard_st : #(s' \ t) = n - #t := by rw [card_sdiff_of_subset ht, hs']
      have hih : moment X (n - #t) μ =
          ∑ Q : Finpartition (s' \ t), ∏ B ∈ Q.parts, cumulant X #B μ := by
        simpa only [partitionCumulant_def] using ih (n - #t) (by omega) (s' \ t) hcard_st
      simp only [partitionCumulant_def]
      rw [heq_f, sum_partitionCumulant_part_eq_insert ha ht (fun m ↦ cumulant X m μ), ← hih,
        mul_comm]
    rw [sum_congr rfl hfiber,
      sum_powerset_apply_card (f := fun k ↦ moment X (n - k) μ * cumulant X (k + 1) μ),
      hs', moment_succ_eq_sum_moment_mul_cumulant hX n]
    refine sum_congr rfl fun k _ ↦ ?_
    simp [nsmul_eq_mul, mul_assoc]

/-- **Rota's Moment–Cumulant Formula (ground-set form)**: on a probability space with
`0 ∈ interior (integrableExpSet X μ)`, for every finite set `s : Finset α`,
`moment X #s μ = ∑ P : Finpartition s, partitionCumulant X μ P`. -/
theorem moment_eq_sum_partitionCumulant (hX : 0 ∈ interior (integrableExpSet X μ))
    (s : Finset α) :
    moment X #s μ = ∑ P : Finpartition s, partitionCumulant X μ P :=
  moment_eq_sum_partitionCumulant_aux hX (#s) s rfl

/-- **Rota's Moment–Cumulant Formula (`Fin n` form)**: on a probability space with
`0 ∈ interior (integrableExpSet X μ)`, for every `n : ℕ`,
`moment X n μ = ∑ P : Finpartition (univ : Finset (Fin n)), partitionCumulant X μ P`. -/
theorem moment_eq_sum_fin_partitionCumulant (hX : 0 ∈ interior (integrableExpSet X μ))
    (n : ℕ) :
    moment X n μ = ∑ P : Finpartition (univ : Finset (Fin n)), partitionCumulant X μ P := by
  simpa using moment_eq_sum_partitionCumulant hX (univ : Finset (Fin n))

/-- **Multiplicative Moment–Cumulant Formula on Intervals**: for every partition
`Q : Finpartition s` and `0 ∈ interior (integrableExpSet X μ)`,
`partitionMoment X μ Q = ∑ P ∈ Finset.Iic Q, partitionCumulant X μ P`. -/
theorem partitionMoment_eq_sum_Iic_partitionCumulant
    (hX : 0 ∈ interior (integrableExpSet X μ)) {s : Finset α} (Q : Finpartition s) :
    partitionMoment X μ Q = ∑ P ∈ Finset.Iic Q, partitionCumulant X μ P := by
  rw [partitionMoment_def]
  have hprod :
      ∏ B ∈ Q.parts, moment X #B μ =
        ∏ B : Q.parts, ∑ R : Finpartition B.1, partitionCumulant X μ R := by
    rw [← prod_coe_sort Q.parts]
    exact prod_congr rfl fun B _ ↦ moment_eq_sum_partitionCumulant hX B.1
  rw [hprod, Fintype.prod_sum]
  have hbij :
      (∑ f : ∀ B : Q.parts, Finpartition B.1, ∏ B : Q.parts, partitionCumulant X μ (f B)) =
        ∑ P : {P : Finpartition s // P ∈ Finset.Iic Q}, partitionCumulant X μ P.1 := by
    let eSub : {P : Finpartition s // P ∈ Finset.Iic Q} ≃ Set.Iic Q :=
      { toFun := fun P ↦ ⟨P.1, mem_Iic.mp P.2⟩
        invFun := fun P ↦ ⟨P.1, mem_Iic.mpr P.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    refine Fintype.sum_equiv (Q.IicOrderIso.symm.toEquiv.trans eSub.symm) _ _ fun f ↦ ?_
    change (∏ B : Q.parts, partitionCumulant X μ (f B)) =
      partitionCumulant X μ (Q.bind fun B hB ↦ f ⟨B, hB⟩)
    simp only [partitionCumulant_def, Finpartition.prod_parts_bind, attach_eq_univ]
  rw [hbij, sum_coe_sort (Finset.Iic Q) (fun P ↦ partitionCumulant X μ P)]

/-- **Möbius Inversion Formula for Partition Cumulants**: for every partition `Q : Finpartition s`
and `0 ∈ interior (integrableExpSet X μ)`,
`partitionCumulant X μ Q = ∑ P ∈ Finset.Iic Q, (IncidenceAlgebra.mu ℤ P Q : ℝ) *
partitionMoment X μ P`. -/
theorem partitionCumulant_eq_sum_Iic_mu_mul_partitionMoment
    (hX : 0 ∈ interior (integrableExpSet X μ)) {s : Finset α} (Q : Finpartition s) :
    partitionCumulant X μ Q =
      ∑ P ∈ Finset.Iic Q, (IncidenceAlgebra.mu ℤ P Q : ℝ) * partitionMoment X μ P := by
  have hfwd : ∀ R : Finpartition s,
      partitionMoment X μ R = ∑ P ∈ Finset.Iic R, partitionCumulant X μ P :=
    partitionMoment_eq_sum_Iic_partitionCumulant hX
  have hinv := (IncidenceAlgebra.moebius_inversion_bot_iff (α := Finpartition s) (M := ℝ)
    (f := partitionCumulant X μ) (g := partitionMoment X μ)).mp hfwd Q
  simpa [zsmul_eq_mul] using hinv

/-- **Rota's Möbius Cumulant–Moment Formula (ground-set form)**: for every nonempty finite set
`s : Finset α` and `0 ∈ interior (integrableExpSet X μ)`,
`cumulant X #s μ = ∑ P : Finpartition s, (IncidenceAlgebra.mu ℤ P ⊤ : ℝ) *
partitionMoment X μ P`. -/
theorem cumulant_eq_sum_mu_mul_partitionMoment
    (hX : 0 ∈ interior (integrableExpSet X μ)) {s : Finset α} (hs : s.Nonempty) :
    cumulant X #s μ =
      ∑ P : Finpartition s, (IncidenceAlgebra.mu ℤ P ⊤ : ℝ) * partitionMoment X μ P := by
  rw [← partitionCumulant_top X μ hs, partitionCumulant_eq_sum_Iic_mu_mul_partitionMoment hX ⊤]
  have hIic : (Finset.Iic (⊤ : Finpartition s)) = univ := by
    ext P
    simp
  rw [hIic]

/-- **Rota's Möbius Cumulant–Moment Formula (`Fin n` form)**: for every `n ≥ 1` (`[NeZero n]`) and
`0 ∈ interior (integrableExpSet X μ)`,
`cumulant X n μ = ∑ P : Finpartition (univ : Finset (Fin n)), (IncidenceAlgebra.mu ℤ P ⊤ : ℝ) *
partitionMoment X μ P`. -/
theorem cumulant_eq_sum_fin_mu_mul_partitionMoment
    (hX : 0 ∈ interior (integrableExpSet X μ)) (n : ℕ) [NeZero n] :
    cumulant X n μ =
      ∑ P : Finpartition (univ : Finset (Fin n)),
        (IncidenceAlgebra.mu ℤ P ⊤ : ℝ) * partitionMoment X μ P := by
  have hs : (univ : Finset (Fin n)).Nonempty :=
    univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  simpa using cumulant_eq_sum_mu_mul_partitionMoment hX hs

end RotaMomentCumulant

/-! ### 3. Order-4 polynomial expansions and cumulant uniqueness -/

section OrderFourAndUniqueness

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}

/-- **Fourth cumulant in raw moments**:
`κ₄ = m₄ - 4 m₁ m₃ - 3 m₂² + 12 m₁² m₂ - 6 m₁⁴` whenever `0 ∈ interior (integrableExpSet X μ)`. -/
theorem cumulant_four_eq_moment (hX : 0 ∈ interior (integrableExpSet X μ)) :
    cumulant X 4 μ =
      moment X 4 μ - 4 * moment X 1 μ * moment X 3 μ - 3 * moment X 2 μ ^ 2 +
        12 * moment X 1 μ ^ 2 * moment X 2 μ - 6 * moment X 1 μ ^ 4 := by
  rw [cumulant_four_eq_centralMoment hX]
  have h1 : Integrable X μ := integrable_of_mem_interior_integrableExpSet hX
  have h2 : Integrable (fun ω ↦ X ω ^ 2) μ := integrable_pow_of_mem_interior_integrableExpSet hX 2
  have h3 : Integrable (fun ω ↦ X ω ^ 3) μ := integrable_pow_of_mem_interior_integrableExpSet hX 3
  have h4 : Integrable (fun ω ↦ X ω ^ 4) μ := integrable_pow_of_mem_interior_integrableExpSet hX 4
  set m := μ[X]
  have hm1 : moment X 1 μ = m := moment_one X μ
  have hm2 : moment X 2 μ = ∫ ω, X ω ^ 2 ∂μ := rfl
  have hm3 : moment X 3 μ = ∫ ω, X ω ^ 3 ∂μ := rfl
  have hm4 : moment X 4 μ = ∫ ω, X ω ^ 4 ∂μ := rfl
  have hc2 : centralMoment X 2 μ = moment X 2 μ - moment X 1 μ ^ 2 := by
    rw [← cumulant_two_eq_centralMoment hX, cumulant_two_eq_moment hX]
  have hpt : ∫ ω, ((X - fun _ ↦ m) ^ 4 : Ω → ℝ) ω ∂μ =
      ∫ ω, (((X ω ^ 4 - 4 * m * X ω ^ 3) + 6 * m ^ 2 * X ω ^ 2) +
        (-4 * m ^ 3 * X ω + m ^ 4)) ∂μ := by
    congr 1 with ω
    simp only [Pi.pow_apply, Pi.sub_apply]
    ring
  have hintA : Integrable (fun ω ↦ X ω ^ 4 - 4 * m * X ω ^ 3) μ := h4.sub (h3.const_mul _)
  have hintB : Integrable (fun ω ↦ (X ω ^ 4 - 4 * m * X ω ^ 3) + 6 * m ^ 2 * X ω ^ 2) μ :=
    hintA.add (h2.const_mul _)
  have hintC : Integrable (fun ω ↦ -4 * m ^ 3 * X ω + m ^ 4) μ :=
    (h1.const_mul _).add (integrable_const _)
  have hc4 : centralMoment X 4 μ =
      moment X 4 μ - 4 * moment X 1 μ * moment X 3 μ +
        6 * moment X 1 μ ^ 2 * moment X 2 μ - 3 * moment X 1 μ ^ 4 := by
    rw [centralMoment, hpt, integral_add hintB hintC, integral_add hintA (h2.const_mul _),
      integral_sub h4 (h3.const_mul _), integral_add (h1.const_mul _) (integrable_const _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const, probReal_univ,
      one_smul, hm1, hm2, hm3, hm4]
    ring
  rw [hc4, hc2]
  ring

/-- First raw moment in terms of cumulants: `m₁ = κ₁`. -/
theorem moment_one_eq_cumulant (hX : 0 ∈ interior (integrableExpSet X μ)) :
    moment X 1 μ = cumulant X 1 μ :=
  (cumulant_one_eq_moment hX).symm

/-- Second raw moment in terms of cumulants: `m₂ = κ₁² + κ₂`. -/
theorem moment_two_eq_cumulant (hX : 0 ∈ interior (integrableExpSet X μ)) :
    moment X 2 μ = cumulant X 1 μ ^ 2 + cumulant X 2 μ := by
  rw [cumulant_one_eq_moment hX, cumulant_two_eq_moment hX]
  ring

/-- Third raw moment in terms of cumulants: `m₃ = κ₁³ + 3 κ₁ κ₂ + κ₃`. -/
theorem moment_three_eq_cumulant (hX : 0 ∈ interior (integrableExpSet X μ)) :
    moment X 3 μ =
      cumulant X 1 μ ^ 3 + 3 * cumulant X 1 μ * cumulant X 2 μ + cumulant X 3 μ := by
  rw [cumulant_one_eq_moment hX, cumulant_two_eq_moment hX, cumulant_three_eq_moment hX]
  ring

/-- Fourth raw moment in terms of cumulants:
`m₄ = κ₁⁴ + 6 κ₁² κ₂ + 3 κ₂² + 4 κ₁ κ₃ + κ₄`. -/
theorem moment_four_eq_cumulant (hX : 0 ∈ interior (integrableExpSet X μ)) :
    moment X 4 μ =
      cumulant X 1 μ ^ 4 + 6 * cumulant X 1 μ ^ 2 * cumulant X 2 μ +
        3 * cumulant X 2 μ ^ 2 + 4 * cumulant X 1 μ * cumulant X 3 μ + cumulant X 4 μ := by
  rw [cumulant_one_eq_moment hX, cumulant_two_eq_moment hX, cumulant_three_eq_moment hX,
    cumulant_four_eq_moment hX]
  ring

end OrderFourAndUniqueness

/-- **Cumulant Uniqueness Theorem**: if two Borel probability measures `μ` and `ν` on `ℝ` satisfy
`0 ∈ interior (integrableExpSet id μ)`, `0 ∈ interior (integrableExpSet id ν)`, and
`cumulant id n μ = cumulant id n ν` for every integer `n ≥ 1`, then `μ = ν`. -/
theorem eq_of_forall_cumulant_id_eq {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : (0 : ℝ) ∈ interior (integrableExpSet id μ))
    (hν : (0 : ℝ) ∈ interior (integrableExpSet id ν))
    (hk : ∀ n : ℕ, 1 ≤ n → cumulant id n μ = cumulant id n ν) :
    μ = ν := by
  obtain ⟨ε₁, hε₁, hsub₁, hser₁⟩ := exists_Ioo_hasSum_cgf_and_deriv hμ
  obtain ⟨ε₂, hε₂, hsub₂, hser₂⟩ := exists_Ioo_hasSum_cgf_and_deriv hν
  let ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  have hmgf_eq : mgf id μ =ᶠ[𝓝 0] mgf id ν := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hε) hε] with t ht
    have ht₁ : t ∈ Set.Ioo (-ε₁) ε₁ :=
      ⟨lt_of_le_of_lt (neg_le_neg (min_le_left ε₁ ε₂)) ht.1,
        lt_of_lt_of_le ht.2 (min_le_left ε₁ ε₂)⟩
    have ht₂ : t ∈ Set.Ioo (-ε₂) ε₂ :=
      ⟨lt_of_le_of_lt (neg_le_neg (min_le_right ε₁ ε₂)) ht.1,
        lt_of_lt_of_le ht.2 (min_le_right ε₁ ε₂)⟩
    have hcgf_eq : cgf id μ t = cgf id ν t := by
      have hs₁ := (hser₁ t ht₁).1
      have hs₂ := (hser₂ t ht₂).1
      have hcongr :
          (fun n : ℕ ↦ cumulant id (n + 1) μ / ((n + 1).factorial : ℝ) * t ^ (n + 1)) =
            fun n : ℕ ↦ cumulant id (n + 1) ν / ((n + 1).factorial : ℝ) * t ^ (n + 1) := by
        ext n
        rw [hk (n + 1) (Nat.succ_pos n)]
      rw [hcongr] at hs₁
      exact hs₁.unique hs₂
    have hmμ_pos : 0 < mgf id μ t := mgf_pos (interior_subset (hsub₁ ht₁))
    have hmν_pos : 0 < mgf id ν t := mgf_pos (interior_subset (hsub₂ ht₂))
    rw [← exp_log hmμ_pos, ← exp_log hmν_pos, ← cgf, ← cgf, hcgf_eq]
  exact TauCeti.Measure.ext_of_mgf hμ hmgf_eq

/-! ### 4. Compound Poisson MGF, CGF, cumulants, and Touchard moments -/

section CompoundPoissonCumulants

private lemma lintegral_ofReal_exp_convolutionPower {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {t : ℝ} (ht : Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ) :
    ∀ n : ℕ,
      (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (t * x)) ∂μ.convolutionPower n) =
        ENNReal.ofReal (mgf id μ t ^ n) := by
  have hm_nonneg : 0 ≤ mgf id μ t := mgf_nonneg
  have hbase :
      ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (t * x)) ∂μ = ENNReal.ofReal (mgf id μ t) := by
    rw [mgf, ← ofReal_integral_eq_lintegral_ofReal ht (ae_of_all _ fun x ↦ (exp_pos _).le)]
    rfl
  intro n
  induction n with
  | zero =>
    rw [Measure.convolutionPower_zero, lintegral_dirac' _ (by measurability)]
    simp
  | succ n ih =>
    rw [Measure.convolutionPower_succ', Measure.lintegral_conv (by measurability)]
    have hinner : ∀ x : ℝ,
        (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (t * (x + y))) ∂μ.convolutionPower n) =
          ENNReal.ofReal (Real.exp (t * x)) * ENNReal.ofReal (mgf id μ t ^ n) := by
      intro x
      have hsplit : ∀ y : ℝ,
          ENNReal.ofReal (Real.exp (t * (x + y))) =
            ENNReal.ofReal (Real.exp (t * x)) * ENNReal.ofReal (Real.exp (t * y)) := fun y ↦ by
        rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (exp_pos _).le]
      simp_rw [hsplit]
      rw [lintegral_const_mul _ (by measurability), ih]
    simp_rw [hinner]
    rw [lintegral_mul_const _ (by measurability), hbase,
      ← ENNReal.ofReal_mul hm_nonneg, pow_succ']

/-- For any rate `r : ℝ≥0` and Borel probability measure `μ` on `ℝ`, every exponential parameter
`t ∈ integrableExpSet id μ` also belongs to `integrableExpSet id (compoundPoissonMeasure r μ)`. -/
theorem integrableExpSet_subset_compoundPoissonMeasure (r : ℝ≥0) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] :
    integrableExpSet id μ ⊆ integrableExpSet id (compoundPoissonMeasure r μ) := by
  intro t ht
  simp only [integrableExpSet, Set.mem_ofPred_eq, id_eq] at ht ⊢
  refine ⟨by fun_prop, ?_⟩
  have hnorm : ∀ x : ℝ, ‖Real.exp (t * x)‖ₑ = ENNReal.ofReal (Real.exp (t * x)) := fun x ↦ by
    rw [Real.eNorm_eq_ofReal (exp_pos _).le]
  rw [HasFiniteIntegral]
  simp_rw [hnorm]
  rw [lintegral_compoundPoissonMeasure]
  simp_rw [lintegral_ofReal_exp_convolutionPower ht]
  rw [lintegral_ofReal_poissonMeasure (fun n ↦ pow_nonneg mgf_nonneg n) r
    (hasSum_pow_poissonMeasure r (mgf id μ t))]
  exact ENNReal.ofReal_lt_top

/-- If `0 ∈ interior (integrableExpSet id μ)` for a probability measure `μ` on `ℝ`, then
`0 ∈ interior (integrableExpSet id (compoundPoissonMeasure r μ))` for every `r : ℝ≥0`. -/
theorem zero_mem_interior_integrableExpSet_compoundPoissonMeasure (r : ℝ≥0) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : (0 : ℝ) ∈ interior (integrableExpSet id μ)) :
    (0 : ℝ) ∈ interior (integrableExpSet id (compoundPoissonMeasure r μ)) :=
  interior_mono (integrableExpSet_subset_compoundPoissonMeasure r μ) hμ

/-- Moment-generating function of `compoundPoissonMeasure r μ` on `integrableExpSet id μ`:
`mgf id (compoundPoissonMeasure r μ) t = exp (r * (mgf id μ t - 1))`. -/
theorem mgf_id_compoundPoissonMeasure (r : ℝ≥0) {μ : Measure ℝ} [IsProbabilityMeasure μ] {t : ℝ}
    (ht : t ∈ integrableExpSet id μ) :
    mgf id (compoundPoissonMeasure r μ) t = Real.exp ((r : ℝ) * (mgf id μ t - 1)) := by
  have ht_cp : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (compoundPoissonMeasure r μ) :=
    integrableExpSet_subset_compoundPoissonMeasure r μ ht
  have heq :
      ENNReal.ofReal (mgf id (compoundPoissonMeasure r μ) t) =
        ENNReal.ofReal (Real.exp ((mgf id μ t - 1) * (r : ℝ))) := by
    have hmgf_int : mgf id (compoundPoissonMeasure r μ) t =
        ∫ x : ℝ, Real.exp (t * x) ∂compoundPoissonMeasure r μ := rfl
    rw [hmgf_int, ofReal_integral_eq_lintegral_ofReal ht_cp (ae_of_all _ fun x ↦ (exp_pos _).le),
      lintegral_compoundPoissonMeasure]
    simp_rw [lintegral_ofReal_exp_convolutionPower ht]
    exact lintegral_ofReal_poissonMeasure (fun n ↦ pow_nonneg mgf_nonneg n) r
      (hasSum_pow_poissonMeasure r (mgf id μ t))
  have hval := (ENNReal.ofReal_eq_ofReal_iff mgf_nonneg (exp_pos _).le).mp heq
  rw [hval, mul_comm]

/-- Cumulant-generating function of `compoundPoissonMeasure r μ` on `integrableExpSet id μ`:
`cgf id (compoundPoissonMeasure r μ) t = r * (mgf id μ t - 1)`. -/
theorem cgf_id_compoundPoissonMeasure (r : ℝ≥0) {μ : Measure ℝ} [IsProbabilityMeasure μ] {t : ℝ}
    (ht : t ∈ integrableExpSet id μ) :
    cgf id (compoundPoissonMeasure r μ) t = (r : ℝ) * (mgf id μ t - 1) := by
  rw [cgf, mgf_id_compoundPoissonMeasure r ht, Real.log_exp]

/-- **Compound Poisson Cumulant Theorem**: for any rate `r : ℝ≥0`, probability measure `μ` on `ℝ`
with `0 ∈ interior (integrableExpSet id μ)`, and integer `n ≥ 1`,
`cumulant id n (compoundPoissonMeasure r μ) = r * moment id n μ`. -/
theorem cumulant_id_compoundPoissonMeasure (r : ℝ≥0) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : (0 : ℝ) ∈ interior (integrableExpSet id μ)) {n : ℕ} (hn : 1 ≤ n) :
    cumulant id n (compoundPoissonMeasure r μ) = (r : ℝ) * moment id n μ := by
  have hev :
      cgf id (compoundPoissonMeasure r μ) =ᶠ[𝓝 0] fun t : ℝ ↦ (r : ℝ) * (mgf id μ t - 1) := by
    filter_upwards [isOpen_interior.eventually_mem hμ] with t ht
    exact cgf_id_compoundPoissonMeasure r (interior_subset ht)
  have hdiff : ContDiffAt ℝ n (mgf id μ) 0 := contDiffAt_mgf_of_mem_interior hμ
  have hn0 : n ≠ 0 := by omega
  rw [cumulant_def, hev.iteratedDeriv_eq n, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_sub hdiff contDiffAt_const, iteratedDeriv_const]
  simp [hn0, iteratedDeriv_mgf_zero_eq_moment hμ n]

/-- All positive-order cumulants `κₙ` (`n ≥ 1`) of the real-cast Poisson law
`(poissonMeasure r).map ((↑) : ℕ → ℝ)` equal `(r : ℝ)`. -/
theorem cumulant_id_map_cast_poissonMeasure (r : ℝ≥0) {n : ℕ} (hn : 1 ≤ n) :
    cumulant id n ((poissonMeasure r).map ((↑) : ℕ → ℝ)) = (r : ℝ) := by
  have heq : (poissonMeasure r).map ((↑) : ℕ → ℝ) =
      compoundPoissonMeasure r (Measure.dirac (1 : ℝ)) := by
    rw [compoundPoissonMeasure_dirac]
    congr 1
    ext k
    simp
  have hdirac : (0 : ℝ) ∈ interior (integrableExpSet id (Measure.dirac (1 : ℝ))) := by
    have huniv : integrableExpSet id (Measure.dirac (1 : ℝ)) = Set.univ := by
      ext t
      simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true, id_eq]
      exact integrable_dirac (by simp)
    rw [huniv, interior_univ]
    trivial
  rw [heq, cumulant_id_compoundPoissonMeasure r hdirac hn]
  simp [moment_def]

/-- **Touchard Partition-Moment Formula for the Real Poisson Law**: for every `r : ℝ≥0` and
`k : ℕ`, the `k`-th raw moment of `(poissonMeasure r).map ((↑) : ℕ → ℝ)` equals
`∑ P : Finpartition (univ : Finset (Fin k)), (r : ℝ) ^ #P.parts`. -/
theorem moment_id_map_cast_poissonMeasure_eq_sum_finpartition (r : ℝ≥0) (k : ℕ) :
    moment id k ((poissonMeasure r).map ((↑) : ℕ → ℝ)) =
      ∑ P : Finpartition (univ : Finset (Fin k)), (r : ℝ) ^ #P.parts := by
  let ν : Measure ℝ := (poissonMeasure r).map ((↑) : ℕ → ℝ)
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_of_countable ((↑) : ℕ → ℝ)).aemeasurable).mpr inferInstance
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id ν) := by
    have huniv : integrableExpSet id ν = Set.univ :=
      TauCeti.Probability.integrableExpSet_id_map_cast_poissonMeasure r
    rw [huniv, interior_univ]
    trivial
  rw [moment_eq_sum_fin_partitionCumulant h0 k]
  refine sum_congr rfl fun P _ ↦ ?_
  rw [partitionCumulant_def]
  have hblk : ∀ B ∈ P.parts, cumulant id #B ν = (r : ℝ) := fun B hB ↦
    cumulant_id_map_cast_poissonMeasure r (P.nonempty_of_mem_parts hB).card_pos
  rw [prod_congr rfl hblk, prod_const]

end CompoundPoissonCumulants

end ProbabilityTheory
