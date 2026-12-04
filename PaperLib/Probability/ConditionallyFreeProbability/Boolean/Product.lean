module

public import PaperLib.Probability.ConditionallyFreeProbability.Boolean.Cumulant
public import PaperLib.Probability.FreeProbability.Even
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Probability.FreeProbability.Cumulant.Product

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Boolean Cumulants with Products as Arguments

Let `φ : A → R` be a function on a monoid with values in a commutative ring, `a : α → A` a word
indexed by a finite set `s` of positions in a linear order, and `f : α → β` a map to a linear order
that is monotone on `s`. Grouping consecutive letters of `a` along the fibres of `f` yields the
grouped word `TauCeti.fiberProd a s f` on `s.image f`, while pulling back the discrete partition
`⊥` along `f` yields the interval partition `σ_f = TauCeti.NoncrossingPartition.comap hf ⊥` of `s`
into the fibres of `f`.

This module establishes closure of interval partitions under pullbacks, common refinements,
restrictions, juxtapositions (`bind`), and joins `⊔` in `TauCeti.NoncrossingPartition s`, constructs
the order isomorphism `TauCeti.NoncrossingPartition.comapIntervalOrderIso` between interval
partitions of `s.image f` and interval partitions of `s` coarser than `σ_f`, and proves the
Boolean products-as-arguments formula (Nica–Speicher / Krawczyk–Speicher):
`booleanCumulant φ (fiberProd a s f) (s.image f) =`
`∑ π : NoncrossingPartition s with π.1.IsIntervalPartition ∧ π ⊔ comap hf ⊥ = ⊤,`
`∏ B ∈ π.1.parts, booleanCumulant φ a B`, together with its partitioned form, adjacent-pair
specialization `ProbabilityTheory.booleanCumulant_mul_pair_eq_sum`, and a non-commutative
$2 \times 2$ rational matrix witness.

## Main declarations

- `Finpartition.isIntervalPartition_comap_iff`, `Finpartition.IsIntervalPartition.comap`,
  `Finpartition.IsIntervalPartition.inf`, `Finpartition.IsIntervalPartition.restrict`,
  `Finpartition.IsIntervalPartition.bind`, and `Finpartition.IsIntervalPartition.sup`: stability
  of interval partitions under monotone pullbacks, meets, restrictions, juxtapositions, and joins
  in `TauCeti.NoncrossingPartition s`.
- `TauCeti.NoncrossingPartition.comapIntervalOrderIso`: order isomorphism between interval
  partitions of `s.image f` and interval partitions of `s` above `comap hf ⊥`.
- `ProbabilityTheory.partitionMoment_eq_sum_partitionBooleanCumulant`: moment–cumulant expansion of
  `partitionMoment φ a ρ.1` over interval partitions refining an interval partition `ρ`.
- `ProbabilityTheory.partitionBooleanCumulant_fiberProd`,
  `ProbabilityTheory.booleanCumulant_fiberProd`, and
  `ProbabilityTheory.booleanCumulant_fiberProd_eq_sum_prod`: Boolean cumulants with products as
  arguments along any map monotone on `s`.
- `ProbabilityTheory.booleanCumulant_mul_pair_eq_sum`: adjacent-pair specialization expanding
  `booleanCumulant φ (fun k ↦ w (2 * k) * w (2 * k + 1)) univ` over interval partitions
  complementary to `TauCeti.NoncrossingPartition.pairComap n ⊥`.
- `ProbabilityTheory.exists_booleanCumulant_mul_pair_witness`: non-commutative $2 \times 2$
  rational matrix witness confirming non-vacuity of the adjacent-pair Boolean product formula.
-/

public section

open Finset

namespace Finpartition

section IntervalOps

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {s t : Finset α} {f : α → β}

/-- Pulling back a partition `P` of `s.image f` along a map `f` that is monotone on `s` yields an
interval partition of `s` if and only if `P` is an interval partition of `s.image f`. -/
theorem isIntervalPartition_comap_iff (hf : MonotoneOn f s) {P : Finpartition (s.image f)} :
    (P.comap f).IsIntervalPartition ↔ P.IsIntervalPartition := by
  simp only [isIntervalPartition_iff, parts_comap]
  refine ⟨fun h C hC u hu v hv w hw huv hvw huC hwC ↦ ?_,
    fun h X hX a ha b hb c hc hab hbc haX hcX ↦ ?_⟩
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 hu
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hv
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hw
    by_cases hab : f a = f b
    · exact hab ▸ huC
    by_cases hbc : f b = f c
    · exact hbc.symm ▸ hwC
    have hab' : a < b := hf.reflect_lt ha hb (lt_of_le_of_ne huv hab)
    have hbc' : b < c := hf.reflect_lt hb hc (lt_of_le_of_ne hvw hbc)
    exact (mem_filter.1 (h _ (mem_image_of_mem _ hC) a ha b hb c hc
      hab'.le hbc'.le (mem_filter.2 ⟨ha, huC⟩) (mem_filter.2 ⟨hc, hwC⟩))).2
  · obtain ⟨C, hC, rfl⟩ := mem_image.1 hX
    rw [mem_filter] at haX hcX ⊢
    exact ⟨hb, h C hC (f a) (mem_image_of_mem f ha) (f b) (mem_image_of_mem f hb)
      (f c) (mem_image_of_mem f hc) (hf ha hb hab) (hf hb hc hbc) haX.2 hcX.2⟩

/-- The pullback of an interval partition of `s.image f` along a map `f` that is monotone on `s`
is an interval partition of `s`. -/
theorem IsIntervalPartition.comap (hf : MonotoneOn f s) {P : Finpartition (s.image f)}
    (hP : P.IsIntervalPartition) : (P.comap f).IsIntervalPartition :=
  (isIntervalPartition_comap_iff hf).2 hP

/-- The common refinement of two interval partitions of `s` is an interval partition of `s`. -/
theorem IsIntervalPartition.inf {P Q : Finpartition s} (hP : P.IsIntervalPartition)
    (hQ : Q.IsIntervalPartition) : (P ⊓ Q).IsIntervalPartition := by
  rw [isIntervalPartition_iff] at hP hQ ⊢
  intro B hB a ha b hb c hc hab hbc haB hcB
  simp only [parts_inf, mem_erase, mem_image, mem_product, Prod.exists] at hB
  obtain ⟨-, B₁, B₂, ⟨hB₁, hB₂⟩, rfl⟩ := hB
  rw [mem_inter] at haB hcB ⊢
  exact ⟨hP B₁ hB₁ a ha b hb c hc hab hbc haB.1 hcB.1,
    hQ B₂ hB₂ a ha b hb c hc hab hbc haB.2 hcB.2⟩

/-- Restricting an interval partition of `s` to a subset `t ≤ s` yields an interval partition of
`t`. -/
theorem IsIntervalPartition.restrict {P : Finpartition s} (hP : P.IsIntervalPartition)
    (hts : t ≤ s) : (P.restrict hts).IsIntervalPartition := by
  rw [isIntervalPartition_iff] at hP ⊢
  intro B hB a ha b hb c hc hab hbc haB hcB
  simp only [parts_restrict, mem_erase, mem_image] at hB
  obtain ⟨-, C, hC, rfl⟩ := hB
  rw [mem_inter] at haB hcB ⊢
  exact ⟨hP C hC a (hts ha) b (hts hb) c (hts hc) hab hbc haB.1 hcB.1, hb⟩

/-- Juxtaposing interval partitions of the blocks of an interval partition `P` of `s` yields an
interval partition of `s`. -/
theorem IsIntervalPartition.bind {P : Finpartition s} {Q : ∀ B ∈ P.parts, Finpartition B}
    (hP : P.IsIntervalPartition) (hQ : ∀ B hB, (Q B hB).IsIntervalPartition) :
    (P.bind Q).IsIntervalPartition := by
  rw [isIntervalPartition_iff]
  intro C hC a ha b hb c hc hab hbc haC hcC
  obtain ⟨B, hB, hCB⟩ := mem_bind.1 hC
  have haB : a ∈ B := (Q B hB).le hCB haC
  have hcB : c ∈ B := (Q B hB).le hCB hcC
  have hbB : b ∈ B := (isIntervalPartition_iff P).1 hP B hB a ha b hb c hc hab hbc haB hcB
  exact (isIntervalPartition_iff (Q B hB)).1 (hQ B hB) C hCB a haB b hbB c hcB hab hbc haC hcC

/-- Interval partitions are closed under the join `⊔` in `TauCeti.NoncrossingPartition s`: if `P`
and `Q` are interval partitions of `s`, then `(P ⊔ Q).1` is again an interval partition of `s`
(and coincides with the equivalence-relation join of `P.1` and `Q.1` in `Finpartition s`). -/
theorem IsIntervalPartition.sup {P Q : TauCeti.NoncrossingPartition s}
    (hP : P.1.IsIntervalPartition) (hQ : Q.1.IsIntervalPartition) :
    (P ⊔ Q).1.IsIntervalPartition := by
  classical
  let rel : α → α → Prop := fun x y ↦ P.1.SameBlock x y ∨ Q.1.SameBlock x y
  let S : Setoid α := ⟨Relation.EqvGen rel, Relation.EqvGen.is_equivalence rel⟩
  let R₀ : Finpartition s := Finpartition.ofSetSetoid S s
  have hmem : ∀ {x y}, Relation.EqvGen rel x y → (x ∈ s ↔ y ∈ s) := by
    intro x y h
    induction h with
    | rel a b hab => rcases hab with hab | hab <;> exact ⟨fun _ ↦ hab.snd_mem, fun _ ↦ hab.fst_mem⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hconv : ∀ {x z}, Relation.EqvGen rel x z →
      ∀ y ∈ s, (x ≤ y ∧ y ≤ z) ∨ (z ≤ y ∧ y ≤ x) → Relation.EqvGen rel x y := by
    intro x z h
    induction h with
    | rel a b hab =>
      intro y hy hbet
      rcases hab with hab | hab
      · obtain ⟨B, hB, haB, hbB⟩ := (sameBlock_iff P.1 a b).1 hab
        have hyB : y ∈ B := by
          rcases hbet with ⟨hay, hyb⟩ | ⟨hby, hya⟩
          · exact (isIntervalPartition_iff P.1).1 hP B hB a (P.1.le hB haB) y hy
              b (P.1.le hB hbB) hay hyb haB hbB
          · exact (isIntervalPartition_iff P.1).1 hP B hB b (P.1.le hB hbB) y hy
              a (P.1.le hB haB) hby hya hbB haB
        exact Relation.EqvGen.rel a y (Or.inl ((sameBlock_iff P.1 a y).2 ⟨B, hB, haB, hyB⟩))
      · obtain ⟨B, hB, haB, hbB⟩ := (sameBlock_iff Q.1 a b).1 hab
        have hyB : y ∈ B := by
          rcases hbet with ⟨hay, hyb⟩ | ⟨hby, hya⟩
          · exact (isIntervalPartition_iff Q.1).1 hQ B hB a (Q.1.le hB haB) y hy
              b (Q.1.le hB hbB) hay hyb haB hbB
          · exact (isIntervalPartition_iff Q.1).1 hQ B hB b (Q.1.le hB hbB) y hy
              a (Q.1.le hB haB) hby hya hbB haB
        exact Relation.EqvGen.rel a y (Or.inr ((sameBlock_iff Q.1 a y).2 ⟨B, hB, haB, hyB⟩))
    | refl a =>
      intro y _ hbet
      have hya : y = a := by
        rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact le_antisymm ‹_› ‹_›
      subst hya
      exact Relation.EqvGen.refl y
    | symm a b hab ih =>
      intro y hy hbet
      exact Relation.EqvGen.trans b a y (Relation.EqvGen.symm a b hab) (ih y hy hbet.symm)
    | trans a b c hab _ ih1 ih2 =>
      intro y hy hbet
      rcases hbet with ⟨hay, hyc⟩ | ⟨hcy, hya⟩
      · rcases le_total y b with hyb | hby
        · exact ih1 y hy (Or.inl ⟨hay, hyb⟩)
        · exact Relation.EqvGen.trans a b y hab (ih2 y hy (Or.inl ⟨hby, hyc⟩))
      · rcases le_total b y with hby | hyb
        · exact ih1 y hy (Or.inr ⟨hby, hya⟩)
        · exact Relation.EqvGen.trans a b y hab (ih2 y hy (Or.inr ⟨hcy, hyb⟩))
  have hR₀int : R₀.IsIntervalPartition := by
    rw [isIntervalPartition_iff]
    intro B hB a ha b hb c hc hab hbc haB hcB
    have hBa : B = R₀.part a := (R₀.part_eq_of_mem hB haB).symm
    rw [hBa] at hcB ⊢
    have hac : Relation.EqvGen rel a c := ((mem_part_ofSetSetoid_iff_rel s).1 hcB).2.2
    exact (mem_part_ofSetSetoid_iff_rel s).2 ⟨ha, hb, hconv hac b hb (Or.inl ⟨hab, hbc⟩)⟩
  have hPR₀ : P.1 ≤ R₀ := le_iff_sameBlock.2 fun i hi j hj hij ↦
    (R₀.sameBlock_iff_mem_part i j).2
      ((mem_part_ofSetSetoid_iff_rel s).2 ⟨hj, hi, Relation.EqvGen.rel j i (Or.inl hij.symm)⟩)
  have hQR₀ : Q.1 ≤ R₀ := le_iff_sameBlock.2 fun i hi j hj hij ↦
    (R₀.sameBlock_iff_mem_part i j).2
      ((mem_part_ofSetSetoid_iff_rel s).2 ⟨hj, hi, Relation.EqvGen.rel j i (Or.inr hij.symm)⟩)
  have hR₀le : R₀ ≤ (P ⊔ Q).1 := by
    have hPR : P.1 ≤ (P ⊔ Q).1 := Subtype.coe_le_coe.2 le_sup_left
    have hQR : Q.1 ≤ (P ⊔ Q).1 := Subtype.coe_le_coe.2 le_sup_right
    have hstep : ∀ {x y}, Relation.EqvGen rel x y → x ∈ s → (P ⊔ Q).1.SameBlock x y := by
      intro x y h
      induction h with
      | rel a b hab =>
        intro _
        rcases hab with hab | hab
        · exact hab.mono hPR
        · exact hab.mono hQR
      | refl a => exact fun ha ↦ (P ⊔ Q).1.sameBlock_refl ha
      | symm a b hab ih => exact fun hb ↦ (ih ((hmem hab).2 hb)).symm
      | trans a b c hab _ ih1 ih2 => exact fun ha ↦ (ih1 ha).trans (ih2 ((hmem hab).1 ha))
    refine le_iff_sameBlock.2 fun i _ j hj hij ↦ ?_
    have hji : Relation.EqvGen rel j i :=
      ((mem_part_ofSetSetoid_iff_rel s).1 ((R₀.sameBlock_iff_mem_part i j).1 hij)).2.2
    exact (hstep hji hj).symm
  let R₀nc : TauCeti.NoncrossingPartition s := ⟨R₀, hR₀int.isNoncrossing⟩
  have heq : P ⊔ Q = R₀nc :=
    le_antisymm (sup_le (Subtype.coe_le_coe.1 hPR₀) (Subtype.coe_le_coe.1 hQR₀))
      (Subtype.coe_le_coe.1 hR₀le)
  simpa only [heq] using hR₀int

end IntervalOps

end Finpartition

namespace TauCeti.NoncrossingPartition

section ComapInterval

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {s : Finset α} {f : α → β}

/-- Pulling back along a map `f` that is monotone on `s` restricts to an order isomorphism between
the interval partitions of `s.image f` and the interval partitions of `s` coarser than the fibre
partition `comap hf ⊥`. -/
def comapIntervalOrderIso (hf : MonotoneOn f s) :
    {P : NoncrossingPartition (s.image f) // P.1.IsIntervalPartition} ≃o
      {Q : NoncrossingPartition s // Q.1.IsIntervalPartition ∧ comap hf ⊥ ≤ Q} where
  toFun P := ⟨comap hf P.1, by rw [coe_comap]; exact P.2.comap hf, (comap hf).monotone bot_le⟩
  invFun Q :=
    have hle : (⊥ : Finpartition (s.image f)).comap f ≤ Q.1.1 := by
      simpa only [← coe_comap hf, ← coe_bot] using Subtype.coe_le_coe.2 Q.2.2
    have hP : (Q.1.1.pushforward f hle).IsIntervalPartition :=
      (Finpartition.isIntervalPartition_comap_iff hf).1
        (by simpa only [Finpartition.comap_pushforward hle] using Q.2.1)
    ⟨⟨Q.1.1.pushforward f hle, hP.isNoncrossing⟩, hP⟩
  left_inv P := Subtype.ext <| Subtype.ext <| by
    dsimp only
    have hP : (comap hf P.1).1 = P.1.1.comap f := coe_comap hf P.1
    rw [Finpartition.ext_iff, Finpartition.parts_pushforward, hP,
      ← Finpartition.parts_pushforward (h := Finpartition.comap_mono bot_le),
      Finpartition.pushforward_comap P.1.1]
  right_inv Q := Subtype.ext <| Subtype.ext <| by
    dsimp only
    rw [coe_comap hf]
    exact Finpartition.comap_pushforward _
  map_rel_iff' := (comap hf).le_iff_le

/-- The underlying noncrossing partition of `comapIntervalOrderIso hf P` is `comap hf P.1`. -/
@[simp]
theorem coe_comapIntervalOrderIso_apply (hf : MonotoneOn f s)
    (P : {P : NoncrossingPartition (s.image f) // P.1.IsIntervalPartition}) :
    ((comapIntervalOrderIso hf P :
      {Q : NoncrossingPartition s // Q.1.IsIntervalPartition ∧ comap hf ⊥ ≤ Q}) :
        NoncrossingPartition s) = comap hf P.1 := by
  rfl

/-- Pulling back the inverse image of `Q` under `comapIntervalOrderIso hf` recovers `Q.1`. -/
@[simp]
theorem comap_comapIntervalOrderIso_symm (hf : MonotoneOn f s)
    (Q : {Q : NoncrossingPartition s // Q.1.IsIntervalPartition ∧ comap hf ⊥ ≤ Q}) :
    comap hf ((comapIntervalOrderIso hf).symm Q).1 = Q.1 :=
  congrArg Subtype.val ((comapIntervalOrderIso hf).apply_symm_apply Q)

end ComapInterval

end TauCeti.NoncrossingPartition

namespace ProbabilityTheory

open Function TauCeti

section ProductsAsArguments

variable {R A α β : Type*} [CommRing R] [Monoid A] [LinearOrder α] [LinearOrder β]
  {s : Finset α} {f : α → β}

private def finpartitionIntervalEquiv (B : Finset α) :
    {τ : Finpartition B // τ.IsIntervalPartition} ≃
      {τ : NoncrossingPartition B // τ.1.IsIntervalPartition} where
  toFun τ := ⟨⟨τ.1, τ.2.isNoncrossing⟩, τ.2⟩
  invFun τ := ⟨τ.1.1, τ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma sum_filter_isIntervalPartition_eq_nc {M : Type*} [AddCommMonoid M] (B : Finset α)
    (g : Finpartition B → M) :
    ∑ τ : Finpartition B with τ.IsIntervalPartition, g τ =
      ∑ τ : NoncrossingPartition B with τ.1.IsIntervalPartition, g τ.1 := by
  rw [sum_subtype _ (p := fun τ : Finpartition B ↦ τ.IsIntervalPartition)
      (fun τ ↦ by rw [mem_filter, and_iff_right (mem_univ τ)]),
    sum_subtype _ (p := fun τ : NoncrossingPartition B ↦ τ.1.IsIntervalPartition)
      (fun τ ↦ by rw [mem_filter, and_iff_right (mem_univ τ)])]
  exact Fintype.sum_equiv (finpartitionIntervalEquiv B) _ _ fun _ ↦ rfl

private noncomputable def iicIntervalEquiv {ρ : NoncrossingPartition s}
    (hρ : ρ.1.IsIntervalPartition) :
    {σ : NoncrossingPartition s // σ ≤ ρ ∧ σ.1.IsIntervalPartition} ≃
      ((B : ρ.1.parts) → {τ : NoncrossingPartition B.1 // τ.1.IsIntervalPartition}) where
  toFun σ B :=
    ⟨ρ.iicOrderIso ⟨σ.1, Set.mem_Iic.2 σ.2.1⟩ B,
      by simpa only [NoncrossingPartition.coe_iicOrderIso_apply] using
        σ.2.2.restrict (ρ.1.le B.2)⟩
  invFun Q :=
    ⟨(ρ.iicOrderIso.symm fun B ↦ (Q B).1).1,
      Set.mem_Iic.1 (ρ.iicOrderIso.symm fun B ↦ (Q B).1).2,
      by simpa only [NoncrossingPartition.coe_iicOrderIso_symm_apply] using
        hρ.bind fun B hB ↦ (Q ⟨B, hB⟩).2⟩
  left_inv σ := Subtype.ext <| by
    change (ρ.iicOrderIso.symm (ρ.iicOrderIso ⟨σ.1, Set.mem_Iic.2 σ.2.1⟩)).1 = σ.1
    exact congrArg Subtype.val (ρ.iicOrderIso.symm_apply_apply ⟨σ.1, Set.mem_Iic.2 σ.2.1⟩)
  right_inv Q := funext fun B ↦ Subtype.ext <|
    congrFun (ρ.iicOrderIso.apply_symm_apply fun B ↦ (Q B).1) B

/-- For any interval partition `ρ` of a finite linearly ordered set `s`, the block moment
`partitionMoment φ a ρ.1` expands as the sum of `partitionBooleanCumulant φ a σ.1` over all
interval partitions `σ ≤ ρ` in `NoncrossingPartition s`. -/
theorem partitionMoment_eq_sum_partitionBooleanCumulant (φ : A → R) (a : α → A)
    {ρ : NoncrossingPartition s} (hρ : ρ.1.IsIntervalPartition) :
    partitionMoment φ a ρ.1 =
      ∑ σ ∈ Iic ρ with σ.1.IsIntervalPartition, partitionBooleanCumulant φ a σ.1 := by
  rw [partitionMoment_def]
  have hblocks : ∀ B ∈ ρ.1.parts,
      φ (B.sort.map a).prod =
        ∑ τ : NoncrossingPartition B with τ.1.IsIntervalPartition,
          ∏ C ∈ τ.1.parts, booleanCumulant φ a C := fun B hB ↦ by
    rw [apply_prod_eq_sum_prod_booleanCumulant φ a (ρ.1.nonempty_of_mem_parts hB),
      sum_filter_isIntervalPartition_eq_nc]
  rw [prod_congr rfl hblocks, ← prod_coe_sort]
  have hsub (B : ρ.1.parts) :
      (∑ τ : NoncrossingPartition B.1 with τ.1.IsIntervalPartition,
        ∏ C ∈ τ.1.parts, booleanCumulant φ a C) =
      ∑ τ : {τ : NoncrossingPartition B.1 // τ.1.IsIntervalPartition},
        ∏ C ∈ τ.1.1.parts, booleanCumulant φ a C :=
    sum_subtype _ (p := fun τ : NoncrossingPartition B.1 ↦ τ.1.IsIntervalPartition)
      (fun τ ↦ by rw [mem_filter, and_iff_right (mem_univ τ)])
      (fun τ : NoncrossingPartition B.1 ↦ ∏ C ∈ τ.1.parts, booleanCumulant φ a C)
  simp_rw [hsub]
  rw [Fintype.prod_sum,
    sum_subtype ((Iic ρ).filter fun σ : NoncrossingPartition s ↦ σ.1.IsIntervalPartition)
      (p := fun σ : NoncrossingPartition s ↦ σ ≤ ρ ∧ σ.1.IsIntervalPartition)
      (fun σ ↦ by rw [mem_filter, mem_Iic])]
  refine (Fintype.sum_equiv (iicIntervalEquiv hρ) _ _ fun σ ↦ ?_).symm
  rw [partitionBooleanCumulant_def]
  conv_lhs => rw [← Finpartition.bind_restrict (Subtype.coe_le_coe.2 σ.2.1)]
  rw [Finpartition.prod_parts_bind, ← univ_eq_attach]
  simp only [iicIntervalEquiv, Equiv.coe_fn_mk, NoncrossingPartition.coe_iicOrderIso_apply]

private lemma eq_of_forall_sum_Iic_isIntervalPartition {t : Finset β}
    {F G : NoncrossingPartition t → R}
    (h : ∀ ρ : NoncrossingPartition t, ρ.1.IsIntervalPartition →
      ∑ σ ∈ Iic ρ with σ.1.IsIntervalPartition, F σ =
        ∑ σ ∈ Iic ρ with σ.1.IsIntervalPartition, G σ)
    {ρ : NoncrossingPartition t} (hρ : ρ.1.IsIntervalPartition) :
    F ρ = G ρ := by
  induction ρ using WellFoundedLT.induction with
  | ind ρ ih =>
    have hmem : ρ ∈ (Iic ρ).filter (fun σ : NoncrossingPartition t ↦ σ.1.IsIntervalPartition) :=
      mem_filter.2 ⟨mem_Iic.2 le_rfl, hρ⟩
    have hEq := h ρ hρ
    rw [← sum_erase_add _ _ hmem, ← sum_erase_add _ _ hmem] at hEq
    have herase :
        ∑ σ ∈ ((Iic ρ).filter fun σ : NoncrossingPartition t ↦ σ.1.IsIntervalPartition).erase ρ,
          F σ =
        ∑ σ ∈ ((Iic ρ).filter fun σ : NoncrossingPartition t ↦ σ.1.IsIntervalPartition).erase ρ,
          G σ := by
      refine sum_congr rfl fun σ hσ ↦ ?_
      obtain ⟨hσne, hσfilt⟩ := mem_erase.1 hσ
      obtain ⟨hσle, hσint⟩ := mem_filter.1 hσfilt
      exact ih σ (lt_of_le_of_ne (mem_Iic.1 hσle) hσne) hσint
    rw [herase] at hEq
    exact add_left_cancel hEq

/-- *Boolean cumulants with products as arguments* (partition form): for `f : α → β` monotone on
`s` and any interval partition `ρ` of `s.image f`, the partitioned Boolean cumulant of the
fibre-grouped word `fiberProd a s f` at `ρ` is the sum of `partitionBooleanCumulant φ a π.1` over
all interval partitions `π` of `s` whose join with the fibre partition `comap hf ⊥` in
`NoncrossingPartition s` equals `comap hf ρ`. -/
theorem partitionBooleanCumulant_fiberProd (φ : A → R) (a : α → A) (hf : MonotoneOn f s)
    {ρ : NoncrossingPartition (s.image f)} (hρ : ρ.1.IsIntervalPartition) :
    partitionBooleanCumulant φ (fiberProd a s f) ρ.1 =
      ∑ π : NoncrossingPartition s with
          π.1.IsIntervalPartition ∧ π ⊔ NoncrossingPartition.comap hf ⊥ =
            NoncrossingPartition.comap hf ρ,
        partitionBooleanCumulant φ a π.1 := by
  set e := NoncrossingPartition.comap hf
  refine eq_of_forall_sum_Iic_isIntervalPartition (R := R)
    (F := fun ρ ↦ partitionBooleanCumulant φ (fiberProd a s f) ρ.1)
    (G := fun ρ ↦ ∑ π : NoncrossingPartition s with π.1.IsIntervalPartition ∧ π ⊔ e ⊥ = e ρ,
      partitionBooleanCumulant φ a π.1) (fun ρ hρ ↦ ?_) hρ
  rw [← partitionMoment_eq_sum_partitionBooleanCumulant φ (fiberProd a s f) hρ,
    ← partitionMoment_comap φ a hf ρ.1, ← NoncrossingPartition.coe_comap hf,
    partitionMoment_eq_sum_partitionBooleanCumulant φ a
      (by rw [NoncrossingPartition.coe_comap]; exact hρ.comap hf)]
  symm
  rw [sum_comm'
      (t' := (Iic (e ρ)).filter fun π : NoncrossingPartition s ↦ π.1.IsIntervalPartition)
      (s' := fun π ↦ ((Iic ρ).filter fun ρ' : NoncrossingPartition (s.image f) ↦
        ρ'.1.IsIntervalPartition).filter fun ρ' ↦ π ⊔ e ⊥ = e ρ')
      fun ρ' π ↦ by
        simp only [mem_filter, mem_Iic, mem_univ, true_and]
        exact ⟨fun ⟨⟨hρ'ρ, hρ'int⟩, hπint, hsup⟩ ↦
            ⟨⟨⟨hρ'ρ, hρ'int⟩, hsup⟩,
              le_sup_left.trans (hsup.trans_le (e.monotone hρ'ρ)), hπint⟩,
          fun ⟨⟨⟨hρ'ρ, hρ'int⟩, hsup⟩, _, hπint⟩ ↦ ⟨⟨hρ'ρ, hρ'int⟩, hπint, hsup⟩⟩]
  refine sum_congr rfl fun π hπ ↦ ?_
  obtain ⟨hπle, hπint⟩ := mem_filter.1 hπ
  have hσint : (e ⊥).1.IsIntervalPartition := by
    rw [NoncrossingPartition.coe_comap, NoncrossingPartition.coe_bot]
    exact (Finpartition.isIntervalPartition_bot _).comap hf
  obtain ⟨ρ₀, hρ₀⟩ :=
    (NoncrossingPartition.exists_comap_eq_iff (hf := hf)).2 (le_sup_right (a := π))
  have hρ₀ρ : ρ₀ ≤ ρ :=
    e.le_iff_le.1 (hρ₀.trans_le (sup_le (mem_Iic.1 hπle) (e.monotone bot_le)))
  have hρ₀int : ρ₀.1.IsIntervalPartition :=
    (Finpartition.isIntervalPartition_comap_iff hf).1
      (by simpa only [← NoncrossingPartition.coe_comap hf, hρ₀] using hπint.sup hσint)
  rw [show (((Iic ρ).filter fun ρ' : NoncrossingPartition (s.image f) ↦
        ρ'.1.IsIntervalPartition).filter fun ρ' ↦ π ⊔ e ⊥ = e ρ') = {ρ₀} by
      ext ρ'
      rw [mem_filter, mem_filter, mem_Iic, mem_singleton, ← hρ₀, e.injective.eq_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨⟨h ▸ hρ₀ρ, h ▸ hρ₀int⟩, h.symm⟩⟩,
    sum_singleton]

private lemma partitionBooleanCumulant_top_eq (φ : A → R) (b : β → A) (t : Finset β) :
    partitionBooleanCumulant φ b (⊤ : Finpartition t) = booleanCumulant φ b t := by
  rcases t.eq_empty_or_nonempty with rfl | ht
  · rw [partitionBooleanCumulant_def,
      Finpartition.parts_eq_empty_iff.2 Finset.bot_eq_empty.symm, prod_empty, booleanCumulant_empty]
  · exact partitionBooleanCumulant_top φ b ht

/-- *Boolean cumulants with products as arguments*: for `f : α → β` monotone on `s`, the Boolean
cumulant of the fibre-grouped word `fiberProd a s f` on `s.image f` is the sum of
`partitionBooleanCumulant φ a π.1` over all interval partitions `π` of `s` whose join with
`comap hf ⊥` in `NoncrossingPartition s` is `⊤`. -/
theorem booleanCumulant_fiberProd (φ : A → R) (a : α → A) (hf : MonotoneOn f s) :
    booleanCumulant φ (fiberProd a s f) (s.image f) =
      ∑ π : NoncrossingPartition s with
          π.1.IsIntervalPartition ∧ π ⊔ NoncrossingPartition.comap hf ⊥ = ⊤,
        partitionBooleanCumulant φ a π.1 := by
  have htop := partitionBooleanCumulant_fiberProd φ a hf (ρ := ⊤)
    (Finpartition.isIntervalPartition_top (s.image f))
  rwa [NoncrossingPartition.comap_top, NoncrossingPartition.coe_top,
    partitionBooleanCumulant_top_eq] at htop

/-- *Boolean cumulants with products as arguments*, in multiplicative form:
`booleanCumulant φ (fiberProd a s f) (s.image f) =`
`∑ π : NoncrossingPartition s with π.1.IsIntervalPartition ∧ π ⊔ comap hf ⊥ = ⊤,`
`∏ B ∈ π.1.parts, booleanCumulant φ a B`. -/
theorem booleanCumulant_fiberProd_eq_sum_prod (φ : A → R) (a : α → A) (hf : MonotoneOn f s) :
    booleanCumulant φ (fiberProd a s f) (s.image f) =
      ∑ π : NoncrossingPartition s with
          π.1.IsIntervalPartition ∧ π ⊔ NoncrossingPartition.comap hf ⊥ = ⊤,
        ∏ B ∈ π.1.parts, booleanCumulant φ a B := by
  simp_rw [booleanCumulant_fiberProd φ a hf, partitionBooleanCumulant_def]

end ProductsAsArguments

section PairSpecialization

private def pairDivTwo (n : ℕ) (i : Fin (2 * n)) : Fin n := ⟨(i : ℕ) / 2, by omega⟩

private lemma monotone_pairDivTwo (n : ℕ) : Monotone (pairDivTwo n) :=
  fun _ _ hij ↦ Fin.le_def.2 (Nat.div_le_div_right (Fin.le_def.1 hij))

private lemma image_univ_pairDivTwo (n : ℕ) :
    (univ : Finset (Fin (2 * n))).image (pairDivTwo n) = univ := by
  ext k
  exact ⟨fun _ ↦ mem_univ k, fun _ ↦ mem_image.2
    ⟨⟨2 * k.1, by omega⟩, mem_univ _, Fin.ext (by dsimp [pairDivTwo]; omega)⟩⟩

/-- *Product-of-pairs Boolean cumulant formula*: expanding
`booleanCumulant φ (fun k : Fin n ↦ w ⟨2 * k.1, _⟩ * w ⟨2 * k.1 + 1, _⟩) univ` over all interval
partitions `π` of `Fin (2 * n)` complementary to the adjacent-pair partition `pairComap n ⊥`. -/
theorem booleanCumulant_mul_pair_eq_sum {R A : Type*} [CommRing R] [Monoid A] (φ : A → R)
    {n : ℕ} (w : Fin (2 * n) → A) :
    booleanCumulant φ (fun k : Fin n ↦ w ⟨2 * k.1, by omega⟩ * w ⟨2 * k.1 + 1, by omega⟩) univ =
      ∑ π : NoncrossingPartition (univ : Finset (Fin (2 * n)))
        with π.1.IsIntervalPartition ∧ π ⊔ NoncrossingPartition.pairComap n ⊥ = ⊤,
        ∏ B ∈ π.1.parts, booleanCumulant φ w B := by
  have hf := (monotone_pairDivTwo n).monotoneOn (univ : Finset (Fin (2 * n)))
  have himg := image_univ_pairDivTwo n
  have hfib (k : Fin n) : fiberProd w univ (pairDivTwo n) k =
      w ⟨2 * k.1, by omega⟩ * w ⟨2 * k.1 + 1, by omega⟩ := by
    let i0 : Fin (2 * n) := ⟨2 * k.1, by omega⟩
    let i1 : Fin (2 * n) := ⟨2 * k.1 + 1, by omega⟩
    have hset : {z ∈ (univ : Finset (Fin (2 * n))) | pairDivTwo n z = k} = {i0, i1} := by
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff,
        pairDivTwo, i0, i1]
      omega
    have hlt : i0 < i1 := by rw [Fin.lt_def]; dsimp [i0, i1]; omega
    rw [fiberProd_def, hset, sort_pair _ hlt.le hlt.ne]
    simp [i0, i1]
  have hbot : NoncrossingPartition.comap hf ⊥ = NoncrossingPartition.pairComap n ⊥ := by
    refine Subtype.ext <| Finpartition.ext ?_
    rw [NoncrossingPartition.coe_comap, NoncrossingPartition.coe_bot,
      NoncrossingPartition.parts_pairComap, Finpartition.parts_comap]
    have hb : (⊥ : Finpartition ((univ : Finset (Fin (2 * n))).image (pairDivTwo n))).parts =
        (⊥ : Finpartition (univ : Finset (Fin n))).parts := by rw [himg]
    rw [hb]
    rfl
  conv_lhs => rw [← himg]
  rw [booleanCumulant_congr φ (b := fiberProd w univ (pairDivTwo n))
      (fun k _ ↦ (hfib k).symm), booleanCumulant_fiberProd_eq_sum_prod φ w hf, hbot]

private def witnessMatrix0 : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0

private def witnessMatrix1 : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦ if j = 0 then 1 else if i = 1 then 1 else 0

private def witnessMatrix2 : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

private def witnessMatrix3 : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦ if j = 0 then if i = 0 then 2 else 1 else 0

private def witnessWord : Fin 4 → Matrix (Fin 2) (Fin 2) ℚ
  | ⟨0, _⟩ => witnessMatrix0
  | ⟨1, _⟩ => witnessMatrix1
  | ⟨2, _⟩ => witnessMatrix2
  | ⟨3, _⟩ => witnessMatrix3

/-- Concrete non-commutative rational witness for
`ProbabilityTheory.booleanCumulant_mul_pair_eq_sum`: on `Matrix (Fin 2) (Fin 2) ℚ` with the
`(0, 0)` vector state `φ M = M 0 0`, there exist four matrices
`w : Fin 4 → Matrix (Fin 2) (Fin 2) ℚ` with `w 0 * w 1 ≠ w 1 * w 0` whose paired Boolean cumulant
and complementary interval-partition sum both equal `2 ≠ 0`, and strictly more than one interval
partition of `Fin 4` is complementary to `pairComap 2 ⊥`. -/
theorem exists_booleanCumulant_mul_pair_witness :
    ∃ (φ : Matrix (Fin 2) (Fin 2) ℚ → ℚ) (w : Fin 4 → Matrix (Fin 2) (Fin 2) ℚ),
      w 0 * w 1 ≠ w 1 * w 0 ∧
      booleanCumulant φ (fun k : Fin 2 ↦ w ⟨2 * k.1, by omega⟩ * w ⟨2 * k.1 + 1, by omega⟩)
          univ = 2 ∧
      (∑ π : NoncrossingPartition (univ : Finset (Fin 4))
        with π.1.IsIntervalPartition ∧ π ⊔ NoncrossingPartition.pairComap 2 ⊥ = ⊤,
        ∏ B ∈ π.1.parts, booleanCumulant φ w B) = 2 ∧
      1 < #{π : NoncrossingPartition (univ : Finset (Fin 4)) |
        π.1.IsIntervalPartition ∧ π ⊔ NoncrossingPartition.pairComap 2 ⊥ = ⊤} := by
  let φ : Matrix (Fin 2) (Fin 2) ℚ → ℚ := fun M ↦ M 0 0
  refine ⟨φ, witnessWord, ?_, ?_, ?_, ?_⟩
  · intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp [witnessWord, witnessMatrix0, witnessMatrix1, Matrix.mul_apply] at h00
  · have huniv : (univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [huniv, booleanCumulant_pair φ _ (show (0 : Fin 2) < 1 by decide)]
    simp [φ, witnessWord, witnessMatrix0, witnessMatrix1, witnessMatrix2, witnessMatrix3,
      Matrix.mul_apply, Fin.sum_univ_two]
  · rw [← booleanCumulant_mul_pair_eq_sum φ (n := 2) witnessWord]
    have huniv : (univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [huniv, booleanCumulant_pair φ _ (show (0 : Fin 2) < 1 by decide)]
    simp [φ, witnessWord, witnessMatrix0, witnessMatrix1, witnessMatrix2, witnessMatrix3,
      Matrix.mul_apply, Fin.sum_univ_two]
  · let T : Finset (Fin 4) := {1, 2, 3}
    let P₁ : Finpartition (univ : Finset (Fin 4)) :=
      Finpartition.splitPartition univ T (by decide) (subset_univ T)
    have hP₁int : P₁.IsIntervalPartition := by
      rw [Finpartition.isIntervalPartition_iff]
      intro B hB a _ b _ c _ hab hbc haB hcB
      have hBa : B = P₁.part a := (P₁.part_eq_of_mem hB haB).symm
      rw [hBa] at hcB ⊢
      by_cases haT : a ∈ T
      · rw [Finpartition.part_splitPartition_of_mem haT] at hcB ⊢
        have hT : ∀ x : Fin 4, x ∈ T ↔ 1 ≤ (x : ℕ) := by decide
        rw [hT] at haT ⊢
        exact haT.trans (Fin.le_def.1 hab)
      · rw [Finpartition.part_splitPartition_of_notMem (mem_univ a) haT] at hcB ⊢
        have hT : ∀ x : Fin 4, x ∈ univ \ T ↔ x = 0 := by decide
        rw [hT] at hcB ⊢
        exact le_antisymm (hbc.trans_eq hcB) (Fin.zero_le b)
    let π₁ : NoncrossingPartition (univ : Finset (Fin 4)) := ⟨P₁, hP₁int.isNoncrossing⟩
    let τ₂ : NoncrossingPartition (univ : Finset (Fin 4)) := NoncrossingPartition.pairComap 2 ⊥
    have hπ₁_sup : π₁ ⊔ τ₂ = ⊤ := by
      have htop : ∀ σ : NoncrossingPartition (univ : Finset (Fin 4)),
          π₁ ≤ σ → τ₂ ≤ σ → σ = ⊤ := fun σ hle1 hle2 ↦ by
        have h01 : σ.1.SameBlock 0 1 := by
          refine Finpartition.SameBlock.mono (Subtype.coe_le_coe.2 hle2) ?_
          rw [Finpartition.sameBlock_iff]
          refine ⟨{0, 1}, ?_, by decide, by decide⟩
          rw [NoncrossingPartition.parts_pairComap, NoncrossingPartition.coe_bot,
            Finpartition.parts_bot, mem_image]
          exact ⟨{0}, by simp, by decide⟩
        have hTmem : T ∈ π₁.1.parts := by
          have h1T : (1 : Fin 4) ∈ T := by decide
          have hpart : π₁.1.part 1 = T := Finpartition.part_splitPartition_of_mem h1T
          rw [← hpart]
          exact π₁.1.part_mem.2 (mem_univ (1 : Fin 4))
        have h1all : ∀ k : Fin 4, k ∈ T → σ.1.SameBlock 1 k := fun k hk ↦ by
          refine Finpartition.SameBlock.mono (Subtype.coe_le_coe.2 hle1) ?_
          rw [Finpartition.sameBlock_iff]
          exact ⟨T, hTmem, by decide, hk⟩
        have hall0 : ∀ k : Fin 4, σ.1.SameBlock 0 k := by
          intro k
          by_cases hk : k = 0
          · subst hk; exact σ.1.sameBlock_refl (mem_univ _)
          · exact h01.trans (h1all k (by
              have hT : ∀ x : Fin 4, x ≠ 0 → x ∈ T := by decide
              exact hT k hk))
        have huniv_part : σ.1.part 0 = univ := by
          ext k
          exact ⟨fun _ ↦ mem_univ k, fun _ ↦ (σ.1.sameBlock_iff_mem_part k 0).1 (hall0 k).symm⟩
        have hmem := σ.1.part_mem.2 (mem_univ (0 : Fin 4))
        rw [huniv_part] at hmem
        exact Subtype.ext (Finpartition.eq_top_of_mem_parts hmem)
      exact htop (π₁ ⊔ τ₂) le_sup_left le_sup_right
    have hπ₁_ne : π₁ ≠ ⊤ := by
      intro heq
      have hpart := congrArg (fun π : NoncrossingPartition (univ : Finset (Fin 4)) ↦ π.1.part 1) heq
      have h1T : (1 : Fin 4) ∈ T := by decide
      have h0T : (0 : Fin 4) ∉ T := by decide
      rw [NoncrossingPartition.coe_top, Finpartition.part_top (mem_univ (1 : Fin 4))] at hpart
      change P₁.part 1 = univ at hpart
      rw [Finpartition.part_splitPartition_of_mem h1T] at hpart
      exact h0T (hpart.symm ▸ mem_univ (0 : Fin 4))
    refine one_lt_card.2 ⟨π₁, mem_filter.2 ⟨mem_univ _, hP₁int, hπ₁_sup⟩,
      ⊤, mem_filter.2 ⟨mem_univ _, Finpartition.isIntervalPartition_top _, top_sup_eq _⟩, hπ₁_ne⟩

end PairSpecialization

end ProbabilityTheory
