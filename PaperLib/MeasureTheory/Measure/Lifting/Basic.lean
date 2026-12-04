module

public import PaperLib.MeasureTheory.Measure.Lifting.Defs

import PaperLib.MeasureTheory.Measure.MeasureAlgebra
import Mathlib.Order.PrimeIdeal

/-!
# Ultrafilter Extension of Lower Densities to Measure Liftings

This module constructs a measure lifting `PaperLib.MeasureTheory.MeasureLifting.ofLowerDensity`
from any lower density $\theta$ on a complete nonzero measure space $(\Omega, \Sigma, \mu)$ by
extending the pointwise filter $\{[E]_\mu \in \mathcal{M}(\mu) : E \in \Sigma,\; t \in \theta(E)\}$
in the measure algebra $\mathcal{M}(\mu)$ to an ultrafilter at each point $t \in \Omega$, and
establishes sharpness counterexamples separating the hypotheses.

## Main definitions

- `PaperLib.MeasureTheory.MeasureLifting.ofLowerDensity`: ultrafilter extension of a lower density
  $\theta$ on a complete nonzero measure space $(\Omega, \Sigma, \mu)$ to a measure lifting mapping
  non-measurable sets to $\emptyset$.
- `PaperLib.MeasureTheory.fin3TwoDirac`, `PaperLib.MeasureTheory.LowerDensity.fin3Witness`,
  `PaperLib.MeasureTheory.MeasureLifting.fin3Witness`: explicit separation witness on `Fin 3`
  with $\delta_0 + \delta_1$, extending `LowerDensity.fin3Witness` to a genuine lifting.

## Main results

- `PaperLib.MeasureTheory.MeasureLifting.ofLowerDensity_of_not_measurableSet`,
  `PaperLib.MeasureTheory.MeasureLifting.subset_ofLowerDensity`,
  `PaperLib.MeasureTheory.MeasureLifting.ofLowerDensity_subset_compl`,
  `PaperLib.MeasureTheory.MeasureLifting.ofLowerDensity_eq_of_apply_compl`,
  `PaperLib.MeasureTheory.MeasureLifting.ofLowerDensity_apply_self`,
  `PaperLib.MeasureTheory.MeasureLifting.ofLowerDensity_eq_self`,
  `PaperLib.MeasureTheory.MeasureLifting.ofLowerDensity_eq_self_of_discrete`,
  `PaperLib.MeasureTheory.MeasureLifting.ofLowerDensity_idem`: pointwise sandwich, complementation,
  sub-$\sigma$-algebra extension, and idempotence laws for `MeasureLifting.ofLowerDensity`.
- `PaperLib.MeasureTheory.isEmpty_lowerDensity_zero`,
  `PaperLib.MeasureTheory.isEmpty_measureLifting_zero`: emptiness of lower densities and measure
  liftings for the zero measure on any nonempty measurable space, demonstrating sharpness of
  `[NeZero μ]`.
- `PaperLib.MeasureTheory.LowerDensity.fin3Witness_subset_measureLifting`,
  `PaperLib.MeasureTheory.MeasureLifting.fin3Witness_toLowerDensity_ne`,
  `PaperLib.MeasureTheory.MeasureLifting.coe_fin3Witness_ne`: strict inclusion of
  `LowerDensity.fin3Witness` into its ultrafilter lifting extension.

## References

- A. Ionescu Tulcea and C. Ionescu Tulcea, *Topics in the Theory of Lifting*, Springer, 1969,
  `doi:10.1007/978-3-642-88507-5`.
- D. Maharam, *On a Theorem of Von Neumann*, Proc. Amer. Math. Soc. 9 (1958), 987–994,
  `doi:10.1090/s0002-9939-1958-0105479-6`.
- D. H. Fremlin, *Measure Theory, Vol. 4*, Torres Fremlin, 2003.
- V. I. Bogachev, *Measure Theory, Vol. I, II*, Springer, 2007, `doi:10.1007/978-3-540-34514-5`.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal symmDiff

namespace PaperLib.MeasureTheory

section UltrafilterExtension

private lemma exists_ultrafilter_of_lowerDensity {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NeZero μ] (θ : LowerDensity μ) (t : Ω) :
    ∃ U : Order.PFilter (MeasureAlgebra μ),
      (∀ ⦃A : Set Ω⦄ (hA : MeasurableSet A), t ∈ θ A → MeasureAlgebra.mk μ A hA ∈ U) ∧
      (⊥ ∉ U) ∧
      (∀ a b : MeasureAlgebra μ, a ⊔ b ∈ U ↔ a ∈ U ∨ b ∈ U) ∧
      (∀ a : MeasureAlgebra μ, aᶜ ∈ U ↔ a ∉ U) := by
  let S : Set (MeasureAlgebra μ) :=
    {a | ∃ (A : Set Ω) (hA : MeasurableSet A), t ∈ θ A ∧ MeasureAlgebra.mk μ A hA = a}
  have hS : Order.IsPFilter S := by
    refine Order.IsPFilter.of_def ?_ ?_ ?_
    · exact ⟨⊤, Set.univ, MeasurableSet.univ, θ.apply_univ.symm ▸ Set.mem_univ t,
        MeasureAlgebra.mk_univ μ⟩
    · rintro a ⟨A, hA, htA, rfl⟩ b ⟨B, hB, htB, rfl⟩
      refine ⟨MeasureAlgebra.mk μ (A ∩ B) (hA.inter hB),
        ⟨A ∩ B, hA.inter hB, (θ.apply_inter hA hB).symm ▸ ⟨htA, htB⟩, rfl⟩, ?_, ?_⟩
      · rw [MeasureAlgebra.mk_inter μ hA hB]; exact inf_le_left
      · rw [MeasureAlgebra.mk_inter μ hA hB]; exact inf_le_right
    · rintro a b hab ⟨A, hA, htA, rfl⟩
      induction b using MeasureAlgebra.ind with | _ B hB =>
      rw [MeasureAlgebra.mk_le_mk_iff] at hab
      have hsd : (A ∩ B) ∆ A = A \ B := by ext z; simp [Set.mem_symmDiff]; tauto
      have hae : ((A ∩ B : Set Ω) : Set Ω) =ᵐ[μ] A :=
        measure_symmDiff_eq_zero_iff.mp (hsd ▸ hab)
      have heq : θ (A ∩ B) = θ A := θ.eq_of_ae_eq (hA.inter hB) hA hae
      rw [θ.apply_inter hA hB] at heq
      have htAB : t ∈ θ A ∩ θ B := heq.symm ▸ htA
      exact ⟨B, hB, htAB.2, rfl⟩
  let F₀ : Order.PFilter (MeasureAlgebra μ) := hS.toPFilter
  have hbot : (⊥ : MeasureAlgebra μ) ∉ F₀ := by
    rintro ⟨A, hA, htA, hbotA⟩
    have hbot_ne_top : (⊥ : MeasureAlgebra μ) ≠ ⊤ := bot_ne_top
    rw [OrderDual.ofDual_toDual, MeasureAlgebra.mk_eq_bot_iff] at hbotA
    have hpos : 0 < μ A := by
      rw [← θ.measure_apply hA]
      exact θ.measure_pos_of_mem_range_ne_empty ⟨A, hA, rfl⟩ (Set.nonempty_of_mem htA).ne_empty
    exact hbot_ne_top (False.elim (hpos.ne' hbotA))
  have hproper : F₀.dual.IsProper :=
    Order.Ideal.isProper_of_notMem (p := OrderDual.toDual (⊥ : MeasureAlgebra μ)) hbot
  obtain ⟨J, hFJ, hJmax⟩ := hproper.exists_le_maximal
  have hJprime : J.IsPrime := Order.Ideal.IsMaximal.isPrime
  refine ⟨⟨J⟩, fun A hA htA ↦ hFJ ⟨A, hA, htA, rfl⟩, ?_, ?_, ?_⟩
  · change (⊤ : (MeasureAlgebra μ)ᵒᵈ) ∉ J
    exact hJmax.toIsProper.top_notMem
  · intro a b
    change OrderDual.toDual a ⊓ OrderDual.toDual b ∈ J ↔
      OrderDual.toDual a ∈ J ∨ OrderDual.toDual b ∈ J
    exact ⟨hJprime.mem_or_mem,
      fun h ↦ h.elim (fun ha ↦ J.lower inf_le_left ha) (fun hb ↦ J.lower inf_le_right hb)⟩
  · intro a
    change (OrderDual.toDual a)ᶜ ∈ J ↔ OrderDual.toDual a ∉ J
    exact ⟨hJmax.toIsProper.notMem_of_compl_mem, hJprime.mem_or_compl_mem.resolve_left⟩

private lemma mem_ofLowerDensity_between {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NeZero μ] (θ : LowerDensity μ) {A : Set Ω} (hA : MeasurableSet A) :
    let ρA : Set Ω :=
      {t : Ω | MeasureAlgebra.mk μ A hA ∈
        Classical.choose (exists_ultrafilter_of_lowerDensity θ t)}
    θ A ⊆ ρA ∧ ρA ⊆ (θ Aᶜ)ᶜ ∧ μ (ρA \ θ A) = 0 := by
  intro ρA
  have hsub₁ : θ A ⊆ ρA := fun t ht ↦
    (Classical.choose_spec (exists_ultrafilter_of_lowerDensity θ t)).1 hA ht
  have hsub₂ : ρA ⊆ (θ Aᶜ)ᶜ := by
    intro t ht htcompl
    have hspec := Classical.choose_spec (exists_ultrafilter_of_lowerDensity θ t)
    have hmemc : (MeasureAlgebra.mk μ A hA)ᶜ ∈
        Classical.choose (exists_ultrafilter_of_lowerDensity θ t) := by
      rw [← MeasureAlgebra.mk_compl μ hA]
      exact hspec.1 hA.compl htcompl
    exact (hspec.2.2.2 (MeasureAlgebra.mk μ A hA)).mp hmemc ht
  have hae_compl : ((θ Aᶜ)ᶜ : Set Ω) =ᵐ[μ] θ A :=
    ((θ.ae_eq hA.compl).compl.trans (by simp)).trans (θ.ae_eq hA).symm
  have hnull_diff : μ (ρA \ θ A) = 0 :=
    measure_mono_null (Set.sdiff_subset_sdiff_left hsub₂) (ae_subset.mp hae_compl.subset)
  exact ⟨hsub₁, hsub₂, hnull_diff⟩

/-- Ultrafilter extension of a lower density `θ` on a complete nonzero measure space `(Ω, μ)` to
a `MeasureLifting μ`, mapping non-measurable sets to `∅`. -/
noncomputable def MeasureLifting.ofLowerDensity {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [μ.IsComplete] [NeZero μ] (θ : LowerDensity μ) :
    MeasureLifting μ where
  toFun A :=
    @dite _ (MeasurableSet A) (Classical.propDecidable _)
      (fun hA ↦ {t : Ω | MeasureAlgebra.mk μ A hA ∈
        Classical.choose (exists_ultrafilter_of_lowerDensity θ t)})
      (fun _ ↦ ∅)
  measurableSet_apply' A hA := by
    classical
    simp only [hA, ↓reduceDIte]
    obtain ⟨hsub₁, _, hnull_diff⟩ := mem_ofLowerDensity_between θ hA
    rw [← Set.union_sdiff_cancel hsub₁]
    exact (θ.measurableSet_apply hA).union (measurableSet_of_null hnull_diff)
  ae_eq' A hA := by
    classical
    simp only [hA, ↓reduceDIte]
    obtain ⟨hsub₁, _, hnull_diff⟩ := mem_ofLowerDensity_between θ hA
    refine (measure_symmDiff_eq_zero_iff.mp ?_).trans (θ.ae_eq hA)
    rw [symmDiff_def, Set.sdiff_eq_empty.mpr hsub₁, Set.union_empty]
    exact hnull_diff
  eq_of_ae_eq' A B hA hB hab := by
    classical
    simp only [hA, hB, ↓reduceDIte]
    have hmk : MeasureAlgebra.mk μ A hA = MeasureAlgebra.mk μ B hB :=
      MeasureAlgebra.mk_eq_mk_iff.mpr (measure_symmDiff_eq_zero_iff.mpr hab)
    ext t
    simp only [Set.mem_ofPred_eq, hmk]
  apply_empty' := by
    classical
    simp only [MeasurableSet.empty, ↓reduceDIte, MeasureAlgebra.mk_empty]
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact (Classical.choose_spec (exists_ultrafilter_of_lowerDensity θ t)).2.1
  apply_univ' := by
    classical
    simp only [MeasurableSet.univ, ↓reduceDIte, MeasureAlgebra.mk_univ]
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact (Classical.choose (exists_ultrafilter_of_lowerDensity θ t)).top_mem
  apply_inter' A B hA hB := by
    classical
    simp only [hA, hB, hA.inter hB, ↓reduceDIte, MeasureAlgebra.mk_inter]
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact Order.PFilter.inf_mem_iff
  apply_union' A B hA hB := by
    classical
    simp only [hA, hB, hA.union hB, ↓reduceDIte, MeasureAlgebra.mk_union]
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    exact (Classical.choose_spec (exists_ultrafilter_of_lowerDensity θ t)).2.2.1 _ _

/-- `MeasureLifting.ofLowerDensity θ` maps non-measurable sets to `∅`. -/
@[simp]
theorem MeasureLifting.ofLowerDensity_of_not_measurableSet {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [μ.IsComplete] [NeZero μ] (θ : LowerDensity μ)
    {A : Set Ω} (hA : ¬ MeasurableSet A) :
    MeasureLifting.ofLowerDensity θ A = (∅ : Set Ω) := by
  classical
  change @dite (Set Ω) (MeasurableSet A) (Classical.propDecidable _) _ _ = ∅
  simp only [hA, ↓reduceDIte]

private lemma ofLowerDensity_apply_of_measurableSet {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [μ.IsComplete] [NeZero μ] (θ : LowerDensity μ)
    {A : Set Ω} (hA : MeasurableSet A) :
    MeasureLifting.ofLowerDensity θ A =
      {t : Ω | MeasureAlgebra.mk μ A hA ∈
        Classical.choose (exists_ultrafilter_of_lowerDensity θ t)} := by
  classical
  change @dite (Set Ω) (MeasurableSet A) (Classical.propDecidable _) _ _ = _
  simp only [hA, ↓reduceDIte]

/-- For every measurable set `A`, `θ A ⊆ MeasureLifting.ofLowerDensity θ A`. -/
theorem MeasureLifting.subset_ofLowerDensity {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [μ.IsComplete] [NeZero μ] (θ : LowerDensity μ)
    ⦃A : Set Ω⦄ (hA : MeasurableSet A) :
    θ A ⊆ MeasureLifting.ofLowerDensity θ A := by
  rw [ofLowerDensity_apply_of_measurableSet θ hA]
  exact (mem_ofLowerDensity_between θ hA).1

/-- For every measurable set `A`, `MeasureLifting.ofLowerDensity θ A ⊆ (θ Aᶜ)ᶜ`. -/
theorem MeasureLifting.ofLowerDensity_subset_compl {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [μ.IsComplete] [NeZero μ] (θ : LowerDensity μ)
    ⦃A : Set Ω⦄ (hA : MeasurableSet A) :
    MeasureLifting.ofLowerDensity θ A ⊆ (θ Aᶜ)ᶜ := by
  have hsub := MeasureLifting.subset_ofLowerDensity θ hA.compl
  rw [(MeasureLifting.ofLowerDensity θ).apply_compl hA] at hsub
  simpa using Set.compl_subset_compl.mpr hsub

/-- On any measurable set `A` where `θ` already commutes with complementation
(`θ Aᶜ = (θ A)ᶜ`), `MeasureLifting.ofLowerDensity θ A = θ A`. -/
theorem MeasureLifting.ofLowerDensity_eq_of_apply_compl {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [μ.IsComplete] [NeZero μ] (θ : LowerDensity μ)
    ⦃A : Set Ω⦄ (hA : MeasurableSet A) (hcompl : θ Aᶜ = (θ A)ᶜ) :
    MeasureLifting.ofLowerDensity θ A = θ A := by
  refine Set.Subset.antisymm ?_ (MeasureLifting.subset_ofLowerDensity θ hA)
  have hsub := MeasureLifting.ofLowerDensity_subset_compl θ hA
  rwa [hcompl, compl_compl] at hsub

/-- For any measure lifting `ρ`, `MeasureLifting.ofLowerDensity ρ.toLowerDensity` agrees with
`ρ` on every measurable set. -/
theorem MeasureLifting.ofLowerDensity_apply_self {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [μ.IsComplete] [NeZero μ] (ρ : MeasureLifting μ)
    ⦃A : Set Ω⦄ (hA : MeasurableSet A) :
    MeasureLifting.ofLowerDensity ρ.toLowerDensity A = ρ A :=
  MeasureLifting.ofLowerDensity_eq_of_apply_compl ρ.toLowerDensity hA (ρ.apply_compl hA)

/-- If a measure lifting `ρ` maps non-measurable sets to `∅`, then
`MeasureLifting.ofLowerDensity ρ.toLowerDensity = ρ`. -/
theorem MeasureLifting.ofLowerDensity_eq_self {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [μ.IsComplete] [NeZero μ] (ρ : MeasureLifting μ)
    (hnonmeas : ∀ ⦃A : Set Ω⦄, ¬ MeasurableSet A → ρ A = ∅) :
    MeasureLifting.ofLowerDensity ρ.toLowerDensity = ρ := by
  refine MeasureLifting.ext fun A ↦ ?_
  by_cases hA : MeasurableSet A
  · exact MeasureLifting.ofLowerDensity_apply_self ρ hA
  · rw [MeasureLifting.ofLowerDensity_of_not_measurableSet ρ.toLowerDensity hA, hnonmeas hA]

/-- On a discrete measurable space, `MeasureLifting.ofLowerDensity ρ.toLowerDensity = ρ` for every
measure lifting `ρ`. -/
theorem MeasureLifting.ofLowerDensity_eq_self_of_discrete {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete] [NeZero μ]
    (ρ : MeasureLifting μ) :
    MeasureLifting.ofLowerDensity ρ.toLowerDensity = ρ :=
  MeasureLifting.ofLowerDensity_eq_self ρ fun _ hA ↦
    absurd (.of_discrete : MeasurableSet _) hA

/-- Idempotence of `MeasureLifting.ofLowerDensity` on lower densities. -/
@[simp]
theorem MeasureLifting.ofLowerDensity_idem {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [μ.IsComplete] [NeZero μ] (θ : LowerDensity μ) :
    MeasureLifting.ofLowerDensity (MeasureLifting.ofLowerDensity θ).toLowerDensity =
      MeasureLifting.ofLowerDensity θ :=
  MeasureLifting.ofLowerDensity_eq_self (MeasureLifting.ofLowerDensity θ) fun _ hA ↦
    MeasureLifting.ofLowerDensity_of_not_measurableSet θ hA

end UltrafilterExtension

section WitnessesAndSharpness

/-- On a nonempty measurable space equipped with the zero measure, no lower density exists. -/
theorem isEmpty_lowerDensity_zero (Ω : Type*) [MeasurableSpace Ω] [Nonempty Ω] :
    IsEmpty (LowerDensity (0 : Measure Ω)) := by
  refine ⟨fun θ ↦ ?_⟩
  obtain ⟨t⟩ := ‹Nonempty Ω›
  have hae : (∅ : Set Ω) =ᵐ[(0 : Measure Ω)] Set.univ := by simp
  have heq : θ ∅ = θ Set.univ :=
    θ.eq_of_ae_eq MeasurableSet.empty MeasurableSet.univ hae
  rw [θ.apply_empty, θ.apply_univ] at heq
  exact absurd (heq ▸ Set.mem_univ t) (Set.notMem_empty t)

/-- On a nonempty measurable space equipped with the zero measure, no measure lifting exists,
demonstrating sharpness of `[NeZero μ]` in `MeasureLifting.ofLowerDensity`. -/
theorem isEmpty_measureLifting_zero (Ω : Type*) [MeasurableSpace Ω] [Nonempty Ω] :
    IsEmpty (MeasureLifting (0 : Measure Ω)) :=
  ⟨fun ρ ↦ (isEmpty_lowerDensity_zero Ω).false ρ.toLowerDensity⟩

/-- The sum of two Dirac point masses $\delta_0 + \delta_1$ on `Fin 3`. -/
@[expose] noncomputable def fin3TwoDirac : Measure (Fin 3) :=
  Measure.dirac (0 : Fin 3) + Measure.dirac 1

/-- Definitional unfolding of `PaperLib.MeasureTheory.fin3TwoDirac`. -/
theorem fin3TwoDirac_def :
    fin3TwoDirac = Measure.dirac (0 : Fin 3) + Measure.dirac 1 := rfl

instance instIsCompleteFin3TwoDirac : fin3TwoDirac.IsComplete :=
  ⟨fun _ _ ↦ .of_discrete⟩

instance instNeZeroFin3TwoDirac : NeZero fin3TwoDirac := by
  refine ⟨fun h ↦ ?_⟩
  have h0 : fin3TwoDirac {0} = 0 := by rw [h]; rfl
  rw [fin3TwoDirac_def, add_apply,
    Measure.dirac_apply_of_mem (Set.mem_singleton (0 : Fin 3))] at h0
  simp at h0

/-- Non-lifting lower density on `(Fin 3, fin3TwoDirac)` mapping `{0, 1}` to `Set.univ`
and singletons `{0}`, `{1}` to themselves. -/
@[expose] def LowerDensity.fin3Witness : LowerDensity fin3TwoDirac :=
  LowerDensity.diracAdd (by decide : (0 : Fin 3) ≠ 1)

/-- Definitional unfolding of `PaperLib.MeasureTheory.LowerDensity.fin3Witness`. -/
theorem LowerDensity.fin3Witness_def :
    LowerDensity.fin3Witness = LowerDensity.diracAdd (by decide : (0 : Fin 3) ≠ 1) := rfl

/-- Ultrafilter lifting extending `LowerDensity.fin3Witness` on `(Fin 3, fin3TwoDirac)`. -/
@[expose] noncomputable def MeasureLifting.fin3Witness : MeasureLifting fin3TwoDirac :=
  MeasureLifting.ofLowerDensity LowerDensity.fin3Witness

/-- Definitional unfolding of `PaperLib.MeasureTheory.MeasureLifting.fin3Witness`. -/
theorem MeasureLifting.fin3Witness_def :
    MeasureLifting.fin3Witness = MeasureLifting.ofLowerDensity LowerDensity.fin3Witness := rfl

/-- Pointwise inclusion `LowerDensity.fin3Witness A ⊆ MeasureLifting.fin3Witness A` on `Fin 3`. -/
theorem LowerDensity.fin3Witness_subset_measureLifting (A : Set (Fin 3)) :
    LowerDensity.fin3Witness A ⊆ MeasureLifting.fin3Witness A :=
  MeasureLifting.subset_ofLowerDensity LowerDensity.fin3Witness .of_discrete

/-- `MeasureLifting.fin3Witness` strictly extends `LowerDensity.fin3Witness`: their underlying
lower densities are distinct because `MeasureLifting.fin3Witness` preserves binary unions while
`LowerDensity.fin3Witness` does not. -/
theorem MeasureLifting.fin3Witness_toLowerDensity_ne :
    MeasureLifting.fin3Witness.toLowerDensity ≠ LowerDensity.fin3Witness := by
  intro h
  have hfun : ∀ A : Set (Fin 3), LowerDensity.fin3Witness A = MeasureLifting.fin3Witness A :=
    fun A ↦ (DFunLike.congr_fun h A).symm
  have hunion := MeasureLifting.fin3Witness.apply_union
    (.of_discrete : MeasurableSet ({0} : Set (Fin 3)))
    (.of_discrete : MeasurableSet ({1} : Set (Fin 3)))
  rw [← hfun ({0} ∪ {1}), ← hfun {0}, ← hfun {1}] at hunion
  exact LowerDensity.not_apply_union_diracAdd (by decide : (0 : Fin 3) ≠ 1)
    (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1) hunion

/-- `MeasureLifting.fin3Witness` and `LowerDensity.fin3Witness` differ as maps
`Set (Fin 3) → Set (Fin 3)`. -/
theorem MeasureLifting.coe_fin3Witness_ne :
    (MeasureLifting.fin3Witness : Set (Fin 3) → Set (Fin 3)) ≠ LowerDensity.fin3Witness := by
  intro h
  apply MeasureLifting.fin3Witness_toLowerDensity_ne
  refine LowerDensity.ext fun A ↦ ?_
  rw [MeasureLifting.coe_toLowerDensity]
  exact congrFun h A

end WitnessesAndSharpness

end PaperLib.MeasureTheory
