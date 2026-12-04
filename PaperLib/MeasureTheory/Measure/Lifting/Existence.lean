module

public import PaperLib.MeasureTheory.Measure.Lifting.Defs
public import Mathlib.MeasureTheory.Constructions.UnitInterval

import PaperLib.MeasureTheory.Measure.Lifting.Basic
import PaperLib.MeasureTheory.Measure.Lifting.MartingaleLimit
import PaperLib.MeasureTheory.Measure.Lifting.PartialLifting
import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-!
# Existence of Measure Liftings (Ionescu Tulcea's Theorem)

This module proves Ionescu Tulcea's Lifting Theorem
(`PaperLib.MeasureTheory.exists_measureLifting`): every complete, nonzero finite measure space
$(\Omega, m_0, \mu)$ admits a `MeasureLifting μ`, under standard Lean axioms. It also deduces
existence for the completion of any nonzero finite measure
(`PaperLib.MeasureTheory.exists_measureLifting_completion`) and provides a chosen lifting on
completed Lebesgue measure on the unit interval
(`PaperLib.MeasureTheory.exists_measureLifting_lebesgueUnitInterval`,
`PaperLib.MeasureTheory.MeasureLifting.lebesgueUnitInterval`).

## Main definitions

- `PaperLib.MeasureTheory.MeasureLifting.lebesgueUnitInterval`: a chosen measure lifting on
  completed Lebesgue measure on the unit interval `[0, 1]` (obtained via `Classical.choice`).

## Main results

- `PaperLib.MeasureTheory.exists_measureLifting`: Ionescu Tulcea's Lifting Theorem for complete
  nonzero finite measure spaces.
- `PaperLib.MeasureTheory.exists_measureLifting_completion`: existence of a measure lifting on the
  completion of any nonzero finite measure space.
- `PaperLib.MeasureTheory.exists_measureLifting_lebesgueUnitInterval`: existence of a measure
  lifting on completed Lebesgue measure on the unit interval `[0, 1]`.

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
open scoped ENNReal symmDiff Topology Cardinal Ordinal

namespace PaperLib.MeasureTheory

section Existence

universe u

private noncomputable def countableLimit {Ω : Type u} (m0 : MeasurableSpace Ω)
    (μ : @Measure Ω m0) (hfin : @IsFiniteMeasure Ω m0 μ)
    (hcomp : @Measure.IsComplete Ω m0 μ) (hne : @NeZero (@Measure Ω m0) _ μ)
    (o : Ordinal.{u}) (ho : Order.IsSuccLimit o) (hcof : o.cof ≤ ℵ₀)
    (f : ∀ ξ < o, PartialLifting m0 μ)
    (hf : ∀ ⦃ξ η : Ordinal.{u}⦄ (hξ : ξ < o) (hη : η < o), ξ ≤ η → f ξ hξ ≤ f η hη)
    (hnull : ∀ ξ (hξ : ξ < o), nullSigma m0 μ ≤ (f ξ hξ).ℱ) :
    {P : PartialLifting m0 μ // ∀ ξ (hξ : ξ < o), f ξ hξ ≤ P} := by
  classical
  have hcof_eq : o.cof = ℵ₀ :=
    le_antisymm hcof (Ordinal.aleph0_le_cof_iff.mpr (Ordinal.one_lt_cof_iff.mpr ho))
  have hord : o.cof.ord = ω := Cardinal.ord_eq_omega0.mpr hcof_eq
  let seq := (Ordinal.exists_isFundamentalSeq hord).choose
  have hseq := (Ordinal.exists_isFundamentalSeq hord).choose_spec
  let v : ℕ → Ordinal.{u} := fun n ↦ (seq ⟨(n : Ordinal), Ordinal.natCast_lt_omega0 n⟩).1
  have hv_lt : ∀ n : ℕ, v n < o := fun n ↦ (seq ⟨(n : Ordinal), Ordinal.natCast_lt_omega0 n⟩).2
  have hv_mono : Monotone v := fun m n hmn ↦ by
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact le_rfl
    · exact (hseq.strictMono (Subtype.mk_lt_mk.mpr (Nat.cast_lt.mpr hlt))).le
  have hv_cof : ∀ ξ < o, ∃ n : ℕ, ξ ≤ v n := by
    intro ξ hξ
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hseq.isCofinal_range ⟨ξ, hξ⟩
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp i.2
    have hin : i = ⟨(n : Ordinal), Ordinal.natCast_lt_omega0 n⟩ := Subtype.ext hn
    subst hin; exact ⟨n, hi⟩
  let ℱ_seq : ℕ → MeasurableSpace Ω := fun n ↦ (f (v n) (hv_lt n)).ℱ
  let ρ_seq : ℕ → Set Ω → Set Ω := fun n ↦ (f (v n) (hv_lt n)).ρ
  have hle : ∀ n, ℱ_seq n ≤ m0 := fun n ↦ (f (v n) (hv_lt n)).le
  let ℱ_lim : MeasurableSpace Ω := ⨆ n, ℱ_seq n
  let _ : MeasurableSpace Ω := ℱ_lim
  have hℱ_lim : ℱ_lim ≤ m0 := iSup_le hle
  have hnull_lim : nullSigma m0 μ ≤ ℱ_lim := (hnull (v 0) (hv_lt 0)).trans (le_iSup ℱ_seq 0)
  have hcomp_lim : (μ.trim hℱ_lim).IsComplete :=
    isComplete_trim_of_nullSigma_le m0 μ hcomp ℱ_lim hℱ_lim hnull_lim
  have hne_lim : NeZero (μ.trim hℱ_lim) := neZero_trim m0 μ hne ℱ_lim hℱ_lim
  have hρ_mono : ∀ m n, m ≤ n → ℱ_seq m ≤ ℱ_seq n ∧
      ∀ ⦃A : Set Ω⦄, MeasurableSet[ℱ_seq m] A → ρ_seq n A = ρ_seq m A :=
    fun m n hmn ↦ hf (hv_lt m) (hv_lt n) (hv_mono hmn)
  have hρ_meas : ∀ n ⦃A : Set Ω⦄, MeasurableSet[ℱ_seq n] A → MeasurableSet[ℱ_seq n] (ρ_seq n A) :=
    fun n A hA ↦ (f (v n) (hv_lt n)).measurableSet_apply hA
  have hρ_ae : ∀ n ⦃A : Set Ω⦄, MeasurableSet[ℱ_seq n] A → ∀ᵐ x ∂μ, x ∈ ρ_seq n A ↔ x ∈ A :=
    fun n A hA ↦ (f (v n) (hv_lt n)).ae_eq hA
  have hρ_eq : ∀ n ⦃A B : Set Ω⦄, MeasurableSet[ℱ_seq n] A → MeasurableSet[ℱ_seq n] B →
      (∀ᵐ x ∂μ, x ∈ A ↔ x ∈ B) → ρ_seq n A = ρ_seq n B :=
    fun n A B hA hB hab ↦ (f (v n) (hv_lt n)).eq_of_ae_eq hA hB hab
  have hρ_inter : ∀ n ⦃A B : Set Ω⦄, MeasurableSet[ℱ_seq n] A → MeasurableSet[ℱ_seq n] B →
      ρ_seq n (A ∩ B) = ρ_seq n A ∩ ρ_seq n B :=
    fun n A B hA hB ↦ (f (v n) (hv_lt n)).apply_inter hA hB
  let θ : LowerDensity (μ.trim hℱ_lim) :=
    LowerDensity.ofCountableLiftingChain m0 μ hfin ℱ_seq rfl hle ρ_seq hρ_meas hρ_ae hρ_eq
      hρ_inter (f (v 0) (hv_lt 0)).apply_empty (f (v 0) (hv_lt 0)).apply_univ hρ_mono
  let ρ_lift : MeasureLifting (μ.trim hℱ_lim) := MeasureLifting.ofLowerDensity θ
  have hθ_level : ∀ m ⦃F : Set Ω⦄, MeasurableSet[ℱ_seq m] F → θ F = ρ_seq m F :=
    fun m F hFm ↦ LowerDensity.ofCountableLiftingChain_apply_of_mem m0 μ hfin ℱ_seq rfl hle ρ_seq
      hρ_meas hρ_ae hρ_eq hρ_inter (f (v 0) (hv_lt 0)).apply_empty (f (v 0) (hv_lt 0)).apply_univ
      hρ_mono hFm
  refine
    ⟨{ ℱ := ℱ_lim
       le := hℱ_lim
       ρ := ρ_lift
       measurableSet_apply' := fun A hA ↦ ρ_lift.measurableSet_apply hA
       ae_eq' := fun A hA ↦ ae_of_ae_trim hℱ_lim (ρ_lift.ae_eq hA)
       eq_of_ae_eq' := fun A B hA hB hab ↦ by
         have hab_trim : (A : Set Ω) =ᵐ[μ.trim hℱ_lim] B := by
           refine measure_symmDiff_eq_zero_iff.mp ?_
           rw [trim_measurableSet_eq hℱ_lim (hA.symmDiff hB)]
           exact (measure_symmDiff_eq_zero_iff (μ := μ)).mpr hab
         exact ρ_lift.eq_of_ae_eq hA hB hab_trim
       apply_empty' := ρ_lift.apply_empty
       apply_univ' := ρ_lift.apply_univ
       apply_inter' := fun A B hA hB ↦ ρ_lift.apply_inter hA hB
       apply_union' := fun A B hA hB ↦ ρ_lift.apply_union hA hB
       apply_not_measurable' := fun A hA ↦
         MeasureLifting.ofLowerDensity_of_not_measurableSet θ hA },
      ?_⟩
  intro ξ hξ
  obtain ⟨m, hm⟩ := hv_cof ξ hξ
  have hξm := hf hξ (hv_lt m) hm
  refine ⟨hξm.1.trans (le_iSup ℱ_seq m), fun A hA ↦ ?_⟩
  have hAm : MeasurableSet[ℱ_seq m] A := hξm.1 A hA
  have hA_lim : MeasurableSet A := (le_iSup ℱ_seq m : ℱ_seq m ≤ ℱ_lim) A hAm
  have hcompl : θ Aᶜ = (θ A)ᶜ := by
    rw [hθ_level m hAm.compl, hθ_level m hAm]; dsimp only [ρ_seq]
    exact (f (v m) (hv_lt m)).apply_compl hAm
  have heq_lift : ρ_lift A = θ A :=
    MeasureLifting.ofLowerDensity_eq_of_apply_compl θ hA_lim hcompl
  change ρ_lift A = (f ξ hξ).ρ A
  rw [heq_lift, hθ_level m hAm]; dsimp only [ρ_seq]
  exact hξm.2 hA

private noncomputable def uncountableLimit {Ω : Type u} [m0 : MeasurableSpace Ω] {μ : Measure Ω}
    (o : Ordinal.{u}) (ho : Order.IsSuccLimit o) (hcof : ℵ₀ < o.cof)
    (f : ∀ ξ < o, PartialLifting m0 μ)
    (hf : ∀ ⦃ξ η : Ordinal.{u}⦄ (hξ : ξ < o) (hη : η < o), ξ ≤ η → f ξ hξ ≤ f η hη) :
    {P : PartialLifting m0 μ // ∀ ξ (hξ : ξ < o), f ξ hξ ≤ P} := by
  classical
  let ℱ_lim : MeasurableSpace Ω := ⨆ ξ : Set.Iio o, (f ξ.1 ξ.2).ℱ
  have hmem_iff : ∀ A : Set Ω,
      MeasurableSet[ℱ_lim] A ↔ ∃ ξ : Set.Iio o, MeasurableSet[(f ξ.1 ξ.2).ℱ] A := by
    intro A
    constructor
    · intro hA
      let 𝒮 : MeasurableSpace Ω :=
        { MeasurableSet' := fun S ↦ ∃ ξ : Set.Iio o, MeasurableSet[(f ξ.1 ξ.2).ℱ] S
          measurableSet_empty := ⟨⟨0, ho.pos⟩, @MeasurableSet.empty Ω (f 0 ho.pos).ℱ⟩
          measurableSet_compl := fun S ⟨ξ, hS⟩ ↦ ⟨ξ, hS.compl⟩
          measurableSet_iUnion := by
            intro g hg
            let ξseq : ℕ → Set.Iio o := fun n ↦ (hg n).choose
            let η : Ordinal.{u} := ⨆ n : ULift ℕ, (ξseq n.down).1
            have hη : η < o := by
              refine Ordinal.iSup_lt_of_lt_cof ?_ fun n ↦ (ξseq n.down).2
              simpa using hcof
            refine ⟨⟨η, hη⟩, @MeasurableSet.iUnion Ω ℕ (f η hη).ℱ _ g fun n ↦ ?_⟩
            exact (hf (ξseq n).2 hη
              (Ordinal.le_iSup (fun k : ULift ℕ ↦ (ξseq k.down).1) ⟨n⟩)).1 _ (hg n).choose_spec }
      exact (iSup_le (fun ξ S hS ↦ ⟨ξ, hS⟩) : ℱ_lim ≤ 𝒮) A hA
    · rintro ⟨ξ, hA⟩
      exact (le_iSup (fun ζ : Set.Iio o ↦ (f ζ.1 ζ.2).ℱ) ξ : (f ξ.1 ξ.2).ℱ ≤ ℱ_lim) A hA
  let ρ_lim : Set Ω → Set Ω := fun A ↦
    @dite _ (MeasurableSet[ℱ_lim] A) (Classical.propDecidable _)
      (fun hA ↦ let ξ := ((hmem_iff A).mp hA).choose; (f ξ.1 ξ.2).ρ A)
      (fun _ ↦ ∅)
  have hρ_spec : ∀ ⦃ξ : Ordinal.{u}⦄ (hξ : ξ < o) ⦃A : Set Ω⦄,
      MeasurableSet[(f ξ hξ).ℱ] A → ρ_lim A = (f ξ hξ).ρ A := by
    intro ξ hξ A hA
    have hA_lim : MeasurableSet[ℱ_lim] A := (hmem_iff A).mpr ⟨⟨ξ, hξ⟩, hA⟩
    dsimp only [ρ_lim]; rw [dite_eq_left hA_lim]
    set ζ := ((hmem_iff A).mp hA_lim).choose
    have hAζ : MeasurableSet[(f ζ.1 ζ.2).ℱ] A := ((hmem_iff A).mp hA_lim).choose_spec
    rcases le_total ξ ζ.1 with hle | hle
    · exact (hf hξ ζ.2 hle).2 hA
    · exact ((hf ζ.2 hξ hle).2 hAζ).symm
  have hpair : ∀ ⦃A B : Set Ω⦄, MeasurableSet[ℱ_lim] A → MeasurableSet[ℱ_lim] B →
      ∃ (η : Ordinal.{u}) (hη : η < o),
        MeasurableSet[(f η hη).ℱ] A ∧ MeasurableSet[(f η hη).ℱ] B := by
    intro A B hA hB
    obtain ⟨ξ₁, hA₁⟩ := (hmem_iff A).mp hA
    obtain ⟨ξ₂, hB₂⟩ := (hmem_iff B).mp hB
    exact ⟨max ξ₁.1 ξ₂.1, max_lt ξ₁.2 ξ₂.2, (hf ξ₁.2 _ (le_max_left _ _)).1 A hA₁,
      (hf ξ₂.2 _ (le_max_right _ _)).1 B hB₂⟩
  refine
    ⟨{ ℱ := ℱ_lim
       le := iSup_le fun ξ ↦ (f ξ.1 ξ.2).le
       ρ := ρ_lim
       measurableSet_apply' := fun A hA ↦ by
         obtain ⟨ξ, hAξ⟩ := (hmem_iff A).mp hA
         rw [hρ_spec ξ.2 hAξ]; exact (hmem_iff _).mpr ⟨ξ, (f ξ.1 ξ.2).measurableSet_apply hAξ⟩
       ae_eq' := fun A hA ↦ by
         obtain ⟨ξ, hAξ⟩ := (hmem_iff A).mp hA
         rw [hρ_spec ξ.2 hAξ]; exact (f ξ.1 ξ.2).ae_eq hAξ
       eq_of_ae_eq' := fun A B hA hB hab ↦ by
         obtain ⟨η, hη, hAη, hBη⟩ := hpair hA hB
         rw [hρ_spec hη hAη, hρ_spec hη hBη]; exact (f η hη).eq_of_ae_eq hAη hBη hab
       apply_empty' := by
         rw [hρ_spec ho.pos (@MeasurableSet.empty Ω (f 0 ho.pos).ℱ), (f 0 ho.pos).apply_empty]
       apply_univ' := by
         rw [hρ_spec ho.pos (@MeasurableSet.univ Ω (f 0 ho.pos).ℱ), (f 0 ho.pos).apply_univ]
       apply_inter' := fun A B hA hB ↦ by
         obtain ⟨η, hη, hAη, hBη⟩ := hpair hA hB
         rw [hρ_spec hη (hAη.inter hBη), hρ_spec hη hAη, hρ_spec hη hBη,
           (f η hη).apply_inter hAη hBη]
       apply_union' := fun A B hA hB ↦ by
         obtain ⟨η, hη, hAη, hBη⟩ := hpair hA hB
         rw [hρ_spec hη (hAη.union hBη), hρ_spec hη hAη, hρ_spec hη hBη,
           (f η hη).apply_union hAη hBη]
       apply_not_measurable' := fun A hA ↦ dite_eq_right hA },
      fun ξ hξ ↦ ⟨fun A hA ↦ (hmem_iff A).mpr ⟨⟨ξ, hξ⟩, hA⟩, fun A hA ↦ hρ_spec hξ hA⟩⟩

private def IsValidPrefix {Ω : Type u} [m0 : MeasurableSpace Ω] (μ : Measure Ω)
    (o : Ordinal.{u}) (f : ∀ ξ < o, PartialLifting m0 μ) : Prop :=
  (∀ ⦃ξ η : Ordinal.{u}⦄ (hξ : ξ < o) (hη : η < o), ξ ≤ η → f ξ hξ ≤ f η hη) ∧
    ∀ ξ (hξ : ξ < o), nullSigma m0 μ ≤ (f ξ hξ).ℱ

private noncomputable def limitStepOrBase {Ω : Type u} [m0 : MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] [μ.IsComplete] [NeZero μ]
    (o : Ordinal.{u}) (ho : Order.IsSuccLimit o) (f : ∀ ξ < o, PartialLifting m0 μ) :
    PartialLifting m0 μ := by
  classical
  exact if h : IsValidPrefix μ o f then
    if hcof : o.cof ≤ ℵ₀ then
      (countableLimit m0 μ ‹IsFiniteMeasure μ› ‹μ.IsComplete› ‹NeZero μ› o ho hcof f h.1 h.2).1
    else
      (uncountableLimit o ho (lt_of_not_ge hcof) f h.1).1
  else
    PartialLifting.nullBase μ

private lemma le_limitStepOrBase {Ω : Type u} [m0 : MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] [μ.IsComplete] [NeZero μ]
    (o : Ordinal.{u}) (ho : Order.IsSuccLimit o) (f : ∀ ξ < o, PartialLifting m0 μ)
    (hf : IsValidPrefix μ o f) :
    ∀ ξ (hξ : ξ < o), f ξ hξ ≤ limitStepOrBase μ o ho f := by
  classical
  change ∀ ξ (hξ : ξ < o), f ξ hξ ≤
    if h : IsValidPrefix μ o f then
      if hcof : o.cof ≤ ℵ₀ then
        (countableLimit m0 μ ‹IsFiniteMeasure μ› ‹μ.IsComplete› ‹NeZero μ› o ho hcof f h.1 h.2).1
      else
        (uncountableLimit o ho (lt_of_not_ge hcof) f h.1).1
    else
      PartialLifting.nullBase μ
  rw [dite_eq_left hf]
  by_cases hcof : o.cof ≤ ℵ₀
  · rw [dite_eq_left hcof]
    exact (countableLimit m0 μ ‹IsFiniteMeasure μ› ‹μ.IsComplete› ‹NeZero μ›
      o ho hcof f hf.1 hf.2).2
  · rw [dite_eq_right hcof]
    exact (uncountableLimit o ho (lt_of_not_ge hcof) f hf.1).2

/-- **Ionescu Tulcea's Lifting Theorem**: every complete, nonzero finite measure space
admits a `MeasureLifting`. -/
theorem exists_measureLifting {Ω : Type u} [m0 : MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] [μ.IsComplete] [NeZero μ] :
    Nonempty (MeasureLifting μ) := by
  let S : Type u := {A : Set Ω // MeasurableSet A}
  let κ : Ordinal.{u} := Ordinal.type (WellOrderingRel : S → S → Prop)
  let E : Ordinal.{u} → Set Ω := fun α ↦
    if hα : α < κ then (Ordinal.enum WellOrderingRel ⟨α, hα⟩).1 else ∅
  have hE : ∀ α : Ordinal.{u}, MeasurableSet (E α) := fun α ↦ by
    dsimp only [E]
    by_cases hα : α < κ
    · rw [dite_eq_left hα]; exact (Ordinal.enum WellOrderingRel ⟨α, hα⟩).2
    · rw [dite_eq_right hα]; exact MeasurableSet.empty
  let chain : Ordinal.{u} → PartialLifting m0 μ := fun o ↦
    Ordinal.limitRecOn o
      (PartialLifting.nullBase μ)
      (fun α P ↦ PartialLifting.extendStep P (E α) (hE α))
      (fun o ho f ↦ limitStepOrBase μ o ho f)
  have hchain_mono : ∀ o : Ordinal.{u},
      (∀ ξ ≤ o, chain ξ ≤ chain o) ∧ nullSigma m0 μ ≤ (chain o).ℱ := by
    intro o
    induction o using Ordinal.limitRecOn with
    | zero =>
      refine ⟨fun ξ hξ ↦ ?_, ?_⟩
      · obtain rfl : ξ = 0 := le_zero_iff.mp hξ; exact le_rfl
      · dsimp only [chain]; rw [Ordinal.limitRecOn_zero, PartialLifting.ℱ_nullBase]
    | add_one α ih =>
      have hstep : chain α ≤ chain (α + 1) := by
        dsimp only [chain]; rw [Ordinal.limitRecOn_add_one]
        exact PartialLifting.le_extendStep (chain α) (E α) (hE α)
      refine ⟨fun ξ hξ ↦ ?_, ih.2.trans hstep.1⟩
      rcases eq_or_lt_of_le hξ with rfl | hlt
      · exact le_rfl
      · exact (ih.1 ξ (Order.lt_succ_iff.mp hlt)).trans hstep
    | limit o ho ih =>
      have hpref : IsValidPrefix μ o (fun ξ _ ↦ chain ξ) :=
        ⟨fun ξ η _ hη hξη ↦ (ih η hη).1 ξ hξη, fun ξ hξ ↦ (ih ξ hξ).2⟩
      have hlim : ∀ ξ, ξ < o → chain ξ ≤ chain o := by
        intro ξ hξ
        have heq : chain o = limitStepOrBase μ o ho (fun ζ _ ↦ chain ζ) :=
          Ordinal.limitRecOn_limit o _ _ _ ho
        rw [heq]; exact le_limitStepOrBase μ o ho (fun ζ _ ↦ chain ζ) hpref ξ hξ
      refine ⟨fun ξ hξ ↦ ?_, ?_⟩
      · rcases eq_or_lt_of_le hξ with rfl | hlt
        · exact le_rfl
        · exact hlim ξ hlt
      · exact (ih 0 ho.pos).2.trans (hlim 0 ho.pos).1
  have hℱ_eq : (chain κ).ℱ = m0 := by
    refine le_antisymm (chain κ).le fun A hA ↦ ?_
    let a : S := ⟨A, hA⟩
    let α : Ordinal.{u} := Ordinal.typein WellOrderingRel a
    have hα : α < κ := Ordinal.typein_lt_type WellOrderingRel a
    have hEα : E α = A := by
      dsimp only [E]; rw [dite_eq_left hα]
      exact congrArg Subtype.val (Ordinal.enum_typein WellOrderingRel a)
    have hmeas_succ : MeasurableSet[(chain (α + 1)).ℱ] A := by
      rw [← hEα]
      have heq : chain (α + 1) = PartialLifting.extendStep (chain α) (E α) (hE α) := by
        dsimp only [chain]; exact Ordinal.limitRecOn_add_one α _ _ _
      rw [heq]; exact PartialLifting.measurableSet_extendStep (chain α) (E α) (hE α)
    have hle_κ : (chain (α + 1)).ℱ ≤ (chain κ).ℱ :=
      ((hchain_mono κ).1 (α + 1) (Order.succ_le_iff.mpr hα)).1
    exact hle_κ A hmeas_succ
  exact ⟨(chain κ).toMeasureLifting hℱ_eq⟩

/-- Every nonzero finite measure space admits a `MeasureLifting` on its
completion `Measure.completion μ`. -/
theorem exists_measureLifting_completion {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] [NeZero μ] :
    Nonempty (MeasureLifting μ.completion) := by
  have hfin : IsFiniteMeasure μ.completion := ⟨measure_lt_top μ Set.univ⟩
  have hne : NeZero μ.completion :=
    ⟨fun h ↦ NeZero.ne (μ Set.univ) (congrArg (fun ν : Measure (NullMeasurableSpace Ω μ) ↦
      ν Set.univ) h)⟩
  exact exists_measureLifting μ.completion

/-- Existence of a measure lifting on completed Lebesgue measure on the unit interval `[0, 1]`. -/
theorem exists_measureLifting_lebesgueUnitInterval :
    Nonempty (MeasureLifting (volume : Measure unitInterval).completion) :=
  exists_measureLifting_completion (volume : Measure unitInterval)

/-- A chosen measure lifting on completed Lebesgue measure on the unit interval `[0, 1]`,
obtained via `Classical.choice` from `exists_measureLifting_lebesgueUnitInterval`. -/
noncomputable def MeasureLifting.lebesgueUnitInterval :
    MeasureLifting (volume : Measure unitInterval).completion :=
  Classical.choice exists_measureLifting_lebesgueUnitInterval

end Existence

end PaperLib.MeasureTheory
