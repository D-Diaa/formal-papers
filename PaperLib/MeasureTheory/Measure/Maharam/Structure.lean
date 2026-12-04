module

public import PaperLib.MeasureTheory.Measure.Maharam.Basic

import PaperLib.MeasureTheory.Measure.Maharam.BernoulliExtension
import PaperLib.MeasureTheory.Measure.Maharam.ConditionalSplitting
import PaperLib.MeasureTheory.Measure.Maharam.CountableAtomless
import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Maharam's Structure Theorem for Homogeneous Probability Measure Algebras

Unconditional proof under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Dorothy Maharam's 1942 structure theorem for homogeneous probability measure algebras
(`PaperLib.MeasureTheory.Maharam.maharam_structure`), together with its cardinality-reindexed and
complete-invariant corollaries:

1. **Main theorem**:
   - `PaperLib.MeasureTheory.Maharam.maharam_structure`: every probability space `(X, μ)` whose
     measure algebra `MeasureAlgebra μ` is homogeneous admits an index type `Z` with
     `#Z = MeasureAlgebra.maharamType μ` and a valuation-preserving Boolean isomorphism
     `MeasureAlgebra.Iso μ (bernoulliProduct Z)`.
2. **Reindexing, complete-invariant, and Carathéodory corollaries**:
   - `PaperLib.MeasureTheory.Maharam.iso_bernoulliProduct_of_lift_card_eq` and
     `PaperLib.MeasureTheory.Maharam.iso_bernoulliProduct_of_card_eq`: realization over any
     prescribed index carrier `Z` (across arbitrary universes) whose cardinality matches
     `maharamType μ`.
   - `PaperLib.MeasureTheory.Maharam.nonempty_iso_iff_lift_maharamType_eq` and
     `PaperLib.MeasureTheory.Maharam.nonempty_iso_iff_maharamType_eq`: Maharam type is a complete
     measure algebra isomorphism invariant for homogeneous probability spaces.
   - `PaperLib.MeasureTheory.Maharam.iso_bernoulliProduct_nat_of_isAtomless`: Carathéodory's
     countable isomorphism theorem realizing every atomless probability space with
     `maharamType μ ≤ ℵ₀` on the fair coin-tossing space `(ℕ → Bool, bernoulliProduct ℕ)`.

For definitions, Fremlin's independent-family lower bound, the `maharamType μ = 0` base case,
countable Carathéodory refinement, and conditional Sierpiński splitting, see
`PaperLib.MeasureTheory.Measure.Maharam.Defs`, `Basic`, `BernoulliExtension`,
`CountableAtomless`, and `ConditionalSplitting`.

## Main declarations

- `PaperLib.MeasureTheory.Maharam.maharam_structure`
- `PaperLib.MeasureTheory.Maharam.iso_bernoulliProduct_of_lift_card_eq`
- `PaperLib.MeasureTheory.Maharam.iso_bernoulliProduct_of_card_eq`
- `PaperLib.MeasureTheory.Maharam.nonempty_iso_iff_lift_maharamType_eq`
- `PaperLib.MeasureTheory.Maharam.nonempty_iso_iff_maharamType_eq`
- `PaperLib.MeasureTheory.Maharam.iso_bernoulliProduct_nat_of_isAtomless`
-/

public section

open Cardinal
open scoped ENNReal
open _root_.MeasureTheory

universe u v

namespace PaperLib.MeasureTheory
namespace Maharam

/-! ### 1. Transfinite Exhaustion Helpers and Proof of Maharam's Structure Theorem -/

private lemma finset_inf_mem_sigmaSubalgebraGenerated' {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {S : Set (MeasureAlgebra μ)} {ι : Type*} (F : Finset ι)
    (g : ι → MeasureAlgebra μ)
    (hg : ∀ i ∈ F, g i ∈ MeasureAlgebra.sigmaSubalgebraGenerated S) :
    F.inf g ∈ MeasureAlgebra.sigmaSubalgebraGenerated S := by
  classical
  induction F using Finset.induction with
  | empty => simp [(MeasureAlgebra.sigmaSubalgebraGenerated S).top_mem]
  | insert i s his ih =>
    rw [Finset.inf_insert]
    exact (MeasureAlgebra.sigmaSubalgebraGenerated S).inf_mem
      (hg i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma maharam_structure_of_maharamType_eq_aleph0 {X : Type u} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [IsAtomless μ]
    (hcard : MeasureAlgebra.maharamType μ = ℵ₀) :
    ∃ Z : Type u, #Z = MeasureAlgebra.maharamType μ ∧
      Nonempty (MeasureAlgebra.Iso μ (bernoulliProduct Z)) := by
  obtain ⟨f, hf_indep, hf_gen⟩ :=
    exists_isIndepHalf_nat_of_isAtomless μ hcard.le
  obtain ⟨_, ⟨e⟩⟩ := iso_bernoulliProduct_of_isIndepHalf μ hf_indep hf_gen
  refine ⟨ULift.{u} ℕ, ?_, ⟨e.trans (bernoulliProductReindexIso Equiv.ulift.symm)⟩⟩
  rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0, hcard]

private lemma card_range_prev_lt {κ : Cardinal.{u}} (hgt : ℵ₀ < κ) (α : κ.ord.ToType)
    {β_ty : Type u} (g : {β : κ.ord.ToType // β < α} × ℕ → β_ty) :
    #(Set.range g) < κ := by
  refine Cardinal.mk_range_le.trans_lt ?_
  rw [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0]
  have hlt_ord : Ordinal.typein (α := κ.ord.ToType) (· < ·) α < κ.ord :=
    Ordinal.typein_lt_self α
  have hlt_card : #{β : κ.ord.ToType // β < α} < κ := by
    rw [← Ordinal.card_typein (r := (LT.lt : κ.ord.ToType → κ.ord.ToType → Prop)) α]
    exact Cardinal.lt_ord.mp hlt_ord
  exact Cardinal.mul_lt_of_lt hgt.le hlt_card hgt

private lemma maharam_structure_of_aleph0_lt_maharamType {X : Type u} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (hHom : MeasureAlgebra.IsHomogeneous μ)
    (hgt : ℵ₀ < MeasureAlgebra.maharamType μ) :
    ∃ Z : Type u, #Z = MeasureAlgebra.maharamType μ ∧
      Nonempty (MeasureAlgebra.Iso μ (bernoulliProduct Z)) := by
  classical
  let κ : Cardinal.{u} := MeasureAlgebra.maharamType μ
  have hinf : ℵ₀ ≤ κ := hgt.le
  obtain ⟨S₀, hS₀_gen, hS₀_card⟩ := MeasureAlgebra.exists_isSigmaGenerating_card_eq_maharamType μ
  let ι : Type u := κ.ord.ToType
  have hι_card : #ι = #S₀ := (Cardinal.mk_ord_toType κ).trans hS₀_card.symm
  obtain ⟨e⟩ := Cardinal.eq.mp hι_card
  let gen : ι → MeasureAlgebra μ := fun α ↦ (e α).1
  have hS₀_eq : Set.range gen = S₀ := by
    ext a
    refine ⟨?_, fun ha ↦ ⟨e.symm ⟨a, ha⟩, by simp [gen]⟩⟩
    rintro ⟨α, rfl⟩
    exact (e α).2
  let prevSet : ∀ (α : ι), (∀ β : ι, β < α → ℕ → MeasureAlgebra μ) → Set (MeasureAlgebra μ) :=
    fun α prev ↦ Set.range fun p : {β : ι // β < α} × ℕ ↦ prev p.1.1 p.1.2 p.2
  have hex_step : ∀ (α : ι) (prev : ∀ β : ι, β < α → ℕ → MeasureAlgebra μ),
      ∃ dα : ℕ → MeasureAlgebra μ,
        MeasureAlgebra.IsIndepHalf μ dα ∧
        (∀ k : ℕ, ∀ c ∈ MeasureAlgebra.sigmaSubalgebraGenerated
            (prevSet α prev ∪ dα '' {j | j < k}),
          (c ⊓ dα k).measure = (1 / 2 : ℝ≥0∞) * c.measure) ∧
        (∀ b ∈ MeasureAlgebra.sigmaSubalgebraGenerated (prevSet α prev),
          ∀ (F : Finset ℕ) (σ : ℕ → Bool),
            (b ⊓ F.inf fun i ↦ if σ i then dα i else (dα i)ᶜ).measure =
              (1 / 2 : ℝ≥0∞) ^ F.card * b.measure) ∧
        gen α ∈ MeasureAlgebra.sigmaSubalgebraGenerated (prevSet α prev ∪ Set.range dα) :=
    fun α prev ↦
      exists_seq_indepHalf_mem_sigmaSubalgebraGenerated hHom (prevSet α prev)
        (card_range_prev_lt hgt α _) (gen α)
  let step : ∀ (α : ι), (∀ β : ι, β < α → ℕ → MeasureAlgebra μ) → ℕ → MeasureAlgebra μ :=
    fun α prev ↦ Classical.choose (hex_step α prev)
  let d : ι → ℕ → MeasureAlgebra μ := wellFounded_lt.fix step
  have hd_eq : ∀ α : ι, d α = Classical.choose (hex_step α (fun β _ ↦ d β)) :=
    wellFounded_lt.fix_eq step
  let S_lt : ι → Set (MeasureAlgebra μ) := fun α ↦
    Set.range fun p : {β : ι // β < α} × ℕ ↦ d p.1.1 p.2
  have hS_lt_eq : ∀ α : ι, prevSet α (fun β _ ↦ d β) = S_lt α := fun _ ↦ rfl
  have hd_over : ∀ (α : ι) (b : MeasureAlgebra μ),
      b ∈ MeasureAlgebra.sigmaSubalgebraGenerated (S_lt α) →
      ∀ (F : Finset ℕ) (σ : ℕ → Bool),
        (b ⊓ F.inf fun i ↦ if σ i then d α i else (d α i)ᶜ).measure =
          (1 / 2 : ℝ≥0∞) ^ F.card * b.measure := fun α ↦ by
    have hspec := Classical.choose_spec (hex_step α (fun β _ ↦ d β))
    rw [← hd_eq α, hS_lt_eq α] at hspec
    exact hspec.2.2.1
  have hd_gen : ∀ α : ι,
      gen α ∈ MeasureAlgebra.sigmaSubalgebraGenerated (S_lt α ∪ Set.range (d α)) := fun α ↦ by
    have hspec := Classical.choose_spec (hex_step α (fun β _ ↦ d β))
    rw [← hd_eq α, hS_lt_eq α] at hspec
    exact hspec.2.2.2
  let f : ι × ℕ → MeasureAlgebra μ := fun p ↦ d p.1 p.2
  have hf_indep : MeasureAlgebra.IsIndepHalf μ f := by
    rw [MeasureAlgebra.isIndepHalf_iff]
    intro F σ
    induction hcard : F.card using Nat.strong_induction_on generalizing F with
    | ind n ih =>
      rcases F.eq_empty_or_nonempty with rfl | hF_ne
      · rw [← hcard]; simp
      · let I : Finset ι := F.image Prod.fst
        have hI_ne : I.Nonempty := hF_ne.image Prod.fst
        let α₀ : ι := I.max' hI_ne
        have hα₀_max : ∀ p ∈ F, p.1 ≤ α₀ := fun p hp ↦
          Finset.le_max' I p.1 (Finset.mem_image_of_mem Prod.fst hp)
        let F_lt : Finset (ι × ℕ) := F.filter fun p ↦ p.1 < α₀
        let F_eq : Finset (ι × ℕ) := F.filter fun p ↦ p.1 = α₀
        have hF_union : F = F_lt ∪ F_eq := by
          ext p
          simp only [Finset.mem_union, Finset.mem_filter, F_lt, F_eq]
          constructor
          · intro hp
            rcases lt_or_eq_of_le (hα₀_max p hp) with hlt | heq
            · exact Or.inl ⟨hp, hlt⟩
            · exact Or.inr ⟨hp, heq⟩
          · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
        have hF_disj : Disjoint F_lt F_eq := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          exact (Finset.mem_filter.mp hp1).2.ne (Finset.mem_filter.mp hp2).2
        have hF_card : F.card = F_lt.card + F_eq.card := by
          rw [hF_union, Finset.card_union_of_disjoint hF_disj]
        obtain ⟨p₀, hp₀_mem, hp₀_fst⟩ := Finset.mem_image.mp (Finset.max'_mem I hI_ne)
        have hF_eq_pos : 0 < F_eq.card :=
          Finset.card_pos.mpr ⟨p₀, Finset.mem_filter.mpr ⟨hp₀_mem, hp₀_fst⟩⟩
        have hF_lt_lt : F_lt.card < n := by omega
        let g : ι × ℕ → MeasureAlgebra μ := fun p ↦ if σ p then f p else (f p)ᶜ
        have hinf_lt : (F_lt.inf g).measure = (1 / 2 : ℝ≥0∞) ^ F_lt.card :=
          ih F_lt.card hF_lt_lt F_lt rfl
        have hb_mem : F_lt.inf g ∈ MeasureAlgebra.sigmaSubalgebraGenerated (S_lt α₀) := by
          refine finset_inf_mem_sigmaSubalgebraGenerated' F_lt g fun p hp ↦ ?_
          have hfp_mem : f p ∈ MeasureAlgebra.sigmaSubalgebraGenerated (S_lt α₀) :=
            MeasureAlgebra.subset_sigmaSubalgebraGenerated _
              ⟨(⟨p.1, (Finset.mem_filter.mp hp).2⟩, p.2), rfl⟩
          dsimp only [g]
          split_ifs
          · exact hfp_mem
          · exact (MeasureAlgebra.sigmaSubalgebraGenerated (S_lt α₀)).compl_mem hfp_mem
        let G : Finset ℕ := F_eq.image Prod.snd
        have hG_inj : Set.InjOn Prod.snd (F_eq : Set (ι × ℕ)) := fun p₁ hp₁ p₂ hp₂ h2 ↦ by
          have h1 : p₁.1 = p₂.1 :=
            (Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm
          exact Prod.ext h1 h2
        have hG_card : G.card = F_eq.card := Finset.card_image_of_injOn hG_inj
        let τ : ℕ → Bool := fun j ↦ σ (α₀, j)
        have hinf_eq : F_eq.inf g =
            G.inf fun j ↦ if τ j then d α₀ j else (d α₀ j)ᶜ := by
          refine le_antisymm (Finset.le_inf fun j hj ↦ ?_) (Finset.le_inf fun p hp ↦ ?_)
          · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
            have hp_fst : p.1 = α₀ := (Finset.mem_filter.mp hp).2
            have hpeq : p = (α₀, p.2) := Prod.ext hp_fst rfl
            calc F_eq.inf g ≤ g p := Finset.inf_le hp
              _ = if τ p.2 then d α₀ p.2 else (d α₀ p.2)ᶜ := by rw [hpeq]
          · have hp_fst : p.1 = α₀ := (Finset.mem_filter.mp hp).2
            have hpeq : p = (α₀, p.2) := Prod.ext hp_fst rfl
            have hjG : p.2 ∈ G := Finset.mem_image_of_mem Prod.snd hp
            calc (G.inf fun j ↦ if τ j then d α₀ j else (d α₀ j)ᶜ)
                ≤ if τ p.2 then d α₀ p.2 else (d α₀ p.2)ᶜ := Finset.inf_le hjG
              _ = g p := by rw [hpeq]
        have hF_inf : F.inf g = F_lt.inf g ⊓ F_eq.inf g := by
          rw [hF_union, Finset.inf_union]
        rw [hF_inf, hinf_eq, hd_over α₀ (F_lt.inf g) hb_mem G τ, hinf_lt, hG_card,
          ← hcard, hF_card, pow_add, mul_comm]
  have hf_gen : MeasureAlgebra.IsSigmaGenerating (Set.range f) := by
    rw [MeasureAlgebra.isSigmaGenerating_iff]
    refine top_unique ?_
    rw [← MeasureAlgebra.isSigmaGenerating_iff.mp hS₀_gen,
      MeasureAlgebra.sigmaSubalgebraGenerated_le_iff]
    intro a ha
    rw [← hS₀_eq] at ha
    obtain ⟨α, rfl⟩ := ha
    have hsub : S_lt α ∪ Set.range (d α) ⊆ Set.range f := by
      rintro y (⟨⟨⟨β, _⟩, j⟩, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨(β, j), rfl⟩
      · exact ⟨(α, j), rfl⟩
    exact MeasureAlgebra.sigmaSubalgebraGenerated_mono hsub (hd_gen α)
  obtain ⟨_, ⟨e_iso⟩⟩ := iso_bernoulliProduct_of_isIndepHalf μ hf_indep hf_gen
  refine ⟨ι × ℕ, ?_, ⟨e_iso⟩⟩
  rw [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0,
    Cardinal.mk_ord_toType, Cardinal.mul_aleph0_eq hinf]

/-- **Maharam's Structure Theorem** (D. Maharam, "On homogeneous measure algebras," *Proc. Nat.
Acad. Sci. U.S.A.* **28** (1942), 108–111, Theorem 2; D. H. Fremlin, *Measure Theory*, Vol. 3,
Torres Fremlin, 2004, Theorem 331I): every probability space `(X, μ)` whose measure algebra
`MeasureTheory.MeasureAlgebra μ` is homogeneous (`MeasureAlgebra.IsHomogeneous μ`) is isomorphic as
a measure algebra to the canonical fair Bernoulli product cube `(Z → Bool, bernoulliProduct Z)` for
an index type `Z : Type u` of cardinality `#Z = MeasureAlgebra.maharamType μ`. -/
theorem maharam_structure {X : Type u} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (hHom : MeasureAlgebra.IsHomogeneous μ) :
    ∃ Z : Type u, #Z = MeasureAlgebra.maharamType μ ∧
      Nonempty (MeasureAlgebra.Iso μ (bernoulliProduct Z)) := by
  rcases MeasureAlgebra.maharamType_eq_zero_or_aleph0_le_of_isHomogeneous hHom with h0 | hle
  · exact (maharam_structure_of_maharamType_eq_zero h0).2
  · have hpos : 0 < MeasureAlgebra.maharamType μ :=
      Cardinal.aleph0_pos.trans_le hle
    have : IsAtomless μ :=
      MeasureAlgebra.isAtomless_measure_of_isHomogeneous_of_maharamType_pos hHom hpos
    rcases lt_or_eq_of_le hle with hgt | heq
    · exact maharam_structure_of_aleph0_lt_maharamType μ hHom hgt
    · exact maharam_structure_of_maharamType_eq_aleph0 μ heq.symm

/-! ### 2. Ergonomic Reindexing, Complete Invariant, and Carathéodory Corollaries -/

/-- Universe-polymorphic prescribed-index form of Maharam's structure theorem: for any homogeneous
probability measure `μ` on `X : Type u` and any index type `Z : Type v` with lifted cardinality
equal to `MeasureAlgebra.maharamType μ`, `MeasureAlgebra μ` is isomorphic to
`MeasureAlgebra (bernoulliProduct Z)`. -/
theorem iso_bernoulliProduct_of_lift_card_eq {X : Type u} {Z : Type v} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (hHom : MeasureAlgebra.IsHomogeneous μ)
    (hcard : Cardinal.lift.{u} #Z = Cardinal.lift.{v} (MeasureAlgebra.maharamType μ)) :
    Nonempty (MeasureAlgebra.Iso μ (bernoulliProduct Z)) := by
  obtain ⟨Z₀, hZ₀_card, ⟨e₀⟩⟩ := maharam_structure μ hHom
  have hlift : Cardinal.lift.{v} #Z₀ = Cardinal.lift.{u} #Z :=
    (congrArg Cardinal.lift.{v} hZ₀_card).trans hcard.symm
  obtain ⟨eZ⟩ := Cardinal.lift_mk_eq'.mp hlift
  exact ⟨e₀.trans (bernoulliProductReindexIso eZ)⟩

/-- Same-universe prescribed-index form of Maharam's structure theorem: for any homogeneous
probability measure `μ` on `X : Type u` and any `Z : Type u` with
`#Z = MeasureAlgebra.maharamType μ`, `MeasureAlgebra μ` is isomorphic to
`MeasureAlgebra (bernoulliProduct Z)`. -/
theorem iso_bernoulliProduct_of_card_eq {X Z : Type u} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (hHom : MeasureAlgebra.IsHomogeneous μ)
    (hcard : #Z = MeasureAlgebra.maharamType μ) :
    Nonempty (MeasureAlgebra.Iso μ (bernoulliProduct Z)) :=
  iso_bernoulliProduct_of_lift_card_eq μ hHom (congrArg Cardinal.lift.{u} hcard)

/-- Universe-polymorphic complete isomorphism invariant for homogeneous probability measure
algebras: two homogeneous probability spaces `(X, μ)` and `(Y, ν)` have isomorphic measure algebras
if and only if their Maharam types coincide up to universe lift. -/
theorem nonempty_iso_iff_lift_maharamType_eq {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MeasureAlgebra.IsHomogeneous μ) (hν : MeasureAlgebra.IsHomogeneous ν) :
    Nonempty (MeasureAlgebra.Iso μ ν) ↔
      Cardinal.lift.{v} (MeasureAlgebra.maharamType μ) =
        Cardinal.lift.{u} (MeasureAlgebra.maharamType ν) := by
  refine ⟨fun ⟨e⟩ ↦ e.lift_maharamType_eq, fun hlift ↦ ?_⟩
  obtain ⟨Z, hZ_card, ⟨eμ⟩⟩ := maharam_structure μ hμ
  obtain ⟨eν⟩ := iso_bernoulliProduct_of_lift_card_eq (Z := Z) ν hν
    ((congrArg Cardinal.lift.{v} hZ_card).trans hlift)
  exact ⟨eμ.trans eν.symm⟩

/-- Same-universe complete isomorphism invariant for homogeneous probability measure algebras: two
homogeneous probability spaces `(X, μ)` and `(Y, ν)` in `Type u` have isomorphic measure algebras
if and only if `MeasureAlgebra.maharamType μ = MeasureAlgebra.maharamType ν`. -/
theorem nonempty_iso_iff_maharamType_eq {X Y : Type u}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MeasureAlgebra.IsHomogeneous μ) (hν : MeasureAlgebra.IsHomogeneous ν) :
    Nonempty (MeasureAlgebra.Iso μ ν) ↔
      MeasureAlgebra.maharamType μ = MeasureAlgebra.maharamType ν :=
  (nonempty_iso_iff_lift_maharamType_eq hμ hν).trans Cardinal.lift_inj

/-- **Carathéodory's Isomorphism Theorem**: every atomless probability space `(X, μ)` whose measure
algebra is countably $\sigma$-generated (`MeasureAlgebra.maharamType μ ≤ ℵ₀`) is measure-algebra
isomorphic to the countable fair Bernoulli cube `(ℕ → Bool, bernoulliProduct ℕ)`. -/
theorem iso_bernoulliProduct_nat_of_isAtomless {X : Type u} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [IsAtomless μ]
    (hle : MeasureAlgebra.maharamType μ ≤ ℵ₀) :
    Nonempty (MeasureAlgebra.Iso μ (bernoulliProduct ℕ)) := by
  rcases MeasureAlgebra.maharamType_eq_aleph0_and_isHomogeneous_of_isAtomless hle with
    ⟨hcard, hHom⟩
  refine iso_bernoulliProduct_of_lift_card_eq μ hHom ?_
  rw [Cardinal.mk_nat, Cardinal.lift_aleph0, hcard, Cardinal.lift_aleph0]

end Maharam
end PaperLib.MeasureTheory
