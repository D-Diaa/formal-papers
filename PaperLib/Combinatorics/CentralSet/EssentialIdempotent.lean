module

public import PaperLib.Combinatorics.IPSet.DeltaSet
public import PaperLib.Combinatorics.CentralSet.Basic
public import PaperLib.Combinatorics.Ramsey.PartitionRegular

import PaperLib.Order.Filter.LiminfLimsup
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Semigroup

/-!
# The Essential Ideal and Essential Idempotents in `Ultrafilter ℤ`

This module develops the closed two-sided essential ideal $\Delta^* \subseteq \beta\mathbb{Z}$
of ultrafilters whose members all have strictly positive upper Banach density, together with
essential idempotent ultrafilters and their application to partition regular single linear
equations over $\mathbb{Z}$ (under standard Lean axioms):

1. **One-dimensional upper Banach density calculus (`Int`)**: finite subadditivity
   `Int.upperBanachDensity_union_le`, translation invariance `Int.upperBanachDensity_vadd` and
   `Int.upperBanachDensity_sub_singleton`, and vanishing on `{0}`
   (`Int.upperBanachDensity_singleton_zero`).
2. **The essential ideal (`Ultrafilter.essentialIdeal`)**: definition of
   $\Delta^* = \{p \in \beta\mathbb{Z} \mid \forall A \in p,\, d^*(A) > 0\}$, topological
   closedness `Ultrafilter.isClosed_essentialIdeal`, two-sided ideal closure
   `Ultrafilter.isAddTwoSidedIdeal_essentialIdeal`, nonemptiness
   `Ultrafilter.essentialIdeal_nonempty`, and inclusion of the minimal kernel
   `Ultrafilter.addMinimalIdeal_subset_essentialIdeal`.
3. **Essential idempotents (`Ultrafilter.IsEssentialIdempotent`)**: minimal additive idempotents
   are essential (`Ultrafilter.IsEssentialIdempotent.of_isMinimalIdempotentElem`), every member of
   an essential idempotent contains a nonzero solution to any partition regular single linear
   equation over $\mathbb{Z}$
   (`Ultrafilter.IsEssentialIdempotent.exists_nonzero_singleEqMatrix_mem`), and there exists an
   essential idempotent outside the minimal kernel
   (`Ultrafilter.exists_not_isMinimalIdempotentElem_isEssentialIdempotent`).

## Main declarations

- `Int.upperBanachDensity_union_le`, `Int.upperBanachDensity_vadd`,
  `Int.upperBanachDensity_sub_singleton`, `Int.upperBanachDensity_singleton_zero`.
- `Ultrafilter.essentialIdeal`, `Ultrafilter.essentialIdeal_def`,
  `Ultrafilter.mem_essentialIdeal_iff`, `Ultrafilter.isClosed_essentialIdeal`,
  `Ultrafilter.isAddTwoSidedIdeal_essentialIdeal`, `Ultrafilter.essentialIdeal_nonempty`,
  `Ultrafilter.addMinimalIdeal_subset_essentialIdeal`.
- `Ultrafilter.IsEssentialIdempotent`, `Ultrafilter.isEssentialIdempotent_def`,
  `Ultrafilter.isEssentialIdempotent_iff`,
  `Ultrafilter.IsEssentialIdempotent.of_isMinimalIdempotentElem`,
  `Ultrafilter.IsEssentialIdempotent.exists_nonzero_singleEqMatrix_mem`,
  `Ultrafilter.exists_not_isMinimalIdempotentElem_isEssentialIdempotent`.
-/

public section

open Filter Topology
open scoped Finset Pointwise PaperLib.UltrafilterSemigroup

/-! ### 1. One-Dimensional Upper Banach Density Calculus -/

namespace Int

private lemma piSet_one_union (A B : Set ℤ) :
    Dynamics.piSet 1 (A ∪ B) = Dynamics.piSet 1 A ∪ Dynamics.piSet 1 B := by
  ext x
  simp only [Dynamics.mem_piSet_iff, Set.mem_union]
  constructor
  · intro h
    rcases h 0 with hA | hB
    · exact Or.inl fun i ↦ (Fin.eq_zero i) ▸ hA
    · exact Or.inr fun i ↦ (Fin.eq_zero i) ▸ hB
  · rintro (hA | hB) i
    · exact Or.inl (hA i)
    · exact Or.inr (hB i)

private lemma piSet_one_vadd (A : Set ℤ) (b : ℤ) :
    Dynamics.piSet 1 (b +ᵥ A) = (fun _ : Fin 1 ↦ b) +ᵥ Dynamics.piSet 1 A := by
  ext x
  simp only [Dynamics.mem_piSet_iff, Set.mem_vadd_set, vadd_eq_add]
  constructor
  · intro h
    obtain ⟨a, ha, hax⟩ := h 0
    refine ⟨fun _ ↦ a, fun _ ↦ ha, funext fun i ↦ ?_⟩
    rw [Fin.eq_zero i]
    exact hax
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨y i, hy i, rfl⟩

private lemma piSet_one_sub_singleton (A : Set ℤ) (b : ℤ) :
    Dynamics.piSet 1 (A - {b}) = Dynamics.piSet 1 A - {fun _ : Fin 1 ↦ b} := by
  ext x
  simp only [Dynamics.mem_piSet_iff, Set.mem_sub, Set.mem_singleton_iff]
  constructor
  · intro h
    obtain ⟨a, ha, c, hc, hsub⟩ := h 0
    rw [hc] at hsub
    refine ⟨fun _ ↦ a, fun _ ↦ ha, fun _ ↦ b, rfl, funext fun i ↦ ?_⟩
    rw [Fin.eq_zero i]
    exact hsub
  · rintro ⟨y, hy, _, rfl, rfl⟩ i
    exact ⟨y i, hy i, b, rfl, rfl⟩

private lemma piSet_one_singleton_zero :
    Dynamics.piSet 1 ({(0 : ℤ)} : Set ℤ) = {(0 : Fin 1 → ℤ)} := by
  ext x
  simp only [Dynamics.mem_piSet_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ funext h, fun h i ↦ congrFun h i⟩

private lemma cubeDensity_piSet_one_union_le (A B : Set ℤ) (n : ℕ) (a : Fin 1 → ℤ) :
    Dynamics.cubeDensity (Dynamics.piSet 1 (A ∪ B)) n a ≤
      Dynamics.cubeDensity (Dynamics.piSet 1 A) n a +
        Dynamics.cubeDensity (Dynamics.piSet 1 B) n a := by
  classical
  rw [Dynamics.cubeDensity_def, Dynamics.cubeDensity_def, Dynamics.cubeDensity_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub :
      (Dynamics.cubeWindow 1 n).filter (fun x ↦ x + a ∈ Dynamics.piSet 1 (A ∪ B)) ⊆
        (Dynamics.cubeWindow 1 n).filter (fun x ↦ x + a ∈ Dynamics.piSet 1 A) ∪
          (Dynamics.cubeWindow 1 n).filter (fun x ↦ x + a ∈ Dynamics.piSet 1 B) := by
    intro x hx
    rw [Finset.mem_filter, piSet_one_union, Set.mem_union] at hx
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hx.2 with hA | hB
    · exact Or.inl ⟨hx.1, hA⟩
    · exact Or.inr ⟨hx.1, hB⟩
  have hcard :
      ((Dynamics.cubeWindow 1 n).filter (fun x ↦ x + a ∈ Dynamics.piSet 1 (A ∪ B))).card ≤
        ((Dynamics.cubeWindow 1 n).filter (fun x ↦ x + a ∈ Dynamics.piSet 1 A)).card +
          ((Dynamics.cubeWindow 1 n).filter (fun x ↦ x + a ∈ Dynamics.piSet 1 B)).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  exact_mod_cast hcard

/-- Finite subadditivity of one-dimensional upper Banach density on `ℤ`:
`Int.upperBanachDensity (A ∪ B) ≤ Int.upperBanachDensity A + Int.upperBanachDensity B`. -/
theorem upperBanachDensity_union_le (A B : Set ℤ) :
    Int.upperBanachDensity (A ∪ B) ≤ Int.upperBanachDensity A + Int.upperBanachDensity B := by
  rw [Int.upperBanachDensity_def, Int.upperBanachDensity_def, Int.upperBanachDensity_def,
    Dynamics.upperBanachDensityZN_le_iff]
  intro a
  have hIccA : ∀ᶠ n : ℕ in atTop,
      Dynamics.cubeDensity (Dynamics.piSet 1 A) n (a n) ∈ Set.Icc (0 : ℝ) 1 :=
    Eventually.of_forall fun n ↦ ⟨Dynamics.cubeDensity_nonneg _ _ _,
      Dynamics.cubeDensity_le_one _ _ _⟩
  have hIccB : ∀ᶠ n : ℕ in atTop,
      Dynamics.cubeDensity (Dynamics.piSet 1 B) n (a n) ∈ Set.Icc (0 : ℝ) 1 :=
    Eventually.of_forall fun n ↦ ⟨Dynamics.cubeDensity_nonneg _ _ _,
      Dynamics.cubeDensity_le_one _ _ _⟩
  have hIccAB : ∀ᶠ n : ℕ in atTop,
      Dynamics.cubeDensity (Dynamics.piSet 1 (A ∪ B)) n (a n) ∈ Set.Icc (0 : ℝ) 1 :=
    Eventually.of_forall fun n ↦ ⟨Dynamics.cubeDensity_nonneg _ _ _,
      Dynamics.cubeDensity_le_one _ _ _⟩
  have hIccSum : ∀ᶠ n : ℕ in atTop,
      Dynamics.cubeDensity (Dynamics.piSet 1 A) n (a n) +
        Dynamics.cubeDensity (Dynamics.piSet 1 B) n (a n) ∈ Set.Icc (0 : ℝ) 2 :=
    Eventually.of_forall fun n ↦
      ⟨add_nonneg (Dynamics.cubeDensity_nonneg _ _ _) (Dynamics.cubeDensity_nonneg _ _ _),
        by linarith [Dynamics.cubeDensity_le_one (Dynamics.piSet 1 A) n (a n),
          Dynamics.cubeDensity_le_one (Dynamics.piSet 1 B) n (a n)]⟩
  have hle_ev : (fun n ↦ Dynamics.cubeDensity (Dynamics.piSet 1 (A ∪ B)) n (a n)) ≤ᶠ[atTop]
      (fun n ↦ Dynamics.cubeDensity (Dynamics.piSet 1 A) n (a n) +
        Dynamics.cubeDensity (Dynamics.piSet 1 B) n (a n)) :=
    Eventually.of_forall fun n ↦ cubeDensity_piSet_one_union_le A B n (a n)
  calc
    Dynamics.seqUpperDensity (Dynamics.piSet 1 (A ∪ B)) a
        = limsup (fun n ↦ Dynamics.cubeDensity (Dynamics.piSet 1 (A ∪ B)) n (a n)) atTop :=
          Dynamics.seqUpperDensity_def _ _
    _ ≤ limsup (fun n ↦ Dynamics.cubeDensity (Dynamics.piSet 1 A) n (a n) +
          Dynamics.cubeDensity (Dynamics.piSet 1 B) n (a n)) atTop :=
          Filter.limsup_le_limsup_of_eventually_le_of_mem_Icc hIccAB hIccSum hle_ev
    _ ≤ Dynamics.seqUpperDensity (Dynamics.piSet 1 A) a +
          Dynamics.seqUpperDensity (Dynamics.piSet 1 B) a :=
          Filter.limsup_add_le_of_eventually_mem_Icc hIccA hIccB
    _ ≤ Dynamics.upperBanachDensityZN (Dynamics.piSet 1 A) +
          Dynamics.upperBanachDensityZN (Dynamics.piSet 1 B) :=
          add_le_add (Dynamics.seqUpperDensity_le_upperBanachDensityZN _ _)
            (Dynamics.seqUpperDensity_le_upperBanachDensityZN _ _)

/-- Translation invariance of one-dimensional upper Banach density on `ℤ`:
`Int.upperBanachDensity (b +ᵥ A) = Int.upperBanachDensity A`. -/
theorem upperBanachDensity_vadd (A : Set ℤ) (b : ℤ) :
    Int.upperBanachDensity (b +ᵥ A) = Int.upperBanachDensity A := by
  rw [Int.upperBanachDensity_def, Int.upperBanachDensity_def, piSet_one_vadd,
    Dynamics.upperBanachDensityZN_vadd]

/-- Difference-translation invariance of one-dimensional upper Banach density on `ℤ`:
`Int.upperBanachDensity (A - {b}) = Int.upperBanachDensity A`. -/
theorem upperBanachDensity_sub_singleton (A : Set ℤ) (b : ℤ) :
    Int.upperBanachDensity (A - {b}) = Int.upperBanachDensity A := by
  rw [Int.upperBanachDensity_def, Int.upperBanachDensity_def, piSet_one_sub_singleton,
    Dynamics.upperBanachDensityZN_sub_singleton]

/-- The singleton `{0} : Set ℤ` has one-dimensional upper Banach density `0`. -/
theorem upperBanachDensity_singleton_zero :
    Int.upperBanachDensity ({0} : Set ℤ) = 0 := by
  rw [Int.upperBanachDensity_def, piSet_one_singleton_zero]
  exact Dynamics.upperBanachDensityZN_singleton_zero one_pos

end Int

/-! ### 2. The Essential Ideal in `Ultrafilter ℤ` -/

namespace Ultrafilter

/-- The *essential ideal* `Δ* ⊆ βℤ` of ultrafilters on `ℤ` all of whose members have strictly
positive one-dimensional upper Banach density. -/
def essentialIdeal : Set (Ultrafilter ℤ) :=
  {p : Ultrafilter ℤ | ∀ A ∈ p, 0 < Int.upperBanachDensity A}

/-- Definitional equality for `Ultrafilter.essentialIdeal`. -/
theorem essentialIdeal_def :
    essentialIdeal = {p : Ultrafilter ℤ | ∀ A ∈ p, 0 < Int.upperBanachDensity A} := by rfl

/-- Membership characterization for `Ultrafilter.essentialIdeal`. -/
@[simp, grind =]
theorem mem_essentialIdeal_iff {p : Ultrafilter ℤ} :
    p ∈ essentialIdeal ↔ ∀ A ∈ p, 0 < Int.upperBanachDensity A := by rfl

/-- The essential ideal `Ultrafilter.essentialIdeal` is closed in `Ultrafilter ℤ`. -/
theorem isClosed_essentialIdeal : IsClosed essentialIdeal := by
  have hcompl : essentialIdealᶜ =
      ⋃ (A : Set ℤ) (_ : Int.upperBanachDensity A = 0), {p : Ultrafilter ℤ | A ∈ p} := by
    ext p
    simp only [Set.mem_compl_iff, mem_essentialIdeal_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
      not_forall]
    constructor
    · rintro ⟨A, hAp, hnot⟩
      have hle : Int.upperBanachDensity A ≤ 0 := not_lt.mp hnot
      exact ⟨A, le_antisymm hle (Int.upperBanachDensity_nonneg A), hAp⟩
    · rintro ⟨A, hzero, hAp⟩
      exact ⟨A, hAp, by rw [hzero]; exact lt_irrefl 0⟩
  rw [← isOpen_compl_iff, hcompl]
  exact isOpen_iUnion fun A ↦ isOpen_iUnion fun _ ↦ ultrafilter_isOpen_basic A

private lemma upperBanachDensity_le_of_mem_leftAddPreimageSet {s : Ultrafilter ℤ} {A : Set ℤ} :
    Int.upperBanachDensity {z : ℤ | Set.leftAddPreimageSet z A ∈ s} ≤
      Int.upperBanachDensity A := by
  classical
  let E : Set ℤ := {z : ℤ | Set.leftAddPreimageSet z A ∈ s}
  rw [Int.upperBanachDensity_def, Int.upperBanachDensity_def,
    Dynamics.upperBanachDensityZN_le_iff]
  intro a
  have hstep : ∀ n : ℕ, ∃ w : ℤ,
      ∀ u ∈ (Dynamics.cubeWindow 1 n).filter (fun x ↦ x + a n ∈ Dynamics.piSet 1 E),
        u 0 + a n 0 + w ∈ A := by
    intro n
    let W := (Dynamics.cubeWindow 1 n).filter (fun x ↦ x + a n ∈ Dynamics.piSet 1 E)
    have hmem : (⋂ u ∈ W, Set.leftAddPreimageSet (u 0 + a n 0) A) ∈ s := by
      refine (Filter.biInter_finset_mem W).mpr fun u hu ↦ ?_
      rw [Finset.mem_filter] at hu
      exact hu.2 0
    obtain ⟨w, hw⟩ := Ultrafilter.nonempty_of_mem hmem
    rw [Set.mem_iInter₂] at hw
    exact ⟨w, fun u hu ↦ Set.mem_leftAddPreimageSet_iff.mp (hw u hu)⟩
  choose w hw using hstep
  let b : ℕ → Fin 1 → ℤ := fun n _ ↦ a n 0 + w n
  have hcube : ∀ n : ℕ,
      Dynamics.cubeDensity (Dynamics.piSet 1 E) n (a n) ≤
        Dynamics.cubeDensity (Dynamics.piSet 1 A) n (b n) := by
    intro n
    rw [Dynamics.cubeDensity_def, Dynamics.cubeDensity_def]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine Nat.cast_le.mpr (Finset.card_le_card fun u hu ↦ ?_)
    have hu_cw : u ∈ Dynamics.cubeWindow 1 n := (Finset.mem_filter.mp hu).1
    refine Finset.mem_filter.mpr ⟨hu_cw, Dynamics.mem_piSet_iff.mpr fun i ↦ ?_⟩
    rw [Pi.add_apply, Fin.eq_zero i]
    dsimp only [b]
    rw [← add_assoc]
    exact hw n u hu
  have hlimsup :
      Dynamics.seqUpperDensity (Dynamics.piSet 1 E) a ≤
        Dynamics.seqUpperDensity (Dynamics.piSet 1 A) b := by
    rw [Dynamics.seqUpperDensity_def, Dynamics.seqUpperDensity_def]
    exact Filter.limsup_le_limsup (Eventually.of_forall hcube)
      (Dynamics.isCoboundedUnder_cubeDensity _ _) (Dynamics.isBoundedUnder_cubeDensity _ _)
  exact hlimsup.trans (Dynamics.seqUpperDensity_le_upperBanachDensityZN _ b)

/-- The essential ideal `Ultrafilter.essentialIdeal` is an additive two-sided ideal of
`Ultrafilter ℤ`. -/
theorem isAddTwoSidedIdeal_essentialIdeal :
    AddSemigroup.IsTwoSidedIdeal essentialIdeal := by
  rw [AddSemigroup.isTwoSidedIdeal_iff]
  refine ⟨fun s x hx ↦ ?_, fun x s hx ↦ ?_⟩
  · rw [mem_essentialIdeal_iff] at hx ⊢
    intro A hA
    rw [mem_add_iff_leftAddPreimageSet] at hA
    obtain ⟨z, hz⟩ := Ultrafilter.nonempty_of_mem hA
    have hpos : 0 < Int.upperBanachDensity (Set.leftAddPreimageSet z A) := hx _ hz
    rwa [Set.leftAddPreimageSet_eq_neg_vadd, Int.upperBanachDensity_vadd] at hpos
  · rw [mem_essentialIdeal_iff] at hx ⊢
    intro A hA
    rw [mem_add_iff_leftAddPreimageSet] at hA
    exact lt_of_lt_of_le (hx _ hA) upperBanachDensity_le_of_mem_leftAddPreimageSet

private lemma upperBanachDensity_biUnion_compl_eq_zero (T : Finset (Set ℤ))
    (hT : ∀ A ∈ T, Int.upperBanachDensity Aᶜ = 0) :
    Int.upperBanachDensity (⋃ A ∈ T, Aᶜ) = 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert A S hAS ih =>
    have hS : Int.upperBanachDensity (⋃ B ∈ S, Bᶜ) = 0 :=
      ih fun B hB ↦ hT B (Finset.mem_insert_of_mem hB)
    have hA : Int.upperBanachDensity Aᶜ = 0 := hT A (Finset.mem_insert_self A S)
    have heq : (⋃ B ∈ insert A S, Bᶜ) = Aᶜ ∪ (⋃ B ∈ S, Bᶜ) := by
      ext z
      simp only [Set.mem_iUnion, Finset.mem_insert, exists_prop, Set.mem_union, Set.mem_compl_iff]
      constructor
      · rintro ⟨B, rfl | hBS, hz⟩
        · exact Or.inl hz
        · exact Or.inr ⟨B, hBS, hz⟩
      · rintro (hz | ⟨B, hBS, hz⟩)
        · exact ⟨A, Or.inl rfl, hz⟩
        · exact ⟨B, Or.inr hBS, hz⟩
    rw [heq]
    refine le_antisymm ?_ (Int.upperBanachDensity_nonneg _)
    calc
      Int.upperBanachDensity (Aᶜ ∪ ⋃ B ∈ S, Bᶜ)
          ≤ Int.upperBanachDensity Aᶜ + Int.upperBanachDensity (⋃ B ∈ S, Bᶜ) :=
            Int.upperBanachDensity_union_le _ _
      _ = 0 := by rw [hA, hS, add_zero]

private lemma exists_mem_essentialIdeal_of_upperBanachDensity_pos {E : Set ℤ}
    (hE : 0 < Int.upperBanachDensity E) :
    ∃ p : Ultrafilter ℤ, p ∈ essentialIdeal ∧ E ∈ p := by
  classical
  let ℱ : Set (Set ℤ) := insert E {A : Set ℤ | Int.upperBanachDensity Aᶜ = 0}
  have hfip : ∀ T : Finset (Set ℤ),
      (T : Set (Set ℤ)) ⊆ ℱ → (⋂₀ (T : Set (Set ℤ))).Nonempty := by
    intro T hT
    let T₀ : Finset (Set ℤ) := T.erase E
    have hT₀ : ∀ A ∈ T₀, Int.upperBanachDensity Aᶜ = 0 := by
      intro A hA
      have hmem : A ∈ ℱ := hT (Finset.mem_of_mem_erase hA)
      rcases Set.mem_insert_iff.mp hmem with rfl | hzero
      · exact False.elim ((Finset.ne_of_mem_erase hA) rfl)
      · exact hzero
    let U₀ : Set ℤ := ⋃ A ∈ T₀, Aᶜ
    have hU₀ : Int.upperBanachDensity U₀ = 0 :=
      upperBanachDensity_biUnion_compl_eq_zero T₀ hT₀
    have hsub : E ⊆ (E ∩ U₀ᶜ) ∪ U₀ := fun z hz ↦ by
      by_cases hzU : z ∈ U₀
      · exact Or.inr hzU
      · exact Or.inl ⟨hz, hzU⟩
    have hpos : 0 < Int.upperBanachDensity (E ∩ U₀ᶜ) := by
      have hle : Int.upperBanachDensity E ≤
          Int.upperBanachDensity (E ∩ U₀ᶜ) + Int.upperBanachDensity U₀ :=
        (Int.upperBanachDensity_mono hsub).trans (Int.upperBanachDensity_union_le _ _)
      rw [hU₀, add_zero] at hle
      exact lt_of_lt_of_le hE hle
    obtain ⟨z, hzE, hzU₀⟩ := Int.nonempty_of_upperBanachDensity_pos hpos
    refine ⟨z, Set.mem_sInter.mpr fun A hAT ↦ ?_⟩
    by_cases hAE : A = E
    · exact hAE ▸ hzE
    · have hAT₀ : A ∈ T₀ := Finset.mem_erase.mpr ⟨hAE, hAT⟩
      by_contra hzA
      exact hzU₀ (Set.mem_iUnion₂.mpr ⟨A, hAT₀, hzA⟩)
  obtain ⟨p, hp⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty ℱ hfip
  refine ⟨p, mem_essentialIdeal_iff.mpr fun A hAp ↦ ?_, hp (Set.mem_insert E _)⟩
  by_contra hnot
  have hzero : Int.upperBanachDensity A = 0 :=
    le_antisymm (not_lt.mp hnot) (Int.upperBanachDensity_nonneg A)
  have hAcℱ : Aᶜ ∈ ℱ := Set.mem_insert_of_mem E (by simpa [compl_compl] using hzero)
  exact (Ultrafilter.compl_mem_iff_notMem.mp (hp hAcℱ)) hAp

/-- The essential ideal `Ultrafilter.essentialIdeal` is nonempty. -/
theorem essentialIdeal_nonempty : essentialIdeal.Nonempty := by
  have huniv : 0 < Int.upperBanachDensity (Set.univ : Set ℤ) := by
    rw [Int.upperBanachDensity_univ]; exact one_pos
  obtain ⟨p, hp, _⟩ := exists_mem_essentialIdeal_of_upperBanachDensity_pos huniv
  exact ⟨p, hp⟩

/-- The additive minimal kernel `AddSemigroup.minimalIdeal (Ultrafilter ℤ)` is contained in
`Ultrafilter.essentialIdeal`. -/
theorem addMinimalIdeal_subset_essentialIdeal :
    AddSemigroup.minimalIdeal (Ultrafilter ℤ) ⊆ essentialIdeal :=
  AddSemigroup.minimalIdeal_subset_of_isTwoSidedIdeal isAddTwoSidedIdeal_essentialIdeal
    essentialIdeal_nonempty

/-! ### 3. Essential Idempotents and Partition Regular Linear Equations -/

/-- An ultrafilter `U : Ultrafilter ℤ` is an *essential idempotent* if it is additively idempotent
(`U + U = U`) and belongs to `Ultrafilter.essentialIdeal`. -/
def IsEssentialIdempotent (U : Ultrafilter ℤ) : Prop :=
  U + U = U ∧ U ∈ essentialIdeal

/-- Definitional equality for `Ultrafilter.IsEssentialIdempotent`. -/
theorem isEssentialIdempotent_def (U : Ultrafilter ℤ) :
    IsEssentialIdempotent U = (U + U = U ∧ U ∈ essentialIdeal) := by rfl

/-- Unfolding equivalence for `Ultrafilter.IsEssentialIdempotent`. -/
@[simp, grind =]
theorem isEssentialIdempotent_iff {U : Ultrafilter ℤ} :
    IsEssentialIdempotent U ↔ U + U = U ∧ U ∈ essentialIdeal := by rfl

/-- Every minimal additive idempotent of `Ultrafilter ℤ` is an essential idempotent. -/
theorem IsEssentialIdempotent.of_isMinimalIdempotentElem {U : Ultrafilter ℤ}
    (hU : AddSemigroup.IsMinimalIdempotentElem U) : U.IsEssentialIdempotent := by
  obtain ⟨hU_min, hUU⟩ := AddSemigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal.mp hU
  exact isEssentialIdempotent_iff.mpr ⟨hUU, addMinimalIdeal_subset_essentialIdeal hU_min⟩

private lemma isIPStar_preimage_mul_int {E : Set ℤ} (hE : E.IsIPStar) (k : ℤ) :
    ({d : ℤ | k * d ∈ E}).IsIPStar := by
  rw [Set.isIPStar_iff]
  rintro B ⟨z, hz⟩
  let mulK : ℤ →ₙ+ ℤ := ⟨fun d ↦ k * d, fun a b ↦ mul_add k a b⟩
  let B' : Set ℤ := {w : ℤ | Hindman.FS (z.map mulK) w}
  have hB' : B'.IsIPSet := ⟨z.map mulK, fun _ hs ↦ hs⟩
  obtain ⟨w, hwE, hwFS⟩ := hE hB'
  rw [Set.mem_ofPred_eq, Hindman.fs_iff_exists_finsetSum] at hwFS
  obtain ⟨H, hH_ne, hsum⟩ := hwFS
  let d : ℤ := ∑ t ∈ H, z.get t
  have hkd : k * d = w := by
    dsimp only [d]
    rw [Finset.mul_sum]
    exact hsum
  have hdB : d ∈ B := hz d (Hindman.fs_iff_exists_finsetSum.mpr ⟨H, hH_ne, rfl⟩)
  exact ⟨d, by simp [Set.mem_ofPred_eq, hkd, hwE], hdB⟩

private lemma multiples_mem_of_isIdempotentElem {U : Ultrafilter ℤ} (hUU : U + U = U)
    {q : ℤ} (hq : q ≠ 0) : {z : ℤ | q ∣ z} ∈ U := by
  let q₀ : ℕ := q.natAbs
  have hq₀_pos : 0 < q₀ := Int.natAbs_pos.mpr hq
  have _ : NeZero q₀ := ⟨Nat.ne_of_gt hq₀_pos⟩
  let _ : TopologicalSpace (ZMod q₀) := ⊥
  have _ : DiscreteTopology (ZMod q₀) := ⟨rfl⟩
  have _ : IsRightTopologicalSemigroup (Multiplicative (ZMod q₀)) :=
    ⟨fun _ ↦ continuous_of_discreteTopology⟩
  let f : ℤ →ₙ+ ZMod q₀ := ⟨fun z ↦ (z : ZMod q₀), fun a b ↦ Int.cast_add a b⟩
  have hf_tc : ∀ s : ℤ,
      Multiplicative.ofAdd (f s) ∈ topologicalCentre (Multiplicative (ZMod q₀)) :=
    fun _ ↦ _root_.mem_topologicalCentre_iff.mpr continuous_of_discreteTopology
  have hext : Ultrafilter.extend f U + Ultrafilter.extend f U = Ultrafilter.extend f U := by
    rw [← Ultrafilter.extend_add_of_mem_topologicalCentre f hf_tc U U, hUU]
  have hext0 : Ultrafilter.extend f U = 0 := add_left_cancel (hext.trans (add_zero _).symm)
  have hle : (↑(U.map f) : Filter (ZMod q₀)) ≤ pure 0 := by
    simpa [nhds_discrete] using ultrafilter_extend_eq_iff.mp hext0
  have hpre : f ⁻¹' {(0 : ZMod q₀)} ∈ U := Filter.le_pure_iff.mp hle
  refine Filter.mem_of_superset hpre fun z hz ↦ ?_
  simp only [Set.mem_preimage, Set.mem_singleton_iff, f] at hz
  exact Int.natAbs_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd z q₀).mp hz)

/-- Every set belonging to an essential idempotent ultrafilter `U : Ultrafilter ℤ` contains a
solution `x : n → ℤ` with all entries nonzero to any partition regular single homogeneous linear
equation `∑ j : n, c j * x j = 0` with nonzero integer coefficients. -/
theorem IsEssentialIdempotent.exists_nonzero_singleEqMatrix_mem {n : Type*} [Fintype n]
    [Nonempty n] {c : n → ℤ} (hc : ∀ j : n, c j ≠ 0)
    (hpr : (Matrix.singleEqMatrix c).IsPartitionRegular) {U : Ultrafilter ℤ}
    (hU : U.IsEssentialIdempotent) {A : Set ℤ} (hA : A ∈ U) :
    ∃ x : n → ℤ, (∀ j : n, x j ∈ A ∧ x j ≠ 0) ∧ ∑ j : n, c j * x j = 0 := by
  classical
  obtain ⟨hUU, hU_ess⟩ := isEssentialIdempotent_iff.mp hU
  obtain ⟨J, ⟨j_star, hj_star⟩, hJ_sum⟩ :=
    (Matrix.isPartitionRegular_singleEqMatrix_iff_exists_sum_eq_zero hc).mp hpr
  have h0_notMem : ({(0 : ℤ)} : Set ℤ) ∉ U := by
    intro h0
    have hpos := mem_essentialIdeal_iff.mp hU_ess _ h0
    rw [Int.upperBanachDensity_singleton_zero] at hpos
    exact lt_irrefl 0 hpos
  have hcompl0 : ({(0 : ℤ)} : Set ℤ)ᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr h0_notMem
  let S : ℤ := ∑ j ∈ Jᶜ, c j
  by_cases hS : S = 0
  · have hA0 : A ∩ ({(0 : ℤ)} : Set ℤ)ᶜ ∈ U := Filter.inter_mem hA hcompl0
    obtain ⟨a, haA, ha0⟩ :=
      Int.nonempty_of_upperBanachDensity_pos (mem_essentialIdeal_iff.mp hU_ess _ hA0)
    refine ⟨fun _ ↦ a, fun _ ↦ ⟨haA, ha0⟩, ?_⟩
    rw [← Finset.sum_mul, ← Finset.sum_add_sum_compl J, hJ_sum, show ∑ j ∈ Jᶜ, c j = 0 from hS,
      add_zero, zero_mul]
  · let q : ℤ := c j_star
    have hq : q ≠ 0 := hc j_star
    have hDq : {z : ℤ | q ∣ z} ∈ U := multiples_mem_of_isIdempotentElem hUU hq
    let A₁ : Set ℤ := A ∩ {z : ℤ | q ∣ z} ∩ ({(0 : ℤ)} : Set ℤ)ᶜ
    have hA₁ : A₁ ∈ U := Filter.inter_mem (Filter.inter_mem hA hDq) hcompl0
    obtain ⟨y, hy⟩ := Hindman.exists_FS_of_large U hUU A₁ hA₁
    let y' : Stream' ℤ := fun t ↦ y.get t / q
    have hy'_mul : ∀ t : ℕ, q * y'.get t = y.get t := fun t ↦
      Int.mul_ediv_cancel' (hy (y.get t) (Hindman.FS.singleton y t)).1.2
    let mulQ : ℤ →ₙ+ ℤ := ⟨fun d ↦ q * d, fun a b ↦ mul_add q a b⟩
    have hmap_eq : y'.map mulQ = y := by
      funext t
      exact hy'_mul t
    let B : Set ℤ := {d : ℤ | q * d ∈ A₁}
    have hB_ip : B.IsIPSet := by
      refine ⟨y', fun d hd ↦ ?_⟩
      have hfs : Hindman.FS y (q * d) := by
        rw [← hmap_eq]
        exact Hindman.FS.map mulQ hd
      exact hy (q * d) hfs
    have hdiff_star : (A₁ - A₁).IsIPStar :=
      Int.isIPStar_sub_self_of_upperBanachDensity_pos (mem_essentialIdeal_iff.mp hU_ess _ hA₁)
    have hpre_star : ({d : ℤ | (-S) * d ∈ A₁ - A₁}).IsIPStar :=
      isIPStar_preimage_mul_int hdiff_star (-S)
    obtain ⟨d, hd_sub, hdB⟩ := hpre_star hB_ip
    obtain ⟨e₁, he₁, e₂, he₂, hed⟩ := Set.mem_sub.mp hd_sub
    let x : n → ℤ := fun j ↦ if j = j_star then e₁ else if j ∈ J then e₂ else q * d
    refine ⟨x, fun j ↦ ?_, ?_⟩
    · dsimp only [x]
      split_ifs
      · exact ⟨he₁.1.1, he₁.2⟩
      · exact ⟨he₂.1.1, he₂.2⟩
      · exact ⟨hdB.1.1, hdB.2⟩
    · rw [← Finset.sum_add_sum_compl J]
      have hsum_Jc : ∑ j ∈ Jᶜ, c j * x j = S * (q * d) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_not_J : j ∉ J := Finset.mem_compl.mp hj
        have hj_ne_star : j ≠ j_star := fun h ↦ hj_not_J (h ▸ hj_star)
        simp only [x, hj_ne_star, hj_not_J, ↓reduceIte]
      have hsum_J : ∑ j ∈ J, c j * x j = q * (e₁ - e₂) := by
        rw [← Finset.insert_erase hj_star, Finset.sum_insert (Finset.notMem_erase j_star J)]
        have hxj_star : x j_star = e₁ := by simp [x]
        have herase : ∑ j ∈ J.erase j_star, c j * x j =
            (∑ j ∈ J.erase j_star, c j) * e₂ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          obtain ⟨hj_ne, hj_in⟩ := Finset.mem_erase.mp hj
          simp only [x, hj_ne, hj_in, ↓reduceIte]
        have hsum_erase : ∑ j ∈ J.erase j_star, c j = -q := by
          have hsplit := Finset.add_sum_erase J c hj_star
          rw [hJ_sum] at hsplit
          exact eq_neg_of_add_eq_zero_right hsplit
        rw [hxj_star, herase, hsum_erase]
        change q * e₁ + (-q) * e₂ = q * (e₁ - e₂)
        ring
      rw [hsum_J, hsum_Jc, hed]
      ring

/-! ### 4. Separating Essential Idempotents from Minimal Idempotents -/

private def blockStart : ℕ → ℕ
  | 0 => 0
  | j + 1 => blockStart j + (j + 2)

private lemma blockStart_succ (j : ℕ) : blockStart (j + 1) = blockStart j + (j + 2) := rfl

private lemma blockStart_strictMono : StrictMono blockStart :=
  strictMono_nat_of_lt_succ fun j ↦ by rw [blockStart_succ]; omega

private lemma blockStart_mono : Monotone blockStart := blockStart_strictMono.monotone

private lemma le_blockStart (j : ℕ) : j ≤ blockStart j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [blockStart_succ]; omega

private lemma two_mul_le_blockStart (j : ℕ) : 2 * j ≤ blockStart j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [blockStart_succ]; omega

private def blockDigit (j n : ℕ) : ℕ :=
  (n / 2 ^ blockStart j) % 2 ^ (j + 2)

private def essentialNonminimalSet (m : ℕ) : Set ℤ :=
  {z : ℤ | ∃ n : ℕ, 0 < n ∧ z = (n : ℤ) ∧ 2 ^ blockStart m ∣ n ∧
    ∀ j ≥ m, blockDigit j n ≠ 2 ^ (j + 2) - 1}

private lemma essentialNonminimalSet_antitone_succ (m : ℕ) :
    essentialNonminimalSet (m + 1) ⊆ essentialNonminimalSet m := by
  rintro z ⟨n, hn_pos, rfl, hdvd, hblk⟩
  refine ⟨n, hn_pos, rfl, (Nat.pow_dvd_pow 2 (blockStart_mono (Nat.le_succ m))).trans hdvd,
    fun j hj ↦ ?_⟩
  rcases eq_or_lt_of_le hj with rfl | hgt
  · obtain ⟨q, hq⟩ := hdvd
    rw [blockStart_succ, pow_add] at hq
    have hdiv : n / 2 ^ blockStart m = 2 ^ (m + 2) * q := by
      rw [hq, mul_assoc, Nat.mul_div_right _ (pow_pos (by omega) _)]
    dsimp only [blockDigit]
    rw [hdiv, Nat.mul_mod_right]
    have hpow : 4 ≤ 2 ^ (m + 2) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · exact hblk j hgt

private lemma blockDigit_add_of_lt {j k n r : ℕ} (hjk : j < k) (hr : 2 ^ blockStart k ∣ r) :
    blockDigit j (n + r) = blockDigit j n := by
  have hle : blockStart (j + 1) ≤ blockStart k := blockStart_mono hjk
  obtain ⟨q, hq⟩ := (Nat.pow_dvd_pow 2 hle).trans hr
  rw [blockStart_succ, pow_add] at hq
  have hr_eq : r = 2 ^ blockStart j * (2 ^ (j + 2) * q) := by rw [hq, mul_assoc]
  dsimp only [blockDigit]
  rw [hr_eq, Nat.add_mul_div_left _ _ (pow_pos (by omega) _), Nat.add_mul_mod_self_left]

private lemma blockDigit_add_of_le {j k n r : ℕ} (hkj : k ≤ j)
    (hn : n < 2 ^ blockStart k) (hr : 2 ^ blockStart k ∣ r) :
    blockDigit j (n + r) = blockDigit j r := by
  have hpow_dvd : 2 ^ blockStart k ∣ 2 ^ blockStart j :=
    Nat.pow_dvd_pow 2 (blockStart_mono hkj)
  obtain ⟨v, hv⟩ := Nat.pow_dvd_pow 2 (blockStart_mono hkj)
  have hdvd_mod : 2 ^ blockStart k ∣ r % 2 ^ blockStart j := by
    have hmod_eq : r % 2 ^ blockStart j = r - 2 ^ blockStart j * (r / 2 ^ blockStart j) := by
      rw [Nat.mod_eq_sub_div_mul, mul_comm]
    rw [hmod_eq]
    exact Nat.dvd_sub hr (dvd_mul_of_dvd_left hpow_dvd _)
  obtain ⟨u, hu⟩ := hdvd_mod
  have hlt_mod : r % 2 ^ blockStart j < 2 ^ blockStart j :=
    Nat.mod_lt r (pow_pos (by omega) _)
  have huv : u < v := by
    rw [hu, hv] at hlt_mod
    exact Nat.lt_of_mul_lt_mul_left hlt_mod
  have hsmall : n + r % 2 ^ blockStart j < 2 ^ blockStart j := by
    calc n + r % 2 ^ blockStart j
        < 2 ^ blockStart k + 2 ^ blockStart k * u := by rw [hu]; omega
      _ = 2 ^ blockStart k * (u + 1) := by ring
      _ ≤ 2 ^ blockStart k * v := Nat.mul_le_mul_left _ huv
      _ = 2 ^ blockStart j := hv.symm
  have hsplit : n + r =
      (n + r % 2 ^ blockStart j) + 2 ^ blockStart j * (r / 2 ^ blockStart j) := by
    have hdiv := Nat.mod_add_div r (2 ^ blockStart j)
    omega
  dsimp only [blockDigit]
  rw [hsplit, Nat.add_mul_div_left _ _ (pow_pos (by omega) _), Nat.div_eq_of_lt hsmall, zero_add]

private lemma exists_essentialNonminimalSet_add_subset (m : ℕ) {z : ℤ}
    (hz : z ∈ essentialNonminimalSet m) :
    ∃ k : ℕ, ∀ w ∈ essentialNonminimalSet k, z + w ∈ essentialNonminimalSet m := by
  rcases hz with ⟨n, hn_pos, rfl, hdvd, hblk⟩
  let k : ℕ := max (m + 1) n
  have hmk : m < k := lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_left _ _)
  have hnk : n < 2 ^ blockStart k := by
    have h1 : n ≤ k := le_max_right _ _
    have h2 : k < 2 ^ k := Nat.lt_two_pow_self
    have h3 : 2 ^ k ≤ 2 ^ blockStart k := Nat.pow_le_pow_right (by omega) (le_blockStart k)
    omega
  refine ⟨k, fun w hw ↦ ?_⟩
  rcases hw with ⟨r, hr_pos, rfl, hrdvd, hrblk⟩
  refine ⟨n + r, Nat.add_pos_left hn_pos r, by push_cast; rfl, ?_, fun j hj ↦ ?_⟩
  · exact Nat.dvd_add hdvd ((Nat.pow_dvd_pow 2 (blockStart_mono hmk.le)).trans hrdvd)
  · rcases lt_or_ge j k with hjk | hkj
    · rw [blockDigit_add_of_lt hjk hrdvd]
      exact hblk j hj
    · rw [blockDigit_add_of_le hkj hnk hrdvd]
      exact hrblk j hkj

private lemma pow_sub_add_sum_range (b K : ℕ) (hb : b + 1 ≤ K) :
    2 ^ (K - (b + 1)) + ∑ j ∈ Finset.range b, 2 ^ (K - (j + 2)) = 2 ^ (K - 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hb1 : b + 1 ≤ K := Nat.le_of_succ_le hb
    rw [Finset.sum_range_succ]
    have hpow : 2 ^ (K - (b + 2)) + 2 ^ (K - (b + 2)) = 2 ^ (K - (b + 1)) := by
      have hexp : K - (b + 1) = (K - (b + 2)) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    calc 2 ^ (K - (b + 2)) + (∑ j ∈ Finset.range b, 2 ^ (K - (j + 2)) + 2 ^ (K - (b + 2)))
        = (2 ^ (K - (b + 2)) + 2 ^ (K - (b + 2))) + ∑ j ∈ Finset.range b, 2 ^ (K - (j + 2)) := by
          ring
      _ = 2 ^ (K - (b + 1)) + ∑ j ∈ Finset.range b, 2 ^ (K - (j + 2)) := by rw [hpow]
      _ = 2 ^ (K - 1) := ih hb1

private lemma card_bad_blockDigit_le {m N j : ℕ} (hmj : m ≤ j) (hjN : j < N) :
    ((Finset.range (2 ^ (blockStart N - blockStart m))).filter
      (fun t ↦ blockDigit j (2 ^ blockStart m * t) = 2 ^ (j + 2) - 1)).card ≤
      2 ^ (blockStart N - blockStart m - (j + 2)) := by
  let K : ℕ := blockStart N - blockStart m
  let d₁ : ℕ := blockStart j - blockStart m
  let d₂ : ℕ := blockStart N - blockStart (j + 1)
  have hm_le_j : blockStart m ≤ blockStart j := blockStart_mono hmj
  have hj1_le_N : blockStart (j + 1) ≤ blockStart N := blockStart_mono hjN
  have hK_split : K = d₁ + (j + 2) + d₂ := by
    have h1 : blockStart j = blockStart m + d₁ := (Nat.add_sub_of_le hm_le_j).symm
    have h2 : blockStart N = blockStart (j + 1) + d₂ := (Nat.add_sub_of_le hj1_le_N).symm
    have hs : blockStart (j + 1) = blockStart j + (j + 2) := blockStart_succ j
    dsimp only [K]
    omega
  have hd_eq : d₁ + d₂ = K - (j + 2) := by omega
  let Bad : Finset ℕ := (Finset.range (2 ^ K)).filter
    (fun t ↦ blockDigit j (2 ^ blockStart m * t) = 2 ^ (j + 2) - 1)
  let φ : ℕ → ℕ × ℕ := fun t ↦ (t % 2 ^ d₁, t / 2 ^ (d₁ + (j + 2)))
  have hcard : Bad.card ≤ (Finset.range (2 ^ d₁) ×ˢ Finset.range (2 ^ d₂)).card := by
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro t ht
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      refine ⟨Nat.mod_lt t (pow_pos (by omega) _), ?_⟩
      apply Nat.div_lt_of_lt_mul
      have hM : 2 ^ K = 2 ^ (d₁ + (j + 2)) * 2 ^ d₂ := by rw [hK_split, pow_add]
      rw [← hM]
      exact ht.1
    · intro t₁ ht₁ t₂ ht₂ heq
      have hdecomp : ∀ t ∈ Bad,
          t = t % 2 ^ d₁ + 2 ^ d₁ * (2 ^ (j + 2) - 1) +
            2 ^ (d₁ + (j + 2)) * (t / 2 ^ (d₁ + (j + 2))) := by
        intro t ht
        have hblk : blockDigit j (2 ^ blockStart m * t) = 2 ^ (j + 2) - 1 :=
          (Finset.mem_filter.mp ht).2
        have hpow_j : 2 ^ blockStart j = 2 ^ blockStart m * 2 ^ d₁ := by
          rw [← pow_add, show blockStart m + d₁ = blockStart j by omega]
        have hq : (2 ^ blockStart m * t) / 2 ^ blockStart j = t / 2 ^ d₁ := by
          rw [hpow_j, Nat.mul_div_mul_left _ _ (pow_pos (by omega) _)]
        have hq_mod : (t / 2 ^ d₁) % 2 ^ (j + 2) = 2 ^ (j + 2) - 1 := by
          dsimp only [blockDigit] at hblk
          rwa [hq] at hblk
        have ht1 : t = t % 2 ^ d₁ + 2 ^ d₁ * (t / 2 ^ d₁) := (Nat.mod_add_div t (2 ^ d₁)).symm
        have ht2 : t / 2 ^ d₁ =
            (t / 2 ^ d₁) % 2 ^ (j + 2) + 2 ^ (j + 2) * ((t / 2 ^ d₁) / 2 ^ (j + 2)) :=
          (Nat.mod_add_div _ _).symm
        have hdiv : (t / 2 ^ d₁) / 2 ^ (j + 2) = t / 2 ^ (d₁ + (j + 2)) := by
          rw [Nat.div_div_eq_div_mul, ← pow_add]
        calc t = t % 2 ^ d₁ + 2 ^ d₁ * (t / 2 ^ d₁) := ht1
          _ = t % 2 ^ d₁ + 2 ^ d₁ *
                ((2 ^ (j + 2) - 1) + 2 ^ (j + 2) * (t / 2 ^ (d₁ + (j + 2)))) := by
              rw [ht2, hq_mod, hdiv]
          _ = t % 2 ^ d₁ + 2 ^ d₁ * (2 ^ (j + 2) - 1) +
                2 ^ (d₁ + (j + 2)) * (t / 2 ^ (d₁ + (j + 2))) := by
              rw [mul_add, ← mul_assoc, ← pow_add, ← add_assoc]
      have hm1 := congrArg Prod.fst heq
      have hm2 := congrArg Prod.snd heq
      dsimp only [φ] at hm1 hm2
      calc t₁ = t₁ % 2 ^ d₁ + 2 ^ d₁ * (2 ^ (j + 2) - 1) +
            2 ^ (d₁ + (j + 2)) * (t₁ / 2 ^ (d₁ + (j + 2))) :=
          hdecomp t₁ (Finset.mem_coe.mp ht₁)
        _ = t₂ % 2 ^ d₁ + 2 ^ d₁ * (2 ^ (j + 2) - 1) +
            2 ^ (d₁ + (j + 2)) * (t₂ / 2 ^ (d₁ + (j + 2))) := by rw [hm1, hm2]
        _ = t₂ := (hdecomp t₂ (Finset.mem_coe.mp ht₂)).symm
  rw [Finset.card_product, Finset.card_range, Finset.card_range, ← pow_add, hd_eq] at hcard
  exact hcard

private lemma upperBanachDensity_essentialNonminimalSet_pos (m : ℕ) :
    0 < Int.upperBanachDensity (essentialNonminimalSet m) := by
  classical
  let shift : ℕ → Fin 1 → ℤ := fun n _ ↦ (n : ℤ)
  have hfreq_dense : ∀ M₀ : ℕ, ∃ n : ℕ, M₀ ≤ n ∧
      (1 : ℝ) / (2 : ℝ) ^ (blockStart m + 2) ≤
        Dynamics.cubeDensity (Dynamics.piSet 1 (essentialNonminimalSet m)) n (shift n) := by
    intro M₀
    let N : ℕ := max (m + 1) (M₀ + 1)
    have hmN : m < N := lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_left _ _)
    have hM₀_le_N : M₀ < N := lt_of_lt_of_le (Nat.lt_succ_self M₀) (le_max_right _ _)
    have hN_pos : 1 ≤ N := by omega
    have haN_pos : 1 ≤ blockStart N := le_trans hN_pos (le_blockStart N)
    let n : ℕ := 2 ^ (blockStart N - 1)
    have hn_ge : M₀ ≤ n := by
      have h1 : N ≤ blockStart N - 1 := by
        have := two_mul_le_blockStart N
        omega
      have h2 : N < 2 ^ N := Nat.lt_two_pow_self
      have h3 : 2 ^ N ≤ 2 ^ (blockStart N - 1) := Nat.pow_le_pow_right (by omega) h1
      omega
    refine ⟨n, hn_ge, ?_⟩
    let K : ℕ := blockStart N - blockStart m
    have hK_ge : N + 1 ≤ K := by
      have h1 : blockStart m ≤ blockStart (N - 1) := blockStart_mono (by omega)
      have h2 : blockStart N = blockStart (N - 1) + ((N - 1) + 2) := by
        conv_lhs => rw [show N = (N - 1) + 1 by omega, blockStart_succ]
      dsimp only [K]
      omega
    have hK_pos : 1 ≤ K := by omega
    let Bad : ℕ → Finset ℕ := fun j ↦ (Finset.range (2 ^ K)).filter
      (fun t ↦ blockDigit j (2 ^ blockStart m * t) = 2 ^ (j + 2) - 1)
    let Good : Finset ℕ := (Finset.range (2 ^ K)).filter
      (fun t ↦ t ≠ 0 ∧
        ∀ j ∈ Finset.Ico m N, blockDigit j (2 ^ blockStart m * t) ≠ 2 ^ (j + 2) - 1)
    have hcov : Finset.range (2 ^ K) ⊆ Good ∪ (insert 0 ((Finset.Ico m N).biUnion Bad)) := by
      intro t ht
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_biUnion]
      by_cases ht0 : t = 0
      · exact Or.inr (Or.inl ht0)
      · by_cases hbad : ∃ j ∈ Finset.Ico m N, t ∈ Bad j
        · exact Or.inr (Or.inr hbad)
        · push Not at hbad
          refine Or.inl ⟨ht, ht0, fun j hj ↦ ?_⟩
          have hnot := hbad j hj
          rw [Finset.mem_filter] at hnot
          push Not at hnot
          exact hnot ht
    have hbad_sum : (insert 0 ((Finset.Ico m N).biUnion Bad)).card ≤ 2 ^ (K - 1) := by
      calc (insert 0 ((Finset.Ico m N).biUnion Bad)).card
          ≤ 1 + ((Finset.Ico m N).biUnion Bad).card := by
            have := Finset.card_insert_le 0 ((Finset.Ico m N).biUnion Bad)
            omega
        _ ≤ 1 + ∑ j ∈ Finset.Ico m N, (Bad j).card :=
            Nat.add_le_add_left Finset.card_biUnion_le 1
        _ ≤ 1 + ∑ j ∈ Finset.Ico m N, 2 ^ (K - (j + 2)) := by
            refine Nat.add_le_add_left (Finset.sum_le_sum fun j hj ↦ ?_) 1
            rw [Finset.mem_Ico] at hj
            exact card_bad_blockDigit_le hj.1 hj.2
        _ ≤ 1 + ∑ j ∈ Finset.range N, 2 ^ (K - (j + 2)) := by
            refine Nat.add_le_add_left (Finset.sum_le_sum_of_subset fun j hj ↦ ?_) 1
            rw [Finset.mem_Ico] at hj
            exact Finset.mem_range.mpr hj.2
        _ ≤ 2 ^ (K - (N + 1)) + ∑ j ∈ Finset.range N, 2 ^ (K - (j + 2)) :=
            Nat.add_le_add_right (Nat.one_le_pow _ 2 (by omega)) _
        _ = 2 ^ (K - 1) := pow_sub_add_sum_range N K hK_ge
    have hgood_ge : 2 ^ (K - 1) ≤ Good.card := by
      have hle : (Finset.range (2 ^ K)).card ≤
          Good.card + (insert 0 ((Finset.Ico m N).biUnion Bad)).card :=
        (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      rw [Finset.card_range] at hle
      have hpowK : 2 ^ K = 2 * 2 ^ (K - 1) := by
        conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ']
      omega
    have hwin_sub : Good.card ≤
        ((Dynamics.cubeWindow 1 n).filter
          (fun u ↦ u + shift n ∈ Dynamics.piSet 1 (essentialNonminimalSet m))).card := by
      let φ : ℕ → (Fin 1 → ℤ) := fun t _ ↦ ((2 ^ blockStart m * t : ℕ) : ℤ) - (n : ℤ)
      refine Finset.card_le_card_of_injOn φ ?_ ?_
      · intro t ht
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht
        rcases ht with ⟨ht_lt, ht0, hblk⟩
        have ht_pos : 0 < 2 ^ blockStart m * t :=
          Nat.mul_pos (pow_pos (by omega) _) (Nat.pos_of_ne_zero ht0)
        have hlt_aN : 2 ^ blockStart m * t < 2 ^ blockStart N := by
          have hpow : 2 ^ blockStart N = 2 ^ blockStart m * 2 ^ K := by
            rw [← pow_add, show blockStart m + K = blockStart N by omega]
          rw [hpow]
          exact Nat.mul_lt_mul_of_pos_left ht_lt (pow_pos (by omega) _)
        have h2n : 2 * n = 2 ^ blockStart N := by
          dsimp only [n]
          conv_rhs => rw [show blockStart N = (blockStart N - 1) + 1 by omega, pow_succ']
        rw [Finset.mem_coe, Finset.mem_filter, Dynamics.mem_cubeWindow_iff,
          Dynamics.mem_piSet_iff]
        refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
        · dsimp only [φ]; omega
        · have hshift : (φ t + shift n) i = ((2 ^ blockStart m * t : ℕ) : ℤ) := by
            dsimp only [φ, shift, Pi.add_apply]; ring
          rw [hshift]
          refine ⟨2 ^ blockStart m * t, ht_pos, rfl, dvd_mul_right _ _, fun j hj ↦ ?_⟩
          rcases lt_or_ge j N with hjN | hNj
          · exact hblk j (Finset.mem_Ico.mpr ⟨hj, hjN⟩)
          · have hlt_aj : 2 ^ blockStart m * t < 2 ^ blockStart j :=
              lt_of_lt_of_le hlt_aN (Nat.pow_le_pow_right (by omega) (blockStart_mono hNj))
            dsimp only [blockDigit]
            rw [Nat.div_eq_of_lt hlt_aj, Nat.zero_mod]
            have hpow : 4 ≤ 2 ^ (j + 2) := by
              calc 4 = 2 ^ 2 := by norm_num
                _ ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
      · intro t₁ _ t₂ _ heq
        have h0 := congrFun heq 0
        dsimp only [φ] at h0
        have hmul : 2 ^ blockStart m * t₁ = 2 ^ blockStart m * t₂ := by omega
        exact mul_left_cancel₀ (pow_ne_zero _ (by omega)) hmul
    have hcard_cw : (Dynamics.cubeWindow 1 n).card ≤ 2 ^ (blockStart N + 1) := by
      rw [Dynamics.card_cubeWindow, pow_one]
      have h2n : 2 * n = 2 ^ blockStart N := by
        dsimp only [n]
        conv_rhs => rw [show blockStart N = (blockStart N - 1) + 1 by omega, pow_succ']
      have h1pow : 1 ≤ 2 ^ blockStart N := Nat.one_le_pow _ 2 (by omega)
      rw [h2n, pow_succ]
      omega
    have hexp_eq : (K - 1) + (blockStart m + 2) = blockStart N + 1 := by omega
    rw [Dynamics.cubeDensity_def]
    calc (1 : ℝ) / (2 : ℝ) ^ (blockStart m + 2)
        = ((2 ^ (K - 1) : ℕ) : ℝ) / ((2 ^ (blockStart N + 1) : ℕ) : ℝ) := by
          rw [div_eq_div_iff (by positivity) (by positivity), one_mul]
          norm_cast
          rw [← pow_add, hexp_eq]
      _ ≤ (Good.card : ℝ) / ((Dynamics.cubeWindow 1 n).card : ℝ) := by
          refine div_le_div₀ (by positivity) (Nat.cast_le.mpr hgood_ge)
            (Nat.cast_pos.mpr (Dynamics.card_cubeWindow_pos 1 n)) (Nat.cast_le.mpr hcard_cw)
      _ ≤ (((Dynamics.cubeWindow 1 n).filter
            (fun u ↦ u + shift n ∈ Dynamics.piSet 1 (essentialNonminimalSet m))).card : ℝ) /
              ((Dynamics.cubeWindow 1 n).card : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hwin_sub) (Nat.cast_nonneg _)
  have hfreq_atTop :
      ∃ᶠ n : ℕ in atTop, (1 : ℝ) / (2 : ℝ) ^ (blockStart m + 2) ≤
        Dynamics.cubeDensity (Dynamics.piSet 1 (essentialNonminimalSet m)) n (shift n) :=
    Filter.frequently_atTop.mpr hfreq_dense
  have hlim : (1 : ℝ) / (2 : ℝ) ^ (blockStart m + 2) ≤
      Dynamics.seqUpperDensity (Dynamics.piSet 1 (essentialNonminimalSet m)) shift := by
    rw [Dynamics.seqUpperDensity_def]
    exact Filter.le_limsup_of_frequently_le hfreq_atTop (Dynamics.isBoundedUnder_cubeDensity _ _)
  have hpos : (0 : ℝ) < (1 : ℝ) / (2 : ℝ) ^ (blockStart m + 2) := by positivity
  rw [Int.upperBanachDensity_def]
  exact lt_of_lt_of_le (lt_of_lt_of_le hpos hlim)
    (Dynamics.seqUpperDensity_le_upperBanachDensityZN _ shift)

private lemma not_isAddPiecewiseSyndeticSet_essentialNonminimalSet_zero :
    ¬ Set.IsAddPiecewiseSyndeticSet (essentialNonminimalSet 0) := by
  intro hps
  rw [Set.isAddPiecewiseSyndeticSet_iff] at hps
  obtain ⟨G, _, hthick⟩ := hps
  let D : ℕ := G.sup Int.natAbs
  let j : ℕ := 2 * D + 2
  have hDj : 2 * D < 2 ^ blockStart j := by
    have h1 : 2 * D < j := by omega
    have h2 : j < 2 ^ j := Nat.lt_two_pow_self
    have h3 : 2 ^ j ≤ 2 ^ blockStart j := Nat.pow_le_pow_right (by omega) (le_blockStart j)
    omega
  let M : ℕ := 2 ^ blockStart (j + 1)
  have hM_eq : M = 2 ^ blockStart j * 2 ^ (j + 2) := by
    dsimp only [M]
    rw [blockStart_succ, pow_add]
  have hM_pos : (0 : ℤ) < (M : ℤ) := by positivity
  let F : Finset ℤ := (Finset.range M).image Int.ofNat
  obtain ⟨x, hx⟩ := Set.isAddThickSet_iff.mp hthick F
  let target : ℕ := (2 ^ (j + 2) - 1) * 2 ^ blockStart j + D
  have htarget_lt : target < M := by
    have hpow : 1 ≤ 2 ^ (j + 2) := Nat.one_le_pow _ 2 (by omega)
    calc target
        < (2 ^ (j + 2) - 1) * 2 ^ blockStart j + 2 ^ blockStart j := by omega
      _ = (2 ^ (j + 2) - 1 + 1) * 2 ^ blockStart j := by ring
      _ = 2 ^ (j + 2) * 2 ^ blockStart j := by rw [Nat.sub_add_cancel hpow]
      _ = M := by rw [hM_eq, mul_comm]
  let uInt : ℤ := ((target : ℤ) - x) % (M : ℤ)
  have hu_nonneg : 0 ≤ uInt := Int.emod_nonneg _ hM_pos.ne'
  have hu_lt : uInt < (M : ℤ) := Int.emod_lt_of_pos _ hM_pos
  let u : ℕ := uInt.toNat
  have hu_mem : (u : ℤ) ∈ F := by
    refine Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr ?_, rfl⟩
    exact_mod_cast (show (u : ℤ) < (M : ℤ) by rw [Int.toNat_of_nonneg hu_nonneg]; exact hu_lt)
  have hx_mem := hx (u : ℤ) hu_mem
  rw [Set.mem_iUnion₂] at hx_mem
  obtain ⟨t, htG, htx⟩ := hx_mem
  rw [Set.mem_leftAddPreimageSet_iff] at htx
  rcases htx with ⟨n, hn_pos, hn_eq, _, hn_blk⟩
  have htu : (u : ℤ) = uInt := Int.toNat_of_nonneg hu_nonneg
  have hmod_t : (target : ℤ) % (M : ℤ) = (target : ℤ) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg target) (by exact_mod_cast htarget_lt)
  have hmod_y : ((u : ℤ) + x) % (M : ℤ) = (target : ℤ) := by
    rw [htu]
    dsimp only [uInt]
    rw [Int.emod_add_emod, sub_add_cancel, hmod_t]
  obtain ⟨q, hq⟩ : (M : ℤ) ∣ ((u : ℤ) + x - (target : ℤ)) :=
    Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod_y, hmod_t, sub_self, Int.zero_emod])
  have ht_abs : t.natAbs ≤ D := Finset.le_sup (f := Int.natAbs) htG
  have ht_bounds : -(D : ℤ) ≤ t ∧ t ≤ (D : ℤ) := by omega
  have hsum_bounds : (target : ℤ) + t < (M : ℤ) := by
    let A : ℤ := ((2 ^ blockStart j : ℕ) : ℤ)
    let B : ℤ := ((2 ^ (j + 2) - 1 : ℕ) : ℤ)
    have hpow : 1 ≤ 2 ^ (j + 2) := Nat.one_le_pow _ 2 (by omega)
    have hM_int : (M : ℤ) = B * A + A := by
      have hnat : M = (2 ^ (j + 2) - 1) * 2 ^ blockStart j + 2 ^ blockStart j := by
        calc M = 2 ^ (j + 2) * 2 ^ blockStart j := by rw [hM_eq, mul_comm]
          _ = (2 ^ (j + 2) - 1 + 1) * 2 ^ blockStart j := by rw [Nat.sub_add_cancel hpow]
          _ = (2 ^ (j + 2) - 1) * 2 ^ blockStart j + 2 ^ blockStart j := by ring
      dsimp only [A, B]
      exact_mod_cast hnat
    have htarget_int : (target : ℤ) = B * A + (D : ℤ) := by
      dsimp only [target, A, B]
      push_cast
      rfl
    have h2 : 2 * (D : ℤ) < A := by dsimp only [A]; exact_mod_cast hDj
    linarith
  have hn_repr : (n : ℤ) = (M : ℤ) * q + ((target : ℤ) + t) := by
    rw [← hn_eq]
    linarith
  have hq_nonneg : 0 ≤ q := by
    by_contra hq_neg
    have hq_le : q ≤ -1 := by omega
    have hmul : (M : ℤ) * q ≤ -(M : ℤ) := by nlinarith
    have hn_neg : (n : ℤ) < 0 := by linarith
    omega
  let q₀ : ℕ := q.toNat
  let r₀ : ℕ := ((D : ℤ) + t).toNat
  have hr₀_lt : r₀ < 2 ^ blockStart j := by
    have h1 : 0 ≤ (D : ℤ) + t := by omega
    have h2 : (D : ℤ) + t ≤ 2 * (D : ℤ) := by omega
    have h3 : (r₀ : ℤ) ≤ 2 * (D : ℤ) := by rw [Int.toNat_of_nonneg h1]; exact h2
    have h4 : r₀ ≤ 2 * D := by exact_mod_cast h3
    omega
  have hn_nat : n = 2 ^ blockStart j * (2 ^ (j + 2) * q₀ + (2 ^ (j + 2) - 1)) + r₀ := by
    have hq_eq : (q₀ : ℤ) = q := Int.toNat_of_nonneg hq_nonneg
    have hr_eq : (r₀ : ℤ) = (D : ℤ) + t := Int.toNat_of_nonneg (by omega)
    have hM_cast : (M : ℤ) = (2 : ℤ) ^ blockStart j * (2 : ℤ) ^ (j + 2) := by
      push_cast [hM_eq]
      rfl
    have hz : (n : ℤ) =
        (((2 ^ blockStart j * (2 ^ (j + 2) * q₀ + (2 ^ (j + 2) - 1)) + r₀ : ℕ) : ℤ)) := by
      push_cast [target] at hn_repr
      rw [hM_cast] at hn_repr
      push_cast
      rw [hq_eq, hr_eq]
      linarith
    exact Int.ofNat.inj hz
  have hblk_eq : blockDigit j n = 2 ^ (j + 2) - 1 := by
    dsimp only [blockDigit]
    rw [hn_nat, Nat.mul_add_div (pow_pos (by omega) _), Nat.div_eq_of_lt hr₀_lt, add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt]
    have hpow : 1 ≤ 2 ^ (j + 2) := Nat.one_le_pow _ 2 (by omega)
    omega
  exact hn_blk j (Nat.zero_le j) hblk_eq

/-- There exists an essential idempotent ultrafilter `U : Ultrafilter ℤ` that is not a minimal
additive idempotent of `Ultrafilter ℤ`. -/
theorem exists_not_isMinimalIdempotentElem_isEssentialIdempotent :
    ∃ U : Ultrafilter ℤ,
      U.IsEssentialIdempotent ∧ ¬ AddSemigroup.IsMinimalIdempotentElem U := by
  let T : ℕ → Set (Ultrafilter ℤ) :=
    fun m ↦ essentialIdeal ∩ {p : Ultrafilter ℤ | essentialNonminimalSet m ∈ p}
  let K : Set (Ultrafilter ℤ) := ⋂ m : ℕ, T m
  have hT_cl : ∀ m : ℕ, IsClosed (T m) := fun m ↦
    isClosed_essentialIdeal.inter (ultrafilter_isClosed_basic (essentialNonminimalSet m))
  have hT_anti : ∀ m : ℕ, T (m + 1) ⊆ T m := fun m p hp ↦
    ⟨hp.1, Filter.mem_of_superset hp.2 (essentialNonminimalSet_antitone_succ m)⟩
  have hT_ne : ∀ m : ℕ, (T m).Nonempty := fun m ↦
    exists_mem_essentialIdeal_of_upperBanachDensity_pos
      (upperBanachDensity_essentialNonminimalSet_pos m)
  have hK_ne : K.Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      T hT_anti hT_ne (hT_cl 0).isCompact hT_cl
  have hK_cl : IsClosed K := isClosed_iInter hT_cl
  have hK_add : ∀ p ∈ K, ∀ q ∈ K, p + q ∈ K := by
    intro p hp q hq
    rw [Set.mem_iInter] at hp hq ⊢
    intro m
    refine ⟨isAddTwoSidedIdeal_essentialIdeal.add_left p (hq m).1, ?_⟩
    rw [Set.mem_ofPred_eq, mem_add_iff_leftAddPreimageSet]
    refine Filter.mem_of_superset (hp m).2 fun z hz ↦ ?_
    obtain ⟨k, hk⟩ := exists_essentialNonminimalSet_add_subset m hz
    exact Filter.mem_of_superset (hq k).2 fun w hw ↦ hk w hw
  have _ : T2Space (Multiplicative (Ultrafilter ℤ)) :=
    (Homeomorph.ofAdd (X := Ultrafilter ℤ)).symm.isEmbedding.t2Space
  let KM : Set (Multiplicative (Ultrafilter ℤ)) := Multiplicative.toAdd ⁻¹' K
  have hKM_ne : KM.Nonempty := let ⟨p, hp⟩ := hK_ne; ⟨Multiplicative.ofAdd p, hp⟩
  have hKM_cpt : IsCompact KM :=
    (hK_cl.preimage Homeomorph.ofAdd.symm.continuous).isCompact
  have hKM_mul : ∀ p ∈ KM, ∀ q ∈ KM, p * q ∈ KM :=
    fun p hp q hq ↦ hK_add p.toAdd hp q.toAdd hq
  obtain ⟨Um, hUmK, hUm_idem⟩ := exists_idempotent_in_compact_subsemigroup
    IsRightTopologicalSemigroup.continuous_mul_right KM hKM_ne hKM_cpt hKM_mul
  let U : Ultrafilter ℤ := Um.toAdd
  have hUU : U + U = U := congrArg Multiplicative.toAdd hUm_idem
  have hU_T0 : U ∈ T 0 := (Set.mem_iInter.mp hUmK) 0
  refine ⟨U, isEssentialIdempotent_iff.mpr ⟨hUU, hU_T0.1⟩, fun hmin ↦ ?_⟩
  have hU_K : U ∈ AddSemigroup.minimalIdeal (Ultrafilter ℤ) :=
    (AddSemigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal.mp hmin).1
  have hps : Set.IsAddPiecewiseSyndeticSet (essentialNonminimalSet 0) :=
    PaperLib.Set.isAddPiecewiseSyndeticSet_iff_exists_mem_minimalIdeal.mpr ⟨U, hU_K, hU_T0.2⟩
  exact not_isAddPiecewiseSyndeticSet_essentialNonminimalSet_zero hps

end Ultrafilter

