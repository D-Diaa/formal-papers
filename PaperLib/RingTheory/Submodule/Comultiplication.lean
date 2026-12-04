module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Ideal.Operations
public import TauCeti.Algebra.Module.Submodule.Essential
public import TauCeti.Algebra.Module.Submodule.Superfluous

import Mathlib.Data.ZMod.Basic

/-!
# Comultiplication Modules, Double Annihilator Condition, and Essential Submodules

This module develops the annihilator submodule Galois correspondence, comultiplication modules
(`Module.IsComultiplication`), the double annihilator condition
(`Module.SatisfiesDoubleAnnihilator`), strong comultiplication modules
(`Module.IsStrongComultiplication`), and Wang–Liu's essentiality theorem
(`Module.IsStrongComultiplication.isEssential_of_isSuperfluous_annihilator`): in a strong
comultiplication module, every submodule whose annihilator is superfluous in `R` is essential in
`M`.

## Main declarations

- `Submodule.annihilatorSubmodule`, `Submodule.annihilatorSubmodule_def`,
  `Submodule.mem_annihilatorSubmodule_iff`, `Submodule.annihilatorSubmodule_top`,
  `Submodule.annihilatorSubmodule_bot`, `Submodule.annihilatorSubmodule_sup`,
  `Submodule.annihilatorSubmodule_le_annihilatorSubmodule`,
  `Submodule.le_annihilatorSubmodule_annihilator`,
  `Submodule.le_annihilator_annihilatorSubmodule`.
- `Module.IsComultiplication`, `Module.isComultiplication_def`, `Module.isComultiplication_iff`,
  `Module.IsComultiplication.eq_annihilatorSubmodule_annihilator`,
  `Module.SatisfiesDoubleAnnihilator`, `Module.satisfiesDoubleAnnihilator_def`,
  `Module.satisfiesDoubleAnnihilator_iff`, `Module.IsStrongComultiplication`,
  `Module.isStrongComultiplication_iff`,
  `Module.IsStrongComultiplication.isEssential_of_isSuperfluous_annihilator`.
- `Module.isStrongComultiplication_zmod_four`, `Module.not_isComultiplication_int`:
  concrete `[Nontrivial]` positive and negative witnesses.
-/

@[expose] public section

universe u v

namespace Submodule

section AnnihilatorSubmodule

variable {R : Type u} (M : Type v) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The annihilator submodule `(0 :_M I) = {x : M | ∀ r ∈ I, r • x = 0}` of an ideal `I` inside
an `R`-module `M`. -/
def annihilatorSubmodule (I : Ideal R) : Submodule R M where
  carrier := {x : M | ∀ r ∈ I, r • x = 0}
  zero_mem' _ _ := smul_zero _
  add_mem' hx hy r hr := by rw [smul_add, hx r hr, hy r hr, add_zero]
  smul_mem' c x hx r hr := by rw [smul_comm, hx r hr, smul_zero]

variable {M}

/-- Definitional formula for `Submodule.annihilatorSubmodule`. -/
theorem annihilatorSubmodule_def (I : Ideal R) :
    (annihilatorSubmodule M I : Set M) = {x : M | ∀ r ∈ I, r • x = 0} :=
  rfl

/-- Membership characterization for `Submodule.annihilatorSubmodule`. -/
@[simp, grind =]
theorem mem_annihilatorSubmodule_iff {I : Ideal R} {x : M} :
    x ∈ annihilatorSubmodule M I ↔ ∀ r ∈ I, r • x = 0 :=
  Iff.rfl

/-- The annihilator submodule of the unit ideal `⊤` is `⊥`. -/
@[simp]
theorem annihilatorSubmodule_top : annihilatorSubmodule M (⊤ : Ideal R) = ⊥ := by
  ext x
  simp only [mem_annihilatorSubmodule_iff, mem_bot]
  exact ⟨fun h ↦ by simpa using h 1 trivial, fun h r _ ↦ by simp [h]⟩

/-- The annihilator submodule of the zero ideal `⊥` is `⊤`. -/
@[simp]
theorem annihilatorSubmodule_bot : annihilatorSubmodule M (⊥ : Ideal R) = ⊤ := by
  ext x
  simp only [mem_annihilatorSubmodule_iff, mem_bot, mem_top, iff_true]
  rintro r rfl
  exact zero_smul R x

/-- Antitonicity of `Submodule.annihilatorSubmodule`. -/
theorem annihilatorSubmodule_le_annihilatorSubmodule {I J : Ideal R} (hIJ : I ≤ J) :
    annihilatorSubmodule M J ≤ annihilatorSubmodule M I := fun _ hx r hr ↦
  hx r (hIJ hr)

/-- `annihilatorSubmodule M (I ⊔ J) = annihilatorSubmodule M I ⊓ annihilatorSubmodule M J`. -/
@[simp]
theorem annihilatorSubmodule_sup (I J : Ideal R) :
    annihilatorSubmodule M (I ⊔ J) = annihilatorSubmodule M I ⊓ annihilatorSubmodule M J := by
  refine le_antisymm
    (le_inf (annihilatorSubmodule_le_annihilatorSubmodule le_sup_left)
      (annihilatorSubmodule_le_annihilatorSubmodule le_sup_right))
    fun x ⟨hxI, hxJ⟩ r hr ↦ ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hr
  rw [add_smul, hxI a ha, hxJ b hb, add_zero]

/-- Galois relation: `N ≤ annihilatorSubmodule M N.annihilator`. -/
theorem le_annihilatorSubmodule_annihilator (N : Submodule R M) :
    N ≤ annihilatorSubmodule M N.annihilator := fun _ hx _ hr ↦
  (mem_annihilator.mp hr) _ hx

/-- Galois relation: `I ≤ (annihilatorSubmodule M I).annihilator`. -/
theorem le_annihilator_annihilatorSubmodule (I : Ideal R) :
    I ≤ (annihilatorSubmodule M I).annihilator := fun _ hr ↦ by
  rw [mem_annihilator]
  intro x hx
  exact hx _ hr

end AnnihilatorSubmodule

end Submodule

namespace Module

section Comultiplication

variable (R : Type u) (M : Type v) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- An `R`-module `M` is a *comultiplication module* if every submodule `N` of `M` equals
`(0 :_M I) = Submodule.annihilatorSubmodule M I` for some ideal `I` of `R`. -/
class IsComultiplication : Prop where
  exists_eq_annihilatorSubmodule :
    ∀ N : Submodule R M, ∃ I : Ideal R, N = Submodule.annihilatorSubmodule M I

/-- An `R`-module `M` satisfies the *double annihilator condition* (DAC) if every ideal `I` of `R`
is recovered as the annihilator of its annihilator submodule:
`I = (Submodule.annihilatorSubmodule M I).annihilator`. -/
class SatisfiesDoubleAnnihilator : Prop where
  annihilator_annihilatorSubmodule_eq :
    ∀ I : Ideal R, (Submodule.annihilatorSubmodule M I).annihilator = I

/-- A *strong comultiplication module* is a comultiplication module satisfying the double
annihilator condition. -/
class IsStrongComultiplication : Prop extends
    IsComultiplication R M, SatisfiesDoubleAnnihilator R M

variable {R M}

/-- Definitional characterization of `Module.IsComultiplication`. -/
theorem isComultiplication_def :
    IsComultiplication R M ↔
      ∀ N : Submodule R M, ∃ I : Ideal R, N = Submodule.annihilatorSubmodule M I :=
  ⟨fun h ↦ h.exists_eq_annihilatorSubmodule, fun h ↦ ⟨h⟩⟩

/-- Equivalence characterization of `Module.IsComultiplication`. -/
theorem isComultiplication_iff :
    IsComultiplication R M ↔
      ∀ N : Submodule R M, ∃ I : Ideal R, N = Submodule.annihilatorSubmodule M I :=
  isComultiplication_def

/-- Definitional characterization of `Module.SatisfiesDoubleAnnihilator`. -/
theorem satisfiesDoubleAnnihilator_def :
    SatisfiesDoubleAnnihilator R M ↔
      ∀ I : Ideal R, (Submodule.annihilatorSubmodule M I).annihilator = I :=
  ⟨fun h ↦ h.annihilator_annihilatorSubmodule_eq, fun h ↦ ⟨h⟩⟩

/-- Equivalence characterization of `Module.SatisfiesDoubleAnnihilator`. -/
theorem satisfiesDoubleAnnihilator_iff :
    SatisfiesDoubleAnnihilator R M ↔
      ∀ I : Ideal R, (Submodule.annihilatorSubmodule M I).annihilator = I :=
  satisfiesDoubleAnnihilator_def

/-- Equivalence characterization of `Module.IsStrongComultiplication`. -/
theorem isStrongComultiplication_iff :
    IsStrongComultiplication R M ↔ IsComultiplication R M ∧ SatisfiesDoubleAnnihilator R M :=
  ⟨fun h ↦ ⟨h.toIsComultiplication, h.toSatisfiesDoubleAnnihilator⟩,
    fun ⟨_, _⟩ ↦ ⟨⟩⟩

/-- In a comultiplication module `M`, every submodule `N` satisfies
`N = Submodule.annihilatorSubmodule M N.annihilator`. -/
theorem IsComultiplication.eq_annihilatorSubmodule_annihilator [IsComultiplication R M]
    (N : Submodule R M) : N = Submodule.annihilatorSubmodule M N.annihilator := by
  obtain ⟨I, hI⟩ := IsComultiplication.exists_eq_annihilatorSubmodule (R := R) (M := M) N
  refine le_antisymm (Submodule.le_annihilatorSubmodule_annihilator N) ?_
  have hIle : I ≤ N.annihilator := by
    rw [hI]
    exact Submodule.le_annihilator_annihilatorSubmodule I
  calc
    Submodule.annihilatorSubmodule M N.annihilator
        ≤ Submodule.annihilatorSubmodule M I :=
      Submodule.annihilatorSubmodule_le_annihilatorSubmodule hIle
    _ = N := hI.symm

/-- **Wang–Liu essentiality theorem**: in a strong comultiplication `R`-module `M`, if a submodule
`L` has superfluous annihilator `L.annihilator` in `R`, then `L` is an essential submodule of
`M`. -/
theorem IsStrongComultiplication.isEssential_of_isSuperfluous_annihilator
    [IsStrongComultiplication R M] {L : Submodule R M}
    (hL : TauCeti.IsSuperfluous L.annihilator) : TauCeti.IsEssential L := by
  rw [TauCeti.isEssential_iff]
  intro K hKL
  have hL_eq := IsComultiplication.eq_annihilatorSubmodule_annihilator L
  have hK_eq := IsComultiplication.eq_annihilatorSubmodule_annihilator K
  have hann_bot : Submodule.annihilatorSubmodule M (L.annihilator ⊔ K.annihilator) = ⊥ := by
    rw [Submodule.annihilatorSubmodule_sup, ← hL_eq, ← hK_eq]
    exact hKL
  have hsup : L.annihilator ⊔ K.annihilator = ⊤ := by
    have h1 := SatisfiesDoubleAnnihilator.annihilator_annihilatorSubmodule_eq (M := M)
      (L.annihilator ⊔ K.annihilator)
    have h2 : (⊥ : Submodule R M).annihilator = ⊤ := Submodule.annihilator_bot
    rw [← h1, hann_bot, h2]
  have hKtop : K.annihilator = ⊤ := hL.eq_top_of_sup_eq_top hsup
  rw [hK_eq, hKtop, Submodule.annihilatorSubmodule_top]

private lemma zmod_four_ideal_cases (I : Ideal (ZMod 4)) :
    I = ⊥ ∨ I = Ideal.span {(2 : ZMod 4)} ∨ I = ⊤ := by
  by_cases h1 : (1 : ZMod 4) ∈ I
  · exact Or.inr (Or.inr ((Ideal.eq_top_iff_one I).mpr h1))
  · have h3 : (3 : ZMod 4) ∉ I := fun h3mem ↦ h1 <| by
      have h33 : (3 : ZMod 4) * 3 = 1 := by decide
      exact h33 ▸ I.mul_mem_left 3 h3mem
    by_cases h2 : (2 : ZMod 4) ∈ I
    · refine Or.inr (Or.inl (le_antisymm (fun x hx ↦ ?_) (Ideal.span_le.mpr (by simpa))))
      fin_cases x
      · exact Submodule.zero_mem _
      · exact absurd hx h1
      · exact Ideal.subset_span rfl
      · exact absurd hx h3
    · refine Or.inl (eq_bot_iff.mpr fun x hx ↦ ?_)
      fin_cases x
      · rfl
      · exact absurd hx h1
      · exact absurd hx h2
      · exact absurd hx h3

/-- Positive `[Nontrivial]` witness: `ZMod 4` as a `ZMod 4`-module is a strong comultiplication
module. -/
theorem isStrongComultiplication_zmod_four : IsStrongComultiplication (ZMod 4) (ZMod 4) := by
  have hann2 : Submodule.annihilatorSubmodule (ZMod 4) (Ideal.span {(2 : ZMod 4)}) =
      Ideal.span {(2 : ZMod 4)} := by
    refine le_antisymm (fun x hx ↦ ?_) (Ideal.span_le.mpr ?_)
    · have hx2 : (2 : ZMod 4) * x = 0 := hx 2 (Ideal.subset_span rfl)
      fin_cases x
      · exact Submodule.zero_mem _
      · exact absurd hx2 (by decide)
      · exact Ideal.subset_span rfl
      · exact absurd hx2 (by decide)
    · simp only [Set.singleton_subset_iff, SetLike.mem_coe,
        Submodule.mem_annihilatorSubmodule_iff]
      intro r hr
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
      fin_cases c <;> decide
  have hann_self_2 : (Ideal.span {(2 : ZMod 4)} : Submodule (ZMod 4) (ZMod 4)).annihilator =
      Ideal.span {(2 : ZMod 4)} := by
    rcases zmod_four_ideal_cases
      (Ideal.span {(2 : ZMod 4)} : Submodule (ZMod 4) (ZMod 4)).annihilator with h | h | h
    · have h2mem : (2 : ZMod 4) ∈
          (Ideal.span {(2 : ZMod 4)} : Submodule (ZMod 4) (ZMod 4)).annihilator := by
        rw [Submodule.mem_annihilator]
        intro x hx
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
        fin_cases c <;> decide
      rw [h] at h2mem
      exact absurd ((Submodule.mem_bot _).mp h2mem) (by decide)
    · exact h
    · have h1mem : (1 : ZMod 4) ∈
          (Ideal.span {(2 : ZMod 4)} : Submodule (ZMod 4) (ZMod 4)).annihilator :=
        h ▸ Submodule.mem_top
      have h12 := (Submodule.mem_annihilator.mp h1mem) 2 (Ideal.subset_span rfl)
      exact absurd h12 (by decide)
  have hcomul : IsComultiplication (ZMod 4) (ZMod 4) := ⟨fun N ↦ by
    rcases zmod_four_ideal_cases N with rfl | rfl | rfl
    · exact ⟨⊤, Submodule.annihilatorSubmodule_top.symm⟩
    · exact ⟨Ideal.span {2}, hann2.symm⟩
    · exact ⟨⊥, Submodule.annihilatorSubmodule_bot.symm⟩⟩
  have hdac : SatisfiesDoubleAnnihilator (ZMod 4) (ZMod 4) := ⟨fun I ↦ by
    rcases zmod_four_ideal_cases I with rfl | rfl | rfl
    · simp only [Submodule.annihilatorSubmodule_bot]
      ext r
      rw [Submodule.mem_annihilator, Submodule.mem_bot]
      exact ⟨fun h ↦ by simpa using h 1 trivial, fun h ↦ by simp [h]⟩
    · rw [hann2, hann_self_2]
    · simp only [Submodule.annihilatorSubmodule_top, Submodule.annihilator_bot]⟩
  exact ⟨⟩

/-- Negative `[Nontrivial]` witness: `ℤ` as a `ℤ`-module is not a comultiplication module. -/
theorem not_isComultiplication_int : ¬ IsComultiplication ℤ ℤ := by
  intro h
  obtain ⟨I, hI⟩ := h.exists_eq_annihilatorSubmodule (Ideal.span {(2 : ℤ)})
  have hI0 : I = ⊥ := by
    rw [eq_bot_iff]
    intro r hr
    have h2mem : (2 : ℤ) ∈ Submodule.annihilatorSubmodule ℤ I :=
      hI ▸ Ideal.subset_span rfl
    have hr2 : r * 2 = 0 := h2mem r hr
    exact (mul_eq_zero.mp hr2).resolve_right (by norm_num)
  have htop : Ideal.span {(2 : ℤ)} = ⊤ := by
    rw [hI, hI0, Submodule.annihilatorSubmodule_bot]
  have h1 : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} := htop ▸ Submodule.mem_top
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h1
  omega

end Comultiplication

end Module
