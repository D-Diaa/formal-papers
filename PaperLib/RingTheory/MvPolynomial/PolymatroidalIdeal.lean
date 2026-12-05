module

public import PaperLib.Combinatorics.Polymatroid.BasePolymatroid
public import PaperLib.RingTheory.GradedResolution.LinearQuotients

import PaperLib.RingTheory.MvPolynomial.AssociatedPrimes
import Mathlib.Data.Finsupp.Basic

/-!
# Polymatroidal Ideals, Herzog–Hibi Exchange, and Minkowski Sums

Over a commutative semiring `R` and variable index `V`, a monomial ideal `I` is *polymatroidal*
(`MvPolynomial.IsPolymatroidalIdeal`) when generated in a single degree `d` and satisfying one-sided
exchange on `minimalMonomialExponents I`, and *matroidal* (`MvPolynomial.IsMatroidalIdeal`) when
also squarefree.

## Main declarations

* `MvPolynomial.IsPolymatroidalIdeal`, `MvPolynomial.IsMatroidalIdeal`,
  `MvPolynomial.idealVarSupport`, `MvPolynomial.IsFullSupported`, `MvPolynomial.IsGcdFree`,
  `MvPolynomial.IsGcdFree.two_le_card_of_ne_top`,
  `MvPolynomial.IsMatroidalIdeal.one_le_degree_and_lt_card`.
* `MvPolynomial.isBasePolymatroidSet_of_oneSidedExchange`,
  `MvPolynomial.IsPolymatroidalIdeal.symmetric_exchange`, `MvPolynomial.polymatroidBaseSet`,
  `MvPolynomial.isBasePolymatroidSet_polymatroidBaseSet`, `MvPolynomial.toBasePolymatroid`,
  `MvPolynomial.basePolymatroidIdeal`, `MvPolynomial.isPolymatroidalIdeal_basePolymatroidIdeal`,
  `MvPolynomial.basePolymatroidIdeal_toBasePolymatroid`,
  `MvPolynomial.toBasePolymatroid_basePolymatroidIdeal`.
* `MvPolynomial.minkowskiSum_oneSidedExchange`,
  `MvPolynomial.isBasePolymatroidSet_minkowskiSum`, `MvPolynomial.basePolymatroidAdd`,
  `MvPolynomial.basePolymatroidAdd_basesFinset`, `MvPolynomial.IsPolymatroidalIdeal.mul`,
  `MvPolynomial.IsPolymatroidalIdeal.pow`.
* `MvPolynomial.nonSquarefreePolymatroidalWitnessIdeal`,
  `MvPolynomial.nonPolymatroidalWitnessIdeal`.
-/

public section

namespace MvPolynomial

/-! ### 1. Polymatroidal & Matroidal Ideals, Variable Support, and GCD-Freeness -/

section PolymatroidalDefs
variable {V R : Type*} [CommSemiring R]

private lemma degree_tsub_single {W : Type*} {α : W →₀ ℕ} {i : W} (hi : 1 ≤ α i) :
    (α - Finsupp.single i 1).degree + 1 = α.degree := by
  have h := congrArg Finsupp.degree (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi))
  rwa [map_add, Finsupp.degree_single] at h

private lemma degree_step {W : Type*} {α : W →₀ ℕ} {i j : W} (hi : 1 ≤ α i) :
    (α - Finsupp.single i 1 + Finsupp.single j 1).degree = α.degree := by
  have := degree_tsub_single hi; rw [map_add, Finsupp.degree_single]; omega

private lemma minimalMonomialExponents_top :
    minimalMonomialExponents (⊤ : Ideal (MvPolynomial V R)) = {0} := by
  ext α; have h0 : (0 : V →₀ ℕ) ∈ monomialUpperSet (⊤ : Ideal (MvPolynomial V R)) :=
    mem_monomialUpperSet_iff.mpr Submodule.mem_top
  exact ⟨fun h ↦ (h.eq_of_le h0 bot_le).symm, fun h ↦ h ▸ ⟨h0, fun _ _ _ ↦ bot_le⟩⟩

private lemma ne_zero_of_mem_minExp_ne_top {I : Ideal (MvPolynomial V R)} (hne : I ≠ ⊤)
    {α : V →₀ ℕ} (hα : α ∈ minimalMonomialExponents I) : α ≠ 0 := fun h0 ↦
  hne <| Ideal.eq_top_of_isUnit_mem I (one_def (R := R) (σ := V) ▸ (h0 ▸ hα).prop) isUnit_one

/-- A monomial ideal `I` is **polymatroidal** if generated in a single degree `d` and satisfying
one-sided exchange on `minimalMonomialExponents I`. -/
def IsPolymatroidalIdeal (I : Ideal (MvPolynomial V R)) : Prop :=
  (∃ d : ℕ, IsGeneratedInSingleDegree I d) ∧
    ∀ α ∈ minimalMonomialExponents I, ∀ β ∈ minimalMonomialExponents I, ∀ i : V,
      β i < α i → ∃ j : V, α j < β j ∧
        α - Finsupp.single i 1 + Finsupp.single j 1 ∈ minimalMonomialExponents I

/-- Definitional unfolding of `MvPolynomial.IsPolymatroidalIdeal`. -/
lemma isPolymatroidalIdeal_def (I : Ideal (MvPolynomial V R)) : IsPolymatroidalIdeal I =
    ((∃ d : ℕ, IsGeneratedInSingleDegree I d) ∧
      ∀ α ∈ minimalMonomialExponents I, ∀ β ∈ minimalMonomialExponents I, ∀ i : V,
        β i < α i → ∃ j : V, α j < β j ∧
          α - Finsupp.single i 1 + Finsupp.single j 1 ∈ minimalMonomialExponents I) := (rfl)

/-- Characterization of `MvPolynomial.IsPolymatroidalIdeal`. -/
@[grind =] theorem isPolymatroidalIdeal_iff (I : Ideal (MvPolynomial V R)) :
    IsPolymatroidalIdeal I ↔ (∃ d : ℕ, IsGeneratedInSingleDegree I d) ∧
      ∀ α ∈ minimalMonomialExponents I, ∀ β ∈ minimalMonomialExponents I, ∀ i : V,
        β i < α i → ∃ j : V, α j < β j ∧
          α - Finsupp.single i 1 + Finsupp.single j 1 ∈ minimalMonomialExponents I := Iff.rfl

/-- Every polymatroidal ideal is a monomial ideal. -/
theorem IsPolymatroidalIdeal.isMonomialIdeal {I : Ideal (MvPolynomial V R)}
    (hI : IsPolymatroidalIdeal I) : IsMonomialIdeal I := hI.1.choose_spec.1

/-- Every polymatroidal ideal is generated in some single degree `d`. -/
theorem IsPolymatroidalIdeal.exists_isGeneratedInSingleDegree {I : Ideal (MvPolynomial V R)}
    (hI : IsPolymatroidalIdeal I) : ∃ d : ℕ, IsGeneratedInSingleDegree I d := hI.1

/-- Every nonzero monomial ideal has at least one minimal monomial exponent. -/
theorem IsMonomialIdeal.minimalMonomialExponents_nonempty {I : Ideal (MvPolynomial V R)}
    (hI : IsMonomialIdeal I) (hne : I ≠ ⊥) : (minimalMonomialExponents I).Nonempty := by
  by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
  exact hne (by rw [hI.eq_span_minimalMonomialExponents, h, Set.image_empty, Ideal.span_empty])

/-- Every nonzero polymatroidal ideal has at least one minimal monomial exponent. -/
theorem IsPolymatroidalIdeal.minimalMonomialExponents_nonempty {I : Ideal (MvPolynomial V R)}
    (hI : IsPolymatroidalIdeal I) (hne : I ≠ ⊥) : (minimalMonomialExponents I).Nonempty :=
  hI.isMonomialIdeal.minimalMonomialExponents_nonempty hne

/-- Uniqueness of the generating degree of a nonzero ideal generated in a single degree. -/
theorem IsGeneratedInSingleDegree.eq_of_ne_bot {I : Ideal (MvPolynomial V R)} (hne : I ≠ ⊥)
    {d₁ d₂ : ℕ} (h₁ : IsGeneratedInSingleDegree I d₁) (h₂ : IsGeneratedInSingleDegree I d₂) :
    d₁ = d₂ := by
  obtain ⟨α, hα⟩ := h₁.1.minimalMonomialExponents_nonempty hne
  exact (h₁.2 α hα).symm.trans (h₂.2 α hα)

/-- The unit ideal `⊤` is polymatroidal. -/
@[simp] theorem isPolymatroidalIdeal_top : IsPolymatroidalIdeal (⊤ : Ideal (MvPolynomial V R)) :=
  ⟨⟨0, isMonomialIdeal_top, fun _ hα ↦ by
      rw [minimalMonomialExponents_top, Set.mem_singleton_iff] at hα; rw [hα, map_zero]⟩,
    fun α hα β hβ _ hi ↦ by
      rw [minimalMonomialExponents_top, Set.mem_singleton_iff] at hα hβ
      rw [hα, hβ] at hi; exact absurd hi (lt_irrefl _)⟩

/-- Over a subsingleton semiring, every ideal is polymatroidal. -/
theorem isPolymatroidalIdeal_of_subsingleton [Subsingleton R] (I : Ideal (MvPolynomial V R)) :
    IsPolymatroidalIdeal I := (Subsingleton.elim I ⊤).symm ▸ isPolymatroidalIdeal_top

/-- The zero ideal `⊥` is polymatroidal. -/
@[simp] theorem isPolymatroidalIdeal_bot : IsPolymatroidalIdeal (⊥ : Ideal (MvPolynomial V R)) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact isPolymatroidalIdeal_of_subsingleton ⊥
  · have hemp : minimalMonomialExponents (⊥ : Ideal (MvPolynomial V R)) = ∅ := by
      ext α; simp [mem_minimalMonomialExponents_iff, minimal_iff]
    exact ⟨⟨0, isMonomialIdeal_bot, fun _ h ↦ by simp [hemp] at h⟩, fun _ h ↦ by simp [hemp] at h⟩

/-- Ideal-membership characterization of `IsPolymatroidalIdeal`. -/
theorem isPolymatroidalIdeal_iff_mem_ideal (I : Ideal (MvPolynomial V R)) :
    IsPolymatroidalIdeal I ↔ (∃ d : ℕ, IsGeneratedInSingleDegree I d) ∧
      ∀ α ∈ minimalMonomialExponents I, ∀ β ∈ minimalMonomialExponents I, ∀ i : V,
        β i < α i → ∃ j : V, α j < β j ∧
          monomial (α - Finsupp.single i 1 + Finsupp.single j 1) (1 : R) ∈ I := by
  refine ⟨fun ⟨hd, ex⟩ ↦ ⟨hd, fun α hα β hβ i hi ↦ let ⟨j, hj, h⟩ := ex α hα β hβ i hi
    ⟨j, hj, h.prop⟩⟩, fun ⟨⟨d, hd⟩, ex⟩ ↦ ⟨⟨d, hd⟩, fun α hα β hβ i hi ↦ ?_⟩⟩
  obtain ⟨j, hj, hmem⟩ := ex α hα β hβ i hi
  obtain ⟨δ, hδ, hδ_le⟩ := exists_minimalMonomialExponents_le (mem_monomialUpperSet_iff.mpr hmem)
  obtain ⟨ε, hε⟩ := exists_add_of_le hδ_le
  have hdeg : (α - Finsupp.single i 1 + Finsupp.single j 1).degree = d := by
    rw [degree_step (by omega), hd.2 α hα]
  have hsum : (α - Finsupp.single i 1 + Finsupp.single j 1).degree = δ.degree + ε.degree :=
    hε ▸ map_add Finsupp.degree δ ε
  have hε0 : ε = 0 := (Finsupp.degree_eq_zero_iff ε).mp (by rw [hdeg, hd.2 δ hδ] at hsum; omega)
  rw [hε0, add_zero] at hε; exact ⟨j, hj, hε ▸ hδ⟩

/-- A **matroidal ideal** is a squarefree polymatroidal ideal. -/
def IsMatroidalIdeal (I : Ideal (MvPolynomial V R)) : Prop :=
  IsPolymatroidalIdeal I ∧ IsSquarefreeMonomialIdeal I

/-- Definitional unfolding of `MvPolynomial.IsMatroidalIdeal`. -/
lemma isMatroidalIdeal_def (I : Ideal (MvPolynomial V R)) :
    IsMatroidalIdeal I = (IsPolymatroidalIdeal I ∧ IsSquarefreeMonomialIdeal I) := (rfl)

/-- Characterization of `MvPolynomial.IsMatroidalIdeal`. -/
@[grind =] theorem isMatroidalIdeal_iff (I : Ideal (MvPolynomial V R)) :
    IsMatroidalIdeal I ↔ IsPolymatroidalIdeal I ∧ IsSquarefreeMonomialIdeal I := Iff.rfl

/-- Every matroidal ideal is polymatroidal. -/
theorem IsMatroidalIdeal.isPolymatroidalIdeal {I : Ideal (MvPolynomial V R)}
    (hI : IsMatroidalIdeal I) : IsPolymatroidalIdeal I := hI.1

/-- Every matroidal ideal is a squarefree monomial ideal. -/
theorem IsMatroidalIdeal.isSquarefreeMonomialIdeal {I : Ideal (MvPolynomial V R)}
    (hI : IsMatroidalIdeal I) : IsSquarefreeMonomialIdeal I := hI.2

/-- Over `[Nontrivial R]`, minimal monomial exponents of a matroidal ideal are `≤ 1`. -/
theorem IsMatroidalIdeal.le_one_of_mem_minimalMonomialExponents [Nontrivial R]
    {I : Ideal (MvPolynomial V R)} (hI : IsMatroidalIdeal I) {α : V →₀ ℕ}
    (hα : α ∈ minimalMonomialExponents I) (v : V) : α v ≤ 1 :=
  hI.2.le_one_of_mem_minimalMonomialExponents hα v

/-- The zero ideal `⊥` is matroidal. -/
@[simp] theorem isMatroidalIdeal_bot : IsMatroidalIdeal (⊥ : Ideal (MvPolynomial V R)) :=
  ⟨isPolymatroidalIdeal_bot, isSquarefreeMonomialIdeal_bot⟩

/-- The unit ideal `⊤` is matroidal. -/
@[simp] theorem isMatroidalIdeal_top : IsMatroidalIdeal (⊤ : Ideal (MvPolynomial V R)) :=
  ⟨isPolymatroidalIdeal_top, isSquarefreeMonomialIdeal_top⟩

/-- The **variable support** of `I`: variables appearing in some minimal monomial exponent. -/
def idealVarSupport (I : Ideal (MvPolynomial V R)) : Set V :=
  {v : V | ∃ α ∈ minimalMonomialExponents I, v ∈ α.support}

/-- Definitional unfolding of `MvPolynomial.idealVarSupport`. -/
lemma idealVarSupport_def (I : Ideal (MvPolynomial V R)) :
    idealVarSupport I = {v : V | ∃ α ∈ minimalMonomialExponents I, v ∈ α.support} := (rfl)

/-- Membership characterization for `MvPolynomial.idealVarSupport`. -/
@[simp, grind =] theorem mem_idealVarSupport_iff {I : Ideal (MvPolynomial V R)} {v : V} :
    v ∈ idealVarSupport I ↔ ∃ α ∈ minimalMonomialExponents I, v ∈ α.support := Iff.rfl

/-- Over `[Nontrivial R]`, the variable support of `⊥` is empty. -/
@[simp] theorem idealVarSupport_bot [Nontrivial R] :
    idealVarSupport (⊥ : Ideal (MvPolynomial V R)) = ∅ := by ext v; simp [minimal_iff]

/-- The variable support of `⊤` is empty. -/
@[simp] theorem idealVarSupport_top : idealVarSupport (⊤ : Ideal (MvPolynomial V R)) = ∅ := by
  ext v; simp [minimalMonomialExponents_top]

/-- `I` is **fully supported** if every `v : V` belongs to `idealVarSupport I`. -/
def IsFullSupported (I : Ideal (MvPolynomial V R)) : Prop := ∀ v : V, v ∈ idealVarSupport I

/-- Definitional unfolding of `MvPolynomial.IsFullSupported`. -/
lemma isFullSupported_def (I : Ideal (MvPolynomial V R)) :
    IsFullSupported I = ∀ v : V, v ∈ idealVarSupport I := (rfl)

/-- Characterization of `MvPolynomial.IsFullSupported`. -/
@[grind =] theorem isFullSupported_iff (I : Ideal (MvPolynomial V R)) :
    IsFullSupported I ↔ ∀ v : V, v ∈ idealVarSupport I := Iff.rfl

/-- `IsFullSupported I` holds iff `idealVarSupport I = Set.univ`. -/
theorem isFullSupported_iff_idealVarSupport_eq_univ (I : Ideal (MvPolynomial V R)) :
    IsFullSupported I ↔ idealVarSupport I = Set.univ := Set.eq_univ_iff_forall.symm

/-- On any nonempty `V`, a fully supported ideal is nonzero. -/
theorem IsFullSupported.ne_bot [Nonempty V] {I : Ideal (MvPolynomial V R)}
    (hfull : IsFullSupported I) : I ≠ ⊥ := by
  intro hbot; obtain ⟨v⟩ := ‹Nonempty V›; obtain ⟨α, hα, hv⟩ := hfull v
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim I ⊤, minimalMonomialExponents_top] at hα
    rw [hα, Finsupp.support_zero] at hv; exact Finset.notMem_empty v hv
  · exact UpperSet.notMem_top (monomialUpperSet_bot (σ := V) (R := R) ▸ hbot ▸ hα.prop)

/-- On any nonempty `V`, a fully supported ideal generated in degree `d` satisfies `1 ≤ d`. -/
theorem IsFullSupported.one_le_degree [Nonempty V] {I : Ideal (MvPolynomial V R)}
    (hfull : IsFullSupported I) {d : ℕ}
    (hdeg : ∀ α ∈ minimalMonomialExponents I, α.degree = d) : 1 ≤ d := by
  obtain ⟨v⟩ := ‹Nonempty V›; obtain ⟨α, hα, hv⟩ := hfull v
  have hpos : 0 < α v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
  have hle : α v ≤ α.degree := by
    rw [Finsupp.degree_apply]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hv
  rw [← hdeg α hα]; omega

/-- `I` is **gcd-free** if `I ≠ ⊥` and for every `v : V` some minimal exponent has `α v = 0`. -/
def IsGcdFree (I : Ideal (MvPolynomial V R)) : Prop :=
  I ≠ ⊥ ∧ ∀ v : V, ∃ α ∈ minimalMonomialExponents I, α v = 0

/-- Definitional unfolding of `MvPolynomial.IsGcdFree`. -/
lemma isGcdFree_def (I : Ideal (MvPolynomial V R)) :
    IsGcdFree I = (I ≠ ⊥ ∧ ∀ v : V, ∃ α ∈ minimalMonomialExponents I, α v = 0) := (rfl)

/-- Characterization of `MvPolynomial.IsGcdFree`. -/
@[grind =] theorem isGcdFree_iff (I : Ideal (MvPolynomial V R)) :
    IsGcdFree I ↔ I ≠ ⊥ ∧ ∀ v : V, ∃ α ∈ minimalMonomialExponents I, α v = 0 := Iff.rfl

/-- Every gcd-free ideal is nonzero. -/
theorem IsGcdFree.ne_bot {I : Ideal (MvPolynomial V R)} (hgcd : IsGcdFree I) : I ≠ ⊥ := hgcd.1

/-- For any `v : V`, a gcd-free ideal has a minimal monomial exponent vanishing at `v`. -/
theorem IsGcdFree.exists_apply_eq_zero {I : Ideal (MvPolynomial V R)} (hgcd : IsGcdFree I)
    (v : V) : ∃ α ∈ minimalMonomialExponents I, α v = 0 := hgcd.2 v

/-- A proper gcd-free monomial ideal forces `V` to be nontrivial. -/
theorem IsGcdFree.nontrivial_of_ne_top {I : Ideal (MvPolynomial V R)} (hI : IsMonomialIdeal I)
    (hgcd : IsGcdFree I) (hne_top : I ≠ ⊤) : Nontrivial V := by
  obtain ⟨α, hα⟩ := hI.minimalMonomialExponents_nonempty hgcd.ne_bot
  obtain ⟨v, _⟩ := Finsupp.support_nonempty_iff.mpr (ne_zero_of_mem_minExp_ne_top hne_top hα)
  obtain ⟨β, hβ, hβv⟩ := hgcd.exists_apply_eq_zero v
  obtain ⟨w, hw⟩ := Finsupp.support_nonempty_iff.mpr (ne_zero_of_mem_minExp_ne_top hne_top hβ)
  exact ⟨⟨w, v, fun h ↦ Finsupp.mem_support_iff.mp hw (h ▸ hβv)⟩⟩

/-- On a `[Fintype V]`, a proper gcd-free monomial ideal forces `2 ≤ Fintype.card V`. -/
theorem IsGcdFree.two_le_card_of_ne_top [Fintype V] {I : Ideal (MvPolynomial V R)}
    (hI : IsMonomialIdeal I) (hgcd : IsGcdFree I) (hne_top : I ≠ ⊤) : 2 ≤ Fintype.card V :=
  have := hgcd.nontrivial_of_ne_top hI hne_top; Fintype.one_lt_card

/-- Over `[Nontrivial R]` and `[Fintype V]`, any proper gcd-free matroidal ideal generated in
degree `d` satisfies `1 ≤ d ∧ d < Fintype.card V`. -/
theorem IsMatroidalIdeal.one_le_degree_and_lt_card [Nontrivial R] [Fintype V]
    {I : Ideal (MvPolynomial V R)} (hI : IsMatroidalIdeal I) (hgcd : IsGcdFree I)
    (hne_top : I ≠ ⊤) {d : ℕ} (hdeg : ∀ α ∈ minimalMonomialExponents I, α.degree = d) :
    1 ≤ d ∧ d < Fintype.card V := by
  classical
  have hcard : 2 ≤ Fintype.card V := hgcd.two_le_card_of_ne_top hI.1.isMonomialIdeal hne_top
  obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨α, hα, hαv₀⟩ := hgcd.exists_apply_eq_zero v₀
  have h1 : 1 ≤ d := hdeg α hα ▸ Nat.pos_of_ne_zero fun h0 ↦
    ne_zero_of_mem_minExp_ne_top hne_top hα ((Finsupp.degree_eq_zero_iff α).mp h0)
  have hlt : d < Fintype.card V := by
    rw [← hdeg α hα, Finsupp.degree_eq_sum,
      ← Finset.add_sum_erase Finset.univ α (Finset.mem_univ v₀), hαv₀, zero_add]
    calc ∑ v ∈ Finset.univ.erase v₀, α v
        ≤ ∑ _v ∈ Finset.univ.erase v₀, 1 :=
          Finset.sum_le_sum fun v _ ↦ hI.le_one_of_mem_minimalMonomialExponents hα v
      _ < Fintype.card V := by simp; omega
  exact ⟨h1, hlt⟩
end PolymatroidalDefs

/-! ### 2. Herzog–Hibi Symmetric Exchange and `BasePolymatroid` Bridge -/

section HerzogHibiExchange

private noncomputable def finsuppIntDist {α : Type*} [DecidableEq α] (u v : α →₀ ℤ) : ℕ :=
  ∑ e ∈ u.support ∪ v.support, (u e - v e).natAbs

private lemma finsuppIntDist_comm {α : Type*} [DecidableEq α] (u v : α →₀ ℤ) :
    finsuppIntDist u v = finsuppIntDist v u := by
  simp only [finsuppIntDist, Finset.union_comm u.support v.support]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [← Int.natAbs_neg, neg_sub]

private lemma finsuppIntDist_eq_sum_of_subset {α : Type*} [DecidableEq α] {u v : α →₀ ℤ}
    {S : Finset α} (hS : u.support ∪ v.support ⊆ S) :
    finsuppIntDist u v = ∑ e ∈ S, (u e - v e).natAbs := by
  rw [finsuppIntDist]
  refine Finset.sum_subset hS fun e _ he ↦ ?_
  rw [Finsupp.notMem_support_iff.mp (fun h ↦ he (Finset.mem_union_left _ h)),
    Finsupp.notMem_support_iff.mp (fun h ↦ he (Finset.mem_union_right _ h)), sub_zero,
    Int.natAbs_zero]

private lemma finsuppIntDist_elemStep_right {α : Type*} [DecidableEq α] (u v : α →₀ ℤ) {j l : α}
    (huj : u j < v j) (hvl : v l < u l) :
    finsuppIntDist u (v - Finsupp.single j 1 + Finsupp.single l 1) + 2 = finsuppIntDist u v := by
  let v' := v - Finsupp.single j 1 + Finsupp.single l 1
  let S := u.support ∪ v.support ∪ v'.support ∪ {j, l}
  have hjS : j ∈ S := by simp [S]
  have hjl : j ≠ l := fun h ↦ by subst h; omega
  have hl' : l ∈ S.erase j := Finset.mem_erase.mpr ⟨hjl.symm, by simp [S]⟩
  rw [finsuppIntDist_eq_sum_of_subset (S := S) (Finset.union_subset
      (Finset.subset_union_left.trans Finset.subset_union_left |>.trans Finset.subset_union_left)
      (Finset.subset_union_right.trans Finset.subset_union_left)),
    finsuppIntDist_eq_sum_of_subset (S := S) (Finset.subset_union_left.trans
      Finset.subset_union_left),
    ← Finset.add_sum_erase S _ hjS, ← Finset.add_sum_erase (S.erase j) _ hl',
    ← Finset.add_sum_erase S _ hjS, ← Finset.add_sum_erase (S.erase j) _ hl']
  have hrest : ∑ e ∈ (S.erase j).erase l, (u e - v' e).natAbs =
      ∑ e ∈ (S.erase j).erase l, (u e - v e).natAbs := Finset.sum_congr rfl fun e he ↦ by
    have hel : e ≠ l := (Finset.mem_erase.mp he).1
    have hej : e ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
    simp [v', hej.symm, hel.symm]
  have hv'j : v' j = v j - 1 := by simp [v', hjl]
  have hv'l : v' l = v l + 1 := by simp [v', hjl.symm]
  rw [hrest, hv'j, hv'l]; omega

private lemma symm_exchange_of_oneSided_finsuppInt {α : Type*} {B : Set (α →₀ ℤ)}
    (hexch : ∀ u ∈ B, ∀ v ∈ B, ∀ i : α, v i < u i →
      ∃ j : α, u j < v j ∧ u - Finsupp.single i 1 + Finsupp.single j 1 ∈ B)
    {u v : α →₀ ℤ} (hu : u ∈ B) (hv : v ∈ B) {i : α} (hvi : v i < u i) :
    ∃ j : α, u j < v j ∧ u - Finsupp.single i 1 + Finsupp.single j 1 ∈ B ∧
      v - Finsupp.single j 1 + Finsupp.single i 1 ∈ B := by
  classical
  suffices key : ∀ (n : ℕ) (u v : α →₀ ℤ), u ∈ B → v ∈ B → ∀ i : α, v i < u i →
      finsuppIntDist u v = n → ∃ j : α, u j < v j ∧
        u - Finsupp.single i 1 + Finsupp.single j 1 ∈ B ∧
        v - Finsupp.single j 1 + Finsupp.single i 1 ∈ B from key _ u v hu hv i hvi rfl
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u v hu hv i hvi hdist
    obtain ⟨j, huj, hu'B⟩ := hexch u hu v hv i hvi
    by_cases hji_mem : v - Finsupp.single j 1 + Finsupp.single i 1 ∈ B
    · exact ⟨j, huj, hu'B, hji_mem⟩
    · obtain ⟨l, hvl, hv'B⟩ := hexch v hv u hu j huj
      let v' := v - Finsupp.single j 1 + Finsupp.single l 1
      have hli : l ≠ i := fun h ↦ hji_mem (h ▸ hv'B)
      have hlj : l ≠ j := fun h ↦ by subst h; omega
      have hij : i ≠ j := fun h ↦ by subst h; omega
      have hdist' : finsuppIntDist u v' + 2 = n :=
        (finsuppIntDist_elemStep_right u v huj hvl).trans hdist
      obtain ⟨m, hum, hu''B, hwB⟩ := ih _ (by omega) u v' hu hv'B i
        (by simpa [v', hij.symm, hli] using hvi) rfl
      let w := v' - Finsupp.single m 1 + Finsupp.single i 1
      have hv'l : v' l = v l + 1 := by simp [v', hlj]
      have hml : m ≠ l := fun h ↦ by subst h; omega
      have hvm : v' m ≤ v m := by simp [v', Finsupp.single_apply, hml.symm]; split_ifs <;> omega
      have hwl : w l = v' l := by simp [w, hml.symm, hli.symm]
      obtain ⟨r, hwr, hw'B⟩ := hexch w hwB v hv l (by omega)
      have hr_mem : r = j ∨ r = m := by
        by_contra hr_not; push Not at hr_not
        have hr1 : v r ≤ v' r := by simp [v', Finsupp.single_apply, hr_not.1]; split_ifs <;> omega
        have hr2 : v' r ≤ w r := by simp [w, Finsupp.single_apply, hr_not.2]; split_ifs <;> omega
        omega
      rcases hr_mem with rfl | rfl
      · exact ⟨m, lt_of_lt_of_le hum hvm, hu''B, (by simp only [w, v']; abel :
          w - Finsupp.single l 1 + Finsupp.single r 1 =
            v - Finsupp.single m 1 + Finsupp.single i 1) ▸ hw'B⟩
      · exact False.elim (hji_mem ((by simp only [w, v']; abel :
          w - Finsupp.single l 1 + Finsupp.single r 1 =
            v - Finsupp.single j 1 + Finsupp.single i 1) ▸ hw'B))

private noncomputable def resFinset {α : Type*} [DecidableEq α] (E : Finset α) (a : α → ℤ) :
    α →₀ ℤ :=
  Finsupp.onFinset E (fun e ↦ if e ∈ E then a e else 0) fun e hne ↦ by
    by_contra he; simp [he] at hne

private lemma resFinset_apply {α : Type*} [DecidableEq α] {E : Finset α} (a : α → ℤ) (e : α) :
    resFinset E a e = if e ∈ E then a e else 0 := by simp [resFinset]

private lemma resFinset_elemStep {α : Type*} [DecidableEq α] {E : Finset α} (a : α → ℤ) {i j : α}
    (hi : i ∈ E) (hj : j ∈ E) :
    resFinset E (BasePolymatroid.elemStep a i j) =
      resFinset E a - Finsupp.single i 1 + Finsupp.single j 1 := by
  ext e; simp only [resFinset_apply, BasePolymatroid.elemStep_apply, Finsupp.add_apply,
    Finsupp.sub_apply, Finsupp.single_apply]
  split_ifs <;> subst_vars <;> first | contradiction | rfl

private lemma resFinset_step_recover {α : Type*} [DecidableEq α] {E : Finset α}
    {c c' : α → ℤ} {x y : α} (hx : x ∈ E) (hy : y ∈ E) (hc : ∀ e ∉ E, c e = 0)
    (hc' : ∀ e ∉ E, c' e = 0)
    (heq : resFinset E c' = resFinset E c - Finsupp.single x 1 + Finsupp.single y 1) :
    c' = BasePolymatroid.elemStep c x y := by
  ext e; by_cases he : e ∈ E
  · have h := congrFun (congrArg DFunLike.coe heq) e
    simp only [resFinset_apply, he, ↓reduceIte, Finsupp.add_apply, Finsupp.sub_apply,
      Finsupp.single_apply] at h
    rw [BasePolymatroid.elemStep_apply]; simp only [h]
    split_ifs <;> subst_vars <;> first | contradiction | rfl
  · rw [hc' e he, BasePolymatroid.elemStep_apply_of_ne c
      (fun h : e = x ↦ he (h ▸ hx)) (fun h : e = y ↦ he (h ▸ hy)), hc e he]

private lemma finset_hex_to_finsuppInt {α : Type*} [DecidableEq α] {E : Finset α}
    {B : Finset (α → ℤ)}
    (hex : ∀ a ∈ B, ∀ b ∈ B, ∀ k ∈ E, b k < a k →
      ∃ j ∈ E, a j < b j ∧ BasePolymatroid.elemStep a k j ∈ B) :
    ∀ u ∈ resFinset E '' (B : Set (α → ℤ)), ∀ v ∈ resFinset E '' (B : Set (α → ℤ)), ∀ k : α,
      v k < u k → ∃ j : α, u j < v j ∧
        u - Finsupp.single k 1 + Finsupp.single j 1 ∈ resFinset E '' (B : Set (α → ℤ)) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ k hvk
  have hkE : k ∈ E := by by_contra hk; simp [resFinset_apply, hk] at hvk
  simp only [resFinset_apply, hkE, ↓reduceIte] at hvk
  obtain ⟨j, hjE, huj, hu'B⟩ := hex u hu v hv k hkE hvk
  exact ⟨j, by simpa [resFinset_apply, hjE] using huj,
    ⟨BasePolymatroid.elemStep u k j, hu'B, resFinset_elemStep u hkE hjE⟩⟩

private noncomputable def toIntFinsupp {α : Type*} (u : α →₀ ℕ) : α →₀ ℤ := u.mapRange Int.ofNat rfl

private lemma toIntFinsupp_injective {α : Type*} :
    Function.Injective (toIntFinsupp (α := α)) := fun _ _ h ↦ by
  ext a; exact Int.ofNat.inj (Finsupp.ext_iff.mp h a)

private lemma toIntFinsupp_step {α : Type*} {u : α →₀ ℕ} {i j : α} (hi : 1 ≤ u i) :
    toIntFinsupp (u - Finsupp.single i 1 + Finsupp.single j 1) =
      toIntFinsupp u - Finsupp.single i 1 + Finsupp.single j 1 := by
  classical ext k
  rcases eq_or_ne k i with rfl | hki <;> rcases eq_or_ne k j with rfl | hkj <;>
    simp [toIntFinsupp, *]

private lemma toIntFinsupp_hex {V R : Type*} [CommSemiring R] {I : Ideal (MvPolynomial V R)}
    (hI : IsPolymatroidalIdeal I) :
    ∀ u ∈ toIntFinsupp '' minimalMonomialExponents I,
    ∀ v ∈ toIntFinsupp '' minimalMonomialExponents I, ∀ k : V, v k < u k →
      ∃ j : V, u j < v j ∧ u - Finsupp.single k 1 + Finsupp.single j 1 ∈
        toIntFinsupp '' minimalMonomialExponents I := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ k hvk
  obtain ⟨j, huj, hu'⟩ := hI.2 u hu v hv k (Int.ofNat_lt.mp hvk)
  exact ⟨j, Int.ofNat_lt.mpr huj, u - Finsupp.single k 1 + Finsupp.single j 1, hu',
    toIntFinsupp_step (by have := Int.ofNat_lt.mp hvk; omega)⟩

/-- **Herzog–Hibi Symmetric Exchange Theorem (`[HH1, Lem 2.1]`)** on `Finset (α → ℤ)`. -/
theorem isBasePolymatroidSet_of_oneSidedExchange {α : Type*} {E : Finset α} {B : Finset (α → ℤ)}
    (hne : B.Nonempty) (hsupp : ∀ a ∈ B, ∀ e ∉ E, a e = 0)
    (hsum : ∀ a ∈ B, ∀ b ∈ B, ∑ e ∈ E, a e = ∑ e ∈ E, b e)
    (hexch : ∀ a ∈ B, ∀ b ∈ B, ∀ i ∈ E, b i < a i →
      ∃ j ∈ E, a j < b j ∧ BasePolymatroid.elemStep a i j ∈ B) :
    BasePolymatroid.IsBasePolymatroidSet E B where
  nonempty := hne; support := hsupp; sum_eq := hsum
  exchange := fun a ha b hb i hi hbi ↦ by
    classical
    obtain ⟨j, huj, ⟨a', ha'B, ha'eq⟩, ⟨b', hb'B, hb'eq⟩⟩ :=
      symm_exchange_of_oneSided_finsuppInt (finset_hex_to_finsuppInt hexch)
        ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (i := i)
        (by simp only [resFinset_apply, hi, ↓reduceIte]; exact hbi)
    have hjE : j ∈ E := by by_contra hj; simp [resFinset_apply, hj] at huj
    simp only [resFinset_apply, hjE, ↓reduceIte] at huj
    exact ⟨j, hjE, huj,
      resFinset_step_recover hi hjE (hsupp a ha) (hsupp a' ha'B) ha'eq ▸ ha'B,
      resFinset_step_recover hjE hi (hsupp b hb) (hsupp b' hb'B) hb'eq ▸ hb'B⟩

/-- **Symmetric exchange for polymatroidal ideals** (valid for arbitrary variable types `V`). -/
theorem IsPolymatroidalIdeal.symmetric_exchange {V R : Type*} [CommSemiring R]
    {I : Ideal (MvPolynomial V R)} (hI : IsPolymatroidalIdeal I)
    {α β : V →₀ ℕ} (hα : α ∈ minimalMonomialExponents I) (hβ : β ∈ minimalMonomialExponents I)
    {i : V} (hi : β i < α i) :
    ∃ j : V, α j < β j ∧
      α - Finsupp.single i 1 + Finsupp.single j 1 ∈ minimalMonomialExponents I ∧
      β - Finsupp.single j 1 + Finsupp.single i 1 ∈ minimalMonomialExponents I := by
  obtain ⟨j, haj, ⟨α', hα', hα'eq⟩, ⟨β', hβ', hβ'eq⟩⟩ :=
    symm_exchange_of_oneSided_finsuppInt (toIntFinsupp_hex hI)
      ⟨α, hα, rfl⟩ ⟨β, hβ, rfl⟩ (Int.ofNat_lt.mpr hi)
  exact ⟨j, Int.ofNat_lt.mp haj,
    toIntFinsupp_injective (hα'eq.trans (toIntFinsupp_step (by omega)).symm) ▸ hα',
    toIntFinsupp_injective (hβ'eq.trans (toIntFinsupp_step
      (by have := Int.ofNat_lt.mp haj; omega)).symm) ▸ hβ'⟩

section BaseBridge
variable {V R : Type*} [CommSemiring R]

/-- The finite set of integer vectors `(fun v ↦ (α v : ℤ))` arising from minimal exponents. -/
noncomputable def polymatroidBaseSet [Finite V] (I : Ideal (MvPolynomial V R)) :
    Finset (V → ℤ) := by
  classical exact (minimalMonomialFinset I).image fun α v ↦ (α v : ℤ)

/-- Definitional unfolding of `MvPolynomial.polymatroidBaseSet`. -/
lemma polymatroidBaseSet_def [Finite V] (I : Ideal (MvPolynomial V R)) : polymatroidBaseSet I =
    by classical exact (minimalMonomialFinset I).image fun α v ↦ (α v : ℤ) := (rfl)

/-- Membership characterization for `MvPolynomial.polymatroidBaseSet`. -/
@[simp, grind =] theorem mem_polymatroidBaseSet_iff [Finite V] {I : Ideal (MvPolynomial V R)}
    {a : V → ℤ} :
    a ∈ polymatroidBaseSet I ↔ ∃ α ∈ minimalMonomialExponents I, (fun v ↦ (α v : ℤ)) = a := by
  classical rw [polymatroidBaseSet_def, Finset.mem_image]; simp only [mem_minimalMonomialFinset_iff]

/-- If `I ≠ ⊥` is polymatroidal on `[Fintype V]`, then `polymatroidBaseSet I` satisfies
`BasePolymatroid.IsBasePolymatroidSet Finset.univ`. -/
theorem isBasePolymatroidSet_polymatroidBaseSet [Fintype V] {I : Ideal (MvPolynomial V R)}
    (hI : IsPolymatroidalIdeal I) (hne : I ≠ ⊥) :
    BasePolymatroid.IsBasePolymatroidSet Finset.univ (polymatroidBaseSet I) := by
  classical
  obtain ⟨d, hd⟩ := hI.exists_isGeneratedInSingleDegree
  obtain ⟨α₀, hα₀⟩ := hI.minimalMonomialExponents_nonempty hne
  refine isBasePolymatroidSet_of_oneSidedExchange
    ⟨fun v ↦ (α₀ v : ℤ), mem_polymatroidBaseSet_iff.mpr ⟨α₀, hα₀, rfl⟩⟩
    (fun _ _ _ he ↦ False.elim (he (Finset.mem_univ _))) (fun a ha b hb ↦ ?_)
    (fun a ha b hb i _ hbi ↦ ?_)
  · obtain ⟨α, hα, rfl⟩ := mem_polymatroidBaseSet_iff.mp ha
    obtain ⟨β, hβ, rfl⟩ := mem_polymatroidBaseSet_iff.mp hb
    have hsum : ∀ γ ∈ minimalMonomialExponents I, ∑ v : V, (γ v : ℤ) = (d : ℤ) := fun γ hγ ↦ by
      exact_mod_cast (by rw [← hd.2 γ hγ, Finsupp.degree_eq_sum] : ∑ v : V, γ v = d)
    exact (hsum α hα).trans (hsum β hβ).symm
  · obtain ⟨α, hα, rfl⟩ := mem_polymatroidBaseSet_iff.mp ha
    obtain ⟨β, hβ, rfl⟩ := mem_polymatroidBaseSet_iff.mp hb
    have hbi_nat : β i < α i := Int.ofNat_lt.mp hbi
    obtain ⟨j, haj, hstep⟩ := hI.2 α hα β hβ i hbi_nat
    refine ⟨j, Finset.mem_univ j, Int.ofNat_lt.mpr haj, mem_polymatroidBaseSet_iff.mpr
      ⟨α - Finsupp.single i 1 + Finsupp.single j 1, hstep, ?_⟩⟩
    ext k; rcases eq_or_ne k i with rfl | hki <;> rcases eq_or_ne k j with rfl | hkj <;>
      simp [BasePolymatroid.elemStep_apply, *] <;> omega

/-- The signed integer `BasePolymatroid` associated to a nonzero polymatroidal ideal `I`. -/
noncomputable def toBasePolymatroid [Fintype V] (I : Ideal (MvPolynomial V R))
    (hI : IsPolymatroidalIdeal I) (hne : I ≠ ⊥) : BasePolymatroid V :=
  BasePolymatroid.ofBaseSet Finset.univ (polymatroidBaseSet I)
    (isBasePolymatroidSet_polymatroidBaseSet hI hne)

/-- The ground set of `toBasePolymatroid I hI hne` is `Finset.univ`. -/
@[simp, grind =] theorem toBasePolymatroid_E [Fintype V] (I : Ideal (MvPolynomial V R))
    (hI : IsPolymatroidalIdeal I) (hne : I ≠ ⊥) :
    (toBasePolymatroid I hI hne).E = Finset.univ := (rfl)

/-- The integer bases of `toBasePolymatroid I hI hne` coincide with `polymatroidBaseSet I`. -/
@[simp, grind =] theorem toBasePolymatroid_basesFinset [Fintype V] (I : Ideal (MvPolynomial V R))
    (hI : IsPolymatroidalIdeal I) (hne : I ≠ ⊥) :
    (toBasePolymatroid I hI hne).basesFinset = polymatroidBaseSet I :=
  BasePolymatroid.ofBaseSet_basesFinset _ _ _

variable (R) in
/-- The monomial ideal generated by the nonnegative integer bases of `P : BasePolymatroid V`. -/
noncomputable def basePolymatroidIdeal [Finite V] (P : BasePolymatroid V) :
    Ideal (MvPolynomial V R) :=
  Ideal.span ((fun a : V → ℤ ↦
    monomial (Finsupp.equivFunOnFinite.symm fun v ↦ (a v).toNat) (1 : R)) ''
      (P.basesFinset : Set (V → ℤ)))

variable (R) in
/-- Definitional unfolding of `MvPolynomial.basePolymatroidIdeal`. -/
lemma basePolymatroidIdeal_def [Finite V] (P : BasePolymatroid V) : basePolymatroidIdeal R P =
    Ideal.span ((fun a : V → ℤ ↦
      monomial (Finsupp.equivFunOnFinite.symm fun v ↦ (a v).toNat) (1 : R)) ''
        (P.basesFinset : Set (V → ℤ))) := (rfl)

/-- `basePolymatroidIdeal R P` is always a monomial ideal. -/
theorem isMonomialIdeal_basePolymatroidIdeal [Finite V] (P : BasePolymatroid V) :
    IsMonomialIdeal (basePolymatroidIdeal R P) := by
  rw [basePolymatroidIdeal_def, ← Set.image_image (g := fun α : V →₀ ℕ ↦ monomial α (1 : R))]
  exact isMonomialIdeal_span_monomial_image _

private lemma basePolymatroid_degree_toNat [Finite V] {P : BasePolymatroid V}
    (hnn : ∀ a ∈ P.basesFinset, ∀ v : V, 0 ≤ a v) {a : V → ℤ} (ha : a ∈ P.basesFinset) :
    (Finsupp.equivFunOnFinite.symm fun v ↦ (a v).toNat).degree = (P.rk P.E).toNat := by
  let _ := Fintype.ofFinite V
  have haB := BasePolymatroid.mem_basesFinset_iff.mp ha
  have hsum_int : ((∑ v : V, (a v).toNat : ℕ) : ℤ) = P.rk P.E := by
    rw [Nat.cast_sum]
    calc ∑ v : V, ((a v).toNat : ℤ)
        = ∑ v : V, a v := Finset.sum_congr rfl fun v _ ↦ Int.toNat_of_nonneg (hnn a ha v)
      _ = ∑ v ∈ P.E, a v :=
          (Finset.sum_subset (Finset.subset_univ P.E) fun v _ hv ↦
            haB.apply_eq_zero_of_notMem hv).symm
      _ = P.rk P.E := haB.sum_ground_eq_rk
  rw [Finsupp.degree_eq_sum]; simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
  exact Int.ofNat.inj (show ((∑ v : V, (a v).toNat : ℕ) : ℤ) = ((P.rk P.E).toNat : ℤ) by
    rw [hsum_int, Int.toNat_of_nonneg (hsum_int ▸ Int.natCast_nonneg _)])

/-- Minimal monomial exponents of `basePolymatroidIdeal R P` when bases are nonnegative. -/
theorem minimalMonomialExponents_basePolymatroidIdeal [Finite V] [Nontrivial R]
    (P : BasePolymatroid V) (hnn : ∀ a ∈ P.basesFinset, ∀ v : V, 0 ≤ a v) :
    minimalMonomialExponents (basePolymatroidIdeal R P) =
      (fun a : V → ℤ ↦ Finsupp.equivFunOnFinite.symm fun v ↦ (a v).toNat) ''
        (P.basesFinset : Set (V → ℤ)) := by
  refine minimalMonomialExponents_eq_of_span_same_degree (d := (P.rk P.E).toNat)
    (by rw [basePolymatroidIdeal_def, Set.image_image]) ?_
  rintro _ ⟨a, ha, rfl⟩; exact basePolymatroid_degree_toNat hnn ha

/-- Any `BasePolymatroid V` with nonnegative bases induces a polymatroidal ideal. -/
theorem isPolymatroidalIdeal_basePolymatroidIdeal [Finite V] [Nontrivial R]
    (P : BasePolymatroid V) (hnn : ∀ a ∈ P.basesFinset, ∀ v : V, 0 ≤ a v) :
    IsPolymatroidalIdeal (basePolymatroidIdeal R P) := by
  have hmin := minimalMonomialExponents_basePolymatroidIdeal (R := R) P hnn
  refine ⟨⟨(P.rk P.E).toNat, isMonomialIdeal_basePolymatroidIdeal P, fun α hα ↦ ?_⟩,
    fun α hα β hβ i hi ↦ ?_⟩
  · rw [hmin] at hα; obtain ⟨a, ha, rfl⟩ := hα; exact basePolymatroid_degree_toNat hnn ha
  · rw [hmin] at hα hβ; obtain ⟨a, ha, rfl⟩ := hα; obtain ⟨b, hb, rfl⟩ := hβ
    have haB := BasePolymatroid.mem_basesFinset_iff.mp ha
    have hbB := BasePolymatroid.mem_basesFinset_iff.mp hb
    have hbi : b i < a i := by
      have := Int.toNat_of_nonneg (hnn a ha i); have := Int.toNat_of_nonneg (hnn b hb i)
      change (b i).toNat < (a i).toNat at hi; omega
    have hiE : i ∈ P.E := by
      by_contra hi_not
      rw [haB.apply_eq_zero_of_notMem hi_not, hbB.apply_eq_zero_of_notMem hi_not] at hbi
      exact lt_irrefl _ hbi
    obtain ⟨j, _, haj, hstep, _⟩ := P.isBasePolymatroidSet_basesFinset.exchange a ha b hb i hiE hbi
    have hij : i ≠ j := fun h ↦ by subst h; omega
    have haj_nat : (a j).toNat < (b j).toNat := by
      have := Int.toNat_of_nonneg (hnn a ha j); have := Int.toNat_of_nonneg (hnn b hb j); omega
    refine ⟨j, haj_nat, hmin ▸ ⟨BasePolymatroid.elemStep a i j, hstep, ?_⟩⟩
    ext k; rw [Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.add_apply, Finsupp.tsub_apply,
      Finsupp.equivFunOnFinite_symm_apply_apply]
    have := hnn a ha k; have := hnn b hb k
    rcases eq_or_ne k i with rfl | hki <;> rcases eq_or_ne k j with rfl | hkj
    · exact absurd rfl hij
    · rw [BasePolymatroid.elemStep_apply_left a hij, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hkj]; omega
    · rw [BasePolymatroid.elemStep_apply_right a hij, Finsupp.single_eq_of_ne hki,
        Finsupp.single_eq_same]; omega
    · rw [BasePolymatroid.elemStep_apply_of_ne a hki hkj, Finsupp.single_eq_of_ne hki,
        Finsupp.single_eq_of_ne hkj]; omega

/-- Round-trip identity: `basePolymatroidIdeal R (toBasePolymatroid I hI hne) = I`. -/
@[simp] theorem basePolymatroidIdeal_toBasePolymatroid [Fintype V] (I : Ideal (MvPolynomial V R))
    (hI : IsPolymatroidalIdeal I) (hne : I ≠ ⊥) :
    basePolymatroidIdeal R (toBasePolymatroid I hI hne) = I := by
  rw [basePolymatroidIdeal_def, toBasePolymatroid_basesFinset]
  conv_rhs => rw [hI.isMonomialIdeal.eq_span_minimalMonomialExponents]
  congr 1; ext p; simp only [Set.mem_image, Finset.mem_coe, mem_polymatroidBaseSet_iff]
  constructor
  · rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩; refine ⟨α, hα, congrArg (monomial · (1 : R)) (by ext; simp)⟩
  · rintro ⟨α, hα, rfl⟩; refine ⟨_, ⟨α, hα, rfl⟩, congrArg (monomial · (1 : R)) (by ext; simp)⟩

/-- Round-trip identity: if `P.E = Finset.univ` and `P` has nonnegative bases, then
`toBasePolymatroid (basePolymatroidIdeal R P) ... = P`. -/
theorem toBasePolymatroid_basePolymatroidIdeal [Fintype V] [Nontrivial R]
    (P : BasePolymatroid V) (hE : P.E = Finset.univ) (hnn : ∀ a ∈ P.basesFinset, ∀ v : V, 0 ≤ a v) :
    toBasePolymatroid (basePolymatroidIdeal R P)
      (isPolymatroidalIdeal_basePolymatroidIdeal P hnn)
      (fun hbot ↦ by
        obtain ⟨a, ha⟩ := P.basesFinset_nonempty
        have hmem : monomial (Finsupp.equivFunOnFinite.symm fun v ↦ (a v).toNat) (1 : R) ∈
            (⊥ : Ideal (MvPolynomial V R)) :=
          hbot ▸ basePolymatroidIdeal_def R P ▸ Ideal.subset_span ⟨a, ha, rfl⟩
        exact (monomial_eq_zero.not.mpr one_ne_zero) (Ideal.mem_bot.mp hmem)) = P := by
  refine BasePolymatroid.ext_basesFinset hE.symm ?_
  rw [toBasePolymatroid_basesFinset]; ext b
  rw [mem_polymatroidBaseSet_iff, minimalMonomialExponents_basePolymatroidIdeal P hnn]
  refine ⟨?_, fun hb ↦ ⟨_, ⟨b, hb, rfl⟩, by ext v; simp [Int.toNat_of_nonneg (hnn b hb v)]⟩⟩
  rintro ⟨_, ⟨a, ha, rfl⟩, h⟩
  have hba : b = a := by ext v; simpa [Int.toNat_of_nonneg (hnn a ha v)] using (congrFun h v).symm
  exact hba ▸ ha
end BaseBridge
end HerzogHibiExchange

/-! ### 3. Minkowski Sum, Product, and Power Closure (`[CH, Thm 5.3]`) -/

section MinkowskiAndClosure

private lemma minkowskiSum_oneSidedExchange_finsuppInt {α : Type*} {B₁ B₂ : Set (α →₀ ℤ)}
    (hex₁ : ∀ u ∈ B₁, ∀ v ∈ B₁, ∀ i : α, v i < u i →
      ∃ j : α, u j < v j ∧ u - Finsupp.single i 1 + Finsupp.single j 1 ∈ B₁)
    (hex₂ : ∀ u ∈ B₂, ∀ v ∈ B₂, ∀ i : α, v i < u i →
      ∃ j : α, u j < v j ∧ u - Finsupp.single i 1 + Finsupp.single j 1 ∈ B₂)
    {a b : α →₀ ℤ} (ha : a ∈ Set.image2 (· + ·) B₁ B₂) (hb : b ∈ Set.image2 (· + ·) B₁ B₂)
    {i : α} (hi : b i < a i) :
    ∃ j : α, a j < b j ∧
      a - Finsupp.single i 1 + Finsupp.single j 1 ∈ Set.image2 (· + ·) B₁ B₂ := by
  classical
  obtain ⟨u₀, hu₀, v₀, hv₀, ha_eq⟩ := ha; obtain ⟨u₂, hu₂, v₂, hv₂, hb_eq⟩ := hb
  let Φ : (α →₀ ℤ) → (α →₀ ℤ) → ℕ := fun u v ↦ finsuppIntDist u u₂ + finsuppIntDist v v₂
  have hDec_ex : ∃ m : ℕ, ∃ u ∈ B₁, ∃ v ∈ B₂, u + v = a ∧ Φ u v = m :=
    ⟨Φ u₀ v₀, u₀, hu₀, v₀, hv₀, ha_eq, rfl⟩
  obtain ⟨u₁, hu₁, v₁, hv₁, h₁_sum, h₁_phi⟩ := Nat.find_spec hDec_ex
  have h₁_min : ∀ u ∈ B₁, ∀ v ∈ B₂, u + v = a → Φ u₁ v₁ ≤ Φ u v := fun u hu v hv huv ↦
    h₁_phi ▸ Nat.find_min' hDec_ex ⟨u, hu, v, hv, huv, rfl⟩
  have step_ex : ∀ u ∈ B₁, ∀ v ∈ B₂, ∀ x : α →₀ ℤ, ∀ k : α, u + v = x →
      u₂ k + v₂ k < u k + v k → ∃ u' ∈ B₁, ∃ v' ∈ B₂, ∃ m : α,
        u' + v' = x - Finsupp.single k 1 + Finsupp.single m 1 ∧ Φ u' v' + 2 = Φ u v := by
    intro u hu v hv x k hsum hlt
    rcases lt_or_ge (u₂ k) (u k) with hu_lt | hu_ge
    · obtain ⟨m, hum, hu'B⟩ := hex₁ u hu u₂ hu₂ k hu_lt
      have hdec := finsuppIntDist_elemStep_right u₂ u hu_lt hum
      rw [← finsuppIntDist_comm _ u₂, ← finsuppIntDist_comm u u₂] at hdec
      exact ⟨_, hu'B, v, hv, m, by rw [← hsum]; abel, by dsimp only [Φ]; omega⟩
    · have hvk_lt : v₂ k < v k := by omega
      obtain ⟨m, hvm, hv'B⟩ := hex₂ v hv v₂ hv₂ k hvk_lt
      have hdec := finsuppIntDist_elemStep_right v₂ v hvk_lt hvm
      rw [← finsuppIntDist_comm _ v₂, ← finsuppIntDist_comm v v₂] at hdec
      exact ⟨u, hu, _, hv'B, m, by rw [← hsum]; abel, by dsimp only [Φ]; omega⟩
  have hCand_ex : ∃ m : ℕ, ∃ u' ∈ B₁, ∃ v' ∈ B₂, ∃ k : α,
      u' + v' = a - Finsupp.single i 1 + Finsupp.single k 1 ∧ Φ u' v' = m ∧ m < Φ u₁ v₁ := by
    obtain ⟨u', hu', v', hv', k, heq, hdec⟩ := step_ex u₁ hu₁ v₁ hv₁ a i h₁_sum (by
      have h1 : u₁ i + v₁ i = a i := by rw [← h₁_sum, Finsupp.add_apply]
      have h2 : u₂ i + v₂ i = b i := by rw [← hb_eq, Finsupp.add_apply]
      omega)
    exact ⟨Φ u' v', u', hu', v', hv', k, heq, rfl, by omega⟩
  obtain ⟨u', hu'B, v', hv'B, k, hcand_sum, hcand_phi, hcand_lt⟩ := Nat.find_spec hCand_ex
  have hcand_min : ∀ u'' ∈ B₁, ∀ v'' ∈ B₂, ∀ m : α,
      u'' + v'' = a - Finsupp.single i 1 + Finsupp.single m 1 →
      Φ u'' v'' < Φ u₁ v₁ → Φ u' v' ≤ Φ u'' v'' := fun u'' hu'' v'' hv'' m hm hlt ↦
    hcand_phi ▸ Nat.find_min' hCand_ex ⟨u'', hu'', v'', hv'', m, hm, rfl, hlt⟩
  have hki : k ≠ i := by
    rintro rfl; simp only [sub_add_cancel] at hcand_sum
    have := h₁_min u' hu'B v' hv'B hcand_sum; omega
  have hak : a k < b k := by
    by_contra hnot; have hbk : b k ≤ a k := not_lt.mp hnot
    have hlt_k : u₂ k + v₂ k < u' k + v' k := by
      have h1 := congrFun (congrArg DFunLike.coe hcand_sum) k
      have h2 : u₂ k + v₂ k = b k := by rw [← hb_eq, Finsupp.add_apply]
      rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.sub_apply,
        Finsupp.single_eq_of_ne hki, Finsupp.single_eq_same, sub_zero] at h1; omega
    obtain ⟨u'', hu''B, v'', hv''B, m, heq, hdec⟩ := step_ex u' hu'B v' hv'B _ k hcand_sum hlt_k
    have := hcand_min u'' hu''B v'' hv''B m (by rw [heq]; abel) (by omega); omega
  exact ⟨k, hak, u', hu'B, v', hv'B, hcand_sum⟩

/-- **Conca–Herzog Minkowski-Sum Exchange Theorem (`[CH, Thm 5.3]`)** on `Finset (α → ℤ)`. -/
theorem minkowskiSum_oneSidedExchange {α : Type*} {E : Finset α} {B₁ B₂ : Finset (α → ℤ)}
    (hsupp₁ : ∀ a ∈ B₁, ∀ e ∉ E, a e = 0) (hsupp₂ : ∀ a ∈ B₂, ∀ e ∉ E, a e = 0)
    (hex₁ : ∀ a ∈ B₁, ∀ b ∈ B₁, ∀ i ∈ E, b i < a i →
      ∃ j ∈ E, a j < b j ∧ BasePolymatroid.elemStep a i j ∈ B₁)
    (hex₂ : ∀ a ∈ B₂, ∀ b ∈ B₂, ∀ i ∈ E, b i < a i →
      ∃ j ∈ E, a j < b j ∧ BasePolymatroid.elemStep a i j ∈ B₂) :
    let B₁₂ : Finset (α → ℤ) := by classical exact (B₁ ×ˢ B₂).image fun p ↦ p.1 + p.2
    ∀ a ∈ B₁₂, ∀ b ∈ B₁₂, ∀ i ∈ E, b i < a i →
      ∃ j ∈ E, a j < b j ∧ BasePolymatroid.elemStep a i j ∈ B₁₂ := by
  classical
  intro B₁₂ a ha b hb i hi hbi
  obtain ⟨⟨u₀, v₀⟩, huv₀, ha_eq⟩ := Finset.mem_image.mp (show a ∈ (B₁ ×ˢ B₂).image _ from ha)
  obtain ⟨⟨u₂, v₂⟩, huv₂, hb_eq⟩ := Finset.mem_image.mp (show b ∈ (B₁ ×ˢ B₂).image _ from hb)
  obtain ⟨hu₀, hv₀⟩ := Finset.mem_product.mp huv₀; obtain ⟨hu₂, hv₂⟩ := Finset.mem_product.mp huv₂
  dsimp only at ha_eq hb_eq hu₀ hv₀ hu₂ hv₂
  have hres_add : ∀ u v : α → ℤ, resFinset E u + resFinset E v = resFinset E (u + v) := fun u v ↦ by
    ext e; simp only [Finsupp.add_apply, resFinset_apply, Pi.add_apply]; split_ifs <;> rfl
  have ha' : resFinset E a ∈ Set.image2 (· + ·)
      (resFinset E '' (B₁ : Set (α → ℤ))) (resFinset E '' (B₂ : Set (α → ℤ))) :=
    ⟨_, ⟨u₀, hu₀, rfl⟩, _, ⟨v₀, hv₀, rfl⟩, by dsimp only; rw [hres_add, ha_eq]⟩
  have hb' : resFinset E b ∈ Set.image2 (· + ·)
      (resFinset E '' (B₁ : Set (α → ℤ))) (resFinset E '' (B₂ : Set (α → ℤ))) :=
    ⟨_, ⟨u₂, hu₂, rfl⟩, _, ⟨v₂, hv₂, rfl⟩, by dsimp only; rw [hres_add, hb_eq]⟩
  obtain ⟨j, haj, _, ⟨u', hu'B, hu'eq⟩, _, ⟨v', hv'B, hv'eq⟩, huv_eq⟩ :=
    minkowskiSum_oneSidedExchange_finsuppInt
      (finset_hex_to_finsuppInt hex₁) (finset_hex_to_finsuppInt hex₂) ha' hb' (i := i)
      (by simp only [resFinset_apply, hi, ↓reduceIte]; exact hbi)
  have hjE : j ∈ E := by by_contra hj; simp [resFinset_apply, hj] at haj
  simp only [resFinset_apply, hjE, ↓reduceIte] at haj
  have heq : u' + v' = BasePolymatroid.elemStep a i j := resFinset_step_recover hi hjE
    (fun e he ↦ by rw [← ha_eq]; simp [hsupp₁ u₀ hu₀ e he, hsupp₂ v₀ hv₀ e he])
    (fun e he ↦ by simp [hsupp₁ u' hu'B e he, hsupp₂ v' hv'B e he])
    (by rw [← hres_add, hu'eq, hv'eq]; exact huv_eq)
  exact ⟨j, hjE, haj, Finset.mem_image.mpr ⟨(u', v'), Finset.mem_product.mpr ⟨hu'B, hv'B⟩, heq⟩⟩

/-- The Minkowski sum of two `IsBasePolymatroidSet`s on `E` is an `IsBasePolymatroidSet` on `E`. -/
theorem isBasePolymatroidSet_minkowskiSum {α : Type*} {E : Finset α} {B₁ B₂ : Finset (α → ℤ)}
    (h₁ : BasePolymatroid.IsBasePolymatroidSet E B₁)
    (h₂ : BasePolymatroid.IsBasePolymatroidSet E B₂) :
    BasePolymatroid.IsBasePolymatroidSet E
      (by classical exact (B₁ ×ˢ B₂).image fun p ↦ p.1 + p.2) := by
  classical
  obtain ⟨a₀, ha₀⟩ := h₁.nonempty; obtain ⟨b₀, hb₀⟩ := h₂.nonempty
  refine isBasePolymatroidSet_of_oneSidedExchange
    ⟨a₀ + b₀, Finset.mem_image.mpr ⟨(a₀, b₀), Finset.mem_product.mpr ⟨ha₀, hb₀⟩, rfl⟩⟩
    (fun c hc e he ↦ ?_) (fun x hx y hy ↦ ?_) ?_
  · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab; simp [h₁.support a ha e he, h₂.support b hb e he]
  · obtain ⟨⟨a₁, b₁⟩, hab₁, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨a₂, b₂⟩, hab₂, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨ha₁, hb₁⟩ := Finset.mem_product.mp hab₁; obtain ⟨ha₂, hb₂⟩ := Finset.mem_product.mp hab₂
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    rw [h₁.sum_eq a₁ ha₁ a₂ ha₂, h₂.sum_eq b₁ hb₁ b₂ hb₂]
  · exact minkowskiSum_oneSidedExchange h₁.support h₂.support
      (fun a ha b hb i hi hbi ↦ let ⟨j, hj, haj, ha', _⟩ := h₁.exchange a ha b hb i hi hbi
        ⟨j, hj, haj, ha'⟩)
      (fun a ha b hb i hi hbi ↦ let ⟨j, hj, haj, ha', _⟩ := h₂.exchange a ha b hb i hi hbi
        ⟨j, hj, haj, ha'⟩)

/-- Rank-sum `BasePolymatroid` `P₁ + P₂` on `P₁.E ∪ P₂.E` with rank `X ↦ P₁.rk X + P₂.rk X`. -/
noncomputable def basePolymatroidAdd {α : Type*} [DecidableEq α] (P₁ P₂ : BasePolymatroid α) :
    BasePolymatroid α :=
  BasePolymatroid.ofFinsetRank (P₁.E ∪ P₂.E) (fun X ↦ P₁.rk X + P₂.rk X)
    (by simp) fun X Y _ _ ↦ by have h₁ := P₁.rk_submod X Y; have h₂ := P₂.rk_submod X Y; omega

/-- Ground set of `basePolymatroidAdd P₁ P₂`. -/
@[simp, grind =] theorem basePolymatroidAdd_E {α : Type*} [DecidableEq α]
    (P₁ P₂ : BasePolymatroid α) : (basePolymatroidAdd P₁ P₂).E = P₁.E ∪ P₂.E := (rfl)

/-- Rank evaluation of `basePolymatroidAdd P₁ P₂`. -/
@[simp, grind =] theorem basePolymatroidAdd_rk {α : Type*} [DecidableEq α]
    (P₁ P₂ : BasePolymatroid α) (X : Finset α) :
    (basePolymatroidAdd P₁ P₂).rk X = P₁.rk X + P₂.rk X := by
  rw [basePolymatroidAdd, BasePolymatroid.ofFinsetRank_rk,
    P₁.rk_eq_of_inter_eq (Y := X) (fun e he ↦ by simp [he]),
    P₂.rk_eq_of_inter_eq (Y := X) (fun e he ↦ by simp [he])]

private lemma isBasePolymatroidSet_widen {α : Type*} {E₁ E₂ : Finset α} (hsub : E₁ ⊆ E₂)
    {B : Finset (α → ℤ)} (hB : BasePolymatroid.IsBasePolymatroidSet E₁ B) :
    BasePolymatroid.IsBasePolymatroidSet E₂ B where
  nonempty := hB.nonempty
  support := fun a ha e he ↦ hB.support a ha e fun h1 ↦ he (hsub h1)
  sum_eq := fun a ha b hb ↦ by
    classical
    rw [← Finset.sum_subset hsub (fun e _ he ↦ hB.support a ha e he),
      ← Finset.sum_subset hsub (fun e _ he ↦ hB.support b hb e he), hB.sum_eq a ha b hb]
  exchange := fun a ha b hb i _ hbi ↦ by
    have hi1 : i ∈ E₁ := by
      by_contra hi_not
      rw [hB.support a ha i hi_not, hB.support b hb i hi_not] at hbi; exact lt_irrefl _ hbi
    obtain ⟨j, hj1, haj, ha', hb'⟩ := hB.exchange a ha b hb i hi1 hbi
    exact ⟨j, hsub hj1, haj, ha', hb'⟩

private lemma rk_eq_sup'_sum_any {α : Type*} (P : BasePolymatroid α) (I : Finset α) :
    P.rk I = P.basesFinset.sup' P.basesFinset_nonempty fun a ↦ ∑ e ∈ I, a e := by
  classical
  rw [← P.rk_inter_E I, P.rk_eq_sup'_sum Finset.inter_subset_right]
  exact Finset.sup'_congr P.basesFinset_nonempty rfl fun a ha ↦
    Finset.sum_subset Finset.inter_subset_left fun e _ he ↦
      (BasePolymatroid.mem_basesFinset_iff.mp ha).apply_eq_zero_of_notMem
        fun heP ↦ he (Finset.mem_inter.mpr ⟨‹_›, heP⟩)

/-- The integer base finset of `basePolymatroidAdd P₁ P₂` equals the Minkowski sum of
`P₁.basesFinset` and `P₂.basesFinset`. -/
@[simp] theorem basePolymatroidAdd_basesFinset {α : Type*} [DecidableEq α]
    (P₁ P₂ : BasePolymatroid α) :
    (basePolymatroidAdd P₁ P₂).basesFinset =
      by classical exact (P₁.basesFinset ×ˢ P₂.basesFinset).image fun p ↦ p.1 + p.2 := by
  classical
  let E := P₁.E ∪ P₂.E
  let B₁₂ := (P₁.basesFinset ×ˢ P₂.basesFinset).image fun p ↦ p.1 + p.2
  have hB₁₂ : BasePolymatroid.IsBasePolymatroidSet E B₁₂ := isBasePolymatroidSet_minkowskiSum
    (isBasePolymatroidSet_widen Finset.subset_union_left P₁.isBasePolymatroidSet_basesFinset)
    (isBasePolymatroidSet_widen Finset.subset_union_right P₂.isBasePolymatroidSet_basesFinset)
  have heq : basePolymatroidAdd P₁ P₂ = BasePolymatroid.ofBaseSet E B₁₂ hB₁₂ := by
    refine BasePolymatroid.ext (basePolymatroidAdd_E P₁ P₂) fun I hI ↦ ?_
    rw [basePolymatroidAdd_E] at hI
    rw [basePolymatroidAdd_rk, BasePolymatroid.ofBaseSet_rk_of_subset E B₁₂ hB₁₂ hI,
      rk_eq_sup'_sum_any P₁ I, rk_eq_sup'_sum_any P₂ I]
    refine le_antisymm ?_ ?_
    · obtain ⟨a, ha, ha_sup⟩ := P₁.basesFinset.exists_mem_eq_sup' P₁.basesFinset_nonempty
        (fun a ↦ ∑ e ∈ I, a e)
      obtain ⟨b, hb, hb_sup⟩ := P₂.basesFinset.exists_mem_eq_sup' P₂.basesFinset_nonempty
        (fun b ↦ ∑ e ∈ I, b e)
      rw [ha_sup, hb_sup, ← Finset.sum_add_distrib]
      exact Finset.le_sup' (fun c : α → ℤ ↦ ∑ e ∈ I, c e)
        (Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩)
    · refine Finset.sup'_le _ _ fun c hc ↦ ?_
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      rw [show ∑ e ∈ I, (a + b) e = (∑ e ∈ I, a e) + ∑ e ∈ I, b e by simp [Finset.sum_add_distrib]]
      exact add_le_add (Finset.le_sup' _ ha) (Finset.le_sup' _ hb)
  rw [heq, BasePolymatroid.ofBaseSet_basesFinset]

/-- Over `[Nontrivial R]`, minimal monomial exponents of `I₁ * I₂` equal the Minkowski sum. -/
theorem minimalMonomialExponents_mul_of_isGeneratedInSingleDegree {V R : Type*} [CommSemiring R]
    [Nontrivial R] {I₁ I₂ : Ideal (MvPolynomial V R)} {d₁ d₂ : ℕ}
    (h₁ : IsGeneratedInSingleDegree I₁ d₁) (h₂ : IsGeneratedInSingleDegree I₂ d₂) :
    minimalMonomialExponents (I₁ * I₂) =
      Set.image2 (· + ·) (minimalMonomialExponents I₁) (minimalMonomialExponents I₂) := by
  have hspan : I₁ * I₂ = Ideal.span ((fun γ : V →₀ ℕ ↦ monomial γ (1 : R)) ''
      Set.image2 (· + ·) (minimalMonomialExponents I₁) (minimalMonomialExponents I₂)) := by
    conv_lhs => rw [h₁.1.eq_span_minimalMonomialExponents, h₂.1.eq_span_minimalMonomialExponents]
    exact span_monomial_image_mul_span_monomial_image _ _
  refine minimalMonomialExponents_eq_of_span_same_degree (d := d₁ + d₂) hspan ?_
  rintro _ ⟨α, hα, β, hβ, rfl⟩; rw [map_add, h₁.2 α hα, h₂.2 β hβ]

/-- **Conca–Herzog Product Closure**: the product of two polymatroidal ideals is polymatroidal. -/
theorem IsPolymatroidalIdeal.mul {V R : Type*} [CommSemiring R]
    {I₁ I₂ : Ideal (MvPolynomial V R)} (h₁ : IsPolymatroidalIdeal I₁)
    (h₂ : IsPolymatroidalIdeal I₂) : IsPolymatroidalIdeal (I₁ * I₂) := by
  classical
  rcases subsingleton_or_nontrivial R with _ | _
  · exact isPolymatroidalIdeal_of_subsingleton _
  · obtain ⟨d₁, hd₁⟩ := h₁.exists_isGeneratedInSingleDegree
    obtain ⟨d₂, hd₂⟩ := h₂.exists_isGeneratedInSingleDegree
    have hmin := minimalMonomialExponents_mul_of_isGeneratedInSingleDegree hd₁ hd₂
    refine ⟨⟨d₁ + d₂, hd₁.1.mul hd₂.1, fun γ hγ ↦ ?_⟩, fun a ha b hb i hi ↦ ?_⟩
    · rw [hmin] at hγ; obtain ⟨α, hα, β, hβ, rfl⟩ := hγ; rw [map_add, hd₁.2 α hα, hd₂.2 β hβ]
    · rw [hmin] at ha hb
      obtain ⟨u₀, hu₀, v₀, hv₀, ha_eq⟩ := ha; obtain ⟨u₂, hu₂, v₂, hv₂, hb_eq⟩ := hb
      dsimp only at ha_eq hb_eq
      have hadd : ∀ x y : V →₀ ℕ, toIntFinsupp (x + y) = toIntFinsupp x + toIntFinsupp y :=
        fun _ _ ↦ by ext; rfl
      have ha' : toIntFinsupp a ∈ Set.image2 (· + ·)
          (toIntFinsupp '' minimalMonomialExponents I₁)
          (toIntFinsupp '' minimalMonomialExponents I₂) :=
        ⟨_, ⟨u₀, hu₀, rfl⟩, _, ⟨v₀, hv₀, rfl⟩, by dsimp only; rw [← hadd, ha_eq]⟩
      have hb' : toIntFinsupp b ∈ Set.image2 (· + ·)
          (toIntFinsupp '' minimalMonomialExponents I₁)
          (toIntFinsupp '' minimalMonomialExponents I₂) :=
        ⟨_, ⟨u₂, hu₂, rfl⟩, _, ⟨v₂, hv₂, rfl⟩, by dsimp only; rw [← hadd, hb_eq]⟩
      obtain ⟨j, haj, _, ⟨u₁', hu₁', rfl⟩, _, ⟨v₁', hv₁', rfl⟩, huv_eq⟩ :=
        minkowskiSum_oneSidedExchange_finsuppInt (toIntFinsupp_hex h₁) (toIntFinsupp_hex h₂)
          ha' hb' (Int.ofNat_lt.mpr hi)
      dsimp only at huv_eq
      exact ⟨j, Int.ofNat_lt.mp haj, hmin ▸ ⟨u₁', hu₁', v₁', hv₁',
        toIntFinsupp_injective (by rw [hadd, huv_eq, ← toIntFinsupp_step (by omega)])⟩⟩

/-- **Conca–Herzog Power Closure**: every natural power `I ^ n` is polymatroidal. -/
theorem IsPolymatroidalIdeal.pow {V R : Type*} [CommSemiring R] {I : Ideal (MvPolynomial V R)}
    (hI : IsPolymatroidalIdeal I) (n : ℕ) : IsPolymatroidalIdeal (I ^ n) := by
  induction n with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact isPolymatroidalIdeal_top
  | succ _ ih => rw [pow_succ]; exact ih.mul hI
end MinkowskiAndClosure

/-! ### 4. Concrete Negative Witnesses over `ℚ` -/

section Witnesses

private lemma X_mul_X_eq_monomial {V R : Type*} [CommSemiring R] (i j : V) :
    X i * X j = monomial (Finsupp.single i 1 + Finsupp.single j 1) (1 : R) := by
  rw [X, X, monomial_mul_monomial, mul_one]

private lemma X_sq_eq_monomial {V R : Type*} [CommSemiring R] (i : V) :
    X i ^ 2 = monomial (Finsupp.single i 2) (1 : R) := by
  rw [sq, X, monomial_mul_monomial, mul_one, ← Finsupp.single_add]

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp

private lemma eq_fin2 {u v : Fin 2 →₀ ℕ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext k; rcases fin2_cases k with rfl | rfl <;> assumption

/-- Non-squarefree polymatroidal witness `(X 0 ^ 2, X 0 * X 1, X 1 ^ 2)` in `ℚ[X_0, X_1]`,
showing squarefreeness is necessary for `d < Fintype.card V`. -/
noncomputable def nonSquarefreePolymatroidalWitnessIdeal : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {X 0 ^ 2, X 0 * X 1, X 1 ^ 2}

/-- Definitional unfolding of `MvPolynomial.nonSquarefreePolymatroidalWitnessIdeal`. -/
lemma nonSquarefreePolymatroidalWitnessIdeal_def :
    nonSquarefreePolymatroidalWitnessIdeal = Ideal.span {X 0 ^ 2, X 0 * X 1, X 1 ^ 2} := (rfl)

private lemma span_nonSquarefreeWitness :
    nonSquarefreePolymatroidalWitnessIdeal =
      Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
        {Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1, Finsupp.single 1 2}) := by
  rw [nonSquarefreePolymatroidalWitnessIdeal_def, Set.image_insert_eq, Set.image_insert_eq,
    Set.image_singleton, X_sq_eq_monomial, X_mul_X_eq_monomial, X_sq_eq_monomial]

private lemma minExp_nonSquarefreeWitness :
    minimalMonomialExponents nonSquarefreePolymatroidalWitnessIdeal =
      {Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1, Finsupp.single 1 2} :=
  minimalMonomialExponents_eq_of_span_same_degree (d := 2) span_nonSquarefreeWitness
    (by rintro α (rfl | rfl | rfl) <;> simp [map_add, Finsupp.degree_single])

/-- `nonSquarefreePolymatroidalWitnessIdeal` is polymatroidal. -/
theorem isPolymatroidalIdeal_nonSquarefreePolymatroidalWitnessIdeal :
    IsPolymatroidalIdeal nonSquarefreePolymatroidalWitnessIdeal := by
  refine ⟨⟨2, span_nonSquarefreeWitness ▸ isMonomialIdeal_span_monomial_image _, fun α hα ↦ ?_⟩,
    fun α hα β hβ i hi ↦ ?_⟩
  · rw [minExp_nonSquarefreeWitness] at hα
    rcases hα with rfl | rfl | rfl <;> simp [map_add, Finsupp.degree_single]
  · rw [minExp_nonSquarefreeWitness] at hα hβ ⊢
    rcases hα with rfl | rfl | rfl <;> rcases hβ with rfl | rfl | rfl <;>
      rcases fin2_cases i with rfl | rfl <;> simp at hi
    · exact ⟨1, by simp, Or.inr (Or.inl (eq_fin2 (by simp) (by simp)))⟩
    · exact ⟨1, by simp, Or.inr (Or.inl (eq_fin2 (by simp) (by simp)))⟩
    · exact ⟨0, by simp, Or.inl (eq_fin2 (by simp) (by simp))⟩
    · exact ⟨1, by simp, Or.inr (Or.inr (eq_fin2 (by simp) (by simp)))⟩
    · exact ⟨0, by simp, Or.inr (Or.inl (eq_fin2 (by simp) (by simp)))⟩
    · exact ⟨0, by simp, Or.inr (Or.inl (eq_fin2 (by simp) (by simp)))⟩

/-- `nonSquarefreePolymatroidalWitnessIdeal` is NOT matroidal. -/
theorem not_isMatroidalIdeal_nonSquarefreePolymatroidalWitnessIdeal :
    ¬ IsMatroidalIdeal nonSquarefreePolymatroidalWitnessIdeal := fun h ↦ by
  have hle := h.le_one_of_mem_minimalMonomialExponents
    (minExp_nonSquarefreeWitness ▸ Set.mem_insert _ _) 0
  simp at hle

/-- Negative witness `(X 0 * X 1, X 2 * X 3) ⊆ ℚ[X_0, X_1, X_2, X_3]`: generated in single
degree `2` yet NOT polymatroidal. -/
noncomputable def nonPolymatroidalWitnessIdeal : Ideal (MvPolynomial (Fin 4) ℚ) :=
  Ideal.span {X 0 * X 1, X 2 * X 3}

/-- Definitional unfolding of `MvPolynomial.nonPolymatroidalWitnessIdeal`. -/
lemma nonPolymatroidalWitnessIdeal_def :
    nonPolymatroidalWitnessIdeal = Ideal.span {X 0 * X 1, X 2 * X 3} := (rfl)

/-- `nonPolymatroidalWitnessIdeal` is NOT polymatroidal. -/
theorem not_isPolymatroidalIdeal_nonPolymatroidalWitnessIdeal :
    ¬ IsPolymatroidalIdeal nonPolymatroidalWitnessIdeal := by
  let α : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let β : Fin 4 →₀ ℕ := Finsupp.single 2 1 + Finsupp.single 3 1
  have hspan : nonPolymatroidalWitnessIdeal =
      Ideal.span ((fun γ : Fin 4 →₀ ℕ ↦ monomial γ (1 : ℚ)) '' {α, β}) := by
    rw [nonPolymatroidalWitnessIdeal_def, Set.image_insert_eq, Set.image_singleton,
      X_mul_X_eq_monomial, X_mul_X_eq_monomial]
  have hmin : minimalMonomialExponents nonPolymatroidalWitnessIdeal = {α, β} :=
    minimalMonomialExponents_eq_of_span_same_degree (d := 2) hspan (by
      rintro γ (rfl | rfl) <;> simp [α, β, map_add, Finsupp.degree_single])
  intro hpoly
  obtain ⟨j, hj_lt, hj_mem⟩ :=
    hpoly.2 α (hmin ▸ Or.inl rfl) β (hmin ▸ Or.inr rfl) 0 (by simp [α, β])
  rw [hmin] at hj_mem
  rcases fin4_cases j with rfl | rfl | rfl | rfl <;> simp [α, β] at hj_lt
  · rcases hj_mem with h | h
    · simpa [α] using congrArg (fun f : Fin 4 →₀ ℕ ↦ f 2) h
    · simpa [α, β] using congrArg (fun f : Fin 4 →₀ ℕ ↦ f 1) h
  · rcases hj_mem with h | h
    · simpa [α] using congrArg (fun f : Fin 4 →₀ ℕ ↦ f 3) h
    · simpa [α, β] using congrArg (fun f : Fin 4 →₀ ℕ ↦ f 1) h
end Witnesses
end MvPolynomial
