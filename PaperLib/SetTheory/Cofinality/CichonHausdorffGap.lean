module

public import PaperLib.SetTheory.Cardinal.MeasureInvariants
public import PaperLib.SetTheory.Cardinal.CardinalInvariants.Basic
public import PaperLib.Topology.SelectionPrinciples.BaireCardinals

import PaperLib.SetTheory.Descriptive.BaireCompactBox
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Rat.Denumerable
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Order.Cofinal
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Ideal
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Cofinality.Basic
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.GDelta.Basic

/-!
# Reaping Number, Cofinality, Cichoń Ideal Invariants, and Hausdorff Gaps

This module develops cardinal characteristics of the continuum, Rothberger–Cichoń inequalities
for the meager and Lebesgue null $\sigma$-ideals, and Hausdorff's $(\omega_1, \omega_1^*)$-gap
in $\mathcal{P}(\mathbb{N}) / \mathrm{Fin}$ under standard Lean axioms, building directly on
canonical `Cardinal.boundingNumber` ($\mathfrak{b}$), `Cardinal.dominatingNumber` ($\mathfrak{d}$),
`Cardinal.splittingNumber` ($\mathfrak{s}$), and `PaperLib.Cardinal.Baire.covMeager`
($\mathrm{cov}(\mathcal{M})$):

1. **Reaping families and $\mathfrak{r}$** (`PaperLib.SetTheory.Cichon.*`):
   `PaperLib.SetTheory.Cichon.IsReapingFamily` and `PaperLib.SetTheory.Cichon.reapingNumber`
   with positive/negative witnesses and $\mathfrak{r} \le \mathfrak{c}$.
2. **Sharp cofinality and regularity** (`PaperLib.SetTheory.Cichon.*`):
   `PaperLib.SetTheory.Cichon.boundingNumber_isRegular` and
   $\mathfrak{b} \le \mathrm{cf}(\mathfrak{d}) \le \mathfrak{d} \le \mathfrak{c}$.
3. **Van Douwen inequalities** (`PaperLib.SetTheory.Cichon.*`):
   `PaperLib.SetTheory.Cichon.alternatingIntervalSet` proving
   `Cardinal.splittingNumber ≤ Cardinal.dominatingNumber`,
   `Cardinal.boundingNumber ≤ PaperLib.SetTheory.Cichon.reapingNumber`,
   and $\aleph_1 \le \mathfrak{r}$.
4. **Rothberger–Cichoń meager and null ideal invariants**
   (`PaperLib.SetTheory.Cichon.Baire.*`, `PaperLib.SetTheory.Cichon.Lebesgue.*`):
   `PaperLib.SetTheory.Cichon.Baire.meagerIdeal` on $\mathbb{N}^{\mathbb{N}}$,
   `PaperLib.SetTheory.Cichon.Lebesgue.nullIdeal` on $\mathbb{R}$, their invariants, the ideal
   diamond inequalities, and the Baire-category relations
   $\mathrm{add}(\mathcal{M}) \le \mathfrak{b} \le \mathrm{non}(\mathcal{M})$ and
   $\mathrm{cov}(\mathcal{M}) \le \mathfrak{d} \le \mathrm{cof}(\mathcal{M})$.
5. **Hausdorff's $(\omega_1, \omega_1^*)$-gap** (`PaperLib.SetTheory.HausdorffGap.*`):
   universe-polymorphic transfinite construction of an inseparable $(\omega_1, \omega_1^*)$-gap
   with the Hausdorff gap property, together with sharpness showing that every countable
   $(\omega, \omega^*)$-pregap admits a separator.
-/

open Filter Set Cardinal
open scoped Cardinal Topology

public section

namespace PaperLib.SetTheory.Cichon

/-! ### Section 1: Reaping Families and the Reaping Number `𝔯` -/

/-- A family `ℛ` of infinite subsets of `ℕ` is reaping if no single `S ⊆ ℕ` splits every member
of `ℛ`. -/
def IsReapingFamily (ℛ : Set (Set ℕ)) : Prop :=
  (∀ A ∈ ℛ, A.Infinite) ∧ ¬ ∃ S : Set ℕ, ∀ A ∈ ℛ, (A ∩ S).Infinite ∧ (A \ S).Infinite

/-- Definitional unfolding of `PaperLib.SetTheory.Cichon.IsReapingFamily`. -/
theorem isReapingFamily_def (ℛ : Set (Set ℕ)) : IsReapingFamily ℛ =
    ((∀ A ∈ ℛ, A.Infinite) ∧
      ¬ ∃ S : Set ℕ, ∀ A ∈ ℛ, (A ∩ S).Infinite ∧ (A \ S).Infinite) := by rfl

/-- Characterization of `PaperLib.SetTheory.Cichon.IsReapingFamily`. -/
theorem isReapingFamily_iff {ℛ : Set (Set ℕ)} : IsReapingFamily ℛ ↔
    (∀ A ∈ ℛ, A.Infinite) ∧
      ¬ ∃ S : Set ℕ, ∀ A ∈ ℛ, (A ∩ S).Infinite ∧ (A \ S).Infinite := by rfl

/-- Positive witness: the family of all infinite subsets of `ℕ` is reaping. -/
theorem isReapingFamily_setOf_infinite : IsReapingFamily {A : Set ℕ | A.Infinite} := by
  refine ⟨fun _ hA ↦ hA, fun ⟨S, hS⟩ ↦ ?_⟩
  by_cases hinf : S.Infinite
  · have h := (hS S hinf).2; simp at h
  · have hc : Sᶜ.Infinite := by
      rw [Set.not_infinite] at hinf; rw [Set.compl_eq_univ_sdiff]
      exact Set.infinite_univ.sdiff hinf
    have h := (hS Sᶜ hc).1; simp at h

/-- Negative witness: the singleton `{Set.univ}` is not a reaping family. -/
theorem not_isReapingFamily_singleton_univ : ¬ IsReapingFamily ({Set.univ} : Set (Set ℕ)) := by
  rintro ⟨_, hnot⟩; refine hnot ⟨{n : ℕ | Even n}, ?_⟩; rintro A rfl; simp only [Set.univ_inter]
  refine ⟨Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ 2 * n)
    (fun _ _ h ↦ by dsimp only at h; omega) (fun n ↦ ⟨n, by omega⟩),
    Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ 2 * n + 1)
    (fun _ _ h ↦ by dsimp only at h; omega) (fun n ↦ ⟨trivial, fun ⟨k, hk⟩ ↦ by omega⟩)⟩

/-- The reaping number `𝔯`, the least cardinality of a reaping family on `ℕ`. -/
noncomputable def reapingNumber : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} | ∃ ℛ : Set (Set ℕ), IsReapingFamily ℛ ∧ #ℛ = κ}

/-- Definitional unfolding of `PaperLib.SetTheory.Cichon.reapingNumber`. -/
theorem reapingNumber_def : reapingNumber =
    sInf {κ : Cardinal.{0} | ∃ ℛ : Set (Set ℕ), IsReapingFamily ℛ ∧ #ℛ = κ} := by rfl

/-- Any reaping family has cardinality at least `PaperLib.SetTheory.Cichon.reapingNumber`. -/
theorem reapingNumber_le_of_isReapingFamily {ℛ : Set (Set ℕ)} (hℛ : IsReapingFamily ℛ) :
    reapingNumber ≤ #ℛ := csInf_le (OrderBot.bddBelow _) ⟨ℛ, hℛ, rfl⟩

/-- Existence of a reaping family attaining `PaperLib.SetTheory.Cichon.reapingNumber`. -/
theorem exists_isReapingFamily_card_eq :
    ∃ ℛ : Set (Set ℕ), IsReapingFamily ℛ ∧ #ℛ = reapingNumber := by
  have hne : {κ : Cardinal.{0} | ∃ ℛ : Set (Set ℕ), IsReapingFamily ℛ ∧ #ℛ = κ}.Nonempty :=
    ⟨#{A : Set ℕ | A.Infinite}, _, isReapingFamily_setOf_infinite, rfl⟩
  exact csInf_mem hne

/-- Upper bound `𝔯 ≤ 𝔠`. -/
theorem reapingNumber_le_continuum : reapingNumber ≤ 𝔠 :=
  calc reapingNumber ≤ #{A : Set ℕ | A.Infinite} :=
        reapingNumber_le_of_isReapingFamily isReapingFamily_setOf_infinite
    _ ≤ #(Set ℕ) := Cardinal.mk_subtype_le _
    _ = 𝔠 := by simp [Cardinal.mk_set, Cardinal.two_power_aleph0]

/-! ### Section 2: Sharp Cofinality and Regularity of `𝔟` and `𝔡` -/

private theorem mk_Iio_ord_toType_lt {κ : Cardinal.{0}} (a : κ.ord.ToType) : #(Set.Iio a) < κ := by
  have h := Cardinal.mk_Iio_lt a (by simp [Cardinal.mk_toType, Cardinal.card_ord])
  simpa [Cardinal.mk_toType, Cardinal.card_ord] using h

private theorem mk_Iic_lt_card_of_infinite {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ)
    (a : κ.ord.ToType) : #(Set.Iic a) < κ := by
  have hsub : Set.Iic a ⊆ insert a (Set.Iio a) := fun x hx ↦
    (eq_or_lt_of_le (Set.mem_Iic.mp hx)).elim (fun h ↦ h ▸ Set.mem_insert _ _)
      (fun h ↦ Set.mem_insert_of_mem _ (Set.mem_Iio.mpr h))
  calc #(Set.Iic a) ≤ #(insert a (Set.Iio a) : Set κ.ord.ToType) :=
        Cardinal.mk_le_mk_of_subset hsub
    _ ≤ #(Set.Iio a) + 1 := by
        simpa [add_comm] using Cardinal.mk_insert_le (s := Set.Iio a) (a := a)
    _ < κ := Cardinal.add_lt_of_lt hκ (mk_Iio_ord_toType_lt a)
        (lt_of_lt_of_le Cardinal.one_lt_aleph0 hκ)

private theorem card_initialSegment_lt {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ)
    {ℱ : Set (ℕ → ℕ)} (e : ℱ ≃ κ.ord.ToType) (s : κ.ord.ToType) :
    #{f : ℕ → ℕ | ∃ hf : f ∈ ℱ, e ⟨f, hf⟩ ≤ s} < κ := by
  let φ : {f : ℕ → ℕ | ∃ hf : f ∈ ℱ, e ⟨f, hf⟩ ≤ s} → Set.Iic s :=
    fun x ↦ ⟨e ⟨x.1, x.2.choose⟩, x.2.choose_spec⟩
  have hφ_inj : Function.Injective φ := fun _ _ hxy ↦
    Subtype.ext (congrArg (Subtype.val : ℱ → ℕ → ℕ)
      (e.injective (congrArg Subtype.val hxy)))
  exact lt_of_le_of_lt (Cardinal.mk_le_of_injective hφ_inj) (mk_Iic_lt_card_of_infinite hκ s)

/-- The bounding number `Cardinal.boundingNumber` is a regular cardinal. -/
theorem boundingNumber_isRegular : boundingNumber.IsRegular := by
  have hbdInf : ℵ₀ ≤ boundingNumber :=
    le_trans (Cardinal.aleph0_le_aleph 1) aleph_one_le_boundingNumber
  refine ⟨hbdInf, ?_⟩
  by_contra hlt; push Not at hlt
  rcases exists_not_isEventuallyBoundedSeq_card_eq with ⟨ℱ, hℱ, hℱcard⟩
  obtain ⟨e⟩ := Cardinal.eq.mp (show #ℱ = #boundingNumber.ord.ToType by
    rw [hℱcard, Cardinal.mk_toType, Cardinal.card_ord])
  obtain ⟨S, hScof, hScard⟩ := Order.exists_cof_eq (α := boundingNumber.ord.ToType)
  have hScard_eq : #S = boundingNumber.ord.cof := by
    rw [hScard]; exact Ordinal.cof_toType boundingNumber.ord
  have hex_g : ∀ s : S,
      ∃ g : ℕ → ℕ, ∀ f ∈ {f : ℕ → ℕ | ∃ hf : f ∈ ℱ, e ⟨f, hf⟩ ≤ s.1},
        ∀ᶠ n in Filter.atTop, f n ≤ g n := fun s ↦
    Topology.isEventuallyBoundedSeq_iff.mp
      (isEventuallyBoundedSeq_of_card_lt_boundingNumber (card_initialSegment_lt hbdInf e s.1))
  choose g hg using hex_g
  obtain ⟨h, hh⟩ := exists_eventually_le_of_mk_lt_boundingNumber₀ g (hScard_eq.symm ▸ hlt)
  refine hℱ ?_
  rw [Topology.isEventuallyBoundedSeq_iff]
  refine ⟨h, fun f hfℱ ↦ ?_⟩
  obtain ⟨s, hsS, hle⟩ := hScof (e ⟨f, hfℱ⟩)
  exact ((hg ⟨s, hsS⟩ f ⟨hfℱ, hle⟩).and (hh ⟨s, hsS⟩)).mono fun _ h12 ↦ h12.1.trans h12.2

/-- Upper bound `cf(𝔡) ≤ 𝔡`. -/
theorem cof_ord_dominatingNumber_le : dominatingNumber.ord.cof ≤ dominatingNumber :=
  Ordinal.cof_ord_le dominatingNumber

/-- Cofinality inequality `𝔟 ≤ cf(𝔡)`. -/
theorem boundingNumber_le_cof_ord_dominatingNumber :
    boundingNumber ≤ dominatingNumber.ord.cof := by
  by_contra hlt; push Not at hlt
  rcases exists_isDominatingSeq_card_eq_dominatingNumber with ⟨𝒟, h𝒟, h𝒟card⟩
  have h𝒟inf : ℵ₀ ≤ dominatingNumber :=
    le_trans (le_trans (Cardinal.aleph0_le_aleph 1) aleph_one_le_boundingNumber)
      boundingNumber_le_dominatingNumber
  obtain ⟨e⟩ := Cardinal.eq.mp (show #𝒟 = #dominatingNumber.ord.ToType by
    rw [h𝒟card, Cardinal.mk_toType, Cardinal.card_ord])
  obtain ⟨S, hScof, hScard⟩ := Order.exists_cof_eq (α := dominatingNumber.ord.ToType)
  have hScard_eq : #S = dominatingNumber.ord.cof := by
    rw [hScard]; exact Ordinal.cof_toType dominatingNumber.ord
  have hex_g : ∀ s : S,
      ∃ g : ℕ → ℕ, ∀ f ∈ {f : ℕ → ℕ | ∃ hf : f ∈ 𝒟, e ⟨f, hf⟩ ≤ s.1},
        ∃ᶠ n in Filter.atTop, f n < g n := fun s ↦ by
    have h := not_isDominatingSeq_of_card_lt_dominatingNumber
      (card_initialSegment_lt h𝒟inf e s.1)
    rw [Topology.isDominatingSeq_iff_le] at h; push Not at h; exact h
  choose g hg using hex_g
  obtain ⟨h, hh⟩ := exists_eventually_le_of_mk_lt_boundingNumber₀ g (hScard_eq.symm ▸ hlt)
  rw [Topology.isDominatingSeq_iff_le] at h𝒟
  obtain ⟨f, hf𝒟, hhf⟩ := h𝒟 h
  obtain ⟨s, hsS, hle⟩ := hScof (e ⟨f, hf𝒟⟩)
  obtain ⟨n, hn1, hn2, hn3⟩ :=
    ((hg ⟨s, hsS⟩ f ⟨hf𝒟, hle⟩).and_eventually ((hh ⟨s, hsS⟩).and hhf)).exists
  omega

/-- Combined cofinality and regularity chain `ℵ₁ ≤ 𝔟`, `𝔟.IsRegular`,
`𝔟 ≤ cf(𝔡) ≤ 𝔡 ≤ 𝔠`. -/
theorem aleph_one_le_b_isRegular_le_cof_d_le_continuum :
    ℵ₁ ≤ boundingNumber ∧ boundingNumber.IsRegular ∧
      boundingNumber ≤ dominatingNumber.ord.cof ∧
      dominatingNumber.ord.cof ≤ dominatingNumber ∧ dominatingNumber ≤ 𝔠 :=
  ⟨aleph_one_le_boundingNumber, boundingNumber_isRegular,
    boundingNumber_le_cof_ord_dominatingNumber, cof_ord_dominatingNumber_le,
    dominatingNumber_le_continuum⟩

/-! ### Section 3: Van Douwen Inequalities `𝔰 ≤ 𝔡` and `𝔟 ≤ 𝔯` -/

/-- The union of even-indexed half-open intervals `[f^[2k](0), f^[2k+1](0))` associated with
`f : ℕ → ℕ`. -/
def alternatingIntervalSet (f : ℕ → ℕ) : Set ℕ :=
  ⋃ k : ℕ, Set.Ico (f^[2 * k] 0) (f^[2 * k + 1] 0)

/-- Definitional unfolding of `PaperLib.SetTheory.Cichon.alternatingIntervalSet`. -/
theorem alternatingIntervalSet_def (f : ℕ → ℕ) :
    alternatingIntervalSet f = ⋃ k : ℕ, Set.Ico (f^[2 * k] 0) (f^[2 * k + 1] 0) := by rfl

/-- Membership characterization for `PaperLib.SetTheory.Cichon.alternatingIntervalSet`. -/
theorem mem_alternatingIntervalSet_iff {f : ℕ → ℕ} {n : ℕ} :
    n ∈ alternatingIntervalSet f ↔ ∃ k : ℕ, f^[2 * k] 0 ≤ n ∧ n < f^[2 * k + 1] 0 := by
  simp [alternatingIntervalSet_def]

private def strictify (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => g 0 + 1
  | n + 1 => max (strictify g n) (g (n + 1)) + 1

private theorem strictMono_strictify (g : ℕ → ℕ) : StrictMono (strictify g) :=
  strictMono_nat_of_lt_succ fun n ↦ by dsimp [strictify]; omega

private theorem le_strictify (g : ℕ → ℕ) (n : ℕ) : g n ≤ strictify g n := by
  cases n <;> (dsimp [strictify]; omega)

private theorem id_lt_strictify (g : ℕ → ℕ) (n : ℕ) : n < strictify g n := by
  induction n with
  | zero => dsimp [strictify]; omega
  | succ n ih => have := strictMono_strictify g (Nat.lt_add_one n); omega

private noncomputable def nextAbove (X : Set ℕ) (hX : X.Infinite) (n : ℕ) : ℕ := by
  classical exact Nat.find (hX.exists_gt n) + 1

private theorem splits_alternatingIntervalSet_of_eventuallyLE
    {f : ℕ → ℕ} (hf_lt : ∀ n, n < f n) {X : Set ℕ} (hX : X.Infinite)
    (hdom : ∀ᶠ n in Filter.atTop, nextAbove X hX n ≤ f n) :
    (X ∩ alternatingIntervalSet f).Infinite ∧
      (X \ alternatingIntervalSet f).Infinite := by
  classical
  have hmono : StrictMono (fun k : ℕ ↦ f^[k] 0) :=
    strictMono_nat_of_lt_succ fun k ↦ by rw [Function.iterate_succ_apply']; exact hf_lt _
  rw [Filter.eventually_atTop] at hdom
  obtain ⟨N, hN⟩ := hdom
  have hstep : ∀ k ≥ N, ∃ x ∈ X, f^[k] 0 < x ∧ x < f^[k + 1] 0 := by
    intro k hk
    have hle := hN (f^[k] 0) (le_trans hk (hmono.id_le k))
    have hspec := Nat.find_spec (hX.exists_gt (f^[k] 0))
    refine ⟨Nat.find (hX.exists_gt (f^[k] 0)), hspec.1, hspec.2, ?_⟩
    rw [Function.iterate_succ_apply']; dsimp only [nextAbove] at hle; omega
  refine ⟨Set.infinite_of_forall_exists_gt fun m ↦ ?_, Set.infinite_of_forall_exists_gt fun m ↦ ?_⟩
  · obtain ⟨x, hxX, hgt, hlt⟩ := hstep (2 * (N + m)) (by omega)
    have hle : 2 * (N + m) ≤ f^[2 * (N + m)] 0 := hmono.id_le _
    exact ⟨x, ⟨hxX, mem_alternatingIntervalSet_iff.mpr ⟨N + m, le_of_lt hgt, hlt⟩⟩, by omega⟩
  · obtain ⟨x, hxX, hgt, hlt⟩ := hstep (2 * (N + m) + 1) (by omega)
    have hle : 2 * (N + m) + 1 ≤ f^[2 * (N + m) + 1] 0 := hmono.id_le _
    refine ⟨x, ⟨hxX, ?_⟩, by omega⟩
    rw [mem_alternatingIntervalSet_iff]
    rintro ⟨i, hi1, hi2⟩
    by_cases hij : i ≤ N + m
    · have : f^[2 * i + 1] 0 ≤ f^[2 * (N + m) + 1] 0 := hmono.monotone (by omega); omega
    · have : f^[2 * (N + m) + 1 + 1] 0 ≤ f^[2 * i] 0 := hmono.monotone (by omega); omega

/-- Van Douwen's inequality `𝔰 ≤ 𝔡`. -/
theorem splittingNumber_le_dominatingNumber : splittingNumber ≤ dominatingNumber := by
  obtain ⟨𝒟, h𝒟, h𝒟card⟩ := exists_isDominatingSeq_card_eq_dominatingNumber
  rw [Topology.isDominatingSeq_iff_le] at h𝒟
  let 𝒮 : Set (Set ℕ) := (fun g ↦ alternatingIntervalSet (strictify g)) '' 𝒟
  have hsplit : Set.IsNatSplittingFamily 𝒮 := by
    rw [Set.isNatSplittingFamily_iff]
    intro X hX
    obtain ⟨g, hg𝒟, hdom⟩ := h𝒟 (nextAbove X hX)
    exact ⟨_, ⟨g, hg𝒟, rfl⟩,
      splits_alternatingIntervalSet_of_eventuallyLE (id_lt_strictify g) hX
        (hdom.mono fun n hn ↦ hn.trans (le_strictify g n))⟩
  exact (splittingNumber_le_of_isNatSplittingFamily hsplit).trans
    (Cardinal.mk_image_le.trans h𝒟card.le)

/-- Van Douwen's inequality `𝔟 ≤ 𝔯`. -/
theorem boundingNumber_le_reapingNumber : boundingNumber ≤ reapingNumber := by
  by_contra hlt; push Not at hlt
  obtain ⟨ℛ, hℛ, hℛcard⟩ := exists_isReapingFamily_card_eq
  obtain ⟨g, hg⟩ := exists_eventually_le_of_mk_lt_boundingNumber₀
    (fun A : ℛ ↦ nextAbove A.1 (hℛ.1 A.1 A.2)) (hℛcard.symm ▸ hlt)
  refine hℛ.2 ⟨alternatingIntervalSet (strictify g), fun A hA ↦ ?_⟩
  exact splits_alternatingIntervalSet_of_eventuallyLE (id_lt_strictify g) (hℛ.1 A hA)
    ((hg ⟨A, hA⟩).mono fun n hn ↦ hn.trans (le_strictify g n))

/-- Uncountability of the reaping number: `ℵ₁ ≤ 𝔯`. -/
theorem aleph_one_le_reapingNumber : ℵ₁ ≤ reapingNumber :=
  le_trans aleph_one_le_boundingNumber boundingNumber_le_reapingNumber

/-! ### Section 4: Rothberger–Cichoń Meager and Null Ideal Invariants -/

namespace Baire

/-- The $\sigma$-ideal of meager subsets of Baire space `ℕ → ℕ`. -/
def meagerIdeal : Order.Ideal (Set (ℕ → ℕ)) where
  carrier := {M : Set (ℕ → ℕ) | IsMeagre M}
  lower' := fun _ _ hle hM ↦ IsMeagre.mono hle hM
  nonempty' := ⟨∅, IsMeagre.empty⟩
  directed' := fun A hA B hB ↦ ⟨A ∪ B, hA.union hB, Set.subset_union_left, Set.subset_union_right⟩

@[simp]
theorem mem_meagerIdeal_iff {M : Set (ℕ → ℕ)} : M ∈ meagerIdeal ↔ IsMeagre M := by
  change M ∈ meagerIdeal.carrier ↔ _; dsimp [meagerIdeal]; rfl

/-- Definitional unfolding of `PaperLib.SetTheory.Cichon.Baire.meagerIdeal`. -/
theorem meagerIdeal_def :
    (meagerIdeal : Set (Set (ℕ → ℕ))) = {M : Set (ℕ → ℕ) | IsMeagre M} := by
  ext M; exact mem_meagerIdeal_iff

theorem isSigmaIdeal_meagerIdeal :
    ∀ 𝒜 : Set (Set (ℕ → ℕ)), 𝒜.Countable → (∀ A ∈ 𝒜, A ∈ meagerIdeal) →
      ⋃₀ 𝒜 ∈ meagerIdeal := fun 𝒜 hcnt h𝒜 ↦ by
  rw [mem_meagerIdeal_iff, Set.sUnion_eq_biUnion]
  exact isMeagre_biUnion hcnt fun A hA ↦ mem_meagerIdeal_iff.mp (h𝒜 A hA)

end Baire

namespace Lebesgue

/-- The $\sigma$-ideal of Lebesgue measure-zero subsets of `ℝ`. -/
def nullIdeal : Order.Ideal (Set ℝ) where
  carrier := {N : Set ℝ | MeasureTheory.volume N = 0}
  lower' := fun _ _ hle hN ↦ MeasureTheory.measure_mono_null hle hN
  nonempty' := ⟨∅, MeasureTheory.measure_empty⟩
  directed' := fun A hA B hB ↦
    ⟨A ∪ B, MeasureTheory.measure_union_null hA hB, Set.subset_union_left, Set.subset_union_right⟩

@[simp]
theorem mem_nullIdeal_iff {N : Set ℝ} :
    N ∈ nullIdeal ↔ MeasureTheory.volume N = 0 := by
  change N ∈ nullIdeal.carrier ↔ _; dsimp [nullIdeal]; rfl

/-- Definitional unfolding of `PaperLib.SetTheory.Cichon.Lebesgue.nullIdeal`. -/
theorem nullIdeal_def :
    (nullIdeal : Set (Set ℝ)) = {N : Set ℝ | MeasureTheory.volume N = 0} := by
  ext N; exact mem_nullIdeal_iff

theorem isSigmaIdeal_nullIdeal :
    ∀ 𝒜 : Set (Set ℝ), 𝒜.Countable → (∀ A ∈ 𝒜, A ∈ nullIdeal) →
      ⋃₀ 𝒜 ∈ nullIdeal := fun 𝒜 hcnt h𝒜 ↦ by
  rw [mem_nullIdeal_iff, MeasureTheory.measure_sUnion_null_iff hcnt]
  exact fun A hA ↦ mem_nullIdeal_iff.mp (h𝒜 A hA)

end Lebesgue

private noncomputable def idealAdd {X : Type} (I : Order.Ideal (Set X)) : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} | ∃ 𝒜 : Set (Set X), (∀ A ∈ 𝒜, A ∈ I) ∧ ⋃₀ 𝒜 ∉ I ∧ #𝒜 = κ}

private noncomputable def idealNon {X : Type} (I : Order.Ideal (Set X)) : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} | ∃ A : Set X, A ∉ I ∧ #A = κ}

private noncomputable def idealCov {X : Type} (I : Order.Ideal (Set X)) : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} | ∃ 𝒜 : Set (Set X), (∀ A ∈ 𝒜, A ∈ I) ∧ ⋃₀ 𝒜 = Set.univ ∧ #𝒜 = κ}

private noncomputable def idealCof {X : Type} (I : Order.Ideal (Set X)) : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} | ∃ 𝒜 : Set (Set X),
    (∀ A ∈ 𝒜, A ∈ I) ∧ (∀ A ∈ I, ∃ B ∈ 𝒜, A ⊆ B) ∧ #𝒜 = κ}

namespace Baire

/-- Additivity of the meager ideal on Baire space, `add(ℳ)`. -/
noncomputable def addMeager : Cardinal.{0} := idealAdd meagerIdeal

/-- Uniformity of the meager ideal on Baire space, `non(ℳ)`. -/
noncomputable def nonMeager : Cardinal.{0} := idealNon meagerIdeal

/-- Cofinality of the meager ideal on Baire space, `cof(ℳ)`. -/
noncomputable def cofMeager : Cardinal.{0} := idealCof meagerIdeal

theorem addMeager_def : addMeager = sInf {κ : Cardinal.{0} | ∃ 𝒜 : Set (Set (ℕ → ℕ)),
    (∀ A ∈ 𝒜, A ∈ meagerIdeal) ∧ ⋃₀ 𝒜 ∉ meagerIdeal ∧ #𝒜 = κ} := by rfl

theorem nonMeager_def : nonMeager =
    sInf {κ : Cardinal.{0} | ∃ A : Set (ℕ → ℕ), A ∉ meagerIdeal ∧ #A = κ} := by rfl

theorem cofMeager_def : cofMeager = sInf {κ : Cardinal.{0} | ∃ 𝒜 : Set (Set (ℕ → ℕ)),
    (∀ A ∈ 𝒜, A ∈ meagerIdeal) ∧ (∀ A ∈ meagerIdeal, ∃ B ∈ 𝒜, A ⊆ B) ∧ #𝒜 = κ} := by rfl

end Baire

namespace Lebesgue

/-- Additivity of the Lebesgue null ideal on `ℝ`, `add(𝒩)`. -/
noncomputable def addNull : Cardinal.{0} := idealAdd nullIdeal

/-- Covering number of the Lebesgue null ideal on `ℝ`, `cov(𝒩)`. -/
noncomputable def covNull : Cardinal.{0} := idealCov nullIdeal

/-- Cofinality of the Lebesgue null ideal on `ℝ`, `cof(𝒩)`. -/
noncomputable def cofNull : Cardinal.{0} := idealCof nullIdeal

theorem addNull_def : addNull = sInf {κ : Cardinal.{0} | ∃ 𝒜 : Set (Set ℝ),
    (∀ A ∈ 𝒜, A ∈ nullIdeal) ∧ ⋃₀ 𝒜 ∉ nullIdeal ∧ #𝒜 = κ} := by rfl

theorem covNull_def : covNull = sInf {κ : Cardinal.{0} | ∃ 𝒜 : Set (Set ℝ),
    (∀ A ∈ 𝒜, A ∈ nullIdeal) ∧ ⋃₀ 𝒜 = Set.univ ∧ #𝒜 = κ} := by rfl

theorem cofNull_def : cofNull = sInf {κ : Cardinal.{0} | ∃ 𝒜 : Set (Set ℝ),
    (∀ A ∈ 𝒜, A ∈ nullIdeal) ∧
      (∀ A ∈ nullIdeal, ∃ B ∈ 𝒜, A ⊆ B) ∧ #𝒜 = κ} := by rfl

end Lebesgue

private theorem idealAdd_le_of_sUnion_notMem {X : Type} {I : Order.Ideal (Set X)}
    {𝒜 : Set (Set X)} (h𝒜 : ∀ A ∈ 𝒜, A ∈ I) (hnot : ⋃₀ 𝒜 ∉ I) : idealAdd I ≤ #𝒜 :=
  csInf_le (OrderBot.bddBelow _) ⟨𝒜, h𝒜, hnot, rfl⟩

private theorem idealCov_le_of_sUnion_eq_univ {X : Type} {I : Order.Ideal (Set X)}
    {𝒜 : Set (Set X)} (h𝒜 : ∀ A ∈ 𝒜, A ∈ I) (hcov : ⋃₀ 𝒜 = Set.univ) : idealCov I ≤ #𝒜 :=
  csInf_le (OrderBot.bddBelow _) ⟨𝒜, h𝒜, hcov, rfl⟩

private theorem idealCof_le_of_cofinal {X : Type} {I : Order.Ideal (Set X)}
    {𝒜 : Set (Set X)} (h𝒜 : ∀ A ∈ 𝒜, A ∈ I) (hcof : ∀ A ∈ I, ∃ B ∈ 𝒜, A ⊆ B) :
    idealCof I ≤ #𝒜 := csInf_le (OrderBot.bddBelow _) ⟨𝒜, h𝒜, hcof, rfl⟩

private theorem univ_notMem_of_isProper {X : Type} {I : Order.Ideal (Set X)}
    (hI : I.IsProper) : (Set.univ : Set X) ∉ I := fun huniv ↦
  hI.ne_top (top_le_iff.mp fun A _ ↦ I.lower (Set.subset_univ A) huniv)

private theorem exists_notMem_card_eq_idealNon {X : Type} {I : Order.Ideal (Set X)}
    (hI : I.IsProper) : ∃ A : Set X, A ∉ I ∧ #A = idealNon I := by
  have hne : {κ : Cardinal.{0} | ∃ A : Set X, A ∉ I ∧ #A = κ}.Nonempty :=
    ⟨#(Set.univ : Set X), Set.univ, univ_notMem_of_isProper hI, rfl⟩
  exact csInf_mem hne

private theorem exists_cofinal_card_eq_idealCof {X : Type} (I : Order.Ideal (Set X)) :
    ∃ 𝒜 : Set (Set X), (∀ A ∈ 𝒜, A ∈ I) ∧ (∀ A ∈ I, ∃ B ∈ 𝒜, A ⊆ B) ∧ #𝒜 = idealCof I := by
  have hne : {κ : Cardinal.{0} | ∃ 𝒜 : Set (Set X),
      (∀ A ∈ 𝒜, A ∈ I) ∧ (∀ A ∈ I, ∃ B ∈ 𝒜, A ⊆ B) ∧ #𝒜 = κ}.Nonempty :=
    ⟨#(I : Set (Set X)), (I : Set (Set X)), fun _ h ↦ h, fun A h ↦ ⟨A, h, Subset.rfl⟩, rfl⟩
  exact csInf_mem hne

private theorem aleph1_le_idealAdd_of_sigma {X : Type} {I : Order.Ideal (Set X)}
    (hσ : ∀ 𝒜 : Set (Set X), 𝒜.Countable → (∀ A ∈ 𝒜, A ∈ I) → ⋃₀ 𝒜 ∈ I)
    (hnot : ⋃₀ (I : Set (Set X)) ∉ I) : ℵ₁ ≤ idealAdd I := by
  refine le_csInf ⟨#(I : Set (Set X)), (I : Set (Set X)), fun _ h ↦ h, hnot, rfl⟩ ?_
  rintro _ ⟨𝒜, h𝒜, hU, rfl⟩; by_contra hlt; push Not at hlt
  exact hU (hσ 𝒜 (Cardinal.le_aleph0_iff_set_countable.mp (Cardinal.lt_aleph_one_iff.mp hlt)) h𝒜)

private theorem idealAdd_le_idealNon_of_singleton {X : Type} {I : Order.Ideal (Set X)}
    (hI : I.IsProper) (hsing : ∀ x : X, ({x} : Set X) ∈ I) : idealAdd I ≤ idealNon I := by
  obtain ⟨A, hAnot, hAcard⟩ := exists_notMem_card_eq_idealNon hI
  let 𝒜 : Set (Set X) := (fun x : X ↦ ({x} : Set X)) '' A
  have hU : ⋃₀ 𝒜 = A := by ext x; simp [𝒜]
  calc idealAdd I ≤ #𝒜 :=
        idealAdd_le_of_sUnion_notMem (by rintro _ ⟨x, _, rfl⟩; exact hsing x) (hU.symm ▸ hAnot)
    _ ≤ #A := Cardinal.mk_image_le
    _ = idealNon I := hAcard

private theorem idealAdd_le_idealCov_of_singleton {X : Type} {I : Order.Ideal (Set X)}
    (hI : I.IsProper) (hsing : ∀ x : X, ({x} : Set X) ∈ I) : idealAdd I ≤ idealCov I := by
  have hne : {κ : Cardinal.{0} |
      ∃ 𝒜 : Set (Set X), (∀ A ∈ 𝒜, A ∈ I) ∧ ⋃₀ 𝒜 = Set.univ ∧ #𝒜 = κ}.Nonempty :=
    ⟨#(Set.range fun x : X ↦ ({x} : Set X)), Set.range fun x : X ↦ ({x} : Set X),
      by rintro _ ⟨x, rfl⟩; exact hsing x,
      Set.eq_univ_iff_forall.mpr fun x ↦ ⟨{x}, ⟨x, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨𝒜, h𝒜, hcov, hcard⟩ := csInf_mem hne
  unfold idealCov; rw [← hcard]
  exact idealAdd_le_of_sUnion_notMem h𝒜 (hcov.symm ▸ univ_notMem_of_isProper hI)

private theorem idealNon_le_idealCof_of_proper {X : Type} {I : Order.Ideal (Set X)}
    (hI : I.IsProper) : idealNon I ≤ idealCof I := by
  obtain ⟨𝒜, h𝒜, hcof, hcard⟩ := exists_cofinal_card_eq_idealCof I
  have hex : ∀ B : 𝒜, ∃ x : X, x ∉ B.1 := fun B ↦ by
    by_contra hall; push Not at hall
    exact univ_notMem_of_isProper hI (Set.eq_univ_iff_forall.mpr hall ▸ h𝒜 B.1 B.2)
  choose f hf using hex
  have hnot : Set.range f ∉ I := fun hmem ↦ by
    obtain ⟨B, hB𝒜, hsub⟩ := hcof (Set.range f) hmem; exact hf ⟨B, hB𝒜⟩ (hsub ⟨⟨B, hB𝒜⟩, rfl⟩)
  calc idealNon I ≤ #(Set.range f) := csInf_le (OrderBot.bddBelow _) ⟨_, hnot, rfl⟩
    _ ≤ #𝒜 := Cardinal.mk_range_le
    _ = idealCof I := hcard

private theorem idealCov_le_idealCof_of_singleton {X : Type} {I : Order.Ideal (Set X)}
    (hsing : ∀ x : X, ({x} : Set X) ∈ I) : idealCov I ≤ idealCof I := by
  obtain ⟨𝒜, h𝒜, hcof, hcard⟩ := exists_cofinal_card_eq_idealCof I
  have hcov : ⋃₀ 𝒜 = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
    obtain ⟨B, hB𝒜, hxB⟩ := hcof {x} (hsing x); exact ⟨B, hB𝒜, hxB rfl⟩
  exact hcard ▸ idealCov_le_of_sUnion_eq_univ h𝒜 hcov

private theorem singleton_mem_meagerIdeal (x : ℕ → ℕ) :
    ({x} : Set (ℕ → ℕ)) ∈ Baire.meagerIdeal :=
  Baire.mem_meagerIdeal_iff.mpr
    (PaperLib.Cardinal.Baire.isNowhereDense_of_isCompact_baire isCompact_singleton).isMeagre

private theorem meagerIdeal_isProper : Baire.meagerIdeal.IsProper :=
  ⟨fun htop ↦ PaperLib.Cardinal.Baire.not_isMeagre_univ_baire (Baire.mem_meagerIdeal_iff.mp
    (show (Set.univ : Set (ℕ → ℕ)) ∈ Baire.meagerIdeal by
      rw [← SetLike.mem_coe, htop]; trivial))⟩

private theorem sUnion_meagerIdeal_notMem :
    ⋃₀ (Baire.meagerIdeal : Set (Set (ℕ → ℕ))) ∉ Baire.meagerIdeal := by
  have heq : ⋃₀ (Baire.meagerIdeal : Set (Set (ℕ → ℕ))) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun x ↦ ⟨{x}, singleton_mem_meagerIdeal x, rfl⟩
  rw [heq, Baire.mem_meagerIdeal_iff]; exact PaperLib.Cardinal.Baire.not_isMeagre_univ_baire

private theorem singleton_mem_nullIdeal (x : ℝ) :
    ({x} : Set ℝ) ∈ Lebesgue.nullIdeal :=
  Lebesgue.mem_nullIdeal_iff.mpr (MeasureTheory.measure_singleton x)

private theorem volume_univ_real_ne_zero : MeasureTheory.volume (Set.univ : Set ℝ) ≠ 0 := by
  intro huniv
  have h0 : MeasureTheory.volume (Set.Ioo (0 : ℝ) 1) = 0 :=
    MeasureTheory.measure_mono_null (Set.subset_univ _) huniv
  rw [Real.volume_Ioo] at h0; norm_num at h0

private theorem nullIdeal_isProper : Lebesgue.nullIdeal.IsProper :=
  ⟨fun htop ↦ volume_univ_real_ne_zero (Lebesgue.mem_nullIdeal_iff.mp
    (show (Set.univ : Set ℝ) ∈ Lebesgue.nullIdeal by
      rw [← SetLike.mem_coe, htop]; trivial))⟩

private theorem sUnion_nullIdeal_notMem :
    ⋃₀ (Lebesgue.nullIdeal : Set (Set ℝ)) ∉ Lebesgue.nullIdeal := by
  have heq : ⋃₀ (Lebesgue.nullIdeal : Set (Set ℝ)) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun x ↦ ⟨{x}, singleton_mem_nullIdeal x, rfl⟩
  rw [heq, Lebesgue.mem_nullIdeal_iff]; exact volume_univ_real_ne_zero

namespace Baire

theorem aleph_one_le_addMeager : ℵ₁ ≤ addMeager :=
  aleph1_le_idealAdd_of_sigma isSigmaIdeal_meagerIdeal sUnion_meagerIdeal_notMem

theorem addMeager_le_nonMeager : addMeager ≤ nonMeager :=
  idealAdd_le_idealNon_of_singleton meagerIdeal_isProper singleton_mem_meagerIdeal

theorem addMeager_le_covMeager : addMeager ≤ PaperLib.Cardinal.Baire.covMeager := by
  obtain ⟨𝒞, hcard, hM, hcov⟩ := PaperLib.Cardinal.Baire.exists_cover_isMeagre_mk_eq_covMeager
  rw [addMeager, ← hcard]
  exact idealAdd_le_of_sUnion_notMem (fun M h ↦ mem_meagerIdeal_iff.mpr (hM M h))
    (hcov.symm ▸ univ_notMem_of_isProper meagerIdeal_isProper)

theorem nonMeager_le_cofMeager : nonMeager ≤ cofMeager :=
  idealNon_le_idealCof_of_proper meagerIdeal_isProper

theorem covMeager_le_cofMeager : PaperLib.Cardinal.Baire.covMeager ≤ cofMeager := by
  obtain ⟨𝒜, h𝒜, hcof, hcard⟩ := exists_cofinal_card_eq_idealCof meagerIdeal
  have hcov : ⋃₀ 𝒜 = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
    obtain ⟨B, hB𝒜, hxB⟩ := hcof {x} (singleton_mem_meagerIdeal x); exact ⟨B, hB𝒜, hxB rfl⟩
  exact (PaperLib.Cardinal.Baire.covMeager_le_of_cover
    (fun M h ↦ mem_meagerIdeal_iff.mp (h𝒜 M h)) hcov).trans_eq hcard

end Baire

namespace Lebesgue

theorem aleph_one_le_addNull : ℵ₁ ≤ addNull :=
  aleph1_le_idealAdd_of_sigma isSigmaIdeal_nullIdeal sUnion_nullIdeal_notMem

theorem addNull_le_lebesgueNonNullNumber : addNull ≤ Cardinal.lebesgueNonNullNumber := by
  obtain ⟨A, hAne, hAcard⟩ :=
    (MeasureTheory.volume : MeasureTheory.Measure ℝ).exists_measure_ne_zero_card_eq_nonNullNumber
      volume_univ_real_ne_zero
  let 𝒜 : Set (Set ℝ) := (fun x : ℝ ↦ ({x} : Set ℝ)) '' A
  have hU : ⋃₀ 𝒜 = A := by ext x; simp [𝒜]
  have hAnot : A ∉ nullIdeal := fun h ↦ hAne (mem_nullIdeal_iff.mp h)
  calc addNull ≤ #𝒜 :=
        idealAdd_le_of_sUnion_notMem (by rintro _ ⟨x, _, rfl⟩; exact singleton_mem_nullIdeal x)
          (hU.symm ▸ hAnot)
    _ ≤ #A := Cardinal.mk_image_le
    _ = Cardinal.lebesgueNonNullNumber := hAcard

theorem addNull_le_covNull : addNull ≤ covNull :=
  idealAdd_le_idealCov_of_singleton nullIdeal_isProper singleton_mem_nullIdeal

theorem lebesgueNonNullNumber_le_cofNull : Cardinal.lebesgueNonNullNumber ≤ cofNull := by
  obtain ⟨𝒜, h𝒜, hcof, hcard⟩ := exists_cofinal_card_eq_idealCof nullIdeal
  have hex : ∀ B : 𝒜, ∃ x : ℝ, x ∉ B.1 := fun B ↦ by
    by_contra hall; push Not at hall
    exact univ_notMem_of_isProper nullIdeal_isProper
      (Set.eq_univ_iff_forall.mpr hall ▸ h𝒜 B.1 B.2)
  choose f hf using hex
  have hnot : (MeasureTheory.volume : MeasureTheory.Measure ℝ) (Set.range f) ≠ 0 := fun hzero ↦ by
    obtain ⟨B, hB𝒜, hsub⟩ := hcof (Set.range f) (mem_nullIdeal_iff.mpr hzero)
    exact hf ⟨B, hB𝒜⟩ (hsub ⟨⟨B, hB𝒜⟩, rfl⟩)
  calc Cardinal.lebesgueNonNullNumber
        ≤ #(Set.range f) :=
          (MeasureTheory.volume : MeasureTheory.Measure ℝ).nonNullNumber_le_of_measure_ne_zero
            hnot
    _ ≤ #𝒜 := Cardinal.mk_range_le
    _ = cofNull := hcard

theorem covNull_le_cofNull : covNull ≤ cofNull :=
  idealCov_le_idealCof_of_singleton singleton_mem_nullIdeal

end Lebesgue

/-! #### Baire cylinders, cofinality upper bounds, and compact-box criterion -/

private def baireCyl (s : List ℕ) : Set (ℕ → ℕ) :=
  {x : ℕ → ℕ | ∀ i (hi : i < s.length), x i = s[i]}

private theorem isOpen_baireCyl (s : List ℕ) : IsOpen (baireCyl s) := by
  have heq : baireCyl s = ⋂ i : Fin s.length, (fun x : ℕ → ℕ ↦ x i.1) ⁻¹' {s[i.1]} := by
    ext x; simp only [baireCyl, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff]
    exact ⟨fun h i ↦ h i.1 i.2, fun h i hi ↦ h ⟨i, hi⟩⟩
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ (isOpen_discrete _).preimage (continuous_apply i.1)

private theorem baireCyl_nonempty (s : List ℕ) : (baireCyl s).Nonempty :=
  ⟨fun i ↦ if hi : i < s.length then s[i] else 0, fun i hi ↦ by simp [hi]⟩

private theorem exists_baireCyl_subset_of_isOpen {U : Set (ℕ → ℕ)} (hU : IsOpen U)
    {x : ℕ → ℕ} (hx : x ∈ U) : ∃ L : ℕ, baireCyl (List.ofFn fun i : Fin L ↦ x i) ⊆ U := by
  rw [isOpen_pi_iff] at hU; obtain ⟨I, u, hu, hIxU⟩ := hU x hx; let L := I.sup id + 1
  refine ⟨L, fun y hy ↦ hIxU fun i hi ↦ ?_⟩
  have hiL : i < L := Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_coe.mp hi))
  have hyi : y i = x i := by
    have h1 := hy i (by rw [List.length_ofFn]; exact hiL); rwa [List.getElem_ofFn] at h1
  rw [hyi]; exact (hu i hi).2

private theorem isClosed_baire_eq_of_cyl_disjoint {F₁ F₂ : Set (ℕ → ℕ)}
    (hF₁ : IsClosed F₁) (hF₂ : IsClosed F₂)
    (heq : {s : List ℕ | Disjoint (baireCyl s) F₁} = {s : List ℕ | Disjoint (baireCyl s) F₂}) :
    F₁ = F₂ := by
  have hsub : ∀ {A B : Set (ℕ → ℕ)}, IsClosed B →
      (∀ s : List ℕ, Disjoint (baireCyl s) B → Disjoint (baireCyl s) A) → A ⊆ B := by
    intro A B hB hdisj x hxA; by_contra hxB
    obtain ⟨L, hL⟩ := exists_baireCyl_subset_of_isOpen hB.isOpen_compl hxB
    have hdisjB : Disjoint (baireCyl (List.ofFn fun i : Fin L ↦ x i)) B :=
      Set.disjoint_left.mpr fun y hy ↦ hL hy
    exact Set.disjoint_left.mp (hdisj _ hdisjB) (fun i hi ↦ by rw [List.getElem_ofFn]) hxA
  exact Set.Subset.antisymm (hsub hF₂ fun s hs ↦ (Set.ext_iff.mp heq s).mpr hs)
    (hsub hF₁ fun s hs ↦ (Set.ext_iff.mp heq s).mp hs)

namespace Baire

theorem cofMeager_le_continuum : cofMeager ≤ 𝔠 := by
  let CND := {F : Set (ℕ → ℕ) // IsClosed F ∧ IsNowhereDense F}
  have hCND_le : #CND ≤ 𝔠 := by
    let φ : CND → Set (List ℕ) := fun F ↦ {s : List ℕ | Disjoint (baireCyl s) F.1}
    have hφ_inj : Function.Injective φ := fun F₁ F₂ h ↦
      Subtype.ext (isClosed_baire_eq_of_cyl_disjoint F₁.2.1 F₂.2.1 h)
    calc #CND ≤ #(Set (List ℕ)) := Cardinal.mk_le_of_injective hφ_inj
      _ = (2 : Cardinal.{0}) ^ #(List ℕ) := Cardinal.mk_set
      _ ≤ (2 : Cardinal.{0}) ^ ℵ₀ :=
          Cardinal.power_le_power_left (by norm_num) Cardinal.mk_le_aleph0
      _ = 𝔠 := Cardinal.two_power_aleph0
  let 𝒜 : Set (Set (ℕ → ℕ)) := Set.range fun F : ℕ → CND ↦ ⋃ n : ℕ, (F n).1
  have h𝒜_mem : ∀ M ∈ 𝒜, M ∈ meagerIdeal := by
    rintro _ ⟨F, rfl⟩
    exact mem_meagerIdeal_iff.mpr (isMeagre_iUnion fun n ↦ (F n).2.2.isMeagre)
  have h𝒜_cof : ∀ M ∈ meagerIdeal, ∃ B ∈ 𝒜, M ⊆ B := by
    intro M hM
    obtain ⟨S, hSnd, hScnt, hMsub⟩ :=
      isMeagre_iff_countable_union_isNowhereDense.mp (mem_meagerIdeal_iff.mp hM)
    by_cases hSne : S.Nonempty
    · obtain ⟨f, hf⟩ := hScnt.exists_eq_range hSne
      refine ⟨⋃ n : ℕ, closure (f n),
        ⟨fun n ↦ ⟨closure (f n), isClosed_closure,
          (hSnd (f n) (hf ▸ Set.mem_range_self n)).closure⟩, rfl⟩, fun x hx ↦ ?_⟩
      obtain ⟨t, htS, hxt⟩ := hMsub hx; obtain ⟨n, rfl⟩ := hf ▸ htS
      exact Set.mem_iUnion.mpr ⟨n, subset_closure hxt⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hSne; subst hSne
      have hMe : M = ∅ := Set.eq_empty_of_subset hMsub Set.sUnion_empty; subst hMe
      exact ⟨⋃ _ : ℕ, (∅ : Set (ℕ → ℕ)),
        ⟨fun _ ↦ ⟨∅, isClosed_empty, isNowhereDense_empty⟩, rfl⟩, Set.empty_subset _⟩
  calc cofMeager ≤ #𝒜 := idealCof_le_of_cofinal h𝒜_mem h𝒜_cof
    _ ≤ #(ℕ → CND) := Cardinal.mk_range_le
    _ = #CND ^ ℵ₀ := by simp
    _ ≤ 𝔠 ^ ℵ₀ := Cardinal.power_le_power_right hCND_le
    _ = 𝔠 := by rw [← Cardinal.two_power_aleph0, ← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0]

end Baire

private theorem isOpen_real_eq_of_rat_Ioo {U₁ U₂ : Set ℝ} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (heq : {q : ℚ × ℚ | Set.Ioo (q.1 : ℝ) (q.2 : ℝ) ⊆ U₁} =
           {q : ℚ × ℚ | Set.Ioo (q.1 : ℝ) (q.2 : ℝ) ⊆ U₂}) : U₁ = U₂ := by
  have hsub : ∀ {A B : Set ℝ}, IsOpen A →
      (∀ q : ℚ × ℚ, Set.Ioo (q.1 : ℝ) (q.2 : ℝ) ⊆ A → Set.Ioo (q.1 : ℝ) (q.2 : ℝ) ⊆ B) →
      A ⊆ B := by
    intro A B hA hAB x hxA; obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hA x hxA
    obtain ⟨a, _, ha2⟩ := exists_rat_btwn (sub_lt_self x hεpos)
    obtain ⟨b, hb1, _⟩ := exists_rat_btwn (lt_add_of_pos_right x hεpos)
    refine hAB (a, b) (fun y hy ↦ hball ?_) ⟨ha2, hb1⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
  exact Set.Subset.antisymm (hsub hU₁ fun q hq ↦ (Set.ext_iff.mp heq q).mp hq)
    (hsub hU₂ fun q hq ↦ (Set.ext_iff.mp heq q).mpr hq)

namespace Lebesgue

theorem cofNull_le_continuum : cofNull ≤ 𝔠 := by
  let OpenR := {U : Set ℝ // IsOpen U}
  have hOpenR_le : #OpenR ≤ 𝔠 := by
    let φ : OpenR → Set (ℚ × ℚ) := fun U ↦ {q : ℚ × ℚ | Set.Ioo (q.1 : ℝ) (q.2 : ℝ) ⊆ U.1}
    have hφ_inj : Function.Injective φ := fun U₁ U₂ h ↦
      Subtype.ext (isOpen_real_eq_of_rat_Ioo U₁.2 U₂.2 h)
    calc #OpenR ≤ #(Set (ℚ × ℚ)) := Cardinal.mk_le_of_injective hφ_inj
      _ = (2 : Cardinal.{0}) ^ #(ℚ × ℚ) := Cardinal.mk_set
      _ ≤ (2 : Cardinal.{0}) ^ ℵ₀ :=
          Cardinal.power_le_power_left (by norm_num) Cardinal.mk_le_aleph0
      _ = 𝔠 := Cardinal.two_power_aleph0
  let 𝒢 : Set (ℕ → OpenR) := {U | MeasureTheory.volume (⋂ n : ℕ, (U n).1) = 0}
  let 𝒜 : Set (Set ℝ) := (fun U : ℕ → OpenR ↦ ⋂ n : ℕ, (U n).1) '' 𝒢
  have h𝒜_mem : ∀ N ∈ 𝒜, N ∈ nullIdeal := by
    rintro _ ⟨U, hU, rfl⟩; exact mem_nullIdeal_iff.mpr hU
  have h𝒜_cof : ∀ N ∈ nullIdeal, ∃ B ∈ 𝒜, N ⊆ B := by
    intro N hN; rw [mem_nullIdeal_iff] at hN
    have hex : ∀ n : ℕ,
        ∃ U : OpenR, N ⊆ U.1 ∧ MeasureTheory.volume U.1 < ((n + 1 : ℕ) : ENNReal)⁻¹ := by
      intro n
      have hpos : (0 : ENNReal) < ((n + 1 : ℕ) : ENNReal)⁻¹ := by
        rw [ENNReal.inv_pos]; exact ENNReal.natCast_ne_top (n + 1)
      obtain ⟨U, hNU, hUopen, hUvol⟩ := Set.exists_isOpen_lt_of_lt N _ (hN.symm ▸ hpos)
      exact ⟨⟨U, hUopen⟩, hNU, hUvol⟩
    choose U hNU hUvol using hex
    have hvol0 : MeasureTheory.volume (⋂ n : ℕ, (U n).1) = 0 := by
      apply le_antisymm _ (zero_le : (0 : ENNReal) ≤ _); apply le_of_forall_pos_le_add
      intro ε hε; rw [zero_add]; obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hε.ne'
      calc MeasureTheory.volume (⋂ k : ℕ, (U k).1)
            ≤ MeasureTheory.volume (U n).1 := MeasureTheory.measure_mono (Set.iInter_subset _ n)
        _ ≤ ((n + 1 : ℕ) : ENNReal)⁻¹ := le_of_lt (hUvol n)
        _ ≤ (n : ENNReal)⁻¹ := by
            by_cases hn0 : n = 0
            · subst hn0; simp
            · exact ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ n)
        _ ≤ ε := le_of_lt hn
    exact ⟨⋂ n : ℕ, (U n).1, ⟨U, hvol0, rfl⟩, Set.subset_iInter hNU⟩
  calc cofNull ≤ #𝒜 := idealCof_le_of_cofinal h𝒜_mem h𝒜_cof
    _ ≤ #𝒢 := Cardinal.mk_image_le
    _ ≤ #(ℕ → OpenR) := Cardinal.mk_subtype_le _
    _ = #OpenR ^ ℵ₀ := by simp
    _ ≤ 𝔠 ^ ℵ₀ := Cardinal.power_le_power_right hOpenR_le
    _ = 𝔠 := by rw [← Cardinal.two_power_aleph0, ← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0]

end Lebesgue

/-- Key Baire-category lemma: for every meager set `M ⊆ ℕ → ℕ`, a single function `g : ℕ → ℕ`
eventually dominates every monotone `f : ℕ → ℕ` whose compact box `{x | x ≤ f}` lies in `M`. -/
private theorem exists_eventuallyLE_of_compactBox_subset_meagre
    {M : Set (ℕ → ℕ)} (hM : IsMeagre M) :
    ∃ g : ℕ → ℕ, ∀ f : ℕ → ℕ, Monotone f → {x : ℕ → ℕ | x ≤ f} ⊆ M →
      ∀ᶠ n in Filter.atTop, f n ≤ g n := by
  obtain ⟨S, hSnd, hScnt, hMsub⟩ := isMeagre_iff_countable_union_isNowhereDense.mp hM
  have hexF : ∃ F : ℕ → Set (ℕ → ℕ),
      (∀ k, IsClosed (F k) ∧ IsNowhereDense (F k)) ∧ M ⊆ ⋃ k, F k := by
    by_cases hSne : S.Nonempty
    · obtain ⟨f, hf⟩ := hScnt.exists_eq_range hSne
      refine ⟨fun k ↦ closure (f k), fun k ↦ ⟨isClosed_closure,
        (hSnd (f k) (hf ▸ Set.mem_range_self k)).closure⟩, fun x hx ↦ ?_⟩
      obtain ⟨t, htS, hxt⟩ := hMsub hx; obtain ⟨k, rfl⟩ := hf ▸ htS
      exact Set.mem_iUnion.mpr ⟨k, subset_closure hxt⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hSne; subst hSne
      exact ⟨fun _ ↦ ∅, fun _ ↦ ⟨isClosed_empty, isNowhereDense_empty⟩, hMsub.trans (by simp)⟩
  obtain ⟨F, hF, hMF⟩ := hexF
  have hex_ext : ∀ (k : ℕ) (s : List ℕ) (m : ℕ),
      ∃ (L : ℕ) (t : Fin L → ℕ) (hsL : s.length ≤ L) (hmL : m ≤ L),
        (∀ i (hi : i < s.length), t ⟨i, lt_of_lt_of_le hi hsL⟩ = s[i]) ∧
        (∀ i (_ : s.length ≤ i) (hi₂ : i < m), t ⟨i, lt_of_lt_of_le hi₂ hmL⟩ = 0) ∧
        Disjoint (baireCyl (List.ofFn t)) (F k) := by
    intro k s m
    let u := s ++ List.replicate (m - s.length) 0
    have hnotSub : ¬ baireCyl u ⊆ F k := fun hsub ↦ by
      have hint : (interior (F k)).Nonempty :=
        (baireCyl_nonempty u).mono (interior_maximal hsub (isOpen_baireCyl u))
      have hnd := (hF k).2; rw [IsNowhereDense, (hF k).1.closure_eq] at hnd
      exact Set.not_nonempty_empty (hnd ▸ hint)
    obtain ⟨y, hyu, hyF⟩ := Set.not_subset.mp hnotSub
    obtain ⟨L₀, hL₀⟩ := exists_baireCyl_subset_of_isOpen (hF k).1.isOpen_compl hyF
    let L := max L₀ u.length
    refine ⟨L, fun i : Fin L ↦ y i.1, le_trans (by simp [u]) (le_max_right _ _),
      le_trans (by simp [u]; omega) (le_max_right _ _), ?_, ?_, ?_⟩
    · intro i hi; dsimp only
      have hyi : y i = u[i]'(by simp [u]; omega) := hyu i (by simp [u]; omega)
      rw [hyi]; exact List.getElem_append_left hi
    · intro i hi₁ hi₂; dsimp only
      have hyi : y i = u[i]'(by simp [u]; omega) := hyu i (by simp [u]; omega)
      rw [hyi]; simp [u, List.getElem_append_right hi₁]
    · rw [Set.disjoint_left]; intro z hz; refine hL₀ fun i hi ↦ ?_
      have hiL : i < L := lt_of_lt_of_le (by simpa using hi) (le_max_left _ _)
      have hzi := hz i (by rw [List.length_ofFn]; exact hiL)
      rw [List.getElem_ofFn] at hzi; rw [List.getElem_ofFn]; exact hzi
  choose L t hsL hmL hts ht0 htdisj using hex_ext
  let hfun : (ℕ × List ℕ) → ℕ → ℕ := fun p m ↦ (Finset.univ.image (t p.1 p.2 m)).sup id + 1
  have hbdd := Cardinal.isEventuallyBoundedSeq_of_countable (Set.countable_range hfun)
  rw [Topology.isEventuallyBoundedSeq_iff] at hbdd; obtain ⟨g, hg⟩ := hbdd
  refine ⟨g, fun f hf_mono hKfM ↦ ?_⟩
  let K : Set (ℕ → ℕ) := {x : ℕ → ℕ | x ≤ f}
  have hK_nonempty : Nonempty K := ⟨⟨fun _ ↦ 0, fun _ ↦ Nat.zero_le _⟩⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp (Descriptive.isCompact_Iic_baire f)
  have : BaireSpace K := inferInstance
  have hK_cov : (⋃ k : ℕ, ((↑) : K → ℕ → ℕ) ⁻¹' F k) = Set.univ := by
    ext ⟨x, hx⟩; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    exact Set.mem_iUnion.mp (hMF (hKfM hx))
  have hex_k : ∃ k : ℕ, (interior (((↑) : K → ℕ → ℕ) ⁻¹' F k)).Nonempty := by
    by_contra hall; push Not at hall
    have hmeag : IsMeagre (Set.univ : Set K) := by
      rw [← hK_cov]; refine isMeagre_iUnion fun k ↦ IsNowhereDense.isMeagre ?_
      rw [IsNowhereDense, ((hF k).1.preimage continuous_subtype_val).closure_eq]; exact hall k
    have hne := (dense_of_mem_residual (hmeag : (Set.univ : Set K)ᶜ ∈ residual K)).nonempty
    simp at hne
  obtain ⟨k, ⟨⟨x₀, hx₀K⟩, hx₀int⟩⟩ := hex_k
  obtain ⟨W, hWF, hWopen, hx₀W⟩ := mem_interior.mp hx₀int
  obtain ⟨V, hVopen, hVW⟩ := isOpen_induced_iff.mp hWopen
  have hx₀V : x₀ ∈ V := show (⟨x₀, hx₀K⟩ : K) ∈ ((↑) : K → ℕ → ℕ) ⁻¹' V from hVW.symm ▸ hx₀W
  obtain ⟨L₀, hL₀V⟩ := exists_baireCyl_subset_of_isOpen hVopen hx₀V
  let s : List ℕ := List.ofFn fun i : Fin L₀ ↦ x₀ i
  have hs_le : ∀ i (hi : i < s.length), s[i] ≤ f i := fun i hi ↦ by
    have : s[i] = x₀ i := by simp [s]
    rw [this]; exact hx₀K i
  have hs_sub : baireCyl s ∩ K ⊆ F k := fun z ⟨hzCyl, hzK⟩ ↦
    hWF (show (⟨z, hzK⟩ : K) ∈ W from hVW ▸ hL₀V hzCyl)
  have hf_le_h : ∀ᶠ m in Filter.atTop, f m ≤ hfun (k, s) m := by
    rw [Filter.eventually_atTop]; refine ⟨s.length, fun m _ ↦ ?_⟩
    by_contra hnot; push Not at hnot
    have hex_j : ∃ j : Fin (L k s m), f j.1 < t k s m j := by
      by_contra hall; push Not at hall
      let z : ℕ → ℕ := fun i ↦ if hi : i < L k s m then t k s m ⟨i, hi⟩ else 0
      have hzK : z ∈ K := fun i ↦ by
        dsimp only [z]; split_ifs with hi
        · exact hall ⟨i, hi⟩
        · exact Nat.zero_le _
      have hzCylt : z ∈ baireCyl (List.ofFn (t k s m)) := fun i hi ↦ by
        have hi' : i < L k s m := by simpa using hi
        simp [z, hi']
      have hzCyls : z ∈ baireCyl s := fun i hi ↦ by
        have hi' : i < L k s m := lt_of_lt_of_le hi (hsL k s m)
        simp only [z, hi', ↓reduceDIte]; exact hts k s m i hi
      exact Set.disjoint_left.mp (htdisj k s m) hzCylt (hs_sub ⟨hzCyls, hzK⟩)
    obtain ⟨j, hj⟩ := hex_j
    have hmj : m ≤ j.1 := by
      by_contra hjlt; push Not at hjlt
      by_cases hjs : j.1 < s.length
      · have h1 : t k s m j = s[j.1] := hts k s m j.1 hjs
        have h2 : s[j.1] ≤ f j.1 := hs_le j.1 hjs; omega
      · have h1 : t k s m j = 0 := ht0 k s m j.1 (by omega) hjlt; omega
    have hfmj : f m ≤ f j.1 := hf_mono hmj
    have ht_le : t k s m j ≤ (Finset.univ.image (t k s m)).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    dsimp only [hfun] at hnot; omega
  exact (hf_le_h.and (hg (hfun (k, s)) ⟨(k, s), rfl⟩)).mono fun _ h ↦ h.1.trans h.2

namespace Baire

theorem addMeager_le_boundingNumber : addMeager ≤ Cardinal.boundingNumber := by
  obtain ⟨ℱ, hℱ, hℱcard⟩ := Cardinal.exists_not_isEventuallyBoundedSeq_card_eq
  let 𝒜 : Set (Set (ℕ → ℕ)) := (fun f : ℕ → ℕ ↦ {x : ℕ → ℕ | x ≤ strictify f}) '' ℱ
  have h𝒜_mem : ∀ M ∈ 𝒜, M ∈ meagerIdeal := by
    rintro _ ⟨f, _, rfl⟩
    exact mem_meagerIdeal_iff.mpr (PaperLib.Cardinal.Baire.isNowhereDense_of_isCompact_baire
      (Descriptive.isCompact_Iic_baire (strictify f))).isMeagre
  have h𝒜_not : ⋃₀ 𝒜 ∉ meagerIdeal := fun hM ↦ by
    obtain ⟨g, hg⟩ := exists_eventuallyLE_of_compactBox_subset_meagre
      (mem_meagerIdeal_iff.mp hM)
    refine hℱ ?_
    rw [Topology.isEventuallyBoundedSeq_iff]
    exact ⟨g, fun f hfℱ ↦ ((Filter.Eventually.of_forall (le_strictify f)).and
      (hg (strictify f) (strictMono_strictify f).monotone
        (Set.subset_sUnion_of_mem ⟨f, hfℱ, rfl⟩))).mono fun _ h ↦ h.1.trans h.2⟩
  calc addMeager ≤ #𝒜 := idealAdd_le_of_sUnion_notMem h𝒜_mem h𝒜_not
    _ ≤ #ℱ := Cardinal.mk_image_le
    _ = Cardinal.boundingNumber := hℱcard

theorem dominatingNumber_le_cofMeager :
    Cardinal.dominatingNumber ≤ cofMeager := by
  obtain ⟨𝒜, h𝒜, hcof, hcard⟩ := exists_cofinal_card_eq_idealCof meagerIdeal
  choose g hg using fun M : 𝒜 ↦
    exists_eventuallyLE_of_compactBox_subset_meagre (mem_meagerIdeal_iff.mp (h𝒜 M.1 M.2))
  have h𝒟 : Topology.IsDominatingSeq (Set.range g) := by
    rw [Topology.isDominatingSeq_iff_le]
    intro f₀
    have hKf_mem : {x : ℕ → ℕ | x ≤ strictify f₀} ∈ meagerIdeal :=
      mem_meagerIdeal_iff.mpr (PaperLib.Cardinal.Baire.isNowhereDense_of_isCompact_baire
        (Descriptive.isCompact_Iic_baire (strictify f₀))).isMeagre
    obtain ⟨M, hM𝒜, hsub⟩ := hcof _ hKf_mem
    exact ⟨g ⟨M, hM𝒜⟩, ⟨⟨M, hM𝒜⟩, rfl⟩,
      ((Filter.Eventually.of_forall (le_strictify f₀)).and
        (hg ⟨M, hM𝒜⟩ (strictify f₀) (strictMono_strictify f₀).monotone hsub)).mono
        fun _ h ↦ h.1.trans h.2⟩
  calc Cardinal.dominatingNumber ≤ #(Set.range g) :=
        Cardinal.dominatingNumber_le_of_isDominatingSeq h𝒟
    _ ≤ #𝒜 := Cardinal.mk_range_le
    _ = cofMeager := hcard

end Baire

private theorem isMeagre_eventuallyLE_set (g : ℕ → ℕ) :
    IsMeagre {x : ℕ → ℕ | ∀ᶠ n in Filter.atTop, x n ≤ g n} := by
  have heq : {x : ℕ → ℕ | ∀ᶠ n in Filter.atTop, x n ≤ g n} =
      ⋃ N : ℕ, {x : ℕ → ℕ | ∀ n ≥ N, x n ≤ g n} := by
    ext x; simp [Filter.eventually_atTop]
  rw [heq]; refine isMeagre_iUnion fun N ↦ IsNowhereDense.isMeagre ?_
  have hclosed : IsClosed {x : ℕ → ℕ | ∀ n ≥ N, x n ≤ g n} := by
    have h1 : {x : ℕ → ℕ | ∀ n ≥ N, x n ≤ g n} =
        ⋂ n : {n : ℕ // N ≤ n}, (fun x : ℕ → ℕ ↦ x n.1) ⁻¹' Set.Iic (g n.1) := by ext x; simp
    rw [h1]; exact isClosed_iInter fun n ↦ (isClosed_discrete _).preimage (continuous_apply n.1)
  rw [IsNowhereDense, hclosed.closure_eq, Set.eq_empty_iff_forall_notMem]; intro x hx
  obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_interior.mp hx
  obtain ⟨L, hL⟩ := exists_baireCyl_subset_of_isOpen hUopen hxU
  let y : ℕ → ℕ := fun i ↦ if i < L then x i else g i + 1
  have hyCyl : y ∈ baireCyl (List.ofFn fun i : Fin L ↦ x i) := fun i hi ↦ by
    have hi' : i < L := by simpa using hi
    simp [y, hi']
  have hm := hUsub (hL hyCyl) (max L N) (le_max_right L N)
  have hnot : ¬ max L N < L := not_lt.mpr (le_max_left L N)
  simp only [y, hnot, ↓reduceIte] at hm; omega

namespace Baire

theorem boundingNumber_le_nonMeager : Cardinal.boundingNumber ≤ nonMeager := by
  obtain ⟨A, hAnot, hAcard⟩ := exists_notMem_card_eq_idealNon meagerIdeal_isProper
  by_contra hlt; push Not at hlt
  change idealNon meagerIdeal < Cardinal.boundingNumber at hlt
  obtain ⟨g, hg⟩ :=
    Topology.isEventuallyBoundedSeq_iff.mp
      (Cardinal.isEventuallyBoundedSeq_of_card_lt_boundingNumber (hAcard.symm ▸ hlt))
  exact hAnot (mem_meagerIdeal_iff.mpr
    (IsMeagre.mono (fun x hx ↦ hg x hx) (isMeagre_eventuallyLE_set g)))

end Baire

/-- Rothberger–Cichoń covering inequality `cov(ℳ) ≤ 𝔡` connecting
`PaperLib.Cardinal.Baire.covMeager` to `Cardinal.dominatingNumber`. -/
theorem covMeager_baire_le_dominatingNumber :
    PaperLib.Cardinal.Baire.covMeager ≤ Cardinal.dominatingNumber := by
  obtain ⟨𝒟, h𝒟, h𝒟card⟩ := Cardinal.exists_isDominatingSeq_card_eq_dominatingNumber
  rw [Topology.isDominatingSeq_iff_le] at h𝒟
  let 𝒜 : Set (Set (ℕ → ℕ)) :=
    (fun g : ℕ → ℕ ↦ {x : ℕ → ℕ | ∀ᶠ n in Filter.atTop, x n ≤ g n}) '' 𝒟
  have h𝒜_mem : ∀ M ∈ 𝒜, IsMeagre M := by
    rintro _ ⟨g, _, rfl⟩; exact isMeagre_eventuallyLE_set g
  have h𝒜_cov : ⋃₀ 𝒜 = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
    obtain ⟨g, hg𝒟, hxg⟩ := h𝒟 x; exact ⟨_, ⟨g, hg𝒟, rfl⟩, hxg⟩
  calc PaperLib.Cardinal.Baire.covMeager ≤ #𝒜 :=
        PaperLib.Cardinal.Baire.covMeager_le_of_cover h𝒜_mem h𝒜_cov
    _ ≤ #𝒟 := Cardinal.mk_image_le
    _ = Cardinal.dominatingNumber := h𝒟card

end PaperLib.SetTheory.Cichon

/-! ### Section 5: Hausdorff's $(\omega_1, \omega_1^*)$-Gap -/

namespace PaperLib.SetTheory.HausdorffGap

section
universe u

/-- An orthogonal $(\omega_1, \omega_1^*)$-pregap in $\mathcal{P}(\mathbb{N}) / \mathrm{Fin}$. -/
def IsOmega1PreGap (A B : (Cardinal.aleph.{u} 1).ord.ToType → Set ℕ) : Prop :=
  (∀ α β, α < β →
    (A α \ A β).Finite ∧ (A β \ A α).Infinite ∧ (B α \ B β).Finite ∧ (B β \ B α).Infinite) ∧
  (∀ α, Disjoint (A α) (B α))

/-- Definitional unfolding of `PaperLib.SetTheory.HausdorffGap.IsOmega1PreGap`. -/
theorem isOmega1PreGap_def (A B : (Cardinal.aleph.{u} 1).ord.ToType → Set ℕ) :
    IsOmega1PreGap A B = ((∀ α β, α < β →
      (A α \ A β).Finite ∧ (A β \ A α).Infinite ∧ (B α \ B β).Finite ∧ (B β \ B α).Infinite) ∧
      (∀ α, Disjoint (A α) (B α))) := by rfl

/-- Characterization of `PaperLib.SetTheory.HausdorffGap.IsOmega1PreGap`. -/
theorem isOmega1PreGap_iff {A B : (Cardinal.aleph.{u} 1).ord.ToType → Set ℕ} :
    IsOmega1PreGap A B ↔ (∀ α β, α < β →
      (A α \ A β).Finite ∧ (A β \ A α).Infinite ∧ (B α \ B β).Finite ∧ (B β \ B α).Infinite) ∧
      (∀ α, Disjoint (A α) (B α)) := by rfl

/-- An inseparable $(\omega_1, \omega_1^*)$-gap in $\mathcal{P}(\mathbb{N}) / \mathrm{Fin}$. -/
def IsOmega1Omega1Gap (A B : (Cardinal.aleph.{u} 1).ord.ToType → Set ℕ) : Prop :=
  IsOmega1PreGap A B ∧ ¬ ∃ C : Set ℕ, ∀ α, (A α \ C).Finite ∧ (C ∩ B α).Finite

/-- Definitional unfolding of `PaperLib.SetTheory.HausdorffGap.IsOmega1Omega1Gap`. -/
theorem isOmega1Omega1Gap_def (A B : (Cardinal.aleph.{u} 1).ord.ToType → Set ℕ) :
    IsOmega1Omega1Gap A B =
      (IsOmega1PreGap A B ∧ ¬ ∃ C : Set ℕ, ∀ α, (A α \ C).Finite ∧ (C ∩ B α).Finite) := by rfl

/-- Characterization of `PaperLib.SetTheory.HausdorffGap.IsOmega1Omega1Gap`. -/
theorem isOmega1Omega1Gap_iff {A B : (Cardinal.aleph.{u} 1).ord.ToType → Set ℕ} :
    IsOmega1Omega1Gap A B ↔
      IsOmega1PreGap A B ∧ ¬ ∃ C : Set ℕ, ∀ α, (A α \ C).Finite ∧ (C ∩ B α).Finite := by rfl

/-- Equivalent chain-form inseparability: no `C ⊆ ℕ` satisfies `A α ⊆* C ⊆* (B α)ᶜ` for all
`α < ω₁`. -/
theorem not_exists_chain_separator_of_isOmega1Omega1Gap
    {A B : (Cardinal.aleph.{u} 1).ord.ToType → Set ℕ} (h : IsOmega1Omega1Gap A B) :
    ¬ ∃ C : Set ℕ, ∀ α, (A α \ C).Finite ∧ (C \ (B α)ᶜ).Finite := fun ⟨C, hC⟩ ↦
  h.2 ⟨C, fun α ↦ ⟨(hC α).1, by simpa [Set.sdiff_compl] using (hC α).2⟩⟩

/-- Hausdorff's finiteness condition ensuring inseparability of `(A, B)`. -/
def HasHausdorffGapProperty (A B : (Cardinal.aleph.{u} 1).ord.ToType → Set ℕ) : Prop :=
  ∀ α, ∀ n : ℕ, {ξ : (Cardinal.aleph.{u} 1).ord.ToType | ξ < α ∧ A ξ ∩ B α ⊆ Set.Iio n}.Finite

/-- Definitional unfolding of `PaperLib.SetTheory.HausdorffGap.HasHausdorffGapProperty`. -/
theorem hasHausdorffGapProperty_def (A B : (Cardinal.aleph.{u} 1).ord.ToType → Set ℕ) :
    HasHausdorffGapProperty A B = (∀ α, ∀ n : ℕ,
      {ξ : (Cardinal.aleph.{u} 1).ord.ToType | ξ < α ∧ A ξ ∩ B α ⊆ Set.Iio n}.Finite) := by rfl

/-- Characterization of `PaperLib.SetTheory.HausdorffGap.HasHausdorffGapProperty`. -/
theorem hasHausdorffGapProperty_iff {A B : (Cardinal.aleph.{u} 1).ord.ToType → Set ℕ} :
    HasHausdorffGapProperty A B ↔ ∀ α, ∀ n : ℕ,
      {ξ : (Cardinal.aleph.{u} 1).ord.ToType | ξ < α ∧ A ξ ∩ B α ⊆ Set.Iio n}.Finite := by rfl

private theorem mk_Iio_ord_toType_lt_u {κ : Cardinal.{u}} (i : κ.ord.ToType) :
    #(Set.Iio i) < κ := by
  have h := Cardinal.mk_Iio_lt i (by simp [Cardinal.mk_toType, Cardinal.card_ord])
  simpa [Cardinal.mk_toType, Cardinal.card_ord] using h

private theorem uncountable_omega1 :
    ¬ (Set.univ : Set (Cardinal.aleph.{u} 1).ord.ToType).Countable := fun hcnt ↦ by
  have hle : #(Cardinal.aleph.{u} 1).ord.ToType ≤ ℵ₀ := by
    rw [← Cardinal.mk_univ]; exact Cardinal.le_aleph0_iff_set_countable.mpr hcnt
  rw [Cardinal.mk_toType, Cardinal.card_ord] at hle
  exact not_lt_of_ge hle Cardinal.aleph0_lt_aleph_one

/-- Hausdorff's inseparability criterion: every family satisfying `HasHausdorffGapProperty` admits
no separator `C ⊆ ℕ`. -/
theorem not_exists_separator_of_hasHausdorffGapProperty
    {A B : (Cardinal.aleph.{u} 1).ord.ToType → Set ℕ} (hH : HasHausdorffGapProperty A B) :
    ¬ ∃ C : Set ℕ, ∀ α, (A α \ C).Finite ∧ (C ∩ B α).Finite := by
  rintro ⟨C, hC⟩
  have hex_n : ∀ α : (Cardinal.aleph.{u} 1).ord.ToType,
      ∃ n : ℕ, (A α \ C) ∪ (C ∩ B α) ⊆ Set.Iio n := fun α ↦ by
    have hfin := (hC α).1.union (hC α).2
    exact ⟨hfin.toFinset.sup id + 1, fun x hx ↦
      Nat.lt_succ_of_le (Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hx))⟩
  choose n hn using hex_n
  have hex_m : ∃ m : ℕ, ¬ {α : (Cardinal.aleph.{u} 1).ord.ToType | n α = m}.Countable := by
    by_contra hall; push Not at hall
    have huniv : (Set.univ : Set (Cardinal.aleph.{u} 1).ord.ToType) = ⋃ m : ℕ, {α | n α = m} := by
      ext α; simp
    exact uncountable_omega1 (huniv ▸ Set.countable_iUnion hall)
  obtain ⟨m, hm⟩ := hex_m
  let S : Set (Cardinal.aleph.{u} 1).ord.ToType := {α | n α = m}
  have hex_α : ∃ α ∈ S, ¬ {ξ ∈ S | ξ < α}.Finite := by
    by_contra hall; push Not at hall
    let φ : S → ℕ := fun α ↦ (hall α.1 α.2).toFinset.card
    have hcard_lt : ∀ {x y : S}, x.1 < y.1 → φ x < φ y := fun {x y} hxy ↦ by
      have hsub : (hall x.1 x.2).toFinset ⊆ (hall y.1 y.2).toFinset := fun z hz ↦
        (hall y.1 y.2).mem_toFinset.mpr ⟨((hall x.1 x.2).mem_toFinset.mp hz).1,
          lt_trans ((hall x.1 x.2).mem_toFinset.mp hz).2 hxy⟩
      exact Finset.card_lt_card <| (Finset.ssubset_iff_of_subset hsub).mpr
        ⟨x.1, (hall y.1 y.2).mem_toFinset.mpr ⟨x.2, hxy⟩,
          fun h ↦ lt_irrefl x.1 ((hall x.1 x.2).mem_toFinset.mp h).2⟩
    have hφ_inj : Function.Injective φ := fun x y hEq ↦ by
      by_contra hne
      rcases lt_or_gt_of_ne (fun h ↦ hne (Subtype.ext h)) with h | h
      · exact ne_of_lt (hcard_lt h) hEq
      · exact ne_of_gt (hcard_lt h) hEq
    exact hm (Set.countable_coe_iff.mpr (Function.Injective.countable hφ_inj))
  obtain ⟨α, hαS, hαinf⟩ := hex_α
  refine hαinf ((hH α m).subset fun ξ ⟨hξS, hξlt⟩ ↦ ⟨hξlt, fun x ⟨hxA, hxB⟩ ↦ ?_⟩)
  by_cases hxC : x ∈ C
  · have := hn α (Or.inr ⟨hxC, hxB⟩); rwa [hαS] at this
  · have := hn ξ (Or.inl ⟨hxA, hxC⟩); rwa [hξS] at this

/-! #### Transfinite construction of Hausdorff's $(\omega_1, \omega_1^*)$-gap -/

private abbrev Omega1 := (Cardinal.aleph.{u} 1).ord.ToType

private def HistInv (α : Omega1.{u}) (prev : ∀ ξ : Omega1.{u}, ξ < α → Set ℕ × Set ℕ) : Prop :=
  (∀ ξ (h : ξ < α), Disjoint (prev ξ h).1 (prev ξ h).2) ∧
  (∀ ξ (h : ξ < α), ((prev ξ h).1 ∪ (prev ξ h).2)ᶜ.Infinite) ∧
  (∀ ξ (hξ : ξ < α) ζ (hζ : ζ < α), ξ < ζ →
    ((prev ξ hξ).1 \ (prev ζ hζ).1).Finite ∧ ((prev ζ hζ).1 \ (prev ξ hξ).1).Infinite ∧
    ((prev ξ hξ).2 \ (prev ζ hζ).2).Finite ∧ ((prev ζ hζ).2 \ (prev ξ hξ).2).Infinite) ∧
  (∀ ζ (hζ : ζ < α) (n : ℕ),
    {ξ : Omega1.{u} | ∃ hξ : ξ < α, ξ < ζ ∧ (prev ξ hξ).1 ∩ (prev ζ hζ).2 ⊆ Set.Iio n}.Finite)

private def StepInv (α : Omega1.{u}) (prev : ∀ ξ : Omega1.{u}, ξ < α → Set ℕ × Set ℕ)
    (p : Set ℕ × Set ℕ) : Prop :=
  Disjoint p.1 p.2 ∧ (p.1 ∪ p.2)ᶜ.Infinite ∧
  (∀ ξ (h : ξ < α), ((prev ξ h).1 \ p.1).Finite ∧ (p.1 \ (prev ξ h).1).Infinite ∧
    ((prev ξ h).2 \ p.2).Finite ∧ (p.2 \ (prev ξ h).2).Infinite) ∧
  (∀ n : ℕ, {ξ : Omega1.{u} | ∃ h : ξ < α, (prev ξ h).1 ∩ p.2 ⊆ Set.Iio n}.Finite)

private theorem histInv_inter_finite {α : Omega1.{u}}
    {prev : ∀ ξ : Omega1.{u}, ξ < α → Set ℕ × Set ℕ}
    (hprev : HistInv α prev) {ξ ζ : Omega1.{u}} (hξ : ξ < α) (hζ : ζ < α) :
    ((prev ξ hξ).1 ∩ (prev ζ hζ).2).Finite := by
  rcases lt_trichotomy ξ ζ with hlt | rfl | hgt
  · exact (hprev.2.2.1 ξ hξ ζ hζ hlt).1.subset fun x ⟨h1, h2⟩ ↦
      ⟨h1, fun h3 ↦ Set.disjoint_left.mp (hprev.1 ζ hζ) h3 h2⟩
  · rw [Set.disjoint_iff_inter_eq_empty.mp (hprev.1 ξ hξ)]; exact Set.finite_empty
  · exact (hprev.2.2.1 ζ hζ ξ hξ hgt).2.2.1.subset fun x ⟨h1, h2⟩ ↦
      ⟨h2, fun h3 ↦ Set.disjoint_left.mp (hprev.1 ξ hξ) h1 h3⟩

private theorem exists_three_disjoint_infinite {S : Set ℕ} (hS : S.Infinite) :
    ∃ R₁ R₂ R₃ : Set ℕ, R₁ ⊆ S ∧ R₂ ⊆ S ∧ R₃ ⊆ S ∧
      R₁.Infinite ∧ R₂.Infinite ∧ R₃.Infinite ∧
      Disjoint R₁ R₂ ∧ Disjoint R₁ R₃ ∧ Disjoint R₂ R₃ := by
  let e : ℕ → ℕ := Nat.nth (· ∈ S)
  have he_inj : Function.Injective e := Nat.nth_injective hS
  have he_mem : ∀ k, e k ∈ S := fun k ↦ Nat.nth_mem_of_infinite hS k
  refine ⟨Set.range (fun k ↦ e (3 * k)), Set.range (fun k ↦ e (3 * k + 1)),
    Set.range (fun k ↦ e (3 * k + 2)),
    by rintro _ ⟨k, rfl⟩; exact he_mem _, by rintro _ ⟨k, rfl⟩; exact he_mem _,
    by rintro _ ⟨k, rfl⟩; exact he_mem _,
    Set.infinite_range_of_injective (he_inj.comp fun _ _ h ↦ by omega),
    Set.infinite_range_of_injective (he_inj.comp fun _ _ h ↦ by omega),
    Set.infinite_range_of_injective (he_inj.comp fun _ _ h ↦ by omega),
    Set.disjoint_left.mpr (by rintro _ ⟨a, rfl⟩ ⟨b, hb⟩; have := he_inj hb; omega),
    Set.disjoint_left.mpr (by rintro _ ⟨a, rfl⟩ ⟨b, hb⟩; have := he_inj hb; omega),
    Set.disjoint_left.mpr (by rintro _ ⟨a, rfl⟩ ⟨b, hb⟩; have := he_inj hb; omega)⟩

private theorem countable_Iio_omega1 (α : Omega1.{u}) : (Set.Iio α).Countable :=
  Cardinal.le_aleph0_iff_set_countable.mp
    (Cardinal.lt_aleph_one_iff.mp (mk_Iio_ord_toType_lt_u (κ := Cardinal.aleph.{u} 1) α))

private theorem exists_cofinal_strictMono_Iio {α : Omega1.{u}} (hne : (Set.Iio α).Nonempty)
    (hlim : ∀ β : Omega1.{u}, β < α → ∃ γ : Omega1.{u}, β < γ ∧ γ < α) :
    ∃ γ : ℕ → {x : Omega1.{u} // x < α},
      StrictMono (fun k ↦ (γ k).1) ∧ ∀ ζ : Omega1.{u}, ζ < α → ∃ k : ℕ, ζ < (γ k).1 := by
  obtain ⟨ξ0, hξ0⟩ := hne
  have : Nonempty {x : Omega1.{u} // x < α} := ⟨⟨ξ0, hξ0⟩⟩
  have : Countable {x : Omega1.{u} // x < α} := (countable_Iio_omega1 α).to_subtype
  obtain ⟨ξ, hξsurj⟩ := exists_surjective_nat {x : Omega1.{u} // x < α}
  have hnext_ex : ∀ x : {y : Omega1.{u} // y < α}, ∃ z : {y : Omega1.{u} // y < α},
      x.1 < z.1 := fun x ↦ by
    obtain ⟨z, hxz, hzα⟩ := hlim x.1 x.2; exact ⟨⟨z, hzα⟩, hxz⟩
  choose next hnext using hnext_ex
  let γ : ℕ → {x : Omega1.{u} // x < α} := Nat.rec (ξ 0) fun k prev ↦
    next (if prev.1 ≤ (ξ (k + 1)).1 then ξ (k + 1) else prev)
  have hγ_lt : ∀ k, (γ k).1 < (γ (k + 1)).1 := fun k ↦ by
    dsimp only [γ]; split_ifs with h
    · exact lt_of_le_of_lt h (hnext _)
    · exact hnext _
  have hγ_ge : ∀ k, (ξ k).1 ≤ (γ k).1 := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ k =>
      dsimp only [γ]; split_ifs with h
      · exact le_of_lt (hnext _)
      · exact le_of_lt (lt_trans (lt_of_not_ge h) (hnext _))
  refine ⟨γ, strictMono_nat_of_lt_succ hγ_lt, fun ζ hζ ↦ ?_⟩
  obtain ⟨k, hk⟩ := hξsurj ⟨ζ, hζ⟩
  have h1 : ζ ≤ (γ k).1 := by
    have : ζ = (ξ k).1 := congrArg Subtype.val hk.symm; rw [this]; exact hγ_ge k
  exact ⟨k + 1, lt_of_le_of_lt h1 (hγ_lt k)⟩

private theorem exists_hausdorff_step_limit (α : Omega1.{u})
    (prev : ∀ ξ : Omega1.{u}, ξ < α → Set ℕ × Set ℕ) (hprev : HistInv α prev)
    (hne : (Set.Iio α).Nonempty)
    (hlim : ∀ β : Omega1.{u}, β < α → ∃ γ : Omega1.{u}, β < γ ∧ γ < α) :
    ∃ p : Set ℕ × Set ℕ, StepInv α prev p := by
  obtain ⟨γ, hγmono, hγcof⟩ := exists_cofinal_strictMono_Iio hne hlim
  let A' : {x : Omega1.{u} // x < α} → Set ℕ := fun x ↦ (prev x.1 x.2).1
  let B' : {x : Omega1.{u} // x < α} → Set ℕ := fun x ↦ (prev x.1 x.2).2
  have hcompl_inf : ∀ k : ℕ, ((⋃ j ≤ k, (A' (γ j) ∪ B' (γ j)))ᶜ : Set ℕ).Infinite := by
    intro k
    have hfin : (⋃ j ≤ k, ((A' (γ j) ∪ B' (γ j)) \ (A' (γ k) ∪ B' (γ k)))).Finite := by
      refine (Set.finite_le_nat k).biUnion fun j hj ↦ ?_
      rcases eq_or_lt_of_le (show j ≤ k from hj) with rfl | hlt
      · simp
      · have hAB := hprev.2.2.1 (γ j).1 (γ j).2 (γ k).1 (γ k).2 (hγmono hlt)
        refine (hAB.1.union hAB.2.2.1).subset ?_
        rintro x ⟨hxA | hxB, hnot⟩
        · exact Or.inl ⟨hxA, fun h ↦ hnot (Or.inl h)⟩
        · exact Or.inr ⟨hxB, fun h ↦ hnot (Or.inr h)⟩
    refine ((hprev.2.1 (γ k).1 (γ k).2).sdiff hfin).mono ?_
    rintro x ⟨hxnot, hxnotfin⟩ hxU
    obtain ⟨j, hjk, hxj⟩ := Set.mem_iUnion₂.mp hxU
    exact hxnotfin (Set.mem_iUnion₂.mpr ⟨j, hjk, hxj, hxnot⟩)
  have hr_ex : ∀ (k bound : ℕ), ∃ y : ℕ, bound < y ∧ y ∉ ⋃ j ≤ k, (A' (γ j) ∪ B' (γ j)) := by
    intro k bound; obtain ⟨y, hy, hgt⟩ := (hcompl_inf k).exists_gt bound; exact ⟨y, hgt, hy⟩
  choose rStep hrStep_gt hrStep_notMem using hr_ex
  let r : ℕ → ℕ := Nat.rec (rStep 0 0) fun k prev ↦ rStep (k + 1) prev
  have hr_mono : StrictMono r := strictMono_nat_of_lt_succ fun k ↦ hrStep_gt (k + 1) (r k)
  have hr_notMem : ∀ k, r k ∉ ⋃ j ≤ k, (A' (γ j) ∪ B' (γ j)) := fun k ↦ by
    cases k with | zero => exact hrStep_notMem 0 0 | succ k => exact hrStep_notMem (k + 1) (r k)
  let R : Set ℕ := Set.range r
  have hR_inf : R.Infinite := Set.infinite_range_of_injective hr_mono.injective
  have hR_inter_fin : ∀ k : ℕ, (R ∩ (A' (γ k) ∪ B' (γ k))).Finite := fun k ↦
    ((Set.finite_lt_nat k).image r).subset <| by
      rintro _ ⟨⟨i, rfl⟩, hi⟩; refine ⟨i, ?_, rfl⟩
      by_contra hki; exact hr_notMem i (Set.mem_iUnion₂.mpr ⟨k, le_of_not_gt hki, hi⟩)
  let Astar : Set ℕ := (⋃ k : ℕ, (A' (γ k) \ ⋃ j ≤ k, B' (γ j))) \ R
  have hAstar_disj_R : Disjoint Astar R := Set.disjoint_sdiff_left
  have hA_diff_Astar_fin : ∀ k : ℕ, (A' (γ k) \ Astar).Finite := by
    intro k
    have hfin1 : (A' (γ k) ∩ R).Finite :=
      (hR_inter_fin k).subset fun x ⟨hxA, hxR⟩ ↦ ⟨hxR, Or.inl hxA⟩
    have hfin2 : (⋃ j ≤ k, (A' (γ k) ∩ B' (γ j))).Finite :=
      (Set.finite_le_nat k).biUnion fun j _ ↦ histInv_inter_finite hprev (γ k).2 (γ j).2
    refine (hfin1.union hfin2).subset ?_
    rintro x ⟨hxAk, hxnot⟩
    rcases Classical.em (x ∈ R) with hxR | hxR
    · exact Or.inl ⟨hxAk, hxR⟩
    · refine Or.inr ?_
      by_contra hnotB
      refine hxnot ⟨Set.mem_iUnion.mpr ⟨k, hxAk, fun hxB ↦ ?_⟩, hxR⟩
      obtain ⟨j, hjk, hxj⟩ := Set.mem_iUnion₂.mp hxB
      exact hnotB (Set.mem_iUnion₂.mpr ⟨j, hjk, hxAk, hxj⟩)
  have hAstar_inter_B_fin : ∀ k : ℕ, (Astar ∩ B' (γ k)).Finite := fun k ↦
    ((Set.finite_lt_nat k).biUnion fun i _ ↦ histInv_inter_finite hprev (γ i).2 (γ k).2).subset
      <| by
        rintro x ⟨⟨hxU, _⟩, hxBk⟩
        obtain ⟨i, hxAi, hxnotBi⟩ := Set.mem_iUnion.mp hxU
        have hik : i < k := by
          by_contra hki; exact hxnotBi (Set.mem_iUnion₂.mpr ⟨k, le_of_not_gt hki, hxBk⟩)
        exact Set.mem_iUnion₂.mpr ⟨i, hik, hxAi, hxBk⟩
  have hm_ex : ∀ k : ℕ, ∃ m : ℕ, (Astar ∪ R) ∩ B' (γ k) ⊆ Set.Iio m := by
    intro k
    have hfin : ((Astar ∪ R) ∩ B' (γ k)).Finite := by
      have h2 : (R ∩ B' (γ k)).Finite :=
        (hR_inter_fin k).subset fun x ⟨hxR, hxB⟩ ↦ ⟨hxR, Or.inr hxB⟩
      simpa [Set.union_inter_distrib_right] using (hAstar_inter_B_fin k).union h2
    exact ⟨hfin.toFinset.sup id + 1, fun x hx ↦
      Nat.lt_succ_of_le (Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hx))⟩
  choose m hm using hm_ex
  let Bstar : Set ℕ := ⋃ k : ℕ, (B' (γ k) \ Set.Iio (m k))
  have hAstar_disj_Bstar : Disjoint Astar Bstar := Set.disjoint_left.mpr fun x hxA hxB ↦ by
    obtain ⟨k, hxBk, hxm⟩ := Set.mem_iUnion.mp hxB; exact hxm (hm k ⟨Or.inl hxA, hxBk⟩)
  have hR_disj_Bstar : Disjoint R Bstar := Set.disjoint_left.mpr fun x hxR hxB ↦ by
    obtain ⟨k, hxBk, hxm⟩ := Set.mem_iUnion.mp hxB; exact hxm (hm k ⟨Or.inr hxR, hxBk⟩)
  have hB_diff_Bstar_fin : ∀ k : ℕ, (B' (γ k) \ Bstar).Finite := fun k ↦
    (Set.finite_lt_nat (m k)).subset fun x ⟨hxBk, hxnot⟩ ↦ by
      by_contra hnot; exact hxnot (Set.mem_iUnion.mpr ⟨k, hxBk, hnot⟩)
  let E : ℕ → Set {x : Omega1.{u} // x < α} := fun k ↦
    {ζ | (γ k).1 < ζ.1 ∧ ζ.1 ≤ (γ (k + 1)).1 ∧ A' ζ ∩ Bstar ⊆ Set.Iio k}
  have hE_fin : ∀ k : ℕ, (E k).Finite := fun k ↦ by
    have hS₀_fin := hprev.2.2.2 (γ (k + 1)).1 (γ (k + 1)).2 (max k (m (k + 1)))
    have hval_fin : (Subtype.val '' E k).Finite :=
      (hS₀_fin.union (Set.finite_singleton (γ (k + 1)).1)).subset <| by
        rintro _ ⟨ζ, ⟨_, hle, hsub⟩, rfl⟩
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact Or.inr heq
        · refine Or.inl ⟨ζ.2, hlt, fun x ⟨hxA, hxB⟩ ↦ ?_⟩
          by_cases hxm : x < m (k + 1)
          · exact lt_of_lt_of_le hxm (le_max_right _ _)
          · exact lt_of_lt_of_le
              (Set.mem_Iio.mp (hsub ⟨hxA, Set.mem_iUnion.mpr ⟨k + 1, hxB, hxm⟩⟩))
              (le_max_left _ _)
    exact hval_fin.of_finite_image Subtype.val_injective.injOn
  have hAζ_diff_Astar_fin : ∀ ζ : {x : Omega1.{u} // x < α}, (A' ζ \ Astar).Finite := fun ζ ↦ by
    obtain ⟨k, hk⟩ := hγcof ζ.1 ζ.2
    refine ((hprev.2.2.1 ζ.1 ζ.2 (γ k).1 (γ k).2 hk).1.union (hA_diff_Astar_fin k)).subset
      fun x ⟨hxA, hxnot⟩ ↦ by
        by_cases hxk : x ∈ A' (γ k)
        · exact Set.mem_union_right _ ⟨hxk, hxnot⟩
        · exact Set.mem_union_left _ ⟨hxA, hxk⟩
  have hx_ex : ∀ (k : ℕ) (ζ : E k),
      ∃ x : ℕ, x ∈ A' ζ.1 ∧ x ∈ Astar ∧ (∀ j ≤ k, x ∉ A' (γ j)) ∧ k ≤ x := by
    intro k ζ
    have hinf := (hprev.2.2.1 (γ k).1 (γ k).2 ζ.1.1 ζ.1.2 ζ.2.1).2.1
    have hrem : ((A' ζ.1 \ Astar) ∪ (⋃ j ≤ k, (A' (γ j) \ A' (γ k))) ∪ Set.Iio k).Finite :=
      ((hAζ_diff_Astar_fin ζ.1).union <| (Set.finite_le_nat k).biUnion fun j hj ↦ by
        rcases eq_or_lt_of_le (show j ≤ k from hj) with rfl | hlt
        · simp
        · exact (hprev.2.2.1 (γ j).1 (γ j).2 (γ k).1 (γ k).2 (hγmono hlt)).1).union
        (Set.finite_lt_nat k)
    obtain ⟨x, ⟨hxAζ, hxnotAk⟩, hxnotrem⟩ := (hinf.sdiff hrem).nonempty
    exact ⟨x, hxAζ, by by_contra h; exact hxnotrem (Or.inl (Or.inl ⟨hxAζ, h⟩)),
      fun j hjk hxAj ↦ hxnotrem (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨j, hjk, hxAj, hxnotAk⟩))),
      by by_contra h; exact hxnotrem (Or.inr (lt_of_not_ge h))⟩
  choose xPick hxA hxAstar hxnotAj hxge using hx_ex
  let X : Set ℕ := {x : ℕ | ∃ (k : ℕ) (ζ : E k), x = xPick k ζ}
  have hX_sub_Astar : X ⊆ Astar := by rintro _ ⟨k, ζ, rfl⟩; exact hxAstar k ζ
  have hX_inter_Agamma_fin : ∀ j : ℕ, (X ∩ A' (γ j)).Finite := fun j ↦
    ((Set.finite_lt_nat j).biUnion fun k _ ↦
      have : Finite (E k) := (hE_fin k).to_subtype
      Set.finite_range (xPick k)).subset <| by
        rintro _ ⟨⟨k, ζ, rfl⟩, hxAj⟩
        have hkj : k < j := by
          by_contra hjk; exact hxnotAj k ζ j (le_of_not_gt hjk) hxAj
        exact Set.mem_iUnion₂.mpr ⟨k, hkj, ζ, rfl⟩
  let Aα : Set ℕ := Astar \ X
  let Bα : Set ℕ := Bstar ∪ X
  refine ⟨(Aα, Bα), ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_union_right]
    exact ⟨hAstar_disj_Bstar.mono_left Set.sdiff_subset, Set.disjoint_sdiff_left⟩
  · refine hR_inf.mono fun x hxR hxU ↦ ?_
    rcases hxU with ⟨hxA', _⟩ | (hxB' | hxX)
    · exact Set.disjoint_left.mp hAstar_disj_R hxA' hxR
    · exact Set.disjoint_left.mp hR_disj_Bstar hxR hxB'
    · exact Set.disjoint_left.mp hAstar_disj_R (hX_sub_Astar hxX) hxR
  · intro ξ hξ
    obtain ⟨j, hj⟩ := hγcof ξ hξ
    have hAξ_diff_Aα : (A' ⟨ξ, hξ⟩ \ Aα).Finite :=
      (((hAζ_diff_Astar_fin ⟨ξ, hξ⟩).union
        (hprev.2.2.1 ξ hξ (γ j).1 (γ j).2 hj).1).union (hX_inter_Agamma_fin j)).subset
        fun x ⟨hxA', hxnot⟩ ↦ by
          by_cases hxS : x ∈ Astar
          · have hxX : x ∈ X := by by_contra h; exact hxnot ⟨hxS, h⟩
            by_cases hxAj : x ∈ A' (γ j)
            · exact Set.mem_union_right _ ⟨hxX, hxAj⟩
            · exact Set.mem_union_left _ (Set.mem_union_right _ ⟨hxA', hxAj⟩)
          · exact Set.mem_union_left _ (Set.mem_union_left _ ⟨hxA', hxS⟩)
    have hAgj_diff_Aα : (A' (γ j) \ Aα).Finite :=
      ((hA_diff_Astar_fin j).union (hX_inter_Agamma_fin j)).subset fun x ⟨hxAj, hxnot⟩ ↦ by
        by_cases hxS : x ∈ Astar
        · exact Set.mem_union_right _ ⟨by by_contra h; exact hxnot ⟨hxS, h⟩, hxAj⟩
        · exact Set.mem_union_left _ ⟨hxAj, hxS⟩
    have hAα_diff_Aξ : (Aα \ A' ⟨ξ, hξ⟩).Infinite := by
      refine ((hprev.2.2.1 ξ hξ (γ j).1 (γ j).2 hj).2.1.sdiff hAgj_diff_Aα).mono ?_
      rintro x ⟨⟨hxAj, hxnotAξ⟩, hxnotdiff⟩
      exact ⟨by by_contra h; exact hxnotdiff ⟨hxAj, h⟩, hxnotAξ⟩
    have hBξ_diff_Bα : (B' ⟨ξ, hξ⟩ \ Bα).Finite :=
      ((hprev.2.2.1 ξ hξ (γ j).1 (γ j).2 hj).2.2.1.union (hB_diff_Bstar_fin j)).subset
        fun x ⟨hxBξ, hxnot⟩ ↦ by
          by_cases hxBj : x ∈ B' (γ j)
          · exact Set.mem_union_right _ ⟨hxBj, fun h ↦ hxnot (Or.inl h)⟩
          · exact Set.mem_union_left _ ⟨hxBξ, hxBj⟩
    have hBα_diff_Bξ : (Bα \ B' ⟨ξ, hξ⟩).Infinite := by
      refine ((hprev.2.2.1 ξ hξ (γ j).1 (γ j).2 hj).2.2.2.sdiff (hB_diff_Bstar_fin j)).mono ?_
      rintro x ⟨⟨hxBj, hxnotBξ⟩, hxnotdiff⟩
      exact ⟨Or.inl (by by_contra h; exact hxnotdiff ⟨hxBj, h⟩), hxnotBξ⟩
    exact ⟨hAξ_diff_Aα, hAα_diff_Aξ, hBξ_diff_Bα, hBα_diff_Bξ⟩
  · intro n
    have hS₀_fin := hprev.2.2.2 (γ n).1 (γ n).2 (max n (m n))
    refine (hS₀_fin.union (Set.finite_singleton (γ n).1)).subset ?_
    rintro ζ ⟨hζ, hsub⟩
    have hle_γn : ζ ≤ (γ n).1 := by
      by_contra hgt; push Not at hgt
      have hex_t : ∃ t : ℕ, ζ ≤ (γ t).1 := by
        obtain ⟨t, ht⟩ := hγcof ζ hζ; exact ⟨t, le_of_lt ht⟩
      let t := Nat.find hex_t
      have ht_ge : ζ ≤ (γ t).1 := Nat.find_spec hex_t
      have ht_gt_n : n < t := by
        by_contra htn
        exact not_lt_of_ge (le_trans ht_ge (hγmono.monotone (le_of_not_gt htn))) hgt
      let k := t - 1
      have hnk : n ≤ k := by omega
      have hkt : k + 1 = t := by omega
      have hγk_lt : (γ k).1 < ζ := by
        by_contra hle; exact Nat.find_min hex_t (by omega : k < t) (le_of_not_gt hle)
      have hζE : (⟨ζ, hζ⟩ : {x : Omega1.{u} // x < α}) ∈ E k :=
        ⟨hγk_lt, hkt.symm ▸ ht_ge, fun x ⟨hxA', hxBstar⟩ ↦
          lt_of_lt_of_le (Set.mem_Iio.mp (hsub ⟨hxA', Or.inl hxBstar⟩)) hnk⟩
      have hx_lt : xPick k ⟨⟨ζ, hζ⟩, hζE⟩ < n :=
        Set.mem_Iio.mp (hsub ⟨hxA k ⟨⟨ζ, hζ⟩, hζE⟩, Or.inr ⟨k, ⟨⟨ζ, hζ⟩, hζE⟩, rfl⟩⟩)
      have hx_ge := hxge k ⟨⟨ζ, hζ⟩, hζE⟩
      omega
    rcases eq_or_lt_of_le hle_γn with rfl | hlt
    · exact Or.inr rfl
    · refine Or.inl ⟨hζ, hlt, fun x ⟨hxA', hxB'⟩ ↦ ?_⟩
      by_cases hxm : x < m n
      · exact lt_of_lt_of_le hxm (le_max_right _ _)
      · exact lt_of_lt_of_le
          (Set.mem_Iio.mp (hsub ⟨hxA', Or.inl (Set.mem_iUnion.mpr ⟨n, hxB', hxm⟩)⟩))
          (le_max_left _ _)

private theorem exists_hausdorff_step (α : Omega1.{u})
    (prev : ∀ ξ : Omega1.{u}, ξ < α → Set ℕ × Set ℕ) (hprev : HistInv α prev) :
    ∃ p : Set ℕ × Set ℕ, StepInv α prev p := by
  by_cases hne : (Set.Iio α).Nonempty
  · by_cases hmax : ∃ β : Omega1.{u}, β < α ∧ ∀ ξ : Omega1.{u}, ξ < α → ξ ≤ β
    · obtain ⟨β, hβα, hβmax⟩ := hmax
      obtain ⟨R₁, R₂, R₃, hR₁, hR₂, hR₃, hR₁inf, hR₂inf, hR₃inf, h12, h13, h23⟩ :=
        exists_three_disjoint_infinite (hprev.2.1 β hβα)
      refine ⟨((prev β hβα).1 ∪ R₁, (prev β hβα).2 ∪ R₂), ?_, ?_, ?_, ?_⟩
      · rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
        exact ⟨⟨hprev.1 β hβα, Set.disjoint_left.mpr fun x hA hR ↦ hR₂ hR (Or.inl hA)⟩,
          ⟨Set.disjoint_left.mpr fun x hR hB ↦ hR₁ hR (Or.inr hB), h12⟩⟩
      · refine hR₃inf.mono fun x hxR₃ hxU ↦ ?_
        rcases hxU with (hA | hR₁') | (hB | hR₂')
        · exact hR₃ hxR₃ (Or.inl hA)
        · exact Set.disjoint_left.mp h13 hR₁' hxR₃
        · exact hR₃ hxR₃ (Or.inr hB)
        · exact Set.disjoint_left.mp h23 hR₂' hxR₃
      · intro ξ hξ
        rcases eq_or_lt_of_le (hβmax ξ hξ) with rfl | hlt
        · exact ⟨by rw [Set.sdiff_eq_empty.mpr Set.subset_union_left]; exact Set.finite_empty,
            hR₁inf.mono fun x h ↦ ⟨Or.inr h, fun hA ↦ hR₁ h (Or.inl hA)⟩,
            by rw [Set.sdiff_eq_empty.mpr Set.subset_union_left]; exact Set.finite_empty,
            hR₂inf.mono fun x h ↦ ⟨Or.inr h, fun hB ↦ hR₂ h (Or.inr hB)⟩⟩
        · have h := hprev.2.2.1 ξ hξ β hβα hlt
          exact ⟨h.1.subset (Set.sdiff_subset_sdiff_right Set.subset_union_left),
            h.2.1.mono (Set.sdiff_subset_sdiff_left Set.subset_union_left),
            h.2.2.1.subset (Set.sdiff_subset_sdiff_right Set.subset_union_left),
            h.2.2.2.mono (Set.sdiff_subset_sdiff_left Set.subset_union_left)⟩
      · intro n
        refine ((hprev.2.2.2 β hβα n).union (Set.finite_singleton β)).subset ?_
        rintro ξ ⟨hξ, hsub⟩
        rcases eq_or_lt_of_le (hβmax ξ hξ) with rfl | hlt
        · exact Or.inr rfl
        · exact Or.inl ⟨hξ, hlt, (Set.inter_subset_inter_right _ Set.subset_union_left).trans hsub⟩
    · push Not at hmax
      exact exists_hausdorff_step_limit α prev hprev hne fun β hβα ↦ by
        obtain ⟨γ, hγα, hgt⟩ := hmax β hβα; exact ⟨γ, hgt, hγα⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hno : ∀ ξ : Omega1.{u}, ¬ ξ < α := fun ξ h ↦ by
      have : ξ ∈ (∅ : Set Omega1.{u}) := hne ▸ h
      exact this
    refine ⟨(∅, ∅), Set.empty_disjoint _,
      by simpa using (Set.infinite_univ : (Set.univ : Set ℕ).Infinite),
      fun ξ h ↦ (hno ξ h).elim, fun n ↦ ?_⟩
    have heq : {ξ : Omega1.{u} | ∃ h : ξ < α, (prev ξ h).1 ∩ ∅ ⊆ Set.Iio n} = ∅ := by
      ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      exact fun h _ ↦ hno ξ h
    rw [heq]; exact Set.finite_empty

private noncomputable def hausdorffRec : Omega1.{u} → Set ℕ × Set ℕ :=
  WellFounded.fix wellFounded_lt fun α rec ↦ by
    classical
    exact if h : HistInv α rec then (exists_hausdorff_step α rec h).choose else (∅, ∅)

private theorem hausdorffRec_spec (α : Omega1.{u}) :
    HistInv α (fun ξ _ ↦ hausdorffRec ξ) ∧
      StepInv α (fun ξ _ ↦ hausdorffRec ξ) (hausdorffRec α) := by
  induction α using (wellFounded_lt (α := Omega1.{u})).induction with
  | h α ih =>
    have hhist : HistInv α (fun ξ _ ↦ hausdorffRec ξ) :=
      ⟨fun ξ hξ ↦ (ih ξ hξ).2.1, fun ξ hξ ↦ (ih ξ hξ).2.2.1,
        fun ξ _ ζ hζ hlt ↦ (ih ζ hζ).2.2.2.1 ξ hlt,
        fun ζ hζ n ↦ ((ih ζ hζ).2.2.2.2 n).subset fun ξ ⟨_, hlt, hsub⟩ ↦ ⟨hlt, hsub⟩⟩
    have heq : hausdorffRec α =
        (exists_hausdorff_step α (fun ξ _ ↦ hausdorffRec ξ) hhist).choose := by
      conv_lhs => rw [hausdorffRec, WellFounded.fix_eq]
      exact dite_eq_left_of_eq_true (eq_true hhist)
    exact ⟨hhist, heq ▸ (exists_hausdorff_step α (fun ξ _ ↦ hausdorffRec ξ) hhist).choose_spec⟩

/-- Hausdorff's (1936) theorem: there exists an inseparable $(\omega_1, \omega_1^*)$-gap in
$\mathcal{P}(\mathbb{N}) / \mathrm{Fin}$ satisfying the Hausdorff gap property. -/
theorem exists_omega1_gap :
    ∃ A B : (Cardinal.aleph.{u} 1).ord.ToType → Set ℕ,
      IsOmega1Omega1Gap A B ∧ HasHausdorffGapProperty A B := by
  let A : Omega1.{u} → Set ℕ := fun α ↦ (hausdorffRec α).1
  let B : Omega1.{u} → Set ℕ := fun α ↦ (hausdorffRec α).2
  have hH : HasHausdorffGapProperty A B := fun α n ↦
    ((hausdorffRec_spec α).2.2.2.2 n).subset fun ξ ⟨hlt, hsub⟩ ↦ ⟨hlt, hsub⟩
  have hpre : IsOmega1PreGap A B :=
    ⟨fun α β hlt ↦ (hausdorffRec_spec β).2.2.2.1 α hlt, fun α ↦ (hausdorffRec_spec α).2.1⟩
  exact ⟨A, B, ⟨hpre, not_exists_separator_of_hasHausdorffGapProperty hH⟩, hH⟩

end

/-- An orthogonal countable $(\omega, \omega^*)$-pregap in
$\mathcal{P}(\mathbb{N}) / \mathrm{Fin}$. -/
def IsCountablePreGap (A B : ℕ → Set ℕ) : Prop :=
  (∀ i j, i < j →
    (A i \ A j).Finite ∧ (A j \ A i).Infinite ∧ (B i \ B j).Finite ∧ (B j \ B i).Infinite) ∧
  (∀ i, Disjoint (A i) (B i))

/-- Definitional unfolding of `PaperLib.SetTheory.HausdorffGap.IsCountablePreGap`. -/
theorem isCountablePreGap_def (A B : ℕ → Set ℕ) :
    IsCountablePreGap A B = ((∀ i j, i < j →
      (A i \ A j).Finite ∧ (A j \ A i).Infinite ∧ (B i \ B j).Finite ∧ (B j \ B i).Infinite) ∧
      (∀ i, Disjoint (A i) (B i))) := by rfl

/-- Characterization of `PaperLib.SetTheory.HausdorffGap.IsCountablePreGap`. -/
theorem isCountablePreGap_iff {A B : ℕ → Set ℕ} :
    IsCountablePreGap A B ↔ (∀ i j, i < j →
      (A i \ A j).Finite ∧ (A j \ A i).Infinite ∧ (B i \ B j).Finite ∧ (B j \ B i).Infinite) ∧
      (∀ i, Disjoint (A i) (B i)) := by rfl

/-- Sharpness of Hausdorff's gap theorem: every countable $(\omega, \omega^*)$-pregap in
$\mathcal{P}(\mathbb{N}) / \mathrm{Fin}$ admits a separator `C ⊆ ℕ`. -/
theorem exists_separator_countable_preGap {A B : ℕ → Set ℕ} (hAB : IsCountablePreGap A B) :
    ∃ C : Set ℕ, ∀ n : ℕ, (A n \ C).Finite ∧ (C ∩ B n).Finite := by
  have hinter : ∀ i j : ℕ, (A i ∩ B j).Finite := fun i j ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (hAB.1 i j hlt).1.subset fun x ⟨h1, h2⟩ ↦
        ⟨h1, fun h3 ↦ Set.disjoint_left.mp (hAB.2 j) h3 h2⟩
    · rw [Set.disjoint_iff_inter_eq_empty.mp (hAB.2 i)]; exact Set.finite_empty
    · exact (hAB.1 j i hgt).2.2.1.subset fun x ⟨h1, h2⟩ ↦
        ⟨h2, fun h3 ↦ Set.disjoint_left.mp (hAB.2 i) h1 h3⟩
  refine ⟨⋃ n : ℕ, (A n \ ⋃ k ≤ n, B k), fun n ↦ ⟨?_, ?_⟩⟩
  · refine ((Set.finite_le_nat n).biUnion fun k _ ↦ hinter n k).subset fun x ⟨hxAn, hxnot⟩ ↦ ?_
    by_contra hnot; refine hxnot (Set.mem_iUnion.mpr ⟨n, hxAn, fun hxB ↦ ?_⟩)
    obtain ⟨k, hkn, hxBk⟩ := Set.mem_iUnion₂.mp hxB
    exact hnot (Set.mem_iUnion₂.mpr ⟨k, hkn, hxAn, hxBk⟩)
  · refine ((Set.finite_lt_nat n).biUnion fun k _ ↦ hinter k n).subset fun x ⟨hxU, hxBn⟩ ↦ ?_
    obtain ⟨k, hxAk, hxnotB⟩ := Set.mem_iUnion.mp hxU
    have hkn : k < n := by
      by_contra hnk; exact hxnotB (Set.mem_iUnion₂.mpr ⟨n, le_of_not_gt hnk, hxBn⟩)
    exact Set.mem_iUnion₂.mpr ⟨k, hkn, hxAk, hxBn⟩

end PaperLib.SetTheory.HausdorffGap
