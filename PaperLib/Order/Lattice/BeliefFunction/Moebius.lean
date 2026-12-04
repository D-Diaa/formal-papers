module

public import PaperLib.Order.Lattice.BeliefFunction.Defs
public import PaperLib.Order.MobiusInversion.Inversion
public import Mathlib.Order.Irreducible

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Möbius Characterization of Belief, Plausibility, and Modular Valuations

This module develops the finite Möbius-transform characterization of general belief functions,
bounded belief functions, general plausibility functions, and modular valuations on finite lattices:

1. **Finset inclusion–exclusion for modular functions (`Order.finset_inclusion_exclusion_fin`,
   `Order.finset_inclusion_exclusion_biUnion`, `Order.finset_sum_biUnion_eq_altInfSum`)**:
   inclusion–exclusion on `Finset α` for arbitrary modular functions vanishing at `∅`, specialized
   to finite sums.
2. **Möbius-transform characterization of belief functions**:
   `Order.isGeneralBelief_iff_isGeneralMass_moebiusLowerTransform` showing that on any nonempty
   finite lattice, `f` is a general belief function if and only if its lower-ray Möbius transform
   `Order.moebiusLowerTransform f` is a general mass function; the finite-order cutoff theorem
   `Order.isGeneralBelief_of_bounded_kMonotone` (checking `k ≤ Fintype.card L` suffices) and its
   dual `Order.isGeneralPlausibility_of_bounded_kAlternating`; the bounded characterization
   `Order.isBelief_iff_isNormalizedMass_moebiusLowerTransform`; and the separating witness
   `Order.exists_isMass_moebiusLowerTransform_not_isBelief_bool` on `Bool`.
3. **Dual plausibility representation and vanishing off join-irreducibles**:
   `Order.plausibility_eq_one_sub_sum_moebius` expressing `pl x` via the Möbius transform of
   `z ↦ 1 - pl (inv z)` on involution and De Morgan lattices, and
   `Order.moebiusLowerTransform_eq_zero_of_not_supIrred` showing that the Möbius transform of a
   modular valuation vanishing at `⊥` on a finite distributive lattice is nonnegative and supported
   entirely on join-irreducible elements (`SupIrred`).

## Main declarations

- `Order.finset_inclusion_exclusion_fin`, `Order.finset_inclusion_exclusion_biUnion`,
  `Order.finset_sum_biUnion_eq_altInfSum`: inclusion–exclusion for modular finset functions.
- `Order.isGeneralBelief_iff_isGeneralMass_moebiusLowerTransform`,
  `Order.isBelief_iff_isNormalizedMass_moebiusLowerTransform`: exact Möbius-transform
  characterizations of general and bounded belief functions.
- `Order.isGeneralBelief_of_bounded_kMonotone`,
  `Order.isGeneralPlausibility_of_bounded_kAlternating`: finite-order reduction to
  `k ≤ Fintype.card L`.
- `Order.exists_isMass_moebiusLowerTransform_not_isBelief_bool`: non-normalized counterexample on
  `Bool`.
- `Order.plausibility_eq_one_sub_sum_moebius`,
  `Order.moebiusLowerTransform_nonneg_of_isModularValuation`,
  `Order.moebiusLowerTransform_eq_zero_of_not_supIrred`: De Morgan plausibility representation and
  join-irreducible support of modular valuations.
-/

@[expose] public section

namespace Order

section FinsetInclusionExclusion

open Finset

private lemma finset_sup'_eq_biUnion {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (hs : s.Nonempty) (R : ι → Finset α) :
    s.sup' hs R = s.biUnion R := by
  refine le_antisymm (Finset.sup'_le hs R fun i hi ↦ Finset.subset_biUnion_of_mem R hi) ?_
  rw [Finset.biUnion_subset]
  intro i hi
  exact Finset.le_sup' R hi

/-- Finite indexed inclusion–exclusion formula for a modular function `μ : Finset α → ℝ`
(`0 < n`). -/
theorem finset_inclusion_exclusion_fin {α : Type*} [DecidableEq α] (μ : Finset α → ℝ)
    (hmod : ∀ A B : Finset α, μ (A ∪ B) + μ (A ∩ B) = μ A + μ B)
    {n : ℕ} (hn : 0 < n) (R : Fin n → Finset α) :
    μ (Finset.univ.biUnion R) = altInfSum μ R := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [← finset_sup'_eq_biUnion Finset.univ Finset.univ_nonempty R]
  exact (altInfSum_eq_sup'_of_modular hmod hn R).symm

/-- Inclusion–exclusion formula over an arbitrary index finset `s : Finset ι` for a modular
function `μ : Finset α → ℝ` with `μ ∅ = 0`. -/
theorem finset_inclusion_exclusion_biUnion {ι α : Type*} [DecidableEq α] (μ : Finset α → ℝ)
    (h0 : μ ∅ = 0) (hmod : ∀ A B : Finset α, μ (A ∪ B) + μ (A ∩ B) = μ A + μ B)
    (s : Finset ι) (R : ι → Finset α) :
    μ (s.biUnion R) =
      ∑ t : s.powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (t.1.card + 1) * μ (t.1.inf' (Finset.mem_filter.mp t.2).2 R) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have hemp : ∀ t : (∅ : Finset ι).powerset.filter Finset.Nonempty, False := fun t ↦ by
      have ht := Finset.mem_filter.mp t.2
      simp only [Finset.powerset_empty, Finset.mem_singleton] at ht
      exact ht.2.ne_empty ht.1
    let _ : IsEmpty ((∅ : Finset ι).powerset.filter Finset.Nonempty) := ⟨hemp⟩
    rw [Finset.biUnion_empty, h0, Fintype.sum_empty]
  · let n : ℕ := s.card
    have hn : 0 < n := hs.card_pos
    let e : Fin n ≃ s := s.equivFin.symm
    let R' : Fin n → Finset α := fun i ↦ R (e i).1
    have hbi : s.biUnion R = Finset.univ.biUnion R' := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, R']
      exact ⟨fun ⟨i, hi, hx⟩ ↦ ⟨e.symm ⟨i, hi⟩, by simpa using hx⟩,
        fun ⟨j, hx⟩ ↦ ⟨(e j).1, (e j).2, hx⟩⟩
    rw [hbi, finset_inclusion_exclusion_fin μ hmod hn R', altInfSum_def]
    let fMap : Fin n → ι := fun i ↦ (e i).1
    have hfInj : Function.Injective fMap := fun i j h ↦ e.injective (Subtype.ext h)
    let eS : {J : Finset (Fin n) // J.Nonempty} ≃
        {t : Finset ι // t ∈ s.powerset.filter Finset.Nonempty} :=
      { toFun := fun J ↦ ⟨J.1.image fMap, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (fun x hx ↦ by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact (e i).2), J.2.image fMap⟩⟩
        invFun := fun t ↦
          ⟨Finset.univ.filter (fun i ↦ fMap i ∈ t.1), by
            have ht := Finset.mem_filter.mp t.2
            obtain ⟨x, hx⟩ := ht.2
            exact ⟨e.symm ⟨x, Finset.mem_powerset.mp ht.1 hx⟩, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by simpa [fMap] using hx⟩⟩⟩
        left_inv := fun J ↦ Subtype.ext (by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun ⟨j, hj, hij⟩ ↦ hfInj hij ▸ hj, fun hi ↦ ⟨i, hi, rfl⟩⟩)
        right_inv := fun t ↦ Subtype.ext (by
          have ht : t.1 ⊆ s := Finset.mem_powerset.mp (Finset.mem_filter.mp t.2).1
          ext x
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi, hx⟩ ↦ hx ▸ hi,
            fun hx ↦ ⟨e.symm ⟨x, ht hx⟩, by simpa [fMap] using hx, by simp [fMap]⟩⟩) }
    refine Fintype.sum_equiv eS _ _ fun J ↦ ?_
    have hcard : (eS J).1.card = J.1.card := Finset.card_image_of_injective J.1 hfInj
    have hinf : (eS J).1.inf' (Finset.mem_filter.mp (eS J).2).2 R = J.1.inf' J.2 R' := by
      change (J.1.image fMap).inf' (J.2.image fMap) R = J.1.inf' J.2 R'
      rw [Finset.inf'_image]; rfl
    rw [hcard, hinf]

/-- Sum inclusion–exclusion identity:
`∑ x ∈ Finset.univ.biUnion R, g x = altInfSum (fun S ↦ ∑ x ∈ S, g x) R`. -/
theorem finset_sum_biUnion_eq_altInfSum {α : Type*} [DecidableEq α] (g : α → ℝ)
    {n : ℕ} (hn : 0 < n) (R : Fin n → Finset α) :
    ∑ x ∈ Finset.univ.biUnion R, g x = altInfSum (fun S ↦ ∑ x ∈ S, g x) R :=
  finset_inclusion_exclusion_fin (fun S ↦ ∑ x ∈ S, g x) (fun _ _ ↦ Finset.sum_union_inter) hn R

end FinsetInclusionExclusion

section MoebiusCharacterization

open Finset

/-- Möbius inversion evaluation: summing `Order.moebiusLowerTransform f` over `Finset.Iic x`
recovers `f x`. -/
theorem sum_Iic_moebiusLowerTransform {L : Type*} [PartialOrder L] [LocallyFiniteOrder L]
    [LocallyFiniteOrderBot L] [DecidableEq L] (f : L → ℝ) (x : L) :
    ∑ y ∈ Finset.Iic x, moebiusLowerTransform f y = f x := by
  have h := congr_fun (zetaLowerTransform_moebiusLowerTransform f) x
  simpa [zetaLowerTransform_apply] using h

private lemma inf'_Iic {L ι : Type*} [Lattice L] [LocallyFiniteOrderBot L]
    [DecidableEq L] (J : Finset ι) (hJ : J.Nonempty) (a : ι → L) :
    J.inf' hJ (fun i ↦ Finset.Iic (a i)) = Finset.Iic (J.inf' hJ a) := by
  classical
  induction hJ using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi hs ih =>
    rw [Finset.inf'_cons hs, Finset.inf'_cons hs, ih]
    ext z; simp [Finset.mem_Iic]

private lemma isGeneralBelief_of_isGeneralMass_moebiusLowerTransform {L : Type*} [Lattice L]
    [Fintype L] [LocallyFiniteOrder L] [LocallyFiniteOrderBot L] [DecidableEq L] {f : L → ℝ}
    (hm : IsGeneralMass (moebiusLowerTransform f)) :
    IsGeneralBelief f := by
  let m := moebiusLowerTransform f
  refine ⟨fun x ↦ ?_, fun x y hxy ↦ ?_, fun k _ hk a ↦ ?_⟩
  · rw [← sum_Iic_moebiusLowerTransform f x]
    exact ⟨Finset.sum_nonneg fun y _ ↦ hm.nonneg y,
      (Finset.sum_le_univ_sum_of_nonneg (f := m) hm.nonneg).trans hm.sum_le_one⟩
  · rw [← sum_Iic_moebiusLowerTransform f x, ← sum_Iic_moebiusLowerTransform f y]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iic_subset_Iic.mpr hxy)
      fun z _ _ ↦ hm.nonneg z
  · change altInfSum f a ≤ f _
    let R : Fin k → Finset L := fun i ↦ Finset.Iic (a i)
    have halt : altInfSum f a = altInfSum (fun S ↦ ∑ y ∈ S, m y) R := by
      rw [altInfSum_def, altInfSum_def]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      rw [inf'_Iic J.1 J.2 a, sum_Iic_moebiusLowerTransform]
    rw [halt, ← finset_sum_biUnion_eq_altInfSum m hk R, ← sum_Iic_moebiusLowerTransform f]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ ↦ hm.nonneg y)
    rw [Finset.biUnion_subset]
    intro i _
    exact Finset.Iic_subset_Iic.mpr (Finset.le_sup' a (Finset.mem_univ i))

private lemma isGeneralMass_moebiusLowerTransform_of_bounded_kMonotone {L : Type*} [Lattice L]
    [Fintype L] [Nonempty L] [LocallyFiniteOrder L] [LocallyFiniteOrderBot L] [DecidableEq L]
    {f : L → ℝ} (hf_icc : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hf_mono : Monotone f)
    (hf_k : ∀ k, 1 ≤ k → k ≤ Fintype.card L → IsKMonotone k f) :
    IsGeneralMass (moebiusLowerTransform f) := by
  let m := moebiusLowerTransform f
  refine ⟨fun a ↦ ?_, ?_⟩
  · have hsplit : f a = m a + ∑ y ∈ Finset.Iio a, m y := by
      rw [← sum_Iic_moebiusLowerTransform f a]
      have hsub : insert a (Finset.Iio a) = Finset.Iic a := by
        ext y; simp only [Finset.mem_insert, Finset.mem_Iio, Finset.mem_Iic]
        exact le_iff_eq_or_lt.symm
      rw [← hsub, Finset.sum_insert (by simp)]
    rcases (Finset.Iio a).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Finset.sum_empty, add_zero] at hsplit
      linarith [(hf_icc a).1]
    · let k : ℕ := (Finset.Iio a).card
      have hk1 : 1 ≤ k := hne.card_pos
      have hkle : k ≤ Fintype.card L := Finset.card_le_univ (Finset.Iio a)
      let e : Fin k ≃ Finset.Iio a := (Finset.Iio a).equivFin.symm
      let b : Fin k → L := fun i ↦ (e i).1
      let R : Fin k → Finset L := fun i ↦ Finset.Iic (b i)
      have hbi : Finset.Iio a = Finset.univ.biUnion R := by
        ext x; simp only [Finset.mem_Iio, Finset.mem_biUnion, Finset.mem_univ, true_and, R,
          Finset.mem_Iic, b]
        refine ⟨fun hxa ↦ ⟨e.symm ⟨x, Finset.mem_Iio.mpr hxa⟩, by simp⟩, fun ⟨i, hxi⟩ ↦ ?_⟩
        exact lt_of_le_of_lt hxi (Finset.mem_Iio.mp (e i).2)
      have hsum : ∑ y ∈ Finset.Iio a, m y = altInfSum f b := by
        rw [hbi, finset_sum_biUnion_eq_altInfSum m hk1 R, altInfSum_def, altInfSum_def]
        refine Finset.sum_congr rfl fun J _ ↦ ?_
        rw [inf'_Iic J.1 J.2 b, sum_Iic_moebiusLowerTransform]
      have hle_sup : altInfSum f b ≤ f (Finset.univ.sup'
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk1)) b) :=
        hf_k k hk1 hkle hk1 b
      have hsup_le : Finset.univ.sup'
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk1)) b ≤ a :=
        Finset.sup'_le _ _ fun i _ ↦ (Finset.mem_Iio.mp (e i).2).le
      have hle_fa : ∑ y ∈ Finset.Iio a, m y ≤ f a := by
        rw [hsum]; exact hle_sup.trans (hf_mono hsup_le)
      linarith
  · let t : L := Finset.univ.sup' Finset.univ_nonempty (id : L → L)
    have huniv : Finset.Iic t = Finset.univ := by
      ext y; simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]
      exact Finset.le_sup' (id : L → L) (Finset.mem_univ y)
    rw [← huniv, sum_Iic_moebiusLowerTransform f t]
    exact (hf_icc t).2

/-- On a finite nonempty lattice, `f` is a general belief function if and only if its lower-ray
Möbius transform `Order.moebiusLowerTransform f` is a general mass function. -/
theorem isGeneralBelief_iff_isGeneralMass_moebiusLowerTransform {L : Type*} [Lattice L]
    [Fintype L] [Nonempty L] [LocallyFiniteOrder L] [LocallyFiniteOrderBot L] [DecidableEq L]
    (f : L → ℝ) :
    IsGeneralBelief f ↔ IsGeneralMass (moebiusLowerTransform f) :=
  ⟨fun hf ↦ isGeneralMass_moebiusLowerTransform_of_bounded_kMonotone hf.1 hf.monotone
      (fun _ hk _ ↦ hf.isKMonotone hk),
    isGeneralBelief_of_isGeneralMass_moebiusLowerTransform⟩

/-- On a finite lattice `L`, `[0, 1]`-boundedness, monotonicity, and `k`-monotonicity for all
`1 ≤ k ≤ Fintype.card L` imply `Order.IsGeneralBelief f` (i.e., `k`-monotonicity for all
`k ≥ 1`). -/
theorem isGeneralBelief_of_bounded_kMonotone {L : Type*} [Lattice L] [Fintype L]
    {f : L → ℝ} (hf_icc : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hf_mono : Monotone f)
    (hf_k : ∀ k, 1 ≤ k → k ≤ Fintype.card L → IsKMonotone k f) :
    IsGeneralBelief f := by
  classical
  by_cases hL : IsEmpty L
  · refine ⟨hf_icc, hf_mono, fun _ _ hk a ↦ ?_⟩
    obtain ⟨i₀⟩ := Fin.pos_iff_nonempty.mp hk
    exact (hL.false (a i₀)).elim
  · rw [not_isEmpty_iff] at hL
    let _ : LocallyFiniteOrder L := Fintype.toLocallyFiniteOrder
    let _ : OrderBot L := Fintype.toOrderBot L
    exact isGeneralBelief_of_isGeneralMass_moebiusLowerTransform
      (isGeneralMass_moebiusLowerTransform_of_bounded_kMonotone hf_icc hf_mono hf_k)

/-- Dual finite-order reduction: on a finite lattice `L`, `[0, 1]`-boundedness, monotonicity, and
`k`-alternation for all `1 ≤ k ≤ Fintype.card L` imply `Order.IsGeneralPlausibility f`. -/
theorem isGeneralPlausibility_of_bounded_kAlternating {L : Type*} [Lattice L] [Fintype L]
    {f : L → ℝ} (hf_icc : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hf_mono : Monotone f)
    (hf_k : ∀ k, 1 ≤ k → k ≤ Fintype.card L → IsKAlternating k f) :
    IsGeneralPlausibility f := by
  rw [← isGeneralBelief_dualCompl_iff]
  refine isGeneralBelief_of_bounded_kMonotone (fun x ↦ ?_) (fun x y hxy ↦ ?_)
    (fun k hk1 hkle ↦ ?_)
  · have hx := hf_icc (OrderDual.ofDual x)
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · change 1 - f (OrderDual.ofDual x) ≤ 1 - f (OrderDual.ofDual y)
    linarith [hf_mono (OrderDual.ofDual_le_ofDual.mpr hxy)]
  · rw [isKMonotone_dualCompl_iff]
    exact hf_k k hk1 (by simpa using hkle)

/-- On a finite bounded lattice, `f` is a belief function if and only if its lower-ray Möbius
transform `Order.moebiusLowerTransform f` is a normalized mass function. -/
theorem isBelief_iff_isNormalizedMass_moebiusLowerTransform {L : Type*} [Lattice L]
    [BoundedOrder L] [Fintype L] [LocallyFiniteOrder L] [DecidableEq L] (f : L → ℝ) :
    IsBelief f ↔ IsNormalizedMass (moebiusLowerTransform f) := by
  constructor
  · intro hf
    have hgm := (isGeneralBelief_iff_isGeneralMass_moebiusLowerTransform f).mp hf.isGeneralBelief
    have hbot : moebiusLowerTransform f ⊥ = 0 := by
      have hsum := sum_Iic_moebiusLowerTransform f (⊥ : L)
      rw [Finset.Iic_bot, Finset.sum_singleton, hf.map_bot] at hsum
      exact hsum
    have htop : ∑ x : L, moebiusLowerTransform f x = 1 := by
      have hsum := sum_Iic_moebiusLowerTransform f (⊤ : L)
      rw [Finset.Iic_top, hf.map_top] at hsum
      exact hsum
    exact ⟨⟨hgm.1, htop⟩, hbot⟩
  · rintro ⟨hm, hbot⟩
    have hgb := (isGeneralBelief_iff_isGeneralMass_moebiusLowerTransform f).mpr hm.isGeneralMass
    have hfbot : f ⊥ = 0 := by
      rw [← sum_Iic_moebiusLowerTransform f ⊥, Finset.Iic_bot, Finset.sum_singleton, hbot]
    have hftop : f ⊤ = 1 := by
      rw [← sum_Iic_moebiusLowerTransform f ⊤, Finset.Iic_top, hm.sum_eq_one]
    exact ⟨hgb, hfbot, hftop⟩

/-- Explicit counterexample on `Bool`: for `f false = 1/2, f true = 1`, `moebiusLowerTransform f`
is a mass function (`IsMass`) yet `f` fails to be a belief function (`¬ IsBelief f`) because
`moebiusLowerTransform f false = 1/2 ≠ 0`. -/
theorem exists_isMass_moebiusLowerTransform_not_isBelief_bool :
    ∃ f : Bool → ℝ,
      f false = 1 / 2 ∧ f true = 1 ∧ IsGeneralBelief f ∧
        (let _ : LocallyFiniteOrder Bool := Fintype.toLocallyFiniteOrder;
          IsMass (moebiusLowerTransform f)) ∧
        ¬ IsBelief f := by
  let _ : LocallyFiniteOrder Bool := Fintype.toLocallyFiniteOrder
  let f : Bool → ℝ := fun b ↦ if b then 1 else 1 / 2
  have hf_f : f false = 1 / 2 := by simp [f]
  have hf_t : f true = 1 := by simp [f]
  have hm_f : moebiusLowerTransform f false = 1 / 2 := by
    have h := sum_Iic_moebiusLowerTransform f false
    have hiic : Finset.Iic false = ({false} : Finset Bool) := by
      ext b; cases b <;> simp
    rw [hiic, Finset.sum_singleton, hf_f] at h
    exact h
  have hm_t : moebiusLowerTransform f true = 1 / 2 := by
    have h := sum_Iic_moebiusLowerTransform f true
    have hiic : Finset.Iic true = ({false, true} : Finset Bool) := by
      ext b; cases b <;> simp
    rw [hiic, Finset.sum_pair Bool.false_ne_true, hm_f, hf_t] at h
    linarith
  have hm : IsMass (moebiusLowerTransform f) := by
    refine ⟨fun b ↦ by cases b <;> [linarith [hm_f]; linarith [hm_t]], ?_⟩
    have huniv : (Finset.univ : Finset Bool) = {false, true} := by
      ext b; cases b <;> simp
    rw [huniv, Finset.sum_pair Bool.false_ne_true, hm_f, hm_t]
    norm_num
  have hgb : IsGeneralBelief f :=
    (isGeneralBelief_iff_isGeneralMass_moebiusLowerTransform f).mpr hm.isGeneralMass
  refine ⟨f, hf_f, hf_t, hgb, hm, fun hb ↦ ?_⟩
  have h0 := hb.map_bot
  change f false = 0 at h0
  linarith

end MoebiusCharacterization

section PlausibilityAndModularMoebius

/-- On any locally finite involution lattice (in particular any finite De Morgan algebra),
every function `pl : L → ℝ` satisfies
`pl x = 1 - ∑ y ≤ inv x, moebiusLowerTransform (fun z ↦ 1 - pl (inv z)) y`. -/
theorem plausibility_eq_one_sub_sum_moebius {L : Type*} [InvolutionLattice L]
    [LocallyFiniteOrder L] [LocallyFiniteOrderBot L] [DecidableEq L] (pl : L → ℝ) (x : L) :
    pl x = 1 - ∑ y ∈ Finset.Iic (InvolutionLattice.inv x),
      moebiusLowerTransform (fun z ↦ 1 - pl (InvolutionLattice.inv z)) y := by
  have h := sum_Iic_moebiusLowerTransform (fun z ↦ 1 - pl (InvolutionLattice.inv z))
    (InvolutionLattice.inv x)
  rw [InvolutionLattice.inv_inv] at h
  linarith

/-- The lower-ray Möbius transform of `z ↦ 1 - pl (inv z)` for a general plausibility function on
a finite involution lattice is a general mass function. -/
theorem isGeneralMass_moebiusLowerTransform_dual_of_isGeneralPlausibility {L : Type*}
    [InvolutionLattice L] [Fintype L] [Nonempty L] [LocallyFiniteOrder L]
    [LocallyFiniteOrderBot L] [DecidableEq L] {pl : L → ℝ} (hpl : IsGeneralPlausibility pl) :
    IsGeneralMass (moebiusLowerTransform (fun z ↦ 1 - pl (InvolutionLattice.inv z))) :=
  (isGeneralBelief_iff_isGeneralMass_moebiusLowerTransform _).mp hpl.dual_belief

/-- The lower-ray Möbius transform of `z ↦ 1 - pl (inv z)` for a plausibility function on a
finite bounded involution lattice (e.g. a De Morgan algebra) is a normalized mass function. -/
theorem isNormalizedMass_moebiusLowerTransform_dual_of_isPlausibility {L : Type*}
    [BoundedInvolutionLattice L] [Fintype L] [LocallyFiniteOrder L] [DecidableEq L]
    {pl : L → ℝ} (hpl : IsPlausibility pl) :
    IsNormalizedMass (moebiusLowerTransform (fun z ↦ 1 - pl (InvolutionLattice.inv z))) :=
  (isBelief_iff_isNormalizedMass_moebiusLowerTransform _).mp hpl.dual_belief

/-- On a finite distributive lattice with `⊥`, the lower-ray Möbius transform of any modular
valuation is nonnegative everywhere. -/
theorem moebiusLowerTransform_nonneg_of_isModularValuation {L : Type*} [DistribLattice L]
    [OrderBot L] [Finite L] [LocallyFiniteOrder L] [DecidableEq L] {p : L → ℝ}
    (hp : IsModularValuation p) (x : L) :
    0 ≤ moebiusLowerTransform p x := by
  let _ : Fintype L := Fintype.ofFinite L
  exact ((isGeneralBelief_iff_isGeneralMass_moebiusLowerTransform p).mp hp.isGeneralBelief).nonneg x

/-- On a finite distributive lattice with `⊥`, the lower-ray Möbius transform of a modular
valuation vanishing at `⊥` is zero on every element that is not join-irreducible (`¬ SupIrred`). -/
theorem moebiusLowerTransform_eq_zero_of_not_supIrred {L : Type*} [DistribLattice L]
    [OrderBot L] [Finite L] [LocallyFiniteOrder L] [DecidableEq L] {p : L → ℝ}
    (hp : IsModularValuation p) (hp0 : p ⊥ = 0) {x : L} (hx : ¬ SupIrred x) :
    moebiusLowerTransform p x = 0 := by
  let m := moebiusLowerTransform p
  have hm_nonneg : ∀ y : L, 0 ≤ m y := moebiusLowerTransform_nonneg_of_isModularValuation hp
  rcases not_supIrred.mp hx with hmin | ⟨b, c, rfl, hb, hc⟩
  · rw [hmin.eq_bot]
    have h := sum_Iic_moebiusLowerTransform p (⊥ : L)
    rw [Finset.Iic_bot, Finset.sum_singleton, hp0] at h
    exact h
  · have hsub : Finset.Iic b ∪ Finset.Iic c ⊆ Finset.Iic (b ⊔ c) := by
      rw [Finset.union_subset_iff]
      exact ⟨Finset.Iic_subset_Iic.mpr le_sup_left, Finset.Iic_subset_Iic.mpr le_sup_right⟩
    have hinter : Finset.Iic b ∩ Finset.Iic c = Finset.Iic (b ⊓ c) := by
      ext y; simp only [Finset.mem_inter, Finset.mem_Iic, le_inf_iff]
    have hunion : ∑ y ∈ Finset.Iic b ∪ Finset.Iic c, m y = ∑ y ∈ Finset.Iic (b ⊔ c), m y := by
      have hu := Finset.sum_union_inter (s₁ := Finset.Iic b) (s₂ := Finset.Iic c) (f := m)
      rw [hinter, sum_Iic_moebiusLowerTransform, sum_Iic_moebiusLowerTransform,
        sum_Iic_moebiusLowerTransform, ← hp.map_sup_add_map_inf b c,
        ← sum_Iic_moebiusLowerTransform p (b ⊔ c)] at hu
      linarith
    have hsdiff : ∑ y ∈ Finset.Iic (b ⊔ c) \ (Finset.Iic b ∪ Finset.Iic c), m y = 0 := by
      have h := Finset.sum_sdiff (f := m) hsub
      linarith
    have hmem : b ⊔ c ∈ Finset.Iic (b ⊔ c) \ (Finset.Iic b ∪ Finset.Iic c) := by
      simp only [Finset.mem_sdiff, Finset.mem_Iic, le_refl, Finset.mem_union, not_or, true_and]
      exact ⟨hb.not_ge, hc.not_ge⟩
    exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hm_nonneg y).mp hsdiff (b ⊔ c) hmem

end PlausibilityAndModularMoebius

end Order
