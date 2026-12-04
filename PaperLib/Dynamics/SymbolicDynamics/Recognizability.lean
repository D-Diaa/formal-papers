module

public import PaperLib.Dynamics.SymbolicDynamics.FreeMonoidMorphism
public import PaperLib.Combinatorics.Words.Period

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.GCD
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Recognizability of Free-Monoid Morphisms on Two-Sided Subshifts

Formalizes recognizability of non-erasing free-monoid morphisms on two-sided subshifts and its
combinatorial characterizations:

- `IsRecognizableIn`, 1-based equivalence `isRecognizableIn_iff_oneBased`, subshift monotonicity
  `IsRecognizableIn.mono`, and bi-infinite injectivity equivalence
  `isRecognizableIn_iff_injective_of_isLetterToLetter` in the letter-to-letter case.
- Shift-orbit injectivity `IsShiftOrbitInjective` and shift-period preservation
  `IsShiftPeriodPreserving`, together with the Bédaride–Hilion–Lustig characterization
  `isRecognizableIn_iff_isShiftOrbitInjective_and_isShiftPeriodPreserving`.
- Canonical subdivision/letter-to-letter decomposition `SubdivLetter`, `subdivMorph`,
  `letterToLetterMorph`, recognizability of subdivision morphisms `isRecognizableIn_subdivMorph`,
  and the Mossé-type repetition-bound characterization
  `isRecognizableIn_iff_exists_isRepetitionBound`.

## Main declarations

- `SymbolicDynamics.FullShift.IsRecognizableIn`,
  `SymbolicDynamics.FullShift.isRecognizableIn_def`,
  `SymbolicDynamics.FullShift.isRecognizableIn_iff`,
  `SymbolicDynamics.FullShift.isRecognizableIn_iff_oneBased`,
  `SymbolicDynamics.FullShift.IsRecognizableIn.mono`,
  `SymbolicDynamics.FullShift.isRecognizableIn_iff_injective_of_isLetterToLetter`.
- `SymbolicDynamics.FullShift.IsShiftOrbitInjective`,
  `SymbolicDynamics.FullShift.IsShiftPeriodPreserving`,
`SymbolicDynamics.FullShift.isRecognizableIn_iff_isShiftOrbitInjective_and_isShiftPeriodPreserving`
  (shift-orbit/period characterization).
- `SymbolicDynamics.FullShift.SubdivLetter`, `SymbolicDynamics.FullShift.subdivMorph`,
  `SymbolicDynamics.FullShift.letterToLetterMorph`,
  `SymbolicDynamics.FullShift.letterToLetterMorph_comp_subdivMorph`,
  `SymbolicDynamics.FullShift.isRecognizableIn_subdivMorph`,
  `SymbolicDynamics.FullShift.isRecognizableIn_iff_exists_isRepetitionBound`.
-/

@[expose] public section

open Filter Set Function TopologicalSpace
open scoped Topology

namespace SymbolicDynamics.FullShift

section Recognizability

variable {A B C : Type*}

/-- A non-erasing morphism `σ` is **recognizable in `X`** if every configuration in `imageSubshift`
admits a unique centered representation `shift k (evalBiInfinite σ hσ x)` with `x ∈ X` and
`0 ≤ k < (evalWord σ [x 0]).length`. -/
def IsRecognizableIn (σ : FreeMonoid A →* FreeMonoid B) (hσ : IsNonErasing σ)
    [TopologicalSpace A] (X : Subshift A ℤ) : Prop :=
  ∀ x ∈ X, ∀ x' ∈ X, ∀ k ℓ : ℕ,
    k < (evalWord σ [x 0]).length → ℓ < (evalWord σ [x' 0]).length →
    shift (k : ℤ) (evalBiInfinite σ hσ x) = shift (ℓ : ℤ) (evalBiInfinite σ hσ x') →
    x = x' ∧ k = ℓ

theorem isRecognizableIn_def (σ : FreeMonoid A →* FreeMonoid B) (hσ : IsNonErasing σ)
    [TopologicalSpace A] (X : Subshift A ℤ) :
    IsRecognizableIn σ hσ X = (∀ x ∈ X, ∀ x' ∈ X, ∀ k ℓ : ℕ,
      k < (evalWord σ [x 0]).length → ℓ < (evalWord σ [x' 0]).length →
      shift (k : ℤ) (evalBiInfinite σ hσ x) = shift (ℓ : ℤ) (evalBiInfinite σ hσ x') →
      x = x' ∧ k = ℓ) := rfl

@[simp, grind =]
theorem isRecognizableIn_iff {σ : FreeMonoid A →* FreeMonoid B} {hσ : IsNonErasing σ}
    [TopologicalSpace A] {X : Subshift A ℤ} :
    IsRecognizableIn σ hσ X ↔ ∀ x ∈ X, ∀ x' ∈ X, ∀ k ℓ : ℕ,
      k < (evalWord σ [x 0]).length → ℓ < (evalWord σ [x' 0]).length →
      shift (k : ℤ) (evalBiInfinite σ hσ x) = shift (ℓ : ℤ) (evalBiInfinite σ hσ x') →
      x = x' ∧ k = ℓ := Iff.rfl

theorem isRecognizableIn_iff_oneBased {σ : FreeMonoid A →* FreeMonoid B} {hσ : IsNonErasing σ}
    [TopologicalSpace A] {X : Subshift A ℤ} :
    IsRecognizableIn σ hσ X ↔
      ∀ x ∈ X, ∀ x' ∈ X, ∀ k ℓ : ℕ,
        k < (evalWord σ [x 1]).length → ℓ < (evalWord σ [x' 1]).length →
        shift (k : ℤ) (evalBiInfiniteOneBased σ hσ x) =
          shift (ℓ : ℤ) (evalBiInfiniteOneBased σ hσ x') →
        x = x' ∧ k = ℓ := by
  refine ⟨fun hrec x hx x' hx' k ℓ hk hℓ heq ↦ ?_,
    fun hone x hx x' hx' k ℓ hk hℓ heq ↦ ?_⟩
  · have hcomm : ∀ (a b : ℤ) (z : ℤ → B), shift a (shift b z) = shift b (shift a z) :=
      fun a b z ↦ by funext t; simp only [shift_apply]; ring_nf
    have heq1 := congrArg (shift (1 : ℤ)) heq
    rw [hcomm, shift_one_evalBiInfiniteOneBased,
      hcomm, shift_one_evalBiInfiniteOneBased] at heq1
    obtain ⟨hxs, hkl⟩ := hrec (shift 1 x) (X.mapsTo 1 hx) (shift 1 x') (X.mapsTo 1 hx') k ℓ
      (by simpa only [shift_apply, add_zero] using hk)
      (by simpa only [shift_apply, add_zero] using hℓ) heq1
    exact ⟨by simpa only [← shift_add, add_neg_cancel, shift_zero] using
      congrArg (shift (-1 : ℤ)) hxs, hkl⟩
  · have heq1 := congrArg (shift (-1 : ℤ)) heq
    have hsh : ∀ z : ℤ → A, ∀ m : ℤ, shift (-1 : ℤ) (shift m (evalBiInfinite σ hσ z)) =
        shift m (evalBiInfiniteOneBased σ hσ (shift (-1 : ℤ) z)) := fun z m ↦ by
      rw [evalBiInfiniteOneBased_def, show shift (1 : ℤ) (shift (-1 : ℤ) z) = z by
        rw [← shift_add, neg_add_cancel, shift_zero]]
      funext t
      simp only [shift_apply]
      ring_nf
    rw [hsh, hsh] at heq1
    obtain ⟨hxs, hkl⟩ := hone (shift (-1) x) (X.mapsTo (-1) hx) (shift (-1) x')
      (X.mapsTo (-1) hx') k ℓ (by simpa only [shift_apply, neg_add_cancel] using hk)
      (by simpa only [shift_apply, neg_add_cancel] using hℓ) heq1
    have hxx' := congrArg (shift (1 : ℤ)) hxs
    rw [← shift_add, ← shift_add, neg_add_cancel, shift_zero, shift_zero] at hxx'
    exact ⟨hxx', hkl⟩

theorem IsRecognizableIn.mono {σ : FreeMonoid A →* FreeMonoid B} {hσ : IsNonErasing σ}
    [TopologicalSpace A] {X Y : Subshift A ℤ} (hrec : IsRecognizableIn σ hσ X) (hYX : Y ≤ X) :
    IsRecognizableIn σ hσ Y := fun x hx x' hx' k ℓ hk hℓ heq ↦
  hrec x (hYX hx) x' (hYX hx') k ℓ hk hℓ heq

private lemma cutPos_of_isLetterToLetter {σ : FreeMonoid A →* FreeMonoid B}
    (hσ : IsLetterToLetter σ) (x : ℤ → A) (i : ℤ) :
    cutPos σ hσ.isNonErasing x i = i := by
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have := cutPos_add_one_sub σ hσ.isNonErasing x (i : ℤ)
    rw [evalWord_singleton, hσ (x (i : ℤ)), Nat.cast_one] at this; linarith
  | pred i ih =>
    have := cutPos_add_one_sub σ hσ.isNonErasing x (-(i : ℤ) - 1)
    rw [show -(i : ℤ) - 1 + 1 = -(i : ℤ) by omega, evalWord_singleton,
      hσ (x (-(i : ℤ) - 1)), Nat.cast_one] at this
    linarith

private lemma evalBiInfinite_of_isLetterToLetter {σ : FreeMonoid A →* FreeMonoid B}
    (hσ : IsLetterToLetter σ) (x : ℤ → A) (j : ℤ) :
    evalBiInfinite σ hσ.isNonErasing x j =
      (evalWord σ [x j])[0]'(by rw [evalWord_singleton, hσ (x j)]; omega) := by
  have h1 := evalBiInfinite_cutPos_add σ hσ.isNonErasing x j (k := 0)
    (by rw [evalWord_singleton, hσ]; omega)
  rwa [cutPos_of_isLetterToLetter hσ x j, Nat.cast_zero, add_zero] at h1

theorem isRecognizableIn_iff_injective_of_isLetterToLetter
    {σ : FreeMonoid A →* FreeMonoid B} (hσ : IsLetterToLetter σ)
    [TopologicalSpace A] {X : Subshift A ℤ} :
    IsRecognizableIn σ hσ.isNonErasing X ↔
      Set.InjOn (evalBiInfinite σ hσ.isNonErasing) (X : Set (ℤ → A)) := by
  refine ⟨fun hrec x hx x' hx' heq ↦ ?_, fun hinj x hx x' hx' k ℓ hk hℓ heq ↦ ?_⟩
  · have hlen : ∀ a : A, 0 < (evalWord σ [a]).length := fun a ↦
      by rw [evalWord_singleton, hσ a]; omega
    exact (hrec x hx x' hx' 0 0 (hlen _) (hlen _)
      (by simpa only [Nat.cast_zero, shift_zero] using heq)).1
  · have hk0 : k = 0 := by have := hσ (x 0); rw [← evalWord_singleton] at this; omega
    have hℓ0 : ℓ = 0 := by have := hσ (x' 0); rw [← evalWord_singleton] at this; omega
    subst hk0 hℓ0
    simp only [Nat.cast_zero, shift_zero] at heq
    exact ⟨hinj hx hx' heq, rfl⟩

/-- `σ` is **shift-orbit injective** on `X` if whenever `evalBiInfinite σ hσ x` and
`evalBiInfinite σ hσ x'` lie in the same `ℤ`-shift orbit, `x` and `x'` lie in the same `ℤ`-shift
orbit. -/
def IsShiftOrbitInjective (σ : FreeMonoid A →* FreeMonoid B) (hσ : IsNonErasing σ)
    [TopologicalSpace A] (X : Subshift A ℤ) : Prop :=
  ∀ x ∈ X, ∀ x' ∈ X,
    (∃ m : ℤ, shift m (evalBiInfinite σ hσ x) = evalBiInfinite σ hσ x') →
    ∃ i : ℤ, shift i x = x'

theorem isShiftOrbitInjective_def (σ : FreeMonoid A →* FreeMonoid B) (hσ : IsNonErasing σ)
    [TopologicalSpace A] (X : Subshift A ℤ) :
    IsShiftOrbitInjective σ hσ X = (∀ x ∈ X, ∀ x' ∈ X,
      (∃ m : ℤ, shift m (evalBiInfinite σ hσ x) = evalBiInfinite σ hσ x') →
      ∃ i : ℤ, shift i x = x') := rfl

@[simp, grind =]
theorem isShiftOrbitInjective_iff {σ : FreeMonoid A →* FreeMonoid B} {hσ : IsNonErasing σ}
    [TopologicalSpace A] {X : Subshift A ℤ} :
    IsShiftOrbitInjective σ hσ X ↔ ∀ x ∈ X, ∀ x' ∈ X,
      (∃ m : ℤ, shift m (evalBiInfinite σ hσ x) = evalBiInfinite σ hσ x') →
      ∃ i : ℤ, shift i x = x' := Iff.rfl

/-- `σ` **preserves shift periods** on `X` if for every periodic `x ∈ X` of minimal positive
period `p`, `evalWord σ (InfiniteWord.biSlice x 0 p)` is nonempty and primitive. -/
def IsShiftPeriodPreserving (σ : FreeMonoid A →* FreeMonoid B) [TopologicalSpace A]
    (X : Subshift A ℤ) : Prop :=
  ∀ x ∈ X, ∀ p : ℕ, 0 < p → shift (p : ℤ) x = x →
    (∀ q : ℕ, 0 < q → shift (q : ℤ) x = x → p ≤ q) →
    evalWord σ (InfiniteWord.biSlice x 0 p) ≠ [] ∧
      ∀ q : ℕ, 0 < q → q < (evalWord σ (InfiniteWord.biSlice x 0 p)).length →
        (evalWord σ (InfiniteWord.biSlice x 0 p)).drop q ++
          (evalWord σ (InfiniteWord.biSlice x 0 p)).take q ≠
            evalWord σ (InfiniteWord.biSlice x 0 p)

theorem isShiftPeriodPreserving_def (σ : FreeMonoid A →* FreeMonoid B) [TopologicalSpace A]
    (X : Subshift A ℤ) :
    IsShiftPeriodPreserving σ X = (∀ x ∈ X, ∀ p : ℕ, 0 < p → shift (p : ℤ) x = x →
      (∀ q : ℕ, 0 < q → shift (q : ℤ) x = x → p ≤ q) →
      evalWord σ (InfiniteWord.biSlice x 0 p) ≠ [] ∧
        ∀ q : ℕ, 0 < q → q < (evalWord σ (InfiniteWord.biSlice x 0 p)).length →
          (evalWord σ (InfiniteWord.biSlice x 0 p)).drop q ++
            (evalWord σ (InfiniteWord.biSlice x 0 p)).take q ≠
              evalWord σ (InfiniteWord.biSlice x 0 p)) := rfl

@[simp, grind =]
theorem isShiftPeriodPreserving_iff {σ : FreeMonoid A →* FreeMonoid B} [TopologicalSpace A]
    {X : Subshift A ℤ} :
    IsShiftPeriodPreserving σ X ↔ ∀ x ∈ X, ∀ p : ℕ, 0 < p → shift (p : ℤ) x = x →
      (∀ q : ℕ, 0 < q → shift (q : ℤ) x = x → p ≤ q) →
      evalWord σ (InfiniteWord.biSlice x 0 p) ≠ [] ∧
        ∀ q : ℕ, 0 < q → q < (evalWord σ (InfiniteWord.biSlice x 0 p)).length →
          (evalWord σ (InfiniteWord.biSlice x 0 p)).drop q ++
            (evalWord σ (InfiniteWord.biSlice x 0 p)).take q ≠
              evalWord σ (InfiniteWord.biSlice x 0 p) := Iff.rfl

private lemma shift_mul_eq_self {α : Type*} {w : ℤ → α} {u : ℤ}
    (hu : shift u w = w) (k : ℤ) : shift (k * u) w = w := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [add_mul, one_mul, shift_add, ih, hu]
  | pred k ih =>
    have hneg : shift (-u) w = w := by
      have h1 := congrArg (shift (-u)) hu
      rw [← shift_add, add_neg_cancel, shift_zero] at h1
      exact h1.symm
    rw [sub_mul, one_mul, sub_eq_add_neg, shift_add, ih, hneg]

private lemma dvd_of_minimal_shift_period {α : Type*} {w : ℤ → α} {p : ℕ}
    (hp : 0 < p) (hper : shift (p : ℤ) w = w)
    (hmin : ∀ q : ℕ, 0 < q → shift (q : ℤ) w = w → p ≤ q)
    {m : ℤ} (hm : shift m w = w) : (p : ℤ) ∣ m := by
  by_contra hndvd
  let d : ℕ := p.gcd m.natAbs
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left m.natAbs hp
  have hd_dvd_p : d ∣ p := Nat.gcd_dvd_left p m.natAbs
  have hd_dvd_m : d ∣ m.natAbs := Nat.gcd_dvd_right p m.natAbs
  have hd_lt : d < p := lt_of_le_of_ne (Nat.le_of_dvd hp hd_dvd_p) fun hdp ↦
    hndvd (Int.natCast_dvd.mpr (hdp ▸ hd_dvd_m))
  have hbez := Int.gcd_eq_gcd_ab (p : ℤ) m
  have hd_shift : shift (d : ℤ) w = w := by
    change shift ((Int.gcd (p : ℤ) m : ℕ) : ℤ) w = w
    rw [hbez, shift_add, mul_comm (p : ℤ) _, shift_mul_eq_self hper,
      mul_comm m _, shift_mul_eq_self hm]
  have := hmin d hd_pos hd_shift
  omega

private lemma evalBiInfinite_mod_eq {σ : FreeMonoid A →* FreeMonoid B} (hσ : IsNonErasing σ)
    {x : ℤ → A} {p : ℕ} (hp : 0 < p) (hper : shift (p : ℤ) x = x) (j : ℤ) :
    evalBiInfinite σ hσ x j =
      (evalWord σ (InfiniteWord.biSlice x 0 p))[
        (j % ((evalWord σ (InfiniteWord.biSlice x 0 p)).length : ℤ)).toNat]'(by
          have hpos : 0 < (evalWord σ (InfiniteWord.biSlice x 0 p)).length :=
            List.length_pos_of_ne_nil (hσ.evalWord_ne_nil (List.ne_nil_of_length_pos
              (by rw [InfiniteWord.length_biSlice]; exact hp)))
          have h1 := Int.emod_lt_of_pos j (Int.natCast_pos.mpr hpos)
          have _h2 := Int.emod_nonneg j (Int.natCast_ne_zero.mpr hpos.ne')
          omega) := by
  let L := (evalWord σ (InfiniteWord.biSlice x 0 p)).length
  have hL_pos : 0 < L := List.length_pos_of_ne_nil (hσ.evalWord_ne_nil
    (List.ne_nil_of_length_pos (by rw [InfiniteWord.length_biSlice]; exact hp)))
  have hcut : cutPos σ hσ x (p : ℤ) = (L : ℤ) := by
    simpa only [zero_add, cutPos_zero, sub_zero] using cutPos_add_nat_sub σ hσ x 0 p
  have hy_per : shift (L : ℤ) (evalBiInfinite σ hσ x) = evalBiInfinite σ hσ x := by
    rw [← hcut, ← evalBiInfinite_shift, hper]
  have hmod_eq : evalBiInfinite σ hσ x j = evalBiInfinite σ hσ x (j % (L : ℤ)) := by
    have hpt := congrFun (shift_mul_eq_self hy_per (j / (L : ℤ))) (j % (L : ℤ))
    simp only [shift_apply] at hpt
    rw [mul_comm (j / (L : ℤ)) (L : ℤ), Int.mul_ediv_add_emod] at hpt
    exact hpt
  rw [hmod_eq]
  have hslice := biSlice_evalBiInfinite_cutPos σ hσ x 0 p
  rw [cutPos_zero] at hslice
  have hr_lt : (j % (L : ℤ)).toNat < L := by
    have h1 := Int.emod_lt_of_pos j (Int.natCast_pos.mpr hL_pos)
    have h2 := Int.emod_nonneg j (Int.natCast_ne_zero.mpr hL_pos.ne')
    omega
  have hr_nonneg : 0 ≤ j % (L : ℤ) := Int.emod_nonneg j (Int.natCast_ne_zero.mpr hL_pos.ne')
  have hget := congrArg (·[(j % (L : ℤ)).toNat]?) hslice
  rw [List.getElem?_eq_getElem (by rw [InfiniteWord.length_biSlice]; exact hr_lt),
    List.getElem?_eq_getElem hr_lt, InfiniteWord.getElem_biSlice, zero_add,
    Int.toNat_of_nonneg hr_nonneg] at hget
  exact Option.some.inj hget

theorem isShiftPeriodPreserving_iff_minimalPeriod {σ : FreeMonoid A →* FreeMonoid B}
    (hσ : IsNonErasing σ) [TopologicalSpace A] {X : Subshift A ℤ} :
    IsShiftPeriodPreserving σ X ↔
      ∀ x ∈ X, ∀ p : ℕ, 0 < p → shift (p : ℤ) x = x →
        (∀ q : ℕ, 0 < q → shift (q : ℤ) x = x → p ≤ q) →
        ∀ q : ℕ, 0 < q → shift (q : ℤ) (evalBiInfinite σ hσ x) = evalBiInfinite σ hσ x →
          (evalWord σ (InfiniteWord.biSlice x 0 p)).length ≤ q := by
  refine ⟨fun hpp x hx p hp hper hmin q hq hyq ↦ ?_, fun hmin_y x hx p hp hper hmin ↦
    ⟨hσ.evalWord_ne_nil (List.ne_nil_of_length_pos
      (by rw [InfiniteWord.length_biSlice]; exact hp)), fun q hq hq_lt hrot ↦ ?_⟩⟩
  · by_contra! hlt
    refine (hpp x hx p hp hper hmin).2 q hq hlt (List.ext_getElem
      (by rw [List.length_append, List.length_drop, List.length_take]; omega) fun i hi _ ↦ ?_)
    have hi_lt : i < (evalWord σ (InfiniteWord.biSlice x 0 p)).length := by
      rw [List.length_append, List.length_drop, List.length_take] at hi; omega
    have hpt := congrFun hyq (i : ℤ)
    simp only [shift_apply] at hpt
    rw [evalBiInfinite_mod_eq hσ hp hper, evalBiInfinite_mod_eq hσ hp hper] at hpt
    have h1 : ((i : ℤ) % ((evalWord σ (InfiniteWord.biSlice x 0 p)).length : ℤ)).toNat = i := by
      rw [Int.emod_eq_of_lt (Int.natCast_nonneg i) (Nat.cast_lt.mpr hi_lt)]; simp
    have hopt := congrArg some hpt
    rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem] at hopt
    by_cases hwrap : i < (evalWord σ (InfiniteWord.biSlice x 0 p)).length - q
    · have h2 : (((i : ℤ) + (q : ℤ)) %
          ((evalWord σ (InfiniteWord.biSlice x 0 p)).length : ℤ)).toNat = i + q := by
        rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
      rw [add_comm (q : ℤ) (i : ℤ), h1, h2, List.getElem?_eq_getElem (by omega),
        List.getElem?_eq_getElem hi_lt] at hopt
      rw [List.getElem_append_left (by rw [List.length_drop]; omega), List.getElem_drop]
      simpa only [Nat.add_comm q i] using Option.some.inj hopt
    · have h2 : (((i : ℤ) + (q : ℤ)) %
          ((evalWord σ (InfiniteWord.biSlice x 0 p)).length : ℤ)).toNat =
            i - ((evalWord σ (InfiniteWord.biSlice x 0 p)).length - q) := by
        let L := (evalWord σ (InfiniteWord.biSlice x 0 p)).length
        rw [show (i : ℤ) + (q : ℤ) = ((i - (L - q) : ℕ) : ℤ) + 1 * (L : ℤ) by omega,
          Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
        exact Int.toNat_natCast _
      rw [add_comm (q : ℤ) (i : ℤ), h1, h2, List.getElem?_eq_getElem (by omega),
        List.getElem?_eq_getElem hi_lt] at hopt
      rw [List.getElem_append_right (by rw [List.length_drop]; omega)]
      simp only [List.length_drop, List.getElem_take]
      exact Option.some.inj hopt
  · have hyq : shift (q : ℤ) (evalBiInfinite σ hσ x) = evalBiInfinite σ hσ x := by
      funext j
      simp only [shift_apply]
      rw [evalBiInfinite_mod_eq hσ hp hper, evalBiInfinite_mod_eq hσ hp hper]
      let u := evalWord σ (InfiniteWord.biSlice x 0 p)
      let r : ℕ := (j % (u.length : ℤ)).toNat
      have hu_len : u.length = (evalWord σ (InfiniteWord.biSlice x 0 p)).length := rfl
      have hr_lt : r < u.length := by
        have h1 := Int.emod_lt_of_pos j (Int.natCast_pos.mpr (hq.trans hq_lt))
        have h2 := Int.emod_nonneg j (Int.natCast_ne_zero.mpr (hq.trans hq_lt).ne')
        dsimp only [r]; rw [hu_len] at h1 h2 ⊢; omega
      have hget := congrArg (·[r]?) hrot
      rw [List.getElem?_eq_getElem (by
          rw [List.length_append, List.length_drop, List.length_take]
          dsimp only [u] at hr_lt; omega),
        List.getElem?_eq_getElem hr_lt] at hget
      have hval := Option.some.inj hget
      have hr_eq : (r : ℤ) = j % (u.length : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg j (Int.natCast_ne_zero.mpr (hq.trans hq_lt).ne'))
      have hmod : (j + (q : ℤ)) % (u.length : ℤ) = ((r + q : ℕ) : ℤ) % (u.length : ℤ) := by
        rw [Int.add_emod j (q : ℤ), ← hr_eq]
        conv_lhs => rw [← Int.emod_eq_of_lt (Int.natCast_nonneg r) (Nat.cast_lt.mpr hr_lt)]
        rw [← Int.add_emod, Nat.cast_add]
      rw [← Option.some_inj, ← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem,
        add_comm (q : ℤ) j, hmod]
      by_cases hwrap : r < u.length - q
      · have hidx : (((r + q : ℕ) : ℤ) % (u.length : ℤ)).toNat = r + q := by
          rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega), Int.toNat_natCast]
        rw [List.getElem_append_left (by rw [List.length_drop]; dsimp only [u] at hwrap; omega),
          List.getElem_drop] at hval
        rw [hidx, List.getElem?_eq_getElem (by dsimp only [u] at hwrap ⊢; omega),
          List.getElem?_eq_getElem (by dsimp only [u] at hr_lt ⊢; omega), Option.some_inj]
        simpa only [Nat.add_comm r q] using hval
      · have hidx : (((r + q : ℕ) : ℤ) % (u.length : ℤ)).toNat = r - (u.length - q) := by
          rw [show ((r + q : ℕ) : ℤ) = ((r - (u.length - q) : ℕ) : ℤ) + 1 * (u.length : ℤ)
            by omega, Int.add_mul_emod_self_right,
            Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega), Int.toNat_natCast]
        rw [List.getElem_append_right (by rw [List.length_drop]; dsimp only [u] at hwrap; omega)]
          at hval
        simp only [List.length_drop, List.getElem_take] at hval
        rw [hidx, List.getElem?_eq_getElem (by dsimp only [u] at hwrap hr_lt ⊢; omega),
          List.getElem?_eq_getElem (by dsimp only [u] at hr_lt ⊢; omega), Option.some_inj]
        exact hval
    have := hmin_y x hx p hp hper hmin q hq hyq; omega

private lemma cutPos_sub_mul_period {σ : FreeMonoid A →* FreeMonoid B} (hσ : IsNonErasing σ)
    {x : ℤ → A} {p : ℤ} (hper : shift p x = x) (i c : ℤ) :
    cutPos σ hσ x (i - c * p) = cutPos σ hσ x i - c * cutPos σ hσ x p := by
  have hadd_p : ∀ a : ℤ, cutPos σ hσ x (a + p) = cutPos σ hσ x a + cutPos σ hσ x p := fun a ↦ by
    have := cutPos_shift σ hσ x p a; rw [hper] at this; linarith
  have hadd : ∀ k : ℤ, cutPos σ hσ x (i + k * p) = cutPos σ hσ x i + k * cutPos σ hσ x p := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih => rw [add_mul, one_mul, ← add_assoc, hadd_p, ih]; ring
    | pred k ih =>
      have hsub : ∀ a : ℤ, cutPos σ hσ x (a - p) = cutPos σ hσ x a - cutPos σ hσ x p := fun a ↦ by
        have := hadd_p (a - p); rw [sub_add_cancel] at this; linarith
      rw [sub_mul, one_mul, sub_eq_add_neg, ← add_assoc, ← sub_eq_add_neg, hsub, ih]; ring
  simpa only [sub_eq_add_neg, neg_mul] using hadd (-c)

private lemma periodic_of_evalBiInfinite_periodic [TopologicalSpace A] [DiscreteTopology A]
    [Finite A] {σ : FreeMonoid A →* FreeMonoid B} (hσ : IsNonErasing σ)
    {X : Subshift A ℤ} (horb : IsShiftOrbitInjective σ hσ X)
    {x : ℤ → A} (hx : x ∈ X) {q : ℕ} (hq : 0 < q)
    (hy : shift (q : ℤ) (evalBiInfinite σ hσ x) = evalBiInfinite σ hσ x) :
    ∃ p : ℕ, 0 < p ∧ shift (p : ℤ) x = x := by
  let _ : TopologicalSpace B := ⊥
  have _ : DiscreteTopology B := ⟨rfl⟩
  let K : Subshift A ℤ := Subshift.hull ({x} : Set (ℤ → A))
  have hxK : x ∈ K := Subshift.subset_hull ({x} : Set (ℤ → A)) rfl
  have : Nonempty K := ⟨⟨x, hxK⟩⟩
  have hKX : K ≤ X := Subshift.hull_le_iff.mpr (Set.singleton_subset_iff.mpr hx)
  have : BaireSpace K := BaireSpace.of_t2Space_locallyCompactSpace
  let S : Set (ℤ → B) := Set.range fun r : Fin q ↦ shift (r.1 : ℤ) (evalBiInfinite σ hσ x)
  have hpre_closed : IsClosed ((evalBiInfinite σ hσ) ⁻¹' S) :=
    (Set.Finite.isClosed (Set.finite_range _)).preimage (continuous_evalBiInfinite σ hσ)
  have hK_sub : (K : Set (ℤ → A)) ⊆ (evalBiInfinite σ hσ) ⁻¹' S := by
    rw [Subshift.coe_hull]
    refine closure_minimal ?_ hpre_closed
    intro z hz
    rw [Set.mem_iUnion] at hz
    obtain ⟨g, w, hw, rfl⟩ := hz
    obtain rfl := Set.mem_singleton_iff.mp hw
    rw [Set.mem_preimage, evalBiInfinite_shift]
    let m := cutPos σ hσ w g
    let r : ℕ := (m % (q : ℤ)).toNat
    have hr_lt : r < q := by
      have h1 := Int.emod_lt_of_pos m (Int.natCast_pos.mpr hq)
      have h2 := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hq.ne')
      omega
    have hr_nn : 0 ≤ m % (q : ℤ) := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hq.ne')
    refine ⟨⟨r, hr_lt⟩, ?_⟩
    have hcomb := congrArg (shift (r : ℤ)) (shift_mul_eq_self hy (m / (q : ℤ)))
    rw [← shift_add, Int.toNat_of_nonneg hr_nn, mul_comm (m / (q : ℤ)) (q : ℤ),
      Int.mul_ediv_add_emod] at hcomb
    change shift (r : ℤ) (evalBiInfinite σ hσ w) = shift m (evalBiInfinite σ hσ w)
    rw [Int.toNat_of_nonneg hr_nn]
    exact hcomb.symm
  let f : ℤ → Set K := fun i ↦ {⟨shift i x, K.mapsTo i hxK⟩}
  have hf_union : ⋃ i : ℤ, f i = Set.univ := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨r, hr⟩ := hK_sub z.2
    obtain ⟨i, hi⟩ := horb x hx z.1 (hKX z.2) ⟨(r.1 : ℤ), hr⟩
    exact ⟨i, Subtype.ext hi.symm⟩
  obtain ⟨i₀, ⟨z₀, hz₀⟩⟩ :=
    nonempty_interior_of_iUnion_of_closed (fun _ ↦ isClosed_singleton) hf_union
  have hi₀_open : IsOpen (f i₀) := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    rw [Set.mem_singleton_iff.mp hz, ← Set.mem_singleton_iff.mp (interior_subset hz₀)]
    exact mem_of_superset (isOpen_interior.mem_nhds hz₀) interior_subset
  have hf_open : ∀ i : ℤ, IsOpen (f i) := fun i ↦ by
    let T : K → K := fun z ↦ ⟨shift (i₀ - i) z.1, K.mapsTo (i₀ - i) z.2⟩
    have hpre : T ⁻¹' f i₀ = f i := by
      ext z
      simp only [Set.mem_preimage, f, Set.mem_singleton_iff, Subtype.ext_iff, T]
      refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, ← shift_add, show i + (i₀ - i) = i₀ by omega]⟩
      have h' := congrArg (shift (i - i₀)) h
      rw [← shift_add, ← shift_add, show (i₀ - i) + (i - i₀) = 0 by omega,
        show i₀ + (i - i₀) = i by omega, shift_zero] at h'
      exact h'
    rw [← hpre]
    exact hi₀_open.preimage (Continuous.subtype_mk
      ((continuous_shift (i₀ - i)).comp continuous_subtype_val) _)
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover f hf_open (by rw [hf_union])
  have hFne : F.Nonempty := by
    have hmem := hF (Set.mem_univ (⟨x, hxK⟩ : K))
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨i, hi, _⟩ := hmem
    exact ⟨i, hi⟩
  let M : ℤ := F.sup' hFne (fun t : ℤ ↦ (t.natAbs : ℤ)) + 1
  have hM_mem := hF (Set.mem_univ (⟨shift M x, K.mapsTo M hxK⟩ : K))
  simp only [Set.mem_iUnion, f, Set.mem_singleton_iff, Subtype.ext_iff] at hM_mem
  obtain ⟨i₁, hi₁F, hi₁_eq⟩ := hM_mem
  have hi₁_lt : i₁ < M := by
    have hle1 : i₁ ≤ (i₁.natAbs : ℤ) := Int.le_natAbs
    have hle2 : (i₁.natAbs : ℤ) ≤ F.sup' hFne (fun t : ℤ ↦ (t.natAbs : ℤ)) :=
      Finset.le_sup' (fun t : ℤ ↦ (t.natAbs : ℤ)) hi₁F
    omega
  refine ⟨(M - i₁).natAbs, by omega, ?_⟩
  rw [Int.natAbs_of_nonneg (by omega)]
  have h' := congrArg (shift (-i₁)) hi₁_eq
  rw [← shift_add, ← shift_add, show M + -i₁ = M - i₁ by omega,
    show i₁ + -i₁ = 0 by omega, shift_zero] at h'
  exact h'

theorem isRecognizableIn_iff_isShiftOrbitInjective_and_isShiftPeriodPreserving
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {σ : FreeMonoid A →* FreeMonoid B} (hσ : IsNonErasing σ) {X : Subshift A ℤ} :
    IsRecognizableIn σ hσ X ↔ IsShiftOrbitInjective σ hσ X ∧ IsShiftPeriodPreserving σ X := by
  classical
  refine ⟨fun hrec ↦ ⟨?_, ?_⟩, fun ⟨horb, hpp⟩ ↦ ?_⟩
  · intro x hx x' hx' ⟨m, hm⟩
    set i := cutIndex σ hσ x m
    obtain ⟨h1, h2⟩ := cutIndex_spec σ hσ x m
    change cutPos σ hσ x i ≤ m at h1; change m < cutPos σ hσ x (i + 1) at h2
    let k := (m - cutPos σ hσ x i).toNat
    have hk_lt : k < (evalWord σ [(shift i x) 0]).length := by
      have := cutPos_add_one_sub σ hσ x i; rw [shift_apply, add_zero]; omega
    exact ⟨i, (hrec (shift i x) (X.mapsTo i hx) x' hx' k 0 hk_lt (hσ.length_pos _) (by
      rw [Nat.cast_zero, shift_zero, evalBiInfinite_shift, ← shift_add,
        show cutPos σ hσ x i + (k : ℤ) = m by omega, hm])).1⟩
  · rw [isShiftPeriodPreserving_iff_minimalPeriod hσ]
    intro x hx p hp hper hmin q hq hyq
    set i := cutIndex σ hσ x (q : ℤ)
    obtain ⟨h1, h2⟩ := cutIndex_spec σ hσ x (q : ℤ)
    change cutPos σ hσ x i ≤ (q : ℤ) at h1; change (q : ℤ) < cutPos σ hσ x (i + 1) at h2
    let k := ((q : ℤ) - cutPos σ hσ x i).toNat
    have hk_lt : k < (evalWord σ [(shift i x) 0]).length := by
      have := cutPos_add_one_sub σ hσ x i; rw [shift_apply, add_zero]; omega
    obtain ⟨hix, _⟩ := hrec (shift i x) (X.mapsTo i hx) x hx k 0 hk_lt (hσ.length_pos _) (by
      rw [Nat.cast_zero, shift_zero, evalBiInfinite_shift, ← shift_add,
        show cutPos σ hσ x i + (k : ℤ) = (q : ℤ) by omega, hyq])
    have hi_pos : 0 < i := by
      by_contra! hi0; have := cutPos_le_self_of_nonpos σ hσ x hi0; omega
    have hcut_le := (cutPos_strictMono σ hσ x).monotone
      (Int.le_of_dvd hi_pos (dvd_of_minimal_shift_period hp hper hmin hix))
    have hcut_p : cutPos σ hσ x (p : ℤ) =
        ((evalWord σ (InfiniteWord.biSlice x 0 p)).length : ℤ) := by
      simpa only [zero_add, cutPos_zero, sub_zero] using cutPos_add_nat_sub σ hσ x 0 p
    omega
  · intro x hx x' hx' k ℓ hk hℓ heq
    have hm : shift ((k : ℤ) - (ℓ : ℤ)) (evalBiInfinite σ hσ x) = evalBiInfinite σ hσ x' := by
      have h1 := congrArg (shift (-(ℓ : ℤ))) heq
      rw [← shift_add, ← shift_add, add_neg_cancel, shift_zero,
        show (k : ℤ) + -(ℓ : ℤ) = (k : ℤ) - (ℓ : ℤ) by omega] at h1
      exact h1
    obtain ⟨i, hi⟩ := horb x hx x' hx' ⟨(k : ℤ) - (ℓ : ℤ), hm⟩
    have hper_y : shift ((ℓ : ℤ) + cutPos σ hσ x i - (k : ℤ)) (evalBiInfinite σ hσ x) =
        evalBiInfinite σ hσ x := by
      have h1 := congrArg (shift (-(k : ℤ))) heq
      rw [← shift_add, ← shift_add, add_neg_cancel, shift_zero, ← hi, evalBiInfinite_shift,
        ← shift_add] at h1
      convert h1.symm using 2; ring
    have cut_zero_of : ∀ {j : ℤ}, shift j x = x' →
        (ℓ : ℤ) + cutPos σ hσ x j - (k : ℤ) = 0 → j = 0 := fun {j} hj hpj ↦ by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdiff := cutPos_add_one_sub σ hσ x j
        have hc1 : cutPos σ hσ x (j + 1) ≤ 0 :=
          (cutPos_strictMono σ hσ x).monotone (show j + 1 ≤ 0 by omega) |>.trans (by simp)
        have hlen := hσ.length_pos (x' 0); rw [← evalWord_singleton] at hlen
        rw [show x j = x' 0 by rw [← hj, shift_apply, add_zero]] at hdiff; omega
      · have h1 := (cutPos_strictMono σ hσ x).monotone (show 1 ≤ j by omega)
        have h01 := cutPos_add_one_sub σ hσ x 0
        rw [show (0 : ℤ) + 1 = 1 by rfl, cutPos_zero, sub_zero] at h01
        omega
    by_cases hp0 : (ℓ : ℤ) + cutPos σ hσ x i - (k : ℤ) = 0
    · obtain rfl := cut_zero_of hi hp0
      rw [shift_zero] at hi; rw [cutPos_zero] at hp0; exact ⟨hi, by omega⟩
    · let q : ℕ := ((ℓ : ℤ) + cutPos σ hσ x i - (k : ℤ)).natAbs
      have hqy : shift (q : ℤ) (evalBiInfinite σ hσ x) = evalBiInfinite σ hσ x := by
        rcases Int.natAbs_eq ((ℓ : ℤ) + cutPos σ hσ x i - (k : ℤ)) with he | he
        · rw [← he]; exact hper_y
        · have hneg := congrArg (shift (q : ℤ)) hper_y
          rwa [← shift_add, show ((ℓ : ℤ) + cutPos σ hσ x i - (k : ℤ)) + (q : ℤ) = 0 by omega,
            shift_zero, eq_comm] at hneg
      obtain ⟨p₀, hp₀_pos, hp₀_per⟩ :=
        periodic_of_evalBiInfinite_periodic hσ horb hx (Int.natAbs_pos.mpr hp0) hqy
      have hex : ∃ p : ℕ, 0 < p ∧ shift (p : ℤ) x = x := ⟨p₀, hp₀_pos, hp₀_per⟩
      let p : ℕ := Nat.find hex
      have hp_spec : 0 < p ∧ shift (p : ℤ) x = x := Nat.find_spec hex
      have hp_min : ∀ m : ℕ, 0 < m → shift (m : ℤ) x = x → p ≤ m := fun m hm hper ↦
        Nat.find_min' hex ⟨hm, hper⟩
      let L : ℕ := (evalWord σ (InfiniteWord.biSlice x 0 p)).length
      have hL_pos : 0 < L := List.length_pos_of_ne_nil (hσ.evalWord_ne_nil
        (List.ne_nil_of_length_pos (by rw [InfiniteWord.length_biSlice]; exact hp_spec.1)))
      have hcut_p : cutPos σ hσ x (p : ℤ) = (L : ℤ) := by
        simpa only [zero_add, cutPos_zero, sub_zero] using cutPos_add_nat_sub σ hσ x 0 p
      obtain ⟨c, hc⟩ := dvd_of_minimal_shift_period hL_pos (by
        rw [← hcut_p, ← evalBiInfinite_shift, hp_spec.2])
        ((isShiftPeriodPreserving_iff_minimalPeriod hσ).mp hpp x hx p hp_spec.1 hp_spec.2 hp_min)
        hper_y
      let i' : ℤ := i - c * (p : ℤ)
      have hi' : shift i' x = x' := by
        rw [show i' = -(c * (p : ℤ)) + i by ring, shift_add,
          show -(c * (p : ℤ)) = (-c) * (p : ℤ) by ring, shift_mul_eq_self hp_spec.2, hi]
      have hp0' : (ℓ : ℤ) + cutPos σ hσ x i' - (k : ℤ) = 0 := by
        rw [cutPos_sub_mul_period hσ hp_spec.2, hcut_p]; linarith
      have hi'_zero := cut_zero_of hi' hp0'
      rw [hi'_zero, cutPos_zero] at hp0'
      rw [hi'_zero, shift_zero] at hi'
      exact ⟨hi', by omega⟩

/-- Canonical subdivision alphabet `Σ a : A, Fin (evalWord σ [a]).length`. -/
abbrev SubdivLetter (σ : FreeMonoid A →* FreeMonoid B) : Type _ :=
  Σ a : A, Fin (evalWord σ [a]).length

/-- Canonical subdivision morphism sending `a : A` to `⟨a, 0⟩, ..., ⟨a, |evalWord σ [a]| - 1⟩`. -/
def subdivMorph (σ : FreeMonoid A →* FreeMonoid B) : FreeMonoid A →* FreeMonoid (SubdivLetter σ) :=
  FreeMonoid.lift fun a : A ↦
    FreeMonoid.ofList (List.ofFn fun i : Fin (evalWord σ [a]).length ↦ (⟨a, i⟩ : SubdivLetter σ))

/-- Canonical letter-to-letter projection sending `⟨a, i⟩` to `(evalWord σ [a])[i]`. -/
def letterToLetterMorph (σ : FreeMonoid A →* FreeMonoid B) :
    FreeMonoid (SubdivLetter σ) →* FreeMonoid B :=
  FreeMonoid.lift fun s : SubdivLetter σ ↦ FreeMonoid.of ((evalWord σ [s.1])[s.2])

theorem letterToLetterMorph_comp_subdivMorph (σ : FreeMonoid A →* FreeMonoid B) :
    (letterToLetterMorph σ).comp (subdivMorph σ) = σ := by
  refine FreeMonoid.hom_eq fun a ↦ FreeMonoid.ext_iff.mpr ?_
  have hlift : ∀ l : List (SubdivLetter σ),
      ((letterToLetterMorph σ) (FreeMonoid.ofList l)).toList =
        l.map (fun s ↦ (evalWord σ [s.1])[s.2]) := fun l ↦ by
    induction l with
    | nil => rfl
    | cons s l ih =>
      rw [FreeMonoid.ofList_cons, map_mul, FreeMonoid.toList_mul, ih]
      change ((letterToLetterMorph σ) (FreeMonoid.of s)).toList ++ _ = _
      rw [letterToLetterMorph, FreeMonoid.lift_eval_of, FreeMonoid.toList_of,
        List.singleton_append, List.map_cons]
  simp only [MonoidHom.comp_apply, subdivMorph, FreeMonoid.lift_eval_of]
  rw [hlift, List.map_ofFn]
  have hof : List.ofFn (fun i : Fin (evalWord σ [a]).length ↦ (evalWord σ [a])[i]) =
      evalWord σ [a] := List.ext_getElem (by simp) (by simp)
  change List.ofFn (fun i : Fin (evalWord σ [a]).length ↦ (evalWord σ [a])[i]) = _
  rw [hof, evalWord_singleton]

theorem isNonErasing_subdivMorph (σ : FreeMonoid A →* FreeMonoid B) (hσ : IsNonErasing σ) :
    IsNonErasing (subdivMorph σ) := fun a h ↦ by
  have hlen := congrArg (fun w : FreeMonoid (SubdivLetter σ) ↦ w.toList.length) h
  simp only [subdivMorph, FreeMonoid.lift_eval_of, FreeMonoid.toList_ofList, List.length_ofFn,
    FreeMonoid.toList_one, List.length_nil] at hlen
  have hpos := hσ.length_pos a; rw [← evalWord_singleton] at hpos; omega

theorem isLetterToLetter_letterToLetterMorph (σ : FreeMonoid A →* FreeMonoid B) :
    IsLetterToLetter (letterToLetterMorph σ) := fun s ↦ by
  rw [letterToLetterMorph, FreeMonoid.lift_eval_of, FreeMonoid.toList_of, List.length_singleton]

theorem evalWord_subdivMorph_length (σ : FreeMonoid A →* FreeMonoid B) (a : A) :
    (evalWord (subdivMorph σ) [a]).length = (evalWord σ [a]).length := by
  rw [evalWord_singleton, subdivMorph, FreeMonoid.lift_eval_of,
    FreeMonoid.toList_ofList, List.length_ofFn]

theorem evalWord_subdivMorph_getElem (σ : FreeMonoid A →* FreeMonoid B) (a : A)
    {k : ℕ} (hk : k < (evalWord (subdivMorph σ) [a]).length) :
    (evalWord (subdivMorph σ) [a])[k] =
      ⟨a, ⟨k, by rwa [evalWord_subdivMorph_length] at hk⟩⟩ := by
  have hk' : k < (evalWord σ [a]).length := by rwa [evalWord_subdivMorph_length] at hk
  have hget : (evalWord (subdivMorph σ) [a])[k]? = some (⟨a, ⟨k, hk'⟩⟩ : SubdivLetter σ) := by
    rw [evalWord_singleton, subdivMorph, FreeMonoid.lift_eval_of,
      FreeMonoid.toList_ofList, List.getElem?_ofFn]
    split_ifs; rfl
  rw [List.getElem?_eq_getElem hk] at hget
  exact Option.some.inj hget

theorem isRecognizableIn_subdivMorph {σ : FreeMonoid A →* FreeMonoid B} (hσ : IsNonErasing σ)
    [TopologicalSpace A] (X : Subshift A ℤ) :
    IsRecognizableIn (subdivMorph σ) (isNonErasing_subdivMorph σ hσ) X := by
  let τ := subdivMorph σ; let hτ := isNonErasing_subdivMorph σ hσ
  intro x _ x' _ k ℓ hk hℓ heq
  have h0 := congrFun heq 0
  simp only [shift_apply, add_zero] at h0
  have hx0 := evalBiInfinite_cutPos_add τ hτ x 0 hk
  have hx'0 := evalBiInfinite_cutPos_add τ hτ x' 0 hℓ
  rw [cutPos_zero, zero_add] at hx0 hx'0
  rw [hx0, hx'0, evalWord_subdivMorph_getElem, evalWord_subdivMorph_getElem] at h0
  have hfst : x 0 = x' 0 := congrArg Sigma.fst h0
  have hkl : k = ℓ := congrArg (fun s : SubdivLetter σ ↦ s.2.1) h0
  subst hkl
  have hev : evalBiInfinite τ hτ x = evalBiInfinite τ hτ x' := by
    have h1 := congrArg (shift (-(k : ℤ))) heq
    rw [← shift_add, ← shift_add, add_neg_cancel, shift_zero, shift_zero] at h1
    exact h1
  have hev_cut : ∀ i : ℤ, cutPos τ hτ x i = cutPos τ hτ x' i ∧ x i = x' i := fun i ↦ by
    induction i using Int.induction_on with
    | zero => exact ⟨by simp, hfst⟩
    | succ i ih =>
      have hc1 : cutPos τ hτ x ((i : ℤ) + 1) = cutPos τ hτ x' ((i : ℤ) + 1) := by
        rw [cutPos_add_one, cutPos_add_one, ih.1, evalWord_singleton, evalWord_singleton, ih.2]
      have hx_n1 : x ((i : ℤ) + 1) = x' ((i : ℤ) + 1) := by
        have h1 := evalBiInfinite_cutPos_add τ hτ x ((i : ℤ) + 1)
          (by rw [evalWord_singleton]; exact hτ.length_pos _)
        have h2 := evalBiInfinite_cutPos_add τ hτ x' ((i : ℤ) + 1)
          (by rw [evalWord_singleton]; exact hτ.length_pos _)
        rw [hev, hc1] at h1
        have hopt : some ((evalWord τ [x ((i : ℤ) + 1)])[0]'(
            by rw [evalWord_singleton]; exact hτ.length_pos _)) =
            some ((evalWord τ [x' ((i : ℤ) + 1)])[0]'(
            by rw [evalWord_singleton]; exact hτ.length_pos _)) := by
          rw [← h1, ← h2]
        have hfst' := Option.some.inj hopt
        rw [evalWord_subdivMorph_getElem, evalWord_subdivMorph_getElem] at hfst'
        exact congrArg Sigma.fst hfst'
      exact ⟨hc1, hx_n1⟩
    | pred i ih =>
      let m : ℤ := -(i : ℤ) - 1
      have hm1 : cutPos τ hτ x (m + 1) = cutPos τ hτ x' (m + 1) := by
        simpa only [m, sub_add_cancel] using ih.1
      have ha : ∀ z : ℤ → A, cutPos τ hτ z m +
          (((evalWord τ [z m]).length - 1 : ℕ) : ℤ) = cutPos τ hτ z (m + 1) - 1 := fun z ↦ by
        have hsub := cutPos_add_one_sub τ hτ z m
        have hlen : 0 < (evalWord τ [z m]).length := by
          rw [evalWord_singleton]; exact hτ.length_pos _
        have hcast : (((evalWord τ [z m]).length - 1 : ℕ) : ℤ) =
            ((evalWord τ [z m]).length : ℤ) - 1 := by omega
        linarith
      have hk1 : (evalWord τ [x m]).length - 1 < (evalWord τ [x m]).length := by
        rw [evalWord_singleton]; exact Nat.sub_lt (hτ.length_pos _) Nat.one_pos
      have hk2 : (evalWord τ [x' m]).length - 1 < (evalWord τ [x' m]).length := by
        rw [evalWord_singleton]; exact Nat.sub_lt (hτ.length_pos _) Nat.one_pos
      have h1 := evalBiInfinite_cutPos_add τ hτ x m hk1
      have h2 := evalBiInfinite_cutPos_add τ hτ x' m hk2
      rw [ha x] at h1
      rw [ha x', ← hm1] at h2
      rw [hev] at h1
      have hopt : some ((evalWord τ [x m])[(evalWord τ [x m]).length - 1]'hk1) =
          some ((evalWord τ [x' m])[(evalWord τ [x' m]).length - 1]'hk2) := by
        rw [← h1, ← h2]
      have hfst' := Option.some.inj hopt
      rw [evalWord_subdivMorph_getElem, evalWord_subdivMorph_getElem] at hfst'
      have hxm : x m = x' m := congrArg Sigma.fst hfst'
      have s1 := cutPos_add_one_sub τ hτ x m
      have s2 := cutPos_add_one_sub τ hτ x' m
      rw [hm1, hxm] at s1
      exact ⟨by linarith, hxm⟩
  exact And.intro (funext fun i ↦ (hev_cut i).2) rfl

private lemma evalBiInfinite_letterToLetter_subdiv
    (σ : FreeMonoid A →* FreeMonoid B) (hσ : IsNonErasing σ) (x : ℤ → A) :
    evalBiInfinite (letterToLetterMorph σ)
      (isLetterToLetter_letterToLetterMorph σ).isNonErasing
      (evalBiInfinite (subdivMorph σ) (isNonErasing_subdivMorph σ hσ) x) =
    evalBiInfinite σ hσ x := by
  let π := letterToLetterMorph σ; let hπ := isLetterToLetter_letterToLetterMorph σ
  let τ := subdivMorph σ; let hτ := isNonErasing_subdivMorph σ hσ
  have hcut_τ : ∀ i : ℤ, cutPos τ hτ x i = cutPos σ hσ x i := fun i ↦ by
    induction i using Int.induction_on with
    | zero => simp
    | succ i ih =>
      have h1 := cutPos_add_one_sub τ hτ x (i : ℤ)
      have h2 := cutPos_add_one_sub σ hσ x (i : ℤ)
      rw [evalWord_subdivMorph_length] at h1; linarith
    | pred i ih =>
      have h1 := cutPos_add_one_sub τ hτ x (-(i : ℤ) - 1)
      have h2 := cutPos_add_one_sub σ hσ x (-(i : ℤ) - 1)
      rw [show -(i : ℤ) - 1 + 1 = -(i : ℤ) by omega] at h1 h2
      rw [evalWord_subdivMorph_length] at h1; linarith
  funext j
  have hπ_j : evalBiInfinite π hπ.isNonErasing (evalBiInfinite τ hτ x) j =
      (evalWord σ [(evalBiInfinite τ hτ x j).1])[(evalBiInfinite τ hτ x j).2] := by
    have h1 := evalBiInfinite_of_isLetterToLetter hπ (evalBiInfinite τ hτ x) j
    have hopt : some (evalBiInfinite π hπ.isNonErasing (evalBiInfinite τ hτ x) j) =
        some ((evalWord σ [(evalBiInfinite τ hτ x j).1])[(evalBiInfinite τ hτ x j).2]) := by
      rw [h1, ← List.getElem?_eq_getElem (by rw [evalWord_singleton, hπ]; omega)]
      dsimp only [π, letterToLetterMorph]
      rw [evalWord_singleton, FreeMonoid.lift_eval_of, FreeMonoid.toList_of,
        List.getElem?_cons_zero]
    exact Option.some.inj hopt
  rw [hπ_j]
  set i := cutIndex σ hσ x j
  obtain ⟨hi1, hi2⟩ := cutIndex_spec σ hσ x j
  change cutPos σ hσ x i ≤ j at hi1; change j < cutPos σ hσ x (i + 1) at hi2
  let k : ℕ := (j - cutPos σ hσ x i).toNat
  have hk_lt : k < (evalWord σ [x i]).length := by
    have := cutPos_add_one_sub σ hσ x i; omega
  have hj_eq : j = cutPos σ hσ x i + (k : ℤ) := by omega
  have hτ_val : evalBiInfinite τ hτ x j = ⟨x i, ⟨k, hk_lt⟩⟩ := by
    conv_lhs => rw [hj_eq, ← hcut_τ i]
    rw [evalBiInfinite_cutPos_add τ hτ x i (by rwa [evalWord_subdivMorph_length]),
      evalWord_subdivMorph_getElem]
  have hopt : (evalWord σ [(evalBiInfinite τ hτ x j).1])[(evalBiInfinite τ hτ x j).2.1]? =
      (evalWord σ [x i])[k]? := by rw [hτ_val]
  rw [List.getElem?_eq_getElem (evalBiInfinite τ hτ x j).2.2,
    List.getElem?_eq_getElem hk_lt] at hopt
  have hval : (evalWord σ [(evalBiInfinite τ hτ x j).1])[(evalBiInfinite τ hτ x j).2] =
      (evalWord σ [x i])[k] := Option.some.inj hopt
  rw [hval]
  conv_rhs => rw [hj_eq]
  exact (evalBiInfinite_cutPos_add σ hσ x i hk_lt).symm

theorem isRecognizableIn_iff_exists_isRepetitionBound
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {σ : FreeMonoid A →* FreeMonoid B} (hσ : IsNonErasing σ) {X : Subshift A ℤ} :
    IsRecognizableIn σ hσ X ↔
      ∃ r : ℕ, IsRepetitionBound (letterToLetterMorph σ) (imageSubshift (subdivMorph σ) X) r := by
  let π := letterToLetterMorph σ; let hπ := isLetterToLetter_letterToLetterMorph σ
  let τ := subdivMorph σ; let hτ := isNonErasing_subdivMorph σ hσ
  let Z := imageSubshift τ X
  have hinj_iff : IsRecognizableIn σ hσ X ↔
      Set.InjOn (evalBiInfinite π hπ.isNonErasing) (Z : Set (ℤ → SubdivLetter σ)) := by
    refine ⟨fun hrec z hz z' hz' heq ↦ ?_, fun hinj x hx x' hx' k ℓ hk hℓ heq ↦ ?_⟩
    · rw [SetLike.mem_coe, mem_imageSubshift_iff τ hτ X] at hz hz'
      obtain ⟨x, hx, k, hk, rfl⟩ := hz; obtain ⟨x', hx', ℓ, hℓ, rfl⟩ := hz'
      rw [evalBiInfinite_shift, evalBiInfinite_shift, cutPos_of_isLetterToLetter hπ,
        cutPos_of_isLetterToLetter hπ, evalBiInfinite_letterToLetter_subdiv σ hσ,
        evalBiInfinite_letterToLetter_subdiv σ hσ] at heq
      rw [evalWord_subdivMorph_length] at hk hℓ
      obtain ⟨hxx', hkl⟩ := hrec x hx x' hx' k ℓ hk hℓ heq
      rw [hxx', hkl]
    · have hev_eq : evalBiInfinite π hπ.isNonErasing (shift (k : ℤ) (evalBiInfinite τ hτ x)) =
          evalBiInfinite π hπ.isNonErasing (shift (ℓ : ℤ) (evalBiInfinite τ hτ x')) := by
        rw [evalBiInfinite_shift, evalBiInfinite_shift, cutPos_of_isLetterToLetter hπ,
          cutPos_of_isLetterToLetter hπ, evalBiInfinite_letterToLetter_subdiv σ hσ,
          evalBiInfinite_letterToLetter_subdiv σ hσ]
        exact heq
      have hzeq := hinj (Z.mapsTo _ (evalBiInfinite_mem_imageSubshift τ hτ hx))
        (Z.mapsTo _ (evalBiInfinite_mem_imageSubshift τ hτ hx')) hev_eq
      rw [← evalWord_subdivMorph_length σ (x 0)] at hk
      rw [← evalWord_subdivMorph_length σ (x' 0)] at hℓ
      exact isRecognizableIn_subdivMorph hσ X x hx x' hx' k ℓ hk hℓ hzeq
  rw [hinj_iff]
  have hev_slice : ∀ (w : ℤ → SubdivLetter σ) (i : ℤ) (n : ℕ),
      evalWord π (InfiniteWord.biSlice w i n) =
      InfiniteWord.biSlice (evalBiInfinite π hπ.isNonErasing w) i n := fun w i n ↦ by
    obtain ⟨f, hf⟩ := hπ.exists_map
    have hev_map : ∀ u : List (SubdivLetter σ), evalWord π u = u.map f := fun u ↦ by
      induction u with
      | nil => simp
      | cons a u ih =>
        rw [evalWord_cons, ih]
        change evalWord (letterToLetterMorph σ) [a] ++ List.map f u = _
        rw [evalWord_singleton, hf, FreeMonoid.map_of, FreeMonoid.toList_of,
          List.singleton_append, List.map_cons]
    refine List.ext_getElem
      (by rw [hπ.length_evalWord, InfiniteWord.length_biSlice, InfiniteWord.length_biSlice])
      fun t ht _ ↦ ?_
    rw [hπ.length_evalWord, InfiniteWord.length_biSlice] at ht
    have hpt := evalBiInfinite_of_isLetterToLetter hπ w (i + (t : ℤ))
    have hpt_f : (evalWord π [w (i + (t : ℤ))])[0]'(by
        rw [evalWord_singleton, hπ]; omega) = f (w (i + (t : ℤ))) := by
      simp [hev_map]
    rw [hpt_f] at hpt
    simp only [hev_map, List.getElem_map, InfiniteWord.getElem_biSlice]
    exact hpt.symm
  refine ⟨fun hinj ↦ ?_, fun ⟨r, hr⟩ z hz z' hz' heq ↦ ?_⟩
  · let _ : TopologicalSpace B := ⊥
    have _ : DiscreteTopology B := ⟨rfl⟩
    let C : ℕ → Set (Z × Z) := fun r ↦
      {p | (∀ i ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
        evalBiInfinite π hπ.isNonErasing p.1.1 i =
          evalBiInfinite π hπ.isNonErasing p.2.1 i) ∧ p.1.1 0 ≠ p.2.1 0}
    have hC_closed : ∀ r : ℕ, IsClosed (C r) := fun r ↦ by
      have h1 : IsClosed {p : Z × Z | ∀ i ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
          evalBiInfinite π hπ.isNonErasing p.1.1 i =
            evalBiInfinite π hπ.isNonErasing p.2.1 i} := by
        have hset : {p : Z × Z | ∀ i ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
            evalBiInfinite π hπ.isNonErasing p.1.1 i =
              evalBiInfinite π hπ.isNonErasing p.2.1 i} =
            ⋂ i ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
              {p : Z × Z | evalBiInfinite π hπ.isNonErasing p.1.1 i =
                evalBiInfinite π hπ.isNonErasing p.2.1 i} := by
          ext p; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        rw [hset]
        refine isClosed_biInter fun i _ ↦ isClosed_eq
          ((continuous_apply i).comp ((continuous_evalBiInfinite π hπ.isNonErasing).comp
            (continuous_subtype_val.comp continuous_fst)))
          ((continuous_apply i).comp ((continuous_evalBiInfinite π hπ.isNonErasing).comp
            (continuous_subtype_val.comp continuous_snd)))
      have h2 : IsClosed {p : Z × Z | p.1.1 0 ≠ p.2.1 0} := by
        have hopen : IsOpen ((fun p : Z × Z ↦ (p.1.1 0, p.2.1 0)) ⁻¹'
            {q : SubdivLetter σ × SubdivLetter σ | q.1 = q.2}) :=
          (isOpen_discrete _).preimage
            (((continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst)).prodMk
              ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)))
        exact hopen.isClosed_compl
      exact h1.inter h2
    have hC_anti : Antitone C := fun r₁ r₂ hle p ⟨hp1, hp2⟩ ↦
      ⟨fun i hi ↦ hp1 i (Finset.Icc_subset_Icc (by omega) (by omega) hi), hp2⟩
    have hC_empty_inter : ⋂ r : ℕ, C r = ∅ := by
      ext p
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
      intro hp
      have hev_p : evalBiInfinite π hπ.isNonErasing p.1.1 =
          evalBiInfinite π hπ.isNonErasing p.2.1 := funext fun i ↦
        (hp i.natAbs).1 i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      exact (hp 0).2 (congrFun (hinj p.1.2 p.2.2 hev_p) 0)
    have h_exists_empty : ∃ r : ℕ, C r = ∅ := by
      by_contra! hne
      obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        C (fun r ↦ hC_anti (Nat.le_succ r)) hne (hC_closed 0).isCompact hC_closed
      rw [hC_empty_inter] at hp; exact hp
    obtain ⟨r, hr_empty⟩ := h_exists_empty
    refine ⟨r, fun w w' hw hw' hev ↦ ?_⟩
    have hlen_eq : w.length = w'.length := by
      rw [← hπ.length_evalWord w, ← hπ.length_evalWord w', hev]
    by_cases hshort : w.length ≤ 2 * r
    · rw [(chop_eq_nil_iff w r).mpr hshort, (chop_eq_nil_iff w' r).mpr (hlen_eq ▸ hshort)]
    · refine List.ext_getElem (by simp [length_chop, hlen_eq]) fun k hk _ ↦ ?_
      rw [length_chop] at hk
      rw [getElem_chop w r (by rw [length_chop]; exact hk),
        getElem_chop w' r (by rw [length_chop, ← hlen_eq]; exact hk)]
      obtain ⟨z, hz, hzw⟩ := Subshift.mem_biLanguage_iff_zero.mp hw
      obtain ⟨z', hz', hzw'⟩ := Subshift.mem_biLanguage_iff_zero.mp hw'
      let z₁ := shift (r + k : ℤ) z; let z₂ := shift (r + k : ℤ) z'
      have hev_full : InfiniteWord.biSlice (evalBiInfinite π hπ.isNonErasing z) 0 w.length =
          InfiniteWord.biSlice (evalBiInfinite π hπ.isNonErasing z') 0 w'.length := by
        rw [← hev_slice, ← hev_slice, hzw, hzw', hev]
      have hev_on : ∀ i ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
          evalBiInfinite π hπ.isNonErasing z₁ i = evalBiInfinite π hπ.isNonErasing z₂ i := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        let t : ℕ := ((r + k : ℤ) + i).toNat
        have hget := congrArg (·[t]?) hev_full
        rw [List.getElem?_eq_getElem (by rw [InfiniteWord.length_biSlice]; omega),
          List.getElem?_eq_getElem (by rw [InfiniteWord.length_biSlice]; omega),
          InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice] at hget
        have hval := Option.some.inj hget
        have ht_eq : (t : ℤ) = (r + k : ℤ) + i := Int.toNat_of_nonneg (by omega)
        rw [ht_eq] at hval
        have hc1 : cutPos π hπ.isNonErasing z ((r + k : ℤ)) = r + k :=
          cutPos_of_isLetterToLetter hπ z _
        have hc2 : cutPos π hπ.isNonErasing z' ((r + k : ℤ)) = r + k :=
          cutPos_of_isLetterToLetter hπ z' _
        rw [evalBiInfinite_shift, evalBiInfinite_shift, hc1, hc2, shift_apply, shift_apply]
        rw [zero_add] at hval
        exact hval
      have hnot : (⟨z₁, Z.mapsTo _ hz⟩, ⟨z₂, Z.mapsTo _ hz'⟩) ∉ C r := by rw [hr_empty]; simp
      have hz0 : z₁ 0 = z₂ 0 := by by_contra hne; exact hnot ⟨hev_on, hne⟩
      have hw1 : z₁ 0 = w[r + k] := by
        have hget := congrArg (·[r + k]?) hzw
        rw [List.getElem?_eq_getElem (by rw [InfiniteWord.length_biSlice]; omega),
          List.getElem?_eq_getElem (by omega), InfiniteWord.getElem_biSlice] at hget
        simpa only [z₁, shift_apply, zero_add, add_zero, Nat.cast_add] using Option.some.inj hget
      have hw2 : z₂ 0 = w'[r + k] := by
        have hget := congrArg (·[r + k]?) hzw'
        rw [List.getElem?_eq_getElem (by rw [InfiniteWord.length_biSlice]; omega),
          List.getElem?_eq_getElem (by omega), InfiniteWord.getElem_biSlice] at hget
        simpa only [z₂, shift_apply, zero_add, add_zero, Nat.cast_add] using Option.some.inj hget
      rw [← hw1, ← hw2, hz0]
  · funext i
    have hw : InfiniteWord.biSlice z (i - (r : ℤ)) (r + 1 + r) ∈ Z.biLanguage :=
      ⟨z, hz, i - (r : ℤ), by rw [InfiniteWord.length_biSlice]⟩
    have hw' : InfiniteWord.biSlice z' (i - (r : ℤ)) (r + 1 + r) ∈ Z.biLanguage :=
      ⟨z', hz', i - (r : ℤ), by rw [InfiniteWord.length_biSlice]⟩
    have hchop := hr _ _ hw hw' (by rw [hev_slice z, hev_slice z', heq])
    rw [chop_biSlice, chop_biSlice, InfiniteWord.biSlice_one, InfiniteWord.biSlice_one] at hchop
    exact List.singleton_inj.mp hchop

end Recognizability

end SymbolicDynamics.FullShift
