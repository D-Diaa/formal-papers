module

public import PaperLib.Algebra.Homology.RatParityComplex.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Floor
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shifted-Column Morse--Bott Complexes, Extremal Degrees, Unbounded Tails, and Parameter Recovery

Develops the algebraic Morse--Bott shifted-column theory on top of `RatParityComplex`:
- `RatParityComplex.ShiftedColumnComplex`: $(\mathbb{Q} \times \mathbb{Z}/2)$-graded direct sum of
  shifted copies of a bounded base graded vector space `base j` (`0 ≤ j ≤ 2n - 2`) with a
  strictly filtration-lowering differential.
- Extremal degree theorems (`support_min_of_pos`, `support_max_of_neg`,
  `support_and_infinite_of_zero`, `finite_and_unit_interval_bound_of_ne_zero`).
- Column signed-Euler identity (`column_signedEuler`) and linear signed-Euler unbounded-tail
  theorems (`not_bddAbove_support_of_pos`, `not_bddBelow_support_of_neg`).
- Shift-parameter recovery (`eq_param_of_gradedEquiv`).

## Main declarations

- `RatParityComplex.shiftedDeg`, `RatParityComplex.shiftedParity`, `RatParityComplex.ShiftedIdx`,
  `RatParityComplex.ShiftedColumnComplex`,
  `RatParityComplex.ShiftedColumnComplex.toRatParityComplex`,
  `RatParityComplex.ShiftedColumnComplex.baseEuler`,
  `RatParityComplex.ShiftedColumnComplex.column_signedEuler`.
- `RatParityComplex.ShiftedColumnComplex.support_min_of_pos`,
  `RatParityComplex.ShiftedColumnComplex.support_max_of_neg`,
  `RatParityComplex.ShiftedColumnComplex.support_and_infinite_of_zero`,
  `RatParityComplex.ShiftedColumnComplex.finite_and_unit_interval_bound_of_ne_zero`.
- `RatParityComplex.ShiftedColumnComplex.not_bddAbove_support_of_pos`,
  `RatParityComplex.ShiftedColumnComplex.not_bddBelow_support_of_neg`,
  `RatParityComplex.ShiftedColumnComplex.eq_param_of_gradedEquiv`.
-/

@[expose] public section

open scoped DirectSum

universe uK uV uW

namespace RatParityComplex

/-! ### 1. Shifted-column Morse--Bott complexes, extremal degrees, tails, and recovery of `R` -/

section ShiftedColumn

private lemma zmod2_ne_add_one (ε : ZMod 2) : ε ≠ ε + 1 := fun h ↦ by
  have h' := congrArg (· - ε) h
  simp at h'

private lemma zmod2_eq_zero_or_one (ε : ZMod 2) : ε = 0 ∨ ε = 1 := by
  fin_cases ε
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The rational degree `2 * p * R - (n - 1) + j` in column `p : ℕ+` and base degree `j : ℕ`. -/
def shiftedDeg (n : ℕ) (R : ℚ) (p : ℕ+) (j : ℕ) : ℚ :=
  2 * (p : ℚ) * R - ((n : ℚ) - 1) + (j : ℚ)

/-- Definitional expansion of `shiftedDeg`. -/
theorem shiftedDeg_def (n : ℕ) (R : ℚ) (p : ℕ+) (j : ℕ) :
    shiftedDeg n R p j = 2 * (p : ℚ) * R - ((n : ℚ) - 1) + (j : ℚ) := rfl

/-- The parity `((j + (n - 1) : ℕ) : ZMod 2)` of a generator in base degree `j : ℕ`. -/
def shiftedParity (n j : ℕ) : ZMod 2 := ((j + (n - 1) : ℕ) : ZMod 2)

/-- Definitional expansion of `shiftedParity`. -/
theorem shiftedParity_def (n j : ℕ) : shiftedParity n j = ((j + (n - 1) : ℕ) : ZMod 2) := rfl

/-- The index subtype of pairs `(p, j) : ℕ+ × Fin (2 * n - 1)` contributing to `(k, ε)`. -/
abbrev ShiftedIdx (n : ℕ) (R : ℚ) (k : ℚ) (ε : ZMod 2) : Type :=
  {idx : ℕ+ × Fin (2 * n - 1) //
    shiftedDeg n R idx.1 idx.2.1 = k ∧ shiftedParity n idx.2.1 = ε}

/-- A shifted-column Morse--Bott algebraic complex over a field `K` with ambient dimension `n`
and shift parameter `R : ℚ`. -/
structure ShiftedColumnComplex (K : Type uK) [Field K] (n : ℕ) (R : ℚ) where
  /-- The base graded vector spaces `base j` (representing `H_j(D; K)` for `j ≤ 2n - 2`). -/
  base : ℕ → Type uV
  /-- Additive abelian group structure on each `base j`. -/
  addCommGroup : ∀ j, AddCommGroup (base j)
  /-- `K`-vector space structure on each `base j`. -/
  module : ∀ j, Module K (base j)
  /-- Finite-dimensionality of `base j` for `j ≤ 2 * (n - 1)`. -/
  finite : ∀ j, j ≤ 2 * (n - 1) → Module.Finite K (base j)
  /-- Vanishing of `base j` above degree `2 * (n - 1)`. -/
  vanish : ∀ j, 2 * (n - 1) < j → Subsingleton (base j)
  /-- The differential on the `(k, ε)` graded direct sum. -/
  d : ∀ k ε,
    (⨁ idx : ShiftedIdx n R k ε, base idx.1.2.1) →ₗ[K]
      (⨁ idx : ShiftedIdx n R (k - 1) (ε + 1), base idx.1.2.1)
  /-- Square-zero law for the differential. -/
  d_comp_d : ∀ k ε x, d (k - 1) (ε + 1) (d k ε x) = 0
  /-- Strict filtration-lowering property: components landing at column `q ≥ p` vanish. -/
  d_strictlyLowering :
    ∀ k ε (idx : ShiftedIdx n R k ε) (idx' : ShiftedIdx n R (k - 1) (ε + 1))
      (x : base idx.1.2.1), idx.1.1 ≤ idx'.1.1 →
        d k ε (DirectSum.lof K _ (fun a : ShiftedIdx n R k ε ↦ base a.1.2.1) idx x) idx' = 0

attribute [instance] ShiftedColumnComplex.addCommGroup ShiftedColumnComplex.module

namespace ShiftedColumnComplex

variable {K : Type uK} [Field K] {n : ℕ} {R : ℚ}

/-- The underlying `(ℚ × ZMod 2)`-graded chain complex of a `ShiftedColumnComplex`. -/
def toRatParityComplex (C : ShiftedColumnComplex.{uK, uV} K n R) :
    RatParityComplex.{uK, uV} K where
  space k ε := ⨁ idx : ShiftedIdx n R k ε, C.base idx.1.2.1
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  d := C.d
  d_comp_d := C.d_comp_d

/-- Definitional expansion of `toRatParityComplex.space`. -/
@[simp]
theorem toRatParityComplex_space (C : ShiftedColumnComplex.{uK, uV} K n R) (k : ℚ) (ε : ZMod 2) :
    C.toRatParityComplex.space k ε = (⨁ idx : ShiftedIdx n R k ε, C.base idx.1.2.1) := rfl

/-- The alternating Euler characteristic `∑_{j < 2n - 1} (-1)^j * dim_K (base j)` of the base. -/
noncomputable def baseEuler (C : ShiftedColumnComplex.{uK, uV} K n R) : ℤ :=
  ∑ j ∈ Finset.range (2 * n - 1), (-1 : ℤ) ^ j * (Module.finrank K (C.base j) : ℤ)

/-- Definitional expansion of `baseEuler`. -/
theorem baseEuler_def (C : ShiftedColumnComplex.{uK, uV} K n R) :
    C.baseEuler =
      ∑ j ∈ Finset.range (2 * n - 1), (-1 : ℤ) ^ j * (Module.finrank K (C.base j) : ℤ) := rfl

private lemma finite_base_of_fin (C : ShiftedColumnComplex.{uK, uV} K n R) (hn : 2 ≤ n)
    (j : Fin (2 * n - 1)) : Module.Finite K (C.base j.1) := C.finite j.1 (by omega)

private lemma fin_le_two_mul_sub_one (hn : 2 ≤ n) (j : Fin (2 * n - 1)) :
    (j.1 : ℚ) ≤ 2 * ((n : ℚ) - 1) := by
  have hj : j.1 ≤ 2 * n - 2 := by omega
  have hcast : ((2 * n - 2 : ℕ) : ℚ) = 2 * ((n : ℚ) - 1) := by
    rw [Nat.cast_sub (by omega : 2 ≤ 2 * n)]; push_cast; ring
  rw [← hcast]; exact_mod_cast hj

private lemma d_eq_zero_of_all_ge (C : ShiftedColumnComplex.{uK, uV} K n R) {k : ℚ} {ε : ZMod 2}
    (h : ∀ (idx : ShiftedIdx n R k ε) (idx' : ShiftedIdx n R (k - 1) (ε + 1)),
      idx.1.1 ≤ idx'.1.1) : C.toRatParityComplex.d k ε = 0 := by
  classical
  apply DirectSum.linearMap_ext; intro idx; ext x
  refine DirectSum.ext_component K fun idx' ↦ ?_
  change C.d k ε (DirectSum.lof K _ _ idx x) idx' = 0
  exact C.d_strictlyLowering k ε idx idx' x (h idx idx')

private lemma dIn_eq_zero_of_all_ge (C : ShiftedColumnComplex.{uK, uV} K n R) {k : ℚ} {ε : ZMod 2}
    (h : ∀ (idx : ShiftedIdx n R (k + 1) (ε + 1)) (idx' : ShiftedIdx n R k ε),
      idx.1.1 ≤ idx'.1.1) : C.toRatParityComplex.dIn k ε = 0 := by
  have hd : C.toRatParityComplex.d (k + 1) (ε + 1) = 0 :=
    d_eq_zero_of_all_ge C fun idx idx' ↦
      h idx ⟨idx'.1, idx'.2.1.trans (by ring), idx'.2.2.trans (zmod2_add_one_add_one ε)⟩
  rw [dIn_def, hd, LinearMap.comp_zero]

private lemma subsingleton_space_of_isEmpty (C : ShiftedColumnComplex.{uK, uV} K n R)
    {k : ℚ} {ε : ZMod 2} (h : IsEmpty (ShiftedIdx n R k ε)) :
    Subsingleton (C.toRatParityComplex.space k ε) :=
  ⟨fun _ _ ↦ DirectSum.ext_component K fun idx ↦ (h.false idx).elim⟩

private lemma nontrivial_space_of_idx (C : ShiftedColumnComplex.{uK, uV} K n R) {k : ℚ} {ε : ZMod 2}
    (idx : ShiftedIdx n R k ε) [Nontrivial (C.base idx.1.2.1)] :
    Nontrivial (C.toRatParityComplex.space k ε) := by
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : C.base idx.1.2.1)
  change Nontrivial (⨁ a : ShiftedIdx n R k ε, C.base a.1.2.1)
  refine ⟨⟨DirectSum.lof K _ (fun a : ShiftedIdx n R k ε ↦ C.base a.1.2.1) idx v, 0,
    fun h ↦ hv ?_⟩⟩
  have hcomp :=
    congrArg (DirectSum.component K _ (fun a : ShiftedIdx n R k ε ↦ C.base a.1.2.1) idx) h
  simpa using hcomp

private lemma support_ge_of_pos (C : ShiftedColumnComplex.{uK, uV} K n R) (hR : 0 < R) :
    ∀ k ∈ C.toRatParityComplex.support, 2 * R - ((n : ℚ) - 1) ≤ k := by
  intro k hk; by_contra hlt; push Not at hlt
  refine C.toRatParityComplex.not_mem_support_of_subsingleton k (fun ε ↦
    subsingleton_space_of_isEmpty C ⟨fun idx ↦ by
      have hdeg := idx.2.1; rw [shiftedDeg_def] at hdeg
      have hp : (1 : ℚ) ≤ (idx.1.1 : ℚ) := by exact_mod_cast idx.1.1.pos
      have hj : (0 : ℚ) ≤ (idx.1.2.1 : ℚ) := Nat.cast_nonneg _
      nlinarith⟩) hk

private lemma support_le_of_neg (C : ShiftedColumnComplex.{uK, uV} K n R)
    (hn : 2 ≤ n) (hR : R < 0) :
    ∀ k ∈ C.toRatParityComplex.support, k ≤ 2 * R + ((n : ℚ) - 1) := by
  intro k hk; by_contra hgt; push Not at hgt
  refine C.toRatParityComplex.not_mem_support_of_subsingleton k (fun ε ↦
    subsingleton_space_of_isEmpty C ⟨fun idx ↦ by
      have hdeg := idx.2.1; rw [shiftedDeg_def] at hdeg
      have hp : (1 : ℚ) ≤ (idx.1.1 : ℚ) := by exact_mod_cast idx.1.1.pos
      have hj := fin_le_two_mul_sub_one hn idx.1.2
      nlinarith⟩) hk

/-- **Extremal degree theorem for `R > 0`**: assuming `n ≥ 2` and `Nontrivial (C.base 0)`, the
minimum of the rational support of `C.toRatParityComplex` is `2 * R - (n - 1)`. -/
theorem support_min_of_pos (C : ShiftedColumnComplex.{uK, uV} K n R)
    (hn : 2 ≤ n) (hR : 0 < R) [Nontrivial (C.base 0)] :
    2 * R - ((n : ℚ) - 1) ∈ C.toRatParityComplex.support ∧
      ∀ k ∈ C.toRatParityComplex.support, 2 * R - ((n : ℚ) - 1) ≤ k := by
  set b : ℚ := 2 * R - ((n : ℚ) - 1)
  refine ⟨?_, support_ge_of_pos C hR⟩
  let ε₀ : ZMod 2 := shiftedParity n 0
  have hdOut : C.toRatParityComplex.d b ε₀ = 0 := by
    have : Subsingleton (C.toRatParityComplex.space (b - 1) (ε₀ + 1)) :=
      subsingleton_space_of_isEmpty C ⟨fun idx ↦ by
        have hdeg := idx.2.1; rw [shiftedDeg_def] at hdeg
        have hp : (1 : ℚ) ≤ (idx.1.1 : ℚ) := by exact_mod_cast idx.1.1.pos
        have hj : (0 : ℚ) ≤ (idx.1.2.1 : ℚ) := Nat.cast_nonneg _
        nlinarith⟩
    exact Subsingleton.elim _ _
  have hdIn : C.toRatParityComplex.dIn b ε₀ = 0 := by
    apply dIn_eq_zero_of_all_ge; intro idx idx'
    by_contra hlt; push Not at hlt
    have hp1 : (2 : ℚ) ≤ (idx.1.1 : ℚ) := by
      have : (idx'.1.1 : ℕ) < (idx.1.1 : ℕ) := hlt; have := idx'.1.1.pos
      exact_mod_cast (show 2 ≤ (idx.1.1 : ℕ) by omega)
    have hdeg := idx.2.1; rw [shiftedDeg_def] at hdeg
    have hj0 : idx.1.2.1 = 0 := by
      have : (idx.1.2.1 : ℕ) < 1 := by exact_mod_cast (show (idx.1.2.1 : ℚ) < 1 by nlinarith)
      omega
    have hpar := idx.2.2; rw [hj0] at hpar; exact zmod2_ne_add_one ε₀ hpar
  let eH := C.toRatParityComplex.homologyEquivSpaceOfZero b ε₀ hdOut hdIn
  let idx₀ : ShiftedIdx n R b ε₀ := ⟨(1, ⟨0, by omega⟩), by simp [shiftedDeg_def, b], rfl⟩
  exact ⟨ε₀, eH.toEquiv.nontrivial_congr.mpr (nontrivial_space_of_idx C idx₀)⟩

/-- **Extremal degree theorem for `R < 0`**: assuming `n ≥ 2` and `Nontrivial (C.base (2 * n - 2))`,
the maximum of the rational support of `C.toRatParityComplex` is `2 * R + (n - 1)`. -/
theorem support_max_of_neg (C : ShiftedColumnComplex.{uK, uV} K n R)
    (hn : 2 ≤ n) (hR : R < 0) [Nontrivial (C.base (2 * n - 2))] :
    2 * R + ((n : ℚ) - 1) ∈ C.toRatParityComplex.support ∧
      ∀ k ∈ C.toRatParityComplex.support, k ≤ 2 * R + ((n : ℚ) - 1) := by
  set c : ℚ := 2 * R + ((n : ℚ) - 1)
  refine ⟨?_, support_le_of_neg C hn hR⟩
  let ε₁ : ZMod 2 := shiftedParity n (2 * n - 2)
  have hdIn : C.toRatParityComplex.dIn c ε₁ = 0 := by
    have : Subsingleton (C.toRatParityComplex.space (c + 1) (ε₁ + 1)) :=
      subsingleton_space_of_isEmpty C ⟨fun idx ↦ by
        have hdeg := idx.2.1; rw [shiftedDeg_def] at hdeg
        have hp : (1 : ℚ) ≤ (idx.1.1 : ℚ) := by exact_mod_cast idx.1.1.pos
        have hj := fin_le_two_mul_sub_one hn idx.1.2; nlinarith⟩
    exact Subsingleton.elim _ _
  have hdOut : C.toRatParityComplex.d c ε₁ = 0 := by
    apply d_eq_zero_of_all_ge; intro idx idx'
    have hdeg := idx.2.1; rw [shiftedDeg_def] at hdeg
    have hj := fin_le_two_mul_sub_one hn idx.1.2
    have hle : (idx.1.1 : ℕ) ≤ 1 := by exact_mod_cast (show (idx.1.1 : ℚ) ≤ 1 by nlinarith)
    have hp1 : (idx.1.1 : ℕ) = 1 := by have := idx.1.1.pos; omega
    change (idx.1.1 : ℕ) ≤ (idx'.1.1 : ℕ); rw [hp1]; exact idx'.1.1.pos
  let eH := C.toRatParityComplex.homologyEquivSpaceOfZero c ε₁ hdOut hdIn
  let idx₁ : ShiftedIdx n R c ε₁ :=
    ⟨(1, ⟨2 * n - 2, by omega⟩), by
      rw [shiftedDeg_def, Nat.cast_sub (by omega : 2 ≤ 2 * n)]; push_cast; ring, rfl⟩
  exact ⟨ε₁, eH.toEquiv.nontrivial_congr.mpr (nontrivial_space_of_idx C idx₁)⟩

/-- **Extremal degree theorem for `R = 0`**: assuming `n ≥ 2`, `Nontrivial (C.base 0)`, and
`Subsingleton (C.base 1)`, the support lies in `[-(n - 1), n - 1]` and the homology at
`(-(n - 1), (n - 1 : ZMod 2))` is infinite-dimensional. -/
theorem support_and_infinite_of_zero (C : ShiftedColumnComplex.{uK, uV} K n 0)
    (hn : 2 ≤ n) [Nontrivial (C.base 0)] [Subsingleton (C.base 1)] :
    (∀ k ∈ C.toRatParityComplex.support, -((n : ℚ) - 1) ≤ k ∧ k ≤ ((n : ℚ) - 1)) ∧
      ¬ Module.Finite K
        (C.toRatParityComplex.homology (-((n : ℚ) - 1)) ((n - 1 : ℕ) : ZMod 2)) := by
  have hbound : ∀ k ∈ C.toRatParityComplex.support, -((n : ℚ) - 1) ≤ k ∧ k ≤ ((n : ℚ) - 1) := by
    intro k hk; by_contra hnot
    refine C.toRatParityComplex.not_mem_support_of_subsingleton k (fun ε ↦
      subsingleton_space_of_isEmpty C ⟨fun idx ↦ hnot <| by
        have hdeg := idx.2.1; rw [shiftedDeg_def] at hdeg
        have hj0 : (0 : ℚ) ≤ (idx.1.2.1 : ℚ) := Nat.cast_nonneg _
        have hj1 := fin_le_two_mul_sub_one hn idx.1.2
        constructor <;> linarith⟩) hk
  refine ⟨hbound, ?_⟩
  set k₀ : ℚ := -((n : ℚ) - 1); set ε₀ : ZMod 2 := ((n - 1 : ℕ) : ZMod 2)
  have hdOut : C.toRatParityComplex.d k₀ ε₀ = 0 := by
    have : Subsingleton (C.toRatParityComplex.space (k₀ - 1) (ε₀ + 1)) :=
      subsingleton_space_of_isEmpty C ⟨fun idx ↦ by
        have hdeg := idx.2.1; rw [shiftedDeg_def] at hdeg
        have hj0 : (0 : ℚ) ≤ (idx.1.2.1 : ℚ) := Nat.cast_nonneg _; linarith⟩
    exact Subsingleton.elim _ _
  have hdIn : C.toRatParityComplex.dIn k₀ ε₀ = 0 := by
    have : Subsingleton (C.toRatParityComplex.space (k₀ + 1) (ε₀ + 1)) :=
      ⟨fun _ _ ↦ DirectSum.ext_component K fun idx ↦ by
        have hdeg := idx.2.1; rw [shiftedDeg_def] at hdeg
        have hj1 : idx.1.2.1 = 1 := by exact_mod_cast (show (idx.1.2.1 : ℚ) = 1 by linarith)
        have : Subsingleton (C.base idx.1.2.1) := by rw [hj1]; infer_instance
        exact Subsingleton.elim _ _⟩
    exact Subsingleton.elim _ _
  let eH := C.toRatParityComplex.homologyEquivSpaceOfZero k₀ ε₀ hdOut hdIn
  intro hfin
  have hfinSpace : Module.Finite K (⨁ a : ShiftedIdx n 0 k₀ ε₀, C.base a.1.2.1) :=
    Module.Finite.equiv eH
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : C.base 0)
  let mkIdx : ℕ+ → ShiftedIdx n 0 k₀ ε₀ := fun p ↦
    ⟨(p, ⟨0, by omega⟩), by simp [shiftedDeg_def, k₀], by simp [shiftedParity_def, ε₀]⟩
  let f : ℕ+ → ⨁ a : ShiftedIdx n 0 k₀ ε₀, C.base a.1.2.1 := fun p ↦
    DirectSum.lof K _ (fun a : ShiftedIdx n 0 k₀ ε₀ ↦ C.base a.1.2.1) (mkIdx p) v
  have hli : LinearIndependent K f := by
    rw [linearIndependent_iff']; intro s g hsum p hp
    have hcomp := congrArg
      (DirectSum.component K _ (fun a : ShiftedIdx n 0 k₀ ε₀ ↦ C.base a.1.2.1) (mkIdx p)) hsum
    rw [map_sum, map_zero] at hcomp
    have hterm : ∀ q ∈ s, DirectSum.component K _
        (fun a : ShiftedIdx n 0 k₀ ε₀ ↦ C.base a.1.2.1) (mkIdx p) (g q • f q) =
        if q = p then g p • v else 0 := by
      intro q _; rw [map_smul]
      by_cases hqp : q = p
      · subst hqp; simp [f]
      · have hne : mkIdx q ≠ mkIdx p := fun h ↦ hqp (congrArg (fun a ↦ a.1.1) h)
        simp only [f, hqp, ↓reduceIte]; rw [DirectSum.component.of]; simp [hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s p] at hcomp
    simp only [hp, ↓reduceIte] at hcomp
    exact (smul_eq_zero.mp hcomp).resolve_right hv
  have := hli.finite
  exact not_finite ℕ+

private lemma card_pnat_in_interval_le (R : ℚ) (hR : R ≠ 0) (w : ℚ) :
    ∃ N : ℕ, ∀ t : ℚ,
      ∃ s : Finset ℕ+, s.card ≤ N ∧
        ∀ p : ℕ+, t ≤ 2 * (p : ℚ) * R ∧ 2 * (p : ℚ) * R ≤ t + w → p ∈ s := by
  have habs : 0 < 2 * |R| := by positivity
  refine ⟨Nat.ceil (w / (2 * |R|)) + 2, fun t ↦ ?_⟩
  let lo : ℤ := if 0 < R then ⌊t / (2 * R)⌋ else ⌊(t + w) / (2 * R)⌋
  let hi : ℤ := if 0 < R then ⌈(t + w) / (2 * R)⌉ else ⌈t / (2 * R)⌉
  let S : Finset ℤ := Finset.Icc lo hi
  have hinj : Function.Injective (fun p : ℕ+ ↦ (p : ℤ)) :=
    fun _ _ h ↦ PNat.coe_injective (Int.ofNat.inj h)
  let s : Finset ℕ+ := S.preimage (fun p : ℕ+ ↦ (p : ℤ)) (fun _ _ _ _ h ↦ hinj h)
  refine ⟨s, ?_, ?_⟩
  · have hle_card : s.card ≤ S.card := by
      rw [← Finset.card_image_of_injective s hinj]
      exact Finset.card_le_card fun _ hx ↦ by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_preimage (f := fun p : ℕ+ ↦ (p : ℤ))).mp hp
    refine hle_card.trans ?_; rw [Int.card_Icc]
    have hdiff : hi - lo ≤ (Nat.ceil (w / (2 * |R|)) : ℤ) + 1 := by
      by_cases hpos : 0 < R
      · simp only [hi, lo, hpos, ↓reduceIte]
        have hceil : w / (2 * R) ≤ (Nat.ceil (w / (2 * |R|)) : ℚ) := by
          rw [abs_of_pos hpos]; exact Nat.le_ceil _
        have h1 := Int.ceil_lt_add_one ((t + w) / (2 * R))
        have h2 := Int.sub_one_lt_floor (t / (2 * R))
        have h3 : ((⌈(t + w) / (2 * R)⌉ - ⌊t / (2 * R)⌋ : ℤ) : ℚ) <
            (Nat.ceil (w / (2 * |R|)) : ℚ) + 2 := by
          push_cast; have : (t + w) / (2 * R) - t / (2 * R) = w / (2 * R) := by ring
          linarith
        have h4 : ⌈(t + w) / (2 * R)⌉ - ⌊t / (2 * R)⌋ < (Nat.ceil (w / (2 * |R|)) : ℤ) + 2 := by
          exact_mod_cast h3
        omega
      · have hneg : R < 0 := lt_of_le_of_ne (not_lt.mp hpos) hR
        simp only [hi, lo, hpos, ↓reduceIte]
        have hceil : w / (2 * (-R)) ≤ (Nat.ceil (w / (2 * |R|)) : ℚ) := by
          rw [abs_of_neg hneg]; exact Nat.le_ceil _
        have h1 := Int.ceil_lt_add_one (t / (2 * R))
        have h2 := Int.sub_one_lt_floor ((t + w) / (2 * R))
        have h3 : ((⌈t / (2 * R)⌉ - ⌊(t + w) / (2 * R)⌋ : ℤ) : ℚ) <
            (Nat.ceil (w / (2 * |R|)) : ℚ) + 2 := by
          push_cast
          have : t / (2 * R) - (t + w) / (2 * R) = w / (2 * (-R)) := by field_simp; ring
          linarith
        have h4 : ⌈t / (2 * R)⌉ - ⌊(t + w) / (2 * R)⌋ < (Nat.ceil (w / (2 * |R|)) : ℤ) + 2 := by
          exact_mod_cast h3
        omega
    omega
  · intro p ⟨h1, h2⟩
    refine (Finset.mem_preimage (f := fun p : ℕ+ ↦ (p : ℤ))).mpr (Finset.mem_Icc.mpr ?_)
    have hmul : (p : ℚ) * (2 * R) = 2 * (p : ℚ) * R := by ring
    by_cases hpos : 0 < R
    · simp only [lo, hi, hpos, ↓reduceIte]; have h2R : 0 < 2 * R := by linarith
      have h1' : t / (2 * R) ≤ (p : ℚ) := (div_le_iff₀ h2R).mpr (by simpa [hmul] using h1)
      have h2' : (p : ℚ) ≤ (t + w) / (2 * R) := (le_div_iff₀ h2R).mpr (by simpa [hmul] using h2)
      exact ⟨Int.floor_le_iff.mpr (by push_cast; linarith),
        Int.le_ceil_iff.mpr (by push_cast; linarith)⟩
    · have hneg : R < 0 := lt_of_le_of_ne (not_lt.mp hpos) hR
      simp only [lo, hi, hpos, ↓reduceIte]; have h2R : 2 * R < 0 := by linarith
      have h1' : (t + w) / (2 * R) ≤ (p : ℚ) :=
        (div_le_iff_of_neg h2R).mpr (by simpa [hmul] using h2)
      have h2' : (p : ℚ) ≤ t / (2 * R) := (le_div_iff_of_neg h2R).mpr (by simpa [hmul] using h1)
      exact ⟨Int.floor_le_iff.mpr (by push_cast; linarith),
        Int.le_ceil_iff.mpr (by push_cast; linarith)⟩

private lemma finite_shiftedIdx_of_ne_zero (n : ℕ) (R : ℚ) (hR : R ≠ 0) (k : ℚ) (ε : ZMod 2) :
    Finite (ShiftedIdx n R k ε) := by
  obtain ⟨_, hbox⟩ := card_pnat_in_interval_le R hR (2 * (n : ℚ))
  obtain ⟨s, _, hs⟩ := hbox (k - (n : ℚ) - 1)
  let g : ShiftedIdx n R k ε → s × Fin (2 * n - 1) := fun idx ↦
    (⟨idx.1.1, hs idx.1.1 (by
      have hdeg := idx.2.1; rw [shiftedDeg_def] at hdeg
      have hj0 : (0 : ℚ) ≤ (idx.1.2.1 : ℚ) := Nat.cast_nonneg _
      have hj1 : (idx.1.2.1 : ℚ) ≤ 2 * (n : ℚ) := by
        exact_mod_cast (show idx.1.2.1 ≤ 2 * n by omega)
      constructor <;> linarith)⟩, idx.1.2)
  exact Finite.of_injective g fun _ _ h ↦
    Subtype.ext (Prod.ext (congrArg (fun x : s × Fin (2 * n - 1) ↦ x.1.1) h)
      (congrArg (fun x : s × Fin (2 * n - 1) ↦ x.2) h))

private lemma finite_space_of_ne_zero (C : ShiftedColumnComplex.{uK, uV} K n R)
    (hn : 2 ≤ n) (hR : R ≠ 0) (k : ℚ) (ε : ZMod 2) :
    Module.Finite K (C.toRatParityComplex.space k ε) := by
  have : Finite (ShiftedIdx n R k ε) := finite_shiftedIdx_of_ne_zero n R hR k ε
  have : Fintype (ShiftedIdx n R k ε) := Fintype.ofFinite _
  have : ∀ idx : ShiftedIdx n R k ε, Module.Finite K (C.base idx.1.2.1) :=
    fun idx ↦ finite_base_of_fin C hn idx.1.2
  exact Module.Finite.equiv (DirectSum.linearEquivFunOnFintype K _ _).symm

private lemma finrank_space_eq_sum_filter (C : ShiftedColumnComplex.{uK, uV} K n R)
    (hn : 2 ≤ n) (hR : R ≠ 0) (U : Finset (ℕ+ × Fin (2 * n - 1))) (k : ℚ) (ε : ZMod 2)
    (hcover : ∀ a : ℕ+ × Fin (2 * n - 1), shiftedDeg n R a.1 a.2.1 = k → a ∈ U) :
    Module.finrank K (C.toRatParityComplex.space k ε) =
      ∑ a ∈ U.filter (fun a ↦ shiftedDeg n R a.1 a.2.1 = k ∧ shiftedParity n a.2.1 = ε),
        Module.finrank K (C.base a.2.1) := by
  classical
  have : Finite (ShiftedIdx n R k ε) := finite_shiftedIdx_of_ne_zero n R hR k ε
  have : Fintype (ShiftedIdx n R k ε) := Fintype.ofFinite _
  have : ∀ idx : ShiftedIdx n R k ε, Module.Finite K (C.base idx.1.2.1) :=
    fun idx ↦ finite_base_of_fin C hn idx.1.2
  change Module.finrank K (⨁ idx : ShiftedIdx n R k ε, C.base idx.1.2.1) = _
  rw [Module.finrank_directSum]
  refine Finset.sum_bij (fun idx _ ↦ idx.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ (fun _ _ ↦ rfl)
  · intro idx _; exact Finset.mem_filter.mpr ⟨hcover idx.1 idx.2.1, idx.2⟩
  · intro a ha; exact ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩

private lemma filter_parity_union (n : ℕ) (R : ℚ) (U : Finset (ℕ+ × Fin (2 * n - 1))) (k : ℚ) :
    Disjoint (U.filter (fun a ↦ shiftedDeg n R a.1 a.2.1 = k ∧ shiftedParity n a.2.1 = 0))
      (U.filter (fun a ↦ shiftedDeg n R a.1 a.2.1 = k ∧ shiftedParity n a.2.1 = 1)) ∧
    U.filter (fun a ↦ shiftedDeg n R a.1 a.2.1 = k ∧ shiftedParity n a.2.1 = 0) ∪
      U.filter (fun a ↦ shiftedDeg n R a.1 a.2.1 = k ∧ shiftedParity n a.2.1 = 1) =
    U.filter (fun a ↦ shiftedDeg n R a.1 a.2.1 = k) := by
  classical
  refine ⟨Finset.disjoint_left.mpr fun a ha0 ha1 ↦ (by decide : (0 : ZMod 2) ≠ 1)
    ((Finset.mem_filter.mp ha0).2.2.symm.trans (Finset.mem_filter.mp ha1).2.2), ?_⟩
  ext a; simp only [Finset.mem_union, Finset.mem_filter]
  exact ⟨by rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦
    (zmod2_eq_zero_or_one (shiftedParity n a.2.1)).imp (fun h ↦ ⟨h1, h2, h⟩) (fun h ↦ ⟨h1, h2, h⟩)⟩

private lemma space_unit_interval_bound_of_ne_zero
    (C : ShiftedColumnComplex.{uK, uV} K n R) (hn : 2 ≤ n) (hR : R ≠ 0) :
    ∃ M : ℕ, ∀ (t : ℚ) (S : Finset ℚ), (∀ k ∈ S, t ≤ k ∧ k ≤ t + 1) →
      ∑ k ∈ S, (Module.finrank K (C.toRatParityComplex.space k 0) +
        Module.finrank K (C.toRatParityComplex.space k 1)) ≤ M := by
  let B : ℕ := ∑ j : Fin (2 * n - 1), Module.finrank K (C.base j.1)
  obtain ⟨N, hN⟩ := card_pnat_in_interval_le R hR (2 * (n : ℚ) + 1)
  refine ⟨N * B, fun t S hS ↦ ?_⟩
  obtain ⟨sp, hsp_card, hsp⟩ := hN (t - (n : ℚ) - 1)
  classical
  let U : Finset (ℕ+ × Fin (2 * n - 1)) := sp ×ˢ Finset.univ
  have hcover : ∀ k ∈ S, ∀ a : ℕ+ × Fin (2 * n - 1), shiftedDeg n R a.1 a.2.1 = k → a ∈ U := by
    intro k hkS a hdeg
    refine Finset.mem_product.mpr ⟨hsp a.1 ?_, Finset.mem_univ _⟩
    rw [shiftedDeg_def] at hdeg; have hk := hS k hkS
    have hj0 : (0 : ℚ) ≤ (a.2.1 : ℚ) := Nat.cast_nonneg _
    have hj1 : (a.2.1 : ℚ) ≤ 2 * (n : ℚ) := by exact_mod_cast (show a.2.1 ≤ 2 * n by omega)
    constructor <;> linarith
  have hpart : ∀ k ∈ S,
      Module.finrank K (C.toRatParityComplex.space k 0) +
        Module.finrank K (C.toRatParityComplex.space k 1) =
      ∑ idx ∈ U.filter (fun a ↦ shiftedDeg n R a.1 a.2.1 = k),
        Module.finrank K (C.base idx.2.1) := fun k hk ↦ by
    obtain ⟨hd, hu⟩ := filter_parity_union n R U k
    rw [finrank_space_eq_sum_filter C hn hR U k 0 (hcover k hk),
      finrank_space_eq_sum_filter C hn hR U k 1 (hcover k hk), ← Finset.sum_union hd, hu]
  calc ∑ k ∈ S, (Module.finrank K (C.toRatParityComplex.space k 0) +
          Module.finrank K (C.toRatParityComplex.space k 1))
      = ∑ k ∈ S, ∑ idx ∈ U.filter (fun a ↦ shiftedDeg n R a.1 a.2.1 = k),
          Module.finrank K (C.base idx.2.1) := Finset.sum_congr rfl hpart
    _ = ∑ idx ∈ U.filter (fun a ↦ shiftedDeg n R a.1 a.2.1 ∈ S),
          Module.finrank K (C.base idx.2.1) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun a : ℕ+ × Fin (2 * n - 1) ↦
          shiftedDeg n R a.1 a.2.1) (t := S) (fun _ ha ↦ (Finset.mem_filter.mp ha).2)]
        refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext a; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2 ▸ hk⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
    _ ≤ ∑ idx ∈ U, Module.finrank K (C.base idx.2.1) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ U)
    _ = sp.card * B := by
        simp only [U, Finset.sum_product]; change ∑ _ ∈ sp, B = sp.card * B
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ N * B := Nat.mul_le_mul_right B hsp_card

/-- **Uniform unit-interval dimension bound for `R ≠ 0`**: every homology piece is
finite-dimensional, and there is a uniform bound `M : ℕ` on total homology dimension over any
finite set of degrees in a unit interval `[t, t + 1]`. -/
theorem finite_and_unit_interval_bound_of_ne_zero
    (C : ShiftedColumnComplex.{uK, uV} K n R) (hn : 2 ≤ n) (hR : R ≠ 0) :
    (∀ k ε, Module.Finite K (C.toRatParityComplex.homology k ε)) ∧
      ∃ M : ℕ, ∀ (t : ℚ) (S : Finset ℚ), (∀ k ∈ S, t ≤ k ∧ k ≤ t + 1) →
        ∑ k ∈ S, (Module.finrank K (C.toRatParityComplex.homology k 0) +
          Module.finrank K (C.toRatParityComplex.homology k 1)) ≤ M := by
  have hfin : ∀ k ε, Module.Finite K (C.toRatParityComplex.homology k ε) := fun k ε ↦ by
    have := finite_space_of_ne_zero C hn hR k ε; exact inferInstance
  obtain ⟨M, hM⟩ := space_unit_interval_bound_of_ne_zero C hn hR
  refine ⟨hfin, M, fun t S hS ↦ (Finset.sum_le_sum fun k _ ↦ ?_).trans (hM t S hS)⟩
  have := finite_space_of_ne_zero C hn hR k 0; have := finite_space_of_ne_zero C hn hR k 1
  exact Nat.add_le_add (C.toRatParityComplex.finrank_homology_le_space k 0)
    (C.toRatParityComplex.finrank_homology_le_space k 1)

private lemma sum_homology_finrank_le_of_interval
    (C : ShiftedColumnComplex.{uK, uV} K n R) (M : ℕ)
    (hM : ∀ (t : ℚ) (S : Finset ℚ), (∀ k ∈ S, t ≤ k ∧ k ≤ t + 1) →
      ∑ k ∈ S, (Module.finrank K (C.toRatParityComplex.homology k 0) +
        Module.finrank K (C.toRatParityComplex.homology k 1)) ≤ M)
    (a b : ℚ) (S : Finset ℚ) (hS : ∀ k ∈ S, a ≤ k ∧ k ≤ b) :
    ∑ k ∈ S, (Module.finrank K (C.toRatParityComplex.homology k 0) +
      Module.finrank K (C.toRatParityComplex.homology k 1)) ≤
      (Nat.ceil (max 0 (b - a)) + 1) * M := by
  classical
  let f : ℚ → ℕ := fun k ↦
    Module.finrank K (C.toRatParityComplex.homology k 0) +
      Module.finrank K (C.toRatParityComplex.homology k 1)
  let Knum : ℕ := Nat.ceil (max 0 (b - a)) + 1
  let piece : ℕ → Finset ℚ := fun i ↦ S.filter (fun k ↦ a + (i : ℚ) ≤ k ∧ k ≤ a + (i : ℚ) + 1)
  have hcover : S ⊆ (Finset.range Knum).biUnion piece := by
    intro k hk; rw [Finset.mem_biUnion]; obtain ⟨hak, hkb⟩ := hS k hk
    let i : ℕ := Nat.floor (k - a)
    have hi_le : i ≤ Nat.ceil (max 0 (b - a)) := by
      exact_mod_cast ((Nat.floor_le (a := k - a) (by linarith)).trans
        ((show k - a ≤ max 0 (b - a) by exact le_trans (by linarith) (le_max_right _ _)).trans
          (Nat.le_ceil _)))
    refine ⟨i, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨hk, ?_, ?_⟩⟩
    · linarith [Nat.floor_le (a := k - a) (by linarith)]
    · linarith [Nat.lt_floor_add_one (k - a)]
  have hbi : ∀ m : ℕ, ∑ k ∈ (Finset.range m).biUnion piece, f k ≤
      ∑ i ∈ Finset.range m, ∑ k ∈ piece i, f k := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.range_add_one, Finset.biUnion_insert, Finset.sum_insert Finset.notMem_range_self]
      have hun : ∑ k ∈ piece m ∪ (Finset.range m).biUnion piece, f k ≤
          (∑ k ∈ piece m, f k) + ∑ k ∈ (Finset.range m).biUnion piece, f k := by
        rw [← Finset.sum_union_inter]; exact Nat.le_add_right _ _
      exact hun.trans (Nat.add_le_add_left ih _)
  calc ∑ k ∈ S, f k
      ≤ ∑ k ∈ (Finset.range Knum).biUnion piece, f k := Finset.sum_le_sum_of_subset hcover
    _ ≤ ∑ i ∈ Finset.range Knum, ∑ k ∈ piece i, f k := hbi Knum
    _ ≤ ∑ _i ∈ Finset.range Knum, M :=
        Finset.sum_le_sum fun i _ ↦ hM (a + (i : ℚ)) _ (fun _ hk ↦ (Finset.mem_filter.mp hk).2)
    _ = Knum * M := by simp

/-- The parity-signed sum of base dimensions over one column equals `(-1)^(n - 1) * C.baseEuler`. -/
theorem column_signedEuler (C : ShiftedColumnComplex.{uK, uV} K n R) :
    ∑ j : Fin (2 * n - 1),
      (if shiftedParity n j.1 = 0 then (Module.finrank K (C.base j.1) : ℤ)
       else -(Module.finrank K (C.base j.1) : ℤ)) = (-1 : ℤ) ^ (n - 1) * C.baseEuler := by
  rw [baseEuler_def, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_assoc, ← pow_add, add_comm (n - 1) j.1, shiftedParity_def]
  have hmod : ((j.1 + (n - 1) : ℕ) : ZMod 2) = 0 ↔ Even (j.1 + (n - 1)) := by
    rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]
  by_cases he : Even (j.1 + (n - 1))
  · simp only [hmod.mpr he, ↓reduceIte, he.neg_one_pow, one_mul]
  · simp only [show ((j.1 + (n - 1) : ℕ) : ZMod 2) ≠ 0 from fun h ↦ he (hmod.mp h), ↓reduceIte,
      (Nat.not_even_iff_odd.mp he).neg_one_pow, neg_one_mul]

private lemma finrank_space_sub_parity_eq_sum (C : ShiftedColumnComplex.{uK, uV} K n R)
    (hn : 2 ≤ n) (hR : R ≠ 0) (S : Finset ℚ) (U : Finset (ℕ+ × Fin (2 * n - 1)))
    (hcover : ∀ k ∈ S, ∀ a : ℕ+ × Fin (2 * n - 1), shiftedDeg n R a.1 a.2.1 = k → a ∈ U) :
    ∑ k ∈ S, signedEulerChar K (C.toRatParityComplex.space k 0)
        (C.toRatParityComplex.space k 1) =
      ∑ a ∈ U.filter (fun a ↦ shiftedDeg n R a.1 a.2.1 ∈ S),
        (if shiftedParity n a.2.1 = 0 then (Module.finrank K (C.base a.2.1) : ℤ)
         else -(Module.finrank K (C.base a.2.1) : ℤ)) := by
  classical
  have hterm : ∀ k ∈ S,
      signedEulerChar K (C.toRatParityComplex.space k 0) (C.toRatParityComplex.space k 1) =
        ∑ a ∈ U.filter (fun a ↦ shiftedDeg n R a.1 a.2.1 = k),
          (if shiftedParity n a.2.1 = 0 then (Module.finrank K (C.base a.2.1) : ℤ)
           else -(Module.finrank K (C.base a.2.1) : ℤ)) := fun k hk ↦ by
    obtain ⟨hd, hu⟩ := filter_parity_union n R U k
    rw [signedEulerChar_def, finrank_space_eq_sum_filter C hn hR U k 0 (hcover k hk),
      finrank_space_eq_sum_filter C hn hR U k 1 (hcover k hk), Nat.cast_sum, Nat.cast_sum,
      ← hu, Finset.sum_union hd, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun a ha ↦ by simp only [(Finset.mem_filter.mp ha).2.2, ↓reduceIte]
    · exact Finset.sum_congr rfl fun a ha ↦ by
        have hne : shiftedParity n a.2.1 ≠ 0 := by rw [(Finset.mem_filter.mp ha).2.2]; decide
        simp only [hne, ↓reduceIte]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_fiberwise_of_maps_to
    (g := fun a : ℕ+ × Fin (2 * n - 1) ↦ shiftedDeg n R a.1 a.2.1) (t := S)
    (fun _ ha ↦ (Finset.mem_filter.mp ha).2)]
  refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext a; simp only [Finset.mem_filter]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2 ▸ hk⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩

private def pnatIcc (m : ℕ) : Finset ℕ+ :=
  (Finset.Icc 1 m).attach.map
    ⟨fun x : {y // y ∈ Finset.Icc 1 m} ↦ ⟨x.1, (Finset.mem_Icc.mp x.2).1⟩,
      fun _ _ h ↦ Subtype.ext (congrArg PNat.val h)⟩

private lemma mem_pnatIcc {m : ℕ} {p : ℕ+} : p ∈ pnatIcc m ↔ (p : ℕ) ≤ m := by
  simp only [pnatIcc, Finset.mem_map, Finset.mem_attach, true_and]
  exact ⟨fun ⟨⟨x, hx⟩, h⟩ ↦ by rw [← congrArg PNat.val h]; exact (Finset.mem_Icc.mp hx).2,
    fun h ↦ ⟨⟨(p : ℕ), Finset.mem_Icc.mpr ⟨p.pos, h⟩⟩, Subtype.ext rfl⟩⟩

private lemma card_pnatIcc (m : ℕ) : (pnatIcc m).card = m := by simp [pnatIcc, Nat.card_Icc]

private lemma card_partP_le {n Pmax : ℕ} {r X : ℚ} (hr : 0 < r) :
    let Nfull := Nat.floor ((X - ((n : ℚ) - 1)) / (2 * r))
    let errP := Nat.ceil ((2 * (n : ℚ)) / (2 * r)) + 2
    ((pnatIcc Pmax).filter
      (fun p : ℕ+ ↦ Nfull < (p : ℕ) ∧ 2 * (p : ℚ) * r - ((n : ℚ) - 1) ≤ X)).card ≤ errP := by
  intro Nfull errP
  set PartP : Finset ℕ+ := (pnatIcc Pmax).filter
    (fun p : ℕ+ ↦ Nfull < (p : ℕ) ∧ 2 * (p : ℚ) * r - ((n : ℚ) - 1) ≤ X)
  have hsub : PartP.image (fun p : ℕ+ ↦ (p : ℕ)) ⊆ Finset.Icc (Nfull + 1) (Nfull + errP) := by
    intro m hm; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨_, hgt, hle⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
    have hfloor := Nat.lt_floor_add_one ((X - ((n : ℚ) - 1)) / (2 * r))
    have hp_le : (p : ℚ) ≤ (X + ((n : ℚ) - 1)) / (2 * r) := by
      rw [le_div_iff₀ (by linarith : 0 < 2 * r)]; linarith
    have hdiff : (X + ((n : ℚ) - 1)) / (2 * r) - (X - ((n : ℚ) - 1)) / (2 * r) ≤
        (2 * (n : ℚ)) / (2 * r) := by
      rw [show (X + ((n : ℚ) - 1)) / (2 * r) - (X - ((n : ℚ) - 1)) / (2 * r) =
        (2 * ((n : ℚ) - 1)) / (2 * r) by ring]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    have hceil := Nat.le_ceil ((2 * (n : ℚ)) / (2 * r))
    have hp_lt : (p : ℕ) < Nfull + errP := by
      exact_mod_cast
        (show (p : ℚ) < ((Nfull + errP : ℕ) : ℚ) by simp only [errP]; push_cast; linarith)
    omega
  rw [← Finset.card_image_of_injective PartP PNat.coe_injective]
  exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)

private lemma trunc_space_euler_bound (C : ShiftedColumnComplex.{uK, uV} K n R)
    (hn : 2 ≤ n) (hR : R ≠ 0) (CT : RatParityComplex.{uK, uV} K)
    (U : Finset (ℕ+ × Fin (2 * n - 1))) (P P_st : ℚ → Prop) [DecidablePred P]
    (a b t₀ : ℚ) (M : ℕ)
    (hMspace : ∀ (t : ℚ) (A : Finset ℚ), (∀ k ∈ A, t ≤ k ∧ k ≤ t + 1) →
      ∑ k ∈ A, (Module.finrank K (C.toRatParityComplex.space k 0) +
        Module.finrank K (C.toRatParityComplex.space k 1)) ≤ M)
    (hU : ∀ x : ℕ+ × Fin (2 * n - 1), P (shiftedDeg n R x.1 x.2.1) → x ∈ U)
    (hsupp_C : ∀ k ∈ C.toRatParityComplex.support, a ≤ k ∧ k ≤ b)
    (hsupp_CT_neg : ∀ k, ¬ P k → ∀ ε, Subsingleton (CT.space k ε))
    (hbd_int : ∀ k, P k → ¬ P_st k → t₀ ≤ k ∧ k ≤ t₀ + 1)
    (hspace_eq : ∀ k, P k → ∀ ε, Nonempty (CT.space k ε ≃ₗ[K] C.toRatParityComplex.space k ε))
    (hstable : ∀ k, P k → P_st k → ∀ ε,
      Nonempty (CT.homology k ε ≃ₗ[K] C.toRatParityComplex.homology k ε)) :
    |∑ x ∈ U.filter (fun x ↦ P (shiftedDeg n R x.1 x.2.1)),
        (if shiftedParity n x.2.1 = 0 then (Module.finrank K (C.base x.2.1) : ℤ)
         else -(Module.finrank K (C.base x.2.1) : ℤ))| ≤
      ((Nat.ceil (max 0 (b - a)) + 1 : ℕ) : ℤ) * (M : ℤ) + (M : ℤ) := by
  classical
  have hMhom : ∀ (t : ℚ) (A : Finset ℚ), (∀ k ∈ A, t ≤ k ∧ k ≤ t + 1) →
      ∑ k ∈ A, (Module.finrank K (C.toRatParityComplex.homology k 0) +
        Module.finrank K (C.toRatParityComplex.homology k 1)) ≤ M := fun t A hA ↦
    (Finset.sum_le_sum fun k _ ↦ by
      have := finite_space_of_ne_zero C hn hR k 0; have := finite_space_of_ne_zero C hn hR k 1
      exact Nat.add_le_add (C.toRatParityComplex.finrank_homology_le_space k 0)
        (C.toRatParityComplex.finrank_homology_le_space k 1)).trans (hMspace t A hA)
  let Uf := U.filter (fun x ↦ P (shiftedDeg n R x.1 x.2.1))
  let S := Uf.image (fun x ↦ shiftedDeg n R x.1 x.2.1)
  have hSP : ∀ k ∈ S, P k := fun k hk ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk; exact (Finset.mem_filter.mp hx).2
  have hsupp_CT : ∀ k ∉ S, ∀ ε, Subsingleton (CT.space k ε) := fun k hk ε ↦ by
    by_cases hPk : P k
    · have := subsingleton_space_of_isEmpty C (k := k) (ε := ε) ⟨fun idx ↦ hk <|
        Finset.mem_image.mpr ⟨idx.1, Finset.mem_filter.mpr
          ⟨hU idx.1 (idx.2.1.symm ▸ hPk), idx.2.1.symm ▸ hPk⟩, idx.2.1⟩⟩
      exact (Classical.choice (hspace_eq k hPk ε)).toEquiv.subsingleton
    · exact hsupp_CT_neg k hPk ε
  have hfin_CT : ∀ k ∈ S, ∀ ε, Module.Finite K (CT.space k ε) := fun k hk ε ↦ by
    have := finite_space_of_ne_zero C hn hR k ε
    exact Module.Finite.equiv (Classical.choice (hspace_eq k (hSP k hk) ε)).symm
  have hEeq := CT.sum_signedEulerChar_homology_eq_of_finite_support S hsupp_CT hfin_CT
  have hS_space : ∑ k ∈ S, signedEulerChar K (CT.space k 0) (CT.space k 1) =
      ∑ x ∈ Uf, (if shiftedParity n x.2.1 = 0 then (Module.finrank K (C.base x.2.1) : ℤ)
        else -(Module.finrank K (C.base x.2.1) : ℤ)) := by
    rw [Finset.sum_congr rfl fun k hk ↦
      signedEulerChar_congr (Classical.choice (hspace_eq k (hSP k hk) 0))
        (Classical.choice (hspace_eq k (hSP k hk) 1)),
      finrank_space_sub_parity_eq_sum C hn hR S U (fun k hk x hx ↦ hU x (hx.symm ▸ hSP k hk))]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x; simp only [Uf, S, Finset.mem_filter, Finset.mem_image]
    exact ⟨fun ⟨hxU, _, ⟨_, hyP⟩, hyx⟩ ↦ ⟨hxU, hyx ▸ hyP⟩,
      fun ⟨hxU, hxP⟩ ↦ ⟨hxU, x, ⟨hxU, hxP⟩, rfl⟩⟩
  let S_st := S.filter P_st
  let S_bd := S.filter (fun k ↦ ¬ P_st k)
  have hbd_bound :
      |∑ k ∈ S_bd, signedEulerChar K (CT.homology k 0) (CT.homology k 1)| ≤ (M : ℤ) := by
    calc |∑ k ∈ S_bd, signedEulerChar K (CT.homology k 0) (CT.homology k 1)|
        ≤ ∑ k ∈ S_bd, ((Module.finrank K (CT.space k 0) : ℤ) +
            (Module.finrank K (CT.space k 1) : ℤ)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ by
            have hkS := (Finset.mem_filter.mp hk).1
            have := hfin_CT k hkS 0; have := hfin_CT k hkS 1
            have := CT.finrank_homology_le_space k 0; have := CT.finrank_homology_le_space k 1
            rw [signedEulerChar_def, abs_le]; constructor <;> omega)
      _ = ((∑ k ∈ S_bd, (Module.finrank K (C.toRatParityComplex.space k 0) +
            Module.finrank K (C.toRatParityComplex.space k 1)) : ℕ) : ℤ) := by
          rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hPk := hSP k (Finset.mem_filter.mp hk).1
          rw [Nat.cast_add, (Classical.choice (hspace_eq k hPk 0)).finrank_eq,
            (Classical.choice (hspace_eq k hPk 1)).finrank_eq]
      _ ≤ (M : ℤ) := by
          exact_mod_cast hMspace t₀ S_bd fun k hk ↦
            hbd_int k (hSP k (Finset.mem_filter.mp hk).1) (Finset.mem_filter.mp hk).2
  let S_supp := S_st.filter (fun k ↦ a ≤ k ∧ k ≤ b)
  have hst_bound : |∑ k ∈ S_st, signedEulerChar K (CT.homology k 0) (CT.homology k 1)| ≤
      ((Nat.ceil (max 0 (b - a)) + 1 : ℕ) : ℤ) * (M : ℤ) := by
    have hst_eq : ∑ k ∈ S_st, signedEulerChar K (CT.homology k 0) (CT.homology k 1) =
        ∑ k ∈ S_supp, signedEulerChar K (C.toRatParityComplex.homology k 0)
          (C.toRatParityComplex.homology k 1) := by
      rw [Finset.sum_congr rfl fun k hk ↦ by
        obtain ⟨hkS, hkSt⟩ := Finset.mem_filter.mp hk
        exact signedEulerChar_congr (Classical.choice (hstable k (hSP k hkS) hkSt 0))
          (Classical.choice (hstable k (hSP k hkS) hkSt 1))]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ ?_).symm
      have hnotS : k ∉ C.toRatParityComplex.support :=
        fun hmem ↦ hnot (Finset.mem_filter.mpr ⟨hk, hsupp_C k hmem⟩)
      have : Subsingleton (C.toRatParityComplex.homology k 0) :=
        not_nontrivial_iff_subsingleton.mp fun hnt ↦ hnotS ⟨0, hnt⟩
      have : Subsingleton (C.toRatParityComplex.homology k 1) :=
        not_nontrivial_iff_subsingleton.mp fun hnt ↦ hnotS ⟨1, hnt⟩
      exact signedEulerChar_of_subsingleton K _ _
    rw [hst_eq]
    calc |∑ k ∈ S_supp, signedEulerChar K (C.toRatParityComplex.homology k 0)
            (C.toRatParityComplex.homology k 1)|
        ≤ ((∑ k ∈ S_supp, (Module.finrank K (C.toRatParityComplex.homology k 0) +
            Module.finrank K (C.toRatParityComplex.homology k 1)) : ℕ) : ℤ) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (by
            rw [Nat.cast_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [signedEulerChar_def, Nat.cast_add, abs_le]; constructor <;> omega)
      _ ≤ ((Nat.ceil (max 0 (b - a)) + 1 : ℕ) : ℤ) * (M : ℤ) := by
          exact_mod_cast sum_homology_finrank_le_of_interval C M hMhom a b S_supp
            (fun _ hk ↦ (Finset.mem_filter.mp hk).2)
  have hsplit : S = S_st ∪ S_bd := by
    ext k; simp only [S_st, S_bd, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hk ↦ by by_cases h : P_st k <;> simp [hk, h], fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint S_st S_bd :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [← hS_space, ← hEeq, hsplit, Finset.sum_union hdisj]
  exact (abs_add_le _ _).trans (add_le_add hst_bound hbd_bound)

private lemma mem_box_of_le_cutoff {r X : ℚ} (hr : 0 < r)
    {a : ℕ+ × Fin (2 * n - 1)} {g : Fin (2 * n - 1) → ℚ}
    (hg : 0 ≤ g a.2)
    (ha : 2 * (a.1 : ℚ) * r - ((n : ℚ) - 1) + g a.2 ≤ X) :
    a ∈ (pnatIcc (Nat.ceil ((X + (n : ℚ)) / (2 * r)) + 2) ×ˢ Finset.univ) := by
  refine Finset.mem_product.mpr ⟨mem_pnatIcc.mpr ?_, Finset.mem_univ _⟩
  have h2 : (a.1 : ℚ) ≤ (X + (n : ℚ)) / (2 * r) := by
    rw [le_div_iff₀ (by linarith : 0 < 2 * r)]; linarith
  have h4 : (a.1 : ℕ) ≤ Nat.ceil ((X + (n : ℚ)) / (2 * r)) := by
    exact_mod_cast h2.trans (Nat.le_ceil _)
  omega

private lemma tail_euler_contradiction (C : ShiftedColumnComplex.{uK, uV} K n R)
    (hn : 2 ≤ n) (hχ : C.baseEuler ≠ 0) {r X : ℚ} (hr : 0 < r)
    {cB M Pmax : ℕ} (P : ℚ → Prop) [DecidablePred P]
    (hX : 2 * ((cB * M + M + (Nat.ceil ((2 * (n : ℚ)) / (2 * r)) + 2) *
      (∑ j : Fin (2 * n - 1), Module.finrank K (C.base j.1)) + 1 : ℕ) : ℚ) * r +
      ((n : ℚ) - 1) ≤ X)
    (hPmax : Pmax = Nat.ceil ((X + (n : ℚ)) / (2 * r)) + 2)
    (hBound : |∑ a ∈ (pnatIcc Pmax ×ˢ (Finset.univ : Finset (Fin (2 * n - 1)))).filter
        (fun a ↦ P (shiftedDeg n R a.1 a.2.1)),
      (if shiftedParity n a.2.1 = 0 then (Module.finrank K (C.base a.2.1) : ℤ)
       else -(Module.finrank K (C.base a.2.1) : ℤ))| ≤ (cB : ℤ) * (M : ℤ) + (M : ℤ))
    (hP_of_le : ∀ a : ℕ+ × Fin (2 * n - 1),
      2 * (a.1 : ℚ) * r + ((n : ℚ) - 1) ≤ X → P (shiftedDeg n R a.1 a.2.1))
    (hle_of_P : ∀ a : ℕ+ × Fin (2 * n - 1),
      P (shiftedDeg n R a.1 a.2.1) → 2 * (a.1 : ℚ) * r - ((n : ℚ) - 1) ≤ X) : False := by
  classical
  let D : ℕ := ∑ j : Fin (2 * n - 1), Module.finrank K (C.base j.1)
  let errP : ℕ := Nat.ceil ((2 * (n : ℚ)) / (2 * r)) + 2
  let N : ℕ := cB * M + M + errP * D + 1
  have hX' : 2 * (N : ℚ) * r + ((n : ℚ) - 1) ≤ X := hX
  let Nfull : ℕ := Nat.floor ((X - ((n : ℚ) - 1)) / (2 * r))
  have hNr_nonneg : 0 ≤ 2 * (N : ℚ) * r := by positivity
  have hX_sub_nonneg : 0 ≤ X - ((n : ℚ) - 1) := by linarith
  have hNfull : N ≤ Nfull := Nat.le_floor (by rw [le_div_iff₀ (by linarith : 0 < 2 * r)]; linarith)
  have hNfull_le : Nfull ≤ Pmax := by
    have h1 : (Nfull : ℚ) ≤ (X - ((n : ℚ) - 1)) / (2 * r) :=
      Nat.floor_le (div_nonneg hX_sub_nonneg (by linarith))
    have hn2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    have h2 : (X - ((n : ℚ) - 1)) / (2 * r) ≤ (X + (n : ℚ)) / (2 * r) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    have h4 : Nfull ≤ Nat.ceil ((X + (n : ℚ)) / (2 * r)) := by
      exact_mod_cast (h1.trans h2).trans (Nat.le_ceil _)
    omega
  let wfn : ℕ+ × Fin (2 * n - 1) → ℤ := fun a ↦
    if shiftedParity n a.2.1 = 0 then (Module.finrank K (C.base a.2.1) : ℤ)
    else -(Module.finrank K (C.base a.2.1) : ℤ)
  let FullP := pnatIcc Nfull
  let PartP := (pnatIcc Pmax).filter
    (fun p : ℕ+ ↦ Nfull < (p : ℕ) ∧ 2 * (p : ℚ) * r - ((n : ℚ) - 1) ≤ X)
  let Ule := (pnatIcc Pmax ×ˢ (Finset.univ : Finset (Fin (2 * n - 1)))).filter
    (fun a ↦ P (shiftedDeg n R a.1 a.2.1))
  let Ufull := FullP ×ˢ (Finset.univ : Finset (Fin (2 * n - 1)))
  have hFull_sub : Ufull ⊆ Ule := fun a ha ↦ by
    rw [Finset.mem_product] at ha; have hpN := mem_pnatIcc.mp ha.1
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨mem_pnatIcc.mpr (hpN.trans hNfull_le), ha.2⟩, hP_of_le a ?_⟩
    have h1 : (a.1 : ℚ) ≤ (X - ((n : ℚ) - 1)) / (2 * r) :=
      (Nat.cast_le.mpr hpN).trans (Nat.floor_le (div_nonneg hX_sub_nonneg (by linarith)))
    have h2 := (le_div_iff₀ (by linarith : 0 < 2 * r)).mp h1; linarith
  have hRem_sub : Ule \ Ufull ⊆ PartP ×ˢ Finset.univ := fun a ha ↦ by
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product, Finset.mem_product] at ha
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨ha.1.1.1,
      by by_contra hle; exact ha.2 ⟨mem_pnatIcc.mpr (not_lt.mp hle), Finset.mem_univ _⟩,
      hle_of_P a ha.1.2⟩, Finset.mem_univ _⟩
  let η : ℤ := (-1 : ℤ) ^ (n - 1) * C.baseEuler
  have hη : (1 : ℤ) ≤ |η| := Int.one_le_abs (mul_ne_zero (pow_ne_zero _ (by decide)) hχ)
  have hsplit : ∑ a ∈ Ule, wfn a = (∑ a ∈ Ufull, wfn a) + ∑ a ∈ Ule \ Ufull, wfn a := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hFull_sub]
  have hfull : ∑ a ∈ Ufull, wfn a = (Nfull : ℤ) * η := by
    simp only [Ufull, FullP, wfn, Finset.sum_product]
    rw [Finset.sum_congr rfl (fun _ _ ↦ column_signedEuler C), Finset.sum_const,
      card_pnatIcc Nfull, nsmul_eq_mul]
  have hrem : |∑ a ∈ Ule \ Ufull, wfn a| ≤ (errP : ℤ) * (D : ℤ) := by
    calc |∑ a ∈ Ule \ Ufull, wfn a|
        ≤ ∑ a ∈ Ule \ Ufull, |wfn a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ PartP ×ˢ (Finset.univ : Finset (Fin (2 * n - 1))), |wfn a| :=
          Finset.sum_le_sum_of_subset_of_nonneg hRem_sub (fun _ _ _ ↦ abs_nonneg _)
      _ = (PartP.card : ℤ) * (D : ℤ) := by
          have hw : ∀ a : ℕ+ × Fin (2 * n - 1), |wfn a| = (Module.finrank K (C.base a.2.1) : ℤ) :=
            fun a ↦ by simp only [wfn]; split_ifs <;> simp
          simp only [hw, Finset.sum_product]
          have hD : ∑ j : Fin (2 * n - 1), (Module.finrank K (C.base j.1) : ℤ) = (D : ℤ) :=
            (Nat.cast_sum _ _).symm
          rw [Finset.sum_congr rfl (fun _ _ ↦ hD), Finset.sum_const, nsmul_eq_mul]
      _ ≤ (errP : ℤ) * (D : ℤ) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_partP_le hr)) (Nat.cast_nonneg _)
  have htri : |(Nfull : ℤ) * η| - |∑ a ∈ Ule \ Ufull, wfn a| ≤
      |(Nfull : ℤ) * η + ∑ a ∈ Ule \ Ufull, wfn a| := by
    simpa [sub_neg_eq_add] using
      abs_sub_abs_le_abs_sub ((Nfull : ℤ) * η) (-(∑ a ∈ Ule \ Ufull, wfn a))
  have hbig : (Nfull : ℤ) ≤ |(Nfull : ℤ) * η| := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg _))
  have hBound' : |(Nfull : ℤ) * η + ∑ a ∈ Ule \ Ufull, wfn a| ≤ (cB : ℤ) * (M : ℤ) + (M : ℤ) := by
    change |∑ a ∈ Ule, wfn a| ≤ _ at hBound; rwa [hsplit, hfull] at hBound
  have hN : (cB : ℤ) * (M : ℤ) + (M : ℤ) + (errP : ℤ) * (D : ℤ) + 1 ≤ (Nfull : ℤ) := by
    exact_mod_cast hNfull
  linarith

/-- **Unbounded-tail theorem for `R > 0`**: if `n ≥ 2`, `R > 0`, and `C.baseEuler ≠ 0`, then
the rational support of `C.toRatParityComplex` is not bounded above. -/
theorem not_bddAbove_support_of_pos (C : ShiftedColumnComplex.{uK, uV} K n R)
    (hn : 2 ≤ n) (hR : 0 < R) (hχ : C.baseEuler ≠ 0) :
    ¬ BddAbove C.toRatParityComplex.support := by
  classical
  intro ⟨B, hB⟩
  obtain ⟨M, hMspace⟩ := space_unit_interval_bound_of_ne_zero C hn hR.ne'
  let b0 : ℚ := 2 * R - ((n : ℚ) - 1)
  let cB : ℕ := Nat.ceil (max 0 (B - b0)) + 1
  let N : ℕ := cB * M + M + (Nat.ceil ((2 * (n : ℚ)) / (2 * R)) + 2) *
    (∑ j : Fin (2 * n - 1), Module.finrank K (C.base j.1)) + 1
  let T : ℚ := 2 * (N : ℚ) * R + ((n : ℚ) - 1) + max 0 (B + 1)
  let Pmax : ℕ := Nat.ceil ((T + (n : ℚ)) / (2 * R)) + 2
  have hBound := trunc_space_euler_bound C hn hR.ne' (C.toRatParityComplex.truncLe T)
    (pnatIcc Pmax ×ˢ Finset.univ) (· ≤ T) (· ≤ T - 1) b0 B (T - 1) M hMspace
    (fun a ha ↦ mem_box_of_le_cutoff hR (g := fun j ↦ (j.1 : ℚ)) (Nat.cast_nonneg _)
      (by rwa [shiftedDeg_def] at ha))
    (fun k hk ↦ ⟨support_ge_of_pos C hR k hk, hB hk⟩)
    (fun _ hk ε ↦ C.toRatParityComplex.subsingleton_truncLe_space_of_gt ε (not_le.mp hk))
    (fun _ h1 h2 ↦ ⟨by linarith [not_le.mp h2], by linarith⟩)
    (fun _ hk ε ↦ ⟨C.toRatParityComplex.truncLeSpaceEquiv ε hk⟩)
    (fun k _ hk ε ↦ ⟨C.toRatParityComplex.truncLeHomologyEquiv T k ε hk⟩)
  refine tail_euler_contradiction C hn hχ hR (· ≤ T)
    (by have : (0 : ℚ) ≤ max 0 (B + 1) := le_max_left _ _; simp only [T, N]; linarith) rfl hBound
    (fun a ha ↦ by rw [shiftedDeg_def]; have := fin_le_two_mul_sub_one hn a.2; linarith)
    (fun a ha ↦ by
      rw [shiftedDeg_def] at ha; have : (0 : ℚ) ≤ (a.2.1 : ℚ) := Nat.cast_nonneg _; linarith)

/-- **Unbounded-tail theorem for `R < 0`**: if `n ≥ 2`, `R < 0`, and `C.baseEuler ≠ 0`, then
the rational support of `C.toRatParityComplex` is not bounded below. -/
theorem not_bddBelow_support_of_neg (C : ShiftedColumnComplex.{uK, uV} K n R)
    (hn : 2 ≤ n) (hR : R < 0) (hχ : C.baseEuler ≠ 0) :
    ¬ BddBelow C.toRatParityComplex.support := by
  classical
  intro ⟨B, hB⟩
  obtain ⟨M, hMspace⟩ := space_unit_interval_bound_of_ne_zero C hn hR.ne
  have hposR : 0 < -R := by linarith
  let c0 : ℚ := 2 * R + ((n : ℚ) - 1)
  let cB : ℕ := Nat.ceil (max 0 (c0 - B)) + 1
  let N : ℕ := cB * M + M + (Nat.ceil ((2 * (n : ℚ)) / (2 * (-R))) + 2) *
    (∑ j : Fin (2 * n - 1), Module.finrank K (C.base j.1)) + 1
  let X : ℚ := 2 * (N : ℚ) * (-R) + ((n : ℚ) - 1) + max 0 (1 - B)
  let L : ℚ := -X
  let Pmax : ℕ := Nat.ceil ((X + (n : ℚ)) / (2 * (-R))) + 2
  have hBound := trunc_space_euler_bound C hn hR.ne (C.toRatParityComplex.truncGe L)
    (pnatIcc Pmax ×ˢ Finset.univ) (L ≤ ·) (L + 1 ≤ ·) B c0 L M hMspace
    (fun a ha ↦ mem_box_of_le_cutoff hposR (g := fun j ↦ 2 * ((n : ℚ) - 1) - (j.1 : ℚ))
      (sub_nonneg.mpr (fin_le_two_mul_sub_one hn a.2))
      (by rw [shiftedDeg_def] at ha; simp only [L] at ha; linarith))
    (fun k hk ↦ ⟨hB hk, support_le_of_neg C hn hR k hk⟩)
    (fun _ hk ε ↦ C.toRatParityComplex.subsingleton_truncGe_space_of_lt ε (not_le.mp hk))
    (fun _ h1 h2 ↦ ⟨h1, by linarith [not_le.mp h2]⟩)
    (fun _ hk ε ↦ ⟨C.toRatParityComplex.truncGeSpaceEquiv ε hk⟩)
    (fun k _ hk ε ↦ ⟨C.toRatParityComplex.truncGeHomologyEquiv L k ε hk⟩)
  refine tail_euler_contradiction C hn hχ hposR (L ≤ ·)
    (by have : (0 : ℚ) ≤ max 0 (1 - B) := le_max_left _ _; simp only [X, N]; linarith) rfl hBound
    (fun a ha ↦ by rw [shiftedDeg_def]; have : (0 : ℚ) ≤ (a.2.1 : ℚ) := Nat.cast_nonneg _
                   simp only [L]; linarith)
    (fun a ha ↦ by rw [shiftedDeg_def] at ha; have := fin_le_two_mul_sub_one hn a.2
                   simp only [L] at ha; linarith)

/-- **Parameter recovery theorem**: if two shifted-column complexes `C₁` (parameter `R₁`) and `C₂`
(parameter `R₂`) share ambient dimension `n ≥ 2`, satisfy `Nontrivial (base 0)`,
`Nontrivial (base (2 * n - 2))`, and `Subsingleton (base 1)`, and `C₂.baseEuler ≠ 0` (with no
assumption on `C₁.baseEuler`), then a graded homology equivalence between them forces `R₁ = R₂`. -/
theorem eq_param_of_gradedEquiv {R₁ R₂ : ℚ}
    (C₁ : ShiftedColumnComplex.{uK, uV} K n R₁) (C₂ : ShiftedColumnComplex.{uK, uW} K n R₂)
    (hn : 2 ≤ n)
    [Nontrivial (C₁.base 0)] [Nontrivial (C₁.base (2 * n - 2))] [Subsingleton (C₁.base 1)]
    [Nontrivial (C₂.base 0)] [Nontrivial (C₂.base (2 * n - 2))] [Subsingleton (C₂.base 1)]
    (hχ₂ : C₂.baseEuler ≠ 0)
    (heq : IsGradedEquiv C₁.toRatParityComplex C₂.toRatParityComplex) : R₁ = R₂ := by
  have hsupp := support_eq_of_gradedEquiv heq
  rcases lt_trichotomy R₂ 0 with hR₂ | rfl | hR₂
  · obtain ⟨hmem₂, hmax₂⟩ := support_max_of_neg C₂ hn hR₂
    have hunb₂ := not_bddBelow_support_of_neg C₂ hn hR₂ hχ₂
    have hR₁ : R₁ < 0 := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hpos
      · exact hunb₂ ⟨-((n : ℚ) - 1), fun k hk ↦
          ((support_and_infinite_of_zero C₁ hn).1 k (hsupp.symm ▸ hk)).1⟩
      · exact hunb₂ ⟨2 * R₁ - ((n : ℚ) - 1), fun k hk ↦
          (support_min_of_pos C₁ hn hpos).2 k (hsupp.symm ▸ hk)⟩
    obtain ⟨hmem₁, hmax₁⟩ := support_max_of_neg C₁ hn hR₁
    have := hmax₂ _ (hsupp ▸ hmem₁); have := hmax₁ _ (hsupp.symm ▸ hmem₂); linarith
  · by_contra hne
    exact (support_and_infinite_of_zero C₂ hn).2
      ((finite_iff_of_gradedEquiv heq _ _).mp
        ((finite_and_unit_interval_bound_of_ne_zero C₁ hn hne).1 _ _))
  · obtain ⟨hmem₂, hmin₂⟩ := support_min_of_pos C₂ hn hR₂
    have hunb₂ := not_bddAbove_support_of_pos C₂ hn hR₂ hχ₂
    have hR₁ : 0 < R₁ := by
      by_contra hle; push Not at hle
      rcases lt_or_eq_of_le hle with hneg | rfl
      · exact hunb₂ ⟨2 * R₁ + ((n : ℚ) - 1), fun k hk ↦
          (support_max_of_neg C₁ hn hneg).2 k (hsupp.symm ▸ hk)⟩
      · exact hunb₂ ⟨(n : ℚ) - 1, fun k hk ↦
          ((support_and_infinite_of_zero C₁ hn).1 k (hsupp.symm ▸ hk)).2⟩
    obtain ⟨hmem₁, hmin₁⟩ := support_min_of_pos C₁ hn hR₁
    have := hmin₂ _ (hsupp ▸ hmem₁); have := hmin₁ _ (hsupp.symm ▸ hmem₂); linarith

end ShiftedColumnComplex

end ShiftedColumn

end RatParityComplex
