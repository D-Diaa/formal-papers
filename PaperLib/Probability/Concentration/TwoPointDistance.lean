/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.UniformOn
public import PaperLib.Combinatorics.BooleanFunction.ProductMeasure

import TauCeti.MeasureTheory.Integral.Pi

/-!
# Talagrand's Two-Point Distance Inequality and Bernoulli Cube Couplings

Talagrand's two-point disagreement distance on finite product spaces `∀ i : ι, α i`, Talagrand's
exponential moment and self-distance tail inequalities on finite products of finite probability
spaces, and couplings, monotonicity, and uniform coloring marginals for `p`-biased Bernoulli cubes
`ι → Bool`, all proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.twoPointDisagreement`: coordinates on which `x` disagrees with both
  `y` and `z`.
* `PaperLib.ProbabilityTheory.twoPointDist`: Talagrand's two-point distance from `x` to `(A, B)` in
  `ℕ∞`.
* `PaperLib.ProbabilityTheory.twoPointSelfDist`: Talagrand's two-point self-distance
  `twoPointDist x A A`.
* `PaperLib.ProbabilityTheory.bernoulliCubeBitMeasure`: single-bit `p`-biased Bernoulli measure on
  `Bool`.
* `PaperLib.ProbabilityTheory.bernoulliCubeMeasure`: `p`-biased product measure on `ι → Bool`.

## Main results

* `PaperLib.ProbabilityTheory.talagrand_twoPoint_exp_moment`,
  `PaperLib.ProbabilityTheory.talagrand_twoPointSelfDist_tail_prod`,
  `PaperLib.ProbabilityTheory.talagrand_twoPointSelfDist_tail`: Talagrand's two-point exponential
  moment and self-distance tail bounds on finite products of finite probability spaces.
* `PaperLib.ProbabilityTheory.isProbabilityMeasure_bernoulliCubeBitMeasure`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_bernoulliCubeMeasure`,
  `PaperLib.ProbabilityTheory.bernoulliCubeMeasure_real_eq_pBiasedMeasure`,
  `PaperLib.ProbabilityTheory.bernoulliCubeMeasure_or_prod`,
  `PaperLib.ProbabilityTheory.bernoulliCubeMeasure_and_prod`,
  `PaperLib.ProbabilityTheory.bernoulliCubeMeasure_real_mono_of_isUpper`,
  `PaperLib.ProbabilityTheory.bernoulliCubeMeasure_mono_of_isUpper`,
  `PaperLib.ProbabilityTheory.uniformColoring_indicator_map_eq_bernoulliCube`: Bernoulli cube
  probability instances, `p`-biased set-family bridge, union/intersection couplings, stochastic
  monotonicity on upper sets, and uniform coloring indicator marginals.
* `PaperLib.ProbabilityTheory.twoPointSelfDist_finTwo_zero`: two-point self-distance `0` for an
  out-of-set point on `Fin 2 → Bool`.
* `PaperLib.ProbabilityTheory.not_talagrand_twoPoint_div_empty`: sharpness counterexample showing
  that the positivity hypothesis `0 < P.real A` cannot be dropped from the ratio form.

## References

* M. Talagrand, *Concentration of measure and isoperimetric inequalities in product spaces*,
  Publications Mathématiques de l'IHÉS **81** (1995), 73–205, doi:10.1007/BF02699376.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press, Oxford, 2013, Ch. 7,
  doi:10.1093/acprof:oso/9780199535255.001.0001, ISBN 978-0-19-953525-5.

## Tags

Talagrand inequality, two-point distance, product measure, concentration, Bernoulli cube
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### Two-Point Disagreement and Distance API -/

section TwoPointDistance

variable {ι : Type*} [Fintype ι] {α : ι → Type*}

/-- Coordinates on which `x` simultaneously disagrees with both `y` and `z`. -/
@[expose] def twoPointDisagreement [∀ i, DecidableEq (α i)] (x y z : ∀ i, α i) : Finset ι :=
  Finset.univ.filter (fun i ↦ x i ≠ y i ∧ x i ≠ z i)

/-- Definitional unfolding of `twoPointDisagreement`. -/
theorem twoPointDisagreement_def [∀ i, DecidableEq (α i)] (x y z : ∀ i, α i) :
    twoPointDisagreement x y z = Finset.univ.filter (fun i ↦ x i ≠ y i ∧ x i ≠ z i) := rfl

/-- Membership characterization for `twoPointDisagreement`. -/
@[simp, grind =] theorem mem_twoPointDisagreement_iff [∀ i, DecidableEq (α i)]
    {x y z : ∀ i, α i} {i : ι} :
    i ∈ twoPointDisagreement x y z ↔ x i ≠ y i ∧ x i ≠ z i := by
  simp [twoPointDisagreement]

/-- Symmetry of `twoPointDisagreement` in `y` and `z`. -/
theorem twoPointDisagreement_comm [∀ i, DecidableEq (α i)] (x y z : ∀ i, α i) :
    twoPointDisagreement x y z = twoPointDisagreement x z y := by
  ext i; simp [and_comm]

/-- When `x` agrees with the second argument, `twoPointDisagreement` is empty. -/
@[simp] theorem twoPointDisagreement_self_left [∀ i, DecidableEq (α i)] (x z : ∀ i, α i) :
    twoPointDisagreement x x z = ∅ := by
  ext i; simp

/-- When `x` agrees with the third argument, `twoPointDisagreement` is empty. -/
@[simp] theorem twoPointDisagreement_self_right [∀ i, DecidableEq (α i)] (x y : ∀ i, α i) :
    twoPointDisagreement x y x = ∅ := by
  ext i; simp

/-- Talagrand's two-point distance from `x` to `(A, B)` in `ℕ∞` (`⊤` when `A = ∅` or `B = ∅`). -/
@[expose] noncomputable def twoPointDist (x : ∀ i, α i) (A B : Set (∀ i, α i)) : ℕ∞ := by
  classical
  exact sInf {d : ℕ∞ | ∃ y ∈ A, ∃ z ∈ B, d = ((twoPointDisagreement x y z).card : ℕ∞)}

/-- Definitional unfolding of `twoPointDist`. -/
theorem twoPointDist_def [∀ i, DecidableEq (α i)] (x : ∀ i, α i) (A B : Set (∀ i, α i)) :
    twoPointDist x A B =
      sInf {d : ℕ∞ | ∃ y ∈ A, ∃ z ∈ B, d = ((twoPointDisagreement x y z).card : ℕ∞)} := by
  classical
  simp only [twoPointDist]
  congr! with d y hy z hz

/-- Symmetry of `twoPointDist` in its two subset arguments. -/
theorem twoPointDist_comm (x : ∀ i, α i) (A B : Set (∀ i, α i)) :
    twoPointDist x A B = twoPointDist x B A := by
  classical
  simp only [twoPointDist_def]
  congr 1; ext d
  exact ⟨fun ⟨y, hy, z, hz, hd⟩ ↦ ⟨z, hz, y, hy, hd ▸ by rw [twoPointDisagreement_comm]⟩,
    fun ⟨z, hz, y, hy, hd⟩ ↦ ⟨y, hy, z, hz, hd ▸ by rw [twoPointDisagreement_comm]⟩⟩

/-- Talagrand's two-point self-distance `twoPointSelfDist x A = twoPointDist x A A`. -/
@[expose] noncomputable def twoPointSelfDist (x : ∀ i, α i) (A : Set (∀ i, α i)) : ℕ∞ :=
  twoPointDist x A A

/-- Definitional unfolding of `twoPointSelfDist`. -/
theorem twoPointSelfDist_def (x : ∀ i, α i) (A : Set (∀ i, α i)) :
    twoPointSelfDist x A = twoPointDist x A A := rfl

/-- The two-point distance with an empty left set is `⊤`. -/
@[simp, grind =] theorem twoPointDist_empty_left (x : ∀ i, α i) (B : Set (∀ i, α i)) :
    twoPointDist x ∅ B = ⊤ := by
  classical
  rw [twoPointDist_def, show {d : ℕ∞ | ∃ y ∈ (∅ : Set (∀ i, α i)), ∃ z ∈ B,
      d = ((twoPointDisagreement x y z).card : ℕ∞)} = ∅ by ext; simp]
  simp

/-- The two-point distance with an empty right set is `⊤`. -/
@[simp, grind =] theorem twoPointDist_empty_right (x : ∀ i, α i) (A : Set (∀ i, α i)) :
    twoPointDist x A ∅ = ⊤ := by
  rw [twoPointDist_comm, twoPointDist_empty_left]

/-- The two-point self-distance to the empty set is `⊤`. -/
@[simp, grind =] theorem twoPointSelfDist_empty (x : ∀ i, α i) :
    twoPointSelfDist x (∅ : Set (∀ i, α i)) = ⊤ :=
  twoPointDist_empty_left x ∅

/-- If `x ∈ A` and `B` is nonempty, then `twoPointDist x A B = 0`. -/
theorem twoPointDist_of_mem_left {x : ∀ i, α i} {A B : Set (∀ i, α i)}
    (hx : x ∈ A) (hB : B.Nonempty) : twoPointDist x A B = 0 := by
  classical
  rcases hB with ⟨z, hz⟩
  refine le_antisymm ?_ bot_le
  rw [twoPointDist_def]; exact sInf_le ⟨x, hx, z, hz, by simp⟩

/-- If `x ∈ B` and `A` is nonempty, then `twoPointDist x A B = 0`. -/
theorem twoPointDist_of_mem_right {x : ∀ i, α i} {A B : Set (∀ i, α i)}
    (hA : A.Nonempty) (hx : x ∈ B) : twoPointDist x A B = 0 := by
  rw [twoPointDist_comm]; exact twoPointDist_of_mem_left hx hA

/-- If `x ∈ A`, then `twoPointSelfDist x A = 0`. -/
@[simp, grind =] theorem twoPointSelfDist_of_mem {x : ∀ i, α i} {A : Set (∀ i, α i)}
    (hx : x ∈ A) : twoPointSelfDist x A = 0 :=
  twoPointDist_of_mem_left hx ⟨x, hx⟩

/-- Antitonicity of `twoPointDist` in both subset arguments. -/
theorem twoPointDist_antitone (x : ∀ i, α i) {A A' B B' : Set (∀ i, α i)}
    (hA : A' ⊆ A) (hB : B' ⊆ B) : twoPointDist x A B ≤ twoPointDist x A' B' := by
  classical
  simp only [twoPointDist_def]
  exact sInf_le_sInf fun _ ⟨y, hy, z, hz, hd⟩ ↦ ⟨y, hA hy, z, hB hz, hd⟩

/-- `twoPointDist x A B` is `⊤` if and only if `A = ∅` or `B = ∅`. -/
@[simp, grind =] theorem twoPointDist_eq_top_iff {x : ∀ i, α i} {A B : Set (∀ i, α i)} :
    twoPointDist x A B = ⊤ ↔ A = ∅ ∨ B = ∅ := by
  classical
  constructor
  · intro h
    by_contra hne
    rw [not_or] at hne
    obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hne.1
    obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hne.2
    have hle : twoPointDist x A B ≤ ((twoPointDisagreement x y z).card : ℕ∞) := by
      rw [twoPointDist_def]; exact sInf_le ⟨y, hy, z, hz, rfl⟩
    rw [h] at hle; exact (ENat.natCast_lt_top _).not_ge hle
  · rintro (rfl | rfl) <;> simp

/-- `twoPointDist x A B` is finite if and only if both `A` and `B` are nonempty. -/
theorem twoPointDist_ne_top_iff {x : ∀ i, α i} {A B : Set (∀ i, α i)} :
    twoPointDist x A B ≠ ⊤ ↔ A.Nonempty ∧ B.Nonempty := by
  rw [ne_eq, twoPointDist_eq_top_iff, not_or, Set.nonempty_iff_ne_empty,
    Set.nonempty_iff_ne_empty]

/-- For nonempty sets `A` and `B`, `twoPointDist x A B` is at most `Fintype.card ι`. -/
theorem twoPointDist_le_card {x : ∀ i, α i} {A B : Set (∀ i, α i)}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    twoPointDist x A B ≤ Fintype.card ι := by
  classical
  rcases hA with ⟨y, hy⟩; rcases hB with ⟨z, hz⟩
  rw [twoPointDist_def]
  refine (sInf_le (s := {d : ℕ∞ | ∃ y ∈ A, ∃ z ∈ B,
    d = ((twoPointDisagreement x y z).card : ℕ∞)}) ⟨y, hy, z, hz, rfl⟩).trans ?_
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- Unconditionally, `(twoPointDist x A B).toNat ≤ Fintype.card ι`. -/
theorem toNat_twoPointDist_le_card (x : ∀ i, α i) (A B : Set (∀ i, α i)) :
    (twoPointDist x A B).toNat ≤ Fintype.card ι := by
  by_cases h : A.Nonempty ∧ B.Nonempty
  · exact ENat.toNat_le_of_le_natCast (twoPointDist_le_card h.1 h.2)
  · rcases not_and_or.mp h with hA | hB <;>
      [rw [Set.not_nonempty_iff_eq_empty.mp hA, twoPointDist_empty_left];
       rw [Set.not_nonempty_iff_eq_empty.mp hB, twoPointDist_empty_right]] <;> simp

/-- Reindexing invariance of `twoPointDist` under `Equiv.piCongrLeft`. -/
theorem twoPointDist_piCongrLeft {κ : Type*} [Fintype κ] (e : κ ≃ ι)
    (x : ∀ j : κ, α (e j)) (A B : Set (∀ i, α i)) :
    twoPointDist (Equiv.piCongrLeft α e x) A B =
      twoPointDist x (Equiv.piCongrLeft α e ⁻¹' A) (Equiv.piCongrLeft α e ⁻¹' B) := by
  classical
  let φ := Equiv.piCongrLeft α e
  have hcard : ∀ y' z' : ∀ j : κ, α (e j),
      (twoPointDisagreement (φ x) (φ y') (φ z')).card = (twoPointDisagreement x y' z').card := by
    intro y' z'
    refine Finset.card_bij (fun i _ ↦ e.symm i)
      (fun i hi ↦ by simpa [φ, Equiv.piCongrLeft_apply] using hi)
      (fun _ _ _ _ h ↦ e.symm.injective h)
      (fun j hj ↦ ⟨e j, by simpa [φ, mem_twoPointDisagreement_iff] using hj,
        e.symm_apply_apply j⟩)
  rw [twoPointDist_def, twoPointDist_def]
  congr 1; ext d; constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    exact ⟨φ.symm y, by simpa [φ] using hy, φ.symm z, by simpa [φ] using hz,
      congrArg Nat.cast (by simpa [φ] using hcard (φ.symm y) (φ.symm z))⟩
  · rintro ⟨y', hy', z', hz', rfl⟩
    exact ⟨φ y', hy', φ z', hz', congrArg Nat.cast (hcard y' z').symm⟩

/-- Strict upper-bound characterization of `twoPointDist`. -/
theorem twoPointDist_lt_iff [∀ i, DecidableEq (α i)] {d : ℕ∞} {x : ∀ i, α i}
    {A B : Set (∀ i, α i)} :
    twoPointDist x A B < d ↔ ∃ y ∈ A, ∃ z ∈ B, ((twoPointDisagreement x y z).card : ℕ∞) < d := by
  rw [twoPointDist_def, sInf_lt_iff]
  exact ⟨fun ⟨_, ⟨y, hy, z, hz, rfl⟩, h⟩ ↦ ⟨y, hy, z, hz, h⟩,
    fun ⟨y, hy, z, hz, h⟩ ↦ ⟨_, ⟨y, hy, z, hz, rfl⟩, h⟩⟩

/-- Lower-bound characterization of `twoPointDist`. -/
theorem le_twoPointDist_iff [∀ i, DecidableEq (α i)] {d : ℕ∞} {x : ∀ i, α i}
    {A B : Set (∀ i, α i)} :
    d ≤ twoPointDist x A B ↔ ∀ y ∈ A, ∀ z ∈ B, d ≤ ((twoPointDisagreement x y z).card : ℕ∞) := by
  rw [twoPointDist_def, le_sInf_iff]
  exact ⟨fun h y hy z hz ↦ h _ ⟨y, hy, z, hz, rfl⟩,
    fun h _ ⟨y, hy, z, hz, hd⟩ ↦ hd ▸ h y hy z hz⟩

/-- Lower-bound characterization of `twoPointSelfDist`. -/
theorem le_twoPointSelfDist_iff [∀ i, DecidableEq (α i)] {d : ℕ∞} {x : ∀ i, α i}
    {A : Set (∀ i, α i)} :
    d ≤ twoPointSelfDist x A ↔
      ∀ y ∈ A, ∀ z ∈ A, d ≤ ((twoPointDisagreement x y z).card : ℕ∞) :=
  le_twoPointDist_iff

end TwoPointDistance

/-! ### Talagrand's Two-Point Exponential Moment and Tail Concentration Inequalities -/

section TalagrandTwoPoint

private lemma inv_le_three_sub_two_mul {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t ≤ 1) :
    1 / t ≤ 3 - 2 * t := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (by linarith : 0 ≤ 2 * t - 1)]

private lemma three_sub_two_mul_mul_sq_le_one {m : ℝ} (hm : 0 ≤ m) :
    (3 - 2 * m) * m ^ 2 ≤ 1 := by
  nlinarith [mul_nonneg (sq_nonneg (1 - m)) (by linarith : 0 ≤ 1 + 2 * m)]

private lemma nonempty_of_measureReal_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Set Ω} (h : 0 < P.real S) : S.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at h
  exact lt_irrefl 0 h

private lemma card_twoPointDisagreement_insertNth_eq {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, DecidableEq (α i)] (a b c : α 0)
    (x' y' z' : ∀ j : Fin n, α ((0 : Fin (n + 1)).succAbove j)) :
    (twoPointDisagreement (Fin.insertNth 0 a x') (Fin.insertNth 0 b y')
      (Fin.insertNth 0 c z')).card =
      (if a ≠ b ∧ a ≠ c then 1 else 0) + (twoPointDisagreement x' y' z').card := by
  rw [twoPointDisagreement_def, Finset.card_filter, Fin.sum_univ_succAbove _ 0,
    twoPointDisagreement_def, Finset.card_filter]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

private lemma twoPointDist_insertNth_le_add_ite {n : ℕ} {α : Fin (n + 1) → Type*}
    {A B : Set (∀ i, α i)} (a b c : α 0)
    (x' : ∀ j : Fin n, α ((0 : Fin (n + 1)).succAbove j)) (k : ℕ)
    (hk : a ≠ b ∧ a ≠ c → 1 ≤ k) :
    twoPointDist (Fin.insertNth 0 a x') A B ≤
      twoPointDist x' {y' | Fin.insertNth 0 b y' ∈ A} {z' | Fin.insertNth 0 c z' ∈ B} + k := by
  classical
  by_cases hne : ({y' | Fin.insertNth 0 b y' ∈ A}).Nonempty ∧
      ({z' | Fin.insertNth 0 c z' ∈ B}).Nonempty
  · rw [twoPointDist_def (x := x')]; conv_rhs => rw [add_comm]
    rw [ENat.add_sInf]; refine le_iInf fun d ↦ le_iInf ?_
    rintro ⟨y', hy', z', hz', rfl⟩
    conv_rhs => rw [add_comm]
    rw [twoPointDist_def (x := Fin.insertNth 0 a x')]
    refine (sInf_le (s := {d : ℕ∞ | ∃ y ∈ A, ∃ z ∈ B,
      d = ((twoPointDisagreement (Fin.insertNth 0 a x') y z).card : ℕ∞)})
      ⟨Fin.insertNth 0 b y', hy', Fin.insertNth 0 c z', hz', rfl⟩).trans ?_
    rw [card_twoPointDisagreement_insertNth_eq]; norm_cast
    split_ifs with h <;> [have := hk h; skip] <;> omega
  · rcases not_and_or.mp hne with h1 | h2 <;>
      [rw [Set.not_nonempty_iff_eq_empty.mp h1, twoPointDist_empty_left];
       rw [Set.not_nonempty_iff_eq_empty.mp h2, twoPointDist_empty_right]] <;> simp

private lemma two_pow_toNat_le_of_add_ite {d₁ d₂ : ℕ∞} (hd₂ : d₂ ≠ ⊤) {k : ℕ}
    (h : d₁ ≤ d₂ + k) : (2 : ℝ) ^ d₁.toNat ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ d₂.toNat := by
  have hd_le : d₁.toNat ≤ k + d₂.toNat := by
    refine ENat.toNat_le_of_le_natCast (h.trans_eq ?_)
    push_cast; rw [ENat.natCast_toNat hd₂]; ring
  exact (pow_le_pow_right₀ (by norm_num) hd_le).trans_eq (pow_add 2 k d₂.toNat)

private lemma measureReal_pi_succ_eq_integral {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] (S : Set (∀ i, α i)) :
    (Measure.pi μ).real S = ∫ a : α 0,
      (Measure.pi fun j : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove j)).real
        {x' | Fin.insertNth 0 a x' ∈ S} ∂(μ 0) := by
  classical
  let e₀ := MeasurableEquiv.piFinSuccAbove α 0
  let μ' := fun j : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove j)
  rw [← integral_indicator_one (Set.Finite.measurableSet (Set.toFinite S)),
    ← (measurePreserving_piFinSuccAbove μ 0).symm.integral_comp']
  let g : α 0 × (∀ j : Fin n, α ((0 : Fin (n + 1)).succAbove j)) → ℝ :=
    fun p ↦ S.indicator (fun _ ↦ (1 : ℝ)) (e₀.symm p)
  change ∫ p, g p ∂((μ 0).prod (Measure.pi μ')) = _
  rw [integral_prod g Integrable.of_finite]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
  have heq : (fun x' : ∀ j : Fin n, α ((0 : Fin (n + 1)).succAbove j) ↦ g (a, x')) =
      ({x' | Fin.insertNth 0 a x' ∈ S} : Set _).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x'; change S.indicator (fun _ ↦ (1 : ℝ)) (Fin.insertNth 0 a x') = _
    by_cases hx : Fin.insertNth 0 a x' ∈ S
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show x' ∈ {x' | Fin.insertNth 0 a x' ∈ S}
        from hx)]
    · rw [Set.indicator_of_notMem hx,
        Set.indicator_of_notMem (show x' ∉ {x' | Fin.insertNth 0 a x' ∈ S} from hx)]
  dsimp only; rw [heq]; exact integral_indicator_one (Set.Finite.measurableSet (Set.toFinite _))

private lemma fiber_twoPoint_exp_bound {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (μ' : ∀ j : Fin n, Measure (α ((0 : Fin (n + 1)).succAbove j)))
    [∀ j, IsProbabilityMeasure (μ' j)]
    {A B : Set (∀ i, α i)} (a b c : α 0) (k : ℕ) (hk : a ≠ b ∧ a ≠ c → 1 ≤ k)
    (hA_pos : 0 < (Measure.pi μ').real {y' | Fin.insertNth 0 b y' ∈ A})
    (hB_pos : 0 < (Measure.pi μ').real {z' | Fin.insertNth 0 c z' ∈ B})
    (hih : (Measure.pi μ').real {y' | Fin.insertNth 0 b y' ∈ A} *
        (Measure.pi μ').real {z' | Fin.insertNth 0 c z' ∈ B} *
        ∫ x', (2 : ℝ) ^ (twoPointDist x' {y' | Fin.insertNth 0 b y' ∈ A}
          {z' | Fin.insertNth 0 c z' ∈ B}).toNat ∂(Measure.pi μ') ≤ 1) :
    ∫ x', (2 : ℝ) ^ (twoPointDist (Fin.insertNth 0 a x') A B).toNat ∂(Measure.pi μ') ≤
      (2 : ℝ) ^ k / ((Measure.pi μ').real {y' | Fin.insertNth 0 b y' ∈ A} *
        (Measure.pi μ').real {z' | Fin.insertNth 0 c z' ∈ B}) := by
  let P' := Measure.pi μ'
  let sA : Set _ := {y' | Fin.insertNth 0 b y' ∈ A}
  let sB : Set _ := {z' | Fin.insertNth 0 c z' ∈ B}
  have hint_le := (integral_mono (Integrable.of_finite (μ := P'))
    ((Integrable.of_finite (μ := P')).const_mul ((2 : ℝ) ^ k)) fun x' ↦
    two_pow_toNat_le_of_add_ite
      (twoPointDist_ne_top_iff.mpr ⟨nonempty_of_measureReal_pos hA_pos,
        nonempty_of_measureReal_pos hB_pos⟩)
      (twoPointDist_insertNth_le_add_ite a b c x' k hk)).trans_eq (integral_const_mul _ _)
  have hdiv : ∫ x', (2 : ℝ) ^ (twoPointDist x' sA sB).toNat ∂P' ≤
      1 / (P'.real sA * P'.real sB) := (le_div_iff₀' (mul_pos hA_pos hB_pos)).mpr hih
  calc ∫ x', (2 : ℝ) ^ (twoPointDist (Fin.insertNth 0 a x') A B).toNat ∂P'
      ≤ (2 : ℝ) ^ k * (1 / (P'.real sA * P'.real sB)) :=
        hint_le.trans (mul_le_mul_of_nonneg_left hdiv (by positivity))
    _ = (2 : ℝ) ^ k / (P'.real sA * P'.real sB) := by ring

private lemma sup'_pos_of_integral_pos {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hint : 0 < ∫ a, f a ∂μ)
    (hne : (Finset.univ : Finset Ω).Nonempty) :
    0 < Finset.univ.sup' hne f := by
  by_contra hle
  have h0 : ∫ a, f a ∂μ ≤ 0 :=
    (integral_mono Integrable.of_finite (integrable_const (Finset.univ.sup' hne f)) fun a ↦
      Finset.le_sup' f (Finset.mem_univ a)).trans
      (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]; exact not_lt.mp hle)
  linarith

private lemma talagrand_twoPoint_exp_moment_fin :
    ∀ (n : ℕ) {α : Fin n → Type*} [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)]
      [∀ i, MeasurableSingletonClass (α i)]
      (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
      {A B : Set (∀ i, α i)}, A.Nonempty → B.Nonempty →
      (Measure.pi μ).real A * (Measure.pi μ).real B *
        ∫ x, (2 : ℝ) ^ (twoPointDist x A B).toNat ∂(Measure.pi μ) ≤ 1 := by
  intro n
  induction n with
  | zero =>
    intro α _ _ _ μ _ A B ⟨y₀, hy₀⟩ ⟨z₀, hz₀⟩
    have hfun : (fun x : ∀ i : Fin 0, α i ↦ (2 : ℝ) ^ (twoPointDist x A B).toNat) =
        fun _ ↦ (1 : ℝ) := by
      ext x
      have hxA : x ∈ A := by rwa [show x = y₀ from funext fun i ↦ Fin.elim0 i]
      have hxB : x ∈ B := by rwa [show x = z₀ from funext fun i ↦ Fin.elim0 i]
      simp [twoPointDist_of_mem_left hxA ⟨x, hxB⟩]
    rw [hfun, integral_const, probReal_univ, smul_eq_mul, mul_one, mul_one]
    exact (mul_le_mul ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
      ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
      measureReal_nonneg zero_le_one).trans_eq (one_mul 1)
  | succ n ih =>
    intro α _ _ _ μ _ A B _ _
    let P := Measure.pi μ
    by_cases hA0 : P.real A = 0
    · change P.real A * P.real B * _ ≤ 1; rw [hA0, zero_mul, zero_mul]; exact zero_le_one
    by_cases hB0 : P.real B = 0
    · change P.real A * P.real B * _ ≤ 1; rw [hB0, mul_zero, zero_mul]; exact zero_le_one
    -- Step 1: Decompose coordinate-0 slices and find maximal slice measures `Mf` and `Mg`.
    let μ' := fun j : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove j)
    let P' := Measure.pi μ'
    let sliceA : α 0 → Set _ := fun a ↦ {x' | Fin.insertNth 0 a x' ∈ A}
    let sliceB : α 0 → Set _ := fun a ↦ {x' | Fin.insertNth 0 a x' ∈ B}
    let f : α 0 → ℝ := fun a ↦ P'.real (sliceA a)
    let g : α 0 → ℝ := fun a ↦ P'.real (sliceB a)
    have hA_int : P.real A = ∫ a, f a ∂(μ 0) := measureReal_pi_succ_eq_integral μ A
    have hB_int : P.real B = ∫ a, g a ∂(μ 0) := measureReal_pi_succ_eq_integral μ B
    have hA_int_pos : 0 < ∫ a, f a ∂(μ 0) :=
      hA_int ▸ lt_of_le_of_ne measureReal_nonneg (Ne.symm hA0)
    have hB_int_pos : 0 < ∫ a, g a ∂(μ 0) :=
      hB_int ▸ lt_of_le_of_ne measureReal_nonneg (Ne.symm hB0)
    have hα0 : Nonempty (α 0) := by
      by_contra h
      have := not_nonempty_iff.mp h; simp only [integral_of_isEmpty] at hA_int_pos
      exact lt_irrefl 0 hA_int_pos
    let _ : Fintype (α 0) := Fintype.ofFinite (α 0)
    have huniv_ne : (Finset.univ : Finset (α 0)).Nonempty := Finset.univ_nonempty
    let Mf := Finset.univ.sup' huniv_ne f; let Mg := Finset.univ.sup' huniv_ne g
    obtain ⟨af, _, hfaf_eq⟩ := Finset.exists_mem_eq_sup' huniv_ne f
    obtain ⟨ag, _, hgag_eq⟩ := Finset.exists_mem_eq_sup' huniv_ne g
    have hMf_pos : 0 < Mf := sup'_pos_of_integral_pos hA_int_pos huniv_ne
    have hMg_pos : 0 < Mg := sup'_pos_of_integral_pos hB_int_pos huniv_ne
    have hfaf_pos : 0 < P'.real (sliceA af) := by change 0 < f af; linarith
    have hgag_pos : 0 < P'.real (sliceB ag) := by change 0 < g ag; linarith
    have hAaf_ne := nonempty_of_measureReal_pos hfaf_pos
    have hBag_ne := nonempty_of_measureReal_pos hgag_pos
    -- Step 2: Bound each coordinate-0 fiber exponential moment via `t a ∈ [1 / 2, 1]`.
    let t : α 0 → ℝ := fun a ↦ max (f a / Mf) (max (g a / Mg) (1 / 2))
    have ht_lo : ∀ a, 1 / 2 ≤ t a := fun a ↦ (le_max_right _ _).trans (le_max_right _ _)
    have ht_hi : ∀ a, t a ≤ 1 := fun a ↦ max_le
      ((div_le_one hMf_pos).mpr (Finset.le_sup' f (Finset.mem_univ a)))
      (max_le ((div_le_one hMg_pos).mpr (Finset.le_sup' g (Finset.mem_univ a))) (by norm_num))
    have hfiber : ∀ a : α 0,
        ∫ x', (2 : ℝ) ^ (twoPointDist (Fin.insertNth 0 a x') A B).toNat ∂P' ≤
          (1 / (Mf * Mg)) * (3 - 2 * t a) := fun a ↦ by
      have hint_main : ∫ x', (2 : ℝ) ^ (twoPointDist (Fin.insertNth 0 a x') A B).toNat ∂P' ≤
          (1 / (Mf * Mg)) * (1 / t a) := by
        rcases le_total (max (g a / Mg) (1 / 2)) (f a / Mf) with hmax1 | hmax1
        · have ht_eq : t a = f a / Mf := max_eq_left hmax1
          have hfa_pos : 0 < f a :=
            (div_pos_iff_of_pos_right hMf_pos).mp (by linarith [(le_max_right _ _).trans hmax1])
          refine (fiber_twoPoint_exp_bound μ' a a ag 0 (fun h ↦ absurd rfl h.1)
            hfa_pos hgag_pos (ih μ' (nonempty_of_measureReal_pos hfa_pos) hBag_ne)).trans_eq ?_
          change (2 : ℝ) ^ 0 / (f a * g ag) = _
          rw [← hgag_eq, ht_eq]
          change (2 : ℝ) ^ 0 / (f a * Mg) = (1 / (Mf * Mg)) * (1 / (f a / Mf))
          field_simp [hMf_pos.ne', hMg_pos.ne', hfa_pos.ne']
        · have ht_eq1 : t a = max (g a / Mg) (1 / 2) := max_eq_right hmax1
          rcases le_total (1 / 2) (g a / Mg) with hmax2 | hmax2
          · have ht_eq : t a = g a / Mg := ht_eq1.trans (max_eq_left hmax2)
            have hga_pos : 0 < g a := (div_pos_iff_of_pos_right hMg_pos).mp (by linarith)
            refine (fiber_twoPoint_exp_bound μ' a af a 0 (fun h ↦ absurd rfl h.2)
              hfaf_pos hga_pos (ih μ' hAaf_ne (nonempty_of_measureReal_pos hga_pos))).trans_eq ?_
            change (2 : ℝ) ^ 0 / (f af * g a) = _
            rw [← hfaf_eq, ht_eq]
            change (2 : ℝ) ^ 0 / (Mf * g a) = (1 / (Mf * Mg)) * (1 / (g a / Mg))
            field_simp [hMf_pos.ne', hMg_pos.ne', hga_pos.ne']
          · have ht_eq : t a = 1 / 2 := ht_eq1.trans (max_eq_right hmax2)
            refine (fiber_twoPoint_exp_bound μ' a af ag 1 (fun _ ↦ le_rfl)
              hfaf_pos hgag_pos (ih μ' hAaf_ne hBag_ne)).trans_eq ?_
            change (2 : ℝ) ^ 1 / (f af * g ag) = _
            rw [← hfaf_eq, ← hgag_eq, ht_eq]; norm_num; ring
      exact hint_main.trans (mul_le_mul_of_nonneg_left
        (inv_le_three_sub_two_mul (ht_lo a) (ht_hi a)) (by positivity))
    -- Step 3: Integrate the fiber bound against `m := ∫ a, t a ∂(μ 0)`.
    let m : ℝ := ∫ a, t a ∂(μ 0)
    have hm_nonneg : 0 ≤ m := integral_nonneg fun a ↦ le_trans (by norm_num) (ht_lo a)
    have hA_le_m : P.real A ≤ m * Mf := (div_le_iff₀ hMf_pos).mp <|
      (hA_int ▸ (integral_div Mf f).symm) ▸ integral_mono Integrable.of_finite
        Integrable.of_finite fun a ↦ le_max_left _ _
    have hB_le_m : P.real B ≤ m * Mg := (div_le_iff₀ hMg_pos).mp <|
      (hB_int ▸ (integral_div Mg g).symm) ▸ integral_mono Integrable.of_finite
        Integrable.of_finite fun a ↦ (le_max_left _ _).trans (le_max_right _ _)
    let e₀ := MeasurableEquiv.piFinSuccAbove α 0
    have hint_total : ∫ x, (2 : ℝ) ^ (twoPointDist x A B).toNat ∂P ≤
        (1 / (Mf * Mg)) * (3 - 2 * m) := by
      rw [← (measurePreserving_piFinSuccAbove μ 0).symm.integral_comp',
        integral_prod (fun p ↦ (2 : ℝ) ^ (twoPointDist (e₀.symm p) A B).toNat)
          Integrable.of_finite]
      calc ∫ a, ∫ x', (2 : ℝ) ^ (twoPointDist (e₀.symm (a, x')) A B).toNat ∂P' ∂(μ 0)
          ≤ ∫ a, (1 / (Mf * Mg)) * (3 - 2 * t a) ∂(μ 0) :=
            integral_mono Integrable.of_finite Integrable.of_finite hfiber
        _ = (1 / (Mf * Mg)) * (3 - 2 * m) := by
            rw [integral_const_mul, integral_sub (integrable_const _)
              ((Integrable.of_finite (μ := μ 0)).const_mul _),
              integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
    -- Step 4: Combine measure and exponential-moment bounds via `(3 - 2m) * m^2 ≤ 1`.
    have hAB_le : P.real A * P.real B ≤ m ^ 2 * (Mf * Mg) :=
      (mul_le_mul hA_le_m hB_le_m measureReal_nonneg (mul_nonneg hm_nonneg hMf_pos.le)).trans_eq
        (by ring)
    calc P.real A * P.real B * ∫ x, (2 : ℝ) ^ (twoPointDist x A B).toNat ∂P
        ≤ (m ^ 2 * (Mf * Mg)) * ((1 / (Mf * Mg)) * (3 - 2 * m)) :=
          mul_le_mul hAB_le hint_total (integral_nonneg fun _ ↦ by positivity)
            (mul_nonneg (sq_nonneg m) (mul_pos hMf_pos hMg_pos).le)
      _ = (3 - 2 * m) * m ^ 2 := by field_simp [(mul_pos hMf_pos hMg_pos).ne']
      _ ≤ 1 := three_sub_two_mul_mul_sq_le_one hm_nonneg

/-- **Talagrand's two-point exponential moment inequality**: on any finite product of finite
probability spaces, nonempty subsets `A` and `B` satisfy
`(Measure.pi μ).real A * (Measure.pi μ).real B *
  ∫ x, (2 : ℝ) ^ (twoPointDist x A B).toNat ∂(Measure.pi μ) ≤ 1`. -/
theorem talagrand_twoPoint_exp_moment {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {A B : Set (∀ i, α i)} (hA : A.Nonempty) (hB : B.Nonempty) :
    (Measure.pi μ).real A * (Measure.pi μ).real B *
      ∫ x, (2 : ℝ) ^ (twoPointDist x A B).toNat ∂(Measure.pi μ) ≤ 1 := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let φ := MeasurableEquiv.piCongrLeft α e
  have hmp := measurePreserving_piCongrLeft μ e
  have hA_pre : (Measure.pi fun j ↦ μ (e j)).real (φ ⁻¹' A) = (Measure.pi μ).real A := by
    rw [Measure.real, Measure.real,
      hmp.measure_preimage (Set.Finite.measurableSet (Set.toFinite A)).nullMeasurableSet]
  have hB_pre : (Measure.pi fun j ↦ μ (e j)).real (φ ⁻¹' B) = (Measure.pi μ).real B := by
    rw [Measure.real, Measure.real,
      hmp.measure_preimage (Set.Finite.measurableSet (Set.toFinite B)).nullMeasurableSet]
  have hint_eq :
      ∫ x, (2 : ℝ) ^ (twoPointDist x A B).toNat ∂(Measure.pi μ) =
        ∫ x', (2 : ℝ) ^ (twoPointDist x' (φ ⁻¹' A) (φ ⁻¹' B)).toNat
          ∂(Measure.pi fun j ↦ μ (e j)) := by
    rw [← hmp.integral_comp']
    refine integral_congr_ae (Filter.Eventually.of_forall fun x' ↦ ?_)
    dsimp only [φ]; rw [MeasurableEquiv.coe_piCongrLeft, twoPointDist_piCongrLeft e x' A B]
  rw [← hA_pre, ← hB_pre, hint_eq]
  obtain ⟨y, hy⟩ := hA; obtain ⟨z, hz⟩ := hB
  exact talagrand_twoPoint_exp_moment_fin (Fintype.card ι) (fun j ↦ μ (e j))
    ⟨φ.symm y, by simpa using hy⟩ ⟨φ.symm z, by simpa using hz⟩

/-- **Talagrand's two-point self-distance tail bound (product form)**: for every `A` and `k ≥ 0`,
`((Measure.pi μ).real A) ^ 2 * (Measure.pi μ).real {x | k ≤ ((twoPointSelfDist x A).toNat : ℝ)} ≤
  (2 : ℝ) ^ (-k)`. -/
theorem talagrand_twoPointSelfDist_tail_prod {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {A : Set (∀ i, α i)} {k : ℝ} (_hk : 0 ≤ k) :
    ((Measure.pi μ).real A) ^ 2 *
        (Measure.pi μ).real {x | k ≤ ((twoPointSelfDist x A).toNat : ℝ)} ≤
      (2 : ℝ) ^ (-k) := by
  by_cases hA_ne : A.Nonempty
  · let P := Measure.pi μ
    let f : (∀ i, α i) → ℝ := fun x ↦ (2 : ℝ) ^ (twoPointSelfDist x A).toNat
    have hsub : {x | k ≤ ((twoPointSelfDist x A).toNat : ℝ)} ⊆ {x | (2 : ℝ) ^ k ≤ f x} :=
      fun x hx ↦ by
        simp only [Set.mem_ofPred_eq, f] at hx ⊢
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hx).trans_eq (Real.rpow_natCast 2 _)
    have hmarkov : (2 : ℝ) ^ k * P.real {x | k ≤ ((twoPointSelfDist x A).toNat : ℝ)} ≤
        ∫ x, f x ∂P :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub)
        (Real.rpow_pos_of_pos (by norm_num) k).le).trans
        (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun _ ↦ by positivity)
          Integrable.of_finite _)
    have hprod : (2 : ℝ) ^ k *
        ((P.real A) ^ 2 * P.real {x | k ≤ ((twoPointSelfDist x A).toNat : ℝ)}) ≤ 1 := by
      rw [mul_left_comm]
      refine (mul_le_mul_of_nonneg_left hmarkov (sq_nonneg _)).trans ?_
      simpa [sq, f, twoPointSelfDist_def] using talagrand_twoPoint_exp_moment μ hA_ne hA_ne
    simpa [one_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] using
      (le_div_iff₀' (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) k)).mpr hprod
  · rw [Set.not_nonempty_iff_eq_empty.mp hA_ne, measureReal_empty, sq, zero_mul, zero_mul]
    exact (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-k)).le

/-- **Talagrand's two-point self-distance tail bound (ratio form)**:
when `0 < (Measure.pi μ).real A` and `0 ≤ k`,
`(Measure.pi μ).real {x | k ≤ ((twoPointSelfDist x A).toNat : ℝ)} ≤
  (2 : ℝ) ^ (-k) / ((Measure.pi μ).real A) ^ 2`. -/
theorem talagrand_twoPointSelfDist_tail {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {A : Set (∀ i, α i)} (hA : 0 < (Measure.pi μ).real A) {k : ℝ} (hk : 0 ≤ k) :
    (Measure.pi μ).real {x | k ≤ ((twoPointSelfDist x A).toNat : ℝ)} ≤
      (2 : ℝ) ^ (-k) / ((Measure.pi μ).real A) ^ 2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hA), mul_comm]; exact talagrand_twoPointSelfDist_tail_prod μ hk

end TalagrandTwoPoint

/-! ### Bernoulli Cube Measures, Couplings, Monotonicity, and Coloring Marginals -/

section BernoulliCube

/-- Single-bit Bernoulli measure on `Bool` assigning `ENNReal.ofReal p` to `true` and
`ENNReal.ofReal (1 - p)` to `false`. -/
@[expose] noncomputable def bernoulliCubeBitMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

/-- Definitional unfolding of `bernoulliCubeBitMeasure`. -/
theorem bernoulliCubeBitMeasure_def (p : ℝ) :
    bernoulliCubeBitMeasure p =
      ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false := rfl

/-- When `p ∈ [0, 1]`, `bernoulliCubeBitMeasure p` is a probability measure. -/
theorem isProbabilityMeasure_bernoulliCubeBitMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliCubeBitMeasure p) :=
  ⟨by simp [bernoulliCubeBitMeasure_def, ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]⟩

/-- Mass of `{true}` under `bernoulliCubeBitMeasure p`. -/
@[simp] theorem bernoulliCubeBitMeasure_true (p : ℝ) :
    bernoulliCubeBitMeasure p {true} = ENNReal.ofReal p := by simp [bernoulliCubeBitMeasure_def]

/-- Mass of `{false}` under `bernoulliCubeBitMeasure p`. -/
@[simp] theorem bernoulliCubeBitMeasure_false (p : ℝ) :
    bernoulliCubeBitMeasure p {false} = ENNReal.ofReal (1 - p) := by
  simp [bernoulliCubeBitMeasure_def]

/-- Real mass of `{true}` under `bernoulliCubeBitMeasure p` when `0 ≤ p`. -/
@[simp] theorem bernoulliCubeBitMeasure_real_true {p : ℝ} (hp0 : 0 ≤ p) :
    (bernoulliCubeBitMeasure p).real {true} = p := by simp [Measure.real, ENNReal.toReal_ofReal hp0]

/-- Real mass of `{false}` under `bernoulliCubeBitMeasure p` when `p ≤ 1`. -/
@[simp] theorem bernoulliCubeBitMeasure_real_false {p : ℝ} (hp1 : p ≤ 1) :
    (bernoulliCubeBitMeasure p).real {false} = 1 - p := by
  simp [Measure.real, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

/-- The `p`-biased product measure on the Boolean cube `ι → Bool`. -/
@[expose] noncomputable def bernoulliCubeMeasure (ι : Type*) [Fintype ι] (p : ℝ) :
    Measure (ι → Bool) :=
  Measure.pi fun _ : ι ↦ bernoulliCubeBitMeasure p

/-- Definitional unfolding of `bernoulliCubeMeasure`. -/
theorem bernoulliCubeMeasure_def (ι : Type*) [Fintype ι] (p : ℝ) :
    bernoulliCubeMeasure ι p = Measure.pi fun _ : ι ↦ bernoulliCubeBitMeasure p := rfl

/-- When `p ∈ [0, 1]`, `bernoulliCubeMeasure ι p` is a probability measure. -/
theorem isProbabilityMeasure_bernoulliCubeMeasure (ι : Type*) [Fintype ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliCubeMeasure ι p) := by
  have := isProbabilityMeasure_bernoulliCubeBitMeasure hp0 hp1
  rw [bernoulliCubeMeasure_def]; infer_instance

/-- Singleton `ℝ≥0∞` mass of a Boolean configuration under `bernoulliCubeMeasure ι p`. -/
theorem bernoulliCubeMeasure_singleton (ι : Type*) [Fintype ι] (p : ℝ) (z : ι → Bool) :
    bernoulliCubeMeasure ι p {z} =
      ∏ i : ι, if z i then ENNReal.ofReal p else ENNReal.ofReal (1 - p) := by
  have : IsFiniteMeasure (bernoulliCubeBitMeasure p) :=
    ⟨by simp [bernoulliCubeBitMeasure_def, ENNReal.add_lt_top]⟩
  rw [bernoulliCubeMeasure_def,
    show ({z} : Set (ι → Bool)) = Set.univ.pi (fun i ↦ {z i}) by ext w; simp [funext_iff],
    Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ by cases hz : z i <;> simp

/-- Real singleton probability of `z : ι → Bool` under `bernoulliCubeMeasure ι p` for
`p ∈ [0, 1]`, matching `BooleanFunction.pBiasedWeight`. -/
theorem bernoulliCubeMeasure_real_singleton (ι : Type*) [Fintype ι] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (z : ι → Bool) :
    (bernoulliCubeMeasure ι p).real {z} =
      p ^ #{i : ι | z i = true} * (1 - p) ^ (Fintype.card ι - #{i : ι | z i = true}) := by
  rw [Measure.real, bernoulliCubeMeasure_singleton, ENNReal.toReal_prod]
  have hprod : (∏ i : ι, (if z i then ENNReal.ofReal p else ENNReal.ofReal (1 - p)).toReal) =
      ∏ i : ι, if z i = true then p else 1 - p := Finset.prod_congr rfl fun i _ ↦ by
    cases z i <;> simp [ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
  rw [hprod, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
    (p := fun i : ι ↦ z i = true)
  rw [Finset.card_univ] at hpart; rw [Nat.eq_sub_of_add_eq' hpart]

/-- Bridge between `(bernoulliCubeMeasure ι p).real` on `ι → Bool` and
`BooleanFunction.pBiasedMeasure p` on `Finset ι` for `p ∈ [0, 1]`. -/
theorem bernoulliCubeMeasure_real_eq_pBiasedMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Set (ι → Bool)) :
    (bernoulliCubeMeasure ι p).real A =
      BooleanFunction.pBiasedMeasure p {S : Finset ι | (fun i ↦ decide (i ∈ S)) ∈ A} := by
  classical
  have := isProbabilityMeasure_bernoulliCubeMeasure ι hp0 hp1
  let e : (ι → Bool) ≃ Finset ι :=
    { toFun := fun z ↦ Finset.univ.filter fun i ↦ z i = true
      invFun := fun S i ↦ decide (i ∈ S)
      left_inv := fun z ↦ by ext i; cases hz : z i <;> simp [hz]
      right_inv := fun S ↦ by ext i; simp }
  have hA_eq : A = ⋃ z ∈ (Finset.univ.filter (· ∈ A)), ({z} : Set (ι → Bool)) := by ext z; simp
  nth_rw 1 [hA_eq]
  rw [measureReal_biUnion_finset
    (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne) (fun z _ ↦ measurableSet_singleton z),
    BooleanFunction.pBiasedMeasure_def, ← Finset.sum_filter]
  refine Finset.sum_bij (fun z _ ↦ e z)
    (fun z hz ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hz ⊢
      have hleft : (fun i ↦ decide (i ∈ e z)) = z := e.left_inv z
      rwa [hleft])
    (fun _ _ _ _ h ↦ e.injective h)
    (fun S hS ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hS
      refine ⟨e.symm S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply S⟩
      simpa [e] using hS)
    (fun z _ ↦ by
      rw [bernoulliCubeMeasure_real_singleton ι hp0 hp1 z, BooleanFunction.pBiasedWeight_def]; rfl)

private lemma bool_measure_eq_of_true_or_false {μ ν : Measure Bool}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (b₀ : Bool) (hb₀ : μ {b₀} = ν {b₀}) :
    μ = ν := by
  rw [Measure.ext_iff_singleton]
  have hpair : ({true} ∪ {false} : Set Bool) = Set.univ := by ext x; cases x <;> simp
  have hdisj : Disjoint ({true} : Set Bool) {false} := Set.disjoint_singleton.mpr (by decide)
  have h1 : μ {true} + μ {false} = 1 := by
    rw [← measure_union hdisj (measurableSet_singleton false), hpair, measure_univ]
  have h2 : ν {true} + ν {false} = 1 := by
    rw [← measure_union hdisj (measurableSet_singleton false), hpair, measure_univ]
  intro b; cases b₀ <;> cases b
  · exact hb₀
  · rw [hb₀] at h1; exact WithTop.add_right_cancel (measure_ne_top ν {false}) (h1.trans h2.symm)
  · rw [hb₀] at h1; exact WithTop.add_left_cancel (measure_ne_top ν {true}) (h1.trans h2.symm)
  · exact hb₀

private lemma bernoulliCubeMeasure_binop_prod (ι : Type*) [Fintype ι] {p q r : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (op : Bool → Bool → Bool)
    (hop : ((bernoulliCubeBitMeasure p).prod (bernoulliCubeBitMeasure q)).map
      (fun ab : Bool × Bool ↦ op ab.1 ab.2) = bernoulliCubeBitMeasure r) :
    ((bernoulliCubeMeasure ι p).prod (bernoulliCubeMeasure ι q)).map
        (fun z : (ι → Bool) × (ι → Bool) ↦ fun i ↦ op (z.1 i) (z.2 i)) =
      bernoulliCubeMeasure ι r := by
  have := isProbabilityMeasure_bernoulliCubeBitMeasure hp0 hp1
  have := isProbabilityMeasure_bernoulliCubeBitMeasure hq0 hq1
  let zip : (ι → Bool) × (ι → Bool) → (ι → Bool × Bool) := fun z i ↦ (z.1 i, z.2 i)
  have hzip_map : ((Measure.pi fun _ : ι ↦ bernoulliCubeBitMeasure p).prod
      (Measure.pi fun _ : ι ↦ bernoulliCubeBitMeasure q)).map zip =
      Measure.pi fun _ : ι ↦ (bernoulliCubeBitMeasure p).prod (bernoulliCubeBitMeasure q) := by
    rw [Measure.ext_iff_singleton]; intro u
    let u₁ : ι → Bool := fun i ↦ (u i).1; let u₂ : ι → Bool := fun i ↦ (u i).2
    have hpre : zip ⁻¹' {u} = ({u₁} : Set (ι → Bool)) ×ˢ ({u₂} : Set (ι → Bool)) := by
      ext ⟨z₁, z₂⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Prod.ext_iff, Set.mem_prod,
        zip, u₁, u₂]
      exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun ⟨h₁, h₂⟩ i ↦ ⟨h₁ i, h₂ i⟩⟩
    rw [Measure.map_apply .of_discrete (measurableSet_singleton u), hpre, Measure.prod_prod,
      show ({u₁} : Set (ι → Bool)) = Set.univ.pi (fun i ↦ {u₁ i}) by ext w; simp [funext_iff],
      show ({u₂} : Set (ι → Bool)) = Set.univ.pi (fun i ↦ {u₂ i}) by ext w; simp [funext_iff],
      show ({u} : Set (ι → Bool × Bool)) = Set.univ.pi (fun i ↦ {u i}) by ext w; simp [funext_iff],
      Measure.pi_pi, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show ({u i} : Set (Bool × Bool)) = {u₁ i} ×ˢ {u₂ i} by
      ext ⟨a, b⟩; simp [u₁, u₂, Prod.ext_iff], Measure.prod_prod]
  have hcomp : (fun z : (ι → Bool) × (ι → Bool) ↦ fun i ↦ op (z.1 i) (z.2 i)) =
      (fun u : ι → Bool × Bool ↦ fun i ↦ op (u i).1 (u i).2) ∘ zip := rfl
  rw [hcomp, ← Measure.map_map (.of_discrete) (.of_discrete), bernoulliCubeMeasure_def,
    bernoulliCubeMeasure_def, hzip_map,
    Measure.pi_map_pi (f := fun _ : ι ↦ fun ab : Bool × Bool ↦ op ab.1 ab.2)
      (fun _ ↦ (measurable_of_countable _).aemeasurable)]
  simp only [bernoulliCubeMeasure_def, hop]

/-- Coordinatewise disjunction of two independent Bernoulli cubes with parameters `p` and `q` has
distribution `bernoulliCubeMeasure ι (1 - (1 - p) * (1 - q))`. -/
theorem bernoulliCubeMeasure_or_prod (ι : Type*) [Fintype ι] {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ((bernoulliCubeMeasure ι p).prod (bernoulliCubeMeasure ι q)).map
        (fun z : (ι → Bool) × (ι → Bool) ↦ fun i ↦ z.1 i || z.2 i) =
      bernoulliCubeMeasure ι (1 - (1 - p) * (1 - q)) := by
  refine bernoulliCubeMeasure_binop_prod ι hp0 hp1 hq0 hq1 (· || ·) ?_
  have := isProbabilityMeasure_bernoulliCubeBitMeasure hp0 hp1
  have := isProbabilityMeasure_bernoulliCubeBitMeasure hq0 hq1
  have := isProbabilityMeasure_bernoulliCubeBitMeasure (by nlinarith)
    (by nlinarith : 1 - (1 - p) * (1 - q) ≤ 1)
  have hm : Measurable (fun ab : Bool × Bool ↦ ab.1 || ab.2) := .of_discrete
  have : IsProbabilityMeasure (((bernoulliCubeBitMeasure p).prod (bernoulliCubeBitMeasure q)).map
      (fun ab : Bool × Bool ↦ ab.1 || ab.2)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine bool_measure_eq_of_true_or_false false ?_
  have hpre : (fun ab : Bool × Bool ↦ ab.1 || ab.2) ⁻¹' {false} =
      ({false} : Set Bool) ×ˢ ({false} : Set Bool) := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp
  rw [Measure.map_apply hm (measurableSet_singleton false), hpre, Measure.prod_prod,
    bernoulliCubeBitMeasure_false, bernoulliCubeBitMeasure_false, bernoulliCubeBitMeasure_false,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hp1), sub_sub_cancel]

/-- Coordinatewise conjunction of two independent Bernoulli cubes with parameters `p` and `q` has
distribution `bernoulliCubeMeasure ι (p * q)`. -/
theorem bernoulliCubeMeasure_and_prod (ι : Type*) [Fintype ι] {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ((bernoulliCubeMeasure ι p).prod (bernoulliCubeMeasure ι q)).map
        (fun z : (ι → Bool) × (ι → Bool) ↦ fun i ↦ z.1 i && z.2 i) =
      bernoulliCubeMeasure ι (p * q) := by
  refine bernoulliCubeMeasure_binop_prod ι hp0 hp1 hq0 hq1 (· && ·) ?_
  have := isProbabilityMeasure_bernoulliCubeBitMeasure hp0 hp1
  have := isProbabilityMeasure_bernoulliCubeBitMeasure hq0 hq1
  have := isProbabilityMeasure_bernoulliCubeBitMeasure (mul_nonneg hp0 hq0)
    ((mul_le_mul hp1 hq1 hq0 zero_le_one).trans_eq (one_mul 1))
  have hm : Measurable (fun ab : Bool × Bool ↦ ab.1 && ab.2) := .of_discrete
  have : IsProbabilityMeasure (((bernoulliCubeBitMeasure p).prod (bernoulliCubeBitMeasure q)).map
      (fun ab : Bool × Bool ↦ ab.1 && ab.2)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine bool_measure_eq_of_true_or_false true ?_
  have hpre : (fun ab : Bool × Bool ↦ ab.1 && ab.2) ⁻¹' {true} =
      ({true} : Set Bool) ×ˢ ({true} : Set Bool) := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp
  rw [Measure.map_apply hm (measurableSet_singleton true), hpre, Measure.prod_prod,
    bernoulliCubeBitMeasure_true, bernoulliCubeBitMeasure_true, bernoulliCubeBitMeasure_true,
    ← ENNReal.ofReal_mul hp0]

/-- Real-valued stochastic monotonicity of `bernoulliCubeMeasure` on upper sets `A ⊆ (ι → Bool)`
for `0 ≤ p ≤ q ≤ 1`. -/
theorem bernoulliCubeMeasure_real_mono_of_isUpper {ι : Type*} [Fintype ι] {p q : ℝ}
    (hp0 : 0 ≤ p) (hq1 : q ≤ 1) (hpq : p ≤ q) {A : Set (ι → Bool)} (hA : IsUpperSet A) :
    (bernoulliCubeMeasure ι p).real A ≤ (bernoulliCubeMeasure ι q).real A := by
  classical
  have hp1 : p ≤ 1 := hpq.trans hq1; have hq0 : 0 ≤ q := hp0.trans hpq
  rw [bernoulliCubeMeasure_real_eq_pBiasedMeasure hp0 hp1,
    bernoulliCubeMeasure_real_eq_pBiasedMeasure hq0 hq1]
  refine BooleanFunction.monotoneOn_pBiasedMeasure (fun S T hST hS ↦ hA (fun i ↦ ?_) hS)
    ⟨hp0, hp1⟩ ⟨hq0, hq1⟩ hpq
  by_cases hi : i ∈ S <;> [simp [hi, hST hi]; simp [hi]]

/-- `ℝ≥0∞`-valued stochastic monotonicity of `bernoulliCubeMeasure` on upper sets `A ⊆ (ι → Bool)`
for `0 ≤ p ≤ q ≤ 1`. -/
theorem bernoulliCubeMeasure_mono_of_isUpper {ι : Type*} [Fintype ι] {p q : ℝ}
    (hp0 : 0 ≤ p) (hq1 : q ≤ 1) (hpq : p ≤ q) {A : Set (ι → Bool)} (hA : IsUpperSet A) :
    bernoulliCubeMeasure ι p A ≤ bernoulliCubeMeasure ι q A := by
  have := isProbabilityMeasure_bernoulliCubeMeasure ι hp0 (hpq.trans hq1)
  have := isProbabilityMeasure_bernoulliCubeMeasure ι (hp0.trans hpq) hq1
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
  exact bernoulliCubeMeasure_real_mono_of_isUpper hp0 hq1 hpq hA

/-- Under a uniform random `k`-coloring on `ι`, the indicator configuration `i ↦ decide (c i = c₀)`
of a fixed color `c₀ : Fin k` has law `bernoulliCubeMeasure ι (1 / k)`. -/
theorem uniformColoring_indicator_map_eq_bernoulliCube (ι : Type*) [Fintype ι] {k : ℕ}
    (c₀ : Fin k) :
    (uniformOn (Set.univ : Set (ι → Fin k))).map (fun c i ↦ decide (c i = c₀)) =
      bernoulliCubeMeasure ι (1 / (k : ℝ)) := by
  have hk_pos : 0 < k := Fin.pos c₀
  have hp0 : 0 ≤ 1 / (k : ℝ) := by positivity
  have hp1 : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one (Nat.cast_pos.mpr hk_pos)]; exact_mod_cast hk_pos
  have : Nonempty (Fin k) := ⟨c₀⟩
  have hpi : (uniformOn (Set.univ : Set (ι → Fin k))) =
      Measure.pi fun _ : ι ↦ uniformOn (Set.univ : Set (Fin k)) := by
    rw [show (Set.univ : Set (ι → Fin k)) =
      Set.univ.pi (fun _ : ι ↦ (Set.univ : Set (Fin k))) by ext; simp, uniformOn_pi]
  rw [hpi, Measure.pi_map_pi (f := fun _ : ι ↦ fun c : Fin k ↦ decide (c = c₀))
      (fun _ ↦ (measurable_of_countable _).aemeasurable), bernoulliCubeMeasure_def]
  congr 1; funext _
  have := isProbabilityMeasure_bernoulliCubeBitMeasure hp0 hp1
  have hm : Measurable (fun c : Fin k ↦ decide (c = c₀)) := .of_discrete
  have : IsProbabilityMeasure
      ((uniformOn (Set.univ : Set (Fin k))).map (fun c ↦ decide (c = c₀))) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine bool_measure_eq_of_true_or_false true ?_
  have hpre : (fun c : Fin k ↦ decide (c = c₀)) ⁻¹' {true} = {c₀} := by ext c; simp
  rw [Measure.map_apply hm (measurableSet_singleton true), hpre, uniformOn_univ,
    Measure.count_singleton, Fintype.card_fin, bernoulliCubeBitMeasure_true,
    ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hk_pos), ENNReal.ofReal_one,
    ENNReal.ofReal_natCast]

end BernoulliCube

/-! ### Non-Vacuity and Sharpness Witnesses on `Fin 2 → Bool` -/

section Witnesses

/-- Zero two-point self-distance on `Fin 2 → Bool`: `(true, true)` lies outside
`{(true, false), (false, true)}` yet has two-point self-distance `0` to it. -/
theorem twoPointSelfDist_finTwo_zero :
    (fun _ : Fin 2 ↦ true) ∉ ({![true, false], ![false, true]} : Set (Fin 2 → Bool)) ∧
      twoPointSelfDist (fun _ : Fin 2 ↦ true)
        ({![true, false], ![false, true]} : Set (Fin 2 → Bool)) = 0 := by
  refine ⟨?_, le_antisymm ?_ bot_le⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, funext_iff, Fin.forall_fin_two]; decide
  · rw [twoPointSelfDist_def, twoPointDist_def]
    refine sInf_le ⟨![true, false], by simp, ![false, true], by simp, ?_⟩
    have hemp : twoPointDisagreement (fun _ : Fin 2 ↦ true) ![true, false] ![false, true] = ∅ := by
      ext i; fin_cases i <;> simp [twoPointDisagreement]
    simp [hemp]

private theorem twoPointSelfDist_finTwo_pos_witness :
    twoPointSelfDist (fun _ : Fin 2 ↦ true) ({fun _ : Fin 2 ↦ false} : Set (Fin 2 → Bool)) = 2 := by
  rw [twoPointSelfDist_def, twoPointDist_def]
  have huniv : twoPointDisagreement (fun _ : Fin 2 ↦ true) (fun _ : Fin 2 ↦ false)
      (fun _ : Fin 2 ↦ false) = Finset.univ := by ext i; simp [twoPointDisagreement]
  have hset : {d : ℕ∞ | ∃ y ∈ ({fun _ : Fin 2 ↦ false} : Set (Fin 2 → Bool)),
      ∃ z ∈ ({fun _ : Fin 2 ↦ false} : Set (Fin 2 → Bool)),
      d = ((twoPointDisagreement (fun _ : Fin 2 ↦ true) y z).card : ℕ∞)} = {2} := by
    ext d; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨_, rfl, _, rfl, rfl⟩; simp [huniv],
      by rintro rfl; exact ⟨fun _ ↦ false, rfl, fun _ ↦ false, rfl, by simp [huniv]⟩⟩
  rw [hset, csInf_singleton]

/-- Sharpness counterexample on `Fin 2 → Bool`: the positivity hypothesis `0 < P.real A` cannot be
omitted from `talagrand_twoPointSelfDist_tail`, as shown by `A = ∅` at `k = 0`. -/
theorem not_talagrand_twoPoint_div_empty :
    ¬ ((bernoulliCubeMeasure (Fin 2) (1 / 2)).real
        {x | (0 : ℝ) ≤ ((twoPointSelfDist x (∅ : Set (Fin 2 → Bool))).toNat : ℝ)} ≤
        (2 : ℝ) ^ (-(0 : ℝ)) / ((bernoulliCubeMeasure (Fin 2) (1 / 2)).real ∅) ^ 2) := by
  have := isProbabilityMeasure_bernoulliCubeMeasure (Fin 2) (p := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)
  have huniv : {x : Fin 2 → Bool |
      (0 : ℝ) ≤ ((twoPointSelfDist x (∅ : Set (Fin 2 → Bool))).toNat : ℝ)} = Set.univ := by
    ext x; simp
  rw [huniv, probReal_univ, measureReal_empty]; norm_num

end Witnesses

end PaperLib.ProbabilityTheory
