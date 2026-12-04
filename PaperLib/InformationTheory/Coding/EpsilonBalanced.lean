module

public import PaperLib.Analysis.Fourier.ProductFourier.Basis
public import PaperLib.InformationTheory.Coding.LocallyBalanced
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Binary.Basic
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import TauCeti.InformationTheory.Hamming

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Epsilon-Balanced Binary Codes, Relative Distance, Rate, and Word Bias

This module develops normalized Hamming distance, code relative distance, logarithmic code rate,
signed coordinate encodings `(-1)^{z_i}`, word bias, code bias, and `ε`-balanced binary codes
over `ZMod 2` using `PaperLib.ProductFourier.uniformExpect`,
`PaperLib.ProductFourier.uniformInner`, `TauCeti.LinearCode`, and `Set.hammingMinDist`, all proved
under standard Lean axioms.

## Main declarations

- `Coding.relHammingDist`, `Coding.codeRelDist`, `Coding.le_codeRelDist_iff`,
  `Coding.le_codeRelDist_linearCode_iff`: normalized Hamming distance on `ι → α` and normalized
  minimum distance of `C : Set (ι → α)`.
- `Coding.codeRate`, `Coding.codeRate_nonneg`, `Coding.codeRate_le_one`,
  `Coding.codeRate_linearCode`: base-`|α|` logarithmic rate of a code and its identification with
  `dim(C) / |ι|` for binary linear codes.
- `Coding.signEncode`, `Coding.uniformInner_signEncode_eq_uniformExpect`,
  `Coding.uniformExpect_signEncode_eq_one_sub_two_mul_relHammingDist`: signed real encoding
  `(-1)^{z_i}` and its expectation identity `𝔼[(-1)^z] = 1 - 2 * relHammingDist z 0`.
- `Coding.wordBias`, `Coding.codeBias`, `Coding.wordBias_eq_one_iff`,
  `Coding.lt_wordBias_add_iff`, `Coding.codeBias_le_iff`: word bias `|𝔼[(-1)^z]|`, code bias,
  extreme-bias dichotomy, and two-sided distance characterization.
- `Coding.IsEpsilonBalanced`, `Coding.IsEpsilonBalanced.relHammingDist_ge`,
  `Coding.IsEpsilonBalanced.relHammingDist_le`,
  `Coding.IsEpsilonBalanced.half_sub_half_le_codeRelDist`,
  `Coding.isEpsilonBalanced_linearCode_iff_forall_ne_zero`,
  `Coding.isEpsilonBalanced_linearCode_iff_codeBias_le`: `ε`-balanced codes, distance bounds
  `[(1 - ε) / 2, (1 + ε) / 2]`, and linear-code bias equivalence.
- `Coding.isEpsilonBalanced_singleParityCheckCode_fin_three`,
  `Coding.codeBias_singleParityCheckCode_fin_three`,
  `Coding.not_isEpsilonBalanced_singleParityCheckCode_fin_three`: non-vacuity and sharpness
  witnesses showing the binary single-parity-check code of length `3` has bias `1 / 3`, is
  `(1 / 3)`-balanced, and is not `(1 / 4)`-balanced.
-/

public section

open PaperLib

namespace Coding

section NormalizedHammingDistance

/-- Normalized Hamming distance `(hammingDist x y : ℝ) / Fintype.card ι` between two words
`x, y : ι → α` on a finite coordinate type `ι` (taking value `0` when `ι` is empty). -/
noncomputable def relHammingDist {ι α : Type*} [Fintype ι] [DecidableEq α]
    (x y : ι → α) : ℝ :=
  (hammingDist x y : ℝ) / (Fintype.card ι : ℝ)

/-- Definitional unfolding of `Coding.relHammingDist`. -/
theorem relHammingDist_def {ι α : Type*} [Fintype ι] [DecidableEq α] (x y : ι → α) :
    relHammingDist x y = (hammingDist x y : ℝ) / (Fintype.card ι : ℝ) := by
  rfl

@[simp]
theorem relHammingDist_self {ι α : Type*} [Fintype ι] [DecidableEq α] (x : ι → α) :
    relHammingDist x x = 0 := by
  simp [relHammingDist_def]

/-- Symmetry of normalized Hamming distance. -/
theorem relHammingDist_comm {ι α : Type*} [Fintype ι] [DecidableEq α] (x y : ι → α) :
    relHammingDist x y = relHammingDist y x := by
  simp [relHammingDist_def, hammingDist_comm]

/-- Nonnegativity of normalized Hamming distance. -/
theorem relHammingDist_nonneg {ι α : Type*} [Fintype ι] [DecidableEq α] (x y : ι → α) :
    0 ≤ relHammingDist x y := by
  rw [relHammingDist_def]
  positivity

/-- Normalized Hamming distance is at most `1`. -/
theorem relHammingDist_le_one {ι α : Type*} [Fintype ι] [DecidableEq α] (x y : ι → α) :
    relHammingDist x y ≤ 1 := by
  rw [relHammingDist_def]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr hammingDist_le_card_fintype) (Nat.cast_nonneg _)

/-- Triangle inequality for normalized Hamming distance. -/
theorem relHammingDist_triangle {ι α : Type*} [Fintype ι] [DecidableEq α]
    (x y z : ι → α) :
    relHammingDist x z ≤ relHammingDist x y + relHammingDist y z := by
  rw [relHammingDist_def, relHammingDist_def, relHammingDist_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast hammingDist_triangle x y z

/-- Normalized Hamming distance to the zero word equals normalized Hamming weight. -/
theorem relHammingDist_zero_right {ι α : Type*} [Fintype ι] [DecidableEq α] [Zero α]
    (x : ι → α) :
    relHammingDist x 0 = (hammingNorm x : ℝ) / (Fintype.card ι : ℝ) := by
  simp [relHammingDist_def, hammingDist_zero_right]

/-- On a nonempty finite coordinate type, normalized Hamming distance vanishes if and only if
the two words coincide. -/
theorem relHammingDist_eq_zero_iff {ι α : Type*} [Fintype ι] [Nonempty ι] [DecidableEq α]
    {x y : ι → α} :
    relHammingDist x y = 0 ↔ x = y := by
  rw [relHammingDist_def, div_eq_zero_iff]
  simp [Fintype.card_ne_zero]

private lemma zmod_two_neg_add_eq_add (a b : ZMod 2) : -a + b = a + b := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl <;>
    rfl

/-- Over `ZMod 2`, the normalized Hamming weight of `x + y` equals `relHammingDist x y`. -/
theorem relHammingDist_add_zero {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    relHammingDist (x + y) 0 = relHammingDist x y := by
  rw [relHammingDist_def, relHammingDist_def, hammingDist_zero_right,
    hammingDist_eq_hammingNorm x y]
  have hneg : -x + y = x + y := funext fun i ↦ zmod_two_neg_add_eq_add (x i) (y i)
  rw [hneg]

private lemma zmod_two_one_add_ne_iff (a b : ZMod 2) : (1 + a ≠ b) ↔ ¬ (a ≠ b) := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl <;>
    decide

/-- Over `ZMod 2` with nonempty coordinates, complementing `x` by adding the all-ones word
complements the normalized Hamming distance to `1 - relHammingDist x y`. -/
theorem relHammingDist_one_add {ι : Type*} [Fintype ι] [Nonempty ι] (x y : ι → ZMod 2) :
    relHammingDist (1 + x) y = 1 - relHammingDist x y := by
  have hcomp : hammingDist (1 + x) y + hammingDist x y = Fintype.card ι := by
    simp only [hammingDist, Pi.add_apply, Pi.one_apply]
    have hfilt : Finset.univ.filter (fun i : ι ↦ 1 + x i ≠ y i) =
        Finset.univ.filter (fun i : ι ↦ ¬ (x i ≠ y i)) :=
      Finset.filter_congr fun i _ ↦ zmod_two_one_add_ne_iff (x i) (y i)
    rw [hfilt, add_comm]
    exact Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun i ↦ x i ≠ y i)
  have hcast : (hammingDist (1 + x) y : ℝ) = (Fintype.card ι : ℝ) - (hammingDist x y : ℝ) := by
    have : (hammingDist (1 + x) y : ℝ) + (hammingDist x y : ℝ) = (Fintype.card ι : ℝ) := by
      exact_mod_cast hcomp
    linarith
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [relHammingDist_def, relHammingDist_def, hcast, sub_div, div_self hcard]

/-- Normalized minimum Hamming distance `(Set.hammingMinDist C : ℝ) / Fintype.card ι` of a code
`C : Set (ι → α)` (taking value `0` when `C` has at most one word or `ι` is empty). -/
noncomputable def codeRelDist {ι α : Type*} [Fintype ι] [DecidableEq α]
    (C : Set (ι → α)) : ℝ :=
  (Set.hammingMinDist C : ℝ) / (Fintype.card ι : ℝ)

/-- Definitional unfolding of `Coding.codeRelDist`. -/
theorem codeRelDist_def {ι α : Type*} [Fintype ι] [DecidableEq α] (C : Set (ι → α)) :
    codeRelDist C = (Set.hammingMinDist C : ℝ) / (Fintype.card ι : ℝ) := by
  rfl

@[simp]
theorem codeRelDist_empty {ι α : Type*} [Fintype ι] [DecidableEq α] :
    codeRelDist (∅ : Set (ι → α)) = 0 := by
  simp [codeRelDist_def]

@[simp]
theorem codeRelDist_singleton {ι α : Type*} [Fintype ι] [DecidableEq α] (x : ι → α) :
    codeRelDist ({x} : Set (ι → α)) = 0 := by
  simp [codeRelDist_def]

/-- Nonnegativity of normalized minimum distance. -/
theorem codeRelDist_nonneg {ι α : Type*} [Fintype ι] [DecidableEq α] (C : Set (ι → α)) :
    0 ≤ codeRelDist C := by
  rw [codeRelDist_def]
  positivity

/-- Normalized minimum distance is at most `1`. -/
theorem codeRelDist_le_one {ι α : Type*} [Fintype ι] [DecidableEq α] (C : Set (ι → α)) :
    codeRelDist C ≤ 1 := by
  rw [codeRelDist_def]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr Set.hammingMinDist_le_card) (Nat.cast_nonneg _)

/-- The normalized minimum distance of `C` is at most the normalized Hamming distance between
any two distinct codewords of `C`. -/
theorem codeRelDist_le_relHammingDist {ι α : Type*} [Fintype ι] [DecidableEq α]
    {C : Set (ι → α)} {x y : ι → α} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    codeRelDist C ≤ relHammingDist x y := by
  rw [codeRelDist_def, relHammingDist_def]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Set.hammingMinDist_le hx hy hxy)) (Nat.cast_nonneg _)

/-- For a nontrivial code `C`, a real lower bound `δ ≤ codeRelDist C` holds if and only if it
holds for all pairs of distinct codewords. -/
theorem le_codeRelDist_iff {ι α : Type*} [Fintype ι] [DecidableEq α]
    {C : Set (ι → α)} (hC : C.Nontrivial) {δ : ℝ} :
    δ ≤ codeRelDist C ↔ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → δ ≤ relHammingDist x y := by
  refine ⟨fun hδ x hx y hy hxy ↦ hδ.trans (codeRelDist_le_relHammingDist hx hy hxy), ?_⟩
  intro h
  obtain ⟨x, hx, y, hy, hxy, hdist⟩ := Set.exists_hammingDist_eq_hammingMinDist hC
  have heq : relHammingDist x y = codeRelDist C := by
    rw [relHammingDist_def, codeRelDist_def, hdist]
  exact heq ▸ h x hx y hy hxy

/-- For a nonzero linear code `C`, `δ ≤ codeRelDist C` holds if and only if every nonzero
codeword `x ∈ C` has `δ ≤ relHammingDist x 0`. -/
theorem le_codeRelDist_linearCode_iff {ι R : Type*} [Fintype ι] [Ring R] [DecidableEq R]
    {C : TauCeti.LinearCode R ι} (hC : C ≠ ⊥) {δ : ℝ} :
    δ ≤ codeRelDist (C : Set (ι → R)) ↔ ∀ x ∈ C, x ≠ 0 → δ ≤ relHammingDist x 0 := by
  have hE : C.toAddSubgroup ≠ ⊥ := by
    intro hbot
    apply hC
    ext x
    have hx : x ∈ C.toAddSubgroup ↔ x ∈ (⊥ : AddSubgroup (ι → R)) := by rw [hbot]
    simpa using hx
  constructor
  · intro hδ x hx hx0
    have h0 : (0 : ι → R) ∈ (C : Set (ι → R)) := C.zero_mem
    exact hδ.trans (codeRelDist_le_relHammingDist hx h0 hx0)
  · intro h
    obtain ⟨x, hx, hx0, hdist⟩ := Set.exists_hammingNorm_eq_hammingMinDist hE
    have hmem : x ∈ C := hx
    have hset : (C.toAddSubgroup : Set (ι → R)) = (C : Set (ι → R)) := rfl
    have heq : relHammingDist x 0 = codeRelDist (C : Set (ι → R)) := by
      rw [relHammingDist_zero_right, codeRelDist_def, hdist, hset]
    exact heq ▸ h x hmem hx0

end NormalizedHammingDistance

section CodeRate

/-- Base-`|α|` logarithmic rate `Real.logb (Fintype.card α) (Nat.card C) / Fintype.card ι`
of a code `C : Set (ι → α)` (taking value `0` when `C` or `ι` is empty or `|α| ≤ 1`). -/
noncomputable def codeRate {ι α : Type*} [Fintype ι] [Fintype α] (C : Set (ι → α)) : ℝ :=
  Real.logb (Fintype.card α : ℝ) (Nat.card C : ℝ) / (Fintype.card ι : ℝ)

/-- Definitional unfolding of `Coding.codeRate`. -/
theorem codeRate_def {ι α : Type*} [Fintype ι] [Fintype α] (C : Set (ι → α)) :
    codeRate C = Real.logb (Fintype.card α : ℝ) (Nat.card C : ℝ) / (Fintype.card ι : ℝ) := by
  rfl

@[simp]
theorem codeRate_empty {ι α : Type*} [Fintype ι] [Fintype α] :
    codeRate (∅ : Set (ι → α)) = 0 := by
  simp [codeRate_def]

@[simp]
theorem codeRate_isEmpty {ι α : Type*} [Fintype ι] [IsEmpty ι] [Fintype α]
    (C : Set (ι → α)) :
    codeRate C = 0 := by
  simp [codeRate_def]

/-- Nonnegativity of `Coding.codeRate` for a nonempty code over an alphabet of size at least
`2`. -/
theorem codeRate_nonneg {ι α : Type*} [Fintype ι] [Fintype α] (C : Set (ι → α))
    [Nonempty C] (hα : 2 ≤ Fintype.card α) :
    0 ≤ codeRate C := by
  rw [codeRate_def]
  have hq : (1 : ℝ) < Fintype.card α := by exact_mod_cast (by omega : 1 < Fintype.card α)
  have hcard : (1 : ℝ) ≤ Nat.card C := by exact_mod_cast Nat.card_pos (α := C)
  exact div_nonneg (Real.logb_nonneg hq hcard) (Nat.cast_nonneg _)

/-- Upper bound `codeRate C ≤ 1` on a nonempty finite coordinate type over an alphabet of size
at least `2`. -/
theorem codeRate_le_one {ι α : Type*} [Fintype ι] [Nonempty ι] [Fintype α]
    (C : Set (ι → α)) (hα : 2 ≤ Fintype.card α) :
    codeRate C ≤ 1 := by
  classical
  rw [codeRate_def]
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_one hn_pos]
  rcases Nat.eq_zero_or_pos (Nat.card C) with h0 | hpos
  · simp only [h0, Nat.cast_zero, Real.logb_zero]
    exact Nat.cast_nonneg _
  · have hq : (1 : ℝ) < Fintype.card α := by exact_mod_cast (by omega : 1 < Fintype.card α)
    have hcard_le : Nat.card C ≤ Fintype.card α ^ Fintype.card ι := by
      calc
        Nat.card C ≤ Nat.card (ι → α) := Nat.card_le_card_of_injective _ Subtype.val_injective
        _ = Fintype.card α ^ Fintype.card ι := by
          rw [Nat.card_eq_fintype_card, Fintype.card_fun]
    have hcast_le : (Nat.card C : ℝ) ≤ (Fintype.card α : ℝ) ^ Fintype.card ι := by
      exact_mod_cast hcard_le
    calc
      Real.logb (Fintype.card α) (Nat.card C)
          ≤ Real.logb (Fintype.card α) ((Fintype.card α : ℝ) ^ Fintype.card ι) :=
        Real.logb_le_logb_of_le hq (Nat.cast_pos.mpr hpos) hcast_le
      _ = Fintype.card ι := by
        rw [← Real.rpow_natCast, Real.logb_rpow (by positivity) hq.ne']

/-- For a binary linear code `C : TauCeti.LinearCode (ZMod 2) ι`, `codeRate` equals its
normalized `ZMod 2`-dimension `Module.finrank (ZMod 2) C / Fintype.card ι`. -/
theorem codeRate_linearCode {ι : Type*} [Fintype ι] (C : TauCeti.LinearCode (ZMod 2) ι) :
    codeRate (C : Set (ι → ZMod 2)) =
      (Module.finrank (ZMod 2) C : ℝ) / (Fintype.card ι : ℝ) := by
  rw [codeRate_def]
  let b := Module.finBasis (ZMod 2) C
  have hcard : Nat.card (C : Set (ι → ZMod 2)) = 2 ^ Module.finrank (ZMod 2) C := by
    change Nat.card C = _
    rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin, ZMod.card]
  have h2 : (Fintype.card (ZMod 2) : ℝ) = (2 : ℝ) := by simp
  rw [hcard, h2, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
    Real.logb_rpow (by norm_num) (by norm_num)]

end CodeRate

section SignEncoding

/-- Signed real encoding `(-1)^{z_i} ∈ {1, -1}` of a binary word `z : ι → ZMod 2`, mapping
`0 ↦ 1` and `1 ↦ -1`. -/
noncomputable def signEncode {ι : Type*} (z : ι → ZMod 2) : ι → ℝ :=
  fun i ↦ if z i = 0 then (1 : ℝ) else -1

/-- Definitional unfolding of `Coding.signEncode`. -/
theorem signEncode_def {ι : Type*} (z : ι → ZMod 2) :
    signEncode z = fun i ↦ if z i = 0 then (1 : ℝ) else -1 := by
  rfl

@[simp]
theorem signEncode_apply {ι : Type*} (z : ι → ZMod 2) (i : ι) :
    signEncode z i = if z i = 0 then (1 : ℝ) else -1 := by
  rfl

@[simp]
theorem signEncode_zero {ι : Type*} :
    signEncode (0 : ι → ZMod 2) = fun _ ↦ (1 : ℝ) := by
  ext i
  simp

private lemma signEncode_bit_add (a b : ZMod 2) :
    (if a + b = 0 then (1 : ℝ) else -1) =
      (if a = 0 then (1 : ℝ) else -1) * (if b = 0 then (1 : ℝ) else -1) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl <;>
    simp only [zero_add, add_zero, h11, one_ne_zero, ↓reduceIte] <;>
    norm_num

/-- Multiplicativity of `Coding.signEncode` converting `ZMod 2` addition into real
multiplication. -/
theorem signEncode_add {ι : Type*} (z z' : ι → ZMod 2) (i : ι) :
    signEncode (z + z') i = signEncode z i * signEncode z' i := by
  simp only [signEncode_apply, Pi.add_apply]
  exact signEncode_bit_add (z i) (z' i)

private lemma signEncode_bit_one_add (a : ZMod 2) :
    (if (1 : ZMod 2) + a = 0 then (1 : ℝ) else -1) = -(if a = 0 then (1 : ℝ) else -1) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    simp only [add_zero, h11, one_ne_zero, ↓reduceIte, neg_neg]

/-- Adding the all-ones binary word negates `Coding.signEncode`. -/
theorem signEncode_one_add {ι : Type*} (z : ι → ZMod 2) :
    signEncode (1 + z) = -signEncode z := by
  ext i
  simp only [signEncode_apply, Pi.neg_apply, Pi.add_apply, Pi.one_apply]
  exact signEncode_bit_one_add (z i)

/-- Every coordinate of `Coding.signEncode z` squares to `1`. -/
theorem signEncode_sq_eq_one {ι : Type*} (z : ι → ZMod 2) (i : ι) :
    (signEncode z i) ^ 2 = 1 := by
  rw [signEncode_apply]
  split_ifs <;> norm_num

/-- The uniform inner product of `signEncode z` and `signEncode z'` equals the uniform
expectation of `signEncode (z + z')`. -/
theorem uniformInner_signEncode_eq_uniformExpect {ι : Type*} [Fintype ι]
    (z z' : ι → ZMod 2) :
    ProductFourier.uniformInner (signEncode z) (signEncode z') =
      ProductFourier.uniformExpect (signEncode (z + z')) := by
  rw [ProductFourier.uniformInner_def]
  exact ProductFourier.uniformExpect_congr fun i ↦ (signEncode_add z z' i).symm

/-- On a nonempty finite coordinate type, the uniform expectation of `signEncode z` equals
`1 - 2 * relHammingDist z 0`. -/
theorem uniformExpect_signEncode_eq_one_sub_two_mul_relHammingDist {ι : Type*}
    [Fintype ι] [Nonempty ι] (z : ι → ZMod 2) :
    ProductFourier.uniformExpect (signEncode z) = 1 - 2 * relHammingDist z 0 := by
  have hsum : ∑ i : ι, signEncode z i =
      (Fintype.card ι : ℝ) - 2 * (hammingNorm z : ℝ) := by
    have hpt : ∀ i : ι, signEncode z i = 1 - 2 * (if z i ≠ 0 then (1 : ℝ) else 0) := by
      intro i
      rw [signEncode_apply]
      by_cases h : z i = 0
      · simp [h]
      · simp [h]
        norm_num
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, ← Finset.mul_sum]
    have hwt : (hammingNorm z : ℝ) = ∑ i : ι, if z i ≠ 0 then (1 : ℝ) else 0 := by
      rw [hammingNorm, Finset.card_filter]
      push_cast
      rfl
    rw [hwt]
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [ProductFourier.uniformExpect_def, hsum, relHammingDist_zero_right, sub_div,
    div_self hcard, mul_div_assoc]

end SignEncoding

section WordAndCodeBias

/-- Bias `|𝔼_{i} (-1)^{z_i}|` of a binary word `z : ι → ZMod 2` (taking value `0` when `ι` is
empty). -/
noncomputable def wordBias {ι : Type*} [Fintype ι] (z : ι → ZMod 2) : ℝ :=
  |ProductFourier.uniformExpect (signEncode z)|

/-- Definitional unfolding of `Coding.wordBias`. -/
theorem wordBias_def {ι : Type*} [Fintype ι] (z : ι → ZMod 2) :
    wordBias z = |ProductFourier.uniformExpect (signEncode z)| := by
  rfl

@[simp]
theorem wordBias_zero {ι : Type*} [Fintype ι] [Nonempty ι] :
    wordBias (0 : ι → ZMod 2) = 1 := by
  simp [wordBias_def]

/-- Nonnegativity of word bias. -/
theorem wordBias_nonneg {ι : Type*} [Fintype ι] (z : ι → ZMod 2) :
    0 ≤ wordBias z :=
  abs_nonneg _

/-- Every binary word has bias at most `1`. -/
theorem wordBias_le_one {ι : Type*} [Fintype ι] (z : ι → ZMod 2) :
    wordBias z ≤ 1 := by
  rw [wordBias_def, ProductFourier.uniformExpect_def, abs_div, Nat.abs_cast]
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  calc
    |∑ i : ι, signEncode z i| ≤ ∑ i : ι, |signEncode z i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _i : ι, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [signEncode_apply]
      split_ifs <;> norm_num
    _ = (Fintype.card ι : ℝ) := by simp

/-- Complementing a binary word preserves its bias. -/
theorem wordBias_one_add {ι : Type*} [Fintype ι] (z : ι → ZMod 2) :
    wordBias (1 + z) = wordBias z := by
  rw [wordBias_def, signEncode_one_add, ProductFourier.uniformExpect_neg, abs_neg, wordBias_def]

/-- On a nonempty finite coordinate type, `wordBias z = |1 - 2 * relHammingDist z 0|`. -/
theorem wordBias_eq_abs_one_sub_two_mul {ι : Type*} [Fintype ι] [Nonempty ι]
    (z : ι → ZMod 2) :
    wordBias z = |1 - 2 * relHammingDist z 0| := by
  rw [wordBias_def, uniformExpect_signEncode_eq_one_sub_two_mul_relHammingDist]

/-- On a nonempty finite coordinate type, `wordBias (z + z') = |1 - 2 * relHammingDist z z'|`. -/
theorem wordBias_add_eq_abs_one_sub_two_mul_relHammingDist {ι : Type*} [Fintype ι] [Nonempty ι]
    (z z' : ι → ZMod 2) :
    wordBias (z + z') = |1 - 2 * relHammingDist z z'| := by
  rw [wordBias_eq_abs_one_sub_two_mul, relHammingDist_add_zero]

/-- On a nonempty finite coordinate type, a binary word has bias `1` if and only if it is the
all-zeros or all-ones word. -/
theorem wordBias_eq_one_iff {ι : Type*} [Fintype ι] [Nonempty ι] (z : ι → ZMod 2) :
    wordBias z = 1 ↔ z = 0 ∨ z = 1 := by
  constructor
  · intro hz
    rw [wordBias_eq_abs_one_sub_two_mul] at hz
    have h0 : 0 ≤ relHammingDist z 0 := relHammingDist_nonneg z 0
    have h1 : relHammingDist z 0 ≤ 1 := relHammingDist_le_one z 0
    rcases abs_eq (show (0 : ℝ) ≤ 1 by norm_num) |>.mp hz with hpos | hneg
    · left
      have hdist0 : relHammingDist z 0 = 0 := by linarith
      exact (relHammingDist_eq_zero_iff).mp hdist0
    · right
      have hdist1 : relHammingDist z 0 = 1 := by linarith
      have hcomp : relHammingDist (1 + z) 0 = 0 := by
        rw [relHammingDist_one_add, hdist1, sub_self]
      have h1z : 1 + z = 0 := (relHammingDist_eq_zero_iff).mp hcomp
      ext i
      have hi : 1 + z i = 0 := congr_fun h1z i
      rcases zmod_two_eq_zero_or_one (z i) with hzi | hzi
      · simp [hzi] at hi
      · simp [hzi]
  · rintro (rfl | rfl)
    · exact wordBias_zero
    · have h1 : (1 : ι → ZMod 2) = 1 + (0 : ι → ZMod 2) := (add_zero _).symm
      rw [h1, wordBias_one_add, wordBias_zero]

/-- Bounding `wordBias z ≤ ε` implies the normalized Hamming weight is at least `(1 - ε) / 2`. -/
theorem relHammingDist_ge_of_wordBias_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {z : ι → ZMod 2} {ε : ℝ} (h : wordBias z ≤ ε) :
    (1 - ε) / 2 ≤ relHammingDist z 0 := by
  rw [wordBias_eq_abs_one_sub_two_mul, abs_le] at h
  linarith

/-- Bounding `wordBias z ≤ ε` implies the normalized Hamming weight is at most `(1 + ε) / 2`. -/
theorem relHammingDist_le_of_wordBias_le {ι : Type*} [Fintype ι]
    {z : ι → ZMod 2} {ε : ℝ} (h : wordBias z ≤ ε) :
    relHammingDist z 0 ≤ (1 + ε) / 2 := by
  rcases isEmpty_or_nonempty ι with hemp | hne
  · have hε : 0 ≤ ε := (wordBias_nonneg z).trans h
    rw [relHammingDist_def, Fintype.card_eq_zero]
    simp only [CharP.cast_eq_zero, div_zero]
    linarith
  · rw [wordBias_eq_abs_one_sub_two_mul, abs_le] at h
    linarith

/-- Bounding `wordBias (z + z') ≤ ε` implies `(1 - ε) / 2 ≤ relHammingDist z z'`. -/
theorem relHammingDist_ge_of_wordBias_add_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {z z' : ι → ZMod 2} {ε : ℝ} (h : wordBias (z + z') ≤ ε) :
    (1 - ε) / 2 ≤ relHammingDist z z' := by
  simpa only [relHammingDist_add_zero] using relHammingDist_ge_of_wordBias_le h

/-- Bounding `wordBias (z + z') ≤ ε` implies `relHammingDist z z' ≤ (1 + ε) / 2`. -/
theorem relHammingDist_le_of_wordBias_add_le {ι : Type*} [Fintype ι]
    {z z' : ι → ZMod 2} {ε : ℝ} (h : wordBias (z + z') ≤ ε) :
    relHammingDist z z' ≤ (1 + ε) / 2 := by
  simpa only [relHammingDist_add_zero] using relHammingDist_le_of_wordBias_le h

/-- Two-sided distance characterization of large word bias: `1 - 2ζ < wordBias (z + z')` if and
only if `relHammingDist z z' < ζ` or `1 - ζ < relHammingDist z z'`. -/
theorem lt_wordBias_add_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    {z z' : ι → ZMod 2} {ζ : ℝ} :
    1 - 2 * ζ < wordBias (z + z') ↔
      relHammingDist z z' < ζ ∨ 1 - ζ < relHammingDist z z' := by
  rw [wordBias_add_eq_abs_one_sub_two_mul_relHammingDist, lt_abs]
  constructor <;> rintro (h | h)
  · left; linarith
  · right; linarith
  · left; linarith
  · right; linarith

/-- Bias `sSup {r | ∃ z ∈ C, z ≠ 0 ∧ wordBias z = r}` of a binary code `C : Set (ι → ZMod 2)`
(taking value `0` when `C` contains no nonzero codeword). -/
noncomputable def codeBias {ι : Type*} [Fintype ι] (C : Set (ι → ZMod 2)) : ℝ :=
  sSup {r : ℝ | ∃ z ∈ C, z ≠ 0 ∧ wordBias z = r}

/-- Definitional unfolding of `Coding.codeBias`. -/
theorem codeBias_def {ι : Type*} [Fintype ι] (C : Set (ι → ZMod 2)) :
    codeBias C = sSup {r : ℝ | ∃ z ∈ C, z ≠ 0 ∧ wordBias z = r} := by
  rfl

@[simp]
theorem codeBias_empty {ι : Type*} [Fintype ι] :
    codeBias (∅ : Set (ι → ZMod 2)) = 0 := by
  simp [codeBias_def]

@[simp]
theorem codeBias_singleton_zero {ι : Type*} [Fintype ι] :
    codeBias ({0} : Set (ι → ZMod 2)) = 0 := by
  simp [codeBias_def]

/-- The trivial zero linear code has code bias `0`. -/
theorem codeBias_bot {ι : Type*} [Fintype ι] :
    codeBias ((⊥ : TauCeti.LinearCode (ZMod 2) ι) : Set (ι → ZMod 2)) = 0 := by
  simp [codeBias_def]

/-- Nonnegativity of code bias. -/
theorem codeBias_nonneg {ι : Type*} [Fintype ι] (C : Set (ι → ZMod 2)) :
    0 ≤ codeBias C := by
  rw [codeBias_def]
  exact Real.sSup_nonneg fun r ⟨z, _, _, hr⟩ ↦ hr ▸ wordBias_nonneg z

/-- Every binary code has bias at most `1`. -/
theorem codeBias_le_one {ι : Type*} [Fintype ι] (C : Set (ι → ZMod 2)) :
    codeBias C ≤ 1 := by
  rw [codeBias_def]
  exact Real.sSup_le (fun r ⟨z, _, _, hr⟩ ↦ hr ▸ wordBias_le_one z) zero_le_one

/-- Every nonzero codeword `z ∈ C` has `wordBias z ≤ codeBias C`. -/
theorem wordBias_le_codeBias {ι : Type*} [Fintype ι] {C : Set (ι → ZMod 2)}
    {z : ι → ZMod 2} (hz : z ∈ C) (hz0 : z ≠ 0) :
    wordBias z ≤ codeBias C := by
  rw [codeBias_def]
  have hbdd : BddAbove {r : ℝ | ∃ w ∈ C, w ≠ 0 ∧ wordBias w = r} :=
    ⟨1, fun r ⟨w, _, _, hr⟩ ↦ hr ▸ wordBias_le_one w⟩
  exact le_csSup hbdd ⟨z, hz, hz0, rfl⟩

/-- For `0 ≤ ε`, `codeBias C ≤ ε` if and only if every nonzero codeword has bias at most `ε`. -/
theorem codeBias_le_iff {ι : Type*} [Fintype ι] {C : Set (ι → ZMod 2)}
    {ε : ℝ} (hε : 0 ≤ ε) :
    codeBias C ≤ ε ↔ ∀ z ∈ C, z ≠ 0 → wordBias z ≤ ε := by
  refine ⟨fun h z hz hz0 ↦ (wordBias_le_codeBias hz hz0).trans h, fun h ↦ ?_⟩
  rw [codeBias_def]
  exact Real.sSup_le (fun r ⟨z, hz, hz0, hr⟩ ↦ hr ▸ h z hz hz0) hε

end WordAndCodeBias

section EpsilonBalancedCodes

/-- A binary code `C : Set (ι → ZMod 2)` is `ε`-balanced if every pair of distinct codewords
`z, z' ∈ C` satisfies `wordBias (z + z') ≤ ε`. -/
def IsEpsilonBalanced {ι : Type*} [Fintype ι] (C : Set (ι → ZMod 2)) (ε : ℝ) : Prop :=
  ∀ z ∈ C, ∀ z' ∈ C, z ≠ z' → wordBias (z + z') ≤ ε

/-- Definitional unfolding of `Coding.IsEpsilonBalanced`. -/
theorem isEpsilonBalanced_def {ι : Type*} [Fintype ι] (C : Set (ι → ZMod 2)) (ε : ℝ) :
    IsEpsilonBalanced C ε = ∀ z ∈ C, ∀ z' ∈ C, z ≠ z' → wordBias (z + z') ≤ ε := by
  rfl

@[simp]
theorem isEpsilonBalanced_iff {ι : Type*} [Fintype ι] (C : Set (ι → ZMod 2)) (ε : ℝ) :
    IsEpsilonBalanced C ε ↔ ∀ z ∈ C, ∀ z' ∈ C, z ≠ z' → wordBias (z + z') ≤ ε := by
  rfl

/-- Monotonicity of `Coding.IsEpsilonBalanced` in the bias tolerance `ε`. -/
theorem IsEpsilonBalanced.mono {ι : Type*} [Fintype ι] {C : Set (ι → ZMod 2)} {ε ε' : ℝ}
    (h : IsEpsilonBalanced C ε) (hε : ε ≤ ε') :
    IsEpsilonBalanced C ε' :=
  fun z hz z' hz' hne ↦ (h z hz z' hz' hne).trans hε

/-- Subcodes of an `ε`-balanced code are `ε`-balanced. -/
theorem IsEpsilonBalanced.subset {ι : Type*} [Fintype ι] {C C' : Set (ι → ZMod 2)} {ε : ℝ}
    (h : IsEpsilonBalanced C ε) (hsub : C' ⊆ C) :
    IsEpsilonBalanced C' ε :=
  fun z hz z' hz' hne ↦ h z (hsub hz) z' (hsub hz') hne

private lemma nonempty_of_fun_ne {ι α : Type*} {x y : ι → α} (h : x ≠ y) : Nonempty ι := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  exact h (Subsingleton.elim x y)

/-- Distinct codewords in an `ε`-balanced code have normalized Hamming distance at least
`(1 - ε) / 2`. -/
theorem IsEpsilonBalanced.relHammingDist_ge {ι : Type*} [Fintype ι]
    {C : Set (ι → ZMod 2)} {ε : ℝ} (h : IsEpsilonBalanced C ε)
    {z z' : ι → ZMod 2} (hz : z ∈ C) (hz' : z' ∈ C) (hne : z ≠ z') :
    (1 - ε) / 2 ≤ relHammingDist z z' := by
  have hne_ι : Nonempty ι := nonempty_of_fun_ne hne
  exact relHammingDist_ge_of_wordBias_add_le (h z hz z' hz' hne)

/-- Distinct codewords in an `ε`-balanced code have normalized Hamming distance at most
`(1 + ε) / 2`. -/
theorem IsEpsilonBalanced.relHammingDist_le {ι : Type*} [Fintype ι]
    {C : Set (ι → ZMod 2)} {ε : ℝ} (h : IsEpsilonBalanced C ε)
    {z z' : ι → ZMod 2} (hz : z ∈ C) (hz' : z' ∈ C) (hne : z ≠ z') :
    relHammingDist z z' ≤ (1 + ε) / 2 :=
  relHammingDist_le_of_wordBias_add_le (h z hz z' hz' hne)

/-- Any nontrivial `ε`-balanced binary code has normalized minimum distance at least
`1 / 2 - ε / 2`. -/
theorem IsEpsilonBalanced.half_sub_half_le_codeRelDist {ι : Type*} [Fintype ι]
    {C : Set (ι → ZMod 2)} {ε : ℝ} (h : IsEpsilonBalanced C ε) (hC : C.Nontrivial) :
    1 / 2 - ε / 2 ≤ codeRelDist C := by
  rw [le_codeRelDist_iff hC]
  intro z hz z' hz' hne
  linarith [h.relHammingDist_ge hz hz' hne]

/-- A binary linear code is `ε`-balanced if and only if every nonzero codeword has bias at most
`ε`. -/
theorem isEpsilonBalanced_linearCode_iff_forall_ne_zero {ι : Type*} [Fintype ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) (ε : ℝ) :
    IsEpsilonBalanced (C : Set (ι → ZMod 2)) ε ↔ ∀ z ∈ C, z ≠ 0 → wordBias z ≤ ε := by
  rw [isEpsilonBalanced_iff]
  constructor
  · intro h z hz hz0
    have hmem : z ∈ (C : Set (ι → ZMod 2)) := hz
    have h0 : (0 : ι → ZMod 2) ∈ (C : Set (ι → ZMod 2)) := C.zero_mem
    simpa only [add_zero] using h z hmem 0 h0 hz0
  · intro h z hz z' hz' hne
    have hsum_mem : z + z' ∈ C := C.add_mem hz hz'
    have hsum_ne : z + z' ≠ 0 := by
      intro h0
      apply hne
      ext i
      have hi : z i + z' i = 0 := congr_fun h0 i
      rcases zmod_two_eq_zero_or_one (z i) with hzi | hzi <;>
        rcases zmod_two_eq_zero_or_one (z' i) with hzi' | hzi' <;>
        simp [hzi, hzi'] at hi ⊢
    exact h (z + z') hsum_mem hsum_ne

/-- For `0 ≤ ε`, a binary linear code is `ε`-balanced if and only if `codeBias C ≤ ε`. -/
theorem isEpsilonBalanced_linearCode_iff_codeBias_le {ι : Type*} [Fintype ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) {ε : ℝ} (hε : 0 ≤ ε) :
    IsEpsilonBalanced (C : Set (ι → ZMod 2)) ε ↔ codeBias (C : Set (ι → ZMod 2)) ≤ ε := by
  rw [isEpsilonBalanced_linearCode_iff_forall_ne_zero, codeBias_le_iff hε]
  exact ⟨fun h z hz ↦ h z hz, fun h z hz ↦ h z hz⟩

end EpsilonBalancedCodes

section NonVacuityAndSharpness

/-- The length-`3` binary single-parity-check code is `(1 / 3)`-balanced. -/
theorem isEpsilonBalanced_singleParityCheckCode_fin_three :
    IsEpsilonBalanced
      (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) (1 / 3) := by
  rw [isEpsilonBalanced_linearCode_iff_forall_ne_zero]
  intro z hz hz0
  have hC : TauCeti.BinaryCode.IsEven (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)) :=
    TauCeti.BinaryCode.isEven_iff_le_singleParityCheckCode.mpr le_rfl
  have heven : Even (hammingNorm z) := TauCeti.BinaryCode.isEven_iff.mp hC z hz
  have hpos : 0 < hammingNorm z := hammingNorm_pos_iff.mpr hz0
  have hle : hammingNorm z ≤ 3 := hammingNorm_binary_le z
  have hwt : hammingNorm z = 2 := by
    rcases heven with ⟨k, hk⟩
    omega
  rw [wordBias_eq_abs_one_sub_two_mul, relHammingDist_zero_right, hwt]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  norm_num

/-- Exact bias of the length-`3` binary single-parity-check code (`1 / 3`). -/
theorem codeBias_singleParityCheckCode_fin_three :
    codeBias (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) = 1 / 3 := by
  refine le_antisymm ?_ ?_
  · exact (isEpsilonBalanced_linearCode_iff_codeBias_le
      (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)) (by norm_num)).mp
      isEpsilonBalanced_singleParityCheckCode_fin_three
  · let z : Fin 3 → ZMod 2 := fun i ↦ if i = 2 then 0 else 1
    have hz : z ∈ (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) := by
      rw [SetLike.mem_coe, TauCeti.mem_singleParityCheckCode, Fin.sum_univ_three]
      decide
    have hz0 : z ≠ 0 := by
      intro h0
      have hval : z 0 = 0 := congr_fun h0 0
      simp [z] at hval
    have hexp : ProductFourier.uniformExpect (signEncode z) = -(1 / 3 : ℝ) := by
      rw [ProductFourier.uniformExpect_def, Fin.sum_univ_three]
      simp only [z, signEncode_apply, Fintype.card_fin, Nat.cast_ofNat]
      norm_num
    have hwb : wordBias z = 1 / 3 := by
      rw [wordBias_def, hexp, abs_neg]
      norm_num
    exact hwb ▸ wordBias_le_codeBias hz hz0

/-- Sharpness witness: the length-`3` binary single-parity-check code is not `(1 / 4)`-balanced.
-/
theorem not_isEpsilonBalanced_singleParityCheckCode_fin_three :
    ¬ IsEpsilonBalanced
      (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) (1 / 4) := by
  rw [isEpsilonBalanced_linearCode_iff_codeBias_le _ (by norm_num),
    codeBias_singleParityCheckCode_fin_three]
  norm_num

end NonVacuityAndSharpness

end Coding
