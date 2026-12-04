module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.FieldTheory.Finite.Four
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.InformationTheory.Coding.Elementary.Basic

/-!
# Quantum Stabilizer Codes, Hermitian Trace Duality, and the CSS Construction

This module develops reusable foundations for quaternary additive quantum stabilizer codes and the
Calderbank–Shor–Steane (CSS) construction over finite fields of order four:

1. **Minimum Hamming weight of subsets (`Set.minHammingNorm`)**: defines the minimum Hamming weight
   `Set.minHammingNorm S = sInf (hammingNorm '' S)` of an arbitrary set of words `S : Set (ι → A)`,
   together with attainment for nonempty sets, lower-bound characterizations, union formulas, and
   exact identification with `Set.hammingMinDist` on `E \ {0}` for additive/linear codes and on
   `C₂ \ C₁` when `d(C₂) < d(C₁)`.
2. **Hermitian trace inner product over $\mathbb{F}_4$ (`InformationTheory.Coding.traceInner`)**:
   defines the Hermitian trace pairing `traceInner u v = ∑ i, (u i * v i ^ 2 + u i ^ 2 * v i)`
   over a field `F` of order `4` (`Nat.card F = 4`), proving symmetry, biadditivity, binary values
   (`0` or `1`), agreement with
   `algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F (∑ i, u i * v i ^ 2))`, and the binary
   symplectic decomposition identity.
3. **Trace duality and quantum minimum distance (`InformationTheory.Coding.traceDual`,
   `InformationTheory.Coding.IsTraceSelfOrthogonal`, `InformationTheory.Coding.quantumDistance`)**:
   develops the trace-dual additive code `traceDual hF C`, proves biduality
   `traceDual hF (traceDual hF C) = C` and the cardinality identity
   `Nat.card C * Nat.card (traceDual hF C) = 4 ^ Fintype.card ι` via transport to the canonical
   binary symplectic form on `(ι → ZMod 2) × (ι → ZMod 2)`, characterizes trace self-orthogonality
   `IsTraceSelfOrthogonal hF C`, and defines `quantumDistance hF C`.
4. **Calderbank–Shor–Steane (CSS) construction (`InformationTheory.Coding.cssWord`,
   `InformationTheory.Coding.cssCode`)**: constructs the additive code `cssCode hF hω C₁ C₂` from
   two binary linear codes `C₁, C₂` via
   `cssWord ω x y i = ZMod.cast (x i) * ω + ZMod.cast (y i) * ω ^ 2` where `ω ^ 2 + ω + 1 = 0`,
   proves its cardinality formula, trace dual
   `traceDual hF (cssCode hF hω C₁ C₂) = cssCode hF hω C₂ C₁`, self-orthogonality equivalence
   `IsTraceSelfOrthogonal hF (cssCode hF hω C₁ C₂) ↔ C₁ ≤ C₂`, CRSS Theorem 9
   (`quantumDistance_cssCode`), the self-orthogonal CSS specialization
   (`quantumDistance_cssCode_selfOrthogonal`, `two_mul_finrank_lt_card_of_hammingMinDist_lt`,
   `quantumDistance_cssCode_selfOrthogonal_eq_hammingMinDist`), and concrete non-degenerate
   instantiation witnesses over `GaloisField 2 2`.

## Main declarations

* `Set.minHammingNorm`, `Set.minHammingNorm_def`, `Set.minHammingNorm_empty`,
  `Set.minHammingNorm_le_of_mem`, `Set.exists_mem_hammingNorm_eq_minHammingNorm`,
  `Set.le_minHammingNorm_iff`, `Set.minHammingNorm_le_card`, `Set.minHammingNorm_le_of_subset`,
  `Set.minHammingNorm_union`, `Set.minHammingNorm_sdiff_singleton_zero`,
  `Set.minHammingNorm_submodule_sdiff_singleton_zero`, `Set.minHammingNorm_sdiff_bot`,
  `Set.minHammingNorm_sdiff_eq_hammingMinDist_of_lt`: minimum Hamming weight of word subsets and
  comparison with `Set.hammingMinDist`.
* `InformationTheory.Coding.traceInner`, `InformationTheory.Coding.traceInner_def`,
  `InformationTheory.Coding.traceInner_symm`, `InformationTheory.Coding.traceInner_zero_left`,
  `InformationTheory.Coding.traceInner_zero_right`, `InformationTheory.Coding.traceInner_add_left`,
  `InformationTheory.Coding.traceInner_add_right`, `InformationTheory.Coding.traceInner_neg_left`,
  `InformationTheory.Coding.traceInner_neg_right`,
  `InformationTheory.Coding.traceInner_eq_zero_or_one`,
  `InformationTheory.Coding.traceInner_eq_algebraMap_trace`,
  `InformationTheory.Coding.traceInner_binary_decomposition`: Hermitian trace inner product over a
  field of order four.
* `InformationTheory.Coding.cssWord`, `InformationTheory.Coding.cssWord_def`,
  `InformationTheory.Coding.cssWord_apply`, `InformationTheory.Coding.cssWord_zero`,
  `InformationTheory.Coding.cssWord_add`, `InformationTheory.Coding.cssWord_injective`,
  `InformationTheory.Coding.cssWord_surjective`, `InformationTheory.Coding.cssWord_inj`,
  `InformationTheory.Coding.exists_cssWord_eq`, `InformationTheory.Coding.cssWordAddEquiv`,
  `InformationTheory.Coding.cssWordAddEquiv_apply`, `InformationTheory.Coding.hammingNorm_cssWord`,
  `InformationTheory.Coding.max_hammingNorm_le_hammingNorm_cssWord`,
  `InformationTheory.Coding.hammingNorm_cssWord_zero_right`,
  `InformationTheory.Coding.hammingNorm_cssWord_zero_left`,
  `InformationTheory.Coding.traceInner_cssWord`: CSS coordinate encoding from pairs of binary
  words.
* `InformationTheory.Coding.traceDual`, `InformationTheory.Coding.traceDual_def`,
  `InformationTheory.Coding.mem_traceDual`, `InformationTheory.Coding.traceDual_antitone`,
  `InformationTheory.Coding.le_traceDual_traceDual`, `InformationTheory.Coding.traceDual_traceDual`,
  `InformationTheory.Coding.traceDual_le_traceDual_iff`,
  `InformationTheory.Coding.traceDual_injective`, `InformationTheory.Coding.traceDual_bot`,
  `InformationTheory.Coding.traceDual_top`, `InformationTheory.Coding.traceDual_sup`,
  `InformationTheory.Coding.traceDual_inf`,
  `InformationTheory.Coding.natCard_mul_natCard_traceDual`: Hermitian trace dual of additive codes
  over a field of order four.
* `InformationTheory.Coding.IsTraceSelfOrthogonal`,
  `InformationTheory.Coding.isTraceSelfOrthogonal_def`,
  `InformationTheory.Coding.isTraceSelfOrthogonal_iff`,
  `InformationTheory.Coding.IsTraceSelfOrthogonal.le_traceDual`,
  `InformationTheory.Coding.IsTraceSelfOrthogonal.mono`,
  `InformationTheory.Coding.isTraceSelfOrthogonal_bot`,
  `InformationTheory.Coding.IsTraceSelfOrthogonal.natCard_le`: trace self-orthogonal additive
  codes.
* `InformationTheory.Coding.quantumDistance`, `InformationTheory.Coding.quantumDistance_def`,
  `InformationTheory.Coding.quantumDistance_le_card`,
  `InformationTheory.Coding.quantumDistance_eq_zero_of_traceDual_le`: quantum minimum distance of an
  additive code.
* `InformationTheory.Coding.cssCode`, `InformationTheory.Coding.cssCode_def`,
  `InformationTheory.Coding.mem_cssCode_iff`, `InformationTheory.Coding.cssWord_mem_cssCode_iff`,
  `InformationTheory.Coding.natCard_cssCode`, `InformationTheory.Coding.natCard_cssCode_of_le`,
  `InformationTheory.Coding.traceDual_cssCode`,
  `InformationTheory.Coding.isTraceSelfOrthogonal_cssCode_iff`,
  `InformationTheory.Coding.sdiff_nonempty_of_lt`,
  `InformationTheory.Coding.euclideanDual_sdiff_nonempty_of_lt`,
  `InformationTheory.Coding.quantumDistance_cssCode`,
  `InformationTheory.Coding.pos_quantumDistance_cssCode_of_lt`,
  `InformationTheory.Coding.le_quantumDistance_cssCode_of_lt`,
  `InformationTheory.Coding.isTraceSelfOrthogonal_cssCode_selfOrthogonal`,
  `InformationTheory.Coding.natCard_cssCode_selfOrthogonal`,
  `InformationTheory.Coding.quantumDistance_cssCode_selfOrthogonal`,
  `InformationTheory.Coding.two_mul_finrank_lt_card_of_hammingMinDist_lt`,
  `InformationTheory.Coding.quantumDistance_cssCode_selfOrthogonal_eq_hammingMinDist`,
  `InformationTheory.Coding.cssCode_selfOrthogonal_parameters`: CSS additive codes, CRSS Theorem
  9, and the self-orthogonal CSS specialization.
* `InformationTheory.Coding.natCard_galoisField_two_two`,
  `InformationTheory.Coding.exists_cssCode_galoisField_four`,
  `InformationTheory.Coding.exists_asymmetric_cssCode_galoisField_four`: concrete `GaloisField 2 2`
  CSS code witnesses.
-/

@[expose] public section

/-! ### Minimum Hamming weight of word subsets -/

namespace Set

section MinHammingNorm

variable {ι A : Type*} [Fintype ι] [Zero A] [DecidableEq A]

/-- The minimum Hamming weight of a set of words `S ⊆ ι → A`, defined as the natural-number
infimum of the Hamming weights of elements of `S` (defaulting to `0` when `S = ∅`). -/
noncomputable def minHammingNorm (S : Set (ι → A)) : ℕ :=
  sInf (hammingNorm '' S)

/-- Definitional unfolding of `Set.minHammingNorm`. -/
theorem minHammingNorm_def (S : Set (ι → A)) :
    minHammingNorm S = sInf (hammingNorm '' S) :=
  rfl

/-- The empty set of words has minimum Hamming weight `0`. -/
@[simp]
theorem minHammingNorm_empty : minHammingNorm (∅ : Set (ι → A)) = 0 := by
  rw [minHammingNorm_def, Set.image_empty, Nat.sInf_empty]

/-- The minimum Hamming weight of `S` is at most the Hamming weight of any member of `S`. -/
theorem minHammingNorm_le_of_mem {S : Set (ι → A)} {x : ι → A} (hx : x ∈ S) :
    minHammingNorm S ≤ hammingNorm x := by
  rw [minHammingNorm_def]
  exact Nat.sInf_le ⟨x, hx, rfl⟩

/-- Every nonempty set of words attains its minimum Hamming weight at some element. -/
theorem exists_mem_hammingNorm_eq_minHammingNorm {S : Set (ι → A)} (hS : S.Nonempty) :
    ∃ x ∈ S, hammingNorm x = minHammingNorm S := by
  rw [minHammingNorm_def]
  exact Nat.sInf_mem (hS.image hammingNorm)

/-- A natural number `d` bounds `minHammingNorm S` from below on a nonempty set `S` if and only
if every word in `S` has Hamming weight at least `d`. -/
theorem le_minHammingNorm_iff {S : Set (ι → A)} (hS : S.Nonempty) {d : ℕ} :
    d ≤ minHammingNorm S ↔ ∀ x ∈ S, d ≤ hammingNorm x := by
  refine ⟨fun hd x hx ↦ hd.trans (minHammingNorm_le_of_mem hx), fun hd ↦ ?_⟩
  obtain ⟨x, hx, hx_eq⟩ := exists_mem_hammingNorm_eq_minHammingNorm hS
  exact hx_eq ▸ hd x hx

/-- The minimum Hamming weight of any set of words never exceeds the coordinate cardinality. -/
theorem minHammingNorm_le_card (S : Set (ι → A)) : minHammingNorm S ≤ Fintype.card ι := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · obtain ⟨x, _, hx⟩ := exists_mem_hammingNorm_eq_minHammingNorm hS
    exact hx ▸ hammingNorm_le_card_fintype

/-- Enlarging a nonempty set of words cannot increase its minimum Hamming weight. -/
theorem minHammingNorm_le_of_subset {S T : Set (ι → A)} (hS : S.Nonempty) (hST : S ⊆ T) :
    minHammingNorm T ≤ minHammingNorm S := by
  obtain ⟨x, hx, hx_eq⟩ := exists_mem_hammingNorm_eq_minHammingNorm hS
  exact hx_eq ▸ minHammingNorm_le_of_mem (hST hx)

/-- The minimum Hamming weight of a union of two nonempty sets of words is the minimum of their
individual minimum Hamming weights. -/
theorem minHammingNorm_union {S T : Set (ι → A)} (hS : S.Nonempty) (hT : T.Nonempty) :
    minHammingNorm (S ∪ T) = min (minHammingNorm S) (minHammingNorm T) := by
  apply le_antisymm
  · exact le_min (minHammingNorm_le_of_subset hS subset_union_left)
      (minHammingNorm_le_of_subset hT subset_union_right)
  · rw [le_minHammingNorm_iff ⟨hS.some, Or.inl hS.some_mem⟩]
    rintro x (hx | hx)
    · exact (min_le_left _ _).trans (minHammingNorm_le_of_mem hx)
    · exact (min_le_right _ _).trans (minHammingNorm_le_of_mem hx)

end MinHammingNorm

section AdditiveComparison

/-- For an additive code `E`, the minimum Hamming weight of `E \ {0}` equals the minimum Hamming
distance `hammingMinDist E`. -/
theorem minHammingNorm_sdiff_singleton_zero {ι A : Type*} [Fintype ι] [AddGroup A]
    [DecidableEq A] (E : AddSubgroup (ι → A)) :
    minHammingNorm ((E : Set (ι → A)) \ {0}) = hammingMinDist (E : Set (ι → A)) := by
  rw [minHammingNorm_def, hammingMinDist_eq_sInf_hammingNorm]
  congr 1
  ext d
  simp [and_assoc]

/-- For a linear code `C`, the minimum Hamming weight of `C \ {0}` equals `hammingMinDist C`. -/
theorem minHammingNorm_submodule_sdiff_singleton_zero {ι R : Type*} [Fintype ι] [Ring R]
    [DecidableEq R] (C : Submodule R (ι → R)) :
    minHammingNorm ((C : Set (ι → R)) \ {0}) = hammingMinDist (C : Set (ι → R)) :=
  minHammingNorm_sdiff_singleton_zero C.toAddSubgroup

/-- Removing the zero submodule from a linear code `C` yields minimum Hamming weight equal to
`hammingMinDist C`. -/
theorem minHammingNorm_sdiff_bot {ι R : Type*} [Fintype ι] [Ring R] [DecidableEq R]
    (C : Submodule R (ι → R)) :
    minHammingNorm ((C : Set (ι → R)) \ (⊥ : Submodule R (ι → R))) =
      hammingMinDist (C : Set (ι → R)) := by
  rw [Submodule.bot_coe, minHammingNorm_submodule_sdiff_singleton_zero]

/-- When a nonzero linear subcode `C₁ ≤ C₂` has strictly larger minimum distance than `C₂`, the
minimum Hamming weight of `C₂ \ C₁` equals the minimum Hamming distance of `C₂`. -/
theorem minHammingNorm_sdiff_eq_hammingMinDist_of_lt {ι R : Type*} [Fintype ι] [Ring R]
    [DecidableEq R] {C₁ C₂ : Submodule R (ι → R)} (h₁₂ : C₁ ≤ C₂) (h₁ : C₁ ≠ ⊥)
    (hlt : hammingMinDist (C₂ : Set (ι → R)) < hammingMinDist (C₁ : Set (ι → R))) :
    minHammingNorm ((C₂ : Set (ι → R)) \ C₁) = hammingMinDist (C₂ : Set (ι → R)) := by
  have h₂ : C₂.toAddSubgroup ≠ ⊥ := by
    intro hbot
    apply h₁
    rw [eq_bot_iff]
    intro x hx
    exact AddSubgroup.mem_bot.mp (hbot ▸ h₁₂ hx)
  obtain ⟨x, hx₂, hx0, hx_dist⟩ := exists_hammingNorm_eq_hammingMinDist h₂
  have hx₁ : x ∉ C₁ := by
    intro hx_mem
    have hle : hammingMinDist (C₁ : Set (ι → R)) ≤ hammingNorm x :=
      hammingMinDist_le_hammingNorm C₁.zero_mem hx_mem hx0
    have hx_dist' : hammingNorm x = hammingMinDist (C₂ : Set (ι → R)) := hx_dist
    omega
  have hne : ((C₂ : Set (ι → R)) \ C₁).Nonempty := ⟨x, hx₂, hx₁⟩
  apply le_antisymm
  · exact (minHammingNorm_le_of_mem (show x ∈ (C₂ : Set (ι → R)) \ C₁ from ⟨hx₂, hx₁⟩)).trans_eq
      hx_dist
  · rw [le_minHammingNorm_iff hne]
    intro y hy
    rw [Set.mem_sdiff, SetLike.mem_coe, SetLike.mem_coe] at hy
    have hy0 : y ≠ 0 := fun h ↦ hy.2 (h ▸ C₁.zero_mem)
    exact hammingMinDist_le_hammingNorm C₂.zero_mem hy.1 hy0

end AdditiveComparison

end Set

namespace InformationTheory.Coding

open Finset Matrix TauCeti

/-! ### Private `ZMod 2` coercion and characteristic-two helpers -/

private lemma zmodTwo_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by
  decide

private lemma zmodTwo_cast_one {F : Type*} [Ring F] :
    (ZMod.cast (1 : ZMod 2) : F) = 1 := by
  rw [ZMod.cast_eq_val, ZMod.val_one, Nat.cast_one]

private lemma zmodTwo_cast_sq {F : Type*} [Ring F] (a : ZMod 2) :
    (ZMod.cast a : F) ^ 2 = ZMod.cast a := by
  rcases zmodTwo_cases a with rfl | rfl
  · simp
  · rw [zmodTwo_cast_one, one_pow]

private lemma zmodTwo_cast_add {F : Type*} [Ring F] (h2 : (2 : F) = 0) (a b : ZMod 2) :
    (ZMod.cast (a + b) : F) = ZMod.cast a + ZMod.cast b := by
  rcases zmodTwo_cases a with rfl | rfl <;> rcases zmodTwo_cases b with rfl | rfl
  · simp
  · simp
  · simp
  · rw [show (1 + 1 : ZMod 2) = 0 by decide, ZMod.cast_zero, zmodTwo_cast_one,
      one_add_one_eq_two]
    exact h2.symm

private lemma zmodTwo_cast_mul {F : Type*} [Ring F] (a b : ZMod 2) :
    (ZMod.cast (a * b) : F) = ZMod.cast a * ZMod.cast b := by
  rcases zmodTwo_cases a with rfl | rfl <;> rcases zmodTwo_cases b with rfl | rfl
  · simp
  · simp
  · simp
  · rw [mul_one, zmodTwo_cast_one, mul_one]

private def zmodTwoCastRingHom {F : Type*} [Ring F] (h2 : (2 : F) = 0) : ZMod 2 →+* F where
  toFun := ZMod.cast
  map_one' := zmodTwo_cast_one
  map_mul' := zmodTwo_cast_mul
  map_zero' := ZMod.cast_zero
  map_add' := zmodTwo_cast_add h2

private lemma zmodTwo_cast_eq_zero_iff {F : Type*} [Ring F] [Nontrivial F] (a : ZMod 2) :
    (ZMod.cast a : F) = 0 ↔ a = 0 := by
  rcases zmodTwo_cases a with rfl | rfl
  · simp
  · simp [zmodTwo_cast_one]

private lemma ne_zero_of_sq_add_self_add_one_eq_zero {F : Type*} [Field F] {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) : ω ≠ 0 := by
  rintro rfl
  norm_num at hω

private lemma sum_sq_of_two_eq_zero {F ι : Type*} [CommRing F] (h2 : (2 : F) = 0)
    (s : Finset ι) (f : ι → F) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, f i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    linear_combination (f a * ∑ i ∈ s, f i) * h2

private lemma pow_four_eq_self_of_natCard_eq_four {F : Type*} [Field F]
    (hF : Nat.card F = 4) (x : F) : x ^ 4 = x := by
  by_cases hx : x = 0
  · subst hx
    norm_num
  · have : Finite F := Nat.finite_of_card_ne_zero (by omega)
    let := Fintype.ofFinite F
    have hcard : Fintype.card F = 4 := Nat.card_eq_fintype_card.symm.trans hF
    have h3 : x ^ 3 = 1 := by
      simpa [hcard] using FiniteField.pow_card_sub_one_eq_one x hx
    calc
      x ^ 4 = x ^ 3 * x := by ring
      _ = 1 * x := by rw [h3]
      _ = x := one_mul x

/-! ### Hermitian trace inner product over a field of order four -/

section TraceInner

variable {F ι : Type*} [Field F] [Fintype ι]

/-- The Hermitian trace inner product on words `u v : ι → F`, given by
`∑ i, (u i * v i ^ 2 + u i ^ 2 * v i)`. Over a field of order four, `z ↦ z + z ^ 2` is the
absolute trace to `ZMod 2`. -/
def traceInner (u v : ι → F) : F :=
  ∑ i : ι, (u i * v i ^ 2 + u i ^ 2 * v i)

/-- Definitional expansion of `InformationTheory.Coding.traceInner`. -/
theorem traceInner_def (u v : ι → F) :
    traceInner u v = ∑ i : ι, (u i * v i ^ 2 + u i ^ 2 * v i) :=
  rfl

/-- The Hermitian trace inner product is symmetric. -/
theorem traceInner_symm (u v : ι → F) : traceInner u v = traceInner v u := by
  simp only [traceInner_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Pairing `0` on the left yields `0`. -/
@[simp]
theorem traceInner_zero_left (v : ι → F) : traceInner (0 : ι → F) v = 0 := by
  simp [traceInner_def]

/-- Pairing `0` on the right yields `0`. -/
@[simp]
theorem traceInner_zero_right (u : ι → F) : traceInner u (0 : ι → F) = 0 := by
  simp [traceInner_def]

/-- Over a field of order four, `traceInner` is additive in its right argument. -/
theorem traceInner_add_right (hF : Nat.card F = 4) (u v₁ v₂ : ι → F) :
    traceInner u (v₁ + v₂) = traceInner u v₁ + traceInner u v₂ := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have h2 := two_eq_zero_of_natCard_eq_four hF
  simp only [traceInner_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.add_apply]
  linear_combination (u i * v₁ i * v₂ i) * h2

/-- Over a field of order four, `traceInner` is additive in its left argument. -/
theorem traceInner_add_left (hF : Nat.card F = 4) (u₁ u₂ v : ι → F) :
    traceInner (u₁ + u₂) v = traceInner u₁ v + traceInner u₂ v := by
  rw [traceInner_symm, traceInner_add_right hF, traceInner_symm u₁ v, traceInner_symm u₂ v]

/-- Over a field of order four, negating the right argument negates `traceInner`. -/
theorem traceInner_neg_right (hF : Nat.card F = 4) (u v : ι → F) :
    traceInner u (-v) = -traceInner u v := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have h2 := two_eq_zero_of_natCard_eq_four hF
  have hv : (-v : ι → F) = v := funext fun i ↦ by
    rw [Pi.neg_apply]
    linear_combination -v i * h2
  rw [hv]
  linear_combination traceInner u v * h2

/-- Over a field of order four, negating the left argument negates `traceInner`. -/
theorem traceInner_neg_left (hF : Nat.card F = 4) (u v : ι → F) :
    traceInner (-u) v = -traceInner u v := by
  rw [traceInner_symm, traceInner_neg_right hF, traceInner_symm]

private theorem traceInner_eq_add_sq_sum (hF : Nat.card F = 4) (u v : ι → F) :
    traceInner u v = (∑ i : ι, u i * v i ^ 2) + (∑ i : ι, u i * v i ^ 2) ^ 2 := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  rw [sum_sq_of_two_eq_zero (two_eq_zero_of_natCard_eq_four hF), ← Finset.sum_add_distrib,
    traceInner_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h4 : (v i ^ 2) ^ 2 = v i := by
    calc
      (v i ^ 2) ^ 2 = v i ^ 4 := by ring
      _ = v i := pow_four_eq_self_of_natCard_eq_four hF (v i)
  rw [mul_pow, h4]

/-- Over a field of order four, the Hermitian trace inner product takes values in `{0, 1}`. -/
theorem traceInner_eq_zero_or_one (hF : Nat.card F = 4) (u v : ι → F) :
    traceInner u v = 0 ∨ traceInner u v = 1 := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have h2 := two_eq_zero_of_natCard_eq_four hF
  rw [traceInner_eq_add_sq_sum hF]
  set z : F := ∑ i : ι, u i * v i ^ 2
  by_cases hz0 : z = 0
  · left
    simp [hz0]
  · by_cases hz1 : z = 1
    · left
      rw [hz1]
      linear_combination h2
    · right
      have hsq := (sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four hF).mpr ⟨hz0, hz1⟩
      linear_combination hsq - h2

/-- Over a `ZMod 2`-algebra `F` of order four, `traceInner u v` equals the image in `F` of the
absolute field trace of `∑ i, u i * v i ^ 2`. -/
theorem traceInner_eq_algebraMap_trace [Algebra (ZMod 2) F] (hF : Nat.card F = 4)
    (u v : ι → F) :
    traceInner u v =
      algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F (∑ i : ι, u i * v i ^ 2)) := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  rw [traceInner_eq_add_sq_sum hF, algebraMap_trace_eq_add_sq_of_natCard_eq_four hF]

private lemma traceInner_term_binary (h2 : (2 : F) = 0) {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (a₁ b₁ a₂ b₂ : ZMod 2) :
    (ZMod.cast a₁ * ω + ZMod.cast b₁ * ω ^ 2) *
        (ZMod.cast a₂ * ω + ZMod.cast b₂ * ω ^ 2) ^ 2 +
      (ZMod.cast a₁ * ω + ZMod.cast b₁ * ω ^ 2) ^ 2 *
        (ZMod.cast a₂ * ω + ZMod.cast b₂ * ω ^ 2) =
      ZMod.cast (a₁ * b₂ + b₁ * a₂) := by
  have hx₁ : (ZMod.cast a₁ : F) ^ 2 = ZMod.cast a₁ := zmodTwo_cast_sq a₁
  have hy₁ : (ZMod.cast b₁ : F) ^ 2 = ZMod.cast b₁ := zmodTwo_cast_sq b₁
  have hx₂ : (ZMod.cast a₂ : F) ^ 2 = ZMod.cast a₂ := zmodTwo_cast_sq a₂
  have hy₂ : (ZMod.cast b₂ : F) ^ 2 = ZMod.cast b₂ := zmodTwo_cast_sq b₂
  rw [zmodTwo_cast_add h2, zmodTwo_cast_mul, zmodTwo_cast_mul]
  set x₁ : F := ZMod.cast a₁
  set y₁ : F := ZMod.cast b₁
  set x₂ : F := ZMod.cast a₂
  set y₂ : F := ZMod.cast b₂
  have hω2 : ω ^ 2 = ω + 1 := by linear_combination hω - (ω + 1) * h2
  rw [hω2]
  have hsq1 : (x₁ * ω + y₁ * (ω + 1)) ^ 2 = x₁ * (ω + 1) + y₁ * ω := by
    calc
      (x₁ * ω + y₁ * (ω + 1)) ^ 2
          = x₁ ^ 2 * ω ^ 2 + y₁ ^ 2 * (ω ^ 2 + 2 * ω + 1) + 2 * (x₁ * y₁ * ω * (ω + 1)) := by
            ring
      _ = x₁ * (ω + 1) + y₁ * (ω + 1 + 2 * ω + 1) + 2 * (x₁ * y₁ * ω * (ω + 1)) := by
            rw [hx₁, hy₁, hω2]
      _ = x₁ * (ω + 1) + y₁ * ω + (x₁ * y₁ * ω * (ω + 1) + y₁ * ω + y₁) * 2 := by ring
      _ = x₁ * (ω + 1) + y₁ * ω := by rw [h2]; ring
  have hsq2 : (x₂ * ω + y₂ * (ω + 1)) ^ 2 = x₂ * (ω + 1) + y₂ * ω := by
    calc
      (x₂ * ω + y₂ * (ω + 1)) ^ 2
          = x₂ ^ 2 * ω ^ 2 + y₂ ^ 2 * (ω ^ 2 + 2 * ω + 1) + 2 * (x₂ * y₂ * ω * (ω + 1)) := by
            ring
      _ = x₂ * (ω + 1) + y₂ * (ω + 1 + 2 * ω + 1) + 2 * (x₂ * y₂ * ω * (ω + 1)) := by
            rw [hx₂, hy₂, hω2]
      _ = x₂ * (ω + 1) + y₂ * ω + (x₂ * y₂ * ω * (ω + 1) + y₂ * ω + y₂) * 2 := by ring
      _ = x₂ * (ω + 1) + y₂ * ω := by rw [h2]; ring
  rw [hsq1, hsq2]
  linear_combination
    (2 * (x₁ * x₂ + y₁ * y₂ + x₁ * y₂ + y₁ * x₂)) * hω -
    (x₁ * x₂ + y₁ * y₂ + x₁ * y₂ + y₁ * x₂) * h2

/-- **Binary symplectic decomposition of the Hermitian trace inner product**: over a field `F` of
order four with `ω ^ 2 + ω + 1 = 0`, encoding binary pairs `(x₁, y₁)` and `(x₂, y₂)` in the
normal basis `(ω, ω ^ 2)` transforms the Hermitian trace inner product into the standard binary
symplectic form `x₁ ⬝ᵥ y₂ + y₁ ⬝ᵥ x₂`. -/
theorem traceInner_binary_decomposition (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (x₁ y₁ x₂ y₂ : ι → ZMod 2) :
    traceInner (fun i ↦ ZMod.cast (x₁ i) * ω + ZMod.cast (y₁ i) * ω ^ 2)
      (fun i ↦ ZMod.cast (x₂ i) * ω + ZMod.cast (y₂ i) * ω ^ 2) =
      ZMod.cast (x₁ ⬝ᵥ y₂ + y₁ ⬝ᵥ x₂) := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have h2 := two_eq_zero_of_natCard_eq_four hF
  rw [traceInner_def]
  have hsum : ∑ i : ι,
      ((ZMod.cast (x₁ i) * ω + ZMod.cast (y₁ i) * ω ^ 2) *
          (ZMod.cast (x₂ i) * ω + ZMod.cast (y₂ i) * ω ^ 2) ^ 2 +
        (ZMod.cast (x₁ i) * ω + ZMod.cast (y₁ i) * ω ^ 2) ^ 2 *
          (ZMod.cast (x₂ i) * ω + ZMod.cast (y₂ i) * ω ^ 2)) =
      ∑ i : ι, (ZMod.cast (x₁ i * y₂ i + y₁ i * x₂ i) : F) :=
    Finset.sum_congr rfl fun i _ ↦ traceInner_term_binary h2 hω (x₁ i) (y₁ i) (x₂ i) (y₂ i)
  rw [hsum]
  change ∑ i : ι, zmodTwoCastRingHom h2 (x₁ i * y₂ i + y₁ i * x₂ i) =
    zmodTwoCastRingHom h2 (x₁ ⬝ᵥ y₂ + y₁ ⬝ᵥ x₂)
  rw [← map_sum, Finset.sum_add_distrib]
  rfl

end TraceInner

/-! ### CSS coordinate encoding from binary pairs -/

section CssWord

/-- Encode a pair of binary words `(x, y)` into `ι → F` using the normal basis `(ω, ω ^ 2)` of a
field of order four: `(cssWord ω x y) i = ZMod.cast (x i) * ω + ZMod.cast (y i) * ω ^ 2`. -/
def cssWord {F ι : Type*} [CommRing F] (ω : F) (x y : ι → ZMod 2) : ι → F :=
  fun i ↦ ZMod.cast (x i) * ω + ZMod.cast (y i) * ω ^ 2

/-- Definitional expansion of `InformationTheory.Coding.cssWord`. -/
theorem cssWord_def {F ι : Type*} [CommRing F] (ω : F) (x y : ι → ZMod 2) :
    cssWord ω x y = fun i ↦ ZMod.cast (x i) * ω + ZMod.cast (y i) * ω ^ 2 :=
  rfl

/-- Coordinate evaluation of `InformationTheory.Coding.cssWord`. -/
@[simp]
theorem cssWord_apply {F ι : Type*} [CommRing F] (ω : F) (x y : ι → ZMod 2) (i : ι) :
    cssWord ω x y i = ZMod.cast (x i) * ω + ZMod.cast (y i) * ω ^ 2 :=
  rfl

/-- Encoding the zero pair yields the zero word. -/
@[simp]
theorem cssWord_zero {F ι : Type*} [CommRing F] (ω : F) :
    cssWord ω (0 : ι → ZMod 2) (0 : ι → ZMod 2) = 0 := by
  ext i
  simp

/-- Over a field of order four, `cssWord ω` is additive in the binary pair `(x, y)`. -/
theorem cssWord_add {F ι : Type*} [Field F] (hF : Nat.card F = 4) (ω : F)
    (x₁ y₁ x₂ y₂ : ι → ZMod 2) :
    cssWord ω (x₁ + x₂) (y₁ + y₂) = cssWord ω x₁ y₁ + cssWord ω x₂ y₂ := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have h2 := two_eq_zero_of_natCard_eq_four hF
  ext i
  simp only [cssWord_apply, Pi.add_apply, zmodTwo_cast_add h2]
  ring

private lemma cssWord_coord_eq_zmodTwoProdAddEquiv {F : Type*} [Field F]
    (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (a b : ZMod 2) :
    (ZMod.cast a : F) * ω + ZMod.cast b * ω ^ 2 =
      @zmodTwoProdAddEquiv F _ (Nat.finite_of_card_ne_zero (by omega)) hF ω hω (b, a + b) := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have h2 := two_eq_zero_of_natCard_eq_four hF
  rw [@zmodTwoProdAddEquiv_apply F _ (Nat.finite_of_card_ne_zero (by omega)),
    ZMod.natCast_val, ZMod.natCast_val, zmodTwo_cast_add h2]
  linear_combination (ZMod.cast b : F) * hω - (ω + 1) * (ZMod.cast b : F) * h2

/-- Over a field of order four, `cssWord ω` is injective on pairs of binary words. -/
theorem cssWord_injective {F ι : Type*} [Field F] (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) :
    Function.Injective (fun p : (ι → ZMod 2) × (ι → ZMod 2) ↦ cssWord ω p.1 p.2) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  have hcoord : ∀ i : ι, (x₁ i, y₁ i) = (x₂ i, y₂ i) := fun i ↦ by
    have hi := congrFun h i
    change (ZMod.cast (x₁ i) : F) * ω + ZMod.cast (y₁ i) * ω ^ 2 =
      (ZMod.cast (x₂ i) : F) * ω + ZMod.cast (y₂ i) * ω ^ 2 at hi
    rw [cssWord_coord_eq_zmodTwoProdAddEquiv hF hω,
      cssWord_coord_eq_zmodTwoProdAddEquiv hF hω] at hi
    have hpair :=
      (@zmodTwoProdAddEquiv F _ (Nat.finite_of_card_ne_zero (by omega)) hF ω hω).injective hi
    have hshear : Function.Injective (fun p : ZMod 2 × ZMod 2 ↦ (p.2, p.1 + p.2)) := by
      decide
    exact hshear hpair
  ext i
  · exact congrArg Prod.fst (hcoord i)
  · exact congrArg Prod.snd (hcoord i)

/-- Over a field of order four, `cssWord ω` is surjective onto `ι → F`. -/
theorem cssWord_surjective {F ι : Type*} [Field F] (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) :
    Function.Surjective (fun p : (ι → ZMod 2) × (ι → ZMod 2) ↦ cssWord ω p.1 p.2) := by
  intro w
  have hcoord : ∀ i : ι,
      ∃ p : ZMod 2 × ZMod 2, (ZMod.cast p.1 : F) * ω + ZMod.cast p.2 * ω ^ 2 = w i := by
    intro i
    obtain ⟨⟨u, v⟩, huv⟩ :=
      (@zmodTwoProdAddEquiv F _ (Nat.finite_of_card_ne_zero (by omega)) hF ω hω).surjective (w i)
    refine ⟨(u + v, u), ?_⟩
    rw [cssWord_coord_eq_zmodTwoProdAddEquiv hF hω]
    have huv_eq : u + v + u = v := by
      rcases zmodTwo_cases u with rfl | rfl <;> rcases zmodTwo_cases v with rfl | rfl <;> decide
    simpa [huv_eq] using huv
  choose f hf using hcoord
  exact ⟨(fun i ↦ (f i).1, fun i ↦ (f i).2), funext hf⟩

/-- Two CSS-encoded words are equal if and only if both binary components coincide. -/
theorem cssWord_inj {F ι : Type*} [Field F] (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) {x₁ y₁ x₂ y₂ : ι → ZMod 2} :
    cssWord ω x₁ y₁ = cssWord ω x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    have hp := cssWord_injective hF hω (a₁ := (x₁, y₁)) (a₂ := (x₂, y₂)) h
    exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Every word `w : ι → F` over a field of order four decomposes as `cssWord ω x y`. -/
theorem exists_cssWord_eq {F ι : Type*} [Field F] (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) (w : ι → F) :
    ∃ x y : ι → ZMod 2, cssWord ω x y = w := by
  obtain ⟨⟨x, y⟩, h⟩ := cssWord_surjective hF hω w
  exact ⟨x, y, h⟩

/-- The additive isomorphism `(ι → ZMod 2) × (ι → ZMod 2) ≃+ (ι → F)` given by `cssWord ω`. -/
noncomputable def cssWordAddEquiv {F ι : Type*} [Field F] (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) : (ι → ZMod 2) × (ι → ZMod 2) ≃+ (ι → F) :=
  AddEquiv.ofBijective
    ({ toFun := fun p ↦ cssWord ω p.1 p.2
       map_zero' := cssWord_zero ω
       map_add' := fun p q ↦ cssWord_add hF ω p.1 p.2 q.1 q.2 } :
      (ι → ZMod 2) × (ι → ZMod 2) →+ (ι → F))
    ⟨cssWord_injective hF hω, cssWord_surjective hF hω⟩

/-- Evaluation of `InformationTheory.Coding.cssWordAddEquiv`. -/
@[simp]
theorem cssWordAddEquiv_apply {F ι : Type*} [Field F] (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) (p : (ι → ZMod 2) × (ι → ZMod 2)) :
    cssWordAddEquiv hF hω p = cssWord ω p.1 p.2 :=
  rfl

/-- The Hamming weight of `cssWord ω x y` equals the number of coordinates where `x` or `y` is
nonzero. -/
theorem hammingNorm_cssWord {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (x y : ι → ZMod 2) :
    hammingNorm (cssWord ω x y) = (Finset.univ.filter fun i ↦ x i ≠ 0 ∨ y i ≠ 0).card := by
  rw [hammingNorm]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, ← not_and_or]
  refine not_congr ?_
  constructor
  · intro hi
    have h0 : cssWord ω (fun _ : Unit ↦ x i) (fun _ : Unit ↦ y i) =
        cssWord ω (0 : Unit → ZMod 2) (0 : Unit → ZMod 2) := by
      ext _
      change cssWord ω x y i = cssWord ω 0 0 ()
      rw [hi, cssWord_zero, Pi.zero_apply]
    have hp := (cssWord_inj hF hω).mp h0
    exact ⟨congrFun hp.1 (), congrFun hp.2 ()⟩
  · rintro ⟨hx, hy⟩
    simp [hx, hy]

/-- The Hamming weight of `cssWord ω x y` dominates both `hammingNorm x` and `hammingNorm y`. -/
theorem max_hammingNorm_le_hammingNorm_cssWord {F ι : Type*} [Field F] [Fintype ι]
    [DecidableEq F] (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (x y : ι → ZMod 2) :
    max (hammingNorm x) (hammingNorm y) ≤ hammingNorm (cssWord ω x y) := by
  rw [hammingNorm_cssWord hF hω, hammingNorm, hammingNorm]
  refine max_le (Finset.card_le_card fun i hi ↦ ?_) (Finset.card_le_card fun i hi ↦ ?_) <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  · exact Or.inl hi
  · exact Or.inr hi

/-- Setting the second binary component to `0` preserves Hamming weight. -/
theorem hammingNorm_cssWord_zero_right {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (x : ι → ZMod 2) :
    hammingNorm (cssWord ω x 0) = hammingNorm x := by
  rw [hammingNorm_cssWord hF hω, hammingNorm]
  congr 1; ext i; simp

/-- Setting the first binary component to `0` preserves Hamming weight. -/
theorem hammingNorm_cssWord_zero_left {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (y : ι → ZMod 2) :
    hammingNorm (cssWord ω 0 y) = hammingNorm y := by
  rw [hammingNorm_cssWord hF hω, hammingNorm]
  simp

/-- Trace inner product of two CSS-encoded words in terms of their binary components. -/
theorem traceInner_cssWord {F ι : Type*} [Field F] [Fintype ι]
    (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (x₁ y₁ x₂ y₂ : ι → ZMod 2) :
    traceInner (cssWord ω x₁ y₁) (cssWord ω x₂ y₂) =
      ZMod.cast (x₁ ⬝ᵥ y₂ + y₁ ⬝ᵥ x₂) :=
  traceInner_binary_decomposition hF hω x₁ y₁ x₂ y₂

end CssWord

/-! ### Private symplectic form helpers for trace biduality -/

private def addSubgroupToZModTwoSubmodule {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (H : AddSubgroup V) : Submodule (ZMod 2) V where
  carrier := H
  zero_mem' := H.zero_mem
  add_mem' := H.add_mem
  smul_mem' a x hx := by
    rcases zmodTwo_cases a with rfl | rfl
    · simp [H.zero_mem]
    · simp [hx]

private noncomputable def sympBilinForm (ι : Type*) [Fintype ι] :
    LinearMap.BilinForm (ZMod 2) ((ι → ZMod 2) × (ι → ZMod 2)) :=
  LinearMap.mk₂ (ZMod 2) (fun u v ↦ u.1 ⬝ᵥ v.2 + u.2 ⬝ᵥ v.1)
    (fun u₁ u₂ v ↦ by simp only [Prod.fst_add, Prod.snd_add, add_dotProduct]; ring)
    (fun a u v ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring)
    (fun u v₁ v₂ ↦ by simp only [Prod.fst_add, Prod.snd_add, dotProduct_add]; ring)
    (fun a u v ↦ by simp only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring)

private lemma sympBilinForm_apply (ι : Type*) [Fintype ι]
    (u v : (ι → ZMod 2) × (ι → ZMod 2)) :
    sympBilinForm ι u v = u.1 ⬝ᵥ v.2 + u.2 ⬝ᵥ v.1 :=
  rfl

private lemma sympBilinForm_isSymm (ι : Type*) [Fintype ι] :
    (sympBilinForm ι).IsSymm := by
  constructor
  intro u v
  simp only [sympBilinForm_apply, dotProduct_comm u.1 v.2, dotProduct_comm u.2 v.1, add_comm]

private lemma sympBilinForm_nondegenerate (ι : Type*) [Fintype ι] :
    (sympBilinForm ι).Nondegenerate := by
  classical
  have hleft : ∀ u : (ι → ZMod 2) × (ι → ZMod 2),
      (∀ v, sympBilinForm ι u v = 0) → u = 0 := by
    intro u hu
    ext i
    · have h := hu (0, Pi.single i 1)
      simpa [sympBilinForm_apply] using h
    · have h := hu (Pi.single i 1, 0)
      simpa [sympBilinForm_apply] using h
  exact ⟨hleft, fun v hv ↦ hleft v fun u ↦ ((sympBilinForm_isSymm ι).eq v u).trans (hv u)⟩

/-! ### Hermitian trace dual, trace self-orthogonality, and quantum distance -/

section TraceDual

variable {F ι : Type*} [Field F] [Fintype ι]

/-- The Hermitian trace dual of an additive code `C : AdditiveCode F ι` over a field of order
four, consisting of all words `v : ι → F` having vanishing trace inner product with every word
of `C`. -/
def traceDual (hF : Nat.card F = 4) (C : AdditiveCode F ι) : AdditiveCode F ι where
  carrier := { v : ι → F | ∀ u ∈ C, traceInner u v = 0 }
  zero_mem' _ _ := traceInner_zero_right _
  add_mem' {v₁ v₂} hv₁ hv₂ u hu := by
    rw [traceInner_add_right hF, hv₁ u hu, hv₂ u hu, add_zero]
  neg_mem' {v} hv u hu := by
    rw [traceInner_neg_right hF, hv u hu, neg_zero]

/-- Definitional characterization of `InformationTheory.Coding.traceDual`. -/
theorem traceDual_def (hF : Nat.card F = 4) (C : AdditiveCode F ι) :
    (traceDual hF C : Set (ι → F)) = { v : ι → F | ∀ u ∈ C, traceInner u v = 0 } :=
  rfl

/-- Membership in `traceDual hF C` means having zero trace inner product with every codeword
of `C`. -/
@[simp]
theorem mem_traceDual (hF : Nat.card F = 4) {C : AdditiveCode F ι} {v : ι → F} :
    v ∈ traceDual hF C ↔ ∀ u ∈ C, traceInner u v = 0 :=
  Iff.rfl

/-- Trace duality reverses inclusion of additive codes. -/
theorem traceDual_antitone (hF : Nat.card F = 4) :
    Antitone (traceDual (F := F) (ι := ι) hF) :=
  fun _ _ hCD _ hv u hu ↦ hv u (hCD hu)

/-- Every additive code is contained in its double trace dual. -/
theorem le_traceDual_traceDual (hF : Nat.card F = 4) (C : AdditiveCode F ι) :
    C ≤ traceDual hF (traceDual hF C) := by
  intro u hu v hv
  rw [traceInner_symm]
  exact hv u hu

private lemma comap_traceDual_eq_orthogonal (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) (C : AdditiveCode F ι) :
    (traceDual hF C).comap (cssWordAddEquiv hF hω).toAddMonoidHom =
      ((sympBilinForm ι).orthogonal
        (addSubgroupToZModTwoSubmodule
          (C.comap (cssWordAddEquiv hF hω).toAddMonoidHom))).toAddSubgroup := by
  ext v
  simp only [AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom, cssWordAddEquiv_apply,
    mem_traceDual, Submodule.mem_toAddSubgroup, LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro hv u hu
    have hu' : cssWord ω u.1 u.2 ∈ C := hu
    have htr := hv (cssWord ω u.1 u.2) hu'
    rw [traceInner_cssWord hF hω, zmodTwo_cast_eq_zero_iff] at htr
    exact htr
  · intro hv w hw
    obtain ⟨u₁, u₂, rfl⟩ := exists_cssWord_eq hF hω w
    rw [traceInner_cssWord hF hω, zmodTwo_cast_eq_zero_iff]
    have hw' : (u₁, u₂) ∈ addSubgroupToZModTwoSubmodule
        (C.comap (cssWordAddEquiv hF hω).toAddMonoidHom) := hw
    exact hv (u₁, u₂) hw'

/-- Taking the Hermitian trace dual twice recovers the original additive code over a field of
order four. -/
@[simp]
theorem traceDual_traceDual (hF : Nat.card F = 4) (C : AdditiveCode F ι) :
    traceDual hF (traceDual hF C) = C := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨ω, hω⟩ := exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hF
  set e := cssWordAddEquiv hF hω
  have hinj : Function.Injective (AddSubgroup.comap e.toAddMonoidHom) := by
    intro A B hAB
    ext x
    obtain ⟨p, rfl⟩ := e.surjective x
    simpa [AddSubgroup.ext_iff] using SetLike.ext_iff.mp hAB p
  apply hinj
  rw [comap_traceDual_eq_orthogonal hF hω, comap_traceDual_eq_orthogonal hF hω]
  have horth := LinearMap.BilinForm.orthogonal_orthogonal
    (sympBilinForm_nondegenerate ι) (sympBilinForm_isSymm ι).isRefl
    (addSubgroupToZModTwoSubmodule (C.comap e.toAddMonoidHom))
  exact congrArg Submodule.toAddSubgroup horth

/-- Trace dual inclusion is equivalent to inclusion in the opposite direction. -/
theorem traceDual_le_traceDual_iff (hF : Nat.card F = 4) {C D : AdditiveCode F ι} :
    traceDual hF C ≤ traceDual hF D ↔ D ≤ C := by
  refine ⟨fun h ↦ ?_, fun h ↦ traceDual_antitone hF h⟩
  simpa only [traceDual_traceDual] using traceDual_antitone hF h

/-- Trace duality is injective on additive codes over a field of order four. -/
theorem traceDual_injective (hF : Nat.card F = 4) :
    Function.Injective (traceDual (F := F) (ι := ι) hF) := by
  intro C D h
  simpa only [traceDual_traceDual] using congrArg (traceDual hF) h

/-- The trace dual of the zero additive code is the full space. -/
@[simp]
theorem traceDual_bot (hF : Nat.card F = 4) :
    traceDual hF (⊥ : AdditiveCode F ι) = ⊤ := by
  ext v
  simp

/-- The trace dual of the full space is the zero additive code. -/
@[simp]
theorem traceDual_top (hF : Nat.card F = 4) :
    traceDual hF (⊤ : AdditiveCode F ι) = ⊥ := by
  rw [← traceDual_bot hF, traceDual_traceDual]

/-- The trace dual of a join of additive codes is the intersection of their trace duals. -/
@[simp]
theorem traceDual_sup (hF : Nat.card F = 4) (C D : AdditiveCode F ι) :
    traceDual hF (C ⊔ D) = traceDual hF C ⊓ traceDual hF D := by
  ext v
  simp only [mem_traceDual, AddSubgroup.mem_inf]
  constructor
  · intro h
    exact ⟨fun u hu ↦ h u (AddSubgroup.mem_sup_left hu),
      fun u hu ↦ h u (AddSubgroup.mem_sup_right hu)⟩
  · rintro ⟨hC, hD⟩ u hu
    obtain ⟨x, hx, y, hy, rfl⟩ := AddSubgroup.mem_sup.mp hu
    rw [traceInner_add_left hF, hC x hx, hD y hy, add_zero]

/-- The trace dual of an intersection of additive codes is the join of their trace duals. -/
@[simp]
theorem traceDual_inf (hF : Nat.card F = 4) (C D : AdditiveCode F ι) :
    traceDual hF (C ⊓ D) = traceDual hF C ⊔ traceDual hF D := by
  apply traceDual_injective hF
  simp

/-- Over a field of order four, the cardinalities of an additive code and its trace dual
multiply to `4 ^ Fintype.card ι`. -/
theorem natCard_mul_natCard_traceDual (hF : Nat.card F = 4) (C : AdditiveCode F ι) :
    Nat.card C * Nat.card (traceDual hF C) = 4 ^ Fintype.card ι := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨ω, hω⟩ := exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hF
  set e := cssWordAddEquiv hF hω
  set W := addSubgroupToZModTwoSubmodule (C.comap e.toAddMonoidHom)
  have hcardC : Nat.card C = 2 ^ Module.finrank (ZMod 2) W := by
    have heq : Nat.card C = Nat.card W := by
      refine Nat.card_congr ⟨fun x ↦ ⟨e.symm x.1, show e.symm x.1 ∈ C.comap e.toAddMonoidHom by
          simp⟩,
        fun y ↦ ⟨e y.1, by
          have hy : y.1 ∈ C.comap e.toAddMonoidHom := y.2
          simpa using hy⟩,
        fun x ↦ Subtype.ext (e.apply_symm_apply x.1),
        fun y ↦ Subtype.ext (e.symm_apply_apply y.1)⟩
    rw [heq, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hcardDual : Nat.card (traceDual hF C) =
      2 ^ Module.finrank (ZMod 2) ((sympBilinForm ι).orthogonal W) := by
    have heq : Nat.card (traceDual hF C) =
        Nat.card ((sympBilinForm ι).orthogonal W) := by
      have hcomap := comap_traceDual_eq_orthogonal hF hω C
      refine Nat.card_congr ⟨fun x ↦ ⟨e.symm x.1, ?_⟩, fun y ↦ ⟨e y.1, ?_⟩,
        fun x ↦ Subtype.ext (e.apply_symm_apply x.1),
        fun y ↦ Subtype.ext (e.symm_apply_apply y.1)⟩
      · have hx : e.symm x.1 ∈ (traceDual hF C).comap e.toAddMonoidHom := by simp
        rw [hcomap] at hx
        exact hx
      · have hy : y.1 ∈ (traceDual hF C).comap e.toAddMonoidHom := by
          rw [hcomap]
          exact y.2
        simpa using hy
    rw [heq, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hfin : Module.finrank (ZMod 2) W +
      Module.finrank (ZMod 2) ((sympBilinForm ι).orthogonal W) = 2 * Fintype.card ι := by
    have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := sympBilinForm ι) W
    rw [(sympBilinForm_nondegenerate ι).ker_eq_bot, inf_bot_eq, finrank_bot, add_zero,
      Module.finrank_prod, Module.finrank_fintype_fun_eq_card, ← two_mul] at h
    exact h
  rw [hcardC, hcardDual, ← pow_add, hfin, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]

/-- An additive code `C` over a field of order four is *trace self-orthogonal* when it is
contained in its Hermitian trace dual `traceDual hF C`. -/
def IsTraceSelfOrthogonal (hF : Nat.card F = 4) (C : AdditiveCode F ι) : Prop :=
  C ≤ traceDual hF C

/-- Definitional characterization of `InformationTheory.Coding.IsTraceSelfOrthogonal`. -/
theorem isTraceSelfOrthogonal_def (hF : Nat.card F = 4) (C : AdditiveCode F ι) :
    IsTraceSelfOrthogonal hF C ↔ C ≤ traceDual hF C :=
  Iff.rfl

/-- An additive code is trace self-orthogonal if and only if every pair of its codewords has
vanishing Hermitian trace inner product. -/
theorem isTraceSelfOrthogonal_iff (hF : Nat.card F = 4) {C : AdditiveCode F ι} :
    IsTraceSelfOrthogonal hF C ↔ ∀ u ∈ C, ∀ v ∈ C, traceInner u v = 0 := by
  rw [isTraceSelfOrthogonal_def]
  exact ⟨fun h u hu v hv ↦ (mem_traceDual hF).mp (h hv) u hu,
    fun h v hv ↦ (mem_traceDual hF).mpr fun u hu ↦ h u hu v hv⟩

/-- A trace self-orthogonal additive code is contained in its trace dual. -/
theorem IsTraceSelfOrthogonal.le_traceDual {hF : Nat.card F = 4} {C : AdditiveCode F ι}
    (hC : IsTraceSelfOrthogonal hF C) : C ≤ traceDual hF C :=
  hC

/-- Trace self-orthogonality passes to additive subcodes. -/
theorem IsTraceSelfOrthogonal.mono {hF : Nat.card F = 4} {C D : AdditiveCode F ι}
    (hD : IsTraceSelfOrthogonal hF D) (hCD : C ≤ D) : IsTraceSelfOrthogonal hF C :=
  hCD.trans (hD.le_traceDual.trans (traceDual_antitone hF hCD))

/-- The trivial additive code is trace self-orthogonal. -/
theorem isTraceSelfOrthogonal_bot (hF : Nat.card F = 4) :
    IsTraceSelfOrthogonal hF (⊥ : AdditiveCode F ι) :=
  bot_le

/-- A trace self-orthogonal additive code of length `n` over a field of order four has at most
`2 ^ n` codewords. -/
theorem IsTraceSelfOrthogonal.natCard_le {hF : Nat.card F = 4} {C : AdditiveCode F ι}
    (hC : IsTraceSelfOrthogonal hF C) : Nat.card C ≤ 2 ^ Fintype.card ι := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have hle : Nat.card C ≤ Nat.card (traceDual hF C) :=
    Nat.card_le_card_of_injective (AddSubgroup.inclusion hC) (AddSubgroup.inclusion_injective hC)
  have hsq : Nat.card C ^ 2 ≤ (2 ^ Fintype.card ι) ^ 2 := by
    calc
      Nat.card C ^ 2 = Nat.card C * Nat.card C := sq _
      _ ≤ Nat.card C * Nat.card (traceDual hF C) := Nat.mul_le_mul_left _ hle
      _ = 4 ^ Fintype.card ι := natCard_mul_natCard_traceDual hF C
      _ = (2 ^ Fintype.card ι) ^ 2 := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2, pow_mul]
  exact le_of_pow_le_pow_left₀ (by decide) (Nat.zero_le _) hsq

/-- The quantum minimum distance of an additive code `C` over a field of order four, defined as
the minimum Hamming weight of words in `(traceDual hF C : Set (ι → F)) \ C` (defaulting to `0`
when `traceDual hF C ≤ C`). -/
noncomputable def quantumDistance [DecidableEq F] (hF : Nat.card F = 4)
    (C : AdditiveCode F ι) : ℕ :=
  Set.minHammingNorm ((traceDual hF C : Set (ι → F)) \ C)

/-- Definitional unfolding of `InformationTheory.Coding.quantumDistance`. -/
theorem quantumDistance_def [DecidableEq F] (hF : Nat.card F = 4) (C : AdditiveCode F ι) :
    quantumDistance hF C = Set.minHammingNorm ((traceDual hF C : Set (ι → F)) \ C) :=
  rfl

/-- The quantum minimum distance never exceeds the coordinate cardinality. -/
theorem quantumDistance_le_card [DecidableEq F] (hF : Nat.card F = 4) (C : AdditiveCode F ι) :
    quantumDistance hF C ≤ Fintype.card ι :=
  Set.minHammingNorm_le_card _

/-- When `traceDual hF C ≤ C`, the quantum minimum distance vanishes. -/
theorem quantumDistance_eq_zero_of_traceDual_le [DecidableEq F] (hF : Nat.card F = 4)
    {C : AdditiveCode F ι} (hC : traceDual hF C ≤ C) :
    quantumDistance hF C = 0 := by
  rw [quantumDistance_def, Set.sdiff_eq_empty.mpr hC, Set.minHammingNorm_empty]

end TraceDual

/-! ### Calderbank–Shor–Steane (CSS) construction -/

section CssCode

variable {F ι : Type*} [Field F] [Fintype ι]

/-- The Calderbank–Shor–Steane (CSS) additive code over a field `F` of order four built from
two binary linear codes `C₁, C₂ : LinearCode (ZMod 2) ι`, obtained as the image of
`C₁ × C₂.euclideanDual` under `cssWord ω`. -/
noncomputable def cssCode (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (C₁ C₂ : LinearCode (ZMod 2) ι) : AdditiveCode F ι :=
  (C₁.toAddSubgroup.prod C₂.euclideanDual.toAddSubgroup).map
    (cssWordAddEquiv hF hω).toAddMonoidHom

/-- Definitional unfolding of `InformationTheory.Coding.cssCode`. -/
theorem cssCode_def (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (C₁ C₂ : LinearCode (ZMod 2) ι) :
    cssCode hF hω C₁ C₂ =
      (C₁.toAddSubgroup.prod C₂.euclideanDual.toAddSubgroup).map
        (cssWordAddEquiv hF hω).toAddMonoidHom :=
  rfl

/-- Membership characterization for an arbitrary word `w : ι → F` in `cssCode hF hω C₁ C₂`. -/
theorem mem_cssCode_iff (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    {C₁ C₂ : LinearCode (ZMod 2) ι} {w : ι → F} :
    w ∈ cssCode hF hω C₁ C₂ ↔ ∃ x ∈ C₁, ∃ y ∈ C₂.euclideanDual, cssWord ω x y = w := by
  rw [cssCode_def, AddSubgroup.mem_map]
  constructor
  · rintro ⟨⟨x, y⟩, hxy, rfl⟩
    rw [AddSubgroup.mem_prod] at hxy
    exact ⟨x, hxy.1, y, hxy.2, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨(x, y), AddSubgroup.mem_prod.mpr ⟨hx, hy⟩, rfl⟩

/-- A CSS-encoded word `cssWord ω x y` lies in `cssCode hF hω C₁ C₂` if and only if `x ∈ C₁` and
`y ∈ C₂.euclideanDual`. -/
@[simp]
theorem cssWord_mem_cssCode_iff (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    {C₁ C₂ : LinearCode (ZMod 2) ι} {x y : ι → ZMod 2} :
    cssWord ω x y ∈ cssCode hF hω C₁ C₂ ↔ x ∈ C₁ ∧ y ∈ C₂.euclideanDual := by
  rw [mem_cssCode_iff]
  constructor
  · rintro ⟨x', hx', y', hy', h⟩
    obtain ⟨rfl, rfl⟩ := (cssWord_inj hF hω).mp h
    exact ⟨hx', hy'⟩
  · rintro ⟨hx, hy⟩
    exact ⟨x, hx, y, hy, rfl⟩

/-- Cardinality formula for `cssCode hF hω C₁ C₂`:
`|cssCode hF hω C₁ C₂| = 2 ^ (dim C₁ + (|ι| - dim C₂))`. -/
theorem natCard_cssCode (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (C₁ C₂ : LinearCode (ZMod 2) ι) :
    Nat.card (cssCode hF hω C₁ C₂) =
      2 ^ (Module.finrank (ZMod 2) C₁ + (Fintype.card ι - Module.finrank (ZMod 2) C₂)) := by
  set e := cssWordAddEquiv hF hω
  set H := C₁.toAddSubgroup.prod C₂.euclideanDual.toAddSubgroup
  have heq : Nat.card (cssCode hF hω C₁ C₂) = Nat.card H := by
    refine Nat.card_congr ⟨fun x ↦ ⟨e.symm x.1, ?_⟩, fun y ↦ ⟨e y.1, ?_⟩,
      fun x ↦ Subtype.ext (e.apply_symm_apply x.1),
      fun y ↦ Subtype.ext (e.symm_apply_apply y.1)⟩
    · obtain ⟨p, hp, hp_eq⟩ := (AddSubgroup.mem_map).mp x.2
      have hp_eq' : e p = x.1 := hp_eq
      rw [← hp_eq', e.symm_apply_apply]
      exact hp
    · exact AddSubgroup.mem_map.mpr ⟨y.1, y.2, rfl⟩
  have hprod : Nat.card H = Nat.card (C₁ × C₂.euclideanDual) :=
    Nat.card_congr ⟨fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩),
      fun p ↦ ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hdim₂ : Module.finrank (ZMod 2) C₂.euclideanDual =
      Fintype.card ι - Module.finrank (ZMod 2) C₂ := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual C₂
    omega
  rw [heq, hprod, Nat.card_prod, Module.natCard_eq_pow_finrank (K := ZMod 2) (V := C₁),
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V := C₂.euclideanDual), Nat.card_zmod,
    ← pow_add, hdim₂]

/-- When `C₁ ≤ C₂`, `|cssCode hF hω C₁ C₂| = 2 ^ (|ι| - (dim C₂ - dim C₁))`. -/
theorem natCard_cssCode_of_le (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    {C₁ C₂ : LinearCode (ZMod 2) ι} (h₁₂ : C₁ ≤ C₂) :
    Nat.card (cssCode hF hω C₁ C₂) =
      2 ^ (Fintype.card ι - (Module.finrank (ZMod 2) C₂ - Module.finrank (ZMod 2) C₁)) := by
  rw [natCard_cssCode]
  have hle₁₂ : Module.finrank (ZMod 2) C₁ ≤ Module.finrank (ZMod 2) C₂ :=
    Submodule.finrank_mono h₁₂
  have hle₂ : Module.finrank (ZMod 2) C₂ ≤ Fintype.card ι := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C₂
  congr 1
  omega

/-- The Hermitian trace dual of `cssCode hF hω C₁ C₂` is `cssCode hF hω C₂ C₁`. -/
@[simp]
theorem traceDual_cssCode (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (C₁ C₂ : LinearCode (ZMod 2) ι) :
    traceDual hF (cssCode hF hω C₁ C₂) = cssCode hF hω C₂ C₁ := by
  ext w
  obtain ⟨x₂, y₂, rfl⟩ := exists_cssWord_eq hF hω w
  rw [mem_traceDual, cssWord_mem_cssCode_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← Submodule.euclideanDual_euclideanDual C₂, Submodule.mem_euclideanDual]
      intro y₁ hy₁
      have h0 := h (cssWord ω 0 y₁)
        ((cssWord_mem_cssCode_iff hF hω).mpr ⟨C₁.zero_mem, hy₁⟩)
      rw [traceInner_cssWord hF hω, zero_dotProduct, zero_add, zmodTwo_cast_eq_zero_iff] at h0
      exact h0
    · rw [Submodule.mem_euclideanDual]
      intro x₁ hx₁
      have h0 := h (cssWord ω x₁ 0)
        ((cssWord_mem_cssCode_iff hF hω).mpr ⟨hx₁, C₂.euclideanDual.zero_mem⟩)
      rw [traceInner_cssWord hF hω, zero_dotProduct, add_zero, zmodTwo_cast_eq_zero_iff] at h0
      exact h0
  · rintro ⟨hx₂, hy₂⟩ u hu
    obtain ⟨x₁, hx₁, y₁, hy₁, rfl⟩ := (mem_cssCode_iff hF hω).mp hu
    rw [traceInner_cssWord hF hω, Submodule.mem_euclideanDual.mp hy₂ x₁ hx₁,
      Submodule.mem_euclideanDual'.mp hy₁ x₂ hx₂, add_zero, ZMod.cast_zero]

/-- A CSS code `cssCode hF hω C₁ C₂` is trace self-orthogonal if and only if `C₁ ≤ C₂`. -/
theorem isTraceSelfOrthogonal_cssCode_iff (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) (C₁ C₂ : LinearCode (ZMod 2) ι) :
    IsTraceSelfOrthogonal hF (cssCode hF hω C₁ C₂) ↔ C₁ ≤ C₂ := by
  rw [isTraceSelfOrthogonal_def, traceDual_cssCode]
  constructor
  · intro h x hx
    have hx' := h ((cssWord_mem_cssCode_iff hF hω).mpr ⟨hx, C₂.euclideanDual.zero_mem⟩)
    exact ((cssWord_mem_cssCode_iff hF hω).mp hx').1
  · intro h₁₂ w hw
    obtain ⟨x, hx, y, hy, rfl⟩ := (mem_cssCode_iff hF hω).mp hw
    exact (cssWord_mem_cssCode_iff hF hω).mpr ⟨h₁₂ hx, Submodule.euclideanDual_antitone h₁₂ hy⟩

omit [Fintype ι] in
/-- Strict inclusion `C₁ < C₂` ensures `(C₂ : Set (ι → K)) \ C₁` is nonempty. -/
theorem sdiff_nonempty_of_lt {K : Type*} [Field K] {C₁ C₂ : LinearCode K ι} (h₁₂ : C₁ < C₂) :
    ((C₂ : Set (ι → K)) \ C₁).Nonempty := by
  obtain ⟨x, hx₂, hx₁⟩ := IsConcreteLE.exists_of_lt h₁₂
  exact ⟨x, hx₂, hx₁⟩

/-- Strict inclusion `C₁ < C₂` ensures `(C₁.euclideanDual : Set (ι → K)) \ C₂.euclideanDual` is
nonempty. -/
theorem euclideanDual_sdiff_nonempty_of_lt {K : Type*} [Field K] {C₁ C₂ : LinearCode K ι}
    (h₁₂ : C₁ < C₂) :
    ((C₁.euclideanDual : Set (ι → K)) \ C₂.euclideanDual).Nonempty := by
  have hdual : C₂.euclideanDual < C₁.euclideanDual :=
    lt_of_le_not_ge (Submodule.euclideanDual_antitone h₁₂.le) fun h ↦
      h₁₂.not_ge (Submodule.euclideanDual_le_euclideanDual_iff.mp h)
  exact sdiff_nonempty_of_lt hdual

/-- **Calderbank–Rains–Shor–Sloane Theorem 9**: for binary linear codes `C₁ ≤ C₂`, the quantum
minimum distance of `cssCode hF hω C₁ C₂` equals
`min (Set.minHammingNorm (C₂ \ C₁)) (Set.minHammingNorm (C₁.euclideanDual \ C₂.euclideanDual))`. -/
theorem quantumDistance_cssCode [DecidableEq F] (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) {C₁ C₂ : LinearCode (ZMod 2) ι} (h₁₂ : C₁ ≤ C₂) :
    quantumDistance hF (cssCode hF hω C₁ C₂) =
      min (Set.minHammingNorm ((C₂ : Set (ι → ZMod 2)) \ C₁))
        (Set.minHammingNorm ((C₁.euclideanDual : Set (ι → ZMod 2)) \ C₂.euclideanDual)) := by
  rcases h₁₂.eq_or_lt with rfl | hlt
  · rw [quantumDistance_def, traceDual_cssCode]; simp
  · rw [quantumDistance_def, traceDual_cssCode]
    obtain ⟨x₀, hx₀₂, hx₀₁⟩ := sdiff_nonempty_of_lt hlt
    obtain ⟨y₀, hy₀₁, hy₀₂⟩ := euclideanDual_sdiff_nonempty_of_lt hlt
    set S : Set (ι → F) := (cssCode hF hω C₂ C₁ : Set (ι → F)) \ cssCode hF hω C₁ C₂
    set SX : Set (ι → ZMod 2) := (C₂ : Set (ι → ZMod 2)) \ C₁
    set SZ : Set (ι → ZMod 2) := (C₁.euclideanDual : Set (ι → ZMod 2)) \ C₂.euclideanDual
    have hSX : SX.Nonempty := ⟨x₀, hx₀₂, hx₀₁⟩
    have hSZ : SZ.Nonempty := ⟨y₀, hy₀₁, hy₀₂⟩
    have hS : S.Nonempty := ⟨cssWord ω x₀ 0,
      (cssWord_mem_cssCode_iff hF hω).mpr ⟨hx₀₂, C₁.euclideanDual.zero_mem⟩,
      fun h ↦ hx₀₁ ((cssWord_mem_cssCode_iff hF hω).mp h).1⟩
    apply le_antisymm
    · refine le_min ?_ ?_
      · obtain ⟨x, hx, hx_eq⟩ := Set.exists_mem_hammingNorm_eq_minHammingNorm hSX
        have hmem : cssWord ω x 0 ∈ S :=
          ⟨(cssWord_mem_cssCode_iff hF hω).mpr ⟨hx.1, C₁.euclideanDual.zero_mem⟩,
            fun h ↦ hx.2 ((cssWord_mem_cssCode_iff hF hω).mp h).1⟩
        calc
          Set.minHammingNorm S ≤ hammingNorm (cssWord ω x 0) := Set.minHammingNorm_le_of_mem hmem
          _ = hammingNorm x := hammingNorm_cssWord_zero_right hF hω x
          _ = Set.minHammingNorm SX := hx_eq
      · obtain ⟨y, hy, hy_eq⟩ := Set.exists_mem_hammingNorm_eq_minHammingNorm hSZ
        have hmem : cssWord ω 0 y ∈ S :=
          ⟨(cssWord_mem_cssCode_iff hF hω).mpr ⟨C₂.zero_mem, hy.1⟩,
            fun h ↦ hy.2 ((cssWord_mem_cssCode_iff hF hω).mp h).2⟩
        calc
          Set.minHammingNorm S ≤ hammingNorm (cssWord ω 0 y) := Set.minHammingNorm_le_of_mem hmem
          _ = hammingNorm y := hammingNorm_cssWord_zero_left hF hω y
          _ = Set.minHammingNorm SZ := hy_eq
    · rw [Set.le_minHammingNorm_iff hS]
      intro w hw
      rw [Set.mem_sdiff, SetLike.mem_coe, SetLike.mem_coe] at hw
      obtain ⟨x, y, rfl⟩ := exists_cssWord_eq hF hω w
      rw [cssWord_mem_cssCode_iff, cssWord_mem_cssCode_iff, not_and_or] at hw
      have hw₂₁ := hw.1
      have hw₁₂ := hw.2
      have hmax := max_hammingNorm_le_hammingNorm_cssWord hF hω x y
      rcases hw₁₂ with hx₁ | hy₂
      · exact (min_le_left _ _).trans
          ((Set.minHammingNorm_le_of_mem (show x ∈ SX from ⟨hw₂₁.1, hx₁⟩)).trans
            ((le_max_left _ _).trans hmax))
      · exact (min_le_right _ _).trans
          ((Set.minHammingNorm_le_of_mem (show y ∈ SZ from ⟨hw₂₁.2, hy₂⟩)).trans
            ((le_max_right _ _).trans hmax))

/-- A strict CSS inclusion `C₁ < C₂` produces strictly positive quantum minimum distance. -/
theorem pos_quantumDistance_cssCode_of_lt [DecidableEq F] (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) {C₁ C₂ : LinearCode (ZMod 2) ι} (h₁₂ : C₁ < C₂) :
    0 < quantumDistance hF (cssCode hF hω C₁ C₂) := by
  rw [quantumDistance_cssCode hF hω h₁₂.le]
  refine lt_min ?_ ?_
  · rw [← Nat.succ_le_iff, Set.le_minHammingNorm_iff (sdiff_nonempty_of_lt h₁₂)]
    intro x hx
    rw [Set.mem_sdiff, SetLike.mem_coe] at hx
    exact hammingNorm_pos_iff.mpr fun h ↦ hx.2 (h ▸ C₁.zero_mem)
  · rw [← Nat.succ_le_iff, Set.le_minHammingNorm_iff (euclideanDual_sdiff_nonempty_of_lt h₁₂)]
    intro y hy
    rw [Set.mem_sdiff, SetLike.mem_coe] at hy
    exact hammingNorm_pos_iff.mpr fun h ↦ hy.2 (h ▸ C₂.euclideanDual.zero_mem)

/-- For any strict inclusion `C₁ < C₂`, the quantum distance of `cssCode hF hω C₁ C₂` is bounded
below by `min (hammingMinDist C₂) (hammingMinDist C₁.euclideanDual)`. -/
theorem le_quantumDistance_cssCode_of_lt [DecidableEq F] (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) {C₁ C₂ : LinearCode (ZMod 2) ι} (h₁₂ : C₁ < C₂) :
    min (Set.hammingMinDist (C₂ : Set (ι → ZMod 2)))
      (Set.hammingMinDist (C₁.euclideanDual : Set (ι → ZMod 2))) ≤
      quantumDistance hF (cssCode hF hω C₁ C₂) := by
  rw [quantumDistance_cssCode hF hω h₁₂.le]
  refine le_min ?_ ?_
  · refine (min_le_left _ _).trans ((Set.le_minHammingNorm_iff (sdiff_nonempty_of_lt h₁₂)).mpr ?_)
    intro x hx
    rw [Set.mem_sdiff, SetLike.mem_coe, SetLike.mem_coe] at hx
    exact Set.hammingMinDist_le_hammingNorm C₂.zero_mem hx.1 fun h ↦ hx.2 (h ▸ C₁.zero_mem)
  · refine (min_le_right _ _).trans
      ((Set.le_minHammingNorm_iff (euclideanDual_sdiff_nonempty_of_lt h₁₂)).mpr ?_)
    intro y hy
    rw [Set.mem_sdiff, SetLike.mem_coe, SetLike.mem_coe] at hy
    exact Set.hammingMinDist_le_hammingNorm C₁.euclideanDual.zero_mem hy.1 fun h ↦
      hy.2 (h ▸ C₂.euclideanDual.zero_mem)

/-- When `C₁` is Euclidean self-orthogonal, `cssCode hF hω C₁ C₁.euclideanDual` is trace
self-orthogonal. -/
theorem isTraceSelfOrthogonal_cssCode_selfOrthogonal (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) {C₁ : LinearCode (ZMod 2) ι} (hC₁ : C₁.IsSelfOrthogonal) :
    IsTraceSelfOrthogonal hF (cssCode hF hω C₁ C₁.euclideanDual) :=
  (isTraceSelfOrthogonal_cssCode_iff hF hω C₁ C₁.euclideanDual).mpr hC₁.le_euclideanDual

/-- The self-orthogonal CSS code `cssCode hF hω C₁ C₁.euclideanDual` has cardinality
`2 ^ (2 * Module.finrank (ZMod 2) C₁)`. -/
theorem natCard_cssCode_selfOrthogonal (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) (C₁ : LinearCode (ZMod 2) ι) :
    Nat.card (cssCode hF hω C₁ C₁.euclideanDual) =
      2 ^ (2 * Module.finrank (ZMod 2) C₁) := by
  rw [natCard_cssCode]
  have hsum := Submodule.finrank_add_finrank_euclideanDual C₁
  congr 1
  omega

/-- For a Euclidean self-orthogonal binary linear code `C₁`, the quantum minimum distance of
`cssCode hF hω C₁ C₁.euclideanDual` equals `Set.minHammingNorm (C₁.euclideanDual \ C₁)`. -/
theorem quantumDistance_cssCode_selfOrthogonal [DecidableEq F] (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) {C₁ : LinearCode (ZMod 2) ι} (hC₁ : C₁.IsSelfOrthogonal) :
    quantumDistance hF (cssCode hF hω C₁ C₁.euclideanDual) =
      Set.minHammingNorm ((C₁.euclideanDual : Set (ι → ZMod 2)) \ C₁) := by
  rw [quantumDistance_cssCode hF hω hC₁.le_euclideanDual, Submodule.euclideanDual_euclideanDual,
    min_self]

/-- If a Euclidean self-orthogonal binary linear code `C₁` has strictly larger minimum distance
than its Euclidean dual, then `2 * Module.finrank (ZMod 2) C₁ < Fintype.card ι`. -/
theorem two_mul_finrank_lt_card_of_hammingMinDist_lt {C₁ : LinearCode (ZMod 2) ι}
    (hC₁ : C₁.IsSelfOrthogonal)
    (hlt : Set.hammingMinDist (C₁.euclideanDual : Set (ι → ZMod 2)) <
      Set.hammingMinDist (C₁ : Set (ι → ZMod 2))) :
    2 * Module.finrank (ZMod 2) C₁ < Fintype.card ι := by
  by_contra hge
  push Not at hge
  have hsd : C₁.IsSelfDual := hC₁.isSelfDual_of_card_le_two_mul_finrank hge
  rw [hsd.euclideanDual_eq] at hlt
  exact lt_irrefl _ hlt

/-- When `C₁` is nonzero and Euclidean self-orthogonal with
`(C₁.euclideanDual : Set (ι → ZMod 2)).hammingMinDist < (C₁ : Set (ι → ZMod 2)).hammingMinDist`,
the quantum minimum distance of `cssCode hF hω C₁ C₁.euclideanDual` equals the minimum Hamming
distance of `C₁.euclideanDual`. -/
theorem quantumDistance_cssCode_selfOrthogonal_eq_hammingMinDist [DecidableEq F]
    (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    {C₁ : LinearCode (ZMod 2) ι} (hC₁ : C₁.IsSelfOrthogonal) (hC₁_ne : C₁ ≠ ⊥)
    (hlt : Set.hammingMinDist (C₁.euclideanDual : Set (ι → ZMod 2)) <
      Set.hammingMinDist (C₁ : Set (ι → ZMod 2))) :
    quantumDistance hF (cssCode hF hω C₁ C₁.euclideanDual) =
      Set.hammingMinDist (C₁.euclideanDual : Set (ι → ZMod 2)) := by
  rw [quantumDistance_cssCode_selfOrthogonal hF hω hC₁]
  exact Set.minHammingNorm_sdiff_eq_hammingMinDist_of_lt hC₁.le_euclideanDual hC₁_ne hlt

/-- Combined parameter package for the self-orthogonal CSS specialization: when `C₁` is nonzero,
Euclidean self-orthogonal, and satisfies `d(C₁.euclideanDual) < d(C₁)`, the CSS code
`Q = cssCode hF hω C₁ C₁.euclideanDual` is trace self-orthogonal of cardinality
`2 ^ (2 * dim C₁)` with `2 * dim C₁ < |ι|` and quantum distance `d(C₁.euclideanDual)`. -/
theorem cssCode_selfOrthogonal_parameters [DecidableEq F] (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) {C₁ : LinearCode (ZMod 2) ι} (hC₁ : C₁.IsSelfOrthogonal)
    (hC₁_ne : C₁ ≠ ⊥)
    (hlt : Set.hammingMinDist (C₁.euclideanDual : Set (ι → ZMod 2)) <
      Set.hammingMinDist (C₁ : Set (ι → ZMod 2))) :
    IsTraceSelfOrthogonal hF (cssCode hF hω C₁ C₁.euclideanDual) ∧
      Nat.card (cssCode hF hω C₁ C₁.euclideanDual) = 2 ^ (2 * Module.finrank (ZMod 2) C₁) ∧
      2 * Module.finrank (ZMod 2) C₁ < Fintype.card ι ∧
      quantumDistance hF (cssCode hF hω C₁ C₁.euclideanDual) =
        Set.hammingMinDist (C₁.euclideanDual : Set (ι → ZMod 2)) :=
  ⟨isTraceSelfOrthogonal_cssCode_selfOrthogonal hF hω hC₁,
    natCard_cssCode_selfOrthogonal hF hω C₁,
    two_mul_finrank_lt_card_of_hammingMinDist_lt hC₁ hlt,
    quantumDistance_cssCode_selfOrthogonal_eq_hammingMinDist hF hω hC₁ hC₁_ne hlt⟩

end CssCode

section GaloisFieldWitnesses

private lemma repetition_fin_four_isSelfOrthogonal :
    (repetitionCode (ZMod 2) (Fin 4)).IsSelfOrthogonal := by
  rw [Submodule.isSelfOrthogonal_iff]
  intro x hx y hy
  obtain ⟨a, rfl⟩ := (mem_repetitionCode (ZMod 2) (Fin 4)).mp hx
  obtain ⟨b, rfl⟩ := (mem_repetitionCode (ZMod 2) (Fin 4)).mp hy
  rcases zmodTwo_cases a with rfl | rfl <;> rcases zmodTwo_cases b with rfl | rfl <;> decide

private lemma repetition_fin_four_finrank :
    Module.finrank (ZMod 2) (repetitionCode (ZMod 2) (Fin 4)) = 1 := by
  have hcard : Nat.card (repetitionCode (ZMod 2) (Fin 4)) = 2 := by simp
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod] at hcard
  exact Nat.pow_right_injective le_rfl (hcard.trans (by norm_num))

private lemma singleParityCheck_fin_four_minDist :
    Set.hammingMinDist (singleParityCheckCode (ZMod 2) (Fin 4) : Set (Fin 4 → ZMod 2)) = 2 := by
  have hw : (![1, 1, 0, 0] : Fin 4 → ZMod 2) ∈ singleParityCheckCode (ZMod 2) (Fin 4) := by
    rw [mem_singleParityCheckCode]; decide
  have hw0 : (![1, 1, 0, 0] : Fin 4 → ZMod 2) ≠ 0 := by decide
  refine le_antisymm
    ((Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hw hw0).trans_eq (by decide)) ?_
  have hne : (singleParityCheckCode (ZMod 2) (Fin 4)).toAddSubgroup ≠ ⊥ := fun hbot ↦
    hw0 (AddSubgroup.mem_bot.mp (hbot ▸
      (show (![1, 1, 0, 0] : Fin 4 → ZMod 2) ∈
        (singleParityCheckCode (ZMod 2) (Fin 4)).toAddSubgroup from hw)))
  change 2 ≤ Set.hammingMinDist
    ((singleParityCheckCode (ZMod 2) (Fin 4)).toAddSubgroup : Set (Fin 4 → ZMod 2))
  rw [Set.le_hammingMinDist_iff_hammingNorm hne]
  intro x hx hx0
  have hx' : x ∈ singleParityCheckCode (ZMod 2) (Fin 4) := hx
  rw [mem_singleParityCheckCode] at hx'
  clear hx; revert x hx' hx0; decide

private lemma asymmetric_fin_four_minNorm_right :
    Set.minHammingNorm
      ((singleParityCheckCode (ZMod 2) (Fin 4) : Set (Fin 4 → ZMod 2)) \
        (Submodule.span (ZMod 2) {![1, 1, 0, 0], ![0, 0, 1, 1]}).euclideanDual) = 2 := by
  let C₂ : LinearCode (ZMod 2) (Fin 4) :=
    Submodule.span (ZMod 2) {![1, 1, 0, 0], ![0, 0, 1, 1]}
  have hw : (![1, 0, 1, 0] : Fin 4 → ZMod 2) ∈
      (singleParityCheckCode (ZMod 2) (Fin 4) : Set (Fin 4 → ZMod 2)) \ C₂.euclideanDual := by
    refine ⟨by rw [SetLike.mem_coe, mem_singleParityCheckCode]; decide, fun h ↦ ?_⟩
    have hdot := Submodule.mem_euclideanDual.mp h ![1, 1, 0, 0] (Submodule.subset_span (by simp))
    revert hdot; decide
  refine le_antisymm ((Set.minHammingNorm_le_of_mem hw).trans_eq (by decide)) ?_
  rw [Set.le_minHammingNorm_iff ⟨_, hw⟩]
  intro y hy
  rw [Set.mem_sdiff, SetLike.mem_coe, SetLike.mem_coe, mem_singleParityCheckCode,
    Submodule.mem_euclideanDual] at hy
  have hy2_ne : y ⬝ᵥ ![1, 1, 0, 0] ≠ 0 ∨ y ⬝ᵥ ![0, 0, 1, 1] ≠ 0 := by
    by_contra hcon; push Not at hcon; apply hy.2; intro x hx
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
    rw [dotProduct_comm, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, hcon.1, hcon.2, mul_zero, mul_zero, add_zero]
  have hy1 := hy.1; clear hy; revert y hy1 hy2_ne; decide

/-- The Galois field `GaloisField 2 2` has cardinality `4`. -/
theorem natCard_galoisField_two_two : Nat.card (GaloisField 2 2) = 4 :=
  (GaloisField.card (p := 2) (n := 2) (by decide)).trans (by norm_num)

/-- Concrete `[[4, 2, 2]]` self-orthogonal CSS quantum code over `GaloisField 2 2`, constructed
from the length-`4` binary repetition code `C₁` and its single-parity-check Euclidean dual
`C₁.euclideanDual`. -/
theorem exists_cssCode_galoisField_four :
    ∃ (hF : Nat.card (GaloisField 2 2) = 4) (ω : GaloisField 2 2)
      (hω : ω ^ 2 + ω + 1 = 0) (C₁ : LinearCode (ZMod 2) (Fin 4)),
      C₁.IsSelfOrthogonal ∧
      IsTraceSelfOrthogonal hF (cssCode hF hω C₁ C₁.euclideanDual) ∧
      Nat.card (cssCode hF hω C₁ C₁.euclideanDual) = 4 ∧
      @quantumDistance _ _ _ _ (Classical.decEq _) hF (cssCode hF hω C₁ C₁.euclideanDual) = 2 := by
  have hF : Nat.card (GaloisField 2 2) = 4 := natCard_galoisField_two_two
  obtain ⟨ω, hω⟩ := exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hF
  let C₁ : LinearCode (ZMod 2) (Fin 4) := repetitionCode (ZMod 2) (Fin 4)
  have hC₁ := repetition_fin_four_isSelfOrthogonal
  have hw : Function.const (Fin 4) (1 : ZMod 2) ∈ C₁ :=
    (mem_repetitionCode (ZMod 2) (Fin 4)).mpr ⟨1, rfl⟩
  have hw0 : Function.const (Fin 4) (1 : ZMod 2) ≠ 0 := by decide
  have hC₁_ne : C₁ ≠ ⊥ := fun hbot ↦ by
    have hmem : Function.const (Fin 4) (1 : ZMod 2) ∈ (⊥ : LinearCode (ZMod 2) (Fin 4)) :=
      hbot ▸ hw
    have h0 := congrFun ((Submodule.mem_bot (ZMod 2)).mp hmem) 0
    revert h0; decide
  have hdist_dual : Set.hammingMinDist (C₁.euclideanDual : Set (Fin 4 → ZMod 2)) = 2 := by
    rw [euclideanDual_repetitionCode]; exact singleParityCheck_fin_four_minDist
  have hdist_C₁ : Set.hammingMinDist (C₁ : Set (Fin 4 → ZMod 2)) = 4 := by
    refine le_antisymm
      ((Set.hammingMinDist_le_hammingNorm C₁.zero_mem hw hw0).trans_eq (by decide)) ?_
    have hne : C₁.toAddSubgroup ≠ ⊥ := fun hbot ↦
      hw0 (AddSubgroup.mem_bot.mp (hbot ▸ (hw : _ ∈ C₁.toAddSubgroup)))
    change 4 ≤ Set.hammingMinDist (C₁.toAddSubgroup : Set (Fin 4 → ZMod 2))
    rw [Set.le_hammingMinDist_iff_hammingNorm hne]
    intro x hx hx0
    obtain ⟨a, rfl⟩ := (mem_repetitionCode (ZMod 2) (Fin 4)).mp hx
    rcases zmodTwo_cases a with rfl | rfl
    · exact False.elim (hx0 rfl)
    · decide
  refine ⟨hF, ω, hω, C₁, hC₁, isTraceSelfOrthogonal_cssCode_selfOrthogonal hF hω hC₁, ?_, ?_⟩
  · rw [natCard_cssCode_selfOrthogonal, repetition_fin_four_finrank]; norm_num
  · classical
    have hlt : Set.hammingMinDist (C₁.euclideanDual : Set (Fin 4 → ZMod 2)) <
        Set.hammingMinDist (C₁ : Set (Fin 4 → ZMod 2)) := by
      rw [hdist_dual, hdist_C₁]; decide
    rw [quantumDistance_cssCode_selfOrthogonal_eq_hammingMinDist hF hω hC₁ hC₁_ne hlt, hdist_dual]

/-- Concrete asymmetric `[[4, 1, 2]]` CSS quantum code over `GaloisField 2 2` with strict
subcode inclusion `C₁ < C₂` and `C₂ ≠ C₁.euclideanDual`. -/
theorem exists_asymmetric_cssCode_galoisField_four :
    ∃ (hF : Nat.card (GaloisField 2 2) = 4) (ω : GaloisField 2 2)
      (hω : ω ^ 2 + ω + 1 = 0) (C₁ C₂ : LinearCode (ZMod 2) (Fin 4)),
      C₁ < C₂ ∧
      C₂ ≠ C₁.euclideanDual ∧
      IsTraceSelfOrthogonal hF (cssCode hF hω C₁ C₂) ∧
      Nat.card (cssCode hF hω C₁ C₂) = 8 ∧
      @quantumDistance _ _ _ _ (Classical.decEq _) hF (cssCode hF hω C₁ C₂) = 2 := by
  have hF : Nat.card (GaloisField 2 2) = 4 := natCard_galoisField_two_two
  obtain ⟨ω, hω⟩ := exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hF
  let C₁ : LinearCode (ZMod 2) (Fin 4) := repetitionCode (ZMod 2) (Fin 4)
  let C₂ : LinearCode (ZMod 2) (Fin 4) :=
    Submodule.span (ZMod 2) {![1, 1, 0, 0], ![0, 0, 1, 1]}
  have hmem₂ : ∀ x : Fin 4 → ZMod 2, x ∈ C₂ ↔ x 0 = x 1 ∧ x 2 = x 3 := fun x ↦ by
    rw [Submodule.mem_span_pair]
    exact ⟨by rintro ⟨a, b, rfl⟩; simp,
      fun ⟨h01, h23⟩ ↦ ⟨x 0, x 2, by ext i; fin_cases i <;> simp [h01, h23]⟩⟩
  have hle : C₁ ≤ C₂ := fun x hx ↦ by
    obtain ⟨a, rfl⟩ := (mem_repetitionCode (ZMod 2) (Fin 4)).mp hx; exact (hmem₂ _).mpr ⟨rfl, rfl⟩
  have hnotle : ¬ (C₂ ≤ C₁) := fun h ↦ by
    obtain ⟨a, ha⟩ := (mem_repetitionCode (ZMod 2) (Fin 4)).mp
      (h ((hmem₂ ![1, 1, 0, 0]).mpr ⟨rfl, rfl⟩))
    have h02 : (1 : ZMod 2) = 0 := (congrFun ha 0).symm.trans (congrFun ha 2); revert h02; decide
  have hne_dual : C₂ ≠ C₁.euclideanDual := fun h ↦ by
    have hm : (![1, 0, 1, 0] : Fin 4 → ZMod 2) ∈ C₁.euclideanDual := by
      rw [euclideanDual_repetitionCode, mem_singleParityCheckCode]; decide
    rw [← h, hmem₂] at hm; have h01 : (1 : ZMod 2) = 0 := hm.1; revert h01; decide
  have hfin₂ : Module.finrank (ZMod 2) C₂ = 2 := by
    have hcard : Nat.card C₂ = 4 := by
      have heq : Nat.card C₂ = Nat.card (ZMod 2 × ZMod 2) := Nat.card_congr
        ⟨fun x ↦ (x.1 0, x.1 2),
         fun p ↦ ⟨(![p.1, p.1, p.2, p.2] : Fin 4 → ZMod 2),
           (hmem₂ ![p.1, p.1, p.2, p.2]).mpr ⟨rfl, rfl⟩⟩,
         fun x ↦ Subtype.ext (by
           obtain ⟨h01, h23⟩ := (hmem₂ x.1).mp x.2; ext i; fin_cases i <;> simp [h01, h23]),
         fun _ ↦ rfl⟩
      rw [heq, Nat.card_prod, Nat.card_zmod]
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod] at hcard
    exact Nat.pow_right_injective le_rfl (hcard.trans (by norm_num))
  have hdX : Set.minHammingNorm ((C₂ : Set (Fin 4 → ZMod 2)) \ C₁) = 2 := by
    have hw : (![1, 1, 0, 0] : Fin 4 → ZMod 2) ∈ (C₂ : Set (Fin 4 → ZMod 2)) \ C₁ :=
      ⟨(hmem₂ _).mpr ⟨rfl, rfl⟩, fun hm ↦ by
        obtain ⟨a, ha⟩ := (mem_repetitionCode (ZMod 2) (Fin 4)).mp hm
        have h02 : (1 : ZMod 2) = 0 := (congrFun ha 0).symm.trans (congrFun ha 2)
        revert h02; decide⟩
    refine le_antisymm ((Set.minHammingNorm_le_of_mem hw).trans_eq (by decide)) ?_
    rw [Set.le_minHammingNorm_iff ⟨_, hw⟩]
    intro x hx
    rw [Set.mem_sdiff, SetLike.mem_coe, SetLike.mem_coe, hmem₂, mem_repetitionCode] at hx
    have hx2 := hx.1; have hx1 := hx.2; clear hx; revert x hx2 hx1; decide
  have hdZ : Set.minHammingNorm ((C₁.euclideanDual : Set (Fin 4 → ZMod 2)) \ C₂.euclideanDual) =
      2 := by rw [euclideanDual_repetitionCode]; exact asymmetric_fin_four_minNorm_right
  refine ⟨hF, ω, hω, C₁, C₂, lt_of_le_not_ge hle hnotle, hne_dual,
    (isTraceSelfOrthogonal_cssCode_iff hF hω C₁ C₂).mpr hle, ?_, ?_⟩
  · rw [natCard_cssCode, repetition_fin_four_finrank, hfin₂]; norm_num
  · classical
    rw [quantumDistance_cssCode hF hω (lt_of_le_not_ge hle hnotle).le, hdX, hdZ, min_self]

end GaloisFieldWitnesses

end InformationTheory.Coding
