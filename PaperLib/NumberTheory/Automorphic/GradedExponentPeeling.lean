/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.IsobaricGrothendieck
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Order

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Arthur–Clozel Graded Exponent Peeling and Complex Meromorphic Multiplicity-One

Descending real-exponent filtration, rightmost real-edge pole localization via Mathlib's
`meromorphicOrderAt`, and multiset uniqueness for real-shifted isobaric representations
$G = \boxplus_a \pi_a[r_a] = \bigoplus_{r \in \mathbb{R}} G_{[r]}[r]$ ($r_a \in \mathbb{R}$) modeled
directly on finitely supported maps `ℝ →₀ (ι →₀ ℕ)` and `ℝ →₀ (ι →₀ ℤ)`:

1. **Slice-to-multiset isomorphism** (`gradedIsobaricEquivTwistedMultiset`):
   additive monoid isomorphism between `GradedIsobaricRep ι` (`ℝ →₀ (ι →₀ ℕ)`) and
   `Multiset (TwistedCuspidalAtom ι)`, together with matrix-rank gradings `gradedTotalRank` and
   `gradedRankPartition`.
2. **Contragredient, Hermitian dual, twist shifts, and descending filtration**: involutive slice
   duals, real-exponent shifts `twistShift`, faithful virtual Grothendieck embedding
   `toVirtualGraded`, and strict descent of support cardinality, maximal real shift `maxExponent`,
   and total rank under `peelTopSlice`.
3. **Complex meromorphic localization and Arthur–Clozel peeling**: `IsUnitaryRankinKernel` in
   terms of `Meromorphic` and `meromorphicOrderAt`, exact rightmost real-edge pole order at
   $z = 1 + t_1 + t_2$ matching `virtualRankinPairing` from `IsobaricGrothendieck`, inductive
   multiplicity-one `arthur_clozel_graded_isobaric_uniqueness`, common-summand cancellation, and
   virtual rightmost-pole positivity.
4. **Concrete meromorphic realizations and sharpness**: the Kronecker polar kernel
   `kroneckerRankinKernel`, twist-normalization ambiguity, and critical-strip zero masking
   `criticalZeroMaskKernel` via `meromorphicOrderAt`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* J. Arthur and L. Clozel (1989), *Simple Algebras, Base Change, and the Advanced Theory of the
  Trace Formula*, Ann. of Math. Stud. 120, Princeton Univ. Press, Ch. 3, Sec. 4.
* H. Jacquet and J. A. Shalika (1981), *On Euler products and the classification of automorphic
  forms II*, Amer. J. Math. 103, 777–815, Sec. 3–4.
-/

public section

namespace PaperLib.NumberTheory.Automorphic

open _root_.Automorphic.IsobaricGrothendieck

/-! ### 1. Twisted Cuspidal Atoms and Slice-to-Multiset Equivalence -/

/-- Irreducible twisted unitary cuspidal summand $\pi[r] := \pi \otimes |\det|^{-r}$, specified by
a unitary cuspidal equivalence class `cusp : ι` and a real Satake shift `exponent : ℝ`. -/
@[ext]
structure TwistedCuspidalAtom (ι : Type*) where
  /-- Underlying unitary cuspidal equivalence class $\pi$. -/
  cusp : ι
  /-- Real Satake shift exponent $r \in \mathbb{R}$. -/
  exponent : ℝ

/-- Real-exponent graded isobaric representation $G = \bigoplus_{r \in \mathbb{R}} G_{[r]}[r]$,
encoded directly as a finitely supported map from real shift exponents to unitary slices
`ι →₀ ℕ`. -/
abbrev GradedIsobaricRep (ι : Type*) : Type _ := ℝ →₀ (ι →₀ ℕ)

section GradedMonoid

variable {ι : Type*}

/-- Total matrix rank
$\sum_{r \in \mathbb{R}} \sum_{\pi \in \iota} G_{[r]}(\pi)\,\mathrm{rank}(\pi)$
relative to a cuspidal rank map `rank : ι → ℕ`. -/
@[expose]
noncomputable def gradedTotalRank (rank : ι → ℕ) (G : GradedIsobaricRep ι) : ℕ :=
  G.sum fun _ U ↦ U.sum fun π m ↦ m * rank π

/-- Total rank of `0 : GradedIsobaricRep ι` is `0`. -/
@[scoped simp]
theorem gradedTotalRank_zero (rank : ι → ℕ) :
    gradedTotalRank rank (0 : GradedIsobaricRep ι) = 0 := by
  simp only [gradedTotalRank, Finsupp.sum_zero_index]

/-- Total matrix rank is additive across graded isobaric direct sums. -/
@[scoped simp]
theorem gradedTotalRank_add (rank : ι → ℕ) (G₁ G₂ : GradedIsobaricRep ι) :
    gradedTotalRank rank (G₁ + G₂) = gradedTotalRank rank G₁ + gradedTotalRank rank G₂ := by
  unfold gradedTotalRank
  exact Finsupp.sum_add_index' (fun _ ↦ by simp only [Finsupp.sum_zero_index])
    (fun _ _ _ ↦ Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ m₁ m₂ ↦ add_mul m₁ m₂ _))

/-- Total matrix rank of a single-exponent slice `Finsupp.single r U`. -/
@[scoped simp]
theorem gradedTotalRank_single (rank : ι → ℕ) (r : ℝ) (U : ι →₀ ℕ) :
    gradedTotalRank rank (Finsupp.single r U) = U.sum fun π m ↦ m * rank π := by
  unfold gradedTotalRank
  exact Finsupp.sum_single_index (by simp only [Finsupp.sum_zero_index])

/-- When every cuspidal class has positive matrix rank (`∀ π, 0 < rank π`), `gradedTotalRank`
vanishes if and only if `G = 0`. -/
theorem gradedTotalRank_eq_zero_iff {rank : ι → ℕ} (hrank : ∀ π : ι, 0 < rank π)
    (G : GradedIsobaricRep ι) :
    gradedTotalRank rank G = 0 ↔ G = 0 := by
  constructor
  · intro h
    dsimp only [gradedTotalRank, Finsupp.sum] at h
    rw [Finset.sum_eq_zero_iff] at h
    ext r π
    by_cases hr : r ∈ G.support
    · have hu := Finset.sum_eq_zero_iff.mp (h r hr)
      by_cases hπ : π ∈ (G r).support
      · rcases Nat.mul_eq_zero.mp (hu π hπ) with hm0 | hrk0
        · simp [hm0]
        · exact absurd hrk0 (Nat.ne_of_gt (hrank π))
      · rw [Finsupp.notMem_support_iff.mp hπ]; simp
    · rw [Finsupp.notMem_support_iff.mp hr]; simp
  · rintro rfl; exact gradedTotalRank_zero rank

/-- Strict positivity `0 < gradedTotalRank rank G` characterizes `G ≠ 0` when `rank` is positive. -/
theorem gradedTotalRank_pos_iff {rank : ι → ℕ} (hrank : ∀ π : ι, 0 < rank π)
    (G : GradedIsobaricRep ι) :
    0 < gradedTotalRank rank G ↔ G ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, gradedTotalRank_eq_zero_iff hrank]

/-- Multiset of positive cuspidal summand matrix ranks across all real exponents. -/
@[expose]
noncomputable def gradedRankPartition (rank : ι → ℕ) (G : GradedIsobaricRep ι) : Multiset ℕ :=
  G.sum fun _ U ↦ U.sum fun π m ↦ Multiset.replicate m (rank π)

/-- Rank partition of `0` is empty. -/
@[scoped simp]
theorem gradedRankPartition_zero (rank : ι → ℕ) :
    gradedRankPartition rank (0 : GradedIsobaricRep ι) = 0 := by
  simp only [gradedRankPartition, Finsupp.sum_zero_index]

/-- Rank partition is additive across graded isobaric direct sums. -/
@[scoped simp]
theorem gradedRankPartition_add (rank : ι → ℕ) (G₁ G₂ : GradedIsobaricRep ι) :
    gradedRankPartition rank (G₁ + G₂) =
      gradedRankPartition rank G₁ + gradedRankPartition rank G₂ := by
  unfold gradedRankPartition
  exact Finsupp.sum_add_index' (fun _ ↦ by simp only [Finsupp.sum_zero_index]) fun _ _ _ ↦
    Finsupp.sum_add_index' (fun _ ↦ Multiset.replicate_zero _)
      (fun π m₁ m₂ ↦ by rw [add_comm m₁ m₂, Multiset.replicate_add, add_comm])

/-- Rank partition of a single-exponent slice `Finsupp.single r U`. -/
@[scoped simp]
theorem gradedRankPartition_single (rank : ι → ℕ) (r : ℝ) (U : ι →₀ ℕ) :
    gradedRankPartition rank (Finsupp.single r U) =
      U.sum fun π m ↦ Multiset.replicate m (rank π) := by
  unfold gradedRankPartition
  exact Finsupp.sum_single_index (by simp only [Finsupp.sum_zero_index])

/-- The parts of `gradedRankPartition rank G` sum to `gradedTotalRank rank G`. -/
theorem sum_gradedRankPartition_eq_gradedTotalRank (rank : ι → ℕ) (G : GradedIsobaricRep ι) :
    (gradedRankPartition rank G).sum = gradedTotalRank rank G := by
  unfold gradedRankPartition gradedTotalRank Finsupp.sum
  rw [Multiset.sum_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Multiset.sum_sum]
  exact Finset.sum_congr rfl fun π _ ↦ by rw [Multiset.sum_replicate, smul_eq_mul]

/-- Zero never belongs to `gradedRankPartition rank G` when `∀ π, 0 < rank π`. -/
theorem zero_notMem_gradedRankPartition {rank : ι → ℕ} (hrank : ∀ π : ι, 0 < rank π)
    (G : GradedIsobaricRep ι) :
    (0 : ℕ) ∉ gradedRankPartition rank G := by
  unfold gradedRankPartition Finsupp.sum
  rw [Multiset.mem_sum]
  rintro ⟨r, -, hr⟩
  rcases Multiset.mem_sum.mp hr with ⟨π, -, hπ⟩
  exact Nat.ne_of_gt (hrank π) (Multiset.eq_of_mem_replicate hπ).symm

/-- Atomic graded isobaric representation $\pi[r] := \delta_r \cdot \delta_\pi$. -/
@[expose]
noncomputable def ofTwistedAtom (a : TwistedCuspidalAtom ι) : GradedIsobaricRep ι :=
  Finsupp.single a.exponent (Finsupp.single a.cusp 1)

/-- Assembles a multiset of twisted cuspidal atoms into a graded isobaric representation. -/
@[expose]
noncomputable def ofTwistedMultiset (M : Multiset (TwistedCuspidalAtom ι)) : GradedIsobaricRep ι :=
  (M.map ofTwistedAtom).sum

/-- Extracts the underlying multiset of twisted cuspidal atoms $(\pi_a, r_a)$ from `G`. -/
@[expose]
noncomputable def toTwistedMultiset (G : GradedIsobaricRep ι) :
    Multiset (TwistedCuspidalAtom ι) :=
  G.sum fun r U ↦ U.sum fun π m ↦ Multiset.replicate m ⟨π, r⟩

/-- `toTwistedMultiset` maps `0` to `0`. -/
@[scoped simp]
theorem toTwistedMultiset_zero : toTwistedMultiset (0 : GradedIsobaricRep ι) = 0 := by
  simp only [toTwistedMultiset, Finsupp.sum_zero_index]

/-- `toTwistedMultiset` preserves addition. -/
@[scoped simp]
theorem toTwistedMultiset_add (G₁ G₂ : GradedIsobaricRep ι) :
    toTwistedMultiset (G₁ + G₂) = toTwistedMultiset G₁ + toTwistedMultiset G₂ := by
  unfold toTwistedMultiset
  exact Finsupp.sum_add_index' (fun _ ↦ by simp only [Finsupp.sum_zero_index]) fun r _ _ ↦
    Finsupp.sum_add_index' (fun _ ↦ Multiset.replicate_zero _)
      (fun π m₁ m₂ ↦ by rw [add_comm m₁ m₂, Multiset.replicate_add, add_comm])

/-- `ofTwistedMultiset` maps `0` to `0`. -/
@[scoped simp]
theorem ofTwistedMultiset_zero : ofTwistedMultiset (0 : Multiset (TwistedCuspidalAtom ι)) = 0 := by
  simp only [ofTwistedMultiset, Multiset.map_zero, Multiset.sum_zero]

/-- `ofTwistedMultiset` preserves multiset addition. -/
@[scoped simp]
theorem ofTwistedMultiset_add (M₁ M₂ : Multiset (TwistedCuspidalAtom ι)) :
    ofTwistedMultiset (M₁ + M₂) = ofTwistedMultiset M₁ + ofTwistedMultiset M₂ := by
  simp only [ofTwistedMultiset, Multiset.map_add, Multiset.sum_add]

/-- Extracting the twisted multiset of `ofTwistedAtom a` recovers `{a}`. -/
@[scoped simp]
theorem toTwistedMultiset_ofTwistedAtom (a : TwistedCuspidalAtom ι) :
    toTwistedMultiset (ofTwistedAtom a) = {a} := by
  unfold ofTwistedAtom toTwistedMultiset
  rw [Finsupp.sum_single_index (by simp only [Finsupp.sum_zero_index]), Finsupp.sum_single_index]
  · exact Multiset.replicate_one a
  · exact Multiset.replicate_zero _

/-- Right inverse identity: grouping `M` into slices and re-extracting recovers `M`. -/
theorem toTwistedMultiset_ofTwistedMultiset (M : Multiset (TwistedCuspidalAtom ι)) :
    toTwistedMultiset (ofTwistedMultiset M) = M := by
  induction M using Multiset.induction with
  | empty => exact toTwistedMultiset_zero
  | cons a rest ih =>
    rw [← Multiset.singleton_add, ofTwistedMultiset_add, toTwistedMultiset_add, ih]
    have hs : ofTwistedMultiset {a} = ofTwistedAtom a := by
      simp only [ofTwistedMultiset, Multiset.map_singleton, Multiset.sum_singleton]
    rw [hs, toTwistedMultiset_ofTwistedAtom]

/-- Left inverse identity: regrouping `toTwistedMultiset G` reconstructs `G`. -/
theorem ofTwistedMultiset_toTwistedMultiset (G : GradedIsobaricRep ι) :
    ofTwistedMultiset (toTwistedMultiset G) = G := by
  have hsingle : ∀ (r : ℝ) (U : ι →₀ ℕ),
      ofTwistedMultiset (toTwistedMultiset (Finsupp.single r U)) = Finsupp.single r U := by
    intro r U
    induction U using Finsupp.induction_linear with
    | zero => simp only [Finsupp.single_zero, toTwistedMultiset_zero, ofTwistedMultiset_zero]
    | add f g hf hg =>
      rw [Finsupp.single_add, toTwistedMultiset_add, ofTwistedMultiset_add, hf, hg]
    | single π n =>
      induction n with
      | zero => simp only [Finsupp.single_zero, toTwistedMultiset_zero, ofTwistedMultiset_zero]
      | succ n ihn =>
        have hsplit : Finsupp.single r (Finsupp.single π (n + 1)) =
            Finsupp.single r (Finsupp.single π n) + ofTwistedAtom ⟨π, r⟩ := by
          ext t σ; by_cases ht : t = r <;> by_cases hσ : σ = π <;> simp [ofTwistedAtom, ht, hσ]
        rw [hsplit, toTwistedMultiset_add, ofTwistedMultiset_add, ihn]
        have h1 : ofTwistedMultiset (toTwistedMultiset (ofTwistedAtom ⟨π, r⟩)) =
            ofTwistedAtom ⟨π, r⟩ := by
          simp only [toTwistedMultiset_ofTwistedAtom, ofTwistedMultiset, Multiset.map_singleton,
            Multiset.sum_singleton]
        rw [h1]
  induction G using Finsupp.induction_linear with
  | zero => simp only [toTwistedMultiset_zero, ofTwistedMultiset_zero]
  | add G₁ G₂ h₁ h₂ => rw [toTwistedMultiset_add, ofTwistedMultiset_add, h₁, h₂]
  | single r U => exact hsingle r U

/-- Canonical additive monoid isomorphism between `GradedIsobaricRep ι` (`ℝ →₀ (ι →₀ ℕ)`) and
`Multiset (TwistedCuspidalAtom ι)`. -/
@[expose]
noncomputable def gradedIsobaricEquivTwistedMultiset (ι : Type*) :
    GradedIsobaricRep ι ≃+ Multiset (TwistedCuspidalAtom ι) where
  toFun := toTwistedMultiset
  invFun := ofTwistedMultiset
  left_inv := ofTwistedMultiset_toTwistedMultiset
  right_inv := toTwistedMultiset_ofTwistedMultiset
  map_add' := toTwistedMultiset_add

end GradedMonoid

/-! ### 2. Contragredient, Conjugate-Exponent Hermitian Dual, and Virtual Module -/

/-- Virtual Grothendieck $\mathbb{Z}$-module of graded isobaric representations over `ι`. -/
abbrev VirtualGradedIsobaric (ι : Type*) : Type _ := ℝ →₀ (ι →₀ ℤ)

section DualsAndVirtual

variable {ι : Type*}

/-- Contragredient transport of a unitary slice `U : ι →₀ ℕ` along an involution `dual`. -/
@[expose]
noncomputable def sliceDual (dual : ι → ι) (hd : Function.Involutive dual) (U : ι →₀ ℕ) :
    ι →₀ ℕ :=
  U.equivMapDomain ⟨dual, dual, hd, hd⟩

/-- Coordinate evaluation `(sliceDual dual hd U) π = U (dual π)`. -/
@[scoped simp]
theorem sliceDual_apply (dual : ι → ι) (hd : Function.Involutive dual) (U : ι →₀ ℕ) (π : ι) :
    sliceDual dual hd U π = U (dual π) :=
  Finsupp.equivMapDomain_apply ⟨dual, dual, hd, hd⟩ U π

/-- `sliceDual dual hd` is an involution on `ι →₀ ℕ`. -/
@[scoped simp]
theorem sliceDual_involutive (dual : ι → ι) (hd : Function.Involutive dual) (U : ι →₀ ℕ) :
    sliceDual dual hd (sliceDual dual hd U) = U := by
  ext π; simp [hd π]

/-- `sliceDual` maps `0` to `0`. -/
@[scoped simp]
theorem sliceDual_zero (dual : ι → ι) (hd : Function.Involutive dual) :
    sliceDual dual hd 0 = 0 := by
  ext π; simp

/-- `sliceDual` distributes over addition. -/
@[scoped simp]
theorem sliceDual_add (dual : ι → ι) (hd : Function.Involutive dual) (U₁ U₂ : ι →₀ ℕ) :
    sliceDual dual hd (U₁ + U₂) = sliceDual dual hd U₁ + sliceDual dual hd U₂ := by
  ext π; simp

/-- `sliceDual` maps `Finsupp.single π m` to `Finsupp.single (dual π) m`. -/
@[scoped simp]
theorem sliceDual_single (dual : ι → ι) (hd : Function.Involutive dual) (π : ι) (m : ℕ) :
    sliceDual dual hd (Finsupp.single π m) = Finsupp.single (dual π) m := by
  ext σ
  by_cases hσ : σ = dual π
  · subst hσ; simp [hd π]
  · have hne : dual σ ≠ π := fun h ↦ hσ (by rw [← h, hd σ])
    simp [sliceDual_apply, hσ, hne]

/-- `sliceDual dual hd U = 0` holds if and only if `U = 0`. -/
@[scoped simp]
theorem sliceDual_eq_zero_iff (dual : ι → ι) (hd : Function.Involutive dual) (U : ι →₀ ℕ) :
    sliceDual dual hd U = 0 ↔ U = 0 :=
  ⟨fun h ↦ by simpa [sliceDual_involutive, sliceDual_zero] using congrArg (sliceDual dual hd) h,
    fun h ↦ h ▸ sliceDual_zero dual hd⟩

/-- Contragredient involution $G^\vee = \bigoplus_r \widetilde{G}_{[-r]}[r]$. -/
@[expose]
noncomputable def gradedContragredient (dual : ι → ι) (hd : Function.Involutive dual)
    (G : GradedIsobaricRep ι) : GradedIsobaricRep ι :=
  (G.mapRange (sliceDual dual hd) (sliceDual_zero dual hd)).equivMapDomain
    ⟨fun r ↦ -r, fun r ↦ -r, neg_neg, neg_neg⟩

/-- Slice evaluation `(gradedContragredient dual hd G) r = sliceDual dual hd (G (-r))`. -/
@[scoped simp]
theorem gradedContragredient_apply (dual : ι → ι) (hd : Function.Involutive dual)
    (G : GradedIsobaricRep ι) (r : ℝ) :
    gradedContragredient dual hd G r = sliceDual dual hd (G (-r)) := by
  unfold gradedContragredient; rw [Finsupp.equivMapDomain_apply]; rfl

/-- `gradedContragredient` is an involution. -/
@[scoped simp]
theorem gradedContragredient_involutive (dual : ι → ι) (hd : Function.Involutive dual)
    (G : GradedIsobaricRep ι) :
    gradedContragredient dual hd (gradedContragredient dual hd G) = G := by
  ext r π; simp

/-- Conjugate-exponent Hermitian dual $G^\sharp = \bigoplus_r \widetilde{G}_{[r]}[r]$, preserving
real shifts $r \in \mathbb{R}$. -/
@[expose]
noncomputable def gradedHermitianDual (dual : ι → ι) (hd : Function.Involutive dual)
    (G : GradedIsobaricRep ι) : GradedIsobaricRep ι :=
  G.mapRange (sliceDual dual hd) (sliceDual_zero dual hd)

/-- Slice evaluation `(gradedHermitianDual dual hd G) r = sliceDual dual hd (G r)`. -/
@[scoped simp]
theorem gradedHermitianDual_apply (dual : ι → ι) (hd : Function.Involutive dual)
    (G : GradedIsobaricRep ι) (r : ℝ) :
    gradedHermitianDual dual hd G r = sliceDual dual hd (G r) := rfl

/-- `gradedHermitianDual` preserves `0`. -/
@[scoped simp]
theorem gradedHermitianDual_zero (dual : ι → ι) (hd : Function.Involutive dual) :
    gradedHermitianDual dual hd 0 = 0 := by ext r π; simp

/-- `gradedHermitianDual` distributes over addition. -/
@[scoped simp]
theorem gradedHermitianDual_add (dual : ι → ι) (hd : Function.Involutive dual)
    (G₁ G₂ : GradedIsobaricRep ι) :
    gradedHermitianDual dual hd (G₁ + G₂) =
      gradedHermitianDual dual hd G₁ + gradedHermitianDual dual hd G₂ := by ext r π; simp

/-- On a slice at real exponent `0`, `gradedHermitianDual` dualizes the slice. -/
@[scoped simp]
theorem gradedHermitianDual_single_zero (dual : ι → ι) (hd : Function.Involutive dual)
    (U : ι →₀ ℕ) :
    gradedHermitianDual dual hd (Finsupp.single 0 U) =
      Finsupp.single 0 (sliceDual dual hd U) := by
  ext r π; by_cases hr : r = 0 <;> simp [hr]

/-- At real exponent `0`, `gradedContragredient` coincides with `gradedHermitianDual`. -/
theorem gradedContragredient_single_zero (dual : ι → ι) (hd : Function.Involutive dual)
    (U : ι →₀ ℕ) :
    gradedContragredient dual hd (Finsupp.single 0 U) =
      gradedHermitianDual dual hd (Finsupp.single 0 U) := by
  ext r π; by_cases hr : r = 0 <;> simp [hr]

/-- `gradedHermitianDual` preserves the real-exponent support `G.support`. -/
@[scoped simp]
theorem support_gradedHermitianDual (dual : ι → ι) (hd : Function.Involutive dual)
    (G : GradedIsobaricRep ι) :
    (gradedHermitianDual dual hd G).support = G.support := by
  ext r; simp [Finsupp.mem_support_iff]

/-- Global Satake-shift translation $T_\delta(G) = G[\delta]$ along $r \mapsto r + \delta$. -/
@[expose]
noncomputable def twistShift (δ : ℝ) (G : GradedIsobaricRep ι) : GradedIsobaricRep ι :=
  G.equivMapDomain
    ⟨fun r ↦ r + δ, fun r ↦ r - δ, fun _ ↦ add_sub_cancel_right _ _, fun _ ↦ sub_add_cancel _ _⟩

/-- Slice evaluation `(twistShift δ G) r = G (r - δ)`. -/
@[scoped simp]
theorem twistShift_apply (δ : ℝ) (G : GradedIsobaricRep ι) (r : ℝ) :
    twistShift δ G r = G (r - δ) :=
  Finsupp.equivMapDomain_apply _ G r

/-- Group-action composition law `twistShift δ₁ (twistShift δ₂ G) = twistShift (δ₁ + δ₂) G`. -/
theorem twistShift_twistShift (δ₁ δ₂ : ℝ) (G : GradedIsobaricRep ι) :
    twistShift δ₁ (twistShift δ₂ G) = twistShift (δ₁ + δ₂) G := by
  ext r π; simp [sub_sub, add_comm δ₁ δ₂]

/-- Canonical Grothendieck monoid embedding `GradedIsobaricRep ι →+ VirtualGradedIsobaric ι`. -/
@[expose]
noncomputable def toVirtualGraded : GradedIsobaricRep ι →+ VirtualGradedIsobaric ι :=
  Finsupp.mapRange.addMonoidHom effectiveEmbed

/-- Slice evaluation `(toVirtualGraded G) r = effectiveEmbed (G r)`. -/
@[scoped simp]
theorem toVirtualGraded_apply (G : GradedIsobaricRep ι) (r : ℝ) :
    toVirtualGraded G r = effectiveEmbed (G r) := rfl

/-- Injectivity of `toVirtualGraded`. -/
theorem toVirtualGraded_injective : Function.Injective (toVirtualGraded (ι := ι)) := by
  intro G₁ G₂ h; ext r π
  exact congrArg (fun U : ι →₀ ℕ ↦ U π)
    (effectiveEmbed_injective (congrArg (fun W : VirtualGradedIsobaric ι ↦ W r) h))

end DualsAndVirtual

/-! ### 3. Descending Real-Shift Filtration -/

section DescendingFiltration

variable {ι : Type*}

/-- Maximal real twist exponent $r_{\max}(G) = \max \mathrm{supp}(G) \in \mathbb{R}$ of `G ≠ 0`. -/
@[expose]
noncomputable def maxExponent (G : GradedIsobaricRep ι) (hG : G ≠ 0) : ℝ :=
  G.support.max' (Finsupp.support_nonempty_iff.mpr hG)

/-- `maxExponent G hG` belongs to `G.support`. -/
theorem maxExponent_mem (G : GradedIsobaricRep ι) (hG : G ≠ 0) :
    maxExponent G hG ∈ G.support :=
  Finset.max'_mem _ _

/-- Every supported exponent $r \in G.\mathrm{support}$ satisfies
$r \le \mathrm{maxExponent}\,G$. -/
theorem le_maxExponent (G : GradedIsobaricRep ι) (hG : G ≠ 0) {r : ℝ} (hr : r ∈ G.support) :
    r ≤ maxExponent G hG :=
  Finset.le_max' _ r hr

/-- Every slice strictly above `maxExponent G hG` vanishes. -/
theorem apply_eq_zero_of_gt_maxExponent (G : GradedIsobaricRep ι) (hG : G ≠ 0) {t : ℝ}
    (ht : maxExponent G hG < t) : G t = 0 := by
  by_contra hne
  exact not_le_of_gt ht (le_maxExponent G hG (Finsupp.mem_support_iff.mpr hne))

/-- Highest-exponent unitary isobaric slice $G_{[r_{\max}(G)]}$ (`0` when `G = 0`). -/
@[expose]
noncomputable def topSlice (G : GradedIsobaricRep ι) : ι →₀ ℕ := by
  classical
  exact if hG : G = 0 then 0 else G (maxExponent G hG)

/-- `topSlice 0 = 0`. -/
@[scoped simp]
theorem topSlice_zero : topSlice (0 : GradedIsobaricRep ι) = 0 := by
  simp only [topSlice, ↓reduceDIte]

/-- Evaluation of `topSlice G` when `G ≠ 0`. -/
theorem topSlice_of_ne_zero {G : GradedIsobaricRep ι} (hG : G ≠ 0) :
    topSlice G = G (maxExponent G hG) := by
  simp only [topSlice, hG, ↓reduceDIte]

/-- `topSlice G ≠ 0` whenever `G ≠ 0`. -/
theorem topSlice_ne_zero {G : GradedIsobaricRep ι} (hG : G ≠ 0) : topSlice G ≠ 0 := by
  rw [topSlice_of_ne_zero hG]; exact Finsupp.mem_support_iff.mp (maxExponent_mem G hG)

/-- Arthur–Clozel peeling operator removing the highest-exponent slice `G (maxExponent G hG)`. -/
@[expose]
noncomputable def peelTopSlice (G : GradedIsobaricRep ι) : GradedIsobaricRep ι := by
  classical
  exact if hG : G = 0 then 0 else G.erase (maxExponent G hG)

/-- `peelTopSlice 0 = 0`. -/
@[scoped simp]
theorem peelTopSlice_zero : peelTopSlice (0 : GradedIsobaricRep ι) = 0 := by
  simp only [peelTopSlice, ↓reduceDIte]

/-- Support of `peelTopSlice G` equals `G.support.erase (maxExponent G hG)`. -/
theorem support_peelTopSlice {G : GradedIsobaricRep ι} (hG : G ≠ 0) :
    (peelTopSlice G).support = G.support.erase (maxExponent G hG) := by
  classical
  simp only [peelTopSlice, hG, ↓reduceDIte, Finsupp.support_erase]

/-- Strict descent of exponent-support cardinality under `peelTopSlice`. -/
theorem card_support_peelTopSlice_lt {G : GradedIsobaricRep ι} (hG : G ≠ 0) :
    (peelTopSlice G).support.card < G.support.card := by
  rw [support_peelTopSlice hG]; exact Finset.card_erase_lt_of_mem (maxExponent_mem G hG)

/-- Every remaining exponent in `(peelTopSlice G).support` is strictly smaller than
`maxExponent G hG`. -/
theorem lt_maxExponent_of_mem_support_peelTopSlice {G : GradedIsobaricRep ι} (hG : G ≠ 0) {r : ℝ}
    (hr : r ∈ (peelTopSlice G).support) : r < maxExponent G hG := by
  rw [support_peelTopSlice hG] at hr
  exact lt_of_le_of_ne (le_maxExponent G hG (Finset.mem_of_mem_erase hr))
    (Finset.ne_of_mem_erase hr)

/-- When `peelTopSlice G ≠ 0`, its maximal exponent is strictly less than `maxExponent G hG`. -/
theorem maxExponent_peelTopSlice_lt {G : GradedIsobaricRep ι} (hG : G ≠ 0)
    (hp : peelTopSlice G ≠ 0) : maxExponent (peelTopSlice G) hp < maxExponent G hG :=
  lt_maxExponent_of_mem_support_peelTopSlice hG (maxExponent_mem (peelTopSlice G) hp)

/-- Exact top-slice decomposition
`Finsupp.single (maxExponent G hG) (topSlice G) + peelTopSlice G = G`. -/
theorem single_maxExponent_add_peelTopSlice {G : GradedIsobaricRep ι} (hG : G ≠ 0) :
    Finsupp.single (maxExponent G hG) (topSlice G) + peelTopSlice G = G := by
  classical
  ext r π
  simp only [Finsupp.coe_add, Pi.add_apply, topSlice_of_ne_zero hG, peelTopSlice, hG, ↓reduceDIte,
    Finsupp.single_apply, Finsupp.erase_apply]
  by_cases hr : r = maxExponent G hG
  · subst hr; simp
  · have hne : maxExponent G hG ≠ r := fun h ↦ hr h.symm
    simp [hr, hne]

/-- Strict descent of total matrix rank under `peelTopSlice` when `∀ π, 0 < rank π`. -/
theorem gradedTotalRank_peelTopSlice_lt {rank : ι → ℕ} (hrank : ∀ π : ι, 0 < rank π)
    {G : GradedIsobaricRep ι} (hG : G ≠ 0) :
    gradedTotalRank rank (peelTopSlice G) < gradedTotalRank rank G := by
  have hdecomp := congrArg (gradedTotalRank rank) (single_maxExponent_add_peelTopSlice hG)
  rw [gradedTotalRank_add, gradedTotalRank_single] at hdecomp
  have hpos : 0 < (topSlice G).sum fun π m ↦ m * rank π := by
    obtain ⟨π, hπ⟩ := Finsupp.support_nonempty_iff.mpr (topSlice_ne_zero hG)
    exact lt_of_lt_of_le (Nat.mul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hπ))
      (hrank π)) (Finset.single_le_sum (fun σ _ ↦ Nat.zero_le (topSlice G σ * rank σ)) hπ)
  omega

end DescendingFiltration

/-! ### 4. Analytic Shifted Rankin–Selberg Products and Rightmost-Edge Localization -/

/-- A family `L : ι → ι → ℂ → ℂ` is a unitary Rankin–Selberg kernel relative to `dual : ι → ι` if
every `L π₁ π₂` is globally meromorphic on `ℂ`, each diagonal contragredient pairing
`L π (dual π)` has a simple pole (`meromorphicOrderAt = -1`) at `z = 1`, and for every real
`w ≥ 1` away from `(π₂ = dual π₁ ∧ w = 1)`, `L π₁ π₂` is holomorphic and nonvanishing
(`meromorphicOrderAt = 0`) at `(w : ℂ)`. -/
@[expose]
def IsUnitaryRankinKernel {ι : Type*} (dual : ι → ι) (L : ι → ι → ℂ → ℂ) : Prop :=
  (∀ π₁ π₂ : ι, Meromorphic (L π₁ π₂)) ∧
    (∀ π : ι, meromorphicOrderAt (L π (dual π)) 1 = (-1 : ℤ)) ∧
    ∀ (π₁ π₂ : ι) (w : ℝ), 1 ≤ w → ¬ (π₂ = dual π₁ ∧ w = 1) →
      meromorphicOrderAt (L π₁ π₂) (w : ℂ) = (0 : ℤ)

section AnalyticPeeling

variable {ι : Type*}

/-- Unitary Rankin–Selberg product function `∏ π₁, ∏ π₂, (L π₁ π₂ z) ^ (U₁ π₁ * U₂ π₂)`. -/
@[expose]
noncomputable def unitaryRankinL (L : ι → ι → ℂ → ℂ) (U₁ U₂ : ι →₀ ℕ) (z : ℂ) : ℂ :=
  U₁.prod fun π₁ m₁ ↦ U₂.prod fun π₂ m₂ ↦ (L π₁ π₂ z) ^ (m₁ * m₂)

/-- Shifted Rankin–Selberg product function across real-exponent slices
`∏ r₁, ∏ r₂, unitaryRankinL L (G₁ r₁) (G₂ r₂) (z - r₁ - r₂)`. -/
@[expose]
noncomputable def shiftedRankinL (L : ι → ι → ℂ → ℂ) (G₁ G₂ : GradedIsobaricRep ι)
    (z : ℂ) : ℂ :=
  G₁.prod fun r₁ U₁ ↦ G₂.prod fun r₂ U₂ ↦ unitaryRankinL L U₁ U₂ (z - (r₁ : ℂ) - (r₂ : ℂ))

/-- Cuspidal probe function $L_{\mathrm{probe}}(G, \pi; z) := L_{\mathrm{shift}}(G,
\delta_0 \cdot \delta_{\widetilde{\pi}}; z)$. -/
@[expose]
noncomputable def cuspidalProbeL (L : ι → ι → ℂ → ℂ) (dual : ι → ι) (G : GradedIsobaricRep ι)
    (π : ι) (z : ℂ) : ℂ :=
  shiftedRankinL L G (Finsupp.single 0 (Finsupp.single (dual π) 1)) z

private lemma unitaryRankinL_eq_prod (L : ι → ι → ℂ → ℂ) (U₁ U₂ : ι →₀ ℕ) :
    unitaryRankinL L U₁ U₂ =
      ∏ π₁ ∈ U₁.support, ∏ π₂ ∈ U₂.support, (L π₁ π₂) ^ (U₁ π₁ * U₂ π₂) := by
  funext w
  unfold unitaryRankinL Finsupp.prod
  simp only [Finset.prod_apply, Pi.pow_apply]

private lemma shiftedRankinL_eq_prod (L : ι → ι → ℂ → ℂ) (G₁ G₂ : GradedIsobaricRep ι) :
    shiftedRankinL L G₁ G₂ =
      ∏ r₁ ∈ G₁.support, ∏ r₂ ∈ G₂.support,
        fun w ↦ unitaryRankinL L (G₁ r₁) (G₂ r₂) (w - (r₁ : ℂ) - (r₂ : ℂ)) := by
  funext w
  unfold shiftedRankinL Finsupp.prod
  simp only [Finset.prod_apply]

private lemma shifted_unitaryRankinL_eq_add (L : ι → ι → ℂ → ℂ) (U₁ U₂ : ι →₀ ℕ)
    (r₁ r₂ : ℝ) :
    (fun w : ℂ ↦ unitaryRankinL L U₁ U₂ (w - (r₁ : ℂ) - (r₂ : ℂ))) =
      (fun w : ℂ ↦ unitaryRankinL L U₁ U₂ (w + (-(r₁ : ℂ) - (r₂ : ℂ)))) := by
  funext w; ring_nf

/-- Left unit law `unitaryRankinL L 0 U₂ z = 1`. -/
@[scoped simp]
theorem unitaryRankinL_zero_left (L : ι → ι → ℂ → ℂ) (U₂ : ι →₀ ℕ) (z : ℂ) :
    unitaryRankinL L 0 U₂ z = 1 :=
  Finsupp.prod_zero_index

/-- Right unit law `unitaryRankinL L U₁ 0 z = 1`. -/
@[scoped simp]
theorem unitaryRankinL_zero_right (L : ι → ι → ℂ → ℂ) (U₁ : ι →₀ ℕ) (z : ℂ) :
    unitaryRankinL L U₁ 0 z = 1 := by
  unfold unitaryRankinL; simp only [Finsupp.prod_zero_index]; exact Finset.prod_const_one

/-- Multiplicativity of `unitaryRankinL` in the first slice. -/
theorem unitaryRankinL_add_left (L : ι → ι → ℂ → ℂ) (U₁ U₁' U₂ : ι →₀ ℕ) (z : ℂ) :
    unitaryRankinL L (U₁ + U₁') U₂ z =
      unitaryRankinL L U₁ U₂ z * unitaryRankinL L U₁' U₂ z := by
  unfold unitaryRankinL
  refine Finsupp.prod_add_index'
    (fun _ ↦ by simp only [Finsupp.prod, zero_mul, pow_zero, Finset.prod_const_one])
    (fun π₁ m₁ m₁' ↦ ?_)
  dsimp only [Finsupp.prod]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun π₂ _ ↦ by rw [add_mul, pow_add]

/-- Multiplicativity of `unitaryRankinL` in the second slice. -/
theorem unitaryRankinL_add_right (L : ι → ι → ℂ → ℂ) (U₁ U₂ U₂' : ι →₀ ℕ) (z : ℂ) :
    unitaryRankinL L U₁ (U₂ + U₂') z =
      unitaryRankinL L U₁ U₂ z * unitaryRankinL L U₁ U₂' z := by
  unfold unitaryRankinL
  change (∏ π₁ ∈ U₁.support, _) = (∏ π₁ ∈ U₁.support, _) * (∏ π₁ ∈ U₁.support, _)
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun π₁ _ ↦ ?_
  exact Finsupp.prod_add_index' (fun _ ↦ by rw [mul_zero, pow_zero])
    (fun _ m₂ m₂' ↦ by rw [mul_add, pow_add])

/-- Evaluation of `unitaryRankinL` on two cuspidal singletons. -/
@[scoped simp]
theorem unitaryRankinL_single_single (L : ι → ι → ℂ → ℂ) (π₁ π₂ : ι) (z : ℂ) :
    unitaryRankinL L (Finsupp.single π₁ 1) (Finsupp.single π₂ 1) z = L π₁ π₂ z := by
  unfold unitaryRankinL
  rw [Finsupp.prod_single_index
      (by simp only [Finsupp.prod, zero_mul, pow_zero, Finset.prod_const_one]),
    Finsupp.prod_single_index (by rw [mul_zero, pow_zero])]
  simp

/-- Left unit law `shiftedRankinL L 0 G₂ z = 1`. -/
@[scoped simp]
theorem shiftedRankinL_zero_left (L : ι → ι → ℂ → ℂ) (G₂ : GradedIsobaricRep ι) (z : ℂ) :
    shiftedRankinL L 0 G₂ z = 1 :=
  Finsupp.prod_zero_index

/-- Right unit law `shiftedRankinL L G₁ 0 z = 1`. -/
@[scoped simp]
theorem shiftedRankinL_zero_right (L : ι → ι → ℂ → ℂ) (G₁ : GradedIsobaricRep ι) (z : ℂ) :
    shiftedRankinL L G₁ 0 z = 1 := by
  unfold shiftedRankinL; simp only [Finsupp.prod_zero_index]; exact Finset.prod_const_one

/-- Multiplicativity of `shiftedRankinL` in the first graded argument. -/
theorem shiftedRankinL_add_left (L : ι → ι → ℂ → ℂ) (G₁ G₁' G₂ : GradedIsobaricRep ι) (z : ℂ) :
    shiftedRankinL L (G₁ + G₁') G₂ z =
      shiftedRankinL L G₁ G₂ z * shiftedRankinL L G₁' G₂ z := by
  unfold shiftedRankinL
  refine Finsupp.prod_add_index'
    (fun _ ↦ by simp only [Finsupp.prod, unitaryRankinL_zero_left, Finset.prod_const_one])
    (fun r₁ U₁ U₁' ↦ ?_)
  dsimp only [Finsupp.prod]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun r₂ _ ↦
    unitaryRankinL_add_left L U₁ U₁' (G₂ r₂) (z - (r₁ : ℂ) - (r₂ : ℂ))

/-- Multiplicativity of `shiftedRankinL` in the second graded argument. -/
theorem shiftedRankinL_add_right (L : ι → ι → ℂ → ℂ) (G₁ G₂ G₂' : GradedIsobaricRep ι) (z : ℂ) :
    shiftedRankinL L G₁ (G₂ + G₂') z =
      shiftedRankinL L G₁ G₂ z * shiftedRankinL L G₁ G₂' z := by
  unfold shiftedRankinL
  change (∏ r₁ ∈ G₁.support, _) = (∏ r₁ ∈ G₁.support, _) * (∏ r₁ ∈ G₁.support, _)
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r₁ _ ↦ ?_
  exact Finsupp.prod_add_index' (fun _ ↦ unitaryRankinL_zero_right L _ _)
    (fun r₂ U₂ U₂' ↦ unitaryRankinL_add_right L (G₁ r₁) U₂ U₂' (z - (r₁ : ℂ) - (r₂ : ℂ)))

/-- Evaluation of `shiftedRankinL` on two single-exponent slices. -/
@[scoped simp]
theorem shiftedRankinL_single_single (L : ι → ι → ℂ → ℂ) (r₁ r₂ : ℝ) (U₁ U₂ : ι →₀ ℕ)
    (z : ℂ) :
    shiftedRankinL L (Finsupp.single r₁ U₁) (Finsupp.single r₂ U₂) z =
      unitaryRankinL L U₁ U₂ (z - (r₁ : ℂ) - (r₂ : ℂ)) := by
  unfold shiftedRankinL
  rw [Finsupp.prod_single_index
      (by simp only [Finsupp.prod, unitaryRankinL_zero_left, Finset.prod_const_one])]
  exact Finsupp.prod_single_index (unitaryRankinL_zero_right L U₁ _)

/-- `cuspidalProbeL L dual 0 π z = 1`. -/
@[scoped simp]
theorem cuspidalProbeL_zero (L : ι → ι → ℂ → ℂ) (dual : ι → ι) (π : ι) (z : ℂ) :
    cuspidalProbeL L dual 0 π z = 1 :=
  shiftedRankinL_zero_left L _ z

/-- Multiplicativity of `cuspidalProbeL` across graded direct sums. -/
theorem cuspidalProbeL_add (L : ι → ι → ℂ → ℂ) (dual : ι → ι)
    (G₁ G₂ : GradedIsobaricRep ι) (π : ι) (z : ℂ) :
    cuspidalProbeL L dual (G₁ + G₂) π z =
      cuspidalProbeL L dual G₁ π z * cuspidalProbeL L dual G₂ π z :=
  shiftedRankinL_add_left L G₁ G₂ _ z

/-- Global meromorphicity of `unitaryRankinL L U₁ U₂` when every `L π₁ π₂` is meromorphic. -/
theorem meromorphic_unitaryRankinL {L : ι → ι → ℂ → ℂ} (hmero : ∀ π₁ π₂ : ι, Meromorphic (L π₁ π₂))
    (U₁ U₂ : ι →₀ ℕ) : Meromorphic (unitaryRankinL L U₁ U₂) := by
  intro z
  rw [unitaryRankinL_eq_prod]
  exact MeromorphicAt.prod fun π₁ _ ↦ MeromorphicAt.prod fun π₂ _ ↦
    (hmero π₁ π₂ z).pow (U₁ π₁ * U₂ π₂)

private lemma meromorphicAt_shifted_unitaryRankinL {L : ι → ι → ℂ → ℂ}
    (hmero : ∀ π₁ π₂ : ι, Meromorphic (L π₁ π₂)) (U₁ U₂ : ι →₀ ℕ) (r₁ r₂ : ℝ) (z : ℂ) :
    MeromorphicAt (fun w : ℂ ↦ unitaryRankinL L U₁ U₂ (w - (r₁ : ℂ) - (r₂ : ℂ))) z :=
  (meromorphic_unitaryRankinL hmero U₁ U₂ _).comp_analyticAt
    (g := fun w : ℂ ↦ w - (r₁ : ℂ) - (r₂ : ℂ))
    ((analyticAt_id.sub analyticAt_const).sub analyticAt_const)

/-- Global meromorphicity of `shiftedRankinL L G₁ G₂` when every `L π₁ π₂` is meromorphic. -/
theorem meromorphic_shiftedRankinL {L : ι → ι → ℂ → ℂ} (hmero : ∀ π₁ π₂ : ι, Meromorphic (L π₁ π₂))
    (G₁ G₂ : GradedIsobaricRep ι) : Meromorphic (shiftedRankinL L G₁ G₂) := by
  intro z
  rw [shiftedRankinL_eq_prod]
  exact MeromorphicAt.prod fun r₁ _ ↦ MeromorphicAt.prod fun r₂ _ ↦
    meromorphicAt_shifted_unitaryRankinL hmero (G₁ r₁) (G₂ r₂) r₁ r₂ z

/-- Global meromorphicity of `cuspidalProbeL L dual G π`. -/
theorem meromorphic_cuspidalProbeL {L : ι → ι → ℂ → ℂ} (hmero : ∀ π₁ π₂ : ι, Meromorphic (L π₁ π₂))
    (dual : ι → ι) (G : GradedIsobaricRep ι) (π : ι) :
    Meromorphic (cuspidalProbeL L dual G π) :=
  meromorphic_shiftedRankinL hmero G _

/-- Throughout `1 < w` on the real axis, `unitaryRankinL L U₁ U₂` has meromorphic order `0`. -/
theorem meromorphicOrderAt_unitaryRankinL_gt_one {dual : ι → ι} {L : ι → ι → ℂ → ℂ}
    (hL : IsUnitaryRankinKernel dual L) (U₁ U₂ : ι →₀ ℕ) {w : ℝ} (hw : 1 < w) :
    meromorphicOrderAt (unitaryRankinL L U₁ U₂) (w : ℂ) = (0 : ℤ) := by
  rw [unitaryRankinL_eq_prod, meromorphicOrderAt_prod]
  · refine Finset.sum_eq_zero fun π₁ _ ↦ ?_
    rw [meromorphicOrderAt_prod]
    · refine Finset.sum_eq_zero fun π₂ _ ↦ ?_
      have h0 : meromorphicOrderAt (L π₁ π₂) (w : ℂ) = (0 : ℤ) :=
        hL.2.2 π₁ π₂ w (le_of_lt hw) (fun h ↦ (ne_of_gt hw) h.2)
      rw [meromorphicOrderAt_pow (hL.1 π₁ π₂ (w : ℂ)), h0, WithTop.coe_zero, mul_zero]
    · exact fun π₂ _ ↦ (hL.1 π₁ π₂ (w : ℂ)).pow _
  · exact fun π₁ _ ↦ MeromorphicAt.prod fun π₂ _ ↦ (hL.1 π₁ π₂ (w : ℂ)).pow _

/-- At `z = 1`, `meromorphicOrderAt (unitaryRankinL L U₁ (sliceDual dual hd U₂)) 1` equals
`-virtualRankinPairing (effectiveEmbed U₁) (effectiveEmbed U₂)`. -/
theorem meromorphicOrderAt_unitaryRankinL_one [DecidableEq ι] {dual : ι → ι}
    (hd : Function.Involutive dual) {L : ι → ι → ℂ → ℂ} (hL : IsUnitaryRankinKernel dual L)
    (U₁ U₂ : ι →₀ ℕ) :
    meromorphicOrderAt (unitaryRankinL L U₁ (sliceDual dual hd U₂)) 1 =
      ((-virtualRankinPairing (effectiveEmbed U₁) (effectiveEmbed U₂) : ℤ) : WithTop ℤ) := by
  rw [unitaryRankinL_eq_prod, meromorphicOrderAt_prod]
  · have hsum1 : ∑ π₁ ∈ U₁.support,
        meromorphicOrderAt (∏ π₂ ∈ (sliceDual dual hd U₂).support,
          (L π₁ π₂) ^ (U₁ π₁ * sliceDual dual hd U₂ π₂)) 1 =
        ∑ π₁ ∈ U₁.support, ((-((U₁ π₁ : ℤ) * (U₂ π₁ : ℤ)) : ℤ) : WithTop ℤ) := by
      refine Finset.sum_congr rfl fun π₁ _ ↦ ?_
      rw [meromorphicOrderAt_prod]
      · by_cases hmem : dual π₁ ∈ (sliceDual dual hd U₂).support
        · rw [Finset.sum_eq_single (dual π₁)]
          · rw [meromorphicOrderAt_pow (hL.1 π₁ (dual π₁) 1), hL.2.1 π₁, sliceDual_apply, hd π₁,
              ← WithTop.coe_natCast, ← WithTop.coe_mul]
            congr 1; push_cast; ring
          · intro π₂ _ hπ
            have h0 : meromorphicOrderAt (L π₁ π₂) 1 = (0 : ℤ) :=
              hL.2.2 π₁ π₂ 1 le_rfl (fun h ↦ hπ h.1)
            rw [meromorphicOrderAt_pow (hL.1 π₁ π₂ 1), h0, WithTop.coe_zero, mul_zero]
          · intro hnot; exact absurd hmem hnot
        · have hzero : U₂ π₁ = 0 := by
            simpa [sliceDual_apply, hd π₁] using Finsupp.notMem_support_iff.mp hmem
          rw [hzero, Nat.cast_zero, mul_zero, neg_zero]
          refine Finset.sum_eq_zero fun π₂ hπ₂ ↦ ?_
          have hne : π₂ ≠ dual π₁ := fun heq ↦ hmem (heq ▸ hπ₂)
          have h0 : meromorphicOrderAt (L π₁ π₂) 1 = (0 : ℤ) :=
            hL.2.2 π₁ π₂ 1 le_rfl (fun h ↦ hne h.1)
          rw [meromorphicOrderAt_pow (hL.1 π₁ π₂ 1), h0, WithTop.coe_zero, mul_zero]
      · exact fun π₂ _ ↦ (hL.1 π₁ π₂ 1).pow _
    rw [hsum1, ← WithTop.coe_sum]
    congr 1
    rw [virtualRankinPairing_eq_sum_support_left, support_effectiveEmbed]
    simp only [Finset.sum_neg_distrib, effectiveEmbed_apply]
  · exact fun π₁ _ ↦ MeromorphicAt.prod fun π₂ _ ↦ (hL.1 π₁ π₂ 1).pow _

/-- **Rightmost Half-Line Zero-Freeness**: if all exponents in `G₁.support` are bounded by `t₁`
and all exponents in `G₂.support` are bounded by `t₂`, then for every real `s > 1 + t₁ + t₂`,
`meromorphicOrderAt (shiftedRankinL L G₁ (gradedHermitianDual dual hd G₂)) s = 0`. -/
theorem meromorphicOrderAt_shiftedRankinL_eq_zero_of_gt {dual : ι → ι}
    (hd : Function.Involutive dual) {L : ι → ι → ℂ → ℂ} (hL : IsUnitaryRankinKernel dual L)
    {G₁ G₂ : GradedIsobaricRep ι} {t₁ t₂ s : ℝ}
    (h₁ : ∀ r ∈ G₁.support, r ≤ t₁) (h₂ : ∀ r ∈ G₂.support, r ≤ t₂)
    (hs : 1 + t₁ + t₂ < s) :
    meromorphicOrderAt (shiftedRankinL L G₁ (gradedHermitianDual dual hd G₂)) (s : ℂ) =
      (0 : ℤ) := by
  rw [shiftedRankinL_eq_prod, meromorphicOrderAt_prod]
  · refine Finset.sum_eq_zero fun r₁ hr₁ ↦ ?_
    rw [meromorphicOrderAt_prod]
    · refine Finset.sum_eq_zero fun r₂ hr₂ ↦ ?_
      rw [support_gradedHermitianDual] at hr₂
      have hgt : 1 < s - r₁ - r₂ := by linarith [h₁ r₁ hr₁, h₂ r₂ hr₂]
      have hsub : (s : ℂ) + (-(r₁ : ℂ) - (r₂ : ℂ)) = ((s - r₁ - r₂ : ℝ) : ℂ) := by
        push_cast; ring
      rw [shifted_unitaryRankinL_eq_add,
        meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt,
        hsub, meromorphicOrderAt_unitaryRankinL_gt_one hL _ _ hgt]
      rfl
    · exact fun r₂ _ ↦ meromorphicAt_shifted_unitaryRankinL hL.1 _ _ r₁ r₂ _
  · exact fun r₁ _ ↦ MeromorphicAt.prod fun r₂ _ ↦
      meromorphicAt_shifted_unitaryRankinL hL.1 _ _ r₁ r₂ _

/-- **Rightmost Real-Edge Pole Localization**: if all exponents of `G₁` are bounded by `t₁` and
all exponents of `G₂` are bounded by `t₂`, then at `z = 1 + t₁ + t₂` the order of
`shiftedRankinL L G₁ (gradedHermitianDual dual hd G₂)` equals
`-virtualRankinPairing (effectiveEmbed (G₁ t₁)) (effectiveEmbed (G₂ t₂))`. -/
theorem meromorphicOrderAt_shiftedRankinL_one_add_of_forall_le [DecidableEq ι] {dual : ι → ι}
    (hd : Function.Involutive dual) {L : ι → ι → ℂ → ℂ} (hL : IsUnitaryRankinKernel dual L)
    {G₁ G₂ : GradedIsobaricRep ι} {t₁ t₂ : ℝ}
    (h₁ : ∀ r ∈ G₁.support, r ≤ t₁) (h₂ : ∀ r ∈ G₂.support, r ≤ t₂) :
    meromorphicOrderAt (shiftedRankinL L G₁ (gradedHermitianDual dual hd G₂))
        ((1 + t₁ + t₂ : ℝ) : ℂ) =
      ((-virtualRankinPairing (effectiveEmbed (G₁ t₁)) (effectiveEmbed (G₂ t₂)) : ℤ) :
        WithTop ℤ) := by
  rw [shiftedRankinL_eq_prod, meromorphicOrderAt_prod]
  · have hterm : ∀ r₁ ∈ G₁.support, ∀ r₂ ∈ (gradedHermitianDual dual hd G₂).support,
        ¬ (r₁ = t₁ ∧ r₂ = t₂) →
        meromorphicOrderAt (fun w ↦
          unitaryRankinL L (G₁ r₁) ((gradedHermitianDual dual hd G₂) r₂)
            (w - (r₁ : ℂ) - (r₂ : ℂ))) ((1 + t₁ + t₂ : ℝ) : ℂ) = (0 : ℤ) := by
      intro r₁ hr₁ r₂ hr₂ hp
      rw [support_gradedHermitianDual] at hr₂
      have hgt : 1 < 1 + t₁ + t₂ - r₁ - r₂ := by
        by_cases h1eq : r₁ = t₁
        · have h2lt : r₂ < t₂ := lt_of_le_of_ne (h₂ r₂ hr₂) (fun h2eq ↦ hp ⟨h1eq, h2eq⟩)
          linarith
        · have h1lt : r₁ < t₁ := lt_of_le_of_ne (h₁ r₁ hr₁) h1eq
          linarith [h₂ r₂ hr₂]
      have hsub : ((1 + t₁ + t₂ : ℝ) : ℂ) + (-(r₁ : ℂ) - (r₂ : ℂ)) =
          ((1 + t₁ + t₂ - r₁ - r₂ : ℝ) : ℂ) := by push_cast; ring
      rw [shifted_unitaryRankinL_eq_add,
        meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt,
        hsub, meromorphicOrderAt_unitaryRankinL_gt_one hL _ _ hgt]
    by_cases ht₁ : t₁ ∈ G₁.support
    · rw [Finset.sum_eq_single t₁]
      · rw [meromorphicOrderAt_prod]
        · by_cases ht₂ : t₂ ∈ (gradedHermitianDual dual hd G₂).support
          · rw [Finset.sum_eq_single t₂]
            · have h1 : ((1 + t₁ + t₂ : ℝ) : ℂ) + (-(t₁ : ℂ) - (t₂ : ℂ)) = 1 := by
                push_cast; ring
              rw [shifted_unitaryRankinL_eq_add,
                meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt, h1,
                gradedHermitianDual_apply]
              exact meromorphicOrderAt_unitaryRankinL_one hd hL (G₁ t₁) (G₂ t₂)
            · intro r₂ hr₂ hne; exact hterm t₁ ht₁ r₂ hr₂ (fun h ↦ hne h.2)
            · intro hnot; exact absurd ht₂ hnot
          · have hG₂ : G₂ t₂ = 0 := by
              rw [support_gradedHermitianDual, Finsupp.notMem_support_iff] at ht₂; exact ht₂
            rw [hG₂, map_zero, virtualRankinPairing_zero_right, Int.neg_zero]
            exact Finset.sum_eq_zero fun r₂ hr₂ ↦ hterm t₁ ht₁ r₂ hr₂ (fun h ↦ ht₂ (h.2 ▸ hr₂))
        · exact fun r₂ _ ↦ meromorphicAt_shifted_unitaryRankinL hL.1 _ _ t₁ r₂ _
      · intro r₁ hr₁ hne
        rw [meromorphicOrderAt_prod]
        · exact Finset.sum_eq_zero fun r₂ hr₂ ↦ hterm r₁ hr₁ r₂ hr₂ (fun h ↦ hne h.1)
        · exact fun r₂ _ ↦ meromorphicAt_shifted_unitaryRankinL hL.1 _ _ r₁ r₂ _
      · intro hnot; exact absurd ht₁ hnot
    · have hG₁ : G₁ t₁ = 0 := Finsupp.notMem_support_iff.mp ht₁
      rw [hG₁, map_zero, virtualRankinPairing_zero_left, Int.neg_zero]
      refine Finset.sum_eq_zero fun r₁ hr₁ ↦ ?_
      rw [meromorphicOrderAt_prod]
      · exact Finset.sum_eq_zero fun r₂ hr₂ ↦ hterm r₁ hr₁ r₂ hr₂ (fun h ↦ ht₁ (h.1 ▸ hr₁))
      · exact fun r₂ _ ↦ meromorphicAt_shifted_unitaryRankinL hL.1 _ _ r₁ r₂ _
  · exact fun r₁ _ ↦ MeromorphicAt.prod fun r₂ _ ↦
      meromorphicAt_shifted_unitaryRankinL hL.1 _ _ r₁ r₂ _

/-- **Quadratic Self-Rankin–Selberg Rightmost-Pole Theorem**: for any nonzero `G`,
`shiftedRankinL L G (gradedHermitianDual dual hd G)` has meromorphic order `0` for all real
`s > 1 + 2 * maxExponent G hG` and a strictly negative meromorphic order (genuine pole) at
`s = 1 + 2 * maxExponent G hG`. -/
theorem quadratic_self_meromorphicOrderAt_rightmost_pole [DecidableEq ι] {dual : ι → ι}
    (hd : Function.Involutive dual) {L : ι → ι → ℂ → ℂ} (hL : IsUnitaryRankinKernel dual L)
    {G : GradedIsobaricRep ι} (hG : G ≠ 0) :
    (∀ s : ℝ, 1 + 2 * maxExponent G hG < s →
        meromorphicOrderAt (shiftedRankinL L G (gradedHermitianDual dual hd G)) (s : ℂ) =
          (0 : ℤ)) ∧
      meromorphicOrderAt (shiftedRankinL L G (gradedHermitianDual dual hd G))
          ((1 + 2 * maxExponent G hG : ℝ) : ℂ) =
        ((-virtualRankinPairing (effectiveEmbed (topSlice G))
          (effectiveEmbed (topSlice G)) : ℤ) : WithTop ℤ) ∧
      meromorphicOrderAt (shiftedRankinL L G (gradedHermitianDual dual hd G))
          ((1 + 2 * maxExponent G hG : ℝ) : ℂ) < (0 : ℤ) := by
  have hle : ∀ r ∈ G.support, r ≤ maxExponent G hG := fun _ hr ↦ le_maxExponent G hG hr
  have hzero : ∀ s : ℝ, 1 + 2 * maxExponent G hG < s →
      meromorphicOrderAt (shiftedRankinL L G (gradedHermitianDual dual hd G)) (s : ℂ) =
        (0 : ℤ) := fun s hs ↦
    meromorphicOrderAt_shiftedRankinL_eq_zero_of_gt hd hL hle hle (by linarith)
  have hsum : 1 + maxExponent G hG + maxExponent G hG = 1 + 2 * maxExponent G hG := by ring
  have hval := meromorphicOrderAt_shiftedRankinL_one_add_of_forall_le hd hL hle hle
  rw [hsum, ← topSlice_of_ne_zero hG] at hval
  have hne : effectiveEmbed (topSlice G) ≠ 0 :=
    fun hz ↦ topSlice_ne_zero hG (effectiveEmbed_injective (by simpa using hz))
  have hpos : 0 < virtualRankinPairing (effectiveEmbed (topSlice G))
      (effectiveEmbed (topSlice G)) := by
    have hnn := virtualRankinPairing_self_nonneg (effectiveEmbed (topSlice G))
    have hnz := mt virtualRankinPairing_self_eq_zero_iff.mp hne
    omega
  refine ⟨hzero, hval, ?_⟩
  rw [hval]
  exact WithTop.coe_lt_coe.mpr (by omega)

/-- Support of `Finsupp.single (0 : ℝ) U` is bounded above by `0`. -/
theorem support_single_zero_le (U : ι →₀ ℕ) :
    ∀ r ∈ (Finsupp.single (0 : ℝ) U).support, r ≤ 0 := by
  intro r hr
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hr)]

private lemma cuspidalProbeL_eq_shiftedRankinL_hermitianDual {dual : ι → ι}
    (hd : Function.Involutive dual) (L : ι → ι → ℂ → ℂ) (G : GradedIsobaricRep ι) (π : ι) :
    cuspidalProbeL L dual G π =
      shiftedRankinL L G (gradedHermitianDual dual hd (Finsupp.single 0 (Finsupp.single π 1))) := by
  funext z
  simp only [cuspidalProbeL, gradedHermitianDual_single_zero, sliceDual_single]

/-- **Critical-Edge Unitary Multiplicity Extraction**: whenever every exponent of `G` is at most
`t`, `meromorphicOrderAt (cuspidalProbeL L dual G π) ((1 + t : ℝ) : ℂ) = (-(G t π : ℤ) : ℤ)`. -/
theorem meromorphicOrderAt_cuspidalProbeL_one_add_of_forall_le {dual : ι → ι}
    (hd : Function.Involutive dual) {L : ι → ι → ℂ → ℂ} (hL : IsUnitaryRankinKernel dual L)
    {G : GradedIsobaricRep ι} {t : ℝ} (ht : ∀ r ∈ G.support, r ≤ t) (π : ι) :
    meromorphicOrderAt (cuspidalProbeL L dual G π) ((1 + t : ℝ) : ℂ) =
      ((-(G t π : ℤ) : ℤ) : WithTop ℤ) := by
  classical
  rw [cuspidalProbeL_eq_shiftedRankinL_hermitianDual hd]
  have hloc := meromorphicOrderAt_shiftedRankinL_one_add_of_forall_le hd hL ht
    (support_single_zero_le (Finsupp.single π 1))
  have h1 : 1 + t + 0 = 1 + t := add_zero _
  rw [h1, Finsupp.single_eq_same, effectiveEmbed_single, Nat.cast_one,
    virtualRankinPairing_single_right, effectiveEmbed_apply] at hloc
  exact hloc

/-- Above `1 + maxExponent G hG`, all cuspidal probe functions have meromorphic order `0`. -/
theorem meromorphicOrderAt_cuspidalProbeL_eq_zero_of_gt_maxExponent {dual : ι → ι}
    (hd : Function.Involutive dual) {L : ι → ι → ℂ → ℂ} (hL : IsUnitaryRankinKernel dual L)
    {G : GradedIsobaricRep ι} (hG : G ≠ 0) {s : ℝ} (hs : 1 + maxExponent G hG < s) (π : ι) :
    meromorphicOrderAt (cuspidalProbeL L dual G π) (s : ℂ) = (0 : ℤ) := by
  rw [cuspidalProbeL_eq_shiftedRankinL_hermitianDual hd]
  exact meromorphicOrderAt_shiftedRankinL_eq_zero_of_gt hd hL
    (fun _ hr ↦ le_maxExponent G hG hr) (support_single_zero_le (Finsupp.single π 1)) (by linarith)

/-- At `s = 1 + maxExponent G hG`, `cuspidalProbeL` extracts `-(topSlice G π : ℤ)`. -/
theorem meromorphicOrderAt_cuspidalProbeL_at_maxExponent {dual : ι → ι}
    (hd : Function.Involutive dual) {L : ι → ι → ℂ → ℂ} (hL : IsUnitaryRankinKernel dual L)
    {G : GradedIsobaricRep ι} (hG : G ≠ 0) (π : ι) :
    meromorphicOrderAt (cuspidalProbeL L dual G π) ((1 + maxExponent G hG : ℝ) : ℂ) =
      ((-(topSlice G π : ℤ) : ℤ) : WithTop ℤ) := by
  rw [topSlice_of_ne_zero hG]
  exact meromorphicOrderAt_cuspidalProbeL_one_add_of_forall_le hd hL
    (fun _ hr ↦ le_maxExponent G hG hr) π

end AnalyticPeeling

/-! ### 5. Arthur–Clozel Peeling Induction and Virtual Self-Pairing Positivity -/

section PeelingAndCancellation

variable {ι : Type*}

private lemma finset_sum_ne_top {α : Type*} (s : Finset α) (f : α → WithTop ℤ)
    (hf : ∀ x ∈ s, f x ≠ ⊤) : ∑ x ∈ s, f x ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact WithTop.add_ne_top.mpr ⟨hf a (Finset.mem_insert_self a s),
      ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)⟩

private lemma meromorphicOrderAt_kernel_ne_top {dual : ι → ι} {L : ι → ι → ℂ → ℂ}
    (hL : IsUnitaryRankinKernel dual L) (π₁ π₂ : ι) (z : ℂ) :
    meromorphicOrderAt (L π₁ π₂) z ≠ ⊤ := by
  have h2 : meromorphicOrderAt (L π₁ π₂) ((2 : ℝ) : ℂ) = (0 : ℤ) :=
    hL.2.2 π₁ π₂ 2 (by norm_num) (fun h ↦ by norm_num at h)
  exact (hL.1 π₁ π₂).meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (Set.mem_univ ((2 : ℝ) : ℂ)) (Set.mem_univ z)
    (by rw [h2]; exact WithTop.coe_ne_top)

private lemma meromorphicOrderAt_cuspidalProbeL_ne_top {dual : ι → ι} {L : ι → ι → ℂ → ℂ}
    (hL : IsUnitaryRankinKernel dual L) (G : GradedIsobaricRep ι) (π : ι) (z : ℂ) :
    meromorphicOrderAt (cuspidalProbeL L dual G π) z ≠ ⊤ := by
  unfold cuspidalProbeL
  rw [shiftedRankinL_eq_prod, meromorphicOrderAt_prod]
  · refine finset_sum_ne_top _ _ fun r₁ _ ↦ ?_
    rw [meromorphicOrderAt_prod]
    · refine finset_sum_ne_top _ _ fun r₂ _ ↦ ?_
      rw [shifted_unitaryRankinL_eq_add,
        meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt,
        unitaryRankinL_eq_prod, meromorphicOrderAt_prod]
      · refine finset_sum_ne_top _ _ fun π₁ _ ↦ ?_
        rw [meromorphicOrderAt_prod]
        · refine finset_sum_ne_top _ _ fun π₂ _ ↦ ?_
          rw [meromorphicOrderAt_pow (hL.1 π₁ π₂ _)]
          exact WithTop.mul_ne_top (WithTop.natCast_ne_top _)
            (meromorphicOrderAt_kernel_ne_top hL π₁ π₂ _)
        · exact fun π₂ _ ↦ (hL.1 π₁ π₂ _).pow _
      · exact fun π₁ _ ↦ MeromorphicAt.prod fun π₂ _ ↦ (hL.1 π₁ π₂ _).pow _
    · exact fun r₂ _ ↦ meromorphicAt_shifted_unitaryRankinL hL.1 _ _ r₁ r₂ _
  · exact fun r₁ _ ↦ MeromorphicAt.prod fun r₂ _ ↦
      meromorphicAt_shifted_unitaryRankinL hL.1 _ _ r₁ r₂ _

private lemma withTop_int_add_left_cancel {c x y : WithTop ℤ} (hc : c ≠ ⊤)
    (h : c + x = c + y) : x = y := by
  obtain ⟨m, rfl⟩ := WithTop.ne_top_iff_exists.mp hc
  cases x with
  | top => cases y with
    | top => rfl
    | coe n => rw [WithTop.add_top, ← WithTop.coe_add] at h; exact absurd h.symm WithTop.coe_ne_top
  | coe k => cases y with
    | top => rw [WithTop.add_top, ← WithTop.coe_add] at h; exact absurd h WithTop.coe_ne_top
    | coe n =>
      rw [← WithTop.coe_add, ← WithTop.coe_add] at h
      exact congrArg WithTop.some (add_left_cancel (WithTop.coe_inj.mp h))

private lemma cuspidalProbeL_add_left_cancel_orderAt {dual : ι → ι}
    {L : ι → ι → ℂ → ℂ} (hL : IsUnitaryRankinKernel dual L)
    (A B₁ B₂ : GradedIsobaricRep ι) (π : ι) (s : ℝ)
    (h : meromorphicOrderAt (cuspidalProbeL L dual (A + B₁) π) (s : ℂ) =
      meromorphicOrderAt (cuspidalProbeL L dual (A + B₂) π) (s : ℂ)) :
    meromorphicOrderAt (cuspidalProbeL L dual B₁ π) (s : ℂ) =
      meromorphicOrderAt (cuspidalProbeL L dual B₂ π) (s : ℂ) := by
  have hfn₁ : cuspidalProbeL L dual (A + B₁) π =
      cuspidalProbeL L dual A π * cuspidalProbeL L dual B₁ π :=
    funext (cuspidalProbeL_add L dual A B₁ π)
  have hfn₂ : cuspidalProbeL L dual (A + B₂) π =
      cuspidalProbeL L dual A π * cuspidalProbeL L dual B₂ π :=
    funext (cuspidalProbeL_add L dual A B₂ π)
  rw [hfn₁, hfn₂,
    meromorphicOrderAt_mul (meromorphic_cuspidalProbeL hL.1 dual A π (s : ℂ))
      (meromorphic_cuspidalProbeL hL.1 dual B₁ π (s : ℂ)),
    meromorphicOrderAt_mul (meromorphic_cuspidalProbeL hL.1 dual A π (s : ℂ))
      (meromorphic_cuspidalProbeL hL.1 dual B₂ π (s : ℂ))] at h
  exact withTop_int_add_left_cancel (meromorphicOrderAt_cuspidalProbeL_ne_top hL A π (s : ℂ)) h

/-- Step 1 of Arthur–Clozel peeling: `G₁ = 0 ↔ G₂ = 0` when probe meromorphic orders match. -/
theorem eq_zero_iff_of_cuspidalProbeL_meromorphicOrderAt_eq {dual : ι → ι}
    (hd : Function.Involutive dual) {L : ι → ι → ℂ → ℂ} (hL : IsUnitaryRankinKernel dual L)
    {G₁ G₂ : GradedIsobaricRep ι}
    (h : ∀ (π : ι) (s : ℝ),
      meromorphicOrderAt (cuspidalProbeL L dual G₁ π) (s : ℂ) =
        meromorphicOrderAt (cuspidalProbeL L dual G₂ π) (s : ℂ)) :
    G₁ = 0 ↔ G₂ = 0 := by
  have hdir : ∀ {X Y : GradedIsobaricRep ι},
      (∀ (π : ι) (s : ℝ),
        meromorphicOrderAt (cuspidalProbeL L dual X π) (s : ℂ) =
          meromorphicOrderAt (cuspidalProbeL L dual Y π) (s : ℂ)) →
      X = 0 → Y = 0 := by
    intro X Y hXY hX0; subst hX0; by_contra hYne
    obtain ⟨π₀, hπ₀⟩ := Finsupp.support_nonempty_iff.mpr (topSlice_ne_zero hYne)
    have hpos : 0 < topSlice Y π₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hπ₀)
    have heq := hXY π₀ (1 + maxExponent Y hYne)
    have hzero : cuspidalProbeL L dual 0 π₀ = fun _ ↦ (1 : ℂ) :=
      funext (cuspidalProbeL_zero L dual π₀)
    rw [hzero, meromorphicOrderAt_const,
      meromorphicOrderAt_cuspidalProbeL_at_maxExponent hd hL hYne π₀] at heq
    simp only [one_ne_zero, ↓reduceIte] at heq
    have hint : (0 : ℤ) = -(topSlice Y π₀ : ℤ) := WithTop.coe_inj.mp heq
    omega
  exact ⟨hdir h, hdir fun π s ↦ (h π s).symm⟩

/-- Step 2 of Arthur–Clozel peeling: matching probe meromorphic orders force equal maximal real
twist exponents `maxExponent G₁ h₁ = maxExponent G₂ h₂`. -/
theorem maxExponent_eq_of_cuspidalProbeL_meromorphicOrderAt_eq {dual : ι → ι}
    (hd : Function.Involutive dual) {L : ι → ι → ℂ → ℂ} (hL : IsUnitaryRankinKernel dual L)
    {G₁ G₂ : GradedIsobaricRep ι} (h₁ : G₁ ≠ 0) (h₂ : G₂ ≠ 0)
    (h : ∀ (π : ι) (s : ℝ),
      meromorphicOrderAt (cuspidalProbeL L dual G₁ π) (s : ℂ) =
        meromorphicOrderAt (cuspidalProbeL L dual G₂ π) (s : ℂ)) :
    maxExponent G₁ h₁ = maxExponent G₂ h₂ := by
  have hnot_lt : ∀ {X Y : GradedIsobaricRep ι} (hX : X ≠ 0) (hY : Y ≠ 0),
      (∀ (π : ι) (s : ℝ),
        meromorphicOrderAt (cuspidalProbeL L dual X π) (s : ℂ) =
          meromorphicOrderAt (cuspidalProbeL L dual Y π) (s : ℂ)) →
      ¬ maxExponent X hX < maxExponent Y hY := by
    intro X Y hX hY hXY hlt
    obtain ⟨π₀, hπ₀⟩ := Finsupp.support_nonempty_iff.mpr (topSlice_ne_zero hY)
    have hpos : 0 < topSlice Y π₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hπ₀)
    have heq := hXY π₀ (1 + maxExponent Y hY)
    rw [meromorphicOrderAt_cuspidalProbeL_eq_zero_of_gt_maxExponent hd hL hX (by linarith) π₀,
      meromorphicOrderAt_cuspidalProbeL_at_maxExponent hd hL hY π₀] at heq
    have hint : (0 : ℤ) = -(topSlice Y π₀ : ℤ) := WithTop.coe_inj.mp heq
    omega
  exact le_antisymm (not_lt.mp (hnot_lt h₂ h₁ fun π s ↦ (h π s).symm))
    (not_lt.mp (hnot_lt h₁ h₂ h))

/-- Step 3 of Arthur–Clozel peeling: matching probe meromorphic orders force `topSlice G₁ =
topSlice G₂`. -/
theorem topSlice_eq_of_cuspidalProbeL_meromorphicOrderAt_eq {dual : ι → ι}
    (hd : Function.Involutive dual) {L : ι → ι → ℂ → ℂ} (hL : IsUnitaryRankinKernel dual L)
    {G₁ G₂ : GradedIsobaricRep ι}
    (h : ∀ (π : ι) (s : ℝ),
      meromorphicOrderAt (cuspidalProbeL L dual G₁ π) (s : ℂ) =
        meromorphicOrderAt (cuspidalProbeL L dual G₂ π) (s : ℂ)) :
    topSlice G₁ = topSlice G₂ := by
  by_cases h₁ : G₁ = 0
  · rw [h₁, (eq_zero_iff_of_cuspidalProbeL_meromorphicOrderAt_eq hd hL h).mp h₁]
  · have h₂ : G₂ ≠ 0 := mt (eq_zero_iff_of_cuspidalProbeL_meromorphicOrderAt_eq hd hL h).mpr h₁
    have hrmax := maxExponent_eq_of_cuspidalProbeL_meromorphicOrderAt_eq hd hL h₁ h₂ h
    ext π; have heq := h π (1 + maxExponent G₁ h₁)
    rw [meromorphicOrderAt_cuspidalProbeL_at_maxExponent hd hL h₁ π, hrmax,
      meromorphicOrderAt_cuspidalProbeL_at_maxExponent hd hL h₂ π] at heq
    have hint : -(topSlice G₁ π : ℤ) = -(topSlice G₂ π : ℤ) := WithTop.coe_inj.mp heq
    omega

/-- Step 4 of Arthur–Clozel peeling: cancelling the identical top slice preserves equality of all
cuspidal probe meromorphic orders on `peelTopSlice G₁` and `peelTopSlice G₂`. -/
theorem cuspidalProbeL_peelTopSlice_meromorphicOrderAt_eq {dual : ι → ι}
    (hd : Function.Involutive dual) {L : ι → ι → ℂ → ℂ} (hL : IsUnitaryRankinKernel dual L)
    {G₁ G₂ : GradedIsobaricRep ι}
    (h : ∀ (π : ι) (s : ℝ),
      meromorphicOrderAt (cuspidalProbeL L dual G₁ π) (s : ℂ) =
        meromorphicOrderAt (cuspidalProbeL L dual G₂ π) (s : ℂ))
    (π : ι) (s : ℝ) :
    meromorphicOrderAt (cuspidalProbeL L dual (peelTopSlice G₁) π) (s : ℂ) =
      meromorphicOrderAt (cuspidalProbeL L dual (peelTopSlice G₂) π) (s : ℂ) := by
  by_cases h₁ : G₁ = 0
  · rw [h₁, (eq_zero_iff_of_cuspidalProbeL_meromorphicOrderAt_eq hd hL h).mp h₁, peelTopSlice_zero]
  · have h₂ : G₂ ≠ 0 := mt (eq_zero_iff_of_cuspidalProbeL_meromorphicOrderAt_eq hd hL h).mpr h₁
    have hrmax := maxExponent_eq_of_cuspidalProbeL_meromorphicOrderAt_eq hd hL h₁ h₂ h
    have htop := topSlice_eq_of_cuspidalProbeL_meromorphicOrderAt_eq hd hL h
    let T : GradedIsobaricRep ι := Finsupp.single (maxExponent G₁ h₁) (topSlice G₁)
    have htot := h π s
    rw [← single_maxExponent_add_peelTopSlice h₁] at htot
    conv_rhs at htot => rw [← single_maxExponent_add_peelTopSlice h₂, ← hrmax, ← htop]
    exact cuspidalProbeL_add_left_cancel_orderAt hL T (peelTopSlice G₁) (peelTopSlice G₂) π s htot

/-- **Arthur–Clozel–Jacquet–Shalika Graded Exponent Peeling Theorem**: if two real-exponent
graded isobaric representations `G₁, G₂` have identical cuspidal probe meromorphic orders across
all `(π, s) : ι × ℝ`, then `G₁ = G₂` identically. -/
theorem arthur_clozel_graded_isobaric_uniqueness {dual : ι → ι}
    (hd : Function.Involutive dual) {L : ι → ι → ℂ → ℂ} (hL : IsUnitaryRankinKernel dual L)
    {G₁ G₂ : GradedIsobaricRep ι}
    (h : ∀ (π : ι) (s : ℝ),
      meromorphicOrderAt (cuspidalProbeL L dual G₁ π) (s : ℂ) =
        meromorphicOrderAt (cuspidalProbeL L dual G₂ π) (s : ℂ)) :
    G₁ = G₂ := by
  have hstrong : ∀ (k : ℕ) {X Y : GradedIsobaricRep ι}, X.support.card ≤ k →
      (∀ (π : ι) (s : ℝ), meromorphicOrderAt (cuspidalProbeL L dual X π) (s : ℂ) =
        meromorphicOrderAt (cuspidalProbeL L dual Y π) (s : ℂ)) → X = Y := by
    intro k
    induction k with
    | zero =>
      intro X Y hk hXY
      have hX0 : X = 0 :=
        Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk))
      rw [hX0, (eq_zero_iff_of_cuspidalProbeL_meromorphicOrderAt_eq hd hL hXY).mp hX0]
    | succ k ih =>
      intro X Y hk hXY
      by_cases hX0 : X = 0
      · rw [hX0, (eq_zero_iff_of_cuspidalProbeL_meromorphicOrderAt_eq hd hL hXY).mp hX0]
      · have hY0 : Y ≠ 0 :=
          mt (eq_zero_iff_of_cuspidalProbeL_meromorphicOrderAt_eq hd hL hXY).mpr hX0
        have hlt := card_support_peelTopSlice_lt hX0
        have hpeel : peelTopSlice X = peelTopSlice Y :=
          ih (by omega) fun π s ↦ cuspidalProbeL_peelTopSlice_meromorphicOrderAt_eq hd hL hXY π s
        have hrmax := maxExponent_eq_of_cuspidalProbeL_meromorphicOrderAt_eq hd hL hX0 hY0 hXY
        have htop := topSlice_eq_of_cuspidalProbeL_meromorphicOrderAt_eq hd hL hXY
        rw [← single_maxExponent_add_peelTopSlice hX0, ← single_maxExponent_add_peelTopSlice hY0,
          hrmax, htop, hpeel]
  exact hstrong G₁.support.card le_rfl h

/-- **Graded Isobaric Multiplicity-One and Summand Cancellation**: cancelling a common graded
isobaric summand `H` from `H + G₁` and `H + G₂` via cuspidal probe meromorphic orders forces
`G₁ = G₂`, identical twisted cuspidal multisets, and identical rank partitions and total ranks for
any rank map `rank : ι → ℕ`. -/
theorem arthur_clozel_graded_isobaric_cancellation {dual : ι → ι}
    (hd : Function.Involutive dual) {L : ι → ι → ℂ → ℂ} (hL : IsUnitaryRankinKernel dual L)
    (rank : ι → ℕ) {H G₁ G₂ : GradedIsobaricRep ι}
    (h : ∀ (π : ι) (s : ℝ),
      meromorphicOrderAt (cuspidalProbeL L dual (H + G₁) π) (s : ℂ) =
        meromorphicOrderAt (cuspidalProbeL L dual (H + G₂) π) (s : ℂ)) :
    G₁ = G₂ ∧
      toTwistedMultiset G₁ = toTwistedMultiset G₂ ∧
      gradedRankPartition rank G₁ = gradedRankPartition rank G₂ ∧
      gradedTotalRank rank G₁ = gradedTotalRank rank G₂ := by
  have hG : G₁ = G₂ := arthur_clozel_graded_isobaric_uniqueness hd hL fun π s ↦
    cuspidalProbeL_add_left_cancel_orderAt hL H G₁ G₂ π s (h π s)
  subst hG
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Shifted Rankin–Selberg pole-order pairing extended to `VirtualGradedIsobaric ι`, summing
`virtualRankinPairing (W₁ r₁) (W₂ r₂)` over pairs with `s - r₁ - r₂ = 1`. -/
@[expose]
noncomputable def virtualRightmostPolePairing [DecidableEq ι]
    (W₁ W₂ : VirtualGradedIsobaric ι) (s : ℝ) : ℤ := by
  classical
  exact W₁.sum fun r₁ V₁ ↦
    W₂.sum fun r₂ V₂ ↦
      if s - r₁ - r₂ = 1 then virtualRankinPairing V₁ V₂ else 0

/-- Edge localization of `virtualRightmostPolePairing` at `s = 1 + t₁ + t₂` when the supports of
`W₁, W₂` are bounded above by `t₁, t₂`. -/
theorem virtualRightmostPolePairing_one_add_of_forall_le [DecidableEq ι]
    {W₁ W₂ : VirtualGradedIsobaric ι} {t₁ t₂ : ℝ}
    (h₁ : ∀ r ∈ W₁.support, r ≤ t₁) (h₂ : ∀ r ∈ W₂.support, r ≤ t₂) :
    virtualRightmostPolePairing W₁ W₂ (1 + t₁ + t₂) =
      virtualRankinPairing (W₁ t₁) (W₂ t₂) := by
  classical
  unfold virtualRightmostPolePairing Finsupp.sum
  have hzero_term : ∀ r₁ ∈ W₁.support, ∀ r₂ ∈ W₂.support, ¬ (r₁ = t₁ ∧ r₂ = t₂) →
      (if 1 + t₁ + t₂ - r₁ - r₂ = 1 then virtualRankinPairing (W₁ r₁) (W₂ r₂) else 0) = 0 := by
    intro r₁ hr₁ r₂ hr₂ hp
    rw [ite_eq_right]
    intro heq
    have hsum : r₁ + r₂ = t₁ + t₂ := by linarith
    exact absurd ⟨by linarith [h₁ r₁ hr₁, h₂ r₂ hr₂], by linarith [h₁ r₁ hr₁, h₂ r₂ hr₂]⟩ hp
  by_cases ht₁ : t₁ ∈ W₁.support
  · rw [Finset.sum_eq_single t₁]
    · dsimp only
      by_cases ht₂ : t₂ ∈ W₂.support
      · rw [Finset.sum_eq_single t₂]
        · exact ite_eq_left (by ring)
        · intro r₂ hr₂ hne; exact hzero_term t₁ ht₁ r₂ hr₂ (fun h ↦ hne h.2)
        · intro hnot; exact absurd ht₂ hnot
      · rw [Finsupp.notMem_support_iff.mp ht₂, virtualRankinPairing_zero_right]
        exact Finset.sum_eq_zero fun r₂ hr₂ ↦ hzero_term t₁ ht₁ r₂ hr₂ (fun h ↦ ht₂ (h.2 ▸ hr₂))
    · intro r₁ hr₁ hne
      exact Finset.sum_eq_zero fun r₂ hr₂ ↦ hzero_term r₁ hr₁ r₂ hr₂ (fun h ↦ hne h.1)
    · intro hnot; exact absurd ht₁ hnot
  · rw [Finsupp.notMem_support_iff.mp ht₁, virtualRankinPairing_zero_left]
    exact Finset.sum_eq_zero fun r₁ hr₁ ↦
      Finset.sum_eq_zero fun r₂ hr₂ ↦ hzero_term r₁ hr₁ r₂ hr₂ (fun h ↦ ht₁ (h.1 ▸ hr₁))

/-- Compatibility of `virtualRightmostPolePairing` on `toVirtualGraded` with the negative
meromorphic order of `shiftedRankinL` at every upper-half-line point `s ≥ 1 + t₁ + t₂`. -/
theorem virtualRightmostPolePairing_toVirtualGraded_of_ge [DecidableEq ι] {dual : ι → ι}
    (hd : Function.Involutive dual) {L : ι → ι → ℂ → ℂ} (hL : IsUnitaryRankinKernel dual L)
    {G₁ G₂ : GradedIsobaricRep ι} {t₁ t₂ s : ℝ}
    (h₁ : ∀ r ∈ G₁.support, r ≤ t₁) (h₂ : ∀ r ∈ G₂.support, r ≤ t₂)
    (hs : 1 + t₁ + t₂ ≤ s) :
    ((-virtualRightmostPolePairing (toVirtualGraded G₁) (toVirtualGraded G₂) s : ℤ) :
        WithTop ℤ) =
      meromorphicOrderAt (shiftedRankinL L G₁ (gradedHermitianDual dual hd G₂)) (s : ℂ) := by
  have hsupp₁ : ∀ r ∈ (toVirtualGraded G₁).support, r ≤ t₁ := fun r hr ↦ by
    rw [Finsupp.mem_support_iff, toVirtualGraded_apply] at hr
    exact h₁ r (Finsupp.mem_support_iff.mpr fun h0 ↦ hr (by rw [h0, map_zero]))
  have hsupp₂ : ∀ r ∈ (toVirtualGraded G₂).support, r ≤ t₂ := fun r hr ↦ by
    rw [Finsupp.mem_support_iff, toVirtualGraded_apply] at hr
    exact h₂ r (Finsupp.mem_support_iff.mpr fun h0 ↦ hr (by rw [h0, map_zero]))
  rcases eq_or_lt_of_le hs with rfl | hlt
  · rw [virtualRightmostPolePairing_one_add_of_forall_le hsupp₁ hsupp₂,
      meromorphicOrderAt_shiftedRankinL_one_add_of_forall_le hd hL h₁ h₂]
    rfl
  · have hv0 : virtualRightmostPolePairing (toVirtualGraded G₁) (toVirtualGraded G₂) s = 0 := by
      unfold virtualRightmostPolePairing Finsupp.sum
      refine Finset.sum_eq_zero fun r₁ hr₁ ↦ Finset.sum_eq_zero fun r₂ hr₂ ↦ ?_
      dsimp only; rw [ite_eq_right]; intro heq; linarith [hsupp₁ r₁ hr₁, hsupp₂ r₂ hr₂]
    rw [hv0, Int.neg_zero, meromorphicOrderAt_shiftedRankinL_eq_zero_of_gt hd hL h₁ h₂ hlt]

/-- **Virtual Graded Rightmost-Pole Positivity**: a virtual graded element `W` vanishes if and
only if its self-pairing vanishes at every `s : ℝ`. -/
theorem virtualRightmostPolePairing_self_eq_zero_iff [DecidableEq ι]
    (W : VirtualGradedIsobaric ι) :
    (∀ s : ℝ, virtualRightmostPolePairing W W s = 0) ↔ W = 0 := by
  constructor
  · intro hW
    by_contra hne
    have hsupp : W.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
    let rmax := W.support.max' hsupp
    have hmem : rmax ∈ W.support := Finset.max'_mem W.support hsupp
    have hle : ∀ r ∈ W.support, r ≤ rmax := fun r hr ↦ Finset.le_max' W.support r hr
    have h0 := hW (1 + rmax + rmax)
    rw [virtualRightmostPolePairing_one_add_of_forall_le hle hle,
      virtualRankinPairing_self_eq_zero_iff] at h0
    exact (Finsupp.mem_support_iff.mp hmem) h0
  · rintro rfl s; simp only [virtualRightmostPolePairing, Finsupp.sum_zero_index]

/-- Virtual difference criterion: `G₁ = G₂` holds if and only if
`toVirtualGraded G₁ - toVirtualGraded G₂` has vanishing quadratic self-pairing across `s : ℝ`. -/
theorem eq_iff_virtualRightmostPolePairing_sub_self_eq_zero [DecidableEq ι]
    (G₁ G₂ : GradedIsobaricRep ι) :
    G₁ = G₂ ↔
      ∀ s : ℝ,
        virtualRightmostPolePairing
          (toVirtualGraded G₁ - toVirtualGraded G₂)
          (toVirtualGraded G₁ - toVirtualGraded G₂) s = 0 := by
  rw [virtualRightmostPolePairing_self_eq_zero_iff, sub_eq_zero]
  exact toVirtualGraded_injective.eq_iff.symm

end PeelingAndCancellation

/-! ### 6. Concrete Meromorphic Kernels and Sharpness Counterexamples -/

section ConcreteKernelsAndSharpness

private lemma meromorphicOrderAt_eq_zero_of_analyticAt_ne_zero {f : ℂ → ℂ} {z : ℂ}
    (han : AnalyticAt ℂ f z) (hne : f z ≠ 0) :
    meromorphicOrderAt f z = (0 : ℤ) := by
  rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr hne, ENat.map_zero]; rfl

/-- Canonical Kronecker polar Rankin–Selberg kernel `(z - 1)⁻¹` when `π₂ = dual π₁` and `1`
otherwise. -/
@[expose]
noncomputable def kroneckerRankinKernel {ι : Type*} [DecidableEq ι] (dual : ι → ι)
    (π₁ π₂ : ι) (z : ℂ) : ℂ :=
  if π₂ = dual π₁ then (z - 1)⁻¹ else 1

/-- Unconditional realization: `kroneckerRankinKernel dual` satisfies `IsUnitaryRankinKernel dual`.
-/
theorem isUnitaryRankinKernel_kroneckerRankinKernel {ι : Type*} [DecidableEq ι] (dual : ι → ι) :
    IsUnitaryRankinKernel dual (kroneckerRankinKernel dual) := by
  refine ⟨fun π₁ π₂ ↦ ?_, fun π ↦ ?_, fun π₁ π₂ w hw hnot ↦ ?_⟩
  · by_cases hπ : π₂ = dual π₁
    · have hfn : kroneckerRankinKernel dual π₁ π₂ = (fun z : ℂ ↦ z - 1)⁻¹ :=
        funext fun _ ↦ ite_eq_left hπ
      rw [hfn]; exact (Meromorphic.id.sub (Meromorphic.const (1 : ℂ))).inv
    · have hfn : kroneckerRankinKernel dual π₁ π₂ = fun _ ↦ (1 : ℂ) :=
        funext fun _ ↦ ite_eq_right hπ
      rw [hfn]; exact Meromorphic.const (1 : ℂ)
  · have hfn : kroneckerRankinKernel dual π (dual π) = (fun z : ℂ ↦ z - 1)⁻¹ :=
      funext fun _ ↦ ite_eq_left rfl
    rw [hfn, meromorphicOrderAt_inv, meromorphicOrderAt_id_sub_const]; rfl
  · by_cases hπ : π₂ = dual π₁
    · have hzne : (w : ℂ) ≠ 1 := by exact_mod_cast (fun heq ↦ hnot ⟨hπ, heq⟩)
      have hfn : kroneckerRankinKernel dual π₁ π₂ = (fun z : ℂ ↦ z - 1)⁻¹ :=
        funext fun _ ↦ ite_eq_left hπ
      rw [hfn]
      exact meromorphicOrderAt_eq_zero_of_analyticAt_ne_zero
        ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hzne))
        (inv_ne_zero (sub_ne_zero.mpr hzne))
    · have hfn : kroneckerRankinKernel dual π₁ π₂ = fun _ ↦ (1 : ℂ) :=
        funext fun _ ↦ ite_eq_right hπ
      rw [hfn, meromorphicOrderAt_const]; simp

/-- Nontriviality witness: the constant kernel `1` fails `IsUnitaryRankinKernel dual` on every
nonempty type `ι`. -/
theorem not_isUnitaryRankinKernel_const_one {ι : Type*} [Nonempty ι] (dual : ι → ι) :
    ¬ IsUnitaryRankinKernel dual (fun _ _ _ ↦ (1 : ℂ)) := by
  intro h; obtain ⟨π⟩ := ‹Nonempty ι›
  have hord := h.2.1 π; rw [meromorphicOrderAt_const] at hord; simp at hord

/-- Raw unnormalized twisted cuspidal triple `(π, δ, τ)` modeling `(π[δ])[τ]`. -/
@[ext]
structure RawTwistedCuspidalPair (ι : Type*) where
  /-- Underlying unitary cuspidal index $\pi$. -/
  baseCusp : ι
  /-- Internal real Satake shift $\delta \in \mathbb{R}$. -/
  internalShift : ℝ
  /-- External real Satake shift $\tau \in \mathbb{R}$. -/
  externalShift : ℝ

/-- Effective graded representation `Finsupp.single (internalShift + externalShift)
(Finsupp.single baseCusp 1)` realized by a raw twisted triple. -/
@[expose]
noncomputable def RawTwistedCuspidalPair.toGradedRep {ι : Type*}
    (p : RawTwistedCuspidalPair ι) : GradedIsobaricRep ι :=
  Finsupp.single (p.internalShift + p.externalShift) (Finsupp.single p.baseCusp 1)

/-- **Sharpness Counterexample 1 (Non-Unitary Twist-Normalization Ambiguity)**: without unitary base
normalization, for any `π : ι`, the distinct triples `⟨π, 0, 1 / 2⟩` and `⟨π, 1 / 2, 0⟩` induce the
exact same graded representation and identical `cuspidalProbeL` functions for every kernel `L`. -/
theorem sharpness_nonunitary_twist_ambiguity {ι : Type*} (π : ι) (dual : ι → ι)
    (L : ι → ι → ℂ → ℂ) :
    let pNorm : RawTwistedCuspidalPair ι := ⟨π, 0, 1 / 2⟩
    let pRaw : RawTwistedCuspidalPair ι := ⟨π, 1 / 2, 0⟩
    pNorm ≠ pRaw ∧
      pNorm.toGradedRep = pRaw.toGradedRep ∧
      ∀ (τ : ι) (z : ℂ),
        cuspidalProbeL L dual pNorm.toGradedRep τ z =
          cuspidalProbeL L dual pRaw.toGradedRep τ z := by
  intro pNorm pRaw
  have hne : pNorm ≠ pRaw := fun h ↦ by
    have hm := congrArg RawTwistedCuspidalPair.internalShift h; norm_num [pNorm, pRaw] at hm
  have hrep : pNorm.toGradedRep = pRaw.toGradedRep := by
    dsimp [pNorm, pRaw, RawTwistedCuspidalPair.toGradedRep]; norm_num
  exact ⟨hne, hrep, fun τ z ↦ by rw [hrep]⟩

/-- Concrete complex-meromorphic kernel on `Fin 3` obeying `IsUnitaryRankinKernel id` (simple pole
`(z - 1)⁻¹` on the diagonal, holomorphic and nonvanishing on `w ≥ 1` off the diagonal) while
exhibiting a genuine critical-strip zero `z - 1 / 2` at `(2, 1)`. -/
@[expose]
noncomputable def criticalZeroMaskKernel (i j : Fin 3) (z : ℂ) : ℂ :=
  if i = 2 ∧ j = 1 then z - (1 / 2 : ℂ)
  else if i = j then (z - 1)⁻¹
  else 1

/-- `criticalZeroMaskKernel` is a genuine `IsUnitaryRankinKernel id` over `Fin 3`. -/
theorem isUnitaryRankinKernel_criticalZeroMaskKernel :
    IsUnitaryRankinKernel id criticalZeroMaskKernel := by
  have hself : ∀ i : Fin 3, criticalZeroMaskKernel i (id i) = (fun z : ℂ ↦ z - 1)⁻¹ := by
    intro i; fin_cases i <;> funext z <;> simp [criticalZeroMaskKernel]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i j w hw hnot ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;>
      first
      | exact (Meromorphic.id.sub (Meromorphic.const (1 : ℂ))).inv
      | exact Meromorphic.id.sub (Meromorphic.const (1 / 2 : ℂ))
      | exact Meromorphic.const (1 : ℂ)
  · rw [hself i, meromorphicOrderAt_inv, meromorphicOrderAt_id_sub_const]; rfl
  · by_cases hij21 : i = 2 ∧ j = 1
    · have hfn : criticalZeroMaskKernel i j = fun z : ℂ ↦ z - (1 / 2 : ℂ) :=
        funext fun _ ↦ ite_eq_left hij21
      have hne : (w : ℂ) - (1 / 2 : ℂ) ≠ 0 := by
        intro heq; have hre := congrArg Complex.re heq
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.div_ofNat_re, Complex.one_re,
          Complex.zero_re] at hre
        linarith
      rw [hfn]; exact meromorphicOrderAt_eq_zero_of_analyticAt_ne_zero
        (analyticAt_id.sub analyticAt_const) hne
    · by_cases hij : i = j
      · have hzne : (w : ℂ) ≠ 1 := by exact_mod_cast (fun heq ↦ hnot ⟨hij.symm, heq⟩)
        have hfn : criticalZeroMaskKernel i j = (fun z : ℂ ↦ z - 1)⁻¹ := funext fun _ ↦ by
          rw [criticalZeroMaskKernel, ite_eq_right hij21, ite_eq_left hij]; rfl
        rw [hfn]; exact meromorphicOrderAt_eq_zero_of_analyticAt_ne_zero
          ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hzne))
          (inv_ne_zero (sub_ne_zero.mpr hzne))
      · have hfn : criticalZeroMaskKernel i j = fun _ ↦ (1 : ℂ) := funext fun _ ↦ by
          rw [criticalZeroMaskKernel, ite_eq_right hij21, ite_eq_right hij]
        rw [hfn, meromorphicOrderAt_const]; simp

/-- **Sharpness Counterexample 2 (Sub-Maximal Pole Masking by Critical-Strip Zeros)**: on
`criticalZeroMaskKernel`, `Gmask := single (1 / 2) (single 2 1) + single 0 (single 1 1)` has
`(Gmask 0) 1 = 1`, yet probing directly at `z = 1` gives `meromorphicOrderAt = 0` because the
critical-strip zero `(z - 1/2)` evaluated at `z - 1/2` cancels the simple pole `(z - 1)⁻¹`, whereas
top-down peeling detects `r_max = 1 / 2` at `z = 3 / 2` (`meromorphicOrderAt = -1`) and then
recovers `meromorphicOrderAt = -1` on the peeled `0`-slice. -/
theorem sharpness_submaximal_critical_strip_pole_masking :
    let Gmask : GradedIsobaricRep (Fin 3) :=
      Finsupp.single (1 / 2 : ℝ) (Finsupp.single 2 1) +
        Finsupp.single (0 : ℝ) (Finsupp.single 1 1)
    (Gmask 0) 1 = 1 ∧
      meromorphicOrderAt (cuspidalProbeL criticalZeroMaskKernel id Gmask 1) 1 = (0 : ℤ) ∧
      meromorphicOrderAt (cuspidalProbeL criticalZeroMaskKernel id Gmask 2) ((3 / 2 : ℝ) : ℂ) =
        (-1 : ℤ) ∧
      meromorphicOrderAt
          (cuspidalProbeL criticalZeroMaskKernel id
            (Finsupp.single (0 : ℝ) (Finsupp.single (1 : Fin 3) 1)) 1) 1 =
        (-1 : ℤ) := by
  intro Gmask
  have hmult : (Gmask 0) 1 = 1 := by simp [Gmask]
  have hpeeled :
      meromorphicOrderAt
          (cuspidalProbeL criticalZeroMaskKernel id
            (Finsupp.single (0 : ℝ) (Finsupp.single (1 : Fin 3) 1)) 1) 1 =
        (-1 : ℤ) := by
    simpa [Finsupp.single_eq_same] using meromorphicOrderAt_cuspidalProbeL_one_add_of_forall_le
      (fun _ ↦ rfl) isUnitaryRankinKernel_criticalZeroMaskKernel
      (support_single_zero_le (Finsupp.single (1 : Fin 3) 1)) 1
  have htop :
      meromorphicOrderAt (cuspidalProbeL criticalZeroMaskKernel id Gmask 2) ((3 / 2 : ℝ) : ℂ) =
        (-1 : ℤ) := by
    have hle : ∀ r ∈ Gmask.support, r ≤ (1 / 2 : ℝ) := fun r hr ↦ by
      rcases Finset.mem_union.mp (Finsupp.support_add hr) with h1 | h2
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h1)]
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h2)]; norm_num
    have hloc := meromorphicOrderAt_cuspidalProbeL_one_add_of_forall_le
      (fun _ ↦ rfl) isUnitaryRankinKernel_criticalZeroMaskKernel hle 2
    have h32 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
    have hG : (Gmask (1 / 2 : ℝ)) 2 = 1 := by simp [Gmask]
    rw [h32, hG] at hloc
    exact hloc
  have hmask :
      meromorphicOrderAt (cuspidalProbeL criticalZeroMaskKernel id Gmask 1) 1 = (0 : ℤ) := by
    have hfn : cuspidalProbeL criticalZeroMaskKernel id Gmask 1 =
        (fun z : ℂ ↦ z - 1) * (fun z : ℂ ↦ z - 1)⁻¹ := by
      funext z
      have hadd := cuspidalProbeL_add criticalZeroMaskKernel id
        (Finsupp.single (1 / 2 : ℝ) (Finsupp.single 2 1))
        (Finsupp.single (0 : ℝ) (Finsupp.single 1 1)) 1 z
      simp only [Gmask, cuspidalProbeL, shiftedRankinL_single_single,
        unitaryRankinL_single_single, id_eq] at hadd ⊢
      rw [hadd]
      have hl : criticalZeroMaskKernel 2 1 (z - ((1 / 2 : ℝ) : ℂ) - ((0 : ℝ) : ℂ)) = z - 1 := by
        simp only [criticalZeroMaskKernel, and_self, ↓reduceIte]; push_cast; ring
      have hr : criticalZeroMaskKernel 1 1 (z - ((0 : ℝ) : ℂ) - ((0 : ℝ) : ℂ)) = (z - 1)⁻¹ := by
        simp [criticalZeroMaskKernel]
      rw [hl, hr]; rfl
    rw [hfn, meromorphicOrderAt_mul (Meromorphic.id.sub (Meromorphic.const 1) 1)
      ((Meromorphic.id.sub (Meromorphic.const 1)).inv 1),
      meromorphicOrderAt_inv, meromorphicOrderAt_id_sub_const]
    rfl
  exact ⟨hmult, hmask, htop, hpeeled⟩

end ConcreteKernelsAndSharpness

end PaperLib.NumberTheory.Automorphic
