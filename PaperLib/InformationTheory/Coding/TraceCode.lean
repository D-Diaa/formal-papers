module

public import PaperLib.FieldTheory.Finite.QuadraticInvolution
public import PaperLib.InformationTheory.Coding.ResidualGriesmer

/-!
# Defining-Set Trace Codes, $q$-ary Pless Power Moments, and Few-Weight Multiplicities

This module develops Delsarte–Ding defining-set linear trace codes over finite fields together with
general $q$-ary coordinate-counting Pless power moments and closed-form weight-multiplicity solvers
for two-weight and three-weight linear codes:

1. **Nonzero weight spectrum and weight-polynomial expansions**: `nonzeroWeights C` collecting
   positive Hamming weights with positive multiplicity, exact minimum-distance recovery for finite
   additive codes (`hammingMinDist_eq_min'_nonzeroWeights`), and one-variable weight-polynomial
   expansions over `nonzeroWeights`, pairs, and triples.
2. **$q$-ary coordinate-counting Pless power moments and few-weight multiplicity solvers**:
   surjectivity of single-coordinate and distinct-pair coordinate projections for full-length and
   projective linear codes, division-free $q$-ary zeroth, first, and second Pless power moments,
   and unique Vandermonde weight-multiplicity formulas for two-weight and three-weight codes.
3. **Delsarte–Ding defining-set trace codes**: the linear evaluation map
   `definingSetCodeword F D` (`x ↦ (d ↦ Tr_{E/F}(x * d))`), its image code
   `definingSetCode F D`, injectivity and dimension characterization via `Submodule.span`,
   full-length and projectivity characterizations (`0 ∉ D` and non-proportionality, specialized to
   `ZMod 2` and `ZMod 3`), additive-character Hamming-weight identities, and a nontrivial witness.

## Main definitions

* `PaperLib.InformationTheory.Coding.nonzeroWeights`: the finite set of positive Hamming weights
  occurring with nonzero multiplicity in a code `C`.
* `PaperLib.InformationTheory.Coding.definingSetCodeword`: the `F`-linear trace evaluation map
  `E →ₗ[F] (↥D → F)` sending `x ↦ (d ↦ Tr_{E/F}(x * d.1))`.
* `PaperLib.InformationTheory.Coding.definingSetCode`: the Delsarte–Ding defining-set linear trace
  code `LinearMap.range (definingSetCodeword F D)`.

## Main results

* `PaperLib.InformationTheory.Coding.weightPolynomial_eq_one_add_sum_nonzeroWeights`,
  `PaperLib.InformationTheory.Coding.weightPolynomial_of_nonzeroWeights_subset_pair`,
  `PaperLib.InformationTheory.Coding.weightPolynomial_of_nonzeroWeights_subset_triple`,
  `PaperLib.InformationTheory.Coding.hammingMinDist_eq_min'_nonzeroWeights`: weight-polynomial
  expansions and minimum-distance recovery from `nonzeroWeights`.
* `PaperLib.InformationTheory.Coding.zeroth_pless_moment`,
  `PaperLib.InformationTheory.Coding.surjective_eval_of_isFullLength`,
  `PaperLib.InformationTheory.Coding.first_pless_moment_of_isFullLength`,
  `PaperLib.InformationTheory.Coding.surjective_pair_eval_of_isProjective`,
  `PaperLib.InformationTheory.Coding.second_pless_moment_of_isProjective`: division-free $q$-ary
  Pless power moments for full-length and projective linear codes.
* `PaperLib.InformationTheory.Coding.twoWeight_multiplicity_eq_of_sum`,
  `PaperLib.InformationTheory.Coding.twoWeight_multiplicity_eq`,
  `PaperLib.InformationTheory.Coding.threeWeight_multiplicity_eq`: Vandermonde multiplicity solvers
  for two-weight and three-weight linear codes.
* `PaperLib.InformationTheory.Coding.injective_definingSetCodeword_iff_span_eq_top`,
  `PaperLib.InformationTheory.Coding.finrank_definingSetCode_of_injective`,
  `PaperLib.InformationTheory.Coding.natCard_definingSetCode_of_injective`,
  `PaperLib.InformationTheory.Coding.weightDistribution_definingSetCode_of_injective`,
  `PaperLib.InformationTheory.Coding.isFullLength_definingSetCode_iff`,
  `PaperLib.InformationTheory.Coding.isProjective_definingSetCode_iff`,
  `PaperLib.InformationTheory.Coding.isProjective_definingSetCode_zmod_two_iff`,
  `PaperLib.InformationTheory.Coding.isProjective_definingSetCode_zmod_three_of_neg_notMem`:
  dimension, full-length, and projectivity characterizations of defining-set trace codes.
* `PaperLib.InformationTheory.Coding.card_mul_hammingNorm_definingSetCodeword_eq_sub_sum_addChar`,
  `card_mul_hammingNorm_definingSetCodeword_zmod_eq_sub_sum_stdAddChar`,
  `PaperLib.InformationTheory.Coding.two_mul_hammingNorm_definingSetCodeword_zmod_two`,
  `PaperLib.InformationTheory.Coding.nontrivial_definingSetCode_zmod_two`: additive-character
  Hamming weight identities and non-degeneracy witness.

## References

* Ph. Delsarte, *Weights of linear codes and strongly regular normed spaces*,
  Discrete Mathematics **3** (1972), 47–64, DOI: `10.1016/0012-365x(72)90024-6`.
* C. Ding, *Codes from Difference Sets*, World Scientific, 2014, DOI: `10.1142/9283`.
* V. Pless, *Power moment identities on weight distributions in error correcting codes*,
  Information and Control **6** (1963), 147–152, DOI: `10.1016/s0019-9958(63)90189-x`.
* R. Calderbank and W. M. Kantor, *The geometry of two-weight codes*,
  Bulletin of the London Mathematical Society **18** (1986), 97–122, DOI: `10.1112/blms/18.2.97`.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*,
  Cambridge University Press, 2003, ISBN: 978-0-521-78280-7.

## Tags

coding theory, linear code, trace code, defining set, Pless power moments, few-weight code
-/

public section

namespace PaperLib.InformationTheory.Coding

open Finset TauCeti

/-! ### 1. Nonzero Weight Spectrum and Weight-Polynomial Expansions -/

section NonzeroWeights

variable {ι : Type*} {β : ι → Type*} [Fintype ι] [∀ i, Zero (β i)] [∀ i, DecidableEq (β i)]

/-- The finite set of positive Hamming weights occurring with nonzero multiplicity in `C`. -/
noncomputable def nonzeroWeights (C : Set (∀ i, β i)) : Finset ℕ :=
  (Finset.Icc 1 (Fintype.card ι)).filter fun w ↦ C.weightDistribution w ≠ 0

/-- Definitional unfolding of `nonzeroWeights`. -/
theorem nonzeroWeights_def (C : Set (∀ i, β i)) :
    nonzeroWeights C =
      (Finset.Icc 1 (Fintype.card ι)).filter fun w ↦ C.weightDistribution w ≠ 0 := by
  rfl

/-- Every positive weight of `C` lies between `1` and `Fintype.card ι`. -/
theorem nonzeroWeights_subset_Icc (C : Set (∀ i, β i)) :
    nonzeroWeights C ⊆ Finset.Icc 1 (Fintype.card ι) :=
  Finset.filter_subset _ _

/-- A natural number `w` belongs to `nonzeroWeights C` iff `w ≠ 0` and
`C.weightDistribution w ≠ 0`. -/
@[simp, grind =]
theorem mem_nonzeroWeights_iff {C : Set (∀ i, β i)} {w : ℕ} :
    w ∈ nonzeroWeights C ↔ w ≠ 0 ∧ C.weightDistribution w ≠ 0 := by
  rw [nonzeroWeights_def, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨⟨_hw1, _⟩, hdist⟩ ↦ ⟨by omega, hdist⟩, fun ⟨hw0, hdist⟩ ↦ ⟨⟨by omega, ?_⟩, hdist⟩⟩
  by_contra hgt
  exact hdist (Set.weightDistribution_eq_zero_of_card_lt (by omega))

/-- For a finite set `C`, `w ∈ nonzeroWeights C` iff `w ≠ 0` and some word of `C` has weight `w`. -/
theorem mem_nonzeroWeights_iff_exists {C : Set (∀ i, β i)} (hC : C.Finite) {w : ℕ} :
    w ∈ nonzeroWeights C ↔ w ≠ 0 ∧ ∃ x ∈ C, hammingNorm x = w := by
  rw [mem_nonzeroWeights_iff, Set.weightDistribution_ne_zero_iff hC]

/-- Every nonzero word of a finite code `C` contributes its Hamming norm to `nonzeroWeights C`. -/
theorem hammingNorm_mem_nonzeroWeights {C : Set (∀ i, β i)} (hC : C.Finite) {x : ∀ i, β i}
    (hx : x ∈ C) (hx0 : x ≠ 0) : hammingNorm x ∈ nonzeroWeights C :=
  (mem_nonzeroWeights_iff_exists hC).mpr ⟨(hammingNorm_pos_iff.mpr hx0).ne', x, hx, rfl⟩

/-- Expansion of `C.weightPolynomial` over `0` and `nonzeroWeights C` when `0 ∈ C`. -/
theorem weightPolynomial_eq_one_add_sum_nonzeroWeights {C : Set (∀ i, β i)} (h0 : 0 ∈ C) :
    C.weightPolynomial =
      1 + ∑ w ∈ nonzeroWeights C, Polynomial.monomial w (C.weightDistribution w : ℤ) := by
  have hrange : Finset.range (Fintype.card ι + 1) = insert 0 (Finset.Icc 1 (Fintype.card ι)) := by
    ext w
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [Set.weightPolynomial_def, hrange, Finset.sum_insert (by simp), Set.weightDistribution_zero h0,
    Nat.cast_one, Polynomial.monomial_zero_left, map_one]
  congr 1
  symm
  refine Finset.sum_subset (nonzeroWeights_subset_Icc C) fun w hw hnot ↦ ?_
  have hw0 : C.weightDistribution w = 0 := by
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨hw, hne⟩)
  simp [hw0]

/-- Weight-polynomial formula when all nonzero weights of `C` lie in `{w₁, w₂}`. -/
theorem weightPolynomial_of_nonzeroWeights_subset_pair {C : Set (∀ i, β i)} (h0 : 0 ∈ C)
    {w₁ w₂ : ℕ} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (h12 : w₁ ≠ w₂)
    (hsub : nonzeroWeights C ⊆ {w₁, w₂}) :
    C.weightPolynomial =
      1 + Polynomial.monomial w₁ (C.weightDistribution w₁ : ℤ) +
        Polynomial.monomial w₂ (C.weightDistribution w₂ : ℤ) := by
  rw [weightPolynomial_eq_one_add_sum_nonzeroWeights h0]
  have hsum : ∑ w ∈ nonzeroWeights C, Polynomial.monomial w (C.weightDistribution w : ℤ) =
      ∑ w ∈ ({w₁, w₂} : Finset ℕ), Polynomial.monomial w (C.weightDistribution w : ℤ) := by
    refine Finset.sum_subset hsub fun w hw hnot ↦ ?_
    have hne0 : w ≠ 0 := by
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hw₁
      · exact Finset.mem_singleton.mp hw' ▸ hw₂
    have hdist : C.weightDistribution w = 0 := by
      by_contra hne
      exact hnot (mem_nonzeroWeights_iff.mpr ⟨hne0, hne⟩)
    simp [hdist]
  rw [hsum, Finset.sum_pair h12, add_assoc]

/-- Weight-polynomial formula when all nonzero weights of `C` lie in `{w₁, w₂, w₃}`. -/
theorem weightPolynomial_of_nonzeroWeights_subset_triple {C : Set (∀ i, β i)} (h0 : 0 ∈ C)
    {w₁ w₂ w₃ : ℕ} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (hw₃ : w₃ ≠ 0)
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    (hsub : nonzeroWeights C ⊆ {w₁, w₂, w₃}) :
    C.weightPolynomial =
      1 + Polynomial.monomial w₁ (C.weightDistribution w₁ : ℤ) +
        Polynomial.monomial w₂ (C.weightDistribution w₂ : ℤ) +
        Polynomial.monomial w₃ (C.weightDistribution w₃ : ℤ) := by
  rw [weightPolynomial_eq_one_add_sum_nonzeroWeights h0]
  have hsum : ∑ w ∈ nonzeroWeights C, Polynomial.monomial w (C.weightDistribution w : ℤ) =
      ∑ w ∈ ({w₁, w₂, w₃} : Finset ℕ), Polynomial.monomial w (C.weightDistribution w : ℤ) := by
    refine Finset.sum_subset hsub fun w hw hnot ↦ ?_
    have hne0 : w ≠ 0 := by
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hw₁
      · rcases Finset.mem_insert.mp hw' with rfl | hw''
        · exact hw₂
        · exact Finset.mem_singleton.mp hw'' ▸ hw₃
    have hdist : C.weightDistribution w = 0 := by
      by_contra hne
      exact hnot (mem_nonzeroWeights_iff.mpr ⟨hne0, hne⟩)
    simp [hdist]
  rw [hsum, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
  ring

end NonzeroWeights

section MinDistNonzeroWeights

variable {ι : Type*} {β : ι → Type*} [Fintype ι] [∀ i, AddGroup (β i)] [∀ i, DecidableEq (β i)]

/-- For a finite additive code with at least one nonzero word, the minimum Hamming distance is the
minimum element of `nonzeroWeights`. -/
theorem hammingMinDist_eq_min'_nonzeroWeights {E : AddSubgroup (∀ i, β i)}
    (hE : (E : Set (∀ i, β i)).Finite) (hne : (nonzeroWeights (E : Set (∀ i, β i))).Nonempty) :
    Set.hammingMinDist (E : Set (∀ i, β i)) = (nonzeroWeights (E : Set (∀ i, β i))).min' hne := by
  rw [Set.hammingMinDist_eq_sInf_weightDistribution hE]
  have hset : {w : ℕ | 0 < w ∧ (E : Set (∀ i, β i)).weightDistribution w ≠ 0} =
      (nonzeroWeights (E : Set (∀ i, β i)) : Set ℕ) := by
    ext w
    simp [mem_nonzeroWeights_iff, Nat.pos_iff_ne_zero]
  rw [hset]
  refine le_antisymm (Nat.sInf_le (Finset.min'_mem _ hne)) ?_
  exact le_csInf (Finset.coe_nonempty.mpr hne) fun w hw ↦ Finset.min'_le _ w hw

end MinDistNonzeroWeights

/-! ### 2. $q$-ary Coordinate-Counting Pless Power Moments and Few-Weight Multiplicities -/

section SurjectiveEval

variable {F ι : Type*} [Field F]

/-- For a full-length linear code `C`, every coordinate evaluation `c ↦ c i` is surjective. -/
theorem surjective_eval_of_isFullLength {C : LinearCode F ι} (hC : C.IsFullLength) (i : ι) :
    Function.Surjective (fun c : C ↦ (c : ι → F) i) := by
  rw [LinearCode.isFullLength_def] at hC
  obtain ⟨x, hx, hxi⟩ := hC i
  intro b
  refine ⟨(b * (x i)⁻¹) • ⟨x, hx⟩, ?_⟩
  change (b * (x i)⁻¹) * x i = b
  exact inv_mul_cancel_right₀ hxi b

/-- For a projective linear code `C`, every distinct-pair coordinate evaluation `c ↦ (c i, c j)`
is surjective onto `F × F`. -/
theorem surjective_pair_eval_of_isProjective {C : LinearCode F ι} (hC : C.IsProjective)
    {i j : ι} (hij : i ≠ j) :
    Function.Surjective (fun c : C ↦ ((c : ι → F) i, (c : ι → F) j)) := by
  have hfull := hC.isFullLength
  rw [LinearCode.isFullLength_def] at hfull
  rw [LinearCode.isProjective_def] at hC
  obtain ⟨u, hu, hui⟩ := hfull i
  let u₁ : ι → F := (u i)⁻¹ • u
  have hu₁_mem : u₁ ∈ C := C.smul_mem _ hu
  have hu₁i : u₁ i = 1 := inv_mul_cancel₀ hui
  have hnot : ¬ ∀ c ∈ C, c j = u₁ j * c i := fun hall ↦ hC.2 j i hij.symm ⟨u₁ j, hall⟩
  push Not at hnot
  obtain ⟨v, hv, hvj⟩ := hnot
  let w : ι → F := v - (v i) • u₁
  have hw_mem : w ∈ C := C.sub_mem hv (C.smul_mem _ hu₁_mem)
  have hwi : w i = 0 := by simp [w, hu₁i]
  have hwj : w j ≠ 0 := by
    simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_ne_zero]
    rwa [mul_comm]
  let w₁ : ι → F := (w j)⁻¹ • w
  have hw₁_mem : w₁ ∈ C := C.smul_mem _ hw_mem
  have hw₁i : w₁ i = 0 := by simp [w₁, hwi]
  have hw₁j : w₁ j = 1 := inv_mul_cancel₀ hwj
  intro ⟨a, b⟩
  refine ⟨⟨a • u₁ + (b - a * u₁ j) • w₁,
    C.add_mem (C.smul_mem _ hu₁_mem) (C.smul_mem _ hw₁_mem)⟩, ?_⟩
  ext <;> simp [hu₁i, hw₁i, hw₁j]

end SurjectiveEval

section ZerothAndSumSolver

variable {F ι : Type*} [Field F] [Finite F] [DecidableEq F] [Fintype ι]

private theorem sum_weight_fn (C : LinearCode F ι) [Fintype C] (g : ℕ → ℕ) :
    ∑ c : C, g (hammingNorm (c : ι → F)) =
      g 0 + ∑ w ∈ Finset.Icc 1 (Fintype.card ι), g w * (C : Set (ι → F)).weightDistribution w := by
  have hfin : (C : Set (ι → F)).Finite := Set.toFinite _
  have hbij : ∑ c : C, g (hammingNorm (c : ι → F)) =
      ∑ x ∈ hfin.toFinset, g (hammingNorm x) := by
    rw [← Finset.sum_coe_sort hfin.toFinset (fun x ↦ g (hammingNorm x))]
    refine Fintype.sum_equiv
      (Equiv.subtypeEquivRight fun x ↦ hfin.mem_toFinset.symm)
      (fun c : C ↦ g (hammingNorm (c : ι → F)))
      (fun c : hfin.toFinset ↦ g (hammingNorm (c : ι → F))) (fun _ ↦ rfl)
  rw [hbij, ← Finset.sum_fiberwise_of_maps_to (g := hammingNorm)
    (t := Finset.range (Fintype.card ι + 1))
    (fun _ _ ↦ Finset.mem_range_succ_iff.mpr hammingNorm_le_card_fintype)]
  have hterm : ∀ w ∈ Finset.range (Fintype.card ι + 1),
      ∑ x ∈ hfin.toFinset with hammingNorm x = w, g (hammingNorm x) =
        g w * (C : Set (ι → F)).weightDistribution w := by
    intro w _
    rw [Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2], Finset.sum_const,
      smul_eq_mul, mul_comm, Set.weightDistribution_eq_card_filter hfin w]
  have hrange : Finset.range (Fintype.card ι + 1) = insert 0 (Finset.Icc 1 (Fintype.card ι)) := by
    ext w
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [Finset.sum_congr rfl hterm, hrange, Finset.sum_insert (by simp),
    Set.weightDistribution_zero C.zero_mem, mul_one]

/-- **Zeroth Pless power moment**: the sum of positive-weight multiplicities of a finite linear
code `C` equals `Nat.card C - 1`. -/
theorem zeroth_pless_moment (C : LinearCode F ι) :
    ∑ w ∈ Finset.Icc 1 (Fintype.card ι), (C : Set (ι → F)).weightDistribution w =
      Nat.card C - 1 := by
  classical
  cases nonempty_fintype F
  have h := sum_weight_fn C (fun _ ↦ 1)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, one_mul] at h
  rw [Nat.card_eq_fintype_card]
  omega

/-- **Two-weight multiplicity formula** from a given first weight sum `M₁`: if every nonzero
codeword of `C` has weight in `{w₁, w₂}` (`w₁ ≠ w₂`), then
`(w₂ - w₁) * A_{w₁}(C) = w₂ * (|C| - 1) - M₁`. -/
theorem twoWeight_multiplicity_eq_of_sum {C : LinearCode F ι} {w₁ w₂ M₁ : ℕ}
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (h12 : w₁ ≠ w₂)
    (hsub : nonzeroWeights (C : Set (ι → F)) ⊆ {w₁, w₂})
    (hM₁ : ∑ w ∈ Finset.Icc 1 (Fintype.card ι), w * (C : Set (ι → F)).weightDistribution w = M₁) :
    ((w₂ : ℤ) - w₁) * ((C : Set (ι → F)).weightDistribution w₁ : ℤ) =
      (w₂ : ℤ) * ((Nat.card C : ℤ) - 1) - (M₁ : ℤ) := by
  classical
  cases nonempty_fintype F
  have hcardC_pos : 1 ≤ Nat.card C := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  have hvanish : ∀ w ∈ Finset.Icc 1 (Fintype.card ι), w ∉ ({w₁, w₂} : Finset ℕ) →
      (C : Set (ι → F)).weightDistribution w = 0 := by
    intro w hw hnot
    by_contra hne
    exact hnot (hsub (mem_nonzeroWeights_iff.mpr
      ⟨by rw [Finset.mem_Icc] at hw; omega, hne⟩))
  have hout : ∀ w ∈ ({w₁, w₂} : Finset ℕ), w ∉ Finset.Icc 1 (Fintype.card ι) →
      Fintype.card ι < w := by
    intro w hw hnot
    have hw0 : w ≠ 0 := by
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hw₁
      · exact Finset.mem_singleton.mp hw' ▸ hw₂
    rw [Finset.mem_Icc] at hnot
    omega
  have hsum0 : ((C : Set (ι → F)).weightDistribution w₁ : ℤ) +
      ((C : Set (ι → F)).weightDistribution w₂ : ℤ) = (Nat.card C : ℤ) - 1 := by
    have h0 := zeroth_pless_moment C
    have heq : ∑ w ∈ Finset.Icc 1 (Fintype.card ι), (C : Set (ι → F)).weightDistribution w =
        ∑ w ∈ ({w₁, w₂} : Finset ℕ), (C : Set (ι → F)).weightDistribution w :=
      Finset.sum_bij_ne_zero (fun w _ _ ↦ w)
        (fun w hw hne ↦ by by_contra h; exact hne (hvanish w hw h))
        (fun _ _ _ _ _ _ h ↦ h)
        (fun w hw hne ↦ ⟨w, by
          by_contra h
          exact hne (Set.weightDistribution_eq_zero_of_card_lt (hout w hw h)), hne, rfl⟩)
        (fun _ _ _ ↦ rfl)
    rw [heq, Finset.sum_pair h12] at h0
    omega
  have hsum1 : (w₁ : ℤ) * ((C : Set (ι → F)).weightDistribution w₁ : ℤ) +
      (w₂ : ℤ) * ((C : Set (ι → F)).weightDistribution w₂ : ℤ) = (M₁ : ℤ) := by
    have heq : ∑ w ∈ Finset.Icc 1 (Fintype.card ι), w * (C : Set (ι → F)).weightDistribution w =
        ∑ w ∈ ({w₁, w₂} : Finset ℕ), w * (C : Set (ι → F)).weightDistribution w :=
      Finset.sum_bij_ne_zero (fun w _ _ ↦ w)
        (fun w hw hne ↦ by
          by_contra h
          exact hne (by simp [hvanish w hw h]))
        (fun _ _ _ _ _ _ h ↦ h)
        (fun w hw hne ↦ ⟨w, by
          by_contra h
          exact hne (by simp [Set.weightDistribution_eq_zero_of_card_lt (hout w hw h)]),
          hne, rfl⟩)
        (fun _ _ _ ↦ rfl)
    rw [heq, Finset.sum_pair h12] at hM₁
    exact_mod_cast hM₁
  linear_combination (w₂ : ℤ) * hsum0 - hsum1

end ZerothAndSumSolver

section PlessMoments

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]

private theorem card_fiber_eq_of_surjective {G H : Type*} [AddGroup G] [Fintype G]
    [AddGroup H] [DecidableEq H] {f : G →+ H} (hf : Function.Surjective f) (b : H) :
    #{x : G | f x = b} = #{x : G | f x = 0} := by
  obtain ⟨g₀, rfl⟩ := hf b
  refine Finset.card_bij (fun x _ ↦ x - g₀) (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ sub_left_inj.mp h)
    fun y hy ↦ ⟨y + g₀, ?_, add_sub_cancel_right y g₀⟩
  · rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, by rw [map_sub, hx.2, sub_self]⟩
  · rw [Finset.mem_filter] at hy ⊢
    exact ⟨Finset.mem_univ _, by rw [map_add, hy.2, zero_add]⟩

private theorem card_mul_card_fiber_of_surjective {G H : Type*} [AddGroup G] [Fintype G]
    [AddGroup H] [Fintype H] [DecidableEq H] {f : G →+ H} (hf : Function.Surjective f) (b : H) :
    Fintype.card H * #{x : G | f x = b} = Fintype.card G := by
  have hpart : Fintype.card G = ∑ y : H, #{x : G | f x = y} := by
    rw [← Finset.card_univ]
    have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
    simpa using h
  rw [hpart, Finset.sum_congr rfl fun y _ ↦ card_fiber_eq_of_surjective hf y,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, card_fiber_eq_of_surjective hf b]

/-- **First $q$-ary Pless power moment** for a full-length linear code `C`:
`q * ∑_{w=1}^n w * A_w(C) = n * (q - 1) * |C|`. -/
theorem first_pless_moment_of_isFullLength {C : LinearCode F ι} (hC : C.IsFullLength) :
    Fintype.card F *
        ∑ w ∈ Finset.Icc 1 (Fintype.card ι), w * (C : Set (ι → F)).weightDistribution w =
      Fintype.card ι * (Fintype.card F - 1) * Nat.card C := by
  classical
  rw [Nat.card_eq_fintype_card]
  have hsum := sum_weight_fn C id
  simp only [id_eq, zero_add] at hsum
  rw [← hsum]
  have hnorm : ∀ c : C, hammingNorm (c : ι → F) = ∑ i : ι, if (c : ι → F) i ≠ 0 then 1 else 0 := by
    intro c
    rw [hammingNorm, Finset.card_filter]
  simp_rw [hnorm]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hcoord : ∀ i : ι,
      Fintype.card F * ∑ c : C, (if (c : ι → F) i ≠ 0 then 1 else 0) =
        (Fintype.card F - 1) * Fintype.card C := by
    intro i
    let f : C →+ F :=
      { toFun := fun c ↦ (c : ι → F) i
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    have h0 := card_mul_card_fiber_of_surjective (f := f) (surjective_eval_of_isFullLength hC i) 0
    have hcompl : #{c : C | f c = 0} + #{c : C | f c ≠ 0} = Fintype.card C := by
      rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.card_univ]
      have h1 : ∀ c : C, (if f c = 0 then 1 else 0) + (if f c ≠ 0 then 1 else 0) = 1 := fun c ↦ by
        by_cases hc : f c = 0 <;> simp [hc]
      rw [Finset.sum_congr rfl fun c _ ↦ h1 c, Finset.sum_const, smul_eq_mul, mul_one]
    have hfilter : (∑ c : C, if (c : ι → F) i ≠ 0 then 1 else 0) = #{c : C | f c ≠ 0} := by
      rw [Finset.card_filter]
      rfl
    rw [hfilter]
    calc Fintype.card F * #{c : C | f c ≠ 0}
        = Fintype.card F * (#{c : C | f c = 0} + #{c : C | f c ≠ 0}) -
            Fintype.card F * #{c : C | f c = 0} := by rw [mul_add, Nat.add_sub_cancel_left]
      _ = Fintype.card F * Fintype.card C - Fintype.card C := by rw [hcompl, h0]
      _ = (Fintype.card F - 1) * Fintype.card C := by rw [Nat.sub_mul, one_mul]
  rw [Finset.sum_congr rfl fun i _ ↦ hcoord i, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_assoc]

/-- **Second $q$-ary Pless power moment** for a projective linear code `C`:
`q^2 * ∑_{w=1}^n w^2 * A_w(C) = |C| * (n * q * (q - 1) + n * (n - 1) * (q - 1)^2)`. -/
theorem second_pless_moment_of_isProjective {C : LinearCode F ι} (hC : C.IsProjective) :
    Fintype.card F ^ 2 *
        ∑ w ∈ Finset.Icc 1 (Fintype.card ι), w ^ 2 * (C : Set (ι → F)).weightDistribution w =
      Nat.card C *
        (Fintype.card ι * Fintype.card F * (Fintype.card F - 1) +
          Fintype.card ι * (Fintype.card ι - 1) * (Fintype.card F - 1) ^ 2) := by
  classical
  have hcardC : Nat.card C = Fintype.card C := Nat.card_eq_fintype_card
  rw [hcardC]
  have hsum := sum_weight_fn C (fun w ↦ w ^ 2)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hsum
  rw [← hsum]
  have hsq : ∀ c : C, hammingNorm (c : ι → F) ^ 2 =
      hammingNorm (c : ι → F) +
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
          if (c : ι → F) i ≠ 0 ∧ (c : ι → F) j ≠ 0 then 1 else 0 := by
    intro c
    have hn : hammingNorm (c : ι → F) = ∑ i : ι, if (c : ι → F) i ≠ 0 then 1 else 0 := by
      rw [hammingNorm, Finset.card_filter]
    rw [sq, hn, Finset.sum_mul]
    have hdiag : ∀ i : ι,
        (if (c : ι → F) i ≠ 0 then 1 else 0) * (∑ j : ι, if (c : ι → F) j ≠ 0 then 1 else 0) =
          (if (c : ι → F) i ≠ 0 then 1 else 0) +
            ∑ j ∈ Finset.univ.erase i,
              if (c : ι → F) i ≠ 0 ∧ (c : ι → F) j ≠ 0 then 1 else 0 := by
      intro i
      conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ i)]
      rw [Finset.sum_insert (Finset.notMem_erase i _), mul_add]
      congr 1
      · by_cases hci : (c : ι → F) i ≠ 0 <;> simp [hci]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hci : (c : ι → F) i ≠ 0 <;> by_cases hcj : (c : ι → F) j ≠ 0 <;> simp [hci, hcj]
    rw [Finset.sum_congr rfl fun i _ ↦ hdiag i, Finset.sum_add_distrib]
  simp_rw [hsq, Finset.sum_add_distrib, mul_add]
  have h1 : Fintype.card F ^ 2 * ∑ c : C, hammingNorm (c : ι → F) =
      Fintype.card C * (Fintype.card ι * Fintype.card F * (Fintype.card F - 1)) := by
    have hf1 := first_pless_moment_of_isFullLength hC.isFullLength
    rw [hcardC] at hf1
    have hsum1 := sum_weight_fn C id
    simp only [id_eq, zero_add] at hsum1
    rw [hsum1, sq, mul_assoc, hf1]
    ring
  rw [h1]
  congr 1
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  have hpair : ∀ i : ι, ∑ x : C, ∑ j ∈ Finset.univ.erase i,
      Fintype.card F ^ 2 * (if (x : ι → F) i ≠ 0 ∧ (x : ι → F) j ≠ 0 then 1 else 0) =
        (Fintype.card ι - 1) * ((Fintype.card F - 1) ^ 2 * Fintype.card C) := by
    intro i
    rw [Finset.sum_comm]
    have hinner : ∀ j ∈ Finset.univ.erase i,
        ∑ x : C, Fintype.card F ^ 2 *
          (if (x : ι → F) i ≠ 0 ∧ (x : ι → F) j ≠ 0 then 1 else 0) =
            (Fintype.card F - 1) ^ 2 * Fintype.card C := by
      intro j hj
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      rw [← Finset.mul_sum]
      let f : C →+ F × F :=
        { toFun := fun c ↦ ((c : ι → F) i, (c : ι → F) j)
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
      have hsurj := surjective_pair_eval_of_isProjective hC hij
      let S : Finset (F × F) := (Finset.univ.erase (0 : F)) ×ˢ (Finset.univ.erase (0 : F))
      have hcnt : (∑ x : C, if (x : ι → F) i ≠ 0 ∧ (x : ι → F) j ≠ 0 then 1 else 0) =
          ∑ p ∈ S, #{x : C | f x = p} := by
        rw [← Finset.card_filter]
        symm
        rw [← Finset.card_biUnion]
        · congr 1
          ext x
          simp [S, f, Prod.ext_iff]
        · intro p₁ _ p₂ _ hp
          exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
            hp ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
      rw [hcnt, Finset.mul_sum]
      have hp : ∀ p ∈ S, Fintype.card F ^ 2 * #{x : C | f x = p} = Fintype.card C := by
        intro p _
        have hc := card_mul_card_fiber_of_surjective (f := f) hsurj p
        simpa [Fintype.card_prod, sq] using hc
      rw [Finset.sum_congr rfl hp, Finset.sum_const, smul_eq_mul]
      have hS : #S = (Fintype.card F - 1) ^ 2 := by
        simp [S, Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), sq]
      rw [hS]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, smul_eq_mul]
  rw [Finset.sum_congr rfl fun i _ ↦ hpair i, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

/-- **Two-weight Pless multiplicity formula** for a full-length linear code `C`: if every nonzero
codeword of `C` has weight in `{w₁, w₂}`, then
`(w₂ - w₁) * q * A_{w₁}(C) = w₂ * q * (|C| - 1) - n * (q - 1) * |C|`. -/
theorem twoWeight_multiplicity_eq {C : LinearCode F ι} (hC : C.IsFullLength) {w₁ w₂ : ℕ}
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (h12 : w₁ ≠ w₂)
    (hsub : nonzeroWeights (C : Set (ι → F)) ⊆ {w₁, w₂}) :
    ((w₂ : ℤ) - w₁) * (Fintype.card F : ℤ) * ((C : Set (ι → F)).weightDistribution w₁ : ℤ) =
      (w₂ : ℤ) * (Fintype.card F : ℤ) * ((Nat.card C : ℤ) - 1) -
        (Fintype.card ι : ℤ) * ((Fintype.card F : ℤ) - 1) * (Nat.card C : ℤ) := by
  set M₁ : ℕ := ∑ w ∈ Finset.Icc 1 (Fintype.card ι), w * (C : Set (ι → F)).weightDistribution w
  have h1 : Fintype.card F * M₁ = Fintype.card ι * (Fintype.card F - 1) * Nat.card C :=
    first_pless_moment_of_isFullLength hC
  have h2 := twoWeight_multiplicity_eq_of_sum hw₁ hw₂ h12 hsub (rfl : _ = M₁)
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have h1z : (Fintype.card F : ℤ) * (M₁ : ℤ) =
      (Fintype.card ι : ℤ) * ((Fintype.card F : ℤ) - 1) * (Nat.card C : ℤ) := by
    zify [hq] at h1
    exact h1
  linear_combination (Fintype.card F : ℤ) * h2 - h1z

/-- **Three-weight Pless multiplicity formula** for a projective linear code `C`: if every nonzero
codeword of `C` has weight in `{w₁, w₂, w₃}`, then `(w₂ - w₁) * (w₃ - w₁) * q^2 * A_{w₁}(C)` is
uniquely determined by `(q, n, |C|, w₂, w₃)` via the first three Pless power moments. -/
theorem threeWeight_multiplicity_eq {C : LinearCode F ι} (hC : C.IsProjective)
    {w₁ w₂ w₃ : ℕ} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (hw₃ : w₃ ≠ 0)
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    (hsub : nonzeroWeights (C : Set (ι → F)) ⊆ {w₁, w₂, w₃}) :
    ((w₂ : ℤ) - w₁) * ((w₃ : ℤ) - w₁) * (Fintype.card F : ℤ) ^ 2 *
        ((C : Set (ι → F)).weightDistribution w₁ : ℤ) =
      (w₂ : ℤ) * (w₃ : ℤ) * (Fintype.card F : ℤ) ^ 2 * ((Nat.card C : ℤ) - 1) -
        ((w₂ : ℤ) + w₃) * (Fintype.card F : ℤ) *
          ((Fintype.card ι : ℤ) * ((Fintype.card F : ℤ) - 1) * (Nat.card C : ℤ)) +
        (Nat.card C : ℤ) *
          ((Fintype.card ι : ℤ) * (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) +
            (Fintype.card ι : ℤ) * ((Fintype.card ι : ℤ) - 1) *
              ((Fintype.card F : ℤ) - 1) ^ 2) := by
  classical
  let S : Finset ℕ := {w₁, w₂, w₃}
  have hout : ∀ w ∈ S, w ∉ Finset.Icc 1 (Fintype.card ι) → Fintype.card ι < w := by
    intro w hw hnot
    have hw0 : w ≠ 0 := by
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hw₁
      · rcases Finset.mem_insert.mp hw' with rfl | hw''
        · exact hw₂
        · exact Finset.mem_singleton.mp hw'' ▸ hw₃
    rw [Finset.mem_Icc] at hnot
    omega
  have hcollapse : ∀ g : ℕ → ℕ, (∀ w, g w * 0 = 0) →
      ∑ w ∈ Finset.Icc 1 (Fintype.card ι), g w * (C : Set (ι → F)).weightDistribution w =
        g w₁ * (C : Set (ι → F)).weightDistribution w₁ +
          g w₂ * (C : Set (ι → F)).weightDistribution w₂ +
          g w₃ * (C : Set (ι → F)).weightDistribution w₃ := by
    intro g hg0
    have heq : ∑ w ∈ Finset.Icc 1 (Fintype.card ι), g w * (C : Set (ι → F)).weightDistribution w =
        ∑ w ∈ S, g w * (C : Set (ι → F)).weightDistribution w :=
      Finset.sum_bij_ne_zero (fun w _ _ ↦ w)
        (fun w hw hne ↦ by
          by_contra hnot
          have hd0 : (C : Set (ι → F)).weightDistribution w = 0 := by
            by_contra hd
            exact hnot (hsub (mem_nonzeroWeights_iff.mpr
              ⟨by rw [Finset.mem_Icc] at hw; omega, hd⟩))
          exact hne (hd0 ▸ hg0 w))
        (fun _ _ _ _ _ _ h ↦ h)
        (fun w hw hne ↦ ⟨w, by
          by_contra hnot
          have hd0 := Set.weightDistribution_eq_zero_of_card_lt (C := (C : Set (ι → F)))
            (hout w hw hnot)
          exact hne (hd0 ▸ hg0 w), hne, rfl⟩)
        (fun _ _ _ ↦ rfl)
    rw [heq, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, add_assoc]
  have hp0 := zeroth_pless_moment C
  have hp1 := first_pless_moment_of_isFullLength hC.isFullLength
  have hp2 := second_pless_moment_of_isProjective hC
  have hc0 := hcollapse (fun _ ↦ 1) (fun _ ↦ rfl)
  simp only [one_mul] at hc0
  have hc1 := hcollapse id (fun _ ↦ mul_zero _)
  simp only [id_eq] at hc1
  have hc2 := hcollapse (fun w ↦ w ^ 2) (fun _ ↦ mul_zero _)
  rw [hc0] at hp0
  rw [hc1] at hp1
  rw [hc2] at hp2
  have hCpos : 1 ≤ Nat.card C := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  have hFpos : 1 ≤ Fintype.card F := Fintype.card_pos
  have hp0z : ((C : Set (ι → F)).weightDistribution w₁ : ℤ) +
      ((C : Set (ι → F)).weightDistribution w₂ : ℤ) +
      ((C : Set (ι → F)).weightDistribution w₃ : ℤ) = (Nat.card C : ℤ) - 1 := by
    zify [hCpos] at hp0
    linarith
  have hp1z : (Fintype.card F : ℤ) *
      ((w₁ : ℤ) * ((C : Set (ι → F)).weightDistribution w₁ : ℤ) +
        (w₂ : ℤ) * ((C : Set (ι → F)).weightDistribution w₂ : ℤ) +
        (w₃ : ℤ) * ((C : Set (ι → F)).weightDistribution w₃ : ℤ)) =
      (Fintype.card ι : ℤ) * ((Fintype.card F : ℤ) - 1) * (Nat.card C : ℤ) := by
    zify [hFpos] at hp1
    linarith
  have hp2z : (Fintype.card F : ℤ) ^ 2 *
      ((w₁ : ℤ) ^ 2 * ((C : Set (ι → F)).weightDistribution w₁ : ℤ) +
        (w₂ : ℤ) ^ 2 * ((C : Set (ι → F)).weightDistribution w₂ : ℤ) +
        (w₃ : ℤ) ^ 2 * ((C : Set (ι → F)).weightDistribution w₃ : ℤ)) =
      (Nat.card C : ℤ) *
        ((Fintype.card ι : ℤ) * (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) +
          (Fintype.card ι : ℤ) * ((Fintype.card ι : ℤ) - 1) * ((Fintype.card F : ℤ) - 1) ^ 2) := by
    by_cases hι : 1 ≤ Fintype.card ι
    · zify [hFpos, hι] at hp2
      linarith
    · have hι0 : Fintype.card ι = 0 := by omega
      have hlt₁ : Fintype.card ι < w₁ := by omega
      have hlt₂ : Fintype.card ι < w₂ := by omega
      have hlt₃ : Fintype.card ι < w₃ := by omega
      simp [hι0, Set.weightDistribution_eq_zero_of_card_lt hlt₁,
        Set.weightDistribution_eq_zero_of_card_lt hlt₂,
        Set.weightDistribution_eq_zero_of_card_lt hlt₃]
  linear_combination (w₂ : ℤ) * (w₃ : ℤ) * (Fintype.card F : ℤ) ^ 2 * hp0z -
    ((w₂ : ℤ) + w₃) * (Fintype.card F : ℤ) * hp1z + hp2z

end PlessMoments

/-! ### 3. Delsarte–Ding Defining-Set Trace Codes -/

section DefiningSetCode

variable (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]

/-- The `F`-linear evaluation map of a defining set `D : Finset E`, sending `x : E` to the word
`d ↦ Tr_{E/F}(x * d.1)` indexed by `↥D`. -/
noncomputable def definingSetCodeword (D : Finset E) : E →ₗ[F] (↥D → F) where
  toFun x d := Algebra.trace F E (x * d.1)
  map_add' x y := by ext d; simp [add_mul]
  map_smul' c x := by ext d; simp [Algebra.smul_mul_assoc]

/-- Pointwise evaluation of `definingSetCodeword`. -/
@[simp, grind =]
theorem definingSetCodeword_apply (D : Finset E) (x : E) (d : ↥D) :
    definingSetCodeword F D x d = Algebra.trace F E (x * d.1) := by
  rfl

/-- Delsarte–Ding defining-set linear code `C_D = {(Tr_{E/F}(x * d))_{d ∈ D} : x ∈ E}` over `F`. -/
noncomputable def definingSetCode (D : Finset E) : LinearCode F ↥D :=
  LinearMap.range (definingSetCodeword F D)

/-- Definitional unfolding of `definingSetCode`. -/
theorem definingSetCode_def (D : Finset E) :
    definingSetCode F D = LinearMap.range (definingSetCodeword F D) := by
  rfl

/-- Membership in `definingSetCode F D`. -/
@[grind =]
theorem mem_definingSetCode_iff {D : Finset E} {c : ↥D → F} :
    c ∈ definingSetCode F D ↔ ∃ x : E, definingSetCodeword F D x = c :=
  LinearMap.mem_range

section InjectiveProperties

variable {F}

/-- When `definingSetCodeword F D` is injective, `definingSetCode F D` has `F`-dimension
`Module.finrank F E`. -/
theorem finrank_definingSetCode_of_injective {D : Finset E}
    (hinj : Function.Injective (definingSetCodeword F D)) :
    Module.finrank F (definingSetCode F D) = Module.finrank F E :=
  LinearMap.finrank_range_of_inj hinj

/-- When `definingSetCodeword F D` is injective, `definingSetCode F D` has `Nat.card` equal to
`Nat.card E`. -/
theorem natCard_definingSetCode_of_injective {D : Finset E}
    (hinj : Function.Injective (definingSetCodeword F D)) :
    Nat.card (definingSetCode F D) = Nat.card E :=
  Nat.card_congr (LinearEquiv.ofInjective (definingSetCodeword F D) hinj).toEquiv.symm

/-- When `definingSetCodeword F D` is injective over a finite extension `E`, the weight
distribution of `definingSetCode F D` counts `x : E` whose trace codeword has weight `w`. -/
theorem weightDistribution_definingSetCode_of_injective [DecidableEq F] [Fintype E]
    {D : Finset E} (hinj : Function.Injective (definingSetCodeword F D)) (w : ℕ) :
    (definingSetCode F D : Set (↥D → F)).weightDistribution w =
      #{x : E | hammingNorm (definingSetCodeword F D x) = w} := by
  classical
  rw [Set.weightDistribution_def]
  let φ := LinearEquiv.ofInjective (definingSetCodeword F D) hinj
  let e : {x : E // hammingNorm (definingSetCodeword F D x) = w} ≃
      {c : ↥D → F // c ∈ (definingSetCode F D : Set (↥D → F)) ∧ hammingNorm c = w} :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨definingSetCodeword F D x, ⟨x, rfl⟩, hx⟩
      invFun := fun ⟨c, hc, hcw⟩ ↦
        ⟨φ.symm ⟨c, hc⟩, by
          have heq : definingSetCodeword F D (φ.symm ⟨c, hc⟩) = c :=
            congr_arg Subtype.val (φ.apply_symm_apply ⟨c, hc⟩)
          rw [heq, hcw]⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (φ.symm_apply_apply x)
      right_inv := fun ⟨c, hc, _⟩ ↦ by
        apply Subtype.ext
        change (φ (φ.symm ⟨c, hc⟩)).1 = c
        rw [φ.apply_symm_apply] }
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_subtype]

end InjectiveProperties

section SeparableExtension

variable {F} [FiniteDimensional F E] [Algebra.IsSeparable F E]

/-- For a finite separable field extension `E / F`, `definingSetCodeword F D` is injective if and
only if `D` spans `E` over `F`. -/
theorem injective_definingSetCodeword_iff_span_eq_top {D : Finset E} :
    Function.Injective (definingSetCodeword F D) ↔ Submodule.span F (D : Set E) = ⊤ := by
  have hnd := traceForm_nondegenerate F E
  constructor
  · intro hinj
    by_contra hne
    let S : Submodule F E := Submodule.span F (D : Set E)
    have hlt : S < ⊤ := lt_top_iff_ne_top.mpr hne
    have hfin_lt : Module.finrank F S < Module.finrank F E := by
      simpa using Submodule.finrank_lt_finrank_of_lt hlt
    let Φ : E →ₗ[F] Module.Dual F S :=
      { toFun := fun x ↦ (Algebra.traceForm F E x).comp S.subtype
        map_add' := fun x y ↦ by ext s; simp
        map_smul' := fun c x ↦ by ext s; simp }
    have hker_ne : LinearMap.ker Φ ≠ ⊥ := by
      intro hbot
      have hrr := LinearMap.finrank_range_add_finrank_ker Φ
      rw [hbot, finrank_bot, add_zero] at hrr
      have hrle : Module.finrank F (LinearMap.range Φ) ≤ Module.finrank F (Module.Dual F S) :=
        Submodule.finrank_le _
      rw [Subspace.dual_finrank_eq] at hrle
      omega
    obtain ⟨x, hxker, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hcw0 : definingSetCodeword F D x = 0 := by
      ext ⟨d, hd⟩
      have hdS : d ∈ S := Submodule.subset_span hd
      have h0 : Φ x ⟨d, hdS⟩ = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hxker) ⟨d, hdS⟩
      simpa [Φ, Algebra.traceForm_apply] using h0
    exact hx0 (hinj (hcw0.trans (map_zero _).symm))
  · intro hspan
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have horth : ∀ y ∈ Submodule.span F (D : Set E), Algebra.traceForm F E x y = 0 := by
      intro y hy
      refine Submodule.span_induction (fun d hd ↦ ?_) (by simp)
        (fun u v _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero])
        (fun c u _ hu ↦ by rw [map_smul, hu, smul_zero]) hy
      simpa [Algebra.traceForm_apply] using congr_fun hx ⟨d, hd⟩
    exact hnd.1 x fun y ↦ horth y (hspan ▸ Submodule.mem_top)

/-- `definingSetCode F D` has full length if and only if `(0 : E) ∉ D`. -/
theorem isFullLength_definingSetCode_iff {D : Finset E} :
    (definingSetCode F D).IsFullLength ↔ (0 : E) ∉ D := by
  have hnd := traceForm_nondegenerate F E
  rw [LinearCode.isFullLength_def]
  constructor
  · intro hfull h0
    obtain ⟨c, ⟨x, rfl⟩, hc⟩ := hfull ⟨0, h0⟩
    exact hc (by simp)
  · intro h0 ⟨d, hd⟩
    have hd0 : d ≠ 0 := fun h ↦ h0 (h ▸ hd)
    have hnot : ¬ ∀ x : E, Algebra.traceForm F E d x = 0 := fun hall ↦ hd0 (hnd.1 d hall)
    push Not at hnot
    obtain ⟨x, hx⟩ := hnot
    refine ⟨definingSetCodeword F D x, ⟨x, rfl⟩, ?_⟩
    simpa [Algebra.traceForm_apply, mul_comm] using hx

/-- `definingSetCode F D` is projective if and only if `(0 : E) ∉ D` and no two distinct elements
of `D` are `F`-scalar multiples of one another. -/
theorem isProjective_definingSetCode_iff {D : Finset E} :
    (definingSetCode F D).IsProjective ↔
      (0 : E) ∉ D ∧ ∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ ≠ d₂ → ∀ a : F, d₁ ≠ a • d₂ := by
  have hnd := traceForm_nondegenerate F E
  rw [LinearCode.isProjective_def, isFullLength_definingSetCode_iff]
  refine and_congr_right fun _ ↦ ⟨fun h d₁ hd₁ d₂ hd₂ hne a heq ↦ ?_,
    fun h ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ hne ⟨a, ha⟩ ↦ ?_⟩
  · refine h ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ (Subtype.coe_ne_coe.mp hne) ⟨a, ?_⟩
    rintro _ ⟨x, rfl⟩
    simp [heq, Algebra.mul_smul_comm]
  · refine h d₁ hd₁ d₂ hd₂ (Subtype.coe_ne_coe.mpr hne) a (sub_eq_zero.mp (hnd.1 _ fun x ↦ ?_))
    have hx := ha (definingSetCodeword F D x) ⟨x, rfl⟩
    simp only [definingSetCodeword_apply] at hx
    rw [Algebra.traceForm_apply, mul_comm, mul_sub, map_sub, hx, Algebra.mul_smul_comm, map_smul,
      smul_eq_mul, sub_self]

end SeparableExtension

end DefiningSetCode

section FiniteFieldSpecialization

/-- Over `ZMod 2`, `definingSetCode (ZMod 2) D` is projective iff `(0 : E) ∉ D`. -/
theorem isProjective_definingSetCode_zmod_two_iff {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] {D : Finset E} :
    (definingSetCode (ZMod 2) D).IsProjective ↔ (0 : E) ∉ D := by
  rw [isProjective_definingSetCode_iff]
  refine ⟨fun h ↦ h.1, fun h0 ↦ ⟨h0, fun d₁ hd₁ d₂ _ hne a heq ↦ ?_⟩⟩
  have hlt := ZMod.val_lt a
  have ha := (ZMod.natCast_zmod_val a).symm
  interval_cases hval : a.val
  · rw [ha, Nat.cast_zero, zero_smul] at heq
    exact h0 (heq ▸ hd₁)
  · rw [ha, Nat.cast_one, one_smul] at heq
    exact hne heq

/-- Over `ZMod 3`, if `(0 : E) ∉ D` and `D` contains no opposite pair `{d, -d}`, then
`definingSetCode (ZMod 3) D` is projective. -/
theorem isProjective_definingSetCode_zmod_three_of_neg_notMem {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 3) E] {D : Finset E} (h0 : (0 : E) ∉ D) (hskew : ∀ d ∈ D, -d ∉ D) :
    (definingSetCode (ZMod 3) D).IsProjective := by
  rw [isProjective_definingSetCode_iff]
  refine ⟨h0, fun d₁ hd₁ d₂ hd₂ hne a heq ↦ ?_⟩
  have hlt := ZMod.val_lt a
  have ha := (ZMod.natCast_zmod_val a).symm
  interval_cases hval : a.val
  · rw [ha, Nat.cast_zero, zero_smul] at heq
    exact h0 (heq ▸ hd₁)
  · rw [ha, Nat.cast_one, one_smul] at heq
    exact hne heq
  · have h2 : ((2 : ℕ) : ZMod 3) = -1 := by decide
    rw [ha, h2, neg_one_smul] at heq
    exact hskew d₂ hd₂ (heq ▸ hd₁)

/-- **Character-sum Hamming weight identity**: for a primitive additive character `ψ : AddChar F ℂ`,
`q * wt(c_x) = (q - 1) * #D - ∑_{a ∈ F \ {0}} ∑_{d ∈ D} ψ(a * Tr_{E/F}(x * d))`. -/
theorem card_mul_hammingNorm_definingSetCodeword_eq_sub_sum_addChar {F E : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Field E] [Algebra F E]
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (D : Finset E) (x : E) :
    (Fintype.card F : ℂ) * (hammingNorm (definingSetCodeword F D x) : ℂ) =
      ((Fintype.card F : ℂ) - 1) * (#D : ℂ) -
        ∑ a ∈ Finset.univ.erase (0 : F), ∑ d ∈ D, ψ (a * Algebra.trace F E (x * d)) := by
  rw [Finset.sum_comm]
  have hterm : ∀ d ∈ D, ∑ a ∈ Finset.univ.erase (0 : F), ψ (a * Algebra.trace F E (x * d)) =
      if Algebra.trace F E (x * d) = 0 then (Fintype.card F : ℂ) - 1 else -1 := by
    intro d _
    split_ifs with htr
    · simp [htr, Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Fintype.card_pos]
    · simpa [mul_comm] using AddChar.sum_mulShift_erase_zero_of_ne_zero hψ htr
  rw [Finset.sum_congr rfl hterm]
  have hwt : (hammingNorm (definingSetCodeword F D x) : ℂ) =
      ∑ d ∈ D, if Algebra.trace F E (x * d) = 0 then (0 : ℂ) else 1 := by
    rw [hammingNorm, Finset.card_filter, Nat.cast_sum, ← Finset.sum_attach (s := D)]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases h : Algebra.trace F E (x * d.1) = 0 <;> simp [h]
  have hcard : (#D : ℂ) = ∑ _d ∈ D, (1 : ℂ) := by simp
  rw [hwt, hcard, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs <;> ring

/-- Over a prime field `ZMod p`, `p * wt(c_x) = (p - 1) * #D - ∑_{a ≠ 0} ∑_{d ∈ D} χ₁(a * x * d)`
where `χ₁` is `AddChar.FiniteField.stdAddChar E`. -/
theorem card_mul_hammingNorm_definingSetCodeword_zmod_eq_sub_sum_stdAddChar
    {p : ℕ} [hp : Fact p.Prime] {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod p) E] (D : Finset E) (x : E) :
    (p : ℂ) * (hammingNorm (definingSetCodeword (ZMod p) D x) : ℂ) =
      ((p : ℂ) - 1) * (#D : ℂ) -
        ∑ a ∈ Finset.univ.erase (0 : ZMod p),
          ∑ d ∈ D, AddChar.FiniteField.stdAddChar E (algebraMap (ZMod p) E a * x * d) := by
  cases nonempty_fintype E
  have hch : ringChar E = p := by
    have h := Algebra.ringChar_eq (ZMod p) E
    rw [ZMod.ringChar_zmod_n p] at h
    exact h.symm
  subst hch
  have h := card_mul_hammingNorm_definingSetCodeword_eq_sub_sum_addChar
    (F := ZMod (ringChar E)) (E := E) (ZMod.isPrimitive_stdAddChar (ringChar E)) D x
  rw [ZMod.card] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  rw [AddChar.FiniteField.stdAddChar_apply]
  congr 1
  rw [mul_assoc, ← Algebra.smul_def, map_smul, smul_eq_mul]

/-- Binary trace codeword weight identity:
`2 * wt(c_x) = #D - ∑_{d ∈ D} (-1)^(Tr_{E/𝔽₂}(x * d)).val`. -/
theorem two_mul_hammingNorm_definingSetCodeword_zmod_two {E : Type*} [Field E]
    [Algebra (ZMod 2) E] (D : Finset E) (x : E) :
    2 * (hammingNorm (definingSetCodeword (ZMod 2) D x) : ℤ) =
      (#D : ℤ) - ∑ d ∈ D, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) E (x * d)).val := by
  have hwt : (hammingNorm (definingSetCodeword (ZMod 2) D x) : ℤ) =
      ∑ d ∈ D, if Algebra.trace (ZMod 2) E (x * d) = 0 then (0 : ℤ) else 1 := by
    rw [hammingNorm, Finset.card_filter, Nat.cast_sum, ← Finset.sum_attach (s := D)]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases h : Algebra.trace (ZMod 2) E (x * d.1) = 0 <;> simp [h]
  have hcard : (#D : ℤ) = ∑ _d ∈ D, (1 : ℤ) := by simp
  rw [hwt, hcard, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hlt := ZMod.val_lt (Algebra.trace (ZMod 2) E (x * d))
  have heq := (ZMod.natCast_zmod_val (Algebra.trace (ZMod 2) E (x * d))).symm
  interval_cases _hval : (Algebra.trace (ZMod 2) E (x * d)).val
  · simp [heq]
  · have h1 : Algebra.trace (ZMod 2) E (x * d) ≠ 0 := by
      rw [heq, Nat.cast_one]
      decide
    simp [h1]

/-- Non-degeneracy witness: the binary trace code over `ZMod 2` defined by `{1 : ZMod 2}` is a
nontrivial projective linear code. -/
theorem nontrivial_definingSetCode_zmod_two :
    Nontrivial (definingSetCode (ZMod 2) ({1} : Finset (ZMod 2))) ∧
      (definingSetCode (ZMod 2) ({1} : Finset (ZMod 2))).IsProjective := by
  have h0 : (0 : ZMod 2) ∉ ({1} : Finset (ZMod 2)) := by decide
  have hproj : (definingSetCode (ZMod 2) ({1} : Finset (ZMod 2))).IsProjective :=
    isProjective_definingSetCode_zmod_two_iff.mpr h0
  have hfull := hproj.isFullLength
  rw [LinearCode.isFullLength_def] at hfull
  obtain ⟨c, hc, hc1⟩ := hfull ⟨1, Finset.mem_singleton_self 1⟩
  refine ⟨⟨⟨0, Submodule.zero_mem _⟩, ⟨c, hc⟩, ?_⟩, hproj⟩
  intro h
  have h0c : (0 : ↥({1} : Finset (ZMod 2)) → ZMod 2) = c := Subtype.ext_iff.mp h
  exact hc1 (congr_fun h0c ⟨1, Finset.mem_singleton_self 1⟩).symm

end FiniteFieldSpecialization

end PaperLib.InformationTheory.Coding
