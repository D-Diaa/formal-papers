module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Local Fourier Kernels, Shift Variation, and Density-Increment Extraction

This module develops finite-group probability-kernel and local Fourier infrastructure for
Bourgain's regular Bohr set density-increment method on a finite commutative additive group `G`
under standard Lean axioms:

1. **Normalized finite-set probability kernels and `L¹` variation**: `setProbMeasure`,
   `complexProbMeasure`, `shiftedFinset`, exact `L¹` translation variation via `symmDiff` and
   `S \ shiftedFinset S y`, Bourgain's outer-shell containment bound, and shift-averaging
   Lipschitz estimates.
2. **Probability-kernel convolution and local Fourier analysis**: `kernelFourier`, `groupFourier`,
   `kernelConv`, convolution-to-product, local Fourier inversion, difference Parseval identity,
   and probability-kernel character stability.
3. **Zero-mean `L¹` / `L²` extraction and translate density increment**: positive-part half-`L¹`
   identity, zero-mean `L¹` and bounded `L²` maximum extraction, `localDensity`, and density
   increment `+ η ^ 2 / 2` on `shiftedFinset S x₀` from Fourier correlation.
4. **Concrete witnesses and uniform sharpness**: closed `ZMod 3` and `ZMod 5` evaluations for all
   definitions, plus `extremalZeroMeanZMod N` on `ZMod N` (`N ≥ 2`) proving sharpness of `1 / 2`.

## Main declarations

* `setProbMeasure`, `complexProbMeasure`, `shiftedFinset`, `sum_abs_sub_setProbMeasure_shift`
* `card_symmDiff_shiftedFinset`, `sum_abs_sub_setProbMeasure_le_outer_sdiff`
* `norm_sum_mul_complexProbMeasure_shift_sub_le`
* `kernelFourier`, `groupFourier`, `kernelConv`, `groupFourier_kernelConv`
* `local_fourier_inversion`, `local_fourier_diff_parseval`, `norm_one_sub_kernelFourier_le`
* `exists_half_l1_le_of_sum_eq_zero`, `exists_l2_div_two_mul_le_of_sum_eq_zero`, `localDensity`
* `exists_shiftedFinset_density_increment_of_balanced`, `exists_shiftedFinset_density_increment`
* `extremalZeroMeanZMod`, `extremalZeroMeanZMod_sharpness_profile`, `zero_mean_l1_half_gain_sharp`

## Source correspondence

* J. Bourgain (1999), *On triples in arithmetic progression*, Geom. Funct. Anal. 9, 968–984.
* T. Tao and V. H. Vu (2006), *Additive Combinatorics*, Cambridge Univ. Press, Ch. 4 and Ch. 10.
* Companion exposition labels: `def:lfk-set-prob-measure` through `thm:lfk-sharpness-universal`.
-/

@[expose] public section

namespace RegularBohrSet.LocalFourierKernel

open scoped BigOperators symmDiff

/-!
## 1. Normalized Finite-Set Probability Kernels and `L¹` Shift Variation
-/

section PureFinsetMeasure

variable {G : Type*} [DecidableEq G]

/-- Normalized real probability mass function of a finite subset `S ⊆ G`, assigning mass
`(|S| : ℝ)⁻¹` to elements of `S` and `0` outside `S`. -/
noncomputable def setProbMeasure (S : Finset G) (x : G) : ℝ :=
  if x ∈ S then (S.card : ℝ)⁻¹ else 0

/-- Complex-valued lift of the normalized finite-set probability mass function `setProbMeasure`. -/
noncomputable def complexProbMeasure (S : Finset G) (x : G) : ℂ :=
  (setProbMeasure S x : ℂ)

@[scoped simp]
private lemma setProbMeasure_of_mem {S : Finset G} {x : G} (hx : x ∈ S) :
    setProbMeasure S x = (S.card : ℝ)⁻¹ := by
  simp only [setProbMeasure, hx, ↓reduceIte]

@[scoped simp]
private lemma setProbMeasure_of_notMem {S : Finset G} {x : G} (hx : x ∉ S) :
    setProbMeasure S x = 0 := by
  simp only [setProbMeasure, hx, ↓reduceIte]

@[scoped simp]
private lemma setProbMeasure_empty (x : G) : setProbMeasure (∅ : Finset G) x = 0 := by
  simp [setProbMeasure]

/-- Pointwise nonnegativity of the normalized probability kernel `setProbMeasure`. -/
theorem setProbMeasure_nonneg (S : Finset G) (x : G) : 0 ≤ setProbMeasure S x := by
  unfold setProbMeasure
  split_ifs with hx
  · positivity
  · exact le_rfl

/-- Pointwise upper bound `setProbMeasure S x ≤ 1` for every finite subset `S ⊆ G`. -/
theorem setProbMeasure_le_one (S : Finset G) (x : G) : setProbMeasure S x ≤ 1 := by
  unfold setProbMeasure
  split_ifs with hx
  · have hpos : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.one_le_card.mpr ⟨x, hx⟩
    exact inv_le_one_of_one_le₀ hpos
  · norm_num

/-- The complex norm of `complexProbMeasure S x` coincides with `setProbMeasure S x`. -/
theorem norm_complexProbMeasure (S : Finset G) (x : G) :
    ‖complexProbMeasure S x‖ = setProbMeasure S x := by
  rw [complexProbMeasure, Complex.norm_real]
  exact Real.norm_of_nonneg (setProbMeasure_nonneg S x)

@[scoped simp]
private lemma conj_complexProbMeasure (S : Finset G) (x : G) :
    starRingEnd ℂ (complexProbMeasure S x) = complexProbMeasure S x := by
  simp [complexProbMeasure]

end PureFinsetMeasure

section PureFintypeMeasure

variable {G : Type*} [Fintype G] [DecidableEq G]

/-- Total mass normalization: for any nonempty finite set `S ⊆ G`, `setProbMeasure S` sums to `1`
over `G`. -/
theorem sum_setProbMeasure {S : Finset G} (hS : S.Nonempty) :
    ∑ x : G, setProbMeasure S x = 1 := by
  unfold setProbMeasure
  rw [Fintype.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
  have hne : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_ne_zero
  exact mul_inv_cancel₀ hne

/-- Complex mass normalization: for any nonempty finite set `S ⊆ G`, `complexProbMeasure S` sums
to `1` over `G`. -/
theorem sum_complexProbMeasure {S : Finset G} (hS : S.Nonempty) :
    ∑ x : G, complexProbMeasure S x = 1 := by
  unfold complexProbMeasure
  rw [← Complex.ofReal_sum, sum_setProbMeasure hS, Complex.ofReal_one]

end PureFintypeMeasure

section ShiftedFinsetDefs

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Right-translated finite set `S + y = {z + y | z ∈ S}` inside an additive group `G`. -/
def shiftedFinset (S : Finset G) (y : G) : Finset G :=
  S.image (fun z ↦ z + y)

/-- Membership in the translated finite set `shiftedFinset S y` is equivalent to `x - y ∈ S`. -/
@[scoped simp]
theorem mem_shiftedFinset_iff {S : Finset G} {y x : G} :
    x ∈ shiftedFinset S y ↔ x - y ∈ S := by
  rw [shiftedFinset, Finset.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa only [add_sub_cancel_right] using hz
  · intro hx
    exact ⟨x - y, hx, sub_add_cancel x y⟩

/-- Translating a finite set by `0` leaves it unchanged. -/
@[scoped simp]
theorem shiftedFinset_zero (S : Finset G) : shiftedFinset S 0 = S := by
  ext x
  simp [mem_shiftedFinset_iff]

/-- Iterated right translation of a finite set adds the shift vectors. -/
theorem shiftedFinset_shiftedFinset (S : Finset G) (y₁ y₂ : G) :
    shiftedFinset (shiftedFinset S y₁) y₂ = shiftedFinset S (y₁ + y₂) := by
  ext x
  simp only [mem_shiftedFinset_iff]
  rw [sub_sub, add_comm y₂ y₁]

/-- Right translation preserves finite-set cardinality. -/
@[scoped simp]
theorem card_shiftedFinset (S : Finset G) (y : G) :
    (shiftedFinset S y).card = S.card := by
  rw [shiftedFinset]
  refine Finset.card_image_of_injective S ?_
  intro z₁ z₂ hz
  exact add_right_cancel hz

/-- Evaluating `setProbMeasure` on `shiftedFinset S y` equals shifting the argument by `-y`. -/
theorem setProbMeasure_shiftedFinset (S : Finset G) (y x : G) :
    setProbMeasure (shiftedFinset S y) x = setProbMeasure S (x - y) := by
  unfold setProbMeasure
  rw [card_shiftedFinset]
  by_cases hx : x - y ∈ S
  · have hx' : x ∈ shiftedFinset S y := mem_shiftedFinset_iff.mpr hx
    simp only [hx, hx', ↓reduceIte]
  · have hx' : x ∉ shiftedFinset S y := mt mem_shiftedFinset_iff.mp hx
    simp only [hx, hx', ↓reduceIte]

/-- Evaluating `complexProbMeasure` on `shiftedFinset S y` shifts the argument by `-y`. -/
theorem complexProbMeasure_shiftedFinset (S : Finset G) (y x : G) :
    complexProbMeasure (shiftedFinset S y) x = complexProbMeasure S (x - y) := by
  simp only [complexProbMeasure, setProbMeasure_shiftedFinset]

private lemma abs_sub_setProbMeasure_shift (S : Finset G) (y x : G) :
    |setProbMeasure S (x - y) - setProbMeasure S x| =
      if x ∈ symmDiff S (shiftedFinset S y) then (S.card : ℝ)⁻¹ else 0 := by
  have hc : 0 ≤ (S.card : ℝ)⁻¹ := by positivity
  simp only [Finset.mem_symmDiff, mem_shiftedFinset_iff]
  unfold setProbMeasure
  by_cases hxS : x ∈ S
  · by_cases hxyS : x - y ∈ S
    · simp only [hxyS, hxS, not_true_eq_false, and_false, or_self, ↓reduceIte, sub_self, abs_zero]
    · simp only [hxyS, hxS, not_false_eq_true, and_self, false_and, or_false, ↓reduceIte,
        zero_sub, abs_neg, abs_of_nonneg hc]
  · by_cases hxyS : x - y ∈ S
    · simp only [hxyS, hxS, not_false_eq_true, false_and, and_self, or_true, ↓reduceIte,
        sub_zero, abs_of_nonneg hc]
    · simp only [hxyS, hxS, false_and, or_self, ↓reduceIte, sub_self, abs_zero]

private lemma card_symmDiff_shiftedFinset_nat (S : Finset G) (y : G) :
    (symmDiff S (shiftedFinset S y)).card = 2 * (S \ shiftedFinset S y).card := by
  set T := shiftedFinset S y
  have hST : (S \ T).card + (S ∩ T).card = S.card := Finset.card_sdiff_add_card_inter S T
  have hTS : (T \ S).card + (S ∩ T).card = S.card := by
    rw [Finset.inter_comm]
    exact (Finset.card_sdiff_add_card_inter T S).trans (card_shiftedFinset S y)
  have heq : (T \ S).card = (S \ T).card := Nat.add_right_cancel (hTS.trans hST.symm)
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff, heq, two_mul]

/-- Real-cast symmetric difference identity: the cardinality of `symmDiff S (shiftedFinset S y)`
equals `2 * ((S \ shiftedFinset S y).card : ℝ)`. -/
theorem card_symmDiff_shiftedFinset (S : Finset G) (y : G) :
    ((symmDiff S (shiftedFinset S y)).card : ℝ) =
      2 * ((S \ shiftedFinset S y).card : ℝ) := by
  exact_mod_cast card_symmDiff_shiftedFinset_nat S y

/-- Bourgain's finite-set outer-shell boundary lemma: if both `S` and its translate
`shiftedFinset S y` are contained in an outer shell `S_outer`, then `S \ shiftedFinset S y` has
cardinality at most `(S_outer \ S).card`. -/
theorem card_sdiff_shiftedFinset_le_outer {S S_outer : Finset G} {y : G}
    (hS_sub : S ⊆ S_outer) (hshift_sub : shiftedFinset S y ⊆ S_outer) :
    (S \ shiftedFinset S y).card ≤ (S_outer \ S).card := by
  set T := shiftedFinset S y
  have hunion_sub : T ∪ (S \ T) ⊆ S_outer :=
    Finset.union_subset hshift_sub (Finset.sdiff_subset.trans hS_sub)
  have hunion_card : (T ∪ (S \ T)).card = S.card + (S \ T).card := by
    rw [Finset.card_union_of_disjoint disjoint_sdiff_self_right, card_shiftedFinset]
  have houter_card : (S_outer \ S).card + S.card = S_outer.card :=
    Finset.card_sdiff_add_card_eq_card hS_sub
  have hle : S.card + (S \ T).card ≤ S.card + (S_outer \ S).card := by
    rw [← hunion_card, add_comm S.card, houter_card]
    exact Finset.card_le_card hunion_sub
  exact Nat.le_of_add_le_add_left hle

private def reflectedFinset (S : Finset G) : Finset G :=
  S.image (fun z ↦ -z)

private lemma mem_reflectedFinset_iff {S : Finset G} {u : G} :
    u ∈ reflectedFinset S ↔ -u ∈ S := by
  rw [reflectedFinset, Finset.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa only [neg_neg] using hz
  · intro hu
    exact ⟨-u, hu, neg_neg u⟩

private lemma card_reflectedFinset (S : Finset G) :
    (reflectedFinset S).card = S.card :=
  Finset.card_image_of_injective S neg_injective

private lemma reflectedFinset_nonempty_iff {S : Finset G} :
    (reflectedFinset S).Nonempty ↔ S.Nonempty := by
  rw [reflectedFinset, Finset.image_nonempty]

private lemma complexProbMeasure_reflectedFinset_neg (S : Finset G) (y : G) :
    complexProbMeasure (reflectedFinset S) (-y) = complexProbMeasure S y := by
  unfold complexProbMeasure setProbMeasure
  rw [card_reflectedFinset]
  by_cases hy : y ∈ S
  · have hny : -y ∈ reflectedFinset S := mem_reflectedFinset_iff.mpr (by simpa using hy)
    simp only [hny, hy, ↓reduceIte]
  · have hny : -y ∉ reflectedFinset S := mt mem_reflectedFinset_iff.mp (by simpa using hy)
    simp only [hny, hy, ↓reduceIte]

end ShiftedFinsetDefs

section ProbabilityKernelFiniteGroup

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Exact `L¹` translation variation identity for `setProbMeasure S`: for any nonempty `S ⊆ G`
and shift `y : G`, the `L¹` norm of `x ↦ setProbMeasure S (x - y) - setProbMeasure S x` equals
`|symmDiff S (shiftedFinset S y)| / |S|`. -/
theorem sum_abs_sub_setProbMeasure_shift {S : Finset G} (hS : S.Nonempty) (y : G) :
    ∑ x : G, |setProbMeasure S (x - y) - setProbMeasure S x| =
      ((symmDiff S (shiftedFinset S y)).card : ℝ) / (S.card : ℝ) := by
  have hne : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_ne_zero
  rw [eq_div_iff hne]
  have hsum :
      ∑ x : G, |setProbMeasure S (x - y) - setProbMeasure S x| =
        ((symmDiff S (shiftedFinset S y)).card : ℝ) * (S.card : ℝ)⁻¹ := by
    simp_rw [abs_sub_setProbMeasure_shift]
    rw [Fintype.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, mul_assoc, inv_mul_cancel₀ hne, mul_one]

/-- One-sided difference form of the `L¹` translation variation identity for a nonempty finite
subset `S ⊆ G`. -/
theorem sum_abs_sub_setProbMeasure_shift_eq_two_mul_sdiff {S : Finset G}
    (hS : S.Nonempty) (y : G) :
    ∑ x : G, |setProbMeasure S (x - y) - setProbMeasure S x| =
      2 * ((S \ shiftedFinset S y).card : ℝ) / (S.card : ℝ) := by
  rw [sum_abs_sub_setProbMeasure_shift hS y, card_symmDiff_shiftedFinset]

/-- Outer-shell containment `L¹` variation bound (Bourgain boundary lemma): if `S` is nonempty,
`S ⊆ S_outer`, and `shiftedFinset S y ⊆ S_outer`, then the `L¹` shift variation of
`setProbMeasure S` by `y` is at most `2 * |(S_outer \ S)| / |S|`. -/
theorem sum_abs_sub_setProbMeasure_le_outer_sdiff {S S_outer : Finset G} {y : G}
    (hS : S.Nonempty) (hS_sub : S ⊆ S_outer) (hshift_sub : shiftedFinset S y ⊆ S_outer) :
    ∑ x : G, |setProbMeasure S (x - y) - setProbMeasure S x| ≤
      2 * ((S_outer \ S).card : ℝ) / (S.card : ℝ) := by
  rw [sum_abs_sub_setProbMeasure_shift_eq_two_mul_sdiff hS y]
  have hcard : ((S \ shiftedFinset S y).card : ℝ) ≤ ((S_outer \ S).card : ℝ) := by
    exact_mod_cast card_sdiff_shiftedFinset_le_outer hS_sub hshift_sub
  have hpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  exact div_le_div_of_nonneg_right (by linarith) hpos.le

/-- Cardinality-difference form of Bourgain's outer-shell `L¹` variation bound: if `S` is
nonempty, `S ⊆ S_outer`, and `shiftedFinset S y ⊆ S_outer`, then the `L¹` shift variation is at
most `2 * (|S_outer| - |S|) / |S|`. -/
theorem sum_abs_sub_setProbMeasure_le_outer_card_sub {S S_outer : Finset G} {y : G}
    (hS : S.Nonempty) (hS_sub : S ⊆ S_outer) (hshift_sub : shiftedFinset S y ⊆ S_outer) :
    ∑ x : G, |setProbMeasure S (x - y) - setProbMeasure S x| ≤
      2 * ((S_outer.card : ℝ) - (S.card : ℝ)) / (S.card : ℝ) := by
  have hcast : ((S_outer \ S).card : ℝ) + (S.card : ℝ) = (S_outer.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hS_sub
  have hsdiff : ((S_outer \ S).card : ℝ) = (S_outer.card : ℝ) - (S.card : ℝ) := by linarith
  rw [← hsdiff]
  exact sum_abs_sub_setProbMeasure_le_outer_sdiff hS hS_sub hshift_sub

/-- Bounded-function shift-averaging Lipschitz bound: for any bounded function `f : G → ℂ`
satisfying `‖f x‖ ≤ M` for all `x : G`, shifting the averaging measure `complexProbMeasure S`
changes the convolved average by at most `M` times the `L¹` translation variation of
`setProbMeasure S`. -/
theorem norm_sum_mul_complexProbMeasure_shift_sub_le {f : G → ℂ} {M : ℝ}
    (hf : ∀ x : G, ‖f x‖ ≤ M) (S : Finset G) (y z : G) :
    ‖(∑ x : G, f (z - x) * complexProbMeasure S (x - y)) -
        (∑ x : G, f (z - x) * complexProbMeasure S x)‖ ≤
      M * ∑ x : G, |setProbMeasure S (x - y) - setProbMeasure S x| := by
  rw [← Finset.sum_sub_distrib]
  have hrewrite :
      (∑ x : G, (f (z - x) * complexProbMeasure S (x - y) -
          f (z - x) * complexProbMeasure S x)) =
        ∑ x : G, f (z - x) * (complexProbMeasure S (x - y) - complexProbMeasure S x) := by
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [mul_sub]
  rw [hrewrite]
  refine (norm_sum_le Finset.univ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro x _
  rw [norm_mul]
  have hnorm_diff :
      ‖complexProbMeasure S (x - y) - complexProbMeasure S x‖ =
        |setProbMeasure S (x - y) - setProbMeasure S x| := by
    unfold complexProbMeasure
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_diff]
  exact mul_le_mul_of_nonneg_right (hf (z - x)) (abs_nonneg _)

/-- Combined outer-shell Lipschitz shift-averaging bound for bounded complex functions. -/
theorem norm_sum_mul_complexProbMeasure_shift_sub_le_outer {f : G → ℂ} {M : ℝ}
    (hf : ∀ x : G, ‖f x‖ ≤ M) {S S_outer : Finset G} {y : G}
    (hS : S.Nonempty) (hS_sub : S ⊆ S_outer) (hshift_sub : shiftedFinset S y ⊆ S_outer)
    (z : G) :
    ‖(∑ x : G, f (z - x) * complexProbMeasure S (x - y)) -
        (∑ x : G, f (z - x) * complexProbMeasure S x)‖ ≤
      M * (2 * ((S_outer \ S).card : ℝ) / (S.card : ℝ)) := by
  have hM : 0 ≤ M := (norm_nonneg (f 0)).trans (hf 0)
  refine (norm_sum_mul_complexProbMeasure_shift_sub_le hf S y z).trans ?_
  exact mul_le_mul_of_nonneg_left
    (sum_abs_sub_setProbMeasure_le_outer_sdiff hS hS_sub hshift_sub) hM

end ProbabilityKernelFiniteGroup

/-!
## 2. Probability-Kernel Convolution and Local Fourier Inversion
-/

section CharacterConjugateHelper

variable {G : Type*} [AddCommGroup G] [Finite G]

private lemma conj_addChar_eq_neg_apply (ψ : AddChar G ℂ) (x : G) :
    starRingEnd ℂ (ψ x) = ψ (-x) := by
  rw [← AddChar.inv_apply_eq_conj, AddChar.map_neg_eq_inv]

end CharacterConjugateHelper

section LocalFourierAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Mass-1 Fourier transform of a complex kernel `ν : G → ℂ` at an additive character
`ψ : AddChar G ℂ`, defined without the `|G|⁻¹` group-averaging factor so that a probability
measure has `kernelFourier ν 0 = 1`. -/
noncomputable def kernelFourier (ν : G → ℂ) (ψ : AddChar G ℂ) : ℂ :=
  ∑ y : G, ν y * starRingEnd ℂ (ψ y)

/-- Group-normalized Fourier transform of a function `f : G → ℂ` at an additive character
`ψ : AddChar G ℂ`, normalized by `(|G| : ℂ)⁻¹`. -/
noncomputable def groupFourier (f : G → ℂ) (ψ : AddChar G ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ x : G, f x * starRingEnd ℂ (ψ x)

/-- Convolution of a function `f : G → ℂ` against a mass-1 kernel `ν : G → ℂ`, defined by
`(f * ν)(x) = ∑ y : G, f(x - y) ν(y)`. -/
noncomputable def kernelConv (f ν : G → ℂ) (x : G) : ℂ :=
  ∑ y : G, f (x - y) * ν y

/-- Evaluating `kernelFourier ν` at the trivial character `0` returns the total mass `∑ y, ν y`. -/
@[scoped simp]
theorem kernelFourier_zero_char (ν : G → ℂ) : kernelFourier ν 0 = ∑ y : G, ν y := by
  simp [kernelFourier]

/-- Evaluating `groupFourier f` at the trivial character `0` returns the group expectation
`(|G| : ℂ)⁻¹ * ∑ x, f x`. -/
@[scoped simp]
theorem groupFourier_zero_char (f : G → ℂ) :
    groupFourier f 0 = (Fintype.card G : ℂ)⁻¹ * ∑ x : G, f x := by
  simp [groupFourier]

private lemma kernelFourier_sub (ν μ : G → ℂ) (ψ : AddChar G ℂ) :
    kernelFourier (fun y ↦ ν y - μ y) ψ = kernelFourier ν ψ - kernelFourier μ ψ := by
  unfold kernelFourier
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro y _
  ring

private lemma groupFourier_sub (f g : G → ℂ) (ψ : AddChar G ℂ) :
    groupFourier (fun x ↦ f x - g x) ψ = groupFourier f ψ - groupFourier g ψ := by
  unfold groupFourier
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro x _
  ring

private lemma kernelConv_sub_right (f ν μ : G → ℂ) (x : G) :
    kernelConv f (fun y ↦ ν y - μ y) x = kernelConv f ν x - kernelConv f μ x := by
  unfold kernelConv
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro y _
  ring

private lemma kernelConv_sub_left (f g ν : G → ℂ) (x : G) :
    kernelConv (fun z ↦ f z - g z) ν x = kernelConv f ν x - kernelConv g ν x := by
  unfold kernelConv
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro y _
  ring

private lemma kernelConv_const_left (c : ℂ) (ν : G → ℂ) (x : G) :
    kernelConv (fun _ ↦ c) ν x = c * ∑ y : G, ν y := by
  unfold kernelConv
  rw [Finset.mul_sum]

/-- A constant function has vanishing `groupFourier` coefficient at every nontrivial character
`ψ ≠ 0`. -/
theorem groupFourier_const_of_ne_zero (c : ℂ) {ψ : AddChar G ℂ} (hψ : ψ ≠ 0) :
    groupFourier (fun _ ↦ c) ψ = 0 := by
  classical
  unfold groupFourier
  have hrewrite : (∑ x : G, c * starRingEnd ℂ (ψ x)) = c * ∑ x : G, (-ψ) x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [conj_addChar_eq_neg_apply, AddChar.neg_apply]
  rw [hrewrite]
  have hneg_ne : (-ψ : AddChar G ℂ) ≠ 0 := neg_ne_zero.mpr hψ
  rw [AddChar.sum_eq_zero_iff_ne_zero.mpr hneg_ne, mul_zero, mul_zero]

/-- Convolution-to-product theorem: under group normalization on `f` and mass-1 normalization on
`ν`, the group Fourier transform of `kernelConv f ν` factors as
`groupFourier f ψ * kernelFourier ν ψ`. -/
theorem groupFourier_kernelConv (f ν : G → ℂ) (ψ : AddChar G ℂ) :
    groupFourier (kernelConv f ν) ψ = groupFourier f ψ * kernelFourier ν ψ := by
  unfold groupFourier kernelFourier kernelConv
  have hexpand :
      (∑ x : G, (∑ y : G, f (x - y) * ν y) * starRingEnd ℂ (ψ x)) =
        ∑ y : G, ∑ x : G, f (x - y) * ν y * starRingEnd ℂ (ψ x) := by
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  rw [hexpand]
  have hshift :
      ∀ y : G,
        (∑ x : G, f (x - y) * ν y * starRingEnd ℂ (ψ x)) =
          (∑ u : G, f u * starRingEnd ℂ (ψ u)) * (ν y * starRingEnd ℂ (ψ y)) := by
    intro y
    have hequiv :
        (∑ x : G, f (x - y) * ν y * starRingEnd ℂ (ψ x)) =
          ∑ u : G, f ((u + y) - y) * ν y * starRingEnd ℂ (ψ (u + y)) :=
      (Fintype.sum_equiv (Equiv.addRight y) _ _ fun _ ↦ rfl).symm
    rw [hequiv, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro u _
    rw [add_sub_cancel_right, AddChar.map_add_eq_mul, map_mul]
    ring
  simp_rw [hshift]
  rw [← Finset.mul_sum, mul_assoc]

/-- Fourier inversion for `groupFourier` on a finite commutative group `G`: every function
`f : G → ℂ` is recovered pointwise from its character expansion. -/
theorem groupFourier_inversion (f : G → ℂ) (x : G) :
    f x = ∑ ψ : AddChar G ℂ, groupFourier f ψ * ψ x := by
  classical
  unfold groupFourier
  have hpull :
      (∑ ψ : AddChar G ℂ, ((Fintype.card G : ℂ)⁻¹ * ∑ z : G, f z * starRingEnd ℂ (ψ z)) * ψ x) =
        (Fintype.card G : ℂ)⁻¹ * ∑ z : G, f z * (∑ ψ : AddChar G ℂ, ψ (x - z)) := by
    simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro z _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro ψ _
    rw [conj_addChar_eq_neg_apply, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  rw [hpull]
  have horth :
      ∀ z : G,
        f z * (∑ ψ : AddChar G ℂ, ψ (x - z)) =
          if z = x then f x * (Fintype.card G : ℂ) else 0 := by
    intro z
    rw [AddChar.sum_apply_eq_ite]
    by_cases hzx : z = x
    · subst hzx
      simp
    · simp only [sub_ne_zero.mpr (Ne.symm hzx), hzx, ↓reduceIte, mul_zero]
  simp_rw [horth]
  rw [Finset.sum_ite_eq' Finset.univ x]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← mul_comm (Fintype.card G : ℂ), ← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul]

/-- Local Fourier inversion formula: the convolution `kernelConv f ν` expands in the character
basis with coefficients `groupFourier f ψ * kernelFourier ν ψ`. -/
theorem local_fourier_inversion (f ν : G → ℂ) (x : G) :
    kernelConv f ν x = ∑ ψ : AddChar G ℂ, groupFourier f ψ * kernelFourier ν ψ * ψ x := by
  rw [groupFourier_inversion (kernelConv f ν) x]
  refine Finset.sum_congr rfl ?_
  intro ψ _
  rw [groupFourier_kernelConv]

private lemma conj_groupFourier (h : G → ℂ) (ψ : AddChar G ℂ) :
    starRingEnd ℂ (groupFourier h ψ) =
      (Fintype.card G : ℂ)⁻¹ * ∑ x : G, starRingEnd ℂ (h x) * ψ x := by
  unfold groupFourier
  rw [map_mul, map_inv₀, Complex.conj_natCast, map_sum]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- Parseval identity for `groupFourier`: the group expectation of `‖h x‖ ^ 2` equals the sum of
squared Fourier coefficient norms `∑ ψ, ‖groupFourier h ψ‖ ^ 2`. -/
theorem groupFourier_parseval (h : G → ℂ) :
    (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ‖h x‖ ^ 2 =
      ∑ ψ : AddChar G ℂ, ‖groupFourier h ψ‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hnorm_sq : ∀ w : ℂ, (‖w‖ : ℂ) ^ 2 = w * starRingEnd ℂ w := by
    intro w
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  simp_rw [hnorm_sq]
  have hexp :
      (∑ x : G, h x * starRingEnd ℂ (h x)) =
        ∑ ψ : AddChar G ℂ, groupFourier h ψ * ∑ x : G, starRingEnd ℂ (h x) * ψ x := by
    calc
      (∑ x : G, h x * starRingEnd ℂ (h x))
          = ∑ x : G, (∑ ψ : AddChar G ℂ, groupFourier h ψ * ψ x) * starRingEnd ℂ (h x) := by
            refine Finset.sum_congr rfl ?_
            intro x _
            rw [← groupFourier_inversion h x]
      _ = ∑ ψ : AddChar G ℂ, ∑ x : G, groupFourier h ψ * ψ x * starRingEnd ℂ (h x) := by
            simp_rw [Finset.sum_mul]
            exact Finset.sum_comm
      _ = ∑ ψ : AddChar G ℂ, groupFourier h ψ * ∑ x : G, starRingEnd ℂ (h x) * ψ x := by
            refine Finset.sum_congr rfl ?_
            intro ψ _
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro x _
            ring
  rw [hexp, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro ψ _
  rw [conj_groupFourier]
  ring

/-- Local Fourier difference Parseval identity: for any function `f : G → ℂ` and any two kernels
`ν, μ : G → ℂ`, the normalized `L²` difference between `kernelConv f ν` and `kernelConv f μ`
equals the `L²` Fourier energy weighted by `‖kernelFourier ν ψ - kernelFourier μ ψ‖ ^ 2`. -/
theorem local_fourier_diff_parseval (f ν μ : G → ℂ) :
    (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ‖kernelConv f ν x - kernelConv f μ x‖ ^ 2 =
      ∑ ψ : AddChar G ℂ, ‖groupFourier f ψ‖ ^ 2 * ‖kernelFourier ν ψ - kernelFourier μ ψ‖ ^ 2 := by
  let d : G → ℂ := fun x ↦ kernelConv f ν x - kernelConv f μ x
  change (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ‖d x‖ ^ 2 = _
  rw [groupFourier_parseval d]
  refine Finset.sum_congr rfl ?_
  intro ψ _
  have hd_eq : d = kernelConv f (fun y ↦ ν y - μ y) := by
    ext x
    exact (kernelConv_sub_right f ν μ x).symm
  rw [hd_eq, groupFourier_kernelConv, kernelFourier_sub, norm_mul, mul_pow]

/-- Kernel character stability: if `ν : G → ℝ` is a probability mass function (`0 ≤ ν y` and
`∑ y, ν y = 1`) supported inside the approximate character neighborhood `{y | ‖ψ y - 1‖ ≤ ε}`,
then `‖1 - kernelFourier (fun y ↦ (ν y : ℂ)) ψ‖ ≤ ε`. -/
theorem norm_one_sub_kernelFourier_le {ν : G → ℝ} {ψ : AddChar G ℂ} {ε : ℝ}
    (hν_nonneg : ∀ y : G, 0 ≤ ν y)
    (hν_sum : ∑ y : G, ν y = 1)
    (hψ_approx : ∀ y : G, ν y ≠ 0 → ‖ψ y - 1‖ ≤ ε) :
    ‖1 - kernelFourier (fun y ↦ (ν y : ℂ)) ψ‖ ≤ ε := by
  have hsum_c : ∑ y : G, (ν y : ℂ) = 1 := by
    rw [← Complex.ofReal_sum, hν_sum, Complex.ofReal_one]
  have hdiff :
      1 - kernelFourier (fun y ↦ (ν y : ℂ)) ψ =
        ∑ y : G, (ν y : ℂ) * (1 - starRingEnd ℂ (ψ y)) := by
    calc
      1 - kernelFourier (fun y ↦ (ν y : ℂ)) ψ
          = (∑ y : G, (ν y : ℂ)) - ∑ y : G, (ν y : ℂ) * starRingEnd ℂ (ψ y) := by
              rw [hsum_c, kernelFourier]
      _ = ∑ y : G, (ν y : ℂ) * (1 - starRingEnd ℂ (ψ y)) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl ?_
            intro y _
            ring
  rw [hdiff]
  refine (norm_sum_le Finset.univ _).trans ?_
  have hterm : ∀ y : G, ‖(ν y : ℂ) * (1 - starRingEnd ℂ (ψ y))‖ ≤ ν y * ε := by
    intro y
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hν_nonneg y)]
    have hmap : (1 : ℂ) - starRingEnd ℂ (ψ y) = starRingEnd ℂ (1 - ψ y) := by simp
    rw [hmap, Complex.norm_conj, norm_sub_rev]
    by_cases hy : ν y = 0
    · rw [hy, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hψ_approx y hy) (hν_nonneg y)
  refine (Finset.sum_le_sum fun y _ ↦ hterm y).trans ?_
  rw [← Finset.sum_mul, hν_sum, one_mul]

/-- Specialization of kernel character stability to `complexProbMeasure S` for a nonempty finite
subset `S ⊆ G` on which `‖ψ y - 1‖ ≤ ε`. -/
theorem norm_one_sub_kernelFourier_complexProbMeasure_le [DecidableEq G]
    {S : Finset G} (hS : S.Nonempty) {ψ : AddChar G ℂ} {ε : ℝ}
    (hψ_S : ∀ y ∈ S, ‖ψ y - 1‖ ≤ ε) :
    ‖1 - kernelFourier (complexProbMeasure S) ψ‖ ≤ ε := by
  refine norm_one_sub_kernelFourier_le (setProbMeasure_nonneg S) (sum_setProbMeasure hS) ?_
  intro y hy
  have hyS : y ∈ S := by
    by_contra hnot
    exact hy (setProbMeasure_of_notMem hnot)
  exact hψ_S y hyS

end LocalFourierAnalysis

/-!
## 3. Zero-Mean `L¹` / `L²` Positive-Translate Extraction and Density Increment
-/

section PureFintypeZeroMean

variable {G : Type*} [Fintype G]

/-- Positive-part `L¹` identity for zero-mean functions: if `∑ x : G, g x = 0`, then the sum of
`max (g x) 0` equals half the `L¹` norm `∑ x : G, |g x|`. -/
theorem sum_max_zero_of_sum_eq_zero {g : G → ℝ} (hg : ∑ x : G, g x = 0) :
    ∑ x : G, max (g x) 0 = (∑ x : G, |g x|) / 2 := by
  have hpointwise : ∀ r : ℝ, 2 * max r 0 = |r| + r := by
    intro r
    by_cases hr : 0 ≤ r
    · rw [max_eq_left hr, abs_of_nonneg hr]
      ring
    · push Not at hr
      rw [max_eq_right hr.le, abs_of_neg hr]
      ring
  have hsum : 2 * ∑ x : G, max (g x) 0 = (∑ x : G, |g x|) + ∑ x : G, g x := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro x _
    exact hpointwise (g x)
  rw [hg, add_zero] at hsum
  linarith

/-- Pointwise-bounded `L²`-to-`L¹` comparison: if `|g x| ≤ B` for every `x : G`, then the
group-normalized `L²` energy of `g` is bounded by `B` times its group-normalized `L¹` norm. -/
theorem avg_sq_le_mul_avg_abs {g : G → ℝ} {B : ℝ} (hB : ∀ x : G, |g x| ≤ B) :
    (Fintype.card G : ℝ)⁻¹ * ∑ x : G, g x ^ 2 ≤
      B * ((Fintype.card G : ℝ)⁻¹ * ∑ x : G, |g x|) := by
  have hsum : ∑ x : G, g x ^ 2 ≤ B * ∑ x : G, |g x| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro x _
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (hB x) (abs_nonneg (g x))
  have hinv_nonneg : 0 ≤ (Fintype.card G : ℝ)⁻¹ := by positivity
  have hmul := mul_le_mul_of_nonneg_left hsum hinv_nonneg
  linarith

end PureFintypeZeroMean

section ZeroMeanGroupExtraction

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Zero-mean `L¹` half-gain extraction: for any real function `g : G → ℝ` with `∑ x : G, g x = 0`,
there exists an element `x₀ : G` such that `g x₀` is at least half the group-normalized `L¹`
average of `g`. -/
theorem exists_half_l1_le_of_sum_eq_zero {g : G → ℝ} (hg : ∑ x : G, g x = 0) :
    ∃ x₀ : G, ((Fintype.card G : ℝ)⁻¹ * ∑ x : G, |g x|) / 2 ≤ g x₀ := by
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_max_image Finset.univ g Finset.univ_nonempty
  refine ⟨x₀, ?_⟩
  have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hg0 : 0 ≤ g x₀ := by
    have hsum_le : (0 : ℝ) ≤ ∑ _x : G, g x₀ := by
      rw [← hg]
      exact Finset.sum_le_sum fun x hx ↦ hx₀ x hx
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_le
    exact nonneg_of_mul_nonneg_right hsum_le hcard_pos
  have hmax_le : ∑ x : G, max (g x) 0 ≤ (Fintype.card G : ℝ) * g x₀ := by
    refine (Finset.sum_le_sum fun x hx ↦ max_le (hx₀ x hx) hg0).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [sum_max_zero_of_sum_eq_zero hg] at hmax_le
  have hdiv :
      ((Fintype.card G : ℝ)⁻¹ * ∑ x : G, |g x|) / 2 =
        (Fintype.card G : ℝ)⁻¹ * ((∑ x : G, |g x|) / 2) := by ring
  rw [hdiv]
  have hmul := mul_le_mul_of_nonneg_left hmax_le (inv_nonneg.mpr hcard_pos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul] at hmul

/-- Bounded zero-mean `L²` positive extraction: if `∑ x : G, g x = 0`, `0 < B`, and `|g x| ≤ B`
for all `x : G`, then there exists `x₀ : G` with
`((Fintype.card G : ℝ)⁻¹ * ∑ x : G, g x ^ 2) / (2 * B) ≤ g x₀`. -/
theorem exists_l2_div_two_mul_le_of_sum_eq_zero {g : G → ℝ} {B : ℝ}
    (hg : ∑ x : G, g x = 0) (hB_pos : 0 < B) (hB : ∀ x : G, |g x| ≤ B) :
    ∃ x₀ : G, ((Fintype.card G : ℝ)⁻¹ * ∑ x : G, g x ^ 2) / (2 * B) ≤ g x₀ := by
  obtain ⟨x₀, hx₀⟩ := exists_half_l1_le_of_sum_eq_zero hg
  refine ⟨x₀, ?_⟩
  have hl2_le_l1 := avg_sq_le_mul_avg_abs hB
  have hstep :
      ((Fintype.card G : ℝ)⁻¹ * ∑ x : G, g x ^ 2) / (2 * B) ≤
        ((Fintype.card G : ℝ)⁻¹ * ∑ x : G, |g x|) / 2 := by
    rw [div_le_iff₀ (mul_pos two_pos hB_pos)]
    linarith
  exact hstep.trans hx₀

end ZeroMeanGroupExtraction

section TranslateDensityIncrement

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Local relative density of a subset `A ⊆ G` on the translate `x + S = shiftedFinset S x`,
defined as the expectation `∑ y : G, 1_A(x + y) setProbMeasure S y`. -/
noncomputable def localDensity (A S : Finset G) (x : G) : ℝ :=
  ∑ y : G, (if x + y ∈ A then (1 : ℝ) else 0) * setProbMeasure S y

/-- Pointwise nonnegativity of `localDensity A S x`. -/
theorem localDensity_nonneg (A S : Finset G) (x : G) : 0 ≤ localDensity A S x := by
  unfold localDensity
  refine Finset.sum_nonneg ?_
  intro y _
  refine mul_nonneg ?_ (setProbMeasure_nonneg S y)
  split_ifs
  · norm_num
  · norm_num

/-- Pointwise upper bound `localDensity A S x ≤ 1` for every `A, S : Finset G` and `x : G`. -/
theorem localDensity_le_one (A S : Finset G) (x : G) : localDensity A S x ≤ 1 := by
  by_cases hS : S.Nonempty
  · unfold localDensity
    have hle :
        (∑ y : G, (if x + y ∈ A then (1 : ℝ) else 0) * setProbMeasure S y) ≤
          ∑ y : G, setProbMeasure S y := by
      refine Finset.sum_le_sum ?_
      intro y _
      split_ifs
      · rw [one_mul]
      · rw [zero_mul]
        exact setProbMeasure_nonneg S y
    exact hle.trans (sum_setProbMeasure hS).le
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    simp [localDensity]

/-- Filter-cardinality formula for `localDensity A S x` when `S` is nonempty:
`localDensity A S x = |{z ∈ A | z - x ∈ S}| / |S|`. -/
theorem localDensity_eq_card_filter_div (A : Finset G) {S : Finset G}
    (hS : S.Nonempty) (x : G) :
    localDensity A S x = ((A.filter (fun z ↦ z - x ∈ S)).card : ℝ) / (S.card : ℝ) := by
  have hne : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_ne_zero
  rw [eq_div_iff hne]
  unfold localDensity setProbMeasure
  have hsum_S :
      (∑ y : G, (if x + y ∈ A then (1 : ℝ) else 0) * (if y ∈ S then (S.card : ℝ)⁻¹ else 0)) =
        ((S.filter (fun y ↦ x + y ∈ A)).card : ℝ) * (S.card : ℝ)⁻¹ := by
    have hrewrite :
        (∑ y : G, (if x + y ∈ A then (1 : ℝ) else 0) * (if y ∈ S then (S.card : ℝ)⁻¹ else 0)) =
          ∑ y : G, if y ∈ S.filter (fun y ↦ x + y ∈ A) then (S.card : ℝ)⁻¹ else 0 := by
      refine Finset.sum_congr rfl ?_
      intro y _
      simp only [Finset.mem_filter]
      by_cases hyS : y ∈ S
      · by_cases hxyA : x + y ∈ A
        · simp [hyS, hxyA]
        · simp [hyS, hxyA]
      · simp [hyS]
    rw [hrewrite, Fintype.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_S, mul_assoc, inv_mul_cancel₀ hne, mul_one]
  have hbij :
      (S.filter (fun y ↦ x + y ∈ A)).card = (A.filter (fun z ↦ z - x ∈ S)).card := by
    refine Finset.card_bij (fun y _ ↦ x + y) ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_filter] at hy ⊢
      exact ⟨hy.2, by simpa only [add_sub_cancel_left] using hy.1⟩
    · intro y₁ _ y₂ _ h
      exact add_left_cancel h
    · intro z hz
      rw [Finset.mem_filter] at hz
      refine ⟨z - x, ?_, add_sub_cancel x z⟩
      rw [Finset.mem_filter]
      exact ⟨hz.2, by simpa only [add_sub_cancel] using hz.1⟩
  exact_mod_cast hbij

/-- Intersection-cardinality formula for `localDensity A S x` when `S` is nonempty:
`localDensity A S x = |(A ∩ shiftedFinset S x)| / |S|`. -/
theorem localDensity_eq_card_inter_shiftedFinset_div (A : Finset G) {S : Finset G}
    (hS : S.Nonempty) (x : G) :
    localDensity A S x = ((A ∩ shiftedFinset S x).card : ℝ) / (S.card : ℝ) := by
  rw [localDensity_eq_card_filter_div A hS x]
  have hinter : A.filter (fun z ↦ z - x ∈ S) = A ∩ shiftedFinset S x := by
    ext z
    rw [Finset.mem_filter, Finset.mem_inter, mem_shiftedFinset_iff]
  rw [hinter]

/-- Averaging identity for `localDensity`: for any `A : Finset G` and nonempty `S : Finset G`,
the group average of `localDensity A S` equals the global density `|A| / |G|`. -/
theorem avg_localDensity_eq_global_density (A : Finset G) {S : Finset G} (hS : S.Nonempty) :
    (Fintype.card G : ℝ)⁻¹ * ∑ x : G, localDensity A S x =
      (A.card : ℝ) / (Fintype.card G : ℝ) := by
  unfold localDensity
  rw [Finset.sum_comm]
  have hinner :
      ∀ y : G,
        (∑ x : G, (if x + y ∈ A then (1 : ℝ) else 0) * setProbMeasure S y) =
          (A.card : ℝ) * setProbMeasure S y := by
    intro y
    rw [← Finset.sum_mul]
    congr 1
    have hshift :
        (∑ x : G, if x + y ∈ A then (1 : ℝ) else 0) =
          ∑ z : G, if z ∈ A then (1 : ℝ) else 0 :=
      Fintype.sum_equiv (Equiv.addRight y) _ _ fun _ ↦ rfl
    rw [hshift, Fintype.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp_rw [hinner]
  rw [← Finset.mul_sum, sum_setProbMeasure hS, mul_one, div_eq_inv_mul]

private lemma kernelConv_indicator_reflectedFinset (A S : Finset G) (x : G) :
    kernelConv (fun z ↦ if z ∈ A then (1 : ℂ) else 0)
        (complexProbMeasure (reflectedFinset S)) x =
      (localDensity A S x : ℂ) := by
  unfold kernelConv localDensity
  rw [Complex.ofReal_sum]
  refine (Fintype.sum_equiv (Equiv.neg G) _ _ ?_).symm
  intro y
  simp only [Equiv.neg_apply, sub_neg_eq_add]
  rw [complexProbMeasure_reflectedFinset_neg]
  unfold complexProbMeasure
  push_cast
  split_ifs
  · simp
  · simp

private lemma kernelFourier_reflectedFinset_eq_conj (S : Finset G) (ψ : AddChar G ℂ) :
    kernelFourier (complexProbMeasure (reflectedFinset S)) ψ =
      starRingEnd ℂ (kernelFourier (complexProbMeasure S) ψ) := by
  unfold kernelFourier
  rw [map_sum]
  refine (Fintype.sum_equiv (Equiv.neg G) _ _ ?_).symm
  intro y
  simp only [Equiv.neg_apply]
  rw [complexProbMeasure_reflectedFinset_neg, map_mul, conj_complexProbMeasure]
  rw [RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]
  rw [RingHomCompTriple.comp_apply, RingHom.id_apply]

private lemma norm_kernelFourier_reflectedFinset (S : Finset G) (ψ : AddChar G ℂ) :
    ‖kernelFourier (complexProbMeasure (reflectedFinset S)) ψ‖ =
      ‖kernelFourier (complexProbMeasure S) ψ‖ := by
  rw [kernelFourier_reflectedFinset_eq_conj, Complex.norm_conj]

/-- At any nontrivial character `ψ ≠ 0`, subtracting the global density `|A| / |G|` from the
indicator of `A` leaves its `groupFourier` coefficient unchanged. -/
theorem groupFourier_balanced_eq_of_ne_zero (A : Finset G) {ψ : AddChar G ℂ} (hψ : ψ ≠ 0) :
    groupFourier
        (fun x ↦ (if x ∈ A then (1 : ℂ) else 0) -
          (((A.card : ℝ) / (Fintype.card G : ℝ) : ℝ) : ℂ)) ψ =
      groupFourier (fun x ↦ if x ∈ A then (1 : ℂ) else 0) ψ := by
  rw [groupFourier_sub, groupFourier_const_of_ne_zero _ hψ, sub_zero]

/-- Balanced Fourier correlation implies a positive translate density increment: if `S` is
nonempty, `0 ≤ η`, and the product of the balanced Fourier coefficient of `A` with
`kernelFourier (complexProbMeasure S) ψ` has norm at least `η`, then there exists `x₀ : G` such
that `|(A ∩ shiftedFinset S x₀)| / |S| ≥ |A| / |G| + η ^ 2 / 2`. -/
theorem exists_shiftedFinset_density_increment_of_balanced {A S : Finset G}
    (hS : S.Nonempty) (ψ : AddChar G ℂ) {η : ℝ} (hη : 0 ≤ η)
    (hcorr :
      η ≤ ‖groupFourier
            (fun x ↦ (if x ∈ A then (1 : ℂ) else 0) -
              (((A.card : ℝ) / (Fintype.card G : ℝ) : ℝ) : ℂ)) ψ‖ *
          ‖kernelFourier (complexProbMeasure S) ψ‖) :
    ∃ x₀ : G,
      (A.card : ℝ) / (Fintype.card G : ℝ) + η ^ 2 / 2 ≤
        ((A ∩ shiftedFinset S x₀).card : ℝ) / (S.card : ℝ) := by
  set α : ℝ := (A.card : ℝ) / (Fintype.card G : ℝ)
  let f_bal : G → ℂ := fun x ↦ (if x ∈ A then (1 : ℂ) else 0) - (α : ℂ)
  let g : G → ℝ := fun x ↦ localDensity A S x - α
  have hS_refl : (reflectedFinset S).Nonempty := reflectedFinset_nonempty_iff.mpr hS
  have hconv_eq :
      ∀ x : G, kernelConv f_bal (complexProbMeasure (reflectedFinset S)) x = (g x : ℂ) := by
    intro x
    change kernelConv (fun z ↦ (if z ∈ A then (1 : ℂ) else 0) - (α : ℂ))
        (complexProbMeasure (reflectedFinset S)) x = ((localDensity A S x - α : ℝ) : ℂ)
    rw [kernelConv_sub_left, kernelConv_indicator_reflectedFinset]
    rw [kernelConv_const_left, sum_complexProbMeasure hS_refl, mul_one, Complex.ofReal_sub]
  have hg_sum : ∑ x : G, g x = 0 := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have havg := avg_localDensity_eq_global_density A hS
    have hcard_ne : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hmul := congrArg ((Fintype.card G : ℝ) * ·) havg
    rw [← mul_assoc, mul_inv_cancel₀ hcard_ne, one_mul] at hmul
    linarith
  have hα_nonneg : 0 ≤ α := by positivity
  have hα_le_one : α ≤ 1 := by
    have hcardA : (A.card : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast A.card_le_univ
    have hcardG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
    exact (div_le_one hcardG_pos).mpr hcardA
  have hg_bound : ∀ x : G, |g x| ≤ 1 := by
    intro x
    rw [abs_le]
    have hloc0 := localDensity_nonneg A S x
    have hloc1 := localDensity_le_one A S x
    dsimp [g]
    exact ⟨by linarith, by linarith⟩
  have hl2_lower : η ^ 2 ≤ (Fintype.card G : ℝ)⁻¹ * ∑ x : G, g x ^ 2 := by
    let h_c : G → ℂ := kernelConv f_bal (complexProbMeasure (reflectedFinset S))
    have hnorm_eq : ∀ x : G, ‖h_c x‖ ^ 2 = g x ^ 2 := by
      intro x
      rw [show h_c x = (g x : ℂ) from hconv_eq x, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [← hnorm_eq]
    rw [groupFourier_parseval]
    have hsingle : ‖groupFourier h_c ψ‖ ^ 2 ≤ ∑ χ : AddChar G ℂ, ‖groupFourier h_c χ‖ ^ 2 :=
      Finset.single_le_sum (fun χ _ ↦ sq_nonneg ‖groupFourier h_c χ‖) (Finset.mem_univ ψ)
    refine (?_ : η ^ 2 ≤ ‖groupFourier h_c ψ‖ ^ 2).trans hsingle
    have hprod_norm :
        ‖groupFourier h_c ψ‖ =
          ‖groupFourier f_bal ψ‖ * ‖kernelFourier (complexProbMeasure S) ψ‖ := by
      dsimp [h_c]
      rw [groupFourier_kernelConv, norm_mul, norm_kernelFourier_reflectedFinset]
    rw [hprod_norm]
    exact pow_le_pow_left₀ hη hcorr 2
  obtain ⟨x₀, hx₀⟩ := exists_l2_div_two_mul_le_of_sum_eq_zero hg_sum one_pos hg_bound
  refine ⟨x₀, ?_⟩
  rw [← localDensity_eq_card_inter_shiftedFinset_div A hS x₀]
  have hdiv_le : η ^ 2 / 2 ≤ ((Fintype.card G : ℝ)⁻¹ * ∑ x : G, g x ^ 2) / (2 * 1) := by
    rw [mul_one]
    exact div_le_div_of_nonneg_right hl2_lower (by norm_num)
  have hg_x0 : η ^ 2 / 2 ≤ localDensity A S x₀ - α := hdiv_le.trans hx₀
  linarith

/-- Indicator Fourier correlation at a nontrivial character `ψ ≠ 0` yields a shifted copy
`shiftedFinset S x₀` on which `A` achieves relative density at least `|A| / |G| + η ^ 2 / 2`. -/
theorem exists_shiftedFinset_density_increment {A S : Finset G}
    (hS : S.Nonempty) {ψ : AddChar G ℂ} (hψ : ψ ≠ 0) {η : ℝ} (hη : 0 ≤ η)
    (hcorr :
      η ≤ ‖groupFourier (fun x ↦ if x ∈ A then (1 : ℂ) else 0) ψ‖ *
          ‖kernelFourier (complexProbMeasure S) ψ‖) :
    ∃ x₀ : G,
      (A.card : ℝ) / (Fintype.card G : ℝ) + η ^ 2 / 2 ≤
        ((A ∩ shiftedFinset S x₀).card : ℝ) / (S.card : ℝ) := by
  rw [← groupFourier_balanced_eq_of_ne_zero A hψ] at hcorr
  exact exists_shiftedFinset_density_increment_of_balanced hS ψ hη hcorr

end TranslateDensityIncrement

/-!
## 4. Concrete Witnesses on `ZMod 3` and `ZMod 5` and Uniform Sharpness on `ZMod N`
-/

section ConcreteWitnessesAndSharpness

/-- Unconditional concrete verification on `ZMod 3` for `shiftedFinset` and `symmDiff`:
for `S = {0, 1}` and shift `y = 1`, `shiftedFinset S 1 = {1, 2}`, the symmetric difference
`{0, 2}` has cardinality `2`, and the one-sided difference `{0}` has cardinality `1`. -/
theorem zmod3_shiftedFinset_symmDiff_witness :
    shiftedFinset ({0, 1} : Finset (ZMod 3)) 1 = {1, 2} ∧
      (symmDiff ({0, 1} : Finset (ZMod 3))
        (shiftedFinset ({0, 1} : Finset (ZMod 3)) 1)).card = 2 ∧
      (({0, 1} : Finset (ZMod 3)) \
        shiftedFinset ({0, 1} : Finset (ZMod 3)) 1).card = 1 := by
  decide

/-- Unconditional concrete verification on `ZMod 5` for `shiftedFinset` and `symmDiff`:
for `S = {0, 1, 2}` and shift `y = 1`, `shiftedFinset S 1 = {1, 2, 3}`, the symmetric difference
`{0, 3}` has cardinality `2`, and `S \ shiftedFinset S 1 = {0}` has cardinality `1`. -/
theorem zmod5_shiftedFinset_symmDiff_witness :
    shiftedFinset ({0, 1, 2} : Finset (ZMod 5)) 1 = {1, 2, 3} ∧
      (symmDiff ({0, 1, 2} : Finset (ZMod 5))
        (shiftedFinset ({0, 1, 2} : Finset (ZMod 5)) 1)).card = 2 ∧
      (({0, 1, 2} : Finset (ZMod 5)) \
        shiftedFinset ({0, 1, 2} : Finset (ZMod 5)) 1).card = 1 := by
  decide

/-- Unconditional concrete evaluation on `ZMod 3` of `setProbMeasure` and its exact `L¹` shift
variation `1/2 + 0 + 1/2 = 1` for `S = {0, 1}` and `y = 1`. -/
theorem zmod3_setProbMeasure_variation_witness :
    setProbMeasure ({0, 1} : Finset (ZMod 3)) 0 = 1 / 2 ∧
      setProbMeasure ({0, 1} : Finset (ZMod 3)) 2 = 0 ∧
      ∑ x : ZMod 3,
        |setProbMeasure ({0, 1} : Finset (ZMod 3)) (x - 1) -
          setProbMeasure ({0, 1} : Finset (ZMod 3)) x| = 1 := by
  have hc : ({0, 1} : Finset (ZMod 3)).card = 2 := by decide
  refine ⟨?_, ?_, ?_⟩
  · have hmem : (0 : ZMod 3) ∈ ({0, 1} : Finset (ZMod 3)) := by decide
    rw [setProbMeasure_of_mem hmem, hc]
    norm_num
  · have hnot : (2 : ZMod 3) ∉ ({0, 1} : Finset (ZMod 3)) := by decide
    exact setProbMeasure_of_notMem hnot
  · have hne : ({0, 1} : Finset (ZMod 3)).Nonempty := by decide
    rw [sum_abs_sub_setProbMeasure_shift hne 1, zmod3_shiftedFinset_symmDiff_witness.2.1, hc]
    norm_num

/-- Unconditional concrete evaluation on `ZMod 5` of `setProbMeasure` and its exact `L¹` shift
variation `2 / 3` for `S = {0, 1, 2}` and `y = 1`, attaining equality in Bourgain's outer-shell
bound with `S_outer = {0, 1, 2, 3}`. -/
theorem zmod5_setProbMeasure_variation_witness :
    setProbMeasure ({0, 1, 2} : Finset (ZMod 5)) 1 = 1 / 3 ∧
      ∑ x : ZMod 5,
        |setProbMeasure ({0, 1, 2} : Finset (ZMod 5)) (x - 1) -
          setProbMeasure ({0, 1, 2} : Finset (ZMod 5)) x| = 2 / 3 := by
  have hc : ({0, 1, 2} : Finset (ZMod 5)).card = 3 := by decide
  refine ⟨?_, ?_⟩
  · have hmem : (1 : ZMod 5) ∈ ({0, 1, 2} : Finset (ZMod 5)) := by decide
    rw [setProbMeasure_of_mem hmem, hc]
    norm_num
  · have hne : ({0, 1, 2} : Finset (ZMod 5)).Nonempty := by decide
    rw [sum_abs_sub_setProbMeasure_shift hne 1, zmod5_shiftedFinset_symmDiff_witness.2.1, hc]
    norm_num

private lemma stdAddChar_ne_zero_of_two_le {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    ZMod.stdAddChar (N := N) ≠ 0 := by
  rw [AddChar.ne_zero_iff]
  refine ⟨1, ?_⟩
  intro h1
  have h0 : ZMod.stdAddChar (N := N) 0 = 1 := AddChar.map_zero_eq_one _
  have heq : (1 : ZMod N) = 0 := ZMod.injective_stdAddChar (h1.trans h0.symm)
  have hdvd : N ∣ 1 := by rwa [← ZMod.natCast_eq_zero_iff 1 N, Nat.cast_one]
  have heq1 : N = 1 := Nat.eq_one_of_dvd_one hdvd
  omega

private lemma kernelFourier_univ_eq_zero_of_ne_zero {N : ℕ} [NeZero N]
    {ψ : AddChar (ZMod N) ℂ} (hψ : ψ ≠ 0) :
    kernelFourier (complexProbMeasure (Finset.univ : Finset (ZMod N))) ψ = 0 := by
  unfold kernelFourier complexProbMeasure setProbMeasure
  have hconst :
      (∑ y : ZMod N,
          ((if y ∈ (Finset.univ : Finset (ZMod N)) then
            ((Finset.univ : Finset (ZMod N)).card : ℝ)⁻¹ else 0 : ℝ) : ℂ) *
            starRingEnd ℂ (ψ y)) =
        (N : ℂ)⁻¹ * ∑ y : ZMod N, (-ψ) y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro y _
    simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, ZMod.card N,
      Complex.ofReal_inv, Complex.ofReal_natCast]
    rw [conj_addChar_eq_neg_apply, AddChar.neg_apply]
  rw [hconst]
  have hneg_ne : (-ψ : AddChar (ZMod N) ℂ) ≠ 0 := neg_ne_zero.mpr hψ
  rw [AddChar.sum_eq_zero_iff_ne_zero.mpr hneg_ne, mul_zero]

/-- Unconditional concrete evaluation on `ZMod 3` of `complexProbMeasure` and `kernelFourier` at
the trivial character and at `ZMod.stdAddChar`. -/
theorem zmod3_complexProbMeasure_kernelFourier_witness :
    complexProbMeasure ({0, 1} : Finset (ZMod 3)) 0 = (2 : ℂ)⁻¹ ∧
      kernelFourier (complexProbMeasure ({0, 1} : Finset (ZMod 3))) 0 = 1 ∧
      kernelFourier (complexProbMeasure (Finset.univ : Finset (ZMod 3)))
        (ZMod.stdAddChar (N := 3)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [complexProbMeasure, zmod3_setProbMeasure_variation_witness.1]
    norm_num
  · have hne : ({0, 1} : Finset (ZMod 3)).Nonempty := by decide
    rw [kernelFourier_zero_char]
    exact sum_complexProbMeasure hne
  · exact kernelFourier_univ_eq_zero_of_ne_zero (stdAddChar_ne_zero_of_two_le (by decide))

/-- Unconditional concrete evaluation on `ZMod 5` of `complexProbMeasure` and `kernelFourier` at
the trivial character and at `ZMod.stdAddChar`. -/
theorem zmod5_complexProbMeasure_kernelFourier_witness :
    complexProbMeasure ({0, 1, 2} : Finset (ZMod 5)) 1 = (3 : ℂ)⁻¹ ∧
      kernelFourier (complexProbMeasure ({0, 1, 2} : Finset (ZMod 5))) 0 = 1 ∧
      kernelFourier (complexProbMeasure (Finset.univ : Finset (ZMod 5)))
        (ZMod.stdAddChar (N := 5)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [complexProbMeasure, zmod5_setProbMeasure_variation_witness.1]
    norm_num
  · have hne : ({0, 1, 2} : Finset (ZMod 5)).Nonempty := by decide
    rw [kernelFourier_zero_char]
    exact sum_complexProbMeasure hne
  · exact kernelFourier_univ_eq_zero_of_ne_zero (stdAddChar_ne_zero_of_two_le (by decide))

/-- Unconditional concrete evaluation on `ZMod 3` of `groupFourier` and `kernelConv`:
the indicator of `{0, 1}` has zero-frequency coefficient `2 / 3` and convolved value `1` at `0`
against `complexProbMeasure {0, 2}`. -/
theorem zmod3_groupFourier_kernelConv_witness :
    groupFourier (fun x : ZMod 3 ↦ if x ∈ ({0, 1} : Finset (ZMod 3)) then (1 : ℂ) else 0) 0 =
        2 / 3 ∧
      kernelConv (fun x : ZMod 3 ↦ if x ∈ ({0, 1} : Finset (ZMod 3)) then (1 : ℂ) else 0)
        (complexProbMeasure ({0, 2} : Finset (ZMod 3))) 0 = 1 := by
  let S : Finset (ZMod 3) := {0, 1}
  have hc : S.card = 2 := by decide
  refine ⟨?_, ?_⟩
  · rw [groupFourier_zero_char, Fintype.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [ZMod.card 3, hc]
    norm_num
  · have hS : S.Nonempty := by decide
    have hrefl : reflectedFinset S = {0, 2} := by decide
    have hinter : (S ∩ shiftedFinset S 0).card = 2 := by decide
    rw [← hrefl, kernelConv_indicator_reflectedFinset]
    rw [localDensity_eq_card_inter_shiftedFinset_div _ hS 0, hinter, hc]
    norm_num

/-- Unconditional concrete evaluation on `ZMod 5` of `groupFourier` and `kernelConv`:
the indicator of `{1, 2}` has zero-frequency coefficient `2 / 5` and convolved value `1` at `1`
against `complexProbMeasure {0, 4}`. -/
theorem zmod5_groupFourier_kernelConv_witness :
    groupFourier (fun x : ZMod 5 ↦ if x ∈ ({1, 2} : Finset (ZMod 5)) then (1 : ℂ) else 0) 0 =
        2 / 5 ∧
      kernelConv (fun x : ZMod 5 ↦ if x ∈ ({1, 2} : Finset (ZMod 5)) then (1 : ℂ) else 0)
        (complexProbMeasure ({0, 4} : Finset (ZMod 5))) 1 = 1 := by
  let A : Finset (ZMod 5) := {1, 2}
  let S : Finset (ZMod 5) := {0, 1}
  refine ⟨?_, ?_⟩
  · rw [groupFourier_zero_char, Fintype.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hc : A.card = 2 := by decide
    rw [ZMod.card 5, hc]
    norm_num
  · have hS : S.Nonempty := by decide
    have hrefl : reflectedFinset S = {0, 4} := by decide
    have hinter : (A ∩ shiftedFinset S 1).card = 2 := by decide
    have hcardS : S.card = 2 := by decide
    rw [← hrefl, kernelConv_indicator_reflectedFinset]
    rw [localDensity_eq_card_inter_shiftedFinset_div _ hS 1, hinter, hcardS]
    norm_num

/-- Unconditional concrete evaluation on `ZMod 3` of `localDensity`: for `A = {0, 1}` and
`S = {0, 1}`, `localDensity A S 0 = 1` (exceeding global density `2 / 3`) and
`localDensity A S 1 = 1 / 2`. -/
theorem zmod3_localDensity_witness :
    localDensity ({0, 1} : Finset (ZMod 3)) ({0, 1} : Finset (ZMod 3)) 0 = 1 ∧
      localDensity ({0, 1} : Finset (ZMod 3)) ({0, 1} : Finset (ZMod 3)) 1 = 1 / 2 := by
  let S : Finset (ZMod 3) := {0, 1}
  have hS : S.Nonempty := by decide
  have hc : S.card = 2 := by decide
  refine ⟨?_, ?_⟩
  · have hi : (S ∩ shiftedFinset S 0).card = 2 := by decide
    rw [localDensity_eq_card_inter_shiftedFinset_div _ hS 0, hi, hc]
    norm_num
  · have hi : (S ∩ shiftedFinset S 1).card = 1 := by decide
    rw [localDensity_eq_card_inter_shiftedFinset_div _ hS 1, hi, hc]
    norm_num

/-- Unconditional concrete evaluation on `ZMod 5` of `localDensity`: for `A = {1, 2}` and
`S = {0, 1}`, `localDensity A S 1 = 1` (exceeding global density `2 / 5`) while
`localDensity A S 3 = 0`. -/
theorem zmod5_localDensity_witness :
    localDensity ({1, 2} : Finset (ZMod 5)) ({0, 1} : Finset (ZMod 5)) 1 = 1 ∧
      localDensity ({1, 2} : Finset (ZMod 5)) ({0, 1} : Finset (ZMod 5)) 3 = 0 := by
  let A : Finset (ZMod 5) := {1, 2}
  let S : Finset (ZMod 5) := {0, 1}
  have hS : S.Nonempty := by decide
  have hc : S.card = 2 := by decide
  refine ⟨?_, ?_⟩
  · have hi : (A ∩ shiftedFinset S 1).card = 2 := by decide
    rw [localDensity_eq_card_inter_shiftedFinset_div _ hS 1, hi, hc]
    norm_num
  · have hi : (A ∩ shiftedFinset S 3).card = 0 := by decide
    rw [localDensity_eq_card_inter_shiftedFinset_div _ hS 3, hi, hc]
    norm_num

/-- Extremal zero-mean real function on `ZMod N` sending `0` to `-(N - 1)` and every nonzero
residue `x ≠ 0` to `1`. As `N → ∞`, its half-`L¹` average `(N - 1) / N` approaches its maximum
`1`, certifying uniform sharpness of the factor `1 / 2` in zero-mean `L¹` extraction. -/
def extremalZeroMeanZMod (N : ℕ) (x : ZMod N) : ℝ :=
  if x = 0 then -((N : ℝ) - 1) else 1

private lemma sum_erase_zero_eq_sub_one {N : ℕ} [NeZero N] (hN : 1 ≤ N) {f : ZMod N → ℝ}
    (hf : ∀ x : ZMod N, x ≠ 0 → f x = 1) :
    ∑ x ∈ (Finset.univ : Finset (ZMod N)).erase 0, f x = (N : ℝ) - 1 := by
  have hmem0 : (0 : ZMod N) ∈ (Finset.univ : Finset (ZMod N)) := Finset.mem_univ 0
  have hcongr :
      (∑ x ∈ (Finset.univ : Finset (ZMod N)).erase 0, f x) =
        ∑ _x ∈ (Finset.univ : Finset (ZMod N)).erase 0, (1 : ℝ) := by
    refine Finset.sum_congr rfl ?_
    intro x hx
    exact hf x (Finset.mem_erase.mp hx).1
  rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hmem0, Finset.card_univ, ZMod.card N]
  rw [nsmul_eq_mul, mul_one, Nat.cast_sub hN, Nat.cast_one]

/-- Exact profile of `extremalZeroMeanZMod N` on `ZMod N` for every `N ≥ 2`:
zero total sum, half-normalized `L¹` norm equal to `(N - 1) / N`, value `1` at `1 : ZMod N`,
and uniform upper bound `1`. -/
theorem extremalZeroMeanZMod_sharpness_profile {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    (∑ x : ZMod N, extremalZeroMeanZMod N x = 0) ∧
      (((∑ x : ZMod N, |extremalZeroMeanZMod N x|) / (N : ℝ)) / 2 =
        ((N : ℝ) - 1) / (N : ℝ)) ∧
      extremalZeroMeanZMod N 1 = 1 ∧
      ∀ x : ZMod N, extremalZeroMeanZMod N x ≤ 1 := by
  have hmem0 : (0 : ZMod N) ∈ (Finset.univ : Finset (ZMod N)) := Finset.mem_univ 0
  have h1 : 1 ≤ N := by omega
  have hN_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) - 1 := by linarith
  have hsum_zero : ∑ x : ZMod N, extremalZeroMeanZMod N x = 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ hmem0]
    have h0 : extremalZeroMeanZMod N 0 = -((N : ℝ) - 1) := by simp [extremalZeroMeanZMod]
    have hrest : ∑ x ∈ (Finset.univ : Finset (ZMod N)).erase 0, extremalZeroMeanZMod N x =
        (N : ℝ) - 1 := by
      refine sum_erase_zero_eq_sub_one h1 ?_
      intro x hx0
      simp only [extremalZeroMeanZMod, hx0, ↓reduceIte]
    rw [h0, hrest]
    ring
  have hsum_abs : ∑ x : ZMod N, |extremalZeroMeanZMod N x| = 2 * ((N : ℝ) - 1) := by
    rw [← Finset.add_sum_erase Finset.univ _ hmem0]
    have h0 : |extremalZeroMeanZMod N 0| = (N : ℝ) - 1 := by
      simp only [extremalZeroMeanZMod, ↓reduceIte, abs_neg]
      exact abs_of_nonneg hN_nonneg
    have hrest : ∑ x ∈ (Finset.univ : Finset (ZMod N)).erase 0, |extremalZeroMeanZMod N x| =
        (N : ℝ) - 1 := by
      refine sum_erase_zero_eq_sub_one h1 ?_
      intro x hx0
      simp only [extremalZeroMeanZMod, hx0, ↓reduceIte, abs_one]
    rw [h0, hrest]
    ring
  have hone_ne_zero : (1 : ZMod N) ≠ 0 := by
    intro h10
    have hdvd : N ∣ 1 := by rwa [← ZMod.natCast_eq_zero_iff 1 N, Nat.cast_one]
    have heq1 : N = 1 := Nat.eq_one_of_dvd_one hdvd
    omega
  refine ⟨hsum_zero, ?_, ?_, ?_⟩
  · rw [hsum_abs]
    have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    field_simp
  · simp only [extremalZeroMeanZMod, hone_ne_zero, ↓reduceIte]
  · intro x
    unfold extremalZeroMeanZMod
    split_ifs
    · linarith
    · exact le_rfl

/-- Unconditional concrete specialization of `extremalZeroMeanZMod` on `ZMod 3`:
half-normalized `L¹` norm equals `2 / 3` while the maximum is `1`. -/
theorem zmod3_extremalZeroMean_witness :
    (∑ x : ZMod 3, extremalZeroMeanZMod 3 x = 0) ∧
      (((∑ x : ZMod 3, |extremalZeroMeanZMod 3 x|) / 3) / 2 = 2 / 3) ∧
      extremalZeroMeanZMod 3 1 = 1 := by
  have hprof := extremalZeroMeanZMod_sharpness_profile (N := 3) (by decide)
  refine ⟨hprof.1, ?_, hprof.2.2.1⟩
  have h2 := hprof.2.1
  norm_num at h2
  exact h2

/-- Unconditional concrete specialization of `extremalZeroMeanZMod` on `ZMod 5`:
half-normalized `L¹` norm equals `4 / 5` while the maximum is `1`. -/
theorem zmod5_extremalZeroMean_witness :
    (∑ x : ZMod 5, extremalZeroMeanZMod 5 x = 0) ∧
      (((∑ x : ZMod 5, |extremalZeroMeanZMod 5 x|) / 5) / 2 = 4 / 5) ∧
      extremalZeroMeanZMod 5 1 = 1 := by
  have hprof := extremalZeroMeanZMod_sharpness_profile (N := 5) (by decide)
  refine ⟨hprof.1, ?_, hprof.2.2.1⟩
  have h2 := hprof.2.1
  norm_num at h2
  exact h2

/-- Asymptotic sharpness of the constant `1 / 2` across `ZMod N` (`N ≥ 2`): any constant `c : ℝ`
uniformly bounding `c * ((∑ x, |extremalZeroMeanZMod N x|) / N)` by some value of
`extremalZeroMeanZMod N` for every `N ≥ 2` necessarily satisfies `c ≤ 1 / 2`. -/
theorem zero_mean_l1_half_gain_sharp_zmod {c : ℝ}
    (hc : ∀ (N : ℕ) [NeZero N], 2 ≤ N →
      ∃ x₀ : ZMod N,
        c * ((∑ x : ZMod N, |extremalZeroMeanZMod N x|) / (N : ℝ)) ≤
          extremalZeroMeanZMod N x₀) :
    c ≤ 1 / 2 := by
  by_contra hgt
  push Not at hgt
  have hgap : 0 < 2 * c - 1 := by linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * c / (2 * c - 1))
  let N : ℕ := max N₀ 2
  have hN2 : 2 ≤ N := le_max_right N₀ 2
  have hN_gt : 2 * c / (2 * c - 1) < (N : ℝ) :=
    hN₀.trans_le (by exact_mod_cast le_max_left N₀ 2)
  let instNeZero : NeZero N := ⟨by omega⟩
  obtain ⟨x₀, hx₀⟩ := @hc N instNeZero hN2
  have hprof := @extremalZeroMeanZMod_sharpness_profile N instNeZero hN2
  have hl1 :
      (∑ x : ZMod N, |extremalZeroMeanZMod N x|) / (N : ℝ) =
        2 * (((N : ℝ) - 1) / (N : ℝ)) := by
    linarith [hprof.2.1]
  have hineq : c * (2 * (((N : ℝ) - 1) / (N : ℝ))) ≤ 1 := by
    rw [← hl1]
    exact hx₀.trans (hprof.2.2.2 x₀)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hmul : c * (2 * ((N : ℝ) - 1)) ≤ (N : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hineq hN_pos.le
    have hcancel :
        c * (2 * (((N : ℝ) - 1) / (N : ℝ))) * (N : ℝ) = c * (2 * ((N : ℝ) - 1)) := by
      field_simp [hN_pos.ne']
    rw [hcancel, one_mul] at h1
    exact h1
  have hN_le : (N : ℝ) ≤ 2 * c / (2 * c - 1) := by
    rw [le_div_iff₀ hgap]
    linarith
  linarith

/-- Universal sharpness of the factor `1 / 2` in zero-mean `L¹`-to-maximum extraction: no constant
`c > 1 / 2` can hold uniformly across all finite commutative groups `G` and zero-mean functions
`g : G → ℝ`. -/
theorem zero_mean_l1_half_gain_sharp {c : ℝ}
    (hc : ∀ (G : Type) [AddCommGroup G] [Fintype G] (g : G → ℝ),
      ∑ x : G, g x = 0 →
      ∃ x₀ : G, c * ((Fintype.card G : ℝ)⁻¹ * ∑ x : G, |g x|) ≤ g x₀) :
    c ≤ 1 / 2 := by
  refine zero_mean_l1_half_gain_sharp_zmod ?_
  intro N _ hN
  have hprof := extremalZeroMeanZMod_sharpness_profile (N := N) hN
  obtain ⟨x₀, hx₀⟩ := hc (ZMod N) (extremalZeroMeanZMod N) hprof.1
  refine ⟨x₀, ?_⟩
  rwa [ZMod.card N, ← div_eq_inv_mul] at hx₀

end ConcreteWitnessesAndSharpness

end RegularBohrSet.LocalFourierKernel
