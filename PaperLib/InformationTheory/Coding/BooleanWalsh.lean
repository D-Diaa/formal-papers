module

public import PaperLib.Combinatorics.BlockDesign.DifferenceSet
public import PaperLib.InformationTheory.Coding.QuadraticCharacterSum
public import PaperLib.InformationTheory.Coding.TraceCode

/-!
# Trace-Coordinate Walsh Calculus of Boolean and Vectorial Functions over Finite Fields

This module develops the trace-coordinate Walsh–Fourier calculus of Boolean functions
`f : E → ZMod 2` and vectorial functions `g : E → E` over finite fields `E` of characteristic `2`,
connecting Walsh spectra to Menon–Hadamard difference sets, quadratic forms, and preimage
defining-set trace codes:

1. **Trace-coordinate Boolean functions, Walsh transform, and preimage code weights**:
   `PaperLib.InformationTheory.Coding.onePreimage` (`{x : E | f x = 1}`),
   `PaperLib.InformationTheory.Coding.traceWalsh` (`∑_x (-1)^(f x + Tr(w * x))`), linear and
   affine trace-Boolean predicates, Parseval and Fourier inversion identities, and the universal
   preimage trace-codeword weight identity `4 * wt(c_w) = 2 * #(onePreimage f) + traceWalsh f w`
   (`w ≠ 0`) with exact injectivity characterization.
2. **Wiener–Khinchin autocorrelation, Rothaus bentness, and quadratic Boolean spectra**:
   Wiener–Khinchin difference-counting identity, Rothaus's equivalence between bent functions
   (`PaperLib.InformationTheory.Coding.IsTraceBent`) and Menon–Hadamard difference sets, and the
   nondegenerate trace-dual isomorphism transporting `PaperLib.InformationTheory.Coding.quadWalsh`
   spectra and multiplicities to `E`.
3. **Semibent and almost bent functions**:
   `PaperLib.InformationTheory.Coding.IsTraceSemibent`, exact support-size and three-valued
   Walsh-multiplicity formulas for semibent functions with `f 0 = 0`,
   `PaperLib.InformationTheory.Coding.vectorialWalsh`,
   `PaperLib.InformationTheory.Coding.IsAlmostBent`, componentwise semibent characterization, and
   support-size formula for `x ↦ Tr(g x)`.

## Main definitions

* `PaperLib.InformationTheory.Coding.onePreimage`: the `1`-preimage support `{x : E | f x = 1}`
  of a Boolean function `f : E → ZMod 2`.
* `PaperLib.InformationTheory.Coding.IsLinearTraceBool`: predicate asserting `f x = Tr(a * x)` for
  some `a : E`.
* `PaperLib.InformationTheory.Coding.IsAffineTraceBool`: predicate asserting
  `f x = Tr(a * x) + c` for some `a : E` and `c : ZMod 2`.
* `PaperLib.InformationTheory.Coding.traceWalsh`: the trace-coordinate Walsh transform
  `∑ x : E, (-1)^(f x + Tr(w * x)).val`.
* `PaperLib.InformationTheory.Coding.IsTraceBent`: bentness predicate for `f : E → ZMod 2`.
* `PaperLib.InformationTheory.Coding.traceDualEquiv`: the `ZMod 2`-linear isomorphism
  `E ≃ₗ[ZMod 2] Module.Dual (ZMod 2) E` induced by the nondegenerate trace pairing.
* `PaperLib.InformationTheory.Coding.IsTraceSemibent`: semibentness predicate for
  `f : E → ZMod 2`.
* `PaperLib.InformationTheory.Coding.vectorialWalsh`: the vectorial Walsh transform
  `∑ x : E, (-1)^(Tr(a * g x + b * x)).val` of `g : E → E`.
* `PaperLib.InformationTheory.Coding.IsAlmostBent`: almost-bent predicate for `g : E → E`.

## Main results

* `PaperLib.InformationTheory.Coding.sum_trace_sign_eq`,
  `PaperLib.InformationTheory.Coding.traceWalsh_zero`,
  `PaperLib.InformationTheory.Coding.sum_traceWalsh_mul_sign`,
  `PaperLib.InformationTheory.Coding.sum_traceWalsh_eq`,
  `PaperLib.InformationTheory.Coding.sum_traceWalsh_sq_eq`,
  `PaperLib.InformationTheory.Coding.four_mul_hammingNorm_definingSetCodeword_onePreimage`,
  `PaperLib.InformationTheory.Coding.injective_definingSetCodeword_onePreimage_iff`.
* `PaperLib.InformationTheory.Coding.sum_traceWalsh_sq_mul_sign_of_ne_zero`,
  `PaperLib.InformationTheory.Coding.isTraceBent_iff_isDifferenceSet_onePreimage`,
  `PaperLib.InformationTheory.Coding.traceWalsh_quadraticForm_eq`,
  `PaperLib.InformationTheory.Coding.card_traceWalsh_quadraticForm_eq_zero`,
  `PaperLib.InformationTheory.Coding.card_traceWalsh_quadraticForm_eq_pos`,
  `PaperLib.InformationTheory.Coding.card_traceWalsh_quadraticForm_eq_neg`.
* `PaperLib.InformationTheory.Coding.card_onePreimage_of_isTraceSemibent`,
  `PaperLib.InformationTheory.Coding.card_traceWalsh_of_isTraceSemibent`,
  `PaperLib.InformationTheory.Coding.vectorialWalsh_eq_traceWalsh`,
  `PaperLib.InformationTheory.Coding.isAlmostBent_iff_forall_isTraceSemibent`,
  `PaperLib.InformationTheory.Coding.card_onePreimage_trace_of_isAlmostBent`.

## References

* O. S. Rothaus, *On "bent" functions*, J. Combin. Theory Ser. A 20 (1976), 300–305,
  DOI `10.1016/0097-3165(76)90024-8`.
* P. Charpin, E. Pasalic, and C. Tavernier, *On Bent and Semi-Bent Quadratic Boolean Functions*,
  IEEE Trans. Inform. Theory 51(12) (2005), 4286–4298, DOI `10.1109/tit.2005.858929`.
* C. Ding, *Codes from Difference Sets*, World Scientific, 2014, DOI `10.1142/9283`.
* C. Carlet, *Boolean Functions for Cryptography and Coding Theory*, Cambridge University Press,
  2021, DOI `10.1017/9781108606806`.

## Tags

Boolean function, Walsh transform, bent function, semibent function, almost bent function,
difference set, Rothaus theorem, Wiener–Khinchin, trace code, finite fields, coding theory
-/

public section

namespace PaperLib.InformationTheory.Coding

open Finset

section HelpersAndDefs

private theorem zmod_two_sign_add (a b : ZMod 2) :
    (-1 : ℤ) ^ (a + b).val = (-1 : ℤ) ^ a.val * (-1 : ℤ) ^ b.val := by
  revert a b
  decide

private theorem zmod_two_add_self (a : ZMod 2) : a + a = 0 := by
  revert a
  decide

private theorem field_char_two_add_self {E : Type*} [Field E] [Algebra (ZMod 2) E] (x : E) :
    x + x = 0 := by
  rw [← two_smul (ZMod 2) x]
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_smul]

private theorem field_char_two_sub_eq_add {E : Type*} [Field E] [Algebra (ZMod 2) E] (x y : E) :
    x - y = x + y := by
  have hy : y + y = 0 := field_char_two_add_self y
  have hneg : -y = y := neg_eq_iff_add_eq_zero.mpr hy
  rw [sub_eq_add_neg, hneg]

private theorem sum_ite_eq_single_univ {E : Type*} [Fintype E] [DecidableEq E] (u : E)
    (g : E → ℤ) :
    (∑ v : E, if v = u then g v else 0) = g u := by
  rw [← Finset.insert_erase (Finset.mem_univ u), Finset.sum_insert (Finset.notMem_erase u _)]
  simp only [↓reduceIte]
  rw [Finset.sum_eq_zero (fun v hv ↦ by simp [Finset.ne_of_mem_erase hv]), add_zero]

/-- The `1`-preimage support `{x : E | f x = 1}` of a Boolean function `f : E → ZMod 2`. -/
def onePreimage {E : Type*} [Fintype E] (f : E → ZMod 2) : Finset E :=
  Finset.univ.filter fun x ↦ f x = 1

/-- Definitional unfolding of `PaperLib.InformationTheory.Coding.onePreimage`. -/
theorem onePreimage_def {E : Type*} [Fintype E] (f : E → ZMod 2) :
    onePreimage f = Finset.univ.filter fun x ↦ f x = 1 := by
  rfl

/-- Membership in `PaperLib.InformationTheory.Coding.onePreimage f`. -/
@[simp, grind =]
theorem mem_onePreimage {E : Type*} [Fintype E] {f : E → ZMod 2} {x : E} :
    x ∈ onePreimage f ↔ f x = 1 := by
  simp [onePreimage_def]

/-- A Boolean function `f : E → ZMod 2` is trace-linear if `f x = Tr(a * x)` for some `a : E`. -/
def IsLinearTraceBool {E : Type*} [Field E] [Algebra (ZMod 2) E] (f : E → ZMod 2) : Prop :=
  ∃ a : E, ∀ x : E, f x = Algebra.trace (ZMod 2) E (a * x)

/-- Characterization of `PaperLib.InformationTheory.Coding.IsLinearTraceBool`. -/
theorem isLinearTraceBool_iff {E : Type*} [Field E] [Algebra (ZMod 2) E] {f : E → ZMod 2} :
    IsLinearTraceBool f ↔ ∃ a : E, ∀ x : E, f x = Algebra.trace (ZMod 2) E (a * x) := by
  rfl

/-- A Boolean function `f : E → ZMod 2` is trace-affine if `f x = Tr(a * x) + c` for some
`a : E` and `c : ZMod 2`. -/
def IsAffineTraceBool {E : Type*} [Field E] [Algebra (ZMod 2) E] (f : E → ZMod 2) : Prop :=
  ∃ a : E, ∃ c : ZMod 2, ∀ x : E, f x = Algebra.trace (ZMod 2) E (a * x) + c

/-- Characterization of `PaperLib.InformationTheory.Coding.IsAffineTraceBool`. -/
theorem isAffineTraceBool_iff {E : Type*} [Field E] [Algebra (ZMod 2) E] {f : E → ZMod 2} :
    IsAffineTraceBool f ↔
      ∃ a : E, ∃ c : ZMod 2, ∀ x : E, f x = Algebra.trace (ZMod 2) E (a * x) + c := by
  rfl

/-- Every trace-linear Boolean function is trace-affine. -/
theorem IsLinearTraceBool.isAffineTraceBool {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {f : E → ZMod 2} (hf : IsLinearTraceBool f) :
    IsAffineTraceBool f := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a, 0, fun x ↦ by simp [ha x]⟩

end HelpersAndDefs

section BasicWalsh

variable {E : Type*} [Field E] [Fintype E] [Algebra (ZMod 2) E]

/-- Trace-coordinate Walsh transform `∑_{x : E} (-1)^(f x + Tr_{E/𝔽₂}(w * x)).val`. -/
noncomputable def traceWalsh (f : E → ZMod 2) (w : E) : ℤ :=
  ∑ x : E, (-1 : ℤ) ^ (f x + Algebra.trace (ZMod 2) E (w * x)).val

/-- Definitional unfolding of `PaperLib.InformationTheory.Coding.traceWalsh`. -/
theorem traceWalsh_def (f : E → ZMod 2) (w : E) :
    traceWalsh f w = ∑ x : E, (-1 : ℤ) ^ (f x + Algebra.trace (ZMod 2) E (w * x)).val := by
  rfl

/-- Character orthogonality for the absolute trace to `ZMod 2`:
`∑_{w : E} (-1)^(Tr(w * x)) = if x = 0 then |E| else 0`. -/
theorem sum_trace_sign_eq [DecidableEq E] (x : E) :
    ∑ w : E, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) E (w * x)).val =
      if x = 0 then (Fintype.card E : ℤ) else 0 := by
  split_ifs with hx
  · subst hx
    simp
  · have hnd := traceForm_nondegenerate (ZMod 2) E
    have hnot : ¬ ∀ w : E, Algebra.traceForm (ZMod 2) E x w = 0 := fun hall ↦ hx (hnd.1 x hall)
    push Not at hnot
    obtain ⟨w₀, hw₀⟩ := hnot
    have hw₀1 : Algebra.trace (ZMod 2) E (w₀ * x) = 1 := by
      have hne : Algebra.trace (ZMod 2) E (w₀ * x) ≠ 0 := by
        simpa [Algebra.traceForm_apply, mul_comm] using hw₀
      have hlt := ZMod.val_lt (Algebra.trace (ZMod 2) E (w₀ * x))
      have heq := (ZMod.natCast_zmod_val (Algebra.trace (ZMod 2) E (w₀ * x))).symm
      interval_cases _hval : (Algebra.trace (ZMod 2) E (w₀ * x)).val
      · exfalso; exact hne (by rw [heq, Nat.cast_zero])
      · rw [heq, Nat.cast_one]
    have hshift : ∑ w : E, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) E (w * x)).val =
        -(∑ w : E, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) E (w * x)).val) := by
      conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight w₀)]
      have hstep : ∀ w : E,
          (-1 : ℤ) ^ (Algebra.trace (ZMod 2) E ((w + w₀) * x)).val =
            -((-1 : ℤ) ^ (Algebra.trace (ZMod 2) E (w * x)).val) := fun w ↦ by
        have hv1 : (1 : ZMod 2).val = 1 := rfl
        rw [add_mul, map_add, zmod_two_sign_add, hw₀1, hv1]
        ring
      simp_rw [Equiv.coe_addRight, hstep, Finset.sum_neg_distrib]
    linarith

/-- Evaluation of `traceWalsh f 0` in terms of `#(onePreimage f)`:
`traceWalsh f 0 = |E| - 2 * #(onePreimage f)`. -/
theorem traceWalsh_zero (f : E → ZMod 2) :
    traceWalsh f 0 = (Fintype.card E : ℤ) - 2 * (#(onePreimage f) : ℤ) := by
  rw [traceWalsh_def]
  have h1 : (Fintype.card E : ℤ) = ∑ _x : E, (1 : ℤ) := by simp
  have h2 : (#(onePreimage f) : ℤ) = ∑ x : E, if f x = 1 then (1 : ℤ) else 0 := by
    rw [onePreimage_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : f x = 1 <;> simp [hx]
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [zero_mul, map_zero, add_zero]
  generalize f x = a
  revert a
  decide

/-- **Fourier inversion** for `traceWalsh`:
`∑_{w : E} traceWalsh f w * (-1)^(Tr(w * x)) = |E| * (-1)^(f x)`. -/
theorem sum_traceWalsh_mul_sign (f : E → ZMod 2) (x : E) :
    ∑ w : E, traceWalsh f w * (-1 : ℤ) ^ (Algebra.trace (ZMod 2) E (w * x)).val =
      (Fintype.card E : ℤ) * (-1 : ℤ) ^ (f x).val := by
  classical
  simp_rw [traceWalsh_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ y : E,
      ∑ w : E, (-1 : ℤ) ^ (f y + Algebra.trace (ZMod 2) E (w * y)).val *
        (-1 : ℤ) ^ (Algebra.trace (ZMod 2) E (w * x)).val =
          if y = x then (-1 : ℤ) ^ (f y).val * (Fintype.card E : ℤ) else 0 := by
    intro y
    have hrew : ∀ w : E,
        (-1 : ℤ) ^ (f y + Algebra.trace (ZMod 2) E (w * y)).val *
          (-1 : ℤ) ^ (Algebra.trace (ZMod 2) E (w * x)).val =
            (-1 : ℤ) ^ (f y).val *
              (-1 : ℤ) ^ (Algebra.trace (ZMod 2) E (w * (y - x))).val := by
      intro w
      rw [field_char_two_sub_eq_add y x, mul_add, map_add, zmod_two_sign_add (f y),
        zmod_two_sign_add (Algebra.trace (ZMod 2) E (w * y))]
      ring
    simp_rw [hrew, ← Finset.mul_sum, sum_trace_sign_eq, sub_eq_zero]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun y _ ↦ hinner y, sum_ite_eq_single_univ, mul_comm]

/-- Sum of all Walsh coefficients (`x = 0`): `∑_{w : E} traceWalsh f w = |E| * (-1)^(f 0)`. -/
theorem sum_traceWalsh_eq (f : E → ZMod 2) :
    ∑ w : E, traceWalsh f w = (Fintype.card E : ℤ) * (-1 : ℤ) ^ (f 0).val := by
  simpa using sum_traceWalsh_mul_sign f 0

/-- **Parseval's identity** for `traceWalsh`: `∑_{w : E} (traceWalsh f w)^2 = |E|^2`. -/
theorem sum_traceWalsh_sq_eq (f : E → ZMod 2) :
    ∑ w : E, traceWalsh f w ^ 2 = (Fintype.card E : ℤ) ^ 2 := by
  classical
  simp_rw [sq, traceWalsh_def, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ x : E,
      ∑ w : E, ∑ y : E,
        (-1 : ℤ) ^ (f x + Algebra.trace (ZMod 2) E (w * x)).val *
          (-1 : ℤ) ^ (f y + Algebra.trace (ZMod 2) E (w * y)).val =
            (Fintype.card E : ℤ) := by
    intro x
    rw [Finset.sum_comm]
    have hterm : ∀ y : E,
        ∑ w : E,
          (-1 : ℤ) ^ (f x + Algebra.trace (ZMod 2) E (w * x)).val *
            (-1 : ℤ) ^ (f y + Algebra.trace (ZMod 2) E (w * y)).val =
              if y = x then (-1 : ℤ) ^ (f x + f y).val * (Fintype.card E : ℤ) else 0 := by
      intro y
      have hrew : ∀ w : E,
          (-1 : ℤ) ^ (f x + Algebra.trace (ZMod 2) E (w * x)).val *
            (-1 : ℤ) ^ (f y + Algebra.trace (ZMod 2) E (w * y)).val =
              (-1 : ℤ) ^ (f x + f y).val *
                (-1 : ℤ) ^ (Algebra.trace (ZMod 2) E (w * (y - x))).val := by
        intro w
        rw [field_char_two_sub_eq_add y x, mul_add, map_add, zmod_two_sign_add (f x),
          zmod_two_sign_add (f y), zmod_two_sign_add (f x) (f y),
          zmod_two_sign_add (Algebra.trace (ZMod 2) E (w * y))]
        ring
      simp_rw [hrew, ← Finset.mul_sum, sum_trace_sign_eq, sub_eq_zero]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun y _ ↦ hterm y, sum_ite_eq_single_univ]
    have hv0 : (0 : ZMod 2).val = 0 := rfl
    rw [zmod_two_add_self (f x), hv0, pow_zero, one_mul]
  rw [Finset.sum_congr rfl fun x _ ↦ hinner x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Universal preimage trace-codeword weight identity**: for every `f : E → ZMod 2` and every
`w ≠ 0` in `E`, `4 * wt(c_w) = 2 * #(onePreimage f) + traceWalsh f w`. -/
theorem four_mul_hammingNorm_definingSetCodeword_onePreimage (f : E → ZMod 2) {w : E}
    (hw : w ≠ 0) :
    4 * (hammingNorm (definingSetCodeword (ZMod 2) (onePreimage f) w) : ℤ) =
      2 * (#(onePreimage f) : ℤ) + traceWalsh f w := by
  classical
  have hwt := two_mul_hammingNorm_definingSetCodeword_zmod_two (onePreimage f) w
  have horth : ∑ x : E, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) E (w * x)).val = 0 := by
    have hs := sum_trace_sign_eq w
    have hcomm : ∀ x : E, x * w = w * x := fun x ↦ mul_comm x w
    simp_rw [hcomm] at hs
    simpa [hw] using hs
  have hwalsh : traceWalsh f w =
      (∑ x : E, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) E (w * x)).val) -
        2 * ∑ x ∈ onePreimage f, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) E (w * x)).val := by
    rw [traceWalsh_def, onePreimage_def, Finset.sum_filter, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [zmod_two_sign_add]
    have hall : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    have ha : f x = 0 ∨ f x = 1 := hall (f x)
    rcases ha with h0 | h1
    · have hv0 : (0 : ZMod 2).val = 0 := rfl
      have h01 : (0 : ZMod 2) ≠ 1 := by decide
      simp only [h0, hv0, h01, ↓reduceIte]; ring
    · have hv1 : (1 : ZMod 2).val = 1 := rfl
      simp only [h1, hv1, ↓reduceIte]; ring
  rw [horth, zero_sub] at hwalsh
  linarith

/-- Exact injectivity characterization for `definingSetCodeword (ZMod 2) (onePreimage f)`:
the preimage trace code has full dimension `finrank (ZMod 2) E` iff `2 * n_f + traceWalsh f w ≠ 0`
for every `w ≠ 0`. -/
theorem injective_definingSetCodeword_onePreimage_iff (f : E → ZMod 2) :
    Function.Injective (definingSetCodeword (ZMod 2) (onePreimage f)) ↔
      ∀ w : E, w ≠ 0 → 2 * (#(onePreimage f) : ℤ) + traceWalsh f w ≠ 0 := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  constructor
  · intro hker w hw h0
    have h4 := four_mul_hammingNorm_definingSetCodeword_onePreimage f hw
    rw [h0] at h4
    have hnorm0 : hammingNorm (definingSetCodeword (ZMod 2) (onePreimage f) w) = 0 := by
      omega
    exact hw (hker w (LinearMap.mem_ker.mpr (hammingNorm_eq_zero.mp hnorm0)))
  · intro hne w hw
    by_contra hw0
    rw [LinearMap.mem_ker] at hw
    have h4 := four_mul_hammingNorm_definingSetCodeword_onePreimage f hw0
    rw [hw, hammingNorm_zero, Nat.cast_zero, mul_zero] at h4
    exact hne w hw0 h4.symm

end BasicWalsh

/-! ### 2. Wiener–Khinchin Autocorrelation, Rothaus Bentness, and Quadratic Spectra -/

section BentAndQuadratic

variable {E : Type*} [Field E] [Fintype E] [Algebra (ZMod 2) E]

/-- A Boolean function `f : E → ZMod 2` is bent if `finrank (ZMod 2) E = 2 * k` and
`traceWalsh f w = ± 2^k` for every `w : E`. -/
def IsTraceBent (f : E → ZMod 2) : Prop :=
  ∃ k : ℕ, Module.finrank (ZMod 2) E = 2 * k ∧
    ∀ w : E, traceWalsh f w = (2 : ℤ) ^ k ∨ traceWalsh f w = -((2 : ℤ) ^ k)

/-- Characterization of `PaperLib.InformationTheory.Coding.IsTraceBent`. -/
theorem isTraceBent_iff {f : E → ZMod 2} :
    IsTraceBent f ↔ ∃ k : ℕ, Module.finrank (ZMod 2) E = 2 * k ∧
      ∀ w : E, traceWalsh f w = (2 : ℤ) ^ k ∨ traceWalsh f w = -((2 : ℤ) ^ k) := by
  rfl

/-- **Wiener–Khinchin difference-counting identity** on `(E, +)`: for every `d : E`,
`∑_{w : E} (traceWalsh f w)^2 * (-1)^(Tr(w * d)) = |E| * (|E| - 4 * n_f + 4 * Δ_{D_f}(d))`. -/
theorem sum_traceWalsh_sq_mul_sign_of_ne_zero [DecidableEq E] (f : E → ZMod 2) {d : E} :
    ∑ w : E, traceWalsh f w ^ 2 * (-1 : ℤ) ^ (Algebra.trace (ZMod 2) E (w * d)).val =
      (Fintype.card E : ℤ) * ((Fintype.card E : ℤ) - 4 * (#(onePreimage f) : ℤ) +
        4 * (#(((onePreimage f) ×ˢ (onePreimage f)).filter fun p ↦ p.1 - p.2 = d) : ℤ)) := by
  simp_rw [sq, traceWalsh_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hstep1 : ∀ x : E,
      ∑ w : E, ∑ y : E,
        (-1 : ℤ) ^ (f x + Algebra.trace (ZMod 2) E (w * x)).val *
          (-1 : ℤ) ^ (f y + Algebra.trace (ZMod 2) E (w * y)).val *
          (-1 : ℤ) ^ (Algebra.trace (ZMod 2) E (w * d)).val =
        (Fintype.card E : ℤ) * (-1 : ℤ) ^ (f x + f (x - d)).val := by
    intro x
    rw [Finset.sum_comm]
    have hterm : ∀ y : E,
        ∑ w : E,
          (-1 : ℤ) ^ (f x + Algebra.trace (ZMod 2) E (w * x)).val *
            (-1 : ℤ) ^ (f y + Algebra.trace (ZMod 2) E (w * y)).val *
            (-1 : ℤ) ^ (Algebra.trace (ZMod 2) E (w * d)).val =
          if y = x - d then (-1 : ℤ) ^ (f x + f y).val * (Fintype.card E : ℤ) else 0 := by
      intro y
      have hrew : ∀ w : E,
          (-1 : ℤ) ^ (f x + Algebra.trace (ZMod 2) E (w * x)).val *
            (-1 : ℤ) ^ (f y + Algebra.trace (ZMod 2) E (w * y)).val *
            (-1 : ℤ) ^ (Algebra.trace (ZMod 2) E (w * d)).val =
          (-1 : ℤ) ^ (f x + f y).val *
            (-1 : ℤ) ^ (Algebra.trace (ZMod 2) E (w * (x + y + d))).val := by
        intro w
        rw [mul_add, mul_add, map_add, map_add, zmod_two_sign_add (f x), zmod_two_sign_add (f y),
          zmod_two_sign_add (f x) (f y), zmod_two_sign_add _ (Algebra.trace (ZMod 2) E (w * d)),
          zmod_two_sign_add (Algebra.trace (ZMod 2) E (w * x))]
        ring
      have heq_yd : (x + y + d = 0) ↔ y = x - d := by
        rw [field_char_two_sub_eq_add x d]
        constructor <;> intro h
        · calc y = y + (x + x) + (d + d) := by
                rw [field_char_two_add_self x, field_char_two_add_self d]; abel
            _ = (x + y + d) + (x + d) := by abel
            _ = x + d := by rw [h, zero_add]
        · subst h
          calc x + (x + d) + d = (x + x) + (d + d) := by abel
            _ = 0 := by rw [field_char_two_add_self x, field_char_two_add_self d, add_zero]
      simp_rw [hrew, ← Finset.mul_sum, sum_trace_sign_eq, heq_yd]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun y _ ↦ hterm y, sum_ite_eq_single_univ, mul_comm]
  rw [Finset.sum_congr rfl fun x _ ↦ hstep1 x, ← Finset.mul_sum]
  congr 1
  have hind : ∀ a b : ZMod 2,
      (-1 : ℤ) ^ (a + b).val =
        1 - 2 * (if a = 1 then (1 : ℤ) else 0) - 2 * (if b = 1 then (1 : ℤ) else 0) +
          4 * (if a = 1 ∧ b = 1 then (1 : ℤ) else 0) := by
    decide
  simp_rw [hind (f _) (f _)]
  have hs1 : (∑ _x : E, (1 : ℤ)) = Fintype.card E := by simp
  have hs2 : (∑ x : E, if f x = 1 then (1 : ℤ) else 0) = #(onePreimage f) := by
    rw [onePreimage_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : f x = 1 <;> simp [hx]
  have hs3 : (∑ x : E, if f (x - d) = 1 then (1 : ℤ) else 0) = #(onePreimage f) := by
    rw [← hs2]
    exact Equiv.sum_comp (Equiv.subRight d) (fun y ↦ if f y = 1 then (1 : ℤ) else 0)
  have hs4 : (∑ x : E, if f x = 1 ∧ f (x - d) = 1 then (1 : ℤ) else 0) =
      #(((onePreimage f) ×ˢ (onePreimage f)).filter fun p ↦ p.1 - p.2 = d) := by
    have hbij : #(((onePreimage f) ×ˢ (onePreimage f)).filter fun p ↦ p.1 - p.2 = d) =
        #(Finset.univ.filter fun x : E ↦ f x = 1 ∧ f (x - d) = 1) := by
      refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
      · intro ⟨x, y⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product, mem_onePreimage, Finset.mem_univ,
          true_and] at hp ⊢
        have hy : y = x - d := by linear_combination -hp.2
        exact ⟨hp.1.1, hy ▸ hp.1.2⟩
      · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ h12
        dsimp at h12
        subst h12
        simp only [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
        ext1
        · rfl
        · linear_combination hp₂.2 - hp₁.2
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        refine ⟨(x, x - d), ?_, rfl⟩
        simp [hx.1, hx.2]
    rw [hbij, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : f x = 1 ∧ f (x - d) = 1 <;> simp [hx]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hs1, hs2, hs3, hs4]
  ring

/-- **Rothaus's theorem**: for `finrank (ZMod 2) E = 2 * k` with `1 ≤ k`, `f : E → ZMod 2` is bent
if and only if `onePreimage f` is a Menon–Hadamard `(2^(2k), 2^(2k - 1) ± 2^(k - 1),
2^(2k - 2) ± 2^(k - 1))`-difference set in `(E, +)`. -/
theorem isTraceBent_iff_isDifferenceSet_onePreimage [DecidableEq E] {f : E → ZMod 2} {k : ℕ}
    (hk : 1 ≤ k) (hdim : Module.finrank (ZMod 2) E = 2 * k) :
    IsTraceBent f ↔
      (onePreimage f).IsDifferenceSet (2 ^ (2 * k))
          (2 ^ (2 * k - 1) + 2 ^ (k - 1)) (2 ^ (2 * k - 2) + 2 ^ (k - 1)) ∨
        (onePreimage f).IsDifferenceSet (2 ^ (2 * k))
          (2 ^ (2 * k - 1) - 2 ^ (k - 1)) (2 ^ (2 * k - 2) - 2 ^ (k - 1)) := by
  have hcard : Fintype.card E = 2 ^ (2 * k) := by
    have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := E)
    rwa [ZMod.card, hdim] at hc
  have h2k_split : (2 : ℤ) ^ (2 * k) = 2 * (2 : ℤ) ^ (2 * k - 1) := by
    conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ']
  have h2k2_split : (2 : ℤ) ^ (2 * k - 1) = 2 * (2 : ℤ) ^ (2 * k - 2) := by
    conv_lhs => rw [show 2 * k - 1 = (2 * k - 2) + 1 by omega, pow_succ']
  have hk_split : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hle1 : 2 ^ (k - 1) ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hle2 : 2 ^ (k - 1) ≤ 2 ^ (2 * k - 2) := Nat.pow_le_pow_right (by omega) (by omega)
  constructor
  · rintro ⟨k', hk', hbent⟩
    have hkk : k' = k := by omega
    subst k'
    have hsq_all : ∀ w : E, traceWalsh f w ^ 2 = (2 : ℤ) ^ (2 * k) := fun w ↦ by
      rcases hbent w with hw | hw
      · rw [hw, ← pow_mul, mul_comm]
      · rw [hw, neg_sq, ← pow_mul, mul_comm]
    have hdiff_eq : ∀ d : E, d ≠ 0 →
        4 * (#(((onePreimage f) ×ˢ (onePreimage f)).filter fun p ↦ p.1 - p.2 = d) : ℤ) =
          4 * (#(onePreimage f) : ℤ) - (2 : ℤ) ^ (2 * k) := by
      intro d hd
      have hwk := sum_traceWalsh_sq_mul_sign_of_ne_zero f (d := d)
      simp_rw [hsq_all, ← Finset.mul_sum, sum_trace_sign_eq] at hwk
      simp only [hd, ↓reduceIte, mul_zero] at hwk
      rw [hcard, Nat.cast_pow, Nat.cast_ofNat] at hwk
      have hpos : (2 : ℤ) ^ (2 * k) ≠ 0 := by positivity
      have h0 := (mul_eq_zero.mp hwk.symm).resolve_left hpos
      linarith
    have hw0 := traceWalsh_zero f
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat] at hw0
    rcases hbent 0 with h0p | h0m
    · right
      rw [Finset.isDifferenceSet_iff]
      have hnf : (#(onePreimage f) : ℤ) = (2 : ℤ) ^ (2 * k - 1) - (2 : ℤ) ^ (k - 1) := by
        linarith
      refine ⟨hcard, by zify [hle1]; exact hnf, fun d hd ↦ ?_⟩
      have hd4 := hdiff_eq d hd
      have hlam : (#(((onePreimage f) ×ˢ (onePreimage f)).filter fun p ↦ p.1 - p.2 = d) : ℤ) =
          (2 : ℤ) ^ (2 * k - 2) - (2 : ℤ) ^ (k - 1) := by linarith
      zify [hle2]
      exact hlam
    · left
      rw [Finset.isDifferenceSet_iff]
      have hnf : (#(onePreimage f) : ℤ) = (2 : ℤ) ^ (2 * k - 1) + (2 : ℤ) ^ (k - 1) := by
        linarith
      refine ⟨hcard, by zify; exact hnf, fun d hd ↦ ?_⟩
      have hd4 := hdiff_eq d hd
      have hlam : (#(((onePreimage f) ×ˢ (onePreimage f)).filter fun p ↦ p.1 - p.2 = d) : ℤ) =
          (2 : ℤ) ^ (2 * k - 2) + (2 : ℤ) ^ (k - 1) := by linarith
      zify
      exact hlam
  · intro hds
    refine ⟨k, hdim, fun w₀ ↦ ?_⟩
    have hwk_zero : ∀ d : E, d ≠ 0 →
        ∑ w : E, traceWalsh f w ^ 2 * (-1 : ℤ) ^ (Algebra.trace (ZMod 2) E (w * d)).val = 0 := by
      intro d hd
      rw [sum_traceWalsh_sq_mul_sign_of_ne_zero f (d := d), hcard, Nat.cast_pow, Nat.cast_ofNat]
      rcases hds with hds_p | hds_m
      · rw [Finset.isDifferenceSet_iff] at hds_p
        obtain ⟨_, hnf, hlam⟩ := hds_p
        rw [hnf, hlam d hd]
        push_cast
        exact mul_eq_zero.mpr (.inr (by linarith))
      · rw [Finset.isDifferenceSet_iff] at hds_m
        obtain ⟨_, hnf, hlam⟩ := hds_m
        rw [hnf, hlam d hd]
        push_cast [hle1, hle2]
        exact mul_eq_zero.mpr (.inr (by linarith))
    have hinv : (Fintype.card E : ℤ) * traceWalsh f w₀ ^ 2 =
        ∑ d : E, (∑ w : E, traceWalsh f w ^ 2 *
          (-1 : ℤ) ^ (Algebra.trace (ZMod 2) E (w * d)).val) *
          (-1 : ℤ) ^ (Algebra.trace (ZMod 2) E (w₀ * d)).val := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hterm : ∀ w : E,
          ∑ d : E, traceWalsh f w ^ 2 * (-1 : ℤ) ^ (Algebra.trace (ZMod 2) E (w * d)).val *
            (-1 : ℤ) ^ (Algebra.trace (ZMod 2) E (w₀ * d)).val =
          if w = w₀ then traceWalsh f w ^ 2 * (Fintype.card E : ℤ) else 0 := by
        intro w
        have hrew : ∀ d : E,
            traceWalsh f w ^ 2 * (-1 : ℤ) ^ (Algebra.trace (ZMod 2) E (w * d)).val *
              (-1 : ℤ) ^ (Algebra.trace (ZMod 2) E (w₀ * d)).val =
            traceWalsh f w ^ 2 *
              (-1 : ℤ) ^ (Algebra.trace (ZMod 2) E (d * (w - w₀))).val := by
          intro d
          rw [field_char_two_sub_eq_add w w₀, mul_add, mul_comm d w, mul_comm d w₀, map_add,
            zmod_two_sign_add]
          ring
        simp_rw [hrew, ← Finset.mul_sum, sum_trace_sign_eq, sub_eq_zero]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl fun w _ ↦ hterm w, sum_ite_eq_single_univ, mul_comm]
    have hsplit_d : ∀ G : E → ℤ, ∑ d : E, G d = G 0 + ∑ d ∈ Finset.univ.erase (0 : E), G d :=
      fun G ↦ by
        conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ (0 : E))]
        rw [Finset.sum_insert (Finset.notMem_erase _ _)]
    rw [hsplit_d] at hinv
    have herase0 : ∑ d ∈ Finset.univ.erase (0 : E),
        (∑ w : E, traceWalsh f w ^ 2 * (-1 : ℤ) ^ (Algebra.trace (ZMod 2) E (w * d)).val) *
          (-1 : ℤ) ^ (Algebra.trace (ZMod 2) E (w₀ * d)).val = 0 :=
      Finset.sum_eq_zero fun d hd ↦ by rw [hwk_zero d (Finset.ne_of_mem_erase hd), zero_mul]
    rw [herase0, add_zero] at hinv
    have hv0 : (0 : ZMod 2).val = 0 := rfl
    simp only [mul_zero, map_zero, hv0, pow_zero, mul_one, sum_traceWalsh_sq_eq] at hinv
    have hq_ne : (Fintype.card E : ℤ) ≠ 0 := by positivity
    have hsq_eq : traceWalsh f w₀ ^ 2 = ((2 : ℤ) ^ k) ^ 2 := by
      have h1 : (Fintype.card E : ℤ) * traceWalsh f w₀ ^ 2 =
          (Fintype.card E : ℤ) * (Fintype.card E : ℤ) := by linarith
      have h2 := mul_left_cancel₀ hq_ne h1
      rw [h2, hcard, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq

/-- Linear isomorphism `E ≃ₗ[ZMod 2] Module.Dual (ZMod 2) E` induced by the nondegenerate
trace pairing `w ↦ (x ↦ Tr_{E/𝔽₂}(w * x))`. -/
noncomputable def traceDualEquiv : E ≃ₗ[ZMod 2] Module.Dual (ZMod 2) E :=
  have hinj : Function.Injective (Algebra.traceForm (ZMod 2) E) := fun x₁ x₂ h ↦
    sub_eq_zero.mp ((traceForm_nondegenerate (ZMod 2) E).1 (x₁ - x₂) fun y ↦ by
      rw [map_sub, LinearMap.sub_apply, LinearMap.congr_fun h y, sub_self])
  LinearEquiv.ofBijective (Algebra.traceForm (ZMod 2) E)
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hinj⟩

/-- Pointwise evaluation of `PaperLib.InformationTheory.Coding.traceDualEquiv`. -/
@[simp, grind =]
theorem traceDualEquiv_apply (w x : E) :
    traceDualEquiv w x = Algebra.trace (ZMod 2) E (w * x) := by
  rfl

/-- Bridge between `PaperLib.InformationTheory.Coding.traceWalsh` and
`PaperLib.InformationTheory.Coding.quadWalsh` via `traceDualEquiv`. -/
theorem traceWalsh_quadraticForm_eq (Q : QuadraticForm (ZMod 2) E) (w : E) :
    traceWalsh (fun x ↦ Q x) w = quadWalsh Q (traceDualEquiv w) := by
  rw [traceWalsh_def, quadWalsh_def]
  rfl

/-- **Quadratic Boolean Walsh-zero multiplicity**:
`#{w : E | traceWalsh Q w = 0} = 2^m - 2^(2k)` when `polarRank Q = 2 * k`. -/
theorem card_traceWalsh_quadraticForm_eq_zero (Q : QuadraticForm (ZMod 2) E) {k : ℕ}
    (heven : polarRank Q = 2 * k) :
    #{w : E | traceWalsh (fun x ↦ Q x) w = 0} =
      2 ^ Module.finrank (ZMod 2) E - 2 ^ (2 * k) := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    ← natCard_quadWalsh_eq_zero Q heven]
  refine Nat.card_congr (Equiv.subtypeEquiv traceDualEquiv.toEquiv fun w ↦ ?_)
  change traceWalsh (fun x ↦ Q x) w = 0 ↔ quadWalsh Q (traceDualEquiv w) = 0
  rw [traceWalsh_quadraticForm_eq]

/-- **Quadratic Boolean positive-Walsh multiplicity**:
`#{w : E | traceWalsh Q w = 2^(m - k)} = 2^(2k - 1) + 2^(k - 1)` when `polarRank Q = 2 * k`
and `1 ≤ k`. -/
theorem card_traceWalsh_quadraticForm_eq_pos (Q : QuadraticForm (ZMod 2) E) {k : ℕ}
    (hk : 1 ≤ k) (heven : polarRank Q = 2 * k) :
    #{w : E | traceWalsh (fun x ↦ Q x) w = (2 : ℤ) ^ (Module.finrank (ZMod 2) E - k)} =
      2 ^ (2 * k - 1) + 2 ^ (k - 1) := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    ← natCard_quadWalsh_eq_pos Q hk heven]
  refine Nat.card_congr (Equiv.subtypeEquiv traceDualEquiv.toEquiv fun w ↦ ?_)
  change traceWalsh (fun x ↦ Q x) w = _ ↔ quadWalsh Q (traceDualEquiv w) = _
  rw [traceWalsh_quadraticForm_eq]

/-- **Quadratic Boolean negative-Walsh multiplicity**:
`#{w : E | traceWalsh Q w = -2^(m - k)} = 2^(2k - 1) - 2^(k - 1)` when `polarRank Q = 2 * k`
and `1 ≤ k`. -/
theorem card_traceWalsh_quadraticForm_eq_neg (Q : QuadraticForm (ZMod 2) E) {k : ℕ}
    (hk : 1 ≤ k) (heven : polarRank Q = 2 * k) :
    #{w : E | traceWalsh (fun x ↦ Q x) w = -((2 : ℤ) ^ (Module.finrank (ZMod 2) E - k))} =
      2 ^ (2 * k - 1) - 2 ^ (k - 1) := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    ← natCard_quadWalsh_eq_neg Q hk heven]
  refine Nat.card_congr (Equiv.subtypeEquiv traceDualEquiv.toEquiv fun w ↦ ?_)
  change traceWalsh (fun x ↦ Q x) w = _ ↔ quadWalsh Q (traceDualEquiv w) = _
  rw [traceWalsh_quadraticForm_eq]

end BentAndQuadratic

/-! ### 3. Semibent and Almost Bent Functions -/

section SemibentAndAlmostBent

variable {E : Type*} [Field E] [Fintype E] [Algebra (ZMod 2) E]

/-- A Boolean function `f : E → ZMod 2` is semibent if its Walsh spectrum is contained in
`{0, ± 2^((finrank E + 2) / 2)}`. -/
def IsTraceSemibent (f : E → ZMod 2) : Prop :=
  ∀ w : E, traceWalsh f w = 0 ∨
    traceWalsh f w = (2 : ℤ) ^ ((Module.finrank (ZMod 2) E + 2) / 2) ∨
    traceWalsh f w = -((2 : ℤ) ^ ((Module.finrank (ZMod 2) E + 2) / 2))

/-- Characterization of `PaperLib.InformationTheory.Coding.IsTraceSemibent`. -/
theorem isTraceSemibent_iff {f : E → ZMod 2} :
    IsTraceSemibent f ↔ ∀ w : E, traceWalsh f w = 0 ∨
      traceWalsh f w = (2 : ℤ) ^ ((Module.finrank (ZMod 2) E + 2) / 2) ∨
      traceWalsh f w = -((2 : ℤ) ^ ((Module.finrank (ZMod 2) E + 2) / 2)) := by
  rfl

/-- Support cardinality of a semibent function `f` in dimension `m ≥ 2`:
`#(onePreimage f) ∈ {2^(m - 1), 2^(m - 1) + 2^(s - 1), 2^(m - 1) - 2^(s - 1)}` where
`s = (m + 2) / 2`. -/
theorem card_onePreimage_of_isTraceSemibent {f : E → ZMod 2} (hf : IsTraceSemibent f)
    (hm : 2 ≤ Module.finrank (ZMod 2) E) :
    let m := Module.finrank (ZMod 2) E
    let s := (m + 2) / 2
    #(onePreimage f) = 2 ^ (m - 1) ∨
      #(onePreimage f) = 2 ^ (m - 1) + 2 ^ (s - 1) ∨
      #(onePreimage f) = 2 ^ (m - 1) - 2 ^ (s - 1) := by
  intro m s
  have hcard : Fintype.card E = 2 ^ m := by
    have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := E)
    rwa [ZMod.card] at hc
  have hw0 := traceWalsh_zero f
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat] at hw0
  have hm_split : (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have hs_pos : 1 ≤ s := by dsimp [s]; omega
  have hs_le : s ≤ m := by dsimp [s]; omega
  have hs_split : (2 : ℤ) ^ s = 2 * (2 : ℤ) ^ (s - 1) := by
    conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
  have hle : 2 ^ (s - 1) ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rcases hf 0 with h0 | hp | hneg
  · left
    have h : (#(onePreimage f) : ℤ) = (2 : ℤ) ^ (m - 1) := by
      change traceWalsh f 0 = 0 at h0
      linarith
    zify; exact h
  · right; right
    have h : (#(onePreimage f) : ℤ) = (2 : ℤ) ^ (m - 1) - (2 : ℤ) ^ (s - 1) := by
      change traceWalsh f 0 = (2 : ℤ) ^ s at hp
      linarith
    zify [hle]; exact h
  · right; left
    have h : (#(onePreimage f) : ℤ) = (2 : ℤ) ^ (m - 1) + (2 : ℤ) ^ (s - 1) := by
      change traceWalsh f 0 = -((2 : ℤ) ^ s) at hneg
      linarith
    zify; exact h

/-- Exact Walsh spectrum multiplicities `(N_0, N_+, N_-)` of any semibent function `f` with
`f 0 = 0` in odd dimension `m = 2 * k + 1` (`1 ≤ k`):
`N_0 = 2^(2k)`, `N_+ = 2^(2k - 1) + 2^(k - 1)`, `N_- = 2^(2k - 1) - 2^(k - 1)`. -/
theorem card_traceWalsh_of_isTraceSemibent {f : E → ZMod 2} (hf : IsTraceSemibent f)
    (hf0 : f 0 = 0) {k : ℕ} (hk : 1 ≤ k) (hdim : Module.finrank (ZMod 2) E = 2 * k + 1) :
    #{w : E | traceWalsh f w = 0} = 2 ^ (2 * k) ∧
      #{w : E | traceWalsh f w = (2 : ℤ) ^ (k + 1)} = 2 ^ (2 * k - 1) + 2 ^ (k - 1) ∧
      #{w : E | traceWalsh f w = -((2 : ℤ) ^ (k + 1))} = 2 ^ (2 * k - 1) - 2 ^ (k - 1) := by
  classical
  have hs_eq : (Module.finrank (ZMod 2) E + 2) / 2 = k + 1 := by omega
  let A : ℤ := (2 : ℤ) ^ (k + 1)
  have hA_pos : 0 < A := by positivity
  let S0 := Finset.univ.filter fun w : E ↦ traceWalsh f w = 0
  let Sp := Finset.univ.filter fun w : E ↦ traceWalsh f w = A
  let Sm := Finset.univ.filter fun w : E ↦ traceWalsh f w = -A
  have hdisj0p : Disjoint S0 Sp := Finset.disjoint_left.mpr fun w h0 hp ↦ by
    linarith [(Finset.mem_filter.mp h0).2, (Finset.mem_filter.mp hp).2]
  have hdisj0m : Disjoint S0 Sm := Finset.disjoint_left.mpr fun w h0 hm ↦ by
    linarith [(Finset.mem_filter.mp h0).2, (Finset.mem_filter.mp hm).2]
  have hdisjpm : Disjoint Sp Sm := Finset.disjoint_left.mpr fun w hp hm ↦ by
    linarith [(Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hm).2]
  have hunion : S0 ∪ (Sp ∪ Sm) = Finset.univ := by
    ext w
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      S0, Sp, Sm, A]
    have hfw := hf w
    rwa [hs_eq] at hfw
  have hcard : Fintype.card E = 2 ^ (2 * k + 1) := by
    have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := E)
    rwa [ZMod.card, hdim] at hc
  have hdisj_all : Disjoint S0 (Sp ∪ Sm) := Finset.disjoint_union_right.mpr ⟨hdisj0p, hdisj0m⟩
  have heq0 : (#S0 : ℤ) + (#Sp : ℤ) + (#Sm : ℤ) = (2 : ℤ) ^ (2 * k + 1) := by
    have hc : #(S0 ∪ (Sp ∪ Sm)) = #S0 + (#Sp + #Sm) := by
      rw [Finset.card_union_of_disjoint hdisj_all, Finset.card_union_of_disjoint hdisjpm]
    rw [hunion, Finset.card_univ, hcard] at hc
    zify at hc
    linarith
  have heq1 : A * ((#Sp : ℤ) - (#Sm : ℤ)) = (2 : ℤ) ^ (2 * k + 1) := by
    have hs := sum_traceWalsh_eq f
    have hv0 : (0 : ZMod 2).val = 0 := rfl
    rw [hf0, hv0, pow_zero, mul_one, hcard, Nat.cast_pow, Nat.cast_ofNat,
      ← hunion, Finset.sum_union hdisj_all, Finset.sum_union hdisjpm] at hs
    have hs0 : ∑ w ∈ S0, traceWalsh f w = 0 :=
      Finset.sum_eq_zero fun w hw ↦ (Finset.mem_filter.mp hw).2
    have hsp : ∑ w ∈ Sp, traceWalsh f w = (#Sp : ℤ) * A := by
      rw [Finset.sum_congr rfl fun w hw ↦ (Finset.mem_filter.mp hw).2, Finset.sum_const,
        nsmul_eq_mul]
    have hsm : ∑ w ∈ Sm, traceWalsh f w = (#Sm : ℤ) * (-A) := by
      rw [Finset.sum_congr rfl fun w hw ↦ (Finset.mem_filter.mp hw).2, Finset.sum_const,
        nsmul_eq_mul]
    rw [hs0, hsp, hsm] at hs
    linarith
  have heq2 : A ^ 2 * ((#Sp : ℤ) + (#Sm : ℤ)) = (2 : ℤ) ^ (4 * k + 2) := by
    have hs := sum_traceWalsh_sq_eq f
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul,
      show (2 * k + 1) * 2 = 4 * k + 2 by omega,
      ← hunion, Finset.sum_union hdisj_all, Finset.sum_union hdisjpm] at hs
    have hs0 : ∑ w ∈ S0, traceWalsh f w ^ 2 = 0 :=
      Finset.sum_eq_zero fun w hw ↦ by simp [(Finset.mem_filter.mp hw).2]
    have hsp : ∑ w ∈ Sp, traceWalsh f w ^ 2 = (#Sp : ℤ) * A ^ 2 := by
      rw [Finset.sum_congr rfl fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2],
        Finset.sum_const, nsmul_eq_mul]
    have hsm : ∑ w ∈ Sm, traceWalsh f w ^ 2 = (#Sm : ℤ) * A ^ 2 := by
      rw [Finset.sum_congr rfl fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2, neg_sq],
        Finset.sum_const, nsmul_eq_mul]
    rw [hs0, hsp, hsm] at hs
    linarith
  have hdiff : (#Sp : ℤ) - (#Sm : ℤ) = (2 : ℤ) ^ k := by
    have hpow : (2 : ℤ) ^ (2 * k + 1) = A * (2 : ℤ) ^ k := by
      dsimp [A]; rw [← pow_add]; congr 1; omega
    rw [hpow] at heq1
    exact mul_left_cancel₀ hA_pos.ne' heq1
  have hsum_pm : (#Sp : ℤ) + (#Sm : ℤ) = (2 : ℤ) ^ (2 * k) := by
    have hpow : (2 : ℤ) ^ (4 * k + 2) = A ^ 2 * (2 : ℤ) ^ (2 * k) := by
      dsimp [A]; rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [hpow] at heq2
    exact mul_left_cancel₀ (pow_ne_zero 2 hA_pos.ne') heq2
  have h2k1 : (2 : ℤ) ^ (2 * k + 1) = 2 * (2 : ℤ) ^ (2 * k) := by
    rw [pow_succ']
  have h2k : (2 : ℤ) ^ (2 * k) = 2 * (2 : ℤ) ^ (2 * k - 1) := by
    conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ']
  have hk1 : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hS0 : (#S0 : ℤ) = (2 : ℤ) ^ (2 * k) := by linarith
  have hSp : (#Sp : ℤ) = (2 : ℤ) ^ (2 * k - 1) + (2 : ℤ) ^ (k - 1) := by linarith
  have hSm : (#Sm : ℤ) = (2 : ℤ) ^ (2 * k - 1) - (2 : ℤ) ^ (k - 1) := by linarith
  have hle_k : 2 ^ (k - 1) ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨by zify; exact hS0, by zify; exact hSp, by zify [hle_k]; exact hSm⟩

/-- Vectorial Walsh transform `∑_{x : E} (-1)^(Tr(a * g x + b * x)).val` of `g : E → E`. -/
noncomputable def vectorialWalsh (g : E → E) (a b : E) : ℤ :=
  ∑ x : E, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) E (a * g x + b * x)).val

/-- Componentwise bridge `vectorialWalsh g a b = traceWalsh (x ↦ Tr(a * g x)) b`. -/
@[simp, grind =]
theorem vectorialWalsh_eq_traceWalsh (g : E → E) (a b : E) :
    vectorialWalsh g a b = traceWalsh (fun x ↦ Algebra.trace (ZMod 2) E (a * g x)) b := by
  simp [vectorialWalsh, traceWalsh_def]

/-- A vectorial function `g : E → E` is almost bent if `Odd (finrank E)` and for every `a ≠ 0` and
`b : E`, `vectorialWalsh g a b ∈ {0, ± 2^((finrank E + 1) / 2)}`. -/
def IsAlmostBent (g : E → E) : Prop :=
  Odd (Module.finrank (ZMod 2) E) ∧
    ∀ a : E, a ≠ 0 → ∀ b : E,
      vectorialWalsh g a b = 0 ∨
        vectorialWalsh g a b = (2 : ℤ) ^ ((Module.finrank (ZMod 2) E + 1) / 2) ∨
        vectorialWalsh g a b = -((2 : ℤ) ^ ((Module.finrank (ZMod 2) E + 1) / 2))

/-- Characterization of `PaperLib.InformationTheory.Coding.IsAlmostBent`. -/
theorem isAlmostBent_iff {g : E → E} :
    IsAlmostBent g ↔ Odd (Module.finrank (ZMod 2) E) ∧
      ∀ a : E, a ≠ 0 → ∀ b : E,
        vectorialWalsh g a b = 0 ∨
          vectorialWalsh g a b = (2 : ℤ) ^ ((Module.finrank (ZMod 2) E + 1) / 2) ∨
          vectorialWalsh g a b = -((2 : ℤ) ^ ((Module.finrank (ZMod 2) E + 1) / 2)) := by
  rfl

/-- `g : E → E` is almost bent iff `Odd (finrank E)` and every nonzero trace component
`x ↦ Tr(a * g x)` (`a ≠ 0`) is semibent. -/
theorem isAlmostBent_iff_forall_isTraceSemibent {g : E → E} :
    IsAlmostBent g ↔ Odd (Module.finrank (ZMod 2) E) ∧
      ∀ a : E, a ≠ 0 → IsTraceSemibent (fun x ↦ Algebra.trace (ZMod 2) E (a * g x)) := by
  refine and_congr_right fun ⟨k, hk⟩ ↦ forall₂_congr fun a _ ↦ forall_congr' fun b ↦ ?_
  have heq : (Module.finrank (ZMod 2) E + 1) / 2 = (Module.finrank (ZMod 2) E + 2) / 2 := by
    omega
  rw [vectorialWalsh_eq_traceWalsh, heq]

/-- Support size of `x ↦ Tr(g x)` for an almost bent function `g` in odd dimension `m = 2 * k + 1`
(`1 ≤ k`): `#(onePreimage (Tr ∘ g)) ∈ {2^(2k), 2^(2k) + 2^k, 2^(2k) - 2^k}`. -/
theorem card_onePreimage_trace_of_isAlmostBent {g : E → E} (hg : IsAlmostBent g) {k : ℕ}
    (hk : 1 ≤ k) (hdim : Module.finrank (ZMod 2) E = 2 * k + 1) :
    #(onePreimage (fun x ↦ Algebra.trace (ZMod 2) E (g x))) = 2 ^ (2 * k) ∨
      #(onePreimage (fun x ↦ Algebra.trace (ZMod 2) E (g x))) = 2 ^ (2 * k) + 2 ^ k ∨
      #(onePreimage (fun x ↦ Algebra.trace (ZMod 2) E (g x))) = 2 ^ (2 * k) - 2 ^ k := by
  have hsb : IsTraceSemibent (fun x ↦ Algebra.trace (ZMod 2) E (1 * g x)) :=
    (isAlmostBent_iff_forall_isTraceSemibent.mp hg).2 1 one_ne_zero
  simp only [one_mul] at hsb
  have hcard := card_onePreimage_of_isTraceSemibent hsb (by omega)
  dsimp at hcard
  have hm1 : Module.finrank (ZMod 2) E - 1 = 2 * k := by omega
  have hs1 : (Module.finrank (ZMod 2) E + 2) / 2 - 1 = k := by omega
  rwa [hm1, hs1] at hcard

private theorem zmod_two_id_walsh_spec :
    ∀ a b : ZMod 2, a ≠ 0 →
      (∑ x : ZMod 2, (-1 : ℤ) ^ (a * x + b * x).val) = 0 ∨
        (∑ x : ZMod 2, (-1 : ℤ) ^ (a * x + b * x).val) = (2 : ℤ) ^ 1 ∨
        (∑ x : ZMod 2, (-1 : ℤ) ^ (a * x + b * x).val) = -((2 : ℤ) ^ 1) := by
  decide

private theorem witness_traceWalsh_zmod_two :
    Nontrivial (ZMod 2) ∧ IsLinearTraceBool (id : ZMod 2 → ZMod 2) ∧
      IsAffineTraceBool (id : ZMod 2 → ZMod 2) ∧ IsAlmostBent (id : ZMod 2 → ZMod 2) ∧
      traceWalsh (id : ZMod 2 → ZMod 2) 1 = 2 := by
  have hlin : IsLinearTraceBool (id : ZMod 2 → ZMod 2) := ⟨1, fun x ↦ by simp⟩
  refine ⟨inferInstance, hlin, hlin.isAffineTraceBool, ?_, ?_⟩
  · refine ⟨⟨0, by simp⟩, fun a ha b ↦ ?_⟩
    have hfr : (Module.finrank (ZMod 2) (ZMod 2) + 1) / 2 = 1 := by simp
    rw [hfr]
    simp only [vectorialWalsh, Algebra.trace_self, LinearMap.id_apply, id_eq]
    exact zmod_two_id_walsh_spec a b ha
  · simp only [traceWalsh_def, Algebra.trace_self, LinearMap.id_apply, id_eq]
    decide

end SemibentAndAlmostBent

end PaperLib.InformationTheory.Coding
