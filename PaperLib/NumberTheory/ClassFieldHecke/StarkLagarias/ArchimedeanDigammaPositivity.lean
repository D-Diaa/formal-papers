module

public import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.ArtinBridge
public import PaperLib.NumberTheory.ClassFieldHecke.StarkZeroBound
public import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
public import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Rat.Lemmas

/-!
# Archimedean Digamma Negativity and Stark's Hadamard Positivity Inequality

For an algebraic number field `L` of degree `[L : ℚ] = r₁ + 2 * r₂` and absolute discriminant
`|d_L|`, this module establishes the analytic continuation bridge between `dedekindZetaCont L`,
`dedekindZetaMulSubOne L`, and the principal primitive Hecke `L`-function
`heckeL (1 : PrimitiveRayClassCharacter L)`, proves strict negativity of the archimedean
Gamma-plus-pole logarithmic derivative `1 / σ + Re(γ_1'/γ_1(σ)) < 0` for `σ ∈ (1, 2]` when
`1 < [L : ℚ]`, and deduces Stark's exact Hadamard positivity inequality (H. M. Stark, *Invent.
Math.* 23 (1974), Lemma 3, pp. 139–140) unconditionally under standard Lean axioms.

## Main definitions

* `NumberField.StarkLagarias.starkDigammaArchimedeanSum`: the signature-weighted archimedean
  logarithmic derivative `r₁ * Re(Γ_ℝ'/Γ_ℝ(σ)) + r₂ * Re(Γ_ℂ'/Γ_ℂ(σ))`.
* `NumberField.StarkLagarias.starkDigammaTestPoint`: Stark's discriminant-scaled real-axis test
  point `1 + c / log |d_L|`.

## Main results

* `NumberField.StarkLagarias.starkDigamma_dedekindZetaCont_eq_heckeL_one`,
  `NumberField.StarkLagarias.starkDigamma_dedekindZetaMulSubOne_eq_sub_one_mul_heckeL`,
  `NumberField.StarkLagarias.starkDigamma_meromorphicOrderAt_dedekindZetaMulSubOne`:
  exact analytic continuation and critical-strip vanishing-order bridge.
* `NumberField.StarkLagarias.starkDigamma_infinitePart_conductor_one`,
  `NumberField.StarkLagarias.starkDigamma_re_logDeriv_GammaR_lt_neg_three_quarters`,
  `NumberField.StarkLagarias.starkDigamma_re_logDeriv_GammaC_lt_neg_one`,
  `NumberField.StarkLagarias.starkDigamma_inv_add_re_logDeriv_heckeGammaFactor_neg`:
  sharp digamma upper bounds on `(0, 2]` and strict archimedean-pole negativity on `(1, 2]`.
* `NumberField.StarkLagarias.starkDigamma_re_inv_ofReal_sub`,
  `NumberField.StarkLagarias.starkDigamma_tsum_heckeZeroMult_lt`,
  `NumberField.StarkLagarias.starkDigamma_sum_finset_heckeZeroMult_lt`,
  `NumberField.StarkLagarias.starkDigamma_tsum_at_testPoint_lt`:
  Hadamard kernel identity, Stark's Hadamard positivity inequality, and evaluation at
  `σ_L(c) = 1 + c / log |d_L|`.
* `NumberField.StarkLagarias.starkDigamma_gaussianRat_hadamard_lt`,
  `NumberField.StarkLagarias.starkDigamma_sqrtTwoRat_hadamard_lt`,
  `NumberField.StarkLagarias.starkDigamma_archimedean_pos_at_eight`,
  `NumberField.StarkLagarias.starkDigamma_rat_degree_one_obstruction`:
  concrete imaginary and real quadratic witnesses and boundary sharpness counterexamples.

## References

* H. M. Stark, *Some effective cases of the Brauer–Siegel theorem*, Invent. Math. 23 (1974),
  135–152, Lemma 3, pp. 139–140.
* J. C. Lagarias and A. M. Odlyzko, *Effective versions of the Chebotarev density theorem*,
  Algebraic Number Fields (Durham Symp.), Academic Press, 1977, pp. 409–464.
-/

@[expose] public section

noncomputable section

open Complex Filter IsDedekindDomain NumberField NumberField.Hecke NumberField.InfinitePlace Set
open TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions Topology
open scoped ComplexConjugate nonZeroDivisors NumberField

namespace NumberField.StarkLagarias

/-! ### 1. Analytic Continuation Bridge (`dedekindZetaCont` ↔ `heckeL 1`) -/

section ZetaHeckeBridge

private theorem analyticOnNhd_heckeLReg1_re_pos (L : Type*) [Field L] [NumberField L] :
    AnalyticOnNhd ℂ (heckeLReg1 L) {s : ℂ | 0 < s.re} := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd (fun s hs ↦ ?_) hopen
  have hs0 : s ≠ 0 := by
    intro h
    simp [h] at hs
  exact (differentiableAt_heckeLReg1 hs0).differentiableWithinAt

private theorem analyticAt_heckeL_one_of_re_pos_ne_one {L : Type*} [Field L] [NumberField L]
    {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    AnalyticAt ℂ (heckeL (1 : PrimitiveRayClassCharacter L)) s := by
  have hopen : IsOpen ({z : ℂ | z ≠ 0} ∩ {z : ℂ | z ≠ 1}) := isOpen_ne.inter isOpen_ne
  have hs0 : s ≠ 0 := by
    intro h
    simp [h] at hs
  have hdiff : DifferentiableOn ℂ (heckeL (1 : PrimitiveRayClassCharacter L))
      ({z : ℂ | z ≠ 0} ∩ {z : ℂ | z ≠ 1}) := by
    intro z hz
    exact (differentiableAt_heckeL_one hz.1 hz.2).differentiableWithinAt
  exact (hdiff.analyticOnNhd hopen) s ⟨hs0, hs1⟩

/-- On the open right half-plane `{s : ℂ | 0 < s.re}`, `dedekindZetaMulSubOne L` agrees
identically with the pole-cleared principal Hecke function `heckeLReg1 L`. -/
theorem starkDigamma_dedekindZetaMulSubOne_eq_heckeLReg1 {L : Type*} [Field L] [NumberField L]
    {s : ℂ} (hs : 0 < s.re) :
    dedekindZetaMulSubOne L s = heckeLReg1 L s := by
  have hconn : IsPreconnected {z : ℂ | 0 < z.re} :=
    (convex_halfSpace_re_gt (0 : ℝ)).isPreconnected
  have h2mem : (2 : ℂ) ∈ {z : ℂ | 0 < z.re} := by
    simp only [Set.mem_ofPred_eq]
    norm_num
  have hev : dedekindZetaMulSubOne L =ᶠ[𝓝 (2 : ℂ)] heckeLReg1 L := by
    have hopen1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen1.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    have hz_re : 1 < z.re := hz
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, Complex.zero_re] at hz_re
      linarith
    have hz1 : z ≠ 1 := by
      intro h
      rw [h, Complex.one_re] at hz_re
      exact lt_irrefl 1 hz_re
    rw [dedekindZetaMulSubOne_eq_mul hz0 hz1]
    rw [dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hz_re]
    rw [heckeLReg1_eq_sub_one_mul_heckeL hz0 hz1]
    rw [heckeL_eq_heckeLSeries (1 : PrimitiveRayClassCharacter L) hz_re]
    rw [heckeLSeries_one]
  exact (analyticOnNhd_dedekindZetaMulSubOne (K := L)).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_heckeLReg1_re_pos L) hconn h2mem hev hs

/-- On `{s : ℂ | 0 < s.re ∧ s ≠ 1}`, `dedekindZetaMulSubOne L s` equals
`(s - 1) * heckeL (1 : PrimitiveRayClassCharacter L) s`. -/
theorem starkDigamma_dedekindZetaMulSubOne_eq_sub_one_mul_heckeL {L : Type*} [Field L]
    [NumberField L] {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    dedekindZetaMulSubOne L s = (s - 1) * heckeL (1 : PrimitiveRayClassCharacter L) s := by
  have hs0 : s ≠ 0 := by
    intro h
    simp [h] at hs
  rw [starkDigamma_dedekindZetaMulSubOne_eq_heckeLReg1 hs]
  exact heckeLReg1_eq_sub_one_mul_heckeL hs0 hs1

/-- On `{s : ℂ | 0 < s.re ∧ s ≠ 1}`, the continued Dedekind zeta function `dedekindZetaCont L`
equals `heckeL (1 : PrimitiveRayClassCharacter L)`. -/
theorem starkDigamma_dedekindZetaCont_eq_heckeL_one {L : Type*} [Field L] [NumberField L]
    {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    dedekindZetaCont L s = heckeL (1 : PrimitiveRayClassCharacter L) s := by
  have hs0 : s ≠ 0 := by
    intro h
    simp [h] at hs
  have hmul := starkDigamma_dedekindZetaMulSubOne_eq_sub_one_mul_heckeL (L := L) hs hs1
  rw [dedekindZetaMulSubOne_eq_mul hs0 hs1] at hmul
  exact mul_left_cancel₀ (sub_ne_zero.mpr hs1) hmul

/-- At `s = 1`, the Dedekind zeta residue `dedekindZeta_residue L` agrees with `heckeLReg1 L 1`. -/
theorem starkDigamma_dedekindZeta_residue_eq_heckeLReg1_one (L : Type*) [Field L]
    [NumberField L] :
    (NumberField.dedekindZeta_residue L : ℂ) = heckeLReg1 L 1 := by
  rw [← dedekindZetaMulSubOne_one (K := L)]
  exact starkDigamma_dedekindZetaMulSubOne_eq_heckeLReg1 (by simp : 0 < (1 : ℂ).re)

/-- In the open critical strip `0 < ρ.re < 1`, `dedekindZetaCont L` vanishes at `ρ` if and only
if the Hecke zero multiplicity `heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ` is nonzero. -/
theorem starkDigamma_dedekindZetaCont_eq_zero_iff_heckeZeroMult {L : Type*} [Field L]
    [NumberField L] {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1) :
    dedekindZetaCont L ρ = 0 ↔ heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ ≠ 0 := by
  have hne1 : ρ ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at hρ1
    exact lt_irrefl 1 hρ1
  rw [starkDigamma_dedekindZetaCont_eq_heckeL_one hρ0 hne1]
  have han : AnalyticAt ℂ (heckeL (1 : PrimitiveRayClassCharacter L)) ρ :=
    analyticAt_heckeL_one_of_re_pos_ne_one hρ0 hne1
  have hord := analyticOrderAt_heckeL_eq_heckeZeroMult (1 : PrimitiveRayClassCharacter L) hρ0 hρ1
  constructor
  · intro hz hmult0
    have hord0 : analyticOrderAt (heckeL (1 : PrimitiveRayClassCharacter L)) ρ = 0 := by
      rw [hord, hmult0]
      rfl
    exact (han.analyticOrderAt_eq_zero.mp hord0) hz
  · intro hmult_ne
    by_contra hnz
    have hord0 : analyticOrderAt (heckeL (1 : PrimitiveRayClassCharacter L)) ρ = 0 :=
      han.analyticOrderAt_eq_zero.mpr hnz
    rw [hord] at hord0
    exact hmult_ne (Nat.cast_eq_zero.mp hord0)

/-- In the open critical strip `0 < ρ.re < 1`, the analytic vanishing order of
`dedekindZetaMulSubOne L` at `ρ` equals `heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ`. -/
theorem starkDigamma_analyticOrderAt_dedekindZetaMulSubOne {L : Type*} [Field L] [NumberField L]
    {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1) :
    analyticOrderAt (dedekindZetaMulSubOne L) ρ =
      (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℕ∞) := by
  have hne1 : ρ ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at hρ1
    exact lt_irrefl 1 hρ1
  have hopen : IsOpen ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z ≠ 1}) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hev : dedekindZetaMulSubOne L =ᶠ[𝓝 ρ]
      ((fun z : ℂ ↦ z - 1) * heckeL (1 : PrimitiveRayClassCharacter L)) := by
    filter_upwards [hopen.mem_nhds ⟨hρ0, hne1⟩] with z hz
    exact starkDigamma_dedekindZetaMulSubOne_eq_sub_one_mul_heckeL hz.1 hz.2
  have han_lin : AnalyticAt ℂ (fun z : ℂ ↦ z - 1) ρ := analyticAt_id.sub analyticAt_const
  have han_L : AnalyticAt ℂ (heckeL (1 : PrimitiveRayClassCharacter L)) ρ :=
    analyticAt_heckeL_one_of_re_pos_ne_one hρ0 hne1
  have hord_lin : analyticOrderAt (fun z : ℂ ↦ z - 1) ρ = 0 :=
    han_lin.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hne1)
  rw [analyticOrderAt_congr hev, analyticOrderAt_mul han_lin han_L, hord_lin, zero_add]
  exact analyticOrderAt_heckeL_eq_heckeZeroMult (1 : PrimitiveRayClassCharacter L) hρ0 hρ1

/-- In the open critical strip `0 < ρ.re < 1`, the meromorphic vanishing order of
`dedekindZetaMulSubOne L` at `ρ` equals `(heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ :
WithTop ℤ)`. -/
theorem starkDigamma_meromorphicOrderAt_dedekindZetaMulSubOne {L : Type*} [Field L]
    [NumberField L] {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1) :
    meromorphicOrderAt (dedekindZetaMulSubOne L) ρ =
      (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : WithTop ℤ) := by
  have han : AnalyticAt ℂ (dedekindZetaMulSubOne L) ρ :=
    analyticOnNhd_dedekindZetaMulSubOne (K := L) ρ hρ0
  rw [han.meromorphicOrderAt_eq, starkDigamma_analyticOrderAt_dedekindZetaMulSubOne hρ0 hρ1]
  rfl

/-- In the open critical strip `0 < ρ.re < 1`, `dedekindZetaMulSubOne L` has meromorphic order `1`
at `ρ` if and only if `heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ = 1`. -/
theorem starkDigamma_meromorphicOrderAt_dedekindZetaMulSubOne_eq_one_iff {L : Type*} [Field L]
    [NumberField L] {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1) :
    meromorphicOrderAt (dedekindZetaMulSubOne L) ρ = 1 ↔
      heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ = 1 := by
  rw [starkDigamma_meromorphicOrderAt_dedekindZetaMulSubOne hρ0 hρ1]
  norm_cast

/-- In the open critical strip `0 < ρ.re < 1`, the meromorphic order of `dedekindZetaCont L` at
`ρ` also equals `(heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : WithTop ℤ)`. -/
theorem starkDigamma_meromorphicOrderAt_dedekindZetaCont {L : Type*} [Field L] [NumberField L]
    {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1) :
    meromorphicOrderAt (dedekindZetaCont L) ρ =
      (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : WithTop ℤ) := by
  have hne1 : ρ ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at hρ1
    exact lt_irrefl 1 hρ1
  have han : AnalyticAt ℂ (dedekindZetaCont L) ρ :=
    analyticOnNhd_dedekindZetaCont_re_pos_ne_one (K := L) ρ ⟨hρ0, hne1⟩
  have hopen : IsOpen ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z ≠ 1}) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hev : dedekindZetaCont L =ᶠ[𝓝 ρ] heckeL (1 : PrimitiveRayClassCharacter L) := by
    filter_upwards [hopen.mem_nhds ⟨hρ0, hne1⟩] with z hz
    exact starkDigamma_dedekindZetaCont_eq_heckeL_one hz.1 hz.2
  rw [han.meromorphicOrderAt_eq, analyticOrderAt_congr hev,
    analyticOrderAt_heckeL_eq_heckeZeroMult (1 : PrimitiveRayClassCharacter L) hρ0 hρ1]
  rfl

end ZetaHeckeBridge

/-! ### 2. Real Digamma Monotonicity and Archimedean Gamma Negativity on `(0, 2]` -/

section ArchimedeanDigamma

private theorem ofReal_ne_neg_nat_of_pos {x : ℝ} (hx : 0 < x) (m : ℕ) :
    (x : ℂ) ≠ -(m : ℂ) := by
  intro hm
  have hre := congrArg Complex.re hm
  simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

private theorem ofReal_ne_neg_two_mul_nat_of_pos {x : ℝ} (hx : 0 < x) (m : ℕ) :
    (x : ℂ) ≠ -(2 * (m : ℂ)) := by
  intro hm
  apply ofReal_ne_neg_nat_of_pos hx (2 * m)
  push_cast
  exact hm

private theorem real_ne_neg_nat_of_pos {x : ℝ} (hx : 0 < x) (m : ℕ) :
    x ≠ -(m : ℝ) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

/-- Quantitative Gauss-series difference bound for `Real.digamma`: for `0 < x ≤ y`,
`(y - x) / (x * y) ≤ Real.digamma y - Real.digamma x`. -/
theorem starkDigamma_realDigamma_sub_ge {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (y - x) / (x * y) ≤ Real.digamma y - Real.digamma x := by
  have hy : 0 < y := hx.trans_le hxy
  have hdiff_c : Complex.digamma (y : ℂ) - Complex.digamma (x : ℂ) =
      ∑' n : ℕ, ((1 / ((n : ℂ) + 1) - 1 / ((y : ℂ) + n)) -
        (1 / ((n : ℂ) + 1) - 1 / ((x : ℂ) + n))) := by
    rw [Complex.digamma_eq_gaussSeries (ofReal_ne_neg_nat_of_pos hy)]
    rw [Complex.digamma_eq_gaussSeries (ofReal_ne_neg_nat_of_pos hx)]
    rw [add_sub_add_left_eq_sub]
    exact ((Complex.summable_gaussSeries (y : ℂ)).tsum_sub
      (Complex.summable_gaussSeries (x : ℂ))).symm
  have hsum_sub : Summable (fun n : ℕ ↦
      ((1 / ((n : ℂ) + 1) - 1 / ((y : ℂ) + n)) -
        (1 / ((n : ℂ) + 1) - 1 / ((x : ℂ) + n)))) :=
    (Complex.summable_gaussSeries (y : ℂ)).sub (Complex.summable_gaussSeries (x : ℂ))
  have hre_sum : Summable (fun n : ℕ ↦
      (((1 / ((n : ℂ) + 1) - 1 / ((y : ℂ) + n)) -
        (1 / ((n : ℂ) + 1) - 1 / ((x : ℂ) + n)))).re) :=
    Complex.reCLM.summable hsum_sub
  have hre_eq : Real.digamma y - Real.digamma x =
      ∑' n : ℕ, (((1 / ((n : ℂ) + 1) - 1 / ((y : ℂ) + n)) -
        (1 / ((n : ℂ) + 1) - 1 / ((x : ℂ) + n)))).re := by
    have h1 := congrArg Complex.re hdiff_c
    rw [Complex.sub_re, Complex.digamma_ofReal, Complex.digamma_ofReal,
      Complex.ofReal_re, Complex.ofReal_re] at h1
    rw [h1]
    exact Complex.reCLM.map_tsum hsum_sub
  have hterm : ∀ n : ℕ,
      (((1 / ((n : ℂ) + 1) - 1 / ((y : ℂ) + n)) -
        (1 / ((n : ℂ) + 1) - 1 / ((x : ℂ) + n)))).re =
        (y - x) / ((x + n) * (y + n)) := by
    intro n
    have hxn : 0 < x + n := by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hyn : 0 < y + n := by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have halg : (1 / ((n : ℂ) + 1) - 1 / ((y : ℂ) + n)) -
        (1 / ((n : ℂ) + 1) - 1 / ((x : ℂ) + n)) =
        ((((x + n)⁻¹ - (y + n)⁻¹ : ℝ)) : ℂ) := by
      have hx_cast : (x : ℂ) + (n : ℂ) = ((x + n : ℝ) : ℂ) := by
        push_cast
        rfl
      have hy_cast : (y : ℂ) + (n : ℂ) = ((y + n : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hx_cast, hy_cast, one_div, one_div, one_div, Complex.ofReal_sub,
        Complex.ofReal_inv, Complex.ofReal_inv]
      ring
    rw [halg, Complex.ofReal_re]
    field_simp [hxn.ne', hyn.ne']
    ring
  rw [hre_eq]
  have hterm0 : (y - x) / (x * y) =
      (((1 / (((0 : ℕ) : ℂ) + 1) - 1 / ((y : ℂ) + (0 : ℕ))) -
        (1 / (((0 : ℕ) : ℂ) + 1) - 1 / ((x : ℂ) + (0 : ℕ))))).re := by
    rw [hterm 0]
    simp
  rw [hterm0]
  refine hre_sum.le_tsum 0 fun n _ ↦ ?_
  rw [hterm n]
  have hxn : 0 < x + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hyn : 0 < y + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hnum : 0 ≤ y - x := sub_nonneg.mpr hxy
  positivity

/-- The real digamma function `Real.digamma` is strictly increasing on `(0, ∞)`. -/
theorem starkDigamma_strictMonoOn_realDigamma :
    StrictMonoOn Real.digamma (Set.Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  have hgap := starkDigamma_realDigamma_sub_ge hx hxy.le
  have hpos : 0 < (y - x) / (x * y) := by
    have hx0 : 0 < x := hx
    have hy0 : 0 < y := hy
    have hsub : 0 < y - x := sub_pos.mpr hxy
    positivity
  linarith

/-- The real digamma function `Real.digamma` is monotone on `(0, ∞)`. -/
theorem starkDigamma_monotoneOn_realDigamma :
    MonotoneOn Real.digamma (Set.Ioi (0 : ℝ)) :=
  starkDigamma_strictMonoOn_realDigamma.monotoneOn

/-- At `x = 1`, `Real.digamma 1 = -γ < -1 / 2`. -/
theorem starkDigamma_realDigamma_one_lt :
    Real.digamma 1 = -Real.eulerMascheroniConstant ∧ Real.digamma 1 < -(1 / 2 : ℝ) := by
  refine ⟨Real.digamma_one, ?_⟩
  rw [Real.digamma_one]
  linarith [Real.one_half_lt_eulerMascheroniConstant]

/-- At `x = 2`, `Real.digamma 2 = 1 - γ < 1 / 2`. -/
theorem starkDigamma_realDigamma_two_lt :
    Real.digamma 2 = 1 - Real.eulerMascheroniConstant ∧ Real.digamma 2 < (1 / 2 : ℝ) := by
  have h2 : Real.digamma 2 = 1 - Real.eulerMascheroniConstant := by
    have hstep := Real.digamma_apply_add_one (real_ne_neg_nat_of_pos zero_lt_one)
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.digamma_one, div_one] at hstep
    linarith
  refine ⟨h2, ?_⟩
  rw [h2]
  linarith [Real.one_half_lt_eulerMascheroniConstant]

/-- The signature-weighted archimedean logarithmic derivative
`r₁ * Re(Γ_ℝ'/Γ_ℝ(σ)) + r₂ * Re(Γ_ℂ'/Γ_ℂ(σ))` at a real point `σ`. -/
def starkDigammaArchimedeanSum (r₁ r₂ : ℕ) (σ : ℝ) : ℝ :=
  (r₁ : ℝ) * (logDeriv Gammaℝ (σ : ℂ)).re + (r₂ : ℝ) * (logDeriv Gammaℂ (σ : ℂ)).re

@[simp]
theorem starkDigamma_archimedeanSum_zero_left (r₂ : ℕ) (σ : ℝ) :
    starkDigammaArchimedeanSum 0 r₂ σ = (r₂ : ℝ) * (logDeriv Gammaℂ (σ : ℂ)).re := by
  simp [starkDigammaArchimedeanSum]

@[simp]
theorem starkDigamma_archimedeanSum_zero_right (r₁ : ℕ) (σ : ℝ) :
    starkDigammaArchimedeanSum r₁ 0 σ = (r₁ : ℝ) * (logDeriv Gammaℝ (σ : ℂ)).re := by
  simp [starkDigammaArchimedeanSum]

/-- Exact real-axis formula for `(logDeriv Gammaℝ (σ : ℂ)).re` when `0 < σ`. -/
theorem starkDigamma_re_logDeriv_GammaR_eq {σ : ℝ} (hσ : 0 < σ) :
    (logDeriv Gammaℝ (σ : ℂ)).re = (Real.digamma (σ / 2) - Real.log Real.pi) / 2 := by
  rw [Complex.logDeriv_Gammaℝ (ofReal_ne_neg_two_mul_nat_of_pos hσ)]
  have hhalf : (σ : ℂ) / 2 = ((σ / 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hhalf, Complex.digamma_ofReal]
  have hcast : (Real.digamma (σ / 2) : ℂ) / 2 - (Real.log Real.pi : ℂ) / 2 =
      (((Real.digamma (σ / 2) - Real.log Real.pi) / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.ofReal_re]

/-- Exact real-axis formula for `(logDeriv Gammaℂ (σ : ℂ)).re` when `0 < σ`. -/
theorem starkDigamma_re_logDeriv_GammaC_eq {σ : ℝ} (hσ : 0 < σ) :
    (logDeriv Gammaℂ (σ : ℂ)).re = Real.digamma σ - Real.log (2 * Real.pi) := by
  rw [Complex.logDeriv_Gammaℂ (ofReal_ne_neg_nat_of_pos hσ), Complex.digamma_ofReal]
  rw [← Complex.ofReal_sub, Complex.ofReal_re]

private theorem one_lt_log_pi : (1 : ℝ) < Real.log Real.pi := by
  rw [← Real.log_exp 1]
  refine Real.log_lt_log (Real.exp_pos 1) ?_
  exact Real.exp_one_lt_three.trans Real.pi_gt_three

private theorem three_halves_lt_log_two_pi : (3 / 2 : ℝ) < Real.log (2 * Real.pi) := by
  have h5_lt : (5 : ℝ) < 2 * Real.pi := by
    linarith [Real.pi_gt_three]
  have hlog5 : (3 / 2 : ℝ) < Real.log 5 := by
    linarith [Real.log_five_gt_d9]
  exact hlog5.trans (Real.log_lt_log (by norm_num) h5_lt)

/-- On `σ ∈ (0, 2]`, `(logDeriv Gammaℝ (σ : ℂ)).re < -3 / 4`. -/
theorem starkDigamma_re_logDeriv_GammaR_lt_neg_three_quarters {σ : ℝ}
    (hσ : σ ∈ Set.Ioc (0 : ℝ) 2) :
    (logDeriv Gammaℝ (σ : ℂ)).re < -(3 / 4 : ℝ) := by
  rw [starkDigamma_re_logDeriv_GammaR_eq hσ.1]
  have hhalf_pos : 0 < σ / 2 := by linarith [hσ.1]
  have hhalf_le : σ / 2 ≤ 1 := by linarith [hσ.2]
  have hmono : Real.digamma (σ / 2) ≤ Real.digamma 1 :=
    starkDigamma_monotoneOn_realDigamma hhalf_pos zero_lt_one hhalf_le
  have hd1 : Real.digamma 1 < -(1 / 2 : ℝ) := starkDigamma_realDigamma_one_lt.2
  have hpi : (1 : ℝ) < Real.log Real.pi := one_lt_log_pi
  linarith

/-- On `σ ∈ (0, 2]`, `(logDeriv Gammaℂ (σ : ℂ)).re < -1`. -/
theorem starkDigamma_re_logDeriv_GammaC_lt_neg_one {σ : ℝ}
    (hσ : σ ∈ Set.Ioc (0 : ℝ) 2) :
    (logDeriv Gammaℂ (σ : ℂ)).re < -1 := by
  rw [starkDigamma_re_logDeriv_GammaC_eq hσ.1]
  have hmono : Real.digamma σ ≤ Real.digamma 2 :=
    starkDigamma_monotoneOn_realDigamma hσ.1 zero_lt_two hσ.2
  have hd2 : Real.digamma 2 < (1 / 2 : ℝ) := starkDigamma_realDigamma_two_lt.2
  have h2pi : (3 / 2 : ℝ) < Real.log (2 * Real.pi) := three_halves_lt_log_two_pi
  linarith

/-- For any `(r₁, r₂ : ℕ)` with `0 < r₁ + 2 * r₂` and any `σ ∈ (0, 2]`,
`starkDigammaArchimedeanSum r₁ r₂ σ < -((r₁ : ℝ) + 2 * (r₂ : ℝ)) / 2`. -/
theorem starkDigamma_archimedeanSum_lt_neg_half_deg {r₁ r₂ : ℕ} (hr : 0 < r₁ + 2 * r₂)
    {σ : ℝ} (hσ : σ ∈ Set.Ioc (0 : ℝ) 2) :
    starkDigammaArchimedeanSum r₁ r₂ σ < -((r₁ : ℝ) + 2 * (r₂ : ℝ)) / 2 := by
  unfold starkDigammaArchimedeanSum
  have hR : (logDeriv Gammaℝ (σ : ℂ)).re < -(1 / 2 : ℝ) := by
    linarith [starkDigamma_re_logDeriv_GammaR_lt_neg_three_quarters hσ]
  have hC : (logDeriv Gammaℂ (σ : ℂ)).re < -1 :=
    starkDigamma_re_logDeriv_GammaC_lt_neg_one hσ
  rcases Nat.eq_zero_or_pos r₁ with rfl | hr₁
  · have hr₂ : 0 < r₂ := by omega
    have hr₂_pos : (0 : ℝ) < (r₂ : ℝ) := Nat.cast_pos.mpr hr₂
    simp only [Nat.cast_zero, zero_mul, zero_add]
    nlinarith
  · have hr₁_pos : (0 : ℝ) < (r₁ : ℝ) := Nat.cast_pos.mpr hr₁
    have hr₂_nn : (0 : ℝ) ≤ (r₂ : ℝ) := Nat.cast_nonneg r₂
    nlinarith

/-- The infinite conductor support of the principal primitive ray class character `1` is empty. -/
theorem starkDigamma_infinitePart_conductor_one (L : Type*) [Field L] [NumberField L] :
    (1 : PrimitiveRayClassCharacter L).conductor.infinitePart = ∅ := by
  rw [PrimitiveRayClassCharacter.conductor_one, Modulus.one_infinitePart]

/-- Away from `{0, -1, -2, ...}`, `logDeriv (heckeGammaFactor (1 : PrimitiveRayClassCharacter L))`
equals `r₁ * logDeriv Gammaℝ s + r₂ * logDeriv Gammaℂ s`. -/
theorem starkDigamma_logDeriv_heckeGammaFactor_one {L : Type*} [Field L] [NumberField L]
    {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    logDeriv (heckeGammaFactor (1 : PrimitiveRayClassCharacter L)) s =
      (nrRealPlaces L : ℂ) * logDeriv Gammaℝ s + (nrComplexPlaces L : ℂ) * logDeriv Gammaℂ s := by
  rw [logDeriv_heckeGammaFactor (1 : PrimitiveRayClassCharacter L) hs]
  rw [starkDigamma_infinitePart_conductor_one]
  simp

/-- For every number field `L` and real `σ > 0`, the real part of
`logDeriv (heckeGammaFactor (1 : PrimitiveRayClassCharacter L)) (σ : ℂ)` equals
`starkDigammaArchimedeanSum (nrRealPlaces L) (nrComplexPlaces L) σ`. -/
theorem starkDigamma_re_logDeriv_heckeGammaFactor_one_eq {L : Type*} [Field L] [NumberField L]
    {σ : ℝ} (hσ : 0 < σ) :
    (logDeriv (heckeGammaFactor (1 : PrimitiveRayClassCharacter L)) (σ : ℂ)).re =
      starkDigammaArchimedeanSum (nrRealPlaces L) (nrComplexPlaces L) σ := by
  rw [starkDigamma_logDeriv_heckeGammaFactor_one (ofReal_ne_neg_nat_of_pos hσ)]
  simp only [starkDigammaArchimedeanSum, Complex.add_re, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero]

/-- Degree-dependent archimedean-pole upper bound on `(0, 2]`: for every number field `L` and
`σ ∈ (0, 2]`, `1 / σ + Re(γ_1'/γ_1(σ)) < 1 / σ - [L : ℚ] / 2`. -/
theorem starkDigamma_inv_add_re_logDeriv_heckeGammaFactor_lt_sub {L : Type*} [Field L]
    [NumberField L] {σ : ℝ} (hσ : σ ∈ Set.Ioc (0 : ℝ) 2) :
    1 / σ + (logDeriv (heckeGammaFactor (1 : PrimitiveRayClassCharacter L)) (σ : ℂ)).re <
      1 / σ - (Module.finrank ℚ L : ℝ) / 2 := by
  have hdeg_nat : nrRealPlaces L + 2 * nrComplexPlaces L = Module.finrank ℚ L :=
    NumberField.InfinitePlace.card_add_two_mul_card_eq_rank L
  have hpos_deg : 0 < nrRealPlaces L + 2 * nrComplexPlaces L := by
    rw [hdeg_nat]
    exact Module.finrank_pos
  have hsum := starkDigamma_archimedeanSum_lt_neg_half_deg hpos_deg hσ
  have hdeg_real : (nrRealPlaces L : ℝ) + 2 * (nrComplexPlaces L : ℝ) =
      (Module.finrank ℚ L : ℝ) := by
    exact_mod_cast hdeg_nat
  rw [starkDigamma_re_logDeriv_heckeGammaFactor_one_eq hσ.1]
  rw [hdeg_real] at hsum
  linarith

/-- **Strict Archimedean-Pole Negativity**: for every number field `L` with `1 < [L : ℚ]` and
every real `σ ∈ (1, 2]`,
`1 / σ + (logDeriv (heckeGammaFactor (1 : PrimitiveRayClassCharacter L)) (σ : ℂ)).re < 0`. -/
theorem starkDigamma_inv_add_re_logDeriv_heckeGammaFactor_neg {L : Type*} [Field L]
    [NumberField L] (hL : 1 < Module.finrank ℚ L) {σ : ℝ} (hσ : σ ∈ Set.Ioc (1 : ℝ) 2) :
    1 / σ + (logDeriv (heckeGammaFactor (1 : PrimitiveRayClassCharacter L)) (σ : ℂ)).re < 0 := by
  have hσ0 : σ ∈ Set.Ioc (0 : ℝ) 2 := ⟨zero_lt_one.trans hσ.1, hσ.2⟩
  have hlt := starkDigamma_inv_add_re_logDeriv_heckeGammaFactor_lt_sub (L := L) hσ0
  have hinv_lt : 1 / σ < 1 := by
    rw [div_lt_one (zero_lt_one.trans hσ.1)]
    exact hσ.1
  have hdeg2 : (2 : ℝ) ≤ (Module.finrank ℚ L : ℝ) := by
    exact_mod_cast hL
  linarith

end ArchimedeanDigamma

/-! ### 3. Stark's Exact Hadamard Positivity Inequality and Optimal Test Point -/

section StarkHadamard

private theorem unitaryIdealFunction_one_apply {L : Type*} [Field L] [NumberField L]
    (A : (Ideal (𝓞 L))⁰) :
    (1 : PrimitiveRayClassCharacter L).character.toUnitaryIdealWeight.toIdealArithmeticFunction A =
      1 := by
  rw [UnitaryIdealWeight.toIdealArithmeticFunction_apply]
  rw [RayClassCharacter.val_toUnitaryIdealWeight]
  have hA_ne : (A : Ideal (𝓞 L)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero A
  have hp : Ideal.IsPrimeTo (A : Ideal (𝓞 L))
      (1 : PrimitiveRayClassCharacter L).conductor.support := by
    rw [PrimitiveRayClassCharacter.conductor_one, Modulus.support_one]
    exact Ideal.isPrimeTo_iff.mpr (by simpa [Ideal.isPrimeTo_iff] using hA_ne)
  rw [RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo _ hp]
  have hchar1 : (1 : PrimitiveRayClassCharacter L).character =
      (1 : RayClassCharacter (1 : PrimitiveRayClassCharacter L).conductor) := rfl
  rw [hchar1, RayClassCharacter.onIdeals_apply, MonoidHom.one_apply, Units.val_one]

private theorem idealTerm_vonMangoldt_one_im_zero_and_re_nonneg {L : Type*} [Field L]
    [NumberField L] (σ : ℝ) (A : (Ideal (𝓞 L))⁰) :
    let f :=
      (1 : PrimitiveRayClassCharacter L).character.toUnitaryIdealWeight.toIdealArithmeticFunction
    (idealTerm L f.vonMangoldtTransform (σ : ℂ) A).im = 0 ∧
      0 ≤ (idealTerm L f.vonMangoldtTransform (σ : ℂ) A).re := by
  intro f
  by_cases h0 : f.vonMangoldtTransform A = 0
  · rw [idealTerm_def, h0, zero_div]
    exact ⟨Complex.zero_im, le_refl 0⟩
  · have hpp : IsPrimePow (A : Ideal (𝓞 L)) :=
      ((IdealArithmeticFunction.vonMangoldtTransform_ne_zero_iff f).mp h0).1
    obtain ⟨I, k, hI_prime, hk_pos, hIk⟩ := hpp
    set P0 : (Ideal (𝓞 L))⁰ := ⟨I, mem_nonZeroDivisors_of_ne_zero hI_prime.ne_zero⟩
    have hA_eq : A = P0 ^ k := Subtype.ext (by simp [P0, hIk])
    have hf1 : f (P0 ^ k) = 1 := unitaryIdealFunction_one_apply (P0 ^ k)
    have hNA_pos : (0 : ℝ) < (Ideal.absNorm (A : Ideal (𝓞 L)) : ℝ) :=
      Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors A)
    have hNI_pos : 0 < Ideal.absNorm I := Ideal.absNorm_pos_of_nonZeroDivisors P0
    have hlog_nn : 0 ≤ Real.log (Ideal.absNorm I) :=
      Real.log_nonneg (Nat.one_le_cast.mpr hNI_pos)
    have hterm_eq : idealTerm L f.vonMangoldtTransform (σ : ℂ) A =
        (((Real.log (Ideal.absNorm I) /
          (Ideal.absNorm (A : Ideal (𝓞 L)) : ℝ) ^ σ : ℝ)) : ℂ) := by
      rw [idealTerm_def]
      conv_lhs =>
        arg 1
        rw [hA_eq, IdealArithmeticFunction.vonMangoldtTransform_apply_prime_pow f hI_prime hk_pos,
          hf1, one_mul]
      rw [← Complex.ofReal_natCast (Ideal.absNorm (A : Ideal (𝓞 L)))]
      rw [← Complex.ofReal_cpow hNA_pos.le]
      rw [Complex.ofReal_div]
    rw [hterm_eq]
    refine ⟨Complex.ofReal_im _, ?_⟩
    rw [Complex.ofReal_re]
    have hden_pos : 0 < (Ideal.absNorm (A : Ideal (𝓞 L)) : ℝ) ^ σ :=
      Real.rpow_pos_of_pos hNA_pos σ
    exact div_nonneg hlog_nn hden_pos.le

/-- For every number field `L` and real `σ > 1`, `-(logDeriv (heckeL 1) (σ : ℂ)).re ≥ 0`. -/
theorem starkDigamma_neg_re_logDeriv_heckeL_one_nonneg {L : Type*} [Field L] [NumberField L]
    {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ -(logDeriv (heckeL (1 : PrimitiveRayClassCharacter L)) (σ : ℂ)).re := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  rw [logDeriv_heckeL_eq_neg_tsum_vonMangoldt (1 : PrimitiveRayClassCharacter L) hs]
  rw [Complex.neg_re, neg_neg]
  set f :=
    (1 : PrimitiveRayClassCharacter L).character.toUnitaryIdealWeight.toIdealArithmeticFunction
  have habs : idealAbscissaOfAbsConv L f < ((σ : ℂ).re : EReal) :=
    idealAbscissaOfAbsConv_lt_re_of_bounded
      (fun A ↦ by
        dsimp only [f]
        rw [UnitaryIdealWeight.toIdealArithmeticFunction_apply]
        exact (1 : PrimitiveRayClassCharacter L).character.toUnitaryIdealWeight.norm_le_one A)
      hs
  have hsum := IdealArithmeticFunction.summable_idealTerm_vonMangoldtTransform (f := f) habs
  rw [show (∑' A : (Ideal (𝓞 L))⁰, idealTerm L f.vonMangoldtTransform (σ : ℂ) A).re =
      ∑' A : (Ideal (𝓞 L))⁰, (idealTerm L f.vonMangoldtTransform (σ : ℂ) A).re from
      Complex.reCLM.map_tsum hsum]
  exact tsum_nonneg fun A ↦ (idealTerm_vonMangoldt_one_im_zero_and_re_nonneg σ A).2

/-- For every number field `L` and real `σ > 1`, `(logDeriv (heckeL 1) (σ : ℂ)).im = 0`. -/
theorem starkDigamma_im_logDeriv_heckeL_one_eq_zero {L : Type*} [Field L] [NumberField L]
    {σ : ℝ} (hσ : 1 < σ) :
    (logDeriv (heckeL (1 : PrimitiveRayClassCharacter L)) (σ : ℂ)).im = 0 := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  rw [logDeriv_heckeL_eq_neg_tsum_vonMangoldt (1 : PrimitiveRayClassCharacter L) hs]
  rw [Complex.neg_im, neg_eq_zero]
  set f :=
    (1 : PrimitiveRayClassCharacter L).character.toUnitaryIdealWeight.toIdealArithmeticFunction
  have habs : idealAbscissaOfAbsConv L f < ((σ : ℂ).re : EReal) :=
    idealAbscissaOfAbsConv_lt_re_of_bounded
      (fun A ↦ by
        dsimp only [f]
        rw [UnitaryIdealWeight.toIdealArithmeticFunction_apply]
        exact (1 : PrimitiveRayClassCharacter L).character.toUnitaryIdealWeight.norm_le_one A)
      hs
  have hsum := IdealArithmeticFunction.summable_idealTerm_vonMangoldtTransform (f := f) habs
  rw [show (∑' A : (Ideal (𝓞 L))⁰, idealTerm L f.vonMangoldtTransform (σ : ℂ) A).im =
      ∑' A : (Ideal (𝓞 L))⁰, (idealTerm L f.vonMangoldtTransform (σ : ℂ) A).im from
      Complex.imCLM.map_tsum hsum]
  have him0 : ∀ A : (Ideal (𝓞 L))⁰,
      (idealTerm L f.vonMangoldtTransform (σ : ℂ) A).im = 0 :=
    fun A ↦ (idealTerm_vonMangoldt_one_im_zero_and_re_nonneg σ A).1
  simp_rw [him0]
  exact tsum_zero

/-- Exact real-part identity `Re(((σ : ℂ) - ρ)⁻¹) = (σ - ρ.re) / ‖(σ : ℂ) - ρ‖ ^ 2`. -/
theorem starkDigamma_re_inv_ofReal_sub (σ : ℝ) (ρ : ℂ) :
    (((σ : ℂ) - ρ)⁻¹).re = (σ - ρ.re) / ‖(σ : ℂ) - ρ‖ ^ 2 := by
  rw [Complex.inv_re, Complex.normSq_eq_norm_sq, Complex.sub_re, Complex.ofReal_re]

/-- For every primitive ray class character `ψ`, every `σ ≥ 1`, and every `ρ : ℂ`, the Hadamard
summand `(heckeZeroMult ψ ρ : ℝ) * (((σ : ℂ) - ρ)⁻¹).re` is nonnegative. -/
theorem starkDigamma_heckeZeroMult_mul_re_inv_nonneg {L : Type*} [Field L] [NumberField L]
    (ψ : PrimitiveRayClassCharacter L) {σ : ℝ} (hσ : 1 ≤ σ) (ρ : ℂ) :
    0 ≤ (heckeZeroMult ψ ρ : ℝ) * (((σ : ℂ) - ρ)⁻¹).re := by
  by_cases hm : heckeZeroMult ψ ρ = 0
  · rw [hm, Nat.cast_zero, zero_mul]
  · have hstrip := re_mem_Ioo_of_heckeZeroMult_ne_zero ψ hm
    rw [starkDigamma_re_inv_ofReal_sub]
    have hnum : 0 ≤ σ - ρ.re := by linarith [hstrip.2]
    have hden : 0 ≤ ‖(σ : ℂ) - ρ‖ ^ 2 := sq_nonneg _
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg hnum hden)

/-- For every primitive ray class character `ψ` and every real `σ ≥ 1`, the Hadamard zero series
`ρ ↦ (heckeZeroMult ψ ρ : ℝ) * (((σ : ℂ) - ρ)⁻¹).re` is summable. -/
theorem starkDigamma_summable_heckeZeroMult_mul_re_inv {L : Type*} [Field L] [NumberField L]
    (ψ : PrimitiveRayClassCharacter L) {σ : ℝ} (hσ : 1 ≤ σ) :
    Summable (fun ρ : ℂ ↦ (heckeZeroMult ψ ρ : ℝ) * (((σ : ℂ) - ρ)⁻¹).re) := by
  have hξ_ne : entireHeckeL ψ (σ : ℂ) ≠ 0 :=
    entireHeckeL_ne_zero_of_one_le_re ψ (by simpa using hσ)
  exact summable_heckeZeroMult_mul_re_inv_sub ψ hξ_ne

/-- Exact real-axis Hadamard identity for `heckeL (1 : PrimitiveRayClassCharacter L)` on `σ > 1`. -/
theorem starkDigamma_tsum_heckeZeroMult_eq_real {L : Type*} [Field L] [NumberField L]
    {σ : ℝ} (hσ : 1 < σ) :
    ∑' ρ : ℂ, (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℝ) *
        (((σ : ℂ) - ρ)⁻¹).re =
      1 / (σ - 1) + Real.log ((NumberField.discr L).natAbs : ℝ) / 2 +
        1 / σ + (logDeriv (heckeGammaFactor (1 : PrimitiveRayClassCharacter L)) (σ : ℂ)).re +
        (logDeriv (heckeL (1 : PrimitiveRayClassCharacter L)) (σ : ℂ)).re := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  have hhad := neg_re_logDeriv_heckeL_eq (1 : PrimitiveRayClassCharacter L) hs
  simp only [↓reduceIte, analyticConductor_one] at hhad
  have hpole : (((σ : ℂ)⁻¹ + ((σ : ℂ) - 1)⁻¹)).re = 1 / σ + 1 / (σ - 1) := by
    have h1 : (σ : ℂ)⁻¹ = (((1 / σ : ℝ)) : ℂ) := by
      rw [one_div, Complex.ofReal_inv]
    have h2 : ((σ : ℂ) - 1)⁻¹ = (((1 / (σ - 1) : ℝ)) : ℂ) := by
      rw [one_div, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_inv]
    rw [h1, h2, ← Complex.ofReal_add, Complex.ofReal_re]
  rw [hpole] at hhad
  linarith

/-- **Stark's Exact Hadamard Positivity Inequality** (Stark 1974, Lemma 3): for every number
field `L` with `1 < [L : ℚ]` and every real `σ ∈ (1, 2]`,
`∑' ρ, m_L(ρ) * Re(((σ : ℂ) - ρ)⁻¹) < 1 / (σ - 1) + log |d_L| / 2`. -/
theorem starkDigamma_tsum_heckeZeroMult_lt {L : Type*} [Field L] [NumberField L]
    (hL : 1 < Module.finrank ℚ L) {σ : ℝ} (hσ : σ ∈ Set.Ioc (1 : ℝ) 2) :
    ∑' ρ : ℂ, (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℝ) *
        (((σ : ℂ) - ρ)⁻¹).re <
      1 / (σ - 1) + Real.log ((NumberField.discr L).natAbs : ℝ) / 2 := by
  rw [starkDigamma_tsum_heckeZeroMult_eq_real hσ.1]
  have harch := starkDigamma_inv_add_re_logDeriv_heckeGammaFactor_neg hL hσ
  have hvM := starkDigamma_neg_re_logDeriv_heckeL_one_nonneg (L := L) hσ.1
  linarith

/-- Finite-subset form of Stark's Hadamard positivity inequality: for any `S : Finset ℂ`,
`1 < [L : ℚ]`, and `σ ∈ (1, 2]`,
`∑ ρ ∈ S, m_L(ρ) * ((σ - ρ.re) / ‖(σ : ℂ) - ρ‖ ^ 2) < 1 / (σ - 1) + log |d_L| / 2`. -/
theorem starkDigamma_sum_finset_heckeZeroMult_lt {L : Type*} [Field L] [NumberField L]
    (hL : 1 < Module.finrank ℚ L) {σ : ℝ} (hσ : σ ∈ Set.Ioc (1 : ℝ) 2) (S : Finset ℂ) :
    ∑ ρ ∈ S, (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℝ) *
        ((σ - ρ.re) / ‖(σ : ℂ) - ρ‖ ^ 2) <
      1 / (σ - 1) + Real.log ((NumberField.discr L).natAbs : ℝ) / 2 := by
  have hsum := starkDigamma_summable_heckeZeroMult_mul_re_inv
    (1 : PrimitiveRayClassCharacter L) hσ.1.le
  have hle : ∑ ρ ∈ S, (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℝ) *
        ((σ - ρ.re) / ‖(σ : ℂ) - ρ‖ ^ 2) ≤
      ∑' ρ : ℂ, (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℝ) *
        (((σ : ℂ) - ρ)⁻¹).re := by
    have heq : ∑ ρ ∈ S, (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℝ) *
          ((σ - ρ.re) / ‖(σ : ℂ) - ρ‖ ^ 2) =
        ∑ ρ ∈ S, (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℝ) *
          (((σ : ℂ) - ρ)⁻¹).re := by
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [starkDigamma_re_inv_ofReal_sub]
    rw [heq]
    exact hsum.sum_le_tsum S fun ρ _ ↦
      starkDigamma_heckeZeroMult_mul_re_inv_nonneg (1 : PrimitiveRayClassCharacter L) hσ.1.le ρ
  exact hle.trans_lt (starkDigamma_tsum_heckeZeroMult_lt hL hσ)

/-- Single-real-point specialization of Stark's Hadamard inequality for `β ∈ (0, 1)`. -/
theorem starkDigamma_real_zero_mult_div_lt {L : Type*} [Field L] [NumberField L]
    (hL : 1 < Module.finrank ℚ L) {σ : ℝ} (hσ : σ ∈ Set.Ioc (1 : ℝ) 2)
    {β : ℝ} (hβ1 : β < 1) :
    (heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β : ℂ) : ℝ) / (σ - β) <
      1 / (σ - 1) + Real.log ((NumberField.discr L).natAbs : ℝ) / 2 := by
  have hfin := starkDigamma_sum_finset_heckeZeroMult_lt hL hσ {(β : ℂ)}
  rw [Finset.sum_singleton] at hfin
  have hpos : 0 < σ - β := by linarith [hσ.1]
  have hnorm : ‖(σ : ℂ) - (β : ℂ)‖ = σ - β := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  rw [Complex.ofReal_re, hnorm] at hfin
  have hsimp : (heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β : ℂ) : ℝ) *
      ((σ - β) / (σ - β) ^ 2) =
      (heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β : ℂ) : ℝ) / (σ - β) := by
    field_simp [hpos.ne']
  rwa [hsimp] at hfin

/-- Pair of distinct real zeros specialization of Stark's Hadamard inequality on `(0, 1)`. -/
theorem starkDigamma_two_real_zeros_lt {L : Type*} [Field L] [NumberField L]
    (hL : 1 < Module.finrank ℚ L) {σ : ℝ} (hσ : σ ∈ Set.Ioc (1 : ℝ) 2)
    {β₁ β₂ : ℝ} (hβ₁0 : 0 < β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hne : β₁ ≠ β₂) (hz₁ : dedekindZetaCont L (β₁ : ℂ) = 0)
    (hz₂ : dedekindZetaCont L (β₂ : ℂ) = 0) :
    1 / (σ - β₁) + 1 / (σ - β₂) <
      1 / (σ - 1) + Real.log ((NumberField.discr L).natAbs : ℝ) / 2 := by
  classical
  have hneC : (β₁ : ℂ) ≠ (β₂ : ℂ) := by exact_mod_cast hne
  have hfin := starkDigamma_sum_finset_heckeZeroMult_lt hL hσ ({(β₁ : ℂ), (β₂ : ℂ)} : Finset ℂ)
  rw [Finset.sum_pair hneC] at hfin
  have hm₁_ne : heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β₁ : ℂ) ≠ 0 :=
    (starkDigamma_dedekindZetaCont_eq_zero_iff_heckeZeroMult
      (by simpa using hβ₁0) (by simpa using hβ₁1)).mp hz₁
  have hm₂_ne : heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β₂ : ℂ) ≠ 0 :=
    (starkDigamma_dedekindZetaCont_eq_zero_iff_heckeZeroMult
      (by simpa using hβ₂0) (by simpa using hβ₂1)).mp hz₂
  have hm₁_ge : (1 : ℝ) ≤ (heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β₁ : ℂ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hm₁_ne
  have hm₂_ge : (1 : ℝ) ≤ (heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β₂ : ℂ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hm₂_ne
  have hpos₁ : 0 < σ - β₁ := by linarith [hσ.1]
  have hpos₂ : 0 < σ - β₂ := by linarith [hσ.1]
  have hnorm₁ : ‖(σ : ℂ) - (β₁ : ℂ)‖ = σ - β₁ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hpos₁.le]
  have hnorm₂ : ‖(σ : ℂ) - (β₂ : ℂ)‖ = σ - β₂ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hpos₂.le]
  rw [Complex.ofReal_re, Complex.ofReal_re, hnorm₁, hnorm₂] at hfin
  have hterm₁ : 1 / (σ - β₁) ≤
      (heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β₁ : ℂ) : ℝ) *
        ((σ - β₁) / (σ - β₁) ^ 2) := by
    have heq1 : (σ - β₁) / (σ - β₁) ^ 2 = 1 / (σ - β₁) := by
      field_simp [hpos₁.ne']
    rw [heq1]
    nlinarith [one_div_pos.mpr hpos₁]
  have hterm₂ : 1 / (σ - β₂) ≤
      (heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β₂ : ℂ) : ℝ) *
        ((σ - β₂) / (σ - β₂) ^ 2) := by
    have heq2 : (σ - β₂) / (σ - β₂) ^ 2 = 1 / (σ - β₂) := by
      field_simp [hpos₂.ne']
    rw [heq2]
    nlinarith [one_div_pos.mpr hpos₂]
  linarith

/-- Non-real conjugate pair specialization `{ρ, conj ρ}` of Stark's Hadamard inequality. -/
theorem starkDigamma_complex_conj_pair_lt {L : Type*} [Field L] [NumberField L]
    (hL : 1 < Module.finrank ℚ L) {σ : ℝ} (hσ : σ ∈ Set.Ioc (1 : ℝ) 2)
    {ρ : ℂ} (him : ρ.im ≠ 0) :
    2 * (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℝ) *
        ((σ - ρ.re) / ((σ - ρ.re) ^ 2 + ρ.im ^ 2)) <
      1 / (σ - 1) + Real.log ((NumberField.discr L).natAbs : ℝ) / 2 := by
  classical
  have hne : ρ ≠ conj ρ := by
    intro h
    have h1 := congrArg Complex.im h
    rw [Complex.conj_im] at h1
    exact him (by linarith)
  have hfin := starkDigamma_sum_finset_heckeZeroMult_lt hL hσ ({ρ, conj ρ} : Finset ℂ)
  rw [Finset.sum_pair hne] at hfin
  have hmult_conj : heckeZeroMult (1 : PrimitiveRayClassCharacter L) (conj ρ) =
      heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ := by
    rw [heckeZeroMult_conj, PrimitiveRayClassCharacter.inv_one]
  have hnorm_sq : ∀ w : ℂ, ‖(σ : ℂ) - w‖ ^ 2 = (σ - w.re) ^ 2 + w.im ^ 2 := by
    intro w
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re,
      Complex.sub_im, Complex.ofReal_im, zero_sub]
    ring
  rw [hmult_conj, hnorm_sq ρ, hnorm_sq (conj ρ), Complex.conj_re, Complex.conj_im, neg_sq] at hfin
  linarith

/-- Stark's discriminant-scaled real-axis test point `1 + c / log |d_L|`. -/
def starkDigammaTestPoint (L : Type*) [Field L] [NumberField L] (c : ℝ) : ℝ :=
  1 + c / Real.log ((NumberField.discr L).natAbs : ℝ)

@[simp]
theorem starkDigamma_testPoint_zero (L : Type*) [Field L] [NumberField L] :
    starkDigammaTestPoint L 0 = 1 := by
  simp [starkDigammaTestPoint]

/-- For every number field `L` with `1 < [L : ℚ]` and every `c ∈ (0, 1]`, Stark's test point
`starkDigammaTestPoint L c` lies in `Set.Ioc 1 2`. -/
theorem starkDigamma_testPoint_mem_Ioc {L : Type*} [Field L] [NumberField L]
    (hL : 1 < Module.finrank ℚ L) {c : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1) :
    starkDigammaTestPoint L c ∈ Set.Ioc (1 : ℝ) 2 := by
  have hlog : 1 < Real.log ((NumberField.discr L).natAbs : ℝ) :=
    one_lt_log_natAbs_discr_of_one_lt_finrank hL
  have hlog_pos : 0 < Real.log ((NumberField.discr L).natAbs : ℝ) := zero_lt_one.trans hlog
  unfold starkDigammaTestPoint
  refine ⟨?_, ?_⟩
  · have hpos : 0 < c / Real.log ((NumberField.discr L).natAbs : ℝ) := div_pos hc.1 hlog_pos
    linarith
  · have hle1 : c / Real.log ((NumberField.discr L).natAbs : ℝ) ≤ 1 := by
      rw [div_le_one hlog_pos]
      exact hc.2.trans hlog.le
    linarith

/-- Evaluation of Stark's infinite Hadamard inequality at `σ = starkDigammaTestPoint L c` for
`c ∈ (0, 1]`. -/
theorem starkDigamma_tsum_at_testPoint_lt {L : Type*} [Field L] [NumberField L]
    (hL : 1 < Module.finrank ℚ L) {c : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1) :
    ∑' ρ : ℂ, (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℝ) *
        (((starkDigammaTestPoint L c : ℂ) - ρ)⁻¹).re <
      (1 / c + 1 / 2) * Real.log ((NumberField.discr L).natAbs : ℝ) := by
  have hmem := starkDigamma_testPoint_mem_Ioc (L := L) hL hc
  have hmain := starkDigamma_tsum_heckeZeroMult_lt hL hmem
  have hlog : 1 < Real.log ((NumberField.discr L).natAbs : ℝ) :=
    one_lt_log_natAbs_discr_of_one_lt_finrank hL
  have hlog_ne : Real.log ((NumberField.discr L).natAbs : ℝ) ≠ 0 :=
    (zero_lt_one.trans hlog).ne'
  have hrhs : 1 / (starkDigammaTestPoint L c - 1) +
      Real.log ((NumberField.discr L).natAbs : ℝ) / 2 =
      (1 / c + 1 / 2) * Real.log ((NumberField.discr L).natAbs : ℝ) := by
    unfold starkDigammaTestPoint
    have hsub : 1 + c / Real.log ((NumberField.discr L).natAbs : ℝ) - 1 =
        c / Real.log ((NumberField.discr L).natAbs : ℝ) := by ring
    rw [hsub]
    field_simp [hc.1.ne', hlog_ne]
  rwa [hrhs] at hmain

/-- Evaluation of Stark's finite-subset Hadamard inequality at `σ = starkDigammaTestPoint L c`
for `c ∈ (0, 1]`. -/
theorem starkDigamma_sum_finset_at_testPoint_lt {L : Type*} [Field L] [NumberField L]
    (hL : 1 < Module.finrank ℚ L) {c : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1) (S : Finset ℂ) :
    ∑ ρ ∈ S, (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℝ) *
        ((starkDigammaTestPoint L c - ρ.re) /
          ‖(starkDigammaTestPoint L c : ℂ) - ρ‖ ^ 2) <
      (1 / c + 1 / 2) * Real.log ((NumberField.discr L).natAbs : ℝ) := by
  have hmem := starkDigamma_testPoint_mem_Ioc (L := L) hL hc
  have hmain := starkDigamma_sum_finset_heckeZeroMult_lt hL hmem S
  have hlog : 1 < Real.log ((NumberField.discr L).natAbs : ℝ) :=
    one_lt_log_natAbs_discr_of_one_lt_finrank hL
  have hlog_ne : Real.log ((NumberField.discr L).natAbs : ℝ) ≠ 0 :=
    (zero_lt_one.trans hlog).ne'
  have hrhs : 1 / (starkDigammaTestPoint L c - 1) +
      Real.log ((NumberField.discr L).natAbs : ℝ) / 2 =
      (1 / c + 1 / 2) * Real.log ((NumberField.discr L).natAbs : ℝ) := by
    unfold starkDigammaTestPoint
    have hsub : 1 + c / Real.log ((NumberField.discr L).natAbs : ℝ) - 1 =
        c / Real.log ((NumberField.discr L).natAbs : ℝ) := by ring
    rw [hsub]
    field_simp [hc.1.ne', hlog_ne]
  rwa [hrhs] at hmain

/-- Unit-scale specialization (`c = 1`): at `σ = 1 + 1 / log |d_L|`, the full zero sum is
strictly less than `(3 / 2) * log |d_L|`. -/
theorem starkDigamma_tsum_at_unit_testPoint_lt {L : Type*} [Field L] [NumberField L]
    (hL : 1 < Module.finrank ℚ L) :
    ∑' ρ : ℂ, (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℝ) *
        (((starkDigammaTestPoint L 1 : ℂ) - ρ)⁻¹).re <
      (3 / 2 : ℝ) * Real.log ((NumberField.discr L).natAbs : ℝ) := by
  have hc : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_refl 1⟩
  have h := starkDigamma_tsum_at_testPoint_lt (L := L) hL hc
  have h1 : (1 : ℝ) / 1 + 1 / 2 = 3 / 2 := by norm_num
  rwa [h1] at h

end StarkHadamard

/-! ### 4. Concrete Quadratic Witnesses and Boundary Sharpness -/

section WitnessesAndSharpness

/-- Explicit evaluation and strict negativity for the imaginary quadratic signature
`(r₁, r₂) = (0, 1)` on `(1, 2]`. -/
theorem starkDigamma_archimedeanSum_imag_quadratic_lt {σ : ℝ} (hσ : σ ∈ Set.Ioc (1 : ℝ) 2) :
    starkDigammaArchimedeanSum 0 1 σ < -1 ∧
      1 / σ + starkDigammaArchimedeanSum 0 1 σ < 0 := by
  have hσ0 : σ ∈ Set.Ioc (0 : ℝ) 2 := ⟨zero_lt_one.trans hσ.1, hσ.2⟩
  have h1 : starkDigammaArchimedeanSum 0 1 σ < -1 := by
    rw [starkDigamma_archimedeanSum_zero_left, Nat.cast_one, one_mul]
    exact starkDigamma_re_logDeriv_GammaC_lt_neg_one hσ0
  have hinv : 1 / σ < 1 := (div_lt_one (zero_lt_one.trans hσ.1)).mpr hσ.1
  exact ⟨h1, by linarith⟩

/-- Explicit evaluation and strict negativity for the real quadratic signature
`(r₁, r₂) = (2, 0)` on `(1, 2]`. -/
theorem starkDigamma_archimedeanSum_real_quadratic_lt {σ : ℝ} (hσ : σ ∈ Set.Ioc (1 : ℝ) 2) :
    starkDigammaArchimedeanSum 2 0 σ < -(3 / 2 : ℝ) ∧
      1 / σ + starkDigammaArchimedeanSum 2 0 σ < -(1 / 2 : ℝ) := by
  have hσ0 : σ ∈ Set.Ioc (0 : ℝ) 2 := ⟨zero_lt_one.trans hσ.1, hσ.2⟩
  have h1 : starkDigammaArchimedeanSum 2 0 σ < -(3 / 2 : ℝ) := by
    rw [starkDigamma_archimedeanSum_zero_right, Nat.cast_ofNat]
    linarith [starkDigamma_re_logDeriv_GammaR_lt_neg_three_quarters hσ0]
  have hinv : 1 / σ < 1 := (div_lt_one (zero_lt_one.trans hσ.1)).mpr hσ.1
  exact ⟨h1, by linarith⟩

/-- `-1` is not a square in `ℚ`, equipping `QuadraticAlgebra ℚ (-1) 0` with its canonical
number-field structure. -/
theorem starkDigamma_fact_not_isSquare_neg_one_rat : Fact (¬ IsSquare (-1 : ℚ)) := by
  refine ⟨?_⟩
  rintro ⟨r, hr⟩
  nlinarith [mul_self_nonneg r]

attribute [local instance] starkDigamma_fact_not_isSquare_neg_one_rat

/-- `2` is not a square in `ℚ`, equipping `QuadraticAlgebra ℚ 2 0` with its canonical
number-field structure. -/
theorem starkDigamma_fact_not_isSquare_two_rat : Fact (¬ IsSquare (2 : ℚ)) := by
  refine ⟨?_⟩
  have hnot_int : ¬ IsSquare (2 : ℤ) := by
    rintro ⟨r, hr⟩
    rcases le_or_gt r (-2) with h1 | h1
    · nlinarith
    · rcases le_or_gt r 1 with h2 | h2
      · interval_cases r
        · norm_num at hr
        · norm_num at hr
        · norm_num at hr
      · nlinarith
  exact (Rat.isSquare_intCast_iff (z := (2 : ℤ))).not.mpr hnot_int

attribute [local instance] starkDigamma_fact_not_isSquare_two_rat

/-- Concrete imaginary quadratic witness `QuadraticAlgebra ℚ (-1) 0` (`ℚ(i)`): degree `2`,
signature `(r₁, r₂) = (0, 1)`, test-point membership, and strict archimedean-pole negativity. -/
theorem starkDigamma_gaussianRat_signature_and_negativity {σ : ℝ}
    (hσ : σ ∈ Set.Ioc (1 : ℝ) 2) :
    Module.finrank ℚ (QuadraticAlgebra ℚ (-1) 0) = 2 ∧
      nrRealPlaces (QuadraticAlgebra ℚ (-1) 0) = 0 ∧
      nrComplexPlaces (QuadraticAlgebra ℚ (-1) 0) = 1 ∧
      starkDigammaTestPoint (QuadraticAlgebra ℚ (-1) 0) 1 ∈ Set.Ioc (1 : ℝ) 2 ∧
      1 / σ + (logDeriv (heckeGammaFactor
        (1 : PrimitiveRayClassCharacter (QuadraticAlgebra ℚ (-1) 0))) (σ : ℂ)).re < 0 := by
  have hdeg : Module.finrank ℚ (QuadraticAlgebra ℚ (-1) 0) = 2 :=
    QuadraticAlgebra.finrank_eq_two (-1 : ℚ) 0
  have hgt1 : 1 < Module.finrank ℚ (QuadraticAlgebra ℚ (-1) 0) := by
    omega
  have htc : IsTotallyComplex (QuadraticAlgebra ℚ (-1) 0) :=
    QuadraticAlgebra.isTotallyComplex_iff.mpr (by norm_num)
  have hr1 : nrRealPlaces (QuadraticAlgebra ℚ (-1) 0) = 0 :=
    @NumberField.IsTotallyComplex.nrRealPlaces_eq_zero (QuadraticAlgebra ℚ (-1) 0) _ _ htc
  have hr2 : nrComplexPlaces (QuadraticAlgebra ℚ (-1) 0) = 1 :=
    @NumberField.InfinitePlace.nrComplexPlaces_eq_one_of_finrank_eq_two
      (QuadraticAlgebra ℚ (-1) 0) _ _ htc hdeg
  refine ⟨hdeg, hr1, hr2, ?_, ?_⟩
  · exact starkDigamma_testPoint_mem_Ioc hgt1 ⟨zero_lt_one, le_refl 1⟩
  · exact starkDigamma_inv_add_re_logDeriv_heckeGammaFactor_neg hgt1 hσ

/-- Concrete Stark Hadamard inequality for the Gaussian rational field
`QuadraticAlgebra ℚ (-1) 0`. -/
theorem starkDigamma_gaussianRat_hadamard_lt {σ : ℝ} (hσ : σ ∈ Set.Ioc (1 : ℝ) 2) :
    ∑' ρ : ℂ,
        (heckeZeroMult (1 : PrimitiveRayClassCharacter (QuadraticAlgebra ℚ (-1) 0)) ρ : ℝ) *
          (((σ : ℂ) - ρ)⁻¹).re <
      1 / (σ - 1) +
        Real.log ((NumberField.discr (QuadraticAlgebra ℚ (-1) 0)).natAbs : ℝ) / 2 := by
  have hdeg : Module.finrank ℚ (QuadraticAlgebra ℚ (-1) 0) = 2 :=
    QuadraticAlgebra.finrank_eq_two (-1 : ℚ) 0
  have hgt1 : 1 < Module.finrank ℚ (QuadraticAlgebra ℚ (-1) 0) := by
    omega
  exact starkDigamma_tsum_heckeZeroMult_lt hgt1 hσ

/-- Concrete real quadratic witness `QuadraticAlgebra ℚ 2 0` (`ℚ(√2)`): degree `2`, signature
`(r₁, r₂) = (2, 0)`, test-point membership, and archimedean-pole negativity `< -1/2`. -/
theorem starkDigamma_sqrtTwoRat_signature_and_negativity {σ : ℝ}
    (hσ : σ ∈ Set.Ioc (1 : ℝ) 2) :
    Module.finrank ℚ (QuadraticAlgebra ℚ 2 0) = 2 ∧
      nrRealPlaces (QuadraticAlgebra ℚ 2 0) = 2 ∧
      nrComplexPlaces (QuadraticAlgebra ℚ 2 0) = 0 ∧
      starkDigammaTestPoint (QuadraticAlgebra ℚ 2 0) 1 ∈ Set.Ioc (1 : ℝ) 2 ∧
      1 / σ + (logDeriv (heckeGammaFactor
        (1 : PrimitiveRayClassCharacter (QuadraticAlgebra ℚ 2 0))) (σ : ℂ)).re < -(1 / 2 : ℝ) := by
  have hdeg : Module.finrank ℚ (QuadraticAlgebra ℚ 2 0) = 2 :=
    QuadraticAlgebra.finrank_eq_two (2 : ℚ) 0
  have hgt1 : 1 < Module.finrank ℚ (QuadraticAlgebra ℚ 2 0) := by
    omega
  have hω : (QuadraticAlgebra.omega : QuadraticAlgebra ℚ 2 0) ^ 2 =
      algebraMap ℚ (QuadraticAlgebra ℚ 2 0) (2 : ℚ) := by
    simp [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  have htr : IsTotallyReal (QuadraticAlgebra ℚ 2 0) :=
    NumberField.isTotallyReal_of_sq_ratCast_of_nonneg hω QuadraticAlgebra.adjoin_omega_eq_top
      (by norm_num)
  have hr2 : nrComplexPlaces (QuadraticAlgebra ℚ 2 0) = 0 :=
    @NumberField.IsTotallyReal.nrComplexPlaces_eq_zero (QuadraticAlgebra ℚ 2 0) _ _ htr
  have hr1 : nrRealPlaces (QuadraticAlgebra ℚ 2 0) = 2 := by
    have hf := @NumberField.IsTotallyReal.finrank (QuadraticAlgebra ℚ 2 0) _ _ htr
    omega
  refine ⟨hdeg, hr1, hr2, ?_, ?_⟩
  · exact starkDigamma_testPoint_mem_Ioc hgt1 ⟨zero_lt_one, le_refl 1⟩
  · rw [starkDigamma_re_logDeriv_heckeGammaFactor_one_eq (zero_lt_one.trans hσ.1), hr1, hr2]
    exact (starkDigamma_archimedeanSum_real_quadratic_lt hσ).2

/-- Concrete Stark Hadamard inequality for the real quadratic field `QuadraticAlgebra ℚ 2 0`. -/
theorem starkDigamma_sqrtTwoRat_hadamard_lt {σ : ℝ} (hσ : σ ∈ Set.Ioc (1 : ℝ) 2) :
    ∑' ρ : ℂ,
        (heckeZeroMult (1 : PrimitiveRayClassCharacter (QuadraticAlgebra ℚ 2 0)) ρ : ℝ) *
          (((σ : ℂ) - ρ)⁻¹).re <
      1 / (σ - 1) +
        Real.log ((NumberField.discr (QuadraticAlgebra ℚ 2 0)).natAbs : ℝ) / 2 := by
  have hdeg : Module.finrank ℚ (QuadraticAlgebra ℚ 2 0) = 2 :=
    QuadraticAlgebra.finrank_eq_two (2 : ℚ) 0
  have hgt1 : 1 < Module.finrank ℚ (QuadraticAlgebra ℚ 2 0) := by
    omega
  exact starkDigamma_tsum_heckeZeroMult_lt hgt1 hσ

private theorem log_pi_lt_seven_sixths : Real.log Real.pi < (7 / 6 : ℝ) := by
  have hpi_lt : Real.pi < (63 / 20 : ℝ) := by
    linarith [Real.pi_lt_d2]
  have hexp_gt : (2718 / 1000 : ℝ) < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have hpow6 : (63 / 20 : ℝ) ^ 6 < (Real.exp (7 / 6 : ℝ)) ^ 6 := by
    have hnum : (63 / 20 : ℝ) ^ 6 < (2718 / 1000 : ℝ) ^ 7 := by norm_num
    have hpow7 : (2718 / 1000 : ℝ) ^ 7 < (Real.exp 1) ^ 7 :=
      pow_lt_pow_left₀ hexp_gt (by norm_num) (by norm_num)
    have hexp7 : (Real.exp 1) ^ 7 = (Real.exp (7 / 6 : ℝ)) ^ 6 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      norm_num
    exact (hnum.trans hpow7).trans_eq hexp7
  have hlt_exp : Real.pi < Real.exp (7 / 6 : ℝ) := by
    have h63 : (63 / 20 : ℝ) < Real.exp (7 / 6 : ℝ) :=
      lt_of_pow_lt_pow_left₀ 6 (Real.exp_nonneg _) hpow6
    exact hpi_lt.trans h63
  rw [Real.log_lt_iff_lt_exp Real.pi_pos]
  exact hlt_exp

/-- Sharpness at large real `σ = 8 > 2`: `(logDeriv Gammaℝ (8 : ℂ)).re > 0`. -/
theorem starkDigamma_re_logDeriv_GammaR_eight_pos :
    0 < (logDeriv Gammaℝ (8 : ℂ)).re := by
  have h8 : (((8 : ℝ) : ℂ)) = (8 : ℂ) := by norm_num
  rw [← h8, starkDigamma_re_logDeriv_GammaR_eq (by norm_num : (0 : ℝ) < 8)]
  have hhalf : (8 : ℝ) / 2 = 1 + (3 : ℕ) := by norm_num
  rw [hhalf, Real.digamma_apply_add_nat (real_ne_neg_nat_of_pos zero_lt_one) 3, Real.digamma_one]
  have hharm : ∑ k ∈ Finset.range 3, ((1 : ℝ) + (k : ℝ))⁻¹ = 11 / 6 := by
    simp [Finset.sum_range_succ]
    norm_num
  rw [hharm]
  have hγ : Real.eulerMascheroniConstant < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
  have hlog : Real.log Real.pi < 7 / 6 := log_pi_lt_seven_sixths
  linarith

/-- Sharpness at large real `σ = 8 > 2`: `(logDeriv Gammaℂ (8 : ℂ)).re > 0`. -/
theorem starkDigamma_re_logDeriv_GammaC_eight_pos :
    0 < (logDeriv Gammaℂ (8 : ℂ)).re := by
  have h8 : (((8 : ℝ) : ℂ)) = (8 : ℂ) := by norm_num
  rw [← h8, starkDigamma_re_logDeriv_GammaC_eq (by norm_num : (0 : ℝ) < 8)]
  have hdig8 : Real.log 7 ≤ Real.digamma 8 := by
    have h := (Real.digamma_le_log_le (by norm_num : (0 : ℝ) < 7)).2
    rwa [show (7 : ℝ) + 1 = 8 by norm_num] at h
  have h2pi_lt : 2 * Real.pi < 7 := by
    linarith [Real.pi_lt_d2]
  have hlog_lt : Real.log (2 * Real.pi) < Real.log 7 :=
    Real.log_lt_log (by positivity) h2pi_lt
  linarith

/-- Upper-endpoint sharpness of `(1, 2]`: at `σ = 8`, for EVERY number field `L`, both
`Re(γ_1'/γ_1(8))` and `1 / 8 + Re(γ_1'/γ_1(8))` are strictly positive. -/
theorem starkDigamma_archimedean_pos_at_eight (L : Type*) [Field L] [NumberField L] :
    0 < starkDigammaArchimedeanSum (nrRealPlaces L) (nrComplexPlaces L) 8 ∧
      0 < (logDeriv (heckeGammaFactor (1 : PrimitiveRayClassCharacter L)) (8 : ℂ)).re ∧
      0 < 1 / (8 : ℝ) +
        (logDeriv (heckeGammaFactor (1 : PrimitiveRayClassCharacter L)) (8 : ℂ)).re := by
  have hdeg : nrRealPlaces L + 2 * nrComplexPlaces L = Module.finrank ℚ L :=
    NumberField.InfinitePlace.card_add_two_mul_card_eq_rank L
  have hpos_deg : 0 < nrRealPlaces L + 2 * nrComplexPlaces L := by
    rw [hdeg]
    exact Module.finrank_pos
  have hR := starkDigamma_re_logDeriv_GammaR_eight_pos
  have hC := starkDigamma_re_logDeriv_GammaC_eight_pos
  have h8c : (((8 : ℝ) : ℂ)) = (8 : ℂ) := by norm_num
  have hsum_pos : 0 < starkDigammaArchimedeanSum (nrRealPlaces L) (nrComplexPlaces L) 8 := by
    unfold starkDigammaArchimedeanSum
    rw [h8c]
    rcases Nat.eq_zero_or_pos (nrRealPlaces L) with hr1 | hr1
    · have hr2 : 0 < nrComplexPlaces L := by omega
      have hr2_pos : (0 : ℝ) < (nrComplexPlaces L : ℝ) := Nat.cast_pos.mpr hr2
      rw [hr1, Nat.cast_zero, zero_mul, zero_add]
      exact mul_pos hr2_pos hC
    · have hr1_pos : (0 : ℝ) < (nrRealPlaces L : ℝ) := Nat.cast_pos.mpr hr1
      have hr2_nn : (0 : ℝ) ≤ (nrComplexPlaces L : ℝ) := Nat.cast_nonneg _
      have hterm2 : 0 ≤ (nrComplexPlaces L : ℝ) * (logDeriv Gammaℂ (8 : ℂ)).re :=
        mul_nonneg hr2_nn hC.le
      linarith [mul_pos hr1_pos hR]
  have heq : (logDeriv (heckeGammaFactor (1 : PrimitiveRayClassCharacter L)) (8 : ℂ)).re =
      starkDigammaArchimedeanSum (nrRealPlaces L) (nrComplexPlaces L) 8 := by
    rw [← h8c]
    exact starkDigamma_re_logDeriv_heckeGammaFactor_one_eq (by norm_num : (0 : ℝ) < 8)
  refine ⟨hsum_pos, ?_, ?_⟩
  · rwa [heq]
  · rw [heq]
    linarith

/-- Degree-`1` sharpness obstruction at `L = ℚ`: `[ℚ : ℚ] = 1`, `(r₁, r₂) = (1, 0)`,
`log |d_ℚ| = 0` so `starkDigammaTestPoint ℚ c = 1 ∉ Set.Ioc 1 2` for every `c : ℝ`, and at
`σ = 2 ∈ Set.Ioc 1 2` one has `Re(γ_1'/γ_1(2)) > -1`. -/
theorem starkDigamma_rat_degree_one_obstruction (c : ℝ) :
    Module.finrank ℚ ℚ = 1 ∧
      Real.log ((NumberField.discr ℚ).natAbs : ℝ) = 0 ∧
      starkDigammaTestPoint ℚ c ∉ Set.Ioc (1 : ℝ) 2 ∧
      -1 < (logDeriv (heckeGammaFactor (1 : PrimitiveRayClassCharacter ℚ)) (2 : ℂ)).re := by
  have hdeg : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  have hdiscr : Real.log ((NumberField.discr ℚ).natAbs : ℝ) = 0 := by
    rw [NumberField.discr_rat]
    simp
  have htest : starkDigammaTestPoint ℚ c ∉ Set.Ioc (1 : ℝ) 2 := by
    unfold starkDigammaTestPoint
    rw [hdiscr, div_zero, add_zero]
    intro hmem
    exact lt_irrefl 1 hmem.1
  have hr2 : nrComplexPlaces ℚ = 0 := NumberField.IsTotallyReal.nrComplexPlaces_eq_zero ℚ
  have hr1 : nrRealPlaces ℚ = 1 := by
    have hf := NumberField.IsTotallyReal.finrank ℚ
    omega
  have h2c : (((2 : ℝ) : ℂ)) = (2 : ℂ) := by norm_num
  have hgt : -1 < (logDeriv (heckeGammaFactor (1 : PrimitiveRayClassCharacter ℚ)) (2 : ℂ)).re := by
    rw [← h2c, starkDigamma_re_logDeriv_heckeGammaFactor_one_eq zero_lt_two, hr1, hr2]
    rw [starkDigamma_archimedeanSum_zero_right, Nat.cast_one, one_mul]
    rw [starkDigamma_re_logDeriv_GammaR_eq zero_lt_two]
    rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.digamma_one]
    have hγ : Real.eulerMascheroniConstant < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
    have hpi : Real.log Real.pi < 7 / 6 := log_pi_lt_seven_sixths
    linarith
  exact ⟨hdeg, hdiscr, htest, hgt⟩

/-- Lower-endpoint sharpness of `(1, 2]`: for every number field `L` with `1 < [L : ℚ]`, setting
`σ = 1 - 1 / log |d_L|` places `σ ∈ (0, 1)` (`σ ∉ (1, 2]`) and makes Stark's right-hand side
`1 / (σ - 1) + log |d_L| / 2 = -log |d_L| / 2 < 0` strictly negative. -/
theorem starkDigamma_left_of_one_rhs_neg {L : Type*} [Field L] [NumberField L]
    (hL : 1 < Module.finrank ℚ L) :
    let σ : ℝ := 1 - 1 / Real.log ((NumberField.discr L).natAbs : ℝ)
    σ ∈ Set.Ioo (0 : ℝ) 1 ∧
      1 / (σ - 1) + Real.log ((NumberField.discr L).natAbs : ℝ) / 2 < 0 := by
  intro σ
  have hlog : 1 < Real.log ((NumberField.discr L).natAbs : ℝ) :=
    one_lt_log_natAbs_discr_of_one_lt_finrank hL
  have hlog_pos : 0 < Real.log ((NumberField.discr L).natAbs : ℝ) := zero_lt_one.trans hlog
  have hinv_pos : 0 < 1 / Real.log ((NumberField.discr L).natAbs : ℝ) :=
    one_div_pos.mpr hlog_pos
  have hinv_lt : 1 / Real.log ((NumberField.discr L).natAbs : ℝ) < 1 :=
    (div_lt_one hlog_pos).mpr hlog
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · dsimp [σ]
    linarith
  · dsimp [σ]
    linarith
  · have hval : 1 / (σ - 1) + Real.log ((NumberField.discr L).natAbs : ℝ) / 2 =
        -Real.log ((NumberField.discr L).natAbs : ℝ) / 2 := by
      dsimp [σ]
      have hsub : 1 - 1 / Real.log ((NumberField.discr L).natAbs : ℝ) - 1 =
          -(1 / Real.log ((NumberField.discr L).natAbs : ℝ)) := by ring
      rw [hsub]
      field_simp [hlog_pos.ne']
      ring
    rw [hval]
    linarith

end WitnessesAndSharpness

end NumberField.StarkLagarias

end

end
