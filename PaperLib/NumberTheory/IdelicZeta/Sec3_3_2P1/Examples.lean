/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_2P1.InfinitePlaceZeta
public import Mathlib.NumberTheory.Cyclotomic.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings

/-!
# Concrete Number-Field Witnesses and Sharpness Checks for Archimedean Local Zeta Functions

This module instantiates the archimedean local zeta theory on genuine number fields — the rational
field $\mathbb{Q}$ at its unique real infinite place and the Gaussian cyclotomic field
$\mathbb{Q}(\zeta_4) = \mathrm{CyclotomicField}\ 4\ \mathbb{Q}$ at its complex infinite place —
verifying joint intended-domain non-vacuity and sharpness of the pole and residue classifications:

1. **Real infinite place of $\mathbb{Q}$**:
   - The even Gaussian on $\mathbb{Q}_\infty$ evaluates $Z_\infty(f, \lvert \cdot \rvert_\infty^s)$
     to $\Gamma_{\mathbb{R}}(s)$ on $\mathrm{Re}(s) > 0$, agrees with the multiplicative Tamagawa
     Haar integral, and has residue $2$ at $s = 0$.
   - The odd Gaussian on $\mathbb{Q}_\infty$ cancels the potential pole at $s = 0$ on the even
     component (residue $0$) while realizing the simple pole at $s = -1$ on the odd component
     $\Omega(\mathbb{Q}_\infty^\times)(\mathrm{sgn})$ with residue $2$.
   - Negative benchmark: $s = -1$ is not a pole of the even component for any Schwartz function.
2. **Complex infinite place of $\mathbb{Q}(\zeta_4)$**:
   - $\mathrm{CyclotomicField}\ 4\ \mathbb{Q}$ is totally complex with a nonempty set of complex
     infinite places.
   - The complex Gaussian on $\mathbb{Q}(\zeta_4)_v$ evaluates
     $Z_v(f, \lvert \cdot \rvert_v^s)$ to $(2\pi)^{1 - s} \Gamma(s)$ on $\mathrm{Re}(s) > 0$
     and has residue $2\pi$ at $s = 0$.
   - Sharpness at $s = -1/2$: $s = -1/2$ is not a pole on the $r = 0$ component for any Schwartz
     function, whereas on the $r = 1$ component it is a simple pole with residue $2\pi$ realized
     by `infinitePlaceComplexPoleWitness hv 0 1`.

## Main definitions

* `NumberField.IdelicZeta.ratGaussianEven`, `ratGaussianOdd`: canonical even and odd Gaussians on
  the archimedean completion $\mathbb{Q}_\infty$.
* `NumberField.IdelicZeta.cyclotomic4GaussianZero`: canonical Gaussian on the complex completion
  of $\mathbb{Q}(\zeta_4)$.

## Main results

* `NumberField.IdelicZeta.localZetaInfinitePlace_rat_gaussianEven_eq_Gammaℝ`:
  $Z_\infty(f_0, \lvert \cdot \rvert_\infty^s) = \Gamma_{\mathbb{R}}(s)$ on $\mathrm{Re}(s) > 0$.
* `NumberField.IdelicZeta.residue_localZetaInfinitePlace_rat_gaussianEven_zero`,
  `residue_localZetaInfinitePlace_rat_gaussianOdd_zero`,
  `residue_localZetaInfinitePlace_rat_gaussianOdd_neg_one`: explicit residue realizations and
  cancellation on $\mathbb{Q}_\infty$.
* `NumberField.IdelicZeta.meromorphicOrderAt_localZetaInfinitePlace_rat_even_neg_one_nonneg`:
  non-pole verification at $s = -1$ on the even component of $\mathbb{Q}_\infty$.
* `NumberField.IdelicZeta.nonempty_infinitePlace_cyclotomic4`,
  `isComplex_infinitePlace_cyclotomic4`: existence and complexity of infinite places of
  $\mathbb{Q}(\zeta_4)$.
* `NumberField.IdelicZeta.localZetaInfinitePlace_cyclotomic4_gaussianZero`,
  `residue_localZetaInfinitePlace_cyclotomic4_gaussianZero_zero`,
  `meromorphicOrderAt_localZetaInfinitePlace_cyclotomic4_zero_neg_half_nonneg`,
  `residue_localZetaInfinitePlace_cyclotomic4_one_neg_half`: Gaussian evaluation, leading residue,
  and pole-locus sharpness at $s = -1/2$ on $\mathbb{Q}(\zeta_4)$.
-/

public section
noncomputable section

open Complex NumberField NumberField.InfinitePlace TauCeti.Contour
open scoped SchwartzMap

namespace NumberField.IdelicZeta

/-! ### Real Infinite Place of `ℚ` -/

/-- The canonical even Gaussian `x ↦ exp(-π x²)` transported to
`𝓢(Rat.infinitePlace.Completion, ℂ)`. -/
def ratGaussianEven : 𝓢(Rat.infinitePlace.Completion, ℂ) :=
  (schwartzEquivReal Rat.isReal_infinitePlace).symm gaussianRealEven

/-- Applying `schwartzEquivReal` to `ratGaussianEven` recovers `gaussianRealEven`. -/
@[simp]
theorem schwartzEquivReal_ratGaussianEven :
    schwartzEquivReal Rat.isReal_infinitePlace ratGaussianEven = gaussianRealEven := by
  rw [ratGaussianEven, ContinuousLinearEquiv.apply_symm_apply]

/-- The canonical odd Gaussian `x ↦ x * exp(-π x²)` transported to
`𝓢(Rat.infinitePlace.Completion, ℂ)`. -/
def ratGaussianOdd : 𝓢(Rat.infinitePlace.Completion, ℂ) :=
  (schwartzEquivReal Rat.isReal_infinitePlace).symm gaussianRealOdd

/-- Applying `schwartzEquivReal` to `ratGaussianOdd` recovers `gaussianRealOdd`. -/
@[simp]
theorem schwartzEquivReal_ratGaussianOdd :
    schwartzEquivReal Rat.isReal_infinitePlace ratGaussianOdd = gaussianRealOdd := by
  rw [ratGaussianOdd, ContinuousLinearEquiv.apply_symm_apply]

/-- On `0 < s.re`, the local zeta function of `ℚ` at `Rat.infinitePlace` evaluated on
`ratGaussianEven` equals `Gammaℝ s`. -/
theorem localZetaInfinitePlace_rat_gaussianEven_eq_Gammaℝ {s : ℂ} (hs : 0 < s.re) :
    localZetaInfinitePlace Rat.infinitePlace ratGaussianEven
        (realPlaceQuasiChar Rat.isReal_infinitePlace 0 s) =
      Gammaℝ s := by
  rw [localZetaInfinitePlace_realPlaceQuasiChar, schwartzEquivReal_ratGaussianEven,
    localZetaReal_eq_int_of_re_pos _ 0 hs]
  exact localZetaRealInt_gaussianRealEven hs

/-- On `0 < s.re`, the local zeta function of `ℚ` at `Rat.infinitePlace` evaluated on
`ratGaussianOdd` on the odd component equals `Gammaℝ (s + 1)`. -/
theorem localZetaInfinitePlace_rat_gaussianOdd_eq_Gammaℝ {s : ℂ} (hs : 0 < s.re) :
    localZetaInfinitePlace Rat.infinitePlace ratGaussianOdd
        (realPlaceQuasiChar Rat.isReal_infinitePlace 1 s) =
      Gammaℝ (s + 1) := by
  rw [localZetaInfinitePlace_realPlaceQuasiChar, schwartzEquivReal_ratGaussianOdd,
    localZetaReal_eq_int_of_re_pos _ 1 hs]
  exact localZetaRealInt_gaussianRealOdd hs

/-- At the real infinite place of `ℚ`, the even Gaussian realizes a simple pole at `s = 0` with
residue `2`. -/
theorem residue_localZetaInfinitePlace_rat_gaussianEven_zero :
    residue (fun s ↦ localZetaInfinitePlace Rat.infinitePlace ratGaussianEven
      (realPlaceQuasiChar Rat.isReal_infinitePlace 0 s)) 0 = 2 := by
  rw [residue_localZetaInfinitePlace_realEven_zero Rat.isReal_infinitePlace ratGaussianEven]
  simp [ratGaussianEven, gaussianRealEven_apply]

/-- Sharpness check on `ℚ`: the odd Gaussian vanishes at `0`, so the residue at `s = 0` on the
even component vanishes. -/
theorem residue_localZetaInfinitePlace_rat_gaussianOdd_zero :
    residue (fun s ↦ localZetaInfinitePlace Rat.infinitePlace ratGaussianOdd
      (realPlaceQuasiChar Rat.isReal_infinitePlace 0 s)) 0 = 0 := by
  rw [residue_localZetaInfinitePlace_realEven_zero Rat.isReal_infinitePlace ratGaussianOdd]
  simp [ratGaussianOdd, gaussianRealOdd_apply]

/-- At the real infinite place of `ℚ`, the odd Gaussian realizes a simple pole at `s = -1` on
the odd component `Ω(ℚ_∞ˣ)(sgn)` with residue `2`. -/
theorem residue_localZetaInfinitePlace_rat_gaussianOdd_neg_one :
    residue (fun s ↦ localZetaInfinitePlace Rat.infinitePlace ratGaussianOdd
      (realPlaceQuasiChar Rat.isReal_infinitePlace 1 s)) (-1) = 2 := by
  have hfun : (fun s ↦ localZetaInfinitePlace Rat.infinitePlace ratGaussianOdd
      (realPlaceQuasiChar Rat.isReal_infinitePlace 1 s)) = localZetaReal gaussianRealOdd 1 :=
    funext fun s ↦ by
      rw [localZetaInfinitePlace_realPlaceQuasiChar, schwartzEquivReal_ratGaussianOdd]
  rw [hfun]
  have hres := residue_localZetaReal_one_eq_iteratedDeriv gaussianRealOdd 0
  simp only [mul_zero, zero_add, Nat.cast_one, Nat.factorial_one, div_one, iteratedDeriv_one]
    at hres
  rw [hres]
  have hfn : (gaussianRealOdd : ℝ → ℂ) = fun x : ℝ ↦ (x : ℂ) * cexp (-Real.pi * (x : ℂ) ^ 2) :=
    funext gaussianRealOdd_apply
  have hd_id : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
  have hd_sq : HasDerivAt (fun x : ℝ ↦ -Real.pi * (x : ℂ) ^ 2) 0 0 := by
    have h1 := (hd_id.pow 2).const_mul (-(Real.pi : ℂ))
    simpa using h1
  have hd_exp : HasDerivAt (fun x : ℝ ↦ cexp (-Real.pi * (x : ℂ) ^ 2)) 0 0 := by
    simpa using hd_sq.cexp
  have hd : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * cexp (-Real.pi * (x : ℂ) ^ 2)) 1 0 := by
    simpa [Pi.mul_def] using hd_id.mul hd_exp
  rw [hfn, hd.deriv, mul_one]

/-- Exact residue of `ρ_{ℚ_∞}` at `s = 0` (even): `2`. -/
theorem residue_rhoInfinitePlace_rat_even_zero :
    residue (fun s ↦ rhoInfinitePlace Rat.infinitePlace
      (realPlaceQuasiChar Rat.isReal_infinitePlace 0 s)) 0 = 2 := by
  have h := residue_rhoInfinitePlace_realEven Rat.isReal_infinitePlace 0
  simpa using h

/-- Exact residue of `ρ_{ℚ_∞}` on the odd component at `s = -1`: `-4πi`. -/
theorem residue_rhoInfinitePlace_rat_odd_neg_one :
    residue (fun s ↦ rhoInfinitePlace Rat.infinitePlace
      (realPlaceQuasiChar Rat.isReal_infinitePlace 1 s)) (-1) = -I * (4 * Real.pi) := by
  have h := residue_rhoInfinitePlace_realOdd Rat.isReal_infinitePlace 0
  simpa [show (2 : ℂ) ^ 2 = 4 by norm_num] using h

/-- Negative benchmark on `ℚ`: `s = -1` is not a pole of the even component for any Schwartz
function `f ∈ 𝓢(ℚ_∞, ℂ)`. -/
theorem meromorphicOrderAt_localZetaInfinitePlace_rat_even_neg_one_nonneg
    (f : 𝓢(Rat.infinitePlace.Completion, ℂ)) :
    (0 : WithTop ℤ) ≤ meromorphicOrderAt (fun s ↦ localZetaInfinitePlace Rat.infinitePlace f
      (realPlaceQuasiChar Rat.isReal_infinitePlace 0 s)) (-1) := by
  by_contra hlt
  have hlt' : meromorphicOrderAt (fun s ↦ localZetaInfinitePlace Rat.infinitePlace f
      (realPlaceQuasiChar Rat.isReal_infinitePlace 0 s)) (-1) < 0 := lt_of_not_ge hlt
  have hfun : (fun s ↦ localZetaInfinitePlace Rat.infinitePlace f
      (realPlaceQuasiChar Rat.isReal_infinitePlace 0 s)) =
      localZetaReal (schwartzEquivReal Rat.isReal_infinitePlace f) 0 :=
    funext fun s ↦ localZetaInfinitePlace_realPlaceQuasiChar Rat.isReal_infinitePlace f 0 s
  rw [hfun] at hlt'
  obtain ⟨k, hk⟩ := eq_neg_two_mul_of_meromorphicOrderAt_localZetaReal_zero_lt_zero _ hlt'
  have hre := congrArg Complex.re hk
  simp only [neg_re, one_re, natCast_re] at hre
  have hk' : 1 = 2 * k := by exact_mod_cast (neg_inj.mp hre)
  omega

/-! ### Complex Infinite Place of `ℚ(ζ_4) = CyclotomicField 4 ℚ` -/

/-- `CyclotomicField 4 ℚ` has at least one infinite place. -/
theorem nonempty_infinitePlace_cyclotomic4 :
    Nonempty (InfinitePlace (CyclotomicField 4 ℚ)) := by
  infer_instance

/-- Every infinite place of `CyclotomicField 4 ℚ` is complex. -/
theorem isComplex_infinitePlace_cyclotomic4 (v : InfinitePlace (CyclotomicField 4 ℚ)) :
    v.IsComplex := by
  have : NeZero ((4 : ℕ) : ℚ) := ⟨by norm_num⟩
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have htc : IsTotallyComplex (CyclotomicField 4 ℚ) :=
    IsCyclotomicExtension.Rat.isTotallyComplex (n := 4) (CyclotomicField 4 ℚ) (by norm_num)
  exact htc.isComplex v

/-- The canonical complex Gaussian `z ↦ exp(-2π ‖z‖²)` transported to
`𝓢(v.Completion, ℂ)` for an infinite place `v` of `CyclotomicField 4 ℚ`. -/
def cyclotomic4GaussianZero (v : InfinitePlace (CyclotomicField 4 ℚ)) :
    𝓢(v.Completion, ℂ) :=
  (schwartzEquivComplex (isComplex_infinitePlace_cyclotomic4 v)).symm gaussianComplexZero

/-- Applying `schwartzEquivComplex` to `cyclotomic4GaussianZero v` recovers
`gaussianComplexZero`. -/
@[simp]
theorem schwartzEquivComplex_cyclotomic4GaussianZero (v : InfinitePlace (CyclotomicField 4 ℚ)) :
    schwartzEquivComplex (isComplex_infinitePlace_cyclotomic4 v) (cyclotomic4GaussianZero v) =
      gaussianComplexZero := by
  rw [cyclotomic4GaussianZero, ContinuousLinearEquiv.apply_symm_apply]

/-- On `0 < s.re`, the local zeta function of `CyclotomicField 4 ℚ` evaluated on
`cyclotomic4GaussianZero v` equals `(2π)^(1 - s) * Gamma s`. -/
theorem localZetaInfinitePlace_cyclotomic4_gaussianZero
    (v : InfinitePlace (CyclotomicField 4 ℚ)) {s : ℂ} (hs : 0 < s.re) :
    localZetaInfinitePlace v (cyclotomic4GaussianZero v)
        (complexPlaceQuasiChar (isComplex_infinitePlace_cyclotomic4 v) 0 s) =
      (2 * Real.pi : ℂ) ^ (1 - s) * Gamma s := by
  rw [localZetaInfinitePlace_complexPlaceQuasiChar, schwartzEquivComplex_cyclotomic4GaussianZero,
    localZetaComplex_eq_int_of_re_pos _ 0 hs]
  have h := localZetaComplexInt_gaussianComplexConjPow 0 hs
  have h0 : gaussianComplexConjPow 0 = gaussianComplexZero := by
    ext z
    simp [gaussianComplexConjPow_apply, gaussianComplexZero_apply]
  rw [h0] at h
  simpa using h

/-- At any infinite place `v` of `CyclotomicField 4 ℚ`, `cyclotomic4GaussianZero v` realizes a
simple pole at `s = 0` with residue `2π`. -/
theorem residue_localZetaInfinitePlace_cyclotomic4_gaussianZero_zero
    (v : InfinitePlace (CyclotomicField 4 ℚ)) :
    residue (fun s ↦ localZetaInfinitePlace v (cyclotomic4GaussianZero v)
      (complexPlaceQuasiChar (isComplex_infinitePlace_cyclotomic4 v) 0 s)) 0 =
      2 * Real.pi := by
  rw [residue_localZetaInfinitePlace_complex_zero (isComplex_infinitePlace_cyclotomic4 v)]
  simp [cyclotomic4GaussianZero, gaussianComplexZero_apply]

/-- Sharpness at `s = -1/2` on `CyclotomicField 4 ℚ` (`r = 0` component): `s = -1/2` is not a
pole for any Schwartz function `f ∈ 𝓢(v.Completion, ℂ)`. -/
theorem meromorphicOrderAt_localZetaInfinitePlace_cyclotomic4_zero_neg_half_nonneg
    (v : InfinitePlace (CyclotomicField 4 ℚ)) (f : 𝓢(v.Completion, ℂ)) :
    (0 : WithTop ℤ) ≤ meromorphicOrderAt (fun s ↦ localZetaInfinitePlace v f
      (complexPlaceQuasiChar (isComplex_infinitePlace_cyclotomic4 v) 0 s)) (-(1 / 2 : ℂ)) := by
  by_contra hlt
  have hlt' : meromorphicOrderAt (fun s ↦ localZetaInfinitePlace v f
      (complexPlaceQuasiChar (isComplex_infinitePlace_cyclotomic4 v) 0 s)) (-(1 / 2 : ℂ)) < 0 :=
    lt_of_not_ge hlt
  have hfun : (fun s ↦ localZetaInfinitePlace v f
      (complexPlaceQuasiChar (isComplex_infinitePlace_cyclotomic4 v) 0 s)) =
      localZetaComplex (schwartzEquivComplex (isComplex_infinitePlace_cyclotomic4 v) f) 0 :=
    funext fun s ↦ localZetaInfinitePlace_complexPlaceQuasiChar _ f 0 s
  rw [hfun] at hlt'
  obtain ⟨m, hm⟩ := eq_neg_half_abs_sub_of_meromorphicOrderAt_localZetaComplex_lt_zero _ 0 hlt'
  have hre := congrArg Complex.re hm
  simp only [neg_re, div_ofNat_re, one_re, Int.natAbs_zero, Nat.cast_zero,
    zero_div, neg_zero, zero_sub, natCast_re] at hre
  have hm2 : (2 * m : ℕ) = 1 := by
    have hr : ((2 * m : ℕ) : ℝ) = ((1 : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.cast_injective hr
  omega

/-- Sharpness at `s = -1/2` on `CyclotomicField 4 ℚ` (`r = 1` component): `s = -1/2` is a genuine
simple pole realized by `infinitePlaceComplexPoleWitness hv 0 1` with residue `2π`. -/
theorem residue_localZetaInfinitePlace_cyclotomic4_one_neg_half
    (v : InfinitePlace (CyclotomicField 4 ℚ)) :
    residue (fun s ↦ localZetaInfinitePlace v
      (infinitePlaceComplexPoleWitness (isComplex_infinitePlace_cyclotomic4 v) 0 1)
      (complexPlaceQuasiChar (isComplex_infinitePlace_cyclotomic4 v) 1 s)) (-(1 / 2 : ℂ)) =
      2 * Real.pi := by
  have h := residue_localZetaInfinitePlace_complex_poleWitness_of_nonneg
    (isComplex_infinitePlace_cyclotomic4 v) (r := 1) (by norm_num) 0
  simpa [neg_div, one_div] using h

/-- Exact residue of `ρ_v` on `CyclotomicField 4 ℚ` at `(r, m) = (1, 0)` (`s = -1/2`):
`-i * (2π)^2`. -/
theorem residue_rhoInfinitePlace_cyclotomic4_one_zero (v : InfinitePlace (CyclotomicField 4 ℚ)) :
    residue (fun s ↦ rhoInfinitePlace v
      (complexPlaceQuasiChar (isComplex_infinitePlace_cyclotomic4 v) 1 s)) (-(1 / 2 : ℂ)) =
      -I * (2 * Real.pi : ℂ) ^ 2 := by
  have h := residue_rhoInfinitePlace_complex (isComplex_infinitePlace_cyclotomic4 v) 1 0
  have hG : Gamma ((2 : ℕ) : ℂ) = 1 := by
    rw [show ((2 : ℕ) : ℂ) = ((1 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial 1]
    simp
  simpa [hG, neg_div, one_div] using h

end NumberField.IdelicZeta
