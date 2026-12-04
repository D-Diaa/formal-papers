/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_2P1.ComplexFourier
public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_2P1.ComplexZeta
public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_2P1.InfinitePlace
public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_2P1.ModulatedGroup
public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_2P1.RealZeta
public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_2P1.RhoFactor
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import TauCeti.Analysis.Contour.Residue.Basic

import PaperLib.NumberTheory.IdelicZeta.Sec3_3_2P1.StrongDualZeta
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.Group.Units

/-!
# Local Zeta Functions at Archimedean Places: Continuation, Functional Equation, Poles, and Residues

This module develops Tate's local zeta function $Z_v(f, c)$ for an arbitrary archimedean place
$v : \mathrm{InfinitePlace}\ K$ of a field $K$ (in particular, any number field $K$), a Schwartz
function $f \in \mathcal{S}(K_v, \mathbb{C})$, and a quasi-character $c \in \Omega(K_v^\times)$:

1. **Connected-component correspondence on $\Omega(K_v^\times)$**: every unitary character
   $\omega \in \widehat{(K_v^\times)^1}$ of the compact norm-one kernel determines a canonical
   parity $\varepsilon \in \mathrm{ZMod}\ 2$ (when $v$ is real) or angular frequency
   $r \in \mathbb{Z}$ (when $v$ is complex) with
   $\mathrm{componentChar}\ \omega\ s = \chi_{\varepsilon, s}$ or $\chi_{r, s}$ for all
   $s \in \mathbb{C}$, together with explicit evaluations of the pole quasi-characters
   $c_{0, 2k}$, $c_{1, 2k}$, and $c_{r, m}$ and positivity of their duals.
2. **Local zeta integral on $\Omega(K_v^\times)_{>0}$**:
   $Z_v^{\mathrm{int}}(f, c) := \int_{K_v^\times} f(g)\, c(g)\, d\mu_v(g)$
   with respect to the local multiplicative Tamagawa Haar measure $\mu_v$, establishing absolute
   integrability on $\Omega(K_v^\times)_{>0}$, uniform integrable majorants on vertical strips
   $0 < a \le \mathrm{Re}(s) \le b$, and Tate's local functional equation on the critical strip.
3. **Global meromorphic continuation and functional equation**:
   $Z_v(f, c)$ extends $Z_v^{\mathrm{int}}(f, c)$ from $\Omega(K_v^\times)_{>0}$ to a meromorphic
   function on every connected component $\Omega(K_v^\times)(\omega)$ satisfying
   $Z_v(f, c) = \rho_v(c)\, Z_v(\widehat{f}, \hat{c})$ away from poles and zeros of $\rho_v$.
4. **Exact simple-pole classification and closed-form residues**:
   every pole of $Z_v(f, \cdot)$ is at most simple; the exact pole locus over
   $f \in \mathcal{S}(K_v, \mathbb{C})$ coincides with the simple poles of $\rho_v$
   ($c_{0, 2k}$ and $c_{1, 2k}$ at real places, $c_{r, m}$ at complex places); and the residues
   satisfy both the factorization
   $\mathrm{Res}\,\rho_v \cdot Z_v^{\mathrm{int}}(\widehat{f}, \hat{c}_{\mathrm{pole}})$
   and closed-form differential-operator evaluations at $0 \in K_v$ (including the
   coordinate-free line-derivative formula at real places and Wirtinger-derivative formulas at
   complex places), realized by explicit Schwartz witnesses.

## Main definitions

* `NumberField.IdelicZeta.localZetaInfinitePlaceInt`: the defining multiplicative Tamagawa Haar
  integral $Z_v^{\mathrm{int}}(f, c) = \int_{K_v^\times} f(g)\, c(g)\, d\mu_v(g)$.
* `NumberField.IdelicZeta.localZetaInfinitePlace`: the global meromorphic continuation $Z_v(f, c)$
  on $\Omega(K_v^\times)$.
* `NumberField.IdelicZeta.infinitePlaceRealPoleWitness`,
  `infinitePlaceComplexPoleWitness`: explicit Schwartz pole witnesses on
  $\mathcal{S}(K_v, \mathbb{C})$.

## Main results

* `NumberField.IdelicZeta.existsUnique_realPlaceQuasiChar_componentChar`,
  `existsUnique_complexPlaceQuasiChar_componentChar`: canonical identification of connected
  components $\Omega(K_v^\times)(\omega)$ with $\mathrm{ZMod}\ 2$ (real) and $\mathbb{Z}$ (complex).
* `NumberField.IdelicZeta.integrable_localZetaInfinitePlaceInt`,
  `exists_integrable_bound_localZetaInfinitePlaceInt_strip`: absolute integrability on
  $\Omega(K_v^\times)_{>0}$ and uniform integrable domination on vertical strips.
* `NumberField.IdelicZeta.localZetaInfinitePlace_eq_int_of_isPositiveHalfPlane`,
  `localZetaInfinitePlace_functional_equation`: agreement with the defining integral on
  $\Omega(K_v^\times)_{>0}$ and global local functional equation
  $Z_v(f, c) = \rho_v(c)\, Z_v(\widehat{f}, \hat{c})$.
* `NumberField.IdelicZeta.meromorphic_localZetaInfinitePlace_component`,
  `neg_one_le_meromorphicOrderAt_localZetaInfinitePlace_component`: meromorphy and simple-pole
  bound on every connected component $\Omega(K_v^\times)(\omega)$.
* `NumberField.IdelicZeta.exists_meromorphicOrderAt_localZetaInfinitePlace_realEven_eq_neg_one_iff`,
  `exists_meromorphicOrderAt_localZetaInfinitePlace_realOdd_eq_neg_one_iff`,
  `exists_meromorphicOrderAt_localZetaInfinitePlace_complex_eq_neg_one_iff`: exact simple-pole
  locus at real and complex places.
* `NumberField.IdelicZeta.residue_localZetaInfinitePlace_realEven_eq_mul`,
  `residue_localZetaInfinitePlace_realOdd_eq_mul`,
  `residue_localZetaInfinitePlace_complex_eq_mul`,
  `residue_localZetaInfinitePlace_realEven_eq_lineDeriv`,
  `residue_localZetaInfinitePlace_realOdd_eq_lineDeriv`,
  `residue_localZetaInfinitePlace_complex_eq_wirtinger_of_nonneg`,
  `residue_localZetaInfinitePlace_complex_eq_wirtinger_of_nonpos`: exact residue factorizations
  and differential-operator residue formulas at $0$.
-/

public section
noncomputable section

open Complex Filter MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.InfinitePlace.Completion Set Topology TauCeti.Contour
open scoped ENNReal FourierTransform LineDeriv NNReal SchwartzMap

namespace NumberField.IdelicZeta

open PaperLib.IdelicZeta

/-! ### Component-Character Correspondence and Pole Quasi-Characters on `Ω(v.Completionˣ)` -/

/-- Helper: `realPlaceQuasiChar hv ε s` factors as `realPlaceQuasiChar hv ε 0 * |·|_v ^ s`. -/
theorem realPlaceQuasiChar_eq_zero_mul_normCpow {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) (ε : ZMod 2) (s : ℂ) :
    realPlaceQuasiChar hv ε s =
      realPlaceQuasiChar hv ε 0 * (realModulatedGroupInfinitePlace v).normCpow s := by
  ext u
  rw [realPlaceQuasiChar_apply, ContinuousMonoidHom.mul_apply, Units.val_mul,
    realPlaceQuasiChar_apply, ModulatedGroup.coe_normCpow_apply,
    realModulatedGroupInfinitePlace_norm_apply, TauCeti.coe_realUnitsCharacter_apply,
    TauCeti.coe_realUnitsCharacter_apply, Complex.cpow_zero, one_mul]
  have hnorm : ((‖(u : v.Completion)‖₊ ^ v.mult : ℝ≥0) : ℝ) =
      |((unitsContinuousMulEquivReal hv u : ℝˣ) : ℝ)| := by
    rw [NNReal.coe_pow, coe_nnNorm, hv.mult_eq_one, pow_one,
      coe_unitsContinuousMulEquivReal_apply, ringEquivRealOfIsReal_apply,
      ← isometryEquivRealOfIsReal_apply hv, ← Real.norm_eq_abs]
    exact ((isometryEquivRealOfIsReal hv).isometry.norm_map_of_map_zero
      (map_zero (ringEquivRealOfIsReal hv)) (u : v.Completion)).symm
  rw [hnorm, mul_comm]

/-- Helper: `complexPlaceQuasiChar hv r s` factors as `complexPlaceQuasiChar hv r 0 * |·|_v ^ s`. -/
theorem complexPlaceQuasiChar_eq_zero_mul_normCpow {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsComplex) (r : ℤ) (s : ℂ) :
    complexPlaceQuasiChar hv r s =
      complexPlaceQuasiChar hv r 0 * (realModulatedGroupInfinitePlace v).normCpow s := by
  ext u
  rw [complexPlaceQuasiChar_apply, ContinuousMonoidHom.mul_apply, Units.val_mul,
    complexPlaceQuasiChar_apply, ModulatedGroup.coe_normCpow_apply,
    realModulatedGroupInfinitePlace_norm_apply, coe_complexPlaceChar_apply,
    coe_complexPlaceChar_apply, mul_zero, Complex.cpow_zero, one_mul]
  set z : ℂ := ((unitsContinuousMulEquivComplex hv u : ℂˣ) : ℂ)
  have hz_ne : z ≠ 0 := (unitsContinuousMulEquivComplex hv u).ne_zero
  have hnorm : ((‖(u : v.Completion)‖₊ ^ v.mult : ℝ≥0) : ℝ) = ‖z‖ ^ 2 := by
    rw [NNReal.coe_pow, coe_nnNorm, hv.mult_eq_two]
    congr 1
    rw [show ‖z‖ = ‖isometryEquivComplexOfIsComplex hv (u : v.Completion)‖ from by
      simp [z, coe_unitsContinuousMulEquivComplex_apply]]
    exact ((isometryEquivComplexOfIsComplex hv).isometry.norm_map_of_map_zero
      (map_zero (ringEquivComplexOfIsComplex hv)) (u : v.Completion)).symm
  have hcpow : (((‖z‖ ^ 2 : ℝ) : ℂ) ^ s) = (‖z‖ : ℂ) ^ (2 * s) := by
    have hzn : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz_ne)
    rw [ofReal_pow, sq, Complex.mul_cpow_ofReal_nonneg (norm_nonneg z) (norm_nonneg z),
      ← Complex.cpow_add _ _ hzn, two_mul]
  rw [hnorm, hcpow, mul_comm]

/-- Helper: evaluating `realPlaceQuasiChar hv ε s` on `completionNormSection v t` gives `t ^ s`. -/
private lemma coe_realPlaceQuasiChar_sectionHom {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) (ε : ZMod 2) (s : ℂ) (t : ℝ≥0ˣ) :
    (realPlaceQuasiChar hv ε s ((realModulatedGroupInfinitePlace v).sectionHom t) : ℂ) =
      (((t : ℝ≥0) : ℝ) : ℂ) ^ s := by
  have ht_pos : (0 : ℝ) < (t : ℝ≥0) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr t.ne_zero)
  have hval : ((unitsContinuousMulEquivReal hv
      ((realModulatedGroupInfinitePlace v).sectionHom t) : ℝˣ) : ℝ) = (t : ℝ≥0) := by
    rw [coe_unitsContinuousMulEquivReal_apply, realModulatedGroupInfinitePlace_sectionHom,
      coe_completionNormSection, ringEquivRealOfIsReal_apply,
      extensionEmbeddingOfIsReal_ofReal hv, hv.mult_eq_one]
    simp
  rw [realPlaceQuasiChar_apply, TauCeti.coe_realUnitsCharacter_apply, hval, abs_of_pos ht_pos,
    sign_pos ht_pos]
  simp

/-- Helper: evaluating `complexPlaceQuasiChar hv r s` on `completionNormSection v t` gives
`t ^ s`. -/
private lemma coe_complexPlaceQuasiChar_sectionHom {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsComplex) (r : ℤ) (s : ℂ) (t : ℝ≥0ˣ) :
    (complexPlaceQuasiChar hv r s ((realModulatedGroupInfinitePlace v).sectionHom t) : ℂ) =
      (((t : ℝ≥0) : ℝ) : ℂ) ^ s := by
  have ht_pos : (0 : ℝ) < (t : ℝ≥0) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr t.ne_zero)
  have hrt_pos : (0 : ℝ) < ((t : ℝ≥0) ^ (2 : ℝ)⁻¹ : ℝ≥0) := by
    rw [NNReal.coe_rpow]
    exact Real.rpow_pos_of_pos ht_pos _
  have hval : ((unitsContinuousMulEquivComplex hv
      ((realModulatedGroupInfinitePlace v).sectionHom t) : ℂˣ) : ℂ) =
      ((((t : ℝ≥0) ^ (2 : ℝ)⁻¹ : ℝ≥0) : ℝ) : ℂ) := by
    rw [coe_unitsContinuousMulEquivComplex_apply, realModulatedGroupInfinitePlace_sectionHom,
      coe_completionNormSection, ringEquivComplexOfIsComplex_apply, extensionEmbedding_ofReal v,
      hv.mult_eq_two]
    simp
  rw [complexPlaceQuasiChar_apply, coe_complexPlaceChar_apply, hval, Complex.norm_real,
    Real.norm_of_nonneg hrt_pos.le, div_self (ofReal_ne_zero.mpr hrt_pos.ne'), one_zpow, mul_one,
    NNReal.coe_rpow]
  rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht_pos _).ne'),
    Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr ht_pos.ne'),
    ← Complex.ofReal_log (Real.rpow_nonneg ht_pos.le _),
    ← Complex.ofReal_log ht_pos.le, Real.log_rpow ht_pos]
  congr 1
  push_cast
  ring

/-- The complex exponent of `realPlaceQuasiChar hv ε s` in `realModulatedGroupInfinitePlace v`
equals `s`. -/
@[simp]
theorem componentExponent_realPlaceQuasiChar {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) (ε : ZMod 2) (s : ℂ) :
    (realModulatedGroupInfinitePlace v).componentExponent (realPlaceQuasiChar hv ε s) = s := by
  let M := realModulatedGroupInfinitePlace v
  let incl : M.normOneSubgroup →ₜ* v.Completionˣ :=
    ⟨M.normOneSubgroup.subtype, continuous_subtype_val⟩
  let ω : QuasiCharacter M.normOneSubgroup := (realPlaceQuasiChar hv ε 0).comp incl
  have hcomp : realPlaceQuasiChar hv ε s = M.componentChar ω s := by
    rw [realPlaceQuasiChar_eq_zero_mul_normCpow hv ε s]
    ext u
    rw [ContinuousMonoidHom.mul_apply, Units.val_mul, ModulatedGroup.coe_normCpow_apply,
      M.coe_componentChar_apply]
    congr 1
    have hu : u = (M.normOneProj u : v.Completionˣ) * M.sectionHom (M.norm u) := by
      rw [M.coe_normOneProj_apply, inv_mul_cancel_right]
    conv_lhs => rw [hu]
    rw [map_mul, Units.val_mul, coe_realPlaceQuasiChar_sectionHom hv ε 0 (M.norm u),
      Complex.cpow_zero, mul_one]
    rfl
  rw [hcomp, M.componentExponent_componentChar]

/-- The complex exponent of `complexPlaceQuasiChar hv r s` in `realModulatedGroupInfinitePlace v`
equals `s`. -/
@[simp]
theorem componentExponent_complexPlaceQuasiChar {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsComplex) (r : ℤ) (s : ℂ) :
    (realModulatedGroupInfinitePlace v).componentExponent (complexPlaceQuasiChar hv r s) = s := by
  let M := realModulatedGroupInfinitePlace v
  let incl : M.normOneSubgroup →ₜ* v.Completionˣ :=
    ⟨M.normOneSubgroup.subtype, continuous_subtype_val⟩
  let ω : QuasiCharacter M.normOneSubgroup := (complexPlaceQuasiChar hv r 0).comp incl
  have hcomp : complexPlaceQuasiChar hv r s = M.componentChar ω s := by
    rw [complexPlaceQuasiChar_eq_zero_mul_normCpow hv r s]
    ext u
    rw [ContinuousMonoidHom.mul_apply, Units.val_mul, ModulatedGroup.coe_normCpow_apply,
      M.coe_componentChar_apply]
    congr 1
    have hu : u = (M.normOneProj u : v.Completionˣ) * M.sectionHom (M.norm u) := by
      rw [M.coe_normOneProj_apply, inv_mul_cancel_right]
    conv_lhs => rw [hu]
    rw [map_mul, Units.val_mul, coe_complexPlaceQuasiChar_sectionHom hv r 0 (M.norm u),
      Complex.cpow_zero, mul_one]
    rfl
  rw [hcomp, M.componentExponent_componentChar]

/-- **Connected-component correspondence at a real place**: every unitary character
`ω ∈ (F_vˣ)^1^` corresponds to a unique parity `ε : ZMod 2` such that
`(realModulatedGroupInfinitePlace v).componentChar ω s = realPlaceQuasiChar hv ε s` for all `s`. -/
theorem existsUnique_realPlaceQuasiChar_componentChar {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal)
    (ω : QuasiCharacter (realModulatedGroupInfinitePlace v).normOneSubgroup) :
    ∃! ε : ZMod 2, ∀ s : ℂ,
      (realModulatedGroupInfinitePlace v).componentChar ω s = realPlaceQuasiChar hv ε s := by
  let M := realModulatedGroupInfinitePlace v
  obtain ⟨⟨ε, s₀⟩, h0, _⟩ := existsUnique_realPlaceQuasiChar hv (M.componentChar ω 0)
  have hs₀ : s₀ = 0 := by
    have h1 := congrArg M.componentExponent h0
    rw [M.componentExponent_componentChar, componentExponent_realPlaceQuasiChar hv ε s₀] at h1
    exact h1.symm
  subst hs₀
  refine ⟨ε, fun s ↦ ?_, fun ε' hε' ↦ ?_⟩
  · have hmul : M.componentChar ω s = M.componentChar ω 0 * M.normCpow s := by
      ext u
      rw [M.coe_componentChar_apply, ContinuousMonoidHom.mul_apply, Units.val_mul,
        M.coe_componentChar_apply, Complex.cpow_zero, mul_one, ModulatedGroup.coe_normCpow_apply]
    rw [hmul, h0, ← realPlaceQuasiChar_eq_zero_mul_normCpow hv ε s]
  · have heq := (hε' 0).symm.trans h0
    have hpair := (existsUnique_realPlaceQuasiChar hv (realPlaceQuasiChar hv ε' 0)).unique
      (y₁ := (ε', 0)) (y₂ := (ε, 0)) rfl heq
    exact congrArg Prod.fst hpair

/-- **Connected-component correspondence at a complex place**: every unitary character
`ω ∈ (F_vˣ)^1^` corresponds to a unique frequency `r : ℤ` such that
`(realModulatedGroupInfinitePlace v).componentChar ω s = complexPlaceQuasiChar hv r s` for all
`s`. -/
theorem existsUnique_complexPlaceQuasiChar_componentChar {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsComplex)
    (ω : QuasiCharacter (realModulatedGroupInfinitePlace v).normOneSubgroup) :
    ∃! r : ℤ, ∀ s : ℂ,
      (realModulatedGroupInfinitePlace v).componentChar ω s = complexPlaceQuasiChar hv r s := by
  let M := realModulatedGroupInfinitePlace v
  obtain ⟨⟨r, s₀⟩, h0, _⟩ := existsUnique_complexPlaceQuasiChar hv (M.componentChar ω 0)
  have hs₀ : s₀ = 0 := by
    have h1 := congrArg M.componentExponent h0
    rw [M.componentExponent_componentChar, componentExponent_complexPlaceQuasiChar hv r s₀] at h1
    exact h1.symm
  subst hs₀
  refine ⟨r, fun s ↦ ?_, fun r' hr' ↦ ?_⟩
  · have hmul : M.componentChar ω s = M.componentChar ω 0 * M.normCpow s := by
      ext u
      rw [M.coe_componentChar_apply, ContinuousMonoidHom.mul_apply, Units.val_mul,
        M.coe_componentChar_apply, Complex.cpow_zero, mul_one, ModulatedGroup.coe_normCpow_apply]
    rw [hmul, h0, ← complexPlaceQuasiChar_eq_zero_mul_normCpow hv r s]
  · have heq := (hr' 0).symm.trans h0
    have hpair := (existsUnique_complexPlaceQuasiChar hv (complexPlaceQuasiChar hv r' 0)).unique
      (y₁ := (r', 0)) (y₂ := (r, 0)) rfl heq
    exact congrArg Prod.fst hpair

/-- Explicit evaluation of the even real pole quasi-character `c_{0, 2k}` on `v.Completionˣ`:
`c_{0, 2k}(u) = |u|_v ^ (-2k)`. -/
theorem coe_infinitePlaceRealEvenPoleChar_apply {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) (k : ℕ) (u : v.Completionˣ) :
    (infinitePlaceRealEvenPoleChar hv k u : ℂ) =
      ((|ringEquivRealOfIsReal hv (u : v.Completion)| : ℝ) : ℂ) ^ (-(2 * (k : ℤ))) := by
  rw [infinitePlaceRealEvenPoleChar_def, realPlaceQuasiChar_apply,
    ← realEvenPoleChar_def, coe_realEvenPoleChar_apply, coe_unitsContinuousMulEquivReal_apply]

/-- Explicit evaluation of the odd real pole quasi-character `c_{1, 2k}` on `v.Completionˣ`:
`c_{1, 2k}(u) = x⁻¹ * |x|_v ^ (-2k)` where `x = ringEquivRealOfIsReal hv u`. -/
theorem coe_infinitePlaceRealOddPoleChar_apply {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) (k : ℕ) (u : v.Completionˣ) :
    (infinitePlaceRealOddPoleChar hv k u : ℂ) =
      (ringEquivRealOfIsReal hv (u : v.Completion) : ℂ)⁻¹ *
        ((|ringEquivRealOfIsReal hv (u : v.Completion)| : ℝ) : ℂ) ^ (-(2 * (k : ℤ))) := by
  rw [infinitePlaceRealOddPoleChar_def, realPlaceQuasiChar_apply,
    ← realOddPoleChar_def, coe_realOddPoleChar_apply, coe_unitsContinuousMulEquivReal_apply]

/-- Explicit evaluation of the complex pole quasi-character `c_{r, m}` for `r ≥ 0` on
`v.Completionˣ`: `c_{r, m}(u) = conj(z) ^ (-r) * (‖z‖²) ^ (-m)` where
`z = ringEquivComplexOfIsComplex hv u`. -/
theorem coe_infinitePlaceComplexPoleChar_apply_of_nonneg {K : Type*} [Field K]
    {v : InfinitePlace K} (hv : v.IsComplex) {r : ℤ} (hr : 0 ≤ r) (m : ℕ) (u : v.Completionˣ) :
    (infinitePlaceComplexPoleChar hv r m u : ℂ) =
      (starRingEnd ℂ (ringEquivComplexOfIsComplex hv (u : v.Completion))) ^ (-r) *
        ((‖ringEquivComplexOfIsComplex hv (u : v.Completion)‖ ^ 2 : ℝ) : ℂ) ^ (-(m : ℤ)) := by
  rw [infinitePlaceComplexPoleChar_def, complexPlaceQuasiChar_apply, ← complexPoleChar_def,
    coe_complexPoleChar_apply_of_nonneg hr m, coe_unitsContinuousMulEquivComplex_apply]

/-- Explicit evaluation of the complex pole quasi-character `c_{r, m}` for `r ≤ 0` on
`v.Completionˣ`: `c_{r, m}(u) = z ^ r * (‖z‖²) ^ (-m)` where
`z = ringEquivComplexOfIsComplex hv u`. -/
theorem coe_infinitePlaceComplexPoleChar_apply_of_nonpos {K : Type*} [Field K]
    {v : InfinitePlace K} (hv : v.IsComplex) {r : ℤ} (hr : r ≤ 0) (m : ℕ) (u : v.Completionˣ) :
    (infinitePlaceComplexPoleChar hv r m u : ℂ) =
      (ringEquivComplexOfIsComplex hv (u : v.Completion)) ^ r *
        ((‖ringEquivComplexOfIsComplex hv (u : v.Completion)‖ ^ 2 : ℝ) : ℂ) ^ (-(m : ℤ)) := by
  rw [infinitePlaceComplexPoleChar_def, complexPlaceQuasiChar_apply, ← complexPoleChar_def,
    coe_complexPoleChar_apply_of_nonpos hr m, coe_unitsContinuousMulEquivComplex_apply]

/-- The dual of every even real pole quasi-character lies in `Ω(F_vˣ)_{>0}`. -/
theorem isPositiveHalfPlane_dual_infinitePlaceRealEvenPoleChar {K : Type*} [Field K]
    {v : InfinitePlace K} (hv : v.IsReal) (k : ℕ) :
    (realModulatedGroupInfinitePlace v).IsPositiveHalfPlane
      ((realModulatedGroupInfinitePlace v).dualQuasiChar
        (infinitePlaceRealEvenPoleChar hv k)) := by
  rw [infinitePlaceRealEvenPoleChar_def, dualQuasiChar_realPlaceQuasiChar,
    isPositiveHalfPlane_realPlaceQuasiChar_iff]
  simp
  linarith [Nat.cast_nonneg (α := ℝ) (2 * k)]

/-- The dual of every odd real pole quasi-character lies in `Ω(F_vˣ)_{>0}`. -/
theorem isPositiveHalfPlane_dual_infinitePlaceRealOddPoleChar {K : Type*} [Field K]
    {v : InfinitePlace K} (hv : v.IsReal) (k : ℕ) :
    (realModulatedGroupInfinitePlace v).IsPositiveHalfPlane
      ((realModulatedGroupInfinitePlace v).dualQuasiChar
        (infinitePlaceRealOddPoleChar hv k)) := by
  rw [infinitePlaceRealOddPoleChar_def, dualQuasiChar_realPlaceQuasiChar,
    isPositiveHalfPlane_realPlaceQuasiChar_iff]
  simp
  linarith [Nat.cast_nonneg (α := ℝ) (2 * k + 1)]

/-- The dual of every complex pole quasi-character lies in `Ω(F_vˣ)_{>0}`. -/
theorem isPositiveHalfPlane_dual_infinitePlaceComplexPoleChar {K : Type*} [Field K]
    {v : InfinitePlace K} (hv : v.IsComplex) (r : ℤ) (m : ℕ) :
    (realModulatedGroupInfinitePlace v).IsPositiveHalfPlane
      ((realModulatedGroupInfinitePlace v).dualQuasiChar
        (infinitePlaceComplexPoleChar hv r m)) := by
  rw [infinitePlaceComplexPoleChar_def, dualQuasiChar_complexPlaceQuasiChar,
    isPositiveHalfPlane_complexPlaceQuasiChar_iff]
  simp only [sub_re, one_re, div_ofNat_re, neg_re, natCast_re]
  linarith [Nat.cast_nonneg (α := ℝ) r.natAbs, Nat.cast_nonneg (α := ℝ) m]

/-! ### Local Zeta Integral on `Ω(v.Completionˣ)_{>0}` -/

/-- The defining multiplicative Tamagawa Haar integral of the local zeta function at an
archimedean place `v`:
`Z_v^{int}(f, c) := ∫_{F_vˣ} f(g) * c(g) dμ_v(g)`. -/
def localZetaInfinitePlaceInt {K : Type*} [Field K] (v : InfinitePlace K)
    (f : 𝓢(v.Completion, ℂ)) (c : QuasiCharacter v.Completionˣ) : ℂ :=
  ∫ u : v.Completionˣ, f (u : v.Completion) * (c u : ℂ) ∂infinitePlaceMulTamagawaMeasure v

/-- Unfolding formula for `localZetaInfinitePlaceInt`. -/
theorem localZetaInfinitePlaceInt_def {K : Type*} [Field K] (v : InfinitePlace K)
    (f : 𝓢(v.Completion, ℂ)) (c : QuasiCharacter v.Completionˣ) :
    localZetaInfinitePlaceInt v f c =
      ∫ u : v.Completionˣ, f (u : v.Completion) * (c u : ℂ) ∂infinitePlaceMulTamagawaMeasure v := by
  rfl

/-- At a real place `v`, `localZetaInfinitePlaceInt v f (realPlaceQuasiChar hv ε s)` reduces to
`localZetaRealInt (schwartzEquivReal hv f) ε s`. -/
@[simp]
theorem localZetaInfinitePlaceInt_realPlaceQuasiChar {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) (f : 𝓢(v.Completion, ℂ)) (ε : ZMod 2) (s : ℂ) :
    localZetaInfinitePlaceInt v f (realPlaceQuasiChar hv ε s) =
      localZetaRealInt (schwartzEquivReal hv f) ε s := by
  rw [localZetaInfinitePlaceInt_def, integral_infinitePlaceMulTamagawaMeasure_of_isReal hv,
    localZetaRealInt_eq_mulTamagawa]
  congr 1
  ext x
  rw [coe_unitsContinuousMulEquivReal_symm_apply, realPlaceQuasiChar_apply,
    ContinuousMulEquiv.apply_symm_apply, schwartzEquivReal_apply]

/-- At a complex place `v`, `localZetaInfinitePlaceInt v f (complexPlaceQuasiChar hv r s)` reduces
to `localZetaComplexInt (schwartzEquivComplex hv f) r s`. -/
@[simp]
theorem localZetaInfinitePlaceInt_complexPlaceQuasiChar {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsComplex) (f : 𝓢(v.Completion, ℂ)) (r : ℤ) (s : ℂ) :
    localZetaInfinitePlaceInt v f (complexPlaceQuasiChar hv r s) =
      localZetaComplexInt (schwartzEquivComplex hv f) r s := by
  rw [localZetaInfinitePlaceInt_def, integral_infinitePlaceMulTamagawaMeasure_of_isComplex hv,
    localZetaComplexInt_eq_mulTamagawa]
  congr 1
  ext z
  rw [coe_unitsContinuousMulEquivComplex_symm_apply, complexPlaceQuasiChar_apply,
    ContinuousMulEquiv.apply_symm_apply, schwartzEquivComplex_apply]

/-- Helper: measurable embedding of `Units.val : ℝˣ → ℝ`. -/
private lemma measurableEmbedding_units_val_real' :
    MeasurableEmbedding (Units.val : ℝˣ → ℝ) := by
  have hopen : Topology.IsOpenEmbedding (Units.val : ℝˣ → ℝ) :=
    ⟨Units.isEmbedding_val₀, by
      have hrange : Set.range (Units.val : ℝˣ → ℝ) = {0}ᶜ := by
        ext x
        simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.ne_zero, fun hx ↦ ⟨Units.mk0 x hx, rfl⟩⟩
      rw [hrange]
      exact isOpen_compl_singleton⟩
  exact hopen.measurableEmbedding

/-- Helper: measurable embedding of `Units.val : ℂˣ → ℂ`. -/
private lemma measurableEmbedding_units_val_complex' :
    MeasurableEmbedding (Units.val : ℂˣ → ℂ) := by
  have hopen : Topology.IsOpenEmbedding (Units.val : ℂˣ → ℂ) :=
    ⟨Units.isEmbedding_val₀, by
      have hrange : Set.range (Units.val : ℂˣ → ℂ) = {0}ᶜ := by
        ext z
        simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.ne_zero, fun hz ↦ ⟨Units.mk0 z hz, rfl⟩⟩
      rw [hrange]
      exact isOpen_compl_singleton⟩
  exact hopen.measurableEmbedding

/-- Helper: integrability of `u ↦ F (u : ℝ)` against `realMulTamagawaMeasure` reduces to
integrability of `x ↦ |x|⁻¹ • F x` against Lebesgue measure on `ℝ`. -/
private lemma integrable_realMulTamagawaMeasure_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : ℝ → E) :
    Integrable (fun u : ℝˣ ↦ F (u : ℝ)) realMulTamagawaMeasure ↔
      Integrable (fun x : ℝ ↦ (|x|⁻¹ : ℝ) • F x) volume := by
  have hemb := measurableEmbedding_units_val_real'
  have hmeas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (|x|⁻¹)) :=
    ENNReal.measurable_ofReal.comp continuous_abs.measurable.inv
  change Integrable (F ∘ Units.val) realMulTamagawaMeasure ↔ _
  rw [← hemb.integrable_map_iff, map_units_val_realMulTamagawaMeasure,
    integrable_withDensity_iff_integrable_smul' hmeas (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (by positivity)]

/-- Helper: integrability of `u ↦ F (u : ℂ)` against `complexMulTamagawaMeasure` reduces to
integrability of `z ↦ (2 * (‖z‖ ^ 2)⁻¹) • F z` against Lebesgue measure on `ℂ`. -/
private lemma integrable_complexMulTamagawaMeasure_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : ℂ → E) :
    Integrable (fun u : ℂˣ ↦ F (u : ℂ)) complexMulTamagawaMeasure ↔
      Integrable (fun z : ℂ ↦ (2 * (‖z‖ ^ 2)⁻¹ : ℝ) • F z) volume := by
  have hemb := measurableEmbedding_units_val_complex'
  have hmeas : Measurable (fun z : ℂ ↦ ENNReal.ofReal (2 * (‖z‖ ^ 2)⁻¹)) :=
    ENNReal.measurable_ofReal.comp
      (measurable_const.mul ((continuous_norm.pow 2).measurable.inv))
  change Integrable (F ∘ Units.val) complexMulTamagawaMeasure ↔ _
  rw [← hemb.integrable_map_iff, map_units_val_complexMulTamagawaMeasure,
    integrable_withDensity_iff_integrable_smul' hmeas (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (.of_forall fun z ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (by positivity)]

/-- **Absolute convergence of the local zeta integral**: for every archimedean place `v`, every
`f ∈ 𝓢(F_v, ℂ)`, and every quasi-character `c ∈ Ω(F_vˣ)_{>0}`, the integrand
`u ↦ f(u) * c(u)` is absolutely integrable with respect to the local multiplicative Tamagawa
Haar measure `μ_v`. -/
theorem integrable_localZetaInfinitePlaceInt {K : Type*} [Field K] (v : InfinitePlace K)
    (f : 𝓢(v.Completion, ℂ)) {c : QuasiCharacter v.Completionˣ}
    (hc : (realModulatedGroupInfinitePlace v).IsPositiveHalfPlane c) :
    Integrable (fun u : v.Completionˣ ↦ f (u : v.Completion) * (c u : ℂ))
      (infinitePlaceMulTamagawaMeasure v) := by
  by_cases hv : v.IsReal
  · obtain ⟨⟨ε, s⟩, rfl, _⟩ := existsUnique_realPlaceQuasiChar hv c
    have hs : 0 < s.re := (isPositiveHalfPlane_realPlaceQuasiChar_iff hv ε s).mp hc
    rw [infinitePlaceMulTamagawaMeasure_of_isReal hv]
    have hemb : MeasurableEmbedding ((unitsContinuousMulEquivReal hv).symm : ℝˣ → v.Completionˣ) :=
      (unitsContinuousMulEquivReal hv).symm.toHomeomorph.measurableEmbedding
    rw [hemb.integrable_map_iff]
    let F : ℝ → ℂ := fun x ↦
      schwartzEquivReal hv f x * (((|x| : ℝ) : ℂ) ^ s * (SignType.sign x : ℂ) ^ ε.val)
    have hfun : ((fun u : v.Completionˣ ↦
          f (u : v.Completion) * (realPlaceQuasiChar hv ε s u : ℂ)) ∘
        (unitsContinuousMulEquivReal hv).symm) = fun x : ℝˣ ↦ F (x : ℝ) := by
      ext x
      simp only [Function.comp_apply, coe_unitsContinuousMulEquivReal_symm_apply,
        realPlaceQuasiChar_apply, ContinuousMulEquiv.apply_symm_apply, F, schwartzEquivReal_apply,
        TauCeti.coe_realUnitsCharacter_apply]
    change Integrable ((fun u : v.Completionˣ ↦
        f (u : v.Completion) * (realPlaceQuasiChar hv ε s u : ℂ)) ∘
      (unitsContinuousMulEquivReal hv).symm) realMulTamagawaMeasure
    rw [hfun, integrable_realMulTamagawaMeasure_iff]
    refine (integrable_realZetaIntegrand (schwartzEquivReal hv f) ε hs).congr ?_
    filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬ x ≠ 0} = 0)] with x hx
    have habs_ne : ((|x| : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (abs_pos.mpr hx).ne'
    simp only [realZetaIntegrand_def, F, Complex.real_smul, ofReal_inv]
    rw [sub_eq_add_neg, Complex.cpow_add _ _ habs_ne, Complex.cpow_neg, Complex.cpow_one]
    ring
  · have hvc : v.IsComplex := not_isReal_iff_isComplex.mp hv
    obtain ⟨⟨r, s⟩, rfl, _⟩ := existsUnique_complexPlaceQuasiChar hvc c
    have hs : 0 < s.re := (isPositiveHalfPlane_complexPlaceQuasiChar_iff hvc r s).mp hc
    rw [infinitePlaceMulTamagawaMeasure_of_isComplex hvc]
    have hemb : MeasurableEmbedding
        ((unitsContinuousMulEquivComplex hvc).symm : ℂˣ → v.Completionˣ) :=
      (unitsContinuousMulEquivComplex hvc).symm.toHomeomorph.measurableEmbedding
    rw [hemb.integrable_map_iff]
    let F : ℂ → ℂ := fun z ↦
      schwartzEquivComplex hvc f z * ((‖z‖ : ℂ) ^ (2 * s) * (z / (‖z‖ : ℂ)) ^ r)
    have hfun : ((fun u : v.Completionˣ ↦
          f (u : v.Completion) * (complexPlaceQuasiChar hvc r s u : ℂ)) ∘
        (unitsContinuousMulEquivComplex hvc).symm) = fun z : ℂˣ ↦ F (z : ℂ) := by
      ext z
      simp only [Function.comp_apply, coe_unitsContinuousMulEquivComplex_symm_apply,
        complexPlaceQuasiChar_apply, ContinuousMulEquiv.apply_symm_apply, F,
        schwartzEquivComplex_apply, coe_complexPlaceChar_apply]
    change Integrable ((fun u : v.Completionˣ ↦
        f (u : v.Completion) * (complexPlaceQuasiChar hvc r s u : ℂ)) ∘
      (unitsContinuousMulEquivComplex hvc).symm) complexMulTamagawaMeasure
    rw [hfun, integrable_complexMulTamagawaMeasure_iff]
    refine (integrable_complexZetaIntegrand (schwartzEquivComplex hvc f) r hs).congr ?_
    filter_upwards [ae_iff.mpr (by simp : volume {z : ℂ | ¬ z ≠ 0} = 0)] with z hz
    have hzn : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_pos_iff.mpr hz).ne'
    simp only [complexZetaIntegrand_def, F, Complex.real_smul, ofReal_mul, ofReal_ofNat, ofReal_inv,
      ofReal_pow]
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hzn, Complex.cpow_neg, Complex.cpow_two]
    ring

/-- **Uniform convergence on vertical strips in `Ω(F_vˣ)_{>0}`**: for any archimedean place `v`,
any Schwartz function `f ∈ 𝓢(F_v, ℂ)`, any connected component `ω`, and any vertical strip
`0 < a ≤ Re(s) ≤ b`, there exists a single `μ_v`-integrable majorant `g : F_vˣ → ℝ` dominating
`‖f(u) * (componentChar ω s u)‖` uniformly for all `s` in the strip. -/
theorem exists_integrable_bound_localZetaInfinitePlaceInt_strip {K : Type*} [Field K]
    (v : InfinitePlace K) (f : 𝓢(v.Completion, ℂ))
    (ω : QuasiCharacter (realModulatedGroupInfinitePlace v).normOneSubgroup)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ g : v.Completionˣ → ℝ,
      Integrable g (infinitePlaceMulTamagawaMeasure v) ∧
      ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ∀ u : v.Completionˣ,
        ‖f (u : v.Completion) *
          ((realModulatedGroupInfinitePlace v).componentChar ω s u : ℂ)‖ ≤ g u := by
  let M := realModulatedGroupInfinitePlace v
  have ha_pos : M.IsPositiveHalfPlane (M.componentChar ω (a : ℂ)) := by
    rw [M.isPositiveHalfPlane_componentChar_iff]; simpa using ha
  have hb_pos : M.IsPositiveHalfPlane (M.componentChar ω (b : ℂ)) := by
    rw [M.isPositiveHalfPlane_componentChar_iff]; simpa using ha.trans_le hab
  have hIa := (integrable_localZetaInfinitePlaceInt v f ha_pos).norm
  have hIb := (integrable_localZetaInfinitePlaceInt v f hb_pos).norm
  refine ⟨fun u ↦ ‖f (u : v.Completion) * (M.componentChar ω (a : ℂ) u : ℂ)‖ +
      ‖f (u : v.Completion) * (M.componentChar ω (b : ℂ) u : ℂ)‖, hIa.add hIb,
    fun s has hsb u ↦ ?_⟩
  simp only [norm_mul, (realModulatedGroupInfinitePlace v).norm_coe_componentChar_apply,
    M.norm_coe_componentChar_apply, ofReal_re]
  set t : ℝ := (((realModulatedGroupInfinitePlace v).norm u : ℝ≥0) : ℝ)
  have ht_pos : 0 < t :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ((realModulatedGroupInfinitePlace v).norm u).ne_zero)
  have hpow : t ^ s.re ≤ t ^ a + t ^ b := by
    rcases le_total t 1 with ht1 | ht1
    · exact (Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 has).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg ht_pos.le b))
    · exact (Real.rpow_le_rpow_of_exponent_le ht1 hsb).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg ht_pos.le a))
  calc ‖f (u : v.Completion)‖ * t ^ s.re
      ≤ ‖f (u : v.Completion)‖ * (t ^ a + t ^ b) :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = ‖f (u : v.Completion)‖ * t ^ a + ‖f (u : v.Completion)‖ * t ^ b := mul_add _ _ _

/-- **Tate's local functional equation on the critical strip** at any archimedean place `v`:
for `c ∈ Ω(F_vˣ)_{>0}` with `ĉ ∈ Ω(F_vˣ)_{>0}`,
`Z_v^{int}(f, c) = ρ_v(c) * Z_v^{int}(f̂, ĉ)`. -/
theorem localZetaInfinitePlaceInt_functional_equation {K : Type*} [Field K] (v : InfinitePlace K)
    (f : 𝓢(v.Completion, ℂ)) {c : QuasiCharacter v.Completionˣ}
    (hc : (realModulatedGroupInfinitePlace v).IsPositiveHalfPlane c)
    (hc' : (realModulatedGroupInfinitePlace v).IsPositiveHalfPlane
      ((realModulatedGroupInfinitePlace v).dualQuasiChar c)) :
    localZetaInfinitePlaceInt v f c =
      rhoInfinitePlace v c *
        localZetaInfinitePlaceInt v (infinitePlaceFourier v f)
          ((realModulatedGroupInfinitePlace v).dualQuasiChar c) := by
  by_cases hv : v.IsReal
  · obtain ⟨⟨ε, s⟩, rfl, _⟩ := existsUnique_realPlaceQuasiChar hv c
    have hs0 : 0 < s.re := (isPositiveHalfPlane_realPlaceQuasiChar_iff hv ε s).mp hc
    have hs1 : s.re < 1 := by
      rw [dualQuasiChar_realPlaceQuasiChar, isPositiveHalfPlane_realPlaceQuasiChar_iff] at hc'
      simp only [sub_re, one_re] at hc'
      linarith
    rw [dualQuasiChar_realPlaceQuasiChar, localZetaInfinitePlaceInt_realPlaceQuasiChar,
      localZetaInfinitePlaceInt_realPlaceQuasiChar, rhoInfinitePlace_realPlaceQuasiChar,
      schwartzEquivReal_infinitePlaceFourier]
    exact localZetaRealInt_functional_equation (schwartzEquivReal hv f) ε hs0 hs1
  · have hvc : v.IsComplex := not_isReal_iff_isComplex.mp hv
    obtain ⟨⟨r, s⟩, rfl, _⟩ := existsUnique_complexPlaceQuasiChar hvc c
    have hs0 : 0 < s.re := (isPositiveHalfPlane_complexPlaceQuasiChar_iff hvc r s).mp hc
    have hs1 : s.re < 1 := by
      rw [dualQuasiChar_complexPlaceQuasiChar,
        isPositiveHalfPlane_complexPlaceQuasiChar_iff] at hc'
      simp only [sub_re, one_re] at hc'
      linarith
    rw [dualQuasiChar_complexPlaceQuasiChar, localZetaInfinitePlaceInt_complexPlaceQuasiChar,
      localZetaInfinitePlaceInt_complexPlaceQuasiChar, rhoInfinitePlace_complexPlaceQuasiChar,
      schwartzEquivComplex_infinitePlaceFourier]
    exact localZetaComplexInt_functional_equation (schwartzEquivComplex hvc f) r hs0 hs1

/-! ### Global Meromorphic Continuation `Z_v(f, c)` on `Ω(v.Completionˣ)` -/

/-- The global meromorphic continuation `Z_v(f, c)` of the archimedean local zeta function on
`Ω(v.Completionˣ)`. -/
def localZetaInfinitePlace {K : Type*} [Field K] (v : InfinitePlace K)
    (f : 𝓢(v.Completion, ℂ)) (c : QuasiCharacter v.Completionˣ) : ℂ := by
  classical
  exact if hv : v.IsReal then
    let p := (existsUnique_realPlaceQuasiChar hv c).choose
    localZetaReal (schwartzEquivReal hv f) p.1 p.2
  else
    let hvc := not_isReal_iff_isComplex.mp hv
    let p := (existsUnique_complexPlaceQuasiChar hvc c).choose
    localZetaComplex (schwartzEquivComplex hvc f) p.1 p.2

/-- Evaluating `localZetaInfinitePlace v f` at `realPlaceQuasiChar hv ε s` gives
`localZetaReal (schwartzEquivReal hv f) ε s`. -/
@[simp]
theorem localZetaInfinitePlace_realPlaceQuasiChar {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) (f : 𝓢(v.Completion, ℂ)) (ε : ZMod 2) (s : ℂ) :
    localZetaInfinitePlace v f (realPlaceQuasiChar hv ε s) =
      localZetaReal (schwartzEquivReal hv f) ε s := by
  classical
  simp only [localZetaInfinitePlace, hv, ↓reduceDIte]
  have huniq := (existsUnique_realPlaceQuasiChar hv (realPlaceQuasiChar hv ε s)).choose_spec.2
    (ε, s) rfl
  rw [← huniq]

/-- Evaluating `localZetaInfinitePlace v f` at `complexPlaceQuasiChar hv r s` gives
`localZetaComplex (schwartzEquivComplex hv f) r s`. -/
@[simp]
theorem localZetaInfinitePlace_complexPlaceQuasiChar {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsComplex) (f : 𝓢(v.Completion, ℂ)) (r : ℤ) (s : ℂ) :
    localZetaInfinitePlace v f (complexPlaceQuasiChar hv r s) =
      localZetaComplex (schwartzEquivComplex hv f) r s := by
  classical
  have hnr : ¬ v.IsReal := not_isReal_iff_isComplex.mpr hv
  simp only [localZetaInfinitePlace, hnr, ↓reduceDIte]
  have huniq := (existsUnique_complexPlaceQuasiChar hv (complexPlaceQuasiChar hv r s)).choose_spec.2
    (r, s) rfl
  rw [← huniq]

/-- **Agreement with the defining integral on `Ω(F_vˣ)_{>0}`**: whenever `c` lies in the positive
half-plane, `localZetaInfinitePlace v f c = ∫_{F_vˣ} f(g) * c(g) dμ_v(g)`. -/
theorem localZetaInfinitePlace_eq_int_of_isPositiveHalfPlane {K : Type*} [Field K]
    (v : InfinitePlace K) (f : 𝓢(v.Completion, ℂ)) {c : QuasiCharacter v.Completionˣ}
    (hc : (realModulatedGroupInfinitePlace v).IsPositiveHalfPlane c) :
    localZetaInfinitePlace v f c = localZetaInfinitePlaceInt v f c := by
  by_cases hv : v.IsReal
  · obtain ⟨⟨ε, s⟩, rfl, _⟩ := existsUnique_realPlaceQuasiChar hv c
    have hs : 0 < s.re := (isPositiveHalfPlane_realPlaceQuasiChar_iff hv ε s).mp hc
    rw [localZetaInfinitePlace_realPlaceQuasiChar, localZetaInfinitePlaceInt_realPlaceQuasiChar,
      localZetaReal_eq_int_of_re_pos _ ε hs]
  · have hvc : v.IsComplex := not_isReal_iff_isComplex.mp hv
    obtain ⟨⟨r, s⟩, rfl, _⟩ := existsUnique_complexPlaceQuasiChar hvc c
    have hs : 0 < s.re := (isPositiveHalfPlane_complexPlaceQuasiChar_iff hvc r s).mp hc
    rw [localZetaInfinitePlace_complexPlaceQuasiChar,
      localZetaInfinitePlaceInt_complexPlaceQuasiChar,
      localZetaComplex_eq_int_of_re_pos _ r hs]

/-- **Functional-equation representation on `Re(c) < 1`**: whenever `ĉ ∈ Ω(F_vˣ)_{>0}`,
`Z_v(f, c) = ρ_v(c) * Z_v^{int}(f̂, ĉ)`. -/
theorem localZetaInfinitePlace_eq_rho_mul_int_of_dual_isPositiveHalfPlane {K : Type*} [Field K]
    (v : InfinitePlace K) (f : 𝓢(v.Completion, ℂ)) {c : QuasiCharacter v.Completionˣ}
    (hc' : (realModulatedGroupInfinitePlace v).IsPositiveHalfPlane
      ((realModulatedGroupInfinitePlace v).dualQuasiChar c)) :
    localZetaInfinitePlace v f c =
      rhoInfinitePlace v c *
        localZetaInfinitePlaceInt v (infinitePlaceFourier v f)
          ((realModulatedGroupInfinitePlace v).dualQuasiChar c) := by
  by_cases hv : v.IsReal
  · obtain ⟨⟨ε, s⟩, rfl, _⟩ := existsUnique_realPlaceQuasiChar hv c
    have hs1 : s.re < 1 := by
      rw [dualQuasiChar_realPlaceQuasiChar, isPositiveHalfPlane_realPlaceQuasiChar_iff] at hc'
      simp only [sub_re, one_re] at hc'
      linarith
    rw [dualQuasiChar_realPlaceQuasiChar, localZetaInfinitePlace_realPlaceQuasiChar,
      rhoInfinitePlace_realPlaceQuasiChar, localZetaInfinitePlaceInt_realPlaceQuasiChar,
      schwartzEquivReal_infinitePlaceFourier,
      localZetaReal_eq_rho_mul_int_of_re_lt_one _ ε hs1]
  · have hvc : v.IsComplex := not_isReal_iff_isComplex.mp hv
    obtain ⟨⟨r, s⟩, rfl, _⟩ := existsUnique_complexPlaceQuasiChar hvc c
    have hs1 : s.re < 1 := by
      rw [dualQuasiChar_complexPlaceQuasiChar,
        isPositiveHalfPlane_complexPlaceQuasiChar_iff] at hc'
      simp only [sub_re, one_re] at hc'
      linarith
    rw [dualQuasiChar_complexPlaceQuasiChar, localZetaInfinitePlace_complexPlaceQuasiChar,
      rhoInfinitePlace_complexPlaceQuasiChar, localZetaInfinitePlaceInt_complexPlaceQuasiChar,
      schwartzEquivComplex_infinitePlaceFourier,
      localZetaComplex_eq_rho_mul_int_of_re_lt_one _ r hs1]

/-- Predicate characterizing the archimedean pole quasi-characters `c ∈ Ω(F_vˣ)` of `ρ_v`
(and hence of `Z_v`): `c_{0, 2k}` and `c_{1, 2k}` at real places, and `c_{r, m}` at complex
places. -/
def IsArchimedeanPoleChar {K : Type*} [Field K] (v : InfinitePlace K)
    (c : QuasiCharacter v.Completionˣ) : Prop :=
  (∃ hv : v.IsReal,
    (∃ k : ℕ, c = infinitePlaceRealEvenPoleChar hv k) ∨
      (∃ k : ℕ, c = infinitePlaceRealOddPoleChar hv k)) ∨
  (∃ hv : v.IsComplex, ∃ r : ℤ, ∃ m : ℕ, c = infinitePlaceComplexPoleChar hv r m)

/-- Characterization of `IsArchimedeanPoleChar` on `realPlaceQuasiChar hv 0 s`. -/
@[simp]
theorem isArchimedeanPoleChar_realEven_iff {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) (s : ℂ) :
    IsArchimedeanPoleChar v (realPlaceQuasiChar hv 0 s) ↔ ∃ k : ℕ, s = -((2 * k : ℕ) : ℂ) := by
  constructor
  · rintro (⟨_, ⟨k, hk⟩ | ⟨k, hk⟩⟩ | ⟨hvc, _, _, _⟩)
    · rw [infinitePlaceRealEvenPoleChar_def] at hk
      have hpair := (existsUnique_realPlaceQuasiChar hv (realPlaceQuasiChar hv 0 s)).unique
        (y₁ := (0, s)) (y₂ := (0, -((2 * k : ℕ) : ℂ))) rfl hk
      exact ⟨k, congrArg Prod.snd hpair⟩
    · rw [infinitePlaceRealOddPoleChar_def] at hk
      have hpair := (existsUnique_realPlaceQuasiChar hv (realPlaceQuasiChar hv 0 s)).unique
        (y₁ := (0, s)) (y₂ := (1, -((2 * k + 1 : ℕ) : ℂ))) rfl hk
      have h01 : (0 : ZMod 2) = 1 := congrArg Prod.fst hpair
      exact absurd h01 (by decide)
    · exact absurd hv (not_isReal_iff_isComplex.mpr hvc)
  · rintro ⟨k, rfl⟩
    exact Or.inl ⟨hv, Or.inl ⟨k, (infinitePlaceRealEvenPoleChar_def hv k).symm⟩⟩

/-- Characterization of `IsArchimedeanPoleChar` on `realPlaceQuasiChar hv 1 s`. -/
@[simp]
theorem isArchimedeanPoleChar_realOdd_iff {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) (s : ℂ) :
    IsArchimedeanPoleChar v (realPlaceQuasiChar hv 1 s) ↔ ∃ k : ℕ, s = -((2 * k + 1 : ℕ) : ℂ) := by
  constructor
  · rintro (⟨_, ⟨k, hk⟩ | ⟨k, hk⟩⟩ | ⟨hvc, _, _, _⟩)
    · rw [infinitePlaceRealEvenPoleChar_def] at hk
      have hpair := (existsUnique_realPlaceQuasiChar hv (realPlaceQuasiChar hv 1 s)).unique
        (y₁ := (1, s)) (y₂ := (0, -((2 * k : ℕ) : ℂ))) rfl hk
      have h10 : (1 : ZMod 2) = 0 := congrArg Prod.fst hpair
      exact absurd h10 (by decide)
    · rw [infinitePlaceRealOddPoleChar_def] at hk
      have hpair := (existsUnique_realPlaceQuasiChar hv (realPlaceQuasiChar hv 1 s)).unique
        (y₁ := (1, s)) (y₂ := (1, -((2 * k + 1 : ℕ) : ℂ))) rfl hk
      exact ⟨k, congrArg Prod.snd hpair⟩
    · exact absurd hv (not_isReal_iff_isComplex.mpr hvc)
  · rintro ⟨k, rfl⟩
    exact Or.inl ⟨hv, Or.inr ⟨k, (infinitePlaceRealOddPoleChar_def hv k).symm⟩⟩

/-- Characterization of `IsArchimedeanPoleChar` on `complexPlaceQuasiChar hv r s`. -/
@[simp]
theorem isArchimedeanPoleChar_complex_iff {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsComplex) (r : ℤ) (s : ℂ) :
    IsArchimedeanPoleChar v (complexPlaceQuasiChar hv r s) ↔
      ∃ m : ℕ, s = -(r.natAbs : ℂ) / 2 - (m : ℂ) := by
  constructor
  · rintro (⟨hvr, _⟩ | ⟨_, r', m, hm⟩)
    · exact absurd hvr (not_isReal_iff_isComplex.mpr hv)
    · rw [infinitePlaceComplexPoleChar_def] at hm
      have hpair := (existsUnique_complexPlaceQuasiChar hv
        (complexPlaceQuasiChar hv r s)).unique
        (y₁ := (r, s)) (y₂ := (r', -(r'.natAbs : ℂ) / 2 - (m : ℂ))) rfl hm
      obtain ⟨hr_eq, hs_eq⟩ := Prod.mk.inj hpair
      subst hr_eq
      exact ⟨m, hs_eq⟩
  · rintro ⟨m, rfl⟩
    exact Or.inr ⟨hv, r, m, (infinitePlaceComplexPoleChar_def hv r m).symm⟩

/-- **Global archimedean local functional equation**: away from the poles and dual-poles of `ρ_v`,
`Z_v(f, c) = ρ_v(c) * Z_v(f̂, ĉ)`. -/
theorem localZetaInfinitePlace_functional_equation {K : Type*} [Field K] (v : InfinitePlace K)
    (f : 𝓢(v.Completion, ℂ)) {c : QuasiCharacter v.Completionˣ}
    (hc : ¬ IsArchimedeanPoleChar v c)
    (hc' : ¬ IsArchimedeanPoleChar v ((realModulatedGroupInfinitePlace v).dualQuasiChar c)) :
    localZetaInfinitePlace v f c =
      rhoInfinitePlace v c *
        localZetaInfinitePlace v (infinitePlaceFourier v f)
          ((realModulatedGroupInfinitePlace v).dualQuasiChar c) := by
  by_cases hv : v.IsReal
  · obtain ⟨⟨ε, s⟩, rfl, _⟩ := existsUnique_realPlaceQuasiChar hv c
    rw [dualQuasiChar_realPlaceQuasiChar] at hc' ⊢
    rw [localZetaInfinitePlace_realPlaceQuasiChar, localZetaInfinitePlace_realPlaceQuasiChar,
      rhoInfinitePlace_realPlaceQuasiChar, schwartzEquivReal_infinitePlaceFourier]
    have hε : ∀ e : ZMod 2, e = 0 ∨ e = 1 := by decide
    rcases hε ε with rfl | rfl
    · have h1 : Gammaℝ s ≠ 0 := by
        intro hz
        obtain ⟨k, hk⟩ := Gammaℝ_eq_zero_iff.mp hz
        exact hc ((isArchimedeanPoleChar_realEven_iff hv s).mpr ⟨k, by push_cast; exact hk⟩)
      have h2 : Gammaℝ (1 - s) ≠ 0 := by
        intro hz
        obtain ⟨k, hk⟩ := Gammaℝ_eq_zero_iff.mp hz
        exact hc' ((isArchimedeanPoleChar_realEven_iff hv (1 - s)).mpr ⟨k, by push_cast; exact hk⟩)
      exact localZetaReal_functional_equation (schwartzEquivReal hv f) 0 (by simpa using h1)
        (by simpa using h2)
    · have h1 : Gammaℝ (s + 1) ≠ 0 := by
        intro hz
        obtain ⟨k, hk⟩ := Gammaℝ_eq_zero_iff.mp hz
        exact hc ((isArchimedeanPoleChar_realOdd_iff hv s).mpr
          ⟨k, by push_cast; linear_combination hk⟩)
      have h2 : Gammaℝ (2 - s) ≠ 0 := by
        intro hz
        obtain ⟨k, hk⟩ := Gammaℝ_eq_zero_iff.mp hz
        have h1s : 1 - s = -((2 * k + 1 : ℕ) : ℂ) := by push_cast; linear_combination hk
        exact hc' ((isArchimedeanPoleChar_realOdd_iff hv (1 - s)).mpr ⟨k, h1s⟩)
      exact localZetaReal_functional_equation (schwartzEquivReal hv f) 1 (by simpa using h1)
        (by simpa using h2)
  · have hvc : v.IsComplex := not_isReal_iff_isComplex.mp hv
    obtain ⟨⟨r, s⟩, rfl, _⟩ := existsUnique_complexPlaceQuasiChar hvc c
    rw [dualQuasiChar_complexPlaceQuasiChar] at hc' ⊢
    rw [localZetaInfinitePlace_complexPlaceQuasiChar, localZetaInfinitePlace_complexPlaceQuasiChar,
      rhoInfinitePlace_complexPlaceQuasiChar, schwartzEquivComplex_infinitePlaceFourier]
    have h1 : Gammaℂ (s + (r.natAbs : ℂ) / 2) ≠ 0 := by
      rw [Gammaℂ_def]
      refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Gamma_ne_zero fun m hm ↦
        hc ((isArchimedeanPoleChar_complex_iff hvc r s).mpr ⟨m, by linear_combination hm⟩))
      exact cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero two_ne_zero
        (ofReal_ne_zero.mpr Real.pi_ne_zero)))
    have h2 : Gammaℂ ((1 - s) + (r.natAbs : ℂ) / 2) ≠ 0 := by
      rw [Gammaℂ_def]
      refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Gamma_ne_zero fun m hm ↦ by
        have hmr : (-r).natAbs = r.natAbs := Int.natAbs_neg r
        exact hc' ((isArchimedeanPoleChar_complex_iff hvc (-r) (1 - s)).mpr
          ⟨m, by rw [hmr]; linear_combination hm⟩))
      exact cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero two_ne_zero
        (ofReal_ne_zero.mpr Real.pi_ne_zero)))
    exact localZetaComplex_functional_equation (schwartzEquivComplex hvc f) r h1 h2

/-- **Global meromorphy on every connected component `Ω(F_vˣ)(ω)`**: for every archimedean place
`v`, every `f ∈ 𝓢(F_v, ℂ)`, and every unitary character `ω ∈ (F_vˣ)^1^`, the component function
`s ↦ Z_v(f, ω |·|_v ^ s)` is meromorphic on `ℂ`. -/
theorem meromorphic_localZetaInfinitePlace_component {K : Type*} [Field K] (v : InfinitePlace K)
    (f : 𝓢(v.Completion, ℂ))
    (ω : QuasiCharacter (realModulatedGroupInfinitePlace v).normOneSubgroup) :
    Meromorphic (fun s : ℂ ↦
      localZetaInfinitePlace v f ((realModulatedGroupInfinitePlace v).componentChar ω s)) := by
  by_cases hv : v.IsReal
  · obtain ⟨ε, hε, _⟩ := existsUnique_realPlaceQuasiChar_componentChar hv ω
    have hfun : (fun s : ℂ ↦
        localZetaInfinitePlace v f ((realModulatedGroupInfinitePlace v).componentChar ω s)) =
        localZetaReal (schwartzEquivReal hv f) ε :=
      funext fun s ↦ by rw [hε s, localZetaInfinitePlace_realPlaceQuasiChar]
    rw [hfun]
    exact meromorphic_localZetaReal (schwartzEquivReal hv f) ε
  · have hvc : v.IsComplex := not_isReal_iff_isComplex.mp hv
    obtain ⟨r, hr, _⟩ := existsUnique_complexPlaceQuasiChar_componentChar hvc ω
    have hfun : (fun s : ℂ ↦
        localZetaInfinitePlace v f ((realModulatedGroupInfinitePlace v).componentChar ω s)) =
        localZetaComplex (schwartzEquivComplex hvc f) r :=
      funext fun s ↦ by rw [hr s, localZetaInfinitePlace_complexPlaceQuasiChar]
    rw [hfun]
    exact meromorphic_localZetaComplex (schwartzEquivComplex hvc f) r

/-- **Simple-pole bound on every connected component `Ω(F_vˣ)(ω)`**: every pole of
`s ↦ Z_v(f, ω |·|_v ^ s)` is at most simple (`-1 ≤ meromorphicOrderAt`). -/
theorem neg_one_le_meromorphicOrderAt_localZetaInfinitePlace_component {K : Type*} [Field K]
    (v : InfinitePlace K) (f : 𝓢(v.Completion, ℂ))
    (ω : QuasiCharacter (realModulatedGroupInfinitePlace v).normOneSubgroup) (s : ℂ) :
    (-1 : WithTop ℤ) ≤ meromorphicOrderAt (fun z : ℂ ↦
      localZetaInfinitePlace v f ((realModulatedGroupInfinitePlace v).componentChar ω z)) s := by
  by_cases hv : v.IsReal
  · obtain ⟨ε, hε, _⟩ := existsUnique_realPlaceQuasiChar_componentChar hv ω
    have hfun : (fun z : ℂ ↦
        localZetaInfinitePlace v f ((realModulatedGroupInfinitePlace v).componentChar ω z)) =
        localZetaReal (schwartzEquivReal hv f) ε :=
      funext fun z ↦ by rw [hε z, localZetaInfinitePlace_realPlaceQuasiChar]
    rw [hfun]
    exact neg_one_le_meromorphicOrderAt_localZetaReal (schwartzEquivReal hv f) ε s
  · have hvc : v.IsComplex := not_isReal_iff_isComplex.mp hv
    obtain ⟨r, hr, _⟩ := existsUnique_complexPlaceQuasiChar_componentChar hvc ω
    have hfun : (fun z : ℂ ↦
        localZetaInfinitePlace v f ((realModulatedGroupInfinitePlace v).componentChar ω z)) =
        localZetaComplex (schwartzEquivComplex hvc f) r :=
      funext fun z ↦ by rw [hr z, localZetaInfinitePlace_complexPlaceQuasiChar]
    rw [hfun]
    exact neg_one_le_meromorphicOrderAt_localZetaComplex (schwartzEquivComplex hvc f) r s

/-- **Analyticity away from archimedean pole quasi-characters**: on every connected component
`Ω(F_vˣ)(ω)`, `s ↦ Z_v(f, ω |·|_v ^ s)` is analytic at every non-pole `s`. -/
theorem analyticAt_localZetaInfinitePlace_component_of_not_pole {K : Type*} [Field K]
    (v : InfinitePlace K) (f : 𝓢(v.Completion, ℂ))
    (ω : QuasiCharacter (realModulatedGroupInfinitePlace v).normOneSubgroup) {s : ℂ}
    (hs : ¬ IsArchimedeanPoleChar v ((realModulatedGroupInfinitePlace v).componentChar ω s)) :
    AnalyticAt ℂ (fun z : ℂ ↦
      localZetaInfinitePlace v f ((realModulatedGroupInfinitePlace v).componentChar ω z)) s := by
  by_cases hv : v.IsReal
  · obtain ⟨ε, hε, _⟩ := existsUnique_realPlaceQuasiChar_componentChar hv ω
    have hfun : (fun z : ℂ ↦
        localZetaInfinitePlace v f ((realModulatedGroupInfinitePlace v).componentChar ω z)) =
        localZetaReal (schwartzEquivReal hv f) ε :=
      funext fun z ↦ by rw [hε z, localZetaInfinitePlace_realPlaceQuasiChar]
    rw [hfun]
    rw [hε s] at hs
    refine analyticAt_localZetaReal_of_not_pole (schwartzEquivReal hv f) ε ?_ ?_
    · rintro rfl k hk
      exact hs ((isArchimedeanPoleChar_realEven_iff hv s).mpr ⟨k, hk⟩)
    · rintro rfl k hk
      exact hs ((isArchimedeanPoleChar_realOdd_iff hv s).mpr ⟨k, hk⟩)
  · have hvc : v.IsComplex := not_isReal_iff_isComplex.mp hv
    obtain ⟨r, hr, _⟩ := existsUnique_complexPlaceQuasiChar_componentChar hvc ω
    have hfun : (fun z : ℂ ↦
        localZetaInfinitePlace v f ((realModulatedGroupInfinitePlace v).componentChar ω z)) =
        localZetaComplex (schwartzEquivComplex hvc f) r :=
      funext fun z ↦ by rw [hr z, localZetaInfinitePlace_complexPlaceQuasiChar]
    rw [hfun]
    rw [hr s] at hs
    exact analyticAt_localZetaComplex_of_ne_pole (schwartzEquivComplex hvc f) r fun m hm ↦
      hs ((isArchimedeanPoleChar_complex_iff hvc r s).mpr ⟨m, hm⟩)

/-- No archimedean pole quasi-character lies in the positive half-plane `Ω(F_vˣ)_{>0}`. -/
theorem not_isArchimedeanPoleChar_of_isPositiveHalfPlane {K : Type*} [Field K]
    (v : InfinitePlace K) {c : QuasiCharacter v.Completionˣ}
    (hc : (realModulatedGroupInfinitePlace v).IsPositiveHalfPlane c) :
    ¬ IsArchimedeanPoleChar v c := by
  intro hpole
  have hre : ((realModulatedGroupInfinitePlace v).componentExponent c).re ≤ 0 := by
    rcases hpole with ⟨hv, ⟨k, hk⟩ | ⟨k, hk⟩⟩ | ⟨hvc, r, m, hm⟩
    · rw [hk, infinitePlaceRealEvenPoleChar_def, componentExponent_realPlaceQuasiChar]
      simp
    · rw [hk, infinitePlaceRealOddPoleChar_def, componentExponent_realPlaceQuasiChar]
      simp
      linarith [Nat.cast_nonneg (α := ℝ) k]
    · rw [hm, infinitePlaceComplexPoleChar_def, componentExponent_complexPlaceQuasiChar]
      simp only [sub_re, div_ofNat_re, neg_re, natCast_re]
      linarith [Nat.cast_nonneg (α := ℝ) r.natAbs, Nat.cast_nonneg (α := ℝ) m]
  rw [← (realModulatedGroupInfinitePlace v).componentChar_componentUnitary_componentExponent c,
    (realModulatedGroupInfinitePlace v).isPositiveHalfPlane_componentChar_iff] at hc
  exact not_lt_of_ge hre hc

/-- **Analyticity on the positive half-plane `Re(s) > 0`** for every archimedean place `v` and
every connected component `ω`. -/
theorem analyticAt_localZetaInfinitePlace_component_of_re_pos {K : Type*} [Field K]
    (v : InfinitePlace K) (f : 𝓢(v.Completion, ℂ))
    (ω : QuasiCharacter (realModulatedGroupInfinitePlace v).normOneSubgroup) {s : ℂ}
    (hs : 0 < s.re) :
    AnalyticAt ℂ (fun z : ℂ ↦
      localZetaInfinitePlace v f ((realModulatedGroupInfinitePlace v).componentChar ω z)) s :=
  analyticAt_localZetaInfinitePlace_component_of_not_pole v f ω
    (not_isArchimedeanPoleChar_of_isPositiveHalfPlane v
      (((realModulatedGroupInfinitePlace v).isPositiveHalfPlane_componentChar_iff ω s).mpr hs))

/-! ### Exact Poles and Residues of `Z_v(f, c)` at Archimedean Places -/

/-- Explicit Schwartz pole witness at a real infinite place `v` of order `n`: transported from
`x ↦ x^n * exp(-π x²)` on `ℝ`. -/
def infinitePlaceRealPoleWitness {K : Type*} [Field K] {v : InfinitePlace K} (hv : v.IsReal)
    (n : ℕ) : 𝓢(v.Completion, ℂ) :=
  (schwartzEquivReal hv).symm (realPoleWitness n)

/-- Applying `schwartzEquivReal hv` to `infinitePlaceRealPoleWitness hv n` recovers
`realPoleWitness n`. -/
@[simp]
theorem schwartzEquivReal_infinitePlaceRealPoleWitness {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) (n : ℕ) :
    schwartzEquivReal hv (infinitePlaceRealPoleWitness hv n) = realPoleWitness n := by
  rw [infinitePlaceRealPoleWitness, ContinuousLinearEquiv.apply_symm_apply]

/-- Explicit Schwartz pole witness at a complex infinite place `v`: transported from
`z ↦ z^a * conj(z)^b * exp(-2π ‖z‖²)` on `ℂ`. -/
def infinitePlaceComplexPoleWitness {K : Type*} [Field K] {v : InfinitePlace K} (hv : v.IsComplex)
    (a b : ℕ) : 𝓢(v.Completion, ℂ) :=
  (schwartzEquivComplex hv).symm (complexPoleWitness a b)

/-- Applying `schwartzEquivComplex hv` to `infinitePlaceComplexPoleWitness hv a b` recovers
`complexPoleWitness a b`. -/
@[simp]
theorem schwartzEquivComplex_infinitePlaceComplexPoleWitness {K : Type*} [Field K]
    {v : InfinitePlace K} (hv : v.IsComplex) (a b : ℕ) :
    schwartzEquivComplex hv (infinitePlaceComplexPoleWitness hv a b) = complexPoleWitness a b := by
  rw [infinitePlaceComplexPoleWitness, ContinuousLinearEquiv.apply_symm_apply]

/-- **Exact simple-pole locus at a real place (even component `Ω(F_vˣ)(1)`)**: `s` is a pole
(equivalently, simple pole) of `z ↦ Z_v(f, realPlaceQuasiChar hv 0 z)` for some
`f ∈ 𝓢(F_v, ℂ)` iff `s = -2k` for some `k : ℕ`. -/
theorem exists_meromorphicOrderAt_localZetaInfinitePlace_realEven_eq_neg_one_iff {K : Type*}
    [Field K] {v : InfinitePlace K} (hv : v.IsReal) (s : ℂ) :
    (∃ f : 𝓢(v.Completion, ℂ),
      meromorphicOrderAt (fun z ↦ localZetaInfinitePlace v f (realPlaceQuasiChar hv 0 z)) s = -1) ↔
      ∃ k : ℕ, s = -((2 * k : ℕ) : ℂ) := by
  constructor
  · rintro ⟨f, hf⟩
    have hfun : (fun z ↦ localZetaInfinitePlace v f (realPlaceQuasiChar hv 0 z)) =
        localZetaReal (schwartzEquivReal hv f) 0 :=
      funext fun z ↦ localZetaInfinitePlace_realPlaceQuasiChar hv f 0 z
    rw [hfun] at hf
    exact (exists_meromorphicOrderAt_localZetaReal_zero_eq_neg_one_iff s).mp
      ⟨schwartzEquivReal hv f, hf⟩
  · intro hs
    obtain ⟨g, hg⟩ := (exists_meromorphicOrderAt_localZetaReal_zero_eq_neg_one_iff s).mpr hs
    refine ⟨(schwartzEquivReal hv).symm g, ?_⟩
    have hfun : (fun z ↦ localZetaInfinitePlace v ((schwartzEquivReal hv).symm g)
        (realPlaceQuasiChar hv 0 z)) = localZetaReal g 0 :=
      funext fun z ↦ by
        rw [localZetaInfinitePlace_realPlaceQuasiChar, ContinuousLinearEquiv.apply_symm_apply]
    rw [hfun]
    exact hg

/-- **Exact simple-pole locus at a real place (odd component `Ω(F_vˣ)(sgn)`)**: `s` is a pole
(equivalently, simple pole) of `z ↦ Z_v(f, realPlaceQuasiChar hv 1 z)` for some
`f ∈ 𝓢(F_v, ℂ)` iff `s = -(2k + 1)` for some `k : ℕ`. -/
theorem exists_meromorphicOrderAt_localZetaInfinitePlace_realOdd_eq_neg_one_iff {K : Type*}
    [Field K] {v : InfinitePlace K} (hv : v.IsReal) (s : ℂ) :
    (∃ f : 𝓢(v.Completion, ℂ),
      meromorphicOrderAt (fun z ↦ localZetaInfinitePlace v f (realPlaceQuasiChar hv 1 z)) s = -1) ↔
      ∃ k : ℕ, s = -((2 * k + 1 : ℕ) : ℂ) := by
  constructor
  · rintro ⟨f, hf⟩
    have hfun : (fun z ↦ localZetaInfinitePlace v f (realPlaceQuasiChar hv 1 z)) =
        localZetaReal (schwartzEquivReal hv f) 1 :=
      funext fun z ↦ localZetaInfinitePlace_realPlaceQuasiChar hv f 1 z
    rw [hfun] at hf
    exact (exists_meromorphicOrderAt_localZetaReal_one_eq_neg_one_iff s).mp
      ⟨schwartzEquivReal hv f, hf⟩
  · intro hs
    obtain ⟨g, hg⟩ := (exists_meromorphicOrderAt_localZetaReal_one_eq_neg_one_iff s).mpr hs
    refine ⟨(schwartzEquivReal hv).symm g, ?_⟩
    have hfun : (fun z ↦ localZetaInfinitePlace v ((schwartzEquivReal hv).symm g)
        (realPlaceQuasiChar hv 1 z)) = localZetaReal g 1 :=
      funext fun z ↦ by
        rw [localZetaInfinitePlace_realPlaceQuasiChar, ContinuousLinearEquiv.apply_symm_apply]
    rw [hfun]
    exact hg

/-- **Exact simple-pole locus at a complex place (component `Ω(F_vˣ)(χ_r)`)**: `s` is a pole
(equivalently, simple pole) of `z ↦ Z_v(f, complexPlaceQuasiChar hv r z)` for some
`f ∈ 𝓢(F_v, ℂ)` iff `s = -|r|/2 - m` for some `m : ℕ`. -/
theorem exists_meromorphicOrderAt_localZetaInfinitePlace_complex_eq_neg_one_iff {K : Type*}
    [Field K] {v : InfinitePlace K} (hv : v.IsComplex) (r : ℤ) (s : ℂ) :
    (∃ f : 𝓢(v.Completion, ℂ),
      meromorphicOrderAt (fun z ↦ localZetaInfinitePlace v f (complexPlaceQuasiChar hv r z)) s =
        -1) ↔
      ∃ m : ℕ, s = -(r.natAbs : ℂ) / 2 - (m : ℂ) := by
  constructor
  · rintro ⟨f, hf⟩
    have hfun : (fun z ↦ localZetaInfinitePlace v f (complexPlaceQuasiChar hv r z)) =
        localZetaComplex (schwartzEquivComplex hv f) r :=
      funext fun z ↦ localZetaInfinitePlace_complexPlaceQuasiChar hv f r z
    rw [hfun] at hf
    exact (exists_meromorphicOrderAt_localZetaComplex_eq_neg_one_iff r s).mp
      ⟨schwartzEquivComplex hv f, hf⟩
  · intro hs
    obtain ⟨g, hg⟩ := (exists_meromorphicOrderAt_localZetaComplex_eq_neg_one_iff r s).mpr hs
    refine ⟨(schwartzEquivComplex hv).symm g, ?_⟩
    have hfun : (fun z ↦ localZetaInfinitePlace v ((schwartzEquivComplex hv).symm g)
        (complexPlaceQuasiChar hv r z)) = localZetaComplex g r :=
      funext fun z ↦ by
        rw [localZetaInfinitePlace_complexPlaceQuasiChar, ContinuousLinearEquiv.apply_symm_apply]
    rw [hfun]
    exact hg

/-- **Residue factorization at a real place (even poles)**:
`Res_{s = -2k} Z_v(f, realPlaceQuasiChar hv 0 s) =
(Res_{s = -2k} ρ_v) * Z_v^{int}(f̂, ĉ_{0, 2k})`. -/
theorem residue_localZetaInfinitePlace_realEven_eq_mul {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) (f : 𝓢(v.Completion, ℂ)) (k : ℕ) :
    residue (fun z ↦ localZetaInfinitePlace v f (realPlaceQuasiChar hv 0 z))
        (-((2 * k : ℕ) : ℂ)) =
      residue (fun z ↦ rhoInfinitePlace v (realPlaceQuasiChar hv 0 z)) (-((2 * k : ℕ) : ℂ)) *
        localZetaInfinitePlaceInt v (infinitePlaceFourier v f)
          ((realModulatedGroupInfinitePlace v).dualQuasiChar
            (infinitePlaceRealEvenPoleChar hv k)) := by
  have hfunZ : (fun z ↦ localZetaInfinitePlace v f (realPlaceQuasiChar hv 0 z)) =
      localZetaReal (schwartzEquivReal hv f) 0 :=
    funext fun z ↦ localZetaInfinitePlace_realPlaceQuasiChar hv f 0 z
  have hfunR : (fun z ↦ rhoInfinitePlace v (realPlaceQuasiChar hv 0 z)) = rhoRealEven :=
    funext fun z ↦ by rw [rhoInfinitePlace_realPlaceQuasiChar, rhoReal_zero]
  rw [hfunZ, hfunR, infinitePlaceRealEvenPoleChar_def, dualQuasiChar_realPlaceQuasiChar,
    localZetaInfinitePlaceInt_realPlaceQuasiChar, schwartzEquivReal_infinitePlaceFourier,
    sub_neg_eq_add]
  exact residue_localZetaReal_zero_eq_mul (schwartzEquivReal hv f) k

/-- **Residue factorization at a real place (odd poles)**:
`Res_{s = -(2k + 1)} Z_v(f, realPlaceQuasiChar hv 1 s) =
(Res_{s = -(2k + 1)} ρ_v) * Z_v^{int}(f̂, ĉ_{1, 2k})`. -/
theorem residue_localZetaInfinitePlace_realOdd_eq_mul {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) (f : 𝓢(v.Completion, ℂ)) (k : ℕ) :
    residue (fun z ↦ localZetaInfinitePlace v f (realPlaceQuasiChar hv 1 z))
        (-((2 * k + 1 : ℕ) : ℂ)) =
      residue (fun z ↦ rhoInfinitePlace v (realPlaceQuasiChar hv 1 z)) (-((2 * k + 1 : ℕ) : ℂ)) *
        localZetaInfinitePlaceInt v (infinitePlaceFourier v f)
          ((realModulatedGroupInfinitePlace v).dualQuasiChar
            (infinitePlaceRealOddPoleChar hv k)) := by
  have hfunZ : (fun z ↦ localZetaInfinitePlace v f (realPlaceQuasiChar hv 1 z)) =
      localZetaReal (schwartzEquivReal hv f) 1 :=
    funext fun z ↦ localZetaInfinitePlace_realPlaceQuasiChar hv f 1 z
  have hfunR : (fun z ↦ rhoInfinitePlace v (realPlaceQuasiChar hv 1 z)) = rhoRealOdd :=
    funext fun z ↦ by rw [rhoInfinitePlace_realPlaceQuasiChar, rhoReal_one]
  rw [hfunZ, hfunR, infinitePlaceRealOddPoleChar_def, dualQuasiChar_realPlaceQuasiChar,
    localZetaInfinitePlaceInt_realPlaceQuasiChar, schwartzEquivReal_infinitePlaceFourier,
    sub_neg_eq_add]
  exact residue_localZetaReal_one_eq_mul (schwartzEquivReal hv f) k

/-- **Residue factorization at a complex place**:
`Res_{s = -|r|/2 - m} Z_v(f, complexPlaceQuasiChar hv r s) =
(Res_{s = -|r|/2 - m} ρ_v) * Z_v^{int}(f̂, ĉ_{r, m})`. -/
theorem residue_localZetaInfinitePlace_complex_eq_mul {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsComplex) (f : 𝓢(v.Completion, ℂ)) (r : ℤ) (m : ℕ) :
    residue (fun z ↦ localZetaInfinitePlace v f (complexPlaceQuasiChar hv r z))
        (-(r.natAbs : ℂ) / 2 - (m : ℂ)) =
      residue (fun z ↦ rhoInfinitePlace v (complexPlaceQuasiChar hv r z))
          (-(r.natAbs : ℂ) / 2 - (m : ℂ)) *
        localZetaInfinitePlaceInt v (infinitePlaceFourier v f)
          ((realModulatedGroupInfinitePlace v).dualQuasiChar
            (infinitePlaceComplexPoleChar hv r m)) := by
  have hfunZ : (fun z ↦ localZetaInfinitePlace v f (complexPlaceQuasiChar hv r z)) =
      localZetaComplex (schwartzEquivComplex hv f) r :=
    funext fun z ↦ localZetaInfinitePlace_complexPlaceQuasiChar hv f r z
  have hfunR : (fun z ↦ rhoInfinitePlace v (complexPlaceQuasiChar hv r z)) = rhoComplex r :=
    funext fun z ↦ rhoInfinitePlace_complexPlaceQuasiChar hv r z
  rw [hfunZ, hfunR, infinitePlaceComplexPoleChar_def, dualQuasiChar_complexPlaceQuasiChar,
    localZetaInfinitePlaceInt_complexPlaceQuasiChar, schwartzEquivComplex_infinitePlaceFourier]
  have hexp : 1 - (-(r.natAbs : ℂ) / 2 - (m : ℂ)) = 1 + (r.natAbs : ℂ) / 2 + (m : ℂ) := by ring
  rw [hexp]
  exact residue_localZetaComplex_eq_mul (schwartzEquivComplex hv f) r m

/-- Helper: intertwining iterated line derivatives along `1 ∈ v.Completion` with
`iteratedDeriv` on `ℝ` via `schwartzEquivReal hv`. -/
private lemma iteratedDeriv_schwartzEquivReal_zero {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) (n : ℕ) (f : 𝓢(v.Completion, ℂ)) :
    iteratedDeriv n (schwartzEquivReal hv f) 0 =
      ((∂_{(1 : v.Completion)})^[n] f) 0 := by
  have h1 : ∀ g : 𝓢(v.Completion, ℂ),
      ∂_{(1 : ℝ)} (schwartzEquivReal hv g) = schwartzEquivReal hv (∂_{(1 : v.Completion)} g) := by
    intro g
    have hmap : (completionLinearIsometryEquivReal hv).symm.toContinuousLinearEquiv (1 : ℝ) =
        (1 : v.Completion) := by
      rw [LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        completionLinearIsometryEquivReal_symm_apply, map_one]
    have hcomp := SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv (𝕜 := ℂ) (1 : ℝ)
      (completionLinearIsometryEquivReal hv).symm.toContinuousLinearEquiv g
    rw [hmap, ← schwartzEquivReal_eq_compCLM hv g,
      ← schwartzEquivReal_eq_compCLM hv (∂_{(1 : v.Completion)} g)] at hcomp
    exact hcomp
  have hiter : ∀ (k : ℕ) (g : 𝓢(v.Completion, ℂ)),
      ((∂_{(1 : ℝ)})^[k] (schwartzEquivReal hv g)) =
        schwartzEquivReal hv ((∂_{(1 : v.Completion)})^[k] g) := by
    intro k
    induction k with
    | zero => intro g; rfl
    | succ k ih =>
      intro g
      rw [Function.iterate_succ_apply, h1, ih, ← Function.iterate_succ_apply]
  have hline_deriv : ∀ (k : ℕ) (φ : 𝓢(ℝ, ℂ)) (x : ℝ),
      ((∂_{(1 : ℝ)})^[k] φ) x = iteratedDeriv k φ x := by
    intro k
    induction k with
    | zero => intro φ x; simp
    | succ k ih =>
      intro φ x
      rw [Function.iterate_succ_apply, ih (∂_{(1 : ℝ)} φ), iteratedDeriv_succ']
      have hfun : ((∂_{(1 : ℝ)} φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = deriv (φ : ℝ → ℂ) := by
        ext y
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
      rw [hfun]
  rw [← hline_deriv n (schwartzEquivReal hv f) 0, hiter n f, schwartzEquivReal_apply,
    map_zero (ringEquivRealOfIsReal hv).symm]

/-- **Differential-operator residue formula at a real place (even poles, coordinate-free)**:
`Res_{s = -2k} Z_v(f, realPlaceQuasiChar hv 0 s) = (2 / (2k)!) * (∂_1^{2k} f)(0)`. -/
theorem residue_localZetaInfinitePlace_realEven_eq_lineDeriv {K : Type*} [Field K]
    {v : InfinitePlace K} (hv : v.IsReal) (f : 𝓢(v.Completion, ℂ)) (k : ℕ) :
    residue (fun z ↦ localZetaInfinitePlace v f (realPlaceQuasiChar hv 0 z))
        (-((2 * k : ℕ) : ℂ)) =
      (2 / ((2 * k).factorial : ℂ)) * ((∂_{(1 : v.Completion)})^[2 * k] f) 0 := by
  have hfun : (fun z ↦ localZetaInfinitePlace v f (realPlaceQuasiChar hv 0 z)) =
      localZetaReal (schwartzEquivReal hv f) 0 :=
    funext fun z ↦ localZetaInfinitePlace_realPlaceQuasiChar hv f 0 z
  rw [hfun, residue_localZetaReal_zero_eq_iteratedDeriv, iteratedDeriv_schwartzEquivReal_zero]

/-- **Leading residue at `s = 0` at a real place**:
`Res_{s = 0} Z_v(f, |·|_v ^ s) = 2 * f(0)`. -/
theorem residue_localZetaInfinitePlace_realEven_zero {K : Type*} [Field K]
    {v : InfinitePlace K} (hv : v.IsReal) (f : 𝓢(v.Completion, ℂ)) :
    residue (fun z ↦ localZetaInfinitePlace v f (realPlaceQuasiChar hv 0 z)) 0 = 2 * f 0 := by
  have h := residue_localZetaInfinitePlace_realEven_eq_lineDeriv hv f 0
  simpa using h

/-- **Differential-operator residue formula at a real place (odd poles, coordinate-free)**:
`Res_{s = -(2k + 1)} Z_v(f, realPlaceQuasiChar hv 1 s) = (2 / (2k + 1)!) * (∂_1^{2k + 1} f)(0)`. -/
theorem residue_localZetaInfinitePlace_realOdd_eq_lineDeriv {K : Type*} [Field K]
    {v : InfinitePlace K} (hv : v.IsReal) (f : 𝓢(v.Completion, ℂ)) (k : ℕ) :
    residue (fun z ↦ localZetaInfinitePlace v f (realPlaceQuasiChar hv 1 z))
        (-((2 * k + 1 : ℕ) : ℂ)) =
      (2 / ((2 * k + 1).factorial : ℂ)) * ((∂_{(1 : v.Completion)})^[2 * k + 1] f) 0 := by
  have hfun : (fun z ↦ localZetaInfinitePlace v f (realPlaceQuasiChar hv 1 z)) =
      localZetaReal (schwartzEquivReal hv f) 1 :=
    funext fun z ↦ localZetaInfinitePlace_realPlaceQuasiChar hv f 1 z
  rw [hfun, residue_localZetaReal_one_eq_iteratedDeriv, iteratedDeriv_schwartzEquivReal_zero]

/-- **Wirtinger residue formula at a complex place (`r ≥ 0`)**:
`Res_{s = -|r|/2 - m} Z_v(f, complexPlaceQuasiChar hv r s) =
(2π / (m! * (m + |r|)!)) * (∂^m ∂̄^{m + |r|} (schwartzEquivComplex hv f))(0)`. -/
theorem residue_localZetaInfinitePlace_complex_eq_wirtinger_of_nonneg {K : Type*} [Field K]
    {v : InfinitePlace K} (hv : v.IsComplex) (f : 𝓢(v.Completion, ℂ)) {r : ℤ} (hr : 0 ≤ r)
    (m : ℕ) :
    residue (fun z ↦ localZetaInfinitePlace v f (complexPlaceQuasiChar hv r z))
        (-(r.natAbs : ℂ) / 2 - (m : ℂ)) =
      ((2 * Real.pi : ℂ) / ((m.factorial : ℂ) * ((m + r.natAbs).factorial : ℂ))) *
        (wirtingerDeriv^[m] (wirtingerDerivBar^[m + r.natAbs] (schwartzEquivComplex hv f))) 0 := by
  have hfun : (fun z ↦ localZetaInfinitePlace v f (complexPlaceQuasiChar hv r z)) =
      localZetaComplex (schwartzEquivComplex hv f) r :=
    funext fun z ↦ localZetaInfinitePlace_complexPlaceQuasiChar hv f r z
  rw [hfun]
  exact residue_localZetaComplex_eq_wirtinger_of_nonneg (schwartzEquivComplex hv f) hr m

/-- **Wirtinger residue formula at a complex place (`r ≤ 0`)**:
`Res_{s = -|r|/2 - m} Z_v(f, complexPlaceQuasiChar hv r s) =
(2π / (m! * (m + |r|)!)) * (∂^{m + |r|} ∂̄^m (schwartzEquivComplex hv f))(0)`. -/
theorem residue_localZetaInfinitePlace_complex_eq_wirtinger_of_nonpos {K : Type*} [Field K]
    {v : InfinitePlace K} (hv : v.IsComplex) (f : 𝓢(v.Completion, ℂ)) {r : ℤ} (hr : r ≤ 0)
    (m : ℕ) :
    residue (fun z ↦ localZetaInfinitePlace v f (complexPlaceQuasiChar hv r z))
        (-(r.natAbs : ℂ) / 2 - (m : ℂ)) =
      ((2 * Real.pi : ℂ) / ((m.factorial : ℂ) * ((m + r.natAbs).factorial : ℂ))) *
        (wirtingerDeriv^[m + r.natAbs] (wirtingerDerivBar^[m] (schwartzEquivComplex hv f))) 0 := by
  have hfun : (fun z ↦ localZetaInfinitePlace v f (complexPlaceQuasiChar hv r z)) =
      localZetaComplex (schwartzEquivComplex hv f) r :=
    funext fun z ↦ localZetaInfinitePlace_complexPlaceQuasiChar hv f r z
  rw [hfun]
  exact residue_localZetaComplex_eq_wirtinger_of_nonpos (schwartzEquivComplex hv f) hr m

/-- **Leading residue at `s = 0` at a complex place**:
`Res_{s = 0} Z_v(f, |·|_v ^ s) = 2π * f(0)`. -/
theorem residue_localZetaInfinitePlace_complex_zero {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsComplex) (f : 𝓢(v.Completion, ℂ)) :
    residue (fun z ↦ localZetaInfinitePlace v f (complexPlaceQuasiChar hv 0 z)) 0 =
      (2 * Real.pi : ℂ) * f 0 := by
  have h := residue_localZetaInfinitePlace_complex_eq_wirtinger_of_nonneg hv f le_rfl 0
  simpa [schwartzEquivComplex_apply, map_zero] using h

/-- Residue of `infinitePlaceRealPoleWitness hv (2 * k)` on the even component at `s = -2k` is
`2`. -/
theorem residue_localZetaInfinitePlace_realEven_poleWitness {K : Type*} [Field K]
    {v : InfinitePlace K} (hv : v.IsReal) (k : ℕ) :
    residue (fun z ↦ localZetaInfinitePlace v (infinitePlaceRealPoleWitness hv (2 * k))
        (realPlaceQuasiChar hv 0 z)) (-((2 * k : ℕ) : ℂ)) = 2 := by
  have hfun : (fun z ↦ localZetaInfinitePlace v (infinitePlaceRealPoleWitness hv (2 * k))
      (realPlaceQuasiChar hv 0 z)) = localZetaReal (realPoleWitness (2 * k)) 0 :=
    funext fun z ↦ by
      rw [localZetaInfinitePlace_realPlaceQuasiChar, infinitePlaceRealPoleWitness,
        ContinuousLinearEquiv.apply_symm_apply]
  rw [hfun]
  exact residue_localZetaReal_zero_realPoleWitness k

/-- Residue of `infinitePlaceRealPoleWitness hv (2 * k + 1)` on the odd component at
`s = -(2k + 1)` is `2`. -/
theorem residue_localZetaInfinitePlace_realOdd_poleWitness {K : Type*} [Field K]
    {v : InfinitePlace K} (hv : v.IsReal) (k : ℕ) :
    residue (fun z ↦ localZetaInfinitePlace v (infinitePlaceRealPoleWitness hv (2 * k + 1))
        (realPlaceQuasiChar hv 1 z)) (-((2 * k + 1 : ℕ) : ℂ)) = 2 := by
  have hfun : (fun z ↦ localZetaInfinitePlace v (infinitePlaceRealPoleWitness hv (2 * k + 1))
      (realPlaceQuasiChar hv 1 z)) = localZetaReal (realPoleWitness (2 * k + 1)) 1 :=
    funext fun z ↦ by
      rw [localZetaInfinitePlace_realPlaceQuasiChar, infinitePlaceRealPoleWitness,
        ContinuousLinearEquiv.apply_symm_apply]
  rw [hfun]
  exact residue_localZetaReal_one_realPoleWitness k

/-- Residue of `infinitePlaceComplexPoleWitness hv m (m + |r|)` for `r ≥ 0` at `s = -|r|/2 - m`
is `2π`. -/
theorem residue_localZetaInfinitePlace_complex_poleWitness_of_nonneg {K : Type*} [Field K]
    {v : InfinitePlace K} (hv : v.IsComplex) {r : ℤ} (hr : 0 ≤ r) (m : ℕ) :
    residue (fun z ↦ localZetaInfinitePlace v (infinitePlaceComplexPoleWitness hv m (m + r.natAbs))
        (complexPlaceQuasiChar hv r z)) (-(r.natAbs : ℂ) / 2 - (m : ℂ)) =
      2 * Real.pi := by
  have hfun : (fun z ↦ localZetaInfinitePlace v
      (infinitePlaceComplexPoleWitness hv m (m + r.natAbs)) (complexPlaceQuasiChar hv r z)) =
      localZetaComplex (complexPoleWitness m (m + r.natAbs)) r :=
    funext fun z ↦ by
      rw [localZetaInfinitePlace_complexPlaceQuasiChar, infinitePlaceComplexPoleWitness,
        ContinuousLinearEquiv.apply_symm_apply]
  rw [hfun]
  exact residue_localZetaComplex_complexPoleWitness_of_nonneg hr m

/-- Residue of `infinitePlaceComplexPoleWitness hv (m + |r|) m` for `r ≤ 0` at `s = -|r|/2 - m`
is `2π`. -/
theorem residue_localZetaInfinitePlace_complex_poleWitness_of_nonpos {K : Type*} [Field K]
    {v : InfinitePlace K} (hv : v.IsComplex) {r : ℤ} (hr : r ≤ 0) (m : ℕ) :
    residue (fun z ↦ localZetaInfinitePlace v (infinitePlaceComplexPoleWitness hv (m + r.natAbs) m)
        (complexPlaceQuasiChar hv r z)) (-(r.natAbs : ℂ) / 2 - (m : ℂ)) =
      2 * Real.pi := by
  have hfun : (fun z ↦ localZetaInfinitePlace v
      (infinitePlaceComplexPoleWitness hv (m + r.natAbs) m) (complexPlaceQuasiChar hv r z)) =
      localZetaComplex (complexPoleWitness (m + r.natAbs) m) r :=
    funext fun z ↦ by
      rw [localZetaInfinitePlace_complexPlaceQuasiChar, infinitePlaceComplexPoleWitness,
        ContinuousLinearEquiv.apply_symm_apply]
  rw [hfun]
  exact residue_localZetaComplex_complexPoleWitness_of_nonpos hr m

end NumberField.IdelicZeta
