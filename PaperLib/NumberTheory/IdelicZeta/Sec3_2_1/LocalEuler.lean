/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.UnitaryHeckeWeight
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Analysis.SpecialFunctions.Gamma.Archimedean
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
public import TauCeti.NumberTheory.LocalField.Uniformizer

import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.Geometry.Lie.Exponential.Units.Complex
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting
import TauCeti.NumberTheory.LSeries.Twist
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Local Euler factors, archimedean Gamma factors, and Euler product convergence

This file collects the foundational local and global building blocks for Hecke `L`-functions of a
number field `F`:

1. **Connected components of Hecke quasi-characters**: two Hecke characters agree on the norm-one
   idele class group `C_F¹` if and only if they differ by a unique complex norm power `‖·‖ ^ s`
   (`exists_unique_normPow_of_eqOn_normOne`, `eqOn_normOne_iff_exists_normPow`), and a unitary
   character is trivial on `C_F¹` if and only if it is a purely imaginary norm power
   (`existsUnique_real_of_trivialOn_normOne`, `not_trivialOn_normOne_iff`).
2. **Ramified finite places and local Euler factors**: the finite ramification locus
   `ramifiedFinitePlaces χ`, the uniformizer-independent prime value `unramifiedPrimeVal χ v`,
   its agreement with `TauCeti.LFunctions.unitaryHeckeWeight`, the shift identity
   `one_sub_unramifiedPrimeVal_mul_norm_cpow_neg`, and entirety and periodicity of the local
   denominator `1 - χ(𝔭_v) N(v) ^ (-s)`.
3. **Archimedean local `L`-factors and global Gamma factor**: the real and complex archimedean
   factors `localArchLFactorReal` and `localArchLFactorComplex`, their product `gammaFactorF`,
   the shift law `gammaFactorF_mul_normPow_I_mul`, the comparison
   `gammaFactorF_eq_pow_two_mul_heckeGammaFactor`, entire reciprocals, meromorphicity, and
   nonvanishing/holomorphicity on `Re s > 0`.
4. **Euler product convergence**: absolute and locally uniform convergence on compact subsets of
   `Re s > 1` for both the finite Euler product (`tendstoUniformlyOn_finiteHeckeEulerProduct`) and
   the completed Euler product (`tendstoUniformlyOn_completedHeckeEulerProduct`).

## Main declarations

* `IdelicZeta.exists_unique_normPow_of_eqOn_normOne`
* `IdelicZeta.ramifiedFinitePlaces`
* `IdelicZeta.unramifiedPrimeVal`
* `IdelicZeta.localArchLFactorReal`, `IdelicZeta.localArchLFactorComplex`
* `IdelicZeta.gammaFactorF`
* `IdelicZeta.finiteHeckeLSeries`
* `IdelicZeta.hasProd_finiteHeckeEulerFactor`
* `IdelicZeta.tendstoUniformlyOn_finiteHeckeEulerProduct`
* `IdelicZeta.tendstoUniformlyOn_completedHeckeEulerProduct`

## Source correspondence

Local Euler factors, archimedean Gamma factors, and Euler product convergence for Hecke
`L`-functions.
-/

public noncomputable section

open Complex Filter IsDedekindDomain NumberField NumberField.InfinitePlace
  TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped BigOperators NNReal NumberField Topology

namespace IdelicZeta

attribute [local instance] Classical.propDecidable

variable {F : Type*} [Field F] [NumberField F]

/-! ### 1. Connected components of quasi-characters and restriction to `C_F¹` -/

/-- A Hecke character and its unitary part agree on the norm-one idele class group `C_F¹`. -/
theorem unitaryPart_eqOn_normOne (c : HeckeCharacter F) :
    ∀ x ∈ IdeleClassGroup.normOne F, c.unitaryPart x = c x := by
  intro x hx
  have hnorm : ideleClassNorm x = 1 := IdeleClassGroup.mem_normOne_iff.mp hx
  apply Units.ext
  rw [HeckeCharacter.unitaryPart_apply, hnorm]
  simp

private theorem normPow_injective : Function.Injective (HeckeCharacter.normPow F) := by
  intro s t h
  have ht := congrArg HeckeCharacter.infinityType h
  rw [HeckeCharacter.infinityType_normPow, HeckeCharacter.infinityType_normPow] at ht
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  rcases w.isReal_or_isComplex with hw | hw
  · exact congrArg (fun τ : ContinuousInfinityType F ↦ τ.realExponent ⟨w, hw⟩) ht
  · have h2 := congrArg (fun τ : ContinuousInfinityType F ↦ τ.complexExponent ⟨w, hw⟩) ht
    dsimp only at h2
    exact mul_left_cancel₀ two_ne_zero h2

/-- The continuous exponential homomorphism `Multiplicative ℝ →ₜ* ℝ≥0ˣ`. -/
private def expNNRealHom : Multiplicative ℝ →ₜ* ℝ≥0ˣ where
  toFun t := Units.mk0 ⟨Real.exp (Multiplicative.toAdd t), (Real.exp_pos _).le⟩
    (NNReal.coe_ne_zero.mp (Real.exp_ne_zero _))
  map_one' := Units.ext (NNReal.eq (by change Real.exp 0 = 1; exact Real.exp_zero))
  map_mul' x y := Units.ext (NNReal.eq (by
    change Real.exp (Multiplicative.toAdd x + Multiplicative.toAdd y) =
      Real.exp (Multiplicative.toAdd x) * Real.exp (Multiplicative.toAdd y)
    exact Real.exp_add _ _))
  continuous_toFun :=
    Units.isEmbedding_val₀.continuous_iff.mpr <|
      continuous_induced_rng.mpr (Real.continuous_exp.comp continuous_toAdd)

/-- Two Hecke characters that agree on `C_F¹` differ by a unique complex power of the idele class
norm. -/
theorem exists_unique_normPow_of_eqOn_normOne {χ₁ χ₂ : HeckeCharacter F}
    (h : ∀ c ∈ IdeleClassGroup.normOne F, χ₁ c = χ₂ c) :
    ∃! s : ℂ, χ₂ = χ₁ * HeckeCharacter.normPow F s := by
  refine existsUnique_of_exists_of_unique ?_ fun s t hs ht ↦
    normPow_injective (mul_left_cancel (hs.symm.trans ht))
  set ψ : HeckeCharacter F := χ₂ * χ₁⁻¹
  have hψ_one : ∀ c ∈ IdeleClassGroup.normOne F, ψ c = 1 := by
    intro c hc
    change χ₂ c * (χ₁ c)⁻¹ = 1
    rw [h c hc, mul_inv_cancel]
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  let φ : Multiplicative ℝ →ₜ* ℂˣ := ψ.comp ((ideleClassNormSection F w).comp expNNRealHom)
  obtain ⟨s, hs, -⟩ := TauCeti.existsUnique_eq_expUnitHom_complex φ
  refine ⟨s, ?_⟩
  have hψ_eq : ψ = HeckeCharacter.normPow F s := by
    refine ContinuousMonoidHom.ext fun c ↦ Units.ext ?_
    set r : ℝ := ((ideleClassNorm c : ℝ≥0) : ℝ)
    have hr_pos : 0 < r := coe_ideleClassNorm_pos c
    set t : ℝ := Real.log r
    have hexp_eq : expNNRealHom (.ofAdd t) = ideleClassNorm c := by
      apply Units.ext
      apply NNReal.eq
      change Real.exp (Multiplicative.toAdd (Multiplicative.ofAdd t)) = r
      rw [toAdd_ofAdd]
      exact Real.exp_log hr_pos
    set u : IdeleClassGroup (𝓞 F) F := ideleClassNormSection F w (expNNRealHom (.ofAdd t))
    have hu_norm : ideleClassNorm u = ideleClassNorm c := by
      rw [ideleClassNorm_ideleClassNormSection, hexp_eq]
    have hmem : c * u⁻¹ ∈ IdeleClassGroup.normOne F := by
      rw [IdeleClassGroup.mem_normOne_iff, map_mul, map_inv, hu_norm, mul_inv_cancel]
    have hψc : ψ c = ψ u := by
      have h1 := hψ_one (c * u⁻¹) hmem
      rw [map_mul, map_inv, mul_inv_eq_one] at h1
      exact h1
    have hφt : (ψ u : ℂ) = Complex.exp ((t : ℂ) * s) := by
      have h := congrArg Units.val (DFunLike.congr_fun hs (.ofAdd t))
      simpa [φ, u, TauCeti.coe_expUnitHom_complex, Complex.exp_eq_exp_ℂ] using h
    rw [hψc, hφt, HeckeCharacter.normPow_apply,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
    congr 1
    rw [Complex.ofReal_log hr_pos.le]
  calc
    χ₂ = χ₁ * ψ := by
      rw [mul_comm, mul_assoc, inv_mul_cancel, mul_one]
    _ = χ₁ * HeckeCharacter.normPow F s := by rw [hψ_eq]

/-- Two Hecke characters agree on `C_F¹` if and only if one is a complex norm-power twist of the
other. -/
theorem eqOn_normOne_iff_exists_normPow (χ₁ χ₂ : HeckeCharacter F) :
    (∀ c ∈ IdeleClassGroup.normOne F, χ₁ c = χ₂ c) ↔
      ∃ s : ℂ, χ₂ = χ₁ * HeckeCharacter.normPow F s := by
  constructor
  · intro h
    exact (exists_unique_normPow_of_eqOn_normOne h).exists
  · rintro ⟨s, rfl⟩ c hc
    have hnorm : ideleClassNorm c = 1 := IdeleClassGroup.mem_normOne_iff.mp hc
    apply Units.ext
    simp [HeckeCharacter.normPow_apply, hnorm]

/-- A unitary Hecke character that is trivial on `C_F¹` is of the form `‖·‖ ^ (-i t₀)` for a unique
real number `t₀`. -/
theorem existsUnique_real_of_trivialOn_normOne {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    (htriv : ∀ c ∈ IdeleClassGroup.normOne F, χ c = 1) :
    ∃! t₀ : ℝ, χ = HeckeCharacter.normPow F (-(Complex.I * t₀)) := by
  refine existsUnique_of_exists_of_unique ?_ fun t₁ t₂ h₁ h₂ ↦ ?_
  · have heq : ∀ c ∈ IdeleClassGroup.normOne F, (1 : HeckeCharacter F) c = χ c :=
      fun c hc ↦ (htriv c hc).symm
    obtain ⟨s, hs, -⟩ := exists_unique_normPow_of_eqOn_normOne heq
    rw [one_mul] at hs
    have hre : s.re = 0 := by
      have hsh := congrArg HeckeCharacter.shift hs
      rwa [hχ, HeckeCharacter.shift_normPow, eq_comm] at hsh
    refine ⟨-s.im, ?_⟩
    rw [hs]
    congr 1
    apply Complex.ext
    · simp [hre]
    · simp
  · have hpow := normPow_injective (h₁.symm.trans h₂)
    have him := congrArg Complex.im hpow
    simp only [Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, zero_add, neg_inj] at him
    exact him

/-- A unitary Hecke character is trivial on `C_F¹` if and only if it equals `‖·‖ ^ (-i t₀)` for
some real `t₀`. -/
theorem trivialOn_normOne_iff_exists_real {χ : HeckeCharacter F} (hχ : χ.shift = 0) :
    (∀ c ∈ IdeleClassGroup.normOne F, χ c = 1) ↔
      ∃ t₀ : ℝ, χ = HeckeCharacter.normPow F (-(Complex.I * t₀)) := by
  constructor
  · intro h
    exact (existsUnique_real_of_trivialOn_normOne hχ h).exists
  · rintro ⟨t₀, rfl⟩ c hc
    have hnorm : ideleClassNorm c = 1 := IdeleClassGroup.mem_normOne_iff.mp hc
    apply Units.ext
    simp [HeckeCharacter.normPow_apply, hnorm]

/-- A unitary Hecke character is nontrivial on `C_F¹` if and only if it is not equal to any
purely imaginary norm power `‖·‖ ^ (i t)`. -/
theorem not_trivialOn_normOne_iff {χ : HeckeCharacter F} (hχ : χ.shift = 0) :
    (¬ ∀ c ∈ IdeleClassGroup.normOne F, χ c = 1) ↔
      ∀ t : ℝ, χ ≠ HeckeCharacter.normPow F (Complex.I * t) := by
  rw [trivialOn_normOne_iff_exists_real hχ, not_exists]
  constructor
  · intro h t hEq
    refine h (-t) ?_
    rw [hEq]
    congr 1
    push_cast
    ring
  · intro h t₀ hEq
    refine h (-t₀) ?_
    rw [hEq]
    congr 1
    push_cast
    ring

/-! ### 2. Ramified finite places `S_χ` and unramified prime evaluation -/

/-- The finite set of finite places of `F` at which `χ` is ramified. -/
def ramifiedFinitePlaces (χ : HeckeCharacter F) : Finset (HeightOneSpectrum (𝓞 F)) :=
  (TauCeti.LFunctions.finiteConductorModulus χ).support

/-- Definitional expansion of `ramifiedFinitePlaces`. -/
theorem ramifiedFinitePlaces_def (χ : HeckeCharacter F) :
    ramifiedFinitePlaces χ = (TauCeti.LFunctions.finiteConductorModulus χ).support :=
  (rfl)

/-- A finite place lies in `ramifiedFinitePlaces χ` if and only if its conductor exponent is
nonzero. -/
@[simp]
theorem mem_ramifiedFinitePlaces_iff (χ : HeckeCharacter F) (v : HeightOneSpectrum (𝓞 F)) :
    v ∈ ramifiedFinitePlaces χ ↔ χ.conductorExponent v ≠ 0 := by
  rw [ramifiedFinitePlaces, mem_support_finiteConductorModulus_iff,
    HeckeCharacter.dvd_finiteConductor_iff]

/-- At an unramified finite place `v ∉ ramifiedFinitePlaces χ`, the local component `χ_v` takes the
same value on any two uniformizers of `F_v`. -/
theorem finiteComponent_uniformizer_eq {χ : HeckeCharacter F} {v : HeightOneSpectrum (𝓞 F)}
    (hv : v ∉ ramifiedFinitePlaces χ) {π₁ π₂ : (v.adicCompletion F)ˣ}
    (h₁ : TauCeti.IsUniformizer (v.adicCompletion F) π₁)
    (h₂ : TauCeti.IsUniformizer (v.adicCompletion F) π₂) :
    χ.finiteComponent v π₁ = χ.finiteComponent v π₂ := by
  have hcond : χ.conductorExponent v = 0 :=
    not_not.mp ((mem_ramifiedFinitePlaces_iff χ v).not.mp hv)
  have hv₁ : Valued.v (π₁ : v.adicCompletion F) = WithZero.exp (-1) :=
    v.isUniformizer_iff_valued_eq_exp_neg_one.mp h₁
  have hv₂ : Valued.v (π₂ : v.adicCompletion F) = WithZero.exp (-1) :=
    v.isUniformizer_iff_valued_eq_exp_neg_one.mp h₂
  have hquot : π₁ * π₂⁻¹ ∈ TauCeti.unitFiltration (v.adicCompletion F) 0 := by
    rw [HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff]
    have hval1 : Valued.v ((π₁ * π₂⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
      rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, hv₁, hv₂,
        mul_inv_cancel₀ WithZero.exp_ne_zero]
    refine ⟨hval1, ?_⟩
    simpa using (Valuation.map_sub Valued.v _ _).trans (max_le hval1.le (map_one _).le)
  have hkill := (HeckeCharacter.conductorExponent_eq_zero_iff χ v).mp hcond (π₁ * π₂⁻¹) hquot
  rw [map_mul, map_inv, mul_inv_eq_one] at hkill
  exact hkill

/-- The unramified prime value `χ(𝔭_v)` at a finite place `v`: the local component of `χ` at a
uniformizer of `F_v` when `v ∉ ramifiedFinitePlaces χ`, and `0` otherwise. -/
def unramifiedPrimeVal (χ : HeckeCharacter F) (v : HeightOneSpectrum (𝓞 F)) : ℂ :=
  if v ∉ ramifiedFinitePlaces χ then
    (χ.finiteComponent v (TauCeti.exists_isUniformizer (v.adicCompletion F)).choose : ℂ)
  else 0

/-- Definitional expansion of `unramifiedPrimeVal`. -/
theorem unramifiedPrimeVal_def (χ : HeckeCharacter F) (v : HeightOneSpectrum (𝓞 F)) :
    unramifiedPrimeVal χ v =
      if v ∉ ramifiedFinitePlaces χ then
        (χ.finiteComponent v (TauCeti.exists_isUniformizer (v.adicCompletion F)).choose : ℂ)
      else 0 :=
  (rfl)

/-- At a ramified finite place `v ∈ ramifiedFinitePlaces χ`, `unramifiedPrimeVal χ v` vanishes. -/
@[simp]
theorem unramifiedPrimeVal_of_mem {χ : HeckeCharacter F} {v : HeightOneSpectrum (𝓞 F)}
    (hv : v ∈ ramifiedFinitePlaces χ) :
    unramifiedPrimeVal χ v = 0 := by
  rw [unramifiedPrimeVal, ite_eq_right (not_not.mpr hv)]

/-- At an unramified finite place `v`, `unramifiedPrimeVal χ v` equals the value of
`χ.finiteComponent v` at any uniformizer `π`. -/
theorem unramifiedPrimeVal_eq_finiteComponent {χ : HeckeCharacter F} {v : HeightOneSpectrum (𝓞 F)}
    (hv : v ∉ ramifiedFinitePlaces χ) {π : (v.adicCompletion F)ˣ}
    (hπ : TauCeti.IsUniformizer (v.adicCompletion F) π) :
    unramifiedPrimeVal χ v = (χ.finiteComponent v π : ℂ) := by
  rw [unramifiedPrimeVal, ite_eq_left hv]
  exact congrArg Units.val
    (finiteComponent_uniformizer_eq hv
      (TauCeti.exists_isUniformizer (v.adicCompletion F)).choose_spec hπ)

/-- For a unitary Hecke character `χ`, `unramifiedPrimeVal χ v` agrees with the ideal weight
`unitaryHeckeWeight χ hχ` evaluated on `v.asIdeal`. -/
theorem unramifiedPrimeVal_eq_unitaryHeckeWeight {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    (v : HeightOneSpectrum (𝓞 F)) :
    unramifiedPrimeVal χ v = (TauCeti.LFunctions.unitaryHeckeWeight χ hχ).1 v.asIdeal := by
  rw [val_unitaryHeckeWeight]
  by_cases hv : v ∈ ramifiedFinitePlaces χ
  · have hnot : ¬ (finiteConductorModulus χ).IsCoprimeTo v.asIdeal := fun hcop ↦
      (Modulus.isCoprimeTo_iff.mp hcop).2 v hv dvd_rfl
    rw [unramifiedPrimeVal, ite_eq_right (not_not.mpr hv),
      heckeMultiplicativeWeight_apply_of_not_isCoprimeTo χ hnot]
  · have hndvd : ¬ v.asIdeal ∣ χ.finiteConductor :=
      (mem_support_finiteConductorModulus_iff χ v).not.mp hv
    obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer (v.adicCompletion F)
    rw [unramifiedPrimeVal_eq_finiteComponent hv hπ,
      heckeMultiplicativeWeight_apply_prime χ hndvd π
        (v.isUniformizer_iff_valued_eq_exp_neg_one.mp hπ)]

/-- Twisting an unramified local factor by `‖·‖ ^ s` multiplies `χ(𝔭_v)` by `N(v) ^ (-s)`. -/
theorem one_sub_unramifiedPrimeVal_mul_norm_cpow_neg {χ : HeckeCharacter F}
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ ramifiedFinitePlaces χ)
    {π : (v.adicCompletion F)ˣ} (hπ : TauCeti.IsUniformizer (v.adicCompletion F) π) (s : ℂ) :
    1 - unramifiedPrimeVal χ v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) =
      1 - ((χ * HeckeCharacter.normPow F s).finiteComponent v π : ℂ) := by
  have harg : (Ideal.absNorm v.asIdeal : ℂ).arg ≠ Real.pi := by
    rw [Complex.natCast_arg]
    exact Real.pi_ne_zero.symm
  have hu' := v.isUniformizer_iff_valued_eq_exp_neg_one.mp hπ
  rw [unramifiedPrimeVal_eq_finiteComponent hv hπ, HeckeCharacter.finiteComponent_mul,
    ContinuousMonoidHom.mul_apply, Units.val_mul]
  congr 2
  rw [HeckeCharacter.finiteComponent_apply, HeckeCharacter.normPow_apply,
    IdeleClassGroup.ofAdicCompletion_apply, ideleClassNorm_mk,
    coe_ideleNorm_ofAdicCompletion_of_valued_eq_exp_neg_one v hu']
  simp [Complex.inv_cpow _ _ harg, Complex.cpow_neg]

/-- The local Euler denominator `s ↦ 1 - χ(𝔭_v) N(v) ^ (-s)` is entire. -/
theorem differentiable_one_sub_localFactor (χ : HeckeCharacter F) (v : HeightOneSpectrum (𝓞 F)) :
    Differentiable ℂ
      (fun s : ℂ ↦ 1 - unramifiedPrimeVal χ v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) :=
  (differentiable_const (1 : ℂ)).fun_sub
    ((differentiable_const (unramifiedPrimeVal χ v)).fun_mul
      (differentiable_neg.const_cpow (Or.inl v.natCast_absNorm_ne_zero)))

/-- The local Euler denominator at `v` is periodic with period `2πi / log N(v)`. -/
theorem one_sub_localFactor_add_period (χ : HeckeCharacter F) (v : HeightOneSpectrum (𝓞 F))
    (s : ℂ) :
    1 - unramifiedPrimeVal χ v *
        (Ideal.absNorm v.asIdeal : ℂ) ^
          (-(s + 2 * Real.pi * Complex.I / Real.log (Ideal.absNorm v.asIdeal))) =
      1 - unramifiedPrimeVal χ v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) := by
  have hgt : 1 < Ideal.absNorm v.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hlog_pos : 0 < Real.log (Ideal.absNorm v.asIdeal) :=
    Real.log_pos (by exact_mod_cast hgt)
  have hlog_ne : (Real.log (Ideal.absNorm v.asIdeal) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hlog_pos.ne'
  have hclog : Complex.log (Ideal.absNorm v.asIdeal : ℂ) =
      (Real.log (Ideal.absNorm v.asIdeal) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg _)]
  congr 2
  rw [Complex.cpow_def_of_ne_zero v.natCast_absNorm_ne_zero,
    Complex.cpow_def_of_ne_zero v.natCast_absNorm_ne_zero, hclog]
  have hexp :
      (Real.log (Ideal.absNorm v.asIdeal) : ℂ) *
          (-(s + 2 * Real.pi * Complex.I / (Real.log (Ideal.absNorm v.asIdeal) : ℂ))) =
        (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * (-s) + -(2 * Real.pi * Complex.I) := by
    field_simp [hlog_ne]
    ring
  rw [hexp, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]

/-! ### 3. Archimedean local `L`-factors and global Gamma factor `Γ_F(s, χ)` -/

/-- The local archimedean `L`-factor of `χ` at a real place `w` (using the imaginary part of
`χ.infinityType.realExponent w`, matching the unitary-part convention). -/
def localArchLFactorReal (χ : HeckeCharacter F) (w : {w : InfinitePlace F // w.IsReal})
    (s : ℂ) : ℂ :=
  Complex.Gammaℝ
    (s + Complex.I * (χ.infinityType.realExponent w).im + ((χ.infinityType.realParity w).val : ℂ))

/-- Definitional expansion of `localArchLFactorReal`. -/
theorem localArchLFactorReal_def (χ : HeckeCharacter F) (w : {w : InfinitePlace F // w.IsReal})
    (s : ℂ) :
    localArchLFactorReal χ w s =
      Complex.Gammaℝ
        (s + Complex.I * (χ.infinityType.realExponent w).im +
          ((χ.infinityType.realParity w).val : ℂ)) :=
  (rfl)

/-- Explicit `π ^ (-z / 2) * Γ(z / 2)` formula for the real archimedean local `L`-factor. -/
theorem localArchLFactorReal_eq_pi_gamma (χ : HeckeCharacter F)
    (w : {w : InfinitePlace F // w.IsReal}) (s : ℂ) :
    localArchLFactorReal χ w s =
      (Real.pi : ℂ) ^
        (-(s + Complex.I * (χ.infinityType.realExponent w).im +
            ((χ.infinityType.realParity w).val : ℂ)) / 2) *
        Complex.Gamma
          ((s + Complex.I * (χ.infinityType.realExponent w).im +
            ((χ.infinityType.realParity w).val : ℂ)) / 2) :=
  Complex.Gammaℝ_def _

/-- At a real place with zero imaginary exponent and even parity, the local `L`-factor is
`π ^ (-s / 2) * Γ(s / 2)`. -/
theorem localArchLFactorReal_trivial {χ : HeckeCharacter F}
    {w : {w : InfinitePlace F // w.IsReal}}
    (him : (χ.infinityType.realExponent w).im = 0)
    (hpar : χ.infinityType.realParity w = 0) (s : ℂ) :
    localArchLFactorReal χ w s = (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) := by
  simp [localArchLFactorReal, Complex.Gammaℝ_def, him, hpar]

/-- At a real place with zero imaginary exponent and odd parity, the local `L`-factor is
`π ^ (-(s + 1) / 2) * Γ((s + 1) / 2)`. -/
theorem localArchLFactorReal_sgn {χ : HeckeCharacter F}
    {w : {w : InfinitePlace F // w.IsReal}}
    (him : (χ.infinityType.realExponent w).im = 0)
    (hpar : χ.infinityType.realParity w = 1) (s : ℂ) :
    localArchLFactorReal χ w s = (Real.pi : ℂ) ^ (-(s + 1) / 2) * Complex.Gamma ((s + 1) / 2) := by
  simp [localArchLFactorReal, Complex.Gammaℝ_def, him, hpar, ZMod.val_one]

/-- The local archimedean `L`-factor of `χ` at a complex place `w` (using the imaginary part of
`χ.infinityType.complexExponent w`, matching the unitary-part convention). -/
def localArchLFactorComplex (χ : HeckeCharacter F) (w : {w : InfinitePlace F // w.IsComplex})
    (s : ℂ) : ℂ :=
  (2 * Real.pi : ℂ) ^
      (-(s + Complex.I * ((χ.infinityType.complexExponent w).im / 2) +
        ((χ.infinityType.complexAngularFrequency w).natAbs : ℂ) / 2)) *
    Complex.Gamma
      (s + Complex.I * ((χ.infinityType.complexExponent w).im / 2) +
        ((χ.infinityType.complexAngularFrequency w).natAbs : ℂ) / 2)

/-- Definitional expansion of `localArchLFactorComplex`. -/
theorem localArchLFactorComplex_def (χ : HeckeCharacter F)
    (w : {w : InfinitePlace F // w.IsComplex}) (s : ℂ) :
    localArchLFactorComplex χ w s =
      (2 * Real.pi : ℂ) ^
          (-(s + Complex.I * ((χ.infinityType.complexExponent w).im / 2) +
            ((χ.infinityType.complexAngularFrequency w).natAbs : ℂ) / 2)) *
        Complex.Gamma
          (s + Complex.I * ((χ.infinityType.complexExponent w).im / 2) +
            ((χ.infinityType.complexAngularFrequency w).natAbs : ℂ) / 2) :=
  (rfl)

/-- The complex archimedean local `L`-factor is half of Deligne's `Gammaℂ`. -/
theorem localArchLFactorComplex_eq_half_Gammaℂ (χ : HeckeCharacter F)
    (w : {w : InfinitePlace F // w.IsComplex}) (s : ℂ) :
    localArchLFactorComplex χ w s =
      (2 : ℂ)⁻¹ *
        Complex.Gammaℂ
          (s + Complex.I * ((χ.infinityType.complexExponent w).im / 2) +
            ((χ.infinityType.complexAngularFrequency w).natAbs : ℂ) / 2) := by
  rw [localArchLFactorComplex, Complex.Gammaℂ_def]
  ring

/-- The complex archimedean local `L`-factor expressed via `2 ^ (-z) * Γ_ℝ(2 z)`. -/
theorem localArchLFactorComplex_eq_pow_two_mul_Gammaℝ (χ : HeckeCharacter F)
    (w : {w : InfinitePlace F // w.IsComplex}) (s : ℂ) :
    localArchLFactorComplex χ w s =
      (2 : ℂ) ^
          (-(s + Complex.I * ((χ.infinityType.complexExponent w).im / 2) +
            ((χ.infinityType.complexAngularFrequency w).natAbs : ℂ) / 2)) *
        Complex.Gammaℝ
          (2 * (s + Complex.I * ((χ.infinityType.complexExponent w).im / 2) +
            ((χ.infinityType.complexAngularFrequency w).natAbs : ℂ) / 2)) := by
  set z : ℂ :=
    s + Complex.I * ((χ.infinityType.complexExponent w).im / 2) +
      ((χ.infinityType.complexAngularFrequency w).natAbs : ℂ) / 2
  rw [localArchLFactorComplex, Complex.Gammaℝ_def]
  have h2pi : (2 * Real.pi : ℂ) ^ (-z) = (2 : ℂ) ^ (-z) * (Real.pi : ℂ) ^ (-z) := by
    simpa [Complex.ofReal_ofNat] using
      Complex.mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le (-z)
  have hneg : -(2 * z) / 2 = -z := by ring
  have hdiv : 2 * z / 2 = z := by ring
  rw [h2pi, hneg, hdiv]
  ring

/-- The global archimedean Gamma factor `Γ_F(s, χ)` of a Hecke character `χ` (using the
imaginary infinity exponents so it agrees with the standard unitary Gamma factor on `χ.shift = 0`
and evaluates via `χ.unitaryPart` on general characters). -/
def gammaFactorF (χ : HeckeCharacter F) (s : ℂ) : ℂ :=
  (∏ w : {w : InfinitePlace F // w.IsReal}, localArchLFactorReal χ w s) *
    (∏ w : {w : InfinitePlace F // w.IsComplex}, localArchLFactorComplex χ w s)

/-- Definitional expansion of `gammaFactorF`. -/
theorem gammaFactorF_def (χ : HeckeCharacter F) (s : ℂ) :
    gammaFactorF χ s =
      (∏ w : {w : InfinitePlace F // w.IsReal}, localArchLFactorReal χ w s) *
        (∏ w : {w : InfinitePlace F // w.IsComplex}, localArchLFactorComplex χ w s) :=
  (rfl)

/-- Twisting `χ` by the purely imaginary norm power `‖·‖ ^ (i t)` shifts the argument of
`gammaFactorF` by `i t`. -/
theorem gammaFactorF_mul_normPow_I_mul (χ : HeckeCharacter F) (t : ℝ) (s : ℂ) :
    gammaFactorF (χ * HeckeCharacter.normPow F (Complex.I * t)) s =
      gammaFactorF χ (s + Complex.I * t) := by
  rw [gammaFactorF, gammaFactorF]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    simp only [localArchLFactorReal, HeckeCharacter.infinityType_mul,
      HeckeCharacter.infinityType_normPow, ContinuousInfinityType.add_realExponent,
      ContinuousInfinityType.add_realParity, Pi.add_apply, Pi.zero_apply, add_zero,
      Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, add_zero, zero_add]
    congr 1
    push_cast
    ring
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    simp only [localArchLFactorComplex, HeckeCharacter.infinityType_mul,
      HeckeCharacter.infinityType_normPow, ContinuousInfinityType.add_complexExponent,
      ContinuousInfinityType.add_complexAngularFrequency, Pi.add_apply, Pi.zero_apply, add_zero]
    have him : (χ.infinityType.complexExponent w + 2 * (Complex.I * (t : ℂ))).im =
        (χ.infinityType.complexExponent w).im + 2 * t := by
      simp [Complex.add_im, Complex.mul_im]
    rw [him]
    congr 2 <;> (push_cast; ring)

/-- The global Gamma factor of the trivial Hecke character `1`. -/
theorem gammaFactorF_one (s : ℂ) :
    gammaFactorF (1 : HeckeCharacter F) s =
      Complex.Gammaℝ s ^ NumberField.InfinitePlace.nrRealPlaces F *
        ((2 * Real.pi : ℂ) ^ (-s) * Complex.Gamma s) ^
          NumberField.InfinitePlace.nrComplexPlaces F := by
  rw [gammaFactorF]
  have hreal :
      (∏ w : {w : InfinitePlace F // w.IsReal}, localArchLFactorReal (1 : HeckeCharacter F) w s) =
        Complex.Gammaℝ s ^ NumberField.InfinitePlace.nrRealPlaces F := by
    have hterm (w : {w : InfinitePlace F // w.IsReal}) :
        localArchLFactorReal (1 : HeckeCharacter F) w s = Complex.Gammaℝ s := by
      simp [localArchLFactorReal]
    simp [hterm, NumberField.InfinitePlace.nrRealPlaces]
  have hcomplex :
      (∏ w : {w : InfinitePlace F // w.IsComplex},
          localArchLFactorComplex (1 : HeckeCharacter F) w s) =
        ((2 * Real.pi : ℂ) ^ (-s) * Complex.Gamma s) ^
          NumberField.InfinitePlace.nrComplexPlaces F := by
    have hterm (w : {w : InfinitePlace F // w.IsComplex}) :
        localArchLFactorComplex (1 : HeckeCharacter F) w s =
          (2 * Real.pi : ℂ) ^ (-s) * Complex.Gamma s := by
      simp [localArchLFactorComplex]
    simp [hterm, NumberField.InfinitePlace.nrComplexPlaces]
  rw [hreal, hcomplex]

/-- Evaluation of the global Gamma factor of the trivial Hecke character at `s = 1`. -/
theorem gammaFactorF_one_at_one :
    gammaFactorF (1 : HeckeCharacter F) 1 =
      ((2 * Real.pi : ℂ) ^ NumberField.InfinitePlace.nrComplexPlaces F)⁻¹ := by
  rw [gammaFactorF_one, Complex.Gammaℝ_one, one_pow, one_mul, Complex.Gamma_one, mul_one,
    Complex.cpow_neg_one, inv_pow]

/-- Comparison between `gammaFactorF χ s` and `TauCeti.LFunctions.heckeGammaFactor` when
`heckeAvgImShift χ = 0`. -/
theorem gammaFactorF_eq_pow_two_mul_heckeGammaFactor {χ : HeckeCharacter F}
    (havg : TauCeti.LFunctions.heckeAvgImShift χ = 0) (s : ℂ) :
    gammaFactorF χ s =
      (2 : ℂ) ^
          (-(NumberField.InfinitePlace.nrComplexPlaces F : ℂ) * s -
            ∑ w : {w : InfinitePlace F // w.IsComplex},
              (Complex.I * ((χ.infinityType.complexExponent w).im / 2) +
                ((χ.infinityType.complexAngularFrequency w).natAbs : ℂ) / 2)) *
        TauCeti.LFunctions.heckeGammaFactor
          (TauCeti.LFunctions.heckeRealParity χ)
          (TauCeti.LFunctions.heckeComplexFreq χ)
          (TauCeti.LFunctions.heckeImagExp χ) s := by
  set p := TauCeti.LFunctions.heckeRealParity χ
  set m := TauCeti.LFunctions.heckeComplexFreq χ
  set v := TauCeti.LFunctions.heckeImagExp χ
  have hv (w : InfinitePlace F) : v w = -TauCeti.LFunctions.heckeRawIm χ w := by
    simp [v, TauCeti.LFunctions.heckeImagExp_def, havg]
  have hreal_factor (w : {w : InfinitePlace F // w.IsReal}) :
      localArchLFactorReal χ w s =
        Complex.Gammaℝ
          ((mult w.1 : ℂ) * (s - Complex.I * (v w.1 : ℂ)) + (harmonicPlaceDeg p m w.1 : ℂ)) := by
    rw [localArchLFactorReal, harmonicPlaceDeg_isReal, hv w.1,
      TauCeti.LFunctions.heckeRawIm_def, dite_eq_left w.2]
    have hmult : (mult w.1 : ℂ) = 1 := by simp [mult, w.2]
    have hpar :
        ((if p w then (1 : ℕ) else 0 : ℕ) : ℂ) = ((χ.infinityType.realParity w).val : ℂ) := by
      have hlt := ZMod.val_lt (χ.infinityType.realParity w)
      have hval : (if p w then (1 : ℕ) else 0) = (χ.infinityType.realParity w).val := by
        simp only [p, TauCeti.LFunctions.heckeRealParity_def, decide_eq_true_eq]
        split_ifs with h0
        · have : (χ.infinityType.realParity w).val ≠ 0 := by
            rwa [ne_eq, ZMod.val_eq_zero]
          omega
        · rw [not_not.mp h0, ZMod.val_zero]
      exact congrArg Nat.cast hval
    rw [hmult, hpar]
    congr 1
    push_cast
    ring
  have hcomplex_factor (w : {w : InfinitePlace F // w.IsComplex}) :
      localArchLFactorComplex χ w s =
        (2 : ℂ) ^
            (-(s + Complex.I * ((χ.infinityType.complexExponent w).im / 2) +
              ((χ.infinityType.complexAngularFrequency w).natAbs : ℂ) / 2)) *
          Complex.Gammaℝ
            ((mult w.1 : ℂ) * (s - Complex.I * (v w.1 : ℂ)) + (harmonicPlaceDeg p m w.1 : ℂ)) := by
    rw [localArchLFactorComplex_eq_pow_two_mul_Gammaℝ, harmonicPlaceDeg_isComplex, hv w.1,
      TauCeti.LFunctions.heckeRawIm_def]
    have hnot : ¬ w.1.IsReal := InfinitePlace.not_isReal_iff_isComplex.mpr w.2
    rw [dite_eq_right hnot]
    have hmult : (mult w.1 : ℂ) = 2 := by simp [mult, hnot]
    have hfreq : (m w).natAbs = (χ.infinityType.complexAngularFrequency w).natAbs := by
      simp [m, TauCeti.LFunctions.heckeComplexFreq_def]
    rw [hmult, hfreq]
    congr 2
    push_cast
    ring
  have hsplit := Fintype.prod_subtype_mul_prod_subtype (fun w : InfinitePlace F ↦ w.IsReal)
    (fun w : InfinitePlace F ↦
      Complex.Gammaℝ
        ((mult w : ℂ) * (s - Complex.I * (v w : ℂ)) + (harmonicPlaceDeg p m w : ℂ)))
  have hcomp_eq :
      (∏ w : {w : InfinitePlace F // ¬ w.IsReal},
          Complex.Gammaℝ
            ((mult w.1 : ℂ) * (s - Complex.I * (v w.1 : ℂ)) + (harmonicPlaceDeg p m w.1 : ℂ))) =
        ∏ w : {w : InfinitePlace F // w.IsComplex},
          Complex.Gammaℝ
            ((mult w.1 : ℂ) * (s - Complex.I * (v w.1 : ℂ)) + (harmonicPlaceDeg p m w.1 : ℂ)) :=
    Fintype.prod_equiv (Equiv.subtypeEquivRight fun w ↦ InfinitePlace.not_isReal_iff_isComplex)
      _ _ fun _ ↦ rfl
  have hpow_prod :
      (∏ w : {w : InfinitePlace F // w.IsComplex},
          (2 : ℂ) ^
            (-(s + Complex.I * ((χ.infinityType.complexExponent w).im / 2) +
              ((χ.infinityType.complexAngularFrequency w).natAbs : ℂ) / 2))) =
        (2 : ℂ) ^
          (-(NumberField.InfinitePlace.nrComplexPlaces F : ℂ) * s -
            ∑ w : {w : InfinitePlace F // w.IsComplex},
              (Complex.I * ((χ.infinityType.complexExponent w).im / 2) +
                ((χ.infinityType.complexAngularFrequency w).natAbs : ℂ) / 2)) := by
    have hprod_cpow :
        ∀ S : Finset {w : InfinitePlace F // w.IsComplex},
          (∏ w ∈ S,
            (2 : ℂ) ^
              (-(s + Complex.I * ((χ.infinityType.complexExponent w).im / 2) +
                ((χ.infinityType.complexAngularFrequency w).natAbs : ℂ) / 2))) =
          (2 : ℂ) ^
            (∑ w ∈ S,
              (-(s + Complex.I * ((χ.infinityType.complexExponent w).im / 2) +
                ((χ.infinityType.complexAngularFrequency w).natAbs : ℂ) / 2))) := by
      intro S
      induction S using Finset.induction with
      | empty => simp
      | @insert w T hw ih =>
        rw [Finset.prod_insert hw, Finset.sum_insert hw, ih, Complex.cpow_add _ _ two_ne_zero]
    rw [hprod_cpow Finset.univ]
    congr 1
    simp only [neg_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_neg_distrib]
    rw [NumberField.InfinitePlace.nrComplexPlaces]
    ring
  rw [gammaFactorF, Finset.prod_congr rfl fun w _ ↦ hreal_factor w,
    Finset.prod_congr rfl fun w _ ↦ hcomplex_factor w, Finset.prod_mul_distrib, hpow_prod,
    TauCeti.LFunctions.heckeGammaFactor_def, ← hsplit, hcomp_eq]
  ring

private theorem differentiable_finset_prod {ι : Type*} (S : Finset ι) (g : ι → ℂ → ℂ)
    (hg : ∀ i ∈ S, Differentiable ℂ (g i)) :
    Differentiable ℂ (fun s : ℂ ↦ ∏ i ∈ S, g i s) := by
  induction S using Finset.induction with
  | empty => simp
  | @insert a T ha ih =>
    have hfun : (fun s : ℂ ↦ ∏ i ∈ insert a T, g i s) =
        fun s ↦ g a s * ∏ i ∈ T, g i s :=
      funext fun s ↦ Finset.prod_insert ha
    rw [hfun]
    exact (hg a (Finset.mem_insert_self a T)).fun_mul
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- The reciprocal of the global Gamma factor `Γ_F(s, χ)⁻¹` is an entire function. -/
theorem differentiable_inv_gammaFactorF (χ : HeckeCharacter F) :
    Differentiable ℂ (fun s ↦ (gammaFactorF χ s)⁻¹) := by
  have hfun : (fun s ↦ (gammaFactorF χ s)⁻¹) =
      fun s ↦
        (∏ w : {w : InfinitePlace F // w.IsReal}, (localArchLFactorReal χ w s)⁻¹) *
          (∏ w : {w : InfinitePlace F // w.IsComplex}, (localArchLFactorComplex χ w s)⁻¹) := by
    funext s
    rw [gammaFactorF, mul_inv, Finset.prod_inv_distrib, Finset.prod_inv_distrib]
  rw [hfun]
  refine Differentiable.fun_mul ?_ ?_
  · refine differentiable_finset_prod Finset.univ _ fun w _ ↦ ?_
    have hcomp : (fun s : ℂ ↦ (localArchLFactorReal χ w s)⁻¹) =
        (fun z ↦ (Complex.Gammaℝ z)⁻¹) ∘
          (fun s ↦ s + Complex.I * (χ.infinityType.realExponent w).im +
            ((χ.infinityType.realParity w).val : ℂ)) := (rfl)
    rw [hcomp]
    exact Complex.differentiable_Gammaℝ_inv.comp
      ((differentiable_id.fun_add (differentiable_const _)).fun_add (differentiable_const _))
  · refine differentiable_finset_prod Finset.univ _ fun w _ ↦ ?_
    have hcomp : (fun s : ℂ ↦ (localArchLFactorComplex χ w s)⁻¹) =
        fun s ↦ (2 : ℂ) *
          (Complex.Gammaℂ
            (s + Complex.I * ((χ.infinityType.complexExponent w).im / 2) +
              ((χ.infinityType.complexAngularFrequency w).natAbs : ℂ) / 2))⁻¹ := by
      funext s
      rw [localArchLFactorComplex_eq_half_Gammaℂ, mul_inv, inv_inv]
    rw [hcomp]
    exact (differentiable_const (2 : ℂ)).fun_mul
      (Complex.differentiable_Gammaℂ_inv.comp
        ((differentiable_id.fun_add (differentiable_const _)).fun_add (differentiable_const _)))

/-- The global Gamma factor `Γ_F(s, χ)` is meromorphic on `ℂ`. -/
theorem meromorphic_gammaFactorF (χ : HeckeCharacter F) : Meromorphic (gammaFactorF χ) := by
  intro s
  have hinv : MeromorphicAt (fun z ↦ (gammaFactorF χ z)⁻¹) s :=
    ((differentiable_inv_gammaFactorF χ).analyticAt s).meromorphicAt
  have h := hinv.inv
  simpa only [Pi.inv_def, inv_inv] using h

/-- The global Gamma factor `Γ_F(s, χ)` does not vanish on the right half-plane `Re s > 0`. -/
theorem gammaFactorF_ne_zero_of_re_pos (χ : HeckeCharacter F) {s : ℂ} (hs : 0 < s.re) :
    gammaFactorF χ s ≠ 0 := by
  rw [gammaFactorF]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun w _ ↦ ?_)
    (Finset.prod_ne_zero_iff.mpr fun w _ ↦ ?_)
  · apply Complex.Gammaℝ_ne_zero_of_re_pos
    have hre :
        (s + Complex.I * (χ.infinityType.realExponent w).im +
          ((χ.infinityType.realParity w).val : ℂ)).re =
          s.re + ((χ.infinityType.realParity w).val : ℝ) := by
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.natCast_re, zero_mul, mul_zero, sub_self, add_zero]
    rw [hre]
    positivity
  · rw [localArchLFactorComplex]
    refine mul_ne_zero ?_ (Complex.Gamma_ne_zero_of_re_pos ?_)
    · exact Complex.cpow_ne_zero_iff.mpr
        (Or.inl (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
    · have hre :
          (s + Complex.I * ((χ.infinityType.complexExponent w).im / 2) +
            ((χ.infinityType.complexAngularFrequency w).natAbs : ℂ) / 2).re =
            s.re + ((χ.infinityType.complexAngularFrequency w).natAbs : ℝ) / 2 := by
        simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.natCast_re, zero_mul, zero_div, mul_zero, sub_self, add_zero]
      rw [hre]
      positivity

/-- The global Gamma factor `Γ_F(s, χ)` is analytic on the right half-plane `Re s > 0`. -/
theorem analyticOnNhd_gammaFactorF_re_pos (χ : HeckeCharacter F) :
    AnalyticOnNhd ℂ (gammaFactorF χ) {s : ℂ | 0 < s.re} := by
  intro s hs
  have hinv := ((differentiable_inv_gammaFactorF χ).analyticAt s).inv
    (inv_ne_zero (gammaFactorF_ne_zero_of_re_pos χ hs))
  simpa only [Pi.inv_def, inv_inv] using hinv

/-! ### 4. Convergence of the Hecke Euler product on `Re s > 1` -/

/-- The finite Hecke `L`-series `L(s, χ)` for a unitary Hecke character `χ`. -/
def finiteHeckeLSeries (χ : HeckeCharacter F) (hχ : χ.shift = 0) (s : ℂ) : ℂ :=
  LSeries
    (TauCeti.normCoeff F (TauCeti.LFunctions.unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s

/-- Definitional expansion of `finiteHeckeLSeries`. -/
theorem finiteHeckeLSeries_def (χ : HeckeCharacter F) (hχ : χ.shift = 0) (s : ℂ) :
    finiteHeckeLSeries χ hχ s =
      LSeries
        (TauCeti.normCoeff F
          (TauCeti.LFunctions.unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s :=
  (rfl)

/-- Twisting a unitary Hecke character by `‖·‖ ^ (i t)` shifts the argument of
`finiteHeckeLSeries` by `i t`. -/
theorem finiteHeckeLSeries_mul_normPow_I_mul (χ : HeckeCharacter F) (hχ : χ.shift = 0)
    (t : ℝ) (s : ℂ) :
    finiteHeckeLSeries (χ * HeckeCharacter.normPow F (Complex.I * t))
        (shift_mul_normPow_I_mul hχ t) s =
      finiteHeckeLSeries χ hχ (s + Complex.I * t) := by
  rw [finiteHeckeLSeries, finiteHeckeLSeries, unitaryHeckeWeight_mul_normPow χ hχ t,
    funext (UnitaryIdealWeight.normCoeff_normTwist (Complex.I * t) (by simp)
      (unitaryHeckeWeight χ hχ))]
  exact TauCeti.LSeries.LSeries_mul_natCast_cpow_neg _ (Complex.I * t) s

/-- For a unitary Hecke character `χ`, the unramified Euler product converges unconditionally to
`finiteHeckeLSeries χ hχ s` for every `s` with `1 < Re s`. -/
theorem hasProd_finiteHeckeEulerFactor {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    {s : ℂ} (hs : 1 < s.re) :
    HasProd
      (fun v : {v : HeightOneSpectrum (𝓞 F) // v ∉ ramifiedFinitePlaces χ} ↦
        (1 - unramifiedPrimeVal χ v.1 * (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-s))⁻¹)
      (finiteHeckeLSeries χ hχ s) := by
  have hsum :
      Summable
        (idealTerm F
          (TauCeti.LFunctions.unitaryHeckeWeight χ hχ).1.toIdealArithmeticFunction s) := by
    rw [← UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
    exact TauCeti.summable_idealTerm_of_unitary_of_one_lt_re
      (TauCeti.LFunctions.unitaryHeckeWeight χ hχ) hs
  have hprod := (TauCeti.LFunctions.unitaryHeckeWeight χ hχ).1.hasProd_eulerFactor hsum
  rw [← UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] at hprod
  have hfun :
      (fun v : HeightOneSpectrum (𝓞 F) ↦
        (1 - (TauCeti.LFunctions.unitaryHeckeWeight χ hχ).1 v.asIdeal /
          (Ideal.absNorm v.asIdeal : ℂ) ^ s)⁻¹) =
      fun v : HeightOneSpectrum (𝓞 F) ↦
        (1 - unramifiedPrimeVal χ v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ := by
    funext v
    rw [← unramifiedPrimeVal_eq_unitaryHeckeWeight hχ v, Complex.cpow_neg, div_eq_mul_inv]
  rw [hfun] at hprod
  have hsupp :
      Function.mulSupport
        (fun v : HeightOneSpectrum (𝓞 F) ↦
          (1 - unramifiedPrimeVal χ v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹) ⊆
        {v : HeightOneSpectrum (𝓞 F) | v ∉ ramifiedFinitePlaces χ} := by
    intro v hv
    by_contra hv_mem
    have hv' : v ∈ ramifiedFinitePlaces χ := not_not.mp hv_mem
    have hval0 : unramifiedPrimeVal χ v = 0 := by
      rw [unramifiedPrimeVal, ite_eq_right (not_not.mpr hv')]
    simp [Function.mem_mulSupport, hval0] at hv
  exact (hasProd_subtype_iff_of_mulSupport_subset hsupp).mpr hprod

/-- At any unramified place, a unitary Hecke character has prime value of modulus `1`. -/
private theorem norm_unramifiedPrimeVal_eq_one {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ ramifiedFinitePlaces χ) :
    ‖unramifiedPrimeVal χ v‖ = 1 := by
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer (v.adicCompletion F)
  rw [unramifiedPrimeVal_eq_finiteComponent hv hπ, HeckeCharacter.finiteComponent_apply,
    HeckeCharacter.norm_apply_eq_rpow_shift, hχ, Real.rpow_zero]

/-- Elementary pointwise bound `‖(1 - a)⁻¹ - 1‖ ≤ 2 * N(v) ^ (-Re s)` for unramified Euler factors
in the half-plane `Re s > 1`. -/
private theorem norm_eulerFactor_sub_one_le {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ ramifiedFinitePlaces χ)
    {s : ℂ} (hs : 1 < s.re) :
    ‖(1 - unramifiedPrimeVal χ v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ - 1‖ ≤
      2 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) := by
  set a : ℂ := unramifiedPrimeVal χ v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)
  have hgt : 1 < Ideal.absNorm v.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hpos : (0 : ℕ) < Ideal.absNorm v.asIdeal := Nat.zero_lt_one.trans hgt
  have h2le : (2 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by exact_mod_cast hgt
  have hnorm_a : ‖a‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) := by
    rw [norm_mul, norm_unramifiedPrimeVal_eq_one hχ hv, one_mul,
      Complex.norm_natCast_cpow_of_pos hpos, Complex.neg_re]
  have ha_le : ‖a‖ ≤ 1 / 2 := by
    rw [hnorm_a]
    calc
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re)
          ≤ (2 : ℝ) ^ (-s.re) :=
            Real.rpow_le_rpow_of_nonpos zero_lt_two h2le (by linarith)
      _ ≤ (2 : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 2 := by rw [Real.rpow_neg_one, one_div]
  have h1a_ge : 1 / 2 ≤ ‖1 - a‖ := by
    have htri : ‖(1 : ℂ)‖ - ‖a‖ ≤ ‖1 - a‖ := norm_sub_norm_le 1 a
    rw [norm_one] at htri
    linarith
  have h1a_ne : 1 - a ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at h1a_ge
    linarith
  have hdiff : (1 - a)⁻¹ - 1 = a / (1 - a) := by
    field_simp [h1a_ne]
    ring
  rw [hdiff, norm_div, hnorm_a]
  calc
    (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) / ‖1 - a‖
        ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) / (1 / 2) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            (by norm_num) h1a_ge
    _ = 2 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) := by ring

/-- Summability of `N(v) ^ (-σ)` over all height-one primes for `σ > 1`. -/
private theorem summable_absNorm_rpow_neg {σ : ℝ} (hσ : 1 < σ) :
    Summable fun v : HeightOneSpectrum (𝓞 F) ↦ (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ) := by
  have hs : Summable (idealTerm F (1 : IdealArithmeticFunction F) (σ : ℂ)) :=
    TauCeti.summable_idealTerm_one_iff.mpr (by simpa using hσ)
  have hprime := (IdealArithmeticFunction.summable_idealTerm_primeIdealPow_one hs).norm
  refine hprime.congr fun v ↦ ?_
  have hpos : (0 : ℕ) < Ideal.absNorm v.asIdeal :=
    Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)
  rw [idealTerm_def, HeightOneSpectrum.absNorm_primeIdealPow, pow_one, norm_div]
  simp only [Pi.one_apply, norm_one, Complex.norm_natCast_cpow_of_pos hpos, Complex.ofReal_re,
    Real.rpow_neg (Nat.cast_nonneg _), one_div]

/-- Absolute convergence of the Euler product on `Re s > 1`: the deviations from `1` are
summable over all unramified finite places. -/
theorem summable_norm_finiteHeckeEulerFactor_sub_one {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    {s : ℂ} (hs : 1 < s.re) :
    Summable fun v : {v : HeightOneSpectrum (𝓞 F) // v ∉ ramifiedFinitePlaces χ} ↦
      ‖(1 - unramifiedPrimeVal χ v.1 * (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-s))⁻¹ - 1‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun v ↦ norm_eulerFactor_sub_one_le hχ v.2 hs) ?_
  exact ((summable_absNorm_rpow_neg (F := F) hs).subtype _).mul_left 2

/-- Locally uniform convergence of the finite Hecke Euler product on compact subsets of
`Re s > 1`. -/
theorem tendstoUniformlyOn_finiteHeckeEulerProduct {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    {K : Set ℂ} (hK : IsCompact K) (hK_sub : K ⊆ {s : ℂ | 1 < s.re}) :
    TendstoUniformlyOn
      (fun (S : Finset {v : HeightOneSpectrum (𝓞 F) // v ∉ ramifiedFinitePlaces χ}) (s : ℂ) ↦
        ∏ v ∈ S, (1 - unramifiedPrimeVal χ v.1 * (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-s))⁻¹)
      (finiteHeckeLSeries χ hχ) Filter.atTop K := by
  by_cases hKne : K.Nonempty
  · obtain ⟨s₀, hs₀K, hs₀_min⟩ := hK.exists_isMinOn hKne Complex.continuous_re.continuousOn
    set σ₀ : ℝ := s₀.re
    have hσ₀ : 1 < σ₀ := hK_sub hs₀K
    let f : {v : HeightOneSpectrum (𝓞 F) // v ∉ ramifiedFinitePlaces χ} → ℂ → ℂ :=
      fun v s ↦ (1 - unramifiedPrimeVal χ v.1 * (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-s))⁻¹ - 1
    let u : {v : HeightOneSpectrum (𝓞 F) // v ∉ ramifiedFinitePlaces χ} → ℝ :=
      fun v ↦ 2 * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ₀)
    have hu : Summable u := ((summable_absNorm_rpow_neg (F := F) hσ₀).subtype _).mul_left 2
    have hbound : ∀ v, ∀ s ∈ K, ‖f v s‖ ≤ u v := by
      intro v s hsK
      have hre : σ₀ ≤ s.re := hs₀_min hsK
      have hgt : 1 < Ideal.absNorm v.1.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm v.1
      calc
        ‖f v s‖ ≤ 2 * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-s.re) :=
          norm_eulerFactor_sub_one_le hχ v.2 (hσ₀.trans_le hre)
        _ ≤ 2 * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ₀) := by
          gcongr
          exact_mod_cast hgt.le
    have hcts : ∀ v, ContinuousOn (f v) K := by
      intro v
      have hden_cont : ContinuousOn
          (fun s ↦ 1 - unramifiedPrimeVal χ v.1 * (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-s)) K :=
        (differentiable_one_sub_localFactor χ v.1).continuous.continuousOn
      have hden_ne : ∀ s ∈ K,
          1 - unramifiedPrimeVal χ v.1 * (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-s) ≠ 0 := by
        intro s hsK h0
        have hs1 : 1 < s.re := hK_sub hsK
        have hgt : 1 < Ideal.absNorm v.1.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm v.1
        have hpos : (0 : ℕ) < Ideal.absNorm v.1.asIdeal := Nat.zero_lt_one.trans hgt
        have h1 : unramifiedPrimeVal χ v.1 * (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-s) = 1 :=
          (sub_eq_zero.mp h0).symm
        have hn := congrArg norm h1
        rw [norm_mul, norm_unramifiedPrimeVal_eq_one hχ v.2, one_mul,
          Complex.norm_natCast_cpow_of_pos hpos, Complex.neg_re, norm_one] at hn
        have hlt : (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-s.re) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hgt) (by linarith)
        linarith
      exact (hden_cont.inv₀ hden_ne).sub continuousOn_const
    have hprod :=
      Summable.hasProdUniformlyOn_one_add hK hu (Filter.Eventually.of_forall hbound) hcts
    rw [hasProdUniformlyOn_iff_tendstoUniformlyOn] at hprod
    have hcongr_left :
        (fun (S : Finset {v : HeightOneSpectrum (𝓞 F) // v ∉ ramifiedFinitePlaces χ}) (s : ℂ) ↦
          ∏ v ∈ S, (1 + f v s)) =
        fun (S : Finset {v : HeightOneSpectrum (𝓞 F) // v ∉ ramifiedFinitePlaces χ}) (s : ℂ) ↦
          ∏ v ∈ S, (1 - unramifiedPrimeVal χ v.1 * (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-s))⁻¹ := by
      funext S s
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      simp [f]
    rw [hcongr_left] at hprod
    refine hprod.congr_right fun s hsK ↦ ?_
    dsimp only
    have h1f :
        (fun v : {v : HeightOneSpectrum (𝓞 F) // v ∉ ramifiedFinitePlaces χ} ↦ 1 + f v s) =
        fun v ↦ (1 - unramifiedPrimeVal χ v.1 * (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-s))⁻¹ := by
      funext v
      simp [f]
    rw [h1f]
    exact (hasProd_finiteHeckeEulerFactor hχ (hK_sub hsK)).tprod_eq
  · rw [Set.not_nonempty_iff_eq_empty.mp hKne]
    simp [TendstoUniformlyOn]

/-- Locally uniform convergence of the completed Hecke Euler product on compact subsets of
`Re s > 1`. -/
theorem tendstoUniformlyOn_completedHeckeEulerProduct {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    {K : Set ℂ} (hK : IsCompact K) (hK_sub : K ⊆ {s : ℂ | 1 < s.re}) :
    TendstoUniformlyOn
      (fun (S : Finset {v : HeightOneSpectrum (𝓞 F) // v ∉ ramifiedFinitePlaces χ}) (s : ℂ) ↦
        gammaFactorF χ s *
          ∏ v ∈ S, (1 - unramifiedPrimeVal χ v.1 * (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-s))⁻¹)
      (fun s ↦ gammaFactorF χ s * finiteHeckeLSeries χ hχ s) Filter.atTop K := by
  have hK_pos : K ⊆ {s : ℂ | 0 < s.re} := by
    intro s hs
    have hs1 : 1 < s.re := hK_sub hs
    exact zero_lt_one.trans hs1
  have hgamma_cont : ContinuousOn (gammaFactorF χ) K :=
    ((analyticOnNhd_gammaFactorF_re_pos χ).continuousOn).mono hK_pos
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hgamma_cont
  set C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hfin := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_finiteHeckeEulerProduct hχ hK hK_sub)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  filter_upwards [hfin (ε / C) (div_pos hε hC_pos)] with S hS s hsK
  rw [dist_eq_norm, ← mul_sub, norm_mul, ← dist_eq_norm]
  calc
    ‖gammaFactorF χ s‖ *
        dist (finiteHeckeLSeries χ hχ s)
          (∏ v ∈ S, (1 - unramifiedPrimeVal χ v.1 * (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-s))⁻¹)
        ≤ C *
          dist (finiteHeckeLSeries χ hχ s)
            (∏ v ∈ S, (1 - unramifiedPrimeVal χ v.1 * (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-s))⁻¹) :=
          mul_le_mul_of_nonneg_right ((hC₀ s hsK).trans (le_max_left _ _)) dist_nonneg
    _ < C * (ε / C) := mul_lt_mul_of_pos_left (hS s hsK) hC_pos
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

end IdelicZeta
