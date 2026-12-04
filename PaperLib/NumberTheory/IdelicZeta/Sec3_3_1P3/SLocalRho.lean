/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeCharacterL
public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_1P3.SLocalSchwartz
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Restrict

/-!
# `S`-Local Euler Factors, Hecke `L`-Series Bridge, and `S`-Local `ρ`-Factors

Let `F` be a number field and `S_f` a finite set of finite places of `F` (`S = S_∞ ∪ S_f`). This
module establishes the `S`-local Euler factor, the Hecke `L`-series bridge, and the `S`-local
epsilon and `ρ`-factor theory under standard Lean axioms:

* **`S`-local Euler factors and quasi-character twists:** `sLocalEulerFactor`,
  `IsAdmissibleQuasiChar`, `sLocalQuasiExponent`, `sLocalUnitaryPart`, and
  `sLocalQuasiEulerFactor`, together with nonvanishing and analyticity on `Re s > 0`, entire
  reciprocal `(sLocalEulerFactor χ)⁻¹`, and twist consistency `sLocalQuasiEulerFactor_twist_ofReal`.
* **Global Hecke `L`-series bridge:** `exists_heckeLSeries_bridge_of_sLocalUnitaryChar` proves that
  every `S`-unit-trivial unitary character `χ : SLocalUnitaryChar F S_f` extends to a global
  unitary Hecke character `χ' : HeckeCharacter F` (with `χ'.shift = 0` and finite superset
  `S'_f ⊇ S_f` generating `ClassGroup (𝓞 F)`) whose `S_f`-depleted Dirichlet `L`-series satisfies
  `L_{S_f}(χ', s) = L(χ', s) * ∏_{v ∈ S_f} (nonArchEulerFactor (χ.finiteComponent v) s)⁻¹` on
  `Re s > 1` and continues holomorphically to `{s : ℂ | 0 < s.re}` whenever `χ'` is not an
  imaginary norm power.
* **`S`-local epsilon and `ρ`-factors:** `sLocalEpsilon`, `sLocalRho`, reflecting involution
  `sLocalRho_mul_one_sub`, critical-line unitarity `norm_sLocalRho_half`, vertical-line derivative
  bounds `exists_vertical_iteratedDeriv_sLocalRho_bound`
  (`O(|τ|^{[F : ℚ](σ - 1/2)} (log |τ|)^k)` on `Re s = σ > 0`), and critical-line derivative bounds
  `exists_critical_iteratedDeriv_sLocalRho_bound` (`O((log |τ|)^k)` on `Re s = 1/2`).

## Main declarations

* `IdelicZeta.sLocalEulerFactor`, `IdelicZeta.IsAdmissibleQuasiChar`,
  `IdelicZeta.sLocalQuasiEulerFactor`
* `IdelicZeta.exists_heckeLSeries_bridge_of_sLocalUnitaryChar`
* `IdelicZeta.sLocalEpsilon`, `IdelicZeta.sLocalRho`
* `IdelicZeta.norm_sLocalRho_half`, `IdelicZeta.sLocalEpsilon_mul_inv`,
  `IdelicZeta.sLocalRho_mul_one_sub`
* `IdelicZeta.exists_vertical_iteratedDeriv_sLocalRho_bound`,
  `IdelicZeta.exists_critical_iteratedDeriv_sLocalRho_bound`
-/

public section

noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory
  NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
  NumberField.mixedEmbedding SchwartzMap Set TauCeti TauCeti.GlobalNumberFields
  TauCeti.LFunctions Topology ValuativeRel
open scoped BigOperators ENNReal FourierTransform NNReal NNRat Pointwise Real Topology WithZero

namespace IdelicZeta

attribute [local instance] Classical.propDecidable

/-! ### 1. `S`-Local Euler Factors and Admissible Quasi-Characters -/

section SLocalEulerFactor

variable {F : Type*} [Field F] [NumberField F] {S_f : Finset (HeightOneSpectrum (𝓞 F))}

/-- The `S`-local Euler factor `L_S(χ, s) = L_{S_∞}(χ, s) * ∏_{v ∈ S_f} L_v(χ_v, s)` for a
unitary `S`-local character `χ : SLocalUnitaryChar F S_f`. -/
@[expose] def sLocalEulerFactor (χ : SLocalUnitaryChar F S_f) (s : ℂ) : ℂ :=
  archEulerFactor χ s * ∏ v : S_f, nonArchEulerFactor (χ.finiteComponent v) s

/-- Definitional formula for `sLocalEulerFactor`. -/
theorem sLocalEulerFactor_def (χ : SLocalUnitaryChar F S_f) (s : ℂ) :
    sLocalEulerFactor χ s =
      archEulerFactor χ s * ∏ v : S_f, nonArchEulerFactor (χ.finiteComponent v) s :=
  rfl

/-- An `S`-local quasi-character `ω : SLocalQuasiChar F S_f` is *admissible* (a norm-twist of a
unitary character) if its modulus is trivial on the norm-one subgroup `sLocalNormOne F S_f`. -/
@[expose] def IsAdmissibleQuasiChar (ω : SLocalQuasiChar F S_f) : Prop :=
  ∀ x ∈ sLocalNormOne F S_f, ‖(ω x : ℂ)‖ = 1

/-- Definitional equivalence for `IsAdmissibleQuasiChar`. -/
@[simp]
theorem isAdmissibleQuasiChar_iff {ω : SLocalQuasiChar F S_f} :
    IsAdmissibleQuasiChar ω ↔ ∀ x ∈ sLocalNormOne F S_f, ‖(ω x : ℂ)‖ = 1 :=
  Iff.rfl

/-- Every twist `χ.twist s` of a unitary character `χ : SLocalUnitaryChar F S_f` is admissible. -/
theorem isAdmissibleQuasiChar_twist (χ : SLocalUnitaryChar F S_f) (s : ℂ) :
    IsAdmissibleQuasiChar (χ.twist s) := by
  intro x hx
  rw [SLocalUnitaryChar.coe_twist_apply, norm_mul, Circle.norm_coe, one_mul,
    mem_sLocalNormOne_iff.mp hx, Units.val_one, NNReal.coe_one, Complex.ofReal_one,
    Complex.one_cpow, norm_one]

/-- Every unitary character embedded via `toQuasiChar` is admissible. -/
theorem isAdmissibleQuasiChar_toQuasiChar (χ : SLocalUnitaryChar F S_f) :
    IsAdmissibleQuasiChar χ.toQuasiChar := by
  intro x _
  exact χ.norm_toQuasiChar_apply x

private lemma exists_norm_eq_rpow_of_isAdmissibleQuasiChar {ω : SLocalQuasiChar F S_f}
    (hω : IsAdmissibleQuasiChar ω) :
    ∃ σ : ℝ, ∀ x : SLocalIdele F S_f, ‖(ω x : ℂ)‖ = ((sLocalNorm x : ℝ≥0) : ℝ) ^ σ := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  let posNN : ℝ → ℝ≥0 := fun t ↦ ⟨Real.exp t, (Real.exp_pos t).le⟩
  have hposNN_ne (t : ℝ) : posNN t ≠ 0 := NNReal.coe_ne_zero.mp (Real.exp_pos t).ne'
  let e : ℝ → SLocalIdele F S_f := fun t ↦
    sLocalNormSection w (Units.mk0 (posNN t) (hposNN_ne t))
  have he_cont : Continuous e := by
    refine (sLocalNormSection w).continuous.comp (Units.continuous_iff.mpr ⟨?_, ?_⟩)
    · exact Continuous.subtype_mk Real.continuous_exp _
    · have hinv : (fun t : ℝ ↦ ((Units.mk0 (posNN t) (hposNN_ne t))⁻¹ : ℝ≥0)) =
          fun t ↦ posNN (-t) := by
        funext t
        apply NNReal.coe_injective
        change (Real.exp t)⁻¹ = Real.exp (-t)
        rw [Real.exp_neg]
      change Continuous (fun t : ℝ ↦ ((Units.mk0 (posNN t) (hposNN_ne t))⁻¹ : ℝ≥0))
      rw [hinv]
      exact Continuous.subtype_mk (Real.continuous_exp.comp continuous_neg) _
  have he_zero : e 0 = 1 := by
    have hmk : Units.mk0 (posNN 0) (hposNN_ne 0) = 1 := by
      apply Units.ext
      apply NNReal.coe_injective
      exact Real.exp_zero
    dsimp only [e]
    rw [hmk, map_one]
  have he_add : ∀ t u : ℝ, e (t + u) = e t * e u := by
    intro t u
    have hmk : Units.mk0 (posNN (t + u)) (hposNN_ne (t + u)) =
        Units.mk0 (posNN t) (hposNN_ne t) * Units.mk0 (posNN u) (hposNN_ne u) := by
      apply Units.ext
      apply NNReal.coe_injective
      exact Real.exp_add t u
    dsimp only [e]
    rw [hmk, map_mul]
  have hωe (t : ℝ) : (ω (e t) : ℂ) ≠ 0 := (ω (e t)).ne_zero
  let ψ : ℝ →+ ℝ :=
    { toFun t := Real.log ‖(ω (e t) : ℂ)‖
      map_zero' := by simp [he_zero]
      map_add' t u := by
        rw [he_add, map_mul, Units.val_mul, norm_mul,
          Real.log_mul (norm_ne_zero_iff.mpr (hωe t)) (norm_ne_zero_iff.mpr (hωe u))] }
  have hψ_cont : Continuous ψ :=
    (continuous_norm.comp (Units.continuous_val.comp (ω.continuous.comp he_cont))).log
      fun t ↦ norm_ne_zero_iff.mpr (hωe t)
  have hlin (t : ℝ) : ψ t = t * ψ 1 := by simpa using map_real_smul ψ hψ_cont t 1
  refine ⟨ψ 1, fun x ↦ ?_⟩
  have hx_pos : 0 < ((sLocalNorm x : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (sLocalNorm x).ne_zero.bot_lt
  set t := Real.log ((sLocalNorm x : ℝ≥0) : ℝ)
  have het_norm : sLocalNorm (e t) = sLocalNorm x := by
    dsimp only [e]
    rw [sLocalNorm_sLocalNormSection]
    ext
    rw [Units.val_mk0]
    exact Real.exp_log hx_pos
  have hmem : x * (e t)⁻¹ ∈ sLocalNormOne F S_f := by
    rw [mem_sLocalNormOne_iff, map_mul, map_inv, het_norm, mul_inv_cancel]
  have hnorm_eq : ‖(ω x : ℂ)‖ = ‖(ω (e t) : ℂ)‖ := by
    have h1 := hω _ hmem
    rwa [map_mul, map_inv, Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv,
      mul_inv_eq_one₀ (norm_ne_zero_iff.mpr (hωe t))] at h1
  rw [hnorm_eq, ← Real.exp_log (norm_pos_iff.mpr (hωe t)), Real.rpow_def_of_pos hx_pos]
  change Real.exp (ψ t) = Real.exp (t * ψ 1)
  rw [hlin t]

/-- The real exponent `σ ∈ ℝ` of an admissible quasi-character `ω : SLocalQuasiChar F S_f`
(satisfying `‖ω(x)‖ = |x|_{F,S}^σ` for all `x ∈ J_{F,S}`, and `0` if `ω` is not admissible). -/
def sLocalQuasiExponent (ω : SLocalQuasiChar F S_f) : ℝ :=
  if hω : IsAdmissibleQuasiChar ω then (exists_norm_eq_rpow_of_isAdmissibleQuasiChar hω).choose
  else 0

/-- For every admissible quasi-character `ω`, `‖ω x‖ = |x|_{F,S}^{sLocalQuasiExponent ω}`. -/
theorem norm_apply_eq_rpow_sLocalQuasiExponent {ω : SLocalQuasiChar F S_f}
    (hω : IsAdmissibleQuasiChar ω) (x : SLocalIdele F S_f) :
    ‖(ω x : ℂ)‖ = ((sLocalNorm x : ℝ≥0) : ℝ) ^ sLocalQuasiExponent ω := by
  simp only [sLocalQuasiExponent, hω, ↓reduceDIte]
  exact (exists_norm_eq_rpow_of_isAdmissibleQuasiChar hω).choose_spec x

/-- Uniqueness of `sLocalQuasiExponent`: if `‖ω x‖ = |x|_{F,S}^σ` for all `x`, then `ω` is
admissible and `sLocalQuasiExponent ω = σ`. -/
theorem sLocalQuasiExponent_eq_of_norm_eq_rpow {ω : SLocalQuasiChar F S_f} {σ : ℝ}
    (h : ∀ x : SLocalIdele F S_f, ‖(ω x : ℂ)‖ = ((sLocalNorm x : ℝ≥0) : ℝ) ^ σ) :
    sLocalQuasiExponent ω = σ := by
  have hω : IsAdmissibleQuasiChar ω := fun x hx ↦ by
    rw [h x, mem_sLocalNormOne_iff.mp hx, Units.val_one, NNReal.coe_one, Real.one_rpow]
  obtain ⟨x, hx⟩ := sLocalNorm_surjective (F := F) (S_f := S_f) (Units.mk0 2 two_ne_zero)
  have hx2 : ((sLocalNorm x : ℝ≥0) : ℝ) = 2 := by simp [hx]
  have heq := (norm_apply_eq_rpow_sLocalQuasiExponent hω x).symm.trans (h x)
  rwa [hx2, Real.rpow_right_inj two_pos (by norm_num)] at heq

/-- The exponent of `χ.twist s` is `s.re`. -/
@[simp]
theorem sLocalQuasiExponent_twist (χ : SLocalUnitaryChar F S_f) (s : ℂ) :
    sLocalQuasiExponent (χ.twist s) = s.re :=
  sLocalQuasiExponent_eq_of_norm_eq_rpow fun x ↦ by
    have hx_pos : 0 < ((sLocalNorm x : ℝ≥0) : ℝ) :=
      NNReal.coe_pos.mpr (sLocalNorm x).ne_zero.bot_lt
    rw [SLocalUnitaryChar.coe_twist_apply, norm_mul, Circle.norm_coe, one_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]

/-- The exponent of `χ.toQuasiChar` is `0`. -/
@[simp]
theorem sLocalQuasiExponent_toQuasiChar (χ : SLocalUnitaryChar F S_f) :
    sLocalQuasiExponent χ.toQuasiChar = 0 :=
  sLocalQuasiExponent_eq_of_norm_eq_rpow fun x ↦ by
    rw [χ.norm_toQuasiChar_apply x, Real.rpow_zero]

/-- Canonical unitary part `ω · |·|_{F,S}^{-sLocalQuasiExponent ω} : SLocalUnitaryChar F S_f` of
an admissible quasi-character `ω` (defaulting to `1` if `ω` is not admissible). -/
def sLocalUnitaryPart (ω : SLocalQuasiChar F S_f) : SLocalUnitaryChar F S_f :=
  if hω : IsAdmissibleQuasiChar ω then
    { toMonoidHom :=
        { toFun x := ⟨(ω x : ℂ) *
              (((sLocalNorm x : ℝ≥0) : ℝ) : ℂ) ^ (-(sLocalQuasiExponent ω : ℂ)), by
            refine mem_sphere_zero_iff_norm.mpr ?_
            rw [norm_mul, norm_apply_eq_rpow_sLocalQuasiExponent hω x]
            have hx_pos : 0 < ((sLocalNorm x : ℝ≥0) : ℝ) :=
              NNReal.coe_pos.mpr (sLocalNorm x).ne_zero.bot_lt
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
            simp only [Complex.neg_re, Complex.ofReal_re]
            rw [← Real.rpow_add hx_pos, add_neg_cancel, Real.rpow_zero]⟩
          map_one' := by
            apply Subtype.ext
            simp
          map_mul' x y := by
            apply Subtype.ext
            change ((ω (x * y) : ℂ) *
                (((sLocalNorm (x * y) : ℝ≥0) : ℝ) : ℂ) ^ (-(sLocalQuasiExponent ω : ℂ))) =
              ((ω x : ℂ) * (((sLocalNorm x : ℝ≥0) : ℝ) : ℂ) ^ (-(sLocalQuasiExponent ω : ℂ))) *
                ((ω y : ℂ) * (((sLocalNorm y : ℝ≥0) : ℝ) : ℂ) ^ (-(sLocalQuasiExponent ω : ℂ)))
            have hmul1 : (ω (x * y) : ℂ) = (ω x : ℂ) * (ω y : ℂ) := by simp
            have hmul2 : (((sLocalNorm (x * y) : ℝ≥0) : ℝ) : ℂ) =
                (((sLocalNorm x : ℝ≥0) : ℝ) : ℂ) * (((sLocalNorm y : ℝ≥0) : ℝ) : ℂ) := by simp
            rw [hmul1, hmul2,
              Complex.mul_cpow_ofReal_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)]
            ring }
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine (Units.continuous_val.comp ω.continuous).mul ?_
        have hpos : ∀ x : SLocalIdele F S_f, 0 < ((sLocalNorm x : ℝ≥0) : ℝ) :=
          fun x ↦ NNReal.coe_pos.mpr (sLocalNorm x).ne_zero.bot_lt
        have hnorm : Continuous fun x : SLocalIdele F S_f ↦ ((sLocalNorm x : ℝ≥0) : ℝ) :=
          NNReal.continuous_coe.comp (Units.continuous_val.comp sLocalNorm.continuous)
        have heq : (fun x : SLocalIdele F S_f ↦
            (((sLocalNorm x : ℝ≥0) : ℝ) : ℂ) ^ (-(sLocalQuasiExponent ω : ℂ))) =
            fun x ↦ Complex.exp ((-(sLocalQuasiExponent ω : ℂ)) *
              Complex.ofReal (Real.log ((sLocalNorm x : ℝ≥0) : ℝ))) := by
          ext x
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (hpos x).ne'),
            Complex.ofReal_log (hpos x).le, mul_comm]
        rw [heq]
        exact Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (hnorm.log fun x ↦ (hpos x).ne'))) }
  else 1

/-- Pointwise evaluation of `sLocalUnitaryPart ω` in `ℂ` for an admissible quasi-character `ω`. -/
theorem coe_sLocalUnitaryPart_apply {ω : SLocalQuasiChar F S_f} (hω : IsAdmissibleQuasiChar ω)
    (x : SLocalIdele F S_f) :
    (sLocalUnitaryPart ω x : ℂ) =
      (ω x : ℂ) * (((sLocalNorm x : ℝ≥0) : ℝ) : ℂ) ^ (-(sLocalQuasiExponent ω : ℂ)) := by
  simp only [sLocalUnitaryPart, hω, ↓reduceDIte]
  rfl

/-- Every admissible quasi-character `ω` equals
`(sLocalUnitaryPart ω).twist (sLocalQuasiExponent ω)`. -/
theorem eq_sLocalUnitaryPart_twist {ω : SLocalQuasiChar F S_f} (hω : IsAdmissibleQuasiChar ω) :
    ω = (sLocalUnitaryPart ω).twist (sLocalQuasiExponent ω : ℂ) := by
  ext x
  rw [SLocalUnitaryChar.coe_twist_apply, coe_sLocalUnitaryPart_apply hω, mul_assoc]
  have hpos : 0 < ((sLocalNorm x : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (sLocalNorm x).ne_zero.bot_lt
  rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hpos.ne'), neg_add_cancel,
    Complex.cpow_zero, mul_one]

/-- For a unitary character `χ`, `sLocalUnitaryPart χ.toQuasiChar = χ`. -/
@[simp]
theorem sLocalUnitaryPart_toQuasiChar (χ : SLocalUnitaryChar F S_f) :
    sLocalUnitaryPart χ.toQuasiChar = χ := by
  ext x
  rw [coe_sLocalUnitaryPart_apply (isAdmissibleQuasiChar_toQuasiChar χ),
    sLocalQuasiExponent_toQuasiChar]
  simp

/-- Unitary part of a real twist `χ.twist (σ : ℂ)` recovers `χ`. -/
@[simp]
theorem sLocalUnitaryPart_twist_ofReal (χ : SLocalUnitaryChar F S_f) (σ : ℝ) :
    sLocalUnitaryPart (χ.twist (σ : ℂ)) = χ := by
  ext x
  have hexp : sLocalQuasiExponent (χ.twist (σ : ℂ)) = σ := by simp
  rw [coe_sLocalUnitaryPart_apply (isAdmissibleQuasiChar_twist χ (σ : ℂ)),
    SLocalUnitaryChar.coe_twist_apply, hexp, mul_assoc]
  have hpos : 0 < ((sLocalNorm x : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (sLocalNorm x).ne_zero.bot_lt
  rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hpos.ne'), add_neg_cancel,
    Complex.cpow_zero, mul_one]

/-- The `S`-local Euler factor `L_S(ω)` on admissible quasi-characters `ω : SLocalQuasiChar F S_f`,
defined via `sLocalEulerFactor (sLocalUnitaryPart ω) (sLocalQuasiExponent ω : ℂ)`. -/
@[expose] def sLocalQuasiEulerFactor (ω : SLocalQuasiChar F S_f) : ℂ :=
  sLocalEulerFactor (sLocalUnitaryPart ω) (sLocalQuasiExponent ω : ℂ)

/-- Definitional formula for `sLocalQuasiEulerFactor`. -/
theorem sLocalQuasiEulerFactor_def (ω : SLocalQuasiChar F S_f) :
    sLocalQuasiEulerFactor ω =
      sLocalEulerFactor (sLocalUnitaryPart ω) (sLocalQuasiExponent ω : ℂ) :=
  rfl

/-- Consistency of `sLocalQuasiEulerFactor` on real norm twists `χ.twist (σ : ℂ)`. -/
theorem sLocalQuasiEulerFactor_twist_ofReal (χ : SLocalUnitaryChar F S_f) (σ : ℝ) :
    sLocalQuasiEulerFactor (χ.twist (σ : ℂ)) = sLocalEulerFactor χ (σ : ℂ) := by
  rw [sLocalQuasiEulerFactor_def, sLocalUnitaryPart_twist_ofReal]
  simp

/-- `sLocalEulerFactor χ s` is nonzero for `0 < s.re`. -/
theorem sLocalEulerFactor_ne_zero_of_re_pos (χ : SLocalUnitaryChar F S_f) {s : ℂ}
    (hs : 0 < s.re) : sLocalEulerFactor χ s ≠ 0 :=
  mul_ne_zero (archEulerFactor_ne_zero_of_re_pos χ hs)
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ nonArchEulerFactor_ne_zero_of_re_pos _ hs)

/-- The reciprocal `s ↦ (sLocalEulerFactor χ s)⁻¹` is entire on `ℂ`. -/
theorem differentiable_inv_sLocalEulerFactor (χ : SLocalUnitaryChar F S_f) :
    Differentiable ℂ (fun s ↦ (sLocalEulerFactor χ s)⁻¹) := by
  have hfun : (fun s ↦ (sLocalEulerFactor χ s)⁻¹) = fun s ↦
      (archEulerFactor χ s)⁻¹ * ∏ v : S_f, (nonArchEulerFactor (χ.finiteComponent v) s)⁻¹ := by
    ext s
    rw [sLocalEulerFactor_def, mul_inv, Finset.prod_inv_distrib]
  rw [hfun]
  refine (differentiable_archEulerFactor_inv χ).mul ?_
  have hprod : ∀ t : Finset S_f,
      Differentiable ℂ (fun s ↦ ∏ v ∈ t, (nonArchEulerFactor (χ.finiteComponent v) s)⁻¹) := by
    intro t
    induction t using Finset.induction with
    | empty => simp
    | @insert v t hv ih =>
      have heq : (fun s ↦ ∏ w ∈ insert v t, (nonArchEulerFactor (χ.finiteComponent w) s)⁻¹) =
          fun s ↦ (nonArchEulerFactor (χ.finiteComponent v) s)⁻¹ *
            ∏ w ∈ t, (nonArchEulerFactor (χ.finiteComponent w) s)⁻¹ :=
        funext fun _ ↦ Finset.prod_insert hv
      rw [heq]
      exact (differentiable_inv_nonArchEulerFactor _).mul ih
  exact hprod Finset.univ

/-- `sLocalEulerFactor χ` is complex analytic on `{s : ℂ | 0 < s.re}`. -/
theorem analyticOnNhd_sLocalEulerFactor_re_pos (χ : SLocalUnitaryChar F S_f) :
    AnalyticOnNhd ℂ (sLocalEulerFactor χ) {s : ℂ | 0 < s.re} := by
  have heq : sLocalEulerFactor χ = fun z ↦ ((sLocalEulerFactor χ z)⁻¹)⁻¹ :=
    funext fun _ ↦ (inv_inv _).symm
  rw [heq]
  exact DifferentiableOn.analyticOnNhd (fun s hs ↦
    ((differentiable_inv_sLocalEulerFactor χ s).inv
      (inv_ne_zero (sLocalEulerFactor_ne_zero_of_re_pos χ hs))).differentiableWithinAt)
    (isOpen_lt continuous_const Complex.continuous_re)

end SLocalEulerFactor

/-! ### 2. Global Hecke `L`-Series Bridge -/

section HeckeBridge

variable {F : Type*} [Field F] [NumberField F] {S_f : Finset (HeightOneSpectrum (𝓞 F))}

private lemma heckeMultiplicativeWeight_eq_inv_nonArchEulerFactor_factor
    {χ : SLocalUnitaryChar F S_f} {χ' : HeckeCharacter F}
    (hv_agree : ∀ (v : S_f) (u : (v.1.adicCompletion F)ˣ),
      (χ'.finiteComponent v.1 u : ℂ) = (χ.finiteComponent v u : ℂ))
    (v : S_f) (s : ℂ) :
    1 - heckeMultiplicativeWeight χ' v.1.asIdeal / (Ideal.absNorm v.1.asIdeal : ℂ) ^ s =
      (nonArchEulerFactor (χ.finiteComponent v) s)⁻¹ := by
  by_cases hdvd : v.1.asIdeal ∣ χ'.finiteConductor
  · have hnot_cop : ¬ (finiteConductorModulus χ').IsCoprimeTo v.1.asIdeal := fun hcop ↦
      (Modulus.isCoprimeTo_iff.mp hcop).2 v.1
        ((Modulus.mem_support_iff _ v.1).mpr hdvd) dvd_rfl
    have hram : ¬ IsUnramifiedLocalChar (χ.finiteComponent v) := by
      intro hunram
      have hcond0 : χ'.conductorExponent v.1 = 0 := by
        rw [HeckeCharacter.conductorExponent_eq_zero_iff]
        intro u hu
        apply Units.ext
        rw [Units.val_one, hv_agree v u, hunram u hu, Circle.coe_one]
      have hmem := (Modulus.mem_support_iff (finiteConductorModulus χ') v.1).mpr hdvd
      have hexp_ne := (Modulus.mem_support_iff_exponent_ne_zero _ _).mp hmem
      rw [exponent_finiteConductorModulus] at hexp_ne
      exact hexp_ne hcond0
    rw [heckeMultiplicativeWeight_apply_of_not_isCoprimeTo χ' hnot_cop, zero_div, sub_zero,
      nonArchEulerFactor_of_not_isUnramified hram, inv_one]
  · have hunram : IsUnramifiedLocalChar (χ.finiteComponent v) := by
      have hcond0 : χ'.conductorExponent v.1 = 0 := by
        by_contra hne
        have hmem : v.1 ∈ (finiteConductorModulus χ').support := by
          rw [Modulus.mem_support_iff_exponent_ne_zero, exponent_finiteConductorModulus]
          exact hne
        exact hdvd ((Modulus.mem_support_iff (finiteConductorModulus χ') v.1).mp hmem)
      intro u hu
      have h1 := ((HeckeCharacter.conductorExponent_eq_zero_iff χ' v.1).mp hcond0) u hu
      have hc := congrArg (fun z : ℂˣ ↦ (z : ℂ)) h1
      rw [Units.val_one, hv_agree v u] at hc
      exact Subtype.ext hc
    set pi_v : (v.1.adicCompletion F)ˣ :=
      Classical.choose (TauCeti.exists_isUniformizer (v.1.adicCompletion F))
    have hpi : IsUniformizer (v.1.adicCompletion F) pi_v :=
      Classical.choose_spec (TauCeti.exists_isUniformizer (v.1.adicCompletion F))
    have hpi_val : Valued.v (pi_v : v.1.adicCompletion F) = WithZero.exp (-1) :=
      v.1.isUniformizer_iff_valued_eq_exp_neg_one.mp hpi
    rw [heckeMultiplicativeWeight_apply_prime χ' hdvd pi_v hpi_val, hv_agree v pi_v,
      nonArchEulerFactor_of_isUnramified hunram, inv_inv,
      unramifiedFrobVal_eq_apply_uniformizer hunram hpi,
      v.1.natCard_residueField_adicCompletion_eq_absNorm, Complex.cpow_neg, div_eq_mul_inv]

/-- **Global Hecke `L`-series bridge:** every unitary character `χ : SLocalUnitaryChar F S_f` that
is trivial on global `S`-units extends to a global unitary Hecke character `χ' : HeckeCharacter F`
(`hshift : χ'.shift = 0`) and a finite set `S'_f ⊇ S_f` generating `ClassGroup (𝓞 F)`
(`sIdeleClassSubgroup F S'_f = ⊤`), unramified outside `S_f`, such that:
1. For every `s : ℂ` with `1 < s.re`, the `S_f`-depleted Dirichlet `L`-series of `χ'` and the
   full Hecke `L`-series of `χ'` satisfy
   `L_{S_f}(χ', s) = L(χ', s) * ∏_{v ∈ S_f} (nonArchEulerFactor (χ.finiteComponent v) s)⁻¹` and
   `sLocalEulerFactor χ s * L_{S_f}(χ', s) = archEulerFactor χ s * L(χ', s)`.
2. Whenever `χ'` is not an imaginary norm power (`∀ t : ℝ, χ' ≠ HeckeCharacter.normPow F (I * t)`),
   the `S_f`-depleted `L`-series admits a complex-analytic continuation to `{s : ℂ | 0 < s.re}`. -/
theorem exists_heckeLSeries_bridge_of_sLocalUnitaryChar
    (χ : SLocalUnitaryChar F S_f)
    (hunits : ∀ a : Fˣ,
      ∀ ha : IdeleGroup.unitEmbedding (𝓞 F) F a ∈
        sIdeles F (S_f : Set (HeightOneSpectrum (𝓞 F))),
      χ (sIdelesToSLocalIdele ⟨IdeleGroup.unitEmbedding (𝓞 F) F a, ha⟩) = 1) :
    ∃ (χ' : HeckeCharacter F) (hshift : χ'.shift = 0)
      (S'_f : Finset (HeightOneSpectrum (𝓞 F))),
      S_f ⊆ S'_f ∧
      (∀ (w : InfinitePlace F) (u : w.Completionˣ),
        (χ'.infiniteComponent w u : ℂ) = (χ.infiniteComponent w u : ℂ)) ∧
      (∀ (v : S_f) (u : (v.1.adicCompletion F)ˣ),
        (χ'.finiteComponent v.1 u : ℂ) = (χ.finiteComponent v u : ℂ)) ∧
      (∀ v : HeightOneSpectrum (𝓞 F), v ∉ S_f → χ'.conductorExponent v = 0) ∧
      sIdeleClassSubgroup F S'_f = ⊤ ∧
      (∀ s : ℂ, 1 < s.re →
        LSeries (normCoeff F (((unitaryHeckeWeight χ' hshift).1.restrictAway
            S_f S_f.finite_toSet).toIdealArithmeticFunction)) s =
          LSeries (normCoeff F (unitaryHeckeWeight χ' hshift).toIdealArithmeticFunction) s *
            ∏ v : S_f, (nonArchEulerFactor (χ.finiteComponent v) s)⁻¹ ∧
        sLocalEulerFactor χ s *
            LSeries (normCoeff F (((unitaryHeckeWeight χ' hshift).1.restrictAway
              S_f S_f.finite_toSet).toIdealArithmeticFunction)) s =
          archEulerFactor χ s *
            LSeries (normCoeff F (unitaryHeckeWeight χ' hshift).toIdealArithmeticFunction) s) ∧
      ((∀ t : ℝ, χ' ≠ HeckeCharacter.normPow F (Complex.I * t)) →
        ∃ L_Sf : ℂ → ℂ, AnalyticOnNhd ℂ L_Sf {s : ℂ | 0 < s.re} ∧
          Set.EqOn L_Sf (LSeries (normCoeff F (((unitaryHeckeWeight χ' hshift).1.restrictAway
              S_f S_f.finite_toSet).toIdealArithmeticFunction))) {s : ℂ | 1 < s.re}) := by
  obtain ⟨χ', S'_f, hsub, hunitary, hinf, hfin, hunram, _, htop⟩ :=
    exists_heckeCharacter_extension_of_sLocalUnitaryChar χ hunits
  have hshift : χ'.shift = 0 := (HeckeCharacter.shift_eq_zero_iff χ').mpr hunitary
  have hrel : ∀ s : ℂ, 1 < s.re →
      LSeries (normCoeff F (((unitaryHeckeWeight χ' hshift).1.restrictAway
          S_f S_f.finite_toSet).toIdealArithmeticFunction)) s =
        LSeries (normCoeff F (unitaryHeckeWeight χ' hshift).toIdealArithmeticFunction) s *
          ∏ v : S_f, (nonArchEulerFactor (χ.finiteComponent v) s)⁻¹ ∧
      sLocalEulerFactor χ s *
          LSeries (normCoeff F (((unitaryHeckeWeight χ' hshift).1.restrictAway
            S_f S_f.finite_toSet).toIdealArithmeticFunction)) s =
        archEulerFactor χ s *
          LSeries (normCoeff F (unitaryHeckeWeight χ' hshift).toIdealArithmeticFunction) s := by
    intro s hs
    have hsum :
        Summable (idealTerm F (unitaryHeckeWeight χ' hshift).toIdealArithmeticFunction s) :=
      summable_idealTerm_of_unitary_of_one_lt_re (unitaryHeckeWeight χ' hshift) hs
    have hsum1 :
        Summable (idealTerm F (unitaryHeckeWeight χ' hshift).1.toIdealArithmeticFunction s) := by
      rwa [← UnitaryIdealWeight.toIdealArithmeticFunction_eq_val (unitaryHeckeWeight χ' hshift)]
    have hrest := MultiplicativeIdealWeight.LSeries_restrictAway
      (unitaryHeckeWeight χ' hshift).1 S_f hsum1
    have hprod_eq :
        (∏ P ∈ S_f, (1 - (unitaryHeckeWeight χ' hshift).1 P.asIdeal /
            (Ideal.absNorm P.asIdeal : ℂ) ^ s)) =
          ∏ v : S_f, (nonArchEulerFactor (χ.finiteComponent v) s)⁻¹ := by
      rw [← Finset.prod_coe_sort S_f]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [val_unitaryHeckeWeight]
      exact heckeMultiplicativeWeight_eq_inv_nonArchEulerFactor_factor hfin v s
    have h1 :
        LSeries (normCoeff F (((unitaryHeckeWeight χ' hshift).1.restrictAway
            S_f S_f.finite_toSet).toIdealArithmeticFunction)) s =
          LSeries (normCoeff F (unitaryHeckeWeight χ' hshift).toIdealArithmeticFunction) s *
            ∏ v : S_f, (nonArchEulerFactor (χ.finiteComponent v) s)⁻¹ := by
      rw [hrest, hprod_eq, UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
    refine ⟨h1, ?_⟩
    have hs0 : 0 < s.re := zero_lt_one.trans hs
    have hfin_ne : (∏ v : S_f, nonArchEulerFactor (χ.finiteComponent v) s) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ nonArchEulerFactor_ne_zero_of_re_pos _ hs0
    rw [h1, sLocalEulerFactor_def]
    have hprod_inv : (∏ v : S_f, (nonArchEulerFactor (χ.finiteComponent v) s)⁻¹) =
        (∏ v : S_f, nonArchEulerFactor (χ.finiteComponent v) s)⁻¹ := by
      rw [Finset.prod_inv_distrib]
    rw [hprod_inv]
    calc (archEulerFactor χ s * ∏ v : S_f, nonArchEulerFactor (χ.finiteComponent v) s) *
          (LSeries (normCoeff F (unitaryHeckeWeight χ' hshift).toIdealArithmeticFunction) s *
            (∏ v : S_f, nonArchEulerFactor (χ.finiteComponent v) s)⁻¹)
        = archEulerFactor χ s *
            LSeries (normCoeff F (unitaryHeckeWeight χ' hshift).toIdealArithmeticFunction) s *
            ((∏ v : S_f, nonArchEulerFactor (χ.finiteComponent v) s) *
              (∏ v : S_f, nonArchEulerFactor (χ.finiteComponent v) s)⁻¹) := by ring
      _ = archEulerFactor χ s *
            LSeries (normCoeff F (unitaryHeckeWeight χ' hshift).toIdealArithmeticFunction) s := by
          rw [mul_inv_cancel₀ hfin_ne, mul_one]
  refine ⟨χ', hshift, S'_f, hsub, hinf, hfin, hunram, htop, hrel, fun hnt ↦ ?_⟩
  obtain ⟨L_full, hL_an, hL_eq⟩ :=
    exists_analyticOnNhd_eqOn_LSeries_unitaryHeckeCharacter hshift hnt
  have hprod_diff : Differentiable ℂ
      (fun s ↦ ∏ v : S_f, (nonArchEulerFactor (χ.finiteComponent v) s)⁻¹) := by
    have hprod_t : ∀ t : Finset S_f, Differentiable ℂ
        (fun s ↦ ∏ v ∈ t, (nonArchEulerFactor (χ.finiteComponent v) s)⁻¹) := by
      intro t
      induction t using Finset.induction with
      | empty => simp
      | @insert v t hv ih =>
        have heq : (fun s ↦ ∏ w ∈ insert v t, (nonArchEulerFactor (χ.finiteComponent w) s)⁻¹) =
            fun s ↦ (nonArchEulerFactor (χ.finiteComponent v) s)⁻¹ *
              ∏ w ∈ t, (nonArchEulerFactor (χ.finiteComponent w) s)⁻¹ :=
          funext fun _ ↦ Finset.prod_insert hv
        rw [heq]
        exact (differentiable_inv_nonArchEulerFactor _).mul ih
    exact hprod_t Finset.univ
  refine ⟨fun s ↦ L_full s * ∏ v : S_f, (nonArchEulerFactor (χ.finiteComponent v) s)⁻¹,
    hL_an.mul ((hprod_diff.differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ _)),
    fun s hs ↦ ?_⟩
  dsimp only
  rw [hL_eq hs, (hrel s hs).1]

end HeckeBridge

/-! ### 3. `S`-Local Epsilon Factor, `ρ_S`, and Vertical Asymptotics -/

section SLocalRho

variable {F : Type*} [Field F] [NumberField F] {S_f : Finset (HeightOneSpectrum (𝓞 F))}

section BasicDefs
variable [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)]
variable [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)ˣ]
variable [∀ v : S_f, BorelSpace (v.1.adicCompletion F)ˣ]

/-- The `S`-local epsilon factor
`ε_S(ψ, μ, χ, s) = ε_{S_∞}(χ) * ∏_{v ∈ S_f} ε_v(ψ_v, μ_v, χ_v, s)`. -/
@[expose] def sLocalEpsilon
    (ψ : ∀ v : S_f, AddChar (v.1.adicCompletion F) ℂ)
    (μ : ∀ v : S_f, Measure (v.1.adicCompletion F))
    (χ : SLocalUnitaryChar F S_f) (s : ℂ) : ℂ :=
  archLocalEpsilon χ * ∏ v : S_f, nonArchLocalEpsilon (ψ v) (μ v) (χ.finiteComponent v) s

/-- Definitional formula for `sLocalEpsilon`. -/
theorem sLocalEpsilon_def
    (ψ : ∀ v : S_f, AddChar (v.1.adicCompletion F) ℂ)
    (μ : ∀ v : S_f, Measure (v.1.adicCompletion F))
    (χ : SLocalUnitaryChar F S_f) (s : ℂ) :
    sLocalEpsilon ψ μ χ s =
      archLocalEpsilon χ * ∏ v : S_f, nonArchLocalEpsilon (ψ v) (μ v) (χ.finiteComponent v) s :=
  rfl

/-- The `S`-local `ρ`-factor (gamma factor)
`ρ_S(ψ, μ, χ, s) = ρ_{S_∞}(χ, s) * ∏_{v ∈ S_f} γ_v(ψ_v, μ_v, χ_v, s)`. -/
@[expose] def sLocalRho
    (ψ : ∀ v : S_f, AddChar (v.1.adicCompletion F) ℂ)
    (μ : ∀ v : S_f, Measure (v.1.adicCompletion F))
    (χ : SLocalUnitaryChar F S_f) (s : ℂ) : ℂ :=
  archLocalRho χ s * ∏ v : S_f, nonArchLocalGamma (ψ v) (μ v) (χ.finiteComponent v) s

/-- Definitional formula for `sLocalRho`. -/
theorem sLocalRho_def
    (ψ : ∀ v : S_f, AddChar (v.1.adicCompletion F) ℂ)
    (μ : ∀ v : S_f, Measure (v.1.adicCompletion F))
    (χ : SLocalUnitaryChar F S_f) (s : ℂ) :
    sLocalRho ψ μ χ s =
      archLocalRho χ s * ∏ v : S_f, nonArchLocalGamma (ψ v) (μ v) (χ.finiteComponent v) s :=
  rfl

/-- Factorization of `sLocalRho` as `ε_S(χ, s) * L_S(χ, s) / L_S(χ⁻¹, 1 - s)`. -/
theorem sLocalRho_eq_epsilon_mul_euler_div
    (ψ : ∀ v : S_f, AddChar (v.1.adicCompletion F) ℂ)
    (μ : ∀ v : S_f, Measure (v.1.adicCompletion F))
    (χ : SLocalUnitaryChar F S_f) (s : ℂ) :
    sLocalRho ψ μ χ s =
      sLocalEpsilon ψ μ χ s * sLocalEulerFactor χ s / sLocalEulerFactor χ⁻¹ (1 - s) := by
  rw [sLocalRho_def, archLocalRho_def, sLocalEpsilon_def, sLocalEulerFactor_def,
    sLocalEulerFactor_def]
  have hprod : (∏ v : S_f, nonArchLocalGamma (ψ v) (μ v) (χ.finiteComponent v) s) =
      (∏ v : S_f, nonArchLocalEpsilon (ψ v) (μ v) (χ.finiteComponent v) s) *
        (∏ v : S_f, nonArchEulerFactor (χ.finiteComponent v) s) /
        (∏ v : S_f, nonArchEulerFactor ((χ.finiteComponent v)⁻¹) (1 - s)) := by
    simp_rw [nonArchLocalGamma_def, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  have hinv : (∏ v : S_f, nonArchEulerFactor ((χ⁻¹).finiteComponent v) (1 - s)) =
      ∏ v : S_f, nonArchEulerFactor ((χ.finiteComponent v)⁻¹) (1 - s) := by
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [SLocalUnitaryChar.finiteComponent_inv]
  rw [hprod, hinv]
  set E_A := archLocalEpsilon χ
  set L_A1 := archEulerFactor χ s
  set L_A2 := archEulerFactor χ⁻¹ (1 - s)
  set E_F := ∏ v : S_f, nonArchLocalEpsilon (ψ v) (μ v) (χ.finiteComponent v) s
  set L_F1 := ∏ v : S_f, nonArchEulerFactor (χ.finiteComponent v) s
  set L_F2 := ∏ v : S_f, nonArchEulerFactor ((χ.finiteComponent v)⁻¹) (1 - s)
  simp only [div_eq_mul_inv, mul_inv]
  ring

end BasicDefs

section AnalyticAndBounds
variable [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)]
variable [∀ v : S_f, BorelSpace (v.1.adicCompletion F)]
variable [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)ˣ]
variable [∀ v : S_f, BorelSpace (v.1.adicCompletion F)ˣ]

/-- `sLocalEpsilon ψ μ χ` is an entire function on `ℂ`. -/
theorem differentiable_sLocalEpsilon
    {ψ : ∀ v : S_f, AddChar (v.1.adicCompletion F) ℂ}
    (hψ : ∀ v : S_f, IsSmoothUnitaryAddChar (ψ v))
    (μ : ∀ v : S_f, Measure (v.1.adicCompletion F))
    [∀ v : S_f, (μ v).IsAddHaarMeasure]
    (χ : SLocalUnitaryChar F S_f) :
    Differentiable ℂ (sLocalEpsilon ψ μ χ) := by
  have hprod : ∀ t : Finset S_f, Differentiable ℂ
      (fun s ↦ ∏ v ∈ t, nonArchLocalEpsilon (ψ v) (μ v) (χ.finiteComponent v) s) := by
    intro t
    induction t using Finset.induction with
    | empty => simp
    | @insert v t hv ih =>
      have heq :
          (fun s ↦ ∏ w ∈ insert v t, nonArchLocalEpsilon (ψ w) (μ w) (χ.finiteComponent w) s) =
          fun s ↦ nonArchLocalEpsilon (ψ v) (μ v) (χ.finiteComponent v) s *
            ∏ w ∈ t, nonArchLocalEpsilon (ψ w) (μ w) (χ.finiteComponent w) s :=
        funext fun _ ↦ Finset.prod_insert hv
      rw [heq]
      exact (differentiable_nonArchLocalEpsilon (hψ v) (μ v) _).mul ih
  exact (differentiable_const _).mul (hprod Finset.univ)

/-- `sLocalRho ψ μ χ` is complex analytic on `{s : ℂ | 0 < s.re}`. -/
theorem analyticOnNhd_sLocalRho_re_pos
    {ψ : ∀ v : S_f, AddChar (v.1.adicCompletion F) ℂ}
    (hψ : ∀ v : S_f, IsSmoothUnitaryAddChar (ψ v))
    (μ : ∀ v : S_f, Measure (v.1.adicCompletion F))
    [∀ v : S_f, (μ v).IsAddHaarMeasure]
    (χ : SLocalUnitaryChar F S_f) :
    AnalyticOnNhd ℂ (sLocalRho ψ μ χ) {s : ℂ | 0 < s.re} := by
  have hprod : ∀ t : Finset S_f,
      AnalyticOnNhd ℂ (fun s ↦ ∏ v ∈ t, nonArchLocalGamma (ψ v) (μ v) (χ.finiteComponent v) s)
        {s : ℂ | 0 < s.re} := by
    intro t
    induction t using Finset.induction with
    | empty => simpa using analyticOnNhd_const (v := (1 : ℂ)) (s := {s : ℂ | 0 < s.re})
    | @insert v t hv ih =>
      have heq :
          (fun s ↦ ∏ w ∈ insert v t, nonArchLocalGamma (ψ w) (μ w) (χ.finiteComponent w) s) =
          fun s ↦ nonArchLocalGamma (ψ v) (μ v) (χ.finiteComponent v) s *
            ∏ w ∈ t, nonArchLocalGamma (ψ w) (μ w) (χ.finiteComponent w) s :=
        funext fun _ ↦ Finset.prod_insert hv
      rw [heq]
      exact (analyticOnNhd_nonArchLocalGamma_re_pos (hψ v) (μ v) _).mul ih
  exact (analyticOnNhd_archLocalRho_re_pos χ).mul (hprod Finset.univ)

/-- **Unitarity of `sLocalRho` on the critical line `Re s = 1/2`:**
`‖sLocalRho ψ μ χ (1 / 2 + τ * I)‖ = 1` for self-dual non-archimedean Haar measures. -/
theorem norm_sLocalRho_half
    {ψ : ∀ v : S_f, AddChar (v.1.adicCompletion F) ℂ}
    (hψ : ∀ v : S_f, IsSmoothUnitaryAddChar (ψ v))
    {μ : ∀ v : S_f, Measure (v.1.adicCompletion F)}
    (hμ : ∀ v : S_f, IsSelfDualAddHaar (ψ v) (μ v))
    (χ : SLocalUnitaryChar F S_f) (τ : ℝ) :
    ‖sLocalRho ψ μ χ (1 / 2 + (τ : ℂ) * I)‖ = 1 := by
  rw [sLocalRho_def, norm_mul, norm_archLocalRho_half, one_mul, norm_prod]
  exact Finset.prod_eq_one fun v _ ↦ norm_nonArchLocalGamma_critical (hψ v) (hμ v) _ τ

/-- **Functional involution of `sLocalEpsilon`** for self-dual non-archimedean Haar measures:
`sLocalEpsilon ψ μ χ s * sLocalEpsilon ψ μ χ⁻¹ (1 - s) = (χ (-1) : ℂ)`. -/
theorem sLocalEpsilon_mul_inv
    {ψ : ∀ v : S_f, AddChar (v.1.adicCompletion F) ℂ}
    (hψ : ∀ v : S_f, IsSmoothUnitaryAddChar (ψ v))
    {μ : ∀ v : S_f, Measure (v.1.adicCompletion F)}
    (hμ : ∀ v : S_f, IsSelfDualAddHaar (ψ v) (μ v))
    (χ : SLocalUnitaryChar F S_f) (s : ℂ) :
    sLocalEpsilon ψ μ χ s * sLocalEpsilon ψ μ χ⁻¹ (1 - s) = (χ (-1 : SLocalIdele F S_f) : ℂ) := by
  rw [sLocalEpsilon_def, sLocalEpsilon_def]
  have hmul : (archLocalEpsilon χ *
        ∏ v : S_f, nonArchLocalEpsilon (ψ v) (μ v) (χ.finiteComponent v) s) *
      (archLocalEpsilon χ⁻¹ *
        ∏ v : S_f, nonArchLocalEpsilon (ψ v) (μ v) ((χ⁻¹).finiteComponent v) (1 - s)) =
      (archLocalEpsilon χ * archLocalEpsilon χ⁻¹) *
        ((∏ v : S_f, nonArchLocalEpsilon (ψ v) (μ v) (χ.finiteComponent v) s) *
          ∏ v : S_f, nonArchLocalEpsilon (ψ v) (μ v) ((χ⁻¹).finiteComponent v) (1 - s)) := by ring
  rw [hmul, archLocalEpsilon_mul_inv χ, ← Finset.prod_mul_distrib]
  have hfin : (∏ v : S_f, nonArchLocalEpsilon (ψ v) (μ v) (χ.finiteComponent v) s *
        nonArchLocalEpsilon (ψ v) (μ v) ((χ⁻¹).finiteComponent v) (1 - s)) =
      ∏ v : S_f, (χ.finiteComponent v (-1) : ℂ) := by
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [SLocalUnitaryChar.finiteComponent_inv,
      nonArchLocalEpsilon_mul_inv (hψ v) (hμ v) (χ.finiteComponent v) s]
  rw [hfin]
  have hneg1_decomp : (-1 : SLocalIdele F S_f) = (-1, 1) * (1, -1) := by ext <;> simp
  have h2 : (χ (1, -1) : ℂ) = ∏ v : S_f, (χ.finiteComponent v (-1) : ℂ) := by
    have heq_fin : ((1 : (InfiniteAdeleRing F)ˣ), (-1 : ∀ v : S_f, (v.1.adicCompletion F)ˣ)) =
        ∏ v : S_f, ofFinitePlace v (-1) := by
      refine Prod.ext ?_ ?_
      · let proj1 : SLocalIdele F S_f →* (InfiniteAdeleRing F)ˣ := MonoidHom.fst _ _
        change (1 : (InfiniteAdeleRing F)ˣ) = proj1 (∏ v : S_f, ofFinitePlace v (-1))
        rw [map_prod]
        exact (Finset.prod_eq_one fun v _ ↦ ofFinitePlace_apply_fst v (-1)).symm
      · funext v₀
        let projv : SLocalIdele F S_f →* (v₀.1.adicCompletion F)ˣ :=
          (Pi.evalMonoidHom (fun v : S_f ↦ (v.1.adicCompletion F)ˣ) v₀).comp (MonoidHom.snd _ _)
        change (-1 : (v₀.1.adicCompletion F)ˣ) = projv (∏ v : S_f, ofFinitePlace v (-1))
        rw [map_prod, Finset.prod_eq_single v₀
          (fun v _ hv ↦ by
            change (ofFinitePlace v (-1)).2 v₀ = 1
            exact ofFinitePlace_apply_snd_of_ne (Ne.symm hv) (-1))
          (by simp)]
        exact (ofFinitePlace_apply_snd_self v₀ (-1)).symm
    rw [heq_fin, map_prod]
    change Circle.coeHom (∏ v : S_f, χ (ofFinitePlace v (-1))) = _
    rw [map_prod]
    exact Finset.prod_congr rfl fun v _ ↦ by
      change (χ (ofFinitePlace v (-1)) : ℂ) = (χ.finiteComponent v (-1) : ℂ)
      rw [SLocalUnitaryChar.finiteComponent_apply]
  rw [← h2, ← Circle.coe_mul, ← map_mul, ← hneg1_decomp]

/-- **Functional involution of `sLocalRho`** on `0 < Re s < 1`:
`sLocalRho ψ μ χ s * sLocalRho ψ μ χ⁻¹ (1 - s) = (χ (-1) : ℂ)`. -/
theorem sLocalRho_mul_one_sub
    {ψ : ∀ v : S_f, AddChar (v.1.adicCompletion F) ℂ}
    (hψ : ∀ v : S_f, IsSmoothUnitaryAddChar (ψ v))
    {μ : ∀ v : S_f, Measure (v.1.adicCompletion F)}
    (hμ : ∀ v : S_f, IsSelfDualAddHaar (ψ v) (μ v))
    (χ : SLocalUnitaryChar F S_f) {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    sLocalRho ψ μ χ s * sLocalRho ψ μ χ⁻¹ (1 - s) = (χ (-1 : SLocalIdele F S_f) : ℂ) := by
  have hs₁' : 0 < (1 - s).re := by simp [Complex.sub_re]; linarith
  have he1 := sLocalEulerFactor_ne_zero_of_re_pos χ hs₀
  have he2 := sLocalEulerFactor_ne_zero_of_re_pos χ⁻¹ hs₁'
  rw [sLocalRho_eq_epsilon_mul_euler_div, sLocalRho_eq_epsilon_mul_euler_div, inv_inv,
    sub_sub_cancel]
  calc (sLocalEpsilon ψ μ χ s * sLocalEulerFactor χ s / sLocalEulerFactor χ⁻¹ (1 - s)) *
        (sLocalEpsilon ψ μ χ⁻¹ (1 - s) * sLocalEulerFactor χ⁻¹ (1 - s) / sLocalEulerFactor χ s)
      = (sLocalEpsilon ψ μ χ s * sLocalEpsilon ψ μ χ⁻¹ (1 - s)) *
          ((sLocalEulerFactor χ s * sLocalEulerFactor χ⁻¹ (1 - s)) /
            (sLocalEulerFactor χ⁻¹ (1 - s) * sLocalEulerFactor χ s)) := by ring
    _ = (χ (-1 : SLocalIdele F S_f) : ℂ) := by
        rw [mul_comm (sLocalEulerFactor χ⁻¹ (1 - s)) (sLocalEulerFactor χ s),
          div_self (mul_ne_zero he1 he2), mul_one, sLocalEpsilon_mul_inv hψ hμ χ s]

private lemma exists_strip_iteratedDeriv_finset_prod_nonArchLocalGamma
    {ψ : ∀ v : S_f, AddChar (v.1.adicCompletion F) ℂ}
    (hψ : ∀ v : S_f, IsSmoothUnitaryAddChar (ψ v))
    (μ : ∀ v : S_f, Measure (v.1.adicCompletion F))
    [∀ v : S_f, (μ v).IsAddHaarMeasure]
    (χ : SLocalUnitaryChar F S_f) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∀ (t : Finset S_f) (k : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖iteratedDeriv k
        (fun z ↦ ∏ v ∈ t, nonArchLocalGamma (ψ v) (μ v) (χ.finiteComponent v) z) s‖ ≤ C := by
  intro t
  induction t using Finset.induction with
  | empty =>
    intro k
    refine ⟨1, zero_le_one, fun s _ _ ↦ ?_⟩
    have heq : (fun z : ℂ ↦ ∏ v ∈ (∅ : Finset S_f),
        nonArchLocalGamma (ψ v) (μ v) (χ.finiteComponent v) z) = fun _ ↦ 1 := by simp
    rw [heq]
    cases k with
    | zero => simp
    | succ k => simp [iteratedDeriv_succ']
  | @insert v t hv ih =>
    intro k
    have heq : (fun z : ℂ ↦ ∏ w ∈ insert v t,
          nonArchLocalGamma (ψ w) (μ w) (χ.finiteComponent w) z) =
        fun z ↦ nonArchLocalGamma (ψ v) (μ v) (χ.finiteComponent v) z *
          ∏ w ∈ t, nonArchLocalGamma (ψ w) (μ w) (χ.finiteComponent w) z :=
      funext fun _ ↦ Finset.prod_insert hv
    rw [heq]
    have han_t : AnalyticOnNhd ℂ
        (fun z ↦ ∏ w ∈ t, nonArchLocalGamma (ψ w) (μ w) (χ.finiteComponent w) z)
        {z : ℂ | 0 < z.re} := by
      clear ih hv k heq
      induction t using Finset.induction with
      | empty => simpa using analyticOnNhd_const (v := (1 : ℂ)) (s := {z : ℂ | 0 < z.re})
      | @insert w t hw iht =>
        have heq' : (fun z : ℂ ↦ ∏ u ∈ insert w t,
              nonArchLocalGamma (ψ u) (μ u) (χ.finiteComponent u) z) =
            fun z ↦ nonArchLocalGamma (ψ w) (μ w) (χ.finiteComponent w) z *
              ∏ u ∈ t, nonArchLocalGamma (ψ u) (μ u) (χ.finiteComponent u) z :=
          funext fun _ ↦ Finset.prod_insert hw
        rw [heq']
        exact (analyticOnNhd_nonArchLocalGamma_re_pos (hψ w) (μ w) _).mul iht
    exact exists_strip_iteratedDeriv_mul_bound (U := {z : ℂ | 0 < z.re})
      (fun _ hsa _ ↦ ha.trans_le hsa)
      (analyticOnNhd_nonArchLocalGamma_re_pos (hψ v) (μ v) _)
      han_t
      (fun j ↦ exists_strip_iteratedDeriv_nonArchLocalGamma_bound (hψ v) (μ v) _ ha hab j)
      ih k

/-- **Vertical derivative asymptotics of `sLocalRho`:** for every fixed `σ > 0` and derivative
order `k : ℕ`, there exists `C > 0` such that for all `|τ| ≥ 2`,
`‖iteratedDeriv k (sLocalRho ψ μ χ) (σ + τ * I)‖ ≤`
`C * |τ| ^ ([F : ℚ] * (σ - 1 / 2)) * (log |τ|) ^ k`. -/
theorem exists_vertical_iteratedDeriv_sLocalRho_bound
    {ψ : ∀ v : S_f, AddChar (v.1.adicCompletion F) ℂ}
    (hψ : ∀ v : S_f, IsSmoothUnitaryAddChar (ψ v))
    (μ : ∀ v : S_f, Measure (v.1.adicCompletion F))
    [∀ v : S_f, (μ v).IsAddHaarMeasure]
    (χ : SLocalUnitaryChar F S_f) {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv k (sLocalRho ψ μ χ) ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
        C * |τ| ^ ((Module.finrank ℚ F : ℝ) * (σ - 1 / 2)) * (Real.log |τ|) ^ k := by
  choose C_A hC_A_pos hC_A using fun j : ℕ ↦
    exists_vertical_iteratedDeriv_archLocalRho_bound χ hσ j
  choose C_F hC_F_nn hC_F using fun j : ℕ ↦
    exists_strip_iteratedDeriv_finset_prod_nonArchLocalGamma hψ μ χ hσ le_rfl Finset.univ j
  set p : ℝ := (Module.finrank ℚ F : ℝ) * (σ - 1 / 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set B : ℝ := 1 + ∑ j ∈ Finset.range (k + 1),
    (k.choose j : ℝ) * C_A j * C_F (k - j) / (Real.log 2) ^ (k - j)
  have hB_pos : 0 < B := by
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * C_A j * C_F (k - j) / (Real.log 2) ^ (k - j) :=
      Finset.sum_nonneg fun j _ ↦ by
        have := (hC_A_pos j).le
        have := hC_F_nn (k - j)
        positivity
    linarith
  refine ⟨B, hB_pos, fun τ hτ ↦ ?_⟩
  set s : ℂ := (σ : ℂ) + (τ : ℂ) * I
  have hs_re : s.re = σ := by simp [s]
  have hs_pos : 0 < s.re := hs_re ▸ hσ
  let gA : ℂ → ℂ := archLocalRho χ
  let gF : ℂ → ℂ := fun z ↦ ∏ v : S_f, nonArchLocalGamma (ψ v) (μ v) (χ.finiteComponent v) z
  have hgA_cont : ContDiffAt ℂ k gA s :=
    ((analyticOnNhd_archLocalRho_re_pos χ) s hs_pos).contDiffAt.of_le le_top
  have hgF_cont : ContDiffAt ℂ k gF s := by
    have hanF : AnalyticOnNhd ℂ gF {z : ℂ | 0 < z.re} := by
      change AnalyticOnNhd ℂ
        (fun z ↦ ∏ v ∈ (Finset.univ : Finset S_f),
          nonArchLocalGamma (ψ v) (μ v) (χ.finiteComponent v) z) {z : ℂ | 0 < z.re}
      induction (Finset.univ : Finset S_f) using Finset.induction with
      | empty => simpa using analyticOnNhd_const (v := (1 : ℂ)) (s := {z : ℂ | 0 < z.re})
      | @insert v t hv iht =>
        have heq : (fun z ↦ ∏ w ∈ insert v t,
              nonArchLocalGamma (ψ w) (μ w) (χ.finiteComponent w) z) =
            fun z ↦ nonArchLocalGamma (ψ v) (μ v) (χ.finiteComponent v) z *
              ∏ w ∈ t, nonArchLocalGamma (ψ w) (μ w) (χ.finiteComponent w) z :=
          funext fun _ ↦ Finset.prod_insert hv
        rw [heq]
        exact (analyticOnNhd_nonArchLocalGamma_re_pos (hψ v) (μ v) _).mul iht
    exact (hanF s hs_pos).contDiffAt.of_le le_top
  have hfun : sLocalRho ψ μ χ = gA * gF := funext fun z ↦ sLocalRho_def ψ μ χ z
  rw [hfun, iteratedDeriv_mul hgA_cont hgF_cont]
  have hlog_ge : Real.log 2 ≤ Real.log |τ| := Real.log_le_log zero_lt_two hτ
  have hlog_pos : 0 < Real.log |τ| := hlog2_pos.trans_le hlog_ge
  have hrpow_pos : 0 < |τ| ^ p := Real.rpow_pos_of_pos (by linarith) p
  calc ‖∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℂ) * iteratedDeriv j gA s * iteratedDeriv (k - j) gF s‖
      ≤ ∑ j ∈ Finset.range (k + 1),
          ‖(k.choose j : ℂ) * iteratedDeriv j gA s * iteratedDeriv (k - j) gF s‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℝ) * C_A j * C_F (k - j) / (Real.log 2) ^ (k - j)) *
            (|τ| ^ p * (Real.log |τ|) ^ k) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        have h1 := hC_A j τ hτ
        have h2 := hC_F (k - j) s (hs_re ▸ le_rfl) (hs_re ▸ le_rfl)
        have hpow_le : (Real.log 2) ^ (k - j) ≤ (Real.log |τ|) ^ (k - j) :=
          pow_le_pow_left₀ hlog2_pos.le hlog_ge (k - j)
        have hdiv_le : 1 ≤ (Real.log |τ|) ^ (k - j) / (Real.log 2) ^ (k - j) :=
          (one_le_div (pow_pos hlog2_pos (k - j))).mpr hpow_le
        have hlog_split : (Real.log |τ|) ^ j * (Real.log |τ|) ^ (k - j) = (Real.log |τ|) ^ k := by
          rw [← pow_add, Nat.add_sub_cancel' hjk]
        calc (k.choose j : ℝ) * ‖iteratedDeriv j gA s‖ * ‖iteratedDeriv (k - j) gF s‖
            ≤ (k.choose j : ℝ) * (C_A j * |τ| ^ p * (Real.log |τ|) ^ j) * C_F (k - j) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
                (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
                  (mul_nonneg (mul_nonneg (hC_A_pos j).le hrpow_pos.le)
                    (pow_nonneg hlog_pos.le j)))
          _ = ((k.choose j : ℝ) * C_A j * C_F (k - j)) * (|τ| ^ p * (Real.log |τ|) ^ j) * 1 := by
              ring
          _ ≤ ((k.choose j : ℝ) * C_A j * C_F (k - j)) * (|τ| ^ p * (Real.log |τ|) ^ j) *
                ((Real.log |τ|) ^ (k - j) / (Real.log 2) ^ (k - j)) := by
              have hnn1 : 0 ≤ (k.choose j : ℝ) * C_A j * C_F (k - j) :=
                mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC_A_pos j).le) (hC_F_nn (k - j))
              have hnn2 : 0 ≤ |τ| ^ p * (Real.log |τ|) ^ j :=
                mul_nonneg hrpow_pos.le (pow_nonneg hlog_pos.le j)
              exact mul_le_mul_of_nonneg_left hdiv_le (mul_nonneg hnn1 hnn2)
          _ = ((k.choose j : ℝ) * C_A j * C_F (k - j) / (Real.log 2) ^ (k - j)) *
                (|τ| ^ p * ((Real.log |τ|) ^ j * (Real.log |τ|) ^ (k - j))) := by ring
          _ = ((k.choose j : ℝ) * C_A j * C_F (k - j) / (Real.log 2) ^ (k - j)) *
                (|τ| ^ p * (Real.log |τ|) ^ k) := by rw [hlog_split]
    _ = (∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * C_A j * C_F (k - j) / (Real.log 2) ^ (k - j)) *
          (|τ| ^ p * (Real.log |τ|) ^ k) := by rw [← Finset.sum_mul]
    _ ≤ B * |τ| ^ p * (Real.log |τ|) ^ k := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hrpow_pos.le (pow_nonneg hlog_pos.le k))
        dsimp only [B]
        linarith

/-- **Critical-line specialization (`Re s = 1/2`):** for every `k : ℕ`, there exists `C > 0` such
that for all `|τ| ≥ 2`,
`‖iteratedDeriv k (sLocalRho ψ μ χ) (1 / 2 + τ * I)‖ ≤ C * (log |τ|) ^ k`. -/
theorem exists_critical_iteratedDeriv_sLocalRho_bound
    {ψ : ∀ v : S_f, AddChar (v.1.adicCompletion F) ℂ}
    (hψ : ∀ v : S_f, IsSmoothUnitaryAddChar (ψ v))
    (μ : ∀ v : S_f, Measure (v.1.adicCompletion F))
    [∀ v : S_f, (μ v).IsAddHaarMeasure]
    (χ : SLocalUnitaryChar F S_f) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv k (sLocalRho ψ μ χ) (1 / 2 + (τ : ℂ) * I)‖ ≤ C * (Real.log |τ|) ^ k := by
  obtain ⟨C, hC_pos, hC⟩ := exists_vertical_iteratedDeriv_sLocalRho_bound hψ μ χ
    (σ := (1 / 2 : ℝ)) (by norm_num) k
  refine ⟨C, hC_pos, fun τ hτ ↦ ?_⟩
  have h := hC τ hτ
  rw [show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by push_cast; rfl,
    show (Module.finrank ℚ F : ℝ) * (1 / 2 - 1 / 2) = 0 by ring, Real.rpow_zero, mul_one] at h
  exact h

end AnalyticAndBounds

end SLocalRho

end IdelicZeta

end
