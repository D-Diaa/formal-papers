/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.UnitaryHeckeWeight
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic

import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence

/-!
# Dirichlet series, Euler product, and finite-part L-function of a Hecke character

For an arbitrary (not necessarily unitary) Hecke character `χ : HeckeCharacter K` of a number
field `K`, with idelic shift `χ.shift : ℝ` satisfying `‖χ(c)‖ = ‖c‖ ^ χ.shift`, this file develops
the analytic theory of the finite-part Hecke L-function on its half-plane of absolute convergence
`Re s > 1 - χ.shift`:

1. **Shift reduction of ideal weights and Dirichlet series**: twisting `χ` by
   `HeckeCharacter.normPow K z` multiplies `heckeMultiplicativeWeight χ` by `N(I) ^ (-z)`
   (`heckeMultiplicativeWeight_mul_normPow`) and translates the regrouped `LSeries` by `z`
   (`LSeries_heckeMultiplicativeWeight_mul_normPow`). Writing
   `χ = χ.unitaryPart * normPow K χ.shift` reduces `χ` to its unitary part
   (`heckeMultiplicativeWeight_eq_unitaryPart`, `LSeries_heckeMultiplicativeWeight_eq_unitaryPart`).
2. **Canonical finite-part Hecke L-function**: `heckeFiniteL χ` is the canonical meromorphic
   continuation (`TauCeti.meromorphicContinuation`) from `Re s > 1 - χ.shift` of the norm-regrouped
   `LSeries` of `heckeMultiplicativeWeight χ`. It is in meromorphic normal form on `ℂ`, analytic on
   `Re s > 1 - χ.shift`, satisfies the shift law
   `heckeFiniteL (χ * normPow K z) s = heckeFiniteL χ (s + z)` unconditionally, and reduces to
   `dedekindZetaC K` for `χ = 1`.
3. **Absolute convergence, Euler product, and uniform convergence**: on `Re s > 1 - χ.shift`, the
   ideal-indexed Dirichlet series converges absolutely to `LSeries`, equals the unrestricted Euler
   product `∏' P, (1 - χ(P) N(P) ^ (-s))⁻¹`, and does not vanish. On every closed right half-plane
   `Re s ≥ 1 - χ.shift + ε` (`ε > 0`), both the Dirichlet series (together with its series of norms)
   and the finite Euler products converge uniformly to the L-series, and the L-series is uniformly
   bounded by `∑' I, N(I) ^ (-(1 + ε))`.

## Main definitions

* `LFunctions.heckeFiniteL`: the canonical meromorphic continuation of the finite-part
  Hecke L-series from `Re s > 1 - χ.shift`.

## Main results

* `LFunctions.heckeMultiplicativeWeight_mul_normPow`,
  `LFunctions.heckeMultiplicativeWeight_eq_unitaryPart`,
  `LFunctions.norm_heckeMultiplicativeWeight_le`: shift reduction and modulus bound for
  `heckeMultiplicativeWeight χ`.
* `LFunctions.LSeries_heckeMultiplicativeWeight_mul_normPow`,
  `LFunctions.LSeries_heckeMultiplicativeWeight_eq_unitaryPart`: shift law for the
  Dirichlet series.
* `LFunctions.heckeFiniteL_mul_normPow`,
  `LFunctions.heckeFiniteL_eq_unitaryPart`,
  `LFunctions.heckeFiniteL_one`: shift law, unitary reduction, and trivial-character
  specialization of `heckeFiniteL`.
* `LFunctions.summable_idealTerm_heckeMultiplicativeWeight`,
  `LFunctions.LSeries_heckeMultiplicativeWeight_eq_tsum`,
  `LFunctions.hasProd_eulerFactor_heckeMultiplicativeWeight`,
  `LFunctions.LSeries_heckeMultiplicativeWeight_ne_zero`: absolute convergence, Euler
  product, and nonvanishing on `Re s > 1 - χ.shift`.
* `LFunctions.tendstoUniformlyOn_dirichletSeries_heckeMultiplicativeWeight`,
  `LFunctions.tendstoUniformlyOn_eulerProduct_heckeMultiplicativeWeight`,
  `LFunctions.norm_LSeries_heckeMultiplicativeWeight_le`: uniform convergence of the
  Dirichlet series and Euler product and uniform boundedness on `Re s ≥ 1 - χ.shift + ε`.
-/

public noncomputable section

namespace LFunctions

open Complex Filter IsDedekindDomain Metric NumberField Set
  TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter TauCeti.LFunctions
open scoped BigOperators NumberField Topology nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Hecke multiplicative weight and shift reduction -/

/-- The completely multiplicative ideal weight of `χ` vanishes at every height-one prime dividing
`χ.finiteConductor`. -/
theorem heckeMultiplicativeWeight_apply_of_dvd_finiteConductor (χ : HeckeCharacter K)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v.asIdeal ∣ χ.finiteConductor) :
    heckeMultiplicativeWeight χ v.asIdeal = 0 := by
  refine heckeMultiplicativeWeight_apply_of_not_isCoprimeTo χ fun hcop ↦ ?_
  exact (Modulus.isCoprimeTo_iff.mp hcop).2 v ((Modulus.mem_support_iff _ v).mpr hv) dvd_rfl

/-- Twisting a Hecke character by `normPow K z` applies `MultiplicativeIdealWeight.normTwist z`
to its completely multiplicative ideal weight. -/
theorem heckeMultiplicativeWeight_mul_normPow_eq_normTwist (χ : HeckeCharacter K) (z : ℂ) :
    heckeMultiplicativeWeight (χ * HeckeCharacter.normPow K z) =
      MultiplicativeIdealWeight.normTwist z (heckeMultiplicativeWeight χ) := by
  refine MultiplicativeIdealWeight.ext_heightOneSpectrum fun v ↦ ?_
  rw [MultiplicativeIdealWeight.normTwist_apply]
  by_cases hv : v.asIdeal ∣ χ.finiteConductor
  · have hv' : v.asIdeal ∣ (χ * HeckeCharacter.normPow K z).finiteConductor := by
      rwa [finiteConductor_mul_normPow]
    rw [heckeMultiplicativeWeight_apply_of_dvd_finiteConductor _ hv',
      heckeMultiplicativeWeight_apply_of_dvd_finiteConductor _ hv, zero_mul]
  · have hv' : ¬ v.asIdeal ∣ (χ * HeckeCharacter.normPow K z).finiteConductor := by
      rwa [finiteConductor_mul_normPow]
    obtain ⟨u, hu⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
    have hu' := v.isUniformizer_iff_valued_eq_exp_neg_one.mp hu
    rw [heckeMultiplicativeWeight_apply_prime _ hv' u hu',
      heckeMultiplicativeWeight_apply_prime _ hv u hu',
      HeckeCharacter.finiteComponent_mul, ContinuousMonoidHom.mul_apply, Units.val_mul]
    congr 1
    have harg : (v.asIdeal.absNorm : ℂ).arg ≠ Real.pi := by
      rw [Complex.natCast_arg]
      exact Real.pi_ne_zero.symm
    rw [HeckeCharacter.finiteComponent_apply, HeckeCharacter.normPow_apply,
      IdeleClassGroup.ofAdicCompletion_apply, ideleClassNorm_mk,
      coe_ideleNorm_ofAdicCompletion_of_valued_eq_exp_neg_one v hu']
    simp [Complex.inv_cpow _ _ harg, Complex.cpow_neg]

/-- The trivial Hecke character has the trivial multiplicative ideal weight. -/
@[simp]
theorem heckeMultiplicativeWeight_one :
    heckeMultiplicativeWeight (1 : HeckeCharacter K) = 1 := by
  simpa [val_unitaryHeckeWeight] using congrArg Subtype.val (unitaryHeckeWeight_one (K := K))

/-- Pointwise shift formula for `heckeMultiplicativeWeight` under twisting by `normPow K z`. -/
theorem heckeMultiplicativeWeight_mul_normPow (χ : HeckeCharacter K) (z : ℂ)
    (I : (Ideal (𝓞 K))⁰) :
    heckeMultiplicativeWeight (χ * HeckeCharacter.normPow K z) (I : Ideal (𝓞 K)) =
      heckeMultiplicativeWeight χ (I : Ideal (𝓞 K)) *
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-z) := by
  rw [heckeMultiplicativeWeight_mul_normPow_eq_normTwist,
    MultiplicativeIdealWeight.normTwist_apply]

/-- Decomposition of `heckeMultiplicativeWeight χ` into the unitary weight of `χ.unitaryPart`
and the real power `N(I) ^ (-χ.shift)`. -/
theorem heckeMultiplicativeWeight_eq_unitaryPart (χ : HeckeCharacter K) (I : (Ideal (𝓞 K))⁰) :
    heckeMultiplicativeWeight χ (I : Ideal (𝓞 K)) =
      (unitaryHeckeWeight χ.unitaryPart χ.shift_unitaryPart).1 (I : Ideal (𝓞 K)) *
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(χ.shift : ℂ)) := by
  conv_lhs => rw [← χ.unitaryPart_mul_normPow_shift]
  rw [heckeMultiplicativeWeight_mul_normPow, val_unitaryHeckeWeight]

/-- Upper bound on the modulus of `heckeMultiplicativeWeight χ` on every nonzero integral ideal. -/
theorem norm_heckeMultiplicativeWeight_le (χ : HeckeCharacter K) (I : (Ideal (𝓞 K))⁰) :
    ‖heckeMultiplicativeWeight χ (I : Ideal (𝓞 K))‖ ≤
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-χ.shift) := by
  rw [heckeMultiplicativeWeight_eq_unitaryPart, norm_mul,
    Complex.norm_natCast_cpow_of_pos (Ideal.absNorm_pos_of_nonZeroDivisors I),
    Complex.neg_re, Complex.ofReal_re]
  calc
    ‖(unitaryHeckeWeight χ.unitaryPart χ.shift_unitaryPart).1 (I : Ideal (𝓞 K))‖ *
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-χ.shift)
      ≤ 1 * (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-χ.shift) := by
        gcongr
        exact (unitaryHeckeWeight χ.unitaryPart χ.shift_unitaryPart).norm_le_one _
    _ = (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-χ.shift) := one_mul _

/-- Twisting `χ` by `normPow K z` shifts the argument of each ideal Dirichlet term by `z`. -/
theorem idealTerm_heckeMultiplicativeWeight_mul_normPow (χ : HeckeCharacter K) (z s : ℂ)
    (I : (Ideal (𝓞 K))⁰) :
    idealTerm K
        (heckeMultiplicativeWeight (χ * HeckeCharacter.normPow K z)).toIdealArithmeticFunction s I =
      idealTerm K (heckeMultiplicativeWeight χ).toIdealArithmeticFunction (s + z) I := by
  have hN : (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_of_nonZeroDivisors I)
  rw [idealTerm_def, idealTerm_def, MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
    MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
    heckeMultiplicativeWeight_mul_normPow, Complex.cpow_add _ _ hN, Complex.cpow_neg]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Twisting `χ` by `normPow K z` translates its regrouped Dirichlet `LSeries` by `z`. -/
theorem LSeries_heckeMultiplicativeWeight_mul_normPow (χ : HeckeCharacter K) (z s : ℂ) :
    LSeries (normCoeff K
        (heckeMultiplicativeWeight (χ * HeckeCharacter.normPow K z)).toIdealArithmeticFunction) s =
      LSeries (normCoeff K (heckeMultiplicativeWeight χ).toIdealArithmeticFunction) (s + z) := by
  have hcoeff : ⇑(normCoeff K
      (heckeMultiplicativeWeight (χ * HeckeCharacter.normPow K z)).toIdealArithmeticFunction) =
      fun n : ℕ ↦ normCoeff K (heckeMultiplicativeWeight χ).toIdealArithmeticFunction n *
        (n : ℂ) ^ (-z) := by
    funext n
    rw [heckeMultiplicativeWeight_mul_normPow_eq_normTwist,
      MultiplicativeIdealWeight.normCoeff_normTwist]
  rw [hcoeff, TauCeti.LSeries.LSeries_mul_natCast_cpow_neg]

/-- Reduction of the Dirichlet `LSeries` of `χ` to that of its unitary part shifted by `χ.shift`. -/
theorem LSeries_heckeMultiplicativeWeight_eq_unitaryPart (χ : HeckeCharacter K) (s : ℂ) :
    LSeries (normCoeff K (heckeMultiplicativeWeight χ).toIdealArithmeticFunction) s =
      LSeries (normCoeff K
        (unitaryHeckeWeight χ.unitaryPart χ.shift_unitaryPart).toIdealArithmeticFunction)
        (s + (χ.shift : ℂ)) := by
  conv_lhs => rw [← χ.unitaryPart_mul_normPow_shift]
  rw [LSeries_heckeMultiplicativeWeight_mul_normPow,
    UnitaryIdealWeight.toIdealArithmeticFunction_eq_val, val_unitaryHeckeWeight]

/-- The Dirichlet `LSeries` of `heckeMultiplicativeWeight χ` is analytic on `Re s > 1 - χ.shift`. -/
theorem analyticOnNhd_LSeries_heckeMultiplicativeWeight (χ : HeckeCharacter K) :
    AnalyticOnNhd ℂ
      (LSeries (normCoeff K (heckeMultiplicativeWeight χ).toIdealArithmeticFunction))
      {s : ℂ | 1 - χ.shift < s.re} := by
  have heq : LSeries (normCoeff K (heckeMultiplicativeWeight χ).toIdealArithmeticFunction) =
      fun s ↦ LSeries (normCoeff K
        (unitaryHeckeWeight χ.unitaryPart χ.shift_unitaryPart).toIdealArithmeticFunction)
        (s + (χ.shift : ℂ)) :=
    funext (LSeries_heckeMultiplicativeWeight_eq_unitaryPart χ)
  rw [heq]
  refine (analyticOnNhd_LSeries_of_unitary
      (unitaryHeckeWeight χ.unitaryPart χ.shift_unitaryPart)).comp
    (analyticOnNhd_id.add analyticOnNhd_const) fun s hs ↦ ?_
  simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re] at hs ⊢
  linarith

/-! ### 2. Canonical finite-part Hecke L-function -/

/-- Translation preserves meromorphic normal form at a point. -/
private theorem meromorphicNFAt_comp_add_right {g : ℂ → ℂ} {x z : ℂ}
    (hg : MeromorphicNFAt g (x + z)) :
    MeromorphicNFAt (fun w ↦ g (w + z)) x := by
  have ht : Tendsto (fun w : ℂ ↦ w + z) (𝓝 x) (𝓝 (x + z)) :=
    (continuous_add_const z).continuousAt.tendsto
  have hadd : AnalyticAt ℂ (fun w : ℂ ↦ w + z) x := analyticAt_id.add analyticAt_const
  rcases hg with h0 | ⟨n, h, hh_an, hh_ne, h_eq⟩
  · exact Or.inl (h0.comp_tendsto ht)
  · refine Or.inr ⟨n, fun w ↦ h (w + z), hh_an.comp (f := fun w ↦ w + z) hadd, hh_ne, ?_⟩
    filter_upwards [h_eq.comp_tendsto ht] with w hw
    simpa [add_sub_add_right_eq_sub] using hw

/-- Translation preserves global meromorphic normal form on `ℂ`. -/
private theorem meromorphicNFOn_comp_add_right {g : ℂ → ℂ} (hg : MeromorphicNFOn g Set.univ)
    (z : ℂ) : MeromorphicNFOn (fun w ↦ g (w + z)) Set.univ :=
  fun x _ ↦ meromorphicNFAt_comp_add_right (hg (Set.mem_univ (x + z)))

/-- Canonical meromorphic continuation commutes unconditionally with horizontal and vertical
translation of the argument. -/
private theorem meromorphicContinuation_comp_add_right (σ : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    TauCeti.meromorphicContinuation (σ - z.re) (fun s ↦ f (s + z)) =
      fun s ↦ TauCeti.meromorphicContinuation σ f (s + z) := by
  by_cases h : ∃ g : ℂ → ℂ, MeromorphicNFOn g Set.univ ∧ Set.EqOn g f {s | σ < s.re}
  · refine TauCeti.meromorphicContinuation_eq
      (meromorphicNFOn_comp_add_right (TauCeti.meromorphicNFOn_meromorphicContinuation σ f) z) ?_
    intro s hs
    have hs' : σ < (s + z).re := by
      simp only [Set.mem_ofPred_eq, Complex.add_re] at hs ⊢
      linarith
    exact TauCeti.meromorphicContinuation_eqOn h hs'
  · have h' : ¬ ∃ g : ℂ → ℂ, MeromorphicNFOn g Set.univ ∧
        Set.EqOn g (fun s ↦ f (s + z)) {s | σ - z.re < s.re} := by
      rintro ⟨g, hg, hgf⟩
      refine h ⟨fun s ↦ g (s + (-z)), meromorphicNFOn_comp_add_right hg (-z), fun s hs ↦ ?_⟩
      have hs' : σ - z.re < (s + (-z)).re := by
        simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.neg_re] at hs ⊢
        linarith
      simpa using hgf hs'
    rw [TauCeti.meromorphicContinuation_of_not_exists h,
      TauCeti.meromorphicContinuation_of_not_exists h']
    rfl

/-- **The canonical finite-part Hecke L-function** of a Hecke character `χ`: the canonical
meromorphic continuation (`TauCeti.meromorphicContinuation`) from `Re s > 1 - χ.shift` of its
norm-regrouped Dirichlet `LSeries`. -/
def heckeFiniteL (χ : HeckeCharacter K) : ℂ → ℂ :=
  TauCeti.meromorphicContinuation (1 - χ.shift)
    (LSeries (normCoeff K (heckeMultiplicativeWeight χ).toIdealArithmeticFunction))

/-- The defining equation of `heckeFiniteL`. -/
theorem heckeFiniteL_def (χ : HeckeCharacter K) :
    heckeFiniteL χ = TauCeti.meromorphicContinuation (1 - χ.shift)
      (LSeries (normCoeff K (heckeMultiplicativeWeight χ).toIdealArithmeticFunction)) := (rfl)

/-- The canonical finite-part Hecke L-function is in meromorphic normal form on `ℂ`. -/
theorem meromorphicNFOn_heckeFiniteL (χ : HeckeCharacter K) :
    MeromorphicNFOn (heckeFiniteL χ) Set.univ :=
  TauCeti.meromorphicNFOn_meromorphicContinuation _ _

/-- The canonical finite-part Hecke L-function is analytic on `Re s > 1 - χ.shift`. -/
theorem analyticOnNhd_heckeFiniteL_of_lt_re (χ : HeckeCharacter K) :
    AnalyticOnNhd ℂ (heckeFiniteL χ) {s : ℂ | 1 - χ.shift < s.re} :=
  TauCeti.analyticOnNhd_meromorphicContinuation
    (analyticOnNhd_LSeries_heckeMultiplicativeWeight χ)

/-- Twisting `χ` by `normPow K z` translates `heckeFiniteL χ` by `z` at every `s : ℂ`. -/
theorem heckeFiniteL_mul_normPow (χ : HeckeCharacter K) (z s : ℂ) :
    heckeFiniteL (χ * HeckeCharacter.normPow K z) s = heckeFiniteL χ (s + z) := by
  have hshift : 1 - (χ * HeckeCharacter.normPow K z).shift = (1 - χ.shift) - z.re := by
    rw [HeckeCharacter.shift_mul, HeckeCharacter.shift_normPow]
    ring
  have hfun : LSeries (normCoeff K
      (heckeMultiplicativeWeight (χ * HeckeCharacter.normPow K z)).toIdealArithmeticFunction) =
      fun w ↦ LSeries (normCoeff K (heckeMultiplicativeWeight χ).toIdealArithmeticFunction)
        (w + z) :=
    funext (LSeries_heckeMultiplicativeWeight_mul_normPow χ z)
  have hEq : heckeFiniteL (χ * HeckeCharacter.normPow K z) = fun w ↦ heckeFiniteL χ (w + z) := by
    rw [heckeFiniteL_def, hshift, hfun, meromorphicContinuation_comp_add_right]
    rfl
  exact congrFun hEq s

/-- Reduction of `heckeFiniteL χ` to `heckeFiniteL χ.unitaryPart` shifted by `χ.shift`. -/
theorem heckeFiniteL_eq_unitaryPart (χ : HeckeCharacter K) (s : ℂ) :
    heckeFiniteL χ s = heckeFiniteL χ.unitaryPart (s + (χ.shift : ℂ)) := by
  conv_lhs => rw [← χ.unitaryPart_mul_normPow_shift]
  exact heckeFiniteL_mul_normPow χ.unitaryPart (χ.shift : ℂ) s

/-- The canonical finite-part Hecke L-function of the trivial character is the continued
Dedekind zeta function `dedekindZetaC K`. -/
theorem heckeFiniteL_one :
    heckeFiniteL (1 : HeckeCharacter K) = dedekindZetaC K := by
  have hfun : LSeries (normCoeff K
      (heckeMultiplicativeWeight (1 : HeckeCharacter K)).toIdealArithmeticFunction) =
      NumberField.dedekindZeta K := by
    funext s
    rw [heckeMultiplicativeWeight_one, MultiplicativeIdealWeight.toIdealArithmeticFunction_one,
      ← dedekindZeta_eq_LSeries_normCoeff_one]
  rw [heckeFiniteL_def, dedekindZetaC_def, HeckeCharacter.shift_one, sub_zero, hfun]

/-! ### 3. Absolute convergence, Euler product, and uniform convergence -/

/-- On `Re s ≥ 1 - χ.shift + ε`, every ideal term of `heckeMultiplicativeWeight χ` is uniformly
bounded in modulus by `N(I) ^ (-(1 + ε))`. -/
private theorem norm_heckeMultiplicativeWeight_div_le (χ : HeckeCharacter K) {ε : ℝ} {s : ℂ}
    (hs : 1 - χ.shift + ε ≤ s.re) (I : (Ideal (𝓞 K))⁰) :
    ‖heckeMultiplicativeWeight χ (I : Ideal (𝓞 K)) /
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s‖ ≤
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-(1 + ε)) := by
  have hNpos : 0 < Ideal.absNorm (I : Ideal (𝓞 K)) := Ideal.absNorm_pos_of_nonZeroDivisors I
  have hN1 : (1 : ℝ) ≤ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) := by exact_mod_cast hNpos
  have hN0 : (0 : ℝ) < (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) := by exact_mod_cast hNpos
  rw [norm_div, Complex.norm_natCast_cpow_of_pos hNpos]
  calc
    ‖heckeMultiplicativeWeight χ (I : Ideal (𝓞 K))‖ /
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ s.re
      ≤ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-χ.shift) /
          (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ s.re := by
        gcongr
        exact norm_heckeMultiplicativeWeight_le χ I
    _ = (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-χ.shift - s.re) :=
        (Real.rpow_sub hN0 _ _).symm
    _ ≤ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-(1 + ε)) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)

/-- The ideal-indexed Dirichlet series of `heckeMultiplicativeWeight χ` converges absolutely
on `Re s > 1 - χ.shift`. -/
theorem summable_idealTerm_heckeMultiplicativeWeight (χ : HeckeCharacter K) {s : ℂ}
    (hs : 1 - χ.shift < s.re) :
    Summable (idealTerm K (heckeMultiplicativeWeight χ).toIdealArithmeticFunction s) := by
  have hfun : idealTerm K (heckeMultiplicativeWeight χ).toIdealArithmeticFunction s =
      idealTerm K
        (unitaryHeckeWeight χ.unitaryPart χ.shift_unitaryPart).toIdealArithmeticFunction
        (s + (χ.shift : ℂ)) := by
    funext I
    conv_lhs => rw [← χ.unitaryPart_mul_normPow_shift]
    rw [idealTerm_heckeMultiplicativeWeight_mul_normPow,
      UnitaryIdealWeight.toIdealArithmeticFunction_eq_val, val_unitaryHeckeWeight]
  rw [hfun]
  exact summable_idealTerm_of_unitary_of_one_lt_re
    (unitaryHeckeWeight χ.unitaryPart χ.shift_unitaryPart)
    (by simp only [Complex.add_re, Complex.ofReal_re]; linarith)

/-- On `Re s > 1 - χ.shift`, the regrouped `LSeries` of `heckeMultiplicativeWeight χ` equals the
unconditional ideal-indexed Dirichlet series `∑' I, χ(I) / N(I) ^ s`. -/
theorem LSeries_heckeMultiplicativeWeight_eq_tsum (χ : HeckeCharacter K) {s : ℂ}
    (hs : 1 - χ.shift < s.re) :
    LSeries (normCoeff K (heckeMultiplicativeWeight χ).toIdealArithmeticFunction) s =
      ∑' I : (Ideal (𝓞 K))⁰,
        heckeMultiplicativeWeight χ (I : Ideal (𝓞 K)) /
          (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s := by
  rw [LSeries_normCoeff K (summable_idealTerm_heckeMultiplicativeWeight χ hs)]
  refine tsum_congr fun I ↦ ?_
  rw [idealTerm_def, MultiplicativeIdealWeight.toIdealArithmeticFunction_apply]

/-- **Euler product of a Hecke L-series.** On `Re s > 1 - χ.shift`, the unrestricted infinite
product of `(1 - χ(P) N(P) ^ (-s))⁻¹` over height-one primes converges to the `LSeries` of
`heckeMultiplicativeWeight χ`. -/
theorem hasProd_eulerFactor_heckeMultiplicativeWeight (χ : HeckeCharacter K) {s : ℂ}
    (hs : 1 - χ.shift < s.re) :
    HasProd (fun P : HeightOneSpectrum (𝓞 K) ↦
        (1 - heckeMultiplicativeWeight χ P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ s)⁻¹)
      (LSeries (normCoeff K (heckeMultiplicativeWeight χ).toIdealArithmeticFunction) s) :=
  MultiplicativeIdealWeight.hasProd_eulerFactor (heckeMultiplicativeWeight χ)
    (summable_idealTerm_heckeMultiplicativeWeight χ hs)

/-- Euler product identity in `tprod` form on `Re s > 1 - χ.shift`. -/
theorem tprod_eulerFactor_heckeMultiplicativeWeight (χ : HeckeCharacter K) {s : ℂ}
    (hs : 1 - χ.shift < s.re) :
    (∏' P : HeightOneSpectrum (𝓞 K),
        (1 - heckeMultiplicativeWeight χ P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ s)⁻¹) =
      LSeries (normCoeff K (heckeMultiplicativeWeight χ).toIdealArithmeticFunction) s :=
  (hasProd_eulerFactor_heckeMultiplicativeWeight χ hs).tprod_eq

/-- On `Re s > 1 - χ.shift`, the Hecke `LSeries` does not vanish. -/
theorem LSeries_heckeMultiplicativeWeight_ne_zero (χ : HeckeCharacter K) {s : ℂ}
    (hs : 1 - χ.shift < s.re) :
    LSeries (normCoeff K (heckeMultiplicativeWeight χ).toIdealArithmeticFunction) s ≠ 0 :=
  MultiplicativeIdealWeight.LSeries_ne_zero_of_summable_idealTerm (heckeMultiplicativeWeight χ)
    (summable_idealTerm_heckeMultiplicativeWeight χ hs)

/-- **Uniform convergence of the Hecke Dirichlet series** on every closed right half-plane
`Re s ≥ 1 - χ.shift + ε` (`ε > 0`). -/
theorem tendstoUniformlyOn_dirichletSeries_heckeMultiplicativeWeight (χ : HeckeCharacter K)
    {ε : ℝ} (hε : 0 < ε) :
    TendstoUniformlyOn
      (fun F : Finset (Ideal (𝓞 K))⁰ ↦ fun s : ℂ ↦
        ∑ I ∈ F, heckeMultiplicativeWeight χ (I : Ideal (𝓞 K)) /
          (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s)
      (LSeries (normCoeff K (heckeMultiplicativeWeight χ).toIdealArithmeticFunction))
      Filter.atTop {s : ℂ | 1 - χ.shift + ε ≤ s.re} := by
  have hu : Summable fun I : (Ideal (𝓞 K))⁰ ↦
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-(1 + ε)) :=
    TauCeti.summable_absNorm_rpow_ideal_iff.mpr (by linarith)
  have ht := tendstoUniformlyOn_tsum
    (f := fun (I : (Ideal (𝓞 K))⁰) (s : ℂ) ↦
      heckeMultiplicativeWeight χ (I : Ideal (𝓞 K)) /
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s)
    hu (s := {s : ℂ | 1 - χ.shift + ε ≤ s.re})
    fun I s hs ↦ norm_heckeMultiplicativeWeight_div_le χ hs I
  refine ht.congr_right fun s hs ↦ ?_
  have hs' : 1 - χ.shift < s.re := by
    have : 1 - χ.shift + ε ≤ s.re := hs
    linarith
  exact (LSeries_heckeMultiplicativeWeight_eq_tsum χ hs').symm

/-- **Uniform convergence of the series of norms** of the Hecke Dirichlet terms on every closed
right half-plane `Re s ≥ 1 - χ.shift + ε` (`ε > 0`). -/
theorem tendstoUniformlyOn_dirichletSeries_norm_heckeMultiplicativeWeight (χ : HeckeCharacter K)
    {ε : ℝ} (hε : 0 < ε) :
    TendstoUniformlyOn
      (fun F : Finset (Ideal (𝓞 K))⁰ ↦ fun s : ℂ ↦
        ∑ I ∈ F, ‖heckeMultiplicativeWeight χ (I : Ideal (𝓞 K)) /
          (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s‖)
      (fun s : ℂ ↦ ∑' I : (Ideal (𝓞 K))⁰,
        ‖heckeMultiplicativeWeight χ (I : Ideal (𝓞 K)) /
          (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s‖)
      Filter.atTop {s : ℂ | 1 - χ.shift + ε ≤ s.re} := by
  have hu : Summable fun I : (Ideal (𝓞 K))⁰ ↦
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-(1 + ε)) :=
    TauCeti.summable_absNorm_rpow_ideal_iff.mpr (by linarith)
  exact tendstoUniformlyOn_tsum hu fun I s hs ↦ by
    simpa only [norm_norm] using norm_heckeMultiplicativeWeight_div_le χ hs I

/-- **Uniform absolute-sum tail bound** for the Hecke Dirichlet series on `Re s ≥ 1 - χ.shift + ε`
(`ε > 0`). -/
theorem exists_tsum_compl_norm_heckeMultiplicativeWeight_lt (χ : HeckeCharacter K)
    {ε : ℝ} (hε : 0 < ε) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F₀ : Finset (Ideal (𝓞 K))⁰, ∀ F : Finset (Ideal (𝓞 K))⁰, F₀ ⊆ F →
      ∀ s : ℂ, 1 - χ.shift + ε ≤ s.re →
        ∑' I : {I : (Ideal (𝓞 K))⁰ // I ∉ F},
          ‖heckeMultiplicativeWeight χ (I.1 : Ideal (𝓞 K)) /
            (Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℂ) ^ s‖ < δ := by
  let u : (Ideal (𝓞 K))⁰ → ℝ := fun I ↦ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-(1 + ε))
  have hu : Summable u := TauCeti.summable_absNorm_rpow_ideal_iff.mpr (by linarith)
  obtain ⟨F₀, hF₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.1 (tendsto_tsum_compl_atTop_zero u)).2 δ hδ)
  refine ⟨F₀, fun F hF s hs ↦ ?_⟩
  have hsum : Summable fun I : {I : (Ideal (𝓞 K))⁰ // I ∉ F} ↦
      ‖heckeMultiplicativeWeight χ (I.1 : Ideal (𝓞 K)) /
        (Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℂ) ^ s‖ :=
    (hu.subtype (· ∉ F)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun I ↦ norm_heckeMultiplicativeWeight_div_le χ hs I.1
  calc
    ∑' I : {I : (Ideal (𝓞 K))⁰ // I ∉ F},
        ‖heckeMultiplicativeWeight χ (I.1 : Ideal (𝓞 K)) /
          (Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℂ) ^ s‖
      ≤ ∑' I : {I : (Ideal (𝓞 K))⁰ // I ∉ F}, u I.1 :=
        hsum.tsum_le_tsum (fun I ↦ norm_heckeMultiplicativeWeight_div_le χ hs I.1)
          (hu.subtype (· ∉ F))
    _ < δ := hF₀ F hF

/-- **Uniform convergence of the Hecke Euler product** on every closed right half-plane
`Re s ≥ 1 - χ.shift + ε` (`ε > 0`). -/
theorem tendstoUniformlyOn_eulerProduct_heckeMultiplicativeWeight (χ : HeckeCharacter K)
    {ε : ℝ} (hε : 0 < ε) :
    TendstoUniformlyOn
      (fun S : Finset (HeightOneSpectrum (𝓞 K)) ↦ fun s : ℂ ↦
        ∏ P ∈ S, (1 - heckeMultiplicativeWeight χ P.asIdeal /
          (Ideal.absNorm P.asIdeal : ℂ) ^ s)⁻¹)
      (LSeries (normCoeff K (heckeMultiplicativeWeight χ).toIdealArithmeticFunction))
      Filter.atTop {s : ℂ | 1 - χ.shift + ε ≤ s.re} := by
  classical
  let u : (Ideal (𝓞 K))⁰ → ℝ := fun I ↦ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-(1 + ε))
  have hu : Summable u := TauCeti.summable_absNorm_rpow_ideal_iff.mpr (by linarith)
  have hu_nonneg : ∀ I, 0 ≤ u I := fun I ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  obtain ⟨F₀, hF₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.1 (tendsto_tsum_compl_atTop_zero u)).2 δ hδ)
  have hF₀_lt : ∑' I : (Ideal (𝓞 K))⁰, ((F₀ : Set (Ideal (𝓞 K))⁰)ᶜ).indicator u I < δ := by
    rw [← tsum_subtype]
    exact hF₀ F₀ le_rfl
  have hev : ∀ᶠ S : Finset (HeightOneSpectrum (𝓞 K)) in Filter.atTop,
      ∀ I ∈ F₀, Ideal.IsPrimeTo (I : Ideal (𝓞 K)) (S : Set (HeightOneSpectrum (𝓞 K)))ᶜ :=
    F₀.eventually_all.mpr fun I _ ↦
      Ideal.eventually_isPrimeTo_compl (nonZeroDivisors.coe_ne_zero I)
  filter_upwards [hev] with S hS s hs
  have hs' : 1 - χ.shift < s.re := by
    have : 1 - χ.shift + ε ≤ s.re := hs
    linarith
  let D : EulerProductData K :=
    EulerProductData.ofMultiplicativeIdealWeight (heckeMultiplicativeWeight χ)
  have hsum : Summable (idealTerm K (heckeMultiplicativeWeight χ).toIdealArithmeticFunction s) :=
    summable_idealTerm_heckeMultiplicativeWeight χ hs'
  have hsumD : Summable (idealTerm K D.toIdealArithmeticFunction s) := by
    simpa only [D, EulerProductData.toIdealArithmeticFunction_ofMultiplicativeIdealWeight] using
      hsum
  have hprod_eq :
      (∏ P ∈ S, (1 - heckeMultiplicativeWeight χ P.asIdeal /
          (Ideal.absNorm P.asIdeal : ℂ) ^ s)⁻¹) =
        ∑' I : (Ideal (𝓞 K))⁰,
          idealTerm K (IdealArithmeticFunction.supportedPart D.toIdealArithmeticFunction
            (S : Set (HeightOneSpectrum (𝓞 K)))) s I := by
    have hfac : ∀ P ∈ S,
        (1 - heckeMultiplicativeWeight χ P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ s)⁻¹ =
          D.eulerFactor P s := fun P _ ↦
      (MultiplicativeIdealWeight.eulerFactor_ofMultiplicativeIdealWeight
        (heckeMultiplicativeWeight χ) P
        (MultiplicativeIdealWeight.norm_div_lt_one_of_summable_idealTerm _ hsum P)).symm
    rw [Finset.prod_congr rfl hfac,
      ← D.LSeries_normCoeff_supportedPart S
        fun P _ ↦ D.LSeriesSummable_localArithmeticFactor hsumD P,
      LSeries_normCoeff K (IdealArithmeticFunction.summable_idealTerm_supportedPart hsumD _)]
  have hL_eq :
      LSeries (normCoeff K (heckeMultiplicativeWeight χ).toIdealArithmeticFunction) s =
        ∑' I : (Ideal (𝓞 K))⁰, idealTerm K D.toIdealArithmeticFunction s I := by
    simpa only [D, EulerProductData.toIdealArithmeticFunction_ofMultiplicativeIdealWeight] using
      LSeries_normCoeff K hsum
  rw [dist_eq_norm, hL_eq, hprod_eq,
    ← hsumD.tsum_sub (IdealArithmeticFunction.summable_idealTerm_supportedPart hsumD _)]
  refine lt_of_le_of_lt ?_ hF₀_lt
  refine tsum_of_norm_bounded (hu.indicator ((F₀ : Set (Ideal (𝓞 K))⁰)ᶜ)).hasSum fun I ↦ ?_
  rw [IdealArithmeticFunction.idealTerm_supportedPart]
  by_cases hIF₀ : I ∈ F₀
  · have hprime : Ideal.IsPrimeTo (I : Ideal (𝓞 K)) (S : Set (HeightOneSpectrum (𝓞 K)))ᶜ :=
      hS I hIF₀
    rw [Set.indicator_of_mem hprime, sub_self, norm_zero,
      Set.indicator_of_notMem (by simpa using hIF₀)]
  · have hmem : I ∈ ((F₀ : Set (Ideal (𝓞 K))⁰)ᶜ) := by simpa using hIF₀
    rw [Set.indicator_of_mem hmem]
    by_cases hprime : Ideal.IsPrimeTo (I : Ideal (𝓞 K)) (S : Set (HeightOneSpectrum (𝓞 K)))ᶜ
    · rw [Set.indicator_of_mem hprime, sub_self, norm_zero]
      exact hu_nonneg I
    · rw [Set.indicator_of_notMem hprime, sub_zero]
      simpa only [D, EulerProductData.toIdealArithmeticFunction_ofMultiplicativeIdealWeight,
        idealTerm_def, MultiplicativeIdealWeight.toIdealArithmeticFunction_apply] using
        norm_heckeMultiplicativeWeight_div_le χ hs I

/-- **Uniform boundedness of the Hecke L-series** on every closed right half-plane
`Re s ≥ 1 - χ.shift + ε` (`ε > 0`). -/
theorem norm_LSeries_heckeMultiplicativeWeight_le (χ : HeckeCharacter K) {ε : ℝ} (hε : 0 < ε)
    {s : ℂ} (hs : 1 - χ.shift + ε ≤ s.re) :
    ‖LSeries (normCoeff K (heckeMultiplicativeWeight χ).toIdealArithmeticFunction) s‖ ≤
      ∑' I : (Ideal (𝓞 K))⁰, ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-(1 + ε))) := by
  have hs' : 1 - χ.shift < s.re := by linarith
  rw [LSeries_heckeMultiplicativeWeight_eq_tsum χ hs']
  exact tsum_of_norm_bounded
    (TauCeti.summable_absNorm_rpow_ideal_iff.mpr (by linarith)).hasSum
    fun I ↦ norm_heckeMultiplicativeWeight_div_le χ hs I

end LFunctions
