/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_1P3.ArchZeta
public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_1P3.ComplexZeta
public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_1P3.GammaRatioDeriv
public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_1P3.SLocalChar

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Basic.Real.Sign
import Mathlib.Data.Finset.Prod
import TauCeti.NumberTheory.NumberField.Global.Places.Connected

/-!
# Archimedean Euler, Epsilon, and Rho Factors for `S`-Local Unitary Characters

This module assembles the archimedean local Euler factor `archEulerFactor`, root number
`archLocalEpsilon`, and Tate rho factor `archLocalRho` across all infinite places of a number
field `F` for a unitary `S`-local character `χ : SLocalUnitaryChar F S_f`.

## Main definitions

* `IdelicZeta.archEulerFactor`: `∏_{w | ∞} L_w(χ_w, s)`.
* `IdelicZeta.archLocalEpsilon`: `∏_{w | ∞} ε_w(χ_w)`.
* `IdelicZeta.archLocalRho`:
  `archLocalEpsilon χ * (archEulerFactor χ s / archEulerFactor χ⁻¹ (1 - s))`.

## Main results

* `IdelicZeta.archLocalRho_eq_prod`, `IdelicZeta.archLocalRho_eq_prod_deligneRatio`: product
  factorizations over real and complex places.
* `IdelicZeta.norm_archLocalRho_half`: critical-line `U(1)` unitarity
  `‖archLocalRho χ (1/2 + iτ)‖ = 1`.
* `IdelicZeta.exists_vertical_iteratedDeriv_archLocalRho_bound`: Theorem 3.3.1.5 (archimedean
  part) — `k`-th vertical derivative bound `O(|τ|^((σ - 1/2)[F:ℚ]) * (log |τ|)^k)` on `Re s > 0`.
* `IdelicZeta.exists_critical_iteratedDeriv_archLocalRho_bound`: `O((log |τ|)^k)` bound on
  `Re s = 1/2`.
* `IdelicZeta.exists_strip_inv_archEulerFactor_bound`: uniform vertical-strip upper bound for
  `(archEulerFactor χ s)⁻¹` on arbitrary strips `a₀ ≤ Re s ≤ a₁`.
-/

public section

noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  NumberField.InfinitePlace NumberField.InfinitePlace.Completion Set Topology
open scoped BigOperators Real ComplexConjugate

namespace IdelicZeta

/-! ### 1. Archimedean Euler, Epsilon, and Rho Factors -/

section EulerEpsilonRho

variable {F : Type*} [Field F] [NumberField F] {S_f : Finset (HeightOneSpectrum (𝓞 F))}

private lemma differentiable_finset_prod {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ S, Differentiable ℂ (f i)) : Differentiable ℂ (fun s ↦ ∏ i ∈ S, f i s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact differentiable_const _
  | @insert i S hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i S)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- The parity of the trivial `S`-local unitary character at every real place is `0`. -/
@[simp]
theorem realParity_one (w : {w : InfinitePlace F // w.IsReal}) :
    (1 : SLocalUnitaryChar F S_f).realParity w = 0 := by
  have h : TauCeti.realUnitsCharacter ((1 : SLocalUnitaryChar F S_f).realImagShift w * I)
      ((1 : SLocalUnitaryChar F S_f).realParity w) = TauCeti.realUnitsCharacter 0 0 := by
    rw [← SLocalUnitaryChar.realComponent_eq_realUnitsCharacter,
      SLocalUnitaryChar.realComponent_one, TauCeti.realUnitsCharacter_zero_right,
      TauCeti.normCpowCharacter_zero]
  rw [TauCeti.realUnitsCharacter_inj] at h
  exact h.2

/-- The imaginary shift of the trivial `S`-local unitary character at every real place is `0`. -/
@[simp]
theorem realImagShift_one (w : {w : InfinitePlace F // w.IsReal}) :
    (1 : SLocalUnitaryChar F S_f).realImagShift w = 0 := by
  have h : TauCeti.realUnitsCharacter ((1 : SLocalUnitaryChar F S_f).realImagShift w * I)
      ((1 : SLocalUnitaryChar F S_f).realParity w) = TauCeti.realUnitsCharacter 0 0 := by
    rw [← SLocalUnitaryChar.realComponent_eq_realUnitsCharacter,
      SLocalUnitaryChar.realComponent_one, TauCeti.realUnitsCharacter_zero_right,
      TauCeti.normCpowCharacter_zero]
  rw [TauCeti.realUnitsCharacter_inj] at h
  simpa using congrArg Complex.im h.1

/-- The angular frequency of the trivial `S`-local unitary character at every complex place is
`0`. -/
@[simp]
theorem complexAngularFreq_one (w : {w : InfinitePlace F // w.IsComplex}) :
    (1 : SLocalUnitaryChar F S_f).complexAngularFreq w = 0 := by
  have h : TauCeti.complexUnitsCharacter
      (2 * (1 : SLocalUnitaryChar F S_f).complexImagShift w * I)
      ((1 : SLocalUnitaryChar F S_f).complexAngularFreq w) =
      TauCeti.complexUnitsCharacter 0 0 := by
    rw [← SLocalUnitaryChar.complexComponent_eq_complexUnitsCharacter,
      SLocalUnitaryChar.complexComponent_one, TauCeti.complexUnitsCharacter_zero_right,
      TauCeti.normCpowCharacter_zero]
  rw [TauCeti.complexUnitsCharacter_inj] at h
  exact h.2

/-- The imaginary shift of the trivial `S`-local unitary character at every complex place is
`0`. -/
@[simp]
theorem complexImagShift_one (w : {w : InfinitePlace F // w.IsComplex}) :
    (1 : SLocalUnitaryChar F S_f).complexImagShift w = 0 := by
  have h : TauCeti.complexUnitsCharacter
      (2 * (1 : SLocalUnitaryChar F S_f).complexImagShift w * I)
      ((1 : SLocalUnitaryChar F S_f).complexAngularFreq w) =
      TauCeti.complexUnitsCharacter 0 0 := by
    rw [← SLocalUnitaryChar.complexComponent_eq_complexUnitsCharacter,
      SLocalUnitaryChar.complexComponent_one, TauCeti.complexUnitsCharacter_zero_right,
      TauCeti.normCpowCharacter_zero]
  rw [TauCeti.complexUnitsCharacter_inj] at h
  have him := congrArg Complex.im h.1
  simp only [Complex.mul_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_im] at him
  linarith

/-- The archimedean local Euler factor `L_{S_∞}(χ, s) = ∏_{w | ∞} L_w(χ_w, s)` for a unitary
`S`-local character `χ`. -/
@[expose] def archEulerFactor (χ : SLocalUnitaryChar F S_f) (s : ℂ) : ℂ :=
  (∏ᶠ w : {w : InfinitePlace F // w.IsReal},
    realEulerFactor (χ.realParity w) (s + (χ.realImagShift w : ℂ) * I)) *
  ∏ᶠ w : {w : InfinitePlace F // w.IsComplex},
    complexEulerFactor (χ.complexAngularFreq w) (s + (χ.complexImagShift w : ℂ) * I)

/-- Definitional unfolding of `archEulerFactor`. -/
theorem archEulerFactor_def (χ : SLocalUnitaryChar F S_f) (s : ℂ) :
    archEulerFactor χ s =
      (∏ᶠ w : {w : InfinitePlace F // w.IsReal},
        realEulerFactor (χ.realParity w) (s + (χ.realImagShift w : ℂ) * I)) *
      ∏ᶠ w : {w : InfinitePlace F // w.IsComplex},
        complexEulerFactor (χ.complexAngularFreq w) (s + (χ.complexImagShift w : ℂ) * I) :=
  rfl

/-- For the trivial character `χ = 1`, `archEulerFactor 1 s` simplifies to
`Γ_ℝ(s)^{r₁} * Γ_ℂ(s)^{r₂}`. -/
@[simp]
theorem archEulerFactor_one (s : ℂ) :
    archEulerFactor (1 : SLocalUnitaryChar F S_f) s =
      (Complex.Gammaℝ s) ^ InfinitePlace.nrRealPlaces F *
        (Complex.Gammaℂ s) ^ InfinitePlace.nrComplexPlaces F := by
  classical
  rw [archEulerFactor_def, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  congr 1
  · simp [InfinitePlace.nrRealPlaces]
  · simp [InfinitePlace.nrComplexPlaces]

/-- The archimedean Euler factor `archEulerFactor χ s` is nonzero on `{s | 0 < s.re}`. -/
theorem archEulerFactor_ne_zero_of_re_pos (χ : SLocalUnitaryChar F S_f) {s : ℂ}
    (hs : 0 < s.re) : archEulerFactor χ s ≠ 0 := by
  classical
  rw [archEulerFactor_def, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun w _ ↦ ?_)
    (Finset.prod_ne_zero_iff.mpr fun w _ ↦ ?_)
  · exact realEulerFactor_ne_zero_of_re_pos (χ.realParity w) (by simp [hs])
  · exact complexEulerFactor_ne_zero_of_re_pos (χ.complexAngularFreq w) (by simp [hs])

/-- The reciprocal `(archEulerFactor χ)⁻¹` is entire on `ℂ`. -/
theorem differentiable_archEulerFactor_inv (χ : SLocalUnitaryChar F S_f) :
    Differentiable ℂ (fun s ↦ (archEulerFactor χ s)⁻¹) := by
  classical
  have hfun : (fun s ↦ (archEulerFactor χ s)⁻¹) = fun s ↦
      (∏ w : {w : InfinitePlace F // w.IsReal},
        (realEulerFactor (χ.realParity w) (s + (χ.realImagShift w : ℂ) * I))⁻¹) *
      ∏ w : {w : InfinitePlace F // w.IsComplex},
        (complexEulerFactor (χ.complexAngularFreq w) (s + (χ.complexImagShift w : ℂ) * I))⁻¹ := by
    ext s
    rw [archEulerFactor_def, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
      mul_inv, Finset.prod_inv_distrib, Finset.prod_inv_distrib]
  rw [hfun]
  refine (differentiable_finset_prod Finset.univ _ fun w _ ↦ ?_).mul
    (differentiable_finset_prod Finset.univ _ fun w _ ↦ ?_)
  · exact (differentiable_realEulerFactor_inv (χ.realParity w)).comp
      (differentiable_id.add (differentiable_const _))
  · exact (differentiable_complexEulerFactor_inv (χ.complexAngularFreq w)).comp
      (differentiable_id.add (differentiable_const _))

/-- The archimedean Euler factor `archEulerFactor χ` is complex analytic on `{s | 0 < s.re}`. -/
theorem analyticOnNhd_archEulerFactor_re_pos (χ : SLocalUnitaryChar F S_f) :
    AnalyticOnNhd ℂ (archEulerFactor χ) {s : ℂ | 0 < s.re} := by
  have heq : archEulerFactor χ = fun z ↦ ((archEulerFactor χ z)⁻¹)⁻¹ :=
    funext fun _ ↦ (inv_inv _).symm
  rw [heq]
  exact DifferentiableOn.analyticOnNhd (fun s hs ↦ ((differentiable_archEulerFactor_inv χ s).inv
    (inv_ne_zero (archEulerFactor_ne_zero_of_re_pos χ hs))).differentiableWithinAt)
    (isOpen_lt continuous_const Complex.continuous_re)

/-- Complex conjugation symmetry for `archEulerFactor`:
`conj (archEulerFactor χ s) = archEulerFactor χ⁻¹ (conj s)`. -/
theorem conj_archEulerFactor (χ : SLocalUnitaryChar F S_f) (s : ℂ) :
    conj (archEulerFactor χ s) = archEulerFactor χ⁻¹ (conj s) := by
  classical
  rw [archEulerFactor_def, archEulerFactor_def, finprod_eq_prod_of_fintype,
    finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
    map_mul, map_prod, map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [realEulerFactor_def, realEulerFactor_def, ← Complex.Gammaℝ_conj]
    simp only [map_add, map_natCast, map_mul, Complex.conj_ofReal, Complex.conj_I,
      SLocalUnitaryChar.realParity_inv, SLocalUnitaryChar.realImagShift_inv, Complex.ofReal_neg]
    ring_nf
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [complexEulerFactor_def, complexEulerFactor_def, ← Complex.Gammaℂ_conj]
    simp only [map_add, map_div₀, map_ofNat, Complex.conj_ofReal, map_mul, Complex.conj_I,
      SLocalUnitaryChar.complexAngularFreq_inv, SLocalUnitaryChar.complexImagShift_inv,
      Int.cast_neg, abs_neg, Complex.ofReal_neg]
    ring_nf

/-- The archimedean local epsilon factor (root number) `ε_{S_∞}(χ) = ∏_{w | ∞} ε_w(χ_w)`. -/
@[expose] def archLocalEpsilon (χ : SLocalUnitaryChar F S_f) : ℂ :=
  (∏ᶠ w : {w : InfinitePlace F // w.IsReal}, realLocalEpsilon (χ.realParity w)) *
  ∏ᶠ w : {w : InfinitePlace F // w.IsComplex}, complexLocalEpsilon (χ.complexAngularFreq w)

/-- Definitional unfolding of `archLocalEpsilon`. -/
theorem archLocalEpsilon_def (χ : SLocalUnitaryChar F S_f) :
    archLocalEpsilon χ =
      (∏ᶠ w : {w : InfinitePlace F // w.IsReal}, realLocalEpsilon (χ.realParity w)) *
      ∏ᶠ w : {w : InfinitePlace F // w.IsComplex}, complexLocalEpsilon (χ.complexAngularFreq w) :=
  rfl

/-- For the trivial character `χ = 1`, `archLocalEpsilon 1 = 1`. -/
@[simp]
theorem archLocalEpsilon_one : archLocalEpsilon (1 : SLocalUnitaryChar F S_f) = 1 := by
  classical
  rw [archLocalEpsilon_def, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  simp

/-- Inversion invariance of `archLocalEpsilon`: `ε_{S_∞}(χ⁻¹) = ε_{S_∞}(χ)`. -/
@[simp]
theorem archLocalEpsilon_inv (χ : SLocalUnitaryChar F S_f) :
    archLocalEpsilon χ⁻¹ = archLocalEpsilon χ := by
  rw [archLocalEpsilon_def, archLocalEpsilon_def]
  congr 1
  · refine finprod_congr fun w ↦ ?_
    rw [SLocalUnitaryChar.realParity_inv]
  · refine finprod_congr fun w ↦ ?_
    rw [SLocalUnitaryChar.complexAngularFreq_inv, complexLocalEpsilon_neg]

/-- The archimedean root number has modulus `1`. -/
@[simp]
theorem norm_archLocalEpsilon (χ : SLocalUnitaryChar F S_f) : ‖archLocalEpsilon χ‖ = 1 := by
  classical
  rw [archLocalEpsilon_def, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
    norm_mul, norm_prod, norm_prod]
  have h1 : (∏ w : {w : InfinitePlace F // w.IsReal},
      ‖realLocalEpsilon (χ.realParity w)‖) = 1 :=
    Finset.prod_eq_one fun w _ ↦ by rw [realLocalEpsilon_def, norm_pow, Complex.norm_I, one_pow]
  have h2 : (∏ w : {w : InfinitePlace F // w.IsComplex},
      ‖complexLocalEpsilon (χ.complexAngularFreq w)‖) = 1 :=
    Finset.prod_eq_one fun w _ ↦ by
      rw [complexLocalEpsilon_def, norm_pow, Complex.norm_I, one_pow]
  rw [h1, h2, one_mul]

private lemma prod_infinitePlace_split {M : Type*} [CommMonoid M]
    (f : InfinitePlace F → M) [Fintype {w : InfinitePlace F // w.IsReal}]
    [Fintype {w : InfinitePlace F // w.IsComplex}] :
    (∏ w : InfinitePlace F, f w) =
      (∏ w : {w : InfinitePlace F // w.IsReal}, f w.1) *
        (∏ w : {w : InfinitePlace F // w.IsComplex}, f w.1) := by
  classical
  let e : {w : InfinitePlace F // w.IsReal} ⊕ {w : InfinitePlace F // w.IsComplex} ≃
      InfinitePlace F :=
    (Equiv.sumCongr (Equiv.refl _)
      (Equiv.subtypeEquivRight fun _ ↦ InfinitePlace.not_isReal_iff_isComplex.symm)).trans
      (Equiv.sumCompl fun w : InfinitePlace F ↦ w.IsReal)
  rw [← Fintype.prod_equiv e (fun x ↦ f (e x)) f (fun _ ↦ rfl), Fintype.prod_sum_type]
  congr 1

/-- Involution identity for `archLocalEpsilon`:
`archLocalEpsilon χ * archLocalEpsilon χ⁻¹ = χ (-1_∞, 1)`. -/
theorem archLocalEpsilon_mul_inv (χ : SLocalUnitaryChar F S_f) :
    archLocalEpsilon χ * archLocalEpsilon χ⁻¹ =
      (χ ((-1 : (InfiniteAdeleRing F)ˣ), (1 : ∀ v : S_f, (v.1.adicCompletion F)ˣ)) : ℂ) := by
  classical
  let projInf (w₀ : InfinitePlace F) : SLocalIdele F S_f →* w₀.Completion :=
    { toFun x := (x.1 : InfiniteAdeleRing F) w₀
      map_one' := rfl
      map_mul' _ _ := rfl }
  let projFin : SLocalIdele F S_f →* (∀ v : S_f, (v.1.adicCompletion F)ˣ) :=
    { toFun x := x.2
      map_one' := rfl
      map_mul' _ _ := rfl }
  have hsplit : ((-1 : (InfiniteAdeleRing F)ˣ), (1 : ∀ v : S_f, (v.1.adicCompletion F)ˣ)) =
      ∏ w : InfinitePlace F, ofInfinitePlace (S_f := S_f) w (-1) := by
    refine Prod.ext (Units.ext ?_) ?_
    · funext w₀
      change ((-1 : InfiniteAdeleRing F) w₀) = projInf w₀ (∏ w, ofInfinitePlace w (-1))
      rw [map_prod, Finset.prod_eq_single w₀ (fun w _ hw ↦ by
        change ((ofInfinitePlace (S_f := S_f) w (-1)).1 : InfiniteAdeleRing F) w₀ = 1
        exact coe_ofInfinitePlace_fst_of_ne (Ne.symm hw) (-1)) (by simp)]
      change ((-1 : InfiniteAdeleRing F) w₀) =
        ((ofInfinitePlace (S_f := S_f) w₀ (-1)).1 : InfiniteAdeleRing F) w₀
      rw [coe_ofInfinitePlace_fst_self]
      rfl
    · change (1 : ∀ v : S_f, (v.1.adicCompletion F)ˣ) = projFin (∏ w, ofInfinitePlace w (-1))
      rw [map_prod]
      exact (Finset.prod_eq_one fun w _ ↦ ofInfinitePlace_apply_snd (S_f := S_f) w (-1)).symm
  have hreal_neg (w : {w : InfinitePlace F // w.IsReal}) :
      (χ (ofInfinitePlace (S_f := S_f) w.1 (-1)) : ℂ) =
        realLocalEpsilon (χ.realParity w) * realLocalEpsilon (χ⁻¹.realParity w) := by
    have hneg_unit :
        (Units.mapContinuousMulEquiv (continuousMulEquivRealOfIsReal w.2)).symm (-1 : ℝˣ) =
          (-1 : w.1.Completionˣ) :=
      Units.ext <| (continuousMulEquivRealOfIsReal w.2).symm_apply_eq.mpr (by simp)
    have h1 : (χ (ofInfinitePlace (S_f := S_f) w.1 (-1)) : ℂ) =
        ((χ.realComponent w (-1 : ℝˣ) : ℂˣ) : ℂ) := by
      rw [SLocalUnitaryChar.realComponent_apply, hneg_unit,
        SLocalUnitaryChar.infiniteComponent_apply]
    rw [h1, χ.realComponent_eq_realUnitsCharacter w, TauCeti.realUnitsCharacter_neg_one,
      SLocalUnitaryChar.realParity_inv, realLocalEpsilon_mul_self]
  have hcomp_neg (w : {w : InfinitePlace F // w.IsComplex}) :
      (χ (ofInfinitePlace (S_f := S_f) w.1 (-1)) : ℂ) =
        complexLocalEpsilon (χ.complexAngularFreq w) *
          complexLocalEpsilon (χ⁻¹.complexAngularFreq w) := by
    have hneg_unit :
        (Units.mapContinuousMulEquiv
            (continuousMulEquivComplexOfIsComplex w.2)).symm (-1 : ℂˣ) =
          (-1 : w.1.Completionˣ) :=
      Units.ext <| (continuousMulEquivComplexOfIsComplex w.2).symm_apply_eq.mpr (by simp)
    have h1 : (χ (ofInfinitePlace (S_f := S_f) w.1 (-1)) : ℂ) =
        ((χ.complexComponent w (-1 : ℂˣ) : ℂˣ) : ℂ) := by
      rw [SLocalUnitaryChar.complexComponent_apply, hneg_unit,
        SLocalUnitaryChar.infiniteComponent_apply]
    rw [h1, χ.complexComponent_eq_complexUnitsCharacter w,
      TauCeti.coe_complexUnitsCharacter_apply, Units.val_neg, Units.val_one, norm_neg, norm_one,
      Complex.ofReal_one, Complex.one_cpow, one_mul, div_one,
      SLocalUnitaryChar.complexAngularFreq_inv]
    have hpow : (-1 : ℂ) ^ (χ.complexAngularFreq w) =
        (-1 : ℂ) ^ (χ.complexAngularFreq w).natAbs := by
      rcases Int.natAbs_eq (χ.complexAngularFreq w) with h | h
      · conv_lhs => rw [h]; rw [zpow_natCast]
      · conv_lhs => rw [h]; rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
    rw [hpow, complexLocalEpsilon_mul_neg]
  let toC : Circle →* ℂ :=
    { toFun := Subtype.val
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  rw [hsplit, map_prod]
  rw [show ((∏ w : InfinitePlace F, χ (ofInfinitePlace w (-1)) : Circle) : ℂ) =
      toC (∏ w : InfinitePlace F, χ (ofInfinitePlace w (-1))) from rfl, map_prod]
  change archLocalEpsilon χ * archLocalEpsilon χ⁻¹ =
    ∏ w : InfinitePlace F, (χ (ofInfinitePlace w (-1)) : ℂ)
  rw [prod_infinitePlace_split, archLocalEpsilon_def,
    archLocalEpsilon_def, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
    finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, mul_mul_mul_comm,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 1
  · exact Finset.prod_congr rfl fun w _ ↦ (hreal_neg w).symm
  · exact Finset.prod_congr rfl fun w _ ↦ (hcomp_neg w).symm

/-- Tate's archimedean local `ρ`-factor
`ρ_{S_∞}(χ, s) = ε_{S_∞}(χ) * L_{S_∞}(χ, s) / L_{S_∞}(χ⁻¹, 1 - s)`. -/
@[expose] def archLocalRho (χ : SLocalUnitaryChar F S_f) (s : ℂ) : ℂ :=
  archLocalEpsilon χ * (archEulerFactor χ s / archEulerFactor χ⁻¹ (1 - s))

/-- Definitional unfolding of `archLocalRho`. -/
theorem archLocalRho_def (χ : SLocalUnitaryChar F S_f) (s : ℂ) :
    archLocalRho χ s =
      archLocalEpsilon χ * (archEulerFactor χ s / archEulerFactor χ⁻¹ (1 - s)) :=
  rfl

/-- Product factorization of `archLocalRho` in terms of `realLocalRho` and `complexLocalRho`. -/
theorem archLocalRho_eq_prod (χ : SLocalUnitaryChar F S_f) (s : ℂ) :
    archLocalRho χ s =
      (∏ᶠ w : {w : InfinitePlace F // w.IsReal},
        realLocalRho (χ.realParity w) (s + (χ.realImagShift w : ℂ) * I)) *
      ∏ᶠ w : {w : InfinitePlace F // w.IsComplex},
        complexLocalRho (χ.complexAngularFreq w) (s + (χ.complexImagShift w : ℂ) * I) := by
  classical
  rw [archLocalRho_def, archLocalEpsilon_def, archEulerFactor_def, archEulerFactor_def]
  simp only [finprod_eq_prod_of_fintype]
  have h1s_real (w : {w : InfinitePlace F // w.IsReal}) :
      realEulerFactor (χ⁻¹.realParity w) (1 - s + (χ⁻¹.realImagShift w : ℂ) * I) =
        realEulerFactor (χ.realParity w) (1 - (s + (χ.realImagShift w : ℂ) * I)) := by
    rw [SLocalUnitaryChar.realParity_inv, SLocalUnitaryChar.realImagShift_inv, Complex.ofReal_neg]
    congr 1; ring
  have h1s_comp (w : {w : InfinitePlace F // w.IsComplex}) :
      complexEulerFactor (χ⁻¹.complexAngularFreq w) (1 - s + (χ⁻¹.complexImagShift w : ℂ) * I) =
        complexEulerFactor (-χ.complexAngularFreq w)
          (1 - (s + (χ.complexImagShift w : ℂ) * I)) := by
    rw [SLocalUnitaryChar.complexAngularFreq_inv, SLocalUnitaryChar.complexImagShift_inv,
      Complex.ofReal_neg]
    congr 1; ring
  simp_rw [h1s_real, h1s_comp, realLocalRho_def, complexLocalRho_def, div_eq_mul_inv,
    Finset.prod_mul_distrib]
  rw [mul_inv, Finset.prod_inv_distrib, Finset.prod_inv_distrib]
  ring

/-- Product factorization of `archLocalRho` in terms of `deligneRatioReal` and
`deligneRatioComplex`. -/
theorem archLocalRho_eq_prod_deligneRatio (χ : SLocalUnitaryChar F S_f) (s : ℂ) :
    archLocalRho χ s = archLocalEpsilon χ *
      ((∏ᶠ w : {w : InfinitePlace F // w.IsReal},
        deligneRatioReal (χ.realParity w) (s + (χ.realImagShift w : ℂ) * I)) *
      ∏ᶠ w : {w : InfinitePlace F // w.IsComplex},
        deligneRatioComplex (χ.complexAngularFreq w).natAbs
          (s + (χ.complexImagShift w : ℂ) * I)) := by
  classical
  rw [archLocalRho_eq_prod, archLocalEpsilon_def]
  simp only [finprod_eq_prod_of_fintype]
  have hreal (w : {w : InfinitePlace F // w.IsReal}) :
      realLocalRho (χ.realParity w) (s + (χ.realImagShift w : ℂ) * I) =
        realLocalEpsilon (χ.realParity w) *
          deligneRatioReal (χ.realParity w) (s + (χ.realImagShift w : ℂ) * I) := by
    rw [realLocalRho_def, deligneRatioReal_def, realEulerFactor_def, realEulerFactor_def]
  have hcomp (w : {w : InfinitePlace F // w.IsComplex}) :
      complexLocalRho (χ.complexAngularFreq w) (s + (χ.complexImagShift w : ℂ) * I) =
        complexLocalEpsilon (χ.complexAngularFreq w) *
          deligneRatioComplex (χ.complexAngularFreq w).natAbs
            (s + (χ.complexImagShift w : ℂ) * I) := by
    rw [complexLocalRho_def, deligneRatioComplex_def, complexEulerFactor_def,
      complexEulerFactor_def, Int.cast_neg, abs_neg]
    have hnat : ((|χ.complexAngularFreq w| : ℝ) : ℂ) = ((χ.complexAngularFreq w).natAbs : ℂ) := by
      have h1 : (|χ.complexAngularFreq w| : ℝ) = ((χ.complexAngularFreq w).natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact_mod_cast h1
    congr 2 <;> rw [hnat]
  simp_rw [hreal, hcomp, Finset.prod_mul_distrib]
  ring

/-- The archimedean rho factor `archLocalRho χ` is complex analytic on `{s | 0 < s.re}`. -/
theorem analyticOnNhd_archLocalRho_re_pos (χ : SLocalUnitaryChar F S_f) :
    AnalyticOnNhd ℂ (archLocalRho χ) {s : ℂ | 0 < s.re} := by
  have hfun : archLocalRho χ = fun s ↦
      archLocalEpsilon χ * (archEulerFactor χ s * (archEulerFactor χ⁻¹ (1 - s))⁻¹) :=
    funext fun s ↦ by rw [archLocalRho_def, div_eq_mul_inv]
  rw [hfun]
  have hinv_an : AnalyticOnNhd ℂ (fun s ↦ (archEulerFactor χ⁻¹ (1 - s))⁻¹) {s : ℂ | 0 < s.re} :=
    (((differentiable_archEulerFactor_inv χ⁻¹).comp
      ((differentiable_const 1).sub differentiable_id)).differentiableOn.analyticOnNhd
      isOpen_univ).mono (subset_univ _)
  exact analyticOnNhd_const.mul ((analyticOnNhd_archEulerFactor_re_pos χ).mul hinv_an)

/-- Involution identity for `archLocalRho` on `0 < s.re < 1`:
`archLocalRho χ s * archLocalRho χ⁻¹ (1 - s) = χ (-1_∞, 1)`. -/
theorem archLocalRho_mul_one_sub (χ : SLocalUnitaryChar F S_f) {s : ℂ}
    (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    archLocalRho χ s * archLocalRho χ⁻¹ (1 - s) =
      (χ ((-1 : (InfiniteAdeleRing F)ˣ), (1 : ∀ v : S_f, (v.1.adicCompletion F)ˣ)) : ℂ) := by
  have hs' : 0 < (1 - s).re := by simp [hs₁]
  have hLs := archEulerFactor_ne_zero_of_re_pos χ hs₀
  have hLs' := archEulerFactor_ne_zero_of_re_pos χ⁻¹ hs'
  rw [archLocalRho_def, archLocalRho_def, inv_inv, sub_sub_cancel]
  calc archLocalEpsilon χ * (archEulerFactor χ s / archEulerFactor χ⁻¹ (1 - s)) *
        (archLocalEpsilon χ⁻¹ * (archEulerFactor χ⁻¹ (1 - s) / archEulerFactor χ s))
      = (archLocalEpsilon χ * archLocalEpsilon χ⁻¹) *
          ((archEulerFactor χ s / archEulerFactor χ⁻¹ (1 - s)) *
            (archEulerFactor χ⁻¹ (1 - s) / archEulerFactor χ s)) := by ring
    _ = (archLocalEpsilon χ * archLocalEpsilon χ⁻¹) * 1 := by
          congr 1; field_simp [hLs, hLs']
    _ = _ := by rw [mul_one, archLocalEpsilon_mul_inv]

/-- Critical-line `U(1)` unitarity of `archLocalRho`:
`‖archLocalRho χ (1 / 2 + τ * I)‖ = 1` for every `τ : ℝ`. -/
theorem norm_archLocalRho_half (χ : SLocalUnitaryChar F S_f) (τ : ℝ) :
    ‖archLocalRho χ ((1 / 2 : ℂ) + (τ : ℂ) * I)‖ = 1 := by
  classical
  rw [archLocalRho_eq_prod_deligneRatio, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
    norm_mul, norm_archLocalEpsilon, one_mul, norm_mul, norm_prod, norm_prod]
  have h1 : (∏ w : {w : InfinitePlace F // w.IsReal},
      ‖deligneRatioReal (χ.realParity w) ((1 / 2 : ℂ) + (τ : ℂ) * I +
        (χ.realImagShift w : ℂ) * I)‖) = 1 :=
    Finset.prod_eq_one fun w _ ↦ by
      rw [show (1 / 2 : ℂ) + (τ : ℂ) * I + (χ.realImagShift w : ℂ) * I =
        (1 / 2 : ℂ) + ((τ + χ.realImagShift w : ℝ) : ℂ) * I by push_cast; ring]
      exact norm_deligneRatioReal_half (χ.realParity w) (τ + χ.realImagShift w)
  have h2 : (∏ w : {w : InfinitePlace F // w.IsComplex},
      ‖deligneRatioComplex (χ.complexAngularFreq w).natAbs ((1 / 2 : ℂ) + (τ : ℂ) * I +
        (χ.complexImagShift w : ℂ) * I)‖) = 1 :=
    Finset.prod_eq_one fun w _ ↦ by
      rw [show (1 / 2 : ℂ) + (τ : ℂ) * I + (χ.complexImagShift w : ℂ) * I =
        (1 / 2 : ℂ) + ((τ + χ.complexImagShift w : ℝ) : ℂ) * I by push_cast; ring]
      exact norm_deligneRatioComplex_half (χ.complexAngularFreq w).natAbs (τ + χ.complexImagShift w)
  rw [h1, h2, one_mul]

end EulerEpsilonRho

/-! ### 2. Iterated-Derivative Product and Shift Bounds (Theorem 3.3.1.5, Archimedean Part) -/

section VerticalDerivativeBounds

private lemma contDiffAt_of_analyticOnNhd {f : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) {z : ℂ} (hz : z ∈ U) (k : ℕ) :
    ContDiffAt ℂ k f z :=
  (hf z hz).contDiffAt.of_le le_top

private lemma analyticOnNhd_iteratedDeriv {f : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) : ∀ k : ℕ, AnalyticOnNhd ℂ (iteratedDeriv k f) U
  | 0 => by simpa [iteratedDeriv_zero] using hf
  | k + 1 => fun z hz ↦ by
      rw [iteratedDeriv_succ]
      exact (analyticOnNhd_iteratedDeriv hf k z hz).deriv

/-- Product transfer for vertical-line `k`-th derivative bounds of the form
`C * |τ| ^ p * (log |τ|) ^ k` on `2 ≤ |τ|`. -/
theorem exists_vertical_iteratedDeriv_mul_log_bound {f g : ℂ → ℂ} {U : Set ℂ} {σ pf pg : ℝ}
    (hU : ∀ τ : ℝ, 2 ≤ |τ| → ((σ : ℂ) + (τ : ℂ) * I) ∈ U)
    (hfA : AnalyticOnNhd ℂ f U) (hgA : AnalyticOnNhd ℂ g U)
    (hfB : ∀ j : ℕ, ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv j f ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ C * |τ| ^ pf * (Real.log |τ|) ^ j)
    (hgB : ∀ j : ℕ, ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv j g ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ C * |τ| ^ pg * (Real.log |τ|) ^ j)
    (k : ℕ) :
    ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv k (fun z ↦ f z * g z) ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
        C * |τ| ^ (pf + pg) * (Real.log |τ|) ^ k := by
  choose C₁ hC₁_pos hC₁ using hfB
  choose C₂ hC₂_pos hC₂ using hgB
  let term : ℕ → ℝ := fun j ↦ (k.choose j : ℝ) * C₁ j * C₂ (k - j)
  set C : ℝ := ∑ j ∈ Finset.range (k + 1), term j
  have hC_pos : 0 < C := by
    have h0 : 0 < term 0 := by
      dsimp only [term]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
      exact mul_pos (hC₁_pos 0) (hC₂_pos k)
    have hle : term 0 ≤ C :=
      Finset.single_le_sum (f := term) (fun j _ ↦ by
        dsimp only [term]; have := (hC₁_pos j).le; have := (hC₂_pos (k - j)).le; positivity)
        (Finset.mem_range.mpr (Nat.succ_pos k))
    linarith
  refine ⟨C, hC_pos, fun τ hτ ↦ ?_⟩
  set s : ℂ := (σ : ℂ) + (τ : ℂ) * I
  have hτ_pos : 0 < |τ| := by linarith
  have hlog_nn : 0 ≤ Real.log |τ| := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le.trans
    (Real.log_le_log two_pos hτ)
  change ‖iteratedDeriv k (f * g) s‖ ≤ _
  rw [iteratedDeriv_mul (contDiffAt_of_analyticOnNhd hfA (hU τ hτ) k)
    (contDiffAt_of_analyticOnNhd hgA (hU τ hτ) k)]
  refine (norm_sum_le _ _).trans ?_
  have hterm (j : ℕ) (hj : j ∈ Finset.range (k + 1)) :
      ‖(k.choose j : ℂ) * iteratedDeriv j f s * iteratedDeriv (k - j) g s‖ ≤
        term j * |τ| ^ (pf + pg) * (Real.log |τ|) ^ k := by
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    dsimp only [term]
    calc (k.choose j : ℝ) * ‖iteratedDeriv j f s‖ * ‖iteratedDeriv (k - j) g s‖
        ≤ (k.choose j : ℝ) * (C₁ j * |τ| ^ pf * (Real.log |τ|) ^ j) *
            (C₂ (k - j) * |τ| ^ pg * (Real.log |τ|) ^ (k - j)) := by
          have := (hC₁_pos j).le; have := (hC₂_pos (k - j)).le
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hC₁ j τ hτ) (Nat.cast_nonneg _))
            (hC₂ (k - j) τ hτ) (norm_nonneg _) (by positivity)
      _ = ((k.choose j : ℝ) * C₁ j * C₂ (k - j)) * (|τ| ^ pf * |τ| ^ pg) *
            ((Real.log |τ|) ^ j * (Real.log |τ|) ^ (k - j)) := by ring
      _ = ((k.choose j : ℝ) * C₁ j * C₂ (k - j)) * |τ| ^ (pf + pg) * (Real.log |τ|) ^ k := by
          rw [← Real.rpow_add hτ_pos, ← pow_add, show j + (k - j) = k by omega]
  calc ∑ j ∈ Finset.range (k + 1),
          ‖(k.choose j : ℂ) * iteratedDeriv j f s * iteratedDeriv (k - j) g s‖
      ≤ ∑ j ∈ Finset.range (k + 1),
          (term j * |τ| ^ (pf + pg) * (Real.log |τ|) ^ k) :=
        Finset.sum_le_sum hterm
    _ = C * |τ| ^ (pf + pg) * (Real.log |τ|) ^ k := by
        simp_rw [← Finset.sum_mul]; rfl

/-- Multiplying a vertical-line `C₁ * |τ| ^ p * (log |τ|) ^ j` bound by a uniform `τ`-independent
derivative bound `C₂ j` preserves the `C * |τ| ^ p * (log |τ|) ^ k` growth rate on `2 ≤ |τ|`. -/
theorem exists_vertical_iteratedDeriv_mul_const_log_bound {f g : ℂ → ℂ} {U : Set ℂ} {σ p : ℝ}
    (hU : ∀ τ : ℝ, 2 ≤ |τ| → ((σ : ℂ) + (τ : ℂ) * I) ∈ U)
    (hfA : AnalyticOnNhd ℂ f U) (hgA : AnalyticOnNhd ℂ g U)
    (hfB : ∀ j : ℕ, ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv j f ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ C * |τ| ^ p * (Real.log |τ|) ^ j)
    (hgB : ∀ j : ℕ, ∃ C ≥ 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv j g ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ C)
    (k : ℕ) :
    ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv k (fun z ↦ f z * g z) ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
        C * |τ| ^ p * (Real.log |τ|) ^ k := by
  have hgB' : ∀ j : ℕ, ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv j g ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ C * |τ| ^ (0 : ℝ) * (Real.log |τ|) ^ j := by
    intro j
    obtain ⟨C₂, hC₂_nn, hC₂⟩ := hgB j
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨(C₂ + 1) * (Real.log 2)⁻¹ ^ j, by positivity, fun τ hτ ↦ ?_⟩
    have hlog_ge : 1 ≤ (Real.log 2)⁻¹ * Real.log |τ| := by
      rw [inv_mul_eq_div, one_le_div hlog2]
      exact Real.log_le_log two_pos hτ
    have hpow_ge : 1 ≤ (Real.log 2)⁻¹ ^ j * (Real.log |τ|) ^ j := by
      rw [← mul_pow]
      exact one_le_pow₀ hlog_ge
    rw [Real.rpow_zero, mul_one, mul_assoc]
    calc ‖iteratedDeriv j g ((σ : ℂ) + (τ : ℂ) * I)‖
        ≤ C₂ + 1 := (hC₂ τ hτ).trans (by linarith)
      _ = (C₂ + 1) * 1 := (mul_one _).symm
      _ ≤ (C₂ + 1) * ((Real.log 2)⁻¹ ^ j * (Real.log |τ|) ^ j) :=
          mul_le_mul_of_nonneg_left hpow_ge (by positivity)
  simpa only [add_zero] using
    exists_vertical_iteratedDeriv_mul_log_bound hU hfA hgA hfB hgB' k

private lemma analyticOnNhd_finprod_set {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ)
    {U : Set ℂ} (hfA : ∀ i ∈ S, AnalyticOnNhd ℂ (f i) U) :
    AnalyticOnNhd ℂ (fun z ↦ ∏ i ∈ S, f i z) U := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact analyticOnNhd_const
  | @insert i S hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hfA i (Finset.mem_insert_self i S)).mul
      (ih fun j hj ↦ hfA j (Finset.mem_insert_of_mem hj))

/-- Finite-product transfer for vertical-line `k`-th derivative bounds of the form
`C * |τ| ^ (∑ i ∈ S, p i) * (log |τ|) ^ k` on `2 ≤ |τ|`. -/
theorem exists_vertical_iteratedDeriv_finprod_log_bound {ι : Type*} (S : Finset ι)
    (f : ι → ℂ → ℂ) (p : ι → ℝ) {U : Set ℂ} {σ : ℝ}
    (hU : ∀ τ : ℝ, 2 ≤ |τ| → ((σ : ℂ) + (τ : ℂ) * I) ∈ U)
    (hfA : ∀ i ∈ S, AnalyticOnNhd ℂ (f i) U)
    (hfB : ∀ i ∈ S, ∀ j : ℕ, ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv j (f i) ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ C * |τ| ^ (p i) * (Real.log |τ|) ^ j)
    (k : ℕ) :
    ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv k (fun z ↦ ∏ i ∈ S, f i z) ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
        C * |τ| ^ (∑ i ∈ S, p i) * (Real.log |τ|) ^ k := by
  classical
  induction S using Finset.induction_on generalizing k with
  | empty =>
    refine ⟨1, one_pos, fun τ hτ ↦ ?_⟩
    simp only [Finset.prod_empty, Finset.sum_empty, Real.rpow_zero, mul_one, iteratedDeriv_const]
    cases k with
    | zero => simp
    | succ k =>
      have hlog : 0 ≤ Real.log |τ| := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le.trans
        (Real.log_le_log two_pos hτ)
      rw [ite_eq_right (Nat.succ_ne_zero k), norm_zero]
      exact mul_nonneg zero_le_one (pow_nonneg hlog (k + 1))
  | @insert i S hi ih =>
    have hfA_S : ∀ a ∈ S, AnalyticOnNhd ℂ (f a) U := fun a ha ↦
      hfA a (Finset.mem_insert_of_mem ha)
    have hfB_S : ∀ a ∈ S, ∀ j : ℕ, ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
        ‖iteratedDeriv j (f a) ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ C * |τ| ^ (p a) * (Real.log |τ|) ^ j :=
      fun a ha ↦ hfB a (Finset.mem_insert_of_mem ha)
    simp_rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact exists_vertical_iteratedDeriv_mul_log_bound hU
      (hfA i (Finset.mem_insert_self i S)) (analyticOnNhd_finprod_set S f hfA_S)
      (hfB i (Finset.mem_insert_self i S)) (fun j ↦ ih hfA_S hfB_S j) k

private lemma exists_bound_on_abs_Icc_arch {f : ℝ → ℝ} {a R : ℝ}
    (h1 : ContinuousOn f (Icc a R)) (h2 : ContinuousOn f (Icc (-R) (-a))) :
    ∃ M ≥ 0, ∀ t : ℝ, a ≤ |t| → |t| ≤ R → f t ≤ M := by
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn h1
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn h2
  refine ⟨max (max M₁ M₂) 0, le_max_right _ _, fun t ha hR ↦ ?_⟩
  rcases le_or_gt 0 t with ht0 | ht0
  · have hb := hM₁ t ⟨by rwa [abs_of_nonneg ht0] at ha, by rwa [abs_of_nonneg ht0] at hR⟩
    exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hb).trans
      ((le_max_left _ _).trans (le_max_left _ _)))
  · have hb := hM₂ t ⟨by linarith [abs_of_neg ht0], by linarith [abs_of_neg ht0]⟩
    exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hb).trans
      ((le_max_right _ _).trans (le_max_left _ _)))

/-- Imaginary-shift transfer for vertical-line `k`-th derivative bounds on `{z | 0 < z.re}`:
if `f` is analytic on `{0 < Re z}` and satisfies `O(|τ|^p * (log |τ|)^k)` at `Re z = σ > 0`,
then `z ↦ f (z + t₀ * I)` satisfies the same asymptotic on `2 ≤ |τ|`. -/
theorem exists_vertical_iteratedDeriv_shift_log_bound {f : ℂ → ℂ} {σ p : ℝ} (hσ : 0 < σ)
    (hfA : AnalyticOnNhd ℂ f {z : ℂ | 0 < z.re}) (k : ℕ)
    (hfB : ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv k f ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ C * |τ| ^ p * (Real.log |τ|) ^ k)
    (t₀ : ℝ) :
    ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv k (fun z : ℂ ↦ f (z + (t₀ : ℂ) * I)) ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
        C * |τ| ^ p * (Real.log |τ|) ^ k := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := hfB
  set R : ℝ := max 2 (2 * |t₀| + 4)
  have hcont : Continuous fun τ : ℝ ↦
      ‖iteratedDeriv k (fun z : ℂ ↦ f (z + (t₀ : ℂ) * I)) ((σ : ℂ) + (τ : ℂ) * I)‖ := by
    have hadd : AnalyticOnNhd ℂ (fun w : ℂ ↦ w + (t₀ : ℂ) * I) {z : ℂ | 0 < z.re} :=
      fun _ _ ↦ analyticAt_id.add analyticAt_const
    have hfshift : AnalyticOnNhd ℂ (fun z : ℂ ↦ f (z + (t₀ : ℂ) * I)) {z : ℂ | 0 < z.re} :=
      fun z hz ↦ (hfA _ (by simpa using hz)).comp (hadd z hz)
    have hiter := analyticOnNhd_iteratedDeriv hfshift k
    refine Continuous.norm (hiter.continuousOn.comp_continuous
      (by fun_prop : Continuous fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * I) fun t ↦ by simp [hσ])
  let q : ℝ → ℝ := fun τ ↦
    ‖iteratedDeriv k (fun z : ℂ ↦ f (z + (t₀ : ℂ) * I)) ((σ : ℂ) + (τ : ℂ) * I)‖ /
      (|τ| ^ p * (Real.log |τ|) ^ k)
  have hq_cont (u v : ℝ) (h0 : ∀ τ ∈ Icc u v, 2 ≤ |τ|) : ContinuousOn q (Icc u v) := by
    refine ContinuousOn.div hcont.continuousOn ?_ (fun τ hτ ↦ by
      have h2 := h0 τ hτ
      have hlog : 0 < Real.log |τ| := lt_of_lt_of_le (Real.log_pos (by norm_num))
        (Real.log_le_log two_pos h2)
      exact mul_ne_zero (Real.rpow_pos_of_pos (by linarith) _).ne' (pow_ne_zero k hlog.ne'))
    refine ContinuousOn.mul ?_ ?_
    · exact ContinuousOn.rpow continuous_abs.continuousOn continuousOn_const
        (fun τ hτ ↦ Or.inl (by linarith [h0 τ hτ]))
    · exact (Real.continuousOn_log.comp continuous_abs.continuousOn
        (fun τ hτ ↦ (by have h2 := h0 τ hτ; linarith : (0 : ℝ) < |τ|).ne')).pow k
  obtain ⟨M, _, hM⟩ := exists_bound_on_abs_Icc_arch
    (hq_cont 2 R fun τ hτ ↦ by rw [abs_of_nonneg (by linarith [hτ.1])]; exact hτ.1)
    (hq_cont (-R) (-2) fun τ hτ ↦ by rw [abs_of_neg (by linarith [hτ.2])]; linarith [hτ.2])
  set C_tail : ℝ := C₀ * (2 : ℝ) ^ |p| * (2 : ℝ) ^ k
  set C : ℝ := max M C_tail
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C, hC_pos, fun τ hτ ↦ ?_⟩
  have hlog_pos : 0 < Real.log |τ| := lt_of_lt_of_le (Real.log_pos (by norm_num))
    (Real.log_le_log two_pos hτ)
  have hden_pos : 0 < |τ| ^ p * (Real.log |τ|) ^ k :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) _) (pow_pos hlog_pos k)
  rcases le_total |τ| R with hleR | hgeR
  · rw [mul_assoc]
    exact ((div_le_iff₀ hden_pos).mp (hM τ hτ hleR)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hden_pos.le)
  · have hτ_ge : 2 * |t₀| + 4 ≤ |τ| := (le_max_right 2 (2 * |t₀| + 4)).trans hgeR
    have hshift_ge2 : 2 ≤ |τ + t₀| := by
      have htri : |τ| - |t₀| ≤ |τ + t₀| := by
        simpa [sub_neg_eq_add] using abs_sub_abs_le_abs_sub τ (-t₀)
      linarith [abs_nonneg t₀]
    have hshift_lo : |τ| / 2 ≤ |τ + t₀| := by
      have htri : |τ| - |t₀| ≤ |τ + t₀| := by
        simpa [sub_neg_eq_add] using abs_sub_abs_le_abs_sub τ (-t₀)
      linarith
    have hshift_hi : |τ + t₀| ≤ 2 * |τ| := by linarith [abs_add_le τ t₀, abs_nonneg t₀]
    have hs_an : AnalyticAt ℂ f (((σ : ℂ) + (τ : ℂ) * I) + (t₀ : ℂ) * I) :=
      hfA _ (by simp [hσ])
    have heq_deriv :
        iteratedDeriv k (fun z : ℂ ↦ f (z + (t₀ : ℂ) * I)) ((σ : ℂ) + (τ : ℂ) * I) =
          iteratedDeriv k f ((σ : ℂ) + ((τ + t₀ : ℝ) : ℂ) * I) := by
      have hfun : (fun z : ℂ ↦ f (z + (t₀ : ℂ) * I)) =
          fun z : ℂ ↦ f ((1 : ℂ) * z + (t₀ : ℂ) * I) := funext fun z ↦ by rw [one_mul]
      rw [hfun]
      have hc := iteratedDeriv_comp_affine (1 : ℂ) ((t₀ : ℂ) * I) ((σ : ℂ) + (τ : ℂ) * I) k
        (by simpa only [one_mul] using hs_an.contDiffAt.of_le le_top)
      rw [one_pow, one_mul] at hc
      have harg : (1 : ℂ) * ((σ : ℂ) + (τ : ℂ) * I) + (t₀ : ℂ) * I =
          (σ : ℂ) + ((τ + t₀ : ℝ) : ℂ) * I := by push_cast; ring
      exact hc.trans (congrArg (iteratedDeriv k f) harg)
    have hrpow_le : |τ + t₀| ^ p ≤ (2 : ℝ) ^ |p| * |τ| ^ p := by
      rcases le_or_gt 0 p with hp0 | hp0
      · calc |τ + t₀| ^ p ≤ (2 * |τ|) ^ p := Real.rpow_le_rpow (abs_nonneg _) hshift_hi hp0
          _ = (2 : ℝ) ^ p * |τ| ^ p := Real.mul_rpow zero_le_two (abs_nonneg τ)
          _ ≤ (2 : ℝ) ^ |p| * |τ| ^ p := mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le one_le_two (le_abs_self p))
              (Real.rpow_nonneg (abs_nonneg τ) _)
      · calc |τ + t₀| ^ p ≤ (|τ| / 2) ^ p :=
              Real.rpow_le_rpow_of_nonpos (by linarith) hshift_lo hp0.le
          _ = (2 : ℝ) ^ (-p) * |τ| ^ p := by
              rw [Real.div_rpow (abs_nonneg τ) zero_le_two, div_eq_inv_mul,
                ← Real.rpow_neg zero_le_two]
          _ ≤ (2 : ℝ) ^ |p| * |τ| ^ p := mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_abs p))
              (Real.rpow_nonneg (abs_nonneg τ) _)
    have hlog_le : (Real.log |τ + t₀|) ^ k ≤ (2 : ℝ) ^ k * (Real.log |τ|) ^ k := by
      have hlog1 : Real.log |τ + t₀| ≤ 2 * Real.log |τ| := by
        calc Real.log |τ + t₀| ≤ Real.log (2 * |τ|) := Real.log_le_log (by linarith) hshift_hi
          _ = Real.log 2 + Real.log |τ| := Real.log_mul two_ne_zero (by linarith)
          _ ≤ Real.log |τ| + Real.log |τ| := by gcongr
          _ = 2 * Real.log |τ| := by ring
      rw [← mul_pow]
      exact pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog1 k
    rw [heq_deriv]
    calc ‖iteratedDeriv k f ((σ : ℂ) + ((τ + t₀ : ℝ) : ℂ) * I)‖
        ≤ C₀ * |τ + t₀| ^ p * (Real.log |τ + t₀|) ^ k := hC₀ (τ + t₀) hshift_ge2
      _ ≤ C₀ * ((2 : ℝ) ^ |p| * |τ| ^ p) * ((2 : ℝ) ^ k * (Real.log |τ|) ^ k) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrpow_le hC₀_pos.le) hlog_le
            (pow_nonneg (Real.log_nonneg (by linarith)) k) (by positivity)
      _ ≤ C_tail * |τ| ^ p * (Real.log |τ|) ^ k := by dsimp only [C_tail]; exact le_of_eq (by ring)
      _ ≤ C * |τ| ^ p * (Real.log |τ|) ^ k := by
          gcongr; exact le_max_right M C_tail

private lemma analyticOnNhd_deligneRatioReal (ε : ZMod 2) :
    AnalyticOnNhd ℂ (deligneRatioReal ε) {z : ℂ | 0 < z.re} := by
  have hfun : deligneRatioReal ε = fun z ↦
      realEulerFactor ε z * (realEulerFactor ε (1 - z))⁻¹ :=
    funext fun z ↦ by
      rw [deligneRatioReal_def, realEulerFactor_def, realEulerFactor_def, div_eq_mul_inv]
  rw [hfun]
  have h1 : AnalyticOnNhd ℂ (realEulerFactor ε) {z : ℂ | 0 < z.re} := by
    have heq : realEulerFactor ε = fun z ↦ ((realEulerFactor ε z)⁻¹)⁻¹ :=
      funext fun _ ↦ (inv_inv _).symm
    rw [heq]
    exact DifferentiableOn.analyticOnNhd (fun z hz ↦ ((differentiable_realEulerFactor_inv ε z).inv
      (inv_ne_zero (realEulerFactor_ne_zero_of_re_pos ε hz))).differentiableWithinAt)
      (isOpen_lt continuous_const Complex.continuous_re)
  have h2 : AnalyticOnNhd ℂ (fun z ↦ (realEulerFactor ε (1 - z))⁻¹) {z : ℂ | 0 < z.re} :=
    (((differentiable_realEulerFactor_inv ε).comp
      ((differentiable_const 1).sub differentiable_id)).differentiableOn.analyticOnNhd
      isOpen_univ).mono (subset_univ _)
  exact h1.mul h2

private lemma analyticOnNhd_deligneRatioComplex (n : ℕ) :
    AnalyticOnNhd ℂ (deligneRatioComplex n) {z : ℂ | 0 < z.re} := by
  have hfun : deligneRatioComplex n = fun z ↦
      complexEulerFactor (n : ℤ) z * (complexEulerFactor (n : ℤ) (1 - z))⁻¹ :=
    funext fun z ↦ by
      rw [deligneRatioComplex_def, complexEulerFactor_def, complexEulerFactor_def,
        div_eq_mul_inv]
      have hnat : ((|(n : ℤ)| : ℝ) : ℂ) = (n : ℂ) := by
        rw [← Int.cast_abs, Int.abs_natCast]; push_cast; rfl
      rw [hnat]
  rw [hfun]
  have h1 : AnalyticOnNhd ℂ (complexEulerFactor (n : ℤ)) {z : ℂ | 0 < z.re} := by
    have heq : complexEulerFactor (n : ℤ) = fun z ↦ ((complexEulerFactor (n : ℤ) z)⁻¹)⁻¹ :=
      funext fun _ ↦ (inv_inv _).symm
    rw [heq]
    exact DifferentiableOn.analyticOnNhd
      (fun z hz ↦ ((differentiable_complexEulerFactor_inv (n : ℤ) z).inv
        (inv_ne_zero (complexEulerFactor_ne_zero_of_re_pos (n : ℤ) hz))).differentiableWithinAt)
      (isOpen_lt continuous_const Complex.continuous_re)
  have h2 : AnalyticOnNhd ℂ (fun z ↦ (complexEulerFactor (n : ℤ) (1 - z))⁻¹) {z : ℂ | 0 < z.re} :=
    (((differentiable_complexEulerFactor_inv (n : ℤ)).comp
      ((differentiable_const 1).sub differentiable_id)).differentiableOn.analyticOnNhd
      isOpen_univ).mono (subset_univ _)
  exact h1.mul h2

/-- **Theorem 3.3.1.5 (archimedean part)**: for every `χ : SLocalUnitaryChar F S_f`, every
vertical line `Re s = σ > 0`, and every derivative order `k : ℕ`, there exists `C > 0` such that
`‖iteratedDeriv k (archLocalRho χ) (σ + τ * I)‖ ≤ C * |τ|^((σ - 1/2)[F:ℚ]) * (log |τ|)^k`
for all `τ ∈ ℝ` with `2 ≤ |τ|`. -/
theorem exists_vertical_iteratedDeriv_archLocalRho_bound
    {F : Type*} [Field F] [NumberField F] {S_f : Finset (HeightOneSpectrum (𝓞 F))}
    (χ : SLocalUnitaryChar F S_f) {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv k (archLocalRho χ) ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
        C * |τ| ^ ((Module.finrank ℚ F : ℝ) * (σ - 1 / 2)) * (Real.log |τ|) ^ k := by
  classical
  let fR : {w : InfinitePlace F // w.IsReal} → ℂ → ℂ := fun w s ↦
    deligneRatioReal (χ.realParity w) (s + (χ.realImagShift w : ℂ) * I)
  let fC : {w : InfinitePlace F // w.IsComplex} → ℂ → ℂ := fun w s ↦
    deligneRatioComplex (χ.complexAngularFreq w).natAbs (s + (χ.complexImagShift w : ℂ) * I)
  have hfR_an : ∀ w ∈ (Finset.univ : Finset {w : InfinitePlace F // w.IsReal}),
      AnalyticOnNhd ℂ (fR w) {z : ℂ | 0 < z.re} := fun w _ z hz ↦ by
    have hadd : AnalyticAt ℂ (fun s : ℂ ↦ s + (χ.realImagShift w : ℂ) * I) z :=
      analyticAt_id.add analyticAt_const
    exact (analyticOnNhd_deligneRatioReal (χ.realParity w) _ (by simpa using hz)).comp hadd
  have hfC_an : ∀ w ∈ (Finset.univ : Finset {w : InfinitePlace F // w.IsComplex}),
      AnalyticOnNhd ℂ (fC w) {z : ℂ | 0 < z.re} := fun w _ z hz ↦ by
    have hadd : AnalyticAt ℂ (fun s : ℂ ↦ s + (χ.complexImagShift w : ℂ) * I) z :=
      analyticAt_id.add analyticAt_const
    exact (analyticOnNhd_deligneRatioComplex (χ.complexAngularFreq w).natAbs _
      (by simpa using hz)).comp hadd
  have hfR_B : ∀ w ∈ (Finset.univ : Finset {w : InfinitePlace F // w.IsReal}), ∀ j : ℕ,
      ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
        ‖iteratedDeriv j (fR w) ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
          C * |τ| ^ (σ - 1 / 2) * (Real.log |τ|) ^ j := fun w _ j ↦
    exists_vertical_iteratedDeriv_shift_log_bound hσ
      (analyticOnNhd_deligneRatioReal (χ.realParity w)) j
      (exists_vertical_iteratedDeriv_deligneRatioReal_bound (χ.realParity w) σ j)
      (χ.realImagShift w)
  have hfC_B : ∀ w ∈ (Finset.univ : Finset {w : InfinitePlace F // w.IsComplex}), ∀ j : ℕ,
      ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
        ‖iteratedDeriv j (fC w) ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
          C * |τ| ^ (2 * σ - 1) * (Real.log |τ|) ^ j := fun w _ j ↦
    exists_vertical_iteratedDeriv_shift_log_bound hσ
      (analyticOnNhd_deligneRatioComplex (χ.complexAngularFreq w).natAbs) j
      (exists_vertical_iteratedDeriv_deligneRatioComplex_bound (χ.complexAngularFreq w).natAbs σ j)
      (χ.complexImagShift w)
  have hprod := exists_vertical_iteratedDeriv_mul_log_bound
    (U := {z : ℂ | 0 < z.re}) (σ := σ)
    (pf := ∑ _w : {w : InfinitePlace F // w.IsReal}, (σ - 1 / 2))
    (pg := ∑ _w : {w : InfinitePlace F // w.IsComplex}, (2 * σ - 1))
    (fun _ _ ↦ by simp [hσ])
    (analyticOnNhd_finprod_set Finset.univ fR hfR_an)
    (analyticOnNhd_finprod_set Finset.univ fC hfC_an)
    (fun j ↦ exists_vertical_iteratedDeriv_finprod_log_bound Finset.univ fR
      (fun _ ↦ σ - 1 / 2) (fun _ _ ↦ by simp [hσ]) hfR_an hfR_B j)
    (fun j ↦ exists_vertical_iteratedDeriv_finprod_log_bound Finset.univ fC
      (fun _ ↦ 2 * σ - 1) (fun _ _ ↦ by simp [hσ]) hfC_an hfC_B j)
    k
  obtain ⟨C, hC_pos, hC⟩ := hprod
  have hexp :
      (∑ _w : {w : InfinitePlace F // w.IsReal}, (σ - 1 / 2)) +
        (∑ _w : {w : InfinitePlace F // w.IsComplex}, (2 * σ - 1)) =
      (Module.finrank ℚ F : ℝ) * (σ - 1 / 2) := by
    rw [Finset.sum_const, Finset.card_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      nsmul_eq_mul, show Fintype.card {w : InfinitePlace F // w.IsReal} =
        InfinitePlace.nrRealPlaces F from rfl,
      show Fintype.card {w : InfinitePlace F // w.IsComplex} =
        InfinitePlace.nrComplexPlaces F from rfl,
      ← InfinitePlace.card_add_two_mul_card_eq_rank F]
    push_cast; ring
  have heq_fn : archLocalRho χ = fun z ↦
      archLocalEpsilon χ * ((∏ w : {w : InfinitePlace F // w.IsReal}, fR w z) *
        ∏ w : {w : InfinitePlace F // w.IsComplex}, fC w z) := by
    ext z
    rw [archLocalRho_eq_prod_deligneRatio, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  refine ⟨C, hC_pos, fun τ hτ ↦ ?_⟩
  rw [heq_fn, iteratedDeriv_const_mul_field, norm_mul, norm_archLocalEpsilon, one_mul]
  simpa only [hexp] using hC τ hτ

/-- Critical-line `k`-th derivative bound for `archLocalRho`: `O((log |τ|) ^ k)` on `2 ≤ |τ|`
along `Re s = 1 / 2`. -/
theorem exists_critical_iteratedDeriv_archLocalRho_bound
    {F : Type*} [Field F] [NumberField F] {S_f : Finset (HeightOneSpectrum (𝓞 F))}
    (χ : SLocalUnitaryChar F S_f) (k : ℕ) :
    ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv k (archLocalRho χ) ((1 / 2 : ℂ) + (τ : ℂ) * I)‖ ≤ C * (Real.log |τ|) ^ k := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_vertical_iteratedDeriv_archLocalRho_bound χ (σ := 1 / 2) (by norm_num) k
  refine ⟨C, hC_pos, fun τ hτ ↦ ?_⟩
  have h := hC τ hτ
  rw [show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by push_cast; rfl,
    show (Module.finrank ℚ F : ℝ) * (1 / 2 - 1 / 2) = 0 by ring, Real.rpow_zero, mul_one] at h
  exact h

/-- Polynomial vertical growth for `iteratedDeriv k (archLocalRho χ)` along any vertical line
`Re s = σ > 0` for all `τ : ℝ`. -/
theorem exists_vertical_archLocalRho_poly_bound
    {F : Type*} [Field F] [NumberField F] {S_f : Finset (HeightOneSpectrum (𝓞 F))}
    (χ : SLocalUnitaryChar F S_f) {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    ∃ (C : ℝ) (M : ℕ), 0 < C ∧ ∀ τ : ℝ,
      ‖iteratedDeriv k (archLocalRho χ) ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ C * (1 + |τ|) ^ M := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_vertical_iteratedDeriv_archLocalRho_bound χ hσ k
  set p : ℝ := (Module.finrank ℚ F : ℝ) * (σ - 1 / 2)
  set M : ℕ := ⌈max p 0⌉₊ + k
  have hcont : Continuous fun τ : ℝ ↦
      ‖iteratedDeriv k (archLocalRho χ) ((σ : ℂ) + (τ : ℂ) * I)‖ := by
    have hiter := analyticOnNhd_iteratedDeriv (analyticOnNhd_archLocalRho_re_pos χ) k
    refine Continuous.norm (hiter.continuousOn.comp_continuous
      (by fun_prop : Continuous fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * I) fun t ↦ by simp [hσ])
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.continuousOn (s := Icc (-2 : ℝ) 2))
  refine ⟨max C₀ (|B| + 1), M, lt_of_lt_of_le (by positivity) (le_max_right _ _), fun τ ↦ ?_⟩
  rcases le_total |τ| 2 with hle2 | hge2
  · have hτ_mem : τ ∈ Icc (-2 : ℝ) 2 := abs_le.mp hle2
    have hbd : ‖iteratedDeriv k (archLocalRho χ) ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ |B| + 1 :=
      (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hB τ hτ_mem).trans (by linarith [le_abs_self B]))
    have hpow1 : 1 ≤ (1 + |τ|) ^ M := one_le_pow₀ (by linarith [abs_nonneg τ])
    calc ‖iteratedDeriv k (archLocalRho χ) ((σ : ℂ) + (τ : ℂ) * I)‖
        ≤ |B| + 1 := hbd
      _ ≤ max C₀ (|B| + 1) * 1 := by rw [mul_one]; exact le_max_right _ _
      _ ≤ max C₀ (|B| + 1) * (1 + |τ|) ^ M :=
          mul_le_mul_of_nonneg_left hpow1 (le_max_right _ _ |>.trans' (by positivity))
  · have hlog_le : Real.log |τ| ≤ 1 + |τ| :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hlog_pow : (Real.log |τ|) ^ k ≤ (1 + |τ|) ^ k :=
      pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_le k
    have hp_le : p ≤ (⌈max p 0⌉₊ : ℝ) := (le_max_left p 0).trans (Nat.le_ceil _)
    have hrpow_le : |τ| ^ p ≤ (1 + |τ|) ^ ⌈max p 0⌉₊ :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hp_le).trans <| by
        rw [Real.rpow_natCast]
        exact pow_le_pow_left₀ (by linarith) (by linarith) _
    calc ‖iteratedDeriv k (archLocalRho χ) ((σ : ℂ) + (τ : ℂ) * I)‖
        ≤ C₀ * |τ| ^ p * (Real.log |τ|) ^ k := hC₀ τ hge2
      _ ≤ C₀ * (1 + |τ|) ^ ⌈max p 0⌉₊ * (1 + |τ|) ^ k :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrpow_le hC₀_pos.le) hlog_pow
            (pow_nonneg (Real.log_nonneg (by linarith)) k) (by positivity)
      _ = C₀ * (1 + |τ|) ^ M := by rw [mul_assoc, ← pow_add]
      _ ≤ max C₀ (|B| + 1) * (1 + |τ|) ^ M :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by linarith [abs_nonneg τ]) _)

end VerticalDerivativeBounds

/-! ### 3. Uniform Vertical-Strip Reciprocal Bound for `archEulerFactor` -/

section StripReciprocalBound

/-- Uniform vertical-strip upper bound for `(archEulerFactor χ (σ + t * I))⁻¹` on an arbitrary
strip `a₀ ≤ σ ≤ a₁` and all `t : ℝ`:
`‖(archEulerFactor χ (σ + t * I))⁻¹‖ ≤ C * (1 + |t|) ^ M * exp (([F : ℚ] * π / 4) * |t|)`. -/
theorem exists_strip_inv_archEulerFactor_bound
    {F : Type*} [Field F] [NumberField F] {S_f : Finset (HeightOneSpectrum (𝓞 F))}
    (χ : SLocalUnitaryChar F S_f) {a₀ a₁ : ℝ} (h : a₀ ≤ a₁) :
    ∃ (C : ℝ) (M : ℕ), 0 < C ∧ ∀ σ ∈ Set.Icc a₀ a₁, ∀ t : ℝ,
      ‖(archEulerFactor χ ((σ : ℂ) + (t : ℂ) * I))⁻¹‖ ≤
        C * (1 + |t|) ^ M * Real.exp (((Module.finrank ℚ F : ℝ) * Real.pi / 4) * |t|) := by
  classical
  choose CR hCR_pos hCR using fun w : {w : InfinitePlace F // w.IsReal} ↦
    exists_strip_inv_Gammaℝ_shift_bound a₀ a₁ ((χ.realParity w).val : ℝ) (χ.realImagShift w) h
  choose CC hCC_pos hCC using fun w : {w : InfinitePlace F // w.IsComplex} ↦
    exists_strip_inv_Gammaℂ_shift_bound a₀ a₁ ((|χ.complexAngularFreq w| : ℝ) / 2)
      (χ.complexImagShift w) h
  let mR : {w : InfinitePlace F // w.IsReal} → ℕ :=
    fun w ↦ ⌈max (-(a₀ + ((χ.realParity w).val : ℝ) - 1) / 2) 0⌉₊
  let mC : {w : InfinitePlace F // w.IsComplex} → ℕ :=
    fun w ↦ ⌈max (-(a₀ + (|χ.complexAngularFreq w| : ℝ) / 2 - 1 / 2)) 0⌉₊
  set M : ℕ := (∑ w : {w : InfinitePlace F // w.IsReal}, mR w) +
    ∑ w : {w : InfinitePlace F // w.IsComplex}, mC w
  set C_tail : ℝ := (∏ w : {w : InfinitePlace F // w.IsReal}, CR w) *
    ∏ w : {w : InfinitePlace F // w.IsComplex}, CC w
  have hC_tail_pos : 0 < C_tail := mul_pos
    (Finset.prod_pos fun w _ ↦ hCR_pos w) (Finset.prod_pos fun w _ ↦ hCC_pos w)
  have hcont : Continuous fun p : ℝ × ℝ ↦
      ‖(archEulerFactor χ ((p.1 : ℂ) + (p.2 : ℂ) * I))⁻¹‖ :=
    ((differentiable_archEulerFactor_inv χ).continuous.comp
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * I)).norm
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1)))
    |>.exists_bound_of_continuousOn hcont.continuousOn
  set C : ℝ := max C_tail (|B| + 1)
  refine ⟨C, M, lt_of_lt_of_le hC_tail_pos (le_max_left _ _), fun σ hσ t ↦ ?_⟩
  have hexp_nn : 0 ≤ ((Module.finrank ℚ F : ℝ) * Real.pi / 4) * |t| := by positivity
  rcases le_total |t| 1 with hle1 | hge1
  · have hmem : (σ, t) ∈ Icc a₀ a₁ ×ˢ Icc (-1 : ℝ) 1 := ⟨hσ, abs_le.mp hle1⟩
    have hbd : ‖(archEulerFactor χ ((σ : ℂ) + (t : ℂ) * I))⁻¹‖ ≤ |B| + 1 :=
      (le_abs_self _).trans
        ((Real.norm_eq_abs _ ▸ hB (σ, t) hmem).trans (by linarith [le_abs_self B]))
    have hpow1 : 1 ≤ (1 + |t|) ^ M := one_le_pow₀ (by linarith [abs_nonneg t])
    have hexp1 : 1 ≤ Real.exp (((Module.finrank ℚ F : ℝ) * Real.pi / 4) * |t|) :=
      Real.one_le_exp hexp_nn
    calc ‖(archEulerFactor χ ((σ : ℂ) + (t : ℂ) * I))⁻¹‖
        ≤ |B| + 1 := hbd
      _ ≤ C := le_max_right _ _
      _ = C * 1 * 1 := by ring
      _ ≤ C * (1 + |t|) ^ M * Real.exp (((Module.finrank ℚ F : ℝ) * Real.pi / 4) * |t|) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow1
            (lt_of_lt_of_le hC_tail_pos (le_max_left _ _)).le) hexp1 zero_le_one (by positivity)
  · have hR_w (w : {w : InfinitePlace F // w.IsReal}) :
        ‖(realEulerFactor (χ.realParity w)
            ((σ : ℂ) + (t : ℂ) * I + (χ.realImagShift w : ℂ) * I))⁻¹‖ ≤
          CR w * (1 + |t|) ^ mR w * Real.exp (Real.pi * |t| / 4) := by
      rw [realEulerFactor_def]
      have harg : (σ : ℂ) + (t : ℂ) * I + (χ.realImagShift w : ℂ) * I +
            ((χ.realParity w).val : ℂ) =
          (σ : ℂ) + (((χ.realParity w).val : ℝ) : ℂ) +
            ((t + χ.realImagShift w : ℝ) : ℂ) * I := by push_cast; ring
      rw [harg]
      have hb := hCR w σ hσ t hge1
      have hpow_le : |t| ^ (-(σ + ((χ.realParity w).val : ℝ) - 1) / 2) ≤ (1 + |t|) ^ mR w := by
        have hexp_le : -(σ + ((χ.realParity w).val : ℝ) - 1) / 2 ≤ (mR w : ℝ) := by
          have h1 : -(σ + ((χ.realParity w).val : ℝ) - 1) / 2 ≤
              -(a₀ + ((χ.realParity w).val : ℝ) - 1) / 2 := by linarith [hσ.1]
          exact h1.trans ((le_max_left _ 0).trans (Nat.le_ceil _))
        exact (Real.rpow_le_rpow_of_exponent_le hge1 hexp_le).trans <| by
          rw [Real.rpow_natCast]
          exact pow_le_pow_left₀ (by linarith) (by linarith) _
      calc ‖(Complex.Gammaℝ ((σ : ℂ) + (((χ.realParity w).val : ℝ) : ℂ) +
              ((t + χ.realImagShift w : ℝ) : ℂ) * I))⁻¹‖
          ≤ CR w * |t| ^ (-(σ + ((χ.realParity w).val : ℝ) - 1) / 2) *
              Real.exp (Real.pi * |t| / 4) := hb
        _ ≤ CR w * (1 + |t|) ^ mR w * Real.exp (Real.pi * |t| / 4) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (hCR_pos w).le)
              (Real.exp_pos _).le
    have hC_w (w : {w : InfinitePlace F // w.IsComplex}) :
        ‖(complexEulerFactor (χ.complexAngularFreq w)
            ((σ : ℂ) + (t : ℂ) * I + (χ.complexImagShift w : ℂ) * I))⁻¹‖ ≤
          CC w * (1 + |t|) ^ mC w * Real.exp (Real.pi * |t| / 2) := by
      rw [complexEulerFactor_def]
      have harg : (σ : ℂ) + (t : ℂ) * I + (χ.complexImagShift w : ℂ) * I +
            ((|χ.complexAngularFreq w| : ℝ) : ℂ) / 2 =
          (σ : ℂ) + (((|χ.complexAngularFreq w| : ℝ) / 2 : ℝ) : ℂ) +
            ((t + χ.complexImagShift w : ℝ) : ℂ) * I := by push_cast; ring
      rw [harg]
      have hb := hCC w σ hσ t hge1
      have hpow_le : |t| ^ (-(σ + (|χ.complexAngularFreq w| : ℝ) / 2 - 1 / 2)) ≤
          (1 + |t|) ^ mC w := by
        have hexp_le : -(σ + (|χ.complexAngularFreq w| : ℝ) / 2 - 1 / 2) ≤ (mC w : ℝ) := by
          have h1 : -(σ + (|χ.complexAngularFreq w| : ℝ) / 2 - 1 / 2) ≤
              -(a₀ + (|χ.complexAngularFreq w| : ℝ) / 2 - 1 / 2) := by linarith [hσ.1]
          exact h1.trans ((le_max_left _ 0).trans (Nat.le_ceil _))
        exact (Real.rpow_le_rpow_of_exponent_le hge1 hexp_le).trans <| by
          rw [Real.rpow_natCast]
          exact pow_le_pow_left₀ (by linarith) (by linarith) _
      calc ‖(Complex.Gammaℂ ((σ : ℂ) + (((|χ.complexAngularFreq w| : ℝ) / 2 : ℝ) : ℂ) +
              ((t + χ.complexImagShift w : ℝ) : ℂ) * I))⁻¹‖
          ≤ CC w * |t| ^ (-(σ + (|χ.complexAngularFreq w| : ℝ) / 2 - 1 / 2)) *
              Real.exp (Real.pi * |t| / 2) := hb
        _ ≤ CC w * (1 + |t|) ^ mC w * Real.exp (Real.pi * |t| / 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (hCC_pos w).le)
              (Real.exp_pos _).le
    rw [archEulerFactor_def, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
      mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib, norm_mul, norm_prod,
      norm_prod]
    have hprodR : (∏ w : {w : InfinitePlace F // w.IsReal},
        ‖(realEulerFactor (χ.realParity w)
          ((σ : ℂ) + (t : ℂ) * I + (χ.realImagShift w : ℂ) * I))⁻¹‖) ≤
        (∏ w : {w : InfinitePlace F // w.IsReal}, CR w) *
          (1 + |t|) ^ (∑ w : {w : InfinitePlace F // w.IsReal}, mR w) *
          Real.exp ((InfinitePlace.nrRealPlaces F : ℝ) * (Real.pi * |t| / 4)) := by
      calc _ ≤ ∏ w : {w : InfinitePlace F // w.IsReal},
              (CR w * (1 + |t|) ^ mR w * Real.exp (Real.pi * |t| / 4)) := by
            gcongr with w _; exact hR_w w
        _ = (∏ w : {w : InfinitePlace F // w.IsReal}, CR w) *
              (∏ w : {w : InfinitePlace F // w.IsReal}, (1 + |t|) ^ mR w) *
              (∏ _w : {w : InfinitePlace F // w.IsReal}, Real.exp (Real.pi * |t| / 4)) := by
            simp_rw [Finset.prod_mul_distrib]
        _ = (∏ w : {w : InfinitePlace F // w.IsReal}, CR w) *
              (1 + |t|) ^ (∑ w : {w : InfinitePlace F // w.IsReal}, mR w) *
              Real.exp ((InfinitePlace.nrRealPlaces F : ℝ) * (Real.pi * |t| / 4)) := by
            rw [Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ,
              show Fintype.card {w : InfinitePlace F // w.IsReal} =
                InfinitePlace.nrRealPlaces F from rfl, ← Real.exp_nat_mul]
    have hprodC : (∏ w : {w : InfinitePlace F // w.IsComplex},
        ‖(complexEulerFactor (χ.complexAngularFreq w)
          ((σ : ℂ) + (t : ℂ) * I + (χ.complexImagShift w : ℂ) * I))⁻¹‖) ≤
        (∏ w : {w : InfinitePlace F // w.IsComplex}, CC w) *
          (1 + |t|) ^ (∑ w : {w : InfinitePlace F // w.IsComplex}, mC w) *
          Real.exp ((InfinitePlace.nrComplexPlaces F : ℝ) * (Real.pi * |t| / 2)) := by
      calc _ ≤ ∏ w : {w : InfinitePlace F // w.IsComplex},
              (CC w * (1 + |t|) ^ mC w * Real.exp (Real.pi * |t| / 2)) := by
            gcongr with w _; exact hC_w w
        _ = (∏ w : {w : InfinitePlace F // w.IsComplex}, CC w) *
              (∏ w : {w : InfinitePlace F // w.IsComplex}, (1 + |t|) ^ mC w) *
              (∏ _w : {w : InfinitePlace F // w.IsComplex}, Real.exp (Real.pi * |t| / 2)) := by
            simp_rw [Finset.prod_mul_distrib]
        _ = (∏ w : {w : InfinitePlace F // w.IsComplex}, CC w) *
              (1 + |t|) ^ (∑ w : {w : InfinitePlace F // w.IsComplex}, mC w) *
              Real.exp ((InfinitePlace.nrComplexPlaces F : ℝ) * (Real.pi * |t| / 2)) := by
            rw [Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ,
              show Fintype.card {w : InfinitePlace F // w.IsComplex} =
                InfinitePlace.nrComplexPlaces F from rfl, ← Real.exp_nat_mul]
    have hexp_eq :
        (InfinitePlace.nrRealPlaces F : ℝ) * (Real.pi * |t| / 4) +
          (InfinitePlace.nrComplexPlaces F : ℝ) * (Real.pi * |t| / 2) =
        ((Module.finrank ℚ F : ℝ) * Real.pi / 4) * |t| := by
      have hcard := InfinitePlace.card_add_two_mul_card_eq_rank F
      have hcardR : (InfinitePlace.nrRealPlaces F : ℝ) +
          2 * (InfinitePlace.nrComplexPlaces F : ℝ) = (Module.finrank ℚ F : ℝ) := by
        exact_mod_cast hcard
      rw [← hcardR]
      ring
    calc (∏ w : {w : InfinitePlace F // w.IsReal},
            ‖(realEulerFactor (χ.realParity w)
              ((σ : ℂ) + (t : ℂ) * I + (χ.realImagShift w : ℂ) * I))⁻¹‖) *
          (∏ w : {w : InfinitePlace F // w.IsComplex},
            ‖(complexEulerFactor (χ.complexAngularFreq w)
              ((σ : ℂ) + (t : ℂ) * I + (χ.complexImagShift w : ℂ) * I))⁻¹‖)
        ≤ ((∏ w : {w : InfinitePlace F // w.IsReal}, CR w) *
            (1 + |t|) ^ (∑ w : {w : InfinitePlace F // w.IsReal}, mR w) *
            Real.exp ((InfinitePlace.nrRealPlaces F : ℝ) * (Real.pi * |t| / 4))) *
          ((∏ w : {w : InfinitePlace F // w.IsComplex}, CC w) *
            (1 + |t|) ^ (∑ w : {w : InfinitePlace F // w.IsComplex}, mC w) *
            Real.exp ((InfinitePlace.nrComplexPlaces F : ℝ) * (Real.pi * |t| / 2))) :=
          mul_le_mul hprodR hprodC (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
            (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun w _ ↦ (hCR_pos w).le)
              (pow_nonneg (by linarith [abs_nonneg t]) _)) (Real.exp_pos _).le)
      _ = C_tail * (1 + |t|) ^ M *
            Real.exp (((Module.finrank ℚ F : ℝ) * Real.pi / 4) * |t|) := by
          dsimp only [C_tail, M]
          rw [mul_mul_mul_comm, ← Real.exp_add, hexp_eq, pow_add]
          ring
      _ ≤ C * (1 + |t|) ^ M * Real.exp (((Module.finrank ℚ F : ℝ) * Real.pi / 4) * |t|) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _)
              (pow_nonneg (by linarith [abs_nonneg t]) _))
            (Real.exp_pos _).le

end StripReciprocalBound

end IdelicZeta
