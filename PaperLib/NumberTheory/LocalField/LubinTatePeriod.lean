module

public import PaperLib.NumberTheory.LocalField.HondaQuadraticModule
public import PaperLib.NumberTheory.LocalField.SchneiderTeitelbaumPoly
public import PaperLib.NumberTheory.Padics.MonnaValuation

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.PowerSeries.Substitution
import TauCeti.NumberTheory.Padics.AlgebraicClosure
import TauCeti.NumberTheory.Padics.Complex.Basic
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Lubin--Tate Periods, Galois Characters, and Low-Degree Valuations

This module develops the theory of Lubin--Tate periods $\Omega \in \mathcal{O}_{\mathbb{C}_p}$
attached to Honda's height-$2$ formal $\mathcal{O}_{\mathbb{Q}_{p^2}}$-module $F_{p, 2}$ under
standard Lean axioms:

1. **Lubin--Tate periods and $\mathcal{O}_{\mathbb{Q}_{p^2}}^\times$-torsor structure
   (`LubinTate.IsLubinTatePeriod`)**: characterization of periods via $\mathcal{O}_F$-module
   generators of $\mathrm{Hom}_{\mathcal{O}_{\mathbb{C}_p}}(F_{p, 2}, \widehat{\mathbb{G}}_m)$,
   nonvanishing, and unique $\mathcal{O}_F^\times$-transitivity.
2. **Continuous Galois action and period character (`LubinTate.padicComplexGalEquiv`,
   `LubinTate.lubinTatePeriodChar`)**: isometric extension of
   $\mathrm{Gal}(\overline{\mathbb{Q}}_p / \mathbb{Q}_{p^2})$ to $\mathbb{C}_p$ and
   $\mathcal{O}_{\mathbb{C}_p}$, Galois stability of Lubin--Tate periods, and construction of the
   period character $\chi_\Omega : \mathrm{Gal}(\overline{\mathbb{Q}}_p / \mathbb{Q}_{p^2}) \to
   \mathcal{O}_{\mathbb{Q}_{p^2}}^\times$.
3. **Integrality, low-degree Monna valuations, and lower bound**: proof that
   $P_n(\Omega) \in \mathcal{O}_{\mathbb{C}_p}$ for all $n \ge 0$, exact evaluation
   $v_p(P_n(z)) = w_p(n)$ for $n < p^2$ whenever $v_p(z) = \frac{p}{p^2 - 1}$, negativity
   $v_p(P_{p^2}(z)) < 0$ when $v_p(z) < \frac{p}{p^2 - 1}$, and the unconditional lower bound
   $v_p(\Omega) \ge \frac{p}{p^2 - 1}$.

## Main declarations

* `LubinTate.IsLubinTatePeriod`, `LubinTate.IsLubinTatePeriod.ne_zero`,
  `LubinTate.IsLubinTatePeriod.smul_unit`, `LubinTate.IsLubinTatePeriod.existsUnique_unit_mul`
* `LubinTate.padicComplexGalEquiv`, `LubinTate.padicComplexIntGalEquiv`,
  `LubinTate.isLubinTatePeriod_galois`, `LubinTate.lubinTatePeriodChar`,
  `LubinTate.padicComplexGalEquiv_lubinTatePeriod`
* `LubinTate.eval_schneiderTeitelbaumPoly_mem_int`,
  `LubinTate.zero_le_complexVal_eval_schneiderTeitelbaumPoly`,
  `LubinTate.complexVal_eval_schneiderTeitelbaumPoly_of_lt_sq`,
  `LubinTate.complexVal_eval_schneiderTeitelbaumPoly_sq_lt_zero_of_lt`,
  `LubinTate.le_complexVal_of_isLubinTatePeriod`
-/

public section

open scoped ValuativeRel PaperLib.FormalGroupHom

namespace LubinTate

/-! ### 1. Lubin--Tate periods and $\mathcal{O}_{\mathbb{Q}_{p^2}}^\times$-torsor structure -/

section PeriodTorsor

variable (p : ℕ) [Fact p.Prime]

private lemma constantCoeff_smul_log (c : ℂ_[p]) :
    PowerSeries.constantCoeff (c • (hondaQuadFormalGroup p ℂ_[p]).log) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_smul,
    PowerSeries.coeff_zero_eq_constantCoeff, FormalGroup.constantCoeff_log, smul_zero]

private lemma hasSubst_smul_log (c : ℂ_[p]) :
    PowerSeries.HasSubst (c • (hondaQuadFormalGroup p ℂ_[p]).log) :=
  .of_constantCoeff_zero' (constantCoeff_smul_log p c)

/-- Predicate asserting that `Ω : 𝓞_ℂ_[p]` is a Lubin--Tate period for `hondaQuadFormalGroup p`,
meaning there exists an `𝒪[unramifiedQuadExt p]`-module generator `η` of formal group
homomorphisms into `FormalGroup.𝔾ₘ (R := 𝓞_ℂ_[p])` whose base change to `ℂ_[p]` equals
`exp(Ω · log_{F_{p,2}}(Z)) - 1`. -/
def IsLubinTatePeriod (Ω : 𝓞_ℂ_[p]) : Prop :=
  ∃ η : TauCeti.FormalGroupHom
      ((hondaQuadFormalGroup p 𝒪[unramifiedQuadExt p]).map
        (unramifiedQuadExtIntToPadicComplexInt p))
      (FormalGroup.𝔾ₘ (R := 𝓞_ℂ_[p])),
    (η.map 𝓞_ℂ_[p].subtype).toPowerSeries =
      PowerSeries.subst ((Ω : ℂ_[p]) • (hondaQuadFormalGroup p ℂ_[p]).log)
        (FormalGroup.𝔾ₘ (R := ℂ_[p])).exp ∧
    η ≠ 0 ∧ Submodule.span 𝒪[unramifiedQuadExt p] {η} = ⊤

/-- Definitional equality for `LubinTate.IsLubinTatePeriod`. -/
theorem isLubinTatePeriod_def (Ω : 𝓞_ℂ_[p]) :
    IsLubinTatePeriod p Ω =
      ∃ η : TauCeti.FormalGroupHom
          ((hondaQuadFormalGroup p 𝒪[unramifiedQuadExt p]).map
            (unramifiedQuadExtIntToPadicComplexInt p))
          (FormalGroup.𝔾ₘ (R := 𝓞_ℂ_[p])),
        (η.map 𝓞_ℂ_[p].subtype).toPowerSeries =
          PowerSeries.subst ((Ω : ℂ_[p]) • (hondaQuadFormalGroup p ℂ_[p]).log)
            (FormalGroup.𝔾ₘ (R := ℂ_[p])).exp ∧
        η ≠ 0 ∧ Submodule.span 𝒪[unramifiedQuadExt p] {η} = ⊤ := by
  rfl

/-- Logical equivalence unfolding `LubinTate.IsLubinTatePeriod`. -/
@[grind =]
theorem isLubinTatePeriod_iff (Ω : 𝓞_ℂ_[p]) :
    IsLubinTatePeriod p Ω ↔
      ∃ η : TauCeti.FormalGroupHom
          ((hondaQuadFormalGroup p 𝒪[unramifiedQuadExt p]).map
            (unramifiedQuadExtIntToPadicComplexInt p))
          (FormalGroup.𝔾ₘ (R := 𝓞_ℂ_[p])),
        (η.map 𝓞_ℂ_[p].subtype).toPowerSeries =
          PowerSeries.subst ((Ω : ℂ_[p]) • (hondaQuadFormalGroup p ℂ_[p]).log)
            (FormalGroup.𝔾ₘ (R := ℂ_[p])).exp ∧
        η ≠ 0 ∧ Submodule.span 𝒪[unramifiedQuadExt p] {η} = ⊤ := by
  rfl

private lemma baseChange_smul_eq (Ω : 𝓞_ℂ_[p])
    (η : TauCeti.FormalGroupHom
      ((hondaQuadFormalGroup p 𝒪[unramifiedQuadExt p]).map
        (unramifiedQuadExtIntToPadicComplexInt p))
      (FormalGroup.𝔾ₘ (R := 𝓞_ℂ_[p])))
    (hη : (η.map 𝓞_ℂ_[p].subtype).toPowerSeries =
      PowerSeries.subst ((Ω : ℂ_[p]) • (hondaQuadFormalGroup p ℂ_[p]).log)
        (FormalGroup.𝔾ₘ (R := ℂ_[p])).exp)
    (a : 𝒪[unramifiedQuadExt p]) :
    ((a • η).map 𝓞_ℂ_[p].subtype).toPowerSeries =
      PowerSeries.subst
        (((unramifiedQuadExtIntToPadicComplexInt p a * Ω : 𝓞_ℂ_[p]) : ℂ_[p]) •
          (hondaQuadFormalGroup p ℂ_[p]).log)
        (FormalGroup.𝔾ₘ (R := ℂ_[p])).exp := by
  rw [smul_formalGroupHom_def, TauCeti.FormalGroupHom.map_comp,
    TauCeti.FormalGroupHom.comp_toPowerSeries, hη]
  set φ := ((hondaQuadEndo p a).map (unramifiedQuadExtIntToPadicComplexInt p)).map 𝓞_ℂ_[p].subtype
  have h1 : PowerSeries.coeff 1 φ.toPowerSeries =
      unramifiedQuadExtToPadicComplex p (a : unramifiedQuadExt p) := by
    rw [TauCeti.FormalGroupHom.map_toPowerSeries, TauCeti.FormalGroupHom.map_toPowerSeries,
      PowerSeries.coeff_map, PowerSeries.coeff_map, hondaQuadEndo_coeff_one]; rfl
  have hfg : ((hondaQuadFormalGroup p 𝒪[unramifiedQuadExt p]).map
      (unramifiedQuadExtIntToPadicComplexInt p)).map 𝓞_ℂ_[p].subtype =
      hondaQuadFormalGroup p ℂ_[p] := by
    rw [FormalGroup.map_comp, map_hondaQuadFormalGroup]
  let φ' : TauCeti.FormalGroupHom (hondaQuadFormalGroup p ℂ_[p])
      (hondaQuadFormalGroup p ℂ_[p]) :=
    { toPowerSeries := φ.toPowerSeries, zero_constantCoeff := φ.zero_constantCoeff,
      hom := by rw [← hfg]; exact φ.hom }
  rw [PowerSeries.subst_comp_subst_apply (hasSubst_smul_log p (Ω : ℂ_[p])) φ.hasSubst,
    PowerSeries.subst_smul φ.hasSubst]
  change PowerSeries.subst ((Ω : ℂ_[p]) • PowerSeries.subst φ'.toPowerSeries
    (hondaQuadFormalGroup p ℂ_[p]).log) _ = _
  rw [TauCeti.FormalGroupHom.subst_log φ']
  change PowerSeries.subst ((Ω : ℂ_[p]) • (PowerSeries.coeff 1 φ.toPowerSeries •
    (hondaQuadFormalGroup p ℂ_[p]).log)) _ = _
  rw [h1, smul_smul, mul_comm (Ω : ℂ_[p])]; rfl

/-- Every Lubin--Tate period `Ω : 𝓞_ℂ_[p]` is nonzero. -/
theorem IsLubinTatePeriod.ne_zero {Ω : 𝓞_ℂ_[p]} (hΩ : IsLubinTatePeriod p Ω) : Ω ≠ 0 := by
  rintro rfl; obtain ⟨η, hη, hη_ne, _⟩ := hΩ; apply hη_ne
  refine TauCeti.FormalGroupHom.ext (PowerSeries.ext fun n ↦ ?_)
  apply 𝓞_ℂ_[p].subtype_injective
  have h := congrArg (PowerSeries.coeff n) hη
  rw [TauCeti.FormalGroupHom.map_toPowerSeries, PowerSeries.coeff_map, ZeroMemClass.coe_zero,
    zero_smul, PowerSeries.subst_zero_of_constantCoeff_zero
      (FormalGroup.𝔾ₘ (R := ℂ_[p])).constantCoeff_exp] at h
  simpa using h

/-- Coercing a Lubin--Tate period `Ω : 𝓞_ℂ_[p]` to `ℂ_[p]` gives a nonzero element. -/
theorem IsLubinTatePeriod.coe_ne_zero {Ω : 𝓞_ℂ_[p]} (hΩ : IsLubinTatePeriod p Ω) :
    (Ω : ℂ_[p]) ≠ 0 :=
  fun h ↦ hΩ.ne_zero p (Subtype.ext h)

/-- Multiplying a Lubin--Tate period `Ω` by a unit `u : 𝒪[unramifiedQuadExt p]ˣ` yields another
Lubin--Tate period. -/
theorem IsLubinTatePeriod.smul_unit {Ω : 𝓞_ℂ_[p]} (hΩ : IsLubinTatePeriod p Ω)
    (u : 𝒪[unramifiedQuadExt p]ˣ) :
    IsLubinTatePeriod p (unramifiedQuadExtIntToPadicComplexInt p u * Ω) := by
  obtain ⟨η, hη, hη_ne, hspan⟩ := hΩ
  have hη_eq : η = ((u⁻¹ : 𝒪[unramifiedQuadExt p]ˣ) : 𝒪[unramifiedQuadExt p]) •
      ((u : 𝒪[unramifiedQuadExt p]) • η) := by
    rw [← mul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  refine ⟨(u : 𝒪[unramifiedQuadExt p]) • η, baseChange_smul_eq p Ω η hη u, ?_, ?_⟩
  · intro h0; apply hη_ne; exact hη_eq.trans (by rw [h0, smul_zero])
  · rw [eq_top_iff, ← hspan, Submodule.span_singleton_le_iff_mem]
    nth_rw 2 [hη_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- Any two Lubin--Tate periods `Ω, Ω' : 𝓞_ℂ_[p]` differ by a unique unit
`u : 𝒪[unramifiedQuadExt p]ˣ`. -/
theorem IsLubinTatePeriod.existsUnique_unit_mul {Ω Ω' : 𝓞_ℂ_[p]}
    (hΩ : IsLubinTatePeriod p Ω) (hΩ' : IsLubinTatePeriod p Ω') :
    ∃! u : 𝒪[unramifiedQuadExt p]ˣ,
      Ω' = unramifiedQuadExtIntToPadicComplexInt p u * Ω := by
  have hΩ_ne : (Ω : ℂ_[p]) ≠ 0 := hΩ.coe_ne_zero p
  obtain ⟨η, hη, _, hspan⟩ := hΩ; obtain ⟨η', hη', _, hspan'⟩ := hΩ'
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hspan ▸ Submodule.mem_top : η' ∈ _)
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (hspan' ▸ Submodule.mem_top : η ∈ _)
  have hcoeff1 : ∀ (ω : 𝓞_ℂ_[p])
      (f : TauCeti.FormalGroupHom
        ((hondaQuadFormalGroup p 𝒪[unramifiedQuadExt p]).map
          (unramifiedQuadExtIntToPadicComplexInt p))
        (FormalGroup.𝔾ₘ (R := 𝓞_ℂ_[p]))),
      (f.map 𝓞_ℂ_[p].subtype).toPowerSeries =
        PowerSeries.subst ((ω : ℂ_[p]) • (hondaQuadFormalGroup p ℂ_[p]).log)
          (FormalGroup.𝔾ₘ (R := ℂ_[p])).exp →
      PowerSeries.coeff 1 (f.map 𝓞_ℂ_[p].subtype).toPowerSeries = (ω : ℂ_[p]) := by
    intro ω f hf; rw [hf, PowerSeries.coeff_one_subst (constantCoeff_smul_log p (ω : ℂ_[p]))]; simp
  have ha_eq : unramifiedQuadExtIntToPadicComplexInt p a * Ω = Ω' := by
    apply Subtype.ext
    have h1 := hcoeff1 _ (a • η) (baseChange_smul_eq p Ω η hη a)
    have h2 : (a • η).map 𝓞_ℂ_[p].subtype = η'.map 𝓞_ℂ_[p].subtype := by rw [ha]
    rw [h2, hcoeff1 _ η' hη'] at h1; exact h1.symm
  have hba_eq : b * a = 1 := by
    apply unramifiedQuadExtIntToPadicComplexInt_injective p
    have hba_smul : (b * a) • η = η := by rw [mul_smul, ha, hb]
    have h1 := hcoeff1 _ ((b * a) • η) (baseChange_smul_eq p Ω η hη (b * a))
    have h2 : ((b * a) • η).map 𝓞_ℂ_[p].subtype = η.map 𝓞_ℂ_[p].subtype := by rw [hba_smul]
    rw [h2, hcoeff1 _ η hη] at h1
    have hmul : (unramifiedQuadExtIntToPadicComplexInt p (b * a) : ℂ_[p]) * (Ω : ℂ_[p]) =
        1 * (Ω : ℂ_[p]) := by simpa [one_mul] using h1.symm
    exact Subtype.ext (mul_right_cancel₀ hΩ_ne hmul)
  let u : 𝒪[unramifiedQuadExt p]ˣ := ⟨a, b, mul_comm b a ▸ hba_eq, hba_eq⟩
  refine ⟨u, ha_eq.symm, fun u' hu' ↦ ?_⟩
  apply Units.ext; apply unramifiedQuadExtIntToPadicComplexInt_injective p; apply Subtype.ext
  have hmul : (unramifiedQuadExtIntToPadicComplexInt p u' : ℂ_[p]) * (Ω : ℂ_[p]) =
      (unramifiedQuadExtIntToPadicComplexInt p u : ℂ_[p]) * (Ω : ℂ_[p]) := by
    have h1 := congrArg ((↑) : 𝓞_ℂ_[p] → ℂ_[p]) hu'
    have h2 := congrArg ((↑) : 𝓞_ℂ_[p] → ℂ_[p]) ha_eq
    simpa [u] using h1.symm.trans h2.symm
  exact mul_right_cancel₀ hΩ_ne hmul

end PeriodTorsor

/-! ### 2. Continuous Galois action on `ℂ_[p]` and the period character -/

section GaloisCharacter

variable (p : ℕ) [Fact p.Prime]

/-- Every `unramifiedQuadExt p`-automorphism of `PadicAlgCl p` is an isometry. -/
theorem isometry_algEquiv_padicAlgCl
    (σ : PadicAlgCl p ≃ₐ[unramifiedQuadExt p] PadicAlgCl p) :
    Isometry (σ : PadicAlgCl p → PadicAlgCl p) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact AlgEquiv.norm_apply (σ.restrictScalars ℚ_[p]) (x - y)

/-- Extending an `unramifiedQuadExt p`-automorphism `σ` of `PadicAlgCl p` by uniform continuity to
an `unramifiedQuadExt p`-algebra automorphism of `ℂ_[p]`. -/
noncomputable def padicComplexGalEquiv
    (σ : PadicAlgCl p ≃ₐ[unramifiedQuadExt p] PadicAlgCl p) :
    ℂ_[p] ≃ₐ[unramifiedQuadExt p] ℂ_[p] :=
  let e : ℂ_[p] ≃+* ℂ_[p] :=
    UniformSpace.Completion.mapRingEquiv σ.toRingEquiv
      (isometry_algEquiv_padicAlgCl p σ).continuous
      (isometry_algEquiv_padicAlgCl p σ.symm).continuous
  { e with
    commutes' := fun r ↦ by
      change UniformSpace.Completion.map (σ : PadicAlgCl p → PadicAlgCl p)
        (((r : unramifiedQuadExt p) : PadicAlgCl p) : ℂ_[p]) = _
      rw [UniformSpace.Completion.map_coe (isometry_algEquiv_padicAlgCl p σ).uniformContinuous]
      exact congrArg ((↑) : PadicAlgCl p → ℂ_[p]) (σ.commutes r) }

/-- On `PadicAlgCl p`, `padicComplexGalEquiv p σ` restricts to `σ`. -/
@[simp, grind =]
theorem padicComplexGalEquiv_coe
    (σ : PadicAlgCl p ≃ₐ[unramifiedQuadExt p] PadicAlgCl p) (x : PadicAlgCl p) :
    padicComplexGalEquiv p σ (x : ℂ_[p]) = (σ x : ℂ_[p]) :=
  UniformSpace.Completion.map_coe (isometry_algEquiv_padicAlgCl p σ).uniformContinuous x

/-- `padicComplexGalEquiv p σ` preserves the norm on `ℂ_[p]`. -/
@[simp, grind =]
theorem norm_padicComplexGalEquiv
    (σ : PadicAlgCl p ≃ₐ[unramifiedQuadExt p] PadicAlgCl p) (x : ℂ_[p]) :
    ‖padicComplexGalEquiv p σ x‖ = ‖x‖ := by
  refine UniformSpace.Completion.induction_on x ?_ fun a ↦ ?_
  · exact isClosed_eq (continuous_norm.comp UniformSpace.Completion.continuous_map) continuous_norm
  · rw [padicComplexGalEquiv_coe, PadicComplex.norm_extends, PadicComplex.norm_extends]
    exact AlgEquiv.norm_apply (σ.restrictScalars ℚ_[p]) a

/-- `padicComplexGalEquiv p 1 = 1`. -/
@[simp]
theorem padicComplexGalEquiv_one :
    padicComplexGalEquiv p (1 : PadicAlgCl p ≃ₐ[unramifiedQuadExt p] PadicAlgCl p) = 1 := by
  ext x; refine UniformSpace.Completion.induction_on x ?_ fun a ↦ ?_
  · exact isClosed_eq UniformSpace.Completion.continuous_map continuous_id
  · simp

/-- `padicComplexGalEquiv p (σ * τ) = padicComplexGalEquiv p σ * padicComplexGalEquiv p τ`. -/
@[simp]
theorem padicComplexGalEquiv_mul
    (σ τ : PadicAlgCl p ≃ₐ[unramifiedQuadExt p] PadicAlgCl p) :
    padicComplexGalEquiv p (σ * τ) =
      padicComplexGalEquiv p σ * padicComplexGalEquiv p τ := by
  ext x; refine UniformSpace.Completion.induction_on x ?_ fun a ↦ ?_
  · exact isClosed_eq UniformSpace.Completion.continuous_map
      (UniformSpace.Completion.continuous_map.comp UniformSpace.Completion.continuous_map)
  · simp

/-- `padicComplexGalEquiv p σ` preserves `𝓞_ℂ_[p]`. -/
theorem padicComplexGalEquiv_mem_int
    (σ : PadicAlgCl p ≃ₐ[unramifiedQuadExt p] PadicAlgCl p) {x : ℂ_[p]} (hx : x ∈ 𝓞_ℂ_[p]) :
    padicComplexGalEquiv p σ x ∈ 𝓞_ℂ_[p] := by
  rw [PadicComplexInt, Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe,
    PadicComplex.valuation_coe] at hx ⊢
  simpa only [norm_padicComplexGalEquiv] using hx

/-- Ring automorphism of `𝓞_ℂ_[p]` induced by
`σ : PadicAlgCl p ≃ₐ[unramifiedQuadExt p] PadicAlgCl p`. -/
noncomputable def padicComplexIntGalEquiv
    (σ : PadicAlgCl p ≃ₐ[unramifiedQuadExt p] PadicAlgCl p) :
    𝓞_ℂ_[p] ≃+* 𝓞_ℂ_[p] where
  toFun x := ⟨padicComplexGalEquiv p σ x, padicComplexGalEquiv_mem_int p σ x.2⟩
  invFun x := ⟨padicComplexGalEquiv p σ⁻¹ x, padicComplexGalEquiv_mem_int p σ⁻¹ x.2⟩
  left_inv x := Subtype.ext (by
    change (padicComplexGalEquiv p σ⁻¹ * padicComplexGalEquiv p σ) (x : ℂ_[p]) = x
    rw [← padicComplexGalEquiv_mul, inv_mul_cancel, padicComplexGalEquiv_one]; rfl)
  right_inv x := Subtype.ext (by
    change (padicComplexGalEquiv p σ * padicComplexGalEquiv p σ⁻¹) (x : ℂ_[p]) = x
    rw [← padicComplexGalEquiv_mul, mul_inv_cancel, padicComplexGalEquiv_one]; rfl)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- Coercing `padicComplexIntGalEquiv p σ x` to `ℂ_[p]` agrees with `padicComplexGalEquiv p σ x`. -/
@[simp, grind =]
theorem coe_padicComplexIntGalEquiv
    (σ : PadicAlgCl p ≃ₐ[unramifiedQuadExt p] PadicAlgCl p) (x : 𝓞_ℂ_[p]) :
    (padicComplexIntGalEquiv p σ x : ℂ_[p]) = padicComplexGalEquiv p σ (x : ℂ_[p]) := by
  rfl

private lemma padicComplexIntGalEquiv_unramifiedQuadExtIntToPadicComplexInt
    (σ : PadicAlgCl p ≃ₐ[unramifiedQuadExt p] PadicAlgCl p) (a : 𝒪[unramifiedQuadExt p]) :
    padicComplexIntGalEquiv p σ (unramifiedQuadExtIntToPadicComplexInt p a) =
      unramifiedQuadExtIntToPadicComplexInt p a :=
  Subtype.ext ((padicComplexGalEquiv p σ).commutes (a : unramifiedQuadExt p))

private noncomputable def mapQuadHom
    (σ : PadicAlgCl p ≃ₐ[unramifiedQuadExt p] PadicAlgCl p)
    (f : TauCeti.FormalGroupHom
      ((hondaQuadFormalGroup p 𝒪[unramifiedQuadExt p]).map
        (unramifiedQuadExtIntToPadicComplexInt p))
      (FormalGroup.𝔾ₘ (R := 𝓞_ℂ_[p]))) :
    TauCeti.FormalGroupHom
      ((hondaQuadFormalGroup p 𝒪[unramifiedQuadExt p]).map
        (unramifiedQuadExtIntToPadicComplexInt p))
      (FormalGroup.𝔾ₘ (R := 𝓞_ℂ_[p])) :=
  let ψ : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p] := (padicComplexIntGalEquiv p σ).toRingHom
  have hcomp : ψ.comp (unramifiedQuadExtIntToPadicComplexInt p) =
      unramifiedQuadExtIntToPadicComplexInt p :=
    RingHom.ext fun a ↦ padicComplexIntGalEquiv_unramifiedQuadExtIntToPadicComplexInt p σ a
  have hsrc : (((hondaQuadFormalGroup p 𝒪[unramifiedQuadExt p]).map
      (unramifiedQuadExtIntToPadicComplexInt p)).map ψ) =
      (hondaQuadFormalGroup p 𝒪[unramifiedQuadExt p]).map
        (unramifiedQuadExtIntToPadicComplexInt p) := by rw [FormalGroup.map_comp, hcomp]
  have htgt : (FormalGroup.𝔾ₘ (R := 𝓞_ℂ_[p])).map ψ = FormalGroup.𝔾ₘ (R := 𝓞_ℂ_[p]) :=
    FormalGroup.map_𝔾ₘ ψ
  { toPowerSeries := f.toPowerSeries.map ψ
    zero_constantCoeff := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, f.zero_constantCoeff, map_zero]
    hom := by
      have h := (f.map ψ).hom
      rw [congrArg FormalGroup.toPowerSeries hsrc, congrArg FormalGroup.toPowerSeries htgt,
        TauCeti.FormalGroupHom.map_toPowerSeries] at h
      exact h }

/-- Galois stability of `IsLubinTatePeriod p` under
`PadicAlgCl p ≃ₐ[unramifiedQuadExt p] PadicAlgCl p`. -/
theorem isLubinTatePeriod_galois {Ω : 𝓞_ℂ_[p]} (hΩ : IsLubinTatePeriod p Ω)
    (σ : PadicAlgCl p ≃ₐ[unramifiedQuadExt p] PadicAlgCl p) :
    IsLubinTatePeriod p (padicComplexIntGalEquiv p σ Ω) := by
  obtain ⟨η, hη, hη_ne, hspan⟩ := hΩ
  have hcancel : ∀ τ₁ τ₂ : PadicAlgCl p ≃ₐ[unramifiedQuadExt p] PadicAlgCl p,
      τ₁ * τ₂ = 1 → ∀ f, mapQuadHom p τ₁ (mapQuadHom p τ₂ f) = f := by
    intro τ₁ τ₂ hτ f; refine TauCeti.FormalGroupHom.ext (PowerSeries.ext fun n ↦ ?_)
    change (padicComplexIntGalEquiv p τ₁) ((padicComplexIntGalEquiv p τ₂) _) = _
    apply Subtype.ext
    change (padicComplexGalEquiv p τ₁ * padicComplexGalEquiv p τ₂) _ = _
    rw [← padicComplexGalEquiv_mul, hτ, padicComplexGalEquiv_one]; rfl
  have hsmul : ∀ (a : 𝒪[unramifiedQuadExt p]) f,
      mapQuadHom p σ (a • f) = a • mapQuadHom p σ f := by
    intro a f; refine TauCeti.FormalGroupHom.ext (PowerSeries.ext fun n ↦ ?_)
    change PowerSeries.coeff n ((a • f).toPowerSeries.map (padicComplexIntGalEquiv p σ).toRingHom) =
      PowerSeries.coeff n (a • mapQuadHom p σ f).toPowerSeries
    rw [smul_formalGroupHom_def, smul_formalGroupHom_def,
      TauCeti.FormalGroupHom.comp_toPowerSeries, TauCeti.FormalGroupHom.comp_toPowerSeries]
    set e := ((hondaQuadEndo p a).map (unramifiedQuadExtIntToPadicComplexInt p)).toPowerSeries
    have hsub : PowerSeries.HasSubst e :=
      ((hondaQuadEndo p a).map (unramifiedQuadExtIntToPadicComplexInt p)).hasSubst
    have hcomp : (padicComplexIntGalEquiv p σ).toRingHom.comp
        (unramifiedQuadExtIntToPadicComplexInt p) = unramifiedQuadExtIntToPadicComplexInt p :=
      RingHom.ext fun x ↦ padicComplexIntGalEquiv_unramifiedQuadExtIntToPadicComplexInt p σ x
    have he_map : MvPowerSeries.map (padicComplexIntGalEquiv p σ).toRingHom e = e := by
      change PowerSeries.map (padicComplexIntGalEquiv p σ).toRingHom e = e
      ext m; dsimp only [e]
      rw [TauCeti.FormalGroupHom.map_toPowerSeries, PowerSeries.coeff_map, PowerSeries.coeff_map]
      exact congrArg ((↑) : 𝓞_ℂ_[p] → ℂ_[p])
        (RingHom.congr_fun hcomp (PowerSeries.coeff m (hondaQuadEndo p a).toPowerSeries))
    have hmap_subst : MvPowerSeries.map (padicComplexIntGalEquiv p σ).toRingHom
        (PowerSeries.subst e f.toPowerSeries) =
        PowerSeries.subst e (mapQuadHom p σ f).toPowerSeries := by
      rw [PowerSeries.map_subst hsub, he_map]; rfl
    exact congrArg (PowerSeries.coeff n) hmap_subst
  refine ⟨mapQuadHom p σ η, ?_, ?_, ?_⟩
  · have hmap_eta : ((mapQuadHom p σ η).map 𝓞_ℂ_[p].subtype).toPowerSeries =
        (η.map 𝓞_ℂ_[p].subtype).toPowerSeries.map (padicComplexGalEquiv p σ).toRingHom := by
      ext m
      rw [TauCeti.FormalGroupHom.map_toPowerSeries, PowerSeries.coeff_map,
        TauCeti.FormalGroupHom.map_toPowerSeries, PowerSeries.coeff_map]; rfl
    have hmap_exp : (PowerSeries.subst ((Ω : ℂ_[p]) • (hondaQuadFormalGroup p ℂ_[p]).log)
        (FormalGroup.𝔾ₘ (R := ℂ_[p])).exp).map (padicComplexGalEquiv p σ).toRingHom =
        PowerSeries.subst ((padicComplexIntGalEquiv p σ Ω : ℂ_[p]) •
          (hondaQuadFormalGroup p ℂ_[p]).log) (FormalGroup.𝔾ₘ (R := ℂ_[p])).exp := by
      rw [PowerSeries.map_subst (hasSubst_smul_log p (Ω : ℂ_[p])), FormalGroup.map_exp,
        FormalGroup.map_𝔾ₘ]
      congr 1; ext n
      change PowerSeries.coeff n (PowerSeries.map (padicComplexGalEquiv p σ).toRingHom
        ((Ω : ℂ_[p]) • (hondaQuadFormalGroup p ℂ_[p]).log)) = _
      rw [PowerSeries.coeff_map, PowerSeries.coeff_smul, PowerSeries.coeff_smul, smul_eq_mul,
        smul_eq_mul, map_mul, ← PowerSeries.coeff_map, FormalGroup.map_log,
        map_hondaQuadFormalGroup]; rfl
    exact hmap_eta.trans (by rw [hη]; exact hmap_exp)
  · intro h0; apply hη_ne
    have h0' : mapQuadHom p σ⁻¹ (mapQuadHom p σ η) = mapQuadHom p σ⁻¹ 0 :=
      congrArg (mapQuadHom p σ⁻¹) h0
    refine (hcancel σ⁻¹ σ (inv_mul_cancel σ) η).symm.trans (h0'.trans ?_)
    refine TauCeti.FormalGroupHom.ext (PowerSeries.ext fun n ↦ ?_)
    change PowerSeries.coeff n ((0 : PowerSeries 𝓞_ℂ_[p]).map _) = _; simp
  · rw [eq_top_iff]; intro f _
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
      (hspan ▸ Submodule.mem_top : mapQuadHom p σ⁻¹ f ∈ _)
    exact Submodule.mem_span_singleton.2 ⟨a, (hsmul a η).symm.trans
      ((congrArg (mapQuadHom p σ) ha).trans (hcancel σ σ⁻¹ (mul_inv_cancel σ) f))⟩

/-- The Galois character
`(PadicAlgCl p ≃ₐ[unramifiedQuadExt p] PadicAlgCl p) →* 𝒪[unramifiedQuadExt p]ˣ` attached to a
Lubin--Tate period `Ω : 𝓞_ℂ_[p]`, characterized by
`padicComplexGalEquiv p σ Ω = unramifiedQuadExtToPadicComplex p (lubinTatePeriodChar p Ω hΩ σ) * Ω`.
-/
noncomputable def lubinTatePeriodChar (Ω : 𝓞_ℂ_[p]) (hΩ : IsLubinTatePeriod p Ω) :
    (PadicAlgCl p ≃ₐ[unramifiedQuadExt p] PadicAlgCl p) →* 𝒪[unramifiedQuadExt p]ˣ where
  toFun σ := Classical.choose (hΩ.existsUnique_unit_mul p (isLubinTatePeriod_galois p hΩ σ))
  map_one' := by
    refine ((Classical.choose_spec
      (hΩ.existsUnique_unit_mul p (isLubinTatePeriod_galois p hΩ 1))).2 1 ?_).symm
    apply Subtype.ext; simp
  map_mul' σ τ := by
    let u : (PadicAlgCl p ≃ₐ[unramifiedQuadExt p] PadicAlgCl p) → 𝒪[unramifiedQuadExt p]ˣ :=
      fun ρ ↦ Classical.choose (hΩ.existsUnique_unit_mul p (isLubinTatePeriod_galois p hΩ ρ))
    have hu : ∀ ρ, padicComplexGalEquiv p ρ (Ω : ℂ_[p]) =
        unramifiedQuadExtToPadicComplex p (u ρ : unramifiedQuadExt p) * (Ω : ℂ_[p]) :=
      fun ρ ↦ congrArg ((↑) : 𝓞_ℂ_[p] → ℂ_[p]) (Classical.choose_spec
        (hΩ.existsUnique_unit_mul p (isLubinTatePeriod_galois p hΩ ρ))).1
    refine ((Classical.choose_spec
      (hΩ.existsUnique_unit_mul p (isLubinTatePeriod_galois p hΩ (σ * τ)))).2
        (u σ * u τ) ?_).symm
    apply Subtype.ext
    have h1 : (padicComplexIntGalEquiv p (σ * τ) Ω : ℂ_[p]) =
        padicComplexGalEquiv p σ (padicComplexGalEquiv p τ (Ω : ℂ_[p])) := by
      rw [coe_padicComplexIntGalEquiv, padicComplexGalEquiv_mul]; rfl
    rw [h1, hu τ, map_mul, unramifiedQuadExtToPadicComplex_eq_algebraMap,
      (padicComplexGalEquiv p σ).commutes, ← unramifiedQuadExtToPadicComplex_eq_algebraMap, hu σ]
    change _ = unramifiedQuadExtToPadicComplex p
      (((u σ : 𝒪[unramifiedQuadExt p]) : unramifiedQuadExt p) *
        ((u τ : 𝒪[unramifiedQuadExt p]) : unramifiedQuadExt p)) * (Ω : ℂ_[p])
    rw [map_mul]; ring

/-- Defining relation of `lubinTatePeriodChar` inside `𝓞_ℂ_[p]`:
`unramifiedQuadExtIntToPadicComplexInt p (lubinTatePeriodChar p Ω hΩ σ) * Ω = σ(Ω)`. -/
@[simp, grind =]
theorem unramifiedQuadExtIntToPadicComplexInt_lubinTatePeriodChar_mul (Ω : 𝓞_ℂ_[p])
    (hΩ : IsLubinTatePeriod p Ω) (σ : PadicAlgCl p ≃ₐ[unramifiedQuadExt p] PadicAlgCl p) :
    unramifiedQuadExtIntToPadicComplexInt p (lubinTatePeriodChar p Ω hΩ σ) * Ω =
      padicComplexIntGalEquiv p σ Ω :=
  (Classical.choose_spec (hΩ.existsUnique_unit_mul p (isLubinTatePeriod_galois p hΩ σ))).1.symm

/-- Defining relation of `lubinTatePeriodChar` inside `ℂ_[p]`:
`padicComplexGalEquiv p σ (Ω : ℂ_[p]) =
  unramifiedQuadExtToPadicComplex p (lubinTatePeriodChar p Ω hΩ σ) * Ω`. -/
@[simp]
theorem padicComplexGalEquiv_lubinTatePeriod (Ω : 𝓞_ℂ_[p]) (hΩ : IsLubinTatePeriod p Ω)
    (σ : PadicAlgCl p ≃ₐ[unramifiedQuadExt p] PadicAlgCl p) :
    padicComplexGalEquiv p σ (Ω : ℂ_[p]) =
      unramifiedQuadExtToPadicComplex p
        ((lubinTatePeriodChar p Ω hΩ σ : 𝒪[unramifiedQuadExt p]) : unramifiedQuadExt p) *
        (Ω : ℂ_[p]) :=
  (congrArg ((↑) : 𝓞_ℂ_[p] → ℂ_[p])
    (unramifiedQuadExtIntToPadicComplexInt_lubinTatePeriodChar_mul p Ω hΩ σ)).symm

end GaloisCharacter

/-! ### 3. Integrality, low-degree Monna valuations, and period lower bound -/

section PeriodValuation

variable (p : ℕ) [Fact p.Prime]

/-- For every Lubin--Tate period `Ω : 𝓞_ℂ_[p]` and every `n : ℕ`, the Schneider--Teitelbaum
polynomial value `P_n(Ω)` lies in `𝓞_ℂ_[p]`. -/
theorem eval_schneiderTeitelbaumPoly_mem_int {Ω : 𝓞_ℂ_[p]} (hΩ : IsLubinTatePeriod p Ω)
    (n : ℕ) :
    (schneiderTeitelbaumPoly p ℂ_[p] n).eval (Ω : ℂ_[p]) ∈ 𝓞_ℂ_[p] := by
  rcases n with _ | m
  · rw [schneiderTeitelbaumPoly_zero, Polynomial.eval_one]
    exact one_mem 𝓞_ℂ_[p]
  · obtain ⟨η, hη, _, _⟩ := hΩ
    have hexp : PowerSeries.exp ℂ_[p] = (FormalGroup.𝔾ₘ (R := ℂ_[p])).exp + 1 :=
      sub_eq_iff_eq_add.mp (FormalGroup.exp_𝔾ₘ (R := ℂ_[p])).symm
    have hcoeff_one : PowerSeries.coeff (m + 1) (1 : PowerSeries ℂ_[p]) = 0 := by
      rw [PowerSeries.coeff_one]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m)
    rw [eval_schneiderTeitelbaumPoly, hexp,
      PowerSeries.subst_add (hasSubst_smul_log p (Ω : ℂ_[p])), PowerSeries.subst_one, ← hη,
      map_add, hcoeff_one, add_zero,
      TauCeti.FormalGroupHom.map_toPowerSeries, PowerSeries.coeff_map]
    exact (PowerSeries.coeff (m + 1) η.toPowerSeries).2

/-- For every Lubin--Tate period `Ω : 𝓞_ℂ_[p]` and every `n : ℕ`, `0 ≤ v_p(P_n(Ω))`. -/
theorem zero_le_complexVal_eval_schneiderTeitelbaumPoly {Ω : 𝓞_ℂ_[p]}
    (hΩ : IsLubinTatePeriod p Ω) (n : ℕ) :
    (0 : WithTop ℝ) ≤ Padic.complexVal p ((schneiderTeitelbaumPoly p ℂ_[p] n).eval (Ω : ℂ_[p])) :=
  Padic.zero_le_complexVal_of_mem_int p (eval_schneiderTeitelbaumPoly_mem_int p hΩ n)

/-- For every Lubin--Tate period `Ω : 𝓞_ℂ_[p]` and every `n : ℕ`, `‖P_n(Ω)‖ ≤ 1`. -/
theorem norm_eval_schneiderTeitelbaumPoly_le_one {Ω : 𝓞_ℂ_[p]} (hΩ : IsLubinTatePeriod p Ω)
    (n : ℕ) :
    ‖(schneiderTeitelbaumPoly p ℂ_[p] n).eval (Ω : ℂ_[p])‖ ≤ 1 := by
  simpa using (Padic.coe_le_complexVal_iff p
    ((schneiderTeitelbaumPoly p ℂ_[p] n).eval (Ω : ℂ_[p])) 0).mp
      (zero_le_complexVal_eval_schneiderTeitelbaumPoly p hΩ n)

private lemma padicValNat_eq_factorization (n : ℕ) :
    padicValNat p n = n.factorization p := by
  rw [Nat.padicValNat_def, ← Nat.factorization_def n (Fact.out : p.Prime)]

private lemma padicValNat_factorial_of_lt_sq :
    ∀ {n : ℕ}, n < p ^ 2 → padicValNat p n.factorial = n / p
  | 0, _ => by
    rw [Nat.factorial_zero, padicValNat_eq_factorization, Nat.factorization_one,
      Finsupp.coe_zero, Pi.zero_apply, Nat.zero_div]
  | m + 1, hm => by
    have hp : p.Prime := Fact.out
    have hp_pos : 0 < p := hp.pos
    have hm_lt : m < p ^ 2 := Nat.lt_of_succ_lt hm
    have ih := padicValNat_factorial_of_lt_sq hm_lt
    rw [padicValNat_eq_factorization] at ih ⊢
    rw [Nat.factorial_succ,
      Nat.factorization_mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m),
      Finsupp.coe_add, Pi.add_apply, ih]
    by_cases hdvd : p ∣ m + 1
    · rcases hdvd with ⟨q, hq⟩
      have hq_ne : q ≠ 0 := by rintro rfl; simp at hq
      have hq_lt : q < p := by nlinarith [hm]
      have hnot_dvd : ¬ p ∣ q := fun h ↦ absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hq_ne) h)
        (not_le_of_gt hq_lt)
      have hval : (m + 1).factorization p = 1 := by
        rw [hq, Nat.factorization_mul hp.ne_zero hq_ne, Finsupp.coe_add, Pi.add_apply,
          hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hnot_dvd, add_zero]
      have hdiv1 : (m + 1) / p = q := by rw [hq, Nat.mul_div_right q hp_pos]
      have hm_eq : m = (p - 1) + p * (q - 1) := by
        have hp1 : 1 ≤ p := hp.one_lt.le
        have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq_ne
        zify [hp1, hq1] at hq ⊢; linarith
      have hdiv0 : m / p = q - 1 := by
        rw [hm_eq, Nat.add_mul_div_left _ _ hp_pos,
          Nat.div_eq_of_lt (Nat.sub_lt hp_pos zero_lt_one), zero_add]
      rw [hval, hdiv1, hdiv0]; omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hdvd, zero_add]
      have hmod_ne : m % p + 1 ≠ p := by
        intro heq
        apply hdvd
        refine ⟨m / p + 1, ?_⟩
        have hdivmod := Nat.div_add_mod m p
        linarith
      have hmod_lt : m % p + 1 < p :=
        lt_of_le_of_ne (Nat.succ_le_of_lt (Nat.mod_lt m hp_pos)) hmod_ne
      have hm1 : m + 1 = (m % p + 1) + p * (m / p) := by
        have hdivmod := Nat.div_add_mod m p
        linarith
      conv_rhs => rw [hm1, Nat.add_mul_div_left _ _ hp_pos, Nat.div_eq_of_lt hmod_lt, zero_add]

private lemma padicValNat_factorial_sq :
    padicValNat p (p ^ 2).factorial = p + 1 := by
  have hp : p.Prime := Fact.out
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hp2_pos : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
  have hfact : (p ^ 2).factorial = p ^ 2 * (p ^ 2 - 1).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel hp2_pos, Nat.factorial_succ]
    rw [Nat.sub_add_cancel hp2_pos]
  have hsub_lt : p ^ 2 - 1 < p ^ 2 := Nat.sub_lt hp2_pos zero_lt_one
  have hsub := padicValNat_factorial_of_lt_sq p hsub_lt
  rw [padicValNat_eq_factorization] at hsub ⊢
  have hdiv : (p ^ 2 - 1) / p = p - 1 := by
    have heq : p ^ 2 - 1 = (p - 1) + p * (p - 1) := by
      zify [hp1, hp2_pos]; ring
    rw [heq, Nat.add_mul_div_left _ _ hp.pos,
      Nat.div_eq_of_lt (Nat.sub_lt hp.pos zero_lt_one), zero_add]
  rw [hfact, Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) (Nat.factorial_ne_zero _),
    Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul, hp.factorization_self, mul_one, hsub, hdiv]
  omega

/-- If `z : ℂ_[p]` has complex `p`-adic valuation `quadPeriodParam p = p / (p ^ 2 - 1)`, then for
every `n < p ^ 2` the valuation of `P_n(z)` equals `Padic.monnaWeight p n`. -/
theorem complexVal_eval_schneiderTeitelbaumPoly_of_lt_sq {z : ℂ_[p]}
    (hz : Padic.complexVal p z = ((Padic.quadPeriodParam p : ℝ) : WithTop ℝ))
    {n : ℕ} (hn : n < p ^ 2) :
    Padic.complexVal p ((schneiderTeitelbaumPoly p ℂ_[p] n).eval z) =
      ((Padic.monnaWeight p n : ℝ) : WithTop ℝ) := by
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have heval : (schneiderTeitelbaumPoly p ℂ_[p] n).eval z = z ^ n / (n.factorial : ℂ_[p]) := by
    rw [schneiderTeitelbaumPoly_of_lt_sq p ℂ_[p] hn, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, div_eq_mul_inv, mul_comm]
  rw [heval, Padic.complexVal_div, Padic.complexVal_pow, hz,
    Padic.complexVal_natCast p (Nat.factorial_ne_zero n), padicValNat_factorial_of_lt_sq p hn]
  have hpow : (n : WithTop ℝ) * ((Padic.quadPeriodParam p : ℝ) : WithTop ℝ) =
      (((n : ℝ) * (Padic.quadPeriodParam p : ℝ) : ℝ) : WithTop ℝ) := by
    rw [← WithTop.coe_natCast, ← WithTop.coe_mul]
  rw [hpow]
  refine congrArg ((↑) : ℝ → WithTop ℝ) ?_
  have hrat : (n : ℚ) * Padic.quadPeriodParam p - ((n / p : ℕ) : ℚ) = Padic.monnaWeight p n := by
    have hdivmod : (n : ℚ) = (p : ℚ) * ((n / p : ℕ) : ℚ) + ((n % p : ℕ) : ℚ) := by
      exact_mod_cast (Nat.div_add_mod n p).symm
    have hu := Padic.mul_sq_sub_one_quadPeriodParam p
    rw [Padic.monnaWeight_of_lt_sq p hn, hdivmod]
    calc
      ((p : ℚ) * ((n / p : ℕ) : ℚ) + ((n % p : ℕ) : ℚ)) * Padic.quadPeriodParam p -
          ((n / p : ℕ) : ℚ)
        = Padic.quadPeriodParam p * (((n % p : ℕ) : ℚ) + ((n / p : ℕ) : ℚ) * (p : ℚ)⁻¹) +
            ((n / p : ℕ) : ℚ) * (p : ℚ)⁻¹ *
              (((p : ℚ) ^ 2 - 1) * Padic.quadPeriodParam p - (p : ℚ)) := by
          field_simp [hp_ne]; ring
      _ = Padic.quadPeriodParam p * (((n % p : ℕ) : ℚ) + ((n / p : ℕ) : ℚ) * (p : ℚ)⁻¹) := by
          rw [hu, sub_self, mul_zero, add_zero]
  exact_mod_cast hrat

/-- If `z : ℂ_[p]` satisfies `v_p(z) < p / (p ^ 2 - 1)`, then `v_p(P_{p^2}(z)) < 0`. -/
theorem complexVal_eval_schneiderTeitelbaumPoly_sq_lt_zero_of_lt {z : ℂ_[p]}
    (hz : Padic.complexVal p z < ((Padic.quadPeriodParam p : ℝ) : WithTop ℝ)) :
    Padic.complexVal p ((schneiderTeitelbaumPoly p ℂ_[p] (p ^ 2)).eval z) < 0 := by
  have hz_ne : z ≠ 0 := by
    rintro rfl; rw [Padic.complexVal_zero] at hz; exact not_top_lt hz
  obtain ⟨v, hv⟩ : ∃ v : ℝ, Padic.complexVal p z = (v : WithTop ℝ) :=
    ⟨_, Padic.complexVal_of_ne_zero p hz_ne⟩
  have hv_lt : v < (Padic.quadPeriodParam p : ℝ) := WithTop.coe_lt_coe.mp (hv ▸ hz)
  have heval : (schneiderTeitelbaumPoly p ℂ_[p] (p ^ 2)).eval z =
      z ^ (p ^ 2) / ((p ^ 2).factorial : ℂ_[p]) + z / (p : ℂ_[p]) := by
    rw [schneiderTeitelbaumPoly_sq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      div_eq_mul_inv, div_eq_mul_inv, mul_comm (z ^ (p ^ 2)), mul_comm z]
  have ht1 : Padic.complexVal p (z ^ (p ^ 2) / ((p ^ 2).factorial : ℂ_[p])) =
      ((((p : ℝ) ^ 2 * v - ((p : ℝ) + 1)) : ℝ) : WithTop ℝ) := by
    rw [Padic.complexVal_div, Padic.complexVal_pow, hv,
      Padic.complexVal_natCast p (Nat.factorial_ne_zero _), padicValNat_factorial_sq p]
    have hpow : ((p ^ 2 : ℕ) : WithTop ℝ) * (v : WithTop ℝ) =
        ((((p : ℝ) ^ 2 * v) : ℝ) : WithTop ℝ) := by
      rw [← WithTop.coe_natCast, ← WithTop.coe_mul, Nat.cast_pow]
    rw [hpow, Nat.cast_add, Nat.cast_one]; rfl
  have ht2 : Padic.complexVal p (z / (p : ℂ_[p])) = (((v - 1) : ℝ) : WithTop ℝ) := by
    rw [Padic.complexVal_div, hv, Padic.complexVal_natCast_self, ← WithTop.coe_one]; rfl
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp2_sub_pos : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by nlinarith
  have hu_real : ((p : ℝ) ^ 2 - 1) * (Padic.quadPeriodParam p : ℝ) = (p : ℝ) := by
    exact_mod_cast Padic.mul_sq_sub_one_quadPeriodParam p
  have hlt_real : (p : ℝ) ^ 2 * v - ((p : ℝ) + 1) < v - 1 := by
    have hmul : ((p : ℝ) ^ 2 - 1) * v < (p : ℝ) :=
      (mul_lt_mul_of_pos_left hv_lt hp2_sub_pos).trans_eq hu_real
    linarith
  have hu_lt_one : (Padic.quadPeriodParam p : ℝ) < 1 := by
    exact_mod_cast Padic.quadPeriodParam_lt_one p
  rw [heval, Padic.complexVal_add_eq_left_of_lt p
    (by rw [ht1, ht2]; exact WithTop.coe_lt_coe.mpr hlt_real), ht1, ← WithTop.coe_zero]
  exact WithTop.coe_lt_coe.mpr (by linarith)

/-- Every Lubin--Tate period `Ω : 𝓞_ℂ_[p]` satisfies `p / (p ^ 2 - 1) ≤ v_p(Ω)` unconditionally
under standard Lean axioms. -/
theorem le_complexVal_of_isLubinTatePeriod {Ω : 𝓞_ℂ_[p]} (hΩ : IsLubinTatePeriod p Ω) :
    ((Padic.quadPeriodParam p : ℝ) : WithTop ℝ) ≤ Padic.complexVal p (Ω : ℂ_[p]) := by
  by_contra! hlt
  exact not_lt_of_ge (zero_le_complexVal_eval_schneiderTeitelbaumPoly p hΩ (p ^ 2))
    (complexVal_eval_schneiderTeitelbaumPoly_sq_lt_zero_of_lt p hlt)

end PeriodValuation

end LubinTate
