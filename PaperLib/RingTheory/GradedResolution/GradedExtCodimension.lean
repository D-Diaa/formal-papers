module

public import PaperLib.RingTheory.GradedResolution.GradedHilbertGrowth
public import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
public import Mathlib.Algebra.Module.Shrink
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.KrullDimension.Module
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

import PaperLib.RingTheory.Depth.ExtLocalization
import PaperLib.RingTheory.Depth.Grade
import PaperLib.RingTheory.KrullDimension.ModuleSupport
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.RingTheory.Depth.Basic
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.Support
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.RingTheory.Depth.Basic
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Regularity and `Ext` Codimension over Polynomial Rings

Global projective dimension, height-dimension complementarity, and codimension vanishing /
support-dimension bounds for `Ext` over `MvPolynomial τ K` (`K` a field), proved under standard
Lean axioms.

## Main results

* `PaperLib.MvPolynomial.hasProjectiveDimensionLE_poly`,
  `PaperLib.MvPolynomial.height_add_ringKrullDim_quotient`,
  `PaperLib.MvPolynomial.moduleFinite_ext_of_finite`,
  `PaperLib.MvPolynomial.subsingleton_ext_self_of_lt_height`,
  `PaperLib.MvPolynomial.supportDim_ext_self_le` (with `'` variants and `ℚ[X₀, X₁]` witnesses):
  global projective dimension, height-dimension complementarity, and `Ext` codimension bounds.

## References

* H. Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics 8,
  Cambridge University Press, 1986.
* W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, Cambridge Studies in Advanced Mathematics 39,
  Cambridge University Press, 1993.
-/

public section

universe u v w

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

private noncomputable abbrev qPiece (K τ : Type*) [CommRing K] (p : Ideal (MvPolynomial τ K)) :
    ℤ → Submodule K (MvPolynomial τ K ⧸ p) :=
  TauCeti.GradedAlgebra.quotientPiece (gradedZPiece K τ) p

private lemma exists_nat_ringKrullDim_quotient {K τ : Type*} [Field K] [Finite τ]
    (p : Ideal (MvPolynomial τ K)) [p.IsPrime] :
    ∃ n : ℕ, ringKrullDim (MvPolynomial τ K ⧸ p) = (n : WithBot ℕ∞) := by
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp (ne_of_gt (lt_of_lt_of_le (WithBot.bot_lt_coe 0)
    (Order.krullDim_nonneg : (0 : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial τ K ⧸ p))))
  have hd_lt : d < ⊤ := by
    rw [← WithBot.coe_lt_coe, hd]; exact TauCeti.ringKrullDim_lt_top_of_finiteType K _
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hd_lt.ne
  exact ⟨n, by change Order.krullDim _ = _; rw [← hd, ← hn]; rfl⟩

private lemma exists_nat_height_poly {K τ : Type*} [Field K] [Finite τ]
    (p : Ideal (MvPolynomial τ K)) [p.IsPrime] : ∃ h : ℕ, (h : ℕ∞) = p.height :=
  ENat.ne_top_iff_exists.mp (WithBot.coe_lt_coe.mp (lt_of_le_of_lt
    (Ideal.height_le_ringKrullDim_of_isPrime (I := p))
    (TauCeti.ringKrullDim_lt_top_of_finiteType K (MvPolynomial τ K)))).ne

/-! ## Section 3: Regularity and `Ext` Codimension over `MvPolynomial` -/

section ExtCodimension

open CategoryTheory CategoryTheory.Abelian

/-- Any module over `MvPolynomial τ K` has projective dimension at most `Fintype.card τ`. -/
theorem hasProjectiveDimensionLE_poly {K : Type u} {τ : Type v} [Field K] [Fintype τ]
    [Small.{w} (MvPolynomial τ K)] (M : ModuleCat.{w} (MvPolynomial τ K)) :
    HasProjectiveDimensionLE M (Fintype.card τ) := by
  have hdim : ringKrullDim (MvPolynomial τ K) ≤ ((Fintype.card τ : ℕ) : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_eq_fintype_card]
  exact TauCeti.IsRegularRing.hasProjectiveDimensionLE hdim M

/-- For every prime ideal `p` of `MvPolynomial τ K`, height plus quotient Krull dimension equals
`Fintype.card τ`. -/
theorem height_add_ringKrullDim_quotient {K : Type u} {τ : Type v} [Field K] [Fintype τ]
    (p : Ideal (MvPolynomial τ K)) [p.IsPrime] :
    (p.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial τ K ⧸ p) =
      (Fintype.card τ : WithBot ℕ∞) := by
  rw [Ideal.height_add_ringKrullDim_quotient_of_finiteType K p,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card]

/-- `CategoryTheory.Abelian.Ext L N j` is finitely generated over `MvPolynomial τ K` whenever `L`
and `N` are finitely generated. -/
theorem moduleFinite_ext_of_finite {K : Type u} {τ : Type v} [Field K] [Finite τ]
    [Small.{w} (MvPolynomial τ K)] (L N : ModuleCat.{w} (MvPolynomial τ K))
    [Module.Finite (MvPolynomial τ K) L] [Module.Finite (MvPolynomial τ K) N] (j : ℕ) :
    Module.Finite (MvPolynomial τ K) (Ext.{w} L N j) := by
  let S := MvPolynomial τ K
  induction j generalizing L with
  | zero =>
    exact Module.Finite.equiv ((Ext.linearEquiv₀ (R := S)).trans ModuleCat.homLinearEquiv).symm
  | succ j ih =>
    obtain ⟨r, g, hg⟩ := Module.Finite.exists_fin' S L
    let eShrink : (Fin r → Shrink.{w} S) ≃ₗ[S] (Fin r → S) :=
      LinearEquiv.piCongrRight fun _ ↦ Shrink.linearEquiv.{w} S S
    let F := ModuleCat.of S (Fin r → Shrink.{w} S)
    let π : F ⟶ L := ModuleCat.ofHom (g.comp eShrink.toLinearMap)
    let K' := ModuleCat.of S (LinearMap.ker π.hom)
    let sc : ShortComplex (ModuleCat.{w} S) := ShortComplex.mk
      (ModuleCat.ofHom (LinearMap.ker π.hom).subtype) π
      (by apply ModuleCat.hom_ext; ext ⟨_, hx⟩; exact hx)
    have hsc : sc.ShortExact := ModuleCat.shortComplex_shortExact sc
      (fun x ↦ ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨⟨y, hy⟩, hyx⟩ ↦ hyx ▸ hy⟩)
      Subtype.val_injective (hg.comp eShrink.surjective)
    have _ : Projective F := ModuleCat.projective_of_free ((Pi.basisFun S (Fin r)).map eShrink.symm)
    have hex := TauCeti.exact_precompOfLinear₃ S hsc N j (j + 1) (add_comm 1 j)
    have _ : Module.Finite S F := Module.Finite.equiv eShrink.symm
    have _ : Module.Finite S K' := inferInstance
    exact Module.Finite.of_surjective _ (fun y ↦ (hex y).mp (Ext.eq_zero_of_projective _))

/-- **Codimension Vanishing of `Ext`**: if every prime in `Module.support (MvPolynomial τ K) L`
has height at least `c`, then `Ext^j(L, Shrink S) = 0` for all `j < c`. -/
theorem subsingleton_ext_self_of_lt_height {K : Type u} {τ : Type v} [Field K] [Finite τ]
    [Small.{w} (MvPolynomial τ K)] (L : ModuleCat.{w} (MvPolynomial τ K))
    [Module.Finite (MvPolynomial τ K) L] {c : ℕ}
    (hc : ∀ p ∈ Module.support (MvPolynomial τ K) L, (c : ℕ∞) ≤ p.asIdeal.height)
    {j : ℕ} (hj : j < c) : Subsingleton (Ext.{w} L
      (ModuleCat.of (MvPolynomial τ K) (Shrink.{w} (MvPolynomial τ K))) j) := by
  let S := MvPolynomial τ K; let I := Module.annihilator S L
  have hI_le_L := ModuleCat.depth_le_depth_of_support_subset I L (ModuleCat.of S (Shrink.{w} S))
    (by rw [Module.support_eq_zeroLocus])
  have hc_le_I : (c : ℕ∞) ≤ I.depth (ModuleCat.of S (Shrink.{w} S)) := by
    rw [Ideal.depth_shrink, Ideal.depth_eq_iInf_prime]; refine le_iInf fun p ↦ le_iInf fun hp ↦ ?_
    have hp_supp : p ∈ Module.support S L := by
      rw [Module.support_eq_zeroLocus, PrimeSpectrum.mem_zeroLocus]; exact fun _ hx ↦ hp hx
    let Rₚ := Localization.AtPrime p.asIdeal
    have _ : _root_.IsRegularLocalRing Rₚ :=
      _root_.IsRegularRing.isRegularLocalRing_localization p.asIdeal
    have hdepth_eq : (IsLocalRing.depth (ModuleCat.of Rₚ Rₚ) : WithBot ℕ∞) =
        (p.asIdeal.height : WithBot ℕ∞) := by
      rw [TauCeti.IsRegularLocalRing.depth_eq_ringKrullDim,
        IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal Rₚ]
    rw [Ideal.depth_localizedModule_self p.asIdeal, WithBot.coe_injective hdepth_eq]
    exact hc p hp_supp
  exact ModuleCat.subsingleton_ext_of_lt_depth
    ((Nat.cast_lt.mpr hj).trans_le (hc_le_I.trans hI_le_L))

/-- Same-universe (`Shrink`-free) version of
`PaperLib.MvPolynomial.subsingleton_ext_self_of_lt_height`. -/
theorem subsingleton_ext_self_of_lt_height' {K τ : Type u} [Field K] [Finite τ]
    (L : ModuleCat.{u} (MvPolynomial τ K)) [Module.Finite (MvPolynomial τ K) L] {c : ℕ}
    (hc : ∀ p ∈ Module.support (MvPolynomial τ K) L, (c : ℕ∞) ≤ p.asIdeal.height)
    {j : ℕ} (hj : j < c) :
    Subsingleton (Ext.{u} L (ModuleCat.of (MvPolynomial τ K) (MvPolynomial τ K)) j) := by
  have _ := subsingleton_ext_self_of_lt_height L hc hj
  exact (TauCeti.extLinearEquivOfIso (MvPolynomial τ K) (Iso.refl L)
    (Shrink.linearEquiv.{u} (MvPolynomial τ K) (MvPolynomial τ K)).toModuleIso
    j).symm.injective.subsingleton

/-- **Codimension and Support Dimension of `Ext^j(L, S)`**: every prime `p` in the support of
`Ext^j(L, Shrink S)` satisfies `j ≤ p.height` and `ringKrullDim (S ⧸ p) ≤ card τ - j`, and
`Module.supportDim S (Ext^j(L, Shrink S)) ≤ card τ - j`. -/
theorem supportDim_ext_self_le {K : Type u} {τ : Type v} [Field K] [Fintype τ]
    [Small.{w} (MvPolynomial τ K)] (L : ModuleCat.{w} (MvPolynomial τ K))
    [Module.Finite (MvPolynomial τ K) L] (j : ℕ) :
    (∀ p ∈ Module.support (MvPolynomial τ K) (Ext.{w} L
        (ModuleCat.of (MvPolynomial τ K) (Shrink.{w} (MvPolynomial τ K))) j),
      (j : ℕ∞) ≤ p.asIdeal.height) ∧
    (∀ p ∈ Module.support (MvPolynomial τ K) (Ext.{w} L
        (ModuleCat.of (MvPolynomial τ K) (Shrink.{w} (MvPolynomial τ K))) j),
      ringKrullDim (MvPolynomial τ K ⧸ p.asIdeal) ≤ ((Fintype.card τ - j : ℕ) : WithBot ℕ∞)) ∧
    Module.supportDim (MvPolynomial τ K) (Ext.{w} L
      (ModuleCat.of (MvPolynomial τ K) (Shrink.{w} (MvPolynomial τ K))) j) ≤
      ((Fintype.card τ - j : ℕ) : WithBot ℕ∞) := by
  let S := MvPolynomial τ K; let M := ModuleCat.of S (Shrink.{w} S); let E := Ext.{w} L M j
  have hheight : ∀ p ∈ Module.support S E, (j : ℕ∞) ≤ p.asIdeal.height := by
    intro p hp
    have _ : Nontrivial (LocalizedModule p.asIdeal.primeCompl E) := Module.mem_support_iff.mp hp
    have hnt_ext : Nontrivial (Ext.{w} (L.localizedModule p.asIdeal.primeCompl)
        (M.localizedModule p.asIdeal.primeCompl) j) := by
      rw [← ModuleCat.localizedModuleFunctor_obj, ← ModuleCat.localizedModuleFunctor_obj]
      exact (ModuleCat.localizedModuleExtLinearEquiv
        p.asIdeal.primeCompl L M j).injective.nontrivial
    let Rₚ := Localization.AtPrime p.asIdeal
    have _ : _root_.IsRegularLocalRing Rₚ :=
      _root_.IsRegularRing.isRegularLocalRing_localization p.asIdeal
    obtain ⟨h, hh⟩ := exists_nat_height_poly p.asIdeal
    have hdim_Rp : ringKrullDim Rₚ ≤ (h : WithBot ℕ∞) := by
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal Rₚ, ← hh]; exact le_rfl
    have hpd := TauCeti.IsRegularLocalRing.hasProjectiveDimensionLE hdim_Rp
      (L.localizedModule p.asIdeal.primeCompl)
    by_contra hlt; push Not at hlt
    have hlt_nat : h + 1 ≤ j := by rw [← hh] at hlt; exact_mod_cast hlt
    let _ := hpd
    exact absurd (HasProjectiveDimensionLT.subsingleton _ (h + 1) j hlt_nat _)
      (not_subsingleton_iff_nontrivial.mpr hnt_ext)
  have hkrull : ∀ p ∈ Module.support S E,
      ringKrullDim (S ⧸ p.asIdeal) ≤ ((Fintype.card τ - j : ℕ) : WithBot ℕ∞) := by
    intro p hp; have hsum := height_add_ringKrullDim_quotient p.asIdeal
    obtain ⟨h, hh⟩ := exists_nat_height_poly p.asIdeal
    obtain ⟨qn, hqn⟩ := exists_nat_ringKrullDim_quotient p.asIdeal
    have hjh : j ≤ h := by have h0 := hheight p hp; rw [← hh] at h0; exact_mod_cast h0
    rw [← hh, hqn] at hsum
    have hnat : h + qn = Fintype.card τ := Nat.cast_injective (WithBot.coe_injective hsum)
    rw [hqn]; exact_mod_cast (by omega : qn ≤ Fintype.card τ - j)
  have _ : Module.Finite S E := moduleFinite_ext_of_finite L M j
  refine ⟨hheight, hkrull, ?_⟩
  change Module.supportDim S E ≤ ((Fintype.card τ - j : ℕ) : WithBot ℕ∞)
  rw [Module.supportDim_eq_iSup_minimalPrimes_annihilator]
  exact iSup_le fun p ↦ iSup_le fun hp ↦ hkrull ⟨p, hp.isPrime⟩ (by
    rw [Module.support_eq_zeroLocus, PrimeSpectrum.mem_zeroLocus]; exact fun _ hx ↦ hp.le hx)

/-- Same-universe (`Shrink`-free) version of `PaperLib.MvPolynomial.supportDim_ext_self_le`. -/
theorem supportDim_ext_self_le' {K τ : Type u} [Field K] [Fintype τ]
    (L : ModuleCat.{u} (MvPolynomial τ K)) [Module.Finite (MvPolynomial τ K) L] (j : ℕ) :
    (∀ p ∈ Module.support (MvPolynomial τ K)
        (Ext.{u} L (ModuleCat.of (MvPolynomial τ K) (MvPolynomial τ K)) j),
      (j : ℕ∞) ≤ p.asIdeal.height) ∧
    (∀ p ∈ Module.support (MvPolynomial τ K)
        (Ext.{u} L (ModuleCat.of (MvPolynomial τ K) (MvPolynomial τ K)) j),
      ringKrullDim (MvPolynomial τ K ⧸ p.asIdeal) ≤ ((Fintype.card τ - j : ℕ) : WithBot ℕ∞)) ∧
    Module.supportDim (MvPolynomial τ K)
      (Ext.{u} L (ModuleCat.of (MvPolynomial τ K) (MvPolynomial τ K)) j) ≤
      ((Fintype.card τ - j : ℕ) : WithBot ℕ∞) := by
  let S := MvPolynomial τ K
  let E₁ := Ext.{u} L (ModuleCat.of S (Shrink.{u} S)) j; let E₂ := Ext.{u} L (ModuleCat.of S S) j
  let e : E₁ ≃ₗ[S] E₂ :=
    TauCeti.extLinearEquivOfIso S (Iso.refl L) (Shrink.linearEquiv.{u} S S).toModuleIso j
  have hann : Module.annihilator S E₁ = Module.annihilator S E₂ := by
    ext r; simp only [Module.mem_annihilator]
    refine ⟨fun hr y ↦ ?_, fun hr x ↦ e.injective (by rw [map_smul, map_zero, hr (e x)])⟩
    rw [← e.apply_symm_apply y, ← map_smul, hr (e.symm y), map_zero]
  have hsupp_eq : Module.support S E₁ = Module.support S E₂ := by
    have _ : Module.Finite S E₁ := moduleFinite_ext_of_finite L (ModuleCat.of S (Shrink.{u} S)) j
    have _ : Module.Finite S E₂ := Module.Finite.equiv e
    rw [Module.support_eq_zeroLocus (M := E₁), Module.support_eq_zeroLocus (M := E₂), hann]
  obtain ⟨h1, h2, h3⟩ := supportDim_ext_self_le L j
  exact ⟨fun p hp ↦ h1 p (hsupp_eq ▸ hp), fun p hp ↦ h2 p (hsupp_eq ▸ hp),
    (Module.supportDim_eq_of_support_eq hsupp_eq).symm.trans_le h3⟩

end ExtCodimension

/-! ## Section 4: Concrete `[Nontrivial]` Witness on `ℚ[X₀, X₁] ⧸ (X₀, X₁)` -/

section ConcreteWitness

open CategoryTheory CategoryTheory.Abelian

private lemma support_quotient_idealOfVars_fin2_rat_eq :
    Module.support (MvPolynomial (Fin 2) ℚ)
        (MvPolynomial (Fin 2) ℚ ⧸ MvPolynomial.idealOfVars (Fin 2) ℚ) =
      PrimeSpectrum.zeroLocus (MvPolynomial.idealOfVars (Fin 2) ℚ) := by
  rw [Module.support_of_algebra]; congr 1
  exact congrArg SetLike.coe (Ideal.mk_ker (I := MvPolynomial.idealOfVars (Fin 2) ℚ))

private lemma support_quotient_idealOfVars_fin2_rat :
    ∀ p ∈ Module.support (MvPolynomial (Fin 2) ℚ)
        (MvPolynomial (Fin 2) ℚ ⧸ MvPolynomial.idealOfVars (Fin 2) ℚ),
      (2 : ℕ∞) ≤ p.asIdeal.height ∧
      ringKrullDim (MvPolynomial (Fin 2) ℚ ⧸ p.asIdeal) ≤ (0 : WithBot ℕ∞) := by
  have hm_prime := MvPolynomial.isPrime_idealOfVars (Fin 2) ℚ
  have hm_max := MvPolynomial.isMaximal_idealOfVars (Fin 2) ℚ
  let eAlg : (MvPolynomial (Fin 2) ℚ ⧸ MvPolynomial.idealOfVars (Fin 2) ℚ) ≃+* ℚ :=
    (Ideal.quotEquivOfEq (MvPolynomial.ker_constantCoeff (σ := Fin 2) (R := ℚ)).symm).trans
      (RingHom.quotientKerEquivOfSurjective (fun c ↦ ⟨C c, by simp⟩))
  have hm_ht : (MvPolynomial.idealOfVars (Fin 2) ℚ).height = 2 := by
    have hsum := height_add_ringKrullDim_quotient (MvPolynomial.idealOfVars (Fin 2) ℚ)
    rw [ringKrullDim_eq_of_ringEquiv eAlg, ringKrullDim_eq_zero_of_field, add_zero,
      Fintype.card_fin] at hsum
    exact WithBot.coe_injective hsum
  intro p hp; rw [support_quotient_idealOfVars_fin2_rat_eq, PrimeSpectrum.mem_zeroLocus] at hp
  have hp' : MvPolynomial.idealOfVars (Fin 2) ℚ ≤ p.asIdeal := hp
  rw [← hm_max.eq_of_le p.isPrime.ne_top hp', hm_ht]
  exact ⟨le_rfl, by rw [ringKrullDim_eq_of_ringEquiv eAlg, ringKrullDim_eq_zero_of_field]⟩

/-- For `S = ℚ[X₀, X₁]` and `m = (X₀, X₁)`, `Ext^j_S(S ⧸ m, S)` vanishes for `j < 2`. -/
theorem subsingleton_ext_quotient_idealOfVars_fin2_rat (j : ℕ) (hj : j < 2) :
    Subsingleton (Ext.{0} (ModuleCat.of (MvPolynomial (Fin 2) ℚ)
        (MvPolynomial (Fin 2) ℚ ⧸ MvPolynomial.idealOfVars (Fin 2) ℚ))
      (ModuleCat.of (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)) j) :=
  subsingleton_ext_self_of_lt_height' (ModuleCat.of (MvPolynomial (Fin 2) ℚ)
    (MvPolynomial (Fin 2) ℚ ⧸ MvPolynomial.idealOfVars (Fin 2) ℚ))
    (fun p hp ↦ (support_quotient_idealOfVars_fin2_rat p hp).1) hj

/-- For `S = ℚ[X₀, X₁]` and `m = (X₀, X₁)`, `Ext²_S(S ⧸ m, S)` is nontrivial. -/
theorem nontrivial_ext_two_quotient_idealOfVars_fin2_rat :
    Nontrivial (Ext.{0} (ModuleCat.of (MvPolynomial (Fin 2) ℚ)
        (MvPolynomial (Fin 2) ℚ ⧸ MvPolynomial.idealOfVars (Fin 2) ℚ))
      (ModuleCat.of (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)) 2) := by
  let S := MvPolynomial (Fin 2) ℚ; let m := MvPolynomial.idealOfVars (Fin 2) ℚ
  have hm_eq : m = Ideal.span ({X (0 : Fin 2)} : Set (MvPolynomial (Fin 2) ℚ)) ⊔
      Ideal.span ({X (1 : Fin 2)} : Set (MvPolynomial (Fin 2) ℚ)) := by
    rw [show m = Ideal.span (Set.range (X : Fin 2 → S)) from rfl, ← Ideal.span_union]
    congr 1; ext f; simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> [exact Or.inl hi.symm; exact Or.inr hi.symm],
      fun h ↦ by rcases h with rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]⟩
  have hm_depth : m.depth (ModuleCat.of S S) = 2 := by
    dsimp only [S] at *; rw [hm_eq]; exact _root_.MvPolynomial.depth_span_X_zero_sup_span_X_one_rat
  have hm_max := MvPolynomial.isMaximal_idealOfVars (Fin 2) ℚ
  have hsmul : m • (⊤ : Submodule S (ModuleCat.of S S)) < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦
    hm_max.ne_top ((Ideal.eq_top_iff_one m).mpr (Submodule.smul_le.mpr
      (fun a ha b _ ↦ m.mul_mem_right b ha) (htop ▸ Submodule.mem_top)))
  have hdepth : (ModuleCat.of S (S ⧸ m)).depth (ModuleCat.of S S) = 2 := by
    rw [ModuleCat.depth_eq_depth_of_support_eq m (ModuleCat.of S (S ⧸ m)) (ModuleCat.of S S)
      hsmul support_quotient_idealOfVars_fin2_rat_eq, hm_depth]
  exact ((ModuleCat.depth_eq_iff (ModuleCat.of S (S ⧸ m)) (ModuleCat.of S S) 2).mp hdepth).1

/-- For `S = ℚ[X₀, X₁]` and `m = (X₀, X₁)`, `Module.supportDim S (Ext²_S(S ⧸ m, S)) = 0`. -/
theorem supportDim_ext_two_quotient_idealOfVars_fin2_rat :
    Module.supportDim (MvPolynomial (Fin 2) ℚ) (Ext.{0} (ModuleCat.of (MvPolynomial (Fin 2) ℚ)
        (MvPolynomial (Fin 2) ℚ ⧸ MvPolynomial.idealOfVars (Fin 2) ℚ))
      (ModuleCat.of (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)) 2) = 0 := by
  have _ := nontrivial_ext_two_quotient_idealOfVars_fin2_rat
  have hle := (supportDim_ext_self_le' (ModuleCat.of (MvPolynomial (Fin 2) ℚ)
    (MvPolynomial (Fin 2) ℚ ⧸ MvPolynomial.idealOfVars (Fin 2) ℚ)) 2).2.2
  simp only [Fintype.card_fin, Nat.sub_self, Nat.cast_zero] at hle
  exact le_antisymm hle (Module.supportDim_nonneg_of_nontrivial _ _)

/-- Graded growth verification of `exists_finrank_sum_le_of_supportDim_le` on
`ℚ[X₀, X₁] ⧸ (X₀, X₁)`. -/
theorem exists_finrank_sum_le_quotient_idealOfVars_fin2_rat :
    ∃ C : ℕ, ∀ k : ℕ, ∑ m ∈ Finset.range (k + 1), Module.finrank ℚ
      (TauCeti.GradedAlgebra.quotientPiece (gradedZPiece ℚ (Fin 2))
        (MvPolynomial.idealOfVars (Fin 2) ℚ) (m : ℤ)) ≤ C * (k + 1) ^ 0 := by
  let m := MvPolynomial.idealOfVars (Fin 2) ℚ; let 𝒬 := qPiece ℚ (Fin 2) m
  have hm_hom : m.IsHomogeneous (gradedZPiece ℚ (Fin 2)) := Ideal.homogeneous_span _ _ fun _ hx ↦
    by obtain ⟨i, rfl⟩ := hx; exact ⟨1, MvPolynomial.isHomogeneous_X ℚ i⟩
  let _ : DirectSum.Decomposition 𝒬 := (TauCeti.GradedAlgebra.isInternal_quotientPiece
    (gradedZPiece ℚ (Fin 2)) m hm_hom).chooseDecomposition
  let _ : SetLike.GradedSMul (gradedZPiece ℚ (Fin 2)) 𝒬 :=
    { smul_mem := fun {c₁ c₂ _ _} ha hy ↦ by
        rw [Algebra.smul_def]
        exact TauCeti.GradedAlgebra.mul_mem_quotientPiece _ m
          (TauCeti.GradedAlgebra.mk_mem_quotientPiece _ m ha) hy }
  have hb : ∀ c < (0 : ℤ), 𝒬 c = ⊥ := fun c hc ↦ by
    rw [TauCeti.GradedAlgebra.quotientPiece_eq_bot_iff]; intro y hy
    rw [gradedZPiece_of_neg ℚ (Fin 2) hc, Submodule.mem_bot] at hy; simp [hy]
  obtain ⟨C, hC⟩ := exists_finrank_sum_le_of_supportDim_le (τ := Fin 2) 𝒬 0 hb
    fun p hp ↦ (support_quotient_idealOfVars_fin2_rat p hp).2
  refine ⟨C, fun k ↦ ?_⟩; have hk := hC k
  rwa [Finset.sum_congr rfl fun m _ ↦ (LinearEquiv.ofEq _ _ (by rw [zero_add])).finrank_eq] at hk

end ConcreteWitness

end PaperLib.MvPolynomial
