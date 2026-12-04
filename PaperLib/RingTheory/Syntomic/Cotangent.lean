module

public import PaperLib.RingTheory.Syntomic.Basic.Local
public import PaperLib.RingTheory.Syntomic.Basic.Permanence
public import PaperLib.RingTheory.Syntomic.Basic.Standard

import PaperLib.RingTheory.Syntomic.CompleteIntersection.Basic
import PaperLib.RingTheory.Syntomic.CompleteIntersection.MiracleFlatness
import PaperLib.RingTheory.Syntomic.CompleteIntersection.Quotient
import PaperLib.RingTheory.Syntomic.CompleteIntersection.Witnesses
import PaperLib.RingTheory.Syntomic.Conormal.Basic
import PaperLib.RingTheory.Syntomic.Conormal.Basis
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.LocalProperties.FinitePresentation
import TauCeti.RingTheory.Extension.Cotangent.Rank
import TauCeti.RingTheory.Syntomic.FittingIdeal

/-!
# The Naive Cotangent Complex, Smoothness Criteria, and Characteristic-`2` Homology

This module completes the naive cotangent complex section (`\label{sec:syntomic-cotangent}`) on top
of `PaperLib.RingTheory.Syntomic.Conormal`:

1. **Projectivity, finite presentation, flatness, and exact conormal fibre rank**
   (`Algebra.IsSyntomic.finitePresentation_cotangent`, `Algebra.IsSyntomic.projective_cotangent`,
   `Algebra.IsSyntomic.flat_cotangent`,
   `Algebra.IsSyntomicOfRelativeDimension.finrank_tensorProduct_cotangent_add`,
   `Algebra.IsSyntomicOfRelativeDimension.eq_of_nontrivial`):
   for every syntomic `R`-algebra `S` and generator family `Q : Algebra.Generators R S κ`,
   the conormal module `Q.toExtension.Cotangent` is projective over `S` and flat over `R` (and
   finitely presented over `S` when `κ` is finite); when `S` has relative dimension `n` and `κ` is
   finite, every field fibre satisfies `dim_F (F ⊗[S] J/J²) + n = #κ`, forcing uniqueness of
   relative dimension `n` when `[Nontrivial S]`.
2. **Differential fibre rank bounds and Fitting-ideal smoothness criteria**
   (`Algebra.IsSyntomicOfRelativeDimension.le_finrank_tensorProduct_kaehlerDifferential`,
   `Algebra.IsSyntomicOfRelativeDimension.fittingIdeal_kaehlerDifferential_le_iff_not_isSmoothAt`,
   `Algebra.IsSyntomicOfRelativeDimension.isSmoothAt_iff_finrank_kaehlerDifferential_le`,
   `Algebra.IsSyntomicOfRelativeDimension.isSmoothAt_iff_finrank_kaehlerDifferential_eq`,
   `Algebra.IsSyntomicOfRelativeDimension.smooth_iff_fittingIdeal_kaehlerDifferential_eq_top`,
   `Algebra.IsSyntomicOfRelativeDimension.smooth_iff_forall_finrank_kaehlerDifferential_le`,
   `Algebra.IsSyntomicOfRelativeDimension.smooth_iff_forall_finrank_kaehlerDifferential_eq`):
   for `S` syntomic of relative dimension `n` over `R`, every field fibre of `Ω[S⁄R]` has dimension
   at least `n`, and `Fitt_n(Ω[S⁄R])` cuts out the exact nonsmooth locus locally and globally.
3. **Characteristic-`2` non-vanishing of first naive cotangent homology**
   (`Algebra.kaehlerDifferentialZModTwoQuotientXSqEquiv`,
   `Algebra.h1CotangentZModTwoQuotientXSqEquiv`,
   `Algebra.not_smooth_zmod_two_quotient_X_sq`,
   `Algebra.zmod_two_quotient_X_sq_cotangent_properties`):
   over `𝔽₂ = ZMod 2`, `S = 𝔽₂[X] ⧸ (X²)` is nontrivial and standard syntomic of relative dimension
   `0` with `Ω[S⁄𝔽₂] ≃ₗ[S] S` free of rank `1`, yet `H₁(L_{S/𝔽₂}) ≃ₗ[S] S` is nontrivial and `S` is
   not smooth over `𝔽₂`.

## Main declarations

- `Algebra.IsSyntomic.finitePresentation_cotangent`, `Algebra.IsSyntomic.projective_cotangent`,
  `Algebra.IsSyntomic.flat_cotangent_self`, `Algebra.IsSyntomic.flat_cotangent`,
  `Algebra.IsSyntomicOfRelativeDimension.finrank_tensorProduct_cotangent_add`,
  `TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.finrank_tensorProduct_cotangent_add`,
  `Algebra.IsSyntomicOfRelativeDimension.eq_of_nontrivial`
- `Algebra.IsSyntomicOfRelativeDimension.le_finrank_tensorProduct_kaehlerDifferential`,
  `Algebra.IsSyntomicOfRelativeDimension.fittingIdeal_kaehlerDifferential_le_iff_not_isSmoothAt`,
  `Algebra.IsSyntomicOfRelativeDimension.isSmoothAt_iff_finrank_kaehlerDifferential_le`,
  `Algebra.IsSyntomicOfRelativeDimension.isSmoothAt_iff_finrank_kaehlerDifferential_eq`,
  `Algebra.IsSyntomicOfRelativeDimension.smooth_iff_fittingIdeal_kaehlerDifferential_eq_top`,
  `Algebra.IsSyntomicOfRelativeDimension.smooth_iff_forall_finrank_kaehlerDifferential_le`,
  `Algebra.IsSyntomicOfRelativeDimension.smooth_iff_forall_finrank_kaehlerDifferential_eq`
- `Algebra.nontrivial_zmod_two_quotient_X_sq`,
  `Algebra.isStandardSyntomicOfRelativeDimension_zmod_two_quotient_X_sq`,
  `Algebra.kaehlerDifferentialZModTwoQuotientXSqEquiv`,
  `Algebra.h1CotangentZModTwoQuotientXSqEquiv`,
  `Algebra.nontrivial_h1Cotangent_zmod_two_quotient_X_sq`,
  `Algebra.not_smooth_zmod_two_quotient_X_sq`,
  `Algebra.zmod_two_quotient_X_sq_cotangent_properties`
-/

public section

open MvPolynomial TensorProduct KaehlerDifferential

/-! ### 1. Projectivity, finite presentation, flatness, and exact conormal fibre rank -/

section SyntomicCotangent

universe u v w

private lemma standardSyntomic_projective_cotangent {R : Type u} {S : Type v} {κ : Type w}
    [CommRing R] [CommRing S] [Algebra R S] [hS : Algebra.IsStandardSyntomic R S]
    (Q : Algebra.Generators R S κ) :
    Module.Projective S Q.toExtension.Cotangent := by
  obtain ⟨n, hn⟩ := hS.exists_isStandardSyntomicOfRelativeDimension
  obtain ⟨ι, σ, _, _, P, hP⟩ := hn.exists_presentation
  have : Module.Free S P.toExtension.Cotangent :=
    P.free_cotangent hP hn.ringKrullDim_fiber_le
  exact (P.toGenerators.cotangent_projective_iff Q).mp inferInstance

private lemma standardSyntomic_finitePresentation_cotangent {R : Type u} {S : Type v} {κ : Type w}
    [CommRing R] [CommRing S] [Algebra R S] [hS : Algebra.IsStandardSyntomic R S] [Finite κ]
    (Q : Algebra.Generators R S κ) :
    Module.FinitePresentation S Q.toExtension.Cotangent := by
  obtain ⟨n, hn⟩ := hS.exists_isStandardSyntomicOfRelativeDimension
  obtain ⟨ι, σ, _, _, P, hP⟩ := hn.exists_presentation
  have : Module.Free S P.toExtension.Cotangent :=
    P.free_cotangent hP hn.ringKrullDim_fiber_le
  have : Module.Finite S P.toExtension.Cotangent :=
    .of_basis (P.basisCotangent hP hn.ringKrullDim_fiber_le)
  have : Module.FinitePresentation S P.toExtension.Cotangent :=
    Module.finitePresentation_of_projective S P.toExtension.Cotangent
  exact (P.toGenerators.cotangent_finitePresentation_iff Q).mp inferInstance

private lemma localizationAway_projective_and_fp_cotangent {R : Type u} {S : Type v} {κ : Type w}
    [CommRing R] [CommRing S] [Algebra R S] [Finite κ]
    (Q : Algebra.Generators R S κ) (t : S)
    (ht : Algebra.IsStandardSyntomic R (Localization.Away t)) :
    Module.Projective (Localization.Away t)
      (Localization.Away t ⊗[S] Q.toExtension.Cotangent) ∧
    Module.FinitePresentation (Localization.Away t)
      (Localization.Away t ⊗[S] Q.toExtension.Cotangent) := by
  let T := Localization.Away t
  obtain ⟨x, hx⟩ := Algebra.Generators.Cotangent.surjective_map_ofComp
    (Algebra.Generators.localizationAway T t) Q (Algebra.Generators.cMulXSubOneCotangent T t)
  let Q_T := (Algebra.Generators.localizationAway T t).comp Q
  let e := Q.cotangentCompLocalizationAwayEquiv t hx
  have : Module.Projective T Q_T.toExtension.Cotangent :=
    @standardSyntomic_projective_cotangent R T _ _ _ _ ht Q_T
  have : Module.FinitePresentation T Q_T.toExtension.Cotangent :=
    @standardSyntomic_finitePresentation_cotangent R T _ _ _ _ ht inferInstance Q_T
  let i : (T ⊗[S] Q.toExtension.Cotangent) →ₗ[T] Q_T.toExtension.Cotangent :=
    e.symm.toLinearMap ∘ₗ LinearMap.inl T _ _
  let r : Q_T.toExtension.Cotangent →ₗ[T] (T ⊗[S] Q.toExtension.Cotangent) :=
    LinearMap.fst T _ _ ∘ₗ e.toLinearMap
  have hri : r.comp i = LinearMap.id := by ext z; simp [i, r]
  have hproj : Module.Projective T (T ⊗[S] Q.toExtension.Cotangent) :=
    Module.Projective.of_split i r hri
  have : Module.Finite T (T ⊗[S] Q.toExtension.Cotangent) :=
    .of_surjective r (Function.LeftInverse.surjective (DFunLike.congr_fun hri))
  exact ⟨hproj, Module.finitePresentation_of_projective T _⟩

namespace Algebra.IsSyntomic

variable {R : Type u} {S : Type v} {κ : Type w} [CommRing R] [CommRing S] [Algebra R S]
  [hS : IsSyntomic R S]

include hS in
/-- For any syntomic `R`-algebra `S` and any finite polynomial generator family
`Q : Generators R S κ`, the conormal module `Q.toExtension.Cotangent` is finitely presented over
`S`. -/
theorem finitePresentation_cotangent [Finite κ] (Q : Generators R S κ) :
    Module.FinitePresentation S Q.toExtension.Cotangent := by
  obtain ⟨s, hs, hst⟩ := hS.exists_span_eq_top
  exact Module.FinitePresentation.of_localizationSpan' s hs
    (fun g ↦ TensorProduct.mk S (Localization.Away g.1) Q.toExtension.Cotangent 1)
    fun g ↦ (localizationAway_projective_and_fp_cotangent Q g.1 (hst g.1 g.2)).2

include hS in
/-- For any syntomic `R`-algebra `S` and any polynomial generator family `Q : Generators R S κ`,
the conormal module `Q.toExtension.Cotangent` is projective over `S`. -/
theorem projective_cotangent (Q : Generators R S κ) :
    Module.Projective S Q.toExtension.Cotangent := by
  have : FinitePresentation R S := hS.finitePresentation
  let Q₀ := (Presentation.ofFinitePresentation R S).toGenerators
  suffices Module.Projective S Q₀.toExtension.Cotangent from
    (Q₀.cotangent_projective_iff Q).mp this
  have : Module.FinitePresentation S Q₀.toExtension.Cotangent :=
    finitePresentation_cotangent Q₀
  obtain ⟨s, hs, hst⟩ := hS.exists_span_eq_top
  refine Module.projective_of_localization_maximal fun m hm ↦ ?_
  have : m.IsPrime := hm.isPrime
  obtain ⟨t, hts, hdisj⟩ := Ideal.exists_disjoint_powers_of_span_eq_top s hs m hm.ne_top
  have hsub : Submonoid.powers t ≤ m.primeCompl := fun _ hx ↦ Set.disjoint_right.mp hdisj hx
  let T := Localization.Away t
  let Sm := Localization.AtPrime m
  let _ : Algebra T Sm :=
    IsLocalization.localizationAlgebraOfSubmonoidLe T Sm (Submonoid.powers t) m.primeCompl hsub
  have : IsScalarTower S T Sm :=
    IsLocalization.localization_isScalarTower_of_submonoid_le T Sm (Submonoid.powers t)
      m.primeCompl hsub
  have : Module.Projective T (T ⊗[S] Q₀.toExtension.Cotangent) :=
    (localizationAway_projective_and_fp_cotangent Q₀ t (hst t hts)).1
  let e₁ := TensorProduct.AlgebraTensorModule.cancelBaseChange S T Sm Sm Q₀.toExtension.Cotangent
  let e₂ := (IsLocalizedModule.isBaseChange m.primeCompl Sm
    (LocalizedModule.mkLinearMap m.primeCompl Q₀.toExtension.Cotangent)).equiv
  exact Module.Projective.of_equiv (e₁ ≪≫ₗ e₂)

include hS in
/-- For any syntomic `R`-algebra `S` and any polynomial generator family `Q : Generators R S κ`,
the conormal module `Q.toExtension.Cotangent` is flat over `S`. -/
theorem flat_cotangent_self (Q : Generators R S κ) :
    Module.Flat S Q.toExtension.Cotangent :=
  have := projective_cotangent (hS := hS) Q
  inferInstance

include hS in
/-- For any syntomic `R`-algebra `S` and any polynomial generator family `Q : Generators R S κ`,
the conormal module `Q.toExtension.Cotangent` is flat over the base ring `R`. -/
theorem flat_cotangent (Q : Generators R S κ) :
    Module.Flat R Q.toExtension.Cotangent := by
  have : Module.Flat R S := hS.flat
  have : Module.Flat S Q.toExtension.Cotangent := flat_cotangent_self Q
  exact Module.Flat.trans R S Q.toExtension.Cotangent

end Algebra.IsSyntomic

namespace Algebra.IsSyntomicOfRelativeDimension

variable {n m : ℕ} {R : Type u} {S : Type v} {κ : Type w}
  [CommRing R] [CommRing S] [Algebra R S]

/-- For an `R`-algebra `S` that is syntomic of relative dimension `n`, the conormal module of any
finite polynomial generator family is finitely presented over `S`. -/
theorem finitePresentation_cotangent [IsSyntomicOfRelativeDimension n R S] [Finite κ]
    (Q : Generators R S κ) :
    Module.FinitePresentation S Q.toExtension.Cotangent := by
  have := isSyntomic n (R := R) (S := S)
  exact IsSyntomic.finitePresentation_cotangent Q

/-- For an `R`-algebra `S` that is syntomic of relative dimension `n`, the conormal module of any
polynomial generator family is projective over `S`. -/
theorem projective_cotangent [IsSyntomicOfRelativeDimension n R S] (Q : Generators R S κ) :
    Module.Projective S Q.toExtension.Cotangent := by
  have := isSyntomic n (R := R) (S := S)
  exact IsSyntomic.projective_cotangent Q

/-- For an `R`-algebra `S` that is syntomic of relative dimension `n`, the conormal module of any
polynomial generator family is flat over `R`. -/
theorem flat_cotangent [IsSyntomicOfRelativeDimension n R S] (Q : Generators R S κ) :
    Module.Flat R Q.toExtension.Cotangent := by
  have := isSyntomic n (R := R) (S := S)
  exact IsSyntomic.flat_cotangent Q

private lemma finrank_tensorProduct_cotangent_add_of_standard
    [hS : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension n R S] [Finite κ]
    (Q : Generators R S κ) (F : Type*) [Field F] [Algebra S F] :
    Module.finrank F (F ⊗[S] Q.toExtension.Cotangent) + n = Nat.card κ := by
  obtain ⟨ι, σ, _, _, P, hP⟩ := hS.exists_presentation
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype κ := Fintype.ofFinite κ
  let _ : Fintype σ := Fintype.ofFinite σ
  have := hS.finitePresentation
  have : Module.Finite S Q.toExtension.Cotangent :=
    Extension.Cotangent.finite Q.fg_ker_of_finitePresentation
  let bP := P.basisCotangent hP hS.ringKrullDim_fiber_le
  have : Module.Finite S P.toExtension.Cotangent := .of_basis bP
  let e := (P.toGenerators.cotangentProdFinsuppEquiv Q).baseChange S F _ _
  let eL := TensorProduct.prodRight S F F Q.toExtension.Cotangent (ι →₀ S)
  let eR := TensorProduct.prodRight S F F P.toExtension.Cotangent (κ →₀ S)
  have heq := (eL.symm ≪≫ₗ e ≪≫ₗ eR).finrank_eq
  rw [Module.finrank_prod, Module.finrank_prod,
    Module.finrank_eq_card_basis ((Finsupp.basisSingleOne (ι := ι) (R := S)).baseChange F),
    Module.finrank_eq_card_basis (bP.baseChange F),
    Module.finrank_eq_card_basis ((Finsupp.basisSingleOne (ι := κ) (R := S)).baseChange F),
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    hP] at heq
  omega

/-- **Exact conormal fibre rank formula**: if `S` is syntomic of relative dimension `n` over `R`
and `Q : Generators R S κ` (`[Finite κ]`), then for every field `F` and ring homomorphism `S → F`,
`Module.finrank F (F ⊗[S] Q.toExtension.Cotangent) + n = Nat.card κ`. -/
theorem finrank_tensorProduct_cotangent_add [hS : IsSyntomicOfRelativeDimension n R S] [Finite κ]
    (Q : Generators R S κ) (F : Type*) [Field F] [Algebra S F] :
    Module.finrank F (F ⊗[S] Q.toExtension.Cotangent) + n = Nat.card κ := by
  let _ : Fintype κ := Fintype.ofFinite κ
  have := hS.finitePresentation
  have : Module.Finite S Q.toExtension.Cotangent :=
    Extension.Cotangent.finite Q.fg_ker_of_finitePresentation
  obtain ⟨s, hs, hst⟩ := hS.exists_span_eq_top
  let q : Ideal S := RingHom.ker (algebraMap S F)
  have hq_prime : q.IsPrime := RingHom.ker_isPrime _
  obtain ⟨t, hts, hdisj⟩ := Ideal.exists_disjoint_powers_of_span_eq_top s hs q hq_prime.ne_top
  have ht_notMem : t ∉ q := Set.disjoint_right.mp hdisj (Submonoid.mem_powers t)
  have ht_unit : IsUnit (algebraMap S F t) :=
    IsUnit.mk0 _ fun h0 ↦ ht_notMem (RingHom.mem_ker.mpr h0)
  let T := Localization.Away t
  let φ_TF : T →+* F := IsLocalization.Away.lift t ht_unit
  let _ : Algebra T F := φ_TF.toAlgebra
  have : IsScalarTower S T F :=
    .of_algebraMap_eq fun x ↦ (IsLocalization.Away.lift_eq t ht_unit x).symm
  have : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension n R T := hst t hts
  have hstd := finrank_tensorProduct_cotangent_add_of_standard (n := n)
    ((Generators.localizationAway T t).comp Q) F
  rw [Q.finrank_tensor_cotangent_comp_localizationAway t (T := T) (F := F),
    Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_unit,
    ← Nat.card_eq_fintype_card] at hstd
  omega

/-- If a nontrivial `R`-algebra `S` is syntomic of relative dimensions `n` and `m`, then `n = m`. -/
theorem eq_of_nontrivial [Nontrivial S]
    [h₁ : IsSyntomicOfRelativeDimension n R S] [h₂ : IsSyntomicOfRelativeDimension m R S] :
    n = m := by
  have := h₁.finitePresentation
  let Q := (Presentation.ofFinitePresentation R S).toGenerators
  obtain ⟨q, hq⟩ := Ideal.exists_maximal S
  let _ : Field (S ⧸ q) := Ideal.Quotient.field q
  have e₁ := finrank_tensorProduct_cotangent_add (n := n) Q (S ⧸ q)
  have e₂ := finrank_tensorProduct_cotangent_add (n := m) Q (S ⧸ q)
  omega

end Algebra.IsSyntomicOfRelativeDimension

namespace TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension

/-- Specialization of `Algebra.IsSyntomicOfRelativeDimension.finrank_tensorProduct_cotangent_add`
to standard syntomic algebras of relative dimension `n`. -/
theorem finrank_tensorProduct_cotangent_add {n : ℕ} {R : Type u} {S : Type v} {κ : Type w}
    [CommRing R] [CommRing S] [Algebra R S] [IsStandardSyntomicOfRelativeDimension n R S]
    [Finite κ] (Q : _root_.Algebra.Generators R S κ) (F : Type*) [Field F] [Algebra S F] :
    Module.finrank F (F ⊗[S] Q.toExtension.Cotangent) + n = Nat.card κ :=
  _root_.Algebra.IsSyntomicOfRelativeDimension.finrank_tensorProduct_cotangent_add Q F

end TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension

end SyntomicCotangent

/-! ### 2. Differential fibre rank bounds and Fitting-ideal smoothness criteria -/

namespace Algebra.IsSyntomicOfRelativeDimension

universe u v

variable {n : ℕ} {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
  [hS : IsSyntomicOfRelativeDimension n R S]

include hS in
/-- **Lower bound on differential fibres**: if `S` is syntomic of relative dimension `n` over `R`,
then for every field `F` and ring homomorphism `S → F`, `n ≤ Module.finrank F (F ⊗[S] Ω[S⁄R])`. -/
theorem le_finrank_tensorProduct_kaehlerDifferential (F : Type*) [Field F] [Algebra S F] :
    n ≤ Module.finrank F (F ⊗[S] Ω[S⁄R]) := by
  have : FinitePresentation R S := hS.finitePresentation
  let Q := (Presentation.ofFinitePresentation R S).toGenerators
  have : Module.Finite S Q.toExtension.Cotangent :=
    Extension.Cotangent.finite Q.fg_ker_of_finitePresentation
  have : Module.Finite S Q.toExtension.CotangentSpace := .of_basis Q.cotangentSpaceBasis
  let f := Q.toExtension.cotangentComplex.baseChange F
  let g := Q.toExtension.toKaehler.baseChange F
  have hg : Function.Surjective g :=
    LinearMap.lTensor_surjective F Q.toExtension.toKaehler_surjective
  have hfg : Function.Exact f g :=
    lTensor_exact F Q.toExtension.exact_cotangentComplex_toKaehler
      Q.toExtension.toKaehler_surjective
  have hmid : Module.finrank F (F ⊗[S] Q.toExtension.CotangentSpace) =
      Nat.card (Fin (Presentation.ofFinitePresentationVars R S)) := by
    rw [Module.finrank_eq_card_basis (Q.cotangentSpaceBasis.baseChange F),
      Nat.card_eq_fintype_card]
  have hnull := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hg, finrank_top, hmid, LinearMap.exact_iff.mp hfg] at hnull
  have hle_cot := LinearMap.finrank_range_le f
  have hexact_cot := finrank_tensorProduct_cotangent_add (n := n) Q F
  omega

include hS in
/-- **Fitting-ideal characterization of the nonsmooth locus** (Stacks Tags 00T7, 0C58): for `S`
syntomic of relative dimension `n` over `R` and any prime `q` of `S`,
`TauCeti.fittingIdeal S Ω[S⁄R] n ≤ q` if and only if `S` is not smooth over `R` at `q`. -/
theorem fittingIdeal_kaehlerDifferential_le_iff_not_isSmoothAt (q : Ideal S) [q.IsPrime] :
    @TauCeti.fittingIdeal S Ω[S⁄R] _ _ _
      (by have := hS.finitePresentation; infer_instance) n ≤ q ↔ ¬ IsSmoothAt R q := by
  have : FinitePresentation R S := hS.finitePresentation
  obtain ⟨s, hs, hst⟩ := hS.exists_span_eq_top
  obtain ⟨t, hts, hdisj⟩ :=
    Ideal.exists_disjoint_powers_of_span_eq_top s hs q ‹q.IsPrime›.ne_top
  let T := Localization.Away t
  have hstd : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension n R T := hst t hts
  have := hstd.finitePresentation
  let qT : Ideal T := q.map (algebraMap S T)
  have : qT.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers t) T q inferInstance hdisj.symm
  have hcomap : qT.comap (algebraMap S T) = q :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers t) T inferInstance hdisj.symm
  have : FormallyEtale S T := .of_isLocalization (Submonoid.powers t)
  have hfitt_map : TauCeti.fittingIdeal T Ω[T⁄R] n =
      (TauCeti.fittingIdeal S Ω[S⁄R] n).map (algebraMap S T) :=
    (KaehlerDifferential.isBaseChange_of_formallyEtale R S T).fittingIdeal_eq_map n
  have hfitt_iff : TauCeti.fittingIdeal S Ω[S⁄R] n ≤ q ↔ TauCeti.fittingIdeal T Ω[T⁄R] n ≤ qT := by
    rw [hfitt_map, Ideal.map_le_iff_le_comap, hcomap]
  have hsm_iff : IsSmoothAt R q ↔ IsSmoothAt R qT := by
    have hpt : PrimeSpectrum.comap (algebraMap S T) ⟨qT, inferInstance⟩ = ⟨q, ‹_›⟩ :=
      PrimeSpectrum.ext hcomap
    have hset := Set.ext_iff.mp (smoothLocus_comap_of_isLocalization (R := R) (A := S) (Af := T) t)
      ⟨qT, inferInstance⟩
    rw [Set.mem_preimage, hpt] at hset
    exact hset
  rw [hfitt_iff, hsm_iff]
  exact Ideal.fittingIdeal_kaehlerDifferential_le_iff_not_isSmoothAt (R := R) (S := T) (n := n) qT

include hS in
/-- **Upper fibre-rank criterion for smoothness at a prime**: for `S` syntomic of relative
dimension `n` over `R` and `q` prime in `S`, `S` is smooth over `R` at `q` if and only if
`Module.finrank q.ResidueField (q.ResidueField ⊗[S] Ω[S⁄R]) ≤ n`. -/
theorem isSmoothAt_iff_finrank_kaehlerDifferential_le (q : Ideal S) [q.IsPrime] :
    IsSmoothAt R q ↔ Module.finrank q.ResidueField (q.ResidueField ⊗[S] Ω[S⁄R]) ≤ n := by
  have : FinitePresentation R S := hS.finitePresentation
  have h := (fittingIdeal_kaehlerDifferential_le_iff_not_isSmoothAt (n := n) (R := R) q).not
  rw [not_not, TauCeti.fittingIdeal_le_iff_lt_finrank, not_lt] at h
  exact h.symm

include hS in
/-- **Exact fibre-rank criterion for smoothness at a prime**: for `S` syntomic of relative
dimension `n` over `R` and `q` prime in `S`, `S` is smooth over `R` at `q` if and only if
`Module.finrank q.ResidueField (q.ResidueField ⊗[S] Ω[S⁄R]) = n`. -/
theorem isSmoothAt_iff_finrank_kaehlerDifferential_eq (q : Ideal S) [q.IsPrime] :
    IsSmoothAt R q ↔ Module.finrank q.ResidueField (q.ResidueField ⊗[S] Ω[S⁄R]) = n := by
  rw [isSmoothAt_iff_finrank_kaehlerDifferential_le (n := n), le_antisymm_iff]
  exact (and_iff_left
    (le_finrank_tensorProduct_kaehlerDifferential (n := n) (R := R) (S := S) q.ResidueField)).symm

include hS in
/-- **Global Fitting-ideal criterion for smoothness**: a syntomic `R`-algebra `S` of relative
dimension `n` is smooth over `R` if and only if `TauCeti.fittingIdeal S Ω[S⁄R] n = ⊤`. -/
theorem smooth_iff_fittingIdeal_kaehlerDifferential_eq_top :
    Smooth R S ↔
      @TauCeti.fittingIdeal S Ω[S⁄R] _ _ _
        (by have := hS.finitePresentation; infer_instance) n = ⊤ := by
  have : FinitePresentation R S := hS.finitePresentation
  have hsm_iff : Smooth R S ↔ smoothLocus R S = Set.univ := by
    rw [smoothLocus_eq_univ_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, inferInstance⟩⟩
  rw [hsm_iff, Set.eq_univ_iff_forall]
  refine ⟨fun hall ↦ ?_, fun htop ⟨q, hq⟩ ↦ ?_⟩
  · by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    have : m.IsPrime := hm.isPrime
    exact (fittingIdeal_kaehlerDifferential_le_iff_not_isSmoothAt (n := n) m).mp hle
      (hall ⟨m, inferInstance⟩)
  · change IsSmoothAt R q
    by_contra hnot
    have hle := (fittingIdeal_kaehlerDifferential_le_iff_not_isSmoothAt (n := n) q).mpr hnot
    rw [htop] at hle
    exact hq.ne_top (top_le_iff.mp hle)

include hS in
/-- **Global differential fibre-rank upper-bound criterion for smoothness**: a syntomic `R`-algebra
`S` of relative dimension `n` is smooth over `R` if and only if every prime fibre of `Ω[S⁄R]` has
dimension at most `n`. -/
theorem smooth_iff_forall_finrank_kaehlerDifferential_le :
    Smooth R S ↔
      ∀ (q : Ideal S) [q.IsPrime],
        Module.finrank q.ResidueField (q.ResidueField ⊗[S] Ω[S⁄R]) ≤ n := by
  have : FinitePresentation R S := hS.finitePresentation
  rw [smooth_iff_fittingIdeal_kaehlerDifferential_eq_top (n := n)]
  refine ⟨fun htop q _ ↦ ?_, fun hall ↦ ?_⟩
  · rw [← isSmoothAt_iff_finrank_kaehlerDifferential_le (n := n)]
    by_contra hnot
    have hle := (fittingIdeal_kaehlerDifferential_le_iff_not_isSmoothAt (n := n) q).mpr hnot
    rw [htop] at hle
    exact ‹q.IsPrime›.ne_top (top_le_iff.mp hle)
  · by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    have : m.IsPrime := hm.isPrime
    exact (fittingIdeal_kaehlerDifferential_le_iff_not_isSmoothAt (n := n) m).mp hle
      ((isSmoothAt_iff_finrank_kaehlerDifferential_le (n := n) m).mpr (hall m))

include hS in
/-- **Global exact differential fibre-rank criterion for smoothness**: a syntomic `R`-algebra `S`
of relative dimension `n` is smooth over `R` if and only if every prime fibre of `Ω[S⁄R]` has
dimension `n`. -/
theorem smooth_iff_forall_finrank_kaehlerDifferential_eq :
    Smooth R S ↔
      ∀ (q : Ideal S) [q.IsPrime],
        Module.finrank q.ResidueField (q.ResidueField ⊗[S] Ω[S⁄R]) = n := by
  rw [smooth_iff_forall_finrank_kaehlerDifferential_le (n := n)]
  refine ⟨fun h q _ ↦ le_antisymm (h q)
      (le_finrank_tensorProduct_kaehlerDifferential (n := n) (R := R) _),
    fun h q _ ↦ (h q).le⟩

end Algebra.IsSyntomicOfRelativeDimension

/-! ### 3. Characteristic-`2` non-vanishing of first naive cotangent homology -/

namespace Algebra

section CharTwoCotangent

private abbrev ZModTwoQuotXSq : Type :=
  Polynomial (ZMod 2) ⧸ Ideal.span {(Polynomial.X ^ 2 : Polynomial (ZMod 2))}

private instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private noncomputable def augZModTwoQuotXSq : ZModTwoQuotXSq →ₐ[ZMod 2] ZMod 2 :=
  Ideal.Quotient.liftₐ (Ideal.span {(Polynomial.X ^ 2 : Polynomial (ZMod 2))})
    (Polynomial.aeval 0) fun p hp ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
      simp

/-- Over `ZMod 2`, the dual-number quotient `Polynomial (ZMod 2) ⧸ Ideal.span {Polynomial.X ^ 2}`
is nontrivial. -/
theorem nontrivial_zmod_two_quotient_X_sq :
    Nontrivial (Polynomial (ZMod 2) ⧸ Ideal.span {(Polynomial.X ^ 2 : Polynomial (ZMod 2))}) :=
  augZModTwoQuotXSq.toRingHom.domain_nontrivial

/-- Over `ZMod 2`, `Polynomial (ZMod 2) ⧸ Ideal.span {Polynomial.X ^ 2}` is standard syntomic of
relative dimension `0`. -/
theorem isStandardSyntomicOfRelativeDimension_zmod_two_quotient_X_sq :
    TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension 0 (ZMod 2)
      (Polynomial (ZMod 2) ⧸ Ideal.span {(Polynomial.X ^ 2 : Polynomial (ZMod 2))}) :=
  (Polynomial.monic_X_pow (R := ZMod 2) 2).isStandardSyntomicOfRelativeDimension_quotient

private noncomputable def mvQuotEquivZModTwoQuotXSq :
    (MvPolynomial Unit (ZMod 2) ⧸
      Ideal.span (Set.range fun _ : Unit ↦ (X () ^ 2 : MvPolynomial Unit (ZMod 2)))) ≃ₐ[ZMod 2]
    ZModTwoQuotXSq := by
  let e_poly : MvPolynomial Unit (ZMod 2) ≃ₐ[ZMod 2] Polynomial (ZMod 2) :=
    MvPolynomial.uniqueAlgEquiv (ZMod 2) Unit
  let I_mv : Ideal (MvPolynomial Unit (ZMod 2)) :=
    Ideal.span (Set.range fun _ : Unit ↦ (X () ^ 2 : MvPolynomial Unit (ZMod 2)))
  let I_p : Ideal (Polynomial (ZMod 2)) := Ideal.span {(Polynomial.X ^ 2 : Polynomial (ZMod 2))}
  have hmap : I_p = I_mv.map (e_poly : MvPolynomial Unit (ZMod 2) →+* Polynomial (ZMod 2)) := by
    simp [I_mv, I_p, Set.range_const, Ideal.map_span, e_poly]
  exact Ideal.quotientEquivAlg I_mv I_p e_poly hmap

private noncomputable def presZModTwoQuotXSq :
    Presentation (ZMod 2) ZModTwoQuotXSq Unit Unit :=
  (Presentation.naive (v := fun _ : Unit ↦ (X () ^ 2 : MvPolynomial Unit (ZMod 2)))).ofAlgEquiv
    mvQuotEquivZModTwoQuotXSq

private lemma presZModTwoQuotXSq_cotangentComplex_eq_zero :
    presZModTwoQuotXSq.toExtension.cotangentComplex = 0 := by
  have hstd := isStandardSyntomicOfRelativeDimension_zmod_two_quotient_X_sq
  have hcard : Nat.card Unit = 0 + Nat.card Unit := by simp
  let b_cot := presZModTwoQuotXSq.basisCotangent hcard hstd.ringKrullDim_fiber_le
  refine b_cot.ext fun u ↦ ?_
  rw [presZModTwoQuotXSq.basisCotangent_apply hcard hstd.ringKrullDim_fiber_le u,
    LinearMap.zero_apply]
  apply presZModTwoQuotXSq.cotangentSpaceBasis.repr.injective
  rw [map_zero]
  refine Finsupp.ext fun v ↦ ?_
  rw [Finsupp.coe_zero, Pi.zero_apply]
  rw [Extension.cotangentComplex_mk]
  have hrepr := presZModTwoQuotXSq.cotangentSpaceBasis_repr_one_tmul
    (presZModTwoQuotXSq.relation u) v
  have hrel : presZModTwoQuotXSq.relation u = (X () ^ 2 : MvPolynomial Unit (ZMod 2)) := rfl
  have hpderiv : pderiv v (X () ^ 2 : MvPolynomial Unit (ZMod 2)) = 0 := by
    cases v
    rw [sq, Derivation.leibniz, pderiv_X_self, smul_eq_mul, mul_one, ← two_mul]
    have h2 : (2 : MvPolynomial Unit (ZMod 2)) = 0 := by
      change algebraMap (ZMod 2) (MvPolynomial Unit (ZMod 2)) 2 = 0
      have h2' : (2 : ZMod 2) = 0 := rfl
      rw [h2', map_zero]
    rw [h2, zero_mul]
  change presZModTwoQuotXSq.cotangentSpaceBasis.repr _ v = 0
  rw [hrepr, hrel, hpderiv, map_zero]

/-- Explicit `S`-linear isomorphism identifying `Ω[S⁄ZMod 2] ≃ₗ[S] S` for
`S = Polynomial (ZMod 2) ⧸ Ideal.span {Polynomial.X ^ 2}`: in characteristic `2`,
`d(X²) = 2 X dX = 0` so `Ω[S⁄ZMod 2]` is free of rank `1` over `S`. -/
noncomputable def kaehlerDifferentialZModTwoQuotientXSqEquiv :
    let S := Polynomial (ZMod 2) ⧸ Ideal.span {(Polynomial.X ^ 2 : Polynomial (ZMod 2))}
    Ω[S⁄ZMod 2] ≃ₗ[S] S :=
  let P := presZModTwoQuotXSq
  have hbij : Function.Bijective P.toExtension.toKaehler := by
    refine ⟨?_, P.toExtension.toKaehler_surjective⟩
    rw [← LinearMap.ker_eq_bot,
      LinearMap.exact_iff.mp P.toExtension.exact_cotangentComplex_toKaehler,
      presZModTwoQuotXSq_cotangentComplex_eq_zero, LinearMap.range_zero]
  (LinearEquiv.ofBijective P.toExtension.toKaehler hbij).symm ≪≫ₗ
    P.cotangentSpaceBasis.repr ≪≫ₗ Finsupp.uniqueLinearEquiv _ _ ()

/-- Explicit `S`-linear isomorphism identifying `H₁(L_{S/ZMod 2}) ≃ₗ[S] S` for
`S = Polynomial (ZMod 2) ⧸ Ideal.span {Polynomial.X ^ 2}`: in characteristic `2`, the naive
cotangent differential vanishes identically, so `H₁(L_{S/ZMod 2})` equals the rank-`1` free
conormal module `(X²) ⧸ (X⁴)`. -/
noncomputable def h1CotangentZModTwoQuotientXSqEquiv :
    let S := Polynomial (ZMod 2) ⧸ Ideal.span {(Polynomial.X ^ 2 : Polynomial (ZMod 2))}
    H1Cotangent (ZMod 2) S ≃ₗ[S] S :=
  let P := presZModTwoQuotXSq
  have hstd := isStandardSyntomicOfRelativeDimension_zmod_two_quotient_X_sq
  have hcard : Nat.card Unit = 0 + Nat.card Unit := by simp
  let b_cot := P.basisCotangent hcard hstd.ringKrullDim_fiber_le
  have hbij_ι : Function.Bijective P.toExtension.h1Cotangentι := by
    refine ⟨P.toExtension.h1Cotangentι_injective, fun x ↦ ⟨⟨x, ?_⟩, rfl⟩⟩
    rw [LinearMap.mem_ker, presZModTwoQuotXSq_cotangentComplex_eq_zero, LinearMap.zero_apply]
  P.equivH1Cotangent.symm ≪≫ₗ
    LinearEquiv.ofBijective P.toExtension.h1Cotangentι hbij_ι ≪≫ₗ
    b_cot.repr ≪≫ₗ Finsupp.uniqueLinearEquiv _ _ ()

/-- Over `ZMod 2`, the first naive cotangent homology of
`Polynomial (ZMod 2) ⧸ Ideal.span {Polynomial.X ^ 2}` is nontrivial. -/
theorem nontrivial_h1Cotangent_zmod_two_quotient_X_sq :
    Nontrivial
      (H1Cotangent (ZMod 2)
        (Polynomial (ZMod 2) ⧸ Ideal.span {(Polynomial.X ^ 2 : Polynomial (ZMod 2))})) := by
  have := nontrivial_zmod_two_quotient_X_sq
  exact h1CotangentZModTwoQuotientXSqEquiv.toEquiv.nontrivial

/-- Over `ZMod 2`, `Polynomial (ZMod 2) ⧸ Ideal.span {Polynomial.X ^ 2}` is not smooth, even
though `Ω[S⁄ZMod 2]` is free of rank `1` over `S`. -/
theorem not_smooth_zmod_two_quotient_X_sq :
    ¬ Smooth (ZMod 2)
      (Polynomial (ZMod 2) ⧸ Ideal.span {(Polynomial.X ^ 2 : Polynomial (ZMod 2))}) := by
  intro hsm
  have := isStandardSyntomicOfRelativeDimension_zmod_two_quotient_X_sq
  let q : Ideal ZModTwoQuotXSq := RingHom.ker augZModTwoQuotXSq.toRingHom
  have : q.IsPrime := RingHom.ker_isPrime _
  have hle := (IsSyntomicOfRelativeDimension.smooth_iff_forall_finrank_kaehlerDifferential_le
    (n := 0) (R := ZMod 2) (S := ZModTwoQuotXSq)).mp hsm q
  let e_fib : q.ResidueField ⊗[ZModTwoQuotXSq] Ω[ZModTwoQuotXSq⁄ZMod 2] ≃ₗ[q.ResidueField]
      q.ResidueField :=
    kaehlerDifferentialZModTwoQuotientXSqEquiv.baseChange ZModTwoQuotXSq q.ResidueField _ _ ≪≫ₗ
      TensorProduct.AlgebraTensorModule.rid ZModTwoQuotXSq q.ResidueField q.ResidueField
  rw [e_fib.finrank_eq, Module.finrank_self] at hle
  omega

/-- Complete package of characteristic-`2` cotangent properties for
`S = Polynomial (ZMod 2) ⧸ Ideal.span {Polynomial.X ^ 2}`: `S` is nontrivial and standard
syntomic of relative dimension `0` over `ZMod 2`, has `Ω[S⁄ZMod 2]` free of rank `1`
(`Ω[S⁄ZMod 2] ≃ₗ[S] S`), has nontrivial `H₁(L_{S/ZMod 2}) ≃ₗ[S] S`, and is not smooth over
`ZMod 2`. -/
theorem zmod_two_quotient_X_sq_cotangent_properties :
    let S := Polynomial (ZMod 2) ⧸ Ideal.span {(Polynomial.X ^ 2 : Polynomial (ZMod 2))}
    Nontrivial S ∧
      TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension 0 (ZMod 2) S ∧
      Nonempty (Ω[S⁄ZMod 2] ≃ₗ[S] S) ∧
      Nonempty (H1Cotangent (ZMod 2) S ≃ₗ[S] S) ∧
      Nontrivial (H1Cotangent (ZMod 2) S) ∧
      ¬ Smooth (ZMod 2) S :=
  ⟨nontrivial_zmod_two_quotient_X_sq,
    isStandardSyntomicOfRelativeDimension_zmod_two_quotient_X_sq,
    ⟨kaehlerDifferentialZModTwoQuotientXSqEquiv⟩,
    ⟨h1CotangentZModTwoQuotientXSqEquiv⟩,
    nontrivial_h1Cotangent_zmod_two_quotient_X_sq,
    not_smooth_zmod_two_quotient_X_sq⟩

end CharTwoCotangent

end Algebra
