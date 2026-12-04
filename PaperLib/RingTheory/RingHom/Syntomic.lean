module

public import PaperLib.RingTheory.Syntomic.Basic.Local
public import PaperLib.RingTheory.Syntomic.Basic.Permanence
public import PaperLib.RingTheory.Syntomic.Basic.Standard
public import Mathlib.RingTheory.RingHom.LocallyStandardSmooth
public import TauCeti.RingTheory.RingHom.StandardSyntomic
public import TauCeti.RingTheory.Syntomic.CohenMacaulay

import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.RingTheory.Artinian.Algebra
import Mathlib.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.Extension.Cotangent.Rank
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Ring-Homomorphism API and Sharpness Witnesses for Syntomic Morphisms

Building on canonical universe-polymorphic `Algebra.IsStandardSyntomic`,
`RingHom.IsStandardSyntomic`, `Algebra.IsSyntomic`, and `RingHom.IsSyntomic` from
`PaperLib.RingTheory.Syntomic.Basic` together with `TauCeti.RingTheory.RingHom.StandardSyntomic`,
this module develops the ring-homomorphism dot-notation API and explicit separating witnesses over
`ℚ`.

In `PaperLib.RingTheory.Syntomic.Basic`, existentially quantifying over relative dimension
`n : ℕ` before taking the Zariski target-local closure allows local complete-intersection charts
`R → S_t` to vary in relative dimension across `Spec(S)`. Here we provide the complementary
ring-homomorphism API (uniqueness of relative dimension on nontrivial targets, étale and bijective
implications, flatness, finite presentation, composition, Zariski locality, finite products, and
Cohen–Macaulay ascent) alongside three concrete `[Nontrivial]` witnesses over `ℚ`:
`ℚ[X] × ℚ`, `ℚ[X] / (X²)`, and the non-syntomic flat finitely presented fat point
`ℚ[X₀, X₁] / (X₀², X₀ X₁, X₁²)`.

## Main declarations

* `TauCeti.IsStandardSyntomicOfRelativeDimension.eq_of_nontrivial`,
  `TauCeti.IsStandardSyntomicOfRelativeDimension.of_bijective`: uniqueness of relative dimension
  for ring homomorphisms into a nontrivial target, and bijective standard syntomicity.
* `RingHom.isStandardSyntomic_iff_exists`, `RingHom.IsStandardSmooth.isStandardSyntomic`,
  `RingHom.IsStandardSyntomic.of_bijective`, `RingHom.IsStandardSyntomic.containsIdentities`:
  existential, smoothness, and functoriality bridges for `RingHom.IsStandardSyntomic`.
* `RingHom.IsSyntomic.toAlgebra`, `RingHom.isSyntomic_iff_exists_finset`,
  `RingHom.IsSyntomic.of_isStandardSyntomic`,
  `RingHom.IsSyntomic.of_isStandardSyntomicOfRelativeDimension`, `RingHom.Etale.isSyntomic`,
  `RingHom.IsSyntomic.flat`, `RingHom.IsSyntomic.finitePresentation`, `RingHom.IsSyntomic.id`,
  `RingHom.IsSyntomic.of_bijective`, `RingHom.IsSyntomic.comp`,
  `RingHom.IsSyntomic.containsIdentities`, `RingHom.IsSyntomic.respectsIso`,
  `RingHom.IsSyntomic.holdsForLocalizationAway`, `RingHom.IsSyntomic.localizationPreserves`,
  `RingHom.IsSyntomic.ofLocalizationSpanTarget`, `RingHom.IsSyntomic.ofLocalizationSpan`,
  `RingHom.IsSyntomic.hasFiniteProducts`, `RingHom.IsSyntomic.pi`, `RingHom.IsSyntomic.prod`,
  `RingHom.IsSyntomic.isCohenMacaulay`: ring-homomorphism API for canonical `RingHom.IsSyntomic`.
* Explicit `[Nontrivial]` witnesses over `ℚ`: `ℚ[X] × ℚ`, `ℚ[X] / (X²)`, and `FatPointRing`.
-/

@[expose] public section

open TensorProduct MvPolynomial

namespace TauCeti

universe u v

/-- If `f : R →+* S` into nontrivial `S` is standard syntomic of relative dimensions `m` and `n`,
then `m = n`. -/
theorem IsStandardSyntomicOfRelativeDimension.eq_of_nontrivial {m n : ℕ}
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Nontrivial S] {f : R →+* S}
    (hm : IsStandardSyntomicOfRelativeDimension m f)
    (hn : IsStandardSyntomicOfRelativeDimension n f) : m = n := by
  let _ : _root_.Algebra R S := f.toAlgebra
  have : Algebra.IsStandardSyntomicOfRelativeDimension m R S :=
    (isStandardSyntomicOfRelativeDimension_iff m f).mp hm
  have : Algebra.IsStandardSyntomicOfRelativeDimension n R S :=
    (isStandardSyntomicOfRelativeDimension_iff n f).mp hn
  exact Algebra.IsStandardSyntomicOfRelativeDimension.eq_of_nontrivial (R := R) (S := S)

/-- Every bijective ring homomorphism is standard syntomic of relative dimension `0`. -/
theorem IsStandardSyntomicOfRelativeDimension.of_bijective {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] {f : R →+* S} (hf : Function.Bijective f) :
    IsStandardSyntomicOfRelativeDimension 0 f :=
  (RingHom.IsStandardSmoothOfRelativeDimension.equiv
    (RingEquiv.ofBijective f hf)).isStandardSyntomicOfRelativeDimension

/-- A ring homomorphism that is standard syntomic of relative dimension `n` is standard
syntomic. -/
theorem IsStandardSyntomicOfRelativeDimension.isStandardSyntomic {n : ℕ}
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : IsStandardSyntomicOfRelativeDimension n f) : f.IsStandardSyntomic :=
  .of_isStandardSyntomicOfRelativeDimension hf

/-- Every ring homomorphism locally standard syntomic of fixed relative dimension `n` is
syntomic. -/
theorem isSyntomic_of_locally_isStandardSyntomicOfRelativeDimension {n : ℕ}
    {R S : Type u} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : RingHom.Locally (IsStandardSyntomicOfRelativeDimension n) f) : f.IsSyntomic :=
  (RingHom.isSyntomic_iff_locally f).mpr
    (RingHom.locally_of_locally (·.isStandardSyntomic) hf)

end TauCeti

namespace Algebra

universe u v w

/-- Standard syntomicity is invariant under `R`-algebra equivalences. -/
theorem IsStandardSyntomic.iff_of_algEquiv {R : Type u} {S : Type v} {S' : Type w}
    [CommRing R] [CommRing S] [CommRing S'] [Algebra R S] [Algebra R S'] (e : S ≃ₐ[R] S') :
    IsStandardSyntomic R S ↔ IsStandardSyntomic R S' :=
  ⟨fun _ ↦ of_algEquiv e, fun _ ↦ of_algEquiv e.symm⟩

/-- Every étale `R`-algebra is syntomic over `R`. -/
theorem IsSyntomic.of_etale {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S] [Algebra.Etale R S] :
    IsSyntomic R S :=
  inferInstance

/-- Syntomicity of `R`-algebras is invariant under `R`-algebra equivalences. -/
theorem IsSyntomic.iff_of_algEquiv {R : Type u} {S : Type v} {S' : Type w}
    [CommRing R] [CommRing S] [CommRing S'] [Algebra R S] [Algebra R S'] (e : S ≃ₐ[R] S') :
    IsSyntomic R S ↔ IsSyntomic R S' :=
  ⟨fun _ ↦ of_algEquiv e, fun _ ↦ of_algEquiv e.symm⟩

end Algebra

namespace RingHom

universe u v w

section StandardSyntomic

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- Converting `f.IsStandardSyntomic` into `Algebra.IsStandardSyntomic` on `f.toAlgebra`. -/
theorem IsStandardSyntomic.toAlgebra {f : R →+* S} (hf : f.IsStandardSyntomic) :
    @Algebra.IsStandardSyntomic R S _ _ f.toAlgebra :=
  (isStandardSyntomic_iff f).mp hf

/-- A ring map is standard syntomic iff it is standard syntomic of some relative dimension `n`. -/
theorem isStandardSyntomic_iff_exists (f : R →+* S) :
    f.IsStandardSyntomic ↔ ∃ n : ℕ, TauCeti.IsStandardSyntomicOfRelativeDimension n f := by
  rw [isStandardSyntomic_iff, @Algebra.isStandardSyntomic_iff R S _ _ f.toAlgebra]
  exact exists_congr fun n ↦ (TauCeti.isStandardSyntomicOfRelativeDimension_iff n f).symm

/-- Every standard smooth ring homomorphism is standard syntomic. -/
theorem IsStandardSmooth.isStandardSyntomic {f : R →+* S} (hf : f.IsStandardSmooth) :
    f.IsStandardSyntomic := by
  algebraize [f]
  exact (isStandardSyntomic_iff f).mpr Algebra.IsStandardSyntomic.of_isStandardSmooth

/-- Every bijective ring homomorphism is standard syntomic (of relative dimension `0`). -/
theorem IsStandardSyntomic.of_bijective {f : R →+* S} (hf : Function.Bijective f) :
    f.IsStandardSyntomic :=
  (TauCeti.IsStandardSyntomicOfRelativeDimension.of_bijective hf).isStandardSyntomic

/-- Every localization map away from a single element is standard syntomic. -/
theorem IsStandardSyntomic.algebraMap_isLocalizationAway [Algebra R S] (r : R)
    [IsLocalization.Away r S] : (algebraMap R S).IsStandardSyntomic :=
  isStandardSyntomic_algebraMap.mpr (Algebra.IsStandardSyntomic.localization_away S r)

/-- Standard syntomic ring homomorphisms contain all identity maps. -/
theorem IsStandardSyntomic.containsIdentities : ContainsIdentities.{u} IsStandardSyntomic :=
  IsStandardSyntomic.id

end StandardSyntomic

section SyntomicGeneralUniverses

variable {R : Type u} {S : Type v} {T : Type w} [CommRing R] [CommRing S] [CommRing T]

/-- Converting `f.IsSyntomic` into `Algebra.IsSyntomic` on `f.toAlgebra`. -/
theorem IsSyntomic.toAlgebra {f : R →+* S} (hf : f.IsSyntomic) :
    @Algebra.IsSyntomic R S _ _ f.toAlgebra :=
  (isSyntomic_iff f).mp hf

/-- Every standard syntomic ring homomorphism is syntomic. -/
theorem IsSyntomic.of_isStandardSyntomic {f : R →+* S} (hf : f.IsStandardSyntomic) :
    f.IsSyntomic := by
  let _ : Algebra R S := f.toAlgebra
  have : Algebra.IsStandardSyntomic R S := hf.toAlgebra
  exact (isSyntomic_iff f).mpr inferInstance

/-- Every ring homomorphism that is standard syntomic of relative dimension `n` is syntomic. -/
theorem IsSyntomic.of_isStandardSyntomicOfRelativeDimension {n : ℕ} {f : R →+* S}
    (hf : TauCeti.IsStandardSyntomicOfRelativeDimension n f) : f.IsSyntomic :=
  .of_isStandardSyntomic hf.isStandardSyntomic

/-- Every étale ring homomorphism is syntomic. -/
theorem Etale.isSyntomic {f : R →+* S} (hf : f.Etale) : f.IsSyntomic := by
  let _ : Algebra R S := f.toAlgebra
  have : Algebra.Etale R S := hf.toAlgebra
  exact (isSyntomic_iff f).mpr Algebra.IsSyntomic.of_etale

/-- Every syntomic ring homomorphism is flat. -/
theorem IsSyntomic.flat {f : R →+* S} (hf : f.IsSyntomic) : f.Flat := by
  let _ : Algebra R S := f.toAlgebra
  exact Algebra.IsSyntomic.flat (h := hf.toAlgebra)

/-- Every syntomic ring homomorphism is of finite presentation. -/
theorem IsSyntomic.finitePresentation {f : R →+* S} (hf : f.IsSyntomic) :
    f.FinitePresentation := by
  let _ : Algebra R S := f.toAlgebra
  exact Algebra.IsSyntomic.finitePresentation (h := hf.toAlgebra)

variable (R) in
/-- The identity homomorphism of any commutative ring is syntomic. -/
theorem IsSyntomic.id : (RingHom.id R).IsSyntomic :=
  .of_isStandardSyntomic (IsStandardSyntomic.id R)

/-- Every bijective ring homomorphism is syntomic. -/
theorem IsSyntomic.of_bijective {f : R →+* S} (hf : Function.Bijective f) : f.IsSyntomic :=
  .of_isStandardSyntomic (IsStandardSyntomic.of_bijective hf)

/-- Composition of two syntomic ring homomorphisms is syntomic. -/
theorem IsSyntomic.comp {g : S →+* T} {f : R →+* S}
    (hg : g.IsSyntomic) (hf : f.IsSyntomic) : (g.comp f).IsSyntomic := by
  let _ : Algebra R S := f.toAlgebra
  let _ : Algebra S T := g.toAlgebra
  let _ : Algebra R T := (g.comp f).toAlgebra
  have : IsScalarTower R S T := .of_algebraMap_eq' rfl
  have : Algebra.IsSyntomic R S := hf.toAlgebra
  have : Algebra.IsSyntomic S T := hg.toAlgebra
  exact (isSyntomic_iff (g.comp f)).mpr (Algebra.IsSyntomic.trans R S T)

/-- Finite products of syntomic maps `R →+* S i` are syntomic (even of varying dimension). -/
theorem IsSyntomic.pi {ι : Type*} [_root_.Finite ι] {S : ι → Type v} [∀ i, CommRing (S i)]
    {f : ∀ i, R →+* S i} (hf : ∀ i, (f i).IsSyntomic) : (RingHom.pi f).IsSyntomic := by
  let _ (i : ι) : Algebra R (S i) := (f i).toAlgebra
  have halg : RingHom.pi f = algebraMap R (∀ i, S i) := by ext r i; rfl
  rw [halg, isSyntomic_algebraMap, Algebra.isSyntomic_pi_iff]
  exact fun i ↦ (hf i).toAlgebra

/-- Binary products of syntomic maps `R →+* S` and `R →+* T` are syntomic. -/
theorem IsSyntomic.prod {f : R →+* S} {g : R →+* T}
    (hf : f.IsSyntomic) (hg : g.IsSyntomic) : (f.prod g).IsSyntomic := by
  let _ : Algebra R S := f.toAlgebra
  let _ : Algebra R T := g.toAlgebra
  have halg : f.prod g = algebraMap R (S × T) := by ext r <;> rfl
  rw [halg, isSyntomic_algebraMap, Algebra.isSyntomic_prod_iff]
  exact ⟨hf.toAlgebra, hg.toAlgebra⟩

end SyntomicGeneralUniverses

section SyntomicSameUniverse

variable {R S : Type u} [CommRing R] [CommRing S]

/-- `f : R →+* S` is syntomic iff some finite spanning set `s : Finset S` gives standard syntomic
charts `R →+* S_t`. -/
theorem isSyntomic_iff_exists_finset (f : R →+* S) :
    f.IsSyntomic ↔ ∃ (s : Finset S) (_ : Ideal.span (s : Set S) = ⊤),
      ∀ t ∈ s, ((algebraMap S (Localization.Away t)).comp f).IsStandardSyntomic := by
  rw [isSyntomic_iff_locally]
  exact locally_iff_finite IsStandardSyntomic f

namespace IsSyntomic

/-- Syntomic ring homomorphisms contain all identity homomorphisms. -/
theorem containsIdentities : ContainsIdentities.{u} IsSyntomic := IsSyntomic.id

/-- Syntomicity is invariant under ring isomorphisms on either side. -/
theorem respectsIso : RespectsIso.{u} IsSyntomic :=
  isSyntomic_propertyIsLocal.respectsIso

/-- Syntomicity holds for all localizations away from an element. -/
theorem holdsForLocalizationAway : HoldsForLocalizationAway.{u} IsSyntomic := by
  intro R S _ _ _ r _
  rw [isSyntomic_algebraMap]
  exact Algebra.IsSyntomic.localization_away S r

/-- Syntomic maps are preserved under submonoid localization (`RingHom.LocalizationPreserves`). -/
theorem localizationPreserves : LocalizationPreserves.{u} IsSyntomic :=
  isSyntomic_isStableUnderBaseChange.localizationPreserves

/-- Syntomicity is Zariski-local on the algebraic target. -/
theorem ofLocalizationSpanTarget : OfLocalizationSpanTarget.{u} IsSyntomic :=
  isSyntomic_propertyIsLocal.ofLocalizationSpanTarget

/-- Syntomicity is Zariski-local on the algebraic source. -/
theorem ofLocalizationSpan : OfLocalizationSpan.{u} IsSyntomic :=
  isSyntomic_propertyIsLocal.ofLocalizationSpan

/-- Syntomic ring homomorphisms are closed under finite products (`RingHom.HasFiniteProducts`). -/
theorem hasFiniteProducts : HasFiniteProducts.{u} IsSyntomic := by
  intro R _ ι _ S _ _ hS
  rw [isSyntomic_algebraMap, Algebra.isSyntomic_pi_iff]
  exact fun i ↦ isSyntomic_algebraMap.mp (hS i)

/-- **Cohen–Macaulay ascent**: if `R` is Cohen–Macaulay and `f : R →+* S` is syntomic, then `S` is
Cohen–Macaulay. -/
theorem isCohenMacaulay [TauCeti.Ring.IsCohenMacaulay R] {f : R →+* S} (hf : f.IsSyntomic) :
    TauCeti.Ring.IsCohenMacaulay S := by
  let _ : Algebra R S := f.toAlgebra
  exact Algebra.IsSyntomic.isCohenMacaulay (R := R) (S := S) (h := hf.toAlgebra)

end IsSyntomic

end SyntomicSameUniverse

noncomputable section Witnesses

/-! ### Witness (a): Varying relative dimension on `ℚ →+* Polynomial ℚ × ℚ` -/

/-- The product `ℚ[X] × ℚ` is smooth over `ℚ`. -/
theorem smooth_rat_prod_polynomial : (algebraMap ℚ (Polynomial ℚ × ℚ)).Smooth := by
  have hspan : Ideal.span ({(1, 0), (0, 1)} : Set (Polynomial ℚ × ℚ)) = ⊤ :=
    (Ideal.eq_top_iff_one _).mpr <| by
      have h1 : (1 : Polynomial ℚ × ℚ) = (1, 0) + (0, 1) := by ext <;> simp
      exact h1 ▸ add_mem (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  refine Smooth.ofLocalizationSpanTarget _ _ hspan fun x ↦ ?_
  rcases x with ⟨t, rfl | ht⟩
  · let _ : Algebra (Polynomial ℚ × ℚ) (Polynomial ℚ) := (AlgHom.fst ℚ (Polynomial ℚ) ℚ).toAlgebra
    have : IsLocalization.Away ((1, 0) : Polynomial ℚ × ℚ) (Polynomial ℚ) := IsLocalization.away_fst
    let e := IsLocalization.algEquiv (Submonoid.powers ((1, 0) : Polynomial ℚ × ℚ))
      (Polynomial ℚ) (Localization.Away ((1, 0) : Polynomial ℚ × ℚ))
    have heq : (algebraMap _ (Localization.Away ((1, 0) : Polynomial ℚ × ℚ))).comp
        (algebraMap ℚ (Polynomial ℚ × ℚ)) =
        e.toRingEquiv.toRingHom.comp (algebraMap ℚ (Polynomial ℚ)) :=
      RingHom.ext fun r ↦ (e.commutes (algebraMap ℚ (Polynomial ℚ × ℚ) r)).symm
    have hX : Algebra.IsStandardSmooth ℚ (Polynomial ℚ) :=
      .of_algEquiv (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1))
    exact heq ▸ Smooth.respectsIso.left _ e.toRingEquiv (isStandardSmooth_algebraMap.mpr hX).smooth
  · obtain rfl : t = (0, 1) := Set.mem_singleton_iff.mp ht
    let _ : Algebra (Polynomial ℚ × ℚ) ℚ := (AlgHom.snd ℚ (Polynomial ℚ) ℚ).toAlgebra
    have : IsLocalization.Away ((0, 1) : Polynomial ℚ × ℚ) ℚ := IsLocalization.away_snd
    let e := IsLocalization.algEquiv (Submonoid.powers ((0, 1) : Polynomial ℚ × ℚ))
      ℚ (Localization.Away ((0, 1) : Polynomial ℚ × ℚ))
    have heq : (algebraMap _ (Localization.Away ((0, 1) : Polynomial ℚ × ℚ))).comp
        (algebraMap ℚ (Polynomial ℚ × ℚ)) = e.toRingEquiv.toRingHom.comp (RingHom.id ℚ) :=
      RingHom.ext fun r ↦ (e.commutes (algebraMap ℚ (Polynomial ℚ × ℚ) r)).symm
    exact heq ▸ Smooth.respectsIso.left _ e.toRingEquiv (Smooth.id ℚ)

/-- The product `ℚ[X] × ℚ` is syntomic over `ℚ`. -/
theorem isSyntomic_rat_prod_polynomial : (algebraMap ℚ (Polynomial ℚ × ℚ)).IsSyntomic :=
  smooth_rat_prod_polynomial.isSyntomic

/-- Although `ℚ →+* ℚ[X] × ℚ` is syntomic (and smooth), it is not locally standard syntomic of
relative dimension `n` for any single fixed `n : ℕ`. -/
theorem not_locally_isStandardSyntomicOfRelativeDimension_rat_prod_polynomial (n : ℕ) :
    ¬ Locally (TauCeti.IsStandardSyntomicOfRelativeDimension n)
      (algebraMap ℚ (Polynomial ℚ × ℚ)) := by
  rw [locally_isStandardSyntomicOfRelativeDimension_algebraMap_iff]
  exact Algebra.not_isSyntomicOfRelativeDimension_rat_polynomial_prod n

/-- Although `ℚ →+* ℚ[X] × ℚ` is syntomic, it is not globally standard syntomic over `ℚ`. -/
theorem not_isStandardSyntomic_rat_prod_polynomial :
    ¬ (algebraMap ℚ (Polynomial ℚ × ℚ)).IsStandardSyntomic := by
  rw [isStandardSyntomic_algebraMap]
  exact Algebra.not_isStandardSyntomic_rat_polynomial_prod

/-! ### Witness (b): Syntomic yet neither smooth nor formally unramified (`ℚ[X] / (X²)`) -/

private lemma not_isReduced_rat_dualNumbers :
    ¬ IsReduced (Polynomial ℚ ⧸ Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial ℚ))) := by
  intro hred
  have := hred
  let I : Ideal (Polynomial ℚ) := Ideal.span {Polynomial.X ^ 2}
  have hε2 : (Ideal.Quotient.mk I Polynomial.X) ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _
  have hmem : Polynomial.X ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (IsNilpotent.eq_zero ⟨2, hε2⟩)
  have hle :=
    Polynomial.natDegree_le_of_dvd (Ideal.mem_span_singleton.mp hmem) Polynomial.X_ne_zero
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at hle; omega

/-- `ℚ[X] / (X²)` is standard syntomic of relative dimension `0` over `ℚ`. -/
theorem isStandardSyntomicOfRelativeDimension_zero_rat_dualNumbers :
    TauCeti.IsStandardSyntomicOfRelativeDimension 0
      (algebraMap ℚ (Polynomial ℚ ⧸ Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial ℚ)))) := by
  let I : Ideal (Polynomial ℚ) := Ideal.span {Polynomial.X ^ 2}
  let v : Fin 1 → MvPolynomial (Fin 1) ℚ := fun _ ↦ X 0 ^ 2
  let J : Ideal (MvPolynomial (Fin 1) ℚ) := Ideal.span (Set.range v)
  let ePoly : MvPolynomial (Fin 1) ℚ ≃ₐ[ℚ] Polynomial ℚ := MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)
  have hIJ : I = J.map (ePoly : MvPolynomial (Fin 1) ℚ →+* Polynomial ℚ) := by
    simp [I, J, v, ePoly, Ideal.map_span, Set.range_const]
  let eQuot : (MvPolynomial (Fin 1) ℚ ⧸ J) ≃ₐ[ℚ] (Polynomial ℚ ⧸ I) :=
    Ideal.quotientEquivAlg J I ePoly hIJ
  have : Nontrivial (Polynomial ℚ ⧸ I) := by
    by_contra h; rw [not_nontrivial_iff_subsingleton] at h
    exact not_isReduced_rat_dualNumbers ⟨fun _ _ ↦ Subsingleton.elim _ _⟩
  have : Nontrivial (MvPolynomial (Fin 1) ℚ ⧸ J) := eQuot.toEquiv.nontrivial
  let eAdjoin : AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℚ) ≃ₐ[ℚ] Polynomial ℚ ⧸ I :=
    Ideal.quotientEquivAlgOfEq ℚ rfl
  have : Module.Finite ℚ (AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℚ)) :=
    (AdjoinRoot.powerBasis (pow_ne_zero 2 Polynomial.X_ne_zero)).finite
  have : Module.Finite ℚ (Polynomial ℚ ⧸ I) := Module.Finite.equiv eAdjoin.toLinearEquiv
  have : Module.Finite ℚ (MvPolynomial (Fin 1) ℚ ⧸ J) :=
    Module.Finite.equiv eQuot.symm.toLinearEquiv
  have : IsArtinianRing (MvPolynomial (Fin 1) ℚ ⧸ J) := isArtinian_of_tower ℚ inferInstance
  have hdimJ : ringKrullDim (MvPolynomial (Fin 1) ℚ ⧸ J) ≤ (0 : ℕ) :=
    le_of_eq (ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance)
  have hstdJ : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension 0 ℚ
      (MvPolynomial (Fin 1) ℚ ⧸ J) :=
    (Algebra.Presentation.naive (v := v)).isStandardSyntomicOfRelativeDimension_of_ringKrullDim_le
      (by simp) hdimJ
  exact TauCeti.isStandardSyntomicOfRelativeDimension_algebraMap.mpr (hstdJ.of_algEquiv eQuot)

/-- The dual-number algebra `ℚ[X] / (X²)` is syntomic over `ℚ`. -/
theorem isSyntomic_rat_dualNumbers :
    (algebraMap ℚ
      (Polynomial ℚ ⧸ Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial ℚ)))).IsSyntomic :=
  .of_isStandardSyntomicOfRelativeDimension
    isStandardSyntomicOfRelativeDimension_zero_rat_dualNumbers

/-- `ℚ →+* ℚ[X] / (X²)` is not smooth because `ℚ[X] / (X²)` is non-reduced over `ℚ`. -/
theorem not_smooth_rat_dualNumbers :
    ¬ (algebraMap ℚ (Polynomial ℚ ⧸ Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial ℚ)))).Smooth :=
  fun hsm ↦
    have := smooth_algebraMap.mp hsm
    not_isReduced_rat_dualNumbers (TauCeti.isReduced_of_smooth ℚ _)

/-- `ℚ →+* ℚ[X] / (X²)` is not formally unramified because `ℚ[X] / (X²)` is non-reduced over `ℚ`. -/
theorem not_formallyUnramified_rat_dualNumbers :
    ¬ (algebraMap ℚ
      (Polynomial ℚ ⧸ Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial ℚ)))).FormallyUnramified :=
  fun hunr ↦
    have := formallyUnramified_algebraMap.mp hunr
    not_isReduced_rat_dualNumbers (Algebra.FormallyUnramified.isReduced_of_field ℚ _)

/-! ### Witness (c): Flat and finitely presented yet non-syntomic fat point -/

/-- The homogeneous quadratic ideal `(X₀², X₀ X₁, X₁²) ⊆ ℚ[X₀, X₁]` of a length-`3` fat point. -/
def fatPointIdeal : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {X 0 ^ 2, X 0 * X 1, X 1 ^ 2}

/-- Definitional unfolding of `RingHom.fatPointIdeal`. -/
theorem fatPointIdeal_def : fatPointIdeal = Ideal.span {X 0 ^ 2, X 0 * X 1, X 1 ^ 2} := rfl

private lemma fatPointIdeal_eq_sq : fatPointIdeal = MvPolynomial.idealOfVars (Fin 2) ℚ ^ 2 := by
  refine le_antisymm ?_ ?_
  · rw [fatPointIdeal, Ideal.span_le]; rintro p (rfl | rfl | hp)
    · rw [pow_two, pow_two]
      exact Ideal.mul_mem_mul (Ideal.subset_span ⟨0, rfl⟩) (Ideal.subset_span ⟨0, rfl⟩)
    · rw [pow_two]
      exact Ideal.mul_mem_mul (Ideal.subset_span ⟨0, rfl⟩) (Ideal.subset_span ⟨1, rfl⟩)
    · rw [Set.mem_singleton_iff.mp hp, pow_two, pow_two]
      exact Ideal.mul_mem_mul (Ideal.subset_span ⟨1, rfl⟩) (Ideal.subset_span ⟨1, rfl⟩)
  · rw [MvPolynomial.pow_idealOfVars_eq_span, Ideal.span_le]; rintro _ ⟨d, hd, rfl⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finsupp.degree_eq_sum,
      Fin.sum_univ_two] at hd
    have hd_eq : monomial d (1 : ℚ) = X 0 ^ d 0 * X 1 ^ d 1 := by
      rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    rcases (by omega : (d 0 = 2 ∧ d 1 = 0) ∨ (d 0 = 1 ∧ d 1 = 1) ∨ (d 0 = 0 ∧ d 1 = 2)) with
      ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    · rw [fatPointIdeal_def]; simp only [hd_eq, h0, h1, pow_zero, pow_one, one_mul, mul_one]
      exact Ideal.subset_span (by simp)

/-- Membership in `RingHom.fatPointIdeal`: all coefficients of total degree `< 2` vanish. -/
@[simp, grind =]
theorem mem_fatPointIdeal_iff {p : MvPolynomial (Fin 2) ℚ} :
    p ∈ fatPointIdeal ↔ ∀ m : Fin 2 →₀ ℕ, m.degree < 2 → p.coeff m = 0 := by
  rw [fatPointIdeal_eq_sq, MvPolynomial.mem_pow_idealOfVars_iff']

/-- The Artinian local `ℚ`-algebra `ℚ[X₀, X₁] / (X₀², X₀ X₁, X₁²)` (flat and finitely presented
over `ℚ`, yet not syntomic). -/
abbrev FatPointRing : Type := MvPolynomial (Fin 2) ℚ ⧸ fatPointIdeal

private def fatPointAug : FatPointRing →ₐ[ℚ] ℚ :=
  Ideal.Quotient.liftₐ fatPointIdeal (MvPolynomial.aeval 0) fun _ hp ↦ by
    have hle : fatPointIdeal ≤ RingHom.ker (MvPolynomial.aeval (0 : Fin 2 → ℚ)).toRingHom := by
      rw [fatPointIdeal_def, Ideal.span_le]; rintro _ (rfl | rfl | hq)
      · simp [RingHom.mem_ker]
      · simp [RingHom.mem_ker]
      · rw [Set.mem_singleton_iff.mp hq]; simp [RingHom.mem_ker]
    exact hle hp

private lemma fatPointAug_mk (p : MvPolynomial (Fin 2) ℚ) :
    fatPointAug (Ideal.Quotient.mk fatPointIdeal p) = p.constantCoeff := by
  change Ideal.Quotient.lift fatPointIdeal (MvPolynomial.aeval (0 : Fin 2 → ℚ)).toRingHom _
    (Ideal.Quotient.mk fatPointIdeal p) = p.constantCoeff
  exact (Ideal.Quotient.lift_mk _ _ _).trans
    ((MvPolynomial.aeval_zero p).trans (RingHom.id_apply _))

/-- `FatPointRing` is a nontrivial commutative ring (augmented over `ℚ`). -/
instance instNontrivialFatPointRing : Nontrivial FatPointRing :=
  fatPointAug.toRingHom.domain_nontrivial

/-- The structure map `ℚ →+* FatPointRing` is flat. -/
theorem flat_rat_fatPointRing : (algebraMap ℚ FatPointRing).Flat :=
  Flat.of_isField (Field.toIsField ℚ) _

/-- The structure map `ℚ →+* FatPointRing` is of finite presentation. -/
theorem finitePresentation_rat_fatPointRing : (algebraMap ℚ FatPointRing).FinitePresentation :=
  finitePresentation_algebraMap.mpr <|
    Algebra.FinitePresentation.quotient ⟨{X 0 ^ 2, X 0 * X 1, X 1 ^ 2}, by simp [fatPointIdeal_def]⟩

private lemma isUnit_of_fatPointAug_ne_zero {t : FatPointRing} (ht : fatPointAug t ≠ 0) :
    IsUnit t := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective t
  have hc : p.constantCoeff ≠ 0 := by rwa [fatPointAug_mk] at ht
  let u : FatPointRing := algebraMap ℚ FatPointRing p.constantCoeff
  have hnil : IsNilpotent (Ideal.Quotient.mk fatPointIdeal p - u) := by
    refine ⟨2, ?_⟩
    change (Ideal.Quotient.mk fatPointIdeal p - Ideal.Quotient.mk fatPointIdeal (C p.constantCoeff))
      ^ 2 = 0
    rw [← map_sub, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, fatPointIdeal_eq_sq]
    have hmem1 : p - C p.constantCoeff ∈ MvPolynomial.idealOfVars (Fin 2) ℚ ^ 1 := by
      rw [MvPolynomial.mem_pow_idealOfVars_iff']; intro d hd
      have hd0 : d = 0 := by
        simp only [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hd
        ext i; fin_cases i <;> simp <;> omega
      subst hd0; simp [MvPolynomial.constantCoeff_eq]
    simpa using Ideal.pow_mem_pow hmem1 2
  rw [show Ideal.Quotient.mk fatPointIdeal p = u + (Ideal.Quotient.mk fatPointIdeal p - u) by ring]
  exact hnil.isUnit_add_left_of_commute (hc.isUnit.map _) (Commute.all _ _)

/-- The fat point `ℚ →+* ℚ[X₀, X₁] / (X₀², X₀ X₁, X₁²)` is not standard syntomic over `ℚ`. -/
theorem not_isStandardSyntomic_rat_fatPointRing :
    ¬ (algebraMap ℚ FatPointRing).IsStandardSyntomic := by
  intro hstd
  obtain ⟨n, hn⟩ :=
    (isStandardSyntomic_algebraMap.mp hstd).exists_isStandardSyntomicOfRelativeDimension
  obtain ⟨ι', σ', _, _, P', hP'⟩ := hn.exists_presentation
  let φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] FatPointRing := Ideal.Quotient.mkₐ ℚ fatPointIdeal
  let G : Algebra.Generators ℚ FatPointRing (Fin 2) :=
    Algebra.Generators.ofAlgHom φ Ideal.Quotient.mk_surjective
  have hG_map : ∀ r : G.Ring, algebraMap G.Ring FatPointRing r = φ r := fun r ↦ by
    rw [Algebra.Generators.algebraMap_apply]
    change (MvPolynomial.aeval (φ ∘ X)) r = φ r
    exact DFunLike.congr_fun (by ext; simp) r
  have hker : G.ker = fatPointIdeal := by
    ext r
    rw [Algebra.Generators.ker_eq_ker_aeval_val, RingHom.mem_ker,
      ← Algebra.Generators.algebraMap_apply, hG_map r]
    simp [φ, Ideal.Quotient.eq_zero_iff_mem, -mem_fatPointIdeal_iff]
  let _ : Algebra FatPointRing ℚ := fatPointAug.toRingHom.toAlgebra
  let _ : Algebra G.Ring ℚ :=
    (fatPointAug.toRingHom.comp (algebraMap G.Ring FatPointRing)).toAlgebra
  have hG_alg : ∀ r : G.Ring, algebraMap G.Ring ℚ r = r.constantCoeff := fun r ↦ by
    change fatPointAug (algebraMap G.Ring FatPointRing r) = r.constantCoeff
    simp [hG_map r, φ, fatPointAug_mk]
  have hineq := G.finrank_tensor_cotangent_add_card_le ℚ P'
  rw [@Algebra.Generators.finrank_tensor_cotangent _ _ _ _ _ _ G ℚ _ _ _
    (.of_algebraMap_eq' rfl)] at hineq
  let m : Fin 3 → (Fin 2 →₀ ℕ) :=
    ![Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1, Finsupp.single 1 2]
  have hm (i : Fin 3) : (m i).degree = 2 := by
    fin_cases i <;> simp [m, Finsupp.degree_eq_sum, Fin.sum_univ_two]
  have hm_inj : Function.Injective m := fun i j hij ↦ by
    have h0 := Finsupp.ext_iff.mp hij 0
    fin_cases i <;> fin_cases j <;> simp [m] at h0 ⊢
  have hmul_coeff : ∀ (d : Fin 2 →₀ ℕ), d.degree = 2 →
      ∀ (r : G.Ring) (q : G.ker), (r * q.1).coeff d = r.constantCoeff * q.1.coeff d := by
    intro d hd r ⟨q, hq⟩
    rw [hker, mem_fatPointIdeal_iff] at hq
    classical
    rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (0, d)]
    · simp [MvPolynomial.constantCoeff_eq]
    · rintro ⟨a, b⟩ hab hne
      have hdeg : a.degree + b.degree = 2 := by
        rw [← map_add, Finset.mem_antidiagonal.mp hab, hd]
      have hb_lt : b.degree < 2 := by
        by_contra hge
        have ha0 : a.degree = 0 := by omega
        have ha_zero : a = 0 := by
          simp only [Finsupp.degree_eq_sum, Fin.sum_univ_two] at ha0
          ext i; fin_cases i <;> simp <;> omega
        subst ha_zero
        exact hne (Prod.ext rfl (by simpa using Finset.mem_antidiagonal.mp hab))
      rw [hq b hb_lt, mul_zero]
    · exact fun hnot ↦ absurd (Finset.mem_antidiagonal.mpr (zero_add d)) hnot
  let ψ : G.ker →ₗ[G.Ring] (Fin 3 → ℚ) :=
    { toFun q i := q.1.coeff (m i)
      map_add' _ _ := by ext; simp
      map_smul' r q := by
        ext i; change (r * q.1).coeff (m i) = algebraMap G.Ring ℚ r * q.1.coeff (m i)
        rw [hG_alg r, hmul_coeff (m i) (hm i)] }
  have hmem (i : Fin 3) : monomial (m i) (1 : ℚ) ∈ G.ker := by
    rw [hker, mem_fatPointIdeal_iff]; intro d hd
    simp only [MvPolynomial.coeff_monomial, ite_eq_right_iff]
    rintro rfl; have := hm i; omega
  have hsurj : Function.Surjective (LinearMap.liftBaseChange ℚ ψ) := fun w ↦ by
    refine ⟨∑ i : Fin 3, w i ⊗ₜ ⟨monomial (m i) 1, hmem i⟩, ?_⟩
    ext j; simp [map_sum, ψ, MvPolynomial.coeff_monomial, hm_inj.eq_iff]
  have _ : Module.Finite G.Ring G.ker :=
    Module.Finite.iff_fg.mpr ⟨{X 0 ^ 2, X 0 * X 1, X 1 ^ 2}, by simp [hker, fatPointIdeal_def]⟩
  have hle3 : 3 ≤ Module.finrank ℚ (ℚ ⊗[G.Ring] G.ker) := by
    simpa using LinearMap.finrank_le_finrank_of_surjective hsurj
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hineq
  rw [hP'] at hineq; omega

/-- Although flat and finitely presented over `ℚ`, `ℚ →+* ℚ[X₀, X₁] / (X₀², X₀ X₁, X₁²)` is not
syntomic: its conormal fiber has `ℚ`-dimension `3`, violating `3 + c ≤ c + 2`. -/
theorem not_isSyntomic_rat_fatPointRing : ¬ (algebraMap ℚ FatPointRing).IsSyntomic := by
  rw [isSyntomic_algebraMap]
  rintro ⟨⟨s, hs, hst⟩⟩
  obtain ⟨t, hts, ht_aug⟩ : ∃ t ∈ s, fatPointAug t ≠ 0 := by
    by_contra! hall
    have h1 : (1 : FatPointRing) ∈ RingHom.ker fatPointAug.toRingHom :=
      (hs ▸ Ideal.span_le.mpr fun t ht ↦ hall t ht) Submodule.mem_top
    exact one_ne_zero ((RingHom.mem_ker.mp h1).symm.trans (map_one _)).symm
  have hstd_loc : Algebra.IsStandardSyntomic ℚ (Localization.Away t) := hst t hts
  have hunit : IsUnit t := isUnit_of_fatPointAug_ne_zero ht_aug
  let e : FatPointRing ≃ₐ[ℚ] Localization.Away t :=
    (IsLocalization.atUnits FatPointRing (Submonoid.powers t)
      (by rintro _ ⟨k, rfl⟩; exact hunit.pow k)).restrictScalars ℚ
  exact not_isStandardSyntomic_rat_fatPointRing
    (isStandardSyntomic_algebraMap.mpr (hstd_loc.of_algEquiv e.symm))

end Witnesses

end RingHom
