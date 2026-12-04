module

public import PaperLib.Algebra.KTheory.ExactCategoryQ
public import PaperLib.Algebra.KTheory.Devissage.Core
public import PaperLib.Algebra.KTheory.Devissage.SerreQuotient
public import PaperLib.Algebra.KTheory.Devissage.NilpotentFiltration
public import PaperLib.Algebra.KTheory.Devissage.LocalizationExact
public import PaperLib.Algebra.KTheory.Devissage.DedekindResidue
public import PaperLib.Algebra.KTheory.Devissage.FailureExamples
public import PaperLib.Algebra.KTheory.Devissage.ProjectiveResolution

/-!
# Quillen Dévissage, Serre Localization, Dedekind Domains, and Sharpness

This headline synthesis module unites the seven-part development of Quillen dévissage, Gabriel–Serre
quotients, Dedekind-domain localization, Cartan–Poincaré resolution, and arithmetic counterexamples
(`Devissage/{Core,SerreQuotient,NilpotentFiltration,LocalizationExact,DedekindResidue,
FailureExamples,ProjectiveResolution}`) with `ExactCategoryQ`, proving the cross-cutting theorems
that transport categorical dévissage, Serre localization exactness, and Cartan–Poincaré duality onto
the geometric fundamental groups `π₁(BQ(-), 0)`:

1. **Categorical and Nilpotent-Ideal Dévissage on `π₁(BQ(-), 0)`
   (`\label{thm:quillen-devissage-pi1-synthesis}`)**:
   `bijective_quillenQPi1Map_devissage`, `devissagePi1MulEquiv`, and `nilpotentIdealPi1MulEquiv`.
2. **Abelian Serre Quotient Localization Exact Sequence on `π₁(BQ(-), 0)`
   (`\label{thm:quillen-serre-localization-pi1-synthesis}`)**:
   `serreInclusionPi1Map`, `serreQuotientPi1Map`,
   `mulExact_serreInclusionPi1Map_serreQuotientPi1Map`, and `surjective_serreQuotientPi1Map`.
3. **Dedekind-Domain Localization Sequence and Cartan–Poincaré Isomorphism
   (`\label{thm:quillen-dedekind-localization-synthesis}`)**:
   `dedekindCartanPi1MulEquiv`, `dedekind_localization_exact_sequence`, and
   `int_rat_localization_exact_summary`.
4. **Sharpness of Nilpotency, Extension Closure, and Flatness Hypotheses
   (`\label{thm:quillen-localization-sharpness-synthesis}`)**:
   `quillen_localization_sharpness_summary`.

## References

* D. Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Math. **341**, Springer (1973),
  §4–§5, Theorems 3–5.
* V. Srinivas, *Algebraic K-Theory*, 2nd ed., Progress in Math. **90**, Birkhäuser (1996),
  Chapter 4.
* C. A. Weibel, *The K-Book: An Introduction to Algebraic K-Theory*, Graduate Studies in Math.
  **145**, AMS (2013), Chapter II, §6 and Chapter V, §§4–6.
-/

public section

noncomputable section

namespace PaperLib.Algebra.KTheory.QuillenLocalization

open CategoryTheory CategoryTheory.Limits ZeroObject DirectSum
open Algebra.KTheory
open Algebra.KTheory.FunctorNerve
open Algebra.KTheory.FundamentalGroup
open Algebra.KTheory.ExactCategoryQ
open Algebra.KTheory.NilpotentFiltration
open Algebra.KTheory.LocalizationExact
open Algebra.KTheory.DedekindResidue
open Algebra.KTheory.FailureExamples
open Algebra.KTheory.ProjectiveResolution

attribute [local instance] isClosedUnderBinaryProducts_of_isSerreClass

universe w w' w'' u v

/-! ### 1. Categorical and Nilpotent-Ideal Dévissage on `π₁(BQ(-), 0)` and `G₀` -/

section DevissageOnPi1

variable {C : Type u} [Category.{v} C] [Abelian C] [EssentiallySmall.{w} C]

/-- **Quillen's Categorical Dévissage Theorem on `π₁(BQ(-), 0)`
(`\label{thm:quillen-devissage-pi1-synthesis}`)**: if `P : ObjectProperty C` defines an abelian full
subcategory of an essentially small abelian category `C` such that every object admits a finite
`P`-filtration, then the inclusion functor `P.ι` induces a bijective group homomorphism
`quillenQPi1Map (isConflationExact_devissageSubcat_ι P)` on Quillen fundamental groups. -/
theorem bijective_quillenQPi1Map_devissage
    (P : ObjectProperty C) [P.ContainsZero] [P.IsClosedUnderBinaryProducts]
    [P.IsClosedUnderSubobjects] [P.IsClosedUnderQuotients]
    (hfilt : ∀ X : C, HasFiniteSubcatFiltration P X) :
    Function.Bijective (quillenQPi1Map (isConflationExact_devissageSubcat_ι P)) := by
  have : EssentiallySmall.{w} P.FullSubcategory :=
    Algebra.KTheory.NilpotentFiltration.essentiallySmall_fullSubcategory P
  let e₁ := additivePi1EquivExactK0.{w} (devissageSubcatExactStructure P)
  let e₂ := additivePi1EquivExactK0.{w} (TauCeti.ExactStructure.abelian C)
  let m := TauCeti.ExactK0.map.{w, w} P.ι (isConflationExact_devissageSubcat_ι P)
  have hm_bij : Function.Bijective m := by
    have heq :
        m = (TauCeti.AbelianK0.toExactK0 C).toAddMonoidHom.comp (devissageExactK0Map.{w} P) := by
      refine TauCeti.ExactK0.hom_ext fun Y ↦ ?_
      simp [m]
    rw [heq]
    exact (TauCeti.AbelianK0.toExactK0 C).bijective.comp
      (devissageExactK0Equiv.{w} P hfilt).bijective
  let f := MonoidHom.toAdditive (quillenQPi1Map (isConflationExact_devissageSubcat_ι P))
  have hf_eq :
      (f : Additive (QuillenQ.Pi1 (devissageSubcatExactStructure P)) →
          Additive (QuillenQ.Pi1 (TauCeti.ExactStructure.abelian C))) =
        e₂.symm ∘ m ∘ e₁ := by
    funext a
    apply e₂.injective
    rw [Function.comp_apply, Function.comp_apply, e₂.apply_symm_apply]
    exact additivePi1EquivExactK0_quillenQPi1Map (isConflationExact_devissageSubcat_ι P) a
  have hadd_bij : Function.Bijective f := by
    rw [hf_eq]
    exact e₂.symm.bijective.comp (hm_bij.comp e₁.bijective)
  exact Additive.toMul.bijective.comp (hadd_bij.comp Additive.ofMul.bijective)

/-- Canonical group isomorphism `QuillenQ.Pi1 (devissageSubcatExactStructure P) ≃*
QuillenQ.Pi1 (ExactStructure.abelian C)` induced by `P.ι` under finite `P`-filtrations
(`\label{thm:quillen-devissage-pi1-synthesis}`). -/
def devissagePi1MulEquiv
    (P : ObjectProperty C) [P.ContainsZero] [P.IsClosedUnderBinaryProducts]
    [P.IsClosedUnderSubobjects] [P.IsClosedUnderQuotients]
    (hfilt : ∀ X : C, HasFiniteSubcatFiltration P X) :
    QuillenQ.Pi1 (devissageSubcatExactStructure P) ≃*
      QuillenQ.Pi1 (TauCeti.ExactStructure.abelian C) :=
  MulEquiv.ofBijective
    (quillenQPi1Map (isConflationExact_devissageSubcat_ι P))
    (bijective_quillenQPi1Map_devissage P hfilt)

/-- Evaluating `devissagePi1MulEquiv P hfilt` agrees with `quillenQPi1Map` along `P.ι`. -/
@[simp]
theorem devissagePi1MulEquiv_apply
    (P : ObjectProperty C) [P.ContainsZero] [P.IsClosedUnderBinaryProducts]
    [P.IsClosedUnderSubobjects] [P.IsClosedUnderQuotients]
    (hfilt : ∀ X : C, HasFiniteSubcatFiltration P X)
    (γ : QuillenQ.Pi1 (devissageSubcatExactStructure P)) :
    devissagePi1MulEquiv P hfilt γ =
      quillenQPi1Map (isConflationExact_devissageSubcat_ι P) γ := by
  rfl

/-- **Nilpotent-Ideal Dévissage on `π₁(BQ(-), 0)`
(`\label{thm:quillen-devissage-pi1-synthesis}`)**: for any left Noetherian ring `R` and nilpotent
two-sided ideal `I`, `QuillenQ.Pi1 (finiteModulesExactStructure (R ⧸ I))` is canonically isomorphic
to `QuillenQ.Pi1 (finiteModulesExactStructure R)`. -/
def nilpotentIdealPi1MulEquiv
    {R : Type u} [Ring R] [IsNoetherianRing R] (I : Ideal R) [I.IsTwoSided]
    (hI : IsNilpotent I) :
    QuillenQ.Pi1 (TauCeti.finiteModulesExactStructure (R ⧸ I)) ≃*
      QuillenQ.Pi1 (TauCeti.finiteModulesExactStructure R) :=
  (pi1MulEquivMultiplicativeExactK0.{u}
      (TauCeti.finiteModulesExactStructure (R ⧸ I))).trans
    ((AddEquiv.toMultiplicative (nilpotentIdealG0Equiv I hI)).trans
      (pi1MulEquivMultiplicativeExactK0.{u}
        (TauCeti.finiteModulesExactStructure R)).symm)

end DevissageOnPi1

/-! ### 2. Abelian Serre Quotient Localization Sequence on `π₁(BQ(-), 0)` -/

section SerreLocalizationOnPi1

variable {C : Type u} [Category.{v} C] [Abelian C] [EssentiallySmall.{w} C]

/-- Fundamental-group homomorphism `π₁(BQ(P), 0) →* π₁(BQ(C), 0)` induced by the conflation-exact
inclusion of a Serre subcategory `P` (`\label{thm:quillen-serre-localization-pi1-synthesis}`). -/
def serreInclusionPi1Map (P : ObjectProperty C) [P.IsSerreClass] :
    QuillenQ.Pi1 (serreSubcatExactStructure P) →*
      QuillenQ.Pi1 (TauCeti.ExactStructure.abelian C) :=
  quillenQPi1Map (isConflationExact_serreSubcatInclusion P)

/-- Fundamental-group homomorphism `π₁(BQ(C), 0) →* π₁(BQ(C / P), 0)` induced by the exact Serre
quotient functor `serreQuotientFunctor P`
(`\label{thm:quillen-serre-localization-pi1-synthesis}`). -/
def serreQuotientPi1Map (P : ObjectProperty C) [P.IsSerreClass] :
    QuillenQ.Pi1 (TauCeti.ExactStructure.abelian C) →*
      QuillenQ.Pi1 (TauCeti.ExactStructure.abelian (SerreQuotient P)) :=
  quillenQPi1Map (isConflationExact_serreQuotientFunctor P)

private lemma toExactK0_serreQuotientK0Map
    (P : ObjectProperty C) [P.IsSerreClass]
    [EssentiallySmall.{w''} (SerreQuotient P)] (x : TauCeti.AbelianK0.{w} C) :
    TauCeti.AbelianK0.toExactK0 (SerreQuotient P) (serreQuotientK0Map.{w, w''} P x) =
      TauCeti.ExactK0.map.{w, w''} (serreQuotientFunctor P)
        (isConflationExact_serreQuotientFunctor P)
        (TauCeti.AbelianK0.toExactK0 C x) := by
  let lhs : TauCeti.AbelianK0.{w} C →+
      TauCeti.ExactK0.{w''} (TauCeti.ExactStructure.abelian (SerreQuotient P)) :=
    (TauCeti.AbelianK0.toExactK0 (SerreQuotient P)).toAddMonoidHom.comp
      (serreQuotientK0Map.{w, w''} P)
  let rhs : TauCeti.AbelianK0.{w} C →+
      TauCeti.ExactK0.{w''} (TauCeti.ExactStructure.abelian (SerreQuotient P)) :=
    (TauCeti.ExactK0.map.{w, w''} (serreQuotientFunctor P)
      (isConflationExact_serreQuotientFunctor P)).comp
      (TauCeti.AbelianK0.toExactK0 C).toAddMonoidHom
  have h : lhs = rhs := by
    refine TauCeti.AbelianK0.hom_ext fun X ↦ ?_
    simp [lhs, rhs]
  exact DFunLike.congr_fun h x

private lemma toExactK0_inclusionK0Map
    (P : ObjectProperty C) [P.IsSerreClass]
    [EssentiallySmall.{w'} P.FullSubcategory]
    (x : TauCeti.ExactK0.{w'} (serreSubcatExactStructure P)) :
    TauCeti.AbelianK0.toExactK0 C (inclusionK0Map.{w, w'} P x) =
      TauCeti.ExactK0.map.{w', w} P.ι (isConflationExact_serreSubcatInclusion P) x := by
  let lhs : TauCeti.ExactK0.{w'} (serreSubcatExactStructure P) →+
      TauCeti.ExactK0.{w} (TauCeti.ExactStructure.abelian C) :=
    (TauCeti.AbelianK0.toExactK0 C).toAddMonoidHom.comp (inclusionK0Map.{w, w'} P)
  let rhs : TauCeti.ExactK0.{w'} (serreSubcatExactStructure P) →+
      TauCeti.ExactK0.{w} (TauCeti.ExactStructure.abelian C) :=
    TauCeti.ExactK0.map.{w', w} P.ι (isConflationExact_serreSubcatInclusion P)
  have h : lhs = rhs := by
    refine TauCeti.ExactK0.hom_ext fun X ↦ ?_
    simp [lhs, rhs]
  exact DFunLike.congr_fun h x

/-- **Exactness of the Serre Localization Sequence on `π₁(BQ(-), 0)`
(`\label{thm:quillen-serre-localization-pi1-synthesis}`)**: for any Serre class `P` in an
essentially small abelian category `C`, the sequence `serreInclusionPi1Map P` followed by
`serreQuotientPi1Map P` satisfies `Function.MulExact`. -/
theorem mulExact_serreInclusionPi1Map_serreQuotientPi1Map
    (P : ObjectProperty C) [P.IsSerreClass]
    [EssentiallySmall.{w'} P.FullSubcategory]
    [EssentiallySmall.{w''} (SerreQuotient P)] :
    Function.MulExact (serreInclusionPi1Map P) (serreQuotientPi1Map P) := by
  let e₁ := additivePi1EquivExactK0.{w'} (serreSubcatExactStructure P)
  let e₂ := additivePi1EquivExactK0.{w} (TauCeti.ExactStructure.abelian C)
  let e₃ := additivePi1EquivExactK0.{w''} (TauCeti.ExactStructure.abelian (SerreQuotient P))
  let c₂ := TauCeti.AbelianK0.toExactK0 C
  let c₃ := TauCeti.AbelianK0.toExactK0 (SerreQuotient P)
  rw [Function.MulExact]
  intro γ
  constructor
  · intro hker
    have hadd : e₃ (Additive.ofMul (serreQuotientPi1Map P γ)) = 0 := by
      rw [hker, ofMul_one, map_zero]
    have hnat := additivePi1EquivExactK0_quillenQPi1Map.{w, w''}
      (isConflationExact_serreQuotientFunctor P) (Additive.ofMul γ)
    rw [toMul_ofMul] at hnat
    change e₃ (Additive.ofMul (quillenQPi1Map _ γ)) = 0 at hadd
    rw [hnat] at hadd
    have hk0 : serreQuotientK0Map.{w, w''} P (c₂.symm (e₂ (Additive.ofMul γ))) = 0 := by
      apply c₃.injective
      rw [map_zero, toExactK0_serreQuotientK0Map, c₂.apply_symm_apply]
      exact hadd
    obtain ⟨x, hx⟩ := (exact_inclusion_serreQuotientK0Map.{w, w', w''} P _).mp hk0
    refine ⟨Additive.toMul (e₁.symm x), ?_⟩
    apply Additive.ofMul.injective
    apply e₂.injective
    have hnat₁ := additivePi1EquivExactK0_quillenQPi1Map.{w', w}
      (isConflationExact_serreSubcatInclusion P) (e₁.symm x)
    change e₂ (Additive.ofMul (quillenQPi1Map _ (Additive.toMul (e₁.symm x)))) = _
    rw [hnat₁, e₁.apply_symm_apply, ← toExactK0_inclusionK0Map.{w, w'}, hx]
    exact c₂.apply_symm_apply _
  · rintro ⟨δ, rfl⟩
    apply Additive.ofMul.injective
    apply e₃.injective
    rw [ofMul_one, map_zero]
    have h₁ := additivePi1EquivExactK0_quillenQPi1Map.{w, w''}
      (isConflationExact_serreQuotientFunctor P)
      (Additive.ofMul (quillenQPi1Map (isConflationExact_serreSubcatInclusion P) δ))
    have h₂ := additivePi1EquivExactK0_quillenQPi1Map.{w', w}
      (isConflationExact_serreSubcatInclusion P) (Additive.ofMul δ)
    simp only [toMul_ofMul] at h₁ h₂
    change e₃ (Additive.ofMul (quillenQPi1Map _ (quillenQPi1Map _ δ))) = 0
    rw [h₁, h₂, ← c₂.apply_symm_apply (TauCeti.ExactK0.map P.ι _ _),
      ← toExactK0_serreQuotientK0Map]
    change c₃ (serreQuotientK0Map.{w, w''} P
      (inclusionK0Map.{w, w'} P (e₁ (Additive.ofMul δ)))) = 0
    rw [(exact_inclusion_serreQuotientK0Map.{w, w', w''} P _).mpr ⟨e₁ (Additive.ofMul δ), rfl⟩,
      map_zero]

/-- **Surjectivity of `serreQuotientPi1Map`
(`\label{thm:quillen-serre-localization-pi1-synthesis}`)**:
the Serre quotient functor induces a surjective homomorphism `π₁(BQ(C), 0) ↠ π₁(BQ(C / P), 0)`. -/
theorem surjective_serreQuotientPi1Map
    (P : ObjectProperty C) [P.IsSerreClass]
    [EssentiallySmall.{w''} (SerreQuotient P)] :
    Function.Surjective (serreQuotientPi1Map P) := by
  let e₂ := additivePi1EquivExactK0.{w} (TauCeti.ExactStructure.abelian C)
  let e₃ := additivePi1EquivExactK0.{w''} (TauCeti.ExactStructure.abelian (SerreQuotient P))
  let c₂ := TauCeti.AbelianK0.toExactK0 C
  let c₃ := TauCeti.AbelianK0.toExactK0 (SerreQuotient P)
  intro τ
  obtain ⟨y, hy⟩ := serreQuotientK0Map_surjective.{w, w''} P (c₃.symm (e₃ (Additive.ofMul τ)))
  let γ : QuillenQ.Pi1 (TauCeti.ExactStructure.abelian C) := Additive.toMul (e₂.symm (c₂ y))
  refine ⟨γ, ?_⟩
  apply Additive.ofMul.injective
  apply e₃.injective
  have hnat := additivePi1EquivExactK0_quillenQPi1Map.{w, w''}
    (isConflationExact_serreQuotientFunctor P) (e₂.symm (c₂ y))
  change e₃ (Additive.ofMul (quillenQPi1Map _ (Additive.toMul (e₂.symm (c₂ y))))) = _
  rw [hnat, e₂.apply_symm_apply, ← toExactK0_serreQuotientK0Map, hy, c₃.apply_symm_apply]

end SerreLocalizationOnPi1

/-! ### 3. Dedekind-Domain Localization Sequence and Cartan–Poincaré Synthesis -/

section DedekindSynthesis

private theorem essentiallySmall_finiteProjectiveFullSubcategory (S : Type u) [Ring S] :
    CategoryTheory.EssentiallySmall.{u} (TauCeti.finiteProjectiveModules S).FullSubcategory :=
  inferInstance

local instance instEssentiallySmallFiniteProjectiveLocal (S : Type u) [Ring S] :
    CategoryTheory.EssentiallySmall.{u} (TauCeti.finiteProjectiveModules S).FullSubcategory :=
  essentiallySmall_finiteProjectiveFullSubcategory S

/-- **Cartan–Poincaré Isomorphism on `π₁(BQ(-), 0)` over a Dedekind Domain
(`\label{thm:quillen-dedekind-localization-synthesis}`)**: for every Dedekind domain `R`,
`QuillenQ.Pi1 (finiteProjectiveModulesExactStructure R) ≃*
QuillenQ.Pi1 (finiteModulesExactStructure R)`. -/
def dedekindCartanPi1MulEquiv (R : Type u) [CommRing R] [IsDedekindDomain R] :
    QuillenQ.Pi1 (TauCeti.finiteProjectiveModulesExactStructure R) ≃*
      QuillenQ.Pi1 (TauCeti.finiteModulesExactStructure R) :=
  (pi1MulEquivMultiplicativeExactK0.{u}
      (TauCeti.finiteProjectiveModulesExactStructure R)).trans
    ((AddEquiv.toMultiplicative (cartanEquivOfDedekindDomain R)).trans
      (pi1MulEquivMultiplicativeExactK0.{u}
        (TauCeti.finiteModulesExactStructure R)).symm)

/-- **Unified Dedekind-Domain Localization Exact Sequence and Cartan–Poincaré Theorem
(`\label{thm:quillen-dedekind-localization-synthesis}`)**: over any Dedekind domain `R` with
fraction field `FractionRing R`, the Cartan homomorphism `K₀(R) → G₀(R)` is bijective,
`K₁(R) → K₁(K) → ⨁_v K₀(R / v) → Pic(R) → 1` is exact at `K₁(K)`, exact at `⨁_v K₀(R / v)`, and
surjective onto `CommRing.Pic R`, and `K₀(R) → K₀(K)` is surjective. -/
theorem dedekind_localization_exact_sequence (R : Type u) [CommRing R] [IsDedekindDomain R] :
    Function.Bijective (TauCeti.cartanMap R) ∧
      Function.MulExact
        (TauCeti.AlgebraicK1.map (algebraMap R (FractionRing R)))
        (dedekindBoundaryHom R) ∧
      Function.MulExact
        (dedekindBoundaryHom R)
        (dedekindDivisorToPicHom R) ∧
      Function.Surjective (dedekindDivisorToPicHom R) ∧
      Function.Surjective (algebraMap R (FractionRing R)).finiteProjectiveModulesK0Extend :=
  ⟨cartanMap_bijective_of_dedekindDomain R,
   mulExact_map_dedekindBoundaryHom R,
   mulExact_dedekindBoundaryHom_dedekindDivisorToPicHom R,
   surjective_dedekindDivisorToPicHom R,
   surjective_k0Extend_fractionRing R⟩

/-- **Concrete Arithmetic Localization Summary on `ℤ ↪ ℚ`
(`\label{thm:quillen-dedekind-localization-synthesis}`)**: `K₁(ℤ) → K₁(ℚ)` is injective,
`(K₁(ℤ) → K₁(ℚ), dedekindRatBoundaryHom)` is exact, `dedekindRatBoundaryHom` is surjective onto
`⨁_p K₀(ℤ / pℤ)`, and `cartanMap ℤ : K₀(ℤ) → G₀(ℤ)` is bijective. -/
theorem int_rat_localization_exact_summary :
    Function.Injective (TauCeti.AlgebraicK1.map (algebraMap ℤ ℚ)) ∧
      Function.MulExact (TauCeti.AlgebraicK1.map (algebraMap ℤ ℚ)) dedekindRatBoundaryHom ∧
      Function.Surjective dedekindRatBoundaryHom ∧
      Function.Bijective (TauCeti.cartanMap ℤ) :=
  ⟨injective_map_int_rat,
   mulExact_map_int_rat_dedekindRatBoundaryHom,
   surjective_dedekindRatBoundaryHom,
   cartanMap_bijective_of_dedekindDomain ℤ⟩

end DedekindSynthesis

/-! ### 4. Sharpness of Nilpotency, Extension Closure, and Flatness Hypotheses -/

section SharpnessSynthesis

/-- **Unified Sharpness Summary for Dévissage and Localization
(`\label{thm:quillen-localization-sharpness-synthesis}`)**:
1. Without nilpotency (`𝔪 = (2) ⊂ ℤ`), `devissagePushforwardModTwo : G₀(ZMod 2) →+ G₀(ℤ)` vanishes
   and is neither injective nor surjective.
2. Without extension closure (`twoKilledProp` in `ModuleCat ℤ`), `isoModObjectProp twoKilledProp`
   fails to form a multiplicative morphism system.
3. Without flatness (`- ⊗[ℤ] ZMod 2`), scalar extension fails conflation-exactness on
   `FGModuleCat ℤ`. -/
theorem quillen_localization_sharpness_summary :
    (¬ IsNilpotent maxIdealTwo ∧
      devissagePushforwardModTwo = 0 ∧
      ¬ Function.Injective devissagePushforwardModTwo ∧
      ¬ Function.Surjective devissagePushforwardModTwo) ∧
    ¬ (isoModObjectProp twoKilledProp).IsMultiplicative ∧
    ¬ (TauCeti.ExactStructure.abelian (FGModuleCat.{0} ℤ)).IsConflationExact
        (TauCeti.ExactStructure.abelian (FGModuleCat.{0} (ZMod 2)))
        (fgExtendScalarsFunctor (Int.castRingHom (ZMod 2))) :=
  ⟨⟨not_isNilpotent_maxIdealTwo,
    devissagePushforwardModTwo_eq_zero,
    not_injective_devissagePushforwardModTwo,
    not_surjective_devissagePushforwardModTwo⟩,
   not_isMultiplicative_twoKilledProp,
   not_isConflationExact_fgExtendScalars_int_zmodTwo⟩

end SharpnessSynthesis

end PaperLib.Algebra.KTheory.QuillenLocalization
