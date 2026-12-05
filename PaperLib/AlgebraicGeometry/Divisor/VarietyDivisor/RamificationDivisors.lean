/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Differential.UnramifiedEtale
public import PaperLib.AlgebraicGeometry.WeilDivisor.RamifiedPullback

import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.ProductLocalization
import PaperLib.AlgebraicGeometry.Divisor.VarietyDivisor.SteinFactorization
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Support

/-!
# Scheme-Theoretic Ramification Divisors, Tame Ramification Divisors, and Branch Divisors

This module develops the scheme-theoretic ramification divisor, tame ramification divisor, and
branch divisors for morphisms locally of finite type on Noetherian integral schemes, proved
unconditionally under standard Lean axioms inside `namespace PaperLib.AlgebraicGeometry.Divisor`:

1. **Stalk length of relative differentials**: `differentialsStalkLength f x` defines
   `length_{𝒪_{X,x}}((Ω¹_{X/Y})_x)` at codimension-one points `x ∈ X^{(1)}`, guarded against
   `⊤`-to-`0` collapse by `isFiniteLength_differentials_stalk` when `f` is locally of finite type
   and generically unramified on a Noetherian integral scheme, together with support and
   ramification-index characterizations.
2. **Ramification, tame ramification, and branch divisors**: `ramificationDivisor`,
   `tameRamificationDivisor`, `branchDivisor`, and `tameBranchDivisor`, with coefficient formulas,
   effectivity, support characterizations, vanishing for formally unramified/unramified/étale
   morphisms, preservation of generic unramifiedness under composition, and the tame tower
   formula `R_{f ≫ g, tame} = R_{f, tame} + f^*(R_{g, tame})`.

## Main definitions

* `PaperLib.AlgebraicGeometry.Divisor.differentialsStalkLength`: local `𝒪_{X,x}`-module length
  (as a natural number) of the stalk `(Ω¹_{X/Y})_x` at a codimension-one point `x ∈ X^{(1)}`.
* `PaperLib.AlgebraicGeometry.Divisor.ramificationDivisor`: scheme-theoretic ramification divisor
  `R_f = ∑_{x ∈ X^{(1)}} length_{𝒪_{X,x}}((Ω¹_{X/Y})_x) · [x]`.
* `PaperLib.AlgebraicGeometry.Divisor.tameRamificationDivisor`: tame ramification divisor
  `R_{f, tame} = ∑_{x ∈ X^{(1)}, coht(f(x)) = 1} (e_x(f) - 1) · [x]`.
* `PaperLib.AlgebraicGeometry.Divisor.branchDivisor`: branch divisor `B_f = f_*(R_f)`.
* `PaperLib.AlgebraicGeometry.Divisor.tameBranchDivisor`: tame branch divisor
  `B_{f, tame} = f_*(R_{f, tame})`.

## Main results

* `PaperLib.AlgebraicGeometry.Divisor.isFiniteLength_differentials_stalk`: finite length of
  `(Ω¹_{X/Y})_x` at codimension-one points under generic unramifiedness on a Noetherian integral
  scheme.
* `PaperLib.AlgebraicGeometry.Divisor.differentialsStalkLength_pos_iff_mem_differentialSupport` and
  `PaperLib.AlgebraicGeometry.Divisor.finite_codimOne_differentialSupport`: positivity on the
  differential support and finiteness of `X^{(1)} ∩ supp(Ω¹_{X/Y})`.
* `PaperLib.AlgebraicGeometry.Divisor.ramificationIdxAt_eq_one_of_notMem_differentialSupport`:
  trivial ramification index outside `f.differentialSupport`.
* `PaperLib.AlgebraicGeometry.Divisor.coeff_ramificationDivisor`,
  `PaperLib.AlgebraicGeometry.Divisor.ramificationDivisor_nonneg`,
  `PaperLib.AlgebraicGeometry.Divisor.support_ramificationDivisor`, and
  `PaperLib.AlgebraicGeometry.Divisor.ramificationDivisor_eq_zero_of_formallyUnramified`:
  coefficients, effectivity, support, and vanishing of `R_f`.
* `PaperLib.AlgebraicGeometry.Divisor.coeff_tameRamificationDivisor`,
  `PaperLib.AlgebraicGeometry.Divisor.tameRamificationDivisor_nonneg`,
  `PaperLib.AlgebraicGeometry.Divisor.support_tameRamificationDivisor`, and
  `PaperLib.AlgebraicGeometry.Divisor.tameRamificationDivisor_eq_zero_of_formallyUnramified`:
  coefficients, effectivity, support, and vanishing of `R_{f, tame}`.
* `PaperLib.AlgebraicGeometry.Divisor.branchDivisor_nonneg`,
  `PaperLib.AlgebraicGeometry.Divisor.tameBranchDivisor_nonneg`,
  `PaperLib.AlgebraicGeometry.Divisor.branchDivisor_eq_zero_of_unramified`,
  `PaperLib.AlgebraicGeometry.Divisor.tameBranchDivisor_eq_zero_of_unramified`, and
  `PaperLib.AlgebraicGeometry.Divisor.support_branchDivisor`: effectivity, vanishing, and support
  of `B_f` and `B_{f, tame}`.
* `PaperLib.AlgebraicGeometry.Divisor.subsingleton_differentials_stalk_genericPoint_comp` and
  `PaperLib.AlgebraicGeometry.Divisor.tameRamificationDivisor_comp`: generic unramifiedness under
  composition and the tame tower formula `R_{f ≫ g, tame} = R_{f, tame} + f^*(R_{g, tame})`.

## References

* [R. Hartshorne, *Algebraic geometry*][har77] (1977), Graduate Texts in Mathematics 52, Ch. II,
  §8; Ch. IV, §2 (Proposition 2.2), ISBN 0-387-90244-9, MR463157.
* [D. Eisenbud, *Commutative algebra*][Eisenbud1995] (1995), Graduate Texts in Mathematics 150,
  Springer, Ch. 16, Ch. 19, doi:10.1007/978-1-4612-5350-1, ISBN 978-0-387-94268-1.
* [The Stacks Project Authors, *Stacks Project*][stacks-project] (2018), Divisors (Tag 0BE0),
  Differentials, and Unramified Morphisms.

## Tags

ramification divisor, tame ramification divisor, branch divisor, Kähler differentials, Weil divisor
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Polynomial

universe u

namespace PaperLib.AlgebraicGeometry.Divisor

section DifferentialsLength

variable {X Y Z : Scheme.{u}}

private lemma length_stalk_eq_localizedModule (M : X.Modules) [M.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) (x : U) :
    Module.length (X.presheaf.stalk x.1) (M.presheaf.stalk x.1) =
      Module.length (Localization.AtPrime (hU.primeIdealOf x).asIdeal)
        (LocalizedModule (hU.primeIdealOf x).asIdeal.primeCompl Γ(M, U)) := by
  -- Step 1: identify the stalk ring and stalk module with localizations at `𝔭 = hU.primeIdealOf x`.
  let 𝔭 := hU.primeIdealOf x
  let _ := X.presheaf.algebra_section_stalk x
  let _ := M.moduleSectionStalk x
  have hlocR : IsLocalization.AtPrime (X.presheaf.stalk x.1) 𝔭.asIdeal :=
    hU.isLocalization_stalk x
  have hlocM : IsLocalizedModule 𝔭.asIdeal.primeCompl (M.germₗ x) :=
    M.isLocalizedModule_germₗ x hU
  let eR : Localization.AtPrime 𝔭.asIdeal ≃+* X.presheaf.stalk x.1 :=
    (IsLocalization.algEquiv 𝔭.asIdeal.primeCompl (Localization.AtPrime 𝔭.asIdeal)
      (X.presheaf.stalk x.1)).toRingEquiv
  let eM : LocalizedModule 𝔭.asIdeal.primeCompl Γ(M, U) ≃ₗ[Γ(X, U)] M.presheaf.stalk x.1 :=
    IsLocalizedModule.iso 𝔭.asIdeal.primeCompl (M.germₗ x)
  -- Step 2: verify `eR`-semilinearity of `eM` via denominator clearing in `𝒪_{X,x}`.
  have hsmul : ∀ (r : Localization.AtPrime 𝔭.asIdeal)
      (m : LocalizedModule 𝔭.asIdeal.primeCompl Γ(M, U)),
      eM (r • m) = eR r • eM m := fun r m ↦ by
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.asIdeal.primeCompl r
    have hs : IsUnit (algebraMap Γ(X, U) (X.presheaf.stalk x.1) s.1) :=
      IsLocalization.map_units (X.presheaf.stalk x.1) s
    apply (IsUnit.smul_left_cancel hs).mp
    rw [← smul_assoc]
    have hs_eq : algebraMap Γ(X, U) (X.presheaf.stalk x.1) s.1 =
        eR (algebraMap Γ(X, U) (Localization.AtPrime 𝔭.asIdeal) s.1) :=
      (AlgEquiv.commutes (IsLocalization.algEquiv 𝔭.asIdeal.primeCompl
        (Localization.AtPrime 𝔭.asIdeal) (X.presheaf.stalk x.1)) s.1).symm
    have ha_eq : algebraMap Γ(X, U) (X.presheaf.stalk x.1) a =
        eR (algebraMap Γ(X, U) (Localization.AtPrime 𝔭.asIdeal) a) :=
      (AlgEquiv.commutes (IsLocalization.algEquiv 𝔭.asIdeal.primeCompl
        (Localization.AtPrime 𝔭.asIdeal) (X.presheaf.stalk x.1)) a).symm
    have h1 : algebraMap Γ(X, U) (X.presheaf.stalk x.1) s.1 • eR (IsLocalization.mk' _ a s) =
        algebraMap Γ(X, U) (X.presheaf.stalk x.1) a := by
      rw [smul_eq_mul, hs_eq, ha_eq, ← map_mul, IsLocalization.mk'_spec']
    rw [h1]
    have h2 : algebraMap Γ(X, U) (X.presheaf.stalk x.1) s.1 •
        eM (IsLocalization.mk' (Localization.AtPrime 𝔭.asIdeal) a s • m) =
        eM ((s.1 : Γ(X, U)) • (IsLocalization.mk' (Localization.AtPrime 𝔭.asIdeal) a s • m)) := by
      rw [eM.map_smul]; rfl
    rw [h2, ← IsScalarTower.algebraMap_smul (Localization.AtPrime 𝔭.asIdeal), smul_smul,
      IsLocalization.mk'_spec', IsScalarTower.algebraMap_smul, eM.map_smul]
    rfl
  -- Step 3: deduce module-length equality from the surjective-ring-hom semilinear bijection.
  let eMS :
      LocalizedModule 𝔭.asIdeal.primeCompl Γ(M, U) →ₛₗ[eR.toRingHom] M.presheaf.stalk x.1 :=
    { toFun := eM, map_add' := eM.map_add, map_smul' := hsmul }
  have : RingHomSurjective eR.toRingHom := ⟨eR.surjective⟩
  exact (LinearMap.length_eq_of_bijective eMS eM.bijective).symm

/-- The local length `length_{𝒪_{X, x}}((Ω¹_{X/Y})_x)` at a codimension-one point `x ∈ X^{(1)}`.
Guarded against `⊤`-to-`0` collapse by `isFiniteLength_differentials_stalk` when `f` is locally
of finite type and generically unramified on a Noetherian integral scheme. -/
noncomputable def differentialsStalkLength (f : X ⟶ Y) (x : CodimensionOnePoint X) : ℕ :=
  (Module.length (X.presheaf.stalk x.1) (f.differentials.presheaf.stalk x.1)).toNat

/-- Definitional unfolding of `differentialsStalkLength`. -/
theorem differentialsStalkLength_def (f : X ⟶ Y) (x : CodimensionOnePoint X) :
    differentialsStalkLength f x =
      (Module.length (X.presheaf.stalk x.1) (f.differentials.presheaf.stalk x.1)).toNat := by rfl

/-- If the stalk `(Ω¹_{X/Y})_x` is a subsingleton, `differentialsStalkLength f x = 0`. -/
@[simp]
theorem differentialsStalkLength_eq_zero_of_subsingleton (f : X ⟶ Y)
    (x : CodimensionOnePoint X) [Subsingleton (f.differentials.presheaf.stalk x.1)] :
    differentialsStalkLength f x = 0 := by
  rw [differentialsStalkLength_def, Module.length_eq_zero_iff.mpr inferInstance, ENat.toNat_zero]

/-- If `f : X ⟶ Y` is locally of finite type on a Noetherian integral scheme `X` and generically
unramified (`(Ω¹_{X/Y})_{η_X} = 0`), then the stalk `(Ω¹_{X/Y})_x` has finite length over
`𝒪_{X, x}` at every codimension-one point `x ∈ X^{(1)}`. -/
theorem isFiniteLength_differentials_stalk [IsIntegral X] [IsNoetherian X]
    (f : X ⟶ Y) [LocallyOfFiniteType f]
    (hgen : Subsingleton (f.differentials.presheaf.stalk (genericPoint X)))
    (x : CodimensionOnePoint X) :
    IsFiniteLength (X.presheaf.stalk x.1) (f.differentials.presheaf.stalk x.1) := by
  -- Step 1: choose an affine open neighborhood `U` of `x` and show `Γ(Ω¹_{X/Y}, U)` is torsion.
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x.1)
  have hηU : genericPoint X ∈ U := (genericPoint_specializes x.1).mem_open U.isOpen hxU
  let xU : U := ⟨x.1, hxU⟩
  let ηU : U := ⟨genericPoint X, hηU⟩
  have : Nonempty U := ⟨xU⟩
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : IsDomain Γ(X, U) :=
    (affine_isIntegral_iff Γ(X, U)).mp (isIntegral_of_isOpenImmersion hU.fromSpec)
  have : Module.Finite Γ(X, U) Γ(f.differentials, U) :=
    f.differentials.finite_sections_of_isAffineOpen U hU
  have : f.differentials.IsQuasicoherent := f.isQuasicoherent_differentials
  let _ := f.differentials.moduleSectionStalk ηU
  have hloc_gen : IsLocalizedModule (hU.primeIdealOf ηU).asIdeal.primeCompl
      (f.differentials.germₗ ηU) := f.differentials.isLocalizedModule_germₗ ηU hU
  have htor : Module.IsTorsion Γ(X, U) Γ(f.differentials, U) := fun m ↦ by
    obtain ⟨⟨c, hc⟩, hcm⟩ := hloc_gen.exists_of_eq (Subsingleton.elim
      (f.differentials.germₗ ηU m) (f.differentials.germₗ ηU 0))
    have hbot : (hU.primeIdealOf ηU).asIdeal = ⊥ := by
      have := hU.primeIdealOf_genericPoint
      rw [genericPoint_eq_bot_of_affine] at this
      exact congrArg PrimeSpectrum.asIdeal this
    have hc_ne : c ≠ 0 := fun hc0 ↦ hc (by rw [hbot, hc0]; exact Ideal.zero_mem _)
    exact ⟨⟨c, mem_nonZeroDivisors_of_ne_zero hc_ne⟩, by simpa using hcm⟩
  -- Step 2: check `height ≤ 1` for the prime ideal of `x` in `Γ(X, U)`.
  let 𝔭 := hU.primeIdealOf xU
  have hht : 𝔭.asIdeal.height ≤ 1 := by
    let pSpec : ↥(Spec Γ(X, U)) := hU.primeIdealOf xU
    have heq : 𝔭.asIdeal.height = Order.coheight x.1 :=
      (idealHeight_eq_coheight Γ(X, U) pSpec).trans <|
        (coheight_eq_of_isOpenImmersion hU.fromSpec (x := pSpec)).symm.trans <|
          by rw [hU.fromSpec_primeIdealOf xU]
    rw [heq, x.2]
  -- Step 3: transfer finite length from the localized module to the stalk.
  rw [← Module.length_ne_top_iff, length_stalk_eq_localizedModule f.differentials hU xU,
    Module.length_ne_top_iff]
  exact htor.isFiniteLength_localizedModule hht

/-- Under generic unramifiedness on a Noetherian integral scheme, `0 < differentialsStalkLength f x`
iff `x ∈ f.differentialSupport` (no `ENat.toNat` collapse). -/
theorem differentialsStalkLength_pos_iff_mem_differentialSupport [IsIntegral X] [IsNoetherian X]
    (f : X ⟶ Y) [LocallyOfFiniteType f]
    (hgen : Subsingleton (f.differentials.presheaf.stalk (genericPoint X)))
    (x : CodimensionOnePoint X) :
    0 < differentialsStalkLength f x ↔ x.1 ∈ f.differentialSupport := by
  have hne : Module.length (X.presheaf.stalk x.1) (f.differentials.presheaf.stalk x.1) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr (isFiniteLength_differentials_stalk f hgen x)
  rw [differentialsStalkLength_def, Nat.pos_iff_ne_zero, ne_eq, ENat.toNat_eq_zero,
    not_or, and_iff_left hne, Module.length_eq_zero_iff, not_subsingleton_iff_nontrivial,
    f.mem_differentialSupport_iff]

/-- Under generic unramifiedness on a Noetherian integral scheme, the set of codimension-one
points in the support of `Ω¹_{X/Y}` is finite. -/
theorem finite_codimOne_differentialSupport [IsIntegral X] [IsNoetherian X]
    (f : X ⟶ Y) [LocallyOfFiniteType f]
    (hgen : Subsingleton (f.differentials.presheaf.stalk (genericPoint X))) :
    {x : CodimensionOnePoint X | x.1 ∈ f.differentialSupport}.Finite :=
  SchemeWeilDivisor.finite_codimensionOnePoint_of_isClosed_of_genericPoint_notMem
    f.isClosed_differentialSupport
    (fun h ↦ not_nontrivial_iff_subsingleton.mpr hgen (f.mem_differentialSupport_iff.mp h))

/-- For a dominant locally-of-finite-type morphism between Noetherian normal integral schemes, every
point outside `f.differentialSupport` (`= f.ramificationLocus`) has ramification index `1`. -/
theorem ramificationIdxAt_eq_one_of_notMem_differentialSupport [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [IsNormalScheme Y]
    (f : X ⟶ Y) [IsDominant f] [LocallyOfFiniteType f]
    {x : X} (hx : x ∉ f.differentialSupport) : f.ramificationIdxAt x = 1 := by
  rw [f.differentialSupport_eq_ramificationLocus, f.ramificationLocus_eq_nonEtaleLocus,
    Scheme.Hom.mem_nonEtaleLocus_iff, not_not] at hx
  obtain ⟨U, hxU, hEt⟩ := hx
  let xU : U.toScheme := ⟨x, hxU⟩
  have hmax : Maximal (fun z : U.toScheme ↦ (U.ι ≫ f) z = (U.ι ≫ f) xU) xU :=
    ⟨rfl, fun z hz hle ↦
      (((U.ι ≫ f).isDiscrete_preimage_singleton ((U.ι ≫ f) xU)).eq_of_specializes
        (Scheme.le_iff_specializes.mp hle) (by simpa using hz) rfl).le⟩
  have h1 : (U.ι ≫ f).ramificationIdxAt xU = 1 :=
    TauCeti.AlgebraicGeometry.AbelianVariety.ramificationIdxAt_eq_one_of_smooth (U.ι ≫ f) hmax
  rw [U.ι.ramificationIdxAt_comp f xU, Scheme.Hom.ramificationIdxAt_of_isOpenImmersion,
    one_mul] at h1
  exact h1

/-- **Scheme-theoretic ramification divisor**
`R_f = ∑_{x ∈ X^{(1)}} length_{𝒪_{X,x}}((Ω¹_{X/Y})_x) · [x]` for a locally-of-finite-type
generically unramified morphism `f : X ⟶ Y` on a Noetherian integral scheme `X`. -/
noncomputable def ramificationDivisor [IsIntegral X] [IsNoetherian X]
    (f : X ⟶ Y) [LocallyOfFiniteType f]
    (hgen : Subsingleton (f.differentials.presheaf.stalk (genericPoint X))) :
    SchemeWeilDivisor X :=
  Finsupp.onFinset (finite_codimOne_differentialSupport f hgen).toFinset
    (fun x ↦ (differentialsStalkLength f x : ℤ))
    fun x hx ↦ (finite_codimOne_differentialSupport f hgen).mem_toFinset.mpr <|
      (differentialsStalkLength_pos_iff_mem_differentialSupport f hgen x).mp
        (Nat.pos_of_ne_zero fun h0 ↦ hx (by simp [h0]))

/-- The coefficient of `ramificationDivisor f hgen` at `x` is `differentialsStalkLength f x`. -/
@[simp, grind =]
theorem coeff_ramificationDivisor [IsIntegral X] [IsNoetherian X]
    (f : X ⟶ Y) [LocallyOfFiniteType f]
    (hgen : Subsingleton (f.differentials.presheaf.stalk (genericPoint X)))
    (x : CodimensionOnePoint X) :
    WeilDivisor.coeff (ramificationDivisor f hgen) x = (differentialsStalkLength f x : ℤ) := by
  simp [ramificationDivisor, WeilDivisor.coeff]

/-- The ramification divisor is effective (`0 ≤ R_f`). -/
theorem ramificationDivisor_nonneg [IsIntegral X] [IsNoetherian X]
    (f : X ⟶ Y) [LocallyOfFiniteType f]
    (hgen : Subsingleton (f.differentials.presheaf.stalk (genericPoint X))) :
    0 ≤ ramificationDivisor f hgen :=
  (WeilDivisor.nonneg_iff _).mpr fun x ↦ by
    rw [coeff_ramificationDivisor]
    exact Nat.cast_nonneg _

/-- The support of `ramificationDivisor f hgen` equals the codimension-one points of
`f.differentialSupport`. -/
theorem support_ramificationDivisor [IsIntegral X] [IsNoetherian X]
    (f : X ⟶ Y) [LocallyOfFiniteType f]
    (hgen : Subsingleton (f.differentials.presheaf.stalk (genericPoint X))) :
    ((ramificationDivisor f hgen).support : Set (CodimensionOnePoint X)) =
      {x : CodimensionOnePoint X | x.1 ∈ f.differentialSupport} := by
  ext x
  rw [Finset.mem_coe, WeilDivisor.mem_support_iff, coeff_ramificationDivisor, Nat.cast_ne_zero,
    ← Nat.pos_iff_ne_zero, Set.mem_ofPred_eq]
  exact differentialsStalkLength_pos_iff_mem_differentialSupport f hgen x

/-- The ramification divisor vanishes for any formally unramified locally-of-finite-type morphism
(in particular any unramified or étale morphism). -/
@[simp]
theorem ramificationDivisor_eq_zero_of_formallyUnramified [IsIntegral X] [IsNoetherian X]
    (f : X ⟶ Y) [LocallyOfFiniteType f] [FormallyUnramified f]
    (hgen : Subsingleton (f.differentials.presheaf.stalk (genericPoint X))) :
    ramificationDivisor f hgen = 0 := by
  refine WeilDivisor.ext fun x ↦ ?_
  have : Subsingleton (f.differentials.presheaf.stalk x.1) :=
    (f.formallyUnramified_iff_forall_subsingleton_stalk).mp inferInstance x.1
  rw [coeff_ramificationDivisor, WeilDivisor.coeff_zero,
    differentialsStalkLength_eq_zero_of_subsingleton, Nat.cast_zero]

/-- The ramification divisor vanishes for any unramified morphism. -/
theorem ramificationDivisor_eq_zero_of_unramified [IsIntegral X] [IsNoetherian X]
    (f : X ⟶ Y) [Unramified f]
    (hgen : Subsingleton (f.differentials.presheaf.stalk (genericPoint X))) :
    ramificationDivisor f hgen = 0 :=
  ramificationDivisor_eq_zero_of_formallyUnramified f hgen

/-- The ramification divisor vanishes for any étale morphism. -/
theorem ramificationDivisor_eq_zero_of_etale [IsIntegral X] [IsNoetherian X]
    (f : X ⟶ Y) [Etale f]
    (hgen : Subsingleton (f.differentials.presheaf.stalk (genericPoint X))) :
    ramificationDivisor f hgen = 0 :=
  ramificationDivisor_eq_zero_of_formallyUnramified f hgen

/-- **Tame ramification divisor** `R_{f, tame} = ∑_{x ∈ X^{(1)}, codim(f(x))=1} (e_x(f) - 1)[x]`
for a dominant locally-of-finite-type generically unramified morphism `f : X ⟶ Y` of Noetherian
normal integral schemes. -/
noncomputable def tameRamificationDivisor [IsIntegral X] [IsIntegral Y] [IsNoetherian X]
    [IsLocallyNoetherian Y] [IsNormalScheme Y] (f : X ⟶ Y) [IsDominant f] [LocallyOfFiniteType f]
    (hgen : Subsingleton (f.differentials.presheaf.stalk (genericPoint X))) :
    SchemeWeilDivisor X :=
  Finsupp.onFinset (finite_codimOne_differentialSupport f hgen).toFinset
    (fun x ↦ if Order.coheight (f x.1) = 1 then ((f.ramificationIdxAt x.1 - 1 : ℕ) : ℤ) else 0)
    fun x hx ↦ (finite_codimOne_differentialSupport f hgen).mem_toFinset.mpr <| by
      by_contra hnot
      have h1 := ramificationIdxAt_eq_one_of_notMem_differentialSupport f hnot
      simp [h1] at hx

/-- Coefficient of `tameRamificationDivisor f hgen` at any codimension-one point `x`. -/
@[simp, grind =]
theorem coeff_tameRamificationDivisor [IsIntegral X] [IsIntegral Y] [IsNoetherian X]
    [IsLocallyNoetherian Y] [IsNormalScheme Y] (f : X ⟶ Y) [IsDominant f] [LocallyOfFiniteType f]
    (hgen : Subsingleton (f.differentials.presheaf.stalk (genericPoint X)))
    (x : CodimensionOnePoint X) :
    WeilDivisor.coeff (tameRamificationDivisor f hgen) x =
      if Order.coheight (f x.1) = 1 then ((f.ramificationIdxAt x.1 - 1 : ℕ) : ℤ) else 0 := by
  simp [tameRamificationDivisor, WeilDivisor.coeff]

/-- When `coheight (f x.1) = 1`, the coefficient of `tameRamificationDivisor` is `e_x(f) - 1`. -/
theorem coeff_tameRamificationDivisor_of_coheight_eq_one [IsIntegral X] [IsIntegral Y]
    [IsNoetherian X] [IsLocallyNoetherian Y] [IsNormalScheme Y] (f : X ⟶ Y) [IsDominant f]
    [LocallyOfFiniteType f]
    (hgen : Subsingleton (f.differentials.presheaf.stalk (genericPoint X)))
    {x : CodimensionOnePoint X} (hx : Order.coheight (f x.1) = 1) :
    WeilDivisor.coeff (tameRamificationDivisor f hgen) x =
      ((f.ramificationIdxAt x.1 - 1 : ℕ) : ℤ) := by
  simp [hx]

/-- The tame ramification divisor is effective (`0 ≤ R_{f, tame}`). -/
theorem tameRamificationDivisor_nonneg [IsIntegral X] [IsIntegral Y] [IsNoetherian X]
    [IsLocallyNoetherian Y] [IsNormalScheme Y] (f : X ⟶ Y) [IsDominant f] [LocallyOfFiniteType f]
    (hgen : Subsingleton (f.differentials.presheaf.stalk (genericPoint X))) :
    0 ≤ tameRamificationDivisor f hgen :=
  (WeilDivisor.nonneg_iff _).mpr fun x ↦ by
    rw [coeff_tameRamificationDivisor]
    split_ifs <;> positivity

/-- Support characterization of `tameRamificationDivisor`. -/
theorem support_tameRamificationDivisor [IsIntegral X] [IsIntegral Y] [IsNoetherian X]
    [IsLocallyNoetherian Y] [IsNormalScheme Y] (f : X ⟶ Y) [IsDominant f] [LocallyOfFiniteType f]
    (hgen : Subsingleton (f.differentials.presheaf.stalk (genericPoint X))) :
    ((tameRamificationDivisor f hgen).support : Set (CodimensionOnePoint X)) =
      {x : CodimensionOnePoint X | Order.coheight (f x.1) = 1 ∧ 1 < f.ramificationIdxAt x.1} := by
  ext x
  rw [Finset.mem_coe, WeilDivisor.mem_support_iff, coeff_tameRamificationDivisor, Set.mem_ofPred_eq]
  by_cases h : Order.coheight (f x.1) = 1 <;> simp [h, Nat.sub_eq_zero_iff_le]

/-- The tame ramification divisor vanishes for any formally unramified locally-of-finite-type
dominant morphism (in particular any unramified or étale morphism). -/
@[simp]
theorem tameRamificationDivisor_eq_zero_of_formallyUnramified [IsIntegral X] [IsIntegral Y]
    [IsNoetherian X] [IsLocallyNoetherian Y] [IsNormalScheme Y] (f : X ⟶ Y) [IsDominant f]
    [LocallyOfFiniteType f] [FormallyUnramified f]
    (hgen : Subsingleton (f.differentials.presheaf.stalk (genericPoint X))) :
    tameRamificationDivisor f hgen = 0 := by
  refine WeilDivisor.ext fun x ↦ ?_
  have hnot : x.1 ∉ f.differentialSupport := by
    rw [f.differentialSupport_eq_empty_of_formallyUnramified]
    exact Set.notMem_empty _
  have h1 := ramificationIdxAt_eq_one_of_notMem_differentialSupport f hnot
  rw [coeff_tameRamificationDivisor, WeilDivisor.coeff_zero]
  simp [h1]

/-- The tame ramification divisor vanishes for any unramified dominant morphism. -/
theorem tameRamificationDivisor_eq_zero_of_unramified [IsIntegral X] [IsIntegral Y]
    [IsNoetherian X] [IsLocallyNoetherian Y] [IsNormalScheme Y] (f : X ⟶ Y) [IsDominant f]
    [Unramified f] (hgen : Subsingleton (f.differentials.presheaf.stalk (genericPoint X))) :
    tameRamificationDivisor f hgen = 0 :=
  tameRamificationDivisor_eq_zero_of_formallyUnramified f hgen

/-- The tame ramification divisor vanishes for any étale dominant morphism. -/
theorem tameRamificationDivisor_eq_zero_of_etale [IsIntegral X] [IsIntegral Y]
    [IsNoetherian X] [IsLocallyNoetherian Y] [IsNormalScheme Y] (f : X ⟶ Y) [IsDominant f]
    [Etale f] (hgen : Subsingleton (f.differentials.presheaf.stalk (genericPoint X))) :
    tameRamificationDivisor f hgen = 0 :=
  tameRamificationDivisor_eq_zero_of_formallyUnramified f hgen

/-- **Branch divisor** `B_f = f_*(R_f)` pushed forward along a morphism preserving codimension-one
points. -/
noncomputable def branchDivisor [IsIntegral X] [IsNoetherian X]
    (f : X ⟶ Y) [LocallyOfFiniteType f]
    (hgen : Subsingleton (f.differentials.presheaf.stalk (genericPoint X)))
    (hf : ∀ x : X, Order.coheight x = 1 → Order.coheight (f x) = 1) :
    SchemeWeilDivisor Y :=
  SchemeWeilDivisor.pushforward f hf (ramificationDivisor f hgen)

/-- **Tame branch divisor** `B_{f, tame} = f_*(R_{f, tame})`. -/
noncomputable def tameBranchDivisor [IsIntegral X] [IsIntegral Y] [IsNoetherian X]
    [IsLocallyNoetherian Y] [IsNormalScheme Y] (f : X ⟶ Y) [IsDominant f] [LocallyOfFiniteType f]
    (hgen : Subsingleton (f.differentials.presheaf.stalk (genericPoint X)))
    (hf : ∀ x : X, Order.coheight x = 1 → Order.coheight (f x) = 1) :
    SchemeWeilDivisor Y :=
  SchemeWeilDivisor.pushforward f hf (tameRamificationDivisor f hgen)

/-- Definitional pushforward expression `B_f = f_*(R_f)` for `branchDivisor`. -/
theorem branchDivisor_eq_pushforward [IsIntegral X] [IsNoetherian X]
    (f : X ⟶ Y) [LocallyOfFiniteType f]
    (hgen : Subsingleton (f.differentials.presheaf.stalk (genericPoint X)))
    (hf : ∀ x : X, Order.coheight x = 1 → Order.coheight (f x) = 1) :
    branchDivisor f hgen hf = SchemeWeilDivisor.pushforward f hf (ramificationDivisor f hgen) := by
  rfl

/-- Definitional pushforward expression `B_{f, tame} = f_*(R_{f, tame})` for `tameBranchDivisor`. -/
theorem tameBranchDivisor_eq_pushforward [IsIntegral X] [IsIntegral Y] [IsNoetherian X]
    [IsLocallyNoetherian Y] [IsNormalScheme Y] (f : X ⟶ Y) [IsDominant f] [LocallyOfFiniteType f]
    (hgen : Subsingleton (f.differentials.presheaf.stalk (genericPoint X)))
    (hf : ∀ x : X, Order.coheight x = 1 → Order.coheight (f x) = 1) :
    tameBranchDivisor f hgen hf =
      SchemeWeilDivisor.pushforward f hf (tameRamificationDivisor f hgen) := by
  rfl

/-- The branch divisor is effective (`0 ≤ B_f`). -/
theorem branchDivisor_nonneg [IsIntegral X] [IsNoetherian X]
    (f : X ⟶ Y) [LocallyOfFiniteType f]
    (hgen : Subsingleton (f.differentials.presheaf.stalk (genericPoint X)))
    (hf : ∀ x : X, Order.coheight x = 1 → Order.coheight (f x) = 1) :
    0 ≤ branchDivisor f hgen hf := by
  rw [branchDivisor_eq_pushforward]
  exact SchemeWeilDivisor.pushforward_nonneg f hf (ramificationDivisor_nonneg f hgen)

/-- The tame branch divisor is effective (`0 ≤ B_{f, tame}`). -/
theorem tameBranchDivisor_nonneg [IsIntegral X] [IsIntegral Y] [IsNoetherian X]
    [IsLocallyNoetherian Y] [IsNormalScheme Y] (f : X ⟶ Y) [IsDominant f] [LocallyOfFiniteType f]
    (hgen : Subsingleton (f.differentials.presheaf.stalk (genericPoint X)))
    (hf : ∀ x : X, Order.coheight x = 1 → Order.coheight (f x) = 1) :
    0 ≤ tameBranchDivisor f hgen hf := by
  rw [tameBranchDivisor_eq_pushforward]
  exact SchemeWeilDivisor.pushforward_nonneg f hf (tameRamificationDivisor_nonneg f hgen)

/-- The branch divisor vanishes for any unramified morphism. -/
theorem branchDivisor_eq_zero_of_unramified [IsIntegral X] [IsNoetherian X]
    (f : X ⟶ Y) [Unramified f]
    (hgen : Subsingleton (f.differentials.presheaf.stalk (genericPoint X)))
    (hf : ∀ x : X, Order.coheight x = 1 → Order.coheight (f x) = 1) :
    branchDivisor f hgen hf = 0 := by
  rw [branchDivisor_eq_pushforward, ramificationDivisor_eq_zero_of_unramified, map_zero]

/-- The tame branch divisor vanishes for any unramified dominant morphism. -/
theorem tameBranchDivisor_eq_zero_of_unramified [IsIntegral X] [IsIntegral Y]
    [IsNoetherian X] [IsLocallyNoetherian Y] [IsNormalScheme Y] (f : X ⟶ Y) [IsDominant f]
    [Unramified f] (hgen : Subsingleton (f.differentials.presheaf.stalk (genericPoint X)))
    (hf : ∀ x : X, Order.coheight x = 1 → Order.coheight (f x) = 1) :
    tameBranchDivisor f hgen hf = 0 := by
  rw [tameBranchDivisor_eq_pushforward, tameRamificationDivisor_eq_zero_of_unramified, map_zero]

/-- For a finite morphism preserving codimension-one points, `y` lies in the support of
`branchDivisor f hgen hf` iff `y` is the image of a codimension-one point in
`f.differentialSupport`. -/
theorem support_branchDivisor [IsIntegral X] [IsNoetherian X]
    (f : X ⟶ Y) [IsFinite f]
    (hgen : Subsingleton (f.differentials.presheaf.stalk (genericPoint X)))
    (hf : ∀ x : X, Order.coheight x = 1 → Order.coheight (f x) = 1) :
    ((branchDivisor f hgen hf).support : Set (CodimensionOnePoint Y)) =
      {y : CodimensionOnePoint Y |
        ∃ x : CodimensionOnePoint X, x.1 ∈ f.differentialSupport ∧ f x.1 = y.1} := by
  classical
  ext y
  rw [Finset.mem_coe, WeilDivisor.mem_support_iff, Set.mem_ofPred_eq,
    branchDivisor_eq_pushforward, SchemeWeilDivisor.coeff_pushforward]
  have hnonneg : ∀ x ∈ (ramificationDivisor f hgen).support.filter (fun x ↦ f x.1 = y.1),
      0 ≤ (f.residueDegree x.1 : ℤ) * WeilDivisor.coeff (ramificationDivisor f hgen) x :=
    fun x _ ↦ mul_nonneg (Nat.cast_nonneg _)
      ((WeilDivisor.nonneg_iff _).mp (ramificationDivisor_nonneg f hgen) x)
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨hsupp, hfx⟩ := Finset.mem_filter.mp hx
    have hxsupp : x.1 ∈ f.differentialSupport := by
      have hx' : x ∈ ((ramificationDivisor f hgen).support : Set (CodimensionOnePoint X)) :=
        Finset.mem_coe.mpr hsupp
      rwa [support_ramificationDivisor f hgen] at hx'
    exact False.elim (hall x hxsupp hfx)
  · rintro ⟨x, hxsupp, hfx⟩
    have hx_in : x ∈ (ramificationDivisor f hgen).support.filter (fun z ↦ f z.1 = y.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_coe.mp
        (by rw [support_ramificationDivisor]; exact hxsupp), hfx⟩
    have hpos : 0 < (f.residueDegree x.1 : ℤ) *
        WeilDivisor.coeff (ramificationDivisor f hgen) x := by
      refine mul_pos (Nat.cast_pos.mpr (SchemeWeilDivisor.residueDegree_pos_of_isFinite f x.1)) ?_
      rw [coeff_ramificationDivisor]
      exact Nat.cast_pos.mpr
        ((differentialsStalkLength_pos_iff_mem_differentialSupport f hgen x).mpr hxsupp)
    exact (lt_of_lt_of_le hpos (Finset.single_le_sum hnonneg hx_in)).ne'

/-- Generic unramifiedness is preserved under composition when the first morphism is dominant
between irreducible schemes. -/
theorem subsingleton_differentials_stalk_genericPoint_comp [IrreducibleSpace X]
    [IrreducibleSpace Y] (f : X ⟶ Y) (g : Y ⟶ Z) [IsDominant f]
    (hf : Subsingleton (f.differentials.presheaf.stalk (genericPoint X)))
    (hg : Subsingleton (g.differentials.presheaf.stalk (genericPoint Y))) :
    Subsingleton ((f ≫ g).differentials.presheaf.stalk (genericPoint X)) := by
  rw [← (f ≫ g).formallyUnramified_stalkMap_iff_subsingleton_stalk]
  have hff : (f.stalkMap (genericPoint X)).hom.FormallyUnramified :=
    (f.formallyUnramified_stalkMap_iff_subsingleton_stalk _).mpr hf
  have hfgY : (g.stalkMap (f (genericPoint X))).hom.FormallyUnramified := by
    rw [g.formallyUnramified_stalkMap_iff_subsingleton_stalk, f.genericPoint_eq_of_isDominant]
    exact hg
  have hcomp : ((f ≫ g).stalkMap (genericPoint X)).hom =
      (f.stalkMap (genericPoint X)).hom.comp (g.stalkMap (f (genericPoint X))).hom := by
    rw [Scheme.Hom.stalkMap_comp]; rfl
  rw [hcomp]
  exact hfgY.comp hff

/-- **Tame tower formula for composition of finite flat morphisms of normal Noetherian integral
schemes**: `R_{f ≫ g, tame} = R_{f, tame} + f^*(R_{g, tame})`. -/
theorem tameRamificationDivisor_comp [IsIntegral X] [IsIntegral Y] [IsIntegral Z]
    [IsNoetherian X] [IsNoetherian Y] [IsLocallyNoetherian Z]
    [IsNormalScheme Y] [IsNormalScheme Z]
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsFinite f] [Flat f] [IsFinite g] [Flat g]
    (hf : Subsingleton (f.differentials.presheaf.stalk (genericPoint X)))
    (hg : Subsingleton (g.differentials.presheaf.stalk (genericPoint Y))) :
    tameRamificationDivisor (f ≫ g)
        (subsingleton_differentials_stalk_genericPoint_comp f g hf hg) =
      tameRamificationDivisor f hf +
        SchemeWeilDivisor.ramifiedPullback f (tameRamificationDivisor g hg) := by
  refine WeilDivisor.ext fun x ↦ ?_
  have hfx1 : Order.coheight (f x.1) = 1 :=
    SchemeWeilDivisor.coheight_map_eq_one_of_isFinite_normal f x.1 x.2
  have hgfx1 : Order.coheight ((f ≫ g) x.1) = 1 :=
    SchemeWeilDivisor.coheight_map_eq_one_of_isFinite_normal g (f x.1) hfx1
  have hpos_f : 0 < f.ramificationIdxAt x.1 := f.ramificationIdxAt_pos (f.quasiFiniteAt x.1)
  have hpos_g : 0 < g.ramificationIdxAt (f x.1) :=
    g.ramificationIdxAt_pos (g.quasiFiniteAt (f x.1))
  rw [WeilDivisor.coeff_add,
    coeff_tameRamificationDivisor_of_coheight_eq_one (f ≫ g) _ hgfx1,
    coeff_tameRamificationDivisor_of_coheight_eq_one f _ hfx1,
    SchemeWeilDivisor.coeff_ramifiedPullback_of_coheight_eq_one f _ hfx1,
    coeff_tameRamificationDivisor_of_coheight_eq_one g _ (x := ⟨f x.1, hfx1⟩) hgfx1,
    f.ramificationIdxAt_comp g x.1]
  have h1 : 1 ≤ f.ramificationIdxAt x.1 * g.ramificationIdxAt (f x.1) := Nat.mul_pos hpos_f hpos_g
  dsimp only
  rw [Nat.cast_sub h1, Nat.cast_sub hpos_f, Nat.cast_sub hpos_g]
  push_cast
  ring

end DifferentialsLength

/-! ### Non-Degenerate Ramified Finite Cover Example -/

section Examples

/-- Auxiliary opaque copy of `ℚ[X]` used as the base ring of `Polynomial.expand ℚ 2` to avoid a
diamond with `Algebra.id ℚ[X]` in the Kähler differential calculation for `specPolySq ℚ`. -/
private def PolySqBase : Type := ℚ[X]

private def ofPoly (p : ℚ[X]) : PolySqBase := p

private def toPoly (p : PolySqBase) : ℚ[X] := p

private lemma kaehlerDifferential_expand_two_rat_equiv :
    let _ : CommRing PolySqBase := AddMonoidAlgebra.commRing
    let _ : Algebra PolySqBase ℚ[X] := (Polynomial.expand ℚ 2).toRingHom.toAlgebra
    Nonempty (Ω[ℚ[X]⁄PolySqBase] ≃ₗ[ℚ[X]] (ℚ[X] ⧸ Ideal.span {(Polynomial.X : ℚ[X])})) := by
  let _ : CommRing PolySqBase := AddMonoidAlgebra.commRing
  let _ : Algebra PolySqBase ℚ[X] := (Polynomial.expand ℚ 2).toRingHom.toAlgebra
  let I : Ideal ℚ[X] := Ideal.span {(Polynomial.X : ℚ[X])}
  -- Step 1: annihilate `X • dX` using `d(X²) = 0` and invertibility of `2 : ℚ`.
  have h2X : (Polynomial.X : ℚ[X]) • KaehlerDifferential.D PolySqBase ℚ[X] Polynomial.X = 0 := by
    have h0 : KaehlerDifferential.D PolySqBase ℚ[X] (Polynomial.X ^ 2) = 0 := by
      have heq : (Polynomial.X ^ 2 : ℚ[X]) = algebraMap PolySqBase ℚ[X] (ofPoly Polynomial.X) := by
        change Polynomial.X ^ 2 = Polynomial.expand ℚ 2 Polynomial.X
        rw [Polynomial.expand_X]
      rw [heq, Derivation.map_algebraMap]
    rw [sq, Derivation.leibniz, ← two_smul ℚ] at h0
    have h2 : (2 : ℚ) ≠ 0 := by norm_num
    have := congrArg (fun v ↦ (2 : ℚ)⁻¹ • v) h0
    simpa [smul_smul, h2] using this
  let φ : ℚ[X] →ₗ[ℚ[X]] Ω[ℚ[X]⁄PolySqBase] :=
    LinearMap.toSpanSingleton ℚ[X] Ω[ℚ[X]⁄PolySqBase]
      (KaehlerDifferential.D PolySqBase ℚ[X] Polynomial.X)
  have hI_le : I ≤ LinearMap.ker φ := by
    rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker]
    simpa [φ] using h2X
  let fwd : (ℚ[X] ⧸ I) →ₗ[ℚ[X]] Ω[ℚ[X]⁄PolySqBase] := Submodule.liftQ I φ hI_le
  -- Step 2: construct the inverse map via the `PolySqBase`-derivation `p ↦ p' mod (X)`.
  let δ : ℚ[X] →+ (ℚ[X] ⧸ I) :=
    (Ideal.Quotient.mk I).toAddMonoidHom.comp (Polynomial.derivative (R := ℚ)).toAddMonoidHom
  have hδ_mul : ∀ p q : ℚ[X], δ (p * q) = p • δ q + q • δ p := fun p q ↦ by
    change Ideal.Quotient.mk I (Polynomial.derivative (p * q)) =
      Ideal.Quotient.mk I p * Ideal.Quotient.mk I (Polynomial.derivative q) +
        Ideal.Quotient.mk I q * Ideal.Quotient.mk I (Polynomial.derivative p)
    rw [Polynomial.derivative_mul, map_add, map_mul, map_mul, mul_comm (Ideal.Quotient.mk I q),
      add_comm]
  have hδ_expand : ∀ p : PolySqBase, δ (algebraMap PolySqBase ℚ[X] p) = 0 := fun p ↦ by
    change Ideal.Quotient.mk I (Polynomial.derivative (Polynomial.expand ℚ 2 (toPoly p))) = 0
    rw [Polynomial.derivative_expand, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨2 * Polynomial.expand ℚ 2 (Polynomial.derivative (toPoly p)), by ring⟩
  let D₀ : Derivation PolySqBase ℚ[X] (ℚ[X] ⧸ I) :=
    { toFun := δ, map_add' := map_add δ,
      map_smul' := fun r p ↦ by
        change δ (algebraMap PolySqBase ℚ[X] r * p) = algebraMap PolySqBase ℚ[X] r • δ p
        rw [hδ_mul, hδ_expand r, smul_zero, add_zero],
      map_one_eq_zero' := by change Ideal.Quotient.mk I (Polynomial.derivative 1) = 0; simp,
      leibniz' := hδ_mul }
  let bwd : Ω[ℚ[X]⁄PolySqBase] →ₗ[ℚ[X]] (ℚ[X] ⧸ I) := D₀.liftKaehlerDifferential
  -- Step 3: verify `bwd ∘ fwd = id` and `fwd ∘ bwd = id`.
  have hbf : bwd.comp fwd = LinearMap.id := by
    refine LinearMap.ext fun z ↦ Submodule.Quotient.induction_on I z fun p ↦ ?_
    change bwd (p • KaehlerDifferential.D PolySqBase ℚ[X] Polynomial.X) = Ideal.Quotient.mk I p
    rw [bwd.map_smul, Derivation.liftKaehlerDifferential_comp_D]
    change Ideal.Quotient.mk I p * Ideal.Quotient.mk I (Polynomial.derivative Polynomial.X) = _
    simp
  have hfb : fwd.comp bwd = LinearMap.id := by
    refine Derivation.liftKaehlerDifferential_unique (fwd.comp bwd) LinearMap.id ?_
    ext p
    change (fwd.comp bwd) (KaehlerDifferential.D PolySqBase ℚ[X] p) =
      KaehlerDifferential.D PolySqBase ℚ[X] p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n a =>
      have hC : KaehlerDifferential.D PolySqBase ℚ[X] (Polynomial.C a) = 0 := by
        have : (Polynomial.C a : ℚ[X]) =
            algebraMap PolySqBase ℚ[X] (ofPoly (Polynomial.C a)) := by
          change Polynomial.C a = Polynomial.expand ℚ 2 (Polynomial.C a)
          simp
        rw [this, Derivation.map_algebraMap]
      have hpow : ∀ m : ℕ,
          (fwd.comp bwd) (KaehlerDifferential.D PolySqBase ℚ[X] (Polynomial.X ^ m)) =
            KaehlerDifferential.D PolySqBase ℚ[X] (Polynomial.X ^ m) := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, Derivation.leibniz, map_add, LinearMap.map_smul, LinearMap.map_smul, ih]
          congr 2
          rw [LinearMap.comp_apply, Derivation.liftKaehlerDifferential_comp_D]
          have hDX : D₀ Polynomial.X = Ideal.Quotient.mk I 1 := by simp [D₀, δ]
          rw [hDX]
          change I.liftQ φ hI_le (Submodule.Quotient.mk 1) = _
          rw [Submodule.liftQ_apply]
          exact one_smul _ _
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Derivation.leibniz, hC, smul_zero, add_zero,
        LinearMap.map_smul, hpow n]
  exact ⟨LinearEquiv.ofLinearMap bwd fwd hbf hfb⟩

-- Non-vacuity and exactness check on the degree-`2` squaring cover `specPolySq ℚ` on `𝔸¹_ℚ`:
-- `π` has `finiteDegree = 2`, is not birational, has isomorphic Stein affinization
-- `toAffinization`, is generically unramified, has `differentialsStalkLength = 1` at the origin
-- `(X)`, and satisfies `R_π = R_{π, tame} = B_π = B_{π, tame} = [(X)]`.
example :
    let π := SchemeWeilDivisor.specPolySq ℚ
    have : IsDominant π := inferInstance
    π.finiteDegree = 2 ∧
      ¬ IsBirational π ∧
      ¬ π.toRationalMap.IsBirational ∧
      IsIso (PaperLib.AlgebraicGeometry.Scheme.Hom.toAffinization π) ∧
      ∃ (hgen : Subsingleton
          (π.differentials.presheaf.stalk (genericPoint (Spec (.of ℚ[X]))))),
        differentialsStalkLength π (SchemeWeilDivisor.originCodimOneSpecPoly ℚ) = 1 ∧
        ramificationDivisor π hgen =
          WeilDivisor.ofPoint (SchemeWeilDivisor.originCodimOneSpecPoly ℚ) ∧
        tameRamificationDivisor π hgen =
          WeilDivisor.ofPoint (SchemeWeilDivisor.originCodimOneSpecPoly ℚ) ∧
        branchDivisor π hgen (SchemeWeilDivisor.coheight_map_eq_one ℚ π) =
          WeilDivisor.ofPoint (SchemeWeilDivisor.originCodimOneSpecPoly ℚ) ∧
        tameBranchDivisor π hgen (SchemeWeilDivisor.coheight_map_eq_one ℚ π) =
          WeilDivisor.ofPoint (SchemeWeilDivisor.originCodimOneSpecPoly ℚ) := by
  -- Step 1: degree, non-birationality, and Stein affinization isomorphism.
  let π := SchemeWeilDivisor.specPolySq ℚ
  have hdeg : π.finiteDegree = 2 := by
    rw [π.finiteDegree_eq_functionFieldDegree]
    exact SchemeWeilDivisor.functionFieldDegree_specPolySq ℚ
  have hnotBir : ¬ IsBirational π := fun h ↦ by
    have := π.finiteDegree_eq_one_iff_isBirational.mpr h
    omega
  have hnotBirRat : ¬ π.toRationalMap.IsBirational := fun h ↦ by
    have := π.finiteDegree_eq_one_iff_isBirational_rationalMap.mpr h
    omega
  have hisoStein : IsIso (PaperLib.AlgebraicGeometry.Scheme.Hom.toAffinization π) :=
    (PaperLib.AlgebraicGeometry.Scheme.Hom.isIso_toAffinization_iff π).mpr inferInstance
  -- Step 2: compute stalk lengths of `π.differentials` via `ℚ[X] ⧸ (X)`.
  let _ : CommRing PolySqBase := AddMonoidAlgebra.commRing
  let _ : Algebra PolySqBase ℚ[X] := (Polynomial.expand ℚ 2).toRingHom.toAlgebra
  obtain ⟨eK⟩ := kaehlerDifferential_expand_two_rat_equiv
  let I : Ideal ℚ[X] := Ideal.span {(Polynomial.X : ℚ[X])}
  let M : ModuleCat ↑(CommRingCat.of ℚ[X]) := ModuleCat.of (CommRingCat.of ℚ[X]) (ℚ[X] ⧸ I)
  have hπeq : π = Spec.algebraMap PolySqBase ℚ[X] := rfl
  let eSh : π.differentials ≅ tilde (R := .of ℚ[X]) M :=
    (hπeq ▸ Scheme.Hom.differentialsSpecAlgebraMapIso PolySqBase ℚ[X]) ≪≫
      (tilde.functor (.of ℚ[X])).mapIso eK.toModuleIso
  let hTop : IsAffineOpen (⊤ : (Spec (.of ℚ[X])).Opens) := isAffineOpen_top _
  let eR : ℚ[X] ≃+* Γ(Spec (.of ℚ[X]), ⊤) :=
    (Scheme.ΓSpecIso (.of ℚ[X])).symm.commRingCatIsoToRingEquiv
  let _ : RingHomInvPair eR.toRingHom eR.symm.toRingHom :=
    ⟨RingHom.ext eR.left_inv, RingHom.ext eR.right_inv⟩
  let _ : RingHomInvPair eR.symm.toRingHom eR.toRingHom :=
    ⟨RingHom.ext eR.right_inv, RingHom.ext eR.left_inv⟩
  let eTopM : (ℚ[X] ⧸ I) ≃ₛₗ[eR.toRingHom] Γ(tilde (R := .of ℚ[X]) M, ⊤) :=
    { toFun := (tilde.isoTop (R := .of ℚ[X]) M).hom.hom,
      invFun := (tilde.isoTop (R := .of ℚ[X]) M).inv.hom,
      left_inv := fun m ↦
        ConcreteCategory.congr_hom (tilde.isoTop (R := .of ℚ[X]) M).hom_inv_id m,
      right_inv := fun m ↦
        ConcreteCategory.congr_hom (tilde.isoTop (R := .of ℚ[X]) M).inv_hom_id m,
      map_add' := map_add (tilde.isoTop (R := .of ℚ[X]) M).hom.hom,
      map_smul' := fun r m ↦ (tilde.isoTop (R := .of ℚ[X]) M).hom.hom.map_smul r m }
  let eSec : Γ(tilde (R := .of ℚ[X]) M, ⊤) ≃ₗ[Γ(Spec (.of ℚ[X]), ⊤)] Γ(π.differentials, ⊤) :=
    LinearEquiv.ofLinearMap
      (eSh.inv.val.app (op ⊤)).hom (eSh.hom.val.app (op ⊤)).hom
      (LinearMap.ext fun m ↦ by
        change (eSh.hom ≫ eSh.inv).val.app (op ⊤) m = m
        rw [eSh.hom_inv_id]; rfl)
      (LinearMap.ext fun m ↦ by
        change (eSh.inv ≫ eSh.hom).val.app (op ⊤) m = m
        rw [eSh.inv_hom_id]; rfl)
  let eMod : (ℚ[X] ⧸ I) ≃ₛₗ[eR.toRingHom] Γ(π.differentials, ⊤) := eTopM.trans eSec
  have hlen_congr : ∀ {P Q : Ideal ℚ[X]} (hP : P.IsPrime) (hQ : Q.IsPrime), P = Q →
      Module.length (Localization.AtPrime P) (LocalizedModule P.primeCompl (ℚ[X] ⧸ I)) =
        Module.length (Localization.AtPrime Q) (LocalizedModule Q.primeCompl (ℚ[X] ⧸ I)) := by
    rintro P Q hP hQ rfl
    cases Subsingleton.elim hP hQ
    rfl
  have hstalk_len : ∀ (q : Spec (.of ℚ[X])) [q.asIdeal.IsPrime],
      Module.length ((Spec (.of ℚ[X])).presheaf.stalk q) (π.differentials.presheaf.stalk q) =
        Module.length (Localization.AtPrime q.asIdeal)
          (LocalizedModule q.asIdeal.primeCompl (ℚ[X] ⧸ I)) := fun q hq ↦ by
    have : π.differentials.IsQuasicoherent := π.isQuasicoherent_differentials
    let 𝔭 := hTop.primeIdealOf ⟨q, trivial⟩
    have hP : 𝔭.asIdeal.IsPrime := 𝔭.isPrime
    have hcomap_eq : 𝔭.comap eR.toRingHom = q := by
      have h1 := hTop.fromSpec_primeIdealOf ⟨q, trivial⟩
      have h2 : hTop.fromSpec = Spec.map (Scheme.ΓSpecIso (.of ℚ[X])).inv := by
        rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
      rw [h2] at h1
      exact h1
    have hcomap_ideal : 𝔭.asIdeal.comap eR.toRingHom = q.asIdeal :=
      congrArg PrimeSpectrum.asIdeal hcomap_eq
    rw [length_stalk_eq_localizedModule π.differentials hTop ⟨q, trivial⟩,
      ← LinearEquiv.length_localizedModule_comap eMod 𝔭.asIdeal]
    exact hlen_congr (hP.comap eR.toRingHom) hq hcomap_ideal
  -- Step 3: vanish away from the origin `(X)` and verify generic unramifiedness.
  have hzero_of_ne : ∀ q : Spec (.of ℚ[X]), q ≠ SchemeWeilDivisor.originPointSpecPoly ℚ →
      Subsingleton (π.differentials.presheaf.stalk q) := fun q hne ↦ by
    have : q.asIdeal.IsPrime := q.isPrime
    rw [← Module.length_eq_zero_iff (R := (Spec (.of ℚ[X])).presheaf.stalk q), hstalk_len q,
      Module.length_eq_zero_iff (R := Localization.AtPrime q.asIdeal)]
    have hX_notMem : (Polynomial.X : ℚ[X]) ∉ q.asIdeal := fun hX ↦ hne <| PrimeSpectrum.ext <|
      ((PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X).eq_of_le
        q.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hX)).symm
    refine subsingleton_of_forall_eq 0 fun m ↦ ?_
    induction m using LocalizedModule.induction_on with | h a s => ?_
    rw [← LocalizedModule.zero_mk (S := q.asIdeal.primeCompl) (M := ℚ[X] ⧸ I) s,
      LocalizedModule.mk_eq]
    refine ⟨⟨Polynomial.X, hX_notMem⟩, ?_⟩
    simp only [smul_zero, Submonoid.smul_def]
    induction a using Submodule.Quotient.induction_on with | _ p =>
    change Ideal.Quotient.mk I (Polynomial.X * (s.1 * p)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right (s.1 * p) I (Ideal.mem_span_singleton_self _)
  have hgen : Subsingleton (π.differentials.presheaf.stalk (genericPoint (Spec (.of ℚ[X])))) :=
    hzero_of_ne _ fun h ↦ Polynomial.X_ne_zero <| Ideal.mem_bot.mp <| by
      have h0 := congrArg PrimeSpectrum.asIdeal h
      rw [genericPoint_eq_bot_of_affine, PrimeSpectrum.asIdeal_bot] at h0
      rw [h0]
      exact Ideal.mem_span_singleton_self _
  -- Step 4: verify stalk length `1` at `(X)` and the four divisor identities.
  have hlen_orig : differentialsStalkLength π (SchemeWeilDivisor.originCodimOneSpecPoly ℚ) = 1 := by
    have hq : (SchemeWeilDivisor.originCodimOneSpecPoly ℚ).1.asIdeal.IsPrime :=
      (SchemeWeilDivisor.originCodimOneSpecPoly ℚ).1.isPrime
    have : I.IsPrime := hq
    rw [differentialsStalkLength_def, hstalk_len]
    have h1 := Ideal.length_localizedModule_quotient_eq_one I
    change (Module.length (Localization.AtPrime I)
      (LocalizedModule I.primeCompl (ℚ[X] ⧸ I))).toNat = 1
    rw [h1]
    rfl
  have hR : ramificationDivisor π hgen =
      WeilDivisor.ofPoint (SchemeWeilDivisor.originCodimOneSpecPoly ℚ) := by
    refine WeilDivisor.ext fun x ↦ ?_
    rw [coeff_ramificationDivisor]
    by_cases hx : x = SchemeWeilDivisor.originCodimOneSpecPoly ℚ
    · subst hx
      rw [hlen_orig, WeilDivisor.coeff_ofPoint_self]
      rfl
    · have : Subsingleton (π.differentials.presheaf.stalk x.1) :=
        hzero_of_ne x.1 (fun h ↦ hx (Subtype.ext h))
      rw [WeilDivisor.coeff_ofPoint_of_ne hx, differentialsStalkLength_eq_zero_of_subsingleton,
        Nat.cast_zero]
  have hRtame : tameRamificationDivisor π hgen =
      WeilDivisor.ofPoint (SchemeWeilDivisor.originCodimOneSpecPoly ℚ) := by
    refine WeilDivisor.ext fun x ↦ ?_
    rw [coeff_tameRamificationDivisor_of_coheight_eq_one π hgen
      (SchemeWeilDivisor.coheight_map_eq_one ℚ π x.1 x.2)]
    by_cases hx : x = SchemeWeilDivisor.originCodimOneSpecPoly ℚ
    · subst hx
      rw [SchemeWeilDivisor.ramificationIdxAt_specPolySq_origin ℚ, WeilDivisor.coeff_ofPoint_self]
      rfl
    · have hnot : x.1 ∉ π.differentialSupport := fun h ↦
        not_nontrivial_iff_subsingleton.mpr (hzero_of_ne x.1 (fun e ↦ hx (Subtype.ext e)))
          (π.mem_differentialSupport_iff.mp h)
      rw [WeilDivisor.coeff_ofPoint_of_ne hx,
        ramificationIdxAt_eq_one_of_notMem_differentialSupport π hnot]
      rfl
  have hB : branchDivisor π hgen (SchemeWeilDivisor.coheight_map_eq_one ℚ π) =
      WeilDivisor.ofPoint (SchemeWeilDivisor.originCodimOneSpecPoly ℚ) := by
    rw [branchDivisor_eq_pushforward, hR, SchemeWeilDivisor.pushforward_ofPoint,
      SchemeWeilDivisor.residueDegree_specPolySq_origin ℚ, Nat.cast_one, one_smul]
    congr 1
    apply Subtype.ext
    have hmem : SchemeWeilDivisor.originCodimOneSpecPoly ℚ ∈
        SchemeWeilDivisor.codimOneFiber π (SchemeWeilDivisor.originCodimOneSpecPoly ℚ) := by
      rw [SchemeWeilDivisor.codimOneFiber_specPolySq_origin]
      exact Set.mem_singleton _
    exact hmem
  have hBtame : tameBranchDivisor π hgen (SchemeWeilDivisor.coheight_map_eq_one ℚ π) =
      WeilDivisor.ofPoint (SchemeWeilDivisor.originCodimOneSpecPoly ℚ) :=
    calc tameBranchDivisor π hgen (SchemeWeilDivisor.coheight_map_eq_one ℚ π)
      _ = SchemeWeilDivisor.pushforward π _ (tameRamificationDivisor π hgen) :=
          tameBranchDivisor_eq_pushforward _ _ _
      _ = SchemeWeilDivisor.pushforward π _ (ramificationDivisor π hgen) := by rw [hRtame, hR]
      _ = branchDivisor π hgen (SchemeWeilDivisor.coheight_map_eq_one ℚ π) :=
          (branchDivisor_eq_pushforward _ _ _).symm
      _ = WeilDivisor.ofPoint (SchemeWeilDivisor.originCodimOneSpecPoly ℚ) := hB
  exact ⟨hdeg, hnotBir, hnotBirRat, hisoStein, hgen, hlen_orig, hR, hRtame, hB, hBtame⟩

end Examples

end PaperLib.AlgebraicGeometry.Divisor
