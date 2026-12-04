module

public import PaperLib.AlgebraicGeometry.Birational.Indeterminacy
public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic

import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Comparison
import PaperLib.AlgebraicGeometry.Geometrically.ClosureReduction
import PaperLib.AlgebraicGeometry.Geometrically.Reduced
import PaperLib.RingTheory.RegularLocalRing.UniqueFactorization
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import TauCeti.AlgebraicGeometry.AffineScheme
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.AlgebraicGeometry.Scheme.StalkSpecializes
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Weil's Extension Theorem for Rational Maps into Abelian Varieties

This module proves **Weil's rational map extension theorem** into abelian varieties: over an
algebraically closed field `Ω`, every `Ω`-rational map from a smooth integral scheme `V` into an
abelian variety `B` is defined everywhere (`f.domain = ⊤`, equivalently `f.indeterminacyLocus = ∅`)
and therefore extends uniquely to an `Ω`-morphism `V ⟶ B.toScheme`. In particular, every
`Ω`-morphism `Spec K(A) ⟶ B.toScheme` from the function field of an abelian variety `A` into `B`
extends uniquely to a scheme `Ω`-morphism `A.toScheme ⟶ B.toScheme`.

## Main declarations

* `TauCeti.AlgebraicGeometry.AbelianVariety.domain_eq_top_of_smooth_into_abelianVariety`:
  every `Ω`-rational map `f : V ⤏ B.toScheme` from a smooth integral `Ω`-scheme `V` into an
  abelian variety `B` over an algebraically closed field `Ω` satisfies `f.domain = ⊤`.
* `TauCeti.AlgebraicGeometry.AbelianVariety`:
  `indeterminacyLocus_eq_empty_of_smooth_into_abelianVariety` — equivalently,
  `f.indeterminacyLocus = ∅`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.existsUnique_hom_of_smooth_into_abelianVariety`:
  unique extension of `f : V ⤏ B.toScheme` to a global `Ω`-morphism `V ⟶ B.toScheme`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.existsUnique_schemeHom_of_fromFunctionField`:
  unique extension of any `Ω`-morphism `Spec K(A) ⟶ B.toScheme` from the generic point of `A` to a
  global `Ω`-morphism `A.toScheme ⟶ B.toScheme`.

## Source correspondence

* A. Weil, *Variétés abéliennes et courbes algébriques*, Hermann, 1948, §II, Theorem 6.
* D. Mumford, *Abelian Varieties*, Tata Inst. Fund. Res. Studies in Math. 5, 1970, Chapter II, §4.
* J. S. Milne, *Abelian Varieties*, in *Arithmetic Geometry*, Springer, 1986, Theorem 3.1.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open TopologicalSpace Opposite Order IsLocalRing
open scoped MonObj GrpObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

section AlgebraicHelpers

/-- In a unique factorization domain `R` with fraction field `K`, if a ring homomorphism
`θ : A →+* K` satisfies `IsUnit (IsFractionRing.den R (θ a) : R)` for every `a : A`, then `θ`
lifts through `algebraMap R K` to a ring homomorphism `A →+* R`. -/
private lemma exists_ringHom_comp_algebraMap_eq {A R K : Type*} [CommRing A] [CommRing R]
    [IsDomain R] [UniqueFactorizationMonoid R] [Field K] [Algebra R K] [IsFractionRing R K]
    (θ : A →+* K) (hden : ∀ a : A, IsUnit (IsFractionRing.den R (θ a) : R)) :
    ∃ ψ : A →+* R, (algebraMap R K).comp ψ = θ := by
  have hint : ∀ a : A, ∃ r : R, algebraMap R K r = θ a := fun a ↦
    (IsFractionRing.isUnit_den_iff (θ a)).mp (hden a)
  let g : A → R := fun a ↦ (hint a).choose
  have hg : ∀ a : A, algebraMap R K (g a) = θ a := fun a ↦ (hint a).choose_spec
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  refine ⟨{
    toFun := g
    map_one' := hinj (by rw [hg 1, map_one, map_one])
    map_mul' := fun a b ↦ hinj (by rw [hg (a * b), map_mul, map_mul, hg a, hg b])
    map_zero' := hinj (by rw [hg 0, map_zero, map_zero])
    map_add' := fun a b ↦ hinj (by rw [hg (a + b), map_add, map_add, hg a, hg b])
  }, RingHom.ext hg⟩

/-- Given a local UFD `R_V` whose maximal ideal is nonzero, for any non-unit `c : R_V` there exists
a prime element `π : R_V` dividing `c` (so `c ∈ Ideal.span {π}`). -/
private lemma exists_prime_mem_span_of_not_isUnit {R_V : Type*} [CommRing R_V]
    [IsLocalRing R_V] [UniqueFactorizationMonoid R_V] (hmax : maximalIdeal R_V ≠ ⊥)
    {c : R_V} (hc : ¬ IsUnit c) :
    ∃ π : R_V, Prime π ∧ c ∈ Ideal.span {π} := by
  by_cases hc0 : c = 0
  · obtain ⟨z, hz_mem, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hmax
    have hz_nu : ¬ IsUnit z := (mem_maximalIdeal _).mp hz_mem
    obtain ⟨π, hπ_irr, -⟩ := WfDvdMonoid.exists_irreducible_factor hz_nu hz0
    exact ⟨π, UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr, hc0 ▸ Submodule.zero_mem _⟩
  · obtain ⟨π, hπ_irr, hπ_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hc hc0
    exact ⟨π, UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr,
      Ideal.mem_span_singleton.mpr hπ_dvd⟩

/-- If `S` is the localization of a unique factorization domain `R` at a prime ideal `𝔮` inside a
common fraction field `K`, and `a, b : R` (`b ≠ 0`) are relatively prime in `R` such that
`algebraMap R K a / algebraMap R K b` lies in the image of `algebraMap S K`, then `algebraMap R S b`
is a unit in `S`. -/
private lemma isUnit_of_isRelPrime_of_div_mem_range {R S K : Type*} [CommRing R]
    [UniqueFactorizationMonoid R] [CommRing S] [Field K] [Algebra R S]
    [Algebra R K] [Algebra S K] [IsScalarTower R S K] (𝔮 : Ideal R) [𝔮.IsPrime]
    [IsLocalization.AtPrime S 𝔮] [IsFractionRing R K] {a b : R} (hb0 : b ≠ 0)
    (hrel : IsRelPrime a b)
    (hmem : ∃ u : S, algebraMap S K u = algebraMap R K a / algebraMap R K b) :
    IsUnit (algebraMap R S b) := by
  obtain ⟨u, hu⟩ := hmem
  obtain ⟨⟨r, s, hs⟩, hrs⟩ := IsLocalization.surj 𝔮.primeCompl u
  have hbK : algebraMap R K b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hb0
  have heqK : algebraMap R K (a * s) = algebraMap R K (r * b) := by
    have hu' : algebraMap S K (u * algebraMap R S s) = algebraMap S K (algebraMap R S r) :=
      congrArg (algebraMap S K) hrs
    rw [map_mul, ← IsScalarTower.algebraMap_apply R S K s,
      ← IsScalarTower.algebraMap_apply R S K r, hu, div_mul_eq_mul_div, div_eq_iff hbK] at hu'
    simpa only [map_mul] using hu'
  have heqR : a * s = r * b := IsFractionRing.injective R K heqK
  have hdvd : b ∣ s := hrel.symm.dvd_of_dvd_mul_left ⟨r, by rw [heqR, mul_comm]⟩
  have hb_compl : b ∈ 𝔮.primeCompl := fun hb𝔮 ↦ hs (𝔮.mem_of_dvd hdvd hb𝔮)
  exact (IsLocalization.AtPrime.isUnit_to_map_iff S 𝔮 b).mpr hb_compl

end AlgebraicHelpers

section SchemeHelpers

/-- If `x` is a point of an integral scheme `V` and `x ≠ genericPoint V`, then the maximal ideal
of the stalk `𝒪_{V, x}` is nonzero. -/
private lemma maximalIdeal_stalk_ne_bot_of_ne_genericPoint {V : Scheme.{u}} [IsIntegral V]
    {x : V} (hne : x ≠ genericPoint V) :
    maximalIdeal (V.presheaf.stalk x) ≠ ⊥ := by
  intro hbot
  have hgen : genericPoint V ⤳ x := genericPoint_specializes x
  have hcomap : (maximalIdeal (V.presheaf.stalk (genericPoint V))).comap
      (V.presheaf.stalkSpecializes hgen).hom = maximalIdeal (V.presheaf.stalk x) := by
    apply le_antisymm
    · intro r hr
      by_contra hnu
      have hunit : IsUnit r := notMem_maximalIdeal.mp hnu
      exact ((mem_maximalIdeal _).mp hr) (hunit.map (V.presheaf.stalkSpecializes hgen).hom)
    · rw [hbot]
      exact bot_le
  exact hne ((TauCeti.AlgebraicGeometry.Scheme.comap_stalkSpecializes_maximalIdeal_eq_iff hgen).mp
    hcomap).symm

/-- Every smooth scheme `V` over a field `Ω` has factorial stalks. -/
private lemma uniqueFactorizationMonoid_stalk_of_smooth_field {Ω : Type u} [Field Ω]
    {V : Scheme.{u}} (π : V ⟶ Spec (.of Ω)) [Smooth π] (x : V) :
    UniqueFactorizationMonoid (V.presheaf.stalk x) := by
  have : IsRegularLocalRing (V.presheaf.stalk x) :=
    TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth π x
  exact IsRegularLocalRing.uniqueFactorizationMonoid (V.presheaf.stalk x)

private lemma exists_hom_comp_stalkSpecializes_eq {A : CommRingCat.{u}} {W : Scheme.{u}}
    [IsIntegral W] {q : W} [UniqueFactorizationMonoid (W.presheaf.stalk q)]
    (θ : A ⟶ W.functionField)
    (hden : ∀ a : A, IsUnit (IsFractionRing.den (W.presheaf.stalk q) (θ.hom a) :
      W.presheaf.stalk q)) :
    ∃ ψ : A ⟶ W.presheaf.stalk q,
      ψ ≫ W.presheaf.stalkSpecializes (genericPoint_specializes q) = θ := by
  obtain ⟨ψ_ring, hψ_ring⟩ := exists_ringHom_comp_algebraMap_eq θ.hom hden
  refine ⟨CommRingCat.ofHom ψ_ring, ?_⟩
  ext a
  change (W.presheaf.stalkSpecializes (genericPoint_specializes q)).hom (ψ_ring a) = θ.hom a
  exact DFunLike.congr_fun hψ_ring a

/-- Given an integral `S₀`-scheme `W`, an `S₀`-scheme `Y` locally of finite type over an affine
base `S₀`, a rational map `F : W ⤏ Y` over `S₀`, an affine open `W₀` of `Y`, and a point `q : W`
such that the induced ring morphism `Γ(Y, W₀) ⟶ K(W)` lifts to `Γ(Y, W₀) ⟶ 𝒪_{W, q}`, the point
`q` belongs to `F.domain`. -/
private lemma mem_domain_of_exists_ringHom_stalk {S₀ W Y : Scheme.{u}} [IsAffine S₀]
    [Scheme.Over W S₀] [Scheme.Over Y S₀] [IsIntegral W] [LocallyOfFiniteType (Y ↘ S₀)]
    (F : W ⤏ Y) [F.IsOver (W ↘ S₀) (Y ↘ S₀)] {W₀ : Y.Opens} (hW₀ : IsAffineOpen W₀) {q : W}
    (θ : Γ(Y, W₀) ⟶ W.functionField)
    (hθ : Spec.map θ ≫ hW₀.fromSpec = F.fromFunctionField)
    (ψ : Γ(Y, W₀) ⟶ W.presheaf.stalk q)
    (hψ : ψ ≫ W.presheaf.stalkSpecializes (genericPoint_specializes q) = θ) :
    q ∈ F.domain := by
  let l : Spec (W.presheaf.stalk q) ⟶ Y := Spec.map ψ ≫ hW₀.fromSpec
  have hl_ff : Spec.map (W.presheaf.stalkSpecializes (genericPoint_specializes q)) ≫ l =
      F.fromFunctionField := by
    rw [← Category.assoc, ← Spec.map_comp, hψ, hθ]
  have hF_ff_over : F.fromFunctionField ≫ (Y ↘ S₀) =
      W.fromSpecStalk (genericPoint W) ≫ (W ↘ S₀) := by
    obtain ⟨g₀, hg₀, rfl⟩ := F.exists_partialMap_over (W ↘ S₀) (Y ↘ S₀)
    rw [Scheme.RationalMap.fromFunctionField_toRationalMap, Scheme.PartialMap.fromFunctionField,
      Scheme.PartialMap.fromSpecStalkOfMem, Category.assoc, g₀.over (W ↘ S₀) (Y ↘ S₀),
      Scheme.Opens.fromSpecStalkOfMem_ι_assoc]
  have hdom_gen :
      IsDominant (Spec.map (W.presheaf.stalkSpecializes (genericPoint_specializes q))) :=
    ⟨RingHom.denseRange_comap_of_injective _
      (TauCeti.AlgebraicGeometry.Scheme.stalkSpecializes_injective (genericPoint_specializes q))⟩
  have hl_over : l ≫ (Y ↘ S₀) = W.fromSpecStalk q ≫ (W ↘ S₀) := by
    refine ext_of_isDominant (Spec.map (W.presheaf.stalkSpecializes (genericPoint_specializes q)))
      ?_
    rw [← Category.assoc, hl_ff, hF_ff_over,
      ← Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc (genericPoint_specializes q)]
  let g_part := Scheme.PartialMap.ofFromSpecStalk (W ↘ S₀) (Y ↘ S₀) l hl_over
  refine Scheme.RationalMap.mem_domain.mpr
    ⟨g_part, Scheme.PartialMap.mem_domain_ofFromSpecStalk _ _ _ _, ?_⟩
  refine Scheme.RationalMap.eq_of_fromFunctionField_eq _ _ ?_
  rw [Scheme.RationalMap.fromFunctionField_toRationalMap, ← hl_ff,
    ← Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk (W ↘ S₀) (Y ↘ S₀) l hl_over,
    ← g_part.SpecMap_stalkSpecializes_fromSpecStalkOfMem]

private lemma fromSpecStalkOfMem_closedPoint {W Y : Scheme.{u}} (F : W.PartialMap Y)
    {w : W} (hw : w ∈ F.domain) :
    F.fromSpecStalkOfMem hw (closedPoint (W.presheaf.stalk w) : Spec (W.presheaf.stalk w)) =
      F.hom ⟨w, hw⟩ := by
  let c : Spec (W.presheaf.stalk w) := closedPoint (W.presheaf.stalk w)
  change (F.domain.fromSpecStalkOfMem w hw ≫ F.hom) c = F.hom ⟨w, hw⟩
  rw [Scheme.Hom.comp_apply]
  congr 1
  apply Subtype.ext
  change (F.domain.fromSpecStalkOfMem w hw ≫ F.domain.ι) c = w
  rw [Scheme.Opens.fromSpecStalkOfMem_ι]
  exact Scheme.fromSpecStalk_closedPoint

private lemma range_fromSpecStalkOfMem_subset {W Y : Scheme.{u}} (F : W.PartialMap Y)
    {W₀ : Y.Opens} {w : W} (hw : w ∈ F.domain) (hwW₀ : F.hom ⟨w, hw⟩ ∈ W₀) :
    Set.range (F.fromSpecStalkOfMem hw) ⊆ (W₀ : Set Y) := by
  rintro _ ⟨pt, rfl⟩
  let c : Spec (W.presheaf.stalk w) := closedPoint (W.presheaf.stalk w)
  have hspec : pt ⤳ c := IsLocalRing.specializes_closedPoint pt
  have himg : F.fromSpecStalkOfMem hw pt ⤳ F.hom ⟨w, hw⟩ :=
    (hspec.map (F.fromSpecStalkOfMem hw).continuous).trans
      (specializes_of_eq (fromSpecStalkOfMem_closedPoint F hw))
  exact himg.mem_open W₀.isOpen hwW₀

/-- Given a morphism `δ : V ⟶ W` of locally Noetherian integral `S₀`-schemes with factorial stalks,
a point `x₀ : V` (`x₀ ≠ genericPoint V`), an affine base `S₀`, a partial map `F : W.PartialMap Y`
over `S₀` into a locally finite-type `S₀`-scheme `Y`, and an affine open `W₀ : Y.Opens` such that:
1. `(F.hom ⁻¹ᵁ W₀ : Set F.domain)` is nonempty,
2. every point `η : V` of specialization coheight `1` specializing to `x₀` satisfies
   `∃ hη : δ η ∈ F.domain, F.hom ⟨δ η, hη⟩ ∈ W₀`,
the point `δ x₀` belongs to `F.toRationalMap.domain`. -/
private lemma map_mem_domain_of_coheight_one_mem {S₀ V W Y : Scheme.{u}} [IsAffine S₀]
    [Scheme.Over W S₀] [Scheme.Over Y S₀] [IsIntegral V] [IsLocallyNoetherian V]
    [IsIntegral W] [LocallyOfFiniteType (Y ↘ S₀)]
    (δ : V ⟶ W) {x₀ : V} (hx₀ : x₀ ≠ genericPoint V)
    [UniqueFactorizationMonoid (V.presheaf.stalk x₀)]
    [UniqueFactorizationMonoid (W.presheaf.stalk (δ x₀))]
    (F : W.PartialMap Y) [F.IsOver (W ↘ S₀) (Y ↘ S₀)] {W₀ : Y.Opens} (hW₀ : IsAffineOpen W₀)
    (hne : ∃ z : F.domain, F.hom z ∈ W₀)
    (hcodim : ∀ {η_pt : V}, Order.coheight η_pt = 1 → η_pt ⤳ x₀ →
      ∃ hη : δ η_pt ∈ F.domain, F.hom ⟨δ η_pt, hη⟩ ∈ W₀) :
    δ x₀ ∈ F.toRationalMap.domain := by
  let U_W₀ : W.Opens := F.domain.ι ''ᵁ (F.hom ⁻¹ᵁ W₀)
  obtain ⟨z₀, hz₀_W₀⟩ := hne
  have hUW₀_ne : (U_W₀ : Set W).Nonempty := ⟨z₀.1, z₀, hz₀_W₀, rfl⟩
  have hgenW_UW₀ : genericPoint W ∈ U_W₀ :=
    (genericPoint_specializes hUW₀_ne.choose).mem_open U_W₀.isOpen hUW₀_ne.choose_spec
  obtain ⟨⟨η_u, hη_dom⟩, hη_W₀, hη_eq⟩ := hgenW_UW₀
  have hη_eq' : η_u = genericPoint W := hη_eq
  subst hη_eq'
  have hrange_ff : Set.range F.toRationalMap.fromFunctionField ⊆ (W₀ : Set Y) := by
    rw [Scheme.RationalMap.fromFunctionField_toRationalMap]
    exact range_fromSpecStalkOfMem_subset F _ hη_W₀
  obtain ⟨θ, hθ⟩ := hW₀.exists_SpecMap_comp_fromSpec_eq F.toRationalMap.fromFunctionField hrange_ff
  let R := W.presheaf.stalk (δ x₀)
  let R_V := V.presheaf.stalk x₀
  let δ_stalk : R →+* R_V := (δ.stalkMap x₀).hom
  have hden_unit : ∀ s : Γ(Y, W₀), IsUnit (IsFractionRing.den R (θ.hom s) : R) := by
    intro s
    by_contra hnot_unit
    let a : R := IsFractionRing.num R (θ.hom s)
    let b : R := (IsFractionRing.den R (θ.hom s) : R)
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero (IsFractionRing.den R (θ.hom s)).2
    have hrel : IsRelPrime a b := IsFractionRing.num_den_reduced R (θ.hom s)
    have hdiv : algebraMap R W.functionField a / algebraMap R W.functionField b = θ.hom s :=
      IsFractionRing.mk'_num_den' R (θ.hom s)
    have hδ_not_unit : ¬ IsUnit (δ_stalk b) := fun hu ↦ hnot_unit ((isUnit_map_iff δ_stalk b).mp hu)
    have hmax_ne : maximalIdeal R_V ≠ ⊥ := maximalIdeal_stalk_ne_bot_of_ne_genericPoint hx₀
    obtain ⟨π, hπ_prime, hδb_mem⟩ := exists_prime_mem_span_of_not_isUnit hmax_ne hδ_not_unit
    obtain ⟨η₁, hη₁_coh, hη₁_spec, hη₁_comap⟩ :=
      TauCeti.AlgebraicGeometry.Scheme.exists_comap_stalkSpecializes_maximalIdeal_eq_span_singleton
        hπ_prime
    have hδb_max : (V.presheaf.stalkSpecializes hη₁_spec).hom (δ_stalk b) ∈
        maximalIdeal (V.presheaf.stalk η₁) := by
      change δ_stalk b ∈ (maximalIdeal (V.presheaf.stalk η₁)).comap
        (V.presheaf.stalkSpecializes hη₁_spec).hom
      rw [hη₁_comap]
      exact hδb_mem
    obtain ⟨hq₁_dom, hq₁_W₀⟩ := hcodim hη₁_coh hη₁_spec
    have hq₁_spec : δ η₁ ⤳ δ x₀ := hη₁_spec.map δ.continuous
    have hrange_q₁ : Set.range (F.fromSpecStalkOfMem hq₁_dom) ⊆ (W₀ : Set Y) :=
      range_fromSpecStalkOfMem_subset F hq₁_dom hq₁_W₀
    obtain ⟨θ₁, hθ₁⟩ := hW₀.exists_SpecMap_comp_fromSpec_eq (F.fromSpecStalkOfMem hq₁_dom) hrange_q₁
    have hθ₁_comp : θ₁ ≫ W.presheaf.stalkSpecializes (genericPoint_specializes (δ η₁)) = θ := by
      apply Spec.map_injective
      apply (cancel_mono hW₀.fromSpec).mp
      rw [Spec.map_comp_assoc, hθ₁, hθ]
      exact F.SpecMap_stalkSpecializes_fromSpecStalkOfMem hq₁_dom
    have hmem_img : ∃ u : W.presheaf.stalk (δ η₁),
        algebraMap (W.presheaf.stalk (δ η₁)) W.functionField u =
          algebraMap R W.functionField a / algebraMap R W.functionField b := by
      refine ⟨θ₁.hom s, ?_⟩
      rw [hdiv, ← hθ₁_comp]
      rfl
    let _ : Algebra R (W.presheaf.stalk (δ η₁)) :=
      (W.presheaf.stalkSpecializes hq₁_spec).hom.toAlgebra
    have : IsScalarTower R (W.presheaf.stalk (δ η₁)) W.functionField :=
      .of_algebraMap_eq fun r ↦
        (TauCeti.AlgebraicGeometry.Scheme.algebraMap_stalkSpecializes hq₁_spec r).symm
    set 𝔮 : Ideal R :=
      (maximalIdeal (W.presheaf.stalk (δ η₁))).comap (W.presheaf.stalkSpecializes hq₁_spec).hom
    have : IsLocalization.AtPrime (W.presheaf.stalk (δ η₁)) 𝔮 :=
      TauCeti.AlgebraicGeometry.Scheme.isLocalization_stalkSpecializes hq₁_spec
    have hb_unit_q₁ : IsUnit ((W.presheaf.stalkSpecializes hq₁_spec).hom b) :=
      isUnit_of_isRelPrime_of_div_mem_range 𝔮 hb0 hrel hmem_img
    have hb_unit_η₁ : IsUnit ((δ.stalkMap η₁).hom
        ((W.presheaf.stalkSpecializes hq₁_spec).hom b)) :=
      hb_unit_q₁.map (δ.stalkMap η₁).hom
    rw [δ.stalkSpecializes_stalkMap_apply η₁ x₀ hη₁_spec b] at hb_unit_η₁
    exact ((mem_maximalIdeal _).mp hδb_max) hb_unit_η₁
  obtain ⟨ψ, hψ⟩ := exists_hom_comp_stalkSpecializes_eq θ hden_unit
  exact mem_domain_of_exists_ringHom_stalk (S₀ := S₀) F.toRationalMap hW₀ θ hθ ψ hψ

end SchemeHelpers

section WeilExtension

section DifferenceAndTranslation

variable {Ω : Type u} [Field Ω] {V Y : Scheme.{u}} (πV : V ⟶ Spec (.of Ω))

/-- Domain open `(pr₁ ⁻¹ᵁ p.domain) ⊓ (pr₂ ⁻¹ᵁ p.domain)` of the difference partial map on
`V ×_{Spec Ω} V`. -/
private noncomputable def differenceDomain (p : V.PartialMap Y) : (pullback πV πV).Opens :=
  (pullback.fst πV πV ⁻¹ᵁ p.domain) ⊓ (pullback.snd πV πV ⁻¹ᵁ p.domain)

private lemma differenceDomain_dense [IrreducibleSpace V] [IsIntegral (pullback πV πV)]
    (p : V.PartialMap Y) : Dense (SetLike.coe (differenceDomain πV p)) := by
  have hgenV : genericPoint V ∈ p.domain :=
    (genericPoint_specializes _).mem_open p.domain.isOpen p.dense_domain.nonempty.choose_spec
  refine (differenceDomain πV p).isOpen.dense ⟨pullback.lift (𝟙 V) (𝟙 V) rfl (genericPoint V), ?_⟩
  change pullback.fst πV πV (pullback.lift (𝟙 V) (𝟙 V) rfl _) ∈ p.domain ∧
    pullback.snd πV πV (pullback.lift (𝟙 V) (𝟙 V) rfl _) ∈ p.domain
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.lift_fst, pullback.lift_snd]
  exact ⟨hgenV, hgenV⟩

private noncomputable def differenceFstLift (p : V.PartialMap Y) :
    (differenceDomain πV p).toScheme ⟶ p.domain.toScheme :=
  IsOpenImmersion.lift p.domain.ι ((differenceDomain πV p).ι ≫ pullback.fst πV πV)
    (by rintro _ ⟨z, rfl⟩; rw [Scheme.Opens.range_ι]; exact z.2.1)

@[reassoc]
private lemma differenceFstLift_ι (p : V.PartialMap Y) :
    differenceFstLift πV p ≫ p.domain.ι = (differenceDomain πV p).ι ≫ pullback.fst πV πV :=
  IsOpenImmersion.lift_fac _ _ _

private noncomputable def differenceSndLift (p : V.PartialMap Y) :
    (differenceDomain πV p).toScheme ⟶ p.domain.toScheme :=
  IsOpenImmersion.lift p.domain.ι ((differenceDomain πV p).ι ≫ pullback.snd πV πV)
    (by rintro _ ⟨z, rfl⟩; rw [Scheme.Opens.range_ι]; exact z.2.2)

@[reassoc]
private lemma differenceSndLift_ι (p : V.PartialMap Y) :
    differenceSndLift πV p ≫ p.domain.ι = (differenceDomain πV p).ι ≫ pullback.snd πV πV :=
  IsOpenImmersion.lift_fac _ _ _

private noncomputable def differenceFstOver (B : AbelianVariety Ω) (p : V.PartialMap B.toScheme)
    (hp : p.hom ≫ B.toOver.hom = p.domain.ι ≫ πV) :
    Over.mk ((differenceDomain πV p).ι ≫ pullback.fst πV πV ≫ πV) ⟶ B.toOver :=
  Over.homMk (differenceFstLift πV p ≫ p.hom)
    (by dsimp only [Over.mk_hom]; rw [Category.assoc, hp, differenceFstLift_ι_assoc])

private noncomputable def differenceSndOver (B : AbelianVariety Ω) (p : V.PartialMap B.toScheme)
    (hp : p.hom ≫ B.toOver.hom = p.domain.ι ≫ πV) :
    Over.mk ((differenceDomain πV p).ι ≫ pullback.fst πV πV ≫ πV) ⟶ B.toOver :=
  Over.homMk (differenceSndLift πV p ≫ p.hom) (by
    dsimp only [Over.mk_hom]
    rw [Category.assoc, hp, differenceSndLift_ι_assoc, pullback.condition])

/-- Pointwise difference `(x, y) ↦ p(x) * p(y)⁻¹` as a morphism in `Over (Spec (.of Ω))`. -/
private noncomputable def differenceOverHom (B : AbelianVariety Ω) (p : V.PartialMap B.toScheme)
    (hp : p.hom ≫ B.toOver.hom = p.domain.ι ≫ πV) :
    Over.mk ((differenceDomain πV p).ι ≫ pullback.fst πV πV ≫ πV) ⟶ B.toOver :=
  differenceFstOver πV B p hp * (differenceSndOver πV B p hp)⁻¹

/-- Given a partial map `p : V.PartialMap B.toScheme` over `Spec (.of Ω)` into an abelian variety
`B`, construct the difference partial map `(x, y) ↦ p(x) * p(y)⁻¹` on `differenceDomain πV p`. -/
private noncomputable def differencePartialMap [IrreducibleSpace V] [IsIntegral (pullback πV πV)]
    (B : AbelianVariety Ω) (p : V.PartialMap B.toScheme)
    (hp : p.hom ≫ B.toOver.hom = p.domain.ι ≫ πV) :
    (pullback πV πV).PartialMap B.toScheme :=
  ⟨differenceDomain πV p, differenceDomain_dense πV p, (differenceOverHom πV B p hp).left⟩

private lemma differencePartialMap_hom_over [IrreducibleSpace V] [IsIntegral (pullback πV πV)]
    (B : AbelianVariety Ω) (p : V.PartialMap B.toScheme)
    (hp : p.hom ≫ B.toOver.hom = p.domain.ι ≫ πV) :
    (differencePartialMap πV B p hp).hom ≫ B.toOver.hom =
      (differencePartialMap πV B p hp).domain.ι ≫ pullback.fst πV πV ≫ πV :=
  Over.w (differenceOverHom πV B p hp)

private lemma diagonal_mem_differenceDomain (p : V.PartialMap Y) {y : V} (hy : y ∈ p.domain) :
    pullback.lift (𝟙 V) (𝟙 V) rfl y ∈ differenceDomain πV p := by
  change pullback.fst πV πV (pullback.lift (𝟙 V) (𝟙 V) rfl y) ∈ p.domain ∧
    pullback.snd πV πV (pullback.lift (𝟙 V) (𝟙 V) rfl y) ∈ p.domain
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.lift_fst, pullback.lift_snd]
  exact ⟨hy, hy⟩

private lemma diagonal_mem_differencePartialMap_domain [IrreducibleSpace V]
    [IsIntegral (pullback πV πV)] (B : AbelianVariety Ω) (p : V.PartialMap B.toScheme)
    (hp : p.hom ≫ B.toOver.hom = p.domain.ι ≫ πV) {y : V} (hy : y ∈ p.domain) :
    pullback.lift (𝟙 V) (𝟙 V) rfl y ∈ (differencePartialMap πV B p hp).domain :=
  diagonal_mem_differenceDomain πV p hy

private noncomputable def diagonalDifferenceLift (p : V.PartialMap Y) :
    p.domain.toScheme ⟶ (differenceDomain πV p).toScheme :=
  IsOpenImmersion.lift (differenceDomain πV p).ι (p.domain.ι ≫ pullback.lift (𝟙 V) (𝟙 V) rfl)
    (by rintro _ ⟨z, rfl⟩; rw [Scheme.Opens.range_ι]; exact diagonal_mem_differenceDomain πV p z.2)

@[reassoc]
private lemma diagonalDifferenceLift_ι (p : V.PartialMap Y) :
    diagonalDifferenceLift πV p ≫ (differenceDomain πV p).ι =
      p.domain.ι ≫ pullback.lift (𝟙 V) (𝟙 V) rfl :=
  IsOpenImmersion.lift_fac _ _ _

private lemma differencePartialMap_apply_diagonal [IrreducibleSpace V]
    [IsIntegral (pullback πV πV)] (B : AbelianVariety Ω) (p : V.PartialMap B.toScheme)
    (hp : p.hom ≫ B.toOver.hom = p.domain.ι ≫ πV) {y : V} (hy : y ∈ p.domain) :
    (differencePartialMap πV B p hp).hom
      ⟨pullback.lift (𝟙 V) (𝟙 V) rfl y,
        diagonal_mem_differencePartialMap_domain πV B p hp hy⟩ =
      B.zeroPoint := by
  have hΔU_over : diagonalDifferenceLift πV p ≫
      (differenceDomain πV p).ι ≫ pullback.fst πV πV ≫ πV = p.domain.ι ≫ πV := by
    rw [diagonalDifferenceLift_ι_assoc,
      ← Category.assoc (pullback.lift (𝟙 V) (𝟙 V) rfl), pullback.lift_fst, Category.id_comp]
  let δ_over : Over.mk (p.domain.ι ≫ πV) ⟶
      Over.mk ((differenceDomain πV p).ι ≫ pullback.fst πV πV ≫ πV) :=
    Over.homMk (diagonalDifferenceLift πV p) hΔU_over
  have h1 : δ_over ≫ differenceFstOver πV B p hp = Over.homMk p.hom hp := by
    ext1
    change diagonalDifferenceLift πV p ≫ differenceFstLift πV p ≫ p.hom = p.hom
    have hfac : diagonalDifferenceLift πV p ≫ differenceFstLift πV p = 𝟙 p.domain.toScheme := by
      apply (cancel_mono p.domain.ι).mp
      rw [Category.assoc, differenceFstLift_ι, diagonalDifferenceLift_ι_assoc,
        pullback.lift_fst, Category.comp_id, Category.id_comp]
    rw [← Category.assoc, hfac, Category.id_comp]
  have h2 : δ_over ≫ differenceSndOver πV B p hp = Over.homMk p.hom hp := by
    ext1
    change diagonalDifferenceLift πV p ≫ differenceSndLift πV p ≫ p.hom = p.hom
    have hfac : diagonalDifferenceLift πV p ≫ differenceSndLift πV p = 𝟙 p.domain.toScheme := by
      apply (cancel_mono p.domain.ι).mp
      rw [Category.assoc, differenceSndLift_ι, diagonalDifferenceLift_ι_assoc,
        pullback.lift_snd, Category.comp_id, Category.id_comp]
    rw [← Category.assoc, hfac, Category.id_comp]
  have hcomp_over : δ_over ≫ differenceOverHom πV B p hp = 1 := by
    rw [differenceOverHom, MonObj.comp_mul, GrpObj.comp_inv, h1, h2, mul_inv_cancel]
  have hΔU_F : diagonalDifferenceLift πV p ≫ (differencePartialMap πV B p hp).hom =
      (p.domain.ι ≫ πV) ≫ B.zeroSection := by
    simpa only [δ_over, differencePartialMap, Over.comp_left, Over.homMk_left,
      CategoryTheory.Hom.one_def, Over.toUnit_left, Over.mk_hom] using
      congrArg Over.Hom.left hcomp_over
  let y_dom : p.domain.toScheme := ⟨y, hy⟩
  have hpt : diagonalDifferenceLift πV p y_dom =
      (⟨pullback.lift (𝟙 V) (𝟙 V) rfl y,
        diagonal_mem_differenceDomain πV p hy⟩ : (differenceDomain πV p).toScheme) := by
    apply Subtype.ext
    change (diagonalDifferenceLift πV p ≫ (differenceDomain πV p).ι) y_dom =
      pullback.lift (𝟙 V) (𝟙 V) rfl y
    rw [diagonalDifferenceLift_ι]
    rfl
  change (differenceOverHom πV B p hp).left
      (⟨pullback.lift (𝟙 V) (𝟙 V) rfl y,
        diagonal_mem_differenceDomain πV p hy⟩ : (differenceDomain πV p).toScheme) = B.zeroPoint
  rw [← hpt, ← Scheme.Hom.comp_apply]
  change (diagonalDifferenceLift πV p ≫ (differencePartialMap πV B p hp).hom) y_dom = B.zeroPoint
  rw [hΔU_F, Scheme.Hom.comp_apply]
  have hsub : (p.domain.ι ≫ πV) y_dom = closedPoint Ω := Subsingleton.elim _ _
  rw [hsub, ← B.zeroPoint_def]

/-- Right-section `x ↦ (x, y₁)` into `V ×_{Spec Ω} V` determined by a rational point `e₁`. -/
private noncomputable def rightSection (e₁ : Spec (.of Ω) ⟶ V) (he₁ : e₁ ≫ πV = 𝟙 (Spec (.of Ω))) :
    V ⟶ pullback πV πV :=
  pullback.lift (𝟙 V) (πV ≫ e₁) (by rw [Category.id_comp, Category.assoc, he₁, Category.comp_id])

@[reassoc (attr := simp)]
private lemma rightSection_fst (e₁ : Spec (.of Ω) ⟶ V) (he₁ : e₁ ≫ πV = 𝟙 (Spec (.of Ω))) :
    rightSection πV e₁ he₁ ≫ pullback.fst πV πV = 𝟙 V :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
private lemma rightSection_snd (e₁ : Spec (.of Ω) ⟶ V) (he₁ : e₁ ≫ πV = 𝟙 (Spec (.of Ω))) :
    rightSection πV e₁ he₁ ≫ pullback.snd πV πV = πV ≫ e₁ :=
  pullback.lift_snd _ _ _

private noncomputable def translatedDomain (G : (pullback πV πV).PartialMap Y)
    (e₁ : Spec (.of Ω) ⟶ V) (he₁ : e₁ ≫ πV = 𝟙 (Spec (.of Ω))) : V.Opens :=
  rightSection πV e₁ he₁ ⁻¹ᵁ G.domain

private noncomputable def translatedLiftG (G : (pullback πV πV).PartialMap Y)
    (e₁ : Spec (.of Ω) ⟶ V) (he₁ : e₁ ≫ πV = 𝟙 (Spec (.of Ω))) :
    (translatedDomain πV G e₁ he₁).toScheme ⟶ G.domain.toScheme :=
  IsOpenImmersion.lift G.domain.ι ((translatedDomain πV G e₁ he₁).ι ≫ rightSection πV e₁ he₁)
    (by rintro _ ⟨z, rfl⟩; rw [Scheme.Opens.range_ι]; exact z.2)

@[reassoc]
private lemma translatedLiftG_ι (G : (pullback πV πV).PartialMap Y)
    (e₁ : Spec (.of Ω) ⟶ V) (he₁ : e₁ ≫ πV = 𝟙 (Spec (.of Ω))) :
    translatedLiftG πV G e₁ he₁ ≫ G.domain.ι =
      (translatedDomain πV G e₁ he₁).ι ≫ rightSection πV e₁ he₁ :=
  IsOpenImmersion.lift_fac _ _ _

private noncomputable def translatedMainOver (B : AbelianVariety Ω)
    (G : (pullback πV πV).PartialMap B.toScheme)
    (hG_over : G.hom ≫ B.toOver.hom = G.domain.ι ≫ pullback.fst πV πV ≫ πV)
    (e₁ : Spec (.of Ω) ⟶ V) (he₁ : e₁ ≫ πV = 𝟙 (Spec (.of Ω))) :
    Over.mk ((translatedDomain πV G e₁ he₁).ι ≫ πV) ⟶ B.toOver :=
  Over.homMk (translatedLiftG πV G e₁ he₁ ≫ G.hom) (by
    dsimp only [Over.mk_hom]
    rw [Category.assoc, hG_over, translatedLiftG_ι_assoc, rightSection_fst_assoc])

private noncomputable def pointDomainLift (p : V.PartialMap Y) (e₁ : Spec (.of Ω) ⟶ V)
    (hy₁_U : e₁ (closedPoint Ω) ∈ p.domain) : Spec (.of Ω) ⟶ p.domain.toScheme :=
  IsOpenImmersion.lift p.domain.ι e₁ (by
    rintro _ ⟨z, rfl⟩
    obtain rfl : z = closedPoint Ω := Subsingleton.elim _ _
    rw [Scheme.Opens.range_ι]; exact hy₁_U)

@[reassoc]
private lemma pointDomainLift_ι (p : V.PartialMap Y) (e₁ : Spec (.of Ω) ⟶ V)
    (hy₁_U : e₁ (closedPoint Ω) ∈ p.domain) : pointDomainLift p e₁ hy₁_U ≫ p.domain.ι = e₁ :=
  IsOpenImmersion.lift_fac _ _ _

private noncomputable def translatedConstOver (B : AbelianVariety Ω) (p : V.PartialMap B.toScheme)
    (hp : p.hom ≫ B.toOver.hom = p.domain.ι ≫ πV) (U : V.Opens)
    (e₁ : Spec (.of Ω) ⟶ V) (he₁ : e₁ ≫ πV = 𝟙 (Spec (.of Ω)))
    (hy₁_U : e₁ (closedPoint Ω) ∈ p.domain) :
    Over.mk (U.ι ≫ πV) ⟶ B.toOver :=
  Over.homMk ((U.ι ≫ πV) ≫ pointDomainLift p e₁ hy₁_U ≫ p.hom) (by
    dsimp only [Over.mk_hom]
    rw [Category.assoc, Category.assoc, Category.assoc, hp, pointDomainLift_ι_assoc, he₁,
      Category.comp_id])

private noncomputable def translatedDiffLift (p : V.PartialMap Y)
    (G : (pullback πV πV).PartialMap Y) (e₁ : Spec (.of Ω) ⟶ V) (he₁ : e₁ ≫ πV = 𝟙 (Spec (.of Ω)))
    (hy₁_U : e₁ (closedPoint Ω) ∈ p.domain) :
    (translatedDomain πV G e₁ he₁ ⊓ p.domain).toScheme ⟶ (differenceDomain πV p).toScheme :=
  IsOpenImmersion.lift (differenceDomain πV p).ι
    ((translatedDomain πV G e₁ he₁ ⊓ p.domain).ι ≫ rightSection πV e₁ he₁) (by
      rintro _ ⟨z, rfl⟩; rw [Scheme.Opens.range_ι]
      change pullback.fst πV πV (rightSection πV e₁ he₁ z.1) ∈ p.domain ∧
        pullback.snd πV πV (rightSection πV e₁ he₁ z.1) ∈ p.domain
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, rightSection_fst, rightSection_snd]
      have hpt : (πV ≫ e₁) z.1 = e₁ (closedPoint Ω) := by
        rw [Scheme.Hom.comp_apply]; exact congrArg e₁ (Subsingleton.elim _ _)
      rw [hpt]; exact ⟨z.2.2, hy₁_U⟩)

@[reassoc]
private lemma translatedDiffLift_ι (p : V.PartialMap Y) (G : (pullback πV πV).PartialMap Y)
    (e₁ : Spec (.of Ω) ⟶ V) (he₁ : e₁ ≫ πV = 𝟙 (Spec (.of Ω)))
    (hy₁_U : e₁ (closedPoint Ω) ∈ p.domain) :
    translatedDiffLift πV p G e₁ he₁ hy₁_U ≫ (differenceDomain πV p).ι =
      (translatedDomain πV G e₁ he₁ ⊓ p.domain).ι ≫ rightSection πV e₁ he₁ :=
  IsOpenImmersion.lift_fac _ _ _

private noncomputable def translatedLeftOver (p : V.PartialMap Y)
    (G : (pullback πV πV).PartialMap Y) (e₁ : Spec (.of Ω) ⟶ V)
    (he₁ : e₁ ≫ πV = 𝟙 (Spec (.of Ω))) :
    Over.mk ((translatedDomain πV G e₁ he₁ ⊓ p.domain).ι ≫ πV) ⟶
      Over.mk ((translatedDomain πV G e₁ he₁).ι ≫ πV) :=
  Over.homMk (V.homOfLE inf_le_left) (by dsimp only [Over.mk_hom]; rw [Scheme.homOfLE_ι_assoc])

private noncomputable def translatedDiffOver (p : V.PartialMap Y)
    (G : (pullback πV πV).PartialMap Y) (e₁ : Spec (.of Ω) ⟶ V) (he₁ : e₁ ≫ πV = 𝟙 (Spec (.of Ω)))
    (hy₁_U : e₁ (closedPoint Ω) ∈ p.domain) :
    Over.mk ((translatedDomain πV G e₁ he₁ ⊓ p.domain).ι ≫ πV) ⟶
      Over.mk ((differenceDomain πV p).ι ≫ pullback.fst πV πV ≫ πV) :=
  Over.homMk (translatedDiffLift πV p G e₁ he₁ hy₁_U)
    (by dsimp only [Over.mk_hom]; rw [translatedDiffLift_ι_assoc, rightSection_fst_assoc])

private noncomputable def translatedRightTargetOver (B : AbelianVariety Ω)
    (p : V.PartialMap B.toScheme) (hp : p.hom ≫ B.toOver.hom = p.domain.ι ≫ πV)
    (G : (pullback πV πV).PartialMap B.toScheme)
    (e₁ : Spec (.of Ω) ⟶ V) (he₁ : e₁ ≫ πV = 𝟙 (Spec (.of Ω))) :
    Over.mk ((translatedDomain πV G e₁ he₁ ⊓ p.domain).ι ≫ πV) ⟶ B.toOver :=
  Over.homMk (V.homOfLE inf_le_right ≫ p.hom)
    (by dsimp only [Over.mk_hom]; rw [Category.assoc, hp, Scheme.homOfLE_ι_assoc])

/-- Given a partial map `G` extending `differencePartialMap πV B p hp` and a rational point
`e₁ : Spec (.of Ω) ⟶ V` landing in `p.domain` such that `rightSection πV e₁ he₁ x₀ ∈ G.domain`,
right-multiplying `G ∘ rightSection πV e₁ he₁` by `p(y₁)` produces a partial map defined at `x₀`
that is equivalent to `p`. -/
private lemma exists_partialMap_equiv_of_translate_mem [IrreducibleSpace V]
    [IsIntegral (pullback πV πV)] (B : AbelianVariety Ω) (p : V.PartialMap B.toScheme)
    (hp : p.hom ≫ B.toOver.hom = p.domain.ι ≫ πV)
    (G : (pullback πV πV).PartialMap B.toScheme)
    (hG_over : G.hom ≫ B.toOver.hom = G.domain.ι ≫ pullback.fst πV πV ≫ πV)
    (hle : (differencePartialMap πV B p hp).domain ≤ G.domain)
    (hGF : (G.restrict _ (differencePartialMap πV B p hp).dense_domain hle).hom =
      (differencePartialMap πV B p hp).hom)
    (e₁ : Spec (.of Ω) ⟶ V) (he₁ : e₁ ≫ πV = 𝟙 (Spec (.of Ω)))
    (hy₁_U : e₁ (closedPoint Ω) ∈ p.domain) {x₀ : V}
    (hx₀_G : rightSection πV e₁ he₁ x₀ ∈ G.domain) :
    ∃ H : V.PartialMap B.toScheme, x₀ ∈ H.domain ∧ H.equiv p := by
  have hWx₀_dense : Dense (SetLike.coe (translatedDomain πV G e₁ he₁)) :=
    (translatedDomain πV G e₁ he₁).isOpen.dense ⟨x₀, hx₀_G⟩
  refine ⟨⟨translatedDomain πV G e₁ he₁, hWx₀_dense,
    (translatedMainOver πV B G hG_over e₁ he₁ *
      translatedConstOver πV B p hp (translatedDomain πV G e₁ he₁) e₁ he₁ hy₁_U).left⟩,
    hx₀_G, ?_⟩
  have hWdom_dense : Dense (SetLike.coe (translatedDomain πV G e₁ he₁ ⊓ p.domain)) :=
    hWx₀_dense.inter_of_isOpen_left p.dense_domain (translatedDomain πV G e₁ he₁).isOpen
  refine ⟨translatedDomain πV G e₁ he₁ ⊓ p.domain, hWdom_dense, inf_le_left, inf_le_right, ?_⟩
  have hleft_fac :
      translatedLeftOver πV p G e₁ he₁ ≫ translatedMainOver πV B G hG_over e₁ he₁ =
      translatedDiffOver πV p G e₁ he₁ hy₁_U ≫ differenceOverHom πV B p hp := by
    ext1
    change V.homOfLE inf_le_left ≫ translatedLiftG πV G e₁ he₁ ≫ G.hom =
      translatedDiffLift πV p G e₁ he₁ hy₁_U ≫ (differencePartialMap πV B p hp).hom
    have hle' : differenceDomain πV p ≤ G.domain := hle
    have h_incl : V.homOfLE inf_le_left ≫ translatedLiftG πV G e₁ he₁ =
        translatedDiffLift πV p G e₁ he₁ hy₁_U ≫ (pullback πV πV).homOfLE hle' := by
      apply (cancel_mono G.domain.ι).mp
      rw [Category.assoc, translatedLiftG_ι, Scheme.homOfLE_ι_assoc,
        Category.assoc, Scheme.homOfLE_ι, translatedDiffLift_ι]
    rw [← Category.assoc, h_incl, Category.assoc]
    exact congrArg (translatedDiffLift πV p G e₁ he₁ hy₁_U ≫ ·) hGF
  have h1 : translatedDiffOver πV p G e₁ he₁ hy₁_U ≫ differenceFstOver πV B p hp =
      translatedRightTargetOver πV B p hp G e₁ he₁ := by
    ext1
    change translatedDiffLift πV p G e₁ he₁ hy₁_U ≫ differenceFstLift πV p ≫ p.hom =
      V.homOfLE inf_le_right ≫ p.hom
    have hσ_u₁ : translatedDiffLift πV p G e₁ he₁ hy₁_U ≫ differenceFstLift πV p =
        V.homOfLE inf_le_right := by
      apply (cancel_mono p.domain.ι).mp
      rw [Category.assoc, differenceFstLift_ι, translatedDiffLift_ι_assoc,
        rightSection_fst, Category.comp_id, Scheme.homOfLE_ι]
    rw [← Category.assoc, hσ_u₁]
  have h2 : translatedDiffOver πV p G e₁ he₁ hy₁_U ≫ differenceSndOver πV B p hp =
      translatedLeftOver πV p G e₁ he₁ ≫
        translatedConstOver πV B p hp (translatedDomain πV G e₁ he₁) e₁ he₁ hy₁_U := by
    ext1
    change translatedDiffLift πV p G e₁ he₁ hy₁_U ≫ differenceSndLift πV p ≫ p.hom =
      V.homOfLE inf_le_left ≫ ((translatedDomain πV G e₁ he₁).ι ≫ πV) ≫
        pointDomainLift p e₁ hy₁_U ≫ p.hom
    have hσ_u₂ : translatedDiffLift πV p G e₁ he₁ hy₁_U ≫ differenceSndLift πV p =
        ((translatedDomain πV G e₁ he₁ ⊓ p.domain).ι ≫ πV) ≫ pointDomainLift p e₁ hy₁_U := by
      apply (cancel_mono p.domain.ι).mp
      rw [Category.assoc, differenceSndLift_ι, translatedDiffLift_ι_assoc,
        rightSection_snd, Category.assoc, pointDomainLift_ι, Category.assoc]
    rw [← Category.assoc, hσ_u₂, ← Category.assoc, ← Category.assoc, Scheme.homOfLE_ι_assoc]
  have h_over_eq :
      translatedLeftOver πV p G e₁ he₁ ≫
        (translatedMainOver πV B G hG_over e₁ he₁ *
          translatedConstOver πV B p hp (translatedDomain πV G e₁ he₁) e₁ he₁ hy₁_U) =
      translatedRightTargetOver πV B p hp G e₁ he₁ := by
    rw [MonObj.comp_mul, hleft_fac, differenceOverHom, MonObj.comp_mul, GrpObj.comp_inv,
      h1, h2, inv_mul_cancel_right]
  exact congrArg Over.Hom.left h_over_eq

end DifferenceAndTranslation

/-- Core unbundled form of Weil's extension theorem into an abelian variety `B` over an
algebraically closed field `Ω`: equipping `B.toScheme` with its canonical `Spec (.of Ω)`-structure
`B.toOver.hom`, every `Spec (.of Ω)`-rational map `f : V ⤏ B.toScheme` from a smooth integral
`Ω`-scheme `V` has `f.domain = ⊤`. -/
private theorem domain_eq_top_of_smooth_into_abelianVariety_aux {Ω : Type u} [Field Ω]
    [IsAlgClosed Ω] {V : Scheme.{u}} [Scheme.Over V (Spec (.of Ω))] [IsIntegral V]
    [Smooth (V ↘ Spec (.of Ω))] (B : AbelianVariety Ω) (f : V ⤏ B.toScheme)
    (hf_over : ∃ g : V.PartialMap B.toScheme,
      g.hom ≫ B.toOver.hom = g.domain.ι ≫ (V ↘ Spec (.of Ω)) ∧ g.toRationalMap = f) :
    f.domain = ⊤ := by
  let S₀ : Scheme.{u} := Spec (.of Ω)
  let _ : Scheme.Over B.toScheme S₀ := ⟨B.toOver.hom⟩
  have _ : f.IsOver (V ↘ S₀) (B.toScheme ↘ S₀) := by
    obtain ⟨g, hg, rfl⟩ := hf_over
    have : g.IsOver (V ↘ S₀) (B.toScheme ↘ S₀) := ⟨hg⟩
    infer_instance
  have : IsProper (B.toScheme ↘ S₀) := B.isProper
  have : B.toScheme.IsSeparated := Scheme.IsSeparated.of_isSeparated B.toOver.hom
  have : LocallyOfFiniteType (V ↘ S₀) := inferInstance
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (V ↘ S₀)
  have : ∀ x : V, UniqueFactorizationMonoid (V.presheaf.stalk x) :=
    uniqueFactorizationMonoid_stalk_of_smooth_field (V ↘ S₀)
  have : TauCeti.AlgebraicGeometry.IsNormalScheme V :=
    TauCeti.AlgebraicGeometry.isNormalScheme_of_uniqueFactorizationMonoid_stalk
  let p : V.PartialMap B.toScheme := f.toPartialMap
  have hp_hom_over : p.hom ≫ B.toOver.hom = p.domain.ι ≫ (V ↘ S₀) :=
    p.over (V ↘ S₀) (B.toScheme ↘ S₀)
  have hcoh_V : ∀ {η_pt : V}, Order.coheight η_pt ≤ 1 → η_pt ∈ p.domain := fun hη ↦
    f.mem_domain_of_coheight_le_one (S := S₀) hη
  by_contra hdom_ne
  have hcompl_ne : ((p.domain : Set V)ᶜ).Nonempty := by
    rw [Set.nonempty_compl]
    intro hU_univ
    apply hdom_ne
    ext x
    exact ⟨fun _ ↦ trivial, fun _ ↦ (Set.ext_iff.mp hU_univ x).mpr trivial⟩
  obtain ⟨e₀, he₀, hx₀_notMem⟩ :=
    p.domain.isOpen.isClosed_compl.isLocallyClosed.exists_rationalPoint_mem (V ↘ S₀) hcompl_ne
  let cΩ : S₀ := closedPoint Ω
  let x₀ : V := e₀ cΩ
  have hx₀U : x₀ ∉ p.domain := hx₀_notMem
  have hx₀_ne_gen : x₀ ≠ genericPoint V := fun heq ↦ hx₀U (heq ▸ f.genericPoint_mem_domain)
  have : GeometricallyIntegral (V ↘ S₀) := GeometricallyIntegral.of_isAlgClosed (f := V ↘ S₀)
  let VV : Scheme.{u} := pullback (V ↘ S₀) (V ↘ S₀)
  have : IsIntegral VV :=
    GeometricallyIntegral.isIntegral_pullback_of_field (V ↘ S₀) (V ↘ S₀)
  let _ : Scheme.Over VV S₀ := ⟨pullback.fst (V ↘ S₀) (V ↘ S₀) ≫ (V ↘ S₀)⟩
  have : Smooth (VV ↘ S₀) :=
    inferInstanceAs (Smooth (pullback.fst (V ↘ S₀) (V ↘ S₀) ≫ (V ↘ S₀)))
  have : ∀ q : VV, UniqueFactorizationMonoid (VV.presheaf.stalk q) :=
    uniqueFactorizationMonoid_stalk_of_smooth_field (VV ↘ S₀)
  let F_part := differencePartialMap (V ↘ S₀) B p hp_hom_over
  have _ : F_part.IsOver (VV ↘ S₀) (B.toScheme ↘ S₀) :=
    ⟨differencePartialMap_hom_over (V ↘ S₀) B p hp_hom_over⟩
  let Δ_V : V ⟶ pullback (V ↘ S₀) (V ↘ S₀) := pullback.lift (𝟙 V) (𝟙 V) rfl
  have hgenV_U : genericPoint V ∈ p.domain := f.genericPoint_mem_domain
  obtain ⟨W₀, hW₀, hzW₀, -⟩ :=
    exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top B.zeroPoint)
  have hq₀_mem : Δ_V x₀ ∈ F_part.toRationalMap.domain :=
    map_mem_domain_of_coheight_one_mem (S₀ := S₀) Δ_V hx₀_ne_gen F_part hW₀
      ⟨⟨Δ_V (genericPoint V),
          diagonal_mem_differencePartialMap_domain (V ↘ S₀) B p hp_hom_over hgenV_U⟩,
        (differencePartialMap_apply_diagonal (V ↘ S₀) B p hp_hom_over hgenV_U).symm ▸ hzW₀⟩
      (fun hcoh _ ↦
        ⟨diagonal_mem_differencePartialMap_domain (V ↘ S₀) B p hp_hom_over (hcoh_V hcoh.le),
          (differencePartialMap_apply_diagonal (V ↘ S₀) B p hp_hom_over
            (hcoh_V hcoh.le)).symm ▸ hzW₀⟩)
  let G := F_part.toRationalMap.toPartialMap
  have _ : G.IsOver (VV ↘ S₀) (B.toScheme ↘ S₀) := inferInstance
  have hG_over : G.hom ≫ B.toOver.hom =
      G.domain.ι ≫ pullback.fst (V ↘ S₀) (V ↘ S₀) ≫ (V ↘ S₀) :=
    G.over (VV ↘ S₀) (B.toScheme ↘ S₀)
  let ι_e₀ : V ⟶ pullback (V ↘ S₀) (V ↘ S₀) :=
    pullback.lift ((V ↘ S₀) ≫ e₀) (𝟙 V)
      (by rw [Category.assoc, he₀, Category.comp_id, Category.id_comp])
  have he₀_ι : e₀ ≫ ι_e₀ = e₀ ≫ Δ_V := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, he₀, Category.id_comp,
        Category.assoc, pullback.lift_fst, Category.comp_id]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd]
  have hx₀_pre : x₀ ∈ ι_e₀ ⁻¹ᵁ G.domain := by
    change (e₀ ≫ ι_e₀) cΩ ∈ G.domain
    rw [he₀_ι]
    exact hq₀_mem
  let V_open : V.Opens := (ι_e₀ ⁻¹ᵁ G.domain) ⊓ p.domain
  have hV_open_ne : (V_open : Set V).Nonempty :=
    nonempty_preirreducible_inter (ι_e₀ ⁻¹ᵁ G.domain).isOpen p.domain.isOpen
      ⟨x₀, hx₀_pre⟩ ⟨genericPoint V, hgenV_U⟩
  obtain ⟨e₁, he₁, hy₁_mem⟩ :=
    V_open.isOpen.isLocallyClosed.exists_rationalPoint_mem (V ↘ S₀) hV_open_ne
  have he₀_σ : e₀ ≫ rightSection (V ↘ S₀) e₁ he₁ = e₁ ≫ ι_e₀ := by
    apply pullback.hom_ext
    · rw [Category.assoc, rightSection_fst, Category.comp_id,
        Category.assoc, pullback.lift_fst, ← Category.assoc, he₁, Category.id_comp]
    · rw [Category.assoc, rightSection_snd, ← Category.assoc, he₀, Category.id_comp,
        Category.assoc, pullback.lift_snd, Category.comp_id]
  have hx₀_G : rightSection (V ↘ S₀) e₁ he₁ x₀ ∈ G.domain := by
    change (e₀ ≫ rightSection (V ↘ S₀) e₁ he₁) cΩ ∈ G.domain
    rw [he₀_σ]
    exact hy₁_mem.1
  obtain ⟨H_part, hx₀_H, hH_equiv⟩ := exists_partialMap_equiv_of_translate_mem (V ↘ S₀) B p
    hp_hom_over G hG_over F_part.le_domain_toRationalMap F_part.toPartialMap_toRationalMap_restrict
    e₁ he₁ hy₁_mem.2 hx₀_G
  have hH_rat : H_part.toRationalMap = f :=
    (Scheme.PartialMap.toRationalMap_eq_iff.mpr hH_equiv).trans f.toRationalMap_toPartialMap
  have hx₀_f : x₀ ∈ f.domain := by
    rw [← hH_rat]
    exact H_part.le_domain_toRationalMap hx₀_H
  exact hx₀U hx₀_f

/-- **Weil's rational map extension theorem into abelian varieties**: over an algebraically closed
field `Ω`, every `Ω`-rational map `f : V ⤏ B.toScheme` from a smooth integral `Ω`-scheme `V` into
an abelian variety `B : AbelianVariety Ω` has domain of definition `f.domain = ⊤`. -/
theorem domain_eq_top_of_smooth_into_abelianVariety {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {V : Scheme.{u}} [Scheme.Over V (Spec (.of Ω))] [IsIntegral V] [Smooth (V ↘ Spec (.of Ω))]
    (B : AbelianVariety Ω) [Scheme.Over B.toScheme (Spec (.of Ω))]
    (hB : (B.toScheme ↘ Spec (.of Ω)) = B.toOver.hom := by rfl)
    (f : V ⤏ B.toScheme) [f.IsOver (V ↘ Spec (.of Ω)) (B.toScheme ↘ Spec (.of Ω))] :
    f.domain = ⊤ := by
  obtain ⟨g, hg, hg_eq⟩ := f.exists_partialMap_over (V ↘ Spec (.of Ω)) (B.toScheme ↘ Spec (.of Ω))
  refine domain_eq_top_of_smooth_into_abelianVariety_aux B f ⟨g, ?_, hg_eq⟩
  rw [← hB]
  exact hg.over

/-- **Empty indeterminacy locus for rational maps from smooth varieties into abelian varieties**:
over an algebraically closed field `Ω`, every `Ω`-rational map `f : V ⤏ B.toScheme` from a smooth
integral `Ω`-scheme `V` into an abelian variety `B` satisfies `f.indeterminacyLocus = ∅`. -/
theorem indeterminacyLocus_eq_empty_of_smooth_into_abelianVariety {Ω : Type u} [Field Ω]
    [IsAlgClosed Ω] {V : Scheme.{u}} [Scheme.Over V (Spec (.of Ω))] [IsIntegral V]
    [Smooth (V ↘ Spec (.of Ω))]
    (B : AbelianVariety Ω) [Scheme.Over B.toScheme (Spec (.of Ω))]
    (hB : (B.toScheme ↘ Spec (.of Ω)) = B.toOver.hom := by rfl)
    (f : V ⤏ B.toScheme) [f.IsOver (V ↘ Spec (.of Ω)) (B.toScheme ↘ Spec (.of Ω))] :
    f.indeterminacyLocus = ∅ :=
  Scheme.RationalMap.indeterminacyLocus_eq_empty_iff.mpr
    (domain_eq_top_of_smooth_into_abelianVariety B hB f)

/-- **Unique global morphism extension from smooth varieties into abelian varieties**: over an
algebraically closed field `Ω`, every `Ω`-rational map `f : V ⤏ B.toScheme` from a smooth integral
`Ω`-scheme `V` into an abelian variety `B` extends to a unique `Ω`-morphism `g : V ⟶ B.toScheme`
with `g.toRationalMap = f`. -/
theorem existsUnique_hom_of_smooth_into_abelianVariety {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {V : Scheme.{u}} [Scheme.Over V (Spec (.of Ω))] [IsIntegral V] [Smooth (V ↘ Spec (.of Ω))]
    (B : AbelianVariety Ω) [Scheme.Over B.toScheme (Spec (.of Ω))]
    (hB : (B.toScheme ↘ Spec (.of Ω)) = B.toOver.hom := by rfl)
    (f : V ⤏ B.toScheme) [f.IsOver (V ↘ Spec (.of Ω)) (B.toScheme ↘ Spec (.of Ω))] :
    ∃! g : V ⟶ B.toScheme, g.IsOver (Spec (.of Ω)) ∧ g.toRationalMap = f := by
  have : B.toScheme.IsSeparated := Scheme.IsSeparated.of_isSeparated B.toOver.hom
  exact (f.indeterminacyLocus_eq_empty_iff_existsUnique_hom_over (S := Spec (.of Ω))).mp
    (indeterminacyLocus_eq_empty_of_smooth_into_abelianVariety B hB f)

/-- **Unique extension of function-field morphisms between abelian varieties**: over an
algebraically closed field `Ω`, for any abelian varieties `A B : AbelianVariety Ω`, every
`Ω`-morphism `φ : Spec (.of A.toScheme.functionField) ⟶ B.toScheme` from the generic point of `A`
extends uniquely to a global `Ω`-morphism `g : A.toScheme ⟶ B.toScheme`. -/
theorem existsUnique_schemeHom_of_fromFunctionField {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (A B : AbelianVariety Ω)
    (φ : Spec (.of A.toScheme.functionField) ⟶ B.toScheme)
    (hφ : φ ≫ B.toOver.hom =
      A.toScheme.fromSpecStalk (genericPoint A.toScheme) ≫ A.toOver.hom) :
    ∃! g : A.toScheme ⟶ B.toScheme,
      g ≫ B.toOver.hom = A.toOver.hom ∧
      A.toScheme.fromSpecStalk (genericPoint A.toScheme) ≫ g = φ := by
  let S₀ : Scheme.{u} := Spec (.of Ω)
  let _ : Scheme.Over A.toScheme S₀ := ⟨A.toOver.hom⟩
  let _ : Scheme.Over B.toScheme S₀ := ⟨B.toOver.hom⟩
  have : A.toScheme.IsSeparated := Scheme.IsSeparated.of_isSeparated A.toOver.hom
  have : B.toScheme.IsSeparated := Scheme.IsSeparated.of_isSeparated B.toOver.hom
  have : Smooth (A.toScheme ↘ S₀) := A.smooth
  have : LocallyOfFiniteType (A.toScheme ↘ S₀) := inferInstance
  have : LocallyOfFiniteType (B.toScheme ↘ S₀) := inferInstanceAs (LocallyOfFiniteType B.toOver.hom)
  let f : A.toScheme ⤏ B.toScheme :=
    Scheme.RationalMap.ofFunctionField A.toOver.hom B.toOver.hom φ hφ
  have hf_over : f.IsOver (A.toScheme ↘ S₀) (B.toScheme ↘ S₀) := by
    have : (Scheme.PartialMap.ofFromSpecStalk A.toOver.hom B.toOver.hom φ hφ).IsOver
        (A.toScheme ↘ S₀) (B.toScheme ↘ S₀) :=
      ⟨Scheme.PartialMap.ofFromSpecStalk_comp A.toOver.hom B.toOver.hom φ hφ⟩
    exact Scheme.RationalMap.isOver_toRationalMap _ _ _
  have hdom : f.domain = ⊤ := domain_eq_top_of_smooth_into_abelianVariety B rfl f
  let g₀ : A.toScheme ⟶ B.toScheme := f.toHom hdom
  have hg₀_over : g₀.IsOver S₀ := f.isOver_toHom (S := S₀) hdom
  have hg₀_ff : A.toScheme.fromSpecStalk (genericPoint A.toScheme) ≫ g₀ = φ := by
    rw [Scheme.RationalMap.fromSpecStalk_genericPoint_toHom f hdom]
    exact Scheme.RationalMap.fromFunctionField_ofFunctionField A.toOver.hom B.toOver.hom φ hφ
  refine ⟨g₀, ⟨hg₀_over.1, hg₀_ff⟩, fun g ⟨_, hg_ff⟩ ↦ ?_⟩
  refine ext_of_isDominant (A.toScheme.fromSpecStalk (genericPoint A.toScheme)) ?_
  rw [hg_ff, hg₀_ff]

end WeilExtension

end TauCeti.AlgebraicGeometry.AbelianVariety

end
