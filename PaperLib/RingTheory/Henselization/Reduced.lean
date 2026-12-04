module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.RingTheory.Etale.IndEtale
public import TauCeti.RingTheory.Henselization.BaseChange

import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.TensorProduct.Pi
import TauCeti.RingTheory.Henselization.IndEtale
import TauCeti.RingTheory.Ideal.MinimalPrime.Basic

/-!
# Reducedness and Nilradical of Étale, Ind-Étale, and Henselized Algebras

For any commutative ring `R`, this module establishes the permanence of reducedness and the
extension of the nilradical along étale algebras, ind-étale algebras, and henselizations of pairs
`(R, I)` without Noetherian hypotheses:

1. **Étale and ind-étale permanence**: Every étale algebra `S` over a reduced commutative ring `R`
   is reduced (`TauCeti.Algebra.Etale.isReduced`), proved first for Noetherian `R` by embedding `R`
   into the finite product of residue fraction fields at its minimal primes and applying flat base
   change together with reducedness of unramified algebras over fields, and then in general by
   Noetherian descent of étale algebras (`Algebra.Etale.exists_subalgebra_fg`). Passing to filtered
   colimits in `CommAlgCat R` yields reducedness of ind-étale algebras
   (`TauCeti.Algebra.IndEtale.isReduced`) and of henselizations (`TauCeti.Henselization.isReduced`).
   More generally, for an arbitrary base ring `R`, the nilradical of any étale or ind-étale
   `R`-algebra is extended from `nilradical R` (`TauCeti.Algebra.Etale.nilradical_eq_map`,
   `TauCeti.Algebra.IndEtale.nilradical_eq_map`).
2. **Ascent and Jacobson descent of reducedness**: When `I` is contained in the Jacobson radical of
   `R` (in particular when `R` is local and `I = IsLocalRing.maximalIdeal R`), faithful flatness of
   `R → algebra I` descends reducedness, so `IsReduced (algebra I) ↔ IsReduced R`
   (`TauCeti.Henselization.isReduced_iff_of_le_jacobson`,
   `TauCeti.Henselization.isReduced_maximalIdeal_iff`).
3. **Unconditional nilradical extension and reduction base change**: For every pair `(R, I)`,
   `nilradical (algebra I) = (nilradical R).map (algebraMap R (algebra I))`
   (`TauCeti.Henselization.nilradical_eq_map`), and quotienting by nilradicals commutes canonically
   with henselization via `TauCeti.Henselization.reductionEquiv`, preserving extended ideals and
   commuting naturally with morphisms of pairs.
4. **Non-vacuity and sharpness**: Concrete witnesses verify nontrivial reducedness on `(ℤ, (5))`,
   proper nonzero nilradical on `(ZMod 9, (3))`, and failure of descent outside the Jacobson
   radical on `(ZMod 4 × ZMod 5, ((1, 0)))`, where the base ring is nonreduced while the
   henselization is both nontrivial and reduced.

## Main declarations

- `TauCeti.Algebra.Etale.isReduced`, `TauCeti.Algebra.Etale.isReduced_iff_of_faithfullyFlat`,
  `TauCeti.Algebra.Etale.nilradical_eq_map`: reducedness ascent, faithfully flat equivalence, and
  nilradical extension for étale algebras.
- `TauCeti.Algebra.IndEtale.isReduced`, `TauCeti.Algebra.IndEtale.isReduced_iff_of_faithfullyFlat`,
  `TauCeti.Algebra.IndEtale.nilradical_eq_map`: reducedness ascent, faithfully flat equivalence,
  and nilradical extension for ind-étale algebras.
- `TauCeti.Henselization.isReduced`, `TauCeti.Henselization.isReduced_of_le_jacobson`,
  `TauCeti.Henselization.isReduced_iff_of_le_jacobson`,
  `TauCeti.Henselization.isReduced_maximalIdeal_iff`: reducedness of henselizations and Jacobson
  descent.
- `TauCeti.Henselization.nilradical_eq_map`, `TauCeti.Henselization.comap_nilradical_algebra`,
  `TauCeti.Henselization.comap_nilradical_maximalIdeal`: unconditional extension and Jacobson
  contraction of the nilradical in `TauCeti.Henselization.algebra I`.
- `TauCeti.Henselization.reductionEquiv`, `TauCeti.Henselization.reductionEquiv_def`,
  `TauCeti.Henselization.reductionEquiv_mk`, `TauCeti.Henselization.reductionEquiv_algebraMap`,
  `TauCeti.Henselization.reductionEquiv_symm_map`,
  `TauCeti.Henselization.reductionEquiv_symm_algebraMap`,
  `TauCeti.Henselization.map_extended_reductionEquiv`,
  `TauCeti.Henselization.map_extended_reductionEquiv_symm`,
  `TauCeti.Henselization.reductionEquiv_quotientMap`: canonical ring equivalence identifying
  `algebra I ⧸ nilradical (algebra I)` with `algebra (I.map (Ideal.Quotient.mk (nilradical R)))`.
- `TauCeti.Henselization.nontrivial_and_isReduced_span_five_int`,
  `TauCeti.Henselization.nilradical_span_three_zmod_nine_ne_bot_and_ne_top`,
  `TauCeti.Henselization.not_isReduced_prod_and_isReduced_algebra`,
  `TauCeti.Henselization.not_span_fst_le_jacobson_prod`,
  `TauCeti.Henselization.exists_not_isReduced_and_nontrivial_and_isReduced_algebra`: non-vacuity
  and Jacobson-sharpness witnesses.
-/

public section

open CategoryTheory Limits
open scoped TensorProduct

universe u v w

private theorem isReduced_quotient_nilradical (R : Type u) [CommRing R] :
    IsReduced (R ⧸ nilradical R) :=
  ⟨fun x ⟨n, hn⟩ ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, mem_nilradical] at hn
    obtain ⟨m, hm⟩ := hn
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (mem_nilradical.mpr ⟨n * m, by rw [pow_mul]; exact hm⟩)⟩

private theorem nilradical_eq_map_of_isReduced_quotient_tensor {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (hred : IsReduced ((R ⧸ nilradical R) ⊗[R] S)) :
    nilradical S = (nilradical R).map (algebraMap R S) := by
  apply le_antisymm
  · have : IsReduced (S ⧸ (nilradical R).map (algebraMap R S)) :=
      isReduced_of_injective
        (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S (nilradical R))
        (AlgEquiv.injective _)
    have hrad : ((nilradical R).map (algebraMap R S)).IsRadical := by
      rw [← Ideal.mk_ker (I := (nilradical R).map (algebraMap R S))]
      exact (RingHom.ker_isRadical_iff_reduced_of_surjective
        (f := Ideal.Quotient.mk ((nilradical R).map (algebraMap R S)))
        Ideal.Quotient.mk_surjective).mpr inferInstance
    exact hrad.radical_le_iff.mpr bot_le
  · rw [Ideal.map_le_iff_le_comap]
    exact fun r hr ↦ mem_nilradical.mpr ((mem_nilradical.mp hr).map (algebraMap R S))

namespace TauCeti.Algebra.Etale

private theorem isReduced_of_isNoetherianRing {R : Type u} {S : Type v}
    [CommRing R] [IsNoetherianRing R] [IsReduced R] [CommRing S] [Algebra R S]
    [Algebra.Etale R S] : IsReduced S := by
  classical
  have : Finite (minimalPrimes R) := (minimalPrimes.finite_of_isNoetherianRing R).to_subtype
  let instFin : Fintype (minimalPrimes R) := Fintype.ofFinite (minimalPrimes R)
  have (p : minimalPrimes R) : p.1.IsPrime := p.2.1.1
  let K (p : minimalPrimes R) : Type u := FractionRing (R ⧸ p.1)
  let g : R →ₐ[R] ∀ p : minimalPrimes R, K p :=
    AlgHom.pi fun p ↦ (IsScalarTower.toAlgHom R (R ⧸ p.1) (K p)).comp (Ideal.Quotient.mkₐ R p.1)
  have hg : Function.Injective g := by
    have h := (Function.Injective.piMap fun p ↦ IsFractionRing.injective (R ⧸ p.1) (K p)).comp
      (Ideal.injective_pi_quotient_mk_minimalPrimes R)
    exact h
  let f₁ : S ⊗[R] R →ₐ[R] S ⊗[R] ∀ p : minimalPrimes R, K p :=
    Algebra.TensorProduct.map (.id R S) g
  have hf₁ : Function.Injective f₁ :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := S) g.toLinearMap hg
  have (p : minimalPrimes R) : IsReduced (K p ⊗[R] S) :=
    Algebra.FormallyUnramified.isReduced_of_field (K p) (K p ⊗[R] S)
  have (p : minimalPrimes R) : IsReduced (S ⊗[R] K p) :=
    isReduced_of_injective (Algebra.TensorProduct.comm R S (K p)) (AlgEquiv.injective _)
  let ψ : S →ₐ[R] ∀ p : minimalPrimes R, S ⊗[R] K p :=
    ((Algebra.TensorProduct.piRight R R S K).toAlgHom.comp f₁).comp
      (Algebra.TensorProduct.rid R R S).symm.toAlgHom
  have hψ : Function.Injective ψ := fun x y hxy ↦
    (Algebra.TensorProduct.rid R R S).symm.injective
      (hf₁ ((Algebra.TensorProduct.piRight R R S K).injective hxy))
  exact isReduced_of_injective ψ hψ

private theorem exists_finset_mem_range_tensorProduct_map
    {R : Type u} [CommRing R] {S₀ : Type u} [CommRing S₀] [Algebra S₀ R]
    {B₀ : Type u} [CommRing B₀] [Algebra S₀ B₀] (z : R ⊗[S₀] B₀) :
    ∃ t : Finset R, ∀ (A₁ : Subalgebra ℤ R) [Algebra S₀ A₁] [IsScalarTower S₀ A₁ R],
      (t : Set R) ⊆ A₁ →
      ∃ y : A₁ ⊗[S₀] B₀,
        Algebra.TensorProduct.map (Algebra.ofId A₁ R) (.id S₀ B₀) y = z := by
  classical
  induction z using TensorProduct.inductionOn with
  | tmul r b =>
    refine ⟨{r}, ?_⟩
    intro A₁ instAlg instTow hr
    exact ⟨(⟨r, hr (by simp)⟩ : A₁) ⊗ₜ[S₀] b, Algebra.TensorProduct.map_tmul ..⟩
  | add x₁ x₂ hx₁ hx₂ =>
    obtain ⟨t₁, ht₁⟩ := hx₁
    obtain ⟨t₂, ht₂⟩ := hx₂
    refine ⟨t₁ ∪ t₂, ?_⟩
    intro A₁ instAlg instTow ht
    obtain ⟨y₁, rfl⟩ := ht₁ A₁ (Set.Subset.trans (by simp) ht)
    obtain ⟨y₂, rfl⟩ := ht₂ A₁ (Set.Subset.trans (by simp) ht)
    exact ⟨y₁ + y₂, map_add _ _ _⟩

/-- Every étale algebra `S` over a reduced commutative ring `R` is reduced, with no Noetherian
assumption on `R`. -/
theorem isReduced {R : Type u} {S : Type v} [CommRing R] [IsReduced R]
    [CommRing S] [Algebra R S] [Algebra.Etale R S] : IsReduced S := by
  classical
  refine ⟨fun s ⟨n, hn⟩ ↦ ?_⟩
  obtain ⟨A₀, B₀, instCommB₀, instAlgB₀, hA₀, instEtB₀, ⟨e⟩⟩ :=
    Algebra.Etale.exists_subalgebra_fg ℤ R S
  obtain ⟨t, ht⟩ := exists_finset_mem_range_tensorProduct_map (e s)
  let A₁ : Subalgebra ℤ R := A₀ ⊔ Algebra.adjoin ℤ (t : Set R)
  let instAlgA₁ : Algebra A₀ A₁ := (Subalgebra.inclusion le_sup_left).toAlgebra
  have : IsScalarTower A₀ A₁ R := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨y, hy⟩ := ht A₁
    (Set.Subset.trans (Algebra.subset_adjoin (R := ℤ))
      (SetLike.coe_subset_coe.mpr (le_sup_right : Algebra.adjoin ℤ (t : Set R) ≤ A₁)))
  let Φ := Algebra.TensorProduct.map (Algebra.ofId A₁ R) (.id A₀ B₀)
  have hΦ : Function.Injective Φ :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := B₀)
      ((Algebra.ofId A₁ R).toLinearMap.restrictScalars A₀) Subtype.val_injective
  have : IsReduced A₁ := isReduced_of_injective (algebraMap A₁ R) Subtype.val_injective
  have : Algebra.FiniteType ℤ A₁ := Subalgebra.fg_iff_finiteType A₁ |>.mp
    (hA₀.sup (Subalgebra.fg_adjoin_finset t))
  have : IsNoetherianRing A₁ := Algebra.FiniteType.isNoetherianRing ℤ A₁
  have : IsReduced (A₁ ⊗[A₀] B₀) := isReduced_of_isNoetherianRing (R := A₁)
  have hyΦ : Φ y = e s := hy
  have hyn : y ^ n = 0 := hΦ <| by
    rw [map_pow, hyΦ, ← map_pow, hn, map_zero, map_zero]
  have hy0 : y = 0 := IsNilpotent.eq_zero ⟨n, hyn⟩
  exact e.injective (by rw [← hyΦ, hy0, map_zero, map_zero])

/-- A faithfully flat étale algebra `S` over a commutative ring `R` is reduced if and only if `R`
is reduced. -/
theorem isReduced_iff_of_faithfullyFlat {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.Etale R S] [Module.FaithfullyFlat R S] :
    IsReduced S ↔ IsReduced R :=
  ⟨fun _ ↦ isReduced_of_injective (algebraMap R S) (FaithfulSMul.algebraMap_injective R S),
    fun _ ↦ isReduced (R := R)⟩

/-- For any étale algebra `S` over a commutative ring `R`, the nilradical of `S` is the extension
of the nilradical of `R`. -/
theorem nilradical_eq_map {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.Etale R S] :
    nilradical S = (nilradical R).map (algebraMap R S) := by
  have : IsReduced (R ⧸ nilradical R) := isReduced_quotient_nilradical R
  exact nilradical_eq_map_of_isReduced_quotient_tensor (isReduced (R := R ⧸ nilradical R))

end TauCeti.Algebra.Etale

namespace TauCeti.Algebra.IndEtale

/-- Every ind-étale algebra `S` over a reduced commutative ring `R` is reduced, with no Noetherian
assumption on `R`. -/
theorem isReduced {R S : Type u} [CommRing R] [IsReduced R] [CommRing S] [Algebra R S]
    [IndEtale R S] : IsReduced S := by
  refine ⟨fun s ⟨n, hn⟩ ↦ ?_⟩
  obtain ⟨J, instCatJ, instFiltJ, pres, hD⟩ := IndEtale.ind_etale (R := R) (S := S)
  obtain ⟨j, b, rfl⟩ := Concrete.isColimit_exists_rep pres.diag pres.isColimit s
  have hbn : pres.cocone.ι.app j (b ^ n) = pres.cocone.ι.app j 0 := by
    change (pres.cocone.ι.app j).hom (b ^ n) = (pres.cocone.ι.app j).hom 0
    rw [map_pow, map_zero]
    exact hn
  obtain ⟨k, f, g, hfg⟩ :=
    Concrete.isColimit_exists_of_rep_eq pres.diag pres.isColimit (b ^ n) 0 hbn
  have hfk : (pres.diag.map f).hom b ^ n = 0 := by
    have h1 : (pres.diag.map f).hom (b ^ n) = (pres.diag.map g).hom 0 := hfg
    rwa [map_pow, map_zero] at h1
  have : Algebra.Etale R (pres.diag.obj k) := hD k
  have : IsReduced (pres.diag.obj k) := TauCeti.Algebra.Etale.isReduced (R := R)
  have hfb0 : (pres.diag.map f).hom b = 0 := IsNilpotent.eq_zero ⟨n, hfk⟩
  have hw := ConcreteCategory.congr_hom (pres.cocone.w f) b
  change (pres.cocone.ι.app k).hom ((pres.diag.map f).hom b) = pres.cocone.ι.app j b at hw
  rw [← hw, hfb0, map_zero]

/-- A faithfully flat ind-étale algebra `S` over a commutative ring `R` is reduced if and only if
`R` is reduced. -/
theorem isReduced_iff_of_faithfullyFlat {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [IndEtale R S] [Module.FaithfullyFlat R S] :
    IsReduced S ↔ IsReduced R :=
  ⟨fun _ ↦ isReduced_of_injective (algebraMap R S) (FaithfulSMul.algebraMap_injective R S),
    fun _ ↦ isReduced (R := R)⟩

/-- For any ind-étale algebra `S` over a commutative ring `R`, the nilradical of `S` is the
extension of the nilradical of `R`. -/
theorem nilradical_eq_map {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [IndEtale R S] :
    nilradical S = (nilradical R).map (algebraMap R S) := by
  have : IsReduced (R ⧸ nilradical R) := isReduced_quotient_nilradical R
  exact nilradical_eq_map_of_isReduced_quotient_tensor (isReduced (R := R ⧸ nilradical R))

end TauCeti.Algebra.IndEtale

namespace TauCeti.Henselization

section AscentAndDescent

variable {R : Type u} [CommRing R]

/-- The henselization of a reduced commutative ring `R` along any ideal `I` is reduced. -/
instance isReduced [IsReduced R] (I : Ideal R) : IsReduced (algebra I) :=
  Algebra.IndEtale.isReduced (R := R)

/-- If `I` lies in the Jacobson radical of `R` and the henselization `algebra I` is reduced, then
`R` is reduced. -/
theorem isReduced_of_le_jacobson {I : Ideal R} (hI : I ≤ (⊥ : Ideal R).jacobson)
    [IsReduced (algebra I)] : IsReduced R := by
  have : Module.FaithfullyFlat R (algebra I) := faithfullyFlat_of_le_jacobson I hI
  exact isReduced_of_injective (algebraMap R (algebra I))
    (FaithfulSMul.algebraMap_injective R (algebra I))

/-- When `I` lies in the Jacobson radical of `R`, the henselization `algebra I` is reduced if and
only if `R` is reduced. -/
theorem isReduced_iff_of_le_jacobson {I : Ideal R} (hI : I ≤ (⊥ : Ideal R).jacobson) :
    IsReduced (algebra I) ↔ IsReduced R :=
  ⟨fun _ ↦ isReduced_of_le_jacobson hI, fun _ ↦ inferInstance⟩

variable (R) in
/-- For a local ring `R`, the henselization along its maximal ideal is reduced if and only if `R`
is reduced. -/
@[simp]
theorem isReduced_maximalIdeal_iff [IsLocalRing R] :
    IsReduced (algebra (IsLocalRing.maximalIdeal R)) ↔ IsReduced R :=
  isReduced_iff_of_le_jacobson <| by
    rw [Ideal.jacobson_bot, IsLocalRing.ringJacobson_eq_maximalIdeal]

end AscentAndDescent

section NilradicalAndReduction

variable {R : Type u} [CommRing R]

/-- For every ideal `I` of a commutative ring `R`, the nilradical of the henselization `algebra I`
is the extension of `nilradical R`. -/
@[simp]
theorem nilradical_eq_map (I : Ideal R) :
    nilradical (algebra I) = (nilradical R).map (algebraMap R (algebra I)) :=
  Algebra.IndEtale.nilradical_eq_map (R := R) (S := algebra I)

/-- When `I` lies in the Jacobson radical of `R`, the nilradical of `algebra I` contracts along the
structure map to `nilradical R`. -/
theorem comap_nilradical_algebra {I : Ideal R} (hI : I ≤ (⊥ : Ideal R).jacobson) :
    (nilradical (algebra I)).comap (algebraMap R (algebra I)) = nilradical R := by
  apply le_antisymm
  · have : Module.FaithfullyFlat R (algebra I) := faithfullyFlat_of_le_jacobson I hI
    intro r hr
    obtain ⟨n, hn⟩ := mem_nilradical.mp hr
    exact mem_nilradical.mpr ⟨n, FaithfulSMul.algebraMap_injective R (algebra I)
      (by rwa [map_pow, map_zero])⟩
  · exact fun r hr ↦ mem_nilradical.mpr ((mem_nilradical.mp hr).map (algebraMap R (algebra I)))

/-- For a local ring `R`, the nilradical of the henselization along `IsLocalRing.maximalIdeal R`
contracts along `algebraMap` to `nilradical R`. -/
theorem comap_nilradical_maximalIdeal [IsLocalRing R] :
    (nilradical (algebra (IsLocalRing.maximalIdeal R))).comap
        (algebraMap R (algebra (IsLocalRing.maximalIdeal R))) =
      nilradical R :=
  comap_nilradical_algebra <| by
    rw [Ideal.jacobson_bot, IsLocalRing.ringJacobson_eq_maximalIdeal]

/-- The canonical ring equivalence identifying the reduction `algebra I ⧸ nilradical (algebra I)`
of the henselization of `(R, I)` with the henselization of `R ⧸ nilradical R` along the image of
`I`. -/
noncomputable def reductionEquiv (I : Ideal R) :
    algebra I ⧸ nilradical (algebra I) ≃+*
      algebra (I.map (Ideal.Quotient.mk (nilradical R))) :=
  (Ideal.quotEquivOfEq (nilradical_eq_map I)).trans (quotientBaseChangeEquiv I (nilradical R))

/-- Explicit factorization of `reductionEquiv` through `nilradical_eq_map` and
`quotientBaseChangeEquiv`. -/
theorem reductionEquiv_def (I : Ideal R) :
    reductionEquiv I =
      (Ideal.quotEquivOfEq (nilradical_eq_map I)).trans
        (quotientBaseChangeEquiv I (nilradical R)) := by
  rfl

/-- On quotient classes of elements of `algebra I`, `reductionEquiv` evaluates to the functorial
map of henselizations induced by `R → R ⧸ nilradical R`. -/
@[simp, grind =]
theorem reductionEquiv_mk (I : Ideal R) (x : algebra I) :
    reductionEquiv I (Ideal.Quotient.mk (nilradical (algebra I)) x) =
      map (Ideal.Quotient.mk (nilradical R)) le_rfl x := by
  simp [reductionEquiv]

/-- On images of elements of the base ring `R`, `reductionEquiv` commutes with the quotient map
`R → R ⧸ nilradical R` and the henselization structure maps. -/
@[simp, grind =]
theorem reductionEquiv_algebraMap (I : Ideal R) (r : R) :
    reductionEquiv I (algebraMap R (algebra I ⧸ nilradical (algebra I)) r) =
      algebraMap (R ⧸ nilradical R)
        (algebra (I.map (Ideal.Quotient.mk (nilradical R))))
        (Ideal.Quotient.mk (nilradical R) r) := by
  rw [IsScalarTower.algebraMap_apply R (algebra I) (algebra I ⧸ nilradical (algebra I)) r,
    Ideal.Quotient.algebraMap_eq, reductionEquiv_mk, map_algebraMap]

/-- The inverse of `reductionEquiv` sends the functorial image of `x : algebra I` to its residue
class modulo `nilradical (algebra I)`. -/
@[simp, grind =]
theorem reductionEquiv_symm_map (I : Ideal R) (x : algebra I) :
    (reductionEquiv I).symm (map (Ideal.Quotient.mk (nilradical R)) le_rfl x) =
      Ideal.Quotient.mk (nilradical (algebra I)) x := by
  rw [← reductionEquiv_mk, RingEquiv.symm_apply_apply]

/-- On images of elements of `R ⧸ nilradical R`, the inverse of `reductionEquiv` sends the
structure-map image of `Ideal.Quotient.mk (nilradical R) r` to the class of
`algebraMap R (algebra I) r`. -/
@[simp, grind =]
theorem reductionEquiv_symm_algebraMap (I : Ideal R) (r : R) :
    (reductionEquiv I).symm
        (algebraMap (R ⧸ nilradical R)
          (algebra (I.map (Ideal.Quotient.mk (nilradical R))))
          (Ideal.Quotient.mk (nilradical R) r)) =
      Ideal.Quotient.mk (nilradical (algebra I)) (algebraMap R (algebra I) r) := by
  rw [← map_algebraMap (Ideal.Quotient.mk (nilradical R)) (I := I) le_rfl r,
    reductionEquiv_symm_map]

/-- `reductionEquiv` carries the image of `extended I` in `algebra I ⧸ nilradical (algebra I)` onto
the extended ideal of `I.map (Ideal.Quotient.mk (nilradical R))`. -/
@[simp, grind =]
theorem map_extended_reductionEquiv (I : Ideal R) :
    ((extended I).map (Ideal.Quotient.mk (nilradical (algebra I)))).map
        (reductionEquiv I : _ →+* _) =
      extended (I.map (Ideal.Quotient.mk (nilradical R))) := by
  have h₁ : extended I = I.map (algebraMap R (algebra I)) := rfl
  have h₂ : extended (I.map (Ideal.Quotient.mk (nilradical R))) =
      (I.map (Ideal.Quotient.mk (nilradical R))).map
        (algebraMap (R ⧸ nilradical R)
          (algebra (I.map (Ideal.Quotient.mk (nilradical R))))) := rfl
  rw [h₁, h₂, Ideal.map_map, Ideal.map_map, Ideal.map_map]
  congr 1
  ext r
  simp only [RingHom.comp_apply, RingHom.coe_coe, reductionEquiv_mk, map_algebraMap]

/-- The inverse of `reductionEquiv` carries the extended ideal of
`I.map (Ideal.Quotient.mk (nilradical R))` back to the image of `extended I` modulo
`nilradical (algebra I)`. -/
@[simp, grind =]
theorem map_extended_reductionEquiv_symm (I : Ideal R) :
    (extended (I.map (Ideal.Quotient.mk (nilradical R)))).map
        ((reductionEquiv I).symm : _ →+* _) =
      (extended I).map (Ideal.Quotient.mk (nilradical (algebra I))) := by
  rw [← map_extended_reductionEquiv I, Ideal.map_map, RingEquiv.symm_comp, Ideal.map_id]

/-- Naturality of `reductionEquiv` with respect to morphisms of pairs `f : (R, I) → (S, J)`. -/
@[simp, grind =]
theorem reductionEquiv_quotientMap {S : Type w} [CommRing S] {I : Ideal R} {J : Ideal S}
    (f : R →+* S) (hf : I.map f ≤ J)
    (z : algebra I ⧸ nilradical (algebra I)) :
    reductionEquiv J
        (Ideal.quotientMap (nilradical (algebra J)) (map f hf)
          (fun _ hx ↦ Ideal.mem_comap.mpr
            (mem_nilradical.mpr ((mem_nilradical.mp hx).map (map f hf)))) z) =
      map (Ideal.quotientMap (nilradical S) f
          (fun _ hr ↦ Ideal.mem_comap.mpr
            (mem_nilradical.mpr ((mem_nilradical.mp hr).map f))))
        (by
          rw [Ideal.map_map, Ideal.quotientMap_comp_mk, ← Ideal.map_map]
          exact Ideal.map_mono hf)
        (reductionEquiv I z) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [Ideal.quotientMap_mk, reductionEquiv_mk, reductionEquiv_mk]
  have hcomm :
      (map (Ideal.Quotient.mk (nilradical S)) (I := J) le_rfl).comp (map f hf) =
        (map (Ideal.quotientMap (nilradical S) f
            (fun _ hr ↦ Ideal.mem_comap.mpr
              (mem_nilradical.mpr ((mem_nilradical.mp hr).map f))))
            (by
              rw [Ideal.map_map, Ideal.quotientMap_comp_mk, ← Ideal.map_map]
              exact Ideal.map_mono hf)).comp
          (map (Ideal.Quotient.mk (nilradical R)) (I := I) le_rfl) := by
    rw [← map_comp]
    symm
    apply map_unique
    ext r
    simp
  exact DFunLike.congr_fun hcomm x

end NilradicalAndReduction

section Witnesses

/-- Positive non-vacuity witness: the henselization of `ℤ` along `(5)` is both nontrivial and
reduced. -/
theorem nontrivial_and_isReduced_span_five_int :
    Nontrivial (algebra (Ideal.span {(5 : ℤ)})) ∧
      IsReduced (algebra (Ideal.span {(5 : ℤ)})) := by
  refine ⟨(nontrivial_iff _).mpr fun h ↦ ?_, inferInstance⟩
  have h1 : (1 : ℤ) ∈ Ideal.span {(5 : ℤ)} := h ▸ Submodule.mem_top
  rw [Ideal.mem_span_singleton] at h1
  omega

/-- Nonreduced witness: for `R = ZMod 9` and `I = (3)`, the nilradical of `algebra I` is a nonzero
proper ideal. -/
theorem nilradical_span_three_zmod_nine_ne_bot_and_ne_top :
    nilradical (algebra (Ideal.span {(3 : ZMod 9)})) ≠ ⊥ ∧
      nilradical (algebra (Ideal.span {(3 : ZMod 9)})) ≠ ⊤ := by
  let I : Ideal (ZMod 9) := Ideal.span {(3 : ZMod 9)}
  have hInil : I ≤ nilradical (ZMod 9) := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact mem_nilradical.mpr ⟨2, by decide⟩
  have hIjac : I ≤ (⊥ : Ideal (ZMod 9)).jacobson :=
    fun x hx ↦ Ideal.radical_le_jacobson (by simpa [nilradical] using hInil hx)
  have hI_ne_top : I ≠ ⊤ := by
    intro h
    have h1 : (1 : ZMod 9) ∈ I := h ▸ Submodule.mem_top
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h1
    revert k hk
    decide
  refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · have : IsReduced (algebra I) := nilradical_eq_bot_iff.mp hbot
    have : IsReduced (ZMod 9) := (isReduced_iff_of_le_jacobson hIjac).mp this
    have h3 : (3 : ZMod 9) = 0 := IsNilpotent.eq_zero ⟨2, by decide⟩
    exact absurd h3 (by decide)
  · have : Nontrivial (algebra I) := (nontrivial_iff I).mpr hI_ne_top
    have h1 : (1 : algebra I) ∈ nilradical (algebra I) := htop ▸ Submodule.mem_top
    obtain ⟨n, hn⟩ := mem_nilradical.mp h1
    exact one_ne_zero (by rwa [one_pow] at hn)

/-- Sharpness of the Jacobson hypothesis for descent of reducedness: `ZMod 4 × ZMod 5` is not
reduced, whereas its henselization along `Ideal.span {(1, 0)}` is both nontrivial and reduced. -/
theorem not_isReduced_prod_and_isReduced_algebra :
    ¬ IsReduced (ZMod 4 × ZMod 5) ∧
      Nontrivial (algebra (Ideal.span {((1 : ZMod 4), (0 : ZMod 5))})) ∧
      IsReduced (algebra (Ideal.span {((1 : ZMod 4), (0 : ZMod 5))})) := by
  let R := ZMod 4 × ZMod 5
  let I : Ideal R := Ideal.span {((1 : ZMod 4), (0 : ZMod 5))}
  refine ⟨?_, ?_, ?_⟩
  · intro hR
    have h2 : ((2 : ZMod 4), (0 : ZMod 5)) = 0 := IsNilpotent.eq_zero ⟨2, by decide⟩
    exact absurd (congrArg Prod.fst h2) (by decide)
  · refine (nontrivial_iff I).mpr fun h ↦ ?_
    have h01 : ((0 : ZMod 4), (1 : ZMod 5)) ∈ I := h ▸ Submodule.mem_top
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp h01
    have hsnd := congrArg Prod.snd hx
    simp only [Prod.snd_mul, zero_mul] at hsnd
    exact absurd hsnd (by decide)
  · rw [← nilradical_eq_bot_iff, nilradical_eq_map, Ideal.map_eq_bot_iff_le_ker]
    rintro ⟨a, b⟩ hab
    obtain ⟨n, hn⟩ := mem_nilradical.mp hab
    rw [RingHom.mem_ker]
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hb : b = 0 := IsNilpotent.eq_zero ⟨n, by simpa using congrArg Prod.snd hn⟩
    subst hb
    have hmem : algebraMap R (algebra I) (1, 0) ∈ (⊥ : Ideal (algebra I)).jacobson :=
      extended_le_jacobson I (Ideal.mem_map_of_mem _ (Ideal.subset_span rfl))
    rw [Ideal.jacobson_bot] at hmem
    have hu : IsUnit (algebraMap R (algebra I) (0, 1)) := by
      have hsub : ((0 : ZMod 4), (1 : ZMod 5)) = 1 - ((1 : ZMod 4), (0 : ZMod 5)) := by
        ext <;> simp
      rw [hsub, map_sub, map_one]
      simpa [sub_eq_add_neg, mul_neg, mul_one, add_comm] using
        Ring.mem_jacobson_iff.mp hmem (-1)
    have hprod : algebraMap R (algebra I) (a, 0) * algebraMap R (algebra I) (0, 1) = 0 := by
      rw [← map_mul]
      have hmul : (a, (0 : ZMod 5)) * ((0 : ZMod 4), (1 : ZMod 5)) = 0 := by ext <;> simp
      rw [hmul, map_zero]
    exact hu.mul_left_eq_zero.mp hprod

/-- Explicit witness that the ideal `Ideal.span {(1, 0)}` of `ZMod 4 × ZMod 5` does not lie in the
Jacobson radical. -/
theorem not_span_fst_le_jacobson_prod :
    ¬ Ideal.span {((1 : ZMod 4), (0 : ZMod 5))} ≤ (⊥ : Ideal (ZMod 4 × ZMod 5)).jacobson := by
  intro hle
  obtain ⟨hnotRed, -, hRedAlg⟩ := not_isReduced_prod_and_isReduced_algebra
  exact hnotRed ((isReduced_iff_of_le_jacobson hle).mp hRedAlg)

/-- Existential sharpness witness: there exists a nonreduced commutative ring `R` and a proper
ideal `I` of `R` whose henselization `algebra I` is nontrivial and reduced. -/
theorem exists_not_isReduced_and_nontrivial_and_isReduced_algebra :
    ∃ (R : Type) (_ : CommRing R) (I : Ideal R),
      ¬ IsReduced R ∧ Nontrivial (algebra I) ∧ IsReduced (algebra I) :=
  ⟨ZMod 4 × ZMod 5, inferInstance, Ideal.span {((1 : ZMod 4), (0 : ZMod 5))},
    not_isReduced_prod_and_isReduced_algebra⟩

end Witnesses

end TauCeti.Henselization
