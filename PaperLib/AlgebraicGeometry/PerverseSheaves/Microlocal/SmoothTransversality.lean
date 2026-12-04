module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.Microlocal.CotangentSupport
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.RegularLocalRing.Defs

import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.MiracleFlatness
import TauCeti.RingTheory.RegularLocalRing.Smooth

/-!
# Smoothness–Codifferential Equivalence, Embedded Singular Support, and Microlocal Witnesses

Complements `PaperLib.AlgebraicGeometry.PerverseSheaves.Microlocal.CotangentSupport` with:
1. **Smoothness–codifferential equivalence over algebraically closed fields**:
   a regular-local quotient and Krull-dimension additivity theorem
   `PaperLib.AlgebraicGeometry.Microlocal.isRegularLocalRing_quotient_map_maximalIdeal_and_dim`,
   the Miracle Flatness and fiber-smoothness deduction `smooth_of_isCodiffInjective` and
   `smooth_iff_isCodiffInjective`, and full-strength `Smooth` equivalences for zero-section
   and full-bundle transversality (`isTransversalPair_zeroSection_iff_smooth`,
   `isTransversalPair_top_iff_smooth_lift`).
2. **Order-theoretic singular support functoriality**: monotonicity, arbitrary joins, and pullback
   bounds along source-transversal morphisms and isomorphisms.
3. **Embedded singular support on singular schemes and equivariant closed embeddings**:
   `PaperLib.AlgebraicGeometry.Microlocal.IsEmbeddedSingularSupport`, uniqueness, support
   containment, pushforward composition, and exact equivariant orbit commutation
   `cotangentPushforward_cotangentOrbit_eq_of_isModHom`.
4. **Non-conormal witness on `𝔸²_K`**:
   an explicit non-conormal conical cotangent subset on `𝔸²_K` with respect to the smooth divisor
   stratification `{𝔸²_K, 𝔸¹_K}`, together with concrete positive and negative examples for
   `IsTransversalPair`, `IsSingularSupport`, and `IsConormalTo`.

## Main definitions

* `PaperLib.AlgebraicGeometry.Microlocal.IsEmbeddedSingularSupport`: embedded singular support on
  singular schemes via closed embeddings.
* `PaperLib.AlgebraicGeometry.Microlocal.affinePlaneOver`, `affinePlaneOrigin`, `xAxisIncl`,
  `beilinsonHorizontalCovector`, `cotangentLineAt`, `beilinsonHorizontalLineCotangent`,
  `beilinsonStratificationDomain`, `beilinsonStratification`: affine-plane horizontal-covector
  geometry.

## Main results

* `PaperLib.AlgebraicGeometry.Microlocal.isRegularLocalRing_quotient_map_maximalIdeal_and_dim`,
  `PaperLib.AlgebraicGeometry.Microlocal.smooth_of_isCodiffInjective`,
  `PaperLib.AlgebraicGeometry.Microlocal.smooth_iff_isCodiffInjective`,
  `PaperLib.AlgebraicGeometry.Microlocal.isTransversalPair_zeroSection_iff`,
  `PaperLib.AlgebraicGeometry.Microlocal.isTransversalPair_zeroSection_iff_smooth`,
  `PaperLib.AlgebraicGeometry.Microlocal.isTransversalPair_top_iff_isCodiffInjective_lift`,
  `PaperLib.AlgebraicGeometry.Microlocal.isTransversalPair_top_iff_smooth_lift`.
* `PaperLib.AlgebraicGeometry.Microlocal.zero_mem_of_isConicalCotangent_of_nonempty`,
  `PaperLib.AlgebraicGeometry.Microlocal.isSingularSupport_mono_of_imp`,
  `PaperLib.AlgebraicGeometry.Microlocal.isSingularSupport_iSup_of_iff`,
  `PaperLib.AlgebraicGeometry.Microlocal.isSingularSupport_sup_of_iff`,
  `PaperLib.AlgebraicGeometry.Microlocal.isTransversalPair_comp_of_isSourceTransversal`,
  `PaperLib.AlgebraicGeometry.Microlocal.isMicrosupportedOn_pullback`,
  `PaperLib.AlgebraicGeometry.Microlocal.isSingularSupport_pullback_le`,
  `PaperLib.AlgebraicGeometry.Microlocal.isSingularSupport_pullback_eq_of_isIso`.
* `PaperLib.AlgebraicGeometry.Microlocal.isEmbeddedSingularSupport_iff`,
  `PaperLib.AlgebraicGeometry.Microlocal.cotangentPushforward_cotangentOrbit_eq_of_isModHom`,
  `PaperLib.AlgebraicGeometry.Microlocal.cotangentOrbit_embedded_induction_bound`.
* `PaperLib.AlgebraicGeometry.Microlocal.not_isConormalTo_beilinsonHorizontalLineCotangent`,
  `PaperLib.AlgebraicGeometry.Microlocal.isSingularSupport_isCodiffInjective_zeroSection`.

## References

* M. Kashiwara, P. Schapira, *Sheaves on Manifolds*, Springer (1990),
  DOI `10.1007/978-3-662-02661-8`.
* M. Kashiwara, *D-Modules and Microlocal Calculus*, AMS (2002).
* T. Saito, *The characteristic cycle and the singular support of a constructible sheaf*,
  Invent. Math. 207 (2017), 597–695, DOI `10.1007/s00222-016-0675-3`.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj ModObj Polynomial

namespace PaperLib.AlgebraicGeometry.Microlocal

attribute [local instance] Over.cartesianMonoidalCategory Over.braidedCategory

universe u v

/-! ### Part 1: Regular local quotients and smoothness–codifferential equivalence -/

section SmoothnessEquivalence

private theorem regularLocalRing_quotient_map_maximalIdeal_aux :
    ∀ (d : ℕ) {R : Type u} {S : Type v} [CommRing R] [CommRing S]
      [IsRegularLocalRing R] [IsRegularLocalRing S] [Algebra R S]
      [IsLocalHom (algebraMap R S)],
      (IsLocalRing.maximalIdeal R).spanFinrank = d →
      Function.Surjective (IsLocalRing.ResidueField.map (algebraMap R S)) →
      (∀ r ∈ IsLocalRing.maximalIdeal R,
        algebraMap R S r ∈ IsLocalRing.maximalIdeal S ^ 2 →
        r ∈ IsLocalRing.maximalIdeal R ^ 2) →
      IsRegularLocalRing (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S)) ∧
        ringKrullDim S = ringKrullDim R +
          ringKrullDim (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S)) := by
  intro d; induction d with
  | zero =>
    intro R S _ _ _ _ _ _ hd _ _
    have hbot : IsLocalRing.maximalIdeal R = ⊥ :=
      (Submodule.spanFinrank_eq_zero_iff_eq_bot
        (IsLocalRing.maximalIdeal R).fg_of_isNoetherianRing).mp hd
    let e : (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S)) ≃+* S :=
      (Ideal.quotEquivOfEq (by rw [hbot, Ideal.map_bot])).trans (RingEquiv.quotientBot S)
    refine ⟨.of_ringEquiv e.symm, ?_⟩
    rw [ringKrullDim_eq_of_ringEquiv e, ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R),
      hd, Nat.cast_zero, zero_add]
  | succ k ih =>
    intro R S _ _ _ _ _ _ hd hres hcot
    have hnot : ¬ IsLocalRing.maximalIdeal R ≤ IsLocalRing.maximalIdeal R ^ 2 := fun hle ↦ by
      have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson (IsLocalRing.maximalIdeal R) _
        (IsLocalRing.maximalIdeal R).fg_of_isNoetherianRing
        (by simpa only [_root_.smul_eq_mul, ← pow_two] using hle)
        (by rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top])
      have h0 := (Submodule.spanFinrank_eq_zero_iff_eq_bot
        (IsLocalRing.maximalIdeal R).fg_of_isNoetherianRing).mpr hbot
      omega
    obtain ⟨x, hxm, hx2⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
    have hx0 : x ≠ 0 := fun h ↦ hx2 (h ▸ zero_mem _)
    let y : S := algebraMap R S x
    have hym : y ∈ IsLocalRing.maximalIdeal S :=
      IsLocalRing.map_maximalIdeal_le _ (Ideal.mem_map_of_mem _ hxm)
    have hy2 : y ∉ IsLocalRing.maximalIdeal S ^ 2 := fun hy ↦ hx2 (hcot x hxm hy)
    have hy0 : y ≠ 0 := fun h ↦ hy2 (h ▸ zero_mem _)
    let I : Ideal R := Ideal.span {x}; let J : Ideal S := Ideal.span {y}
    let R' := R ⧸ I; let S' := S ⧸ J
    have _ : IsRegularLocalRing R' := TauCeti.IsRegularLocalRing.quotient_span_singleton hxm hx2
    have _ : IsRegularLocalRing S' := TauCeti.IsRegularLocalRing.quotient_span_singleton hym hy2
    have hdropR : (IsLocalRing.maximalIdeal R').spanFinrank + 1 =
        (IsLocalRing.maximalIdeal R).spanFinrank :=
      TauCeti.IsRegularLocalRing.spanFinrank_maximalIdeal_quotient_span_singleton_add_one hx0
    have hdropS : (IsLocalRing.maximalIdeal S').spanFinrank + 1 =
        (IsLocalRing.maximalIdeal S).spanFinrank :=
      TauCeti.IsRegularLocalRing.spanFinrank_maximalIdeal_quotient_span_singleton_add_one hy0
    have hIJ : I ≤ J.comap (algebraMap R S) :=
      (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span rfl)
    let _ : Algebra R' S' := (Ideal.quotientMap J (algebraMap R S) hIJ).toAlgebra
    have hmaxI : (IsLocalRing.maximalIdeal R).map (Ideal.Quotient.mk I) =
        IsLocalRing.maximalIdeal R' :=
      IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    have hmaxJ : (IsLocalRing.maximalIdeal S).map (Ideal.Quotient.mk J) =
        IsLocalRing.maximalIdeal S' :=
      IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
    have _ : IsLocalHom (algebraMap R' S') := ⟨fun a ha ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      have hns : algebraMap R S r ∉ IsLocalRing.maximalIdeal S := fun hm ↦
        (IsLocalRing.notMem_maximalIdeal.mpr ha) (hmaxJ ▸ Ideal.mem_map_of_mem _ hm)
      have hnr : r ∉ IsLocalRing.maximalIdeal R := fun hm ↦
        hns (IsLocalRing.map_maximalIdeal_le _ (Ideal.mem_map_of_mem _ hm))
      exact (IsLocalRing.notMem_maximalIdeal.mp hnr).map (Ideal.Quotient.mk I)⟩
    have hres' : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap R' S')) := by
      intro z; obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective z
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
      obtain ⟨r, hr⟩ := hres (IsLocalRing.residue S s)
      obtain ⟨r0, rfl⟩ := IsLocalRing.residue_surjective r
      refine ⟨IsLocalRing.residue R' (Ideal.Quotient.mk I r0), ?_⟩
      rw [IsLocalRing.ResidueField.map_residue]
      have hdiff : algebraMap R S r0 - s ∈ IsLocalRing.maximalIdeal S := by
        rw [← IsLocalRing.residue_eq_zero_iff, map_sub, ← IsLocalRing.ResidueField.map_residue,
          hr, sub_self]
      have hdiff' : Ideal.Quotient.mk J (algebraMap R S r0) - Ideal.Quotient.mk J s ∈
          IsLocalRing.maximalIdeal S' := by
        rw [← map_sub, ← hmaxJ]; exact Ideal.mem_map_of_mem _ hdiff
      exact sub_eq_zero.mp ((IsLocalRing.residue_eq_zero_iff _).mpr hdiff')
    have hcot' : ∀ a ∈ IsLocalRing.maximalIdeal R',
        algebraMap R' S' a ∈ IsLocalRing.maximalIdeal S' ^ 2 →
        a ∈ IsLocalRing.maximalIdeal R' ^ 2 := by
      intro a ha hfa; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      have hrm : r ∈ IsLocalRing.maximalIdeal R := by
        obtain ⟨r1, hr1, hr1eq⟩ :=
          (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp (hmaxI.symm ▸ ha)
        have hsubm : r - r1 ∈ IsLocalRing.maximalIdeal R :=
          ((Ideal.span_singleton_le_iff_mem _).mpr hxm) (Ideal.Quotient.eq.mp hr1eq.symm)
        simpa using add_mem hsubm hr1
      obtain ⟨w, hw, hwEq⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp
        (show Ideal.Quotient.mk J (algebraMap R S r) ∈
          (IsLocalRing.maximalIdeal S ^ 2).map (Ideal.Quotient.mk J) by
            rw [Ideal.map_pow, hmaxJ]; exact hfa)
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp hwEq.symm)
      obtain ⟨c, hc⟩ := hres (IsLocalRing.residue S s)
      obtain ⟨c0, rfl⟩ := IsLocalRing.residue_surjective c
      have hsm : s - algebraMap R S c0 ∈ IsLocalRing.maximalIdeal S := by
        rw [← IsLocalRing.residue_eq_zero_iff, map_sub, ← IsLocalRing.ResidueField.map_residue,
          hc, sub_self]
      have hsq : algebraMap R S (r - c0 * x) ∈ IsLocalRing.maximalIdeal S ^ 2 := by
        have hid : algebraMap R S (r - c0 * x) = w + (s - algebraMap R S c0) * y := by
          rw [map_sub, map_mul]; change algebraMap R S r - algebraMap R S c0 * y = _
          rw [show algebraMap R S r = w + s * y by
            simpa [add_comm] using eq_add_of_sub_eq hs.symm]; ring
        rw [hid]; exact add_mem hw (by rw [pow_two]; exact Ideal.mul_mem_mul hsm hym)
      have hr2 := hcot _ (sub_mem hrm (Ideal.mul_mem_left _ _ hxm)) hsq
      have hmk : Ideal.Quotient.mk I r = Ideal.Quotient.mk I (r - c0 * x) := Ideal.Quotient.eq.mpr
        (by simpa [sub_sub_cancel] using Ideal.mul_mem_left I c0 (Ideal.subset_span rfl))
      rw [hmk, ← hmaxI, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hr2
    obtain ⟨hreg', hdim'⟩ := ih (by omega : (IsLocalRing.maximalIdeal R').spanFinrank = k) hres'
      hcot'
    have hJle : J ≤ (IsLocalRing.maximalIdeal R).map (algebraMap R S) :=
      (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ hxm)
    have hmapEq : (IsLocalRing.maximalIdeal R').map (algebraMap R' S') =
        ((IsLocalRing.maximalIdeal R).map (algebraMap R S)).map (Ideal.Quotient.mk J) := by
      rw [← hmaxI, Ideal.map_map, Ideal.map_map]; congr 1
    let e := (Ideal.quotEquivOfEq hmapEq).trans (DoubleQuot.quotQuotEquivQuotOfLE hJle)
    refine ⟨.of_ringEquiv e, ?_⟩
    rw [← ringKrullDim_eq_of_ringEquiv e, ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R),
      ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := S), ← hdropR, ← hdropS,
      ← IsRegularLocalRing.spanFinrank_maximalIdeal
        (R := S' ⧸ (IsLocalRing.maximalIdeal R').map (algebraMap R' S'))]
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R'),
      ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := S'),
      ← IsRegularLocalRing.spanFinrank_maximalIdeal
        (R := S' ⧸ (IsLocalRing.maximalIdeal R').map (algebraMap R' S'))] at hdim'
    have hnat : (IsLocalRing.maximalIdeal S').spanFinrank =
        (IsLocalRing.maximalIdeal R').spanFinrank +
          (IsLocalRing.maximalIdeal (S' ⧸ (IsLocalRing.maximalIdeal R').map
            (algebraMap R' S'))).spanFinrank := by exact_mod_cast hdim'
    norm_cast; omega

/-- If `R → S` is a local homomorphism of regular local rings inducing a bijective residue-field
map and an injective map `𝔪_R / 𝔪_R² → 𝔪_S / 𝔪_S²` on Zariski cotangent spaces, then the closed
fiber `S ⧸ 𝔪_R S` is a regular local ring and `dim S = dim R + dim (S ⧸ 𝔪_R S)`. -/
theorem isRegularLocalRing_quotient_map_maximalIdeal_and_dim
    {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [IsRegularLocalRing R] [IsRegularLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    (hres : Function.Bijective (IsLocalRing.ResidueField.map (algebraMap R S)))
    (hinj : Function.Injective ((IsLocalRing.maximalIdeal R).mapCotangent
      (IsLocalRing.maximalIdeal S) (Algebra.ofId R S)
      fun _ hm ↦ IsLocalRing.map_maximalIdeal_le (algebraMap R S)
        (Ideal.mem_map_of_mem (Algebra.ofId R S).toRingHom hm))) :
    IsRegularLocalRing (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S)) ∧
      ringKrullDim S = ringKrullDim R +
        ringKrullDim (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S)) :=
  regularLocalRing_quotient_map_maximalIdeal_aux (IsLocalRing.maximalIdeal R).spanFinrank rfl
    hres.2 fun r hr hfr ↦ by
    refine ((IsLocalRing.maximalIdeal R).toCotangent_eq_zero ⟨r, hr⟩).mp (hinj ?_)
    have hmap := Ideal.mapCotangent_toCotangent (IsLocalRing.maximalIdeal R)
      (IsLocalRing.maximalIdeal S) (Algebra.ofId R S)
      (fun _ hm ↦ IsLocalRing.map_maximalIdeal_le (algebraMap R S)
        (Ideal.mem_map_of_mem (Algebra.ofId R S).toRingHom hm)) ⟨r, hr⟩
    rw [hmap, map_zero, Ideal.toCotangent_eq_zero]
    exact hfr

private theorem formallySmooth_of_isRegularLocalRing_localHom
    {R S P : Type u} [CommRing R] [CommRing S] [CommRing P]
    [Algebra R S] [Algebra R P] [Algebra P S] [IsScalarTower R P S]
    (M : Submonoid P) [IsLocalization M S] [Algebra.FinitePresentation R P]
    [IsRegularLocalRing R] [IsRegularLocalRing S] [IsLocalHom (algebraMap R S)]
    (hres : Function.Bijective (IsLocalRing.ResidueField.map (algebraMap R S)))
    (hcot : ∀ r ∈ IsLocalRing.maximalIdeal R,
      algebraMap R S r ∈ IsLocalRing.maximalIdeal S ^ 2 → r ∈ IsLocalRing.maximalIdeal R ^ 2) :
    Algebra.FormallySmooth R S := by
  obtain ⟨hregQ, hdimQ⟩ := regularLocalRing_quotient_map_maximalIdeal_aux
    (IsLocalRing.maximalIdeal R).spanFinrank rfl hres.2 hcot
  have _ : Module.Flat R S := TauCeti.Algebra.flat_of_isCohenMacaulay
    TauCeti.IsRegularLocalRing.isCohenMacaulay hdimQ
  have _ : Algebra.EssFiniteType R S :=
    have _ : Algebra.EssFiniteType P S := .of_isLocalization S M; .comp R P S
  let F := TensorProduct R (IsLocalRing.ResidueField R) S
  have _ : IsRegularLocalRing F := .of_ringEquiv
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S (IsLocalRing.maximalIdeal R)).toRingEquiv
  let incR := (Algebra.TensorProduct.includeRight (R := R) (A := IsLocalRing.ResidueField R)
    (B := S)).toRingHom
  have hincSurj : Function.Surjective incR :=
    TensorProduct.mk_surjective _ _ _ IsLocalRing.residue_surjective
  have _ : IsLocalHom incR := IsLocalHom.of_surjective _ hincSurj
  have hresF_surj : Function.Surjective (IsLocalRing.ResidueField.map incR) :=
    Ideal.Quotient.lift_surjective_of_surjective _ _ (IsLocalRing.residue_surjective.comp hincSurj)
  have hresF_bij : Function.Bijective
      (algebraMap (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField F)) := by
    have hcomp : algebraMap (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField F) =
        (IsLocalRing.ResidueField.map incR).comp
          (IsLocalRing.ResidueField.map (algebraMap R S)) := by
      apply Ideal.Quotient.ringHom_ext; ext r
      change IsLocalRing.residue F (TensorProduct.tmul R (IsLocalRing.residue R r) (1 : S)) =
        IsLocalRing.residue F (TensorProduct.tmul R (1 : IsLocalRing.ResidueField R)
          (algebraMap R S r))
      rw [show TensorProduct.tmul R (IsLocalRing.residue R r) (1 : S) =
          TensorProduct.tmul R (1 : IsLocalRing.ResidueField R) (algebraMap R S r) by
        simpa only [IsLocalRing.ResidueField.algebraMap_eq] using
          Algebra.TensorProduct.tmul_one_eq_one_tmul (R := R) (A := IsLocalRing.ResidueField R)
            (B := S) r]
    rw [hcomp]; exact ⟨RingHom.injective _, hresF_surj.comp hres.2⟩
  have _ : Algebra.FormallySmooth (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField F) :=
    RingHom.formallySmooth_algebraMap.mp (RingHom.FormallySmooth.of_bijective hresF_bij)
  have _ : Algebra.FormallySmooth (IsLocalRing.ResidueField R) F :=
    TauCeti.formallySmooth_of_isRegularLocalRing
  exact Algebra.FormallySmooth.of_formallySmooth_residueField_tensor M

variable {K : Type u} [Field K] {X Y Z : Over (Spec (.of K))}

/-- Over an algebraically closed field `K`, a `K`-morphism `f : U ⟶ Y` between smooth
`K`-schemes whose codifferential is injective at every `K`-rational point is smooth. -/
theorem smooth_of_isCodiffInjective [IsAlgClosed K] {U Y : Over (Spec (.of K))}
    [Smooth U.hom] [Smooth Y.hom] {f : U ⟶ Y} (hf : IsCodiffInjective f) :
    Smooth f.left := by
  have _ : LocallyOfFinitePresentation f.left :=
    locallyOfFinitePresentation_of_comp f.left Y.hom (hfg := by rw [Over.w f]; infer_instance)
  have _ : IsLocallyNoetherian (Spec (.of K)) := isLocallyNoetherian_Spec.mpr inferInstance
  have _ : IsLocallyNoetherian U.left := LocallyOfFiniteType.isLocallyNoetherian U.hom
  have _ : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have _ : IsRegularRing (CommRingCat.of K) := inferInstance
  have _ (u : U.left) : IsRegularLocalRing (U.left.presheaf.stalk u) :=
    TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth U.hom u
  have _ (y : Y.left) : IsRegularLocalRing (Y.left.presheaf.stalk y) :=
    TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth Y.hom y
  have _ : JacobsonSpace U.left := LocallyOfFiniteType.jacobsonSpace U.hom
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← TopologicalSpace.Opens.coe_eq_univ,
    ← not_ne_iff, ← Set.nonempty_compl]
  intro hne
  obtain ⟨u, hu, huc⟩ :=
    nonempty_inter_closedPoints hne f.left.smoothLocus.2.isClosed_compl.isLocallyClosed
  apply hu
  let x : 𝟙_ (Over (Spec (.of K))) ⟶ U :=
    Over.homMk (pointOfClosedPoint U.hom u huc) (pointOfClosedPoint_comp U.hom u huc)
  rw [← pointOfClosedPoint_apply U.hom u huc _]
  change pointedBasePoint x ∈ f.left.smoothLocus; rw [Scheme.Hom.mem_smoothLocus]
  obtain ⟨VY, hVY, hfxVY, -⟩ := exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top (f.left (pointedBasePoint x)))
  obtain ⟨VU, hVU, hxVU, hVU_le⟩ :=
    exists_isAffineOpen_mem_and_subset (f.left.mem_preimage.mpr hfxVY)
  let _ : Algebra Γ(Y.left, VY) Γ(U.left, VU) := (f.left.appLE VY VU hVU_le).hom.toAlgebra
  have _ : Algebra.FinitePresentation Γ(Y.left, VY) Γ(U.left, VU) :=
    f.left.finitePresentation_appLE hVY hVU hVU_le
  let p := (hVY.primeIdealOf ⟨f.left (pointedBasePoint x), hVU_le hxVU⟩).asIdeal
  let q := (hVU.primeIdealOf ⟨pointedBasePoint x, hxVU⟩).asIdeal
  have _ : q.LiesOver p :=
    ⟨congr($(IsAffineOpen.comap_primeIdealOf_appLE VY hVY VU hVU hVU_le hxVU).1).symm⟩
  let Rp := Localization.AtPrime p
  let Sp := Localization (Algebra.algebraMapSubmonoid Γ(U.left, VU) p.primeCompl)
  let Sq := Localization.AtPrime q
  let _ : Algebra Rp Sq := Localization.AtPrime.algebraOfLiesOver p q
  let gSpSq : Sp →ₐ[Γ(U.left, VU)] Sq := IsLocalization.liftAlgHom
    (M := Algebra.algebraMapSubmonoid Γ(U.left, VU) p.primeCompl) (f := Algebra.ofId _ _) (by
      rintro ⟨_, a, ha, rfl⟩
      exact IsLocalization.map_units (M := q.primeCompl) Sq
        ⟨algebraMap _ _ a, fun hq ↦ ha ((q.over_def p).symm ▸ hq)⟩)
  let _ : Algebra Sp Sq := gSpSq.toRingHom.toAlgebra
  have _ : IsScalarTower Γ(U.left, VU) Sp Sq := .of_algebraMap_eq' gSpSq.comp_algebraMap.symm
  have _ : IsScalarTower Γ(Y.left, VY) Sp Sq := .to₁₃₄ _ Γ(U.left, VU) _ _
  have _ : IsScalarTower Rp Sp Sq := .of_algebraMap_eq' <|
    IsLocalization.ringHom_ext p.primeCompl (by simp only [RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq])
  have _ : IsLocalization (Algebra.algebraMapSubmonoid Sp q.primeCompl) Sq :=
    .isLocalization_of_submonoid_le _ _ (Algebra.algebraMapSubmonoid Γ(U.left, VU) p.primeCompl) _
      (by rintro _ ⟨a, ha, rfl⟩; exact fun hq ↦ ha ((q.over_def p).symm ▸ hq))
  have _ : Algebra.FinitePresentation Rp Sp :=
    have _ : Algebra.IsPushout Γ(Y.left, VY) Rp Γ(U.left, VU) Sp :=
      .symm <| Algebra.isPushout_of_isLocalization p.primeCompl _ _ _
    .equiv (Algebra.IsPushout.equiv Γ(Y.left, VY) Rp Γ(U.left, VU) Sp)
  let isoA := IsAffineOpen.arrowStalkMapIso f.left VY hVY VU hVU hVU_le hxVU
  let eY : Y.left.presheaf.stalk (f.left (pointedBasePoint x)) ≃+* Rp :=
    (Arrow.leftFunc.mapIso isoA).commRingCatIsoToRingEquiv
  let eU : U.left.presheaf.stalk (pointedBasePoint x) ≃+* Sq :=
    (Arrow.rightFunc.mapIso isoA).commRingCatIsoToRingEquiv
  have hcomm (r : Y.left.presheaf.stalk (f.left (pointedBasePoint x))) :
      algebraMap Rp Sq (eY r) = eU (f.left.stalkMap (pointedBasePoint x) r) := by
    rw [Localization.AtPrime.algebraMap_eq p q]; exact ConcreteCategory.congr_hom isoA.hom.w r
  have _ : IsRegularLocalRing Rp := .of_ringEquiv eY
  have _ : IsRegularLocalRing Sq := .of_ringEquiv eU
  have _ : IsLocalHom (algebraMap Rp Sq) := by
    rw [Localization.AtPrime.algebraMap_eq p q]; infer_instance
  have hstEq : f.left.stalkMap (pointedBasePoint x) = pointedStalkMap f rfl := by
    rw [pointedStalkMap_def]
    have hid : (Y.left.presheaf.stalkCongr
        (Inseparable.refl (f.left (pointedBasePoint x)))).hom = 𝟙 _ :=
      TopCat.Presheaf.stalk_hom_ext _ fun W hW ↦
        (TopCat.Presheaf.germ_stalkSpecializes Y.left.presheaf hW (specializes_refl _)).trans
          (Category.comp_id _).symm
    exact (Category.id_comp _).symm.trans (congrArg (· ≫ _) hid.symm)
  have hres_stalk : Function.Bijective
      (IsLocalRing.ResidueField.map (f.left.stalkMap (pointedBasePoint x)).hom) := by
    have htri : (pointedResidueFieldRingEquiv x).toRingHom.comp
        (IsLocalRing.ResidueField.map (f.left.stalkMap (pointedBasePoint x)).hom) =
        (pointedResidueFieldRingEquiv (x ≫ f)).toRingHom := by
      apply Ideal.Quotient.ringHom_ext; ext r
      change pointedResidueFieldRingEquiv x
          (IsLocalRing.residue _ (f.left.stalkMap (pointedBasePoint x) r)) =
        pointedResidueFieldRingEquiv (x ≫ f) (IsLocalRing.residue _ r)
      have hL := pointedResidueFieldRingEquiv_residue x (f.left.stalkMap (pointedBasePoint x) r)
      have hR := pointedResidueFieldRingEquiv_residue (x ≫ f) r
      rw [hL, hR, ConcreteCategory.congr_hom hstEq r]
      exact (pointedStalkEval_apply x _).symm.trans
        ((stalkClosedPointTo_pointedStalkMap f rfl r).trans (pointedStalkEval_apply (x ≫ f) r))
    refine ⟨RingHom.injective _, fun z ↦ ?_⟩
    obtain ⟨w, hw⟩ := (pointedResidueFieldRingEquiv (x ≫ f)).surjective
      (pointedResidueFieldRingEquiv x z)
    exact ⟨w, (pointedResidueFieldRingEquiv x).injective ((RingHom.congr_fun htri w).trans hw)⟩
  have hresRp : Function.Bijective (IsLocalRing.ResidueField.map (algebraMap Rp Sq)) := by
    have hsq : (IsLocalRing.ResidueField.map (algebraMap Rp Sq)).comp
        (IsLocalRing.ResidueField.mapEquiv eY).toRingHom =
        (IsLocalRing.ResidueField.mapEquiv eU).toRingHom.comp
          (IsLocalRing.ResidueField.map (f.left.stalkMap (pointedBasePoint x)).hom) := by
      apply Ideal.Quotient.ringHom_ext; ext r
      change IsLocalRing.residue Sq (algebraMap Rp Sq (eY r)) =
        IsLocalRing.residue Sq (eU (f.left.stalkMap (pointedBasePoint x) r))
      rw [hcomm r]
    refine ⟨RingHom.injective _, fun z ↦ ?_⟩
    obtain ⟨w, hw⟩ := hres_stalk.2 ((IsLocalRing.ResidueField.mapEquiv eU).symm z)
    exact ⟨IsLocalRing.ResidueField.mapEquiv eY w, (RingHom.congr_fun hsq w).trans (by simp [hw])⟩
  have hcotRp : ∀ r ∈ IsLocalRing.maximalIdeal Rp,
      algebraMap Rp Sq r ∈ IsLocalRing.maximalIdeal Sq ^ 2 →
      r ∈ IsLocalRing.maximalIdeal Rp ^ 2 := by
    intro r hr hfr; let r0 := eY.symm r
    have hr0 : r0 ∈ IsLocalRing.maximalIdeal _ :=
      (IsLocalRing.map_maximalIdeal_of_surjective eY.symm.toRingHom eY.symm.surjective) ▸
        Ideal.mem_map_of_mem _ hr
    have hfr0 : f.left.stalkMap (pointedBasePoint x) r0 ∈
        IsLocalRing.maximalIdeal (U.left.presheaf.stalk (pointedBasePoint x)) ^ 2 := by
      rw [← IsLocalRing.map_maximalIdeal_of_surjective eU.symm.toRingHom eU.symm.surjective,
        ← Ideal.map_pow]
      have h2 := Ideal.mem_map_of_mem eU.symm.toRingHom
        ((show eU (f.left.stalkMap (pointedBasePoint x) r0) = algebraMap Rp Sq r by
          rw [← hcomm r0, RingEquiv.apply_symm_apply]).symm ▸ hfr)
      change eU.symm (eU _) ∈ _ at h2; rwa [RingEquiv.symm_apply_apply] at h2
    have hcot0 : (IsLocalRing.maximalIdeal _).toCotangent ⟨r0, hr0⟩ = 0 := by
      have himg : pointedCotangentMap f rfl ((pointedCotangentLinearEquiv (x ≫ f)).symm
          ((IsLocalRing.maximalIdeal _).toCotangent ⟨r0, hr0⟩)) = 0 := by
        apply (pointedCotangentLinearEquiv x).injective
        rw [pointedCotangentMap_toCotangent, map_zero, Ideal.toCotangent_eq_zero]
        have hst_apply : pointedStalkMap f rfl r0 = f.left.stalkMap (pointedBasePoint x) r0 :=
          (ConcreteCategory.congr_hom hstEq r0).symm
        change pointedStalkMap f rfl r0 ∈ _
        rw [hst_apply]
        exact hfr0
      have h1 := congrArg (pointedCotangentLinearEquiv (x ≫ f))
        ((isCodiffInjectiveAt_iff f x).mp ((isCodiffInjective_iff f).mp hf x)
          (himg.trans (map_zero _).symm))
      rwa [LinearEquiv.apply_symm_apply, map_zero] at h1
    rw [← eY.apply_symm_apply r,
      ← IsLocalRing.map_maximalIdeal_of_surjective eY.toRingHom eY.surjective, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem eY.toRingHom ((Ideal.toCotangent_eq_zero _ _).mp hcot0)
  rw [RingHom.FormallySmooth.respectsIso.arrow_mk_iso_iff isoA]
  exact Localization.AtPrime.algebraMap_eq p q ▸ RingHom.formallySmooth_algebraMap.mpr
    (formallySmooth_of_isRegularLocalRing_localHom
      (Algebra.algebraMapSubmonoid Sp q.primeCompl) hresRp hcotRp)

/-- Over an algebraically closed field `K`, a morphism `f : U ⟶ Y` between smooth `K`-schemes is
smooth if and only if its codifferential is injective at every `K`-rational point. -/
theorem smooth_iff_isCodiffInjective [IsAlgClosed K] {U Y : Over (Spec (.of K))}
    [Smooth U.hom] [Smooth Y.hom] (f : U ⟶ Y) :
    Smooth f.left ↔ IsCodiffInjective f :=
  ⟨fun _ ↦ isCodiffInjective_of_smooth f, smooth_of_isCodiffInjective⟩

/-- A test pair `(h, f)` is transversal to the zero section `cotangentZeroSection X` if and only
if `f` has injective codifferential. -/
theorem isTransversalPair_zeroSection_iff {U Y : Over (Spec (.of K))} (h : U ⟶ X) (f : U ⟶ Y) :
    IsTransversalPair h f (cotangentZeroSection X) ↔ IsCodiffInjective f := by
  rw [isTransversalPair_iff, cotangentPullback_zeroSection, isTargetTransversal_zeroSection_iff]
  exact ⟨And.right, fun hf ↦ ⟨isSourceTransversal_zeroSection h, hf⟩⟩

/-- Over an algebraically closed field `K`, for smooth `K`-schemes `U` and `Y`, a test pair
`(h, f)` is transversal to `cotangentZeroSection X` if and only if `f` is smooth. -/
theorem isTransversalPair_zeroSection_iff_smooth [IsAlgClosed K] {U X Y : Over (Spec (.of K))}
    [Smooth U.hom] [Smooth Y.hom] (h : U ⟶ X) (f : U ⟶ Y) :
    IsTransversalPair h f (cotangentZeroSection X) ↔ Smooth f.left :=
  (isTransversalPair_zeroSection_iff h f).trans (smooth_iff_isCodiffInjective f).symm

private theorem pointedTangentMap_lift_surjective_iff {U : Over (Spec (.of K))}
    (h : U ⟶ X) (f : U ⟶ Y) (u : 𝟙_ (Over (Spec (.of K))) ⟶ U) :
    Function.Surjective (pointedTangentMap (x₀ := u) (lift h f) rfl) ↔
      ∀ (vX : PointedTangentSpace (u ≫ h)) (vY : PointedTangentSpace (u ≫ f)),
        ∃ v : PointedTangentSpace u,
          pointedTangentMap h rfl v = vX ∧ pointedTangentMap f rfl v = vY := by
  constructor
  · intro hs vX vY
    let pX := pointedTangentDualNumberEquiv (u ≫ h) vX
    let pY := pointedTangentDualNumberEquiv (u ≫ f) vY
    have hsec : dualNumberZeroSection K ≫ lift pX.1 pY.1 = u ≫ lift h f := by
      ext <;> simp [pX.2, pY.2]
    obtain ⟨v, hv⟩ :=
      hs ((pointedTangentDualNumberEquiv (u ≫ lift h f)).symm ⟨lift pX.1 pY.1, hsec⟩)
    have hvEq : (pointedTangentDualNumberEquiv (u ≫ lift h f)
        (pointedTangentMap (x₀ := u) (lift h f) rfl v)).1 = lift pX.1 pY.1 := by
      simpa [hv] using congrArg Subtype.val
        ((pointedTangentDualNumberEquiv (u ≫ lift h f)).apply_symm_apply ⟨lift pX.1 pY.1, hsec⟩)
    refine ⟨v, ?_, ?_⟩
    · apply (pointedTangentDualNumberEquiv (u ≫ h)).injective; apply PointedDualNumberHom.ext
      rw [pointedTangentDualNumberEquiv_naturality]
      simpa [Category.assoc, pointedTangentDualNumberEquiv_naturality] using
        congrArg (· ≫ fst X Y) hvEq
    · apply (pointedTangentDualNumberEquiv (u ≫ f)).injective; apply PointedDualNumberHom.ext
      rw [pointedTangentDualNumberEquiv_naturality]
      simpa [Category.assoc, pointedTangentDualNumberEquiv_naturality] using
        congrArg (· ≫ snd X Y) hvEq
  · intro hs w
    let pt := pointedTangentDualNumberEquiv (u ≫ lift h f) w
    have hsecX : dualNumberZeroSection K ≫ (pt.1 ≫ fst X Y) = u ≫ h := by
      rw [← Category.assoc, pt.2, Category.assoc, lift_fst]
    have hsecY : dualNumberZeroSection K ≫ (pt.1 ≫ snd X Y) = u ≫ f := by
      rw [← Category.assoc, pt.2, Category.assoc, lift_snd]
    obtain ⟨v, hvX, hvY⟩ := hs
      ((pointedTangentDualNumberEquiv (u ≫ h)).symm ⟨pt.1 ≫ fst X Y, hsecX⟩)
      ((pointedTangentDualNumberEquiv (u ≫ f)).symm ⟨pt.1 ≫ snd X Y, hsecY⟩)
    refine ⟨v, (pointedTangentDualNumberEquiv (u ≫ lift h f)).injective ?_⟩
    apply PointedDualNumberHom.ext; rw [pointedTangentDualNumberEquiv_naturality]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← pointedTangentDualNumberEquiv_naturality h rfl v, hvX]
      exact congrArg Subtype.val
        ((pointedTangentDualNumberEquiv (u ≫ h)).apply_symm_apply ⟨pt.1 ≫ fst X Y, hsecX⟩)
    · rw [Category.assoc, lift_snd, ← pointedTangentDualNumberEquiv_naturality f rfl v, hvY]
      exact congrArg Subtype.val
        ((pointedTangentDualNumberEquiv (u ≫ f)).apply_symm_apply ⟨pt.1 ≫ snd X Y, hsecY⟩)

/-- A test pair `(h, f)` is transversal to `⊤` if and only if `lift h f : U ⟶ X ⊗ Y` has
injective codifferential at every `K`-rational point. -/
theorem isTransversalPair_top_iff_isCodiffInjective_lift {U : Over (Spec (.of K))}
    (h : U ⟶ X) (f : U ⟶ Y) :
    IsTransversalPair h f ⊤ ↔ IsCodiffInjective (lift h f) := by
  have htop : IsTransversalPair h f ⊤ ↔ ∀ (u : 𝟙_ (Over (Spec (.of K))) ⟶ U),
      Function.Injective (LinearMap.coprod (pointedCotangentMap (x₀ := u) h rfl)
        (pointedCotangentMap (x₀ := u) f rfl)) := by
    rw [isTransversalPair_iff, isSourceTransversal_iff, isTargetTransversal_iff]
    simp only [isSourceTransversalAt_iff, isTargetTransversalAt_iff, mem_cotangentPullback]
    constructor
    · rintro ⟨hh, hf⟩ u ⟨ωX₁, ωY₁⟩ ⟨ωX₂, ωY₂⟩ hEq
      have h0 : pointedCotangentMap h rfl (ωX₁ - ωX₂) +
          pointedCotangentMap f rfl (ωY₁ - ωY₂) = 0 := by
        have hsub : LinearMap.coprod (pointedCotangentMap h rfl) (pointedCotangentMap f rfl)
            (ωX₁ - ωX₂, ωY₁ - ωY₂) = 0 := by
          change LinearMap.coprod _ _ ((ωX₁, ωY₁) - (ωX₂, ωY₂)) = 0; rw [map_sub, hEq, sub_self]
        simpa using hsub
      have hY : ωY₁ - ωY₂ = 0 := hf u (ωY₁ - ωY₂) ⟨-(ωX₁ - ωX₂), trivial, by
        rw [map_neg]; exact neg_eq_iff_add_eq_zero.mpr h0⟩
      have hX : ωX₁ - ωX₂ = 0 := hh u (ωX₁ - ωX₂) trivial (by simpa [hY] using h0)
      exact Prod.ext (sub_eq_zero.mp hX) (sub_eq_zero.mp hY)
    · intro hinj
      refine ⟨fun u ωX _ h0 ↦ congrArg Prod.fst (hinj u (show LinearMap.coprod _ _
          (ωX, (0 : PointedCotangentSpace (u ≫ f))) = LinearMap.coprod _ _ (0, 0) by
            simpa using h0)),
        fun u ωY ⟨ωX, _, hEq⟩ ↦ congrArg Prod.snd (hinj u (show LinearMap.coprod _ _
          (-ωX, ωY) = LinearMap.coprod _ _ (0, 0) by simp [hEq]))⟩
  rw [htop, isCodiffInjective_iff]
  refine forall_congr' fun u ↦ ?_
  rw [isCodiffInjectiveAt_iff, isCodiffInjectiveAt_iff_surjective_pointedTangentMap,
    pointedTangentMap_lift_surjective_iff, ← LinearMap.dualMap_surjective_iff]
  let S := LinearMap.coprod (pointedCotangentMap (x₀ := u) h rfl)
    (pointedCotangentMap (x₀ := u) f rfl)
  let eX := pointedTangentEval (u ≫ h); let eY := pointedTangentEval (u ≫ f)
  let eU := pointedTangentEval u
  have hdual (v : PointedTangentSpace u) :
      S.dualMap (eU v) = LinearMap.coprod (eX (pointedTangentMap h rfl v))
        (eY (pointedTangentMap f rfl v)) :=
    LinearMap.ext fun p ↦ by simp [S, eU, eX, eY, pointedTangentEval_pointedTangentMap]
  constructor
  · intro hsurj vX vY
    obtain ⟨ℓ, hℓ⟩ := hsurj (LinearMap.coprod (eX vX) (eY vY))
    let v : PointedTangentSpace u := eU.symm ℓ
    have hEq : LinearMap.coprod (eX (pointedTangentMap h rfl v))
        (eY (pointedTangentMap f rfl v)) = LinearMap.coprod (eX vX) (eY vY) := by
      rw [← hdual v]; dsimp only [v]; rw [LinearEquiv.apply_symm_apply]; exact hℓ
    refine ⟨v, ?_, ?_⟩
    · apply eX.injective; ext ωX
      simpa only [LinearMap.coprod_apply, map_zero, add_zero] using LinearMap.congr_fun hEq (ωX, 0)
    · apply eY.injective; ext ωY
      simpa only [LinearMap.coprod_apply, map_zero, zero_add] using LinearMap.congr_fun hEq (0, ωY)
  · intro hsurj φ
    obtain ⟨v, hvX, hvY⟩ := hsurj (eX.symm (φ.comp (LinearMap.inl K _ _)))
      (eY.symm (φ.comp (LinearMap.inr K _ _)))
    refine ⟨eU v, LinearMap.ext fun ⟨ωX, ωY⟩ ↦ ?_⟩
    rw [hdual v, hvX, hvY, LinearMap.coprod_apply]
    have hX : eX (eX.symm (φ.comp (LinearMap.inl K _ _))) ωX = φ (ωX, 0) := by
      rw [LinearEquiv.apply_symm_apply]; rfl
    have hY : eY (eY.symm (φ.comp (LinearMap.inr K _ _))) ωY = φ (0, ωY) := by
      rw [LinearEquiv.apply_symm_apply]; rfl
    rw [hX, hY, ← map_add, show (ωX, 0) + (0, ωY) = (ωX, ωY) by ext <;> simp]

/-- Over an algebraically closed field `K`, for smooth `K`-schemes `U`, `X`, and `Y`, a test pair
`(h, f)` is transversal to `⊤` if and only if `lift h f : U ⟶ X ⊗ Y` is smooth. -/
theorem isTransversalPair_top_iff_smooth_lift [IsAlgClosed K] {U X Y : Over (Spec (.of K))}
    [Smooth U.hom] [Smooth X.hom] [Smooth Y.hom] (h : U ⟶ X) (f : U ⟶ Y) :
    IsTransversalPair h f ⊤ ↔ Smooth (lift h f).left := by
  have _ : Smooth (X ⊗ Y).hom := by
    change Smooth (pullback.fst X.hom Y.hom ≫ X.hom); infer_instance
  exact (isTransversalPair_top_iff_isCodiffInjective_lift h f).trans
    (smooth_iff_isCodiffInjective (lift h f)).symm

end SmoothnessEquivalence

/-! ### Part 2: Order-theoretic singular support functoriality -/

section SingularSupportFunctoriality

variable {K : Type u} [Field K] {X : Over (Spec (.of K))}
  {LA : ∀ {U Y : Over (Spec (.of K))}, (U ⟶ X) → (U ⟶ Y) → Prop}

/-- Every conical cotangent subset with a nonempty fiber at `x` contains `0` at `x`. -/
theorem zero_mem_of_isConicalCotangent_of_nonempty {C : CotangentSubset X}
    (hC : IsConicalCotangent C) {x : 𝟙_ (Over (Spec (.of K))) ⟶ X} (hne : (C x).Nonempty) :
    (0 : PointedCotangentSpace x) ∈ C x := by
  obtain ⟨ω, hω⟩ := hne; simpa using (isConicalCotangent_iff C).mp hC x ω 0 hω

/-- Monotonicity of singular support: if `LA₂ h f → LA₁ h f` for all pairs `(h, f)`, then
`S₁ ≤ S₂`. -/
theorem isSingularSupport_mono_of_imp
    {LA₁ LA₂ : ∀ {U Y : Over (Spec (.of K))}, (U ⟶ X) → (U ⟶ Y) → Prop}
    {S₁ S₂ : CotangentSubset X} (h₁ : IsSingularSupport LA₁ S₁) (h₂ : IsSingularSupport LA₂ S₂)
    (himp : ∀ {U Y : Over (Spec (.of K))} (h : U ⟶ X) (f : U ⟶ Y), LA₂ h f → LA₁ h f) :
    S₁ ≤ S₂ := by
  rw [isSingularSupport_iff] at h₁ h₂
  rw [isMicrosupportedOn_iff] at h₂
  exact h₁.2 S₂ ((isMicrosupportedOn_iff LA₁ S₂).mpr
    ⟨h₂.1.1, fun h f ht ↦ himp h f (h₂.1.2 h f ht)⟩)

/-- Singular support preserves arbitrary meets of local-acyclicity predicates as joins of
cotangent subsets. -/
theorem isSingularSupport_iSup_of_iff {I : Sort*}
    {LA_i : I → ∀ {U Y : Over (Spec (.of K))}, (U ⟶ X) → (U ⟶ Y) → Prop}
    {C : I → CotangentSubset X}
    (hiff : ∀ {U Y : Over (Spec (.of K))} (h : U ⟶ X) (f : U ⟶ Y), LA h f ↔ ∀ i, LA_i i h f)
    (hC : ∀ i, IsSingularSupport (LA_i i) (C i)) :
    IsSingularSupport LA (⨆ i, C i) := by
  rw [isSingularSupport_iff, isMicrosupportedOn_iff]
  refine ⟨⟨isConicalCotangent_iSup fun i ↦ (hC i).isConical, fun h f ht ↦
    (hiff h f).mpr fun i ↦ ((isMicrosupportedOn_iff _ _).mp
      ((isSingularSupport_iff _ _).mp (hC i)).1).2 h f (ht.mono (le_iSup C i))⟩, fun D hD ↦ ?_⟩
  rw [isMicrosupportedOn_iff] at hD
  exact iSup_le fun i ↦ ((isSingularSupport_iff _ _).mp (hC i)).2 D
    ((isMicrosupportedOn_iff _ _).mpr ⟨hD.1, fun h f ht ↦ ((hiff h f).mp (hD.2 h f ht)) i⟩)

/-- Binary specialization of `isSingularSupport_iSup_of_iff`. -/
theorem isSingularSupport_sup_of_iff
    {LA₁ LA₂ : ∀ {U Y : Over (Spec (.of K))}, (U ⟶ X) → (U ⟶ Y) → Prop}
    {C₁ C₂ : CotangentSubset X}
    (hiff : ∀ {U Y : Over (Spec (.of K))} (h : U ⟶ X) (f : U ⟶ Y),
      LA h f ↔ LA₁ h f ∧ LA₂ h f)
    (h₁ : IsSingularSupport LA₁ C₁) (h₂ : IsSingularSupport LA₂ C₂) :
    IsSingularSupport LA (C₁ ⊔ C₂) := by
  rw [isSingularSupport_iff, isMicrosupportedOn_iff]
  refine ⟨⟨isConicalCotangent_sup h₁.isConical h₂.isConical, fun h f ht ↦
    (hiff h f).mpr ⟨((isMicrosupportedOn_iff _ _).mp
      ((isSingularSupport_iff _ _).mp h₁).1).2 h f (ht.mono le_sup_left),
      ((isMicrosupportedOn_iff _ _).mp
        ((isSingularSupport_iff _ _).mp h₂).1).2 h f (ht.mono le_sup_right)⟩⟩, fun D hD ↦ ?_⟩
  rw [isMicrosupportedOn_iff] at hD
  exact sup_le
    (((isSingularSupport_iff _ _).mp h₁).2 D
      ((isMicrosupportedOn_iff _ _).mpr ⟨hD.1, fun h f ht ↦ ((hiff h f).mp (hD.2 h f ht)).1⟩))
    (((isSingularSupport_iff _ _).mp h₂).2 D
      ((isMicrosupportedOn_iff _ _).mpr ⟨hD.1, fun h f ht ↦ ((hiff h f).mp (hD.2 h f ht)).2⟩))

/-- If `g : X' ⟶ X` is source-transversal to `C` and `(h', f)` is `g^\circ(C)`-transversal, then
`(h' ≫ g, f)` is `C`-transversal. -/
theorem isTransversalPair_comp_of_isSourceTransversal {X' U Y : Over (Spec (.of K))}
    {g : X' ⟶ X} {h' : U ⟶ X'} {f : U ⟶ Y} {C : CotangentSubset X}
    (hg : IsSourceTransversal g C) (ht : IsTransversalPair h' f (cotangentPullback g C)) :
    IsTransversalPair (h' ≫ g) f C := by
  rw [isTransversalPair_iff] at ht ⊢
  refine ⟨(isSourceTransversal_iff _ _).mpr fun u ↦ (isSourceTransversalAt_iff _ _ _).mpr
      fun ω hω h0 ↦ ?_, by rw [cotangentPullback_comp]; exact ht.2⟩
  have haux : ∀ (x : 𝟙_ (Over (Spec (.of K))) ⟶ X) (hx1 : u ≫ (h' ≫ g) = x)
      (_ : (u ≫ h') ≫ g = x) (ω : PointedCotangentSpace x),
      ω ∈ C x → pointedCotangentMap (h' ≫ g) hx1 ω = 0 → ω = 0 := by
    rintro _ rfl hx2 ω hω h0
    have hcomp : pointedCotangentMap h' rfl (pointedCotangentMap g hx2 ω) = 0 := by
      simpa only [LinearMap.comp_apply] using
        (LinearMap.congr_fun (pointedCotangentMap_comp h' g rfl hx2) ω).symm.trans h0
    have hmem : pointedCotangentMap g hx2 ω ∈ cotangentPullback g C (u ≫ h') := by
      cases hx2; rw [mem_cotangentPullback]; exact ⟨ω, hω, rfl⟩
    have hg0 : pointedCotangentMap g hx2 ω = 0 :=
      (isSourceTransversalAt_iff _ _ _).mp ((isSourceTransversal_iff _ _).mp ht.1 u) _ hmem hcomp
    cases hx2
    exact (isSourceTransversalAt_iff _ _ _).mp ((isSourceTransversal_iff _ _).mp hg (u ≫ h'))
      ω hω hg0
  exact haux (u ≫ (h' ≫ g)) rfl (Category.assoc u h' g) ω hω h0

/-- Pulling back a microsupport bound along a `C`-transversal morphism `g : X' ⟶ X`. -/
theorem isMicrosupportedOn_pullback {X' : Over (Spec (.of K))}
    {LA_pb : ∀ {U Y : Over (Spec (.of K))}, (U ⟶ X') → (U ⟶ Y) → Prop}
    {g : X' ⟶ X} {C : CotangentSubset X}
    (hC : IsMicrosupportedOn LA C) (hg : IsSourceTransversal g C)
    (hpb : ∀ {U Y : Over (Spec (.of K))} (h' : U ⟶ X') (f : U ⟶ Y), LA (h' ≫ g) f → LA_pb h' f) :
    IsMicrosupportedOn LA_pb (cotangentPullback g C) := by
  rw [isMicrosupportedOn_iff] at hC ⊢
  exact ⟨cotangentPullback_conical hC.1, fun h' f ht ↦
    hpb h' f (hC.2 (h' ≫ g) f (isTransversalPair_comp_of_isSourceTransversal hg ht))⟩

/-- Singular support pullback bound along a `C`-transversal morphism `g : X' ⟶ X`. -/
theorem isSingularSupport_pullback_le {X' : Over (Spec (.of K))}
    {LA_pb : ∀ {U Y : Over (Spec (.of K))}, (U ⟶ X') → (U ⟶ Y) → Prop}
    {g : X' ⟶ X} {C : CotangentSubset X} {D : CotangentSubset X'}
    (hC : IsSingularSupport LA C) (hD : IsSingularSupport LA_pb D)
    (hg : IsSourceTransversal g C)
    (hpb : ∀ {U Y : Over (Spec (.of K))} (h' : U ⟶ X') (f : U ⟶ Y), LA (h' ≫ g) f → LA_pb h' f) :
    D ≤ cotangentPullback g C :=
  ((isSingularSupport_iff _ _).mp hD).2 (cotangentPullback g C)
    (isMicrosupportedOn_pullback ((isSingularSupport_iff _ _).mp hC).1 hg hpb)

/-- Singular support is preserved with equality by pullback along an isomorphism `g : X' ⟶ X`. -/
theorem isSingularSupport_pullback_eq_of_isIso {X' : Over (Spec (.of K))}
    {LA_pb : ∀ {U Y : Over (Spec (.of K))}, (U ⟶ X') → (U ⟶ Y) → Prop}
    (g : X' ⟶ X) [IsIso g] {C : CotangentSubset X} {D : CotangentSubset X'}
    (hC : IsSingularSupport LA C) (hD : IsSingularSupport LA_pb D)
    (hiff : ∀ {U Y : Over (Spec (.of K))} (h' : U ⟶ X') (f : U ⟶ Y),
      LA_pb h' f ↔ LA (h' ≫ g) f) :
    D = cotangentPullback g C := by
  refine le_antisymm (isSingularSupport_pullback_le hC hD
    (isSourceTransversal_of_isCodiffInjective (isCodiffInjective_of_isIso g) C)
    fun h' f h ↦ (hiff h' f).mpr h) ?_
  have hle : C ≤ cotangentPullback (inv g) D :=
    isSingularSupport_pullback_le hD hC
      (isSourceTransversal_of_isCodiffInjective (isCodiffInjective_of_isIso (inv g)) D)
      fun h f h' ↦ by
        have := (hiff (h ≫ inv g) f).mp h'
        rwa [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at this
  have hpb := cotangentPullback_mono (h := g) hle
  rwa [← cotangentPullback_comp, IsIso.hom_inv_id, cotangentPullback_id] at hpb

end SingularSupportFunctoriality

/-! ### Part 3: Embedded singular support on singular schemes and equivariant closed embeddings -/

section EmbeddedSingularSupport

variable {K : Type u} [Field K] {X Y Z : Over (Spec (.of K))}

/-- Characterization of the full pushforward `cotangentPushforward i ⊤`: its fiber at `y` is
nonempty (and equals `Set.univ`) iff `y` lifts to a `K`-rational point of `X`. -/
theorem mem_cotangentPushforward_top (i : X ⟶ Y)
    {y : 𝟙_ (Over (Spec (.of K))) ⟶ Y} {ω : PointedCotangentSpace y} :
    ω ∈ cotangentPushforward i ⊤ y ↔ ∃ x : 𝟙_ (Over (Spec (.of K))) ⟶ X, x ≫ i = y := by
  rw [mem_cotangentPushforward]; simp

/-- For a morphism `i : X ⟶ Y` of `K`-schemes and a local-acyclicity predicate `LA` on `Y`,
`C` is an **embedded singular support** along `i` if `i` is a closed immersion, `C` is the
singular support of `LA` on `Y`, and `C` is supported in `cotangentPushforward i ⊤`. -/
def IsEmbeddedSingularSupport (i : X ⟶ Y)
    (LA : ∀ {U Z : Over (Spec (.of K))}, (U ⟶ Y) → (U ⟶ Z) → Prop)
    (C : CotangentSubset Y) : Prop :=
  IsClosedImmersion i.left ∧ IsSingularSupport LA C ∧ C ≤ cotangentPushforward i ⊤

/-- Unfolding characterization of `IsEmbeddedSingularSupport`. -/
theorem isEmbeddedSingularSupport_iff (i : X ⟶ Y)
    (LA : ∀ {U Z : Over (Spec (.of K))}, (U ⟶ Y) → (U ⟶ Z) → Prop)
    (C : CotangentSubset Y) :
    IsEmbeddedSingularSupport i LA C ↔
      IsClosedImmersion i.left ∧ IsSingularSupport LA C ∧ C ≤ cotangentPushforward i ⊤ :=
  Iff.rfl

/-- Embedded singular support along `i` is unique when it exists. -/
theorem IsEmbeddedSingularSupport.unique {i : X ⟶ Y}
    {LA : ∀ {U Z : Over (Spec (.of K))}, (U ⟶ Y) → (U ⟶ Z) → Prop} {C₁ C₂ : CotangentSubset Y}
    (h₁ : IsEmbeddedSingularSupport i LA C₁) (h₂ : IsEmbeddedSingularSupport i LA C₂) :
    C₁ = C₂ :=
  h₁.2.1.unique h₂.2.1

/-- Embedded singular support is conical. -/
theorem IsEmbeddedSingularSupport.isConical {i : X ⟶ Y}
    {LA : ∀ {U Z : Over (Spec (.of K))}, (U ⟶ Y) → (U ⟶ Z) → Prop} {C : CotangentSubset Y}
    (hC : IsEmbeddedSingularSupport i LA C) : IsConicalCotangent C :=
  hC.2.1.isConical

/-- Embedded singular support along `i` is supported in `cotangentPushforward i ⊤`. -/
theorem IsEmbeddedSingularSupport.le_cotangentPushforward_top {i : X ⟶ Y}
    {LA : ∀ {U Z : Over (Spec (.of K))}, (U ⟶ Y) → (U ⟶ Z) → Prop} {C : CotangentSubset Y}
    (hC : IsEmbeddedSingularSupport i LA C) : C ≤ cotangentPushforward i ⊤ :=
  hC.2.2

/-- Every `K`-point with nonempty fiber in an embedded singular support along `i` factors through
`i`. -/
theorem IsEmbeddedSingularSupport.exists_point_of_nonempty {i : X ⟶ Y}
    {LA : ∀ {U Z : Over (Spec (.of K))}, (U ⟶ Y) → (U ⟶ Z) → Prop} {C : CotangentSubset Y}
    (hC : IsEmbeddedSingularSupport i LA C) {y : 𝟙_ (Over (Spec (.of K))) ⟶ Y}
    (hne : (C y).Nonempty) : ∃ x : 𝟙_ (Over (Spec (.of K))) ⟶ X, x ≫ i = y :=
  let ⟨_, hω⟩ := hne; (mem_cotangentPushforward_top i).mp (hC.2.2 y hω)

/-- Compatibility of embedded singular support with composition of closed immersions. -/
theorem isEmbeddedSingularSupport_comp_of_le (i₁ : X ⟶ Z) (i₂ : Z ⟶ Y)
    [IsClosedImmersion i₁.left] [IsClosedImmersion i₂.left]
    {LA : ∀ {U W : Over (Spec (.of K))}, (U ⟶ Y) → (U ⟶ W) → Prop}
    {D : CotangentSubset Z} {C : CotangentSubset Y}
    (hD : D ≤ cotangentPushforward i₁ ⊤) (hC : IsSingularSupport LA C)
    (hpush : C ≤ cotangentPushforward i₂ D) :
    IsEmbeddedSingularSupport (i₁ ≫ i₂) LA C := by
  refine ⟨IsClosedImmersion.comp i₁.left i₂.left, hC, hpush.trans ?_⟩
  rw [cotangentPushforward_comp i₁ i₂ ⊤]; exact cotangentPushforward_mono hD

/-- For any `G`-equivariant morphism `i : X ⟶ Y`, microlocal pushforward along `i` commutes
with the `G(K)`-cotangent orbit operator. -/
theorem cotangentPushforward_cotangentOrbit_eq_of_isModHom {G : Over (Spec (.of K))}
    [GrpObj G] [ModObj G X] [ModObj G Y] (i : X ⟶ Y) [IsModHom G i] (C : CotangentSubset X) :
    cotangentPushforward i (cotangentOrbit G C) = cotangentOrbit G (cotangentPushforward i C) := by
  refine le_antisymm ?_ ?_
  · intro y ω hmem
    rw [mem_cotangentPushforward] at hmem; rcases hmem with ⟨x, hx, hmem'⟩
    rw [mem_cotangentOrbit] at hmem' ⊢; rcases hmem' with ⟨g, ξ, hξ, hEq⟩
    have hgy_inv : (g • y) ≫ (TauCeti.translation Y g).inv = y := by
      rw [← section_comp_translation_hom y g, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    let ω' : PointedCotangentSpace (g • y) :=
      pointedCotangentMap (TauCeti.translation Y g).inv hgy_inv ω
    have hactY : pointedCotangentMap (TauCeti.translation Y g).hom
        (section_comp_translation_hom y g) ω' = ω := by
      simpa only [ω', LinearMap.comp_apply, LinearMap.id_apply] using LinearMap.congr_fun
        ((pointedCotangentMap_comp (TauCeti.translation Y g).hom
          (TauCeti.translation Y g).inv (section_comp_translation_hom y g) hgy_inv).symm.trans
          ((pointedCotangentMap_congr _ _ (TauCeti.translation Y g).hom_inv_id).trans
            (pointedCotangentMap_id y))) ω
    have hgxi : (g • x) ≫ i = g • y := by
      rw [← section_comp_translation_hom x g, Category.assoc, TauCeti.translation_hom_comp,
        ← Category.assoc, hx, section_comp_translation_hom]
    have hker : pointedCotangentMap i hgxi ω' = ξ := by
      apply (isCodiffInjectiveAt_iff_of_eq (TauCeti.translation X g).hom
        (section_comp_translation_hom x g)).mp
        ((isCodiffInjective_iff _).mp (isCodiffInjective_of_isIso (TauCeti.translation X g).hom) x)
      have hcomm : ∀ (z : 𝟙_ (Over (Spec (.of K))) ⟶ X) (_ : z = g • x)
          (hxz : x ≫ (TauCeti.translation X g).hom = z) (hzi : z ≫ i = g • y),
          pointedCotangentMap (TauCeti.translation X g).hom hxz (pointedCotangentMap i hzi ω') =
            pointedCotangentMap i hx (pointedCotangentMap (TauCeti.translation Y g).hom
              (section_comp_translation_hom y g) ω') := by
        rintro _ rfl hxz hzi
        simpa only [LinearMap.comp_apply] using LinearMap.congr_fun
          (((pointedCotangentMap_comp (TauCeti.translation X g).hom i hxz hzi).symm.trans
            (pointedCotangentMap_congr _ _ (TauCeti.translation_hom_comp g i))).trans
            (pointedCotangentMap_comp i (TauCeti.translation Y g).hom hx
              (section_comp_translation_hom y g))) ω'
      rw [hcomm (g • x) rfl (section_comp_translation_hom x g) hgxi, hactY, hEq]
    refine ⟨g, ω', ?_, hactY⟩
    rw [mem_cotangentPushforward]; exact ⟨g • x, hgxi, hker ▸ hξ⟩
  · intro y ω hmem
    rw [mem_cotangentOrbit] at hmem; rcases hmem with ⟨g, ω', hmem', rfl⟩
    rw [mem_cotangentPushforward] at hmem' ⊢; rcases hmem' with ⟨x', hx', hω'⟩
    let x : 𝟙_ (Over (Spec (.of K))) ⟶ X := g⁻¹ • x'
    have hgx : g • x = x' := smul_inv_smul g x'
    have hx : x ≫ i = y := by
      have _ : IsIso (TauCeti.translation Y g).hom := inferInstance
      apply (cancel_mono (TauCeti.translation Y g).hom).mp
      rw [Category.assoc, ← TauCeti.translation_hom_comp, ← Category.assoc,
        section_comp_translation_hom, hgx, hx', section_comp_translation_hom]
    refine ⟨x, hx, ?_⟩; rw [mem_cotangentOrbit]; refine ⟨g, ?_⟩
    have key : ∀ (z : 𝟙_ (Over (Spec (.of K))) ⟶ X) (_ : z = g • x)
        (hzi : z ≫ i = g • y), pointedCotangentMap i hzi ω' ∈ C z →
        ∃ ξ ∈ C (g • x), pointedCotangentMap (TauCeti.translation X g).hom
            (section_comp_translation_hom x g) ξ =
          pointedCotangentMap i hx (pointedCotangentMap (TauCeti.translation Y g).hom
            (section_comp_translation_hom y g) ω') := by
      rintro _ rfl hzi hωz
      refine ⟨pointedCotangentMap i hzi ω', hωz, ?_⟩
      simpa only [LinearMap.comp_apply] using LinearMap.congr_fun
        (((pointedCotangentMap_comp (TauCeti.translation X g).hom i
          (section_comp_translation_hom x g) hzi).symm.trans
          (pointedCotangentMap_congr _ _ (TauCeti.translation_hom_comp g i))).trans
          (pointedCotangentMap_comp i (TauCeti.translation Y g).hom hx
            (section_comp_translation_hom y g))) ω'
    exact key x' hgx.symm hx' hω'

/-- Pushing forward along an equivariant morphism `i : X ⟶ Y` commutes with `G`-orbits in `≤`. -/
theorem cotangentPushforward_cotangentOrbit_le_of_isModHom {G : Over (Spec (.of K))}
    [GrpObj G] [ModObj G X] [ModObj G Y] (i : X ⟶ Y) [IsModHom G i] (C : CotangentSubset X) :
    cotangentPushforward i (cotangentOrbit G C) ≤ cotangentOrbit G (cotangentPushforward i C) :=
  (cotangentPushforward_cotangentOrbit_eq_of_isModHom i C).le

/-- Equivariant embedded orbit bound: if `i : X ⟶ Y` is a `G`-equivariant morphism,
`C ≤ cotangentPushforward i C₀`, and `D ≤ cotangentOrbit G C`, then `D` is bounded by
`cotangentPushforward i (cotangentOrbit G C₀)`. -/
theorem cotangentOrbit_embedded_induction_bound {G : Over (Spec (.of K))}
    [GrpObj G] [ModObj G X] [ModObj G Y] (i : X ⟶ Y) [IsModHom G i]
    {C₀ : CotangentSubset X} {C D : CotangentSubset Y}
    (hC : C ≤ cotangentPushforward i C₀) (hD : D ≤ cotangentOrbit G C) :
    D ≤ cotangentPushforward i (cotangentOrbit G C₀) := by
  rw [cotangentPushforward_cotangentOrbit_eq_of_isModHom i C₀]
  exact hD.trans (cotangentOrbit_mono hC)

end EmbeddedSingularSupport

/-! ### Part 4: Non-conormal witness on `𝔸²_K` -/

section BeilinsonWitness

variable (K : Type u) [Field K]

/-- The affine line `𝔸¹_K` is smooth over `Spec K`. -/
theorem smooth_affineLineOver : Smooth (affineLineOver K).hom := by
  change Smooth (Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* K[X])))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  apply RingHom.IsStandardSmooth.smooth
  change (algebraMap K K[X]).IsStandardSmooth
  rw [RingHom.isStandardSmooth_algebraMap]
  have _ : Algebra.IsStandardSmooth K (MvPolynomial Unit K) := inferInstance
  exact Algebra.IsStandardSmooth.of_algEquiv (MvPolynomial.uniqueAlgEquiv K Unit)

/-- The affine plane `𝔸²_K = Spec K[x₀, x₁]` as an object of `Over (Spec (.of K))`. -/
@[expose] noncomputable def affinePlaneOver : Over (Spec (.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K)))

/-- Explicit unfolding equation for `affinePlaneOver`. -/
theorem affinePlaneOver_def :
    affinePlaneOver K =
      Over.mk (Spec.map (CommRingCat.ofHom (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K))) := rfl

@[simp, grind =]
theorem affinePlaneOver_left :
    (affinePlaneOver K).left = Spec (.of (MvPolynomial (Fin 2) K)) := rfl

@[simp, grind =]
theorem affinePlaneOver_hom :
    (affinePlaneOver K).hom =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K)) := rfl

/-- The affine plane `𝔸²_K` is smooth over `Spec K`. -/
theorem smooth_affinePlaneOver : Smooth (affinePlaneOver K).hom := by
  change Smooth (Spec.map (CommRingCat.ofHom (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K)))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  apply RingHom.IsStandardSmooth.smooth
  change (algebraMap K (MvPolynomial (Fin 2) K)).IsStandardSmooth
  rw [RingHom.isStandardSmooth_algebraMap]
  infer_instance

/-- The `K`-rational point `(a, b) : Spec K ⟶ 𝔸²_K`. -/
@[expose] noncomputable def affinePlanePoint (a b : K) :
    𝟙_ (Over (Spec (.of K))) ⟶ affinePlaneOver K :=
  Over.homMk (Spec.map (CommRingCat.ofHom
    (MvPolynomial.aeval (R := K) (S₁ := K) ![a, b]).toRingHom)) <| by
    change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : K →+* _)) = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]; exact congrArg Spec.map (by ext c; simp)

/-- The origin `(0, 0) : Spec K ⟶ 𝔸²_K`. -/
@[expose] noncomputable def affinePlaneOrigin : 𝟙_ (Over (Spec (.of K))) ⟶ affinePlaneOver K :=
  affinePlanePoint K 0 0

/-- Unfolding equation for `affinePlaneOrigin`. -/
theorem affinePlaneOrigin_def :
    affinePlaneOrigin K = affinePlanePoint K 0 0 := rfl

/-- The smooth `x`-axis closed immersion `xAxisIncl K : 𝔸¹_K ⟶ 𝔸²_K` induced by
`(x₀, x₁) ↦ (X, 0)`. -/
@[expose] noncomputable def xAxisIncl : affineLineOver K ⟶ affinePlaneOver K :=
  Over.homMk (Spec.map (CommRingCat.ofHom
    (MvPolynomial.aeval (R := K) (S₁ := K[X]) ![Polynomial.X, (0 : K[X])]).toRingHom)) <| by
    change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : K →+* _)) = Spec.map _
    rw [← Spec.map_comp]; exact congrArg Spec.map (by ext c; simp)

/-- Unfolding equation for `xAxisIncl`. -/
theorem xAxisIncl_def :
    (xAxisIncl K).left = Spec.map (CommRingCat.ofHom
      (MvPolynomial.aeval (R := K) (S₁ := K[X]) ![Polynomial.X, (0 : K[X])]).toRingHom) := rfl

/-- `xAxisIncl K` is a closed immersion. -/
theorem isClosedImmersion_xAxisIncl : IsClosedImmersion (xAxisIncl K).left := by
  rw [xAxisIncl_def]
  refine IsClosedImmersion.spec_of_surjective _ fun p ↦ ⟨Polynomial.aeval (MvPolynomial.X 0) p, ?_⟩
  change ((MvPolynomial.aeval (R := K) (S₁ := K[X]) ![Polynomial.X, (0 : K[X])]).comp
    (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K))) p = p
  suffices h : (MvPolynomial.aeval (R := K) (S₁ := K[X]) ![Polynomial.X, (0 : K[X])]).comp
      (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K)) =
      AlgHom.id K K[X] by rw [h]; rfl
  ext; simp

/-- The `x`-axis inclusion sends the origin of `𝔸¹_K` to the origin of `𝔸²_K`. -/
theorem affineLineOrigin_comp_xAxisIncl :
    affineLineOrigin K ≫ xAxisIncl K = affinePlaneOrigin K := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (MvPolynomial.ringHom_ext (fun c ↦ by simp) ?_))
  intro i; fin_cases i <;> simp

/-- The first coordinate projection `𝔸²_K ⟶ 𝔸¹_K` induced by `X ↦ x₀`. -/
@[expose] noncomputable def affinePlaneProjX : affinePlaneOver K ⟶ affineLineOver K :=
  Over.homMk (Spec.map (CommRingCat.ofHom
    (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K)).toRingHom)) <| by
    change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* K[X])) = Spec.map _
    rw [← Spec.map_comp]; exact congrArg Spec.map (by ext c; simp)

/-- `xAxisIncl K` is a section of `affinePlaneProjX K`. -/
theorem xAxisIncl_comp_projX : xAxisIncl K ≫ affinePlaneProjX K = 𝟙 (affineLineOver K) := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = 𝟙 _
  rw [← Spec.map_comp, ← Spec.map_id]
  exact congrArg Spec.map (CommRingCat.hom_ext (Polynomial.ringHom_ext (fun c ↦ by simp) (by simp)))

/-- `affinePlaneProjX K` maps `affinePlaneOrigin K` to `affineLineOrigin K`. -/
theorem affinePlaneOrigin_comp_projX :
    affinePlaneOrigin K ≫ affinePlaneProjX K = affineLineOrigin K := by
  rw [← affineLineOrigin_comp_xAxisIncl K, Category.assoc, xAxisIncl_comp_projX, Category.comp_id]

private noncomputable def affineLineOriginCovector :
    PointedCotangentSpace (affineLineOrigin K) :=
  let _ := nontrivial_pointedCotangentSpace_affineLineOrigin K
  Classical.choose (exists_ne (0 : PointedCotangentSpace (affineLineOrigin K)))

private theorem affineLineOriginCovector_ne_zero : affineLineOriginCovector K ≠ 0 :=
  let _ := nontrivial_pointedCotangentSpace_affineLineOrigin K
  Classical.choose_spec (exists_ne (0 : PointedCotangentSpace (affineLineOrigin K)))

/-- Nonzero horizontal covector at `(0, 0) ∈ 𝔸²_K`, defined by pulling back a nonzero covector
in `T^*_0 𝔸¹_K` along `affinePlaneProjX K`. -/
noncomputable def beilinsonHorizontalCovector :
    PointedCotangentSpace (affinePlaneOrigin K) :=
  pointedCotangentMap (affinePlaneProjX K) (affinePlaneOrigin_comp_projX K)
    (affineLineOriginCovector K)

/-- Pulling `beilinsonHorizontalCovector K` back along the `x`-axis closed immersion is nonzero. -/
theorem pointedCotangentMap_xAxisIncl_beilinsonHorizontalCovector_ne_zero :
    pointedCotangentMap (xAxisIncl K) (affineLineOrigin_comp_xAxisIncl K)
      (beilinsonHorizontalCovector K) ≠ 0 := by
  have hEq : pointedCotangentMap (xAxisIncl K) (affineLineOrigin_comp_xAxisIncl K)
      (beilinsonHorizontalCovector K) = affineLineOriginCovector K := by
    simpa only [beilinsonHorizontalCovector, LinearMap.comp_apply, LinearMap.id_apply] using
      LinearMap.congr_fun
        ((pointedCotangentMap_comp (xAxisIncl K) (affinePlaneProjX K)
          (affineLineOrigin_comp_xAxisIncl K) (affinePlaneOrigin_comp_projX K)).symm.trans
          ((pointedCotangentMap_congr _ _ (xAxisIncl_comp_projX K)).trans
            (pointedCotangentMap_id (affineLineOrigin K)))) (affineLineOriginCovector K)
  rw [hEq]; exact affineLineOriginCovector_ne_zero K

/-- `beilinsonHorizontalCovector K` is nonzero in `T^*_{(0,0)} 𝔸²_K`. -/
theorem beilinsonHorizontalCovector_ne_zero : beilinsonHorizontalCovector K ≠ 0 := fun h ↦
  pointedCotangentMap_xAxisIncl_beilinsonHorizontalCovector_ne_zero K (by rw [h, map_zero])

/-- The conical cotangent subset of `X` obtained by adjoining the `K`-line spanned by `dx` at
`x₀` to `cotangentZeroSection X`. -/
noncomputable def cotangentLineAt {X : Over (Spec (.of K))} (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X)
    (dx : PointedCotangentSpace x₀) : CotangentSubset X :=
  cotangentZeroSection X ⊔ fun x ↦ { ω | ∃ (h : x₀ = x) (c : K), ω = h ▸ (c • dx) }

@[simp, grind =]
theorem mem_cotangentLineAt {X : Over (Spec (.of K))} {x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X}
    {dx : PointedCotangentSpace x₀} {x : 𝟙_ (Over (Spec (.of K))) ⟶ X}
    {ω : PointedCotangentSpace x} :
    ω ∈ cotangentLineAt K x₀ dx x ↔ ω = 0 ∨ ∃ (h : x₀ = x) (c : K), ω = h ▸ (c • dx) := by
  simp only [cotangentLineAt, Pi.sup_apply, Set.mem_union, mem_cotangentZeroSection,
    Set.mem_ofPred_eq]

/-- `cotangentLineAt` is conical for every point `x₀` and covector `dx`. -/
theorem isConicalCotangent_cotangentLineAt {X : Over (Spec (.of K))}
    (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) (dx : PointedCotangentSpace x₀) :
    IsConicalCotangent (cotangentLineAt K x₀ dx) := by
  rw [isConicalCotangent_iff]
  intro x ω c hω
  rw [mem_cotangentLineAt] at hω ⊢
  rcases hω with h0 | ⟨h, c₀, rfl⟩
  · left; exact smul_eq_zero.mpr (Or.inr h0)
  · subst h; right; exact ⟨rfl, c * c₀, smul_smul c c₀ dx⟩

/-- Conical cotangent subset on `𝔸²_K` given by the zero section `T^*_{𝔸²_K} 𝔸²_K` together with
the horizontal line spanned by `beilinsonHorizontalCovector K` at `(0, 0)`. -/
noncomputable def beilinsonHorizontalLineCotangent : CotangentSubset (affinePlaneOver K) :=
  cotangentLineAt K (affinePlaneOrigin K) (beilinsonHorizontalCovector K)

/-- Explicit unfolding equation for `beilinsonHorizontalLineCotangent`. -/
theorem beilinsonHorizontalLineCotangent_def :
    beilinsonHorizontalLineCotangent K =
      cotangentLineAt K (affinePlaneOrigin K) (beilinsonHorizontalCovector K) := by
  unfold beilinsonHorizontalLineCotangent; rfl

@[simp, grind =]
theorem mem_beilinsonHorizontalLineCotangent {x : 𝟙_ (Over (Spec (.of K))) ⟶ affinePlaneOver K}
    {ω : PointedCotangentSpace x} :
    ω ∈ beilinsonHorizontalLineCotangent K x ↔
      ω = 0 ∨ ∃ (h : affinePlaneOrigin K = x) (c : K),
        ω = h ▸ (c • beilinsonHorizontalCovector K) := by
  rw [beilinsonHorizontalLineCotangent_def, mem_cotangentLineAt]

/-- `beilinsonHorizontalLineCotangent K` is conical. -/
theorem isConicalCotangent_beilinsonHorizontalLineCotangent :
    IsConicalCotangent (beilinsonHorizontalLineCotangent K) :=
  isConicalCotangent_cotangentLineAt K (affinePlaneOrigin K) (beilinsonHorizontalCovector K)

/-- Domains of the two-stratum stratification `{𝔸²_K, 𝔸¹_K}` of `𝔸²_K` along the `x`-axis. -/
noncomputable def beilinsonStratificationDomain : Fin 2 → Over (Spec (.of K))
  | ⟨0, _⟩ => affinePlaneOver K
  | ⟨1, _⟩ => affineLineOver K

/-- Two-stratum smooth stratification `𝔸²_K ← 𝟙 𝔸²_K` and `𝔸²_K ← xAxisIncl K`. -/
noncomputable def beilinsonStratification :
    ∀ a : Fin 2, beilinsonStratificationDomain K a ⟶ affinePlaneOver K
  | ⟨0, _⟩ => 𝟙 (affinePlaneOver K)
  | ⟨1, _⟩ => xAxisIncl K

/-- The conical cotangent subset `beilinsonHorizontalLineCotangent K` on `𝔸²_K` is not conormal to
the two-stratum stratification `{𝟙 𝔸²_K, xAxisIncl K}`. -/
theorem not_isConormalTo_beilinsonHorizontalLineCotangent :
    ¬ IsConormalTo (beilinsonHorizontalLineCotangent K) (beilinsonStratification K) := by
  intro hcon
  rw [isConormalTo_iff] at hcon
  have hmem : beilinsonHorizontalCovector K ∈
      beilinsonHorizontalLineCotangent K (affinePlaneOrigin K) :=
    (mem_beilinsonHorizontalLineCotangent K).mpr (Or.inr ⟨rfl, 1, by simp⟩)
  have hsup := hcon (affinePlaneOrigin K) hmem
  rw [iSup_apply, Set.iSup_eq_iUnion, Set.mem_iUnion] at hsup
  rcases hsup with ⟨⟨a, ha⟩, hcon_a⟩
  match a, ha with
  | 0, _ =>
    change beilinsonHorizontalCovector K ∈
      conormalSubset (𝟙 (affinePlaneOver K)) (affinePlaneOrigin K) at hcon_a
    rw [conormalSubset_eq_cotangentPushforward_zeroSection, cotangentPushforward_id,
      mem_cotangentZeroSection] at hcon_a
    exact beilinsonHorizontalCovector_ne_zero K hcon_a
  | 1, _ =>
    change beilinsonHorizontalCovector K ∈
      conormalSubset (xAxisIncl K) (affinePlaneOrigin K) at hcon_a
    rw [mem_conormalSubset] at hcon_a
    rcases hcon_a with ⟨z, hz, hker⟩
    have hz_eq : z = affineLineOrigin K := calc
      z = z ≫ (xAxisIncl K ≫ affinePlaneProjX K) := by rw [xAxisIncl_comp_projX, Category.comp_id]
      _ = affineLineOrigin K := by rw [← Category.assoc, hz, affinePlaneOrigin_comp_projX]
    subst hz_eq
    exact pointedCotangentMap_xAxisIncl_beilinsonHorizontalCovector_ne_zero K hker

end BeilinsonWitness

/-! ### Part 5: Positive and negative non-vacuity witnesses -/

section NonVacuityWitnesses

variable (K : Type u) [Field K]

private theorem subsingleton_pointedCotangentSpace_unit :
    Subsingleton (PointedCotangentSpace (𝟙 (𝟙_ (Over (Spec (.of K)))))) := by
  refine ⟨fun α β ↦ ?_⟩
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]; intro ℓ
  have h1 := LinearEquiv.apply_symm_apply (pointedTangentEval _) ℓ
  have hv : (pointedTangentEval _).symm ℓ = 0 := Subsingleton.elim _ _
  rw [hv, map_zero] at h1; rw [← h1, LinearMap.zero_apply]

private theorem not_isCodiffInjective_affineLineOrigin :
    ¬ IsCodiffInjective (affineLineOrigin K) := by
  intro hcod
  have hinj := (isCodiffInjectiveAt_iff_of_eq (affineLineOrigin K) (Category.id_comp _)).mp
    ((isCodiffInjective_iff _).mp hcod (𝟙 _))
  have _ := subsingleton_pointedCotangentSpace_unit K
  have _ := nontrivial_pointedCotangentSpace_affineLineOrigin K
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : PointedCotangentSpace (affineLineOrigin K))
  exact hξ (hinj (Subsingleton.elim _ _))

private theorem zeroSection_le_of_not_LA_origin {X : Over (Spec (.of K))}
    {LA : ∀ {U Y : Over (Spec (.of K))}, (U ⟶ X) → (U ⟶ Y) → Prop} {C : CotangentSubset X}
    (hC : IsMicrosupportedOn LA C)
    (hnot : ∀ x : 𝟙_ (Over (Spec (.of K))) ⟶ X, ¬ LA x (affineLineOrigin K)) :
    cotangentZeroSection X ≤ C := by
  rw [isMicrosupportedOn_iff] at hC
  intro x ω hω; rw [mem_cotangentZeroSection] at hω; subst hω; by_contra h0
  have hempty (u : 𝟙_ (Over (Spec (.of K))) ⟶ 𝟙_ (Over (Spec (.of K))))
      (ω' : PointedCotangentSpace (u ≫ x)) : ω' ∉ C (u ≫ x) := by
    have hpt : u ≫ x = x := by rw [toUnit_unique u (𝟙 _), Category.id_comp]
    have key : ∀ (y : 𝟙_ (Over (Spec (.of K))) ⟶ X) (_ : y = x)
        (ξ : PointedCotangentSpace y), ξ ∉ C y := by
      rintro _ rfl ξ hξ; exact h0 (zero_mem_of_isConicalCotangent_of_nonempty hC.1 ⟨ξ, hξ⟩)
    exact key (u ≫ x) hpt ω'
  have htr : IsTransversalPair x (affineLineOrigin K) C := by
    rw [isTransversalPair_iff, isSourceTransversal_iff, isTargetTransversal_iff]
    refine ⟨fun u ↦ (isSourceTransversalAt_iff _ _ _).mpr fun ω' hω' _ ↦ (hempty u ω' hω').elim,
      fun u ↦ (isTargetTransversalAt_iff _ _ _).mpr fun _ hpb ↦ ?_⟩
    rw [mem_cotangentPullback] at hpb; rcases hpb with ⟨ω', hω', _⟩
    exact (hempty u ω' hω').elim
  exact hnot x (hC.2 x (affineLineOrigin K) htr)

/-- Positive and negative witnesses for `IsTransversalPair` on `𝔸¹_K`:
`(𝟙 𝔸¹_K, 𝟙 𝔸¹_K)` is transversal to `cotangentZeroSection (affineLineOver K)`, whereas
`(𝟙 𝔸¹_K, affineLinePow K 2)` is not transversal to `cotangentZeroSection (affineLineOver K)`,
and `(𝟙 𝔸¹_K, 𝟙 𝔸¹_K)` is not transversal to `⊤`. -/
private theorem isTransversalPair_witness :
    IsTransversalPair (𝟙 (affineLineOver K)) (𝟙 (affineLineOver K))
        (cotangentZeroSection (affineLineOver K)) ∧
      ¬ IsTransversalPair (𝟙 (affineLineOver K)) (affineLinePow K 2)
        (cotangentZeroSection (affineLineOver K)) ∧
      ¬ IsTransversalPair (𝟙 (affineLineOver K)) (𝟙 (affineLineOver K)) ⊤ := by
  refine ⟨(isTransversalPair_zeroSection_iff _ _).mpr (isCodiffInjective_id _), ?_, ?_⟩
  · intro ht
    have hinj := (isCodiffInjectiveAt_iff_of_eq (affineLinePow K 2)
      (affineLineOrigin_comp_affineLinePow K (by decide))).mp
      ((isCodiffInjective_iff _).mp ((isTransversalPair_zeroSection_iff _ _).mp ht)
        (affineLineOrigin K))
    have _ := nontrivial_pointedCotangentSpace_affineLineOrigin K
    obtain ⟨ω, hω⟩ := exists_ne (0 : PointedCotangentSpace (affineLineOrigin K))
    exact hω (hinj (by rw [pointedCotangentMap_affineLinePow_eq_zero K (by decide),
      LinearMap.zero_apply, LinearMap.zero_apply]))
  · intro ht
    rw [isTransversalPair_iff, isTargetTransversal_iff] at ht
    have _ := nontrivial_pointedCotangentSpace_affineLineOrigin K
    obtain ⟨ω, hω⟩ := exists_ne (0 : PointedCotangentSpace (affineLineOrigin K))
    have hpb : pointedCotangentMap (𝟙 (affineLineOver K)) rfl ω ∈
        cotangentPullback (𝟙 (affineLineOver K)) ⊤ (affineLineOrigin K) := by
      rw [mem_cotangentPullback]; exact ⟨ω, trivial, rfl⟩
    exact hω ((isTargetTransversalAt_iff _ _ _).mp (ht.2 (affineLineOrigin K)) ω hpb)

/-- For every `K`-scheme `X`, the singular support of `fun _ f ↦ IsCodiffInjective f` is the
zero section `cotangentZeroSection X`. -/
theorem isSingularSupport_isCodiffInjective_zeroSection (X : Over (Spec (.of K))) :
    IsSingularSupport (X := X) (fun _ f ↦ IsCodiffInjective f) (cotangentZeroSection X) := by
  rw [isSingularSupport_iff, isMicrosupportedOn_iff]
  exact ⟨⟨isConicalCotangent_zeroSection X, fun h f ht ↦
      (isTransversalPair_zeroSection_iff h f).mp ht⟩,
    fun _ hC ↦ zeroSection_le_of_not_LA_origin K hC fun _ ↦
      not_isCodiffInjective_affineLineOrigin K⟩

/-- Positive and negative witnesses for `IsSingularSupport` on `𝔸¹_K` over an arbitrary field `K`:
the singular support of `fun _ f ↦ IsCodiffInjective f` is `cotangentZeroSection (affineLineOver K)`
and is not `⊤`. -/
private theorem isSingularSupport_zeroSection_witness :
    IsSingularSupport (X := affineLineOver K) (fun _ f ↦ IsCodiffInjective f)
        (cotangentZeroSection (affineLineOver K)) ∧
      ¬ IsSingularSupport (X := affineLineOver K) (fun _ f ↦ IsCodiffInjective f) ⊤ := by
  refine ⟨isSingularSupport_isCodiffInjective_zeroSection K (affineLineOver K), fun htop ↦ ?_⟩
  have hEq := htop.unique (isSingularSupport_isCodiffInjective_zeroSection K (affineLineOver K))
  have _ := nontrivial_pointedCotangentSpace_affineLineOrigin K
  obtain ⟨ω, hω⟩ := exists_ne (0 : PointedCotangentSpace (affineLineOrigin K))
  exact hω (mem_cotangentZeroSection.mp
    (show ω ∈ cotangentZeroSection (affineLineOver K) (affineLineOrigin K) from hEq ▸ trivial))

/-- Smooth-test-pair singular support witness over an algebraically closed field `K`: for the
local-acyclicity predicate `fun {U Y} _ f ↦ Smooth U.hom → Smooth Y.hom → Smooth f.left` on `𝔸¹_K`,
the singular support is `cotangentZeroSection (affineLineOver K)` and is not `⊤`. -/
private theorem isSingularSupport_smooth_zeroSection_witness [IsAlgClosed K] :
    IsSingularSupport (X := affineLineOver K)
        (fun {U Y} _ f ↦ Smooth U.hom → Smooth Y.hom → Smooth f.left)
        (cotangentZeroSection (affineLineOver K)) ∧
      ¬ IsSingularSupport (X := affineLineOver K)
        (fun {U Y} _ f ↦ Smooth U.hom → Smooth Y.hom → Smooth f.left) ⊤ := by
  have hSS : IsSingularSupport (X := affineLineOver K)
      (fun {U Y} _ f ↦ Smooth U.hom → Smooth Y.hom → Smooth f.left)
      (cotangentZeroSection (affineLineOver K)) := by
    rw [isSingularSupport_iff, isMicrosupportedOn_iff]
    exact ⟨⟨isConicalCotangent_zeroSection _, fun h f ht _ _ ↦
        (isTransversalPair_zeroSection_iff_smooth h f).mp ht⟩,
      fun _ hC ↦ zeroSection_le_of_not_LA_origin K hC fun _ hsm ↦ by
        have _ : Smooth (𝟙_ (Over (Spec (.of K)))).hom :=
          inferInstanceAs (Smooth (𝟙 (Spec (.of K))))
        have _ : Smooth (affineLineOver K).hom := smooth_affineLineOver K
        have _ : Smooth (affineLineOrigin K).left := hsm inferInstance inferInstance
        exact not_isCodiffInjective_affineLineOrigin K
          (isCodiffInjective_of_smooth (affineLineOrigin K))⟩
  refine ⟨hSS, fun htop ↦ ?_⟩
  have hEq := htop.unique hSS
  have _ := nontrivial_pointedCotangentSpace_affineLineOrigin K
  obtain ⟨ω, hω⟩ := exists_ne (0 : PointedCotangentSpace (affineLineOrigin K))
  exact hω (mem_cotangentZeroSection.mp
    (show ω ∈ cotangentZeroSection (affineLineOver K) (affineLineOrigin K) from hEq ▸ trivial))

/-- Positive and negative witnesses for `IsConormalTo`: `cotangentZeroSection (affineLineOver K)`
is conormal to the single-stratum identity family `Fin 1 → 𝟙 𝔸¹_K`, whereas
`beilinsonHorizontalLineCotangent K` is not conormal to `beilinsonStratification K`. -/
private theorem isConormalTo_witness :
    IsConormalTo (cotangentZeroSection (affineLineOver K))
        (fun _ : Fin 1 ↦ 𝟙 (affineLineOver K)) ∧
      ¬ IsConormalTo (beilinsonHorizontalLineCotangent K) (beilinsonStratification K) := by
  refine ⟨?_, not_isConormalTo_beilinsonHorizontalLineCotangent K⟩
  rw [isConormalTo_iff, iSup_const, conormalSubset_eq_cotangentPushforward_zeroSection,
    cotangentPushforward_id]

end NonVacuityWitnesses

end PaperLib.AlgebraicGeometry.Microlocal
