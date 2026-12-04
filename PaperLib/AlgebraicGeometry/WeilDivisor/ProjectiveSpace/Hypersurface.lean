module

public import PaperLib.AlgebraicGeometry.WeilDivisor.ProjectiveSpace.Basic

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AbsoluteIrreducibility
import PaperLib.AlgebraicGeometry.WeilDivisor.PolynomialHomotopy
import TauCeti.RingTheory.OrderOfVanishing

/-!
# Hypersurface Divisor Classes and Cyclic Torsion Class Groups on Projective Space

For any field $K$, $n \ge 1$, and irreducible homogeneous polynomial $F \in K[Z_0, \dots, Z_n]$ of
total degree $d \ge 1$, this module computes the order of vanishing of the rational function
$F / Z_0^d$ along every codimension-one point of $\mathbb{P}^n_K$, proving the hypersurface class
formula $[H_F] = d \cdot [H_0]$ in $\mathrm{Cl}(\mathbb{P}^n_K)$ and the cyclic torsion isomorphism
$\mathrm{Cl}(\mathbb{P}^n_K \setminus V_+(F)) \simeq_+ \mathbb{Z} / d\mathbb{Z}$. Concrete
witnesses over $\mathbb{Q}$ exhibit both nontrivial $2$-torsion on the complement of the smooth
plane conic $Z_0 Z_1 - Z_2^2 = 0$ and trivial class group on the complement of a hyperplane.

## Main declarations

- `AlgebraicGeometry.divisorClass_projectiveSpaceHypersurfacePoint`
- `AlgebraicGeometry.zmodEquivOfIntEquiv`,
  `AlgebraicGeometry.projectiveSpaceHypersurfaceComplClassGroupEquiv`,
  `AlgebraicGeometry.projectiveSpaceHypersurfaceComplClassGroupEquiv_restrict_hyperplaneClass`
- `AlgebraicGeometry.rationalConicPoly`,
  `AlgebraicGeometry.isHomogeneous_rationalConicPoly`,
  `AlgebraicGeometry.irreducible_rationalConicPoly`,
  `AlgebraicGeometry.instNontrivialWeilClassGroupRationalConicCompl`,
  `AlgebraicGeometry.instSubsingletonWeilClassGroupHyperplaneComplRat`
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization IsLocalRing MvPolynomial Order
  Polynomial TopologicalSpace
open scoped nonZeroDivisors

universe u

namespace AlgebraicGeometry

open TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

local notation3 "botHomIdeal" K:arg n:arg =>
  (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K))

noncomputable section

section RationalFunctionOrders

private lemma awayToSection_comp_awayι_appLE {A σ : Type u} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {f : A} {m : ℕ} (hf : f ∈ 𝒜 m)
    (hm : 0 < m)
    (e : (⊤ : (Spec (.of (Away 𝒜 f))).Opens) ≤
      (Proj.awayι 𝒜 f hf hm) ⁻¹ᵁ Proj.basicOpen 𝒜 f) :
    Proj.awayToSection 𝒜 f ≫ (Proj.awayι 𝒜 f hf hm).appLE (Proj.basicOpen 𝒜 f) ⊤ e =
      (Scheme.ΓSpecIso (.of (Away 𝒜 f))).inv := by
  have := (Proj.basicOpenIsoAway 𝒜 f hf hm).isIso_hom
  rw [Proj.basicOpenIsoAway_hom] at this
  rw [← IsIso.eq_inv_comp, Iso.eq_comp_inv]
  refine IsIso.eq_inv_of_inv_hom_id ?_
  rw [← cancel_mono (Proj.basicOpen 𝒜 f).topIso.inv]
  simp only [Category.assoc, Category.id_comp]
  rw [← Proj.basicOpenToSpec_app_top, ← Proj.basicOpenIsoSpec_hom 𝒜 f hf hm,
    Scheme.Hom.app_eq_appLE]
  refine (Scheme.Hom.appLE_comp_appLE _ (Proj.awayι 𝒜 f hf hm) _ ⊤ _ e le_rfl).trans ?_
  simp only [Proj.awayι, Iso.hom_inv_id_assoc]; rfl

private lemma functionFieldMap_specMap_awayι_awayToSection {A B σ : Type u} [CommRing A]
    [CommRing B] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {f : A} {k : ℕ} (hf : f ∈ 𝒜 k) (hk : 0 < k) (e : Away 𝒜 f ≃+* B)
    [IsIntegral (Proj 𝒜)] [IsDomain B]
    [Nonempty (Proj.basicOpen 𝒜 f)] [Nonempty (⊤ : (Spec (.of B)).Opens)]
    (hdom : IsDominant (Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Proj.awayι 𝒜 f hf hk))
    (a : Away 𝒜 f) :
    let φ := Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Proj.awayι 𝒜 f hf hk
    have : IsDominant φ := hdom
    φ.functionFieldMap ((Proj 𝒜).germToFunctionField (Proj.basicOpen 𝒜 f)
      (Proj.awayToSection 𝒜 f a)) =
      (Spec (.of B)).germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of B)).inv (e a)) := by
  intro φ _
  let s := Proj.awayToSection 𝒜 f a
  have hf_top : (⊤ : (Spec (.of B)).Opens) ≤ φ ⁻¹ᵁ Proj.basicOpen 𝒜 f := fun q _ ↦ by
    rw [← Proj.opensRange_awayι 𝒜 f hf hk]
    exact ⟨Spec.map (CommRingCat.ofHom e.toRingHom) q, rfl⟩
  refine (ConcreteCategory.congr_hom (φ.germToFunctionField_functionFieldMap (Proj.basicOpen 𝒜 f))
    s).trans ?_
  have hres : (Spec (.of B)).germToFunctionField (φ ⁻¹ᵁ Proj.basicOpen 𝒜 f)
      (φ.app (Proj.basicOpen 𝒜 f) s) =
      (Spec (.of B)).germToFunctionField ⊤ (φ.appLE (Proj.basicOpen 𝒜 f) ⊤ hf_top s) :=
    ((Spec (.of B)).presheaf.germ_res_apply (homOfLE hf_top) (genericPoint _) trivial
      (φ.app _ s)).symm
  refine hres.trans (congrArg _ ?_)
  have he_away : (⊤ : (Spec (.of (Away 𝒜 f))).Opens) ≤
      (Proj.awayι 𝒜 f hf hk) ⁻¹ᵁ Proj.basicOpen 𝒜 f := fun q _ ↦ by
    rw [← Proj.opensRange_awayι 𝒜 f hf hk]; exact ⟨q, rfl⟩
  have he_spec : (⊤ : (Spec (.of B)).Opens) ≤
      (Spec.map (CommRingCat.ofHom e.toRingHom)) ⁻¹ᵁ ⊤ := fun _ _ ↦ trivial
  have hcomp := ConcreteCategory.congr_hom
    (Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom e.toRingHom))
      (Proj.awayι 𝒜 f hf hk) (Proj.basicOpen 𝒜 f) ⊤ ⊤ he_away he_spec) s
  refine hcomp.symm.trans ?_
  change (Spec.map (CommRingCat.ofHom e.toRingHom)).appLE ⊤ ⊤ he_spec
    ((Proj.awayι 𝒜 f hf hk).appLE (Proj.basicOpen 𝒜 f) ⊤ he_away s) = _
  rw [show (Proj.awayι 𝒜 f hf hk).appLE (Proj.basicOpen 𝒜 f) ⊤ he_away s =
      (Scheme.ΓSpecIso (.of (Away 𝒜 f))).inv a from
      ConcreteCategory.congr_hom (awayToSection_comp_awayι_appLE 𝒜 hf hk he_away) a]
  have hspec_app : (Spec.map (CommRingCat.ofHom e.toRingHom)).appLE ⊤ ⊤ he_spec =
      (Spec.map (CommRingCat.ofHom e.toRingHom)).appTop := Scheme.Hom.appLE_eq_app _
  rw [hspec_app]
  exact (ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom e.toRingHom)) a).symm

private lemma functionFieldMap_chartFromSpec_awayToSection_mk (K : Type u) [Field K] (n : ℕ)
    (i : Fin (n + 1)) {m : ℕ} {p : MvPolynomial (Fin (n + 1)) K}
    (hp : _root_.Ideal.Quotient.mk (botHomIdeal K n).toIdeal p ∈
      (botHomIdeal K n).quotientGrading (m • 1)) :
    have : Nonempty (⊤ : (Spec (.of (MvPolynomial (Fin n) K))).Opens) :=
      ⟨⟨genericPoint _, trivial⟩⟩
    (projectiveSpaceChartFromSpec K n i).functionFieldMap
        ((projectiveSpace K n).germToFunctionField (projectiveSpaceBasicOpen K n i)
          (Proj.awayToSection (botHomIdeal K n).quotientGrading _
            (Away.mk _ ((botHomIdeal K n).mk_X_mem_quotientGrading i) m _ hp))) =
      (Spec (.of (MvPolynomial (Fin n) K))).germToFunctionField ⊤
        ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) K))).inv (TauCeti.dehomogenize i p)) := by
  intro _
  have hneProj : Nonempty (Proj.basicOpen (botHomIdeal K n).quotientGrading
      (_root_.Ideal.Quotient.mk (botHomIdeal K n).toIdeal (MvPolynomial.X i))) :=
    instNonemptyProjectiveSpaceBasicOpen K n i
  have hIsInt : IsIntegral (Proj (botHomIdeal K n).quotientGrading) :=
    instIsIntegralProjectiveSpace K n
  exact (functionFieldMap_specMap_awayι_awayToSection (botHomIdeal K n).quotientGrading
    ((botHomIdeal K n).mk_X_mem_quotientGrading i) Nat.one_pos
    (projectiveSpaceChartAwayEquiv K n i).toRingEquiv
    (instIsDominantProjectiveSpaceChartFromSpec K n i)
    (Away.mk _ ((botHomIdeal K n).mk_X_mem_quotientGrading i) m _ hp)).trans
    (congrArg ((Spec (.of (MvPolynomial (Fin n) K))).germToFunctionField ⊤ ∘
      (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) K))).inv)
      (projectiveSpaceChartAwayEquiv_mk K n i hp))

private lemma chart_germToFunctionField_relation (K : Type u) [Field K] (n : ℕ) [NeZero n]
    {d : ℕ} {F : MvPolynomial (Fin (n + 1)) K} (hF : F.IsHomogeneous d) :
    let i0 : Fin (n + 1) := 0
    let i1 : Fin (n + 1) := ⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero (NeZero.ne n))⟩
    have hF_mem : _root_.Ideal.Quotient.mk (botHomIdeal K n).toIdeal F ∈
        (botHomIdeal K n).quotientGrading (d • 1) := by
      simpa using TauCeti.GradedAlgebra.mk_mem_quotientPiece _ (botHomIdeal K n).toIdeal
        ((MvPolynomial.mem_homogeneousSubmodule d F).mpr hF)
    have hX0d_mem : _root_.Ideal.Quotient.mk (botHomIdeal K n).toIdeal (MvPolynomial.X i0 ^ d) ∈
        (botHomIdeal K n).quotientGrading (d • 1) := by
      simpa using TauCeti.GradedAlgebra.mk_mem_quotientPiece _ (botHomIdeal K n).toIdeal
        ((MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i0 d))
    (projectiveSpace K n).germToFunctionField (projectiveSpaceBasicOpen K n i0)
        (Proj.awayToSection (botHomIdeal K n).quotientGrading _
          (Away.mk _ ((botHomIdeal K n).mk_X_mem_quotientGrading i0) d _ hF_mem)) *
      (projectiveSpace K n).germToFunctionField (projectiveSpaceBasicOpen K n i1)
        (Proj.awayToSection (botHomIdeal K n).quotientGrading _
          (Away.mk _ ((botHomIdeal K n).mk_X_mem_quotientGrading i1) d _ hX0d_mem)) =
      (projectiveSpace K n).germToFunctionField (projectiveSpaceBasicOpen K n i1)
        (Proj.awayToSection (botHomIdeal K n).quotientGrading _
          (Away.mk _ ((botHomIdeal K n).mk_X_mem_quotientGrading i1) d _ hF_mem)) := by
  intro i0 i1 hF_mem hX0d_mem
  let z0 := _root_.Ideal.Quotient.mk (botHomIdeal K n).toIdeal (MvPolynomial.X i0)
  let z1 := _root_.Ideal.Quotient.mk (botHomIdeal K n).toIdeal (MvPolynomial.X i1)
  let U01 : (projectiveSpace K n).Opens :=
    Proj.basicOpen (botHomIdeal K n).quotientGrading (z0 * z1)
  have hle0 : U01 ≤ projectiveSpaceBasicOpen K n i0 := Proj.basicOpen_mono _ _ _ ⟨z1, rfl⟩
  have hle1 : U01 ≤ projectiveSpaceBasicOpen K n i1 :=
    Proj.basicOpen_mono _ _ _ ⟨z0, mul_comm z0 z1⟩
  have hU01_eq : U01 = projectiveSpaceBasicOpen K n i0 ⊓ projectiveSpaceBasicOpen K n i1 :=
    Proj.basicOpen_mul (botHomIdeal K n).quotientGrading z0 z1
  have hgen0 : genericPoint (projectiveSpace K n) ∈ projectiveSpaceBasicOpen K n i0 :=
    ((genericPoint_spec (projectiveSpace K n)).mem_open_set_iff
      (projectiveSpaceBasicOpen K n i0).isOpen).mpr
      (by simpa using (inferInstance : Nonempty (projectiveSpaceBasicOpen K n i0)))
  have hgen1 : genericPoint (projectiveSpace K n) ∈ projectiveSpaceBasicOpen K n i1 :=
    ((genericPoint_spec (projectiveSpace K n)).mem_open_set_iff
      (projectiveSpaceBasicOpen K n i1).isOpen).mpr
      (by simpa using (inferInstance : Nonempty (projectiveSpaceBasicOpen K n i1)))
  have hgen01 : genericPoint (projectiveSpace K n) ∈ U01 := hU01_eq.symm ▸ ⟨hgen0, hgen1⟩
  have : Nonempty U01 := ⟨⟨genericPoint _, hgen01⟩⟩
  let sF0 : Γ(projectiveSpace K n, projectiveSpaceBasicOpen K n i0) :=
    Proj.awayToSection (botHomIdeal K n).quotientGrading z0
      (Away.mk _ ((botHomIdeal K n).mk_X_mem_quotientGrading i0) d _ hF_mem)
  let sX1 : Γ(projectiveSpace K n, projectiveSpaceBasicOpen K n i1) :=
    Proj.awayToSection (botHomIdeal K n).quotientGrading z1
      (Away.mk _ ((botHomIdeal K n).mk_X_mem_quotientGrading i1) d _ hX0d_mem)
  let sF1 : Γ(projectiveSpace K n, projectiveSpaceBasicOpen K n i1) :=
    Proj.awayToSection (botHomIdeal K n).quotientGrading z1
      (Away.mk _ ((botHomIdeal K n).mk_X_mem_quotientGrading i1) d _ hF_mem)
  change (projectiveSpace K n).germToFunctionField _ sF0 *
    (projectiveSpace K n).germToFunctionField _ sX1 =
    (projectiveSpace K n).germToFunctionField _ sF1
  have hres0 : (projectiveSpace K n).germToFunctionField _ sF0 =
      (projectiveSpace K n).germToFunctionField U01
        ((projectiveSpace K n).presheaf.map (homOfLE hle0).op sF0) :=
    ((projectiveSpace K n).presheaf.germ_res_apply (homOfLE hle0) _ hgen01 sF0).symm
  have hres1X : (projectiveSpace K n).germToFunctionField _ sX1 =
      (projectiveSpace K n).germToFunctionField U01
        ((projectiveSpace K n).presheaf.map (homOfLE hle1).op sX1) :=
    ((projectiveSpace K n).presheaf.germ_res_apply (homOfLE hle1) _ hgen01 sX1).symm
  have hres1F : (projectiveSpace K n).germToFunctionField _ sF1 =
      (projectiveSpace K n).germToFunctionField U01
        ((projectiveSpace K n).presheaf.map (homOfLE hle1).op sF1) :=
    ((projectiveSpace K n).presheaf.germ_res_apply (homOfLE hle1) _ hgen01 sF1).symm
  rw [hres0, hres1X, hres1F, ← map_mul]; congr 1
  have hm0 := fun a ↦ (ConcreteCategory.congr_hom
    (Proj.awayMap_awayToSection (botHomIdeal K n).quotientGrading
      ((botHomIdeal K n).mk_X_mem_quotientGrading i1) (rfl : z0 * z1 = z0 * z1)) a).symm
  have hm1 := fun a ↦ (ConcreteCategory.congr_hom
    (Proj.awayMap_awayToSection (botHomIdeal K n).quotientGrading
      ((botHomIdeal K n).mk_X_mem_quotientGrading i0) (mul_comm z0 z1)) a).symm
  refine ((congrArg₂ (· * ·) (hm0 _) (hm1 _)).trans ?_).trans (hm1 _).symm
  refine (map_mul (Proj.awayToSection (botHomIdeal K n).quotientGrading (z0 * z1)).hom
    _ _).symm.trans ?_
  apply congrArg (Proj.awayToSection (botHomIdeal K n).quotientGrading (z0 * z1)).hom
  apply HomogeneousLocalization.val_injective
  change (awayMap (botHomIdeal K n).quotientGrading
        ((botHomIdeal K n).mk_X_mem_quotientGrading i1) (rfl : z0 * z1 = z0 * z1)
        (Away.mk _ ((botHomIdeal K n).mk_X_mem_quotientGrading i0) d _ hF_mem) *
      awayMap (botHomIdeal K n).quotientGrading
        ((botHomIdeal K n).mk_X_mem_quotientGrading i0) (mul_comm z0 z1)
        (Away.mk _ ((botHomIdeal K n).mk_X_mem_quotientGrading i1) d _ hX0d_mem)).val =
    (awayMap (botHomIdeal K n).quotientGrading
      ((botHomIdeal K n).mk_X_mem_quotientGrading i0) (mul_comm z0 z1)
      (Away.mk _ ((botHomIdeal K n).mk_X_mem_quotientGrading i1) d _ hF_mem)).val
  rw [HomogeneousLocalization.val_mul]
  erw [HomogeneousLocalization.val_awayMap_mk, HomogeneousLocalization.val_awayMap_mk,
    HomogeneousLocalization.val_awayMap_mk]
  rw [Localization.mk_mul]
  refine Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr ⟨1, ?_⟩)
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul]
  change (z0 * z1) ^ d *
      (_root_.Ideal.Quotient.mk (botHomIdeal K n).toIdeal F * z1 ^ d *
        (_root_.Ideal.Quotient.mk (botHomIdeal K n).toIdeal (MvPolynomial.X i0 ^ d) * z0 ^ d)) =
    ((z0 * z1) ^ d * (z0 * z1) ^ d) *
      (_root_.Ideal.Quotient.mk (botHomIdeal K n).toIdeal F * z0 ^ d)
  have hz0d : _root_.Ideal.Quotient.mk (botHomIdeal K n).toIdeal (MvPolynomial.X i0 ^ d) =
      z0 ^ d := map_pow _ _ _
  rw [hz0d]; ring

private lemma ord_spec_irreducible {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] [Nonempty (⊤ : (Spec (.of A)).Opens)] {f : A} (hf : Irreducible f)
    (hprime : Prime f) (Q : CodimensionOnePoint (Spec (.of A))) :
    (Spec (.of A)).ord ((Spec (.of A)).germToFunctionField ⊤
        ((Scheme.ΓSpecIso (.of A)).inv f)) Q =
      if (Q.1 : PrimeSpectrum A).asIdeal = _root_.Ideal.span {f} then 1 else 0 := by
  let pq : PrimeSpectrum A := Q.1
  have hpq : pq.asIdeal.IsPrime := pq.isPrime
  have hht : pq.asIdeal.height = 1 := (idealHeight_eq_coheight (.of A) pq).trans Q.2
  rw [SchemeWeilDivisor.ord_spec_global_section f Q]
  by_cases hmem : f ∈ pq.asIdeal
  · have hspan_prime : (_root_.Ideal.span {f}).IsPrime :=
      (_root_.Ideal.span_singleton_prime hf.ne_zero).mpr hprime
    have hbot_lt : (⊥ : _root_.Ideal A) < _root_.Ideal.span {f} :=
      bot_lt_iff_ne_bot.mpr ((_root_.Ideal.span_singleton_eq_bot).not.mpr hf.ne_zero)
    have hle : _root_.Ideal.span {f} ≤ pq.asIdeal :=
      (_root_.Ideal.span_singleton_le_iff_mem pq.asIdeal).mpr hmem
    have hEq : pq.asIdeal = _root_.Ideal.span {f} := by
      by_contra hne
      have h1 := _root_.Ideal.height_add_one_le_of_lt_of_isPrime hbot_lt
      have h2 := _root_.Ideal.height_add_one_le_of_lt_of_isPrime
        (lt_of_le_of_ne hle (Ne.symm hne))
      rw [_root_.Ideal.height_bot, zero_add] at h1; rw [hht] at h2
      exact absurd ((add_le_add_left h1 1).trans h2) (by decide)
    have hite1 : (if pq.asIdeal = _root_.Ideal.span {f} then (1 : ℤ) else 0) = 1 :=
      ite_eq_left_iff.mpr fun h ↦ absurd hEq h
    rw [hite1]
    have : IsDomain (Localization.AtPrime pq.asIdeal) :=
      IsLocalization.isDomain_of_le_nonZeroDivisors _ pq.asIdeal.primeCompl_le_nonZeroDivisors
    have : IsDiscreteValuationRing (Localization.AtPrime pq.asIdeal) :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one hht _
    have hmap_span : pq.asIdeal.map (algebraMap A (Localization.AtPrime pq.asIdeal)) =
        (_root_.Ideal.span {f}).map (algebraMap A (Localization.AtPrime pq.asIdeal)) :=
      congrArg (_root_.Ideal.map _) hEq
    have hmax : maximalIdeal (Localization.AtPrime pq.asIdeal) =
        _root_.Ideal.span {algebraMap A (Localization.AtPrime pq.asIdeal) f} := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal pq.asIdeal
        (Localization.AtPrime pq.asIdeal), hmap_span, _root_.Ideal.map_span, Set.image_singleton]
    rw [Ring.ord_of_irreducible ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hmax),
      ENat.toNat_one, Nat.cast_one]
  · have hne : pq.asIdeal ≠ _root_.Ideal.span {f} := fun hEq ↦
      hmem (hEq ▸ _root_.Ideal.mem_span_singleton_self f)
    have hite0 : (if pq.asIdeal = _root_.Ideal.span {f} then (1 : ℤ) else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hne
    rw [hite0,
      Ring.ord_of_isUnit ((IsLocalization.AtPrime.isUnit_to_map_iff _ pq.asIdeal f).mpr hmem),
      ENat.toNat_zero, Nat.cast_zero]

private lemma mk_notMem_span_mk_X_zero_of_not_dvd {K : Type u} [Field K] {n : ℕ}
    {F : MvPolynomial (Fin (n + 1)) K} (hdvd0 : ¬ MvPolynomial.X (0 : Fin (n + 1)) ∣ F) :
    _root_.Ideal.Quotient.mk (botHomIdeal K n).toIdeal F ∉
      _root_.Ideal.span
        {_root_.Ideal.Quotient.mk (botHomIdeal K n).toIdeal
          (MvPolynomial.X (0 : Fin (n + 1)))} := by
  intro hmem
  obtain ⟨qbar, hqbar⟩ := _root_.Ideal.mem_span_singleton.mp hmem
  obtain ⟨q0, rfl⟩ := _root_.Ideal.Quotient.mk_surjective qbar
  rw [← map_mul] at hqbar
  have hsub : _root_.Ideal.Quotient.mk (botHomIdeal K n).toIdeal
      (F - MvPolynomial.X (0 : Fin (n + 1)) * q0) = 0 := by
    rw [map_sub, hqbar, sub_self]
  exact hdvd0 ⟨q0, sub_eq_zero.mp (_root_.Ideal.mem_bot.mp
    (_root_.Ideal.Quotient.eq_zero_iff_mem.mp hsub))⟩

private lemma divisorClass_projectiveSpaceHypersurfacePoint_of_X_zero_dvd (K : Type u) [Field K]
    {n d : ℕ} [NeZero n] (F : MvPolynomial (Fin (n + 1)) K) (hF : F.IsHomogeneous d)
    (hirr : Irreducible F) (hdvd0 : MvPolynomial.X (0 : Fin (n + 1)) ∣ F) :
    (WeilDivisor.OrderSystem.ofScheme (projectiveSpace K n)).divisorClass
        (WeilDivisor.ofPoint (projectiveSpaceHypersurfacePoint K F hF hirr)) =
      (d : ℤ) • projectiveSpaceHyperplaneClass K n := by
  have hassoc : Associated (MvPolynomial.X (0 : Fin (n + 1))) F :=
    MvPolynomial.prime_X.irreducible.associated_of_dvd hirr hdvd0
  obtain ⟨u, hu⟩ := hassoc
  have hu_deg0 : (u : MvPolynomial (Fin (n + 1)) K).totalDegree = 0 := by
    have h1 : (u : MvPolynomial (Fin (n + 1)) K).totalDegree +
        (↑u⁻¹ : MvPolynomial (Fin (n + 1)) K).totalDegree = 0 := by
      rw [← MvPolynomial.totalDegree_mul_of_isDomain u.ne_zero (Units.ne_zero u⁻¹),
        Units.mul_inv, MvPolynomial.totalDegree_one]
    omega
  have hd1 : d = 1 := by
    have hdegF := hF.totalDegree hirr.ne_zero
    rw [← hu, MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero _) u.ne_zero,
      MvPolynomial.totalDegree_X, hu_deg0, add_zero] at hdegF
    exact hdegF.symm
  subst hd1
  have hpt_eq :
      projectiveSpaceHypersurfacePoint K F hF hirr = projectiveSpaceHyperplane K n := by
    apply Subtype.ext; apply ProjectiveSpectrum.ext; apply HomogeneousIdeal.ext
    rw [projectiveSpaceHyperplane_def,
      asHomogeneousIdeal_projectiveSpaceHypersurfacePoint,
      asHomogeneousIdeal_projectiveSpaceHypersurfacePoint]
    refine le_antisymm (_root_.Ideal.span_singleton_le_iff_mem _ |>.mpr ?_)
      (_root_.Ideal.span_singleton_le_iff_mem _ |>.mpr ?_)
    · rw [← hu, map_mul]
      exact _root_.Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
    · have hX0 : MvPolynomial.X (0 : Fin (n + 1)) =
          F * ((u⁻¹ : (MvPolynomial (Fin (n + 1)) K)ˣ) : MvPolynomial (Fin (n + 1)) K) := by
        rw [← hu, mul_assoc, Units.mul_inv, mul_one]
      rw [hX0, map_mul]
      exact _root_.Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
  rw [hpt_eq, Nat.cast_one, one_smul, projectiveSpaceHyperplaneClass_def]

private lemma ord_awayToSection_at_basicOpen_zero (K : Type u) [Field K] {n d : ℕ} [NeZero n]
    (F : MvPolynomial (Fin (n + 1)) K) (hF : F.IsHomogeneous d)
    (hirr : Irreducible F) (hdvd0 : ¬ MvPolynomial.X (0 : Fin (n + 1)) ∣ F)
    (hF_mem : _root_.Ideal.Quotient.mk (botHomIdeal K n).toIdeal F ∈
      (botHomIdeal K n).quotientGrading (d • 1))
    (y : CodimensionOnePoint (projectiveSpace K n))
    (hy0 : (y : projectiveSpace K n) ∈ projectiveSpaceBasicOpen K n 0) :
    (projectiveSpace K n).ord
        ((projectiveSpace K n).germToFunctionField (projectiveSpaceBasicOpen K n 0)
          (Proj.awayToSection (botHomIdeal K n).quotientGrading _
            (Away.mk _ ((botHomIdeal K n).mk_X_mem_quotientGrading 0) d _ hF_mem))) y =
      WeilDivisor.coeff (WeilDivisor.ofPoint (projectiveSpaceHypersurfacePoint K F hF hirr)) y -
        (d : ℤ) * WeilDivisor.coeff (WeilDivisor.ofPoint (projectiveSpaceHyperplane K n)) y := by
  let i0 : Fin (n + 1) := 0
  have : Nonempty (⊤ : (Spec (.of (MvPolynomial (Fin n) K))).Opens) :=
    ⟨⟨genericPoint _, trivial⟩⟩
  have hf0_irr : Irreducible (TauCeti.dehomogenize i0 F) :=
    (MvPolynomial.irreducible_dehomogenize_iff hF hdvd0).mpr hirr
  obtain ⟨q0, hq0_eq⟩ := exists_projectiveSpaceChartFromSpec_eq hy0
  have hy_ne_H0 : y ≠ projectiveSpaceHyperplane K n := fun hEq ↦ by
    have hnot : (projectiveSpaceHyperplane K n : projectiveSpace K n) ∉
        projectiveSpaceBasicOpen K n i0 := by
      have := codimensionOnePoint_notMem_basicOpen_zero_eq_singleton K n
      exact (Set.ext_iff.mp this (projectiveSpaceHyperplane K n)).mpr rfl
    exact hnot (hEq ▸ hy0)
  rw [WeilDivisor.coeff_ofPoint_of_ne hy_ne_H0, mul_zero, sub_zero]
  let Q0 : CodimensionOnePoint (Spec (.of (MvPolynomial (Fin n) K))) :=
    ⟨q0, (coheight_eq_of_isOpenImmersion (projectiveSpaceChartFromSpec K n i0)).symm.trans
      (hq0_eq.symm ▸ y.2)⟩
  have hord_eq : (projectiveSpace K n).ord
      ((projectiveSpace K n).germToFunctionField (projectiveSpaceBasicOpen K n i0)
        (Proj.awayToSection (botHomIdeal K n).quotientGrading _
          (Away.mk _ ((botHomIdeal K n).mk_X_mem_quotientGrading i0) d _ hF_mem))) y =
      (Spec (.of (MvPolynomial (Fin n) K))).ord
        ((projectiveSpaceChartFromSpec K n i0).functionFieldMap
          ((projectiveSpace K n).germToFunctionField (projectiveSpaceBasicOpen K n i0)
            (Proj.awayToSection (botHomIdeal K n).quotientGrading _
              (Away.mk _ ((botHomIdeal K n).mk_X_mem_quotientGrading i0) d _ hF_mem)))) Q0 := by
    rw [Scheme.ord_functionFieldMap (projectiveSpaceChartFromSpec K n i0) _ Q0.1, hq0_eq]
  rw [hord_eq, functionFieldMap_chartFromSpec_awayToSection_mk K n i0 hF_mem,
    ord_spec_irreducible hf0_irr hf0_irr.prime Q0]
  let q_F : Spec (.of (MvPolynomial (Fin n) K)) :=
    ⟨_root_.Ideal.span {TauCeti.dehomogenize i0 F},
      (_root_.Ideal.span_singleton_prime hf0_irr.ne_zero).mpr hf0_irr.prime⟩
  have hchart_qF : projectiveSpaceChartFromSpec K n i0 q_F =
      (projectiveSpaceHypersurfacePoint K F hF hirr : projectiveSpace K n) :=
    projectiveSpaceChartFromSpec_span_dehomogenize K hF hirr i0 hdvd0 q_F rfl
  by_cases hy_HF : y = projectiveSpaceHypersurfacePoint K F hF hirr
  · rw [hy_HF, WeilDivisor.coeff_ofPoint_self]
    have hq0_qF : q0 = q_F := (projectiveSpaceChartFromSpec K n i0).isOpenEmbedding.injective
      (hq0_eq.trans (hy_HF ▸ hchart_qF.symm))
    have hId : (Q0.1 : PrimeSpectrum _).asIdeal =
        _root_.Ideal.span {TauCeti.dehomogenize i0 F} := congrArg PrimeSpectrum.asIdeal hq0_qF
    exact ite_eq_left_iff.mpr fun h ↦ absurd hId h
  · rw [WeilDivisor.coeff_ofPoint_of_ne hy_HF]
    have hId : (Q0.1 : PrimeSpectrum _).asIdeal ≠
        _root_.Ideal.span {TauCeti.dehomogenize i0 F} := fun hEqId ↦
      hy_HF <| Subtype.ext <| hq0_eq.symm.trans
        ((congrArg (projectiveSpaceChartFromSpec K n i0) (PrimeSpectrum.ext hEqId)).trans hchart_qF)
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hId

private lemma ord_awayToSection_at_hyperplane (K : Type u) [Field K] {n d : ℕ} [NeZero n]
    (F : MvPolynomial (Fin (n + 1)) K) (hF : F.IsHomogeneous d)
    (hdvd0 : ¬ MvPolynomial.X (0 : Fin (n + 1)) ∣ F)
    (hF_mem : _root_.Ideal.Quotient.mk (botHomIdeal K n).toIdeal F ∈
      (botHomIdeal K n).quotientGrading (d • 1))
    (hgF0_ne : (projectiveSpace K n).germToFunctionField (projectiveSpaceBasicOpen K n 0)
      (Proj.awayToSection (botHomIdeal K n).quotientGrading _
        (Away.mk _ ((botHomIdeal K n).mk_X_mem_quotientGrading 0) d _ hF_mem)) ≠ 0) :
    (projectiveSpace K n).ord
        ((projectiveSpace K n).germToFunctionField (projectiveSpaceBasicOpen K n 0)
          (Proj.awayToSection (botHomIdeal K n).quotientGrading _
            (Away.mk _ ((botHomIdeal K n).mk_X_mem_quotientGrading 0) d _ hF_mem)))
        (projectiveSpaceHyperplane K n) = -(d : ℤ) := by
  let i0 : Fin (n + 1) := 0
  let i1 : Fin (n + 1) := ⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero (NeZero.ne n))⟩
  have : Nonempty (⊤ : (Spec (.of (MvPolynomial (Fin n) K))).Opens) :=
    ⟨⟨genericPoint _, trivial⟩⟩
  have hX0d_mem : _root_.Ideal.Quotient.mk (botHomIdeal K n).toIdeal (MvPolynomial.X i0 ^ d) ∈
      (botHomIdeal K n).quotientGrading (d • 1) := by
    simpa using TauCeti.GradedAlgebra.mk_mem_quotientPiece _ (botHomIdeal K n).toIdeal
      ((MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i0 d))
  have hX1_ndvd_X0 :
      ¬ (MvPolynomial.X i1 : MvPolynomial (Fin (n + 1)) K) ∣ MvPolynomial.X i0 := by
    rintro ⟨q0, hq0⟩
    have hev := congrArg (MvPolynomial.eval fun k : Fin (n + 1) ↦
      if k = i1 then (0 : K) else 1) hq0
    simp [i0, i1] at hev
  let hf1_X0 : Irreducible (TauCeti.dehomogenize i1 (MvPolynomial.X i0)) :=
    (MvPolynomial.irreducible_dehomogenize_iff (MvPolynomial.isHomogeneous_X K i0) hX1_ndvd_X0).mpr
      MvPolynomial.prime_X.irreducible
  let q_H0 : Spec (.of (MvPolynomial (Fin n) K)) :=
    ⟨_root_.Ideal.span {TauCeti.dehomogenize i1 (MvPolynomial.X i0)},
      (_root_.Ideal.span_singleton_prime hf1_X0.ne_zero).mpr hf1_X0.prime⟩
  have hchart_H0 : projectiveSpaceChartFromSpec K n i1 q_H0 =
      (projectiveSpaceHyperplane K n : projectiveSpace K n) := by
    rw [projectiveSpaceHyperplane_def]
    exact projectiveSpaceChartFromSpec_span_dehomogenize K (MvPolynomial.isHomogeneous_X K i0)
      MvPolynomial.prime_X.irreducible i1 hX1_ndvd_X0 q_H0 rfl
  let Q_H0 : CodimensionOnePoint (Spec (.of (MvPolynomial (Fin n) K))) :=
    ⟨q_H0, (coheight_eq_of_isOpenImmersion (projectiveSpaceChartFromSpec K n i1)).symm.trans
      (hchart_H0.symm ▸ (projectiveSpaceHyperplane K n).2)⟩
  let gF0 := (projectiveSpace K n).germToFunctionField (projectiveSpaceBasicOpen K n i0)
    (Proj.awayToSection (botHomIdeal K n).quotientGrading _
      (Away.mk _ ((botHomIdeal K n).mk_X_mem_quotientGrading i0) d _ hF_mem))
  let gX1 := (projectiveSpace K n).germToFunctionField (projectiveSpaceBasicOpen K n i1)
    (Proj.awayToSection (botHomIdeal K n).quotientGrading _
      (Away.mk _ ((botHomIdeal K n).mk_X_mem_quotientGrading i1) d _ hX0d_mem))
  let gF1 := (projectiveSpace K n).germToFunctionField (projectiveSpaceBasicOpen K n i1)
    (Proj.awayToSection (botHomIdeal K n).quotientGrading _
      (Away.mk _ ((botHomIdeal K n).mk_X_mem_quotientGrading i1) d _ hF_mem))
  have hrel : gF0 * gX1 = gF1 := chart_germToFunctionField_relation K n hF
  have hdeh_X0d : TauCeti.dehomogenize i1
      (MvPolynomial.X i0 ^ d : MvPolynomial (Fin (n + 1)) K) ≠ 0 := by
    rw [map_pow]; exact pow_ne_zero d hf1_X0.ne_zero
  have hgX1_ne : gX1 ≠ 0 := fun h0 ↦ by
    have hmap0 : (projectiveSpaceChartFromSpec K n i1).functionFieldMap gX1 = 0 := by
      change (projectiveSpaceChartFromSpec K n i1).functionFieldMap.hom gX1 = 0; rw [h0, map_zero]
    rw [functionFieldMap_chartFromSpec_awayToSection_mk K n i1 hX0d_mem] at hmap0
    have hsec0 := (Spec (.of (MvPolynomial (Fin n) K))).germToFunctionField_injective ⊤
      (hmap0.trans (map_zero _).symm)
    exact hdeh_X0d
      ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) K))).commRingCatIsoToRingEquiv.symm.injective
        (hsec0.trans (map_zero _).symm))
  have hord_sum : (projectiveSpace K n).ord gF0 (projectiveSpaceHyperplane K n) +
      (projectiveSpace K n).ord gX1 (projectiveSpaceHyperplane K n) =
      (projectiveSpace K n).ord gF1 (projectiveSpaceHyperplane K n) := by
    rw [← (projectiveSpace K n).ord_mul hgF0_ne hgX1_ne, hrel]
  have hord_F1 : (projectiveSpace K n).ord gF1 (projectiveSpaceHyperplane K n) = 0 := by
    rw [← hchart_H0, ← Scheme.ord_functionFieldMap (projectiveSpaceChartFromSpec K n i1) gF1 Q_H0.1,
      functionFieldMap_chartFromSpec_awayToSection_mk K n i1 hF_mem,
      SchemeWeilDivisor.ord_spec_global_section _ Q_H0]
    have hnotMem : TauCeti.dehomogenize i1 F ∉ q_H0.asIdeal := by
      rw [← mem_asHomogeneousIdeal_projectiveSpaceChartFromSpec K n i1 q_H0 hF, hchart_H0]
      intro hmem
      change _root_.Ideal.Quotient.mk (botHomIdeal K n).toIdeal F ∈
        ((projectiveSpaceHyperplane K n : projectiveSpace K n).asHomogeneousIdeal).toIdeal
        at hmem
      rw [projectiveSpaceHyperplane_def,
        asHomogeneousIdeal_projectiveSpaceHypersurfacePoint] at hmem
      exact mk_notMem_span_mk_X_zero_of_not_dvd hdvd0 hmem
    have : (q_H0 : PrimeSpectrum (MvPolynomial (Fin n) K)).asIdeal.IsPrime := q_H0.isPrime
    rw [Ring.ord_of_isUnit ((IsLocalization.AtPrime.isUnit_to_map_iff _
      (q_H0 : PrimeSpectrum _).asIdeal _).mpr hnotMem), ENat.toNat_zero, Nat.cast_zero]
  have hord_X1 : (projectiveSpace K n).ord gX1 (projectiveSpaceHyperplane K n) = (d : ℤ) := by
    rw [← hchart_H0, ← Scheme.ord_functionFieldMap (projectiveSpaceChartFromSpec K n i1) gX1 Q_H0.1,
      functionFieldMap_chartFromSpec_awayToSection_mk K n i1 hX0d_mem]
    have hpow_sec :
        (Spec (.of (MvPolynomial (Fin n) K))).germToFunctionField ⊤
          ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) K))).inv
            (TauCeti.dehomogenize i1 (MvPolynomial.X i0 ^ d))) =
        ((Spec (.of (MvPolynomial (Fin n) K))).germToFunctionField ⊤
          ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) K))).inv
            (TauCeti.dehomogenize i1 (MvPolynomial.X i0)))) ^ d := by
      rw [map_pow (TauCeti.dehomogenize i1),
        map_pow ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) K))).inv).hom,
        map_pow ((Spec (.of (MvPolynomial (Fin n) K))).germToFunctionField ⊤).hom]
    change (Spec (.of (MvPolynomial (Fin n) K))).ord _ Q_H0 = (d : ℤ)
    rw [hpow_sec]
    let eΓ := (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) K))).commRingCatIsoToRingEquiv
    let f_X0 := (Spec (.of (MvPolynomial (Fin n) K))).germToFunctionField ⊤
      ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) K))).inv
        (TauCeti.dehomogenize i1 (MvPolynomial.X i0)))
    have hf_X0_ne : f_X0 ≠ 0 :=
      (map_ne_zero_iff _
        ((Spec (.of (MvPolynomial (Fin n) K))).germToFunctionField_injective ⊤)).mpr
        ((map_ne_zero_iff eΓ.symm eΓ.symm.injective).mpr hf1_X0.ne_zero)
    have hord_pow : ∀ k : ℕ,
        (Spec (.of (MvPolynomial (Fin n) K))).ord (f_X0 ^ k) Q_H0 =
          (k : ℤ) * (Spec (.of (MvPolynomial (Fin n) K))).ord f_X0 Q_H0 := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, (Spec (.of (MvPolynomial (Fin n) K))).ord_mul (pow_ne_zero k hf_X0_ne)
          hf_X0_ne, ih, Nat.cast_add, Nat.cast_one, add_one_mul]
    change (Spec (.of (MvPolynomial (Fin n) K))).ord (f_X0 ^ d) Q_H0 = (d : ℤ)
    rw [hord_pow d, ord_spec_irreducible hf1_X0 hf1_X0.prime Q_H0]
    have hId : (Q_H0.1 : PrimeSpectrum _).asIdeal =
        _root_.Ideal.span {TauCeti.dehomogenize i1 (MvPolynomial.X i0)} := rfl
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hId h, mul_one]
  change (projectiveSpace K n).ord gF0 (projectiveSpaceHyperplane K n) = -(d : ℤ)
  omega

end RationalFunctionOrders

section HypersurfaceClassAndTorsion

/-- **Hypersurface class formula $[H_F] = d \cdot [H_0]$ in $\mathrm{Cl}(\mathbb{P}^n_K)$.**
For every irreducible homogeneous polynomial $F \in K[Z_0, \dots, Z_n]$ of total degree $d$
($n \ge 1$; automatically $d \ge 1$), the prime Weil divisor $[H_F]$ has degree $d$ in
$\mathrm{Cl}(\mathbb{P}^n_K)$. -/
theorem divisorClass_projectiveSpaceHypersurfacePoint (K : Type u) [Field K] {n d : ℕ} [NeZero n]
    (F : MvPolynomial (Fin (n + 1)) K) (hF : F.IsHomogeneous d) (hirr : Irreducible F) :
    (WeilDivisor.OrderSystem.ofScheme (projectiveSpace K n)).divisorClass
        (WeilDivisor.ofPoint (projectiveSpaceHypersurfacePoint K F hF hirr)) =
      (d : ℤ) • projectiveSpaceHyperplaneClass K n := by
  by_cases hdvd0 : MvPolynomial.X (0 : Fin (n + 1)) ∣ F
  · exact divisorClass_projectiveSpaceHypersurfacePoint_of_X_zero_dvd K F hF hirr hdvd0
  · let i0 : Fin (n + 1) := 0
    have hF_mem : _root_.Ideal.Quotient.mk (botHomIdeal K n).toIdeal F ∈
        (botHomIdeal K n).quotientGrading (d • 1) := by
      simpa using TauCeti.GradedAlgebra.mk_mem_quotientPiece _ (botHomIdeal K n).toIdeal
        ((MvPolynomial.mem_homogeneousSubmodule d F).mpr hF)
    have : Nonempty (⊤ : (Spec (.of (MvPolynomial (Fin n) K))).Opens) :=
      ⟨⟨genericPoint _, trivial⟩⟩
    let sF0 : Γ(projectiveSpace K n, projectiveSpaceBasicOpen K n i0) :=
      Proj.awayToSection (botHomIdeal K n).quotientGrading _
        (Away.mk _ ((botHomIdeal K n).mk_X_mem_quotientGrading i0) d _ hF_mem)
    let gF0 := (projectiveSpace K n).germToFunctionField (projectiveSpaceBasicOpen K n i0) sF0
    have hf0_irr : Irreducible (TauCeti.dehomogenize i0 F) :=
      (MvPolynomial.irreducible_dehomogenize_iff hF hdvd0).mpr hirr
    have hgF0_ne : gF0 ≠ 0 := fun h0 ↦ by
      have hmap0 : (projectiveSpaceChartFromSpec K n i0).functionFieldMap gF0 = 0 := by
        change (projectiveSpaceChartFromSpec K n i0).functionFieldMap.hom gF0 = 0
        rw [h0, map_zero]
      rw [functionFieldMap_chartFromSpec_awayToSection_mk K n i0 hF_mem] at hmap0
      have hsec0 := (Spec (.of (MvPolynomial (Fin n) K))).germToFunctionField_injective ⊤
        (hmap0.trans (map_zero _).symm)
      exact hf0_irr.ne_zero
        ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) K))).commRingCatIsoToRingEquiv.symm.injective
          (hsec0.trans (map_zero _).symm))
    let gUnit : Additive (projectiveSpace K n).functionFieldˣ :=
      Additive.ofMul (Units.mk0 gF0 hgF0_ne)
    suffices hdiv :
        (WeilDivisor.OrderSystem.ofScheme (projectiveSpace K n)).principalDivisor gUnit =
          WeilDivisor.ofPoint (projectiveSpaceHypersurfacePoint K F hF hirr) -
            (d : ℤ) • WeilDivisor.ofPoint (projectiveSpaceHyperplane K n) by
      rw [projectiveSpaceHyperplaneClass_def, ← map_zsmul, ← sub_eq_zero, ← map_sub, ← hdiv,
        WeilDivisor.OrderSystem.divisorClass_principalDivisor]
    refine WeilDivisor.ext fun y ↦ ?_
    rw [WeilDivisor.OrderSystem.coeff_principalDivisor, WeilDivisor.OrderSystem.ofScheme_ord,
      SchemeWeilDivisor.orderAt_apply, toMul_ofMul, Units.val_mk0, WeilDivisor.coeff_sub,
      WeilDivisor.coeff_zsmul]
    by_cases hy0 : (y : projectiveSpace K n) ∈ projectiveSpaceBasicOpen K n i0
    · exact ord_awayToSection_at_basicOpen_zero K F hF hirr hdvd0 hF_mem y hy0
    · have hy_H0 : y = projectiveSpaceHyperplane K n :=
        (Set.ext_iff.mp (codimensionOnePoint_notMem_basicOpen_zero_eq_singleton K n) y).mp hy0
      subst hy_H0
      have hH0_ne_HF : projectiveSpaceHyperplane K n ≠
          projectiveSpaceHypersurfacePoint K F hF hirr := fun hEq ↦ by
        have hId := congrArg (fun z : CodimensionOnePoint (projectiveSpace K n) ↦
          ((z : projectiveSpace K n).asHomogeneousIdeal).toIdeal) hEq.symm
        rw [projectiveSpaceHyperplane_def, asHomogeneousIdeal_projectiveSpaceHypersurfacePoint,
          asHomogeneousIdeal_projectiveSpaceHypersurfacePoint] at hId
        exact mk_notMem_span_mk_X_zero_of_not_dvd hdvd0
          (hId ▸ _root_.Ideal.mem_span_singleton_self _)
      rw [WeilDivisor.coeff_ofPoint_of_ne hH0_ne_HF, WeilDivisor.coeff_ofPoint_self, mul_one,
        zero_sub]
      exact ord_awayToSection_at_hyperplane K F hF hdvd0 hF_mem hgF0_ne

/-- Quotient equivalence `Q ≃+ ZMod d` induced by an isomorphism `ℤ ≃+ G` and a surjection
`π : G →+ Q` whose kernel is generated by `e d`. -/
def zmodEquivOfIntEquiv {G Q : Type*} [AddCommGroup G] [AddCommGroup Q]
    (e : ℤ ≃+ G) (π : G →+ Q) (hsurj : Function.Surjective π) (d : ℕ)
    (hker : π.ker = AddSubgroup.zmultiples (e (d : ℤ))) :
    Q ≃+ ZMod d := by
  let ψ : ℤ →+ Q := π.comp e.toAddMonoidHom
  have hψ_surj : Function.Surjective ψ := hsurj.comp e.surjective
  have hiff : ∀ m : ℤ, m ∈ ψ.ker ↔ m ∈ (Int.castAddHom (ZMod d)).ker := fun m ↦ by
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      ← AddMonoidHom.mem_ker, hker, AddSubgroup.mem_zmultiples_iff,
      AddMonoidHom.mem_ker, Int.coe_castAddHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · have hm : k • (d : ℤ) = m := e.injective (by rw [map_zsmul, hk])
      refine ⟨k, ?_⟩
      rw [← hm, zsmul_eq_mul]
      exact mul_comm k (d : ℤ)
    · refine ⟨k, ?_⟩
      have hk' : k • (d : ℤ) = m := by
        rw [zsmul_eq_mul, hk]
        exact mul_comm k (d : ℤ)
      rw [← map_zsmul, hk']
  let f : ℤ ⧸ ψ.ker →+ ZMod d :=
    QuotientAddGroup.lift ψ.ker (Int.castAddHom (ZMod d)) fun m hm ↦ (hiff m).mp hm
  have hf_bij : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).mpr fun x hx ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨m, rfl⟩ := QuotientAddGroup.mk'_surjective ψ.ker x
      exact (QuotientAddGroup.eq_zero_iff m).mpr ((hiff m).mpr hx)
    · obtain ⟨m, rfl⟩ := ZMod.intCast_surjective z
      exact ⟨QuotientAddGroup.mk m, rfl⟩
  exact (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj).symm.trans
    (AddEquiv.ofBijective f hf_bij)

/-- Definitional unfolding of `zmodEquivOfIntEquiv`. -/
theorem zmodEquivOfIntEquiv_def {G Q : Type*} [AddCommGroup G] [AddCommGroup Q]
    (e : ℤ ≃+ G) (π : G →+ Q) (hsurj : Function.Surjective π) (d : ℕ)
    (hker : π.ker = AddSubgroup.zmultiples (e (d : ℤ))) (x : Q) :
    zmodEquivOfIntEquiv e π hsurj d hker x =
      (QuotientAddGroup.lift (π.comp e.toAddMonoidHom).ker (Int.castAddHom (ZMod d))
        fun m hm ↦ by
          rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
            ← AddMonoidHom.mem_ker, hker, AddSubgroup.mem_zmultiples_iff] at hm
          rw [AddMonoidHom.mem_ker, Int.coe_castAddHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
          rcases hm with ⟨k, hk⟩
          have hm' : k • (d : ℤ) = m := e.injective (by rw [map_zsmul, hk])
          exact ⟨k, by rw [← hm', zsmul_eq_mul]; exact mul_comm k (d : ℤ)⟩)
        ((QuotientAddGroup.quotientKerEquivOfSurjective (π.comp e.toAddMonoidHom)
          (hsurj.comp e.surjective)).symm x) := rfl

/-- Evaluation of `zmodEquivOfIntEquiv` on the image `π (e m)`. -/
@[simp, grind =]
lemma zmodEquivOfIntEquiv_apply {G Q : Type*} [AddCommGroup G] [AddCommGroup Q]
    (e : ℤ ≃+ G) (π : G →+ Q) (hsurj : Function.Surjective π) (d : ℕ)
    (hker : π.ker = AddSubgroup.zmultiples (e (d : ℤ))) (m : ℤ) :
    zmodEquivOfIntEquiv e π hsurj d hker (π (e m)) = (m : ZMod d) := by
  let ψ : ℤ →+ Q := π.comp e.toAddMonoidHom
  have hψ_surj : Function.Surjective ψ := hsurj.comp e.surjective
  have hmk : (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj).symm (ψ m) =
      QuotientAddGroup.mk m := by
    apply (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj).injective
    rw [AddEquiv.apply_symm_apply]
    rfl
  rw [zmodEquivOfIntEquiv_def]
  change (QuotientAddGroup.lift ψ.ker (Int.castAddHom (ZMod d)) _)
      ((QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj).symm (ψ m)) = (m : ZMod d)
  rw [hmk]
  rfl

/-- Inverse evaluation of `zmodEquivOfIntEquiv` on `(m : ZMod d)`. -/
@[simp, grind =]
theorem zmodEquivOfIntEquiv_symm_apply {G Q : Type*} [AddCommGroup G] [AddCommGroup Q]
    (e : ℤ ≃+ G) (π : G →+ Q) (hsurj : Function.Surjective π) (d : ℕ)
    (hker : π.ker = AddSubgroup.zmultiples (e (d : ℤ))) (m : ℤ) :
    (zmodEquivOfIntEquiv e π hsurj d hker).symm (m : ZMod d) = π (e m) := by
  apply (zmodEquivOfIntEquiv e π hsurj d hker).injective
  rw [AddEquiv.apply_symm_apply, zmodEquivOfIntEquiv_apply]

/-- **Hypersurface complement torsion theorem:** for every irreducible homogeneous polynomial
$F \in K[Z_0, \dots, Z_n]$ of total degree $d$ ($n \ge 1$; automatically $d \ge 1$ since $F$ is
irreducible over a field), the open complement $\mathbb{P}^n_K \setminus V_+(F) = D_+(F)$ has
cyclic torsion Weil divisor class group
$\mathrm{Cl}(\mathbb{P}^n_K \setminus V_+(F)) \simeq_+ \mathbb{Z} / d\mathbb{Z}$. -/
def projectiveSpaceHypersurfaceComplClassGroupEquiv (K : Type u) [Field K] {n d : ℕ} [NeZero n]
    (F : MvPolynomial (Fin (n + 1)) K) (hF : F.IsHomogeneous d) (hirr : Irreducible F)
    [Nonempty (projectiveSpaceHypersurfaceCompl K F)] :
    (WeilDivisor.OrderSystem.ofScheme (projectiveSpaceHypersurfaceCompl K F)).ClassGroup ≃+
      ZMod d :=
  zmodEquivOfIntEquiv (projectiveSpaceIntEquivWeilClassGroup K n)
    (SchemeWeilDivisor.restrictClassGroup (projectiveSpaceHypersurfaceCompl K F))
    (SchemeWeilDivisor.restrictClassGroup_surjective (projectiveSpaceHypersurfaceCompl K F)) d
    (by
      rw [SchemeWeilDivisor.ker_restrictClassGroup_eq_closure,
        codimensionOnePoint_notMem_hypersurfaceCompl_eq_singleton K F hF hirr,
        Set.image_singleton, Function.comp_apply,
        divisorClass_projectiveSpaceHypersurfacePoint K F hF hirr,
        ← projectiveSpaceIntEquivWeilClassGroup_apply, AddSubgroup.zmultiples_eq_closure])

/-- Definitional unfolding of `projectiveSpaceHypersurfaceComplClassGroupEquiv`. -/
theorem projectiveSpaceHypersurfaceComplClassGroupEquiv_def (K : Type u) [Field K] {n d : ℕ}
    [NeZero n] (F : MvPolynomial (Fin (n + 1)) K) (hF : F.IsHomogeneous d) (hirr : Irreducible F)
    [Nonempty (projectiveSpaceHypersurfaceCompl K F)] :
    projectiveSpaceHypersurfaceComplClassGroupEquiv K F hF hirr =
      zmodEquivOfIntEquiv (projectiveSpaceIntEquivWeilClassGroup K n)
        (SchemeWeilDivisor.restrictClassGroup (projectiveSpaceHypersurfaceCompl K F))
        (SchemeWeilDivisor.restrictClassGroup_surjective (projectiveSpaceHypersurfaceCompl K F)) d
        (by
          rw [SchemeWeilDivisor.ker_restrictClassGroup_eq_closure,
            codimensionOnePoint_notMem_hypersurfaceCompl_eq_singleton K F hF hirr,
            Set.image_singleton, Function.comp_apply,
            divisorClass_projectiveSpaceHypersurfacePoint K F hF hirr,
            ← projectiveSpaceIntEquivWeilClassGroup_apply,
            AddSubgroup.zmultiples_eq_closure]) := rfl

/-- Under `projectiveSpaceHypersurfaceComplClassGroupEquiv`, the restriction of the hyperplane
class $[H_0]$ maps to $1 \in \mathbb{Z} / d\mathbb{Z}$. -/
@[simp, grind =]
lemma projectiveSpaceHypersurfaceComplClassGroupEquiv_restrict_hyperplaneClass
    (K : Type u) [Field K] {n d : ℕ} [NeZero n]
    (F : MvPolynomial (Fin (n + 1)) K) (hF : F.IsHomogeneous d) (hirr : Irreducible F)
    [Nonempty (projectiveSpaceHypersurfaceCompl K F)] :
    projectiveSpaceHypersurfaceComplClassGroupEquiv K F hF hirr
      (SchemeWeilDivisor.restrictClassGroup (projectiveSpaceHypersurfaceCompl K F)
        (projectiveSpaceHyperplaneClass K n)) = (1 : ZMod d) := by
  have h1 : projectiveSpaceHyperplaneClass K n =
      projectiveSpaceIntEquivWeilClassGroup K n (1 : ℤ) := by simp
  rw [h1, projectiveSpaceHypersurfaceComplClassGroupEquiv_def, zmodEquivOfIntEquiv_apply,
    Int.cast_one]

/-- Inverse evaluation of `projectiveSpaceHypersurfaceComplClassGroupEquiv` on `(m : ZMod d)`. -/
@[simp, grind =]
theorem projectiveSpaceHypersurfaceComplClassGroupEquiv_symm_apply
    (K : Type u) [Field K] {n d : ℕ} [NeZero n]
    (F : MvPolynomial (Fin (n + 1)) K) (hF : F.IsHomogeneous d) (hirr : Irreducible F)
    [Nonempty (projectiveSpaceHypersurfaceCompl K F)] (m : ℤ) :
    (projectiveSpaceHypersurfaceComplClassGroupEquiv K F hF hirr).symm (m : ZMod d) =
      SchemeWeilDivisor.restrictClassGroup (projectiveSpaceHypersurfaceCompl K F)
        (m • projectiveSpaceHyperplaneClass K n) := by
  rw [projectiveSpaceHypersurfaceComplClassGroupEquiv_def, zmodEquivOfIntEquiv_symm_apply,
    projectiveSpaceIntEquivWeilClassGroup_apply]

/-- Forward evaluation of `projectiveSpaceHypersurfaceComplClassGroupEquiv` on the restriction
of any Weil divisor class $c \in \mathrm{Cl}(\mathbb{P}^n_K)$ equals $\deg(c) \bmod d$. -/
theorem projectiveSpaceHypersurfaceComplClassGroupEquiv_restrict
    (K : Type u) [Field K] {n d : ℕ} [NeZero n]
    (F : MvPolynomial (Fin (n + 1)) K) (hF : F.IsHomogeneous d) (hirr : Irreducible F)
    [Nonempty (projectiveSpaceHypersurfaceCompl K F)]
    (c : (WeilDivisor.OrderSystem.ofScheme (projectiveSpace K n)).ClassGroup) :
    projectiveSpaceHypersurfaceComplClassGroupEquiv K F hF hirr
        (SchemeWeilDivisor.restrictClassGroup (projectiveSpaceHypersurfaceCompl K F) c) =
      (projectiveSpaceWeilDegreeEquiv K n c : ZMod d) := by
  have hc : c = projectiveSpaceIntEquivWeilClassGroup K n
      (projectiveSpaceWeilDegreeEquiv K n c) := by
    rw [projectiveSpaceWeilDegreeEquiv_def, AddEquiv.apply_symm_apply]
  conv_lhs => rw [hc]
  rw [projectiveSpaceHypersurfaceComplClassGroupEquiv_def, zmodEquivOfIntEquiv_apply]

end HypersurfaceClassAndTorsion

section Witnesses

/-- Smooth plane conic polynomial $Z_0 Z_1 - Z_2^2 \in \mathbb{Q}[Z_0, Z_1, Z_2]$. -/
def rationalConicPoly : MvPolynomial (Fin 3) ℚ :=
  MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2

/-- Definitional unfolding of `rationalConicPoly`. -/
theorem rationalConicPoly_def :
    rationalConicPoly = MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2 := rfl

/-- `rationalConicPoly` is homogeneous of degree $2$. -/
theorem isHomogeneous_rationalConicPoly : rationalConicPoly.IsHomogeneous 2 :=
  ((MvPolynomial.isHomogeneous_X ℚ (0 : Fin 3)).mul
    (MvPolynomial.isHomogeneous_X ℚ (1 : Fin 3))).sub
    (MvPolynomial.isHomogeneous_X_pow (2 : Fin 3) 2)

/-- `rationalConicPoly` is irreducible over $\mathbb{Q}$. -/
theorem irreducible_rationalConicPoly : Irreducible rationalConicPoly := by
  let e := MvPolynomial.finSuccEquiv ℚ 2
  refine (MulEquiv.irreducible_iff e.toRingEquiv.toMulEquiv).mp ?_
  have he1 : e (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 0) :=
    MvPolynomial.finSuccEquiv_X_succ (j := 0)
  have he2 : e (MvPolynomial.X 2) = Polynomial.C (MvPolynomial.X 1) :=
    MvPolynomial.finSuccEquiv_X_succ (j := 1)
  change Irreducible (e (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2))
  rw [map_sub, map_mul, map_pow, MvPolynomial.finSuccEquiv_X_zero, he1, he2,
    mul_comm Polynomial.X, ← Polynomial.C_pow, sub_eq_add_neg, ← Polynomial.C_neg]
  let p : Polynomial (MvPolynomial (Fin 2) ℚ) :=
    Polynomial.C (MvPolynomial.X 0) * Polynomial.X + Polynomial.C (-(MvPolynomial.X 1 ^ 2))
  change Irreducible p
  have hdeg1 :
      (Polynomial.C (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) * Polynomial.X).natDegree = 1 :=
    Polynomial.natDegree_C_mul_X _ (MvPolynomial.X_ne_zero 0)
  have hdeg0 : (Polynomial.C (-(MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℚ))).natDegree = 0 :=
    Polynomial.natDegree_C _
  have hdeg : p.natDegree = 1 := by
    dsimp [p]; rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hdeg1]
  have hnot_dvd : ¬ (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ∣ MvPolynomial.X 1 ^ 2 := by
    rintro ⟨q, hq⟩
    have hev := congrArg (MvPolynomial.eval ![0, 1]) hq; simp at hev
  have hX0_prime : Prime (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) :=
    MvPolynomial.prime_X
  have hdvd_abs : ∀ {c : MvPolynomial (Fin 2) ℚ},
      c ∣ MvPolynomial.X 0 → c ∣ -(MvPolynomial.X 1 ^ 2) → IsUnit c := fun hc1 hc0 ↦
    (hX0_prime.irreducible.dvd_iff.mp hc1).elim id fun hX0c ↦
      False.elim (hnot_dvd (dvd_neg.mp (hX0c.dvd.trans hc0)))
  have hp_c1 : p.coeff 1 = MvPolynomial.X 0 := by
    dsimp [p]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
      Polynomial.coeff_C_of_ne_zero one_ne_zero, add_zero]
  have hp_c0 : p.coeff 0 = -(MvPolynomial.X 1 ^ 2) := by
    dsimp [p]
    rw [Polynomial.coeff_C_zero, Polynomial.coeff_mul_X_zero, zero_add]
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := fun h0 ↦ by
    have hp0 : p = 0 := by rw [hab, h0, zero_mul]
    rw [hp0, Polynomial.natDegree_zero] at hdeg; omega
  have hb0 : b ≠ 0 := fun h0 ↦ by
    have hp0 : p = 0 := by rw [hab, h0, mul_zero]
    rw [hp0, Polynomial.natDegree_zero] at hdeg; omega
  have hsum : a.natDegree + b.natDegree = 1 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
  rcases Nat.eq_zero_or_pos a.natDegree with ha_deg | ha_pos
  · left
    obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp ha_deg
    have hc1 : c ∣ MvPolynomial.X 0 := ⟨b.coeff 1, by
      have h := congrArg (fun f : Polynomial _ ↦ f.coeff 1) hab
      rwa [hp_c1, Polynomial.coeff_C_mul] at h⟩
    have hc0 : c ∣ -(MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℚ) := ⟨b.coeff 0, by
      have h := congrArg (fun f : Polynomial _ ↦ f.coeff 0) hab
      rwa [hp_c0, Polynomial.coeff_C_mul] at h⟩
    exact (hdvd_abs hc1 hc0).map Polynomial.C
  · right
    obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp (show b.natDegree = 0 by omega)
    have hab' : p = Polynomial.C c * a := by rw [hab, mul_comm]
    have hc1 : c ∣ MvPolynomial.X 0 := ⟨a.coeff 1, by
      have h := congrArg (fun f : Polynomial _ ↦ f.coeff 1) hab'
      rwa [hp_c1, Polynomial.coeff_C_mul] at h⟩
    have hc0 : c ∣ -(MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℚ) := ⟨a.coeff 0, by
      have h := congrArg (fun f : Polynomial _ ↦ f.coeff 0) hab'
      rwa [hp_c0, Polynomial.coeff_C_mul] at h⟩
    exact (hdvd_abs hc1 hc0).map Polynomial.C

/-- The complement of the smooth conic $Z_0 Z_1 - Z_2^2 = 0$ in $\mathbb{P}^2_{\mathbb{Q}}$ is
nonempty. -/
scoped instance instNonemptyProjectiveSpaceRationalConicCompl :
    Nonempty (projectiveSpaceHypersurfaceCompl ℚ rationalConicPoly) :=
  nonempty_projectiveSpaceHypersurfaceCompl ℚ rationalConicPoly
    irreducible_rationalConicPoly.ne_zero

/-- **Nontrivial 2-torsion witness:** the complement of the smooth conic $Z_0 Z_1 - Z_2^2 = 0$ in
$\mathbb{P}^2_{\mathbb{Q}}$ has nontrivial Weil divisor class group ($\simeq_+ \mathbb{Z} /
2\mathbb{Z}$). -/
scoped instance instNontrivialWeilClassGroupRationalConicCompl :
    Nontrivial (WeilDivisor.OrderSystem.ofScheme
      (projectiveSpaceHypersurfaceCompl ℚ rationalConicPoly)).ClassGroup :=
  (projectiveSpaceHypersurfaceComplClassGroupEquiv (n := 2) ℚ rationalConicPoly
    isHomogeneous_rationalConicPoly irreducible_rationalConicPoly).toEquiv.nontrivial

/-- The complement of the coordinate hyperplane $Z_0 = 0$ in $\mathbb{P}^2_{\mathbb{Q}}$ is
nonempty. -/
scoped instance instNonemptyProjectiveSpaceHyperplaneComplRat :
    Nonempty (projectiveSpaceHypersurfaceCompl (n := 2) ℚ (MvPolynomial.X 0)) :=
  nonempty_projectiveSpaceHypersurfaceCompl (n := 2) ℚ (MvPolynomial.X 0)
    (MvPolynomial.X_ne_zero 0)

/-- **Degree-one hyperplane complement witness:** the complement of $Z_0 = 0$ in
$\mathbb{P}^2_{\mathbb{Q}}$ has trivial Weil divisor class group ($\simeq_+ \mathbb{Z} /
1\mathbb{Z}$). -/
scoped instance instSubsingletonWeilClassGroupHyperplaneComplRat :
    Subsingleton (WeilDivisor.OrderSystem.ofScheme
      (projectiveSpaceHypersurfaceCompl (n := 2) ℚ (MvPolynomial.X 0))).ClassGroup :=
  (projectiveSpaceHypersurfaceComplClassGroupEquiv (n := 2) ℚ (MvPolynomial.X 0)
    (MvPolynomial.isHomogeneous_X ℚ (0 : Fin 3))
    MvPolynomial.prime_X.irreducible).toEquiv.subsingleton

end Witnesses

end

end AlgebraicGeometry
