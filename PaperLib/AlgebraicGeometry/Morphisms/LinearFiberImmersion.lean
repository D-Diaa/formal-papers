module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.RingTheory.Nakayama

/-!
# Local Closed Immersion Criterion for Proper Morphisms via Fibers

For a proper morphism of schemes `f : X ⟶ Y` and a point `p : Y`, this module proves that `f`
restricts to a closed immersion over an open neighborhood of `p` if and only if the
scheme-theoretic fiber morphism `f.fiberToSpecResidueField p : f.fiber p ⟶ Spec (Y.residueField p)`
is a closed immersion—equivalently, `f.fiber p` is empty or `f.fiberToSpecResidueField p` is an
isomorphism. The same criterion holds at any field-valued point `pHom : Spec (.of k) ⟶ Y` (and in
particular at any `k`-rational point of a `k`-scheme `Y`), generalizing the Artin–Tate–Van den Bergh
0-dimensional linear-fiber immersion criterion to arbitrary schemes.

1. **Empty-fiber neighborhood**: for any universally closed morphism `f : X ⟶ Y` and
   `p ∉ Set.range f` (equivalently `IsEmpty (f.fiber p)`), `f` restricts to a closed immersion
   over the open complement `(Set.range f)ᶜ` containing `p`.
2. **Finite-homomorphism Nakayama spreading**: if `A →+* B` is module-finite and the fiber map
   `κ(p) → κ(p) ⊗_A B` is surjective at a prime `p`, then Nakayama's lemma over `A_p` produces an
   element `r ∉ p` such that `Localization.awayMap (algebraMap A B) r : A[1/r] →+* B[1/r]` is
   surjective.
3. **Proper-morphism local closed immersion criterion**: combining Zariski's Main Theorem
   (`exists_isFinite_morphismRestrict_of_finite_preimage_singleton`) with Nakayama spreading yields
   the exact equivalence `(∃ U : Y.Opens, p ∈ U ∧ IsClosedImmersion (f ∣_ U)) ↔ IsClosedImmersion
   (f.fiberToSpecResidueField p) ↔ IsEmpty (f.fiber p) ∨ IsIso (f.fiberToSpecResidueField p)`,
   together with fpqc descent to arbitrary field-valued points `pHom : Spec (.of k) ⟶ Y`.
4. **Nontrivial positive and sharpness witnesses**: the closed immersion `Spec ℚ ⟶ Spec ℚ[X]` at
   `X = 0` (isomorphic fiber) and `X = 1` (empty fiber), contrasted with the finite proper
   non-immersions `Spec (ℚ[X] / (X²)) ⟶ Spec ℚ` (non-reduced 0-dimensional fiber) and
   `Spec (ℚ[X] / (X² - 2)) ⟶ Spec ℚ` (nontrivial finite field extension, reduced 0-dimensional
   fiber).

## Main declarations

* `AlgebraicGeometry.isEmpty_fiber_iff_not_mem_range`,
  `AlgebraicGeometry.exists_isClosedImmersion_morphismRestrict_of_not_mem_range`,
  `AlgebraicGeometry.exists_isClosedImmersion_morphismRestrict_of_isEmpty_fiber`
* `AlgebraicGeometry.exists_surjective_awayMap_of_surjective_tensorResidueField`,
  `AlgebraicGeometry.isClosedImmersion_SpecMap_iff`,
  `AlgebraicGeometry.isClosedImmersion_to_spec_field_iff`
* `AlgebraicGeometry.isClosedImmersion_fiberToSpecResidueField_of_morphismRestrict`,
  `exists_isClosedImmersion_morphismRestrict_iff_isClosedImmersion_fiberToSpecResidueField`,
  `AlgebraicGeometry.exists_isClosedImmersion_morphismRestrict_iff_isEmpty_or_isIso_fiber`,
  `AlgebraicGeometry.exists_isClosedImmersion_morphismRestrict_of_isIso_fiberToSpecResidueField`,
  `AlgebraicGeometry.exists_isClosedImmersion_morphismRestrict_iff_of_specField`,
  `AlgebraicGeometry.exists_isClosedImmersion_morphismRestrict_of_specField`
* `AlgebraicGeometry.evalZeroSpecHom`,
  `AlgebraicGeometry.evalZeroSpecHom_def`,
  `AlgebraicGeometry.evalZeroSpecHom_apply`,
  `AlgebraicGeometry.nontrivial_evalZeroSpecHom_fiber_witness`,
  `AlgebraicGeometry.dualNumbersRatHom`,
  `AlgebraicGeometry.dualNumbersRatHom_def`,
  `AlgebraicGeometry.dualNumbersRatHom_apply`,
  `AlgebraicGeometry.dualNumbersRatHom_sharpness_witness`,
  `AlgebraicGeometry.sqrtTwoFieldRatHom`,
  `AlgebraicGeometry.sqrtTwoFieldRatHom_def`,
  `AlgebraicGeometry.sqrtTwoFieldRatHom_apply`,
  `AlgebraicGeometry.sqrtTwoFieldRatHom_sharpness_witness`
-/

@[expose] public section

open CategoryTheory Limits TensorProduct

universe u

namespace AlgebraicGeometry

section EmptyFiber

/-- The scheme-theoretic fiber `f.fiber p` is empty if and only if `p` does not lie in the image
of `f`. -/
theorem isEmpty_fiber_iff_not_mem_range {X Y : Scheme.{u}} (f : X ⟶ Y) (p : Y) :
    IsEmpty (f.fiber p) ↔ p ∉ Set.range f := by
  rw [(f.fiberHomeo p).toEquiv.isEmpty_congr, Set.isEmpty_coe_sort, Set.preimage_singleton_eq_empty]

/-- If `f : X ⟶ Y` is universally closed (in particular, proper) and `p ∉ Set.range f`, then `f`
restricts to a closed immersion over an open neighborhood `U` of `p` (namely `(Set.range f)ᶜ`,
over which the preimage is empty). -/
theorem exists_isClosedImmersion_morphismRestrict_of_not_mem_range {X Y : Scheme.{u}}
    (f : X ⟶ Y) [UniversallyClosed f] {p : Y} (hp : p ∉ Set.range f) :
    ∃ U : Y.Opens, p ∈ U ∧ IsClosedImmersion (f ∣_ U) := by
  let U : Y.Opens := ⟨(Set.range f)ᶜ, f.isClosedMap.isClosed_range.isOpen_compl⟩
  have : IsEmpty (f ⁻¹ᵁ U).toScheme := ⟨fun x ↦ x.2 ⟨x.1, rfl⟩⟩
  exact ⟨U, hp, inferInstance⟩

/-- If `f : X ⟶ Y` is universally closed and the scheme-theoretic fiber `f.fiber p` is empty, then
`f` restricts to a closed immersion over an open neighborhood of `p`. -/
theorem exists_isClosedImmersion_morphismRestrict_of_isEmpty_fiber {X Y : Scheme.{u}}
    (f : X ⟶ Y) [UniversallyClosed f] (p : Y) [IsEmpty (f.fiber p)] :
    ∃ U : Y.Opens, p ∈ U ∧ IsClosedImmersion (f ∣_ U) :=
  exists_isClosedImmersion_morphismRestrict_of_not_mem_range f
    ((isEmpty_fiber_iff_not_mem_range f p).mp inferInstance)

end EmptyFiber

section NakayamaSpreading

private lemma module_finite_localization_primeCompl {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Module.Finite A B] (p : Ideal A) [p.IsPrime] :
    Module.Finite (Localization p.primeCompl)
      (Localization (Algebra.algebraMapSubmonoid B p.primeCompl)) := by
  classical
  let Ap := Localization p.primeCompl
  let Bp := Localization (Algebra.algebraMapSubmonoid B p.primeCompl)
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := A) (M := B)
  refine ⟨⟨S.image (algebraMap B Bp), eq_top_iff.mpr fun z _ ↦ ?_⟩⟩
  obtain ⟨⟨b, ⟨_, s, hs, rfl⟩⟩, hz⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid B p.primeCompl) z
  have hinv : z = IsLocalization.mk' Ap (1 : A) ⟨s, hs⟩ • algebraMap B Bp b := by
    have hmul : algebraMap Ap Bp (algebraMap A Ap s) * z = algebraMap B Bp b := by
      simpa only [mul_comm, ← IsScalarTower.algebraMap_apply A Ap Bp,
        IsScalarTower.algebraMap_apply A B Bp] using hz
    have h1 : algebraMap A Ap s * IsLocalization.mk' Ap (1 : A) ⟨s, hs⟩ = 1 := by
      simpa only [map_one] using IsLocalization.mk'_spec' Ap (1 : A) ⟨s, hs⟩
    rw [Algebra.smul_def, ← hmul, ← mul_assoc, ← map_mul,
      mul_comm (IsLocalization.mk' Ap (1 : A) ⟨s, hs⟩), h1, map_one, one_mul]
  rw [hinv]
  refine Submodule.smul_mem _ _ ?_
  have hb : b ∈ Submodule.span A (S : Set B) := hS.symm ▸ Submodule.mem_top
  refine Submodule.span_induction (p := fun y _ ↦
      algebraMap B Bp y ∈ Submodule.span Ap ((S.image (algebraMap B Bp)) : Set Bp))
    ?_ ?_ ?_ ?_ hb
  · intro x hx
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro a x _ hx
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply A B Bp,
      IsScalarTower.algebraMap_apply A Ap Bp, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hx

/-- **Nakayama spreading of surjectivity for finite ring homomorphisms**: let `B` be a
module-finite `A`-algebra and `p` a prime ideal of `A`. If the induced fiber homomorphism
`κ(p) → κ(p) ⊗_A B` is surjective, then there exists `r ∉ p` such that the localized homomorphism
`Localization.awayMap (algebraMap A B) r : A[1/r] →+* B[1/r]` is surjective. -/
theorem exists_surjective_awayMap_of_surjective_tensorResidueField
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]
    (p : Ideal A) [p.IsPrime]
    (hsurj : Function.Surjective (algebraMap p.ResidueField (p.Fiber B))) :
    ∃ r ∉ p, Function.Surjective (Localization.awayMap (algebraMap A B) r) := by
  classical
  let Ap := Localization p.primeCompl
  let Bp := Localization (Algebra.algebraMapSubmonoid B p.primeCompl)
  have hfin_loc : Module.Finite Ap Bp := module_finite_localization_primeCompl p
  let mAp : Ideal Ap := IsLocalRing.maximalIdeal Ap
  -- Step 1: Surjectivity on the fiber implies `Bp = im(Ap → Bp) + m_p • Bp`.
  have htop_le : (⊤ : Submodule Ap Bp) ≤
      LinearMap.range (Algebra.linearMap Ap Bp) ⊔ mAp • (⊤ : Submodule Ap Bp) := by
    intro z _
    obtain ⟨⟨b, ⟨_, t, ht, rfl⟩⟩, hz⟩ :=
      IsLocalization.surj (Algebra.algebraMapSubmonoid B p.primeCompl) z
    obtain ⟨x, hx⟩ := hsurj (1 ⊗ₜ[A] b)
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective x
    obtain ⟨⟨a, s⟩, hy⟩ := IsLocalization.surj p.primeCompl y
    have hsx : (s : A) • IsLocalRing.residue (Localization.AtPrime p) y =
        algebraMap A p.ResidueField a := by
      rw [Algebra.smul_def,
        IsScalarTower.algebraMap_apply A (Localization.AtPrime p) p.ResidueField,
        IsScalarTower.algebraMap_apply A (Localization.AtPrime p) p.ResidueField,
        IsLocalRing.ResidueField.algebraMap_eq, ← map_mul, mul_comm, hy]
    have hdiff : (1 : p.ResidueField) ⊗ₜ[A] ((s : A) • b - algebraMap A B a) = 0 := by
      have hsb_tmul : (1 : p.ResidueField) ⊗ₜ[A] ((s : A) • b) =
          ((s : A) • IsLocalRing.residue (Localization.AtPrime p) y) ⊗ₜ[A] (1 : B) := by
        rw [tmul_smul, ← hx]
        change (s : A) • (IsLocalRing.residue (Localization.AtPrime p) y ⊗ₜ[A] (1 : B)) = _
        rw [smul_tmul']
      rw [tmul_sub, hsb_tmul, hsx, Algebra.algebraMap_eq_smul_one,
        smul_tmul, ← Algebra.algebraMap_eq_smul_one, sub_self]
    have hmem_map : algebraMap B Bp ((s : A) • b - algebraMap A B a) ∈
        mAp.map (algebraMap Ap Bp) := by
      let _ : Algebra B (p.Fiber B) := Algebra.TensorProduct.rightAlgebra
      let e := Ideal.Fiber.algEquivQuotient (R := A) (S := B) p
      have he0 : e ((1 : p.ResidueField) ⊗ₜ[A] ((s : A) • b - algebraMap A B a)) = 0 := by
        rw [hdiff, map_zero]
      have he_eq : e ((1 : p.ResidueField) ⊗ₜ[A] ((s : A) • b - algebraMap A B a)) =
          Ideal.Quotient.mk (mAp.map (algebraMap Ap Bp))
            (algebraMap B Bp ((s : A) • b - algebraMap A B a)) :=
        e.commutes ((s : A) • b - algebraMap A B a)
      rw [he_eq] at he0
      exact Ideal.Quotient.eq_zero_iff_mem.mp he0
    have hmem_smul : algebraMap B Bp ((s : A) • b - algebraMap A B a) ∈
        mAp • (⊤ : Submodule Ap Bp) :=
      (Ideal.smul_top_eq_map (R := Ap) (S := Bp) mAp).symm ▸ hmem_map
    let st : p.primeCompl := s * ⟨t, ht⟩
    let u : Ap := IsLocalization.mk' Ap (1 : A) st
    have hz_eq : z = algebraMap Ap Bp (IsLocalization.mk' Ap a st) +
        u • algebraMap B Bp ((s : A) • b - algebraMap A B a) := by
      have hmul_st : algebraMap A Ap (st : A) * u = 1 := by
        simpa only [u, mul_comm, map_one] using IsLocalization.mk'_spec' Ap (1 : A) st
      have hmul_a : algebraMap A Ap (st : A) * IsLocalization.mk' Ap a st = algebraMap A Ap a := by
        simpa only [mul_comm] using IsLocalization.mk'_spec' Ap a st
      have hst_z : algebraMap Ap Bp (algebraMap A Ap (st : A)) * z =
          algebraMap B Bp ((s : A) • b) := by
        have hz' : z * algebraMap B Bp (algebraMap A B t) = algebraMap B Bp b := hz
        calc
          algebraMap Ap Bp (algebraMap A Ap (st : A)) * z
              = algebraMap B Bp (algebraMap A B (s : A)) *
                (z * algebraMap B Bp (algebraMap A B t)) := by
            simp only [st, Submonoid.coe_mul, map_mul, ← IsScalarTower.algebraMap_apply A Ap Bp,
              IsScalarTower.algebraMap_apply A B Bp]
            ring
          _ = algebraMap B Bp (algebraMap A B (s : A)) * algebraMap B Bp b := by rw [hz']
          _ = algebraMap B Bp ((s : A) • b) := by rw [Algebra.smul_def, map_mul]
      have hscale : algebraMap Ap Bp u * (algebraMap Ap Bp (algebraMap A Ap (st : A)) * z) = z := by
        rw [← mul_assoc, ← map_mul, mul_comm u, hmul_st, map_one, one_mul]
      have hscale_a : algebraMap Ap Bp u * algebraMap B Bp (algebraMap A B a) =
          algebraMap Ap Bp (IsLocalization.mk' Ap a st) := by
        rw [← IsScalarTower.algebraMap_apply A B Bp, IsScalarTower.algebraMap_apply A Ap Bp,
          ← hmul_a, map_mul, ← mul_assoc, ← map_mul, mul_comm u, hmul_st, map_one, one_mul]
      rw [map_sub, Algebra.smul_def, mul_sub, ← hst_z, hscale, hscale_a, add_sub_cancel]
    rw [hz_eq]
    exact Submodule.add_mem_sup ⟨IsLocalization.mk' Ap a st, rfl⟩
      (Submodule.smul_mem _ u hmem_smul)
  -- Step 2: Apply Nakayama's lemma over the local ring `Ap` to get surjectivity of `Ap → Bp`.
  have hsurj_loc : Function.Surjective (algebraMap Ap Bp) := by
    have hle : (⊤ : Submodule Ap Bp) ≤ LinearMap.range (Algebra.linearMap Ap Bp) :=
      Submodule.le_of_le_smul_of_le_jacobson (Module.Finite.fg_top (R := Ap) (M := Bp))
        (IsLocalRing.maximalIdeal_le_jacobson (⊥ : Ideal Ap) |>.trans (by rw [Ideal.jacobson_bot]))
        htop_le
    intro z
    exact hle Submodule.mem_top
  -- Step 3: Clear denominators on a finite `A`-generating set of `B` to get a single `r ∉ p`.
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := A) (M := B)
  have hgen : ∀ b ∈ S, ∃ r ∉ p, ∃ a : A, algebraMap A B r * b = algebraMap A B a := by
    intro b _
    obtain ⟨x, hx⟩ := hsurj_loc (algebraMap B Bp b)
    obtain ⟨⟨a, ⟨t, ht⟩⟩, hx_eq⟩ := IsLocalization.surj p.primeCompl x
    have heq_bp : algebraMap B Bp (algebraMap A B t * b) = algebraMap B Bp (algebraMap A B a) := by
      rw [map_mul, ← hx, ← IsScalarTower.algebraMap_apply A B Bp,
        IsScalarTower.algebraMap_apply A Ap Bp, ← map_mul, mul_comm, hx_eq,
        ← IsScalarTower.algebraMap_apply A Ap Bp, IsScalarTower.algebraMap_apply A B Bp]
    obtain ⟨⟨_, u, hu, rfl⟩, hmul⟩ :=
      (IsLocalization.eq_iff_exists (Algebra.algebraMapSubmonoid B p.primeCompl) Bp).mp heq_bp
    refine ⟨u * t, p.primeCompl.mul_mem hu ht, u * a, ?_⟩
    simpa only [map_mul, mul_assoc] using hmul
  choose rf hrf_mem af haf using hgen
  let r : A := ∏ b ∈ S.attach, rf b.1 b.2
  have hr_notMem : r ∉ p :=
    p.primeCompl.prod_mem fun b _ ↦ hrf_mem b.1 b.2
  refine ⟨r, hr_notMem, Localization.awayMap_surjective_iff.mpr fun y ↦ ?_⟩
  have hy : y ∈ Submodule.span A (S : Set B) := hS.symm ▸ Submodule.mem_top
  suffices ∃ a : A, algebraMap A B a = algebraMap A B r * y by
    obtain ⟨a, ha⟩ := this
    exact ⟨a, 1, by simpa only [pow_one] using ha⟩
  refine Submodule.span_induction (p := fun y _ ↦ ∃ a : A, algebraMap A B a = algebraMap A B r * y)
    ?_ ⟨0, by simp⟩ ?_ ?_ hy
  · intro b hb
    have hdvd : rf b hb ∣ r := Finset.dvd_prod_of_mem _ (Finset.mem_attach S ⟨b, hb⟩)
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨c * af b hb, ?_⟩
    rw [hc, map_mul, map_mul, mul_comm (algebraMap A B (rf b hb)), mul_assoc, haf b hb]
  · rintro x y _ _ ⟨ax, hax⟩ ⟨ay, hay⟩
    exact ⟨ax + ay, by rw [map_add, mul_add, hax, hay]⟩
  · rintro c x _ ⟨ax, hax⟩
    refine ⟨c * ax, ?_⟩
    rw [Algebra.smul_def, map_mul, hax, mul_left_comm]

/-- A morphism `Spec.map φ : Spec S ⟶ Spec R` of affine schemes is a closed immersion if and only
if the ring homomorphism `φ : R ⟶ S` is surjective. -/
@[simp]
theorem isClosedImmersion_SpecMap_iff {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    IsClosedImmersion (Spec.map φ) ↔ Function.Surjective φ := by
  constructor
  · intro _
    have hsurj := (IsClosedImmersion.isAffine_surjective_of_isAffine (Spec.map φ)).2
    have hcomp : φ = (Scheme.ΓSpecIso R).inv ≫ (Spec.map φ).appTop ≫ (Scheme.ΓSpecIso S).hom := by
      simp [Scheme.ΓSpecIso_naturality]
    rw [hcomp]
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso S).hom).2.comp
      (hsurj.comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv).2)
  · exact IsClosedImmersion.spec_of_surjective φ

/-- A morphism `g : Z ⟶ Spec (.of K)` into the spectrum of a field `K` is a closed immersion if
and only if `Z` is empty or `g` is an isomorphism. -/
theorem isClosedImmersion_to_spec_field_iff {K : Type u} [Field K] {Z : Scheme.{u}}
    (g : Z ⟶ Spec (.of K)) :
    IsClosedImmersion g ↔ IsEmpty Z ∨ IsIso g := by
  constructor
  · intro _
    obtain ⟨hAff, _⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine g
    let φ : K →+* Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ g.appTop).hom
    rcases Ideal.eq_bot_or_top (RingHom.ker φ) with hbot | htop
    · right
      have hinjφ : Function.Injective φ := (RingHom.injective_iff_ker_eq_bot φ).mpr hbot
      have hinj : Function.Injective g.appTop := by
        intro x y hxy
        have hx : (Scheme.ΓSpecIso (.of K)).inv ((Scheme.ΓSpecIso (.of K)).hom x) = x :=
          ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of K)).hom_inv_id x
        have hy : (Scheme.ΓSpecIso (.of K)).inv ((Scheme.ΓSpecIso (.of K)).hom y) = y :=
          ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of K)).hom_inv_id y
        rw [← hx, ← hy]
        exact congrArg (Scheme.ΓSpecIso (.of K)).inv
          (hinjφ (by change g.appTop ((Scheme.ΓSpecIso (.of K)).inv
            ((Scheme.ΓSpecIso (.of K)).hom x)) = g.appTop ((Scheme.ΓSpecIso (.of K)).inv
            ((Scheme.ΓSpecIso (.of K)).hom y)); rw [hx, hy, hxy]))
      exact IsClosedImmersion.isIso_of_injective_of_isAffine hinj
    · left
      have h1 : φ 1 = 0 := by
        rw [← RingHom.mem_ker, htop]
        trivial
      have hsub : Subsingleton Γ(Z, ⊤) :=
        subsingleton_of_zero_eq_one (by simpa [map_one] using h1.symm)
      have hEmptySpec : IsEmpty (Spec Γ(Z, ⊤)) :=
        ⟨fun P ↦ P.isPrime.ne_top (Subsingleton.elim _ _)⟩
      exact Z.isoSpec.hom.homeomorph.toEquiv.isEmpty_congr.mpr hEmptySpec
  · rintro (hEmpty | hIso)
    · infer_instance
    · infer_instance

end NakayamaSpreading

section LocalClosedImmersion

/-- If `f : X ⟶ Y` restricts to a closed immersion over an open neighborhood `U` of `p`, then the
scheme-theoretic fiber morphism `f.fiberToSpecResidueField p` is a closed immersion. -/
theorem isClosedImmersion_fiberToSpecResidueField_of_morphismRestrict {X Y : Scheme.{u}}
    (f : X ⟶ Y) {p : Y} {U : Y.Opens} (hpU : p ∈ U) [IsClosedImmersion (f ∣_ U)] :
    IsClosedImmersion (f.fiberToSpecResidueField p) := by
  let g : Spec (Y.residueField p) ⟶ U :=
    IsOpenImmersion.lift U.ι (Y.fromSpecResidueField p)
      (by simpa [Scheme.range_fromSpecResidueField] using hpU)
  have hg : g ≫ U.ι = Y.fromSpecResidueField p := IsOpenImmersion.lift_fac _ _ _
  have hrange : Set.range (f.fiberι p) ⊆ (f ⁻¹ᵁ U).ι.opensRange := by
    rw [Scheme.Hom.range_fiberι, Scheme.Opens.opensRange_ι]
    rintro x (hx : f x = p)
    change f x ∈ U
    rwa [hx]
  let h : f.fiber p ⟶ f ⁻¹ᵁ U := IsOpenImmersion.lift (f ⁻¹ᵁ U).ι (f.fiberι p) hrange
  have hh : h ≫ (f ⁻¹ᵁ U).ι = f.fiberι p := IsOpenImmersion.lift_fac _ _ _
  have hcomm : h ≫ (f ∣_ U) = f.fiberToSpecResidueField p ≫ g := by
    rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, reassoc_of% hh,
      Category.assoc, hg, Scheme.Hom.fiber_fac]
  have hpb : IsPullback h (f.fiberToSpecResidueField p) (f ∣_ U) g := by
    refine IsPullback.of_right (h₁₂ := (f ⁻¹ᵁ U).ι) (h₂₂ := U.ι) ?_ hcomm
      (isPullback_morphismRestrict f U).flip
    rw [hh, hg]
    exact IsPullback.of_hasPullback f (Y.fromSpecResidueField p)
  exact MorphismProperty.of_isPullback hpb inferInstance

private noncomputable def morphismRestrictIsoSpecMapApp {X Y : Scheme.{u}}
    (f : X ⟶ Y) {U : Y.Opens} (hU : IsAffineOpen U) (hpreU : IsAffineOpen (f ⁻¹ᵁ U)) :
    Arrow.mk (f ∣_ U) ≅ Arrow.mk (Spec.map (f.app U)) :=
  Arrow.isoMk hpreU.isoSpec hU.isoSpec (Scheme.Opens.toSpecΓ_naturality f U)

private lemma isFinite_of_arrow_iso {X₁ Y₁ X₂ Y₂ : Scheme.{u}} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂}
    (e : Arrow.mk f₁ ≅ Arrow.mk f₂) [IsFinite f₁] : IsFinite f₂ := by
  have hw : e.inv.left ≫ f₁ = f₂ ≫ e.inv.right := e.inv.w
  have h : f₂ = e.inv.left ≫ f₁ ≫ e.hom.right := by
    rw [← Category.assoc, hw, Category.assoc]
    have hr : e.inv.right ≫ e.hom.right = 𝟙 Y₂ := congrArg CommaMorphism.right e.inv_hom_id
    rw [hr, Category.comp_id]
  rw [h]
  infer_instance

private lemma isClosedImmersion_fiber_SpecMap_app {X Y : Scheme.{u}}
    (f : X ⟶ Y) {W : Y.Opens} (hW : IsAffineOpen W) (hpreW : IsAffineOpen (f ⁻¹ᵁ W))
    {p : Y} (hpW : p ∈ W) [IsClosedImmersion (f.fiberToSpecResidueField p)] :
    IsClosedImmersion
      ((Spec.map (f.app W)).fiberToSpecResidueField (hW.primeIdealOf ⟨p, hpW⟩)) := by
  let pW : W := ⟨p, hpW⟩
  have hcl0 : IsClosedImmersion (f.fiberToSpecResidueField (W.ι pW)) := ‹_›
  have hpb1 := isPullback_fiberToSpecResidueField_of_isPullback
    (isPullback_morphismRestrict f W).flip pW
  have hcl1 : IsClosedImmersion ((f ∣_ W).fiberToSpecResidueField pW) :=
    MorphismProperty.of_isPullback hpb1 hcl0
  have hsq_inv : IsPullback hpreW.isoSpec.inv (Spec.map (f.app W)) (f ∣_ W) hW.isoSpec.inv := by
    refine IsPullback.of_horiz_isIso ⟨?_⟩
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact (Scheme.Opens.toSpecΓ_naturality f W).symm
  have hpb2 := isPullback_fiberToSpecResidueField_of_isPullback hsq_inv (hW.primeIdealOf pW)
  have hinv_pt : hW.isoSpec.inv (hW.primeIdealOf pW) = pW := by
    change (hW.isoSpec.hom ≫ hW.isoSpec.inv) pW = pW
    rw [Iso.hom_inv_id]
    rfl
  have hcl1' : IsClosedImmersion ((f ∣_ W).fiberToSpecResidueField
      (hW.isoSpec.inv (hW.primeIdealOf pW))) := hinv_pt.symm ▸ hcl1
  exact MorphismProperty.of_isPullback hpb2 hcl1'

/-- **Local closed immersion criterion for proper morphisms**: let `f : X ⟶ Y` be a proper morphism
of schemes and `p : Y`. Then `f` restricts to a closed immersion on an open neighborhood of `p` if
and only if the scheme-theoretic fiber morphism `f.fiberToSpecResidueField p` is a closed
immersion. -/
theorem exists_isClosedImmersion_morphismRestrict_iff_isClosedImmersion_fiberToSpecResidueField
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] (p : Y) :
    (∃ U : Y.Opens, p ∈ U ∧ IsClosedImmersion (f ∣_ U)) ↔
      IsClosedImmersion (f.fiberToSpecResidueField p) := by
  constructor
  · rintro ⟨U, hpU, _⟩
    exact isClosedImmersion_fiberToSpecResidueField_of_morphismRestrict f hpU
  · intro _
    -- Step 1: The closed immersion `f.fiber p ⟶ Spec κ(p)` forces `f ⁻¹' {p}` to be finite.
    have hsub_fib : Subsingleton (f.fiber p) :=
      (f.fiberToSpecResidueField p).isClosedEmbedding.injective.subsingleton
    have hfin_pre : (f ⁻¹' {p}).Finite :=
      (f.fiberHomeo p).finite_iff.mp Finite.of_subsingleton
    -- Step 2: By Zariski's Main Theorem, `f` is finite over an open neighborhood `V` of `p`.
    obtain ⟨V, hpV, hfinV⟩ :=
      exists_isFinite_morphismRestrict_of_finite_preimage_singleton f p hfin_pre
    -- Step 3: Shrink to an affine open neighborhood `W ≤ V` of `p`.
    obtain ⟨_, ⟨W : Y.Opens, hW, rfl⟩, hpW, hWV⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open hpV V.isOpen
    have hfinW : IsFinite (f ∣_ W) := by
      have heq : V.ι ''ᵁ (V.ι ⁻¹ᵁ W) = W := by
        ext x
        simp only [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
        exact ⟨fun h ↦ h.2, fun hx ↦ ⟨hWV hx, hx⟩⟩
      let isoW : Arrow.mk ((f ∣_ V) ∣_ (V.ι ⁻¹ᵁ W)) ≅ Arrow.mk (f ∣_ W) :=
        morphismRestrictRestrict f V (V.ι ⁻¹ᵁ W) ≪≫ morphismRestrictEq f heq
      exact isFinite_of_arrow_iso isoW
    have hpreW_aff : IsAffine (f ⁻¹ᵁ W) := by
      have : IsAffine W := hW
      exact isAffine_of_isAffineHom (f ∣_ W)
    have hpreW : IsAffineOpen (f ⁻¹ᵁ W) := hpreW_aff
    have hfin_spec : IsFinite (Spec.map (f.app W)) :=
      isFinite_of_arrow_iso (morphismRestrictIsoSpecMapApp f hW hpreW)
    have hfin_hom : (f.app W).hom.Finite := (IsFinite.SpecMap_iff (f.app W)).mp hfin_spec
    -- Step 4: Translate fiber closed-immersion into surjectivity of `κ(P) → κ(P) ⊗_A B`.
    let A := Γ(Y, W)
    let B := Γ(X, f ⁻¹ᵁ W)
    let _ : Algebra A B := (f.app W).hom.toAlgebra
    have : Module.Finite A B := RingHom.finite_algebraMap.mp hfin_hom
    let P : PrimeSpectrum A := hW.primeIdealOf ⟨p, hpW⟩
    have hcl_spec : IsClosedImmersion ((Spec.map (f.app W)).fiberToSpecResidueField P) :=
      isClosedImmersion_fiber_SpecMap_app f hW hpreW hpW
    have hcl_fib : IsClosedImmersion
        (Spec.map (CommRingCat.ofHom (algebraMap P.asIdeal.ResidueField (P.asIdeal.Fiber B)))) :=
      (MorphismProperty.arrow_mk_iso_iff @IsClosedImmersion
        (Spec.fiberToSpecResidueFieldIso A B P)).mp hcl_spec
    have hsurj_fib : Function.Surjective
        (algebraMap P.asIdeal.ResidueField (P.asIdeal.Fiber B)) :=
      (isClosedImmersion_SpecMap_iff _).mp hcl_fib
    -- Step 5: Apply Nakayama spreading to find `r ∉ P` with `A[1/r] → B[1/r]` surjective.
    obtain ⟨r, hrP, hsurj_away⟩ :=
      exists_surjective_awayMap_of_surjective_tensorResidueField P.asIdeal hsurj_fib
    -- Step 6: Conclude that `f ∣_ (Y.basicOpen r)` is a closed immersion and `p ∈ Y.basicOpen r`.
    let U : Y.Opens := Y.basicOpen r
    have hpU : p ∈ U := by
      change p ∈ Y.basicOpen r
      rw [Scheme.mem_basicOpen Y r p hpW]
      have hP : P = Spec.map (Y.presheaf.germ W p hpW)
          (IsLocalRing.closedPoint (Y.presheaf.stalk p)) :=
        hW.primeIdealOf_eq_map_closedPoint ⟨p, hpW⟩
      rw [hP] at hrP
      exact (IsLocalRing.notMem_maximalIdeal).mp hrP
    have hU : IsAffineOpen U := hW.basicOpen r
    have hpreU_eq : f ⁻¹ᵁ U = X.basicOpen (f.app W r) := f.preimage_basicOpen r
    have hpreU : IsAffineOpen (f ⁻¹ᵁ U) := hpreU_eq ▸ hpreW.basicOpen (f.app W r)
    have : IsLocalization.Away r Γ(Y, U) := hW.isLocalization_basicOpen r
    let _ : Algebra A Γ(Y, U) := (Y.presheaf.map (homOfLE (Y.basicOpen_le r)).op).hom.toAlgebra
    let _ : Algebra B Γ(X, f ⁻¹ᵁ U) :=
      (X.presheaf.map (homOfLE (f.preimage_mono (Y.basicOpen_le r))).op).hom.toAlgebra
    have : IsLocalization.Away (algebraMap A B r) Γ(X, f ⁻¹ᵁ U) :=
      hpreW.isLocalization_of_eq_basicOpen (f.app W r)
        (homOfLE (f.preimage_mono (Y.basicOpen_le r))) (f.preimage_basicOpen r)
    let eA : Localization.Away r ≃ₐ[A] Γ(Y, U) :=
      IsLocalization.algEquiv (.powers r) (Localization.Away r) Γ(Y, U)
    let eB : Localization.Away (algebraMap A B r) ≃ₐ[B] Γ(X, f ⁻¹ᵁ U) :=
      IsLocalization.algEquiv (.powers (algebraMap A B r))
        (Localization.Away (algebraMap A B r)) Γ(X, f ⁻¹ᵁ U)
    let iA : CommRingCat.of (Localization.Away r) ≅ Γ(Y, U) := eA.toRingEquiv.toCommRingCatIso
    let iB : CommRingCat.of (Localization.Away (algebraMap A B r)) ≅ Γ(X, f ⁻¹ᵁ U) :=
      eB.toRingEquiv.toCommRingCatIso
    let φ_loc := CommRingCat.ofHom (Localization.awayMap (algebraMap A B) r)
    have hcomm_away : iA.hom ≫ f.app U = φ_loc ≫ iB.hom := by
      apply CommRingCat.hom_ext
      apply IsLocalization.ringHom_ext (.powers r)
      ext a
      simp only [φ_loc, CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
        Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]
      exact (congrArg (f.app U) (eA.commutes a)).trans
        ((ConcreteCategory.congr_hom (f.naturality (homOfLE (Y.basicOpen_le r)).op) a).trans
          (eB.commutes (f.app W a)).symm)
    let isoAway : Arrow.mk (Spec.map (f.app U)) ≅ Arrow.mk (Spec.map φ_loc) :=
      Arrow.isoMk (Scheme.Spec.mapIso iB.op) (Scheme.Spec.mapIso iA.op) (by
        change Spec.map iB.hom ≫ Spec.map φ_loc = Spec.map (f.app U) ≫ Spec.map iA.hom
        rw [← Spec.map_comp, ← Spec.map_comp, hcomm_away])
    have hcl_loc : IsClosedImmersion (Spec.map φ_loc) :=
      IsClosedImmersion.spec_of_surjective φ_loc hsurj_away
    exact ⟨U, hpU, (MorphismProperty.arrow_mk_iso_iff @IsClosedImmersion
      (morphismRestrictIsoSpecMapApp f hU hpreU ≪≫ isoAway)).mpr hcl_loc⟩

/-- For a proper morphism `f : X ⟶ Y` and a point `p : Y`, `f` restricts to a closed immersion on
an open neighborhood of `p` if and only if the scheme-theoretic fiber `f.fiber p` is empty or
`f.fiberToSpecResidueField p` is an isomorphism. -/
theorem exists_isClosedImmersion_morphismRestrict_iff_isEmpty_or_isIso_fiber
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] (p : Y) :
    (∃ U : Y.Opens, p ∈ U ∧ IsClosedImmersion (f ∣_ U)) ↔
      IsEmpty (f.fiber p) ∨ IsIso (f.fiberToSpecResidueField p) := by
  rw [exists_isClosedImmersion_morphismRestrict_iff_isClosedImmersion_fiberToSpecResidueField,
    isClosedImmersion_to_spec_field_iff]

/-- If `f : X ⟶ Y` is proper and `f.fiberToSpecResidueField p` is an isomorphism, then `f`
restricts to a closed immersion on an open neighborhood of `p`. -/
theorem exists_isClosedImmersion_morphismRestrict_of_isIso_fiberToSpecResidueField
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] (p : Y) [IsIso (f.fiberToSpecResidueField p)] :
    ∃ U : Y.Opens, p ∈ U ∧ IsClosedImmersion (f ∣_ U) :=
  (exists_isClosedImmersion_morphismRestrict_iff_isEmpty_or_isIso_fiber f p).mpr
    (Or.inr inferInstance)

/-- **Field-valued point criterion (including `k`-rational and geometric points)**: let `k` be a
field, `f : X ⟶ Y` a proper morphism of schemes, and `pHom : Spec (.of k) ⟶ Y` any `k`-valued
point with image `p = pHom (IsLocalRing.closedPoint k)`. Then `f` restricts to a closed immersion
on an open neighborhood of `p` if and only if the `k`-fiber `pullback f pHom` is empty or its
structure morphism `pullback.snd f pHom : pullback f pHom ⟶ Spec (.of k)` is an isomorphism. -/
theorem exists_isClosedImmersion_morphismRestrict_iff_of_specField
    {k : Type u} [Field k] {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    (pHom : Spec (.of k) ⟶ Y) :
    (∃ U : Y.Opens, pHom (IsLocalRing.closedPoint k) ∈ U ∧ IsClosedImmersion (f ∣_ U)) ↔
      IsEmpty ↥(pullback f pHom) ∨ IsIso (pullback.snd f pHom) := by
  obtain ⟨⟨p, φ⟩, rfl⟩ := (Y.SpecToEquivOfField k).symm.surjective pHom
  let g : Spec (.of k) ⟶ Spec (Y.residueField p) := Spec.map φ
  have hpt : (g ≫ Y.fromSpecResidueField p) (IsLocalRing.closedPoint k : Spec (.of k)) = p :=
    (Scheme.Hom.comp_apply g (Y.fromSpecResidueField p) _).trans
      (Y.fromSpecResidueField_apply p _)
  change (∃ U : Y.Opens,
      (g ≫ Y.fromSpecResidueField p) (IsLocalRing.closedPoint k : Spec (.of k)) ∈ U ∧
      IsClosedImmersion (f ∣_ U)) ↔
    IsEmpty ↥(pullback f (g ≫ Y.fromSpecResidueField p)) ∨
      IsIso (pullback.snd f (g ≫ Y.fromSpecResidueField p))
  rw [hpt]
  let topMap : pullback f (g ≫ Y.fromSpecResidueField p) ⟶ f.fiber p :=
    pullback.map f (g ≫ Y.fromSpecResidueField p) f (Y.fromSpecResidueField p)
      (𝟙 X) g (𝟙 Y) (by simp) (by simp)
  have htop_fst : topMap ≫ f.fiberι p = pullback.fst f (g ≫ Y.fromSpecResidueField p) :=
    (pullback.lift_fst ..).trans (Category.comp_id _)
  have htop_snd : topMap ≫ f.fiberToSpecResidueField p =
      pullback.snd f (g ≫ Y.fromSpecResidueField p) ≫ g :=
    pullback.lift_snd ..
  have hpb_base : IsPullback topMap (pullback.snd f (g ≫ Y.fromSpecResidueField p))
      (f.fiberToSpecResidueField p) g := by
    refine IsPullback.of_right (h₁₂ := f.fiberι p) (h₂₂ := Y.fromSpecResidueField p) ?_ htop_snd
      (IsPullback.of_hasPullback f (Y.fromSpecResidueField p))
    rw [htop_fst]
    exact IsPullback.of_hasPullback f (g ≫ Y.fromSpecResidueField p)
  have hsurj_g : Surjective g := ⟨fun y ↦ ⟨IsLocalRing.closedPoint k, Subsingleton.elim _ _⟩⟩
  have hflat_g : Flat g := by
    rw [Flat.SpecMap_iff]
    let _ : Algebra (Y.residueField p) k := φ.hom.toAlgebra
    exact RingHom.flat_algebraMap_iff.mpr Module.Flat.of_free
  have hqc_g : QuasiCompact g := inferInstance
  rw [exists_isClosedImmersion_morphismRestrict_iff_isEmpty_or_isIso_fiber]
  constructor
  · rintro (hEmpty | hIso)
    · left
      exact ⟨fun z ↦ hEmpty.false (topMap z)⟩
    · right
      exact MorphismProperty.of_isPullback (P := .isomorphisms _) hpb_base hIso
  · rintro (hEmpty | hIso)
    · left
      have hsurj_top : Surjective topMap := MorphismProperty.of_isPullback hpb_base.flip hsurj_g
      exact ⟨fun y ↦ by
        obtain ⟨z, _⟩ := hsurj_top.1 y
        exact hEmpty.false z⟩
    · right
      exact MorphismProperty.of_isPullback_of_descendsAlong
        (P := .isomorphisms _) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
        hpb_base.flip ⟨⟨hsurj_g, hflat_g⟩, hqc_g⟩ hIso

/-- Specialization of `exists_isClosedImmersion_morphismRestrict_iff_of_specField`: if a proper
morphism `f : X ⟶ Y` has empty or `Spec k`-isomorphic fiber at a `k`-valued point `pHom`, then `f`
is a closed immersion on an open neighborhood of `pHom (IsLocalRing.closedPoint k)`. -/
theorem exists_isClosedImmersion_morphismRestrict_of_specField
    {k : Type u} [Field k] {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    (pHom : Spec (.of k) ⟶ Y)
    (hfib : IsEmpty ↥(pullback f pHom) ∨ IsIso (pullback.snd f pHom)) :
    ∃ U : Y.Opens, pHom (IsLocalRing.closedPoint k) ∈ U ∧ IsClosedImmersion (f ∣_ U) :=
  (exists_isClosedImmersion_morphismRestrict_iff_of_specField f pHom).mpr hfib

end LocalClosedImmersion

section Witnesses

/-- The closed immersion `Spec ℚ ⟶ Spec ℚ[X]` induced by evaluation at `0`. -/
noncomputable def evalZeroSpecHom : Spec (.of ℚ) ⟶ Spec (.of (Polynomial ℚ)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℚ)))

/-- Definitional unfolding of `evalZeroSpecHom`. -/
lemma evalZeroSpecHom_def :
    evalZeroSpecHom = Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℚ))) :=
  rfl

/-- Every point of `Spec ℚ` is mapped by `evalZeroSpecHom` to the prime ideal `(X)` of `ℚ[X]`. -/
@[simp]
lemma evalZeroSpecHom_apply (x : Spec (.of ℚ)) :
    evalZeroSpecHom x = ⟨RingHom.ker (Polynomial.evalRingHom (0 : ℚ)), RingHom.ker_isPrime _⟩ := by
  have hx : x = IsLocalRing.closedPoint ℚ := Subsingleton.elim _ _
  rw [hx]
  apply PrimeSpectrum.ext
  ext f
  change (Polynomial.evalRingHom (0 : ℚ)) f ∈ IsLocalRing.maximalIdeal ℚ ↔
    Polynomial.eval (0 : ℚ) f = 0
  simp

/-- Positive `[Nontrivial]` witness: `Spec ℚ[X]` is nontrivial,
`evalZeroSpecHom : Spec ℚ ⟶ Spec ℚ[X]` is proper and a closed immersion, its fiber at `X = 0` is
isomorphic to `Spec κ(0)`, and its fiber at `X = 1` is empty, yielding closed-immersion open
neighborhoods at both points. -/
theorem nontrivial_evalZeroSpecHom_fiber_witness :
    Nontrivial (Spec (.of (Polynomial ℚ))) ∧
      IsProper evalZeroSpecHom ∧
      ∃ p₀ p₁ : Spec (.of (Polynomial ℚ)),
        p₀ ≠ p₁ ∧
        IsIso (evalZeroSpecHom.fiberToSpecResidueField p₀) ∧
        IsEmpty (evalZeroSpecHom.fiber p₁) ∧
        (∃ U₀ : (Spec (.of (Polynomial ℚ))).Opens,
          p₀ ∈ U₀ ∧ IsClosedImmersion (evalZeroSpecHom ∣_ U₀)) ∧
        (∃ U₁ : (Spec (.of (Polynomial ℚ))).Opens,
          p₁ ∈ U₁ ∧ IsClosedImmersion (evalZeroSpecHom ∣_ U₁)) := by
  have hsurj : Function.Surjective (Polynomial.evalRingHom (0 : ℚ)) :=
    fun q ↦ ⟨Polynomial.C q, Polynomial.eval_C⟩
  have hcl : IsClosedImmersion evalZeroSpecHom :=
    IsClosedImmersion.spec_of_surjective _ hsurj
  let p₀ : Spec (.of (Polynomial ℚ)) :=
    ⟨RingHom.ker (Polynomial.evalRingHom (0 : ℚ)), RingHom.ker_isPrime _⟩
  let p₁ : Spec (.of (Polynomial ℚ)) :=
    ⟨RingHom.ker (Polynomial.evalRingHom (1 : ℚ)), RingHom.ker_isPrime _⟩
  have hne : p₀ ≠ p₁ := by
    intro h
    have hX : (Polynomial.X : Polynomial ℚ) ∈ p₀.asIdeal := by simp [p₀, RingHom.mem_ker]
    rw [h] at hX
    simp [p₁, RingHom.mem_ker] at hX
  have hnt : Nontrivial (Spec (.of (Polynomial ℚ))) := ⟨⟨p₀, p₁, hne⟩⟩
  have hp₀_eq : evalZeroSpecHom (IsLocalRing.closedPoint ℚ) = p₀ := evalZeroSpecHom_apply _
  have hne_fib₀ : Nonempty (evalZeroSpecHom.fiber p₀) :=
    ⟨hp₀_eq ▸ evalZeroSpecHom.asFiber (IsLocalRing.closedPoint ℚ)⟩
  have hiso₀ : IsIso (evalZeroSpecHom.fiberToSpecResidueField p₀) := by
    have hcl₀ : IsClosedImmersion (evalZeroSpecHom.fiberToSpecResidueField p₀) :=
      (exists_isClosedImmersion_morphismRestrict_iff_isClosedImmersion_fiberToSpecResidueField
        evalZeroSpecHom p₀).mp ⟨⊤, trivial, inferInstance⟩
    rcases (isClosedImmersion_to_spec_field_iff _).mp hcl₀ with hEmpty | hIso
    · exact (hEmpty.false hne_fib₀.some).elim
    · exact hIso
  have hp₁_notMem : p₁ ∉ Set.range evalZeroSpecHom := by
    rintro ⟨x, hx⟩
    exact hne ((evalZeroSpecHom_apply x).symm.trans hx)
  have hEmpty₁ : IsEmpty (evalZeroSpecHom.fiber p₁) :=
    (isEmpty_fiber_iff_not_mem_range evalZeroSpecHom p₁).mpr hp₁_notMem
  exact ⟨hnt, inferInstance, p₀, p₁, hne, hiso₀, hEmpty₁,
    exists_isClosedImmersion_morphismRestrict_of_isIso_fiberToSpecResidueField evalZeroSpecHom p₀,
    exists_isClosedImmersion_morphismRestrict_of_not_mem_range evalZeroSpecHom hp₁_notMem⟩

private lemma isClosedImmersion_of_morphismRestrict_top {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion (f ∣_ (⊤ : Y.Opens))] : IsClosedImmersion f := by
  let eX : (f ⁻¹ᵁ (⊤ : Y.Opens)).toScheme ≅ X :=
    X.isoOfEq (show f ⁻¹ᵁ (⊤ : Y.Opens) = ⊤ by ext x; simp) ≪≫ X.topIso
  let e : Arrow.mk (f ∣_ (⊤ : Y.Opens)) ≅ Arrow.mk f :=
    Arrow.isoMk eX Y.topIso (by
      dsimp only [Arrow.mk_hom, eX, Iso.trans_hom]
      rw [Category.assoc, Scheme.topIso_hom, Scheme.topIso_hom, Scheme.isoOfEq_hom_ι_assoc,
        morphismRestrict_ι])
  exact (MorphismProperty.arrow_mk_iso_iff @IsClosedImmersion e).mp inferInstance

private lemma quot_mk_eq_modByMonic (f p : Polynomial ℚ) :
    Ideal.Quotient.mk (Ideal.span ({f} : Set (Polynomial ℚ))) p =
      Ideal.Quotient.mk (Ideal.span ({f} : Set (Polynomial ℚ))) (p %ₘ f) := by
  rw [Ideal.Quotient.eq]
  have hdiv := Polynomial.modByMonic_add_div p f
  have hsub : p - p %ₘ f = f * (p /ₘ f) := by
    calc
      p - p %ₘ f = p %ₘ f + f * (p /ₘ f) - p %ₘ f := by rw [hdiv]
      _ = f * (p /ₘ f) := by ring
  rw [hsub]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton f))

private lemma modByMonic_deg_two_decomp {f : Polynomial ℚ} (hmon : f.Monic) (hdeg : f.natDegree = 2)
    (p : Polynomial ℚ) :
    p %ₘ f = Polynomial.C ((p %ₘ f).coeff 0) + Polynomial.C ((p %ₘ f).coeff 1) * Polynomial.X := by
  have hlt : (p %ₘ f).natDegree < 2 := by
    by_cases h0 : p %ₘ f = 0
    · simp [h0]
    · have h1 := Polynomial.natDegree_modByMonic_lt p hmon
        (by intro hf; have := congrArg Polynomial.natDegree hf; simp [hdeg] at this)
      omega
  ext n
  match n with
  | 0 => simp
  | 1 => simp
  | n + 2 =>
    have hge : (p %ₘ f).natDegree < n + 2 := by omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hge]

private lemma module_finite_rat_quot_monic_deg_two (f : Polynomial ℚ)
    (hmon : f.Monic) (hdeg : f.natDegree = 2) :
    Module.Finite ℚ (Polynomial ℚ ⧸ Ideal.span ({f} : Set (Polynomial ℚ))) := by
  classical
  let I : Ideal (Polynomial ℚ) := Ideal.span ({f} : Set (Polynomial ℚ))
  refine ⟨⟨{Ideal.Quotient.mk I 1, Ideal.Quotient.mk I Polynomial.X},
    eq_top_iff.mpr fun z _ ↦ ?_⟩⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [quot_mk_eq_modByMonic f p, modByMonic_deg_two_decomp hmon hdeg p, map_add, map_mul]
  have h0 : Ideal.Quotient.mk I (Polynomial.C ((p %ₘ f).coeff 0)) =
      ((p %ₘ f).coeff 0) • Ideal.Quotient.mk I 1 := by
    rw [Algebra.smul_def, map_one, mul_one]; rfl
  have h1 : Ideal.Quotient.mk I (Polynomial.C ((p %ₘ f).coeff 1)) *
      Ideal.Quotient.mk I Polynomial.X =
      ((p %ₘ f).coeff 1) • Ideal.Quotient.mk I Polynomial.X := by
    rw [Algebra.smul_def]; rfl
  rw [h0, h1]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private lemma not_exists_closedImmersion_rat_quot_deg_two (f : Polynomial ℚ)
    (hdeg : f.natDegree = 2) :
    ¬ (∃ U : (Spec (.of ℚ)).Opens,
      IsLocalRing.closedPoint ℚ ∈ U ∧
        IsClosedImmersion
          ((Spec.map (CommRingCat.ofHom
            (algebraMap ℚ (Polynomial ℚ ⧸ Ideal.span ({f} : Set (Polynomial ℚ)))))) ∣_ U)) := by
  rintro ⟨U, hpU, hclU⟩
  have hUtop : U = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ Subsingleton.elim x (IsLocalRing.closedPoint ℚ) ▸ hpU
  have : IsClosedImmersion
      ((Spec.map (CommRingCat.ofHom
        (algebraMap ℚ (Polynomial ℚ ⧸ Ideal.span ({f} : Set (Polynomial ℚ)))))) ∣_
        (⊤ : (Spec (.of ℚ)).Opens)) := hUtop ▸ hclU
  have hcl : IsClosedImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap ℚ (Polynomial ℚ ⧸ Ideal.span ({f} : Set (Polynomial ℚ)))))) :=
    isClosedImmersion_of_morphismRestrict_top _
  have hsurj : Function.Surjective
      (algebraMap ℚ (Polynomial ℚ ⧸ Ideal.span ({f} : Set (Polynomial ℚ)))) :=
    (isClosedImmersion_SpecMap_iff _).mp hcl
  obtain ⟨q, hq⟩ := hsurj (Ideal.Quotient.mk _ Polynomial.X)
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hq)
  have hg' : Polynomial.C q - Polynomial.X = f * g := hg
  have hne : Polynomial.C q - Polynomial.X ≠ 0 := fun h0 ↦ by
    have := congrArg (fun p : Polynomial ℚ ↦ p.coeff 1) h0
    simp at this
  have hg0 : g ≠ 0 := fun h0 ↦ hne (by rw [h0, mul_zero] at hg'; exact hg')
  have hf0 : f ≠ 0 := fun h0 ↦ by rw [h0] at hdeg; simp at hdeg
  have hdeg_eq : (Polynomial.C q - Polynomial.X).natDegree = f.natDegree + g.natDegree := by
    rw [hg', Polynomial.natDegree_mul hf0 hg0]
  have hdeg_lhs : (Polynomial.C q - Polynomial.X).natDegree = 1 := by
    have : Polynomial.C q - Polynomial.X = -(Polynomial.X - Polynomial.C q) := by ring
    rw [this, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
  omega

/-- The finite morphism `Spec (ℚ[X] / (X²)) ⟶ Spec ℚ` modeling the dual numbers over `ℚ`. -/
noncomputable def dualNumbersRatHom :
    Spec (.of (Polynomial ℚ ⧸ Ideal.span ({(Polynomial.X : Polynomial ℚ) ^ 2}))) ⟶ Spec (.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ _))

/-- Definitional unfolding of `dualNumbersRatHom`. -/
lemma dualNumbersRatHom_def :
    dualNumbersRatHom =
      Spec.map (CommRingCat.ofHom
        (algebraMap ℚ (Polynomial ℚ ⧸ Ideal.span ({(Polynomial.X : Polynomial ℚ) ^ 2})))) :=
  rfl

/-- Every point of `Spec (ℚ[X] / (X²))` maps to the unique point of `Spec ℚ`. -/
@[simp]
lemma dualNumbersRatHom_apply
    (x : Spec (.of (Polynomial ℚ ⧸ Ideal.span ({(Polynomial.X : Polynomial ℚ) ^ 2})))) :
    dualNumbersRatHom x = IsLocalRing.closedPoint ℚ :=
  Subsingleton.elim _ _

/-- Sharpness counterexample 1 (non-reduced 0-dimensional fiber): `dualNumbersRatHom` is finite
and proper over `Spec ℚ` with a nonempty single-point (0-dimensional) fiber, yet its fiber is
non-reduced and `dualNumbersRatHom` is not a closed immersion on any open neighborhood of the
unique point of `Spec ℚ`. -/
theorem dualNumbersRatHom_sharpness_witness :
    Nontrivial (Polynomial ℚ ⧸ Ideal.span ({(Polynomial.X : Polynomial ℚ) ^ 2})) ∧
      IsFinite dualNumbersRatHom ∧
      IsProper dualNumbersRatHom ∧
      Nonempty (dualNumbersRatHom.fiber (IsLocalRing.closedPoint ℚ)) ∧
      Subsingleton (dualNumbersRatHom.fiber (IsLocalRing.closedPoint ℚ)) ∧
      ¬ _root_.IsReduced (Polynomial ℚ ⧸ Ideal.span ({(Polynomial.X : Polynomial ℚ) ^ 2})) ∧
      ¬ (∃ U : (Spec (.of ℚ)).Opens,
          IsLocalRing.closedPoint ℚ ∈ U ∧ IsClosedImmersion (dualNumbersRatHom ∣_ U)) := by
  let f : Polynomial ℚ := Polynomial.X ^ 2
  let I : Ideal (Polynomial ℚ) := Ideal.span ({f} : Set (Polynomial ℚ))
  let R := Polynomial ℚ ⧸ I
  have hmon : f.Monic := Polynomial.monic_X_pow 2
  have hdeg : f.natDegree = 2 := Polynomial.natDegree_X_pow 2
  have hfin_mod : Module.Finite ℚ R := module_finite_rat_quot_monic_deg_two f hmon hdeg
  have hfin : IsFinite dualNumbersRatHom :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr hfin_mod)
  have hne_X : Ideal.Quotient.mk I Polynomial.X ≠ 0 := by
    intro h0
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    have hg0 : g ≠ 0 := fun h ↦ Polynomial.X_ne_zero (by rw [h, mul_zero] at hg; exact hg)
    have hf0 : f ≠ 0 := fun h ↦ by rw [h] at hdeg; simp at hdeg
    have := congrArg Polynomial.natDegree hg
    rw [Polynomial.natDegree_X, Polynomial.natDegree_mul hf0 hg0, hdeg] at this
    omega
  have hsq_X : (Ideal.Quotient.mk I Polynomial.X) ^ 2 = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton f))
  have hnt : Nontrivial R := ⟨⟨Ideal.Quotient.mk I Polynomial.X, 0, hne_X⟩⟩
  have hnotred : ¬ _root_.IsReduced R := fun hred ↦ hne_X (hred.eq_zero _ ⟨2, hsq_X⟩)
  have hne_spec : Nonempty (Spec (.of R)) := PrimeSpectrum.nonempty_iff_nontrivial.mpr hnt
  have hsub_spec : Subsingleton (Spec (.of R)) := by
    refine ⟨fun P Q ↦ PrimeSpectrum.ext (Ideal.ext fun z ↦ ?_)⟩
    have hmem_X : ∀ J : Ideal R, J.IsPrime → Ideal.Quotient.mk I Polynomial.X ∈ J :=
      fun J hJ ↦ hJ.mem_of_pow_mem 2 (hsq_X ▸ J.zero_mem)
    have hchar : ∀ (J : Ideal R) (_ : J.IsPrime) (p : Polynomial ℚ),
        Ideal.Quotient.mk I p ∈ J ↔ p.coeff 0 = 0 := by
      intro J hJ p
      have hcoeff0 : (p %ₘ f).coeff 0 = p.coeff 0 := by
        have h0 := congrArg (fun g : Polynomial ℚ ↦ g.coeff 0) (Polynomial.modByMonic_add_div p f)
        rw [Polynomial.coeff_add, Polynomial.mul_coeff_zero] at h0
        have hf0 : f.coeff 0 = 0 := by simp [f]
        rw [hf0, zero_mul, add_zero] at h0
        exact h0
      have hdecomp : Ideal.Quotient.mk I p =
          algebraMap ℚ R (p.coeff 0) +
            algebraMap ℚ R ((p %ₘ f).coeff 1) * Ideal.Quotient.mk I Polynomial.X := by
        conv_lhs =>
          rw [quot_mk_eq_modByMonic f p, modByMonic_deg_two_decomp hmon hdeg p,
            hcoeff0, map_add, map_mul]
        rfl
      rw [hdecomp]
      have hterm : algebraMap ℚ R ((p %ₘ f).coeff 1) * Ideal.Quotient.mk I Polynomial.X ∈ J :=
        J.mul_mem_left _ (hmem_X J hJ)
      constructor
      · intro hpJ
        have hc0 : algebraMap ℚ R (p.coeff 0) ∈ J := by simpa using J.sub_mem hpJ hterm
        by_contra h0
        exact hJ.ne_top (Ideal.eq_top_of_isUnit_mem J hc0 ((Ne.isUnit h0).map (algebraMap ℚ R)))
      · intro h0
        rw [h0, map_zero, zero_add]
        exact hterm
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [hchar P.asIdeal P.isPrime p, hchar Q.asIdeal Q.isPrime p]
  have hne_fib : Nonempty (dualNumbersRatHom.fiber (IsLocalRing.closedPoint ℚ)) :=
    ⟨dualNumbersRatHom_apply hne_spec.some ▸ dualNumbersRatHom.asFiber hne_spec.some⟩
  have hsub_fib : Subsingleton (dualNumbersRatHom.fiber (IsLocalRing.closedPoint ℚ)) :=
    (dualNumbersRatHom.fiberι _).isEmbedding.injective.subsingleton
  exact ⟨hnt, hfin, inferInstance, hne_fib, hsub_fib, hnotred,
    not_exists_closedImmersion_rat_quot_deg_two f hdeg⟩

/-- The finite morphism `Spec (ℚ[X] / (X² - 2)) ⟶ Spec ℚ` induced by the quadratic field
extension `ℚ(√2) / ℚ`. -/
noncomputable def sqrtTwoFieldRatHom :
    Spec (.of (Polynomial ℚ ⧸ Ideal.span ({(Polynomial.X : Polynomial ℚ) ^ 2 - 2}))) ⟶
      Spec (.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ _))

/-- Definitional unfolding of `sqrtTwoFieldRatHom`. -/
lemma sqrtTwoFieldRatHom_def :
    sqrtTwoFieldRatHom =
      Spec.map (CommRingCat.ofHom
        (algebraMap ℚ (Polynomial ℚ ⧸ Ideal.span ({(Polynomial.X : Polynomial ℚ) ^ 2 - 2})))) :=
  rfl

/-- Every point of `Spec (ℚ[X] / (X² - 2))` maps to the unique point of `Spec ℚ`. -/
@[simp]
lemma sqrtTwoFieldRatHom_apply
    (x : Spec (.of (Polynomial ℚ ⧸ Ideal.span ({(Polynomial.X : Polynomial ℚ) ^ 2 - 2})))) :
    sqrtTwoFieldRatHom x = IsLocalRing.closedPoint ℚ :=
  Subsingleton.elim _ _

private lemma not_sq_eq_two_rat (r : ℚ) : r ^ 2 ≠ 2 := by
  intro h
  have hnum : r.num ^ 2 = 2 * (r.den : ℤ) ^ 2 := by
    have hq : ((r.num : ℚ) / (r.den : ℚ)) ^ 2 = 2 := by simpa [Rat.num_div_den] using h
    have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have hmul : (r.num : ℚ) ^ 2 = 2 * (r.den : ℚ) ^ 2 := by
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hden0)] at hq
      exact hq
    exact_mod_cast hmul
  have hnat : r.num.natAbs ^ 2 = 2 * r.den ^ 2 := by
    have := congrArg Int.natAbs hnum
    simpa [Int.natAbs_pow, Int.natAbs_mul] using this
  obtain ⟨k, hk⟩ := Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨r.den ^ 2, hnat⟩
  have hden_sq : 2 ∣ r.den ^ 2 := ⟨k ^ 2, by rw [hk] at hnat; linarith⟩
  have h2den : 2 ∣ r.den := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hden_sq
  have h2dvd1 : 2 ∣ 1 := by
    rw [← r.reduced.gcd_eq_one]
    exact Nat.dvd_gcd ⟨k, hk⟩ h2den
  norm_num at h2dvd1

private lemma irreducible_X_sq_sub_two_rat :
    Irreducible ((Polynomial.X : Polynomial ℚ) ^ 2 - Polynomial.C (2 : ℚ)) := by
  let f : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)
  have hmon : f.Monic := Polynomial.monic_X_pow_sub_C 2 (by norm_num)
  have hdeg : f.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C (n := 2) (a := (2 : ℚ))
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [hdeg] at h0
    norm_num at h0
  · by_cases ha0 : a = 0
    · exfalso; rw [ha0, zero_mul] at hab; exact hmon.ne_zero hab
    by_cases hb0 : b = 0
    · exfalso; rw [hb0, mul_zero] at hab; exact hmon.ne_zero hab
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
    by_cases ha : a.natDegree = 0
    · left
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree ha0, ha]
      rfl
    · by_cases hb : b.natDegree = 0
      · right
        rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hb0, hb]
        rfl
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        have hlc : a.coeff 1 ≠ 0 := by rw [← ha1]; exact Polynomial.leadingCoeff_ne_zero.mpr ha0
        let r : ℚ := -(a.coeff 0) / a.coeff 1
        have ha_eval : Polynomial.eval r a = 0 := by
          have ha_eq : a = Polynomial.C (a.coeff 0) + Polynomial.C (a.coeff 1) * Polynomial.X := by
            ext n
            match n with
            | 0 => simp
            | 1 => simp
            | n + 2 =>
              have hge : a.natDegree < n + 2 := by omega
              simp [Polynomial.coeff_eq_zero_of_natDegree_lt hge]
          rw [ha_eq]
          simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
            r]
          field_simp [hlc]
          ring
        have hf_eval : Polynomial.eval r f = 0 := by
          rw [show f = a * b from hab, Polynomial.eval_mul, ha_eval, zero_mul]
        exact not_sq_eq_two_rat r (sub_eq_zero.mp (by simpa [f] using hf_eval))

/-- Sharpness counterexample 2 (nontrivial finite field extension, reduced 0-dimensional fiber):
`sqrtTwoFieldRatHom` is finite and proper over `Spec ℚ` with a reduced nonempty single-point
(0-dimensional) fiber, yet `sqrtTwoFieldRatHom` is not a closed immersion on any open neighborhood
of the unique point of `Spec ℚ`. -/
theorem sqrtTwoFieldRatHom_sharpness_witness :
    Nontrivial (Polynomial ℚ ⧸ Ideal.span ({(Polynomial.X : Polynomial ℚ) ^ 2 - 2})) ∧
      IsFinite sqrtTwoFieldRatHom ∧
      IsProper sqrtTwoFieldRatHom ∧
      Nonempty (sqrtTwoFieldRatHom.fiber (IsLocalRing.closedPoint ℚ)) ∧
      Subsingleton (sqrtTwoFieldRatHom.fiber (IsLocalRing.closedPoint ℚ)) ∧
      _root_.IsReduced (Polynomial ℚ ⧸ Ideal.span ({(Polynomial.X : Polynomial ℚ) ^ 2 - 2})) ∧
      IsReduced (Spec (.of (Polynomial ℚ ⧸ Ideal.span ({(Polynomial.X : Polynomial ℚ) ^ 2 - 2})))) ∧
      ¬ (∃ U : (Spec (.of ℚ)).Opens,
          IsLocalRing.closedPoint ℚ ∈ U ∧ IsClosedImmersion (sqrtTwoFieldRatHom ∣_ U)) := by
  let f : Polynomial ℚ := Polynomial.X ^ 2 - 2
  let I : Ideal (Polynomial ℚ) := Ideal.span ({f} : Set (Polynomial ℚ))
  let R := Polynomial ℚ ⧸ I
  have hf_eq : f = Polynomial.X ^ 2 - Polynomial.C (2 : ℚ) := by simp only [f, map_ofNat]
  have hmon : f.Monic := hf_eq ▸ Polynomial.monic_X_pow_sub_C 2 (by norm_num)
  have hdeg : f.natDegree = 2 :=
    hf_eq ▸ Polynomial.natDegree_X_pow_sub_C (n := 2) (a := (2 : ℚ))
  have hirr : Irreducible f := hf_eq ▸ irreducible_X_sq_sub_two_rat
  have hmax : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hirr
  let _ : Field R := Ideal.Quotient.field I
  have hfin_mod : Module.Finite ℚ R := module_finite_rat_quot_monic_deg_two f hmon hdeg
  have hfin : IsFinite sqrtTwoFieldRatHom :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr hfin_mod)
  have hne_spec : Nonempty (Spec (.of R)) := ⟨IsLocalRing.closedPoint R⟩
  have hne_fib : Nonempty (sqrtTwoFieldRatHom.fiber (IsLocalRing.closedPoint ℚ)) :=
    ⟨sqrtTwoFieldRatHom_apply hne_spec.some ▸ sqrtTwoFieldRatHom.asFiber hne_spec.some⟩
  have hsub_fib : Subsingleton (sqrtTwoFieldRatHom.fiber (IsLocalRing.closedPoint ℚ)) :=
    (sqrtTwoFieldRatHom.fiberι _).isEmbedding.injective.subsingleton
  exact ⟨inferInstance, hfin, inferInstance, hne_fib, hsub_fib, inferInstance, inferInstance,
    not_exists_closedImmersion_rat_quot_deg_two f hdeg⟩

end Witnesses

end AlgebraicGeometry
