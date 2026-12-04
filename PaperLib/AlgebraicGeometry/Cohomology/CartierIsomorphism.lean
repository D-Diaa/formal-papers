module

public import PaperLib.AlgebraicGeometry.Cohomology.CartierMap
public import PaperLib.AlgebraicGeometry.Cohomology.CartierPolynomial
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.Smooth.Basic

import TauCeti.AlgebraicGeometry.Frobenius.Etale
import TauCeti.LinearAlgebra.ExteriorPower.BaseChange

/-!
# The Cartier Isomorphism for Smooth Algebras

Over a perfect field `κ` of prime characteristic `p`, this module extends the polynomial Cartier
isomorphism (`bijective_invCartier_mvPolynomial`) to all smooth `κ`-algebras:

1. **Étale base change**: for an étale homomorphism `A → B`, relative Frobenius yields
   `B' ⊗[A'] A ≃ₐ[B'] B`, giving a flat base-change identification of de Rham cohomology
   intertwining `invCartier κ p A` with `invCartier κ p B`.
2. **Smooth algebras**: any smooth `κ`-algebra is Zariski-locally étale over a polynomial algebra,
   so localization descent proves bijectivity of `invCartier` globally.
3. **Quasi-isomorphism bridge**: converts bijectivity of `invCartier` into `QuasiIso` of cochain
   complexes in `CochainComplex (ModuleCat κ) ℕ`.

## Main declarations

* `AlgebraicGeometry.Cohomology.CartierIsomorphism.invCartier_baseChange_comm_of_etale`:
  for an étale `κ`-algebra map `f : A →ₐ[κ] B`, base change along `frobTwistMap κ p f`
  intertwines `(invCartier κ p A i).baseChange` with `invCartier κ p B i`.
* `AlgebraicGeometry.Cohomology.CartierIsomorphism.bijective_invCartier_of_etale`:
  bijectivity of `invCartier` ascends along étale `κ`-algebra homomorphisms.
* `AlgebraicGeometry.Cohomology.CartierIsomorphism.bijective_invCartier_baseChange_of_etale`:
  if `invCartier` is bijective on `B` and `f : A →ₐ[κ] B` is étale, then the base change of
  `invCartier κ p A i` to `FrobTwist κ p B` is bijective.
* `AlgebraicGeometry.Cohomology.CartierIsomorphism.bijective_invCartier_of_smooth`:
  Cartier isomorphism asserting bijectivity of `invCartier κ p B i` for any smooth `κ`-algebra `B`.
* `AlgebraicGeometry.Cohomology.CartierIsomorphism.invCartierEquiv` and
  `AlgebraicGeometry.Cohomology.CartierIsomorphism.invCartierEquiv_apply`:
  the resulting `FrobTwist κ p B`-linear equivalence and its evaluation lemma.
* `AlgebraicGeometry.Cohomology.CartierIsomorphism.quasiIso_of_zero_d_of_bijective_induced`:
  general quasi-isomorphism criterion for chain maps out of a complex with zero differentials.
* `AlgebraicGeometry.Cohomology.CartierIsomorphism.deRhamCochainComplex` and
  `AlgebraicGeometry.Cohomology.CartierIsomorphism.deRhamCochainComplex_d`:
  the algebraic de Rham cochain complex in `CochainComplex (ModuleCat κ) ℕ` and its differentials.
* `AlgebraicGeometry.Cohomology.CartierIsomorphism.frobTwistFormsCochainComplex` and
  `AlgebraicGeometry.Cohomology.CartierIsomorphism.frobTwistFormsCochainComplex_d`:
  the zero-differential complex of forms on `FrobTwist κ p B` and its differential vanishing lemma.
* `AlgebraicGeometry.Cohomology.CartierIsomorphism.quasiIso_of_invCartier_lift`:
  any chain map `frobTwistFormsCochainComplex κ p B ⟶ deRhamCochainComplex κ B` lifting
  `invCartier κ p B` on cohomology over a smooth `κ`-algebra `B` is a quasi-isomorphism.
-/

@[expose] public section

noncomputable section

open KaehlerDifferential AlgebraicGeometry.Cohomology.CartierMap
open CategoryTheory Limits
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Cohomology.CartierIsomorphism

/-! ### 1. Étale base change of the de Rham complex and inverse Cartier map -/

section EtaleBaseChange

/-- `mapSemilinear f` agrees with `KaehlerDifferential.map` when `B` is given the `A`-algebra
structure induced by `f`. -/
private lemma mapSemilinear_eq_kaehlerMap {R A B : Type u} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (ω : Ω[A⁄R]) :
    let _ : Algebra A B := f.toRingHom.toAlgebra
    let _ : IsScalarTower R A B :=
      IsScalarTower.of_algebraMap_eq fun c ↦ (f.commutes c).symm
    mapSemilinear f ω = KaehlerDifferential.map R R A B ω := by
  intro _ _
  have hω : ω ∈ Submodule.span A (Set.range (D R A)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hω
  · rintro _ ⟨a, rfl⟩
    rw [mapSemilinear_D, KaehlerDifferential.map_D]
    rfl
  · rw [map_zero, map_zero]
  · intro x y _ _ hx hy
    rw [map_add, map_add, hx, hy]
  · intro a x _ hx
    rw [mapSemilinear_smul, map_smul, hx]
    rfl

/-- A flat base change `S ⊗[R] -` commutes with taking the kernel `ker d₁`. -/
private lemma exists_flatBaseChangeKerEquiv {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] {M₁ M₂ N₁ N₂ : Type u}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N₁] [Module S N₁] [AddCommGroup N₂] [Module S N₂]
    (d₁ : M₁ →ₗ[R] M₂) (d₁' : N₁ →ₗ[S] N₂)
    (e₁ : S ⊗[R] M₁ ≃ₗ[S] N₁) (e₂ : S ⊗[R] M₂ ≃ₗ[S] N₂)
    (he₁ : ∀ x, e₂ (d₁.baseChange S x) = d₁' (e₁ x)) :
    ∃ eKer : (S ⊗[R] LinearMap.ker d₁) ≃ₗ[S] LinearMap.ker d₁',
      ∀ y : S ⊗[R] LinearMap.ker d₁,
        (eKer y).1 = e₁ (((LinearMap.ker d₁).subtype.baseChange S) y) := by
  have hker_inj : Function.Injective ((LinearMap.ker d₁).subtype.baseChange S) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := S)
      (LinearMap.ker d₁).subtype Subtype.val_injective
  have hker_exact :
      Function.Exact ((LinearMap.ker d₁).subtype.baseChange S) (d₁.baseChange S) :=
    Module.Flat.lTensor_exact S d₁.exact_subtype_ker_map
  let kerMap : S ⊗[R] LinearMap.ker d₁ →ₗ[S] LinearMap.ker d₁' :=
    (e₁.toLinearMap.comp ((LinearMap.ker d₁).subtype.baseChange S)).codRestrict
      (LinearMap.ker d₁') fun x ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← he₁]
        have hx : d₁.baseChange S (((LinearMap.ker d₁).subtype.baseChange S) x) = 0 :=
          (hker_exact _).mpr ⟨x, rfl⟩
        rw [hx, map_zero]
  have hbij : Function.Bijective kerMap := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      apply hker_inj
      apply e₁.injective
      exact congrArg Subtype.val hxy
    · intro ⟨y, hy⟩
      have h0 : d₁.baseChange S (e₁.symm y) = 0 := by
        apply e₂.injective
        rw [he₁, e₁.apply_symm_apply, map_zero]
        exact hy
      obtain ⟨x, hx⟩ := (hker_exact (e₁.symm y)).mp h0
      refine ⟨x, Subtype.ext ?_⟩
      change e₁ (((LinearMap.ker d₁).subtype.baseChange S) x) = y
      rw [hx, e₁.apply_symm_apply]
  exact ⟨LinearEquiv.ofBijective kerMap hbij, fun _ ↦ rfl⟩

/-- A flat base change `S ⊗[R] -` commutes with taking the homology `ker d₁ ⧸ range d₀` of a
three-term complex `M₀ → M₁ → M₂`. -/
private lemma exists_flatBaseChangeHomologyEquiv {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] {M₀ M₁ M₂ N₀ N₁ N₂ : Type u}
    [AddCommGroup M₀] [Module R M₀] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N₀] [Module S N₀] [AddCommGroup N₁] [Module S N₁]
    [AddCommGroup N₂] [Module S N₂]
    (d₀ : M₀ →ₗ[R] M₁) (d₁ : M₁ →ₗ[R] M₂) (hM : d₁.comp d₀ = 0)
    (d₀' : N₀ →ₗ[S] N₁) (d₁' : N₁ →ₗ[S] N₂) (hN : d₁'.comp d₀' = 0)
    (e₀ : S ⊗[R] M₀ ≃ₗ[S] N₀) (e₁ : S ⊗[R] M₁ ≃ₗ[S] N₁)
    (e₂ : S ⊗[R] M₂ ≃ₗ[S] N₂)
    (he₀ : ∀ x, e₁ (d₀.baseChange S x) = d₀' (e₀ x))
    (he₁ : ∀ x, e₂ (d₁.baseChange S x) = d₁' (e₁ x)) :
    ∃ e : (S ⊗[R] (LinearMap.ker d₁ ⧸
        LinearMap.range (d₀.codRestrict (LinearMap.ker d₁)
          fun x ↦ LinearMap.congr_fun hM x))) ≃ₗ[S]
        (LinearMap.ker d₁' ⧸
          LinearMap.range (d₀'.codRestrict (LinearMap.ker d₁')
            fun x ↦ LinearMap.congr_fun hN x)),
      ∀ (s : S) (z : LinearMap.ker d₁),
        e (s ⊗ₜ[R] Submodule.Quotient.mk z) =
        Submodule.Quotient.mk
          ⟨e₁ (s ⊗ₜ[R] z.1), by
            rw [LinearMap.mem_ker, ← he₁, LinearMap.baseChange_tmul, z.2,
              TensorProduct.tmul_zero, map_zero]⟩ := by
  let toCycM : M₀ →ₗ[R] LinearMap.ker d₁ :=
    d₀.codRestrict (LinearMap.ker d₁) fun x ↦ LinearMap.congr_fun hM x
  let toCycN : N₀ →ₗ[S] LinearMap.ker d₁' :=
    d₀'.codRestrict (LinearMap.ker d₁') fun x ↦ LinearMap.congr_fun hN x
  obtain ⟨eKer, heKer⟩ := exists_flatBaseChangeKerEquiv d₁ d₁' e₁ e₂ he₁
  let mkQM : LinearMap.ker d₁ →ₗ[R] LinearMap.ker d₁ ⧸ LinearMap.range toCycM :=
    (LinearMap.range toCycM).mkQ
  let mkQN : LinearMap.ker d₁' →ₗ[S] LinearMap.ker d₁' ⧸ LinearMap.range toCycN :=
    (LinearMap.range toCycN).mkQ
  have hsurj : Function.Surjective (mkQM.baseChange S) :=
    LinearMap.lTensor_surjective S (Submodule.mkQ_surjective _)
  have hexact : Function.Exact (toCycM.baseChange S) (mkQM.baseChange S) := by
    refine _root_.lTensor_exact S ?_ (Submodule.mkQ_surjective _)
    intro z
    simp [mkQM]
  have hcomp_zero :
      LinearMap.ker (mkQM.baseChange S) ≤ LinearMap.ker (mkQN.comp eKer.toLinearMap) := by
    intro y hy
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    obtain ⟨x, rfl⟩ := (hexact y).mp hy
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨e₀ x, Subtype.ext ?_⟩
    rw [heKer]
    change d₀' (e₀ x) =
      e₁ (((LinearMap.ker d₁).subtype.baseChange S) (toCycM.baseChange S x))
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
    have hsub : (LinearMap.ker d₁).subtype.comp toCycM = d₀ := rfl
    rw [hsub, he₀]
  let liftMap := Submodule.liftQ (LinearMap.ker (mkQM.baseChange S))
    (mkQN.comp eKer.toLinearMap) hcomp_zero
  let desc : S ⊗[R] (LinearMap.ker d₁ ⧸ LinearMap.range toCycM) →ₗ[S]
      LinearMap.ker d₁' ⧸ LinearMap.range toCycN :=
    liftMap.comp
      (LinearMap.quotKerEquivOfSurjective (mkQM.baseChange S) hsurj).symm.toLinearMap
  have hdesc_apply : ∀ y : S ⊗[R] LinearMap.ker d₁,
      desc (mkQM.baseChange S y) = mkQN (eKer y) := by
    intro y
    change liftMap
      ((LinearMap.quotKerEquivOfSurjective (mkQM.baseChange S) hsurj).symm
        (mkQM.baseChange S y)) = _
    have hq : (LinearMap.quotKerEquivOfSurjective (mkQM.baseChange S) hsurj).symm
        (mkQM.baseChange S y) = Submodule.Quotient.mk y := by
      apply (LinearMap.quotKerEquivOfSurjective (mkQM.baseChange S) hsurj).injective
      rw [LinearEquiv.apply_symm_apply]
      rfl
    rw [hq]
    rfl
  have hbij : Function.Bijective desc := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro q hq
      obtain ⟨y, rfl⟩ := hsurj q
      rw [hdesc_apply] at hq
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
      obtain ⟨n₀, hn₀⟩ := hq
      have hy : y = toCycM.baseChange S (e₀.symm n₀) := by
        apply eKer.injective
        apply Subtype.ext
        rw [heKer, heKer]
        rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
        have hsub : (LinearMap.ker d₁).subtype.comp toCycM = d₀ := rfl
        rw [hsub, he₀, e₀.apply_symm_apply]
        exact (heKer y).symm.trans (congrArg Subtype.val hn₀).symm
      rw [hy]
      exact (hexact _).mpr ⟨e₀.symm n₀, rfl⟩
    · intro q
      obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ q
      exact ⟨mkQM.baseChange S (eKer.symm z), by rw [hdesc_apply, eKer.apply_symm_apply]⟩
  refine ⟨LinearEquiv.ofBijective desc hbij, fun s z ↦ ?_⟩
  change desc (mkQM.baseChange S (s ⊗ₜ[R] z)) = _
  rw [hdesc_apply]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (heKer (s ⊗ₜ[R] z)))

variable (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] [PerfectRing κ p]

/-- If `f : A →ₐ[κ] B` is étale, then `frobTwistMap κ p f` is also étale. -/
private lemma frobTwistMap_etale {A B : Type u} [CommRing A] [CommRing B]
    [Algebra κ A] [Algebra κ B] (f : A →ₐ[κ] B) (hf : f.toRingHom.Etale) :
    (frobTwistMap κ p f).toRingHom.Etale := by
  have hcomp : (frobTwistMap κ p f).toRingHom =
      (FrobTwist.toRingEquiv κ p B).symm.toRingHom.comp
        (f.toRingHom.comp (FrobTwist.toRingEquiv κ p A).toRingHom) :=
    RingHom.ext fun _ ↦ rfl
  rw [hcomp]
  exact RingHom.Etale.respectsIso.left _ _
    (RingHom.Etale.respectsIso.right _ _ hf)

/-- For an étale `κ`-algebra homomorphism `f : A →ₐ[κ] B`, the multiplication map
`FrobTwist κ p B ⊗[FrobTwist κ p A] A →ₐ[FrobTwist κ p B] B`
(`b' ⊗ₜ a ↦ b' ^ p * f a`) is bijective. -/
private lemma bijective_frobTwistTensor_of_etale {A B : Type u} [CommRing A] [CommRing B]
    [Algebra κ A] [Algebra κ B] (f : A →ₐ[κ] B) (hf : f.toRingHom.Etale) :
    let _ : Algebra (FrobTwist κ p A) A := (relFrob κ p A).toRingHom.toAlgebra
    let _ : Algebra (FrobTwist κ p A) (FrobTwist κ p B) :=
      (frobTwistMap κ p f).toRingHom.toAlgebra
    let _ : Algebra (FrobTwist κ p B) B := (relFrob κ p B).toRingHom.toAlgebra
    let _ : Algebra (FrobTwist κ p A) B :=
      ((relFrob κ p B).toRingHom.comp (frobTwistMap κ p f).toRingHom).toAlgebra
    let _ : IsScalarTower (FrobTwist κ p A) (FrobTwist κ p B) B :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let μ : FrobTwist κ p B ⊗[FrobTwist κ p A] A →ₐ[FrobTwist κ p B] B :=
      Algebra.TensorProduct.lift
        (Algebra.ofId (FrobTwist κ p B) B)
        { toRingHom := f.toRingHom
          commutes' := fun x ↦ by
            change f (relFrob κ p A x) = relFrob κ p B (frobTwistMap κ p f x)
            exact relFrob_naturality κ p f x }
        (fun _ _ ↦ Commute.all _ _)
    Function.Bijective μ := by
  intro _ _ _ _ _ μAlg
  let μ : FrobTwist κ p B ⊗[FrobTwist κ p A] A →+* B := μAlg.toRingHom
  have hA0 : (p : A) = 0 := by
    rw [← map_natCast (algebraMap κ A), CharP.cast_eq_zero, map_zero]
  have hB0 : (p : B) = 0 := by
    rw [← map_natCast (algebraMap κ B), CharP.cast_eq_zero, map_zero]
  let π : Spec (.of B) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom f.toRingHom)
  have _ : AlgebraicGeometry.Etale π :=
    AlgebraicGeometry.HasRingHomProperty.Spec_iff.mpr hf
  have hS0 : (p : Γ(Spec (.of A), ⊤)) = 0 := by
    simpa using congrArg (Scheme.ΓSpecIso (.of A)).inv hA0
  have hPB_frob := AlgebraicGeometry.Scheme.Hom.isPullback_frobenius_of_etale π p hS0
  have hFA : Spec.map (CommRingCat.ofHom (TauCeti.powRingHom A p hA0)) =
      (Spec (.of A)).frobenius p hS0 :=
    AlgebraicGeometry.Scheme.Spec_map_powRingHom (.of A) hA0
  have hFB : Spec.map (CommRingCat.ofHom (TauCeti.powRingHom B p hB0)) =
      (Spec (.of B)).frobenius p (AlgebraicGeometry.Scheme.natCast_eq_zero_of_hom π hS0) :=
    AlgebraicGeometry.Scheme.Spec_map_powRingHom (.of B) hB0
  rw [← hFA, ← hFB] at hPB_frob
  let eA : Spec (.of A) ≅ Spec (.of (FrobTwist κ p A)) :=
    (Scheme.Spec.mapIso (FrobTwist.toRingEquiv κ p A).toCommRingCatIso.op)
  let eB : Spec (.of B) ≅ Spec (.of (FrobTwist κ p B)) :=
    (Scheme.Spec.mapIso (FrobTwist.toRingEquiv κ p B).toCommRingCatIso.op)
  have hPB_rel : IsPullback
      (Spec.map (CommRingCat.ofHom (relFrob κ p B).toRingHom)) π
      (Spec.map (CommRingCat.ofHom (frobTwistMap κ p f).toRingHom))
      (Spec.map (CommRingCat.ofHom (relFrob κ p A).toRingHom)) := by
    refine hPB_frob.of_iso (Iso.refl _) eB (Iso.refl _) eA ?_ ?_ ?_ ?_
    · simp only [Iso.refl_hom, Category.id_comp]
      change Spec.map (CommRingCat.ofHom (TauCeti.powRingHom B p hB0)) ≫
          Spec.map (CommRingCat.ofHom (FrobTwist.toRingEquiv κ p B).toRingHom) = _
      rw [← Spec.map_comp]
      congr 1
      exact CommRingCat.hom_ext (RingHom.ext fun x ↦ by
        simp [TauCeti.powRingHom_apply])
    · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    · change π ≫ Spec.map (CommRingCat.ofHom (FrobTwist.toRingEquiv κ p A).toRingHom) =
        Spec.map (CommRingCat.ofHom (FrobTwist.toRingEquiv κ p B).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (frobTwistMap κ p f).toRingHom)
      rw [← Spec.map_comp, ← Spec.map_comp]
      rfl
    · simp only [Iso.refl_hom, Category.id_comp]
      change Spec.map (CommRingCat.ofHom (TauCeti.powRingHom A p hA0)) ≫
          Spec.map (CommRingCat.ofHom (FrobTwist.toRingEquiv κ p A).toRingHom) = _
      rw [← Spec.map_comp]
      congr 1
      exact CommRingCat.hom_ext (RingHom.ext fun x ↦ by
        simp [TauCeti.powRingHom_apply])
  have hPB_tens := AlgebraicGeometry.isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct (FrobTwist κ p A) (FrobTwist κ p B) A)
  have hμ_fst : Spec.map (CommRingCat.ofHom μ) ≫
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) =
      Spec.map (CommRingCat.ofHom (relFrob κ p B).toRingHom) := by
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun x ↦ by
      change μAlg (x ⊗ₜ 1) = x.val ^ p
      simp [μAlg]
      rfl)
  have hμ_snd : Spec.map (CommRingCat.ofHom μ) ≫
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) = π := by
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun a ↦ by
      change μAlg (1 ⊗ₜ a) = f a
      simp [μAlg])
  have hμ_eq : Spec.map (CommRingCat.ofHom μ) = (hPB_rel.isoIsPullback _ _ hPB_tens).hom := by
    apply hPB_tens.hom_ext
    · rw [hμ_fst, IsPullback.isoIsPullback_hom_fst]
    · rw [hμ_snd, IsPullback.isoIsPullback_hom_snd]
  have hiso_spec : IsIso (Spec.map (CommRingCat.ofHom μ)) := by
    rw [hμ_eq]
    infer_instance
  exact (AlgebraicGeometry.isIso_SpecMap_iff).mp hiso_spec

/-- For an étale `κ`-algebra map `f : A →ₐ[κ] B`, the Frobenius-twist base change
`FrobTwist κ p B ⊗[FrobTwist κ p A] M` of `M := ⋀^n Ω[A/κ]` is naturally isomorphic to
`B ⊗[A] M` as a `FrobTwist κ p B`-module. -/
private lemma exists_etale_frobTwist_tensor_equiv {A B : Type u} [CommRing A] [CommRing B]
    [Algebra κ A] [Algebra κ B] (f : A →ₐ[κ] B) (hf : f.toRingHom.Etale) (n : ℕ) :
    let _ : Algebra (FrobTwist κ p A) (FrobTwist κ p B) :=
      (frobTwistMap κ p f).toRingHom.toAlgebra
    let _ : Algebra A B := f.toRingHom.toAlgebra
    let _ : Algebra (FrobTwist κ p B) B := (relFrob κ p B).toRingHom.toAlgebra
    ∃ eBM : FrobTwist κ p B ⊗[FrobTwist κ p A] ↥(⋀[A]^n Ω[A⁄κ]) ≃ₗ[
          FrobTwist κ p B] B ⊗[A] ↥(⋀[A]^n Ω[A⁄κ]),
      ∀ (b' : FrobTwist κ p B) (m : ↥(⋀[A]^n Ω[A⁄κ])),
        eBM (b' ⊗ₜ[FrobTwist κ p A] m) = (relFrob κ p B b') ⊗ₜ[A] m := by
  intro _ _ _
  let A' := FrobTwist κ p A
  let B' := FrobTwist κ p B
  let _ : Algebra A' A := (relFrob κ p A).toRingHom.toAlgebra
  let _ : Algebra A' B :=
    ((relFrob κ p B).toRingHom.comp (frobTwistMap κ p f).toRingHom).toAlgebra
  have _ : IsScalarTower A' B' B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let μAlg : B' ⊗[A'] A →ₐ[B'] B :=
    Algebra.TensorProduct.lift
      (Algebra.ofId B' B)
      { toRingHom := f.toRingHom
        commutes' := fun x ↦ by
          change f (relFrob κ p A x) = relFrob κ p B (frobTwistMap κ p f x)
          exact relFrob_naturality κ p f x }
      (fun _ _ ↦ Commute.all _ _)
  let eRing : B' ⊗[A'] A ≃ₐ[B'] B :=
    AlgEquiv.ofBijective μAlg (bijective_frobTwistTensor_of_etale κ p f hf)
  let M := ↥(⋀[A]^n Ω[A⁄κ])
  have _ : IsScalarTower A' A M :=
    ⟨fun a' a m ↦ Subtype.ext (by
      change (a'.val ^ p * a) • m.1 = a'.val ^ p • (a • m.1)
      exact mul_smul _ _ _)⟩
  have _ : IsScalarTower B' B (B ⊗[A] M) := TensorProduct.isScalarTower_left
  let toBM_bilin : B' →ₗ[B'] M →ₗ[A'] B ⊗[A] M :=
    { toFun := fun b' ↦
        { toFun := fun m ↦ (relFrob κ p B b') ⊗ₜ[A] m
          map_add' := fun m₁ m₂ ↦ TensorProduct.tmul_add _ m₁ m₂
          map_smul' := fun a' m ↦ by
            change (relFrob κ p B b') ⊗ₜ[A] (relFrob κ p A a' • m) =
              a' • ((relFrob κ p B b') ⊗ₜ[A] m)
            rw [← TensorProduct.smul_tmul]
            have hrel : (relFrob κ p A a') • (relFrob κ p B b') =
                (frobTwistMap κ p f a') • (relFrob κ p B b') := by
              change f (relFrob κ p A a') * relFrob κ p B b' =
                relFrob κ p B (frobTwistMap κ p f a') * relFrob κ p B b'
              rw [relFrob_naturality]
            rw [hrel, ← TensorProduct.smul_tmul']
            rfl }
      map_add' := fun b₁ b₂ ↦ LinearMap.ext fun m ↦ by
        change (relFrob κ p B (b₁ + b₂)) ⊗ₜ[A] m =
          (relFrob κ p B b₁) ⊗ₜ[A] m + (relFrob κ p B b₂) ⊗ₜ[A] m
        rw [map_add, TensorProduct.add_tmul]
      map_smul' := fun c b' ↦ LinearMap.ext fun m ↦ by
        change (relFrob κ p B (c * b')) ⊗ₜ[A] m = c • ((relFrob κ p B b') ⊗ₜ[A] m)
        rw [map_mul, ← smul_eq_mul, ← TensorProduct.smul_tmul']
        rfl }
  let toBM : B' ⊗[A'] M →ₗ[B'] B ⊗[A] M :=
    TensorProduct.AlgebraTensorModule.lift toBM_bilin
  have hsmul_comm_M : ∀ (a : A) (a' : A') (m : M), a • (a' • m) = a' • (a • m) :=
    fun a a' m ↦ Subtype.ext (by
      change a • (a'.val ^ p • m.1) = a'.val ^ p • (a • m.1)
      rw [smul_comm])
  let actAux : (B' ⊗[A'] A) →ₗ[B'] (M →ₗ[A'] B' ⊗[A'] M) :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun b' ↦
          { toFun := fun a ↦
              { toFun := fun m ↦ b' ⊗ₜ[A'] (a • m)
                map_add' := fun m₁ m₂ ↦ by rw [smul_add, TensorProduct.tmul_add]
                map_smul' := fun a' m ↦ by
                  change b' ⊗ₜ[A'] (a • (a' • m)) = a' • (b' ⊗ₜ[A'] (a • m))
                  rw [hsmul_comm_M a a' m]
                  exact TensorProduct.tmul_smul (R := A') a' b' (a • m) }
            map_add' := fun a₁ a₂ ↦ LinearMap.ext fun m ↦ by
              change b' ⊗ₜ[A'] ((a₁ + a₂) • m) =
                b' ⊗ₜ[A'] (a₁ • m) + b' ⊗ₜ[A'] (a₂ • m)
              rw [add_smul, TensorProduct.tmul_add]
            map_smul' := fun a' a ↦ LinearMap.ext fun m ↦ by
              change b' ⊗ₜ[A'] ((relFrob κ p A a' * a) • m) =
                a' • (b' ⊗ₜ[A'] (a • m))
              rw [mul_smul]
              change b' ⊗ₜ[A'] (a' • (a • m)) = a' • (b' ⊗ₜ[A'] (a • m))
              exact TensorProduct.tmul_smul (R := A') a' b' (a • m) }
        map_add' := fun b₁ b₂ ↦ LinearMap.ext fun a ↦ LinearMap.ext fun m ↦
          TensorProduct.add_tmul b₁ b₂ (a • m)
        map_smul' := fun c b' ↦ LinearMap.ext fun a ↦ LinearMap.ext fun m ↦ by
          change (c * b') ⊗ₜ[A'] (a • m) = c • (b' ⊗ₜ[A'] (a • m))
          rw [← smul_eq_mul, ← TensorProduct.smul_tmul'] }
  have hact_mul : ∀ (z : B' ⊗[A'] A) (a : A) (m : M),
      actAux (z * (1 ⊗ₜ[A'] a)) m = actAux z (a • m) := by
    intro z a m
    induction z using TensorProduct.inductionOn with
    | tmul b' a₀ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      change b' ⊗ₜ[A'] ((a₀ * a) • m) = b' ⊗ₜ[A'] (a₀ • (a • m))
      rw [mul_smul]
    | add z₁ z₂ hz₁ hz₂ =>
      rw [add_mul, map_add, LinearMap.add_apply, hz₁, hz₂, map_add, LinearMap.add_apply]
  let smulAM (a : A) : M →ₗ[A'] M :=
    { toFun := fun m ↦ a • m
      map_add' := smul_add a
      map_smul' := fun a' m ↦ hsmul_comm_M a a' m }
  let smulA (a : A) : B' ⊗[A'] M →ₗ[A'] B' ⊗[A'] M :=
    TensorProduct.map (LinearMap.id (R := A') (M := B')) (smulAM a)
  let _ : Module A (B' ⊗[A'] M) :=
    { smul := fun a u ↦ smulA a u
      one_smul := fun u ↦ by
        induction u using TensorProduct.inductionOn with
        | tmul b' m => change b' ⊗ₜ[A'] ((1 : A) • m) = b' ⊗ₜ[A'] m; rw [one_smul]
        | add x y hx hy =>
          change smulA 1 (x + y) = x + y
          rw [(smulA 1).map_add]
          exact congrArg₂ (· + ·) hx hy
      mul_smul := fun a₁ a₂ u ↦ by
        induction u using TensorProduct.inductionOn with
        | tmul b' m =>
          change b' ⊗ₜ[A'] ((a₁ * a₂) • m) = b' ⊗ₜ[A'] (a₁ • (a₂ • m))
          rw [mul_smul]
        | add x y hx hy =>
          change smulA (a₁ * a₂) (x + y) = smulA a₁ (smulA a₂ (x + y))
          rw [(smulA (a₁ * a₂)).map_add, (smulA a₂).map_add, (smulA a₁).map_add]
          exact congrArg₂ (· + ·) hx hy
      smul_zero := fun a ↦ (smulA a).map_zero
      smul_add := fun a u v ↦ (smulA a).map_add u v
      add_smul := fun a₁ a₂ u ↦ by
        induction u using TensorProduct.inductionOn with
        | tmul b' m =>
          change b' ⊗ₜ[A'] ((a₁ + a₂) • m) =
            b' ⊗ₜ[A'] (a₁ • m) + b' ⊗ₜ[A'] (a₂ • m)
          rw [add_smul, TensorProduct.tmul_add]
        | add x y hx hy =>
          change smulA (a₁ + a₂) (x + y) = smulA a₁ (x + y) + smulA a₂ (x + y)
          rw [(smulA (a₁ + a₂)).map_add, (smulA a₁).map_add, (smulA a₂).map_add,
            add_add_add_comm]
          exact congrArg₂ (· + ·) hx hy
      zero_smul := fun u ↦ by
        induction u using TensorProduct.inductionOn with
        | tmul b' m =>
          change b' ⊗ₜ[A'] ((0 : A) • m) = 0
          rw [zero_smul, TensorProduct.tmul_zero]
        | add x y hx hy =>
          change smulA 0 (x + y) = 0
          rw [(smulA 0).map_add]
          exact (congrArg₂ (· + ·) hx hy).trans (add_zero 0) }
  have hact_comm : ∀ (a : A) (m : M) (z : B' ⊗[A'] A),
      actAux z (a • m) = a • actAux z m := by
    intro a m z
    induction z using TensorProduct.inductionOn with
    | tmul b' a₀ =>
      change b' ⊗ₜ[A'] (a₀ • (a • m)) = b' ⊗ₜ[A'] (a • (a₀ • m))
      rw [smul_comm]
    | add z₁ z₂ hz₁ hz₂ =>
      rw [actAux.map_add, LinearMap.add_apply, LinearMap.add_apply, smul_add, hz₁, hz₂]
  let fromBM_bilin : B →ₗ[A] M →ₗ[A] B' ⊗[A'] M :=
    { toFun := fun b ↦
        { toFun := fun m ↦ actAux (eRing.symm b) m
          map_add' := fun m₁ m₂ ↦ map_add _ m₁ m₂
          map_smul' := fun a m ↦ hact_comm a m (eRing.symm b) }
      map_add' := fun b₁ b₂ ↦ LinearMap.ext fun m ↦ by
        change actAux (eRing.symm (b₁ + b₂)) m =
          actAux (eRing.symm b₁) m + actAux (eRing.symm b₂) m
        rw [map_add, map_add, LinearMap.add_apply]
      map_smul' := fun a b ↦ LinearMap.ext fun m ↦ by
        have he : eRing.symm (a • b) = eRing.symm b * (1 ⊗ₜ[A'] a) := by
          apply eRing.injective
          rw [eRing.apply_symm_apply, map_mul, eRing.apply_symm_apply]
          have h1 : eRing (1 ⊗ₜ[A'] a) = f a := by simp [eRing, μAlg]
          rw [h1, mul_comm]
          rfl
        change actAux (eRing.symm (a • b)) m = a • actAux (eRing.symm b) m
        rw [he, hact_mul]
        exact hact_comm a m (eRing.symm b) }
  let fromBM : B ⊗[A] M →ₗ[B'] B' ⊗[A'] M :=
    { toFun := TensorProduct.lift fromBM_bilin
      map_add' := (TensorProduct.lift fromBM_bilin).map_add
      map_smul' := fun c u ↦ by
        induction u using TensorProduct.inductionOn with
        | tmul b m =>
          rw [TensorProduct.smul_tmul']
          change actAux (eRing.symm (c • b)) m = c • actAux (eRing.symm b) m
          have hc : eRing.symm (c • b) = c • eRing.symm b := by
            apply eRing.injective
            rw [eRing.apply_symm_apply, map_smul, eRing.apply_symm_apply]
          rw [hc, map_smul, LinearMap.smul_apply]
        | add x y hx hy =>
          rw [smul_add, map_add, hx, hy, map_add, smul_add] }
  refine ⟨LinearEquiv.ofLinearMap toBM fromBM ?_ ?_, fun _ _ ↦ rfl⟩
  · refine LinearMap.ext fun u ↦ ?_
    induction u using TensorProduct.inductionOn with
    | tmul b m =>
      change toBM (actAux (eRing.symm b) m) = b ⊗ₜ[A] m
      obtain ⟨z, rfl⟩ := eRing.surjective b
      rw [eRing.symm_apply_apply]
      induction z using TensorProduct.inductionOn with
      | tmul b' a =>
        change (relFrob κ p B b') ⊗ₜ[A] (a • m) = (eRing (b' ⊗ₜ[A'] a)) ⊗ₜ[A] m
        rw [← TensorProduct.smul_tmul]
        have h1 : eRing (b' ⊗ₜ[A'] a) = a • relFrob κ p B b' := by
          change μAlg (b' ⊗ₜ[A'] a) = f a * relFrob κ p B b'
          simp only [μAlg, Algebra.TensorProduct.lift_tmul, AlgHom.coe_mk, Algebra.ofId_apply]
          rw [mul_comm]
          rfl
        rw [h1]
      | add z₁ z₂ hz₁ hz₂ =>
        rw [map_add, map_add, LinearMap.add_apply, map_add, hz₁, hz₂,
          TensorProduct.add_tmul]
    | add x y hx hy => rw [LinearMap.comp_apply, map_add, map_add] at *; simp_all
  · refine LinearMap.ext fun u ↦ ?_
    induction u using TensorProduct.inductionOn with
    | tmul b' m =>
      change actAux (eRing.symm (relFrob κ p B b')) m = b' ⊗ₜ[A'] m
      have h1 : eRing.symm (relFrob κ p B b') = b' ⊗ₜ[A'] (1 : A) := by
        apply eRing.injective
        rw [eRing.apply_symm_apply]
        change relFrob κ p B b' = μAlg (b' ⊗ₜ[A'] 1)
        simp [μAlg]
        rfl
      rw [h1]
      change b' ⊗ₜ[A'] ((1 : A) • m) = b' ⊗ₜ[A'] m
      rw [one_smul]
    | add x y hx hy => rw [LinearMap.comp_apply, map_add, map_add] at *; simp_all

/-- For an étale `κ`-algebra map `f : A →ₐ[κ] B`, the `FrobTwist` base change of `n`-forms
on `A` is naturally isomorphic to `n`-forms on `B`. -/
private lemma exists_etale_frobTwist_forms_equiv {A B : Type u} [CommRing A] [CommRing B]
    [Algebra κ A] [Algebra κ B] (f : A →ₐ[κ] B) (hf : f.toRingHom.Etale) (n : ℕ) :
    let _ : Algebra (FrobTwist κ p A) (FrobTwist κ p B) :=
      (frobTwistMap κ p f).toRingHom.toAlgebra
    ∃ Φ : FrobTwist κ p B ⊗[FrobTwist κ p A] ↥(⋀[A]^n Ω[A⁄κ]) ≃ₗ[
          FrobTwist κ p B] ↥(⋀[B]^n Ω[B⁄κ]),
      ∀ (b' : FrobTwist κ p B) (x : ↥(⋀[A]^n Ω[A⁄κ])),
        Φ (b' ⊗ₜ[FrobTwist κ p A] x) = b' • mapExteriorGraded f n x := by
  intro _
  let A' := FrobTwist κ p A
  let B' := FrobTwist κ p B
  let _ : Algebra A B := f.toRingHom.toAlgebra
  let _ : IsScalarTower κ A B := IsScalarTower.of_algebraMap_eq fun c ↦ (f.commutes c).symm
  have _ : Algebra.Etale A B := (RingHom.etale_algebraMap).mp hf
  let _ : Algebra B' B := (relFrob κ p B).toRingHom.toAlgebra
  let M := ↥(⋀[A]^n Ω[A⁄κ])
  obtain ⟨eBM, heBM⟩ := exists_etale_frobTwist_tensor_equiv κ p f hf n
  let eK : B ⊗[A] Ω[A⁄κ] ≃ₗ[B] Ω[B⁄κ] :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale κ A B
  let eExt : ↥(⋀[B]^n (B ⊗[A] Ω[A⁄κ])) ≃ₗ[B] ↥(⋀[B]^n Ω[B⁄κ]) :=
    { toFun := exteriorPower.map n eK.toLinearMap
      invFun := exteriorPower.map n eK.symm.toLinearMap
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := fun u ↦ by
        rw [← LinearMap.comp_apply, ← exteriorPower.map_comp]
        have h1 : eK.symm.toLinearMap.comp eK.toLinearMap = LinearMap.id :=
          LinearMap.ext eK.left_inv
        rw [h1, exteriorPower.map_id, LinearMap.id_apply]
      right_inv := fun u ↦ by
        rw [← LinearMap.comp_apply, ← exteriorPower.map_comp]
        have h1 : eK.toLinearMap.comp eK.symm.toLinearMap = LinearMap.id :=
          LinearMap.ext eK.right_inv
        rw [h1, exteriorPower.map_id, LinearMap.id_apply] }
  let eExtB : B ⊗[A] M ≃ₗ[B] ↥(⋀[B]^n Ω[B⁄κ]) :=
    (TauCeti.exteriorPower.equivBaseChange B n).symm.trans eExt
  let eExtB' : B ⊗[A] M ≃ₗ[B'] ↥(⋀[B]^n Ω[B⁄κ]) :=
    { toEquiv := eExtB.toEquiv
      map_add' := eExtB.map_add
      map_smul' := fun b' u ↦ by
        change eExtB (relFrob κ p B b' • u) = relFrob κ p B b' • eExtB u
        exact eExtB.map_smul (relFrob κ p B b') u }
  refine ⟨eBM.trans eExtB', fun b' x ↦ ?_⟩
  have hx : x ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A n)) := by
    rw [exteriorPower.ιMulti_span]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨v, rfl⟩
    rw [LinearEquiv.trans_apply, heBM]
    change eExt ((TauCeti.exteriorPower.equivBaseChange B n).symm
        (relFrob κ p B b' ⊗ₜ[A] exteriorPower.ιMulti A n v)) = _
    rw [TauCeti.exteriorPower.equivBaseChange_symm_tmul_ιMulti, map_smul]
    change (relFrob κ p B b') • exteriorPower.map n eK.toLinearMap
        (exteriorPower.ιMulti B n (fun k ↦ (1 : B) ⊗ₜ[A] v k)) =
      b' • mapExteriorGraded f n (exteriorPower.ιMulti A n v)
    rw [exteriorPower.map_apply_ιMulti]
    congr 1
    apply Subtype.ext
    simp only [coe_mapExteriorGraded_apply, exteriorPower.ιMulti_apply_coe,
      ExteriorAlgebra.ιMulti_apply]
    rw [map_list_prod, List.map_ofFn]
    congr 1
    refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
    simp only [List.getElem_ofFn, Function.comp_apply, LinearEquiv.coe_toLinearMap, eK,
      KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul, one_smul, mapExterior_ι]
    exact congrArg (ExteriorAlgebra.ι B)
      (mapSemilinear_eq_kaehlerMap f (v ⟨k, by simpa using hk⟩)).symm
  · simp only [TensorProduct.tmul_zero, map_zero, smul_zero]
  · intro u w _ _ ihu ihw
    rw [TensorProduct.tmul_add, map_add, map_add, smul_add, ihu, ihw]
  · intro a u _ ihu
    have hstep : eBM (b' ⊗ₜ[A'] (a • u)) = f a • eBM (b' ⊗ₜ[A'] u) := by
      rw [heBM, heBM, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul']
      rfl
    rw [LinearEquiv.trans_apply, hstep]
    change eExt ((TauCeti.exteriorPower.equivBaseChange B n).symm
      (f a • eBM (b' ⊗ₜ[A'] u))) = _
    rw [map_smul, map_smul]
    have hmap : mapExteriorGraded f n (a • u) = f a • mapExteriorGraded f n u :=
      Subtype.ext (mapExterior_smul f a u.1)
    have hcomm_smul : b' • (f a • mapExteriorGraded f n u) =
        f a • (b' • mapExteriorGraded f n u) :=
      Subtype.ext (by
        change b'.val ^ p • (f a • (mapExteriorGraded f n u).1) =
          f a • (b'.val ^ p • (mapExteriorGraded f n u).1)
        rw [smul_comm])
    rw [hmap]
    exact (congrArg (f a • ·) ihu).trans hcomm_smul.symm

/-- For an étale `κ`-algebra map `f : A →ₐ[κ] B`, the `FrobTwist` base change of `i`-forms
on `FrobTwist κ p A` is naturally isomorphic to `i`-forms on `FrobTwist κ p B`. -/
private lemma exists_etale_frobTwist_twistForms_equiv {A B : Type u} [CommRing A] [CommRing B]
    [Algebra κ A] [Algebra κ B] (f : A →ₐ[κ] B) (hf : f.toRingHom.Etale) (i : ℕ) :
    let _ : Algebra (FrobTwist κ p A) (FrobTwist κ p B) :=
      (frobTwistMap κ p f).toRingHom.toAlgebra
    ∃ Ψ : FrobTwist κ p B ⊗[FrobTwist κ p A]
          ↥(⋀[FrobTwist κ p A]^i Ω[FrobTwist κ p A⁄κ]) ≃ₗ[FrobTwist κ p B]
            ↥(⋀[FrobTwist κ p B]^i Ω[FrobTwist κ p B⁄κ]),
      ∀ (b' : FrobTwist κ p B) (u : ↥(⋀[FrobTwist κ p A]^i Ω[FrobTwist κ p A⁄κ])),
        Ψ (b' ⊗ₜ[FrobTwist κ p A] u) =
          b' • mapExteriorGraded (frobTwistMap κ p f) i u := by
  intro _
  let A' := FrobTwist κ p A
  let B' := FrobTwist κ p B
  let _ : IsScalarTower κ A' B' :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((frobTwistMap κ p f).commutes c).symm
  have _ : Algebra.Etale A' B' := (RingHom.etale_algebraMap).mp (frobTwistMap_etale κ p f hf)
  let eK' : B' ⊗[A'] Ω[A'⁄κ] ≃ₗ[B'] Ω[B'⁄κ] :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale κ A' B'
  let eExt' : ↥(⋀[B']^i (B' ⊗[A'] Ω[A'⁄κ])) ≃ₗ[B'] ↥(⋀[B']^i Ω[B'⁄κ]) :=
    { toFun := exteriorPower.map i eK'.toLinearMap
      invFun := exteriorPower.map i eK'.symm.toLinearMap
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := fun u ↦ by
        rw [← LinearMap.comp_apply, ← exteriorPower.map_comp]
        have h1 : eK'.symm.toLinearMap.comp eK'.toLinearMap = LinearMap.id :=
          LinearMap.ext eK'.left_inv
        rw [h1, exteriorPower.map_id, LinearMap.id_apply]
      right_inv := fun u ↦ by
        rw [← LinearMap.comp_apply, ← exteriorPower.map_comp]
        have h1 : eK'.toLinearMap.comp eK'.symm.toLinearMap = LinearMap.id :=
          LinearMap.ext eK'.right_inv
        rw [h1, exteriorPower.map_id, LinearMap.id_apply] }
  let Ψ : B' ⊗[A'] ↥(⋀[A']^i Ω[A'⁄κ]) ≃ₗ[B'] ↥(⋀[B']^i Ω[B'⁄κ]) :=
    (TauCeti.exteriorPower.equivBaseChange B' i).symm.trans eExt'
  refine ⟨Ψ, fun b' u ↦ ?_⟩
  have hu : u ∈ Submodule.span A' (Set.range (exteriorPower.ιMulti A' i)) := by
    rw [exteriorPower.ιMulti_span]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨v, rfl⟩
    rw [LinearEquiv.trans_apply, TauCeti.exteriorPower.equivBaseChange_symm_tmul_ιMulti,
      map_smul]
    change b' • exteriorPower.map i eK'.toLinearMap
        (exteriorPower.ιMulti B' i (fun k ↦ (1 : B') ⊗ₜ[A'] v k)) =
      b' • mapExteriorGraded (frobTwistMap κ p f) i (exteriorPower.ιMulti A' i v)
    rw [exteriorPower.map_apply_ιMulti]
    congr 1
    apply Subtype.ext
    simp only [coe_mapExteriorGraded_apply, exteriorPower.ιMulti_apply_coe,
      ExteriorAlgebra.ιMulti_apply]
    rw [map_list_prod, List.map_ofFn]
    congr 1
    refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
    simp only [List.getElem_ofFn, Function.comp_apply, LinearEquiv.coe_toLinearMap, eK',
      KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul, one_smul, mapExterior_ι]
    exact congrArg (ExteriorAlgebra.ι B')
      (mapSemilinear_eq_kaehlerMap (frobTwistMap κ p f) (v ⟨k, by simpa using hk⟩)).symm
  · simp only [TensorProduct.tmul_zero, map_zero, smul_zero]
  · intro x y _ _ ihx ihy
    rw [TensorProduct.tmul_add, map_add, map_add, smul_add, ihx, ihy]
  · intro a' x _ ihx
    have hmap : mapExteriorGraded (frobTwistMap κ p f) i (a' • x) =
        frobTwistMap κ p f a' • mapExteriorGraded (frobTwistMap κ p f) i x :=
      Subtype.ext (mapExterior_smul (frobTwistMap κ p f) a' x.1)
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, ← smul_eq_mul,
      ← TensorProduct.smul_tmul', map_smul, ihx, hmap, smul_smul, smul_smul, mul_comm]
    rfl

/-- The de Rham differential `d : ⋀^n Ω[R⁄κ] → ⋀^(n+1) Ω[R⁄κ]` as a `FrobTwist κ p R`-linear
map. -/
private def deRhamDiffFrobTwist {R : Type u} [CommRing R] [Algebra κ R] (n : ℕ) :
    ↥(⋀[R]^n Ω[R⁄κ]) →ₗ[FrobTwist κ p R] ↥(⋀[R]^(n + 1) Ω[R⁄κ]) where
  toFun := deRhamGradedDiff κ R n
  map_add' := map_add _
  map_smul' := fun r' x ↦ deRhamGradedDiff_frobTwist_smul (B := R) n r' x

private lemma deRhamDiffFrobTwist_comp {R : Type u} [CommRing R] [Algebra κ R] (n : ℕ) :
    (deRhamDiffFrobTwist κ p (R := R) (n + 1)).comp (deRhamDiffFrobTwist κ p (R := R) n) = 0 :=
  LinearMap.ext fun x ↦ Subtype.ext (deRhamDiff_deRhamDiff x.1)

private lemma etale_frobTwist_forms_diff_comm {A B : Type u} [CommRing A] [CommRing B]
    [Algebra κ A] [Algebra κ B] (f : A →ₐ[κ] B) (n : ℕ)
    (Φ₀ :
      let _ : Algebra (FrobTwist κ p A) (FrobTwist κ p B) :=
        (frobTwistMap κ p f).toRingHom.toAlgebra
      FrobTwist κ p B ⊗[FrobTwist κ p A] ↥(⋀[A]^n Ω[A⁄κ]) ≃ₗ[FrobTwist κ p B]
        ↥(⋀[B]^n Ω[B⁄κ]))
    (Φ₁ :
      let _ : Algebra (FrobTwist κ p A) (FrobTwist κ p B) :=
        (frobTwistMap κ p f).toRingHom.toAlgebra
      FrobTwist κ p B ⊗[FrobTwist κ p A] ↥(⋀[A]^(n + 1) Ω[A⁄κ]) ≃ₗ[FrobTwist κ p B]
        ↥(⋀[B]^(n + 1) Ω[B⁄κ]))
    (hΦ₀ :
      let _ : Algebra (FrobTwist κ p A) (FrobTwist κ p B) :=
        (frobTwistMap κ p f).toRingHom.toAlgebra
      ∀ (b' : FrobTwist κ p B) (x : ↥(⋀[A]^n Ω[A⁄κ])),
        Φ₀ (b' ⊗ₜ[FrobTwist κ p A] x) = b' • mapExteriorGraded f n x)
    (hΦ₁ :
      let _ : Algebra (FrobTwist κ p A) (FrobTwist κ p B) :=
        (frobTwistMap κ p f).toRingHom.toAlgebra
      ∀ (b' : FrobTwist κ p B) (x : ↥(⋀[A]^(n + 1) Ω[A⁄κ])),
        Φ₁ (b' ⊗ₜ[FrobTwist κ p A] x) = b' • mapExteriorGraded f (n + 1) x) :
    let _ : Algebra (FrobTwist κ p A) (FrobTwist κ p B) :=
      (frobTwistMap κ p f).toRingHom.toAlgebra
    ∀ x : FrobTwist κ p B ⊗[FrobTwist κ p A] ↥(⋀[A]^n Ω[A⁄κ]),
      Φ₁ ((deRhamDiffFrobTwist κ p (R := A) n).baseChange (FrobTwist κ p B) x) =
        deRhamDiffFrobTwist κ p (R := B) n (Φ₀ x) := by
  intro _ x
  induction x using TensorProduct.inductionOn with
  | tmul b' u =>
    rw [LinearMap.baseChange_tmul, hΦ₀, hΦ₁]
    change b' • mapExteriorGraded f (n + 1) (deRhamGradedDiff κ A n u) =
      deRhamGradedDiff κ B n (b' • mapExteriorGraded f n u)
    rw [deRhamGradedDiff_frobTwist_smul (B := B) n b', mapExteriorGraded_deRhamGradedDiff]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- `FrobTwist κ p R`-linear identification of `DeRhamCohomology κ R 0` with `ker d₀`. -/
private lemma exists_deRhamCohomologyZeroEquiv {R : Type u} [CommRing R] [Algebra κ R] :
    ∃ q : DeRhamCohomology κ R 0 ≃ₗ[FrobTwist κ p R]
        LinearMap.ker (deRhamDiffFrobTwist κ p (R := R) 0),
      (∀ z : deRhamCocycle κ R 0,
        q (deRhamCohomologyMk κ R 0 z) = ⟨z.1, z.2⟩) ∧
      (∀ w : LinearMap.ker (deRhamDiffFrobTwist κ p (R := R) 0),
        q.symm w = deRhamCohomologyMk κ R 0 ⟨w.1, w.2⟩) := by
  let q : DeRhamCohomology κ R 0 ≃ₗ[FrobTwist κ p R]
      LinearMap.ker (deRhamDiffFrobTwist κ p (R := R) 0) :=
    { toFun := fun c ↦ Quotient.liftOn' c
        (fun z ↦ (⟨z.1, z.2⟩ : LinearMap.ker (deRhamDiffFrobTwist κ p (R := R) 0)))
        (fun z₁ z₂ h ↦ by
          have hsub : z₁ - z₂ ∈
              (deRhamCoboundary κ R 0).comap (deRhamCocycle κ R 0).subtype :=
            (Submodule.quotientRel_def _).mp h
          have h0 : z₁ - z₂ = 0 := by
            simpa [Submodule.mem_comap, deRhamCoboundary_zero] using hsub
          have heq : z₁ = z₂ := sub_eq_zero.mp h0
          have hval : z₁.1 = z₂.1 := congrArg Subtype.val heq
          exact Subtype.ext hval)
      invFun := fun z ↦ deRhamCohomologyMk κ R 0 ⟨z.1, z.2⟩
      map_add' := fun q₁ q₂ ↦ Quotient.inductionOn₂' q₁ q₂ fun _ _ ↦ rfl
      map_smul' := fun _ c ↦ Quotient.inductionOn' c fun _ ↦ rfl
      left_inv := fun c ↦ Quotient.inductionOn' c fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact ⟨q, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `FrobTwist κ p R`-linear identification of `DeRhamCohomology κ R (m + 1)` with
`ker d_{m+1} ⧸ range toCyc`. -/
private lemma exists_deRhamCohomologySuccEquiv {R : Type u} [CommRing R] [Algebra κ R] (m : ℕ) :
    ∃ q : DeRhamCohomology κ R (m + 1) ≃ₗ[FrobTwist κ p R]
        (LinearMap.ker (deRhamDiffFrobTwist κ p (R := R) (m + 1)) ⧸
          LinearMap.range ((deRhamDiffFrobTwist κ p (R := R) m).codRestrict
            (LinearMap.ker (deRhamDiffFrobTwist κ p (R := R) (m + 1)))
            fun x ↦ LinearMap.congr_fun (deRhamDiffFrobTwist_comp κ p (R := R) m) x)),
      (∀ z : deRhamCocycle κ R (m + 1),
        q (deRhamCohomologyMk κ R (m + 1) z) =
          Submodule.Quotient.mk
            (⟨z.1, z.2⟩ : LinearMap.ker (deRhamDiffFrobTwist κ p (R := R) (m + 1)))) ∧
      (∀ w : LinearMap.ker (deRhamDiffFrobTwist κ p (R := R) (m + 1)),
        q.symm (Submodule.Quotient.mk w) = deRhamCohomologyMk κ R (m + 1) ⟨w.1, w.2⟩) := by
  let d0 := deRhamDiffFrobTwist κ p (R := R) m
  let d1 := deRhamDiffFrobTwist κ p (R := R) (m + 1)
  let toCyc : ↥(⋀[R]^m Ω[R⁄κ]) →ₗ[FrobTwist κ p R] LinearMap.ker d1 :=
    d0.codRestrict (LinearMap.ker d1) fun x ↦
      LinearMap.congr_fun (deRhamDiffFrobTwist_comp κ p (R := R) m) x
  let q : DeRhamCohomology κ R (m + 1) ≃ₗ[FrobTwist κ p R]
      (LinearMap.ker d1 ⧸ LinearMap.range toCyc) :=
    { toFun := fun c ↦ Quotient.liftOn' c
        (fun z ↦ Submodule.Quotient.mk (⟨z.1, z.2⟩ : LinearMap.ker d1))
        (fun z₁ z₂ h ↦ by
          rw [Submodule.Quotient.eq]
          have hsub : z₁ - z₂ ∈
              (deRhamCoboundary κ R (m + 1)).comap (deRhamCocycle κ R (m + 1)).subtype :=
            (Submodule.quotientRel_def _).mp h
          obtain ⟨y, hy⟩ : ∃ y, deRhamGradedDiff κ R m y = (z₁ - z₂).1 := hsub
          exact ⟨y, Subtype.ext hy⟩)
      invFun := fun c ↦ Quotient.liftOn' c
        (fun z ↦ deRhamCohomologyMk κ R (m + 1) ⟨z.1, z.2⟩)
        (fun z₁ z₂ h ↦ by
          have hsub : z₁ - z₂ ∈ LinearMap.range toCyc := (Submodule.quotientRel_def _).mp h
          obtain ⟨y, hy⟩ := hsub
          apply sub_eq_zero.mp
          rw [← map_sub, deRhamCohomologyMk_eq_zero_iff]
          exact ⟨y, congrArg Subtype.val hy⟩)
      map_add' := fun q₁ q₂ ↦ Quotient.inductionOn₂' q₁ q₂ fun _ _ ↦ rfl
      map_smul' := fun _ c ↦ Quotient.inductionOn' c fun _ ↦ rfl
      left_inv := fun c ↦ Quotient.inductionOn' c fun _ ↦ rfl
      right_inv := fun c ↦ Quotient.inductionOn' c fun _ ↦ rfl }
  exact ⟨q, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Degree-`0` case of `exists_etale_frobTwist_deRhamCohomology_equiv`. -/
private lemma exists_etale_frobTwist_deRhamCohomology_zero {A B : Type u} [CommRing A]
    [CommRing B] [Algebra κ A] [Algebra κ B] (f : A →ₐ[κ] B) (hf : f.toRingHom.Etale) :
    let _ : Algebra (FrobTwist κ p A) (FrobTwist κ p B) :=
      (frobTwistMap κ p f).toRingHom.toAlgebra
    ∃ Θ : FrobTwist κ p B ⊗[FrobTwist κ p A] DeRhamCohomology κ A 0 ≃ₗ[FrobTwist κ p B]
        DeRhamCohomology κ B 0,
      ∀ (b' : FrobTwist κ p B) (q : DeRhamCohomology κ A 0),
        Θ (b' ⊗ₜ[FrobTwist κ p A] q) = b' • mapDeRhamCohomology f 0 q := by
  intro _
  let _ : IsScalarTower κ (FrobTwist κ p A) (FrobTwist κ p B) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((frobTwistMap κ p f).commutes c).symm
  have _ : Algebra.Etale (FrobTwist κ p A) (FrobTwist κ p B) :=
    (RingHom.etale_algebraMap).mp (frobTwistMap_etale κ p f hf)
  have _ : Module.Flat (FrobTwist κ p A) (FrobTwist κ p B) :=
    Algebra.Smooth.flat (FrobTwist κ p A) (FrobTwist κ p B)
  obtain ⟨Φ₀, hΦ₀⟩ := exists_etale_frobTwist_forms_equiv κ p f hf 0
  obtain ⟨Φ₁, hΦ₁⟩ := exists_etale_frobTwist_forms_equiv κ p f hf 1
  have hΦ_diff0 := etale_frobTwist_forms_diff_comm κ p f 0 Φ₀ Φ₁ hΦ₀ hΦ₁
  obtain ⟨eKer, heKer⟩ := exists_flatBaseChangeKerEquiv
    (deRhamDiffFrobTwist κ p (R := A) 0) (deRhamDiffFrobTwist κ p (R := B) 0) Φ₀ Φ₁ hΦ_diff0
  obtain ⟨qA, hqA_mk, _⟩ := exists_deRhamCohomologyZeroEquiv κ p (R := A)
  obtain ⟨qB, _, hqB_symm⟩ := exists_deRhamCohomologyZeroEquiv κ p (R := B)
  refine ⟨(LinearEquiv.baseChange (FrobTwist κ p A) (FrobTwist κ p B) _ _ qA).trans
    (eKer.trans qB.symm), fun b' q ↦ ?_⟩
  obtain ⟨z, rfl⟩ := deRhamCohomologyMk_surjective (R := κ) (S := A) 0 q
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    hqA_mk, hqB_symm, mapDeRhamCohomology_mk]
  refine Eq.trans ?_ (frobTwist_smul_deRhamCohomologyMk b' (mapDeRhamCocycle f 0 z)).symm
  apply congrArg (deRhamCohomologyMk κ B 0)
  apply Subtype.ext
  have hk := heKer (b' ⊗ₜ[FrobTwist κ p A] ⟨z.1, z.2⟩)
  rw [LinearMap.baseChange_tmul] at hk
  exact hk.trans (hΦ₀ b' z.1)

/-- Degree-`m + 1` case of `exists_etale_frobTwist_deRhamCohomology_equiv`. -/
private lemma exists_etale_frobTwist_deRhamCohomology_succ {A B : Type u} [CommRing A]
    [CommRing B] [Algebra κ A] [Algebra κ B] (f : A →ₐ[κ] B)
    (hf : f.toRingHom.Etale) (m : ℕ) :
    let _ : Algebra (FrobTwist κ p A) (FrobTwist κ p B) :=
      (frobTwistMap κ p f).toRingHom.toAlgebra
    ∃ Θ : FrobTwist κ p B ⊗[FrobTwist κ p A] DeRhamCohomology κ A (m + 1) ≃ₗ[
          FrobTwist κ p B] DeRhamCohomology κ B (m + 1),
      ∀ (b' : FrobTwist κ p B) (q : DeRhamCohomology κ A (m + 1)),
        Θ (b' ⊗ₜ[FrobTwist κ p A] q) = b' • mapDeRhamCohomology f (m + 1) q := by
  intro _
  let _ : IsScalarTower κ (FrobTwist κ p A) (FrobTwist κ p B) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((frobTwistMap κ p f).commutes c).symm
  have _ : Algebra.Etale (FrobTwist κ p A) (FrobTwist κ p B) :=
    (RingHom.etale_algebraMap).mp (frobTwistMap_etale κ p f hf)
  have _ : Module.Flat (FrobTwist κ p A) (FrobTwist κ p B) :=
    Algebra.Smooth.flat (FrobTwist κ p A) (FrobTwist κ p B)
  obtain ⟨Φ₀, hΦ₀⟩ := exists_etale_frobTwist_forms_equiv κ p f hf m
  obtain ⟨Φ₁, hΦ₁⟩ := exists_etale_frobTwist_forms_equiv κ p f hf (m + 1)
  obtain ⟨Φ₂, hΦ₂⟩ := exists_etale_frobTwist_forms_equiv κ p f hf (m + 2)
  have hΦ_diff0 := etale_frobTwist_forms_diff_comm κ p f m Φ₀ Φ₁ hΦ₀ hΦ₁
  have hΦ_diff1 := etale_frobTwist_forms_diff_comm κ p f (m + 1) Φ₁ Φ₂ hΦ₁ hΦ₂
  obtain ⟨eH, heH_tmul⟩ := exists_flatBaseChangeHomologyEquiv
    (deRhamDiffFrobTwist κ p (R := A) m) (deRhamDiffFrobTwist κ p (R := A) (m + 1))
    (deRhamDiffFrobTwist_comp κ p (R := A) m)
    (deRhamDiffFrobTwist κ p (R := B) m) (deRhamDiffFrobTwist κ p (R := B) (m + 1))
    (deRhamDiffFrobTwist_comp κ p (R := B) m)
    Φ₀ Φ₁ Φ₂ hΦ_diff0 hΦ_diff1
  obtain ⟨qA, hqA_mk, _⟩ := exists_deRhamCohomologySuccEquiv κ p (R := A) m
  obtain ⟨qB, _, hqB_symm⟩ := exists_deRhamCohomologySuccEquiv κ p (R := B) m
  refine ⟨(LinearEquiv.baseChange (FrobTwist κ p A) (FrobTwist κ p B) _ _ qA).trans
    (eH.trans qB.symm), fun b' q ↦ ?_⟩
  obtain ⟨z, rfl⟩ := deRhamCohomologyMk_surjective (R := κ) (S := A) (m + 1) q
  have hker : Φ₁ (b' ⊗ₜ[FrobTwist κ p A] z.1) ∈
      LinearMap.ker (deRhamDiffFrobTwist κ p (R := B) (m + 1)) := by
    rw [LinearMap.mem_ker, ← hΦ_diff1, LinearMap.baseChange_tmul]
    have hz0 : deRhamDiffFrobTwist κ p (R := A) (m + 1) z.1 = 0 := z.2
    rw [hz0, TensorProduct.tmul_zero, map_zero]
  have h1 :
      ((LinearEquiv.baseChange (FrobTwist κ p A) (FrobTwist κ p B) _ _ qA).trans
        (eH.trans qB.symm)) (b' ⊗ₜ[FrobTwist κ p A] deRhamCohomologyMk κ A (m + 1) z) =
      qB.symm (eH (b' ⊗ₜ[FrobTwist κ p A] qA (deRhamCohomologyMk κ A (m + 1) z))) := rfl
  have h2 := congrArg (fun x ↦ qB.symm (eH (b' ⊗ₜ[FrobTwist κ p A] x))) (hqA_mk z)
  have h3 := congrArg qB.symm (heH_tmul b' ⟨z.1, z.2⟩)
  have h4 := hqB_symm ⟨Φ₁ (b' ⊗ₜ[FrobTwist κ p A] z.1), hker⟩
  have h5 : deRhamCohomologyMk κ B (m + 1) ⟨Φ₁ (b' ⊗ₜ[FrobTwist κ p A] z.1), hker⟩ =
      deRhamCohomologyMk κ B (m + 1) (b' • mapDeRhamCocycle f (m + 1) z) :=
    congrArg (deRhamCohomologyMk κ B (m + 1)) (Subtype.ext (hΦ₁ b' z.1))
  have h6 : deRhamCohomologyMk κ B (m + 1) (b' • mapDeRhamCocycle f (m + 1) z) =
      b' • mapDeRhamCohomology f (m + 1) (deRhamCohomologyMk κ A (m + 1) z) :=
    (frobTwist_smul_deRhamCohomologyMk b' (mapDeRhamCocycle f (m + 1) z)).symm
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))

/-- For an étale `κ`-algebra map `f : A →ₐ[κ] B`, the `FrobTwist` base change of de Rham
cohomology of `A` is naturally isomorphic to de Rham cohomology of `B`. -/
private lemma exists_etale_frobTwist_deRhamCohomology_equiv {A B : Type u} [CommRing A]
    [CommRing B] [Algebra κ A] [Algebra κ B] (f : A →ₐ[κ] B)
    (hf : f.toRingHom.Etale) (i : ℕ) :
    let _ : Algebra (FrobTwist κ p A) (FrobTwist κ p B) :=
      (frobTwistMap κ p f).toRingHom.toAlgebra
    ∃ Θ : FrobTwist κ p B ⊗[FrobTwist κ p A] DeRhamCohomology κ A i ≃ₗ[FrobTwist κ p B]
        DeRhamCohomology κ B i,
      ∀ (b' : FrobTwist κ p B) (q : DeRhamCohomology κ A i),
        Θ (b' ⊗ₜ[FrobTwist κ p A] q) = b' • mapDeRhamCohomology f i q := by
  cases i with
  | zero => exact exists_etale_frobTwist_deRhamCohomology_zero κ p f hf
  | succ m => exact exists_etale_frobTwist_deRhamCohomology_succ κ p f hf m

/-- For an étale `κ`-algebra homomorphism `f : A →ₐ[κ] B`, the inverse Cartier map commutes
with base change along `frobTwistMap κ p f : FrobTwist κ p A →ₐ[κ] FrobTwist κ p B`.
Specifically, there exist `FrobTwist κ p B`-linear equivalences `Ψ` and `Θ` intertwining
`(invCartier κ p A i).baseChange (FrobTwist κ p B)` with `invCartier κ p B i`. -/
theorem invCartier_baseChange_comm_of_etale {A B : Type u} [CommRing A] [CommRing B]
    [Algebra κ A] [Algebra κ B] (f : A →ₐ[κ] B) (hf : f.toRingHom.Etale) (i : ℕ) :
    let _ : Algebra (FrobTwist κ p A) (FrobTwist κ p B) :=
      (frobTwistMap κ p f).toRingHom.toAlgebra
    ∃ (Ψ : FrobTwist κ p B ⊗[FrobTwist κ p A]
          ↥(⋀[FrobTwist κ p A]^i Ω[FrobTwist κ p A⁄κ]) ≃ₗ[FrobTwist κ p B]
            ↥(⋀[FrobTwist κ p B]^i Ω[FrobTwist κ p B⁄κ]))
      (Θ : FrobTwist κ p B ⊗[FrobTwist κ p A] DeRhamCohomology κ A i ≃ₗ[FrobTwist κ p B]
          DeRhamCohomology κ B i),
      ∀ x, Θ ((invCartier κ p A i).baseChange (FrobTwist κ p B) x) =
        invCartier κ p B i (Ψ x) := by
  intro _
  obtain ⟨Ψ, hΨ_tmul⟩ := exists_etale_frobTwist_twistForms_equiv κ p f hf i
  obtain ⟨Θ, hΘ_tmul⟩ := exists_etale_frobTwist_deRhamCohomology_equiv κ p f hf i
  refine ⟨Ψ, Θ, fun x ↦ ?_⟩
  induction x using TensorProduct.inductionOn with
  | tmul b' u =>
    rw [LinearMap.baseChange_tmul, hΘ_tmul, hΨ_tmul, map_smul, invCartier_naturality]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- Bijectivity of `invCartier` ascends along étale homomorphisms. -/
theorem bijective_invCartier_of_etale {A B : Type u} [CommRing A] [CommRing B]
    [Algebra κ A] [Algebra κ B] (f : A →ₐ[κ] B) (hf : f.toRingHom.Etale) (i : ℕ)
    (hA : Function.Bijective (invCartier κ p A i)) :
    Function.Bijective (invCartier κ p B i) := by
  let _ : Algebra (FrobTwist κ p A) (FrobTwist κ p B) :=
    (frobTwistMap κ p f).toRingHom.toAlgebra
  obtain ⟨Ψ, Θ, hcomm⟩ := invCartier_baseChange_comm_of_etale κ p f hf i
  let eA := LinearEquiv.ofBijective (invCartier κ p A i) hA
  have hbc : Function.Bijective ((invCartier κ p A i).baseChange (FrobTwist κ p B)) :=
    (LinearEquiv.baseChange (FrobTwist κ p A) (FrobTwist κ p B) _ _ eA).bijective
  have hcomp :
      Function.Bijective (Θ.toEquiv ∘ (invCartier κ p A i).baseChange (FrobTwist κ p B)) :=
    Θ.bijective.comp hbc
  have heq : (invCartier κ p B i : _ → _) =
      (Θ.toEquiv ∘ (invCartier κ p A i).baseChange (FrobTwist κ p B)) ∘ Ψ.symm.toEquiv := by
    ext y
    simp only [Function.comp_apply, LinearEquiv.coe_toEquiv]
    rw [hcomm, Ψ.apply_symm_apply]
  rw [heq]
  exact hcomp.comp Ψ.symm.bijective

/-- If `invCartier` is bijective on `B` and `f : A →ₐ[κ] B` is étale, then the base change of
`invCartier κ p A i` to `FrobTwist κ p B` is bijective. -/
theorem bijective_invCartier_baseChange_of_etale {A B : Type u} [CommRing A] [CommRing B]
    [Algebra κ A] [Algebra κ B] (f : A →ₐ[κ] B) (hf : f.toRingHom.Etale) (i : ℕ)
    (hB : Function.Bijective (invCartier κ p B i)) :
    let _ : Algebra (FrobTwist κ p A) (FrobTwist κ p B) :=
      (frobTwistMap κ p f).toRingHom.toAlgebra
    Function.Bijective ((invCartier κ p A i).baseChange (FrobTwist κ p B)) := by
  intro _
  obtain ⟨Ψ, Θ, hcomm⟩ := invCartier_baseChange_comm_of_etale κ p f hf i
  have heq : ((invCartier κ p A i).baseChange (FrobTwist κ p B) : _ → _) =
      Θ.symm.toEquiv ∘ (invCartier κ p B i) ∘ Ψ.toEquiv := by
    ext x
    simp only [Function.comp_apply, LinearEquiv.coe_toEquiv]
    rw [← hcomm, Θ.symm_apply_apply]
  rw [heq]
  exact Θ.symm.bijective.comp (hB.comp Ψ.bijective)

end EtaleBaseChange

/-! ### 2. Cartier isomorphism for smooth algebras -/

section Smooth

variable (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] [PerfectRing κ p]

private lemma isLocalization_frobTwist_away {B : Type u} [CommRing B] [Algebra κ B] (r : B) :
    let _ : Algebra (FrobTwist κ p B) (FrobTwist κ p (Localization.Away r)) :=
      (frobTwistMap κ p (IsScalarTower.toAlgHom κ B (Localization.Away r))).toRingHom.toAlgebra
    IsLocalization.Away (⟨r⟩ : FrobTwist κ p B) (FrobTwist κ p (Localization.Away r)) := by
  intro _
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, n, rfl⟩
    have hu : IsUnit (algebraMap B (Localization.Away r) (r ^ n)) :=
      IsLocalization.map_units (Localization.Away r)
        (⟨r ^ n, n, rfl⟩ : Submonoid.powers r)
    obtain ⟨u, hu'⟩ := hu
    exact ⟨Units.map
        (FrobTwist.toRingEquiv κ p (Localization.Away r)).symm.toRingHom.toMonoidHom u,
      FrobTwist.ext hu'⟩
  · intro y
    obtain ⟨⟨b, ⟨s, n, rfl⟩⟩, hEq⟩ := IsLocalization.surj (Submonoid.powers r) y.val
    refine ⟨(⟨b⟩, ⟨⟨r ^ n⟩, n, rfl⟩), FrobTwist.ext hEq⟩
  · intro x₁ x₂ hEq
    have hval : algebraMap B (Localization.Away r) x₁.val =
        algebraMap B (Localization.Away r) x₂.val := congrArg FrobTwist.val hEq
    obtain ⟨⟨s, n, rfl⟩, hmul⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers r)
      (Localization.Away r)).mp hval
    exact ⟨⟨⟨r ^ n⟩, n, rfl⟩, FrobTwist.ext hmul⟩

/-- **Cartier isomorphism for smooth algebras**: over a perfect field `κ` of prime characteristic
`p`, the inverse Cartier homomorphism `invCartier κ p B i` is bijective for every smooth
`κ`-algebra `B` and every degree `i : ℕ`. -/
theorem bijective_invCartier_of_smooth (B : Type u) [CommRing B] [Algebra κ B]
    [Algebra.Smooth κ B] (i : ℕ) :
    Function.Bijective (invCartier κ p B i) := by
  obtain ⟨s, hs, hstd⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth κ B
  let eB := FrobTwist.toRingEquiv κ p B
  let s' : Set (FrobTwist κ p B) := eB.symm '' s
  have hs' : Ideal.span s' = ⊤ := by
    have hmap : Ideal.map eB.symm.toRingHom (Ideal.span s) = Ideal.span s' :=
      Ideal.map_span eB.symm.toRingHom s
    rw [← hmap, hs, Ideal.map_top]
  let locRing : s' → Type u := fun r' ↦ FrobTwist κ p (Localization.Away r'.1.val)
  let _ (r' : s') : CommRing (locRing r') := inferInstance
  let _ (r' : s') : Algebra (FrobTwist κ p B) (locRing r') :=
    (frobTwistMap κ p
      (IsScalarTower.toAlgHom κ B (Localization.Away r'.1.val))).toRingHom.toAlgebra
  have _ (r' : s') : IsLocalization.Away r'.1 (locRing r') :=
    isLocalization_frobTwist_away κ p r'.1.val
  let M := ↥(⋀[FrobTwist κ p B]^i Ω[FrobTwist κ p B⁄κ])
  let N := DeRhamCohomology κ B i
  let fM (r' : s') : M →ₗ[FrobTwist κ p B] locRing r' ⊗[FrobTwist κ p B] M :=
    TensorProduct.mk (FrobTwist κ p B) (locRing r') M 1
  let fN (r' : s') : N →ₗ[FrobTwist κ p B] locRing r' ⊗[FrobTwist κ p B] N :=
    TensorProduct.mk (FrobTwist κ p B) (locRing r') N 1
  have _ (r' : s') : IsLocalizedModule.Away r'.1 (fM r') := inferInstance
  have _ (r' : s') : IsLocalizedModule.Away r'.1 (fN r') := inferInstance
  refine bijective_of_isLocalized_span s' hs'
    (fun r' ↦ locRing r' ⊗[FrobTwist κ p B] M) fM
    (fun r' ↦ locRing r' ⊗[FrobTwist κ p B] N) fN
    (invCartier κ p B i) fun r' ↦ ?_
  have hr : r'.1.val ∈ s := by
    obtain ⟨a, ha, hEq⟩ := r'.2
    have hv : a = r'.1.val := congrArg FrobTwist.val hEq
    exact hv ▸ ha
  have hstd_r : Algebra.IsStandardSmooth κ (Localization.Away r'.1.val) := hstd r'.1.val hr
  have hstd_rh : (algebraMap κ (Localization.Away r'.1.val)).IsStandardSmooth :=
    RingHom.isStandardSmooth_algebraMap.mpr hstd_r
  obtain ⟨d, g, hg_comp, hg_et⟩ := RingHom.IsStandardSmooth.exists_etale_mvPolynomial hstd_rh
  let gAlg : MvPolynomial (Fin d) κ →ₐ[κ] Localization.Away r'.1.val :=
    { toRingHom := g
      commutes' := fun c ↦ RingHom.congr_fun hg_comp c }
  have hBr : Function.Bijective (invCartier κ p (Localization.Away r'.1.val) i) :=
    bijective_invCartier_of_etale κ p gAlg hg_et i (bijective_invCartier_mvPolynomial κ p d i)
  have het_loc : (IsScalarTower.toAlgHom κ B (Localization.Away r'.1.val)).toRingHom.Etale := by
    have _ : Algebra.Etale B (Localization.Away r'.1.val) :=
      Algebra.Etale.of_isLocalizationAway r'.1.val
    exact RingHom.etale_algebraMap.mpr inferInstance
  have hbc : Function.Bijective ((invCartier κ p B i).baseChange (locRing r')) :=
    bijective_invCartier_baseChange_of_etale κ p
      (IsScalarTower.toAlgHom κ B (Localization.Away r'.1.val)) het_loc i hBr
  have hmap_eq : IsLocalizedModule.map (Submonoid.powers r'.1) (fM r') (fN r')
      (invCartier κ p B i) =
      ((invCartier κ p B i).baseChange (locRing r')).restrictScalars (FrobTwist κ p B) := by
    refine IsLocalizedModule.linearMap_ext (Submonoid.powers r'.1) (fM r') (fN r') ?_
    refine LinearMap.ext fun m ↦ ?_
    dsimp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, fM, fN]
    rw [IsLocalizedModule.map_apply, TensorProduct.mk_apply, TensorProduct.mk_apply,
      LinearMap.baseChange_tmul]
  rw [hmap_eq]
  exact hbc

/-- The inverse Cartier `FrobTwist κ p B`-linear equivalence for a smooth `κ`-algebra `B`. -/
def invCartierEquiv (B : Type u) [CommRing B] [Algebra κ B] [Algebra.Smooth κ B] (i : ℕ) :
    ↥(⋀[FrobTwist κ p B]^i Ω[FrobTwist κ p B⁄κ]) ≃ₗ[FrobTwist κ p B]
      DeRhamCohomology κ B i :=
  LinearEquiv.ofBijective (invCartier κ p B i) (bijective_invCartier_of_smooth κ p B i)

/-- Evaluating `invCartierEquiv κ p B i` agrees with `invCartier κ p B i`. -/
@[simp]
lemma invCartierEquiv_apply (B : Type u) [CommRing B] [Algebra κ B] [Algebra.Smooth κ B] (i : ℕ)
    (x : ↥(⋀[FrobTwist κ p B]^i Ω[FrobTwist κ p B⁄κ])) :
    invCartierEquiv κ p B i x = invCartier κ p B i x := rfl

end Smooth

/-! ### 3. Quasi-isomorphism bridge for `CochainComplex (ModuleCat κ) ℕ` -/

section QuasiIsoBridge

private lemma sc_next_eq (n : ℕ) : (ComplexShape.up ℕ).next n = n + 1 :=
  (ComplexShape.up ℕ).next_eq' (rfl : n + 1 = n + 1)

private lemma sc_prev_succ_eq (m : ℕ) : (ComplexShape.up ℕ).prev (m + 1) = m :=
  (ComplexShape.up ℕ).prev_eq' (rfl : m + 1 = m + 1)

private lemma d_comp_XIsoOfEq_hom {R : Type u} [CommRing R]
    (C : CochainComplex (ModuleCat.{u} R) ℕ) {i k j : ℕ} (hk : k = j) :
    C.d i k ≫ (C.XIsoOfEq hk).hom = C.d i j := by
  subst hk
  simp

private lemma XIsoOfEq_hom_comp_d {R : Type u} [CommRing R]
    (C : CochainComplex (ModuleCat.{u} R) ℕ) {i k j : ℕ} (hk : i = k) :
    (C.XIsoOfEq hk).hom ≫ C.d k j = C.d i j := by
  subst hk
  simp

/-- General criterion for a morphism `φ : K ⟶ L` in `CochainComplex (ModuleCat R) ℕ`, where `K`
has zero differentials, to be a quasi-isomorphism: it suffices that in every degree `i`, the
induced `R`-linear map `K.X i →ₗ[R] ker(L.d i (i + 1)) ⧸ range(toCycles)` is bijective. -/
theorem quasiIso_of_zero_d_of_bijective_induced {R : Type u} [CommRing R]
    {K L : CochainComplex (ModuleCat.{u} R) ℕ} (φ : K ⟶ L)
    (hK : ∀ i j, K.d i j = 0)
    (hbij : ∀ i : ℕ,
      let S₂ := L.sc i
      let ind : K.X i →ₗ[R] S₂.moduleCatLeftHomologyData.H :=
        S₂.moduleCatLeftHomologyData.π.hom.comp
          ((φ.f i).hom.codRestrict (LinearMap.ker S₂.g.hom) fun x ↦ by
            rw [LinearMap.mem_ker]
            have hcomm := congrArg (fun g ↦ g.hom x)
              (φ.comm i ((ComplexShape.up ℕ).next i))
            rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
              LinearMap.comp_apply, hK, ModuleCat.hom_zero, LinearMap.zero_apply,
              map_zero] at hcomm
            exact hcomm)
      Function.Bijective ind) :
    QuasiIso φ := by
  rw [_root_.quasiIso_iff]
  intro i
  rw [_root_.quasiIsoAt_iff]
  let ψ :=
    (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) i).map φ
  have hf₁ : (K.sc i).f = 0 := hK _ _
  have hg₁ : (K.sc i).g = 0 := hK _ _
  let h₁ := ShortComplex.LeftHomologyData.ofZeros (K.sc i) hf₁ hg₁
  let h₂ := (L.sc i).moduleCatLeftHomologyData
  let φK_lin : K.X i →ₗ[R] LinearMap.ker (L.sc i).g.hom :=
    (φ.f i).hom.codRestrict (LinearMap.ker (L.sc i).g.hom) fun x ↦ by
      rw [LinearMap.mem_ker]
      have hcomm := congrArg (fun g ↦ g.hom x)
        (φ.comm i ((ComplexShape.up ℕ).next i))
      rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
        LinearMap.comp_apply, hK, ModuleCat.hom_zero, LinearMap.zero_apply,
        map_zero] at hcomm
      exact hcomm
  let φK : h₁.K ⟶ h₂.K := ModuleCat.ofHom φK_lin
  let γ : ShortComplex.LeftHomologyMapData ψ h₁ h₂ :=
    { φK := φK
      φH := ModuleCat.ofHom (h₂.π.hom.comp φK_lin)
      commi := by
        ext x
        rfl
      commf' := by
        have hcomm : ψ.τ₁ ≫ (L.sc i).f = (K.sc i).f ≫ ψ.τ₂ := ψ.comm₁₂
        have hcomp : (ψ.τ₁ ≫ h₂.f') ≫ h₂.i = 0 := by
          rw [Category.assoc, ShortComplex.LeftHomologyData.f'_i, hcomm, hf₁, zero_comp]
        have h0 : ψ.τ₁ ≫ h₂.f' = 0 :=
          (cancel_mono h₂.i).mp (hcomp.trans (zero_comp).symm)
        have hf' : h₁.f' = 0 :=
          (cancel_mono h₁.i).mp
            (by rw [ShortComplex.LeftHomologyData.f'_i, hf₁, zero_comp])
        rw [hf', zero_comp, h0]
      commπ := by
        ext x
        rfl }
  rw [γ.quasiIso_iff]
  exact (ConcreteCategory.isIso_iff_bijective γ.φH).mpr (hbij i)

/-- The algebraic de Rham cochain complex of a `κ`-algebra `B` in
`CochainComplex (ModuleCat κ) ℕ`. -/
def deRhamCochainComplex (κ : Type u) [Field κ] (B : Type u) [CommRing B] [Algebra κ B] :
    CochainComplex (ModuleCat.{u} κ) ℕ :=
  CochainComplex.of
    (fun i ↦ ModuleCat.of κ ↥(⋀[B]^i Ω[B⁄κ]))
    (fun i ↦ ModuleCat.ofHom (deRhamGradedDiff κ B i))
    (fun _ ↦ ModuleCat.hom_ext
      (LinearMap.ext fun x ↦ Subtype.ext (deRhamDiff_deRhamDiff x.1)))

/-- The cochain complex of differential forms on `FrobTwist κ p B` with zero differentials. -/
def frobTwistFormsCochainComplex (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
    [PerfectRing κ p] (B : Type u) [CommRing B] [Algebra κ B] :
    CochainComplex (ModuleCat.{u} κ) ℕ :=
  CochainComplex.of
    (fun i ↦ ModuleCat.of κ ↥(⋀[FrobTwist κ p B]^i Ω[FrobTwist κ p B⁄κ]))
    (fun _ ↦ 0)
    (fun _ ↦ comp_zero)

/-- The differential of `deRhamCochainComplex κ B` from degree `i` to `i + 1` is the graded
de Rham differential `deRhamGradedDiff κ B i`. -/
@[simp]
lemma deRhamCochainComplex_d (κ : Type u) [Field κ] (B : Type u) [CommRing B] [Algebra κ B]
    (i : ℕ) :
    (deRhamCochainComplex κ B).d i (i + 1) = ModuleCat.ofHom (deRhamGradedDiff κ B i) :=
  CochainComplex.of_d (fun k ↦ ModuleCat.of κ ↥(⋀[B]^k Ω[B⁄κ]))
    (fun k ↦ ModuleCat.ofHom (deRhamGradedDiff κ B k)) i

/-- Every differential of `frobTwistFormsCochainComplex κ p B` vanishes. -/
@[simp]
lemma frobTwistFormsCochainComplex_d (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
    [PerfectRing κ p] (B : Type u) [CommRing B] [Algebra κ B] (i j : ℕ) :
    (frobTwistFormsCochainComplex κ p B).d i j = 0 := by
  by_cases h : i + 1 = j
  · subst h
    exact CochainComplex.of_d
      (fun n ↦ ModuleCat.of κ ↥(⋀[FrobTwist κ p B]^n Ω[FrobTwist κ p B⁄κ]))
      (fun _ ↦ 0) i
  · exact HomologicalComplex.shape _ i j h

/-- Any chain map `φ : frobTwistFormsCochainComplex κ p B ⟶ deRhamCochainComplex κ B` over a
smooth `κ`-algebra `B` that induces `invCartier κ p B i` on cohomology in every degree `i` is a
quasi-isomorphism. -/
theorem quasiIso_of_invCartier_lift (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime]
    [CharP κ p] [PerfectRing κ p] (B : Type u) [CommRing B] [Algebra κ B] [Algebra.Smooth κ B]
    (φ : frobTwistFormsCochainComplex κ p B ⟶ deRhamCochainComplex κ B)
    (hφ : ∀ (i : ℕ) (x : ↥(⋀[FrobTwist κ p B]^i Ω[FrobTwist κ p B⁄κ])),
      ∃ hz : (φ.f i x : ↥(⋀[B]^i Ω[B⁄κ])) ∈ deRhamCocycle κ B i,
        deRhamCohomologyMk κ B i ⟨φ.f i x, hz⟩ = invCartier κ p B i x) :
    QuasiIso φ := by
  have hK : ∀ i j, (frobTwistFormsCochainComplex κ p B).d i j = 0 :=
    frobTwistFormsCochainComplex_d κ p B
  refine quasiIso_of_zero_d_of_bijective_induced φ hK fun i ↦ ?_
  let L := deRhamCochainComplex κ B
  have hLd : ∀ (n : ℕ) (x : ↥(⋀[B]^n Ω[B⁄κ])),
      (L.d n (n + 1)).hom x = deRhamGradedDiff κ B n x := fun n x ↦
    congrArg (fun f ↦ f.hom x) (deRhamCochainComplex_d κ B n)
  let he3 : (L.sc i).X₃ ≅ L.X (i + 1) := L.XIsoOfEq (sc_next_eq i)
  have hg : (L.sc i).g ≫ he3.hom = L.d i (i + 1) := d_comp_XIsoOfEq_hom L (sc_next_eq i)
  have hker_eq : LinearMap.ker (L.sc i).g.hom = deRhamCocycle κ B i := by
    ext x
    change (L.sc i).g.hom x = 0 ↔ deRhamGradedDiff κ B i x = 0
    have hinj : Function.Injective he3.hom.hom :=
      (ModuleCat.mono_iff_injective he3.hom).mp inferInstance
    have h1 : he3.hom.hom ((L.sc i).g.hom x) = deRhamGradedDiff κ B i x := by
      have h := congrArg (fun f ↦ f.hom x) hg
      rw [ModuleCat.hom_comp, LinearMap.comp_apply] at h
      exact h.trans (hLd i x)
    constructor
    · intro hx
      rw [← h1, hx, map_zero]
      rfl
    · intro hx
      apply hinj
      rw [map_zero, h1, hx]
      rfl
  let eKer : LinearMap.ker (L.sc i).g.hom ≃ₗ[κ] ↥(deRhamCocycle κ B i) :=
    LinearEquiv.ofEq _ _ hker_eq
  have hrange_eq : Submodule.map eKer.toLinearMap (LinearMap.range (L.sc i).moduleCatToCycles) =
      (deRhamCoboundary κ B i).comap (deRhamCocycle κ B i).subtype := by
    ext z
    simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap]
    cases i with
    | zero =>
      rw [deRhamCoboundary_zero, Submodule.mem_bot]
      constructor
      · rintro ⟨w, ⟨y, hy⟩, rfl⟩
        have hf0 : (L.sc 0).f = 0 := L.shape _ 0 (by simp [ComplexShape.up])
        have hw0 : w = 0 := by
          rw [← hy]
          apply Subtype.ext
          change ((L.sc 0).f y : ↥(⋀[B]^0 Ω[B⁄κ])) = 0
          rw [hf0]
          rfl
        rw [hw0, map_zero]
        rfl
      · intro hz
        refine ⟨0, ⟨0, map_zero _⟩, Subtype.ext (by
          change (0 : ↥(⋀[B]^0 Ω[B⁄κ])) = z.1
          exact hz.symm)⟩
    | succ m =>
      let he1 : L.X m ≅ (L.sc (m + 1)).X₁ := L.XIsoOfEq (sc_prev_succ_eq m).symm
      have hf : he1.hom ≫ (L.sc (m + 1)).f = L.d m (m + 1) :=
        XIsoOfEq_hom_comp_d L (sc_prev_succ_eq m).symm
      have hsurj : Function.Surjective he1.hom.hom :=
        (ModuleCat.epi_iff_surjective he1.hom).mp inferInstance
      constructor
      · rintro ⟨w, ⟨y, hy⟩, rfl⟩
        obtain ⟨u, rfl⟩ := hsurj y
        refine ⟨u, ?_⟩
        have h1 := congrArg (fun f ↦ f.hom u) hf
        rw [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
        have hval : ((L.sc (m + 1)).f.hom (he1.hom.hom u) : ↥(⋀[B]^(m + 1) Ω[B⁄κ])) = w.1 :=
          congrArg Subtype.val hy
        exact (hLd m u).symm.trans (h1.symm.trans hval)
      · rintro ⟨u, hu⟩
        let uL : L.X m := u
        have h1 : (L.sc (m + 1)).f.hom (he1.hom.hom uL) = deRhamGradedDiff κ B m u := by
          have h := congrArg (fun f ↦ f.hom uL) hf
          rw [ModuleCat.hom_comp, LinearMap.comp_apply] at h
          exact h.trans (hLd m u)
        refine ⟨⟨deRhamGradedDiff κ B m u, by rw [hker_eq]; exact hu ▸ z.2⟩,
          ⟨he1.hom.hom uL, Subtype.ext h1⟩, Subtype.ext hu⟩
  let eH : (L.sc i).moduleCatLeftHomologyData.H ≃ₗ[κ] DeRhamCohomology κ B i :=
    Submodule.Quotient.equiv _ _ eKer hrange_eq
  have hmem : ∀ x : (frobTwistFormsCochainComplex κ p B).X i,
      (φ.f i).hom x ∈ LinearMap.ker (L.sc i).g.hom := by
    intro x
    change (L.sc i).g.hom ((φ.f i).hom x) = 0
    have hcomm := congrArg (fun g ↦ g.hom x) (φ.comm i ((ComplexShape.up ℕ).next i))
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
      LinearMap.comp_apply, hK, ModuleCat.hom_zero, LinearMap.zero_apply,
      map_zero] at hcomm
    exact hcomm
  have hcomp : Function.Bijective
      (eH.toEquiv ∘
        ((L.sc i).moduleCatLeftHomologyData.π.hom.comp
          ((φ.f i).hom.codRestrict (LinearMap.ker (L.sc i).g.hom) hmem))) := by
    have heq : (eH.toEquiv ∘
        ((L.sc i).moduleCatLeftHomologyData.π.hom.comp
          ((φ.f i).hom.codRestrict (LinearMap.ker (L.sc i).g.hom) hmem))) =
        invCartier κ p B i := by
      ext x
      obtain ⟨_, hinv⟩ := hφ i x
      exact hinv
    rw [heq]
    exact bijective_invCartier_of_smooth κ p B i
  exact (Function.Bijective.of_comp_iff' eH.bijective _).mp hcomp

end QuasiIsoBridge

end AlgebraicGeometry.Cohomology.CartierIsomorphism

end
