module

public import PaperLib.AlgebraicGeometry.MotivicIntegrationLogarithmic.MotivicRing.Basic
public import Mathlib.AlgebraicGeometry.AffineSpace

/-!
# Affine Space, the Lefschetz Motive, Localization, and Torus Excision

This module extends the Grothendieck ring $K_0(\mathrm{Var}_S)$ of finite-type $S$-schemes with
relative affine spaces, the Lefschetz motive $\mathbb{L}_S = [\mathbb{A}^1_S]$, its localization
$M_S = K_0(\mathrm{Var}_S)[\mathbb{L}_S^{-1}]$, the closed-open excision formula
$[\mathbb{G}_{m, A}] = \mathbb{L}_{\mathrm{Spec}\,A} - 1$ for the multiplicative group over an
affine base, and the coordinate-hyperplane stratification polynomial identity:

- **Relative affine spaces and the Lefschetz localization**: the finite-type $S$-scheme
  `FiniteTypeOver.affineSpace n S`, the zero-dimensional class identity
  `grothendieckClass_affineSpace_zero`, the Lefschetz class `lefschetzClass S`, the localized
  motivic ring `LocalizedMotivicRing S`, its extensionality principle
  `localizedMotivicRing_hom_ext`, and the explicit unit `localizedLefschetzUnit S`.
- **Algebraic torus excision and coordinate-hyperplane stratification**: closed-open excision on
  `Spec (Polynomial A)` decomposing $\mathbb{A}^1_{\mathrm{Spec}\,A}$ into the zero section
  $\mathrm{Spec}\,A$ and the multiplicative group `multiplicativeGroupOver A` to establish
  `lefschetzClass_spec_eq_one_add_multiplicativeGroupOver` and
  `grothendieckClass_multiplicativeGroupOver`, alongside `sum_pow_sub_one_stratification`.

## Main declarations

- `AlgebraicGeometry.FiniteTypeOver.affineSpace`,
  `AlgebraicGeometry.grothendieckClass_affineSpace_zero`: relative affine $n$-space over `S` as a
  finite-type $S$-scheme and normalization $[\mathbb{A}^0_S] = 1$.
- `AlgebraicGeometry.lefschetzClass`, `AlgebraicGeometry.LocalizedMotivicRing`,
  `AlgebraicGeometry.localizedMotivicRing_hom_ext`, `AlgebraicGeometry.localizedLefschetzUnit`: the
  Lefschetz motive $\mathbb{L}_S$, the localized motivic ring $M_S$, and the invertible Lefschetz
  class in $M_S^\times$.
- `AlgebraicGeometry.multiplicativeGroupOver`,
  `AlgebraicGeometry.lefschetzClass_spec_eq_one_add_multiplicativeGroupOver`,
  `AlgebraicGeometry.grothendieckClass_multiplicativeGroupOver`,
  `AlgebraicGeometry.sum_pow_sub_one_stratification`: algebraic torus excision
  $[\mathbb{G}_{m, A}] = \mathbb{L}_{\mathrm{Spec}\,A} - 1$ and coordinate-hyperplane stratification
  identity.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

namespace FiniteTypeOver

/-- Relative affine $n$-space $\mathbb{A}^n_S$ viewed as an object of `FiniteTypeOver S`. -/
noncomputable def affineSpace (n : ℕ) (S : Scheme.{u}) : FiniteTypeOver S :=
  mk' (𝔸(ULift.{u} (Fin n); S) ↘ S)

/-- Definitional unfolding of `FiniteTypeOver.affineSpace` via relative affine space over `S`. -/
lemma affineSpace_def (n : ℕ) (S : Scheme.{u}) :
    affineSpace n S = mk' (𝔸(ULift.{u} (Fin n); S) ↘ S) :=
  rfl

/-- The underlying scheme of `FiniteTypeOver.affineSpace n S` is relative affine $n$-space
$\mathbb{A}^n_S$. -/
@[simp, grind =]
lemma affineSpace_left (n : ℕ) (S : Scheme.{u}) :
    (affineSpace n S).left = 𝔸(ULift.{u} (Fin n); S) :=
  rfl

/-- The structure morphism of `FiniteTypeOver.affineSpace n S` is the canonical projection
$\mathbb{A}^n_S \longrightarrow S$. -/
@[simp, grind =]
lemma affineSpace_hom (n : ℕ) (S : Scheme.{u}) :
    (affineSpace n S).hom = 𝔸(ULift.{u} (Fin n); S) ↘ S :=
  rfl

end FiniteTypeOver

/-! ### Lefschetz Motive and Localized Motivic Ring -/

/-- Zero-dimensional affine space $\mathbb{A}^0_S$ has class $1$ in $K_0(\mathrm{Var}_S)$. -/
@[grind =]
theorem grothendieckClass_affineSpace_zero (S : Scheme.{u}) :
    grothendieckClass (FiniteTypeOver.affineSpace 0 S) = 1 := by
  let e₀ : (FiniteTypeOver.affineSpace 0 S).left ≅ (FiniteTypeOver.base S).left :=
    @asIso _ _ _ _ (𝔸(ULift.{u} (Fin 0); S) ↘ S)
      (AffineSpace.instIsIsoSchemeOverInferInstanceOverClassOfIsEmpty S)
  have e : FiniteTypeOver.affineSpace 0 S ≅ FiniteTypeOver.base S :=
    MorphismProperty.Over.isoMk e₀ (by
      change (𝔸(ULift.{u} (Fin 0); S) ↘ S) ≫ 𝟙 S = 𝔸(ULift.{u} (Fin 0); S) ↘ S
      exact Category.comp_id _)
  rw [grothendieckClass_of_iso e, grothendieckClass_base]

/-- The Lefschetz motive $\mathbb{L}_S = [\mathbb{A}^1_S] \in K_0(\mathrm{Var}_S)$. -/
noncomputable def lefschetzClass (S : Scheme.{u}) : GrothendieckRing S :=
  grothendieckClass (FiniteTypeOver.affineSpace 1 S)

/-- Definitional unfolding of `lefschetzClass S` as the Grothendieck class of
`FiniteTypeOver.affineSpace 1 S`. -/
lemma lefschetzClass_def (S : Scheme.{u}) :
    lefschetzClass S = grothendieckClass (FiniteTypeOver.affineSpace 1 S) :=
  rfl

/-- The localized motivic ring $M_S = K_0(\mathrm{Var}_S)[\mathbb{L}_S^{-1}]$, obtained by inverting
the Lefschetz class `lefschetzClass S`. -/
def LocalizedMotivicRing (S : Scheme.{u}) : Type (u + 1) :=
  Localization.Away (lefschetzClass S)

/-- Commutative ring structure on `LocalizedMotivicRing S`. -/
noncomputable instance instCommRingLocalizedMotivicRing (S : Scheme.{u}) :
    CommRing (LocalizedMotivicRing S) :=
  inferInstanceAs (CommRing (Localization.Away (lefschetzClass S)))

/-- Canonical `GrothendieckRing S`-algebra structure on `LocalizedMotivicRing S`. -/
noncomputable instance instAlgebraGrothendieckRingLocalizedMotivicRing (S : Scheme.{u}) :
    Algebra (GrothendieckRing S) (LocalizedMotivicRing S) :=
  inferInstanceAs (Algebra (GrothendieckRing S) (Localization.Away (lefschetzClass S)))

/-- `LocalizedMotivicRing S` satisfies the universal property `IsLocalization.Away` at
`lefschetzClass S`. -/
noncomputable instance instIsLocalizationAwayLefschetzClass (S : Scheme.{u}) :
    IsLocalization.Away (lefschetzClass S) (LocalizedMotivicRing S) :=
  inferInstanceAs (IsLocalization.Away (lefschetzClass S) (Localization.Away (lefschetzClass S)))

/-- Ring homomorphisms out of `LocalizedMotivicRing S` are uniquely determined by their values on
the image of `GrothendieckRing S`. -/
@[ext]
theorem localizedMotivicRing_hom_ext {S : Scheme.{u}} {R : Type*} [CommRing R]
    {f g : LocalizedMotivicRing S →+* R}
    (h : ∀ x : GrothendieckRing S,
      f (algebraMap (GrothendieckRing S) (LocalizedMotivicRing S) x) =
        g (algebraMap (GrothendieckRing S) (LocalizedMotivicRing S) x)) :
    f = g :=
  IsLocalization.ringHom_ext (Submonoid.powers (lefschetzClass S)) (RingHom.ext h)

/-- The Lefschetz motive viewed as an explicit unit $\mathbb{L}_S \in M_S^\times$ in the localized
motivic ring `LocalizedMotivicRing S`, with inverse `IsLocalization.Away.invSelf`. -/
noncomputable def localizedLefschetzUnit (S : Scheme.{u}) : (LocalizedMotivicRing S)ˣ where
  val := algebraMap (GrothendieckRing S) (LocalizedMotivicRing S) (lefschetzClass S)
  inv := IsLocalization.Away.invSelf (R := GrothendieckRing S)
    (S := LocalizedMotivicRing S) (lefschetzClass S)
  val_inv := IsLocalization.Away.mul_invSelf (lefschetzClass S)
  inv_val := by
    rw [mul_comm]
    exact IsLocalization.Away.mul_invSelf (lefschetzClass S)

/-- The underlying element of `localizedLefschetzUnit S` in `LocalizedMotivicRing S` is the image
of `lefschetzClass S` under the localization map. -/
@[simp, grind =]
lemma val_localizedLefschetzUnit (S : Scheme.{u}) :
    (localizedLefschetzUnit S : LocalizedMotivicRing S) =
      algebraMap (GrothendieckRing S) (LocalizedMotivicRing S) (lefschetzClass S) :=
  rfl

/-- The underlying element of `(localizedLefschetzUnit S)⁻¹` in `LocalizedMotivicRing S` is
`IsLocalization.Away.invSelf (lefschetzClass S)`. -/
@[simp, grind =]
lemma val_inv_localizedLefschetzUnit (S : Scheme.{u}) :
    (((localizedLefschetzUnit S)⁻¹ : (LocalizedMotivicRing S)ˣ) : LocalizedMotivicRing S) =
      IsLocalization.Away.invSelf (R := GrothendieckRing S)
        (S := LocalizedMotivicRing S) (lefschetzClass S) :=
  rfl

/-! ### Algebraic Torus Excision $[\mathbb{G}_{m, A}] = \mathbb{L} - 1$ and Stratification -/

section TorusAndStratification

private lemma locallyOfFiniteType_specMap_polynomial_C (A : Type u) [CommRing A] :
    LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A))) := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), CommRingCat.hom_ofHom,
    ← Polynomial.algebraMap_eq, RingHom.finiteType_algebraMap]
  infer_instance

/-- The multiplicative group scheme
$\mathbb{G}_{m, A} = \mathrm{Spec}\,A[T, T^{-1}] = \mathrm{Spec}(A[T]_T)$ viewed as a finite-type
scheme over $\mathrm{Spec}\,A$. -/
noncomputable def multiplicativeGroupOver (A : Type u) [CommRing A] :
    FiniteTypeOver (Spec (.of A)) :=
  let f : Spec (.of (Localization.Away (Polynomial.X : Polynomial A))) ⟶ Spec (.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (Polynomial.X : Polynomial A))))
  have : LocallyOfFiniteType f := by
    have hcomp :
        algebraMap A (Localization.Away (Polynomial.X : Polynomial A)) =
          (algebraMap (Polynomial A) (Localization.Away (Polynomial.X : Polynomial A))).comp
            Polynomial.C := by
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom _))
    rw [hcomp, CommRingCat.ofHom_comp, Spec.map_comp]
    have : LocallyOfFiniteType
        (Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A))) :=
      locallyOfFiniteType_specMap_polynomial_C A
    have : IsOpenImmersion
        (Spec.map (CommRingCat.ofHom
          (algebraMap (Polynomial A) (Localization.Away (Polynomial.X : Polynomial A))))) :=
      Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of (Polynomial A)) Polynomial.X
    infer_instance
  FiniteTypeOver.mk' f

/-- The underlying scheme of `multiplicativeGroupOver A` is $\mathrm{Spec}(A[T]_T)$. -/
@[simp, grind =]
lemma multiplicativeGroupOver_left (A : Type u) [CommRing A] :
    (multiplicativeGroupOver A).left =
      Spec (.of (Localization.Away (Polynomial.X : Polynomial A))) :=
  rfl

/-- The structure morphism of `multiplicativeGroupOver A` is induced by the canonical algebra map
$A \longrightarrow A[T]_T$. -/
@[simp, grind =]
lemma multiplicativeGroupOver_hom (A : Type u) [CommRing A] :
    (multiplicativeGroupOver A).hom =
      Spec.map (CommRingCat.ofHom
        (algebraMap A (Localization.Away (Polynomial.X : Polynomial A)))) :=
  rfl

private noncomputable def specPolynomialOver (A : Type u) [CommRing A] :
    FiniteTypeOver (Spec (.of A)) :=
  let f : Spec (.of (Polynomial A)) ⟶ Spec (.of A) :=
    Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A))
  have : LocallyOfFiniteType f := locallyOfFiniteType_specMap_polynomial_C A
  FiniteTypeOver.mk' f

private noncomputable def affineSpaceOneIsoSpecPolynomial (A : Type u) [CommRing A] :
    FiniteTypeOver.affineSpace 1 (Spec (.of A)) ≅ specPolynomialOver A := by
  let ePoly : MvPolynomial (ULift.{u} (Fin 1)) A ≃ₐ[A] Polynomial A :=
    MvPolynomial.uniqueAlgEquiv A (ULift.{u} (Fin 1))
  let eSpec : Spec (.of (MvPolynomial (ULift.{u} (Fin 1)) A)) ≅ Spec (.of (Polynomial A)) :=
    Scheme.Spec.mapIso ePoly.symm.toRingEquiv.toCommRingCatIso.op
  let eTotal : (FiniteTypeOver.affineSpace 1 (Spec (.of A))).left ≅
      (specPolynomialOver A).left :=
    AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of A) ≪≫ eSpec
  refine MorphismProperty.Over.isoMk eTotal ?_
  change (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of A)).hom ≫ eSpec.hom ≫
    (specPolynomialOver A).hom = (FiniteTypeOver.affineSpace 1 (Spec (.of A))).hom
  have heSpec :
      eSpec.hom ≫ (specPolynomialOver A).hom =
        Spec.map
          (CommRingCat.ofHom (MvPolynomial.C : A →+* MvPolynomial (ULift.{u} (Fin 1)) A)) := by
    change Spec.map (CommRingCat.ofHom ePoly.symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom Polynomial.C) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    apply RingHom.ext
    intro a
    have hc := ePoly.symm.commutes a
    rw [Polynomial.algebraMap_eq, MvPolynomial.algebraMap_eq] at hc
    exact hc
  rw [heSpec, ← AffineSpace.SpecIso_inv_over (n := ULift.{u} (Fin 1)) (.of A),
    Iso.hom_inv_id_assoc]
  rfl

private lemma range_specMap_eval₂_zero (A : Type u) [CommRing A] :
    Set.range (Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (RingHom.id A) 0))) =
      {p : Spec (.of (Polynomial A)) | (Polynomial.X : Polynomial A) ∈ p.asIdeal} := by
  let φ₀ : Polynomial A →+* A := Polynomial.eval₂RingHom (RingHom.id A) 0
  have hdvd : ∀ f : Polynomial A,
      ∃ q : Polynomial A, f - Polynomial.C (φ₀ f) = Polynomial.X * q := by
    intro f
    refine Polynomial.induction_on' f ?_ ?_
    · rintro p q ⟨qp, hp⟩ ⟨qq, hq⟩
      refine ⟨qp + qq, ?_⟩
      simp only [map_add, mul_add, ← hp, ← hq]
      ring
    · intro n a
      cases n with
      | zero =>
        refine ⟨0, ?_⟩
        simp [φ₀]
      | succ n =>
        refine ⟨Polynomial.monomial n a, ?_⟩
        have heval : φ₀ (Polynomial.monomial (n + 1) a) = 0 := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial]
          simp [φ₀, pow_succ]
        rw [heval, map_zero, sub_zero, ← Polynomial.C_mul_X_pow_eq_monomial,
          ← Polynomial.C_mul_X_pow_eq_monomial]
        ring
  ext p
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, rfl⟩
    change φ₀ Polynomial.X ∈ q.asIdeal
    simp [φ₀]
  · intro hX
    refine ⟨PrimeSpectrum.comap Polynomial.C p, PrimeSpectrum.ext ?_⟩
    ext f
    change Polynomial.C (φ₀ f) ∈ p.asIdeal ↔ f ∈ p.asIdeal
    obtain ⟨q, hq⟩ := hdvd f
    have hmem : f - Polynomial.C (φ₀ f) ∈ p.asIdeal := by
      rw [hq]
      exact p.asIdeal.mul_mem_right q hX
    exact ⟨fun hc ↦ by simpa using p.asIdeal.add_mem hmem hc,
      fun hf ↦ by simpa using p.asIdeal.sub_mem hf hmem⟩

/-- Closed-open excision of the zero section $\mathrm{Spec}\,A \hookrightarrow
\mathbb{A}^1_{\mathrm{Spec}\,A}$ decomposes
$\mathbb{L}_{\mathrm{Spec}\,A} = 1 + [\mathbb{G}_{m, A}]$ in $K_0(\mathrm{Var}_{\mathrm{Spec}\,A})$
for any commutative ring $A$. -/
theorem lefschetzClass_spec_eq_one_add_multiplicativeGroupOver (A : Type u) [CommRing A] :
    lefschetzClass (Spec (.of A)) = 1 + grothendieckClass (multiplicativeGroupOver A) := by
  let φ₀ : Polynomial A →+* A := Polynomial.eval₂RingHom (RingHom.id A) 0
  have hφ₀_comp : φ₀.comp Polynomial.C = RingHom.id A := by
    ext a
    simp [φ₀]
  let i : FiniteTypeOver.base (Spec (.of A)) ⟶ specPolynomialOver A :=
    MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom φ₀)) <| by
      change Spec.map (CommRingCat.ofHom φ₀) ≫ Spec.map (CommRingCat.ofHom Polynomial.C) = 𝟙 _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hφ₀_comp, CommRingCat.ofHom_id, Spec.map_id]
  let j : multiplicativeGroupOver A ⟶ specPolynomialOver A :=
    MorphismProperty.Over.homMk
      (Spec.map (CommRingCat.ofHom
        (algebraMap (Polynomial A) (Localization.Away (Polynomial.X : Polynomial A))))) <| by
      have halg :
          (algebraMap (Polynomial A) (Localization.Away (Polynomial.X : Polynomial A))).comp
              Polynomial.C =
            algebraMap A (Localization.Away (Polynomial.X : Polynomial A)) := by
        rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
      change Spec.map _ ≫ Spec.map (CommRingCat.ofHom Polynomial.C) = Spec.map _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, halg]
  have hi : IsClosedImmersion i.left := by
    apply IsClosedImmersion.spec_of_surjective
    intro a
    exact ⟨Polynomial.C a, by simp [φ₀]⟩
  have hj : IsOpenImmersion j.left :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of (Polynomial A)) Polynomial.X
  have hrange_i :
      Set.range i.left =
        {p : Spec (.of (Polynomial A)) | (Polynomial.X : Polynomial A) ∈ p.asIdeal} :=
    range_specMap_eval₂_zero A
  have hrange_j :
      Set.range j.left =
        {p : Spec (.of (Polynomial A)) | (Polynomial.X : Polynomial A) ∉ p.asIdeal} := by
    have h := Scheme.Hom.opensRange_localizationAway (R := .of (Polynomial A))
      (Polynomial.X : Polynomial A)
    exact congrArg SetLike.coe h
  have hdisj : Disjoint (Set.range i.left) (Set.range j.left) := by
    rw [Set.disjoint_left, hrange_i, hrange_j]
    intro p hp₁ hp₂
    exact hp₂ hp₁
  have hcov : Set.range i.left ∪ Set.range j.left = Set.univ := by
    rw [hrange_i, hrange_j]
    ext p
    exact ⟨fun _ ↦ trivial, fun _ ↦ em _⟩
  have hscis := grothendieckClass_eq_add_of_scissor i j hi hj hdisj hcov
  have hL : lefschetzClass (Spec (.of A)) = grothendieckClass (specPolynomialOver A) :=
    grothendieckClass_of_iso (affineSpaceOneIsoSpecPolynomial A)
  rw [← hL, grothendieckClass_base] at hscis
  exact hscis

/-- Closed-open excision of the zero section $\mathrm{Spec}\,A \hookrightarrow
\mathbb{A}^1_{\mathrm{Spec}\,A}$ gives $[\mathbb{G}_{m, A}] = \mathbb{L}_{\mathrm{Spec}\,A} - 1$ in
$K_0(\mathrm{Var}_{\mathrm{Spec}\,A})$ for any commutative ring $A$. -/
@[simp, grind =]
theorem grothendieckClass_multiplicativeGroupOver (A : Type u) [CommRing A] :
    grothendieckClass (multiplicativeGroupOver A) = lefschetzClass (Spec (.of A)) - 1 := by
  rw [lefschetzClass_spec_eq_one_add_multiplicativeGroupOver A]
  ring

/-- Coordinate-hyperplane stratification identity in any commutative ring $R$: for $r \le n$,
summing $L^{n - r} (L - 1)^{r - |J|}$ over all subsets $J \subseteq \mathrm{Fin}\,r$ recovers
$L^n$. -/
theorem sum_pow_sub_one_stratification {R : Type*} [CommRing R] (L : R) {r n : ℕ} (hr : r ≤ n) :
    ∑ J : Finset (Fin r), L ^ (n - r) * (L - 1) ^ (r - J.card) = L ^ n := by
  rw [← Finset.mul_sum]
  let complEquiv : Finset (Fin r) ≃ Finset (Fin r) :=
    { toFun := compl
      invFun := compl
      left_inv := compl_compl
      right_inv := compl_compl }
  have hcompl :
      (∑ J : Finset (Fin r), (L - 1) ^ (r - J.card)) =
        ∑ J : Finset (Fin r), (L - 1) ^ J.card := by
    rw [← Equiv.sum_comp complEquiv (fun J : Finset (Fin r) ↦ (L - 1) ^ J.card)]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    simp [complEquiv, Finset.card_compl]
  have hbinom : (∑ J : Finset (Fin r), (L - 1) ^ J.card) = L ^ r := by
    simpa [Fintype.card_fin] using Fintype.sum_pow_mul_eq_add_pow (Fin r) (L - 1) (1 : R)
  rw [hcompl, hbinom, ← pow_add, Nat.sub_add_cancel hr]

end TorusAndStratification

end AlgebraicGeometry
