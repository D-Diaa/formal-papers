module

public import PaperLib.AlgebraicGeometry.Birational.Indeterminacy
public import PaperLib.AlgebraicGeometry.Birational.RationalMap

import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral

/-!
# The Plane Cremona Transformation

This module constructs the plane Cremona rational map
`Cr : ℙ²_k ⤏ ℙ²_k`, `[X₀ : X₁ : X₂] ↦ [X₁ X₂ : X₀ X₂ : X₀ X₁]`,
on the projective plane `ℙ²_k = Proj k[X₀, X₁, X₂]` over an arbitrary field `k`, proves that it is
a birational involution over `Spec k` of exact order `2` in `(ℙ²_k).BirationalAut`, and determines
its exact maximal domain of definition and indeterminacy locus:
`Dom(Cr) = ℙ²_k \ {p₀, p₁, p₂} = D₊(X₁ X₂) ∪ D₊(X₀ X₂) ∪ D₊(X₀ X₁)` and
`Ind(Cr) = {p₀, p₁, p₂}`, where `p₀ = (X₁, X₂)`, `p₁ = (X₀, X₂)`, and `p₂ = (X₀, X₁)` are the
three coordinate points of `ℙ²_k`.

We first introduce the reusable degree-scaling homomorphism `HomogeneousLocalization.mapScale`
between homogeneous localizations of `ℕ`-graded rings. Applying it to the degree-doubling
endomorphism `(X₀, X₁, X₂) ↦ (X₁ X₂, X₀ X₂, X₀ X₁)` yields an involutive automorphism of the open
torus `D₊(X₀ X₁ X₂)` over `Spec k`, extending across the three charts `D₊(X₁ X₂)`, `D₊(X₀ X₂)`,
and `D₊(X₀ X₁)`. To exclude each coordinate point `p_j` from `Dom(Cr)`, we use the generic point
of a coordinate line `{X_m = 0}` (`m ≠ j`) specializing to `p_j` and compare its image on the
chart `D₊(Cr(X_m))` against any candidate extension near `p_j`.

## Main declarations

* `HomogeneousLocalization.mapScale`: ring homomorphism between homogeneous localizations induced
  by a ring homomorphism scaling `ℕ`-degrees by a constant factor `c`.
* `AlgebraicGeometry.Scheme.instIsIntegralProjPlane`: integrality of `ℙ²_k = Proj k[X₀, X₁, X₂]`.
* `AlgebraicGeometry.Scheme.projPlaneToSpec`: canonical structure morphism `ℙ²_k ⟶ Spec k`.
* `AlgebraicGeometry.Scheme.cremonaPolyHom`, `AlgebraicGeometry.Scheme.cremonaAwayHom`,
  `AlgebraicGeometry.Scheme.cremonaAwayEquiv`: polynomial and torus coordinate-ring endomorphisms
  defining the plane Cremona involution.
* `AlgebraicGeometry.Scheme.cremonaPartialIso`, `cremonaPartialIso_iso_hom`,
  `cremonaPartialIso_iso_inv`, `AlgebraicGeometry.Scheme.cremonaPartialMap`,
  `cremonaPartialMap_hom`, `AlgebraicGeometry.Scheme.cremonaRationalMap`: the plane Cremona
  partial isomorphism, partial map, and rational map `ℙ²_k ⤏ ℙ²_k`, pinned publicly to
  `cremonaAwayHom`.
* `AlgebraicGeometry.Scheme.isBirational_cremonaRationalMap`,
  `AlgebraicGeometry.Scheme.cremonaRationalMap_inv`,
  `AlgebraicGeometry.Scheme.cremonaRationalMap_comp_self`,
  `AlgebraicGeometry.Scheme.cremonaPartialIso_isOver_projPlaneToSpec`: birational involution
  properties over `Spec k`.
* `AlgebraicGeometry.Scheme.projPlanePoint`, `AlgebraicGeometry.Scheme.projPlaneCoordPoint`,
  `AlgebraicGeometry.Scheme.projPlaneCoordPoint_asIdeal_eq_span`,
  `AlgebraicGeometry.Scheme.projPlaneCoordPoint_injective`: homogeneous ray points and the three
  distinct coordinate points `p₀ = (X₁, X₂)`, `p₁ = (X₀, X₂)`, `p₂ = (X₀, X₁)`.
* `AlgebraicGeometry.Scheme.cremonaRationalMap_domain`,
  `AlgebraicGeometry.Scheme.cremonaRationalMap_domain_eq_union`,
  `AlgebraicGeometry.Scheme.cremonaRationalMap_indeterminacyLocus`: exact domain of definition and
  indeterminacy locus of the plane Cremona transformation.
* `AlgebraicGeometry.Scheme.BirationalAut.planeCremona`,
  `AlgebraicGeometry.Scheme.BirationalAut.orderOf_planeCremona`: the plane Cremona element of exact
  order `2` in `(ℙ²_k).BirationalAut`.
* `AlgebraicGeometry.Scheme.cremonaRationalMap_witness_rat`,
  `AlgebraicGeometry.Scheme.instNontrivialProjPlane`,
  `AlgebraicGeometry.Scheme.BirationalAut.instNontrivialProjPlane`: positive and negative domain
  and indeterminacy witnesses on `ℙ²_ℚ`, and scoped `Nontrivial` instances for `ℙ²_k` and
  `(ℙ²_k).BirationalAut`.
-/

public section

open AlgebraicGeometry CategoryTheory MvPolynomial

universe u

/-! ### Degree-scaling homomorphisms on homogeneous localizations -/

namespace HomogeneousLocalization

section MapScale

variable {σA σB A B : Type*} [CommRing A] [CommRing B]
  [SetLike σA A] [AddSubgroupClass σA A] [SetLike σB B] [AddSubgroupClass σB B]
  (𝒜 : ℕ → σA) (ℬ : ℕ → σB) [GradedRing 𝒜] [GradedRing ℬ]

/-- Given a ring homomorphism `g : A →+* B` between `ℕ`-graded rings that scales degrees by `c : ℕ`
and maps `P` into `Q`, the induced ring homomorphism between homogeneous localizations. -/
def mapScale (P : Submonoid A) (Q : Submonoid B) (g : A →+* B) (c : ℕ)
    (comap_le : P ≤ Q.comap g) (hg : ∀ i, ∀ a ∈ 𝒜 i, g a ∈ ℬ (c * i)) :
    HomogeneousLocalization 𝒜 P →+* HomogeneousLocalization ℬ Q where
  toFun := Quotient.map'
    (fun x ↦ ⟨c * x.1, ⟨g x.2.1, hg _ _ x.2.2⟩, ⟨g x.3.1, hg _ _ x.3.2⟩, comap_le x.4⟩)
    fun x y (e : x.embedding = y.embedding) ↦ by
      apply_fun IsLocalization.map (Localization Q) g comap_le at e
      simp_rw [NumDenSameDeg.embedding, Localization.mk_eq_mk', IsLocalization.map_mk',
        ← Localization.mk_eq_mk'] at e
      exact e
  map_add' := Quotient.ind₂' fun x y ↦ Quotient.sound' <| by
    simp only [NumDenSameDeg.deg_add, NumDenSameDeg.num_add, map_add, map_mul,
      NumDenSameDeg.den_add, Setoid.ker_def, NumDenSameDeg.embedding]
  map_mul' := Quotient.ind₂' fun x y ↦ Quotient.sound' <| by
    simp only [NumDenSameDeg.deg_mul, NumDenSameDeg.num_mul, map_mul,
      NumDenSameDeg.den_mul, Setoid.ker_def, NumDenSameDeg.embedding]
  map_zero' := Quotient.sound' <| by
    simp only [NumDenSameDeg.deg_zero, Nat.mul_zero, NumDenSameDeg.num_zero,
      ZeroMemClass.coe_zero, map_zero, NumDenSameDeg.den_zero, map_one,
      Setoid.ker_def, NumDenSameDeg.embedding]
  map_one' := Quotient.sound' <| by
    simp only [NumDenSameDeg.deg_one, Nat.mul_zero, NumDenSameDeg.num_one, map_one,
      NumDenSameDeg.den_one, Setoid.ker_def, NumDenSameDeg.embedding, Localization.mk_self_mk]

/-- Evaluation of `HomogeneousLocalization.mapScale` on a homogeneous fraction `mk x`. -/
@[simp, grind =]
theorem mapScale_mk (P : Submonoid A) (Q : Submonoid B) (g : A →+* B) (c : ℕ)
    (comap_le : P ≤ Q.comap g) (hg : ∀ i, ∀ a ∈ 𝒜 i, g a ∈ ℬ (c * i))
    (x : NumDenSameDeg 𝒜 P) :
    mapScale 𝒜 ℬ P Q g c comap_le hg (mk x) =
      mk ⟨c * x.1, ⟨g x.2.1, hg _ _ x.2.2⟩, ⟨g x.3.1, hg _ _ x.3.2⟩, comap_le x.4⟩ := by
  rfl

/-- Evaluation of `HomogeneousLocalization.val` after `HomogeneousLocalization.mapScale`. -/
theorem val_mapScale_mk (P : Submonoid A) (Q : Submonoid B) (g : A →+* B) (c : ℕ)
    (comap_le : P ≤ Q.comap g) (hg : ∀ i, ∀ a ∈ 𝒜 i, g a ∈ ℬ (c * i))
    (x : NumDenSameDeg 𝒜 P) :
    (mapScale 𝒜 ℬ P Q g c comap_le hg (mk x)).val =
      Localization.mk (g x.2.1) ⟨g x.3.1, comap_le x.4⟩ := by
  rfl

/-- Evaluation of `HomogeneousLocalization.mapScale` on `fromZeroRingHom 𝒜 P a`. -/
@[simp, grind =]
theorem mapScale_fromZeroRingHom (P : Submonoid A) (Q : Submonoid B) (g : A →+* B) (c : ℕ)
    (comap_le : P ≤ Q.comap g) (hg : ∀ i, ∀ a ∈ 𝒜 i, g a ∈ ℬ (c * i))
    (a : 𝒜 0) :
    mapScale 𝒜 ℬ P Q g c comap_le hg (fromZeroRingHom 𝒜 P a) =
      fromZeroRingHom ℬ Q ⟨g a.1, by simpa only [Nat.mul_zero] using hg 0 a.1 a.2⟩ := by
  apply val_injective Q
  change (mapScale 𝒜 ℬ P Q g c comap_le hg (mk ⟨0, a, 1, P.one_mem⟩)).val =
    Localization.mk (g a.1) 1
  rw [val_mapScale_mk]
  congr 1
  exact Subtype.ext (map_one g)

end MapScale

end HomogeneousLocalization

/-! ### The plane Cremona transformation on `ℙ²_k` -/

namespace AlgebraicGeometry.Scheme

section CremonaSetup

attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type u) [Field k]

private abbrev P2Ring := MvPolynomial (Fin 3) k

private abbrev P2Grading := MvPolynomial.homogeneousSubmodule (Fin 3) k

/-- The projective plane `ℙ²_k = Proj k[X₀, X₁, X₂]` over a field `k` is an integral scheme. -/
instance instIsIntegralProjPlane :
    IsIntegral (Proj (MvPolynomial.homogeneousSubmodule (Fin 3) k)) := by
  refine Proj.isIntegral_of_isDomain (MvPolynomial.homogeneousSubmodule (Fin 3) k) ?_
  intro hbot
  have hx : (X 0 : P2Ring k) ∈ HomogeneousIdeal.irrelevant (P2Grading k) := by
    rw [HomogeneousIdeal.mem_irrelevant_iff]
    exact DirectSum.decompose_of_mem_ne (P2Grading k) (isHomogeneous_X k (0 : Fin 3)) (by decide)
  rw [hbot] at hx
  exact X_ne_zero (0 : Fin 3) hx

/-- The canonical structure morphism `ℙ²_k ⟶ Spec k` induced by `k →+* k[X₀, X₁, X₂]₀`. -/
noncomputable def projPlaneToSpec :
    Proj (MvPolynomial.homogeneousSubmodule (Fin 3) k) ⟶ Spec (.of k) :=
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 3) k) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin 3) k 0)))

/-- Definitional expansion of `projPlaneToSpec`. -/
theorem projPlaneToSpec_def :
    projPlaneToSpec k =
      Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 3) k) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin 3) k 0))) := by
  rfl

/-- The degree-doubling polynomial endomorphism `(X₀, X₁, X₂) ↦ (X₁ X₂, X₀ X₂, X₀ X₁)` on
`k[X₀, X₁, X₂]` representing the plane Cremona map `[X₀ : X₁ : X₂] ↦ [1/X₀ : 1/X₁ : 1/X₂]`. -/
noncomputable def cremonaPolyHom : MvPolynomial (Fin 3) k →+* MvPolynomial (Fin 3) k :=
  (MvPolynomial.aeval ![X 1 * X 2, X 0 * X 2, X 0 * X 1]).toRingHom

/-- Definitional expansion of `cremonaPolyHom`. -/
theorem cremonaPolyHom_def :
    cremonaPolyHom k = (MvPolynomial.aeval ![X 1 * X 2, X 0 * X 2, X 0 * X 1]).toRingHom := by
  rfl

/-- `cremonaPolyHom k` fixes every constant polynomial `C c`. -/
@[simp, grind =]
theorem cremonaPolyHom_C (c : k) : cremonaPolyHom k (C c) = C c := by
  simp [cremonaPolyHom]

/-- `cremonaPolyHom k` maps `X 0` to `X 1 * X 2`. -/
@[simp, grind =]
theorem cremonaPolyHom_X_zero : cremonaPolyHom k (X 0) = X 1 * X 2 := by
  simp [cremonaPolyHom]

/-- `cremonaPolyHom k` maps `X 1` to `X 0 * X 2`. -/
@[simp, grind =]
theorem cremonaPolyHom_X_one : cremonaPolyHom k (X 1) = X 0 * X 2 := by
  simp [cremonaPolyHom]

/-- `cremonaPolyHom k` maps `X 2` to `X 0 * X 1`. -/
@[simp, grind =]
theorem cremonaPolyHom_X_two : cremonaPolyHom k (X 2) = X 0 * X 1 := by
  simp [cremonaPolyHom]

/-- `cremonaPolyHom k` squares the product `X 0 * X 1 * X 2`. -/
@[simp, grind =]
theorem cremonaPolyHom_xyz :
    cremonaPolyHom k (X 0 * X 1 * X 2) = (X 0 * X 1 * X 2) ^ 2 := by
  simp only [map_mul, cremonaPolyHom_X_zero, cremonaPolyHom_X_one, cremonaPolyHom_X_two]
  ring

/-- `cremonaPolyHom k` doubles total homogeneous degree. -/
theorem cremonaPolyHom_mem_homogeneousSubmodule (i : ℕ) (a : MvPolynomial (Fin 3) k)
    (ha : a ∈ MvPolynomial.homogeneousSubmodule (Fin 3) k i) :
    cremonaPolyHom k a ∈ MvPolynomial.homogeneousSubmodule (Fin 3) k (2 * i) := by
  rw [mem_homogeneousSubmodule] at ha ⊢
  have h1 : ∀ j : Fin 3, (![X 1 * X 2, X 0 * X 2, X 0 * X 1] j : P2Ring k).IsHomogeneous 2 := by
    intro j
    fin_cases j <;> exact (isHomogeneous_X _ _).mul (isHomogeneous_X _ _)
  exact ha.aeval _ h1

/-- Applying `cremonaPolyHom k` twice multiplies any degree-`d` homogeneous polynomial by
`(X₀ X₁ X₂) ^ d`. -/
theorem cremonaPolyHom_comp_self_of_mem {d : ℕ} {f : MvPolynomial (Fin 3) k}
    (hf : f ∈ MvPolynomial.homogeneousSubmodule (Fin 3) k d) :
    cremonaPolyHom k (cremonaPolyHom k f) = (X 0 * X 1 * X 2) ^ d * f := by
  have hhom : f.IsHomogeneous d := (mem_homogeneousSubmodule _ _).mp hf
  have hX : ∀ i : Fin 3,
      cremonaPolyHom k (cremonaPolyHom k (X i)) = (X 0 * X 1 * X 2) * X i := by
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, cremonaPolyHom_X_zero, map_mul,
        cremonaPolyHom_X_one, cremonaPolyHom_X_two]
      ring
    · simp only [Fin.mk_one, Fin.isValue, cremonaPolyHom_X_one, map_mul,
        cremonaPolyHom_X_zero, cremonaPolyHom_X_two]
      ring
    · simp only [Fin.reduceFinMk, Fin.isValue, cremonaPolyHom_X_two, map_mul,
        cremonaPolyHom_X_zero, cremonaPolyHom_X_one]
      ring
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsdeg : s 0 + s 1 + s 2 = d := by
    have hdeg := hhom (MvPolynomial.mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using hdeg
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp only [pow_zero, implies_true]),
    Fin.prod_univ_three]
  simp only [map_mul, map_pow, cremonaPolyHom_C, hX, ← hsdeg, pow_add, mul_pow]
  ring

/-- The monomial `X₀ X₁ X₂` is homogeneous of degree `3` in `k[X₀, X₁, X₂]`. -/
theorem xyz_mem_homogeneousSubmodule_three :
    (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) k) ∈
      MvPolynomial.homogeneousSubmodule (Fin 3) k 3 := by
  rw [mem_homogeneousSubmodule]
  exact ((isHomogeneous_X k (0 : Fin 3)).mul (isHomogeneous_X k (1 : Fin 3))).mul
    (isHomogeneous_X k (2 : Fin 3))

/-- The open torus `D₊(X₀ X₁ X₂)` is dense in `ℙ²_k`. -/
theorem dense_basicOpen_xyz :
    Dense (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) k) (X 0 * X 1 * X 2) :
      Set (Proj (MvPolynomial.homogeneousSubmodule (Fin 3) k))) := by
  refine (Proj.basicOpen (P2Grading k) (X 0 * X 1 * X 2)).isOpen.dense ?_
  refine ⟨⟨⊥, Ideal.isPrime_bot, fun h ↦ ?_⟩, ?_⟩
  · have hx : (X 0 : P2Ring k) ∈ HomogeneousIdeal.irrelevant (P2Grading k) := by
      rw [HomogeneousIdeal.mem_irrelevant_iff]
      exact DirectSum.decompose_of_mem_ne (P2Grading k) (isHomogeneous_X k (0 : Fin 3)) (by decide)
    exact X_ne_zero (0 : Fin 3) (h hx)
  · change X 0 * X 1 * X 2 ∉ (⊥ : HomogeneousIdeal (P2Grading k))
    change (X 0 * X 1 * X 2 : P2Ring k) ≠ 0
    exact mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) (X_ne_zero 2)

/-- The induced ring endomorphism on the homogeneous coordinate ring of the open torus
`D₊(X₀ X₁ X₂) ⊆ ℙ²_k`. -/
noncomputable def cremonaAwayHom :
    HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 3) k) (X 0 * X 1 * X 2) →+*
    HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 3) k) (X 0 * X 1 * X 2) :=
  HomogeneousLocalization.mapScale (P2Grading k) (P2Grading k)
    (.powers (X 0 * X 1 * X 2)) (.powers (X 0 * X 1 * X 2))
    (cremonaPolyHom k) 2
    (by
      rw [Submonoid.powers_le, Submonoid.mem_comap, cremonaPolyHom_xyz]
      exact ⟨2, rfl⟩)
    (cremonaPolyHom_mem_homogeneousSubmodule k)

/-- Definitional expansion of `cremonaAwayHom`. -/
theorem cremonaAwayHom_def :
    cremonaAwayHom k =
      HomogeneousLocalization.mapScale
        (MvPolynomial.homogeneousSubmodule (Fin 3) k)
        (MvPolynomial.homogeneousSubmodule (Fin 3) k)
        (.powers (X 0 * X 1 * X 2)) (.powers (X 0 * X 1 * X 2))
        (cremonaPolyHom k) 2
        (by
          rw [Submonoid.powers_le, Submonoid.mem_comap, cremonaPolyHom_xyz]
          exact ⟨2, rfl⟩)
        (cremonaPolyHom_mem_homogeneousSubmodule k) := by
  rfl

/-- `cremonaAwayHom k` is an involution on the coordinate ring of the torus `D₊(X₀ X₁ X₂)`. -/
@[simp, grind =]
theorem cremonaAwayHom_comp_self :
    (cremonaAwayHom k).comp (cremonaAwayHom k) = RingHom.id _ := by
  ext z
  obtain ⟨x, rfl⟩ := HomogeneousLocalization.mk_surjective z
  rw [RingHom.comp_apply, RingHom.id_apply]
  simp only [cremonaAwayHom_def, HomogeneousLocalization.mapScale_mk,
    HomogeneousLocalization.val_mk,
    cremonaPolyHom_comp_self_of_mem k x.2.2, cremonaPolyHom_comp_self_of_mem k x.3.2]
  simp only [Localization.mk_eq_mk', IsLocalization.eq]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul]
  ring

/-- The involutive ring automorphism of the coordinate ring of `D₊(X₀ X₁ X₂)` induced by the plane
Cremona transformation. -/
noncomputable def cremonaAwayEquiv :
    HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 3) k) (X 0 * X 1 * X 2) ≃+*
    HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 3) k) (X 0 * X 1 * X 2) :=
  RingEquiv.ofRingHom (cremonaAwayHom k) (cremonaAwayHom k)
    (cremonaAwayHom_comp_self k) (cremonaAwayHom_comp_self k)

/-- Coercing `cremonaAwayEquiv k` to a ring homomorphism yields `cremonaAwayHom k`. -/
@[simp, grind =]
theorem coe_cremonaAwayEquiv :
    (cremonaAwayEquiv k :
      HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 3) k) (X 0 * X 1 * X 2)
        →+*
      HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 3) k)
        (X 0 * X 1 * X 2)) = cremonaAwayHom k := by
  rfl

/-- `cremonaAwayEquiv k` is its own inverse. -/
@[simp, grind =]
theorem cremonaAwayEquiv_symm : (cremonaAwayEquiv k).symm = cremonaAwayEquiv k := by
  rfl

/-- The plane Cremona partial isomorphism on the dense open torus `D₊(X₀ X₁ X₂) ⊆ ℙ²_k`. -/
@[expose]
noncomputable def cremonaPartialIso :
    (Proj (MvPolynomial.homogeneousSubmodule (Fin 3) k)).PartialIso
      (Proj (MvPolynomial.homogeneousSubmodule (Fin 3) k)) where
  source := Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) k) (X 0 * X 1 * X 2)
  target := Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) k) (X 0 * X 1 * X 2)
  dense_source := dense_basicOpen_xyz k
  dense_target := dense_basicOpen_xyz k
  iso :=
    let b := Proj.basicOpenIsoSpec (MvPolynomial.homogeneousSubmodule (Fin 3) k) (X 0 * X 1 * X 2)
      (xyz_mem_homogeneousSubmodule_three k) (by decide)
    let ψ : CommRingCat.of _ ⟶ CommRingCat.of _ := CommRingCat.ofHom (cremonaAwayHom k)
    have hψ : ψ ≫ ψ = 𝟙 _ := CommRingCat.hom_ext (cremonaAwayHom_comp_self k)
    have hid : (b.hom ≫ Spec.map ψ ≫ b.inv) ≫ b.hom ≫ Spec.map ψ ≫ b.inv = 𝟙 _ := by
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← Spec.map_comp_assoc, hψ,
        Spec.map_id, Category.id_comp, Iso.hom_inv_id]
    { hom := b.hom ≫ Spec.map ψ ≫ b.inv
      inv := b.hom ≫ Spec.map ψ ≫ b.inv
      hom_inv_id := hid
      inv_hom_id := hid }

/-- The source open of `cremonaPartialIso k` is the torus `D₊(X₀ X₁ X₂)`. -/
@[simp, grind =]
theorem cremonaPartialIso_source :
    (cremonaPartialIso k).source =
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) k) (X 0 * X 1 * X 2) := by
  rfl

/-- The target open of `cremonaPartialIso k` is the torus `D₊(X₀ X₁ X₂)`. -/
@[simp, grind =]
theorem cremonaPartialIso_target :
    (cremonaPartialIso k).target =
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) k) (X 0 * X 1 * X 2) := by
  rfl

/-- The forward morphism of `(cremonaPartialIso k).iso` on `D₊(X₀ X₁ X₂)` is induced by
`cremonaAwayHom k`. -/
theorem cremonaPartialIso_iso_hom :
    (cremonaPartialIso k).iso.hom =
      (Proj.basicOpenIsoSpec (MvPolynomial.homogeneousSubmodule (Fin 3) k) (X 0 * X 1 * X 2)
        (xyz_mem_homogeneousSubmodule_three k) (by decide)).hom ≫
      Spec.map (CommRingCat.ofHom (cremonaAwayHom k)) ≫
      (Proj.basicOpenIsoSpec (MvPolynomial.homogeneousSubmodule (Fin 3) k) (X 0 * X 1 * X 2)
        (xyz_mem_homogeneousSubmodule_three k) (by decide)).inv := by
  rfl

/-- The inverse morphism of `(cremonaPartialIso k).iso` on `D₊(X₀ X₁ X₂)` is induced by
`cremonaAwayHom k`. -/
theorem cremonaPartialIso_iso_inv :
    (cremonaPartialIso k).iso.inv =
      (Proj.basicOpenIsoSpec (MvPolynomial.homogeneousSubmodule (Fin 3) k) (X 0 * X 1 * X 2)
        (xyz_mem_homogeneousSubmodule_three k) (by decide)).hom ≫
      Spec.map (CommRingCat.ofHom (cremonaAwayHom k)) ≫
      (Proj.basicOpenIsoSpec (MvPolynomial.homogeneousSubmodule (Fin 3) k) (X 0 * X 1 * X 2)
        (xyz_mem_homogeneousSubmodule_three k) (by decide)).inv := by
  rfl

/-- `cremonaPartialIso k` is its own symmetric inverse. -/
@[simp, grind =]
theorem cremonaPartialIso_symm : (cremonaPartialIso k).symm = cremonaPartialIso k := by
  rfl

/-- The partial map `[X₀ : X₁ : X₂] ↦ [1/X₀ : 1/X₁ : 1/X₂]` defined on the dense open torus
`D₊(X₀ X₁ X₂) ⊆ ℙ²_k`. -/
@[expose]
noncomputable def cremonaPartialMap :
    (Proj (MvPolynomial.homogeneousSubmodule (Fin 3) k)).PartialMap
      (Proj (MvPolynomial.homogeneousSubmodule (Fin 3) k)) where
  domain := Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) k) (X 0 * X 1 * X 2)
  dense_domain := dense_basicOpen_xyz k
  hom :=
    (Proj.basicOpenIsoSpec (MvPolynomial.homogeneousSubmodule (Fin 3) k) (X 0 * X 1 * X 2)
      (xyz_mem_homogeneousSubmodule_three k) (by decide)).hom ≫
    Spec.map (CommRingCat.ofHom (cremonaAwayHom k)) ≫
    Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 3) k) (X 0 * X 1 * X 2)
      (xyz_mem_homogeneousSubmodule_three k) (by decide)

/-- The domain of `cremonaPartialMap k` is the torus `D₊(X₀ X₁ X₂)`. -/
@[simp, grind =]
theorem cremonaPartialMap_domain :
    (cremonaPartialMap k).domain =
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) k) (X 0 * X 1 * X 2) := by
  rfl

/-- The underlying morphism of `cremonaPartialMap k` on `D₊(X₀ X₁ X₂)` is induced by
`cremonaAwayHom k`. -/
theorem cremonaPartialMap_hom :
    (cremonaPartialMap k).hom =
      (Proj.basicOpenIsoSpec (MvPolynomial.homogeneousSubmodule (Fin 3) k) (X 0 * X 1 * X 2)
        (xyz_mem_homogeneousSubmodule_three k) (by decide)).hom ≫
      Spec.map (CommRingCat.ofHom (cremonaAwayHom k)) ≫
      Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 3) k) (X 0 * X 1 * X 2)
        (xyz_mem_homogeneousSubmodule_three k) (by decide) := by
  rfl

/-- The underlying partial map of `cremonaPartialIso k` coincides with `cremonaPartialMap k`. -/
@[simp, grind =]
theorem cremonaPartialIso_toPartialMap :
    (cremonaPartialIso k).toPartialMap = cremonaPartialMap k := by
  refine PartialMap.ext _ _ rfl ?_
  simp only [PartialIso.toPartialMap, cremonaPartialIso, cremonaPartialMap,
    Scheme.isoOfEq_rfl, Iso.refl_hom, Category.id_comp, Proj.awayι, Category.assoc]

/-- The plane Cremona partial isomorphism commutes with the structure morphism `ℙ²_k ⟶ Spec k`. -/
theorem cremonaPartialIso_isOver_projPlaneToSpec :
    (cremonaPartialIso k).IsOver (projPlaneToSpec k) (projPlaneToSpec k) := by
  change (cremonaPartialIso k).iso.hom ≫ (cremonaPartialIso k).target.ι ≫ projPlaneToSpec k =
    (cremonaPartialIso k).source.ι ≫ projPlaneToSpec k
  dsimp only [cremonaPartialIso]
  rw [projPlaneToSpec_def]
  have hι : (Proj.basicOpen (P2Grading k) (X 0 * X 1 * X 2)).ι =
      (Proj.basicOpenIsoSpec (P2Grading k) (X 0 * X 1 * X 2)
        (xyz_mem_homogeneousSubmodule_three k) (by decide)).hom ≫
      Proj.awayι (P2Grading k) (X 0 * X 1 * X 2)
        (xyz_mem_homogeneousSubmodule_three k) (by decide) := by
    rw [Proj.awayι, Iso.hom_inv_id_assoc]
  conv_rhs => rw [hι]
  have haway :
      (Proj.basicOpenIsoSpec (P2Grading k) (X 0 * X 1 * X 2)
        (xyz_mem_homogeneousSubmodule_three k) (by decide)).inv ≫
      (Proj.basicOpen (P2Grading k) (X 0 * X 1 * X 2)).ι =
      Proj.awayι (P2Grading k) (X 0 * X 1 * X 2)
        (xyz_mem_homogeneousSubmodule_three k) (by decide) := rfl
  simp only [Category.assoc]
  rw [← Category.assoc (Proj.basicOpenIsoSpec _ _ _ _).inv, haway]
  simp only [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 3
  refine RingHom.ext fun c ↦ ?_
  change cremonaAwayHom k (HomogeneousLocalization.fromZeroRingHom (P2Grading k)
      (.powers (X 0 * X 1 * X 2)) (algebraMap k (P2Grading k 0) c)) =
    HomogeneousLocalization.fromZeroRingHom (P2Grading k)
      (.powers (X 0 * X 1 * X 2)) (algebraMap k (P2Grading k 0) c)
  rw [cremonaAwayHom_def, HomogeneousLocalization.mapScale_fromZeroRingHom]
  congr 1
  exact Subtype.ext (cremonaPolyHom_C k c)

/-- The plane Cremona rational map `ℙ²_k ⤏ ℙ²_k`, sending
`[X₀ : X₁ : X₂] ↦ [1/X₀ : 1/X₁ : 1/X₂]`. -/
noncomputable def cremonaRationalMap :
    Proj (MvPolynomial.homogeneousSubmodule (Fin 3) k) ⤏
      Proj (MvPolynomial.homogeneousSubmodule (Fin 3) k) :=
  (cremonaPartialMap k).toRationalMap

/-- Definitional expansion of `cremonaRationalMap`. -/
theorem cremonaRationalMap_def :
    cremonaRationalMap k = (cremonaPartialMap k).toRationalMap := by
  rfl

/-- `cremonaRationalMap k` is represented by the partial isomorphism `cremonaPartialIso k`. -/
@[simp, grind =]
theorem cremonaPartialIso_toRationalMap :
    (cremonaPartialIso k).toRationalMap = cremonaRationalMap k := by
  rw [PartialIso.toRationalMap, cremonaPartialIso_toPartialMap, cremonaRationalMap_def]

/-- The plane Cremona rational map is birational. -/
instance isBirational_cremonaRationalMap : (cremonaRationalMap k).IsBirational :=
  ⟨cremonaPartialIso k, cremonaPartialIso_toRationalMap k⟩

/-- The birational inverse of the plane Cremona rational map is itself. -/
@[simp, grind =]
theorem cremonaRationalMap_inv : (cremonaRationalMap k).inv = cremonaRationalMap k := by
  rw [RationalMap.inv_eq_of_toRationalMap_eq (cremonaPartialIso_toRationalMap k),
    cremonaPartialIso_symm, cremonaPartialIso_toRationalMap]

/-- Composing the plane Cremona rational map with itself yields the identity rational map on
`ℙ²_k`. -/
@[simp, grind =]
theorem cremonaRationalMap_comp_self :
    (cremonaRationalMap k).comp (cremonaRationalMap k) =
      RationalMap.id (Proj (MvPolynomial.homogeneousSubmodule (Fin 3) k)) := by
  simpa only [cremonaRationalMap_inv] using RationalMap.comp_inv (cremonaRationalMap k)

/-- The plane Cremona rational map is a `Spec k`-rational map under `projPlaneToSpec k`. -/
theorem cremonaRationalMap_isOver_spec :
    (cremonaRationalMap k).IsOver (projPlaneToSpec k) (projPlaneToSpec k) := by
  let _ : Scheme.Over (Proj (MvPolynomial.homogeneousSubmodule (Fin 3) k)) (Spec (.of k)) :=
    ⟨projPlaneToSpec k⟩
  rw [← cremonaPartialIso_toRationalMap k]
  exact ((cremonaPartialIso k).isOver_toRationalMap_iff_of_isSeparated (S := Spec (.of k))).mpr
    (cremonaPartialIso_isOver_projPlaneToSpec k)

end CremonaSetup

/-! ### Homogeneous ray points and the three coordinate points of `ℙ²_k` -/

section CoordinatePoints

attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type u) [Field k]

private noncomputable def evalHomogeneous (v : Fin 3 → k) :
    P2Ring k →+* MvPolynomial Unit k :=
  (MvPolynomial.aeval (fun i ↦ C (v i) * X ())).toRingHom

private lemma evalHomogeneous_isHomogeneous (v : Fin 3 → k) {d : ℕ} {f : P2Ring k}
    (hf : f ∈ P2Grading k d) : evalHomogeneous k v f ∈ homogeneousSubmodule Unit k d := by
  rw [mem_homogeneousSubmodule] at hf ⊢
  have h1 : ∀ i : Fin 3, (C (v i) * X () : MvPolynomial Unit k).IsHomogeneous 1 := fun i ↦ by
    simpa only [zero_add] using (isHomogeneous_C (σ := Unit) (v i)).mul (isHomogeneous_X k ())
  simpa only [evalHomogeneous, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, one_mul] using
    hf.aeval _ h1

private lemma isHomogeneous_ker_evalHomogeneous (v : Fin 3 → k) :
    (RingHom.ker (evalHomogeneous k v)).IsHomogeneous (P2Grading k) := by
  classical
  intro d f hf
  rw [RingHom.mem_ker] at hf ⊢
  have h0 : GradedRing.proj (homogeneousSubmodule Unit k) d (evalHomogeneous k v f) = 0 := by
    simp only [hf, GradedRing.proj_apply, DirectSum.decompose_zero, DirectSum.zero_apply,
      ZeroMemClass.coe_zero]
  conv_lhs at h0 =>
    rw [← DirectSum.sum_support_decompose (P2Grading k) f, map_sum, map_sum]
  rw [Finset.sum_eq_single d] at h0
  · rwa [GradedRing.proj_apply, DirectSum.decompose_of_mem_same _
      (evalHomogeneous_isHomogeneous k v (SetLike.coe_mem _))] at h0
  · intro b _ hbd
    rw [GradedRing.proj_apply]
    exact DirectSum.decompose_of_mem_ne _
      (evalHomogeneous_isHomogeneous k v (SetLike.coe_mem _)) hbd
  · intro hd
    have : (DirectSum.decompose (P2Grading k) f d : P2Ring k) = 0 := by
      simpa using DFinsupp.notMem_support_iff.mp hd
    simp only [this, map_zero]

/-- The point `[v₀ : v₁ : v₂] ∈ ℙ²_k` associated to a nonzero vector `v : Fin 3 → k`, defined as
the homogeneous prime kernel of ray evaluation `f ↦ f(v₀ T, v₁ T, v₂ T)`. -/
noncomputable def projPlanePoint (v : Fin 3 → k) (hv : v ≠ 0) :
    Proj (MvPolynomial.homogeneousSubmodule (Fin 3) k) where
  asHomogeneousIdeal := ⟨RingHom.ker (evalHomogeneous k v), isHomogeneous_ker_evalHomogeneous k v⟩
  isPrime := RingHom.ker_isPrime _
  not_irrelevant_le := by
    intro h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have hx : (X i : P2Ring k) ∈ HomogeneousIdeal.irrelevant (P2Grading k) := by
      rw [HomogeneousIdeal.mem_irrelevant_iff]
      exact DirectSum.decompose_of_mem_ne (P2Grading k) (isHomogeneous_X k i) (by decide)
    have hker : evalHomogeneous k v (X i) = 0 := h hx
    simp only [evalHomogeneous, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
      mul_eq_zero, C_eq_zero, X_ne_zero, or_false] at hker
    exact hi hker

/-- Membership of a polynomial in the homogeneous prime ideal of `projPlanePoint k v hv`. -/
theorem mem_projPlanePoint_iff (v : Fin 3 → k) (hv : v ≠ 0) (f : MvPolynomial (Fin 3) k) :
    f ∈ (projPlanePoint k v hv).asHomogeneousIdeal ↔
      MvPolynomial.aeval (fun i ↦ C (v i) * X () : Fin 3 → MvPolynomial Unit k) f = 0 :=
  Iff.rfl

/-- `X i` lies in the prime ideal of `projPlanePoint k v hv` iff `v i = 0`. -/
@[simp, grind =]
theorem X_mem_projPlanePoint_iff (v : Fin 3 → k) (hv : v ≠ 0) (i : Fin 3) :
    (X i : MvPolynomial (Fin 3) k) ∈ (projPlanePoint k v hv).asHomogeneousIdeal ↔ v i = 0 := by
  simp only [mem_projPlanePoint_iff, aeval_X, mul_eq_zero, C_eq_zero, X_ne_zero, or_false]

private lemma pi_single_one_ne_zero (j : Fin 3) : (Pi.single j (1 : k) : Fin 3 → k) ≠ 0 := by
  intro h
  have := congrFun h j
  simp only [Pi.single_eq_same, Pi.zero_apply, one_ne_zero] at this

/-- The `j`-th coordinate point `p_j ∈ ℙ²_k` (`p₀ = [1:0:0]`, `p₁ = [0:1:0]`, `p₂ = [0:0:1]`). -/
noncomputable def projPlaneCoordPoint (j : Fin 3) :
    Proj (MvPolynomial.homogeneousSubmodule (Fin 3) k) :=
  projPlanePoint k (Pi.single j 1) (pi_single_one_ne_zero k j)

/-- Definitional expansion of `projPlaneCoordPoint`. -/
theorem projPlaneCoordPoint_def (j : Fin 3) :
    projPlaneCoordPoint k j =
      projPlanePoint k (Pi.single j (1 : k) : Fin 3 → k)
        (by
          intro h
          have hj : (1 : k) = 0 := by
            simpa only [Pi.single_eq_same, Pi.zero_apply] using congrFun h j
          exact one_ne_zero hj) := by
  rfl

/-- `X i` lies in the prime ideal of `projPlaneCoordPoint k j` iff `i ≠ j`. -/
@[simp, grind =]
theorem X_mem_projPlaneCoordPoint_iff (j i : Fin 3) :
    (X i : MvPolynomial (Fin 3) k) ∈ (projPlaneCoordPoint k j).asHomogeneousIdeal ↔ i ≠ j := by
  rw [projPlaneCoordPoint_def, X_mem_projPlanePoint_iff]
  by_cases h : i = j
  · subst h
    simp only [Pi.single_eq_same, one_ne_zero, ne_eq, not_true_eq_false]
  · simp only [Pi.single_eq_of_ne h, ne_eq, h, not_false_eq_true]

/-- The three coordinate points `p₀, p₁, p₂ ∈ ℙ²_k` are pairwise distinct. -/
theorem projPlaneCoordPoint_injective : Function.Injective (projPlaneCoordPoint k) := by
  intro i j hij
  by_contra hne
  have hmem : (X i : P2Ring k) ∈ (projPlaneCoordPoint k j).asHomogeneousIdeal :=
    (X_mem_projPlaneCoordPoint_iff k j i).mpr hne
  rw [← hij, X_mem_projPlaneCoordPoint_iff] at hmem
  exact hmem rfl

/-- The homogeneous prime ideal of the `j`-th coordinate point `p_j ∈ ℙ²_k` is generated by the
variables `{X_i | i ≠ j}`. -/
theorem projPlaneCoordPoint_asIdeal_eq_span (j : Fin 3) :
    (projPlaneCoordPoint k j).asHomogeneousIdeal.toIdeal =
      Ideal.span {f : MvPolynomial (Fin 3) k | ∃ i : Fin 3, i ≠ j ∧ f = X i} := by
  classical
  set I : Ideal (P2Ring k) := Ideal.span {f : P2Ring k | ∃ i : Fin 3, i ≠ j ∧ f = X i}
  apply le_antisymm
  · intro f hf
    let S₁ : Finset (Fin 3 →₀ ℕ) := f.support.filter (fun m ↦ ∀ i ≠ j, m i = 0)
    let S₂ : Finset (Fin 3 →₀ ℕ) := f.support.filter (fun m ↦ ¬ ∀ i ≠ j, m i = 0)
    have hf_split : f =
        (∑ m ∈ S₁, monomial m (f.coeff m)) + ∑ m ∈ S₂, monomial m (f.coeff m) := by
      conv_lhs => rw [f.as_sum]
      exact (Finset.sum_filter_add_sum_filter_not f.support _ _).symm
    have hS₂_mem : (∑ m ∈ S₂, monomial m (f.coeff m)) ∈ I := by
      refine Ideal.sum_mem I fun m hm ↦ ?_
      have hne : ∃ i, i ≠ j ∧ m i ≠ 0 := by
        have h := (Finset.mem_filter.mp hm).2
        push Not at h
        exact h
      obtain ⟨i, hij, hmi⟩ := hne
      have hX_mem : (X i : P2Ring k) ∈ I := Ideal.subset_span ⟨i, hij, rfl⟩
      have hdvd : X i ∣ monomial m (f.coeff m) := by
        refine ⟨monomial (m - Finsupp.single i 1) (f.coeff m), ?_⟩
        rw [X, MvPolynomial.monomial_mul_monomial, one_mul, add_comm]
        refine congrArg (fun e ↦ monomial e (f.coeff m)) ?_
        ext t
        simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_apply]
        split_ifs with ht
        · subst ht; omega
        · omega
      obtain ⟨q, hq⟩ := hdvd
      rw [hq]
      exact Ideal.mul_mem_right q I hX_mem
    have hS₂_ker : evalHomogeneous k (Pi.single j 1) (∑ m ∈ S₂, monomial m (f.coeff m)) = 0 := by
      have hle : I ≤ (projPlaneCoordPoint k j).asHomogeneousIdeal.toIdeal := by
        rw [Ideal.span_le]
        rintro _ ⟨i, hij, rfl⟩
        exact (X_mem_projPlaneCoordPoint_iff k j i).mpr hij
      exact hle hS₂_mem
    have hS₁_ker : evalHomogeneous k (Pi.single j 1) (∑ m ∈ S₁, monomial m (f.coeff m)) = 0 := by
      have hf0 : evalHomogeneous k (Pi.single j 1) f = 0 := hf
      rw [hf_split, map_add, hS₂_ker, add_zero] at hf0
      exact hf0
    have hS₁_zero : (∑ m ∈ S₁, monomial m (f.coeff m)) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm_zero : ∀ i ≠ j, m i = 0 := (Finset.mem_filter.mp hm).2
      have hterm : ∀ n ∈ S₁, evalHomogeneous k (Pi.single j 1) (monomial n (f.coeff n)) =
          monomial (Finsupp.single () (n j)) (f.coeff n) := by
        intro n hn
        have hn_zero : ∀ i ≠ j, n i = 0 := (Finset.mem_filter.mp hn).2
        have hn_eq : n = Finsupp.single j (n j) := by
          ext i
          by_cases hij : i = j
          · subst hij; simp
          · simp [hn_zero i hij, hij]
        rw [hn_eq, evalHomogeneous, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_monomial,
          Finsupp.prod_single_index (by simp only [pow_zero])]
        simp only [Pi.single_eq_same, C_1, one_mul, algebraMap_eq, C_mul_X_pow_eq_monomial,
          Finsupp.single_eq_same]
      have hcoeff :=
        congrArg (fun p : MvPolynomial Unit k ↦ p.coeff (Finsupp.single () (m j))) hS₁_ker
      rw [map_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
        Finset.sum_congr rfl hterm, coeff_sum] at hcoeff
      rw [Finset.sum_eq_single m] at hcoeff
      · rw [coeff_monomial] at hcoeff
        simp only [↓reduceIte] at hcoeff
        rw [hcoeff, map_zero]
      · intro n hn hnm
        rw [coeff_monomial]
        have hne : Finsupp.single () (n j) ≠ Finsupp.single () (m j) := by
          intro hsingle
          have hnj : n j = m j := by
            have := congrArg (fun g : Unit →₀ ℕ ↦ g ()) hsingle
            simpa using this
          apply hnm
          ext i
          by_cases hij : i = j
          · subst hij; exact hnj
          · rw [(Finset.mem_filter.mp hn).2 i hij, hm_zero i hij]
        simp only [hne, ↓reduceIte]
      · intro hnot; exact absurd hm hnot
    rw [hf_split, hS₁_zero, zero_add]
    exact hS₂_mem
  · rw [Ideal.span_le]
    rintro _ ⟨i, hij, rfl⟩
    exact (X_mem_projPlaneCoordPoint_iff k j i).mpr hij

/-- `p₀` corresponds to the homogeneous prime ideal `(X₁, X₂)`. -/
theorem projPlaneCoordPoint_zero_asIdeal :
    (projPlaneCoordPoint k 0).asHomogeneousIdeal.toIdeal =
      Ideal.span {(X 1 : MvPolynomial (Fin 3) k), X 2} := by
  rw [projPlaneCoordPoint_asIdeal_eq_span]
  congr 1
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    fin_cases i
    · exact absurd rfl hi
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩

/-- `p₁` corresponds to the homogeneous prime ideal `(X₀, X₂)`. -/
theorem projPlaneCoordPoint_one_asIdeal :
    (projPlaneCoordPoint k 1).asHomogeneousIdeal.toIdeal =
      Ideal.span {(X 0 : MvPolynomial (Fin 3) k), X 2} := by
  rw [projPlaneCoordPoint_asIdeal_eq_span]
  congr 1
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact absurd rfl hi
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩

/-- `p₂` corresponds to the homogeneous prime ideal `(X₀, X₁)`. -/
theorem projPlaneCoordPoint_two_asIdeal :
    (projPlaneCoordPoint k 2).asHomogeneousIdeal.toIdeal =
      Ideal.span {(X 0 : MvPolynomial (Fin 3) k), X 1} := by
  rw [projPlaneCoordPoint_asIdeal_eq_span]
  congr 1
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hi
  · rintro (rfl | rfl)
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩

end CoordinatePoints

/-! ### Maximal domain of definition and indeterminacy locus of the plane Cremona map -/

section CremonaDomain

attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type u) [Field k]

private lemma exists_mem_basicOpen_X (p : Proj (P2Grading k)) :
    ∃ r : Fin 3, p ∈ Proj.basicOpen (P2Grading k) (X r) := by
  by_contra! h
  apply p.not_irrelevant_le
  intro f hf
  rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply] at hf
  let π : P2Ring k →ₐ[k] P2Ring k ⧸ p.asHomogeneousIdeal.toIdeal :=
    Ideal.Quotient.mkₐ k p.asHomogeneousIdeal.toIdeal
  have hπX : ∀ i, π (X i) = 0 :=
    fun i ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (by simpa [Proj.mem_basicOpen] using h i)
  have hcomp : (Algebra.ofId k _).comp (MvPolynomial.aeval (0 : Fin 3 → k)) = π := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.coe_comp, aeval_eq_eval, eval_zero, Function.comp_apply, constantCoeff_X,
      map_zero, hπX i]
  have h0 : MvPolynomial.aeval (0 : Fin 3 → k) f = 0 := by
    classical
    rw [← DirectSum.sum_support_decompose (P2Grading k) f, map_sum]
    apply Finset.sum_eq_zero
    intro d _
    rcases eq_or_ne d 0 with rfl | hd0
    · rw [hf, map_zero]
    · let g : P2Ring k := DirectSum.decompose (P2Grading k) f d
      have hmem : g.IsHomogeneous d := (mem_homogeneousSubmodule _ _).mp (SetLike.coe_mem _)
      change (MvPolynomial.aeval (0 : Fin 3 → k)) g = 0
      rw [g.as_sum, map_sum]
      apply Finset.sum_eq_zero
      intro s hs
      have hcs : g.coeff s ≠ 0 := mem_support_iff.mp hs
      obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
        by_contra! hs0
        have hs_eq : s = 0 := by ext j; exact hs0 j
        subst hs_eq
        exact hd0 (hmem hcs).symm
      rw [aeval_monomial, Finsupp.prod]
      simp only [Pi.zero_apply]
      rw [Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi) (zero_pow hi), mul_zero]
  have hπf : π f = 0 := by
    rw [← hcomp]
    change Algebra.ofId k _ (MvPolynomial.aeval (0 : Fin 3 → k) f) = 0
    rw [h0, map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mp hπf

private lemma unit_isHomogeneous_eq {d : ℕ} {g : MvPolynomial Unit k}
    (hg : g.IsHomogeneous d) : g = C (g.coeff (Finsupp.single () d)) * X () ^ d := by
  ext m
  have hm : m = Finsupp.single () (m ()) := by
    ext
    simp only [PUnit.default_eq_unit, Finsupp.single_eq_same]
  rw [hm]
  by_cases hmd : m () = d
  · rw [hmd, coeff_C_mul, coeff_X_pow]
    simp only [↓reduceIte, mul_one]
  · rw [coeff_C_mul, coeff_X_pow]
    have hne_s : Finsupp.single () d ≠ Finsupp.single () (m ()) :=
      fun h ↦ hmd (by simpa using h.symm)
    simp only [hne_s, ↓reduceIte, mul_zero]
    by_contra hne
    have hdeg := hg hne
    simp only [Finsupp.weight_apply, Finsupp.sum_single_index, Pi.one_apply, smul_eq_mul,
      mul_one] at hdeg
    exact hmd hdeg

private lemma eq_projPlaneCoordPoint_of_mem (p : Proj (P2Grading k)) (j : Fin 3)
    (hxj : X j ∉ p.asHomogeneousIdeal) (hxi : ∀ i ≠ j, X i ∈ p.asHomogeneousIdeal) :
    p = projPlaneCoordPoint k j := by
  classical
  apply ProjectiveSpectrum.ext
  apply HomogeneousIdeal.ext
  have : p.asHomogeneousIdeal.toIdeal.IsPrime := p.isPrime
  let π : P2Ring k →ₐ[k] P2Ring k ⧸ p.asHomogeneousIdeal.toIdeal :=
    Ideal.Quotient.mkₐ k p.asHomogeneousIdeal.toIdeal
  let ψ : MvPolynomial Unit k →ₐ[k] P2Ring k ⧸ p.asHomogeneousIdeal.toIdeal :=
    MvPolynomial.aeval (fun _ ↦ π (X j))
  have hcomp :
      ψ.comp (MvPolynomial.aeval (fun i ↦ C (Pi.single (M := fun _ ↦ k) j (1 : k) i) * X ())) =
        π := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, aeval_X, map_mul, ψ]
    rcases eq_or_ne i j with rfl | hij
    · simp only [Pi.single_eq_same, map_one, one_mul]
    · simp only [Pi.single_eq_of_ne hij, map_zero, zero_mul]
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr (hxi i hij)).symm
  have hle1 : RingHom.ker (evalHomogeneous k (Pi.single j 1)) ≤ p.asHomogeneousIdeal.toIdeal := by
    intro f hf
    rw [RingHom.mem_ker] at hf
    have : π f = 0 := by
      rw [← hcomp]
      change ψ (evalHomogeneous k (Pi.single j 1) f) = 0
      rw [hf, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mp this
  apply le_antisymm _ hle1
  intro f hf
  rw [← DirectSum.sum_support_decompose (P2Grading k) f]
  apply Submodule.sum_mem
  intro d _
  have hdf : (DirectSum.decompose (P2Grading k) f d : P2Ring k) ∈ p.asHomogeneousIdeal.toIdeal :=
    p.asHomogeneousIdeal.isHomogeneous d hf
  rw [RingHom.mem_ker]
  have hg : (evalHomogeneous k (Pi.single j 1)
      (DirectSum.decompose (P2Grading k) f d : P2Ring k)).IsHomogeneous d :=
    evalHomogeneous_isHomogeneous k (Pi.single j 1) (SetLike.coe_mem _)
  rw [unit_isHomogeneous_eq k hg]
  have hπ0 : π (DirectSum.decompose (P2Grading k) f d : P2Ring k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hdf
  rw [← hcomp] at hπ0
  change ψ (evalHomogeneous k (Pi.single j 1)
    (DirectSum.decompose (P2Grading k) f d : P2Ring k)) = 0 at hπ0
  rw [unit_isHomogeneous_eq k hg, map_mul, map_pow] at hπ0
  have hxj_ne : ψ (X ()) ≠ 0 := by
    rw [show ψ (X ()) = π (X j) from aeval_X _ ()]
    exact fun h0 ↦ hxj (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  replace hπ0 := (mul_eq_zero.mp hπ0).resolve_right (pow_ne_zero d hxj_ne)
  simp only [ψ, aeval_C] at hπ0
  replace hπ0 := (map_eq_zero_iff _ (RingHom.injective _)).mp hπ0
  rw [hπ0, map_zero, zero_mul]

private lemma xyz_eq_chart_mul (m : Fin 3) :
    (X 0 * X 1 * X 2 : P2Ring k) = cremonaPolyHom k (X m) * X m := by
  fin_cases m <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      cremonaPolyHom_X_zero, cremonaPolyHom_X_one, cremonaPolyHom_X_two] <;>
    ring

private lemma xyz_eq_mul_chart (m : Fin 3) :
    (X 0 * X 1 * X 2 : P2Ring k) = X m * cremonaPolyHom k (X m) := by
  rw [xyz_eq_chart_mul k m, mul_comm]

private lemma basicOpen_xyz_le_chart (m : Fin 3) :
    Proj.basicOpen (P2Grading k) (X 0 * X 1 * X 2) ≤
      Proj.basicOpen (P2Grading k) (cremonaPolyHom k (X m)) :=
  Proj.basicOpen_mono _ _ _ ⟨X m, xyz_eq_chart_mul k m⟩

private noncomputable def cremonaChartAwayHom (m : Fin 3) :
    HomogeneousLocalization.Away (P2Grading k) (X m) →+*
    HomogeneousLocalization.Away (P2Grading k) (cremonaPolyHom k (X m)) :=
  HomogeneousLocalization.mapScale (P2Grading k) (P2Grading k)
    (.powers (X m)) (.powers (cremonaPolyHom k (X m)))
    (cremonaPolyHom k) 2
    (by
      rw [Submonoid.powers_le, Submonoid.mem_comap]
      exact ⟨1, pow_one _⟩)
    (cremonaPolyHom_mem_homogeneousSubmodule k)

private lemma X_mem_P2Grading_one (m : Fin 3) : (X m : P2Ring k) ∈ P2Grading k 1 :=
  (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X k m)

private noncomputable def cremonaChartPartialMap (m : Fin 3) :
    (Proj (P2Grading k)).PartialMap (Proj (P2Grading k)) where
  domain := Proj.basicOpen (P2Grading k) (cremonaPolyHom k (X m))
  dense_domain := (dense_basicOpen_xyz k).mono (basicOpen_xyz_le_chart k m)
  hom :=
    (Proj.basicOpenIsoSpec (P2Grading k) (cremonaPolyHom k (X m))
      (cremonaPolyHom_mem_homogeneousSubmodule k 1 (X m) (X_mem_P2Grading_one k m))
      (by decide)).hom ≫
    Spec.map (CommRingCat.ofHom (cremonaChartAwayHom k m)) ≫
    Proj.awayι (P2Grading k) (X m) (X_mem_P2Grading_one k m) (by decide)

private lemma cremonaChartAwayHom_comp_awayMap (m : Fin 3) :
    (HomogeneousLocalization.awayMap (P2Grading k) (X_mem_P2Grading_one k m)
      (xyz_eq_chart_mul k m)).comp (cremonaChartAwayHom k m) =
    (cremonaAwayHom k).comp (HomogeneousLocalization.awayMap (P2Grading k)
      (cremonaPolyHom_mem_homogeneousSubmodule k 1 (X m) (X_mem_P2Grading_one k m))
      (xyz_eq_mul_chart k m)) := by
  ext z
  obtain ⟨x, rfl⟩ := HomogeneousLocalization.mk_surjective z
  rcases x with ⟨deg, num, den, n, hdn⟩
  dsimp at hdn
  have hpow : (X m : P2Ring k) ^ n ∈ P2Grading k (n • 1) :=
    SetLike.pow_mem_graded n (X_mem_P2Grading_one k m)
  have hdeg : deg = n • 1 := by
    have hpow' : (X m : P2Ring k) ^ n ∈ P2Grading k deg := by rw [hdn]; exact den.2
    have hne : (X m : P2Ring k) ^ n ≠ 0 := pow_ne_zero n (X_ne_zero m)
    rw [mem_homogeneousSubmodule] at hpow' hpow
    exact DirectSum.degree_eq_of_mem_mem (P2Grading k) hpow' hpow hne
  subst hdeg
  have hden_eq : den = ⟨X m ^ n, hpow⟩ := Subtype.ext hdn.symm
  subst hden_eq
  rw [RingHom.comp_apply, RingHom.comp_apply]
  have hpow2 : cremonaPolyHom k (X m) ^ n ∈ P2Grading k (2 * (n • 1)) := by
    rw [← map_pow]; exact cremonaPolyHom_mem_homogeneousSubmodule k _ _ hpow
  have lhs_eq : cremonaChartAwayHom k m
      (HomogeneousLocalization.Away.mk (P2Grading k) (X_mem_P2Grading_one k m) n num.1 num.2) =
      HomogeneousLocalization.mk (⟨2 * (n • 1), ⟨cremonaPolyHom k num.1,
        cremonaPolyHom_mem_homogeneousSubmodule k _ _ num.2⟩, ⟨cremonaPolyHom k (X m) ^ n, hpow2⟩,
        ⟨n, rfl⟩⟩ : HomogeneousLocalization.NumDenSameDeg (P2Grading k)
          (.powers (cremonaPolyHom k (X m)))) := by
    apply Quotient.sound'
    rw [Setoid.ker_def]
    simp only [HomogeneousLocalization.NumDenSameDeg.embedding, smul_eq_mul, map_pow]
  change (HomogeneousLocalization.awayMap (P2Grading k) (X_mem_P2Grading_one k m)
      (xyz_eq_chart_mul k m)
      (cremonaChartAwayHom k m
        (HomogeneousLocalization.Away.mk (P2Grading k) (X_mem_P2Grading_one k m) n
          num.1 num.2))).val =
    (cremonaAwayHom k (HomogeneousLocalization.awayMap (P2Grading k)
      (cremonaPolyHom_mem_homogeneousSubmodule k 1 (X m) (X_mem_P2Grading_one k m))
      (xyz_eq_mul_chart k m)
      (HomogeneousLocalization.Away.mk (P2Grading k) (X_mem_P2Grading_one k m) n
        num.1 num.2))).val
  rw [lhs_eq, HomogeneousLocalization.val_awayMap_mk, HomogeneousLocalization.awayMap_mk]
  rw [cremonaAwayHom_def, HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mapScale_mk]
  simp only [Localization.mk_eq_mk', IsLocalization.eq]
  refine ⟨1, ?_⟩
  fin_cases m <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, OneMemClass.coe_one,
      one_mul, map_pow, map_mul, cremonaPolyHom_X_zero, cremonaPolyHom_X_one,
      cremonaPolyHom_X_two, smul_eq_mul] <;>
    ring

private lemma cremonaChartPartialMap_toRationalMap (m : Fin 3) :
    (cremonaChartPartialMap k m).toRationalMap = cremonaRationalMap k := by
  rw [cremonaRationalMap_def, PartialMap.toRationalMap_eq_iff]
  refine ⟨Proj.basicOpen (P2Grading k) (X 0 * X 1 * X 2), dense_basicOpen_xyz k,
    basicOpen_xyz_le_chart k m, le_rfl, ?_⟩
  simp only [PartialMap.restrict_hom, cremonaChartPartialMap, cremonaPartialMap,
    Proj.basicOpenIsoSpec_hom, Scheme.homOfLE_rfl, Category.id_comp]
  rw [← Category.assoc (Scheme.homOfLE _ _),
    ← Proj.basicOpenToSpec_SpecMap_awayMap (𝒜 := P2Grading k) (X_mem_P2Grading_one k m)
      (xyz_eq_chart_mul k m),
    Category.assoc,
    ← Proj.SpecMap_awayMap_awayι (𝒜 := P2Grading k)
      (X_mem_P2Grading_one k m) (by decide)
      (cremonaPolyHom_mem_homogeneousSubmodule k 1 (X m) (X_mem_P2Grading_one k m))
      (xyz_eq_mul_chart k m)]
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc, ← Spec.map_comp]
  congr 2
  exact congrArg CommRingCat.ofHom (cremonaChartAwayHom_comp_awayMap k m)

private lemma cremonaChartAwayHom_isLocalizationElem_sq (m r : Fin 3) :
    (cremonaChartAwayHom k m
      (HomogeneousLocalization.Away.isLocalizationElem
        (X_mem_P2Grading_one k m) (X_mem_P2Grading_one k r))) ^ 2 =
      HomogeneousLocalization.Away.isLocalizationElem
        (cremonaPolyHom_mem_homogeneousSubmodule k 1 (X m) (X_mem_P2Grading_one k m))
        (cremonaPolyHom_mem_homogeneousSubmodule k 1 (X r) (X_mem_P2Grading_one k r)) := by
  rw [pow_two]
  apply Quotient.sound'
  rw [Setoid.ker_def, HomogeneousLocalization.NumDenSameDeg.embedding,
    HomogeneousLocalization.NumDenSameDeg.embedding, Localization.mk_eq_mk', IsLocalization.eq]
  exact ⟨1, by
    simp only [OneMemClass.coe_one, mul_one, pow_two, smul_eq_mul, Nat.reduceMul,
      HomogeneousLocalization.NumDenSameDeg.deg_mul, Nat.reduceAdd,
      HomogeneousLocalization.NumDenSameDeg.num_mul, pow_one, one_mul,
      HomogeneousLocalization.NumDenSameDeg.den_mul]⟩

private lemma mem_basicOpen_X_cremonaChartPartialMap (m r : Fin 3)
    (x : Proj (P2Grading k))
    (hx : x ∈ Proj.basicOpen (P2Grading k) (cremonaPolyHom k (X m))) :
    (cremonaChartPartialMap k m).hom.base ⟨x, hx⟩ ∈ Proj.basicOpen (P2Grading k) (X r) ↔
      x ∈ Proj.basicOpen (P2Grading k) (cremonaPolyHom k (X r)) := by
  change (⟨x, hx⟩ : (cremonaChartPartialMap k m).domain) ∈
      (cremonaChartPartialMap k m).hom ⁻¹ᵁ Proj.basicOpen (P2Grading k) (X r) ↔
    (⟨x, hx⟩ : (cremonaChartPartialMap k m).domain) ∈
      (cremonaChartPartialMap k m).domain.ι ⁻¹ᵁ
        Proj.basicOpen (P2Grading k) (cremonaPolyHom k (X r))
  congr! 1
  have hι : (cremonaChartPartialMap k m).domain.ι =
      (Proj.basicOpenIsoSpec (P2Grading k) (cremonaPolyHom k (X m))
        (cremonaPolyHom_mem_homogeneousSubmodule k 1 (X m) (X_mem_P2Grading_one k m))
        (by decide)).hom ≫
      Proj.awayι (P2Grading k) (cremonaPolyHom k (X m))
        (cremonaPolyHom_mem_homogeneousSubmodule k 1 (X m) (X_mem_P2Grading_one k m))
        (by decide) := by
    rw [Proj.awayι, Iso.hom_inv_id_assoc]
    rfl
  rw [hι]
  dsimp only [cremonaChartPartialMap]
  rw [Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage]
  congr 1
  rw [Proj.awayι_preimage_basicOpen (𝒜 := P2Grading k)
      (X_mem_P2Grading_one k m) (by decide) (X_mem_P2Grading_one k r) (by decide),
    Proj.awayι_preimage_basicOpen (𝒜 := P2Grading k)
      (cremonaPolyHom_mem_homogeneousSubmodule k 1 (X m) (X_mem_P2Grading_one k m)) (by decide)
      (cremonaPolyHom_mem_homogeneousSubmodule k 1 (X r) (X_mem_P2Grading_one k r)) (by decide),
    ← cremonaChartAwayHom_isLocalizationElem_sq k m r]
  ext1
  rw [PrimeSpectrum.basicOpen_pow _ 2 (by decide)]
  rfl

private noncomputable def evalLine (m : Fin 3) : P2Ring k →+* P2Ring k :=
  (MvPolynomial.aeval (fun i ↦ if i = m then (0 : P2Ring k) else X i)).toRingHom

private lemma evalLine_isHomogeneous (m : Fin 3) {d : ℕ} {f : P2Ring k}
    (hf : f ∈ P2Grading k d) : evalLine k m f ∈ P2Grading k d := by
  rw [mem_homogeneousSubmodule] at hf ⊢
  have h1 : ∀ i : Fin 3, (if i = m then (0 : P2Ring k) else X i).IsHomogeneous 1 := by
    intro i
    split_ifs
    · exact isHomogeneous_zero (Fin 3) k 1
    · exact isHomogeneous_X k i
  simpa only [evalLine, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, one_mul] using hf.aeval _ h1

private lemma isHomogeneous_ker_evalLine (m : Fin 3) :
    (RingHom.ker (evalLine k m)).IsHomogeneous (P2Grading k) := by
  classical
  intro d f hf
  rw [RingHom.mem_ker] at hf ⊢
  have h0 : GradedRing.proj (P2Grading k) d (evalLine k m f) = 0 := by
    simp only [hf, GradedRing.proj_apply, DirectSum.decompose_zero, DirectSum.zero_apply,
      ZeroMemClass.coe_zero]
  conv_lhs at h0 =>
    rw [← DirectSum.sum_support_decompose (P2Grading k) f, map_sum, map_sum]
  rw [Finset.sum_eq_single d] at h0
  · rwa [GradedRing.proj_apply, DirectSum.decompose_of_mem_same _
      (evalLine_isHomogeneous k m (SetLike.coe_mem _))] at h0
  · intro b _ hbd
    rw [GradedRing.proj_apply]
    exact DirectSum.decompose_of_mem_ne _
      (evalLine_isHomogeneous k m (SetLike.coe_mem _)) hbd
  · intro hd
    have : (DirectSum.decompose (P2Grading k) f d : P2Ring k) = 0 := by
      simpa using DFinsupp.notMem_support_iff.mp hd
    simp only [this, map_zero]

private lemma chart_not_mem_ker_evalLine (m : Fin 3) :
    cremonaPolyHom k (X m) ∉ RingHom.ker (evalLine k m) := by
  rw [RingHom.mem_ker]
  fin_cases m <;>
    simp only [evalLine, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      cremonaPolyHom_X_zero, cremonaPolyHom_X_one, cremonaPolyHom_X_two,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, aeval_X,
      one_ne_zero, zero_ne_one, Fin.reduceEq, ↓reduceIte, mul_eq_zero, X_ne_zero, or_self,
      not_false_eq_true]

private noncomputable def linePoint (m : Fin 3) : Proj (P2Grading k) where
  asHomogeneousIdeal := ⟨RingHom.ker (evalLine k m), isHomogeneous_ker_evalLine k m⟩
  isPrime := RingHom.ker_isPrime _
  not_irrelevant_le := by
    intro h
    have hmem : cremonaPolyHom k (X m) ∈ HomogeneousIdeal.irrelevant (P2Grading k) := by
      rw [HomogeneousIdeal.mem_irrelevant_iff]
      exact DirectSum.decompose_of_mem_ne (P2Grading k)
        (cremonaPolyHom_mem_homogeneousSubmodule k 1 (X m) (isHomogeneous_X k m)) (by decide)
    exact chart_not_mem_ker_evalLine k m (h hmem)

private lemma linePoint_mem_chart (m : Fin 3) :
    linePoint k m ∈ Proj.basicOpen (P2Grading k) (cremonaPolyHom k (X m)) :=
  chart_not_mem_ker_evalLine k m

private lemma linePoint_not_mem_chart (m r : Fin 3) (hmr : r ≠ m) :
    linePoint k m ∉ Proj.basicOpen (P2Grading k) (cremonaPolyHom k (X r)) := by
  rw [Proj.mem_basicOpen, not_not]
  change evalLine k m (cremonaPolyHom k (X r)) = 0
  fin_cases m <;> fin_cases r <;> simp_all [evalLine, cremonaPolyHom]

private lemma linePoint_ideal_le_of_mem (p : Proj (P2Grading k)) (m : Fin 3)
    (hxm : X m ∈ p.asHomogeneousIdeal) :
    (linePoint k m).asHomogeneousIdeal ≤ p.asHomogeneousIdeal := by
  intro f hf
  rw [linePoint] at hf
  change evalLine k m f = 0 at hf
  let π : P2Ring k →ₐ[k] P2Ring k ⧸ p.asHomogeneousIdeal.toIdeal :=
    Ideal.Quotient.mkₐ k p.asHomogeneousIdeal.toIdeal
  have hcomp : π.comp (MvPolynomial.aeval (fun i ↦ if i = m then (0 : P2Ring k) else X i)) = π := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, aeval_X]
    split_ifs with h
    · subst h; exact (Ideal.Quotient.eq_zero_iff_mem.mpr hxm).symm
    · rfl
  have hπf : π f = 0 := by
    rw [← hcomp]
    change π (evalLine k m f) = 0
    rw [hf, map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mp hπf

private lemma mem_open_of_ideal_le {q₁ q₂ : ProjectiveSpectrum (P2Grading k)}
    (h : q₁.asHomogeneousIdeal ≤ q₂.asHomogeneousIdeal)
    {U : Set (Proj (P2Grading k))} (hU : IsOpen U) (hq₂ : q₂ ∈ U) : q₁ ∈ U := by
  have hle : q₁ ≤ q₂ := by
    rw [← ProjectiveSpectrum.as_ideal_le_as_ideal]
    exact h
  rw [ProjectiveSpectrum.le_iff_mem_closure] at hle
  obtain ⟨z, hzU, hz⟩ := mem_closure_iff.mp hle U hU hq₂
  rw [Set.mem_singleton_iff] at hz
  exact hz ▸ hzU

private lemma not_mem_domain_of_X_mem (p : Proj (P2Grading k)) (j : Fin 3)
    (hxi : ∀ i ≠ j, X i ∈ p.asHomogeneousIdeal) :
    p ∉ ((cremonaRationalMap k).domain : Set (Proj (P2Grading k))) := by
  intro hp
  obtain ⟨g, hpg, hg⟩ := RationalMap.mem_domain.mp hp
  let qp := g.hom.base ⟨p, hpg⟩
  obtain ⟨r, hr⟩ := exists_mem_basicOpen_X k qp
  obtain ⟨m, hmj, hmr⟩ : ∃ m : Fin 3, m ≠ j ∧ m ≠ r := by
    fin_cases j <;> fin_cases r <;>
      first | exact ⟨0, by decide, by decide⟩
            | exact ⟨1, by decide, by decide⟩
            | exact ⟨2, by decide, by decide⟩
  have hle_mp := linePoint_ideal_le_of_mem k p m (hxi m hmj)
  have hmg : linePoint k m ∈ g.domain := mem_open_of_ideal_le k hle_mp g.domain.2 hpg
  let W := g.domain.ι ''ᵁ (g.hom ⁻¹ᵁ Proj.basicOpen (P2Grading k) (X r))
  have hpW : p ∈ (W : Set (Proj (P2Grading k))) := ⟨⟨p, hpg⟩, hr, rfl⟩
  obtain ⟨u, hqm', h_eq_val⟩ := mem_open_of_ideal_le k hle_mp W.2 hpW
  dsimp at h_eq_val
  have hqm_in_r : g.hom.base ⟨linePoint k m, hmg⟩ ∈ Proj.basicOpen (P2Grading k) (X r) := by
    have hu : u = ⟨linePoint k m, hmg⟩ := Subtype.ext h_eq_val
    exact hu ▸ hqm'
  have h_eq_hom : (g.restrict _ (g.dense_domain.inter_of_isOpen_left
      (cremonaChartPartialMap k m).dense_domain g.domain.2) inf_le_left).hom =
    ((cremonaChartPartialMap k m).restrict _ (g.dense_domain.inter_of_isOpen_left
      (cremonaChartPartialMap k m).dense_domain g.domain.2) inf_le_right).hom := by
    apply (PartialMap.equiv_iff_of_isSeparated (_ ↘ ⊤_ Scheme) (_ ↘ ⊤_ Scheme)
      (f := g) (g := cremonaChartPartialMap k m)).mp
    rw [← PartialMap.toRationalMap_eq_iff, hg, cremonaChartPartialMap_toRationalMap k m]
  have h_eq_pt : g.hom.base ⟨linePoint k m, hmg⟩ =
      (cremonaChartPartialMap k m).hom.base ⟨linePoint k m, linePoint_mem_chart k m⟩ := by
    let q : (g.domain ⊓ (cremonaChartPartialMap k m).domain : (Proj (P2Grading k)).Opens) :=
      ⟨linePoint k m, ⟨hmg, linePoint_mem_chart k m⟩⟩
    have hv := congrArg (fun f ↦ f.base q) h_eq_hom
    change g.hom.base (((Proj (P2Grading k)).homOfLE inf_le_left).base q) =
      (cremonaChartPartialMap k m).hom.base
        (((Proj (P2Grading k)).homOfLE inf_le_right).base q) at hv
    have h1 : ((Proj (P2Grading k)).homOfLE inf_le_left).base q = ⟨linePoint k m, hmg⟩ :=
      Subtype.ext (congrArg (fun f ↦ f.base q) ((Proj (P2Grading k)).homOfLE_ι inf_le_left))
    have h2 : ((Proj (P2Grading k)).homOfLE inf_le_right).base q =
        ⟨linePoint k m, linePoint_mem_chart k m⟩ :=
      Subtype.ext (congrArg (fun f ↦ f.base q) ((Proj (P2Grading k)).homOfLE_ι inf_le_right))
    rw [← h1, ← h2]
    exact hv
  rw [h_eq_pt, mem_basicOpen_X_cremonaChartPartialMap k m r _ (linePoint_mem_chart k m)] at hqm_in_r
  exact linePoint_not_mem_chart k m r hmr.symm hqm_in_r

/-- The maximal domain of definition of the plane Cremona rational map `ℙ²_k ⤏ ℙ²_k` is the
complement of the three coordinate points `{p₀, p₁, p₂}`. -/
theorem cremonaRationalMap_domain :
    ((cremonaRationalMap k).domain : Set (Proj (MvPolynomial.homogeneousSubmodule (Fin 3) k))) =
      ({projPlaneCoordPoint k 0, projPlaneCoordPoint k 1, projPlaneCoordPoint k 2} :
        Set (Proj (MvPolynomial.homogeneousSubmodule (Fin 3) k)))ᶜ := by
  ext p
  constructor
  · intro hp hmem
    rcases hmem with rfl | rfl | rfl
    · exact not_mem_domain_of_X_mem k _ 0
        (fun i hi ↦ (X_mem_projPlaneCoordPoint_iff k 0 i).mpr hi) hp
    · exact not_mem_domain_of_X_mem k _ 1
        (fun i hi ↦ (X_mem_projPlaneCoordPoint_iff k 1 i).mpr hi) hp
    · exact not_mem_domain_of_X_mem k _ 2
        (fun i hi ↦ (X_mem_projPlaneCoordPoint_iff k 2 i).mpr hi) hp
  · intro hp
    by_cases hChart : ∃ m : Fin 3, p ∈ Proj.basicOpen (P2Grading k) (cremonaPolyHom k (X m))
    · obtain ⟨m, hm⟩ := hChart
      have hle := (cremonaChartPartialMap k m).le_domain_toRationalMap
      rw [cremonaChartPartialMap_toRationalMap k m] at hle
      exact hle hm
    · push Not at hChart
      exfalso
      apply hp
      have h01 : X 0 * X 1 ∈ p.asHomogeneousIdeal := by
        simpa only [Proj.mem_basicOpen, cremonaPolyHom_X_two, not_not] using hChart 2
      have h02 : X 0 * X 2 ∈ p.asHomogeneousIdeal := by
        simpa only [Proj.mem_basicOpen, cremonaPolyHom_X_one, not_not] using hChart 1
      have h12 : X 1 * X 2 ∈ p.asHomogeneousIdeal := by
        simpa only [Proj.mem_basicOpen, cremonaPolyHom_X_zero, not_not] using hChart 0
      obtain ⟨j, hj⟩ := exists_mem_basicOpen_X k p
      fin_cases j
      · left
        refine eq_projPlaneCoordPoint_of_mem k p 0 hj fun i hi ↦ ?_
        fin_cases i
        · exact absurd rfl hi
        · exact (p.isPrime.mem_or_mem h01).resolve_left hj
        · exact (p.isPrime.mem_or_mem h02).resolve_left hj
      · right; left
        refine eq_projPlaneCoordPoint_of_mem k p 1 hj fun i hi ↦ ?_
        fin_cases i
        · exact (p.isPrime.mem_or_mem h01).resolve_right hj
        · exact absurd rfl hi
        · exact (p.isPrime.mem_or_mem h12).resolve_left hj
      · right; right
        refine eq_projPlaneCoordPoint_of_mem k p 2 hj fun i hi ↦ ?_
        fin_cases i
        · exact (p.isPrime.mem_or_mem h02).resolve_right hj
        · exact (p.isPrime.mem_or_mem h12).resolve_right hj
        · exact absurd rfl hi

/-- The maximal domain of definition of the plane Cremona rational map equals the union of the
three basic open charts `D₊(X₁ X₂) ∪ D₊(X₀ X₂) ∪ D₊(X₀ X₁)`. -/
theorem cremonaRationalMap_domain_eq_union :
    ((cremonaRationalMap k).domain : Set (Proj (MvPolynomial.homogeneousSubmodule (Fin 3) k))) =
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) k) (X 1 * X 2) : Set _) ∪
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) k) (X 0 * X 2) : Set _) ∪
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) k) (X 0 * X 1) : Set _) := by
  ext p
  constructor
  · intro hp
    rw [cremonaRationalMap_domain] at hp
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨⟨h12, h02⟩, h01⟩
    have h12' : X 1 * X 2 ∈ p.asHomogeneousIdeal := by
      simpa only [SetLike.mem_coe, Proj.mem_basicOpen, not_not] using h12
    have h02' : X 0 * X 2 ∈ p.asHomogeneousIdeal := by
      simpa only [SetLike.mem_coe, Proj.mem_basicOpen, not_not] using h02
    have h01' : X 0 * X 1 ∈ p.asHomogeneousIdeal := by
      simpa only [SetLike.mem_coe, Proj.mem_basicOpen, not_not] using h01
    obtain ⟨j, hj⟩ := exists_mem_basicOpen_X k p
    apply hp
    fin_cases j
    · left
      refine eq_projPlaneCoordPoint_of_mem k p 0 hj fun i hi ↦ ?_
      fin_cases i
      · exact absurd rfl hi
      · exact (p.isPrime.mem_or_mem h01').resolve_left hj
      · exact (p.isPrime.mem_or_mem h02').resolve_left hj
    · right; left
      refine eq_projPlaneCoordPoint_of_mem k p 1 hj fun i hi ↦ ?_
      fin_cases i
      · exact (p.isPrime.mem_or_mem h01').resolve_right hj
      · exact absurd rfl hi
      · exact (p.isPrime.mem_or_mem h12').resolve_left hj
    · right; right
      refine eq_projPlaneCoordPoint_of_mem k p 2 hj fun i hi ↦ ?_
      fin_cases i
      · exact (p.isPrime.mem_or_mem h02').resolve_right hj
      · exact (p.isPrime.mem_or_mem h12').resolve_right hj
      · exact absurd rfl hi
  · rintro ((h12 | h02) | h01)
    · have hle := (cremonaChartPartialMap k 0).le_domain_toRationalMap
      rw [cremonaChartPartialMap_toRationalMap k 0] at hle
      exact hle (by
        simpa only [cremonaChartPartialMap, cremonaPolyHom_X_zero, SetLike.mem_coe] using h12)
    · have hle := (cremonaChartPartialMap k 1).le_domain_toRationalMap
      rw [cremonaChartPartialMap_toRationalMap k 1] at hle
      exact hle (by
        simpa only [cremonaChartPartialMap, cremonaPolyHom_X_one, SetLike.mem_coe] using h02)
    · have hle := (cremonaChartPartialMap k 2).le_domain_toRationalMap
      rw [cremonaChartPartialMap_toRationalMap k 2] at hle
      exact hle (by
        simpa only [cremonaChartPartialMap, cremonaPolyHom_X_two, SetLike.mem_coe] using h01)

/-- The indeterminacy locus of the plane Cremona rational map is precisely the three-point set
`{p₀, p₁, p₂}`. -/
@[simp, grind =]
theorem cremonaRationalMap_indeterminacyLocus :
    (cremonaRationalMap k).indeterminacyLocus =
      {projPlaneCoordPoint k 0, projPlaneCoordPoint k 1, projPlaneCoordPoint k 2} := by
  rw [RationalMap.indeterminacyLocus_def, cremonaRationalMap_domain, compl_compl]

/-- The plane Cremona rational map is distinct from the identity rational map on `ℙ²_k`. -/
theorem cremonaRationalMap_ne_id :
    cremonaRationalMap k ≠
      RationalMap.id (Proj (MvPolynomial.homogeneousSubmodule (Fin 3) k)) := by
  intro h
  rw [← Hom.toRationalMap_id] at h
  have hind := congrArg RationalMap.indeterminacyLocus h
  rw [cremonaRationalMap_indeterminacyLocus,
    RationalMap.indeterminacyLocus_toRationalMap_eq_empty] at hind
  exact Set.notMem_empty (projPlaneCoordPoint k 0) (hind ▸ Set.mem_insert _ _)

end CremonaDomain

/-! ### The plane Cremona involution in `BirationalAut ℙ²_k` and witnesses -/

section BirationalAutAndWitnesses

attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type u) [Field k]

/-- The plane Cremona transformation as a birational automorphism in `(ℙ²_k).BirationalAut`. -/
noncomputable def BirationalAut.planeCremona :
    (Proj (MvPolynomial.homogeneousSubmodule (Fin 3) k)).BirationalAut :=
  ⟨cremonaRationalMap k, inferInstance⟩

/-- Coercing `BirationalAut.planeCremona k` to a rational map yields `cremonaRationalMap k`. -/
@[simp, grind =]
theorem BirationalAut.coe_planeCremona :
    (BirationalAut.planeCremona k :
      Proj (MvPolynomial.homogeneousSubmodule (Fin 3) k) ⤏
        Proj (MvPolynomial.homogeneousSubmodule (Fin 3) k)) = cremonaRationalMap k := by
  rfl

/-- The plane Cremona birational automorphism squares to `1` in `(ℙ²_k).BirationalAut`. -/
@[simp, grind =]
theorem BirationalAut.planeCremona_mul_self :
    BirationalAut.planeCremona k * BirationalAut.planeCremona k = 1 := by
  apply BirationalAut.ext
  exact cremonaRationalMap_comp_self k

/-- The plane Cremona birational automorphism is nontrivial in `(ℙ²_k).BirationalAut`. -/
theorem BirationalAut.planeCremona_ne_one : BirationalAut.planeCremona k ≠ 1 := fun h ↦
  cremonaRationalMap_ne_id k (congrArg Subtype.val h)

/-- The plane Cremona birational automorphism has exact order `2` in `(ℙ²_k).BirationalAut`. -/
@[simp, grind =]
theorem BirationalAut.orderOf_planeCremona : orderOf (BirationalAut.planeCremona k) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime (by rw [sq, planeCremona_mul_self]) (planeCremona_ne_one k)

/-- The projective plane `ℙ²_k` is nontrivial, witnessed by the distinct coordinate points
`p₀ ≠ p₁`. -/
scoped instance instNontrivialProjPlane :
    Nontrivial (Proj (MvPolynomial.homogeneousSubmodule (Fin 3) k)) :=
  ⟨projPlaneCoordPoint k 0, projPlaneCoordPoint k 1,
    fun h ↦ absurd (projPlaneCoordPoint_injective k h) (by decide)⟩

namespace BirationalAut

/-- The birational automorphism group `(ℙ²_k).BirationalAut` is nontrivial, witnessed by
`planeCremona k ≠ 1`. -/
scoped instance instNontrivialProjPlane :
    Nontrivial (Proj (MvPolynomial.homogeneousSubmodule (Fin 3) k)).BirationalAut :=
  ⟨planeCremona k, 1, planeCremona_ne_one k⟩

end BirationalAut

/-- Positive and negative witnesses on `ℙ²_ℚ`: the three coordinate points `p₀, p₁, p₂` are
pairwise distinct and lie in the indeterminacy locus of the plane Cremona map, while `[1 : 1 : 1]`
lies in its domain of definition and `BirationalAut.planeCremona ℚ` has order `2`. -/
theorem cremonaRationalMap_witness_rat :
    projPlaneCoordPoint ℚ 0 ≠ projPlaneCoordPoint ℚ 1 ∧
    projPlaneCoordPoint ℚ 0 ≠ projPlaneCoordPoint ℚ 2 ∧
    projPlaneCoordPoint ℚ 1 ≠ projPlaneCoordPoint ℚ 2 ∧
    projPlaneCoordPoint ℚ 0 ∈ (cremonaRationalMap ℚ).indeterminacyLocus ∧
    (∃ p : Proj (MvPolynomial.homogeneousSubmodule (Fin 3) ℚ),
      p ∈ (cremonaRationalMap ℚ).domain ∧ p ∉ (cremonaRationalMap ℚ).indeterminacyLocus) ∧
    orderOf (BirationalAut.planeCremona ℚ) = 2 := by
  have hv : (fun _ : Fin 3 ↦ (1 : ℚ)) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  let p111 : Proj (MvPolynomial.homogeneousSubmodule (Fin 3) ℚ) := projPlanePoint ℚ _ hv
  have hp111_dom : p111 ∈ (cremonaRationalMap ℚ).domain := by
    change p111 ∈ ((cremonaRationalMap ℚ).domain : Set _)
    rw [cremonaRationalMap_domain]
    rintro (h | h | h)
    · have hmem : (X 1 : MvPolynomial (Fin 3) ℚ) ∈ p111.asHomogeneousIdeal :=
        h ▸ (X_mem_projPlaneCoordPoint_iff ℚ 0 1).mpr (by decide)
      exact one_ne_zero ((X_mem_projPlanePoint_iff ℚ _ hv 1).mp hmem)
    · have hmem : (X 0 : MvPolynomial (Fin 3) ℚ) ∈ p111.asHomogeneousIdeal :=
        h ▸ (X_mem_projPlaneCoordPoint_iff ℚ 1 0).mpr (by decide)
      exact one_ne_zero ((X_mem_projPlanePoint_iff ℚ _ hv 0).mp hmem)
    · have hmem : (X 0 : MvPolynomial (Fin 3) ℚ) ∈ p111.asHomogeneousIdeal :=
        h ▸ (X_mem_projPlaneCoordPoint_iff ℚ 2 0).mpr (by decide)
      exact one_ne_zero ((X_mem_projPlanePoint_iff ℚ _ hv 0).mp hmem)
  refine ⟨fun h ↦ absurd (projPlaneCoordPoint_injective ℚ h) (by decide),
    fun h ↦ absurd (projPlaneCoordPoint_injective ℚ h) (by decide),
    fun h ↦ absurd (projPlaneCoordPoint_injective ℚ h) (by decide), ?_,
    ⟨p111, hp111_dom, RationalMap.notMem_indeterminacyLocus.mpr hp111_dom⟩,
    BirationalAut.orderOf_planeCremona ℚ⟩
  rw [cremonaRationalMap_indeterminacyLocus]
  exact Set.mem_insert _ _

end BirationalAutAndWitnesses

end AlgebraicGeometry.Scheme
