module

public import PaperLib.AlgebraicGeometry.Prismatization.CartierWittDivisor
public import PaperLib.AlgebraicGeometry.Prismatization.Prism
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-!
# The Prismatization Functor, Hodge–Tate Specialization, de Rham Map, and Prismatic Atlas

The Bhatt–Lurie / Drinfeld prismatization functor `X^△(R)` of schemes and affine formal schemes
`Spf(A₀)^△(R)` (as groupoids, canonically equivalent on `Spec(A₁)`), its Hodge–Tate fiber
`X̄^△(R)`, Hodge–Tate specialization `π_{X, HT}` and section `s_{X, HT}` over perfect
`𝔽_p`-algebras, the de Rham nil-thickening `W(R)/pW(R) ↠ R/pR` and prime-spectrum
homeomorphism, the de Rham section `ρ_{X, dR}`, and the prismatic atlas map from Bhatt–Scholze
prisms `(A, I)` into `WCart(R)` and prismatization.

## Main declarations
- `AlgebraicGeometry.Scheme.PrismatizationPoint`,
  `AlgebraicGeometry.Scheme.PrismatizationPoint.Equiv`,
  `AlgebraicGeometry.FormalPrismatizationPoint`,
  `AlgebraicGeometry.FormalPrismatizationPoint.Equiv`,
  `AlgebraicGeometry.FormalPrismatizationPoint.Equiv.equivSchemePrismatizationEquiv`,
  `AlgebraicGeometry.Scheme.HodgeTatePrismatizationPoint`
- `AlgebraicGeometry.Scheme.PrismatizationPoint.hodgeTateSpecialization`,
  `AlgebraicGeometry.Scheme.hodgeTateSection`, `AlgebraicGeometry.Scheme.deRhamSection`
- `WittVector.quotientNatCastToQuotient`, `WittVector.primeSpectrumQuotientNatCastHomeomorph`
- `IsPrism.atlasCartierWittDivisor`, `IsPrism.atlasQuotientHom`,
  `IsPrism.atlasFormalPrismatizationPoint`, `IsPrism.atlasSchemePrismatizationPoint`
-/
@[expose] public section
universe u v
open CategoryTheory TensorProduct
namespace WittVector
section NilThickening
variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R]
local notation "𝕎" => WittVector p
variable (p R) in
/-- Surjective ring map `W(R) / p W(R) →+* R / p R` induced by `WittVector.constantCoeff`. -/
noncomputable def quotientNatCastToQuotient :
    (𝕎 R ⧸ Ideal.span {(p : 𝕎 R)}) →+* (R ⧸ Ideal.span {(p : R)}) :=
  Ideal.Quotient.lift (Ideal.span {(p : 𝕎 R)})
    ((Ideal.Quotient.mk (Ideal.span {(p : R)})).comp (constantCoeff (p := p) (R := R)))
    fun w hw ↦ by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hw
      rw [constantCoeff_apply, mul_coeff_zero, natCast_p_coeff_zero]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self (p : R))

/-- Evaluation of `quotientNatCastToQuotient p R` on a quotient class `Ideal.Quotient.mk`. -/
@[simp, grind =] theorem quotientNatCastToQuotient_mk (w : 𝕎 R) :
    quotientNatCastToQuotient p R (Ideal.Quotient.mk _ w) =
      Ideal.Quotient.mk (Ideal.span {(p : R)}) (w.coeff 0) := rfl

variable (p R) in
/-- `quotientNatCastToQuotient p R` is surjective, with section induced by `teichmuller`. -/
theorem quotientNatCastToQuotient_surjective :
    Function.Surjective (quotientNatCastToQuotient p R) := fun q ↦ by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨Ideal.Quotient.mk _ (teichmuller p r), by simp⟩

/-- Every element in the kernel of `W(R) / p W(R) →+* R / p R` has `p`-th power equal to `0`. -/
theorem pow_p_eq_zero_of_mem_ker_quotientNatCastToQuotient
    {z : 𝕎 R ⧸ Ideal.span {(p : 𝕎 R)}}
    (hz : z ∈ RingHom.ker (quotientNatCastToQuotient p R)) : z ^ p = 0 := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [RingHom.mem_ker, quotientNatCastToQuotient_mk, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton] at hz
  obtain ⟨r, hr⟩ := hz
  set x' : 𝕎 R := x - (p : 𝕎 R) * teichmuller p r
  have hx'0 : x'.coeff 0 = 0 := by
    dsimp only [x']
    rw [sub_coeff_zero, mul_coeff_zero, natCast_p_coeff_zero, teichmuller_coeff_zero, hr, sub_self]
  obtain ⟨u, hu⟩ := exists_eq_teichmuller_add_verschiebung x'
  rw [hx'0, teichmuller_zero, zero_add] at hu
  have hmk_eq : Ideal.Quotient.mk (Ideal.span {(p : 𝕎 R)}) x =
      Ideal.Quotient.mk (Ideal.span {(p : 𝕎 R)}) x' := by
    rw [Ideal.Quotient.eq]; dsimp only [x']
    have hdiff : x - (x - (p : 𝕎 R) * teichmuller p r) = (p : 𝕎 R) * teichmuller p r := by abel
    rw [hdiff]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self (p : 𝕎 R))
  have hp_pow : (p : 𝕎 R) ^ (p - 1) = (p : 𝕎 R) * (p : 𝕎 R) ^ (p - 2) := by
    have hsub : p - 2 + 1 = p - 1 := by have := hp.out.two_le; omega
    rw [← pow_succ', hsub]
  rw [hmk_eq, ← map_pow, hu, verschiebung_pow_p, hp_pow, mul_assoc,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self (p : 𝕎 R))

variable (p R) in
/-- **de Rham nil-thickening homeomorphism**: pullback along `quotientNatCastToQuotient p R` defines
a homeomorphism `PrimeSpectrum (R ⧸ (p)) ≃ₜ PrimeSpectrum (W(R) ⧸ (p))`. -/
noncomputable def primeSpectrumQuotientNatCastHomeomorph :
    PrimeSpectrum (R ⧸ Ideal.span {(p : R)}) ≃ₜ
      PrimeSpectrum (𝕎 R ⧸ Ideal.span {(p : 𝕎 R)}) :=
  let φ := quotientNatCastToQuotient p R
  let hsurj := quotientNatCastToQuotient_surjective p R
  (PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ φ hsurj).toIsEmbedding
    |>.toHomeomorphOfSurjective <| by
      have hker : RingHom.ker φ ≤ nilradical _ := fun _ hz ↦
        mem_nilradical.mpr ⟨p, pow_p_eq_zero_of_mem_ker_quotientNatCastToQuotient hz⟩
      have heq : PrimeSpectrum.comap φ = PrimeSpectrum.comap (Ideal.Quotient.mk (RingHom.ker φ)) ∘
          PrimeSpectrum.comap (RingHom.quotientKerEquivOfSurjective hsurj).toRingHom := by
        funext Q; rw [Function.comp_apply, ← PrimeSpectrum.comap_comp_apply]; rfl
      rw [heq]
      let e := PrimeSpectrum.homeomorphOfRingEquiv (RingHom.quotientKerEquivOfSurjective hsurj)
      exact (PrimeSpectrum.comap_quotientMk_bijective_of_le_nilradical hker).2.comp
        e.symm.surjective

/-- Application of `primeSpectrumQuotientNatCastHomeomorph` is `PrimeSpectrum.comap` along
`quotientNatCastToQuotient p R`. -/
@[simp, grind =] theorem primeSpectrumQuotientNatCastHomeomorph_apply
    (x : PrimeSpectrum (R ⧸ Ideal.span {(p : R)})) :
    primeSpectrumQuotientNatCastHomeomorph p R x =
      PrimeSpectrum.comap (quotientNatCastToQuotient p R) x := rfl
end NilThickening
end WittVector
namespace AlgebraicGeometry
namespace Scheme
/-- An `R`-point of the **prismatization** `X^△(R)` of a scheme `X` at a prime `p`: a Cartier–Witt
divisor `divisor : CartierWittDivisor p R` paired with a morphism of schemes
`Spec(divisor.quotientRing) ⟶ X`. -/
structure PrismatizationPoint (p : ℕ) [Fact p.Prime] (X : Scheme.{u}) (R : Type u)
    [CommRing R] where
  /-- The underlying Cartier–Witt divisor `D ∈ WCart(R)`. -/
  divisor : CartierWittDivisor p R
  /-- The structural scheme morphism `Spec(W̄(D)) ⟶ X`. -/
  point : Spec (.of divisor.quotientRing) ⟶ X
namespace PrismatizationPoint
variable {p : ℕ} [Fact p.Prime] {X Y Z : Scheme.{u}} {R S : Type u} [CommRing R] [CommRing S]
/-- Equivalence (isomorphism in the groupoid `X^△(R)`) between two prismatization points over
`R`. -/
@[ext] structure Equiv (P₁ P₂ : X.PrismatizationPoint p R) where
  /-- Equivalence of underlying Cartier–Witt divisors. -/
  equiv : P₁.divisor.Equiv P₂.divisor
  /-- Compatibility of scheme morphisms `Spec(W̄(D₂)) ⟶ Spec(W̄(D₁)) ⟶ X` with `P₂.point`. -/
  point_comp : Spec.map (CommRingCat.ofHom equiv.quotientRingEquiv.toRingHom) ≫ P₁.point = P₂.point
namespace Equiv
attribute [grind =] point_comp
/-- Identity equivalence of a prismatization point. -/
noncomputable def refl (P : X.PrismatizationPoint p R) : P.Equiv P where
  equiv := .refl P.divisor.toGeneralizedCartierDivisor
  point_comp := by
    rw [GeneralizedCartierDivisor.Equiv.quotientRingEquiv_refl]
    change Spec.map (𝟙 (CommRingCat.of P.divisor.quotientRing)) ≫ P.point = P.point
    rw [Spec.map_id, Category.id_comp]

/-- The underlying divisor equivalence of `refl P` is the identity equivalence. -/
@[simp, grind =] theorem refl_equiv (P : X.PrismatizationPoint p R) :
    (refl P).equiv = .refl P.divisor.toGeneralizedCartierDivisor := rfl

/-- The identity equivalence inhabits the automorphism type `P.Equiv P`. -/
noncomputable instance instInhabited (P : X.PrismatizationPoint p R) : Inhabited (P.Equiv P) :=
  ⟨refl P⟩

/-- Symmetry of equivalences of prismatization points. -/
noncomputable def symm {P₁ P₂ : X.PrismatizationPoint p R} (e : P₁.Equiv P₂) : P₂.Equiv P₁ where
  equiv := e.equiv.symm
  point_comp := by
    let φ₁₂ : CommRingCat.of P₁.divisor.quotientRing ⟶ .of P₂.divisor.quotientRing :=
      CommRingCat.ofHom e.equiv.quotientRingEquiv.toRingHom
    let φ₂₁ : CommRingCat.of P₂.divisor.quotientRing ⟶ .of P₁.divisor.quotientRing :=
      CommRingCat.ofHom e.equiv.symm.quotientRingEquiv.toRingHom
    change Spec.map φ₂₁ ≫ P₂.point = P₁.point; rw [← e.point_comp]
    change Spec.map φ₂₁ ≫ (Spec.map φ₁₂ ≫ P₁.point) = P₁.point; rw [← Spec.map_comp_assoc]
    have hcomp : φ₁₂ ≫ φ₂₁ = 𝟙 _ := CommRingCat.hom_ext <| RingHom.ext fun q ↦ by
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective q; rfl
    rw [hcomp, Spec.map_id, Category.id_comp]

/-- The underlying divisor equivalence of `e.symm` is `e.equiv.symm`. -/
@[simp, grind =] theorem symm_equiv {P₁ P₂ : X.PrismatizationPoint p R} (e : P₁.Equiv P₂) :
    e.symm.equiv = e.equiv.symm := rfl

/-- Transitive composition of equivalences of prismatization points. -/
noncomputable def trans {P₁ P₂ P₃ : X.PrismatizationPoint p R}
    (e₁₂ : P₁.Equiv P₂) (e₂₃ : P₂.Equiv P₃) : P₁.Equiv P₃ where
  equiv := e₁₂.equiv.trans e₂₃.equiv
  point_comp := by
    let φ₁₂ : CommRingCat.of P₁.divisor.quotientRing ⟶ .of P₂.divisor.quotientRing :=
      CommRingCat.ofHom e₁₂.equiv.quotientRingEquiv.toRingHom
    let φ₂₃ : CommRingCat.of P₂.divisor.quotientRing ⟶ .of P₃.divisor.quotientRing :=
      CommRingCat.ofHom e₂₃.equiv.quotientRingEquiv.toRingHom
    let φ₁₃ : CommRingCat.of P₁.divisor.quotientRing ⟶ .of P₃.divisor.quotientRing :=
      CommRingCat.ofHom (e₁₂.equiv.trans e₂₃.equiv).quotientRingEquiv.toRingHom
    have hφ : φ₁₃ = φ₁₂ ≫ φ₂₃ := CommRingCat.hom_ext <| RingHom.ext fun q ↦ by
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective q; rfl
    change Spec.map φ₁₃ ≫ P₁.point = P₃.point
    rw [hφ, Spec.map_comp_assoc, e₁₂.point_comp, e₂₃.point_comp]

/-- The underlying divisor equivalence of `e₁₂.trans e₂₃` is `e₁₂.equiv.trans e₂₃.equiv`. -/
@[simp, grind =] theorem trans_equiv {P₁ P₂ P₃ : X.PrismatizationPoint p R}
    (e₁₂ : P₁.Equiv P₂) (e₂₃ : P₂.Equiv P₃) :
    (e₁₂.trans e₂₃).equiv = e₁₂.equiv.trans e₂₃.equiv := rfl

/-- Symmetry of equivalences of prismatization points is an involution. -/
@[simp] theorem symm_symm {P₁ P₂ : X.PrismatizationPoint p R} (e : P₁.Equiv P₂) :
    e.symm.symm = e := by ext x; rfl

/-- The inverse of the identity equivalence of a prismatization point is the identity. -/
@[simp] theorem symm_refl (P : X.PrismatizationPoint p R) :
    (refl P).symm = refl P := by ext x; rfl

/-- Left identity law for composition of equivalences of prismatization points. -/
@[simp] theorem refl_trans {P₁ P₂ : X.PrismatizationPoint p R} (e : P₁.Equiv P₂) :
    (refl P₁).trans e = e := by ext x; rfl

/-- Right identity law for composition of equivalences of prismatization points. -/
@[simp] theorem trans_refl {P₁ P₂ : X.PrismatizationPoint p R} (e : P₁.Equiv P₂) :
    e.trans (refl P₂) = e := by ext x; rfl

/-- Composition of equivalences of prismatization points is associative. -/
theorem trans_assoc {P₁ P₂ P₃ P₄ : X.PrismatizationPoint p R}
    (e₁₂ : P₁.Equiv P₂) (e₂₃ : P₂.Equiv P₃) (e₃₄ : P₃.Equiv P₄) :
    (e₁₂.trans e₂₃).trans e₃₄ = e₁₂.trans (e₂₃.trans e₃₄) := by ext x; rfl

/-- Right inverse law for equivalences of prismatization points. -/
@[simp] theorem self_trans_symm {P₁ P₂ : X.PrismatizationPoint p R} (e : P₁.Equiv P₂) :
    e.trans e.symm = refl P₁ := Equiv.ext e.equiv.self_trans_symm

/-- Left inverse law for equivalences of prismatization points. -/
@[simp] theorem symm_trans_self {P₁ P₂ : X.PrismatizationPoint p R} (e : P₁.Equiv P₂) :
    e.symm.trans e = refl P₂ := Equiv.ext e.equiv.symm_trans_self

/-- Inversion reverses the order of composition of equivalences of prismatization points. -/
@[simp] theorem symm_trans {P₁ P₂ P₃ : X.PrismatizationPoint p R}
    (e₁₂ : P₁.Equiv P₂) (e₂₃ : P₂.Equiv P₃) :
    (e₁₂.trans e₂₃).symm = e₂₃.symm.trans e₁₂.symm := by ext x; rfl

/-- Inversion `Equiv.symm` is a bijection between `P₁.Equiv P₂` and `P₂.Equiv P₁`. -/
theorem symm_bijective {P₁ P₂ : X.PrismatizationPoint p R} :
    Function.Bijective (symm : P₁.Equiv P₂ → P₂.Equiv P₁) :=
  Function.bijective_iff_has_inverse.mpr ⟨symm, symm_symm, symm_symm⟩
end Equiv
/-- Structure projection `X^△(R) → WCart(R)` forgetting the scheme morphism to `X`. -/
def toCartierWittDivisor (P : X.PrismatizationPoint p R) : CartierWittDivisor p R := P.divisor

/-- `toCartierWittDivisor` returns the underlying divisor `P.divisor`. -/
@[simp, grind =] theorem toCartierWittDivisor_apply (P : X.PrismatizationPoint p R) :
    P.toCartierWittDivisor = P.divisor := rfl

/-- Covariant functoriality `h^△ : X^△(R) → Y^△(R)` along a morphism of schemes `h : X ⟶ Y`. -/
noncomputable def mapScheme (h : X ⟶ Y) (P : X.PrismatizationPoint p R) :
    Y.PrismatizationPoint p R :=
  ⟨P.divisor, P.point ≫ h⟩

/-- Definitional unfolding of `Scheme.PrismatizationPoint.mapScheme`. -/
theorem mapScheme_def (h : X ⟶ Y) (P : X.PrismatizationPoint p R) :
    P.mapScheme h = ⟨P.divisor, P.point ≫ h⟩ := rfl

/-- Pushing forward along a scheme morphism preserves the underlying Cartier–Witt divisor. -/
@[simp, grind =] theorem mapScheme_divisor (h : X ⟶ Y) (P : X.PrismatizationPoint p R) :
    (P.mapScheme h).divisor = P.divisor := rfl

/-- Pushing forward along `h : X ⟶ Y` postcomposes `P.point` with `h`. -/
@[simp, grind =] theorem mapScheme_point (h : X ⟶ Y) (P : X.PrismatizationPoint p R) :
    (P.mapScheme h).point = P.point ≫ h := rfl

/-- `toCartierWittDivisor` commutes with pushing forward along a scheme morphism. -/
@[simp, grind =] theorem toCartierWittDivisor_mapScheme (h : X ⟶ Y)
    (P : X.PrismatizationPoint p R) :
    (P.mapScheme h).toCartierWittDivisor = P.toCartierWittDivisor := rfl

/-- Functorial identity law for `Scheme.PrismatizationPoint.mapScheme`. -/
@[simp, grind =] theorem mapScheme_id (P : X.PrismatizationPoint p R) : P.mapScheme (𝟙 X) = P := by
  cases P; simp [mapScheme]

/-- Functorial composition law for `Scheme.PrismatizationPoint.mapScheme`. -/
@[simp, grind =] theorem mapScheme_comp (h₁ : X ⟶ Y) (h₂ : Y ⟶ Z)
    (P : X.PrismatizationPoint p R) : (P.mapScheme h₁).mapScheme h₂ = P.mapScheme (h₁ ≫ h₂) := by
  cases P; dsimp only [mapScheme]; rw [Category.assoc]

/-- Action of `mapScheme h` on equivalences of prismatization points. -/
noncomputable def Equiv.mapScheme (h : X ⟶ Y) {P₁ P₂ : X.PrismatizationPoint p R}
    (e : P₁.Equiv P₂) : (P₁.mapScheme h).Equiv (P₂.mapScheme h) where
  equiv := e.equiv
  point_comp := by
    change Spec.map (CommRingCat.ofHom e.equiv.quotientRingEquiv.toRingHom) ≫ (P₁.point ≫ h) =
      P₂.point ≫ h
    rw [← Category.assoc, e.point_comp]

/-- `Equiv.mapScheme` preserves the identity equivalence. -/
@[simp] theorem Equiv.mapScheme_refl (h : X ⟶ Y) (P : X.PrismatizationPoint p R) :
    (Equiv.refl P).mapScheme h = Equiv.refl (P.mapScheme h) := rfl

/-- `Equiv.mapScheme` commutes with inversion of equivalences. -/
@[simp] theorem Equiv.mapScheme_symm (h : X ⟶ Y) {P₁ P₂ : X.PrismatizationPoint p R}
    (e : P₁.Equiv P₂) : e.symm.mapScheme h = (e.mapScheme h).symm := rfl

/-- `Equiv.mapScheme` preserves composition of equivalences. -/
@[simp] theorem Equiv.mapScheme_trans (h : X ⟶ Y) {P₁ P₂ P₃ : X.PrismatizationPoint p R}
    (e₁₂ : P₁.Equiv P₂) (e₂₃ : P₂.Equiv P₃) :
    (e₁₂.trans e₂₃).mapScheme h = (e₁₂.mapScheme h).trans (e₂₃.mapScheme h) := rfl

/-- Contravariant base change `f^* : X^△(R) → X^△(S)` along `f : R →+* S`. -/
noncomputable def baseChange (f : R →+* S) (P : X.PrismatizationPoint p R) :
    X.PrismatizationPoint p S :=
  ⟨P.divisor.baseChange f, Spec.map (CommRingCat.ofHom (P.divisor.quotientMap f)) ≫ P.point⟩

/-- Definitional unfolding of `Scheme.PrismatizationPoint.baseChange`. -/
theorem baseChange_def (f : R →+* S) (P : X.PrismatizationPoint p R) :
    P.baseChange f = ⟨P.divisor.baseChange f,
      Spec.map (CommRingCat.ofHom (P.divisor.quotientMap f)) ≫ P.point⟩ := rfl

/-- The underlying divisor of `P.baseChange f` is `P.divisor.baseChange f`. -/
@[simp, grind =] theorem baseChange_divisor (f : R →+* S) (P : X.PrismatizationPoint p R) :
    (P.baseChange f).divisor = P.divisor.baseChange f := rfl

/-- The scheme morphism of `P.baseChange f` precomposes `P.point` with `Spec.map` of
`P.divisor.quotientMap f`. -/
@[simp, grind =] theorem baseChange_point (f : R →+* S) (P : X.PrismatizationPoint p R) :
    (P.baseChange f).point = Spec.map (CommRingCat.ofHom (P.divisor.quotientMap f)) ≫ P.point := rfl

/-- Base change along `f : R →+* S` commutes with pushing forward along `h : X ⟶ Y`. -/
@[simp, grind =] theorem baseChange_mapScheme (f : R →+* S) (h : X ⟶ Y)
    (P : X.PrismatizationPoint p R) :
    (P.mapScheme h).baseChange f = (P.baseChange f).mapScheme h := by
  dsimp only [baseChange, mapScheme]; rw [Category.assoc]

/-- Action of `baseChange f` on equivalences of prismatization points. -/
noncomputable def Equiv.baseChange (f : R →+* S) {P₁ P₂ : X.PrismatizationPoint p R}
    (e : P₁.Equiv P₂) : (P₁.baseChange f).Equiv (P₂.baseChange f) where
  equiv := e.equiv.baseChange (WittVector.map f)
  point_comp := by
    let eBC : (P₁.divisor.baseChange f).Equiv (P₂.divisor.baseChange f) :=
      e.equiv.baseChange (WittVector.map f)
    change Spec.map (CommRingCat.ofHom eBC.quotientRingEquiv.toRingHom) ≫
        (Spec.map (CommRingCat.ofHom (P₁.divisor.quotientMap f)) ≫ P₁.point) =
      Spec.map (CommRingCat.ofHom (P₂.divisor.quotientMap f)) ≫ P₂.point
    rw [← Spec.map_comp_assoc, ← e.point_comp, ← Spec.map_comp_assoc]
    congr 2; exact CommRingCat.hom_ext <| RingHom.ext fun q ↦ by
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective q; rfl

/-- `Equiv.baseChange` preserves the identity equivalence. -/
@[simp] theorem Equiv.baseChange_refl (f : R →+* S) (P : X.PrismatizationPoint p R) :
    (Equiv.refl P).baseChange f = Equiv.refl (P.baseChange f) :=
  Equiv.ext <| GeneralizedCartierDivisor.Equiv.baseChange_refl (WittVector.map f)
    P.divisor.toGeneralizedCartierDivisor

/-- `Equiv.baseChange` commutes with inversion of equivalences. -/
@[simp] theorem Equiv.baseChange_symm (f : R →+* S) {P₁ P₂ : X.PrismatizationPoint p R}
    (e : P₁.Equiv P₂) : e.symm.baseChange f = (e.baseChange f).symm :=
  Equiv.ext <| GeneralizedCartierDivisor.Equiv.baseChange_symm (WittVector.map f) e.equiv

/-- `Equiv.baseChange` preserves composition of equivalences. -/
@[simp] theorem Equiv.baseChange_trans (f : R →+* S) {P₁ P₂ P₃ : X.PrismatizationPoint p R}
    (e₁₂ : P₁.Equiv P₂) (e₂₃ : P₂.Equiv P₃) :
    (e₁₂.trans e₂₃).baseChange f = (e₁₂.baseChange f).trans (e₂₃.baseChange f) :=
  Equiv.ext <| GeneralizedCartierDivisor.Equiv.baseChange_trans (WittVector.map f)
    e₁₂.equiv e₂₃.equiv

/-- A prismatization point `(D, x) ∈ X^△(R)` lies in the **Hodge–Tate fiber** `X̄^△(R)` if `D` is
Hodge–Tate. -/
def IsHodgeTate (P : X.PrismatizationPoint p R) : Prop := P.divisor.IsHodgeTate

/-- Definitional unfolding of `Scheme.PrismatizationPoint.IsHodgeTate`. -/
theorem isHodgeTate_def (P : X.PrismatizationPoint p R) :
    P.IsHodgeTate = P.divisor.IsHodgeTate := rfl

/-- Equivalence characterization of `Scheme.PrismatizationPoint.IsHodgeTate`. -/
@[grind =] theorem isHodgeTate_iff {P : X.PrismatizationPoint p R} :
    P.IsHodgeTate ↔ P.divisor.IsHodgeTate := Iff.rfl

/-- `IsHodgeTate` is invariant under equivalence of scheme prismatization points. -/
theorem Equiv.isHodgeTate_iff {P₁ P₂ : X.PrismatizationPoint p R} (e : P₁.Equiv P₂) :
    P₁.IsHodgeTate ↔ P₂.IsHodgeTate := e.equiv.isHodgeTate_iff

/-- Pushing forward along a scheme morphism preserves the Hodge–Tate predicate. -/
@[simp, grind =] theorem isHodgeTate_mapScheme_iff (h : X ⟶ Y) (P : X.PrismatizationPoint p R) :
    (P.mapScheme h).IsHodgeTate ↔ P.IsHodgeTate := Iff.rfl

/-- Base change along `f : R →+* S` preserves `Scheme.PrismatizationPoint.IsHodgeTate`. -/
theorem IsHodgeTate.baseChange {P : X.PrismatizationPoint p R} (hP : P.IsHodgeTate) (f : R →+* S) :
    (P.baseChange f).IsHodgeTate := CartierWittDivisor.IsHodgeTate.baseChange hP f

/-- **Hodge–Tate specialization** `π_{X, HT} : X̄^△(R) → X(R)`, sending `(D, x)` to the composition
`Spec(R) ↪ Spec(W̄(D)) ⟶ X` induced by `CartierWittDivisor.hodgeTateAugmentation`. -/
noncomputable def hodgeTateSpecialization {P : X.PrismatizationPoint p R} (hHT : P.IsHodgeTate) :
    Spec (.of R) ⟶ X :=
  Spec.map (CommRingCat.ofHom (P.divisor.hodgeTateAugmentation hHT)) ≫ P.point

/-- Definitional unfolding of `Scheme.PrismatizationPoint.hodgeTateSpecialization`. -/
theorem hodgeTateSpecialization_def {P : X.PrismatizationPoint p R} (hHT : P.IsHodgeTate) :
    P.hodgeTateSpecialization hHT =
      Spec.map (CommRingCat.ofHom (P.divisor.hodgeTateAugmentation hHT)) ≫ P.point := rfl

/-- `hodgeTateSpecialization` is invariant under equivalence in `X^△(R)`. -/
theorem Equiv.hodgeTateSpecialization_eq {P₁ P₂ : X.PrismatizationPoint p R}
    (e : P₁.Equiv P₂) (h₁ : P₁.IsHodgeTate) :
    P₂.hodgeTateSpecialization (e.isHodgeTate_iff.mp h₁) = P₁.hodgeTateSpecialization h₁ := by
  rw [hodgeTateSpecialization_def, hodgeTateSpecialization_def, ← e.point_comp,
    ← Spec.map_comp_assoc]
  congr 2; exact CommRingCat.hom_ext <| RingHom.ext fun q ↦ by
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective q; rfl

/-- Naturality of `hodgeTateSpecialization` in the scheme `X`. -/
@[simp, grind =] theorem hodgeTateSpecialization_mapScheme (h : X ⟶ Y)
    {P : X.PrismatizationPoint p R} (hHT : P.IsHodgeTate) :
    (P.mapScheme h).hodgeTateSpecialization hHT = P.hodgeTateSpecialization hHT ≫ h :=
  (Category.assoc _ _ _).symm

/-- Naturality of `hodgeTateSpecialization` in the ring `f : R →+* S`. -/
@[simp, grind =] theorem hodgeTateSpecialization_baseChange (f : R →+* S)
    {P : X.PrismatizationPoint p R} (hHT : P.IsHodgeTate) :
    (P.baseChange f).hodgeTateSpecialization (hHT.baseChange f) =
      Spec.map (CommRingCat.ofHom f) ≫ P.hodgeTateSpecialization hHT := by
  let hD : P.divisor.IsHodgeTate := hHT
  let hHT' : (P.divisor.baseChange f).IsHodgeTate := CartierWittDivisor.IsHodgeTate.baseChange hD f
  change Spec.map (CommRingCat.ofHom ((P.divisor.baseChange f).hodgeTateAugmentation hHT')) ≫
      (Spec.map (CommRingCat.ofHom (P.divisor.quotientMap f)) ≫ P.point) =
    Spec.map (CommRingCat.ofHom f) ≫
      (Spec.map (CommRingCat.ofHom (P.divisor.hodgeTateAugmentation hD)) ≫ P.point)
  rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  congr 2; exact CommRingCat.hom_ext <| RingHom.ext fun q ↦ by
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective q
    change ((P.divisor.baseChange f).hodgeTateAugmentation hHT')
        (P.divisor.quotientMap f (Ideal.Quotient.mk P.divisor.ideal w)) =
      f (P.divisor.hodgeTateAugmentation hD (Ideal.Quotient.mk P.divisor.ideal w))
    rw [CartierWittDivisor.quotientMap_mk, CartierWittDivisor.hodgeTateAugmentation_mk,
      CartierWittDivisor.hodgeTateAugmentation_mk, WittVector.map_coeff]
end PrismatizationPoint
/-- Subtype of `R`-points in the **Hodge–Tate fiber** `X̄^△(R) ⊆ X^△(R)`. -/
abbrev HodgeTatePrismatizationPoint (p : ℕ) [Fact p.Prime] (X : Scheme.{u}) (R : Type u)
    [CommRing R] : Type (u + 1) :=
  { P : X.PrismatizationPoint p R // P.IsHodgeTate }
section Sections
variable {p : ℕ} [Fact p.Prime] {X Y : Scheme.{u}} {R S : Type u} [CommRing R] [CommRing S]
variable (p X R) in
/-- **Canonical Hodge–Tate section** `s_{X, HT} : X(R) → X^△(R)` over a perfect `𝔽_p`-algebra. -/
noncomputable def hodgeTateSection [CharP R p] [PerfectRing R p] (y : Spec (.of R) ⟶ X) :
    X.PrismatizationPoint p R where
  divisor := CartierWittDivisor.deRham p R ⟨1, by simp⟩
  point := Spec.map (CommRingCat.ofHom
    ↑(CartierWittDivisor.deRhamQuotientEquiv (p := p) (R := R)).symm) ≫ y

/-- The image of `hodgeTateSection` lies in the Hodge–Tate fiber `X̄^△(R)`. -/
@[simp, grind =] theorem isHodgeTate_hodgeTateSection [CharP R p] [PerfectRing R p]
    (y : Spec (.of R) ⟶ X) : (X.hodgeTateSection p R y).IsHodgeTate := by
  let hp0 : IsNilpotent (p : R) := ⟨1, by simp⟩
  exact (CartierWittDivisor.isHodgeTate_deRham_iff hp0).mpr (CharP.cast_eq_zero R p)

/-- **Section law** `π_{X, HT} ∘ s_{X, HT} = id_{X(R)}` over a perfect `𝔽_p`-algebra `R`. -/
@[simp, grind =] theorem hodgeTateSpecialization_hodgeTateSection [CharP R p] [PerfectRing R p]
    (y : Spec (.of R) ⟶ X) :
    (X.hodgeTateSection p R y).hodgeTateSpecialization (isHodgeTate_hodgeTateSection y) = y := by
  let hp0 : IsNilpotent (p : R) := ⟨1, by simp⟩
  let D := CartierWittDivisor.deRham p R hp0
  let hHT : D.IsHodgeTate := isHodgeTate_hodgeTateSection (X := X) y
  change Spec.map (CommRingCat.ofHom (D.hodgeTateAugmentation hHT)) ≫
      (Spec.map (CommRingCat.ofHom
        ↑(CartierWittDivisor.deRhamQuotientEquiv (p := p) (R := R)).symm) ≫ y) = y
  rw [← Spec.map_comp_assoc]
  have hcomp :
      CommRingCat.ofHom
          ↑(CartierWittDivisor.deRhamQuotientEquiv (p := p) (R := R)).symm ≫
        CommRingCat.ofHom (D.hodgeTateAugmentation hHT) =
      𝟙 (CommRingCat.of R) :=
    CommRingCat.hom_ext <| RingHom.ext fun r ↦ by
      change D.hodgeTateAugmentation hHT
        ((CartierWittDivisor.deRhamQuotientEquiv (p := p) (R := R)).symm r) = r
      rw [CartierWittDivisor.deRhamQuotientEquiv_symm_apply,
        CartierWittDivisor.hodgeTateAugmentation_mk, WittVector.teichmuller_coeff_zero]
  rw [hcomp, Spec.map_id, Category.id_comp]

variable (p X R) in
/-- **Canonical de Rham section** `ρ_{X, dR} : X(W(R) / p W(R)) → X^△(R)` over a `p`-nilpotent
commutative ring `R`. -/
noncomputable def deRhamSection (hpN : IsNilpotent (p : R))
    (x : Spec (.of (CartierWittDivisor.deRham p R hpN).quotientRing) ⟶ X) :
    X.PrismatizationPoint p R :=
  ⟨CartierWittDivisor.deRham p R hpN, x⟩

/-- The underlying divisor of `deRhamSection` is `CartierWittDivisor.deRham p R hpN`. -/
@[simp, grind =] theorem deRhamSection_divisor (hpN : IsNilpotent (p : R))
    (x : Spec (.of (CartierWittDivisor.deRham p R hpN).quotientRing) ⟶ X) :
    (X.deRhamSection p R hpN x).divisor = CartierWittDivisor.deRham p R hpN := rfl

/-- The structural morphism of `deRhamSection p R hpN x` is `x`. -/
@[simp, grind =] theorem deRhamSection_point (hpN : IsNilpotent (p : R))
    (x : Spec (.of (CartierWittDivisor.deRham p R hpN).quotientRing) ⟶ X) :
    (X.deRhamSection p R hpN x).point = x := rfl

/-- Naturality of `deRhamSection` in the scheme `X`. -/
@[simp, grind =] theorem mapScheme_deRhamSection (h : X ⟶ Y) (hpN : IsNilpotent (p : R))
    (x : Spec (.of (CartierWittDivisor.deRham p R hpN).quotientRing) ⟶ X) :
    (X.deRhamSection p R hpN x).mapScheme h = Y.deRhamSection p R hpN (x ≫ h) := rfl

/-- Naturality of `deRhamSection` under base change along `f : R →+* S`. -/
noncomputable def baseChangeDeRhamSectionEquiv (f : R →+* S) (hpN : IsNilpotent (p : R))
    (x : Spec (.of (CartierWittDivisor.deRham p R hpN).quotientRing) ⟶ X) :
    ((X.deRhamSection p R hpN x).baseChange f).Equiv
      (X.deRhamSection p S (by simpa only [map_natCast] using hpN.map f)
        (Spec.map (CommRingCat.ofHom
          (CartierWittDivisor.baseChangeDeRhamEquiv f hpN).quotientRingEquiv.toRingHom) ≫
          Spec.map (CommRingCat.ofHom ((CartierWittDivisor.deRham p R hpN).quotientMap f)) ≫
            x)) :=
  ⟨CartierWittDivisor.baseChangeDeRhamEquiv f hpN, (Category.assoc _ _ _).symm⟩
end Sections
end Scheme
/-- An `R`-point of the **affine formal prismatization** `(Spf A₀)^△(R)`: a Cartier–Witt divisor
`divisor : CartierWittDivisor p R` with a ring homomorphism `A₀ →+* divisor.quotientRing`. -/
structure FormalPrismatizationPoint (p : ℕ) [Fact p.Prime] (A₀ : Type v) [CommRing A₀]
    (R : Type u) [CommRing R] where
  /-- The underlying Cartier–Witt divisor `D ∈ WCart(R)`. -/
  divisor : CartierWittDivisor p R
  /-- The structural ring homomorphism `A₀ →+* W̄(D)`. -/
  hom : A₀ →+* divisor.quotientRing
namespace FormalPrismatizationPoint
section General
variable {p : ℕ} [Fact p.Prime] {A₀ B₀ : Type v} [CommRing A₀] [CommRing B₀]
  {R S : Type u} [CommRing R] [CommRing S]
/-- Equivalence of `R`-points of `(Spf A₀)^△(R)`. -/
@[ext] structure Equiv (P₁ P₂ : FormalPrismatizationPoint p A₀ R) where
  /-- Equivalence of underlying Cartier–Witt divisors. -/
  equiv : P₁.divisor.Equiv P₂.divisor
  /-- Compatibility of `hom` with `equiv.quotientRingEquiv`. -/
  hom_comp : equiv.quotientRingEquiv.toRingHom.comp P₁.hom = P₂.hom
namespace Equiv
/-- An equivalence of formal prismatization points intertwines the structural homomorphisms with
`equiv.quotientRingEquiv`. -/
@[simp, grind =] theorem quotientRingEquiv_hom_apply
    {P₁ P₂ : FormalPrismatizationPoint p A₀ R} (e : P₁.Equiv P₂) (a : A₀) :
    e.equiv.quotientRingEquiv (P₁.hom a) = P₂.hom a :=
  RingHom.congr_fun e.hom_comp a

/-- Identity equivalence of a formal prismatization point. -/
noncomputable def refl (P : FormalPrismatizationPoint p A₀ R) : P.Equiv P where
  equiv := .refl P.divisor.toGeneralizedCartierDivisor
  hom_comp := by
    rw [GeneralizedCartierDivisor.Equiv.quotientRingEquiv_refl]
    exact RingHom.id_comp P.hom

/-- The underlying divisor equivalence of `refl P` is the identity equivalence. -/
@[simp, grind =] theorem refl_equiv (P : FormalPrismatizationPoint p A₀ R) :
    (refl P).equiv = .refl P.divisor.toGeneralizedCartierDivisor := rfl

/-- The identity equivalence inhabits the automorphism type `P.Equiv P`. -/
noncomputable instance instInhabited (P : FormalPrismatizationPoint p A₀ R) :
    Inhabited (P.Equiv P) := ⟨refl P⟩

/-- Symmetry of equivalences of formal prismatization points. -/
noncomputable def symm {P₁ P₂ : FormalPrismatizationPoint p A₀ R} (e : P₁.Equiv P₂) :
    P₂.Equiv P₁ where
  equiv := e.equiv.symm
  hom_comp := RingHom.ext fun a ↦ by
    change e.equiv.symm.quotientRingEquiv (P₂.hom a) = P₁.hom a
    rw [← e.quotientRingEquiv_hom_apply a]
    obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (P₁.hom a)
    rw [← hw]; rfl

/-- The underlying divisor equivalence of `e.symm` is `e.equiv.symm`. -/
@[simp, grind =] theorem symm_equiv {P₁ P₂ : FormalPrismatizationPoint p A₀ R}
    (e : P₁.Equiv P₂) : e.symm.equiv = e.equiv.symm := rfl

/-- Transitive composition of equivalences of formal prismatization points. -/
noncomputable def trans {P₁ P₂ P₃ : FormalPrismatizationPoint p A₀ R}
    (e₁₂ : P₁.Equiv P₂) (e₂₃ : P₂.Equiv P₃) : P₁.Equiv P₃ where
  equiv := e₁₂.equiv.trans e₂₃.equiv
  hom_comp := RingHom.ext fun a ↦ by
    change (e₁₂.equiv.trans e₂₃.equiv).quotientRingEquiv (P₁.hom a) = P₃.hom a
    rw [GeneralizedCartierDivisor.Equiv.quotientRingEquiv_trans, RingEquiv.trans_apply,
      e₁₂.quotientRingEquiv_hom_apply, e₂₃.quotientRingEquiv_hom_apply]

/-- The underlying divisor equivalence of `e₁₂.trans e₂₃` is `e₁₂.equiv.trans e₂₃.equiv`. -/
@[simp, grind =] theorem trans_equiv {P₁ P₂ P₃ : FormalPrismatizationPoint p A₀ R}
    (e₁₂ : P₁.Equiv P₂) (e₂₃ : P₂.Equiv P₃) :
    (e₁₂.trans e₂₃).equiv = e₁₂.equiv.trans e₂₃.equiv := rfl

/-- Symmetry of equivalences of formal prismatization points is an involution. -/
@[simp] theorem symm_symm {P₁ P₂ : FormalPrismatizationPoint p A₀ R} (e : P₁.Equiv P₂) :
    e.symm.symm = e := by ext x; rfl

/-- The inverse of the identity equivalence of a formal prismatization point is the identity. -/
@[simp] theorem symm_refl (P : FormalPrismatizationPoint p A₀ R) :
    (refl P).symm = refl P := by ext x; rfl

/-- Left identity law for composition of equivalences of formal prismatization points. -/
@[simp] theorem refl_trans {P₁ P₂ : FormalPrismatizationPoint p A₀ R} (e : P₁.Equiv P₂) :
    (refl P₁).trans e = e := by ext x; rfl

/-- Right identity law for composition of equivalences of formal prismatization points. -/
@[simp] theorem trans_refl {P₁ P₂ : FormalPrismatizationPoint p A₀ R} (e : P₁.Equiv P₂) :
    e.trans (refl P₂) = e := by ext x; rfl

/-- Composition of equivalences of formal prismatization points is associative. -/
theorem trans_assoc {P₁ P₂ P₃ P₄ : FormalPrismatizationPoint p A₀ R}
    (e₁₂ : P₁.Equiv P₂) (e₂₃ : P₂.Equiv P₃) (e₃₄ : P₃.Equiv P₄) :
    (e₁₂.trans e₂₃).trans e₃₄ = e₁₂.trans (e₂₃.trans e₃₄) := by ext x; rfl

/-- Right inverse law for equivalences of formal prismatization points. -/
@[simp] theorem self_trans_symm {P₁ P₂ : FormalPrismatizationPoint p A₀ R}
    (e : P₁.Equiv P₂) : e.trans e.symm = refl P₁ := Equiv.ext e.equiv.self_trans_symm

/-- Left inverse law for equivalences of formal prismatization points. -/
@[simp] theorem symm_trans_self {P₁ P₂ : FormalPrismatizationPoint p A₀ R}
    (e : P₁.Equiv P₂) : e.symm.trans e = refl P₂ := Equiv.ext e.equiv.symm_trans_self

/-- Inversion reverses the order of composition of equivalences of formal prismatization points. -/
@[simp] theorem symm_trans {P₁ P₂ P₃ : FormalPrismatizationPoint p A₀ R}
    (e₁₂ : P₁.Equiv P₂) (e₂₃ : P₂.Equiv P₃) :
    (e₁₂.trans e₂₃).symm = e₂₃.symm.trans e₁₂.symm := by ext x; rfl

/-- Inversion `Equiv.symm` is a bijection between `P₁.Equiv P₂` and `P₂.Equiv P₁`. -/
theorem symm_bijective {P₁ P₂ : FormalPrismatizationPoint p A₀ R} :
    Function.Bijective (symm : P₁.Equiv P₂ → P₂.Equiv P₁) :=
  Function.bijective_iff_has_inverse.mpr ⟨symm, symm_symm, symm_symm⟩
end Equiv
/-- Over any `p`-nilpotent commutative ring `R`, every ring homomorphism `P.hom : A₀ →+* W̄(D)`
automatically annihilates `p ^ M * a` for some `M ≥ 1` (uniformly in `a : A₀`). -/
theorem exists_pow_natCast_p_eq_zero (hpN : IsNilpotent (p : R))
    (P : FormalPrismatizationPoint p A₀ R) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ a : A₀, P.hom ((p : A₀) ^ M * a) = 0 := by
  obtain ⟨k, hk⟩ := P.divisor.isNilpotent_natCast_p_quotientRing hpN
  refine ⟨k + 1, Nat.le_add_left 1 k, fun a ↦ ?_⟩
  rw [map_mul, map_pow, map_natCast, pow_succ, hk, zero_mul, zero_mul]

/-- Covariant functoriality of `(Spf A₀)^△(R)` along `φ : B₀ →+* A₀` (`Spf A₀ → Spf B₀`). -/
noncomputable def mapRing (φ : B₀ →+* A₀) (P : FormalPrismatizationPoint p A₀ R) :
    FormalPrismatizationPoint p B₀ R :=
  ⟨P.divisor, P.hom.comp φ⟩

/-- `mapRing φ` preserves the underlying Cartier–Witt divisor. -/
@[simp, grind =] theorem mapRing_divisor (φ : B₀ →+* A₀) (P : FormalPrismatizationPoint p A₀ R) :
    (P.mapRing φ).divisor = P.divisor := rfl

/-- The structural homomorphism of `P.mapRing φ` evaluates as `P.hom (φ b)`. -/
@[grind =] theorem mapRing_hom_apply (φ : B₀ →+* A₀) (P : FormalPrismatizationPoint p A₀ R)
    (b : B₀) : (P.mapRing φ).hom b = P.hom (φ b) := rfl

/-- Action of `mapRing φ` on equivalences of formal prismatization points. -/
noncomputable def Equiv.mapRing (φ : B₀ →+* A₀)
    {P₁ P₂ : FormalPrismatizationPoint p A₀ R} (e : P₁.Equiv P₂) :
    (P₁.mapRing φ).Equiv (P₂.mapRing φ) where
  equiv := e.equiv
  hom_comp := by
    change e.equiv.quotientRingEquiv.toRingHom.comp (P₁.hom.comp φ) = P₂.hom.comp φ
    rw [← RingHom.comp_assoc, e.hom_comp]

/-- `Equiv.mapRing` preserves the identity equivalence. -/
@[simp] theorem Equiv.mapRing_refl (φ : B₀ →+* A₀) (P : FormalPrismatizationPoint p A₀ R) :
    (Equiv.refl P).mapRing φ = Equiv.refl (P.mapRing φ) := rfl

/-- `Equiv.mapRing` commutes with inversion of equivalences. -/
@[simp] theorem Equiv.mapRing_symm (φ : B₀ →+* A₀)
    {P₁ P₂ : FormalPrismatizationPoint p A₀ R} (e : P₁.Equiv P₂) :
    e.symm.mapRing φ = (e.mapRing φ).symm := rfl

/-- `Equiv.mapRing` preserves composition of equivalences. -/
@[simp] theorem Equiv.mapRing_trans (φ : B₀ →+* A₀)
    {P₁ P₂ P₃ : FormalPrismatizationPoint p A₀ R} (e₁₂ : P₁.Equiv P₂) (e₂₃ : P₂.Equiv P₃) :
    (e₁₂.trans e₂₃).mapRing φ = (e₁₂.mapRing φ).trans (e₂₃.mapRing φ) := rfl

/-- Base change of `(Spf A₀)^△(R)` along `f : R →+* S`. -/
noncomputable def baseChange (f : R →+* S) (P : FormalPrismatizationPoint p A₀ R) :
    FormalPrismatizationPoint p A₀ S :=
  ⟨P.divisor.baseChange f, (P.divisor.quotientMap f).comp P.hom⟩

/-- The underlying divisor of `P.baseChange f` is `P.divisor.baseChange f`. -/
@[simp, grind =] theorem baseChange_divisor (f : R →+* S) (P : FormalPrismatizationPoint p A₀ R) :
    (P.baseChange f).divisor = P.divisor.baseChange f := rfl

/-- The structural homomorphism of `P.baseChange f` postcomposes `P.hom` with
`P.divisor.quotientMap f`. -/
@[grind =] theorem baseChange_hom_apply (f : R →+* S) (P : FormalPrismatizationPoint p A₀ R)
    (a : A₀) : (P.baseChange f).hom a = P.divisor.quotientMap f (P.hom a) := rfl

/-- Action of `baseChange f` on equivalences of formal prismatization points. -/
noncomputable def Equiv.baseChange (f : R →+* S) {P₁ P₂ : FormalPrismatizationPoint p A₀ R}
    (e : P₁.Equiv P₂) : (P₁.baseChange f).Equiv (P₂.baseChange f) where
  equiv := e.equiv.baseChange (WittVector.map f)
  hom_comp := RingHom.ext fun a ↦ by
    change (e.equiv.baseChange (WittVector.map f)).quotientRingEquiv
        (P₁.divisor.quotientMap f (P₁.hom a)) =
      P₂.divisor.quotientMap f (P₂.hom a)
    rw [← e.quotientRingEquiv_hom_apply a]
    obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (P₁.hom a)
    rw [← hw]; rfl

/-- `Equiv.baseChange` preserves the identity equivalence. -/
@[simp] theorem Equiv.baseChange_refl (f : R →+* S) (P : FormalPrismatizationPoint p A₀ R) :
    (Equiv.refl P).baseChange f = Equiv.refl (P.baseChange f) :=
  Equiv.ext <| GeneralizedCartierDivisor.Equiv.baseChange_refl (WittVector.map f)
    P.divisor.toGeneralizedCartierDivisor

/-- `Equiv.baseChange` commutes with inversion of equivalences. -/
@[simp] theorem Equiv.baseChange_symm (f : R →+* S)
    {P₁ P₂ : FormalPrismatizationPoint p A₀ R} (e : P₁.Equiv P₂) :
    e.symm.baseChange f = (e.baseChange f).symm :=
  Equiv.ext <| GeneralizedCartierDivisor.Equiv.baseChange_symm (WittVector.map f) e.equiv

/-- `Equiv.baseChange` preserves composition of equivalences. -/
@[simp] theorem Equiv.baseChange_trans (f : R →+* S)
    {P₁ P₂ P₃ : FormalPrismatizationPoint p A₀ R} (e₁₂ : P₁.Equiv P₂) (e₂₃ : P₂.Equiv P₃) :
    (e₁₂.trans e₂₃).baseChange f = (e₁₂.baseChange f).trans (e₂₃.baseChange f) :=
  Equiv.ext <| GeneralizedCartierDivisor.Equiv.baseChange_trans (WittVector.map f)
    e₁₂.equiv e₂₃.equiv

/-- Hodge–Tate predicate on `FormalPrismatizationPoint`. -/
def IsHodgeTate (P : FormalPrismatizationPoint p A₀ R) : Prop := P.divisor.IsHodgeTate

/-- Equivalence characterization of `FormalPrismatizationPoint.IsHodgeTate`. -/
@[grind =] theorem isHodgeTate_iff {P : FormalPrismatizationPoint p A₀ R} :
    P.IsHodgeTate ↔ P.divisor.IsHodgeTate := Iff.rfl

/-- `IsHodgeTate` is invariant under equivalence of formal prismatization points. -/
theorem Equiv.isHodgeTate_iff {P₁ P₂ : FormalPrismatizationPoint p A₀ R}
    (e : P₁.Equiv P₂) : P₁.IsHodgeTate ↔ P₂.IsHodgeTate := e.equiv.isHodgeTate_iff

/-- Base change along `f : R →+* S` preserves `FormalPrismatizationPoint.IsHodgeTate`. -/
theorem IsHodgeTate.baseChange {P : FormalPrismatizationPoint p A₀ R} (hP : P.IsHodgeTate)
    (f : R →+* S) : (P.baseChange f).IsHodgeTate :=
  CartierWittDivisor.IsHodgeTate.baseChange hP f
end General
section AffineSchemeBridge
variable {p : ℕ} [Fact p.Prime] {A₁ R : Type u} [CommRing A₁] [CommRing R]
variable (p A₁ R) in
/-- Canonical bijection between `FormalPrismatizationPoint p A₁ R` and
`(Spec (.of A₁)).PrismatizationPoint p R` when `A₁ : Type u`. -/
noncomputable def schemePrismatizationEquiv :
    FormalPrismatizationPoint p A₁ R ≃ (Spec (.of A₁)).PrismatizationPoint p R where
  toFun P := ⟨P.divisor, Spec.homEquivRingHom.symm P.hom⟩
  invFun Q := ⟨Q.divisor, Spec.homEquivRingHom Q.point⟩
  left_inv P := by cases P; simp
  right_inv Q := by cases Q; simp

/-- `schemePrismatizationEquiv` preserves the underlying Cartier–Witt divisor. -/
@[simp, grind =] theorem schemePrismatizationEquiv_divisor (P : FormalPrismatizationPoint p A₁ R) :
    (schemePrismatizationEquiv p A₁ R P).divisor = P.divisor := rfl

/-- The scheme morphism of `schemePrismatizationEquiv p A₁ R P` is `Spec.map` of `P.hom`. -/
@[simp, grind =] theorem schemePrismatizationEquiv_point (P : FormalPrismatizationPoint p A₁ R) :
    (schemePrismatizationEquiv p A₁ R P).point = Spec.map (CommRingCat.ofHom P.hom) := rfl

/-- Canonical equivalence between groupoid morphisms in `(Spf A₁)^△(R)` and
`(Spec A₁)^△(R)` induced by `schemePrismatizationEquiv`. -/
noncomputable def Equiv.equivSchemePrismatizationEquiv
    {P₁ P₂ : FormalPrismatizationPoint p A₁ R} :
    P₁.Equiv P₂ ≃
      (schemePrismatizationEquiv p A₁ R P₁).Equiv
        (schemePrismatizationEquiv p A₁ R P₂) where
  toFun e :=
    { equiv := e.equiv
      point_comp := by
        change Spec.map (CommRingCat.ofHom e.equiv.quotientRingEquiv.toRingHom) ≫
            Spec.map (CommRingCat.ofHom P₁.hom) =
          Spec.map (CommRingCat.ofHom P₂.hom)
        rw [← Spec.map_comp]
        exact congrArg Spec.map <| CommRingCat.hom_ext e.hom_comp }
  invFun e :=
    { equiv := e.equiv
      hom_comp := Spec.homEquivRingHom.symm.injective <| by
        change Spec.map (CommRingCat.ofHom (e.equiv.quotientRingEquiv.toRingHom.comp P₁.hom)) =
          (schemePrismatizationEquiv p A₁ R P₂).point
        rw [← e.point_comp]
        exact Spec.map_comp (CommRingCat.ofHom P₁.hom)
          (CommRingCat.ofHom e.equiv.quotientRingEquiv.toRingHom) }
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Equiv.equivSchemePrismatizationEquiv` preserves the underlying divisor equivalence. -/
@[simp, grind =] theorem Equiv.equivSchemePrismatizationEquiv_equiv
    {P₁ P₂ : FormalPrismatizationPoint p A₁ R} (e : P₁.Equiv P₂) :
    (Equiv.equivSchemePrismatizationEquiv e).equiv = e.equiv := rfl

/-- The inverse of `Equiv.equivSchemePrismatizationEquiv` preserves the underlying divisor
equivalence. -/
@[simp, grind =] theorem Equiv.equivSchemePrismatizationEquiv_symm_equiv
    {P₁ P₂ : FormalPrismatizationPoint p A₁ R}
    (e : (schemePrismatizationEquiv p A₁ R P₁).Equiv
      (schemePrismatizationEquiv p A₁ R P₂)) :
    (Equiv.equivSchemePrismatizationEquiv.symm e).equiv = e.equiv := rfl

/-- `Equiv.equivSchemePrismatizationEquiv` sends the identity equivalence to the identity
equivalence. -/
@[simp] theorem Equiv.equivSchemePrismatizationEquiv_refl (P : FormalPrismatizationPoint p A₁ R) :
    Equiv.equivSchemePrismatizationEquiv (Equiv.refl P) =
      Scheme.PrismatizationPoint.Equiv.refl (schemePrismatizationEquiv p A₁ R P) := rfl

/-- `Equiv.equivSchemePrismatizationEquiv` commutes with inversion of equivalences. -/
@[simp] theorem Equiv.equivSchemePrismatizationEquiv_symm
    {P₁ P₂ : FormalPrismatizationPoint p A₁ R} (e : P₁.Equiv P₂) :
    Equiv.equivSchemePrismatizationEquiv e.symm =
      (Equiv.equivSchemePrismatizationEquiv e).symm := rfl

/-- `Equiv.equivSchemePrismatizationEquiv` preserves composition of equivalences. -/
@[simp] theorem Equiv.equivSchemePrismatizationEquiv_trans
    {P₁ P₂ P₃ : FormalPrismatizationPoint p A₁ R}
    (e₁₂ : P₁.Equiv P₂) (e₂₃ : P₂.Equiv P₃) :
    Equiv.equivSchemePrismatizationEquiv (e₁₂.trans e₂₃) =
      (Equiv.equivSchemePrismatizationEquiv e₁₂).trans
        (Equiv.equivSchemePrismatizationEquiv e₂₃) := rfl
end AffineSchemeBridge
end FormalPrismatizationPoint
end AlgebraicGeometry
namespace IsPrism
section PrismaticAtlas
open AlgebraicGeometry
variable {p : ℕ} [hp : Fact p.Prime] {A B R S : Type u} [CommRing A] [CommRing B]
  [DeltaRing p A] [DeltaRing p B] {I : Ideal A} {J : Ideal B} [IsPrism p I] [IsPrism p J]
  [CommRing R] [CommRing S]
variable (p I) in
/-- Underlying generalized Cartier divisor `(I ⊗_A W(R) → W(R))` attached to a prism `(A, I)` and
a ring homomorphism `f : A →+* R` via Joyal's `δ`-lift `WittVector.deltaLift p f`. -/
noncomputable def atlasGeneralizedDivisor (f : A →+* R) :
    GeneralizedCartierDivisor (WittVector p R) :=
  let : Module.Invertible A I := IsPrism.invertible (p := p) (I := I)
  (GeneralizedCartierDivisor.ofInvertibleIdeal I).baseChange (WittVector.deltaLift p f).toRingHom

/-- The ideal cut out by `atlasGeneralizedDivisor p I f` is the image of `I` under
`WittVector.deltaLift p f`. -/
@[simp, grind =] theorem ideal_atlasGeneralizedDivisor (f : A →+* R) :
    (atlasGeneralizedDivisor p I f).ideal = I.map (WittVector.deltaLift p f).toRingHom := by
  let : Module.Invertible A I := IsPrism.invertible (p := p) (I := I)
  dsimp only [atlasGeneralizedDivisor]
  rw [GeneralizedCartierDivisor.ideal_baseChange, GeneralizedCartierDivisor.ideal_ofInvertibleIdeal]

private theorem isNilpotent_pow_mul_right {C : Type*} [CommRing C] {a : C} (ha : IsNilpotent a)
    {m : ℕ} (hm : m ≠ 0) (b : C) : IsNilpotent (a ^ m * b) :=
  let ⟨k, hk⟩ := ha
  ⟨k, by rw [mul_pow, ← pow_mul, mul_comm m k, pow_mul, hk, zero_pow hm, zero_mul]⟩

omit hp in
private theorem isNilpotent_carry_left {C : Type*} [CommRing C] {x : C} (hx : IsNilpotent x)
    (y : C) : IsNilpotent (DeltaRing.carry p x y) := by
  rw [DeltaRing.carry_def]
  have hsum : ∀ s : Finset ℕ, (∀ i ∈ s, 0 < i) →
      IsNilpotent (∑ i ∈ s, ((p.choose i / p : ℕ) : C) * x ^ i * y ^ (p - i)) := fun s ↦
    Finset.induction_on s (fun _ ↦ IsNilpotent.zero) fun i t hit ih hs ↦ by
      rw [Finset.sum_insert hit]
      have hi0 : i ≠ 0 := (hs i (Finset.mem_insert_self i t)).ne'
      have hterm : IsNilpotent (((p.choose i / p : ℕ) : C) * x ^ i * y ^ (p - i)) := by
        have hcomm_eq : ((p.choose i / p : ℕ) : C) * x ^ i * y ^ (p - i) =
            x ^ i * (((p.choose i / p : ℕ) : C) * y ^ (p - i)) := by ring
        rw [hcomm_eq]; exact isNilpotent_pow_mul_right hx hi0 _
      exact (Commute.all _ _).isNilpotent_add hterm
        (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
  exact hsum _ fun _ hi ↦ (Finset.mem_Ioo.mp hi).1

variable (p I) in
/-- **Prismatic Atlas Theorem (i)**: for a prism `(A, I)`, a `p`-nilpotent commutative ring `R`,
and `f : A →+* R` sending `I` into the nilradical of `R`, `atlasGeneralizedDivisor p I f` satisfies
`IsCartierWitt`. -/
theorem isCartierWitt_atlasGeneralizedDivisor (hpN : IsNilpotent (p : R)) (f : A →+* R)
    (hf : ∀ x ∈ I, IsNilpotent (f x)) :
    (atlasGeneralizedDivisor p I f).IsCartierWitt := by
  let : Module.Invertible A I := IsPrism.invertible (p := p) (I := I)
  let D₀ := GeneralizedCartierDivisor.ofInvertibleIdeal I
  let ft := WittVector.deltaLift p f
  change (D₀.baseChange ft.toRingHom).IsCartierWitt
  rw [GeneralizedCartierDivisor.isCartierWitt_iff]
  refine ⟨fun z ↦ ?_, ?_⟩
  · have hz_mem : (D₀.baseChange ft.toRingHom).map z ∈ I.map ft.toRingHom := by
      have hmem := (D₀.baseChange ft.toRingHom).map_mem_ideal z
      rwa [GeneralizedCartierDivisor.ideal_baseChange,
        GeneralizedCartierDivisor.ideal_ofInvertibleIdeal] at hmem
    refine Submodule.span_induction (p := fun w _ ↦ IsNilpotent (w.coeff 0)) ?_ ?_ ?_ ?_ hz_mem
    · rintro _ ⟨x, hx, rfl⟩
      change IsNilpotent ((ft x).coeff 0); rw [WittVector.coeff_zero_deltaLift]
      exact hf x hx
    · rw [WittVector.zero_coeff]; exact IsNilpotent.zero
    · intro u v _ _ hu hv; rw [WittVector.add_coeff_zero]
      exact (Commute.all _ _).isNilpotent_add hu hv
    · intro c u _ ⟨k, hk⟩
      exact ⟨k, by rw [smul_eq_mul, WittVector.mul_coeff_zero, mul_pow, hk, mul_zero]⟩
  · set b : Ideal R := Ideal.span (Set.range fun z : (D₀.baseChange ft.toRingHom).carrier ↦
      ((D₀.baseChange ft.toRingHom).map z).coeff 1)
    have hdelta_mem : ∀ y ∈ I, f (DeltaRing.delta p y) ∈ b := fun y hy ↦ by
      let y₀ : D₀.carrier := ⟨y, hy⟩
      refine Ideal.subset_span ⟨D₀.baseChangePure ft.toRingHom 1 y₀, ?_⟩
      dsimp only
      rw [GeneralizedCartierDivisor.baseChange_map_pure, one_mul,
        show D₀.map y₀ = y from rfl, DeltaRingHom.toRingHom_apply,
        ← WittVector.delta_coeff_zero, ← ft.map_delta, WittVector.coeff_zero_deltaLift]
    have hmap_decomp : ∀ y ∈ Ideal.map (DeltaRing.frobeniusLift p) I,
        ∃ x₁ ∈ I, ∃ c : A, f c ∈ b ∧ y = x₁ + (p : A) * c := fun y hy ↦ by
      refine Submodule.span_induction
        (p := fun y _ ↦ ∃ x₁ ∈ I, ∃ c : A, f c ∈ b ∧ y = x₁ + (p : A) * c) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨z, hz, rfl⟩
        refine ⟨z ^ p, I.pow_mem_of_mem hz p hp.out.pos, DeltaRing.delta p z,
          hdelta_mem z hz, DeltaRing.frobeniusLift_apply z⟩
      · exact ⟨0, I.zero_mem, 0, by rw [map_zero]; exact b.zero_mem, by simp⟩
      · rintro u v _ _ ⟨x₁, hx₁, c₁, hc₁, rfl⟩ ⟨x₂, hx₂, c₂, hc₂, rfl⟩
        exact ⟨x₁ + x₂, I.add_mem hx₁ hx₂, c₁ + c₂,
          by rw [map_add]; exact b.add_mem hc₁ hc₂, by ring⟩
      · rintro a u _ ⟨x₁, hx₁, c₁, hc₁, rfl⟩
        refine ⟨a * x₁, I.mul_mem_left a hx₁, a * c₁, ?_, by rw [smul_eq_mul]; ring⟩
        rw [map_mul]; exact b.mul_mem_left (f a) hc₁
    obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := Submodule.mem_sup.mp (IsPrism.p_mem (p := p) (I := I))
    obtain ⟨x₁, hx₁, c, hfc, rfl⟩ := hmap_decomp y₀ hy₀
    set x : A := x₀ + x₁
    have hx : x ∈ I := I.add_mem hx₀ hx₁
    have hp_eq : (p : A) = x + (p : A) * c := by dsimp only [x]; linear_combination -hxy₀
    have hδp := congrArg (fun a : A ↦ f (DeltaRing.delta p a)) hp_eq
    rw [DeltaRing.delta_natCast_p, DeltaRing.delta_add, DeltaRing.delta_mul] at hδp
    simp only [map_sub, map_one, map_pow, map_natCast, map_add, map_mul,
      DeltaRing.map_carry] at hδp
    let u_b : R := f (DeltaRing.delta p x) + f c ^ p * f (DeltaRing.delta p (p : A))
    have hub_mem : u_b ∈ b := by
      refine b.add_mem (hdelta_mem x hx) ?_
      have hpow_c : f c ^ p = f c ^ (p - 1) * f c := by
        rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
      rw [hpow_c, mul_right_comm]
      exact b.mul_mem_left _ hfc
    let n_rem : R := (p : R) ^ (p - 1) + (p : R) ^ p * f (DeltaRing.delta p c) +
      (p : R) * f (DeltaRing.delta p (p : A)) * f (DeltaRing.delta p c) -
      DeltaRing.carry p (f x) ((p : R) * f c)
    have hn_nilp : IsNilpotent n_rem := by
      have hn1 : IsNilpotent ((p : R) ^ (p - 1)) := by
        simpa using isNilpotent_pow_mul_right hpN (Nat.sub_ne_zero_of_lt hp.out.one_lt) (1 : R)
      have hn2 := isNilpotent_pow_mul_right hpN hp.out.ne_zero (f (DeltaRing.delta p c))
      have hn3 : IsNilpotent ((p : R) * f (DeltaRing.delta p (p : A)) * f (DeltaRing.delta p c)) :=
        by simpa [mul_assoc] using isNilpotent_pow_mul_right hpN one_ne_zero
             (f (DeltaRing.delta p (p : A)) * f (DeltaRing.delta p c))
      exact (Commute.all _ _).isNilpotent_sub
        ((Commute.all _ _).isNilpotent_add ((Commute.all _ _).isNilpotent_add hn1 hn2) hn3)
        (isNilpotent_carry_left (hf x hx) _)
    have hub_eq : u_b = 1 - n_rem := by dsimp only [u_b, n_rem]; linear_combination -hδp
    exact Ideal.eq_top_of_isUnit_mem b hub_mem (hub_eq ▸ hn_nilp.isUnit_one_sub)

variable (p I) in
/-- **Prismatic Atlas Cartier–Witt Divisor**: `D_{A, I}(f) ∈ WCart(R)` attached to a prism `(A, I)`
and a ring homomorphism `f : A →+* R` sending `I` into the nilradical of a `p`-nilpotent ring `R`.
-/
noncomputable def atlasCartierWittDivisor (hpN : IsNilpotent (p : R)) (f : A →+* R)
    (hf : ∀ x ∈ I, IsNilpotent (f x)) : CartierWittDivisor p R :=
  CartierWittDivisor.ofIsCartierWitt (atlasGeneralizedDivisor p I f)
    (isCartierWitt_atlasGeneralizedDivisor p I hpN f hf)

/-- The ideal cut out by `atlasCartierWittDivisor p I hpN f hf` is the image of `I` under
`WittVector.deltaLift p f`. -/
@[simp, grind =] theorem ideal_atlasCartierWittDivisor (hpN : IsNilpotent (p : R)) (f : A →+* R)
    (hf : ∀ x ∈ I, IsNilpotent (f x)) :
    (atlasCartierWittDivisor p I hpN f hf).ideal = I.map (WittVector.deltaLift p f).toRingHom :=
  ideal_atlasGeneralizedDivisor (p := p) (I := I) f

variable (p I) in
/-- **Prismatic Atlas Quotient Homomorphism** `η_{A, I}(f) : A / I →+* W̄(D_{A, I}(f))` descended
from Joyal's `δ`-lift `WittVector.deltaLift p f : A →δ[p] W(R)`. -/
noncomputable def atlasQuotientHom (hpN : IsNilpotent (p : R)) (f : A →+* R)
    (hf : ∀ x ∈ I, IsNilpotent (f x)) :
    (A ⧸ I) →+* (atlasCartierWittDivisor p I hpN f hf).quotientRing :=
  Ideal.quotientMap (atlasCartierWittDivisor p I hpN f hf).ideal
    (WittVector.deltaLift p f).toRingHom
    (by rw [ideal_atlasCartierWittDivisor]; exact Ideal.le_comap_map)

/-- Evaluation of `atlasQuotientHom` on a quotient class `Ideal.Quotient.mk I a`. -/
@[simp, grind =] theorem atlasQuotientHom_mk (hpN : IsNilpotent (p : R)) (f : A →+* R)
    (hf : ∀ x ∈ I, IsNilpotent (f x)) (a : A) :
    atlasQuotientHom p I hpN f hf (Ideal.Quotient.mk I a) =
      Ideal.Quotient.mk (atlasCartierWittDivisor p I hpN f hf).ideal
        (WittVector.deltaLift p f a) := rfl

/-- **Base-change equality of prismatic atlas ideals**: base-changing `D_{A, I}(f)` along
`h : R →+* S` cuts out the exact same ideal in `W(S)` as `D_{A, I}(h.comp f)`, inducing a canonical
ring isomorphism between their quotient rings commuting with `atlasQuotientHom`. -/
theorem ideal_baseChange_atlasCartierWittDivisor (hpN : IsNilpotent (p : R)) (f : A →+* R)
    (hf : ∀ x ∈ I, IsNilpotent (f x)) (h : R →+* S) :
    ((atlasCartierWittDivisor p I hpN f hf).baseChange h).ideal =
      (atlasCartierWittDivisor p I (by simpa only [map_natCast] using hpN.map h) (h.comp f)
        (fun x hx ↦ (hf x hx).map h)).ideal := by
  have hlift : (WittVector.map h).comp (WittVector.deltaLift p f).toRingHom =
      (WittVector.deltaLift p (h.comp f)).toRingHom := RingHom.ext fun a ↦ by
    rw [RingHom.comp_apply, DeltaRingHom.toRingHom_apply, DeltaRingHom.toRingHom_apply]
    have ha := DFunLike.congr_fun (WittVector.mapDeltaRingHom_comp_deltaLift (p := p) h f) a
    simpa only [DeltaRingHom.comp_apply, WittVector.mapDeltaRingHom_apply] using ha
  rw [CartierWittDivisor.ideal_baseChange, ideal_atlasCartierWittDivisor,
    ideal_atlasCartierWittDivisor, Ideal.map_map, hlift]

/-- **Base-change compatibility of `atlasQuotientHom`** along `h : R →+* S`. -/
theorem atlasQuotientMap_eq (hpN : IsNilpotent (p : R)) (f : A →+* R)
    (hf : ∀ x ∈ I, IsNilpotent (f x)) (h : R →+* S) (q : A ⧸ I) :
    Ideal.quotEquivOfEq (ideal_baseChange_atlasCartierWittDivisor hpN f hf h)
        ((atlasCartierWittDivisor p I hpN f hf).quotientMap h
          (atlasQuotientHom p I hpN f hf q)) =
      atlasQuotientHom p I (by simpa only [map_natCast] using hpN.map h) (h.comp f)
        (fun x hx ↦ (hf x hx).map h) q := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  change Ideal.Quotient.mk _ (WittVector.map h (WittVector.deltaLift p f a)) =
    Ideal.Quotient.mk _ (WittVector.deltaLift p (h.comp f) a)
  congr 1
  have ha := DFunLike.congr_fun (WittVector.mapDeltaRingHom_comp_deltaLift (p := p) h f) a
  simpa only [DeltaRingHom.comp_apply, WittVector.mapDeltaRingHom_apply] using ha

/-- **Naturality of `atlasQuotientHom` along a prism morphism** `g : PrismHom p I J`: the induced
homomorphism on `A ⧸ I →+* B ⧸ J` commutes with the quotient maps from `A` and `B` into the
Cartier–Witt quotients. -/
theorem atlasQuotientHom_comp_prismHom (g : PrismHom p I J) (hpN : IsNilpotent (p : R))
    (fB : B →+* R) (hfB : ∀ y ∈ J, IsNilpotent (fB y)) :
    (Ideal.quotientMap (atlasCartierWittDivisor p J hpN fB hfB).ideal (RingHom.id (WittVector p R))
        (by
          rw [ideal_atlasCartierWittDivisor, ideal_atlasCartierWittDivisor, Ideal.comap_id]
          rw [show fB.comp g.toRingHom = fB.comp g.toDeltaRingHom.toRingHom from rfl,
            ← WittVector.deltaLift_comp_deltaRingHom]
          change I.map ((WittVector.deltaLift p fB).toRingHom.comp g.toRingHom) ≤ _
          rw [← Ideal.map_map]
          exact Ideal.map_mono g.ideal_map_le)).comp
      (atlasQuotientHom p I hpN (fB.comp g.toRingHom) (fun _ hx ↦ hfB _ (g.map_mem hx))) =
    (atlasQuotientHom p J hpN fB hfB).comp
      (Ideal.quotientMap J g.toRingHom (Ideal.map_le_iff_le_comap.mp g.ideal_map_le)) := by
  ext a
  change Ideal.Quotient.mk _ (WittVector.deltaLift p (fB.comp g.toDeltaRingHom.toRingHom) a) =
    Ideal.Quotient.mk _ (WittVector.deltaLift p fB (g a))
  rw [← WittVector.deltaLift_comp_deltaRingHom]; rfl

variable (p I) in
/-- **Prismatic Atlas Map into `(Spf (A ⧸ I))^△(R)`**: pairs the prismatic atlas Cartier–Witt
divisor `atlasCartierWittDivisor` with the descended quotient homomorphism `atlasQuotientHom`. -/
noncomputable def atlasFormalPrismatizationPoint (hpN : IsNilpotent (p : R)) (f : A →+* R)
    (hf : ∀ x ∈ I, IsNilpotent (f x)) : FormalPrismatizationPoint p (A ⧸ I) R :=
  ⟨atlasCartierWittDivisor p I hpN f hf, atlasQuotientHom p I hpN f hf⟩

/-- The underlying divisor of `atlasFormalPrismatizationPoint` is `atlasCartierWittDivisor`. -/
@[simp, grind =] theorem atlasFormalPrismatizationPoint_divisor (hpN : IsNilpotent (p : R))
    (f : A →+* R) (hf : ∀ x ∈ I, IsNilpotent (f x)) :
    (atlasFormalPrismatizationPoint p I hpN f hf).divisor =
      atlasCartierWittDivisor p I hpN f hf := rfl

/-- The underlying ring homomorphism of `atlasFormalPrismatizationPoint` is `atlasQuotientHom`. -/
@[simp, grind =] theorem atlasFormalPrismatizationPoint_hom (hpN : IsNilpotent (p : R))
    (f : A →+* R) (hf : ∀ x ∈ I, IsNilpotent (f x)) :
    (atlasFormalPrismatizationPoint p I hpN f hf).hom =
      atlasQuotientHom p I hpN f hf := rfl

variable (p I) in
/-- **Prismatic Atlas Map into `(Spec (A ⧸ I))^△(R)`**: image of `atlasFormalPrismatizationPoint`
under the affine scheme prismatization equivalence. -/
noncomputable def atlasSchemePrismatizationPoint (hpN : IsNilpotent (p : R)) (f : A →+* R)
    (hf : ∀ x ∈ I, IsNilpotent (f x)) : (Spec (.of (A ⧸ I))).PrismatizationPoint p R :=
  FormalPrismatizationPoint.schemePrismatizationEquiv p (A ⧸ I) R
    (atlasFormalPrismatizationPoint p I hpN f hf)

/-- The underlying divisor of `atlasSchemePrismatizationPoint` is `atlasCartierWittDivisor`. -/
@[simp, grind =] theorem atlasSchemePrismatizationPoint_divisor (hpN : IsNilpotent (p : R))
    (f : A →+* R) (hf : ∀ x ∈ I, IsNilpotent (f x)) :
    (atlasSchemePrismatizationPoint p I hpN f hf).divisor =
      atlasCartierWittDivisor p I hpN f hf := rfl

/-- The underlying scheme morphism of `atlasSchemePrismatizationPoint` is `Spec.map` of
`atlasQuotientHom`. -/
@[simp, grind =] theorem atlasSchemePrismatizationPoint_point (hpN : IsNilpotent (p : R))
    (f : A →+* R) (hf : ∀ x ∈ I, IsNilpotent (f x)) :
    (atlasSchemePrismatizationPoint p I hpN f hf).point =
      Spec.map (CommRingCat.ofHom (atlasQuotientHom p I hpN f hf)) := rfl
end PrismaticAtlas
end IsPrism
namespace AlgebraicGeometry
section Witnesses
variable (p : ℕ) [hp : Fact p.Prime]
/-- Domain-authentic `[Nontrivial]` witness exercising `hodgeTateSection`,
`hodgeTateSpecialization_hodgeTateSection`, and `IsPrism.atlasCartierWittDivisor` over `ZMod p`. -/
theorem exists_nontrivial_prismatization_zmod :
    Nontrivial (ZMod p) ∧
      (let X := Spec (CommRingCat.of (ZMod p))
       (X.hodgeTateSection p (ZMod p) (𝟙 X)).IsHodgeTate ∧
       (X.hodgeTateSection p (ZMod p) (𝟙 X)).hodgeTateSpecialization
         (Scheme.isHodgeTate_hodgeTateSection (𝟙 X)) = 𝟙 X) ∧
      ∃ P : FormalPrismatizationPoint p
          (WittVector p (ZMod p) ⧸ Ideal.span {(p : WittVector p (ZMod p))}) (ZMod p),
        P.IsHodgeTate := by
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.out.ne_one
  refine ⟨this, ⟨Scheme.isHodgeTate_hodgeTateSection _,
    Scheme.hodgeTateSpecialization_hodgeTateSection _⟩, ?_⟩
  let I : Ideal (WittVector p (ZMod p)) := Ideal.span {(p : WittVector p (ZMod p))}
  let f : WittVector p (ZMod p) →+* ZMod p := WittVector.constantCoeff
  have hp0 : IsNilpotent (p : ZMod p) := ⟨1, by simp⟩
  have hf : ∀ x ∈ I, IsNilpotent (f x) := by
    intro x hx; obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
    exact ⟨1, by simp [f, WittVector.mul_coeff_zero, WittVector.coeff_p_zero]⟩
  refine ⟨IsPrism.atlasFormalPrismatizationPoint p I hp0 f hf, ?_⟩
  rw [FormalPrismatizationPoint.isHodgeTate_iff, CartierWittDivisor.isHodgeTate_iff]
  intro z
  have hz : ((IsPrism.atlasCartierWittDivisor p I hp0 f hf).map z) ∈
      I.map (WittVector.deltaLift p f).toRingHom := by
    rw [← IsPrism.ideal_atlasCartierWittDivisor (p := p) (I := I) hp0 f hf]
    exact GeneralizedCartierDivisor.map_mem_ideal _ z
  refine Submodule.span_induction (p := fun w _ ↦ w.coeff 0 = 0) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨_, hx, rfl⟩; obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
    simp [f, WittVector.mul_coeff_zero, WittVector.coeff_p_zero]
  · exact WittVector.zero_coeff p (ZMod p) 0
  · intro u v _ _ hu hv; rw [WittVector.add_coeff_zero, hu, hv, add_zero]
  · intro c u _ hu; rw [smul_eq_mul, WittVector.mul_coeff_zero, hu, mul_zero]

/-- Domain-authentic `[Nontrivial]` negative witness: on `Spec ℤ` over `ZMod (p ^ 2)`, the de Rham
section produces a point in `(Spec ℤ)^△(ZMod (p ^ 2))` that does **not** lie in the Hodge–Tate
fiber. -/
theorem exists_not_isHodgeTate_prismatization_zmod_sq :
    Nontrivial (ZMod (p ^ 2)) ∧
      ∃ P : (Spec (CommRingCat.of ℤ)).PrismatizationPoint p (ZMod (p ^ 2)),
        ¬ P.IsHodgeTate := by
  have hp_lt : p < p ^ 2 := by have := hp.out.one_lt; nlinarith
  have hp_pos := hp.out.pos
  let hp2 : IsNilpotent (p : ZMod (p ^ 2)) := ⟨2, by norm_cast; exact ZMod.natCast_self (p ^ 2)⟩
  let D := CartierWittDivisor.deRham p (ZMod (p ^ 2)) hp2
  refine ⟨ZMod.nontrivial_iff.mpr (by omega),
    Scheme.deRhamSection p (Spec (.of ℤ)) (ZMod (p ^ 2)) hp2
      (Spec.map (CommRingCat.ofHom (Int.castRingHom D.quotientRing))), ?_⟩
  rw [Scheme.PrismatizationPoint.isHodgeTate_iff, Scheme.deRhamSection_divisor,
    CartierWittDivisor.isHodgeTate_deRham_iff, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hp_pos hp_lt
end Witnesses
end AlgebraicGeometry
