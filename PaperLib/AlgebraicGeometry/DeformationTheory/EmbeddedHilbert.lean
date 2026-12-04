module

public import PaperLib.RingTheory.Smooth.Exal.FormallySmooth

/-!
# Normal Modules and Embedded Square-Zero Deformations of Ideals

Let `P` be a commutative ring and `I₀ : Ideal P` an ideal with quotient ring `B₀ = P ⧸ I₀` and
conormal `B₀`-module `I₀.Cotangent = I₀ ⧸ I₀²`. This module develops the algebraic normal-module
and trivial square-zero extension foundations of Grothendieck's local embedded Hilbert functor:

1. **Normal modules (`Ideal.NormalModule`, `Ideal.IntrinsicNormalModule`)**:
   For any `(P ⧸ I₀)`-module `Q`, `I₀.NormalModule Q` is `I₀.Cotangent →ₗ[P ⧸ I₀] Q`
   (specializing at `Q = P ⧸ I₀` to `I₀.IntrinsicNormalModule`), equipped with functoriality
   (`Ideal.NormalModule.lmap`, `Ideal.NormalModule.congr`), vanishing at `⊥` and `⊤`, and the
   regular-element evaluation isomorphism `Ideal.quotientSpanSingletonNormalEquiv` (with
   hyperplane specialization `Ideal.polynomialSpanXSubCIntrinsicNormalEquiv`).
2. **Embedded square-zero deformations (`Ideal.IsEmbeddedSqZeroDeformation`)**:
   Inside `TrivSqZeroExt P N`, an ideal `ℐ` is an embedded square-zero deformation of `I₀` if
   `ℐ.map (TrivSqZeroExt.fstHom P P N).toRingHom = I₀` and
   `∀ n : N, TrivSqZeroExt.inr n ∈ ℐ ↔ n ∈ (I₀ • ⊤ : Submodule P N)`. We establish automatic
   containment `I₀ • N ≤ inr⁻¹(ℐ)` whenever `ℐ` projects onto `I₀`, equivalence with short
   exactness of `0 → N ⧸ (I₀ • ⊤) → (TrivSqZeroExt P N) ⧸ ℐ → P ⧸ I₀ → 0`, the canonical
   `TauCeti.SquareZeroExtension` structure on `(TrivSqZeroExt P N) ⧸ ℐ`, and the explicit
   bijection `Ideal.embeddedSqZeroDeformationEquiv` sending `0` to
   `Ideal.trivialEmbeddedSqZeroDeformation I₀ N`.

## Main declarations

- `Ideal.NormalModule`, `Ideal.IntrinsicNormalModule`, `Ideal.NormalModule.lmap`,
  `Ideal.NormalModule.congr`, `Ideal.quotientSpanSingletonNormalEquiv`,
  `Ideal.quotientSpanSingletonIntrinsicNormalEquiv`,
  `Ideal.polynomialSpanXSubCIntrinsicNormalEquiv`.
- `Ideal.IsEmbeddedSqZeroDeformation`, `Ideal.isEmbeddedSqZeroDeformation_iff`,
  `Ideal.inr_mem_of_map_fstHom_eq`, `Ideal.not_isEmbeddedSqZeroDeformation_comap_fstHom`,
  `Ideal.trivialEmbeddedSqZeroDeformation`, `Ideal.isEmbeddedSqZeroDeformation_trivial`,
  `Ideal.embeddedQuotientInr`, `Ideal.embeddedQuotientFst`,
  `Ideal.exact_embeddedQuotientInr_embeddedQuotientFst`,
  `Ideal.embeddedQuotientInr_injective_iff`, `Ideal.embeddedQuotient_shortExact_iff`,
  `Ideal.IsEmbeddedSqZeroDeformation.toSquareZeroExtension`,
  `Ideal.embeddedSqZeroDeformationOfNormal`, `Ideal.normalOfEmbeddedSqZeroDeformation`,
  `Ideal.embeddedSqZeroDeformationEquiv`.
-/

@[expose] public section

open Polynomial TensorProduct TrivSqZeroExt TauCeti

/-! ### 1. Normal modules and regular principal evaluations -/

namespace Ideal

section NormalModule

variable {P : Type*} [CommRing P]

/-- For an ideal `I₀ : Ideal P` and a `(P ⧸ I₀)`-module `Q`, the `Q`-valued normal module
`N_{I₀ / P}(Q) = Hom_{P ⧸ I₀}(I₀ ⧸ I₀², Q)` of `Spec(P ⧸ I₀) ↪ Spec(P)`. -/
def NormalModule (I₀ : Ideal P) (Q : Type*) [AddCommGroup Q] [Module (P ⧸ I₀) Q] : Type _ :=
  I₀.Cotangent →ₗ[P ⧸ I₀] Q

/-- Additive commutative group structure on `Ideal.NormalModule I₀ Q`. -/
instance instAddCommGroupNormalModule (I₀ : Ideal P) (Q : Type*) [AddCommGroup Q]
    [Module (P ⧸ I₀) Q] : AddCommGroup (I₀.NormalModule Q) :=
  inferInstanceAs (AddCommGroup (I₀.Cotangent →ₗ[P ⧸ I₀] Q))

/-- `(P ⧸ I₀)`-module structure on `Ideal.NormalModule I₀ Q`. -/
instance instModuleNormalModule (I₀ : Ideal P) (Q : Type*) [AddCommGroup Q]
    [Module (P ⧸ I₀) Q] : Module (P ⧸ I₀) (I₀.NormalModule Q) :=
  inferInstanceAs (Module (P ⧸ I₀) (I₀.Cotangent →ₗ[P ⧸ I₀] Q))

/-- Induced `S`-module structure on `Ideal.NormalModule I₀ Q` for any commuting scalar `Semiring S`
action on `Q`. -/
instance instModuleNormalModuleOfSMulCommClass {S : Type*} [Semiring S] (I₀ : Ideal P) (Q : Type*)
    [AddCommGroup Q] [Module S Q] [Module (P ⧸ I₀) Q] [SMulCommClass (P ⧸ I₀) S Q] :
    Module S (I₀.NormalModule Q) :=
  inferInstanceAs (Module S (I₀.Cotangent →ₗ[P ⧸ I₀] Q))

/-- Scalar-tower compatibility `IsScalarTower S (P ⧸ I₀) (I₀.NormalModule Q)`. -/
instance instIsScalarTowerNormalModule {S : Type*} [Semiring S] (I₀ : Ideal P) (Q : Type*)
    [AddCommGroup Q] [Module S Q] [Module (P ⧸ I₀) Q] [SMul S (P ⧸ I₀)]
    [SMulCommClass (P ⧸ I₀) S Q] [IsScalarTower S (P ⧸ I₀) Q] :
    IsScalarTower S (P ⧸ I₀) (I₀.NormalModule Q) :=
  inferInstanceAs (IsScalarTower S (P ⧸ I₀) (I₀.Cotangent →ₗ[P ⧸ I₀] Q))

/-- `FunLike` coercion from `Ideal.NormalModule I₀ Q` to maps `I₀.Cotangent → Q`. -/
instance instFunLikeNormalModule (I₀ : Ideal P) (Q : Type*) [AddCommGroup Q]
    [Module (P ⧸ I₀) Q] : FunLike (I₀.NormalModule Q) I₀.Cotangent Q :=
  inferInstanceAs (FunLike (I₀.Cotangent →ₗ[P ⧸ I₀] Q) I₀.Cotangent Q)

/-- `(P ⧸ I₀)`-linear map class structure on `Ideal.NormalModule I₀ Q`. -/
instance instLinearMapClassNormalModule (I₀ : Ideal P) (Q : Type*) [AddCommGroup Q]
    [Module (P ⧸ I₀) Q] : LinearMapClass (I₀.NormalModule Q) (P ⧸ I₀) I₀.Cotangent Q :=
  inferInstanceAs (LinearMapClass (I₀.Cotangent →ₗ[P ⧸ I₀] Q) (P ⧸ I₀) I₀.Cotangent Q)

/-- Inhabited instance on `Ideal.NormalModule I₀ Q` given by `0`. -/
instance instInhabitedNormalModule (I₀ : Ideal P) (Q : Type*) [AddCommGroup Q]
    [Module (P ⧸ I₀) Q] : Inhabited (I₀.NormalModule Q) := ⟨0⟩

/-- Applying the zero normal-module homomorphism returns `0`. -/
theorem NormalModule.zero_apply {I₀ : Ideal P} {Q : Type*} [AddCommGroup Q] [Module (P ⧸ I₀) Q]
    (c : I₀.Cotangent) : (0 : I₀.NormalModule Q) c = 0 := rfl

/-- Pointwise evaluation of a sum in `Ideal.NormalModule I₀ Q`. -/
@[simp, grind =]
theorem NormalModule.add_apply {I₀ : Ideal P} {Q : Type*} [AddCommGroup Q] [Module (P ⧸ I₀) Q]
    (φ ψ : I₀.NormalModule Q) (c : I₀.Cotangent) : (φ + ψ) c = φ c + ψ c := rfl

/-- Pointwise evaluation of the negation of an element of `Ideal.NormalModule I₀ Q`. -/
@[simp, grind =]
theorem NormalModule.neg_apply {I₀ : Ideal P} {Q : Type*} [AddCommGroup Q] [Module (P ⧸ I₀) Q]
    (φ : I₀.NormalModule Q) (c : I₀.Cotangent) : (-φ) c = -φ c := rfl

/-- Pointwise evaluation of scalar multiplication on `Ideal.NormalModule I₀ Q`. -/
@[simp, grind =]
theorem NormalModule.smul_apply {I₀ : Ideal P} {Q : Type*} [AddCommGroup Q] [Module (P ⧸ I₀) Q]
    (b : P ⧸ I₀) (φ : I₀.NormalModule Q) (c : I₀.Cotangent) : (b • φ) c = b • φ c := rfl

/-- Extensionality of normal-module homomorphisms on cotangent classes. -/
@[ext]
theorem NormalModule.ext {I₀ : Ideal P} {Q : Type*} [AddCommGroup Q] [Module (P ⧸ I₀) Q]
    {φ ψ : I₀.NormalModule Q} (h : ∀ c : I₀.Cotangent, φ c = ψ c) : φ = ψ :=
  LinearMap.ext h

/-- Two normal-module homomorphisms are equal if they agree on `I₀.toCotangent x` for all
`x : I₀`. -/
theorem NormalModule.ext_toCotangent {I₀ : Ideal P} {Q : Type*} [AddCommGroup Q]
    [Module (P ⧸ I₀) Q] {φ ψ : I₀.NormalModule Q}
    (h : ∀ x : I₀, φ (I₀.toCotangent x) = ψ (I₀.toCotangent x)) : φ = ψ := by
  ext c; obtain ⟨x, rfl⟩ := I₀.toCotangent_surjective c; exact h x

/-- The intrinsic normal module `N_{I₀ / P} = Hom_{P ⧸ I₀}(I₀ ⧸ I₀², P ⧸ I₀)` of the closed
immersion `Spec(P ⧸ I₀) ↪ Spec(P)`. -/
abbrev IntrinsicNormalModule (I₀ : Ideal P) : Type _ := I₀.NormalModule (P ⧸ I₀)

namespace NormalModule

/-- Linear equivalence identifying `Ideal.NormalModule I₀ Q` with `I₀.Cotangent →ₗ[P ⧸ I₀] Q`. -/
def linearEquiv {I₀ : Ideal P} {Q : Type*} [AddCommGroup Q] [Module (P ⧸ I₀) Q] :
    I₀.NormalModule Q ≃ₗ[P ⧸ I₀] (I₀.Cotangent →ₗ[P ⧸ I₀] Q) :=
  LinearEquiv.refl (P ⧸ I₀) (I₀.Cotangent →ₗ[P ⧸ I₀] Q)

/-- Definitional identity for `Ideal.NormalModule.linearEquiv`. -/
theorem linearEquiv_def {I₀ : Ideal P} {Q : Type*} [AddCommGroup Q] [Module (P ⧸ I₀) Q]
    (φ : I₀.NormalModule Q) : linearEquiv φ = φ := rfl

/-- Pointwise evaluation of `Ideal.NormalModule.linearEquiv`. -/
@[simp, grind =]
theorem linearEquiv_apply {I₀ : Ideal P} {Q : Type*} [AddCommGroup Q] [Module (P ⧸ I₀) Q]
    (φ : I₀.NormalModule Q) (c : I₀.Cotangent) : linearEquiv φ c = φ c := rfl

/-- Pointwise evaluation of `(Ideal.NormalModule.linearEquiv).symm`. -/
@[simp, grind =]
theorem linearEquiv_symm_apply {I₀ : Ideal P} {Q : Type*} [AddCommGroup Q] [Module (P ⧸ I₀) Q]
    (f : I₀.Cotangent →ₗ[P ⧸ I₀] Q) (c : I₀.Cotangent) : linearEquiv.symm f c = f c := rfl

/-- Covariant functoriality of `Ideal.NormalModule I₀` along a `(P ⧸ I₀)`-linear map
`f : Q₁ →ₗ[P ⧸ I₀] Q₂`. -/
def lmap {I₀ : Ideal P} {Q₁ Q₂ : Type*} [AddCommGroup Q₁] [Module (P ⧸ I₀) Q₁]
    [AddCommGroup Q₂] [Module (P ⧸ I₀) Q₂] (f : Q₁ →ₗ[P ⧸ I₀] Q₂) :
    I₀.NormalModule Q₁ →ₗ[P ⧸ I₀] I₀.NormalModule Q₂ :=
  LinearMap.llcomp (P ⧸ I₀) I₀.Cotangent Q₁ Q₂ f

/-- Definitional identity for `Ideal.NormalModule.lmap`. -/
theorem lmap_def {I₀ : Ideal P} {Q₁ Q₂ : Type*} [AddCommGroup Q₁] [Module (P ⧸ I₀) Q₁]
    [AddCommGroup Q₂] [Module (P ⧸ I₀) Q₂] (f : Q₁ →ₗ[P ⧸ I₀] Q₂) :
    lmap f = LinearMap.llcomp (P ⧸ I₀) I₀.Cotangent Q₁ Q₂ f := rfl

/-- Pointwise evaluation of `Ideal.NormalModule.lmap f φ`. -/
@[simp, grind =]
theorem lmap_apply {I₀ : Ideal P} {Q₁ Q₂ : Type*} [AddCommGroup Q₁] [Module (P ⧸ I₀) Q₁]
    [AddCommGroup Q₂] [Module (P ⧸ I₀) Q₂] (f : Q₁ →ₗ[P ⧸ I₀] Q₂)
    (φ : I₀.NormalModule Q₁) (c : I₀.Cotangent) : lmap f φ c = f (φ c) := rfl

/-- `Ideal.NormalModule.lmap` sends the identity map to the identity map. -/
@[simp, grind =]
theorem lmap_id {I₀ : Ideal P} {Q : Type*} [AddCommGroup Q] [Module (P ⧸ I₀) Q] :
    lmap (LinearMap.id : Q →ₗ[P ⧸ I₀] Q) = LinearMap.id := by ext φ c; rfl

/-- `Ideal.NormalModule.lmap` preserves composition of `(P ⧸ I₀)`-linear maps. -/
@[simp, grind =]
theorem lmap_comp {I₀ : Ideal P} {Q₁ Q₂ Q₃ : Type*} [AddCommGroup Q₁] [Module (P ⧸ I₀) Q₁]
    [AddCommGroup Q₂] [Module (P ⧸ I₀) Q₂] [AddCommGroup Q₃] [Module (P ⧸ I₀) Q₃]
    (g : Q₂ →ₗ[P ⧸ I₀] Q₃) (f : Q₁ →ₗ[P ⧸ I₀] Q₂) :
    lmap (g ∘ₗ f) = lmap g ∘ₗ lmap f := by ext φ c; rfl

/-- Covariant `(P ⧸ I₀)`-linear equivalence on `Ideal.NormalModule I₀` induced by a linear
equivalence `e : Q₁ ≃ₗ[P ⧸ I₀] Q₂`. -/
def congr {I₀ : Ideal P} {Q₁ Q₂ : Type*} [AddCommGroup Q₁] [Module (P ⧸ I₀) Q₁]
    [AddCommGroup Q₂] [Module (P ⧸ I₀) Q₂] (e : Q₁ ≃ₗ[P ⧸ I₀] Q₂) :
    I₀.NormalModule Q₁ ≃ₗ[P ⧸ I₀] I₀.NormalModule Q₂ :=
  LinearEquiv.ofLinearMap (lmap e.toLinearMap) (lmap e.symm.toLinearMap)
    (by ext φ c; exact e.apply_symm_apply (φ c))
    (by ext φ c; exact e.symm_apply_apply (φ c))

/-- Underlying linear map of `Ideal.NormalModule.congr e`. -/
theorem congr_def {I₀ : Ideal P} {Q₁ Q₂ : Type*} [AddCommGroup Q₁] [Module (P ⧸ I₀) Q₁]
    [AddCommGroup Q₂] [Module (P ⧸ I₀) Q₂] (e : Q₁ ≃ₗ[P ⧸ I₀] Q₂) :
    (congr e).toLinearMap = lmap e.toLinearMap := rfl

/-- Pointwise evaluation of `Ideal.NormalModule.congr e φ`. -/
@[simp, grind =]
theorem congr_apply {I₀ : Ideal P} {Q₁ Q₂ : Type*} [AddCommGroup Q₁] [Module (P ⧸ I₀) Q₁]
    [AddCommGroup Q₂] [Module (P ⧸ I₀) Q₂] (e : Q₁ ≃ₗ[P ⧸ I₀] Q₂)
    (φ : I₀.NormalModule Q₁) (c : I₀.Cotangent) : congr e φ c = e (φ c) := rfl

/-- The inverse of `Ideal.NormalModule.congr e` is `Ideal.NormalModule.congr e.symm`. -/
@[simp, grind =]
theorem congr_symm {I₀ : Ideal P} {Q₁ Q₂ : Type*} [AddCommGroup Q₁] [Module (P ⧸ I₀) Q₁]
    [AddCommGroup Q₂] [Module (P ⧸ I₀) Q₂] (e : Q₁ ≃ₗ[P ⧸ I₀] Q₂) :
    (congr e).symm = congr e.symm := rfl

/-- `Ideal.NormalModule.congr` sends `LinearEquiv.refl` to `LinearEquiv.refl`. -/
@[simp, grind =]
theorem congr_refl {I₀ : Ideal P} {Q : Type*} [AddCommGroup Q] [Module (P ⧸ I₀) Q] :
    congr (LinearEquiv.refl (P ⧸ I₀) Q) = LinearEquiv.refl (P ⧸ I₀) (I₀.NormalModule Q) := by
  ext φ c; rfl

/-- `Ideal.NormalModule.congr` respects transitivity of linear equivalences. -/
@[simp, grind =]
theorem congr_trans {I₀ : Ideal P} {Q₁ Q₂ Q₃ : Type*} [AddCommGroup Q₁] [Module (P ⧸ I₀) Q₁]
    [AddCommGroup Q₂] [Module (P ⧸ I₀) Q₂] [AddCommGroup Q₃] [Module (P ⧸ I₀) Q₃]
    (e₁ : Q₁ ≃ₗ[P ⧸ I₀] Q₂) (e₂ : Q₂ ≃ₗ[P ⧸ I₀] Q₃) :
    congr (e₁.trans e₂) = (congr e₁).trans (congr e₂) := by ext φ c; rfl

end NormalModule

/-- For the zero ideal `⊥ : Ideal P`, `(⊥ : Ideal P).NormalModule Q` vanishes for every `Q`. -/
instance instSubsingletonNormalModuleBot (Q : Type*) [AddCommGroup Q]
    [Module (P ⧸ (⊥ : Ideal P)) Q] : Subsingleton ((⊥ : Ideal P).NormalModule Q) := by
  have hsub : Subsingleton (⊥ : Ideal P).Cotangent :=
    (⊥ : Ideal P).cotangent_subsingleton_iff.mpr (by simp [IsIdempotentElem])
  refine ⟨fun φ ψ ↦ NormalModule.ext fun c ↦ ?_⟩
  rw [Subsingleton.elim c 0, map_zero, map_zero]

/-- Unique instance on `(⊥ : Ideal P).NormalModule Q`. -/
instance instUniqueNormalModuleBot (Q : Type*) [AddCommGroup Q]
    [Module (P ⧸ (⊥ : Ideal P)) Q] : Unique ((⊥ : Ideal P).NormalModule Q) :=
  uniqueOfSubsingleton 0

/-- For the unit ideal `⊤ : Ideal P`, `(⊤ : Ideal P).NormalModule Q` vanishes for every `Q`. -/
instance instSubsingletonNormalModuleTop (Q : Type*) [AddCommGroup Q]
    [Module (P ⧸ (⊤ : Ideal P)) Q] : Subsingleton ((⊤ : Ideal P).NormalModule Q) := by
  have hsub : Subsingleton (⊤ : Ideal P).Cotangent :=
    (⊤ : Ideal P).cotangent_subsingleton_iff.mpr (by simp [IsIdempotentElem])
  refine ⟨fun φ ψ ↦ NormalModule.ext fun c ↦ ?_⟩
  rw [Subsingleton.elim c 0, map_zero, map_zero]

/-- For a regular element (nonzerodivisor) `g₀ : P`, evaluation at the cotangent class of `g₀`
defines a `(P ⧸ Ideal.span {g₀})`-linear isomorphism
`(Ideal.span {g₀}).NormalModule Q ≃ₗ[P ⧸ Ideal.span {g₀}] Q` for every
`(P ⧸ Ideal.span {g₀})`-module `Q`. -/
noncomputable def quotientSpanSingletonNormalEquiv {g₀ : P} (hg₀ : IsRegular g₀)
    (Q : Type*) [AddCommGroup Q] [Module (P ⧸ Ideal.span {g₀}) Q] :
    (Ideal.span {g₀}).NormalModule Q ≃ₗ[P ⧸ Ideal.span {g₀}] Q :=
  NormalModule.linearEquiv.trans <|
    ((PaperLib.Ideal.quotientSpanSingletonEquivCotangentOfIsRegular hg₀).symm.arrowCongr
      (LinearEquiv.refl (P ⧸ Ideal.span {g₀}) Q)).trans
      (LinearMap.ringLmapEquivSelf (P ⧸ Ideal.span {g₀}) (P ⧸ Ideal.span {g₀}) Q)

/-- Applying `Ideal.quotientSpanSingletonNormalEquiv hg₀ Q` evaluates at the generator `g₀`. -/
@[simp, grind =]
theorem quotientSpanSingletonNormalEquiv_apply {g₀ : P} (hg₀ : IsRegular g₀)
    {Q : Type*} [AddCommGroup Q] [Module (P ⧸ Ideal.span {g₀}) Q]
    (φ : (Ideal.span {g₀}).NormalModule Q) :
    quotientSpanSingletonNormalEquiv hg₀ Q φ =
      φ ((Ideal.span {g₀}).toCotangent ⟨g₀, Ideal.mem_span_singleton_self g₀⟩) := by
  change φ (PaperLib.Ideal.quotientSpanSingletonEquivCotangentOfIsRegular hg₀ 1) = _
  rw [PaperLib.Ideal.quotientSpanSingletonEquivCotangentOfIsRegular_one]

/-- Evaluating `(Ideal.quotientSpanSingletonNormalEquiv hg₀ Q).symm q` on a multiple `g₀ * r`. -/
@[simp, grind =]
theorem quotientSpanSingletonNormalEquiv_symm_apply_toCotangent {g₀ : P} (hg₀ : IsRegular g₀)
    {Q : Type*} [AddCommGroup Q] [Module (P ⧸ Ideal.span {g₀}) Q] (q : Q) (r : P) :
    (quotientSpanSingletonNormalEquiv hg₀ Q).symm q
        ((Ideal.span {g₀}).toCotangent ⟨g₀ * r, Ideal.mem_span_singleton.mpr ⟨r, rfl⟩⟩) =
      Ideal.Quotient.mk (Ideal.span {g₀}) r • q := by
  change LinearMap.toSpanSingleton (P ⧸ Ideal.span {g₀}) Q q
      ((PaperLib.Ideal.quotientSpanSingletonEquivCotangentOfIsRegular hg₀).symm
        ((Ideal.span {g₀}).toCotangent ⟨g₀ * r, Ideal.mem_span_singleton.mpr ⟨r, rfl⟩⟩)) = _
  rw [PaperLib.Ideal.quotientSpanSingletonEquivCotangentOfIsRegular_symm_toCotangent,
    LinearMap.toSpanSingleton_apply]

/-- Evaluating `(Ideal.quotientSpanSingletonNormalEquiv hg₀ Q).symm q` on the generator `g₀`. -/
@[simp, grind =]
theorem quotientSpanSingletonNormalEquiv_symm_apply_generator {g₀ : P} (hg₀ : IsRegular g₀)
    {Q : Type*} [AddCommGroup Q] [Module (P ⧸ Ideal.span {g₀}) Q] (q : Q) :
    (quotientSpanSingletonNormalEquiv hg₀ Q).symm q
        ((Ideal.span {g₀}).toCotangent ⟨g₀, Ideal.mem_span_singleton_self g₀⟩) = q := by
  have hgen : (⟨g₀, Ideal.mem_span_singleton_self g₀⟩ : Ideal.span {g₀}) =
      ⟨g₀ * 1, Ideal.mem_span_singleton.mpr ⟨1, rfl⟩⟩ := Subtype.ext (mul_one g₀).symm
  rw [hgen, quotientSpanSingletonNormalEquiv_symm_apply_toCotangent, map_one, one_smul]

/-- For a regular element `g₀ : P`, the intrinsic normal module of `Ideal.span {g₀}` is
isomorphic as a `(P ⧸ Ideal.span {g₀})`-module to `P ⧸ Ideal.span {g₀}`. -/
noncomputable def quotientSpanSingletonIntrinsicNormalEquiv {g₀ : P} (hg₀ : IsRegular g₀) :
    (Ideal.span {g₀}).IntrinsicNormalModule ≃ₗ[P ⧸ Ideal.span {g₀}] P ⧸ Ideal.span {g₀} :=
  quotientSpanSingletonNormalEquiv hg₀ (P ⧸ Ideal.span {g₀})

/-- Applying `Ideal.quotientSpanSingletonIntrinsicNormalEquiv hg₀` evaluates at `g₀`. -/
@[simp, grind =]
theorem quotientSpanSingletonIntrinsicNormalEquiv_apply {g₀ : P} (hg₀ : IsRegular g₀)
    (φ : (Ideal.span {g₀}).IntrinsicNormalModule) :
    quotientSpanSingletonIntrinsicNormalEquiv hg₀ φ =
      φ ((Ideal.span {g₀}).toCotangent ⟨g₀, Ideal.mem_span_singleton_self g₀⟩) :=
  quotientSpanSingletonNormalEquiv_apply hg₀ φ

/-- Evaluating `(Ideal.quotientSpanSingletonIntrinsicNormalEquiv hg₀).symm b` at `g₀`. -/
@[simp, grind =]
theorem quotientSpanSingletonIntrinsicNormalEquiv_symm_apply_generator {g₀ : P}
    (hg₀ : IsRegular g₀) (b : P ⧸ Ideal.span {g₀}) :
    (quotientSpanSingletonIntrinsicNormalEquiv hg₀).symm b
        ((Ideal.span {g₀}).toCotangent ⟨g₀, Ideal.mem_span_singleton_self g₀⟩) = b :=
  quotientSpanSingletonNormalEquiv_symm_apply_generator hg₀ b

end NormalModule

section PolynomialNormalModule

/-- Over any commutative ring `R` and scalar `a : R`, the intrinsic normal module of the affine
hyperplane ideal `Ideal.span {X - C a} ≤ R[X]` is `R`-linearly isomorphic to `R`. -/
noncomputable def polynomialSpanXSubCIntrinsicNormalEquiv (R : Type*) [CommRing R] (a : R) :
    (Ideal.span ({X - C a} : Set R[X])).IntrinsicNormalModule ≃ₗ[R] R :=
  ((quotientSpanSingletonIntrinsicNormalEquiv
    (monic_X_sub_C a).isRegular).restrictScalars R).trans
    (Polynomial.quotientSpanXSubCAlgEquiv a).toLinearEquiv

/-- Evaluating `Ideal.polynomialSpanXSubCIntrinsicNormalEquiv R a` on a normal homomorphism. -/
@[simp, grind =]
theorem polynomialSpanXSubCIntrinsicNormalEquiv_apply {R : Type*} [CommRing R] (a : R)
    (φ : (Ideal.span ({X - C a} : Set R[X])).IntrinsicNormalModule) :
    polynomialSpanXSubCIntrinsicNormalEquiv R a φ =
      Polynomial.quotientSpanXSubCAlgEquiv a
        (φ ((Ideal.span ({X - C a} : Set R[X])).toCotangent
          ⟨X - C a, Ideal.mem_span_singleton_self (X - C a)⟩)) := by
  change Polynomial.quotientSpanXSubCAlgEquiv a
    (quotientSpanSingletonIntrinsicNormalEquiv (monic_X_sub_C a).isRegular φ) = _
  rw [quotientSpanSingletonIntrinsicNormalEquiv_apply]

/-- Over any nontrivial commutative ring `R`, the intrinsic normal module of the hyperplane ideal
`Ideal.span {X - C a} ≤ R[X]` is nontrivial, contrasting with
`(⊥ : Ideal R[X]).IntrinsicNormalModule`. -/
instance instNontrivialPolynomialSpanXSubCIntrinsicNormal {R : Type*} [CommRing R] [Nontrivial R]
    (a : R) : Nontrivial (Ideal.span ({X - C a} : Set R[X])).IntrinsicNormalModule :=
  (polynomialSpanXSubCIntrinsicNormalEquiv R a).symm.injective.nontrivial

end PolynomialNormalModule

/-! ### 2. Embedded square-zero deformations in `TrivSqZeroExt P N` -/

section EmbeddedSqZero

variable {P N : Type*} [CommRing P] [AddCommGroup N] [Module P N] [Module Pᵐᵒᵖ N]
  [IsCentralScalar P N]

/-- An ideal `ℐ : Ideal (TrivSqZeroExt P N)` is an *embedded square-zero deformation* of
`I₀ : Ideal P` inside `TrivSqZeroExt P N` if its image under `TrivSqZeroExt.fstHom P P N` equals
`I₀` and its intersection with `TrivSqZeroExt.inr '' N` cuts out `I₀ • ⊤ : Submodule P N`. -/
def IsEmbeddedSqZeroDeformation (I₀ : Ideal P) (ℐ : Ideal (TrivSqZeroExt P N)) : Prop :=
  ℐ.map (fstHom P P N).toRingHom = I₀ ∧
    ∀ n : N, (inr n : TrivSqZeroExt P N) ∈ ℐ ↔ n ∈ (I₀ • ⊤ : Submodule P N)

/-- Expanded characterization of `Ideal.IsEmbeddedSqZeroDeformation`. -/
@[grind =]
theorem isEmbeddedSqZeroDeformation_iff (I₀ : Ideal P) (ℐ : Ideal (TrivSqZeroExt P N)) :
    I₀.IsEmbeddedSqZeroDeformation ℐ ↔
      ℐ.map (fstHom P P N).toRingHom = I₀ ∧
        ∀ n : N, (inr n : TrivSqZeroExt P N) ∈ ℐ ↔ n ∈ (I₀ • ⊤ : Submodule P N) := Iff.rfl

/-- An embedded square-zero deformation `ℐ` of `I₀` maps onto `I₀` along `fstHom`. -/
theorem IsEmbeddedSqZeroDeformation.map_fstHom {I₀ : Ideal P} {ℐ : Ideal (TrivSqZeroExt P N)}
    (h : I₀.IsEmbeddedSqZeroDeformation ℐ) : ℐ.map (fstHom P P N).toRingHom = I₀ := h.1

/-- Membership of `inr n` in an embedded square-zero deformation `ℐ` of `I₀` is equivalent to
`n ∈ I₀ • ⊤`. -/
theorem IsEmbeddedSqZeroDeformation.inr_mem_iff {I₀ : Ideal P} {ℐ : Ideal (TrivSqZeroExt P N)}
    (h : I₀.IsEmbeddedSqZeroDeformation ℐ) (n : N) :
    (inr n : TrivSqZeroExt P N) ∈ ℐ ↔ n ∈ (I₀ • ⊤ : Submodule P N) := h.2 n

/-- Every element `z` of an embedded square-zero deformation `ℐ` of `I₀` has `z.fst ∈ I₀`. -/
theorem IsEmbeddedSqZeroDeformation.fst_mem {I₀ : Ideal P} {ℐ : Ideal (TrivSqZeroExt P N)}
    (h : I₀.IsEmbeddedSqZeroDeformation ℐ) {z : TrivSqZeroExt P N} (hz : z ∈ ℐ) : z.fst ∈ I₀ := by
  rw [← h.1]; exact Ideal.mem_map_of_mem (fstHom P P N).toRingHom hz

/-- Automatic kernel containment: for *any* ideal `ℐ : Ideal (TrivSqZeroExt P N)` whose first
projection equals `I₀`, every element `n ∈ I₀ • ⊤` automatically satisfies `inr n ∈ ℐ`. -/
theorem inr_mem_of_map_fstHom_eq {I₀ : Ideal P} {ℐ : Ideal (TrivSqZeroExt P N)}
    (hfst : ℐ.map (fstHom P P N).toRingHom = I₀) {n : N}
    (hn : n ∈ (I₀ • ⊤ : Submodule P N)) : (inr n : TrivSqZeroExt P N) ∈ ℐ := by
  refine Submodule.smul_induction_on hn (fun x hx m _ ↦ ?_) (fun u v hu hv ↦ ?_)
  · rw [← hfst] at hx
    obtain ⟨z, hz, hzfst⟩ := (Ideal.mem_map_iff_of_surjective (fstHom P P N).toRingHom
      fun r ↦ ⟨inl r, rfl⟩).mp hx
    have hprod : z * inr m ∈ ℐ := ℐ.mul_mem_right (inr m) hz
    have heq : z * (inr m : TrivSqZeroExt P N) = inr (x • m) := by
      ext
      · simp
      · change z.fst • m + MulOpposite.op (0 : P) • z.snd = x • m
        rw [MulOpposite.op_zero, zero_smul, add_zero]; exact congrArg (· • m) hzfst
    rwa [heq] at hprod
  · rw [inr_add]; exact ℐ.add_mem hu hv

/-- When `ℐ.map (fstHom P P N).toRingHom = I₀`, `I₀.IsEmbeddedSqZeroDeformation ℐ` reduces to the
reverse inclusion `∀ n : N, inr n ∈ ℐ → n ∈ I₀ • ⊤`. -/
theorem isEmbeddedSqZeroDeformation_of_map_fstHom_eq {I₀ : Ideal P}
    {ℐ : Ideal (TrivSqZeroExt P N)} (hfst : ℐ.map (fstHom P P N).toRingHom = I₀) :
    I₀.IsEmbeddedSqZeroDeformation ℐ ↔
      ∀ n : N, (inr n : TrivSqZeroExt P N) ∈ ℐ → n ∈ (I₀ • ⊤ : Submodule P N) :=
  ⟨fun h n hn ↦ (h.2 n).mp hn,
    fun h ↦ ⟨hfst, fun n ↦ ⟨h n, inr_mem_of_map_fstHom_eq hfst⟩⟩⟩

/-- Negative witness: whenever `I₀ • ⊤ ≠ ⊤` in `N`, the preimage ideal
`I₀.comap (fstHom P P N).toRingHom` projects onto `I₀` yet fails `IsEmbeddedSqZeroDeformation`,
showing that the kernel condition in `IsEmbeddedSqZeroDeformation` is strictly stronger than
projecting onto `I₀`. -/
theorem not_isEmbeddedSqZeroDeformation_comap_fstHom {I₀ : Ideal P} {n : N}
    (hn : n ∉ (I₀ • ⊤ : Submodule P N)) :
    (I₀.comap (fstHom P P N).toRingHom).map (fstHom P P N).toRingHom = I₀ ∧
      ¬ I₀.IsEmbeddedSqZeroDeformation (I₀.comap (fstHom P P N).toRingHom) := by
  refine ⟨le_antisymm ?_ ?_, fun h ↦ hn ((h.2 n).mp (by simp))⟩
  · rw [Ideal.map_le_iff_le_comap]
  · intro x hx
    have hmem : (inl x : TrivSqZeroExt P N) ∈ I₀.comap (fstHom P P N).toRingHom := hx
    simpa using Ideal.mem_map_of_mem (fstHom P P N).toRingHom hmem

end EmbeddedSqZero

section TrivialEmbeddedSqZero

variable {P : Type*} [CommRing P]

/-- The trivial embedded square-zero deformation `I₀ ⊕ I₀ N` of `I₀ : Ideal P` inside
`TrivSqZeroExt P N`. -/
def trivialEmbeddedSqZeroDeformation (I₀ : Ideal P) (N : Type*) [AddCommGroup N] [Module P N]
    [Module Pᵐᵒᵖ N] [IsCentralScalar P N] : Ideal (TrivSqZeroExt P N) where
  carrier := {z : TrivSqZeroExt P N | z.fst ∈ I₀ ∧ z.snd ∈ (I₀ • ⊤ : Submodule P N)}
  add_mem' {z w} hz hw := ⟨I₀.add_mem hz.1 hw.1, Submodule.add_mem _ hz.2 hw.2⟩
  zero_mem' := ⟨I₀.zero_mem, Submodule.zero_mem _⟩
  smul_mem' a {z} hz := by
    refine ⟨I₀.mul_mem_left a.fst hz.1, ?_⟩
    change a.fst • z.snd + MulOpposite.op z.fst • a.snd ∈ (I₀ • ⊤ : Submodule P N)
    rw [op_smul_eq_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ a.fst hz.2)
      (Submodule.smul_mem_smul hz.1 Submodule.mem_top)

/-- Definitional membership characterization for `Ideal.trivialEmbeddedSqZeroDeformation`. -/
theorem trivialEmbeddedSqZeroDeformation_def (I₀ : Ideal P) (N : Type*) [AddCommGroup N]
    [Module P N] [Module Pᵐᵒᵖ N] [IsCentralScalar P N] (z : TrivSqZeroExt P N) :
    z ∈ I₀.trivialEmbeddedSqZeroDeformation N ↔
      z.fst ∈ I₀ ∧ z.snd ∈ (I₀ • ⊤ : Submodule P N) := Iff.rfl

/-- Membership criterion for `Ideal.trivialEmbeddedSqZeroDeformation`. -/
@[simp, grind =]
theorem mem_trivialEmbeddedSqZeroDeformation_iff {I₀ : Ideal P} {N : Type*} [AddCommGroup N]
    [Module P N] [Module Pᵐᵒᵖ N] [IsCentralScalar P N] {z : TrivSqZeroExt P N} :
    z ∈ I₀.trivialEmbeddedSqZeroDeformation N ↔
      z.fst ∈ I₀ ∧ z.snd ∈ (I₀ • ⊤ : Submodule P N) := Iff.rfl

/-- The trivial embedded deformation `I₀.trivialEmbeddedSqZeroDeformation N` satisfies
`Ideal.IsEmbeddedSqZeroDeformation I₀`. -/
theorem isEmbeddedSqZeroDeformation_trivial (I₀ : Ideal P) (N : Type*) [AddCommGroup N]
    [Module P N] [Module Pᵐᵒᵖ N] [IsCentralScalar P N] :
    I₀.IsEmbeddedSqZeroDeformation (I₀.trivialEmbeddedSqZeroDeformation N) := by
  refine ⟨le_antisymm ?_ ?_, fun n ↦ ?_⟩
  · rw [Ideal.map_le_iff_le_comap]; rintro z ⟨hz, -⟩; exact hz
  · intro x hx
    have hmem : (inl x : TrivSqZeroExt P N) ∈ I₀.trivialEmbeddedSqZeroDeformation N :=
      ⟨hx, Submodule.zero_mem _⟩
    simpa using Ideal.mem_map_of_mem (fstHom P P N).toRingHom hmem
  · simp

end TrivialEmbeddedSqZero

section EmbeddedSqZero

variable {P N : Type*} [CommRing P] [AddCommGroup N] [Module P N] [Module Pᵐᵒᵖ N]
  [IsCentralScalar P N]

/-- Given any ideal `ℐ : Ideal (TrivSqZeroExt P N)` with `ℐ.map (fstHom P P N).toRingHom = I₀`,
the additive homomorphism `N ⧸ (I₀ • ⊤) →+ (TrivSqZeroExt P N) ⧸ ℐ` induced by `inr`. -/
def embeddedQuotientInr {I₀ : Ideal P} {ℐ : Ideal (TrivSqZeroExt P N)}
    (hfst : ℐ.map (fstHom P P N).toRingHom = I₀) :
    (N ⧸ (I₀ • ⊤ : Submodule P N)) →+ (TrivSqZeroExt P N ⧸ ℐ) :=
  QuotientAddGroup.lift (I₀ • ⊤ : Submodule P N).toAddSubgroup
    ((Ideal.Quotient.mk ℐ).toAddMonoidHom.comp (inrHom P N).toAddMonoidHom)
    fun _ hn ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (inr_mem_of_map_fstHom_eq hfst hn)

/-- Definitional characterization of `Ideal.embeddedQuotientInr`. -/
theorem embeddedQuotientInr_def {I₀ : Ideal P} {ℐ : Ideal (TrivSqZeroExt P N)}
    (hfst : ℐ.map (fstHom P P N).toRingHom = I₀) :
    embeddedQuotientInr hfst =
      QuotientAddGroup.lift (I₀ • ⊤ : Submodule P N).toAddSubgroup
        ((Ideal.Quotient.mk ℐ).toAddMonoidHom.comp (inrHom P N).toAddMonoidHom)
        fun _ hn ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (inr_mem_of_map_fstHom_eq hfst hn) := rfl

/-- Evaluating `Ideal.embeddedQuotientInr` on a quotient class `Submodule.Quotient.mk n`. -/
@[simp, grind =]
theorem embeddedQuotientInr_mk {I₀ : Ideal P} {ℐ : Ideal (TrivSqZeroExt P N)}
    (hfst : ℐ.map (fstHom P P N).toRingHom = I₀) (n : N) :
    embeddedQuotientInr hfst (Submodule.Quotient.mk n) = Ideal.Quotient.mk ℐ (inr n) := rfl

/-- Given any ideal `ℐ : Ideal (TrivSqZeroExt P N)` with `ℐ.map (fstHom P P N).toRingHom = I₀`,
the surjective `P`-algebra homomorphism `(TrivSqZeroExt P N ⧸ ℐ) →ₐ[P] P ⧸ I₀` induced by
`fstHom`. -/
def embeddedQuotientFst {I₀ : Ideal P} {ℐ : Ideal (TrivSqZeroExt P N)}
    (hfst : ℐ.map (fstHom P P N).toRingHom = I₀) :
    (TrivSqZeroExt P N ⧸ ℐ) →ₐ[P] (P ⧸ I₀) :=
  Ideal.Quotient.liftₐ ℐ ((Ideal.Quotient.mkₐ P I₀).comp (fstHom P P N)) fun z hz ↦ by
    change Ideal.Quotient.mk I₀ ((fstHom P P N).toRingHom z) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hfst]
    exact Ideal.mem_map_of_mem (fstHom P P N).toRingHom hz

/-- Definitional characterization of `Ideal.embeddedQuotientFst`. -/
theorem embeddedQuotientFst_def {I₀ : Ideal P} {ℐ : Ideal (TrivSqZeroExt P N)}
    (hfst : ℐ.map (fstHom P P N).toRingHom = I₀) :
    embeddedQuotientFst hfst =
      Ideal.Quotient.liftₐ ℐ ((Ideal.Quotient.mkₐ P I₀).comp (fstHom P P N)) fun z hz ↦ by
        change Ideal.Quotient.mk I₀ ((fstHom P P N).toRingHom z) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, ← hfst]
        exact Ideal.mem_map_of_mem (fstHom P P N).toRingHom hz := rfl

/-- Evaluating `Ideal.embeddedQuotientFst` on a quotient class `Ideal.Quotient.mk ℐ z`. -/
@[simp, grind =]
theorem embeddedQuotientFst_mk {I₀ : Ideal P} {ℐ : Ideal (TrivSqZeroExt P N)}
    (hfst : ℐ.map (fstHom P P N).toRingHom = I₀) (z : TrivSqZeroExt P N) :
    embeddedQuotientFst hfst (Ideal.Quotient.mk ℐ z) = Ideal.Quotient.mk I₀ z.fst := rfl

/-- The quotient projection `Ideal.embeddedQuotientFst hfst` is always surjective. -/
theorem embeddedQuotientFst_surjective {I₀ : Ideal P} {ℐ : Ideal (TrivSqZeroExt P N)}
    (hfst : ℐ.map (fstHom P P N).toRingHom = I₀) :
    Function.Surjective (embeddedQuotientFst hfst) := fun b ↦ by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨Ideal.Quotient.mk ℐ (inl r), rfl⟩

/-- Whenever `ℐ.map (fstHom P P N).toRingHom = I₀`, the sequence
`N ⧸ (I₀ • ⊤) → (TrivSqZeroExt P N) ⧸ ℐ → P ⧸ I₀` is exact at the middle term. -/
theorem exact_embeddedQuotientInr_embeddedQuotientFst {I₀ : Ideal P}
    {ℐ : Ideal (TrivSqZeroExt P N)} (hfst : ℐ.map (fstHom P P N).toRingHom = I₀) :
    Function.Exact (embeddedQuotientInr hfst) (embeddedQuotientFst hfst) := by
  intro q
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
  change Ideal.Quotient.mk I₀ z.fst = 0 ↔
    ∃ c : N ⧸ (I₀ • ⊤ : Submodule P N), embeddedQuotientInr hfst c = Ideal.Quotient.mk ℐ z
  rw [Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro hzfst
    rw [← hfst] at hzfst
    obtain ⟨w, hw, hwfst⟩ := (Ideal.mem_map_iff_of_surjective (fstHom P P N).toRingHom
      fun r ↦ ⟨inl r, rfl⟩).mp hzfst
    refine ⟨Submodule.Quotient.mk (z.snd - w.snd), ?_⟩
    change Ideal.Quotient.mk ℐ (inr (z.snd - w.snd)) = Ideal.Quotient.mk ℐ z
    rw [Ideal.Quotient.eq]
    have hsub : inr (z.snd - w.snd) - z = -w := by
      ext
      · change 0 - z.fst = -w.fst
        have hwfst' : w.fst = z.fst := hwfst
        rw [zero_sub, hwfst']
      · simp
    rw [hsub]; exact ℐ.neg_mem hw
  · rintro ⟨c, hc⟩
    obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    change Ideal.Quotient.mk ℐ (inr n) = Ideal.Quotient.mk ℐ z at hc
    have hmem : z - inr n ∈ ℐ := Ideal.Quotient.eq.mp hc.symm
    rw [← hfst]; simpa using Ideal.mem_map_of_mem (fstHom P P N).toRingHom hmem

/-- For any ideal `ℐ : Ideal (TrivSqZeroExt P N)` projecting onto `I₀`, the induced kernel map
`Ideal.embeddedQuotientInr hfst` is injective if and only if `I₀.IsEmbeddedSqZeroDeformation ℐ`. -/
theorem embeddedQuotientInr_injective_iff {I₀ : Ideal P}
    {ℐ : Ideal (TrivSqZeroExt P N)} (hfst : ℐ.map (fstHom P P N).toRingHom = I₀) :
    Function.Injective (embeddedQuotientInr hfst) ↔ I₀.IsEmbeddedSqZeroDeformation ℐ := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro hinj
    refine ⟨hfst, fun n ↦ ⟨fun hn ↦ ?_, inr_mem_of_map_fstHom_eq hfst⟩⟩
    have h0 : embeddedQuotientInr hfst (Submodule.Quotient.mk n) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hn
    exact (Submodule.Quotient.mk_eq_zero _).mp (@hinj (Submodule.Quotient.mk n) h0)
  · intro hemb q hq
    obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change Ideal.Quotient.mk ℐ (inr n) = 0 at hq
    rw [Ideal.Quotient.eq_zero_iff_mem, hemb.2] at hq
    exact (Submodule.Quotient.mk_eq_zero _).mpr hq

/-- Short-exactness equivalence for embedded square-zero deformations: for any ideal
`ℐ : Ideal (TrivSqZeroExt P N)` with `ℐ.map (fstHom P P N).toRingHom = I₀`, `ℐ` is an embedded
square-zero deformation of `I₀` if and only if
`0 → N ⧸ (I₀ • ⊤) → (TrivSqZeroExt P N) ⧸ ℐ → P ⧸ I₀ → 0` is short exact. -/
theorem embeddedQuotient_shortExact_iff {I₀ : Ideal P}
    {ℐ : Ideal (TrivSqZeroExt P N)} (hfst : ℐ.map (fstHom P P N).toRingHom = I₀) :
    (Function.Injective (embeddedQuotientInr hfst) ∧
      Function.Exact (embeddedQuotientInr hfst) (embeddedQuotientFst hfst) ∧
      Function.Surjective (embeddedQuotientFst hfst)) ↔
      I₀.IsEmbeddedSqZeroDeformation ℐ :=
  ⟨fun h ↦ (embeddedQuotientInr_injective_iff hfst).mp h.1,
    fun h ↦ ⟨(embeddedQuotientInr_injective_iff hfst).mpr h,
      exact_embeddedQuotientInr_embeddedQuotientFst hfst,
      embeddedQuotientFst_surjective hfst⟩⟩

/-- Canonical `TauCeti.SquareZeroExtension` structure on `(TrivSqZeroExt P N) ⧸ ℐ` over `P` as an
extension of `P ⧸ I₀` by `N ⧸ (I₀ • ⊤ : Submodule P N)` attached to an embedded square-zero
deformation `h : I₀.IsEmbeddedSqZeroDeformation ℐ`. -/
def IsEmbeddedSqZeroDeformation.toSquareZeroExtension {I₀ : Ideal P}
    {ℐ : Ideal (TrivSqZeroExt P N)} (h : I₀.IsEmbeddedSqZeroDeformation ℐ) :
    SquareZeroExtension P (P ⧸ I₀) (N ⧸ (I₀ • ⊤ : Submodule P N)) where
  Ring := TrivSqZeroExt P N ⧸ ℐ
  π := embeddedQuotientFst h.1
  π_surjective := embeddedQuotientFst_surjective h.1
  ι := embeddedQuotientInr h.1
  ι_injective := (embeddedQuotientInr_injective_iff h.1).mpr h
  exact := exact_embeddedQuotientInr_embeddedQuotientFst h.1
  mul_ι q c := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    change Ideal.Quotient.mk ℐ z * Ideal.Quotient.mk ℐ (inr n) =
      Ideal.Quotient.mk ℐ (inr (z.fst • n))
    rw [← map_mul]
    have hmul : z * (inr n : TrivSqZeroExt P N) = inr (z.fst • n) := by
      ext
      · simp
      · change z.fst • n + MulOpposite.op (0 : P) • z.snd = z.fst • n
        rw [MulOpposite.op_zero, zero_smul, add_zero]
    rw [hmul]

/-- Action of the projection `π` of `h.toSquareZeroExtension` on a quotient class. -/
@[simp, grind =]
theorem IsEmbeddedSqZeroDeformation.toSquareZeroExtension_π_mk {I₀ : Ideal P}
    {ℐ : Ideal (TrivSqZeroExt P N)} (h : I₀.IsEmbeddedSqZeroDeformation ℐ)
    (z : TrivSqZeroExt P N) :
    h.toSquareZeroExtension.π (Ideal.Quotient.mk ℐ z) = Ideal.Quotient.mk I₀ z.fst := rfl

/-- Action of the kernel inclusion `ι` of `h.toSquareZeroExtension` on a quotient class. -/
@[simp, grind =]
theorem IsEmbeddedSqZeroDeformation.toSquareZeroExtension_ι_mk {I₀ : Ideal P}
    {ℐ : Ideal (TrivSqZeroExt P N)} (h : I₀.IsEmbeddedSqZeroDeformation ℐ) (n : N) :
    h.toSquareZeroExtension.ι (Submodule.Quotient.mk n) = Ideal.Quotient.mk ℐ (inr n) := rfl

/-- The embedded square-zero deformation ideal `ℐ_φ ⊆ TrivSqZeroExt P N` associated to a
normal-module homomorphism `φ : I₀.NormalModule (N ⧸ (I₀ • ⊤))`, cut out by
`z.fst ∈ I₀` and `z.snd mod I₀ N = -φ (z.fst mod I₀²)`. -/
def embeddedSqZeroDeformationOfNormal {I₀ : Ideal P}
    (φ : I₀.NormalModule (N ⧸ (I₀ • ⊤ : Submodule P N))) :
    Ideal (TrivSqZeroExt P N) where
  carrier := {z : TrivSqZeroExt P N |
    ∃ hx : z.fst ∈ I₀,
      Submodule.Quotient.mk (p := (I₀ • ⊤ : Submodule P N)) z.snd =
        -φ (I₀.toCotangent ⟨z.fst, hx⟩)}
  add_mem' {z w} := by
    rintro ⟨hz, hz_eq⟩ ⟨hw, hw_eq⟩
    refine ⟨I₀.add_mem hz hw, ?_⟩
    have hadd : (⟨(z + w).fst, I₀.add_mem hz hw⟩ : I₀) = ⟨z.fst, hz⟩ + ⟨w.fst, hw⟩ := rfl
    rw [snd_add, Submodule.Quotient.mk_add, hz_eq, hw_eq, hadd, map_add, map_add, neg_add]
  zero_mem' := ⟨I₀.zero_mem, by
    change Submodule.Quotient.mk 0 = -φ (I₀.toCotangent 0)
    rw [Submodule.Quotient.mk_zero, map_zero, map_zero, neg_zero]⟩
  smul_mem' a {z} := by
    rintro ⟨hz, hz_eq⟩
    refine ⟨I₀.mul_mem_left a.fst hz, ?_⟩
    change Submodule.Quotient.mk (a.fst • z.snd + MulOpposite.op z.fst • a.snd) =
      -φ (I₀.toCotangent ⟨a.fst * z.fst, I₀.mul_mem_left a.fst hz⟩)
    rw [op_smul_eq_smul, Submodule.Quotient.mk_add]
    have hxm : Submodule.Quotient.mk (p := (I₀ • ⊤ : Submodule P N)) (z.fst • a.snd) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul hz Submodule.mem_top)
    have hsmul :
        Submodule.Quotient.mk (p := (I₀ • ⊤ : Submodule P N)) (a.fst • z.snd) =
          Ideal.Quotient.mk I₀ a.fst •
            Submodule.Quotient.mk (p := (I₀ • ⊤ : Submodule P N)) z.snd := rfl
    have hcot :
        I₀.toCotangent ⟨a.fst * z.fst, I₀.mul_mem_left a.fst hz⟩ =
          Ideal.Quotient.mk I₀ a.fst • I₀.toCotangent ⟨z.fst, hz⟩ := rfl
    rw [hxm, add_zero, hsmul, hz_eq, smul_neg, hcot, map_smul]

/-- Definitional membership characterization for `Ideal.embeddedSqZeroDeformationOfNormal`. -/
theorem embeddedSqZeroDeformationOfNormal_def {I₀ : Ideal P}
    (φ : I₀.NormalModule (N ⧸ (I₀ • ⊤ : Submodule P N))) (z : TrivSqZeroExt P N) :
    z ∈ embeddedSqZeroDeformationOfNormal φ ↔
      ∃ hx : z.fst ∈ I₀,
        Submodule.Quotient.mk (p := (I₀ • ⊤ : Submodule P N)) z.snd =
          -φ (I₀.toCotangent ⟨z.fst, hx⟩) := Iff.rfl

/-- Membership criterion for `Ideal.embeddedSqZeroDeformationOfNormal φ`. -/
@[grind =]
theorem mem_embeddedSqZeroDeformationOfNormal_iff {I₀ : Ideal P}
    {φ : I₀.NormalModule (N ⧸ (I₀ • ⊤ : Submodule P N))} {z : TrivSqZeroExt P N} :
    z ∈ embeddedSqZeroDeformationOfNormal φ ↔
      ∃ hx : z.fst ∈ I₀,
        Submodule.Quotient.mk (p := (I₀ • ⊤ : Submodule P N)) z.snd =
          -φ (I₀.toCotangent ⟨z.fst, hx⟩) := Iff.rfl

/-- Every ideal `Ideal.embeddedSqZeroDeformationOfNormal φ` is an embedded square-zero deformation
of `I₀`. -/
theorem isEmbeddedSqZeroDeformation_ofNormal {I₀ : Ideal P}
    (φ : I₀.NormalModule (N ⧸ (I₀ • ⊤ : Submodule P N))) :
    I₀.IsEmbeddedSqZeroDeformation (embeddedSqZeroDeformationOfNormal φ) := by
  refine ⟨le_antisymm ?_ ?_, fun n ↦ ?_⟩
  · rw [Ideal.map_le_iff_le_comap]; rintro z ⟨hz, -⟩; exact hz
  · intro x hx
    obtain ⟨n, hn⟩ := Submodule.Quotient.mk_surjective (I₀ • ⊤ : Submodule P N)
      (-φ (I₀.toCotangent ⟨x, hx⟩))
    have hmem : inl x + inr n ∈ embeddedSqZeroDeformationOfNormal φ := by
      refine ⟨by simpa using hx, ?_⟩
      have hsub : (⟨(inl x + inr n : TrivSqZeroExt P N).fst, by simpa using hx⟩ : I₀) =
          ⟨x, hx⟩ := Subtype.ext (by simp)
      rw [hsub]; simpa using hn
    simpa using Ideal.mem_map_of_mem (fstHom P P N).toRingHom hmem
  · constructor
    · rintro ⟨hz, h_eq⟩
      have hsub : (⟨(inr n : TrivSqZeroExt P N).fst, hz⟩ : I₀) = 0 := Subtype.ext (fst_inr P n)
      rw [snd_inr, hsub, map_zero, map_zero, neg_zero] at h_eq
      exact (Submodule.Quotient.mk_eq_zero _).mp h_eq
    · intro hn
      refine ⟨by simp, ?_⟩
      have hsub : (⟨(inr n : TrivSqZeroExt P N).fst, by simp⟩ : I₀) = 0 :=
        Subtype.ext (fst_inr P n)
      rw [snd_inr, hsub, map_zero, map_zero, neg_zero]
      exact (Submodule.Quotient.mk_eq_zero _).mpr hn

variable (N) in
/-- At `0 : I₀.NormalModule (N ⧸ (I₀ • ⊤))`, `Ideal.embeddedSqZeroDeformationOfNormal` recovers
the trivial embedded deformation `I₀ ⊕ I₀ N`. -/
@[simp, grind =]
theorem embeddedSqZeroDeformationOfNormal_zero (I₀ : Ideal P) :
    embeddedSqZeroDeformationOfNormal (0 : I₀.NormalModule (N ⧸ (I₀ • ⊤ : Submodule P N))) =
      I₀.trivialEmbeddedSqZeroDeformation N := by
  ext z
  simp only [mem_embeddedSqZeroDeformationOfNormal_iff, NormalModule.zero_apply, neg_zero,
    Submodule.Quotient.mk_eq_zero, mem_trivialEmbeddedSqZeroDeformation_iff]
  exact ⟨fun ⟨hx, hn⟩ ↦ ⟨hx, hn⟩, fun ⟨hx, hn⟩ ↦ ⟨hx, hn⟩⟩

/-- Given `h : I₀.IsEmbeddedSqZeroDeformation ℐ` and `x : I₀`, there exists `n : N` with
`inl x.1 + inr n ∈ ℐ`. -/
theorem IsEmbeddedSqZeroDeformation.exists_inl_add_inr_mem {I₀ : Ideal P}
    {ℐ : Ideal (TrivSqZeroExt P N)} (h : I₀.IsEmbeddedSqZeroDeformation ℐ) (x : I₀) :
    ∃ n : N, inl x.1 + inr n ∈ ℐ := by
  have hx : x.1 ∈ ℐ.map (fstHom P P N).toRingHom := h.1.symm ▸ x.2
  obtain ⟨z, hz, hzfst⟩ := (Ideal.mem_map_iff_of_surjective (fstHom P P N).toRingHom
    fun r ↦ ⟨inl r, rfl⟩).mp hx
  refine ⟨z.snd, ?_⟩
  have hz_eq : inl x.1 + inr z.snd = z := by rw [← hzfst]; exact inl_fst_add_inr_snd_eq z
  rwa [hz_eq]

private lemma mk_neg_eq_of_inl_add_inr_mem_of_isEmbedded {I₀ : Ideal P}
    {ℐ : Ideal (TrivSqZeroExt P N)} (h : I₀.IsEmbeddedSqZeroDeformation ℐ) (x : I₀) {n₁ n₂ : N}
    (h₁ : inl x.1 + inr n₁ ∈ ℐ) (h₂ : inl x.1 + inr n₂ ∈ ℐ) :
    Submodule.Quotient.mk (p := (I₀ • ⊤ : Submodule P N)) (-n₁) =
      Submodule.Quotient.mk (p := (I₀ • ⊤ : Submodule P N)) (-n₂) := by
  rw [Submodule.Quotient.eq]
  have hsub : (inr (n₂ - n₁) : TrivSqZeroExt P N) ∈ ℐ := by
    have heq : (inr (n₂ - n₁) : TrivSqZeroExt P N) = (inl x.1 + inr n₂) - (inl x.1 + inr n₁) := by
      ext <;> simp
    rw [heq]; exact ℐ.sub_mem h₂ h₁
  have hmem : n₂ - n₁ ∈ (I₀ • ⊤ : Submodule P N) := (h.2 (n₂ - n₁)).mp hsub
  have hneg : -n₁ - -n₂ = n₂ - n₁ := by abel
  rwa [hneg]

private noncomputable def normalLinearMapOfEmbedded {I₀ : Ideal P}
    {ℐ : Ideal (TrivSqZeroExt P N)} (h : I₀.IsEmbeddedSqZeroDeformation ℐ) :
    I₀ →ₗ[P] (N ⧸ (I₀ • ⊤ : Submodule P N)) where
  toFun x := Submodule.Quotient.mk (p := (I₀ • ⊤ : Submodule P N))
    (-(h.exists_inl_add_inr_mem x).choose)
  map_add' x y := by
    have hx := (h.exists_inl_add_inr_mem x).choose_spec
    have hy := (h.exists_inl_add_inr_mem y).choose_spec
    have hxy : inl (x + y).1 +
        inr ((h.exists_inl_add_inr_mem x).choose + (h.exists_inl_add_inr_mem y).choose) ∈ ℐ := by
      have heq : inl (x + y).1 +
          inr ((h.exists_inl_add_inr_mem x).choose + (h.exists_inl_add_inr_mem y).choose) =
          (inl x.1 + inr (h.exists_inl_add_inr_mem x).choose) +
            (inl y.1 + inr (h.exists_inl_add_inr_mem y).choose) := by ext <;> simp
      rw [heq]; exact ℐ.add_mem hx hy
    rw [mk_neg_eq_of_inl_add_inr_mem_of_isEmbedded h (x + y)
      (h.exists_inl_add_inr_mem (x + y)).choose_spec hxy, neg_add, Submodule.Quotient.mk_add]
  map_smul' r x := by
    have hx := (h.exists_inl_add_inr_mem x).choose_spec
    have hrx : inl (r • x).1 + inr (r • (h.exists_inl_add_inr_mem x).choose) ∈ ℐ := by
      have heq : inl (r • x).1 + inr (r • (h.exists_inl_add_inr_mem x).choose) =
          inl r * (inl x.1 + inr (h.exists_inl_add_inr_mem x).choose) := by
        ext
        · simp
        · change 0 + r • (h.exists_inl_add_inr_mem x).choose =
            r • (0 + (h.exists_inl_add_inr_mem x).choose) + MulOpposite.op (x.1 + 0) • (0 : N)
          simp
      rw [heq]; exact ℐ.mul_mem_left (inl r) hx
    rw [RingHom.id_apply, mk_neg_eq_of_inl_add_inr_mem_of_isEmbedded h (r • x)
      (h.exists_inl_add_inr_mem (r • x)).choose_spec hrx, ← smul_neg]
    rfl

private lemma normalLinearMapOfEmbedded_mul {I₀ : Ideal P}
    {ℐ : Ideal (TrivSqZeroExt P N)} (h : I₀.IsEmbeddedSqZeroDeformation ℐ) (x y : I₀) :
    normalLinearMapOfEmbedded h (x * y) = 0 := by
  have hx := (h.exists_inl_add_inr_mem x).choose_spec
  have hy := (h.exists_inl_add_inr_mem y).choose_spec
  have hprod : inl (x * y).1 +
      inr (x.1 • (h.exists_inl_add_inr_mem y).choose +
        y.1 • (h.exists_inl_add_inr_mem x).choose) ∈ ℐ := by
    have heq : inl (x * y).1 +
        inr (x.1 • (h.exists_inl_add_inr_mem y).choose +
          y.1 • (h.exists_inl_add_inr_mem x).choose) =
        (inl x.1 + inr (h.exists_inl_add_inr_mem x).choose) *
          (inl y.1 + inr (h.exists_inl_add_inr_mem y).choose) := by
      ext
      · simp
      · change 0 + (x.1 • (h.exists_inl_add_inr_mem y).choose +
            y.1 • (h.exists_inl_add_inr_mem x).choose) =
          (x.1 + 0) • (0 + (h.exists_inl_add_inr_mem y).choose) +
            MulOpposite.op (y.1 + 0) • (0 + (h.exists_inl_add_inr_mem x).choose)
        rw [op_smul_eq_smul]; simp
    rw [heq]; exact ℐ.mul_mem_left _ hy
  change Submodule.Quotient.mk (p := (I₀ • ⊤ : Submodule P N))
    (-(h.exists_inl_add_inr_mem (x * y)).choose) = 0
  rw [mk_neg_eq_of_inl_add_inr_mem_of_isEmbedded h (x * y)
    (h.exists_inl_add_inr_mem (x * y)).choose_spec hprod, Submodule.Quotient.mk_eq_zero]
  exact Submodule.neg_mem _ (Submodule.add_mem _
    (Submodule.smul_mem_smul x.2 Submodule.mem_top)
    (Submodule.smul_mem_smul y.2 Submodule.mem_top))

end EmbeddedSqZero
end Ideal
end

public section
open Polynomial TensorProduct TrivSqZeroExt TauCeti
namespace Ideal
section EmbeddedSqZero
variable {P N : Type*} [CommRing P] [AddCommGroup N] [Module P N] [Module Pᵐᵒᵖ N]
  [IsCentralScalar P N]

/-- Normal-module homomorphism `φ_ℐ : I₀.NormalModule (N ⧸ (I₀ • ⊤))` extracted from an embedded
square-zero deformation `h : I₀.IsEmbeddedSqZeroDeformation ℐ`, characterized by
`φ_ℐ (I₀.toCotangent x) = -n mod I₀ N` whenever `inl x + inr n ∈ ℐ`. -/
noncomputable def normalOfEmbeddedSqZeroDeformation {I₀ : Ideal P}
    {ℐ : Ideal (TrivSqZeroExt P N)} (h : I₀.IsEmbeddedSqZeroDeformation ℐ) :
    I₀.NormalModule (N ⧸ (I₀ • ⊤ : Submodule P N)) :=
  (Ideal.Cotangent.lift (normalLinearMapOfEmbedded h)
    (normalLinearMapOfEmbedded_mul h)).extendScalarsOfSurjective Ideal.Quotient.mk_surjective

/-- Evaluating `Ideal.normalOfEmbeddedSqZeroDeformation h` on `I₀.toCotangent x` for any lift
`inl x.1 + inr n ∈ ℐ` yields `-Submodule.Quotient.mk n`. -/
theorem normalOfEmbeddedSqZeroDeformation_toCotangent {I₀ : Ideal P}
    {ℐ : Ideal (TrivSqZeroExt P N)} (h : I₀.IsEmbeddedSqZeroDeformation ℐ) (x : I₀) {n : N}
    (hn : inl x.1 + inr n ∈ ℐ) :
    normalOfEmbeddedSqZeroDeformation h (I₀.toCotangent x) =
      -Submodule.Quotient.mk (p := (I₀ • ⊤ : Submodule P N)) n := by
  have heval : normalOfEmbeddedSqZeroDeformation h (I₀.toCotangent x) =
      Ideal.Cotangent.lift (normalLinearMapOfEmbedded h) (normalLinearMapOfEmbedded_mul h)
        (I₀.toCotangent x) :=
    LinearMap.extendScalarsOfSurjective_apply Ideal.Quotient.mk_surjective
      (Ideal.Cotangent.lift (normalLinearMapOfEmbedded h) (normalLinearMapOfEmbedded_mul h))
      (I₀.toCotangent x)
  rw [heval, Ideal.Cotangent.lift_toCotangent]
  exact (mk_neg_eq_of_inl_add_inr_mem_of_isEmbedded h x
    (h.exists_inl_add_inr_mem x).choose_spec hn).trans
    (Submodule.Quotient.mk_neg (p := (I₀ • ⊤ : Submodule P N)) (x := n))

/-- Left-inverse identity: extracting the normal homomorphism from
`Ideal.embeddedSqZeroDeformationOfNormal φ` recovers `φ`. -/
@[simp, grind =]
theorem normalOfEmbeddedSqZeroDeformation_ofNormal {I₀ : Ideal P}
    (φ : I₀.NormalModule (N ⧸ (I₀ • ⊤ : Submodule P N))) :
    normalOfEmbeddedSqZeroDeformation (isEmbeddedSqZeroDeformation_ofNormal φ) = φ := by
  apply NormalModule.ext_toCotangent
  intro x
  obtain ⟨n, hn⟩ := Submodule.Quotient.mk_surjective (I₀ • ⊤ : Submodule P N)
    (-φ (I₀.toCotangent x))
  have hmem : inl x.1 + inr n ∈ embeddedSqZeroDeformationOfNormal φ := by
    have hxfst : (inl x.1 + inr n : TrivSqZeroExt P N).fst ∈ I₀ := by
      rw [fst_add, fst_inl, fst_inr, add_zero]; exact x.2
    refine ⟨hxfst, ?_⟩
    have hsub : (⟨(inl x.1 + inr n : TrivSqZeroExt P N).fst, hxfst⟩ : I₀) = x :=
      Subtype.ext (by simp)
    rw [hsub]; simpa using hn
  rw [normalOfEmbeddedSqZeroDeformation_toCotangent (isEmbeddedSqZeroDeformation_ofNormal φ) x hmem,
    hn, neg_neg]

/-- Right-inverse identity: reconstructing the embedded square-zero deformation ideal from
`Ideal.normalOfEmbeddedSqZeroDeformation h` recovers `ℐ`. -/
@[simp, grind =]
theorem embeddedSqZeroDeformationOfNormal_normalOfEmbedded {I₀ : Ideal P}
    {ℐ : Ideal (TrivSqZeroExt P N)} (h : I₀.IsEmbeddedSqZeroDeformation ℐ) :
    embeddedSqZeroDeformationOfNormal (normalOfEmbeddedSqZeroDeformation h) = ℐ := by
  ext z
  rw [mem_embeddedSqZeroDeformationOfNormal_iff]
  constructor
  · rintro ⟨hz, hz_eq⟩
    obtain ⟨n, hn⟩ := h.exists_inl_add_inr_mem ⟨z.fst, hz⟩
    rw [normalOfEmbeddedSqZeroDeformation_toCotangent h ⟨z.fst, hz⟩ hn, neg_neg] at hz_eq
    have hdiff : z.snd - n ∈ (I₀ • ⊤ : Submodule P N) :=
      (Submodule.Quotient.eq _).mp hz_eq
    have hinr : (inr (z.snd - n) : TrivSqZeroExt P N) ∈ ℐ := (h.2 _).mpr hdiff
    have hz_decomp : z = (inl z.fst + inr n) + inr (z.snd - n) := by ext <;> simp
    rw [hz_decomp]; exact ℐ.add_mem hn hinr
  · intro hz
    have hzfst : z.fst ∈ I₀ := h.fst_mem hz
    refine ⟨hzfst, ?_⟩
    have hz_eq : inl z.fst + inr z.snd = z := inl_fst_add_inr_snd_eq z
    have hmem : inl (⟨z.fst, hzfst⟩ : I₀).1 + inr z.snd ∈ ℐ := by simpa [hz_eq] using hz
    rw [normalOfEmbeddedSqZeroDeformation_toCotangent h ⟨z.fst, hzfst⟩ hmem, neg_neg]

end EmbeddedSqZero

section EmbeddedSqZeroEquiv

variable {P : Type*} [CommRing P]

/-- Canonical bijection between the normal module `I₀.NormalModule (N ⧸ (I₀ • ⊤))` and the set of
embedded square-zero deformations
`{ℐ : Ideal (TrivSqZeroExt P N) // I₀.IsEmbeddedSqZeroDeformation ℐ}` of `I₀ : Ideal P` inside
`TrivSqZeroExt P N`. -/
@[expose] noncomputable def embeddedSqZeroDeformationEquiv (I₀ : Ideal P) (N : Type*)
    [AddCommGroup N] [Module P N] [Module Pᵐᵒᵖ N] [IsCentralScalar P N] :
    I₀.NormalModule (N ⧸ (I₀ • ⊤ : Submodule P N)) ≃
      {ℐ : Ideal (TrivSqZeroExt P N) // I₀.IsEmbeddedSqZeroDeformation ℐ} where
  toFun φ := ⟨embeddedSqZeroDeformationOfNormal φ, isEmbeddedSqZeroDeformation_ofNormal φ⟩
  invFun ℐ := normalOfEmbeddedSqZeroDeformation ℐ.2
  left_inv φ := normalOfEmbeddedSqZeroDeformation_ofNormal φ
  right_inv ℐ := Subtype.ext (embeddedSqZeroDeformationOfNormal_normalOfEmbedded ℐ.2)

/-- Definitional characterization of the forward map of `Ideal.embeddedSqZeroDeformationEquiv`. -/
theorem embeddedSqZeroDeformationEquiv_def (I₀ : Ideal P) (N : Type*) [AddCommGroup N]
    [Module P N] [Module Pᵐᵒᵖ N] [IsCentralScalar P N]
    (φ : I₀.NormalModule (N ⧸ (I₀ • ⊤ : Submodule P N))) :
    (I₀.embeddedSqZeroDeformationEquiv N φ).1 = embeddedSqZeroDeformationOfNormal φ := rfl

/-- Underlying ideal of `I₀.embeddedSqZeroDeformationEquiv N φ`. -/
@[simp, grind =]
theorem embeddedSqZeroDeformationEquiv_apply_coe {I₀ : Ideal P} {N : Type*} [AddCommGroup N]
    [Module P N] [Module Pᵐᵒᵖ N] [IsCentralScalar P N]
    (φ : I₀.NormalModule (N ⧸ (I₀ • ⊤ : Submodule P N))) :
    (I₀.embeddedSqZeroDeformationEquiv N φ : Ideal (TrivSqZeroExt P N)) =
      embeddedSqZeroDeformationOfNormal φ := rfl

/-- Action of `(I₀.embeddedSqZeroDeformationEquiv N).symm` on an embedded deformation. -/
@[simp, grind =]
theorem embeddedSqZeroDeformationEquiv_symm_apply {I₀ : Ideal P} {N : Type*} [AddCommGroup N]
    [Module P N] [Module Pᵐᵒᵖ N] [IsCentralScalar P N]
    (ℐ : {ℐ : Ideal (TrivSqZeroExt P N) // I₀.IsEmbeddedSqZeroDeformation ℐ}) :
    (I₀.embeddedSqZeroDeformationEquiv N).symm ℐ = normalOfEmbeddedSqZeroDeformation ℐ.2 := rfl

/-- `I₀.embeddedSqZeroDeformationEquiv N` sends `0` to the trivial embedded deformation. -/
@[simp, grind =]
theorem embeddedSqZeroDeformationEquiv_zero (I₀ : Ideal P) (N : Type*) [AddCommGroup N]
    [Module P N] [Module Pᵐᵒᵖ N] [IsCentralScalar P N] :
    I₀.embeddedSqZeroDeformationEquiv N 0 =
      ⟨I₀.trivialEmbeddedSqZeroDeformation N, I₀.isEmbeddedSqZeroDeformation_trivial N⟩ :=
  Subtype.ext (I₀.embeddedSqZeroDeformationOfNormal_zero N)

/-- The trivial embedded deformation corresponds to `0` in `I₀.NormalModule (N ⧸ (I₀ • ⊤))`. -/
@[simp, grind =]
theorem normalOfEmbeddedSqZeroDeformation_trivial (I₀ : Ideal P) (N : Type*) [AddCommGroup N]
    [Module P N] [Module Pᵐᵒᵖ N] [IsCentralScalar P N] :
    normalOfEmbeddedSqZeroDeformation (I₀.isEmbeddedSqZeroDeformation_trivial N) = 0 := by
  simpa using (I₀.embeddedSqZeroDeformationEquiv N).symm_apply_apply 0

end EmbeddedSqZeroEquiv

end Ideal
end
