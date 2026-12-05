module

public import PaperLib.Algebra.BrauerGroup.AzumayaBrauer
public import PaperLib.AlgebraicGeometry.RationalPoint.Basic
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.LocalGlobalIndex
public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import TauCeti.Algebra.Quaternion.BrauerClass

import TauCeti.Algebra.Quaternion.BaseChange

/-!
# Azumaya–Brauer Point Evaluation and the Global Brauer–Manin Obstruction

This module develops global Azumaya–Brauer evaluation pairings on rational points of schemes,
establishes contravariant functoriality, scalar-extension compatibility, and constant-class
invariance, proves Manin's global reciprocity theorem over number fields (`Δ_X(X(K)) ⊆ X(𝔸_K)^Br`),
deduces the cohomological Brauer–Manin criterion for failures of the Hasse principle, and
constructs explicit quaternion Azumaya algebras over commutative rings together with a concrete
Brauer–Manin separation witness on `𝔾_{m, ℚ} = Spec ℚ[T; T⁻¹]`.

## Main declarations

* `AzumayaBrauerGroup.baseChangeOfRingHom`, `AzumayaBrauerGroup.baseChangeOfRingHom_comp`,
  `AzumayaBrauerGroup.baseChangeOfRingHom_algebraMap`, `AzumayaBrauerGroup.pullbackHom`:
  ring-homomorphism functoriality and scheme pullback on `AzumayaBrauerGroup`.
* `AlgebraicGeometry.Scheme.Hom.constBrauerHom`,
  `AlgebraicGeometry.Scheme.Hom.RationalPoint.evalGlobalRingHom`,
  `AlgebraicGeometry.Scheme.Hom.RationalPoint.brauerEval`,
  `AlgebraicGeometry.Scheme.Hom.RationalPoint.brauerEval_pullbackHom`,
  `AlgebraicGeometry.Scheme.Hom.RationalPoint.brauerEval_extendScalars`,
  `AlgebraicGeometry.Scheme.Hom.RationalPoint.brauerEval_constBrauerHom`: constant-class pullback,
  global-section evaluation `Γ(X, ⊤) →+* L`, Azumaya–Brauer evaluation `Br_Az(Γ(X, ⊤)) →* Br(L)`,
  contravariant functoriality, and field-extension naturality.
* `AlgebraicGeometry.Scheme.Hom.LocalPointFamily`, `diagonalLocalPoint`, `localFiniteBrauerInv`,
  `localInfiniteBrauerInv`, `IsBrauerManinOrthogonal`, `orthogonalBrauerSubgroup`,
  `brauerManinSetOf`, `brauerManinSet`: everywhere-local point families, diagonal
  localization, local Hasse invariant evaluations, orthogonality subgroup, and Brauer–Manin sets.
* `AlgebraicGeometry.Scheme.Hom.diagonalLocalPoint_mem_brauerManinSet`,
  `AlgebraicGeometry.Scheme.Hom.range_diagonalLocalPoint_subset_brauerManinSet`,
  `AlgebraicGeometry.Scheme.Hom.isEmpty_rationalPoint_of_brauerManinSetOf_eq_empty`: Manin's global
  reciprocity law and the Hasse-principle obstruction criterion.
* `QuaternionAlgebra.isAzumaya_of_units`, `AzumayaAlg.quaternion`,
  `AzumayaBrauerGroup.quaternionClass`: Azumaya structure on `ℍ[R, a, b]` for `a, b : Rˣ` when `2`
  is invertible in `R`.
* `AlgebraicGeometry.ratGmHom`, `AlgebraicGeometry.ratGmQuatClass`,
  `AlgebraicGeometry.brauerEval_ratGmQuatClass`,
  `AlgebraicGeometry.diagonalLocalPoint_ratGmOne_mem_brauerManinSet`,
  `AlgebraicGeometry.ratGmTwistedLocalPoint_notMem_brauerManinSetOf`,
  `AlgebraicGeometry.not_isBrauerManinOrthogonal_ratGmTwistedLocalPoint`,
  `AlgebraicGeometry.brauerManinSet_ratGmHom_ne_univ`: explicit quaternion Brauer–Manin separation
  witness on `𝔾_{m, ℚ}`.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry IsDedekindDomain NumberField
open NumberField.InfinitePlace
open scoped Quaternion TensorProduct LaurentPolynomial

universe u

/-! ### Ring-homomorphism functoriality on `AzumayaBrauerGroup` -/

namespace AzumayaBrauerGroup
section RingHomFunctoriality
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

/-- Scalar extension on `AzumayaBrauerGroup` along an explicit ring homomorphism `φ : R →+* S`. -/
def baseChangeOfRingHom (φ : R →+* S) : AzumayaBrauerGroup R →* AzumayaBrauerGroup S :=
  let _ : Algebra R S := φ.toAlgebra
  baseChange R S

/-- Definitional formula for `AzumayaBrauerGroup.baseChangeOfRingHom`. -/
theorem baseChangeOfRingHom_def (φ : R →+* S) :
    baseChangeOfRingHom φ = @baseChange R S _ _ φ.toAlgebra := (rfl)

/-- `baseChangeOfRingHom` of `RingHom.id R` is the identity group homomorphism. -/
@[simp, grind =] theorem baseChangeOfRingHom_id :
    baseChangeOfRingHom (RingHom.id R) = MonoidHom.id (AzumayaBrauerGroup R) := by
  have halg : (RingHom.id R).toAlgebra = Algebra.id R := Algebra.algebra_ext _ _ fun _ ↦ rfl
  rw [baseChangeOfRingHom_def, halg]
  exact baseChange_self R

/-- `baseChangeOfRingHom` composes functorially along `R →+* S →+* T`. -/
@[simp, grind =] theorem baseChangeOfRingHom_comp (φ : R →+* S) (ψ : S →+* T) :
    (baseChangeOfRingHom ψ).comp (baseChangeOfRingHom φ) =
      baseChangeOfRingHom (ψ.comp φ) := by
  let _ : Algebra R S := φ.toAlgebra
  let _ : Algebra S T := ψ.toAlgebra
  let _ : Algebra R T := (ψ.comp φ).toAlgebra
  have _ : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  exact baseChange_comp R S T

/-- Pointwise composition law for `baseChangeOfRingHom`. -/
@[simp, grind =]
theorem baseChangeOfRingHom_apply_comp (φ : R →+* S) (ψ : S →+* T) (x : AzumayaBrauerGroup R) :
    baseChangeOfRingHom ψ (baseChangeOfRingHom φ x) = baseChangeOfRingHom (ψ.comp φ) x :=
  DFunLike.congr_fun (baseChangeOfRingHom_comp φ ψ) x

/-- When `S` carries an `R`-algebra instance, `baseChangeOfRingHom (algebraMap R S)` agrees with
`AzumayaBrauerGroup.baseChange R S`. -/
theorem baseChangeOfRingHom_algebraMap [Algebra R S] :
    baseChangeOfRingHom (algebraMap R S) = baseChange R S := by
  have halg : (algebraMap R S).toAlgebra = ‹Algebra R S› := Algebra.algebra_ext _ _ fun _ ↦ rfl
  rw [baseChangeOfRingHom_def, halg]

/-- Pullback homomorphism on global Azumaya–Brauer groups along a scheme morphism `f : X ⟶ Y`. -/
def pullbackHom {X Y : Scheme.{u}} (f : X ⟶ Y) :
    AzumayaBrauerGroup Γ(Y, ⊤) →* AzumayaBrauerGroup Γ(X, ⊤) :=
  baseChangeOfRingHom f.appTop.hom

/-- Definitional formula for `AzumayaBrauerGroup.pullbackHom`. -/
theorem pullbackHom_def {X Y : Scheme.{u}} (f : X ⟶ Y) :
    pullbackHom f = baseChangeOfRingHom f.appTop.hom := (rfl)

/-- Pullback along `𝟙 X` is the identity on `AzumayaBrauerGroup Γ(X, ⊤)`. -/
@[simp, grind =] theorem pullbackHom_id (X : Scheme.{u}) :
    pullbackHom (𝟙 X) = MonoidHom.id (AzumayaBrauerGroup Γ(X, ⊤)) := by
  have hid : (𝟙 X : X ⟶ X).appTop.hom = RingHom.id Γ(X, ⊤) := by
    rw [Scheme.Hom.id_appTop]
    rfl
  rw [pullbackHom_def, hid, baseChangeOfRingHom_id]

/-- Contravariant composition law for `AzumayaBrauerGroup.pullbackHom` along `X ⟶ Y ⟶ Z`. -/
@[simp, grind =] theorem pullbackHom_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullbackHom (f ≫ g) = (pullbackHom f).comp (pullbackHom g) := by
  have hcomp : (f ≫ g).appTop.hom = f.appTop.hom.comp g.appTop.hom := by
    rw [Scheme.Hom.comp_appTop]
    rfl
  rw [pullbackHom_def, hcomp, ← baseChangeOfRingHom_comp, pullbackHom_def, pullbackHom_def]
end RingHomFunctoriality
end AzumayaBrauerGroup

/-! ### Global Azumaya–Brauer evaluation at rational points and functoriality -/

namespace AlgebraicGeometry.Scheme.Hom
section BrauerEvaluation
variable {k : Type u} [CommRing k] {X Y : Scheme.{u}}
  {a : X ⟶ Spec (.of k)} {b : Y ⟶ Spec (.of k)}

/-- Pullback of constant Azumaya–Brauer classes from `k` to global sections `Γ(X, ⊤)`. -/
def constBrauerHom (a : X ⟶ Spec (.of k)) : AzumayaBrauerGroup k →* AzumayaBrauerGroup Γ(X, ⊤) :=
  AzumayaBrauerGroup.baseChangeOfRingHom (a.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)

/-- Definitional formula for `Scheme.Hom.constBrauerHom`. -/
theorem constBrauerHom_def (a : X ⟶ Spec (.of k)) : a.constBrauerHom =
      AzumayaBrauerGroup.baseChangeOfRingHom
        (a.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom) := (rfl)

/-- Pullback of `constBrauerHom` along a `k`-morphism `f : X ⟶ Y` (`f ≫ b = a`) recovers
`a.constBrauerHom`. -/
theorem pullbackHom_comp_constBrauerHom {f : X ⟶ Y} (hf : f ≫ b = a) :
    (AzumayaBrauerGroup.pullbackHom f).comp b.constBrauerHom = a.constBrauerHom := by
  rw [AzumayaBrauerGroup.pullbackHom_def, constBrauerHom_def, constBrauerHom_def,
    AzumayaBrauerGroup.baseChangeOfRingHom_comp]
  congr 1
  rw [← hf, Scheme.Hom.comp_appTop]
  rfl

namespace RationalPoint
variable {L M : Type u} [Field L] [Algebra k L] [Field M] [Algebra k M]

/-- The global-section evaluation ring homomorphism `Γ(X, ⊤) →+* L` induced by an `L`-rational
point `x : a.RationalPoint L`. -/
def evalGlobalRingHom (x : a.RationalPoint L) : Γ(X, ⊤) →+* L :=
  (Scheme.ΓSpecIso (.of L)).hom.hom.comp x.hom.appTop.hom

/-- Definitional formula for `RationalPoint.evalGlobalRingHom`. -/
theorem evalGlobalRingHom_def (x : a.RationalPoint L) :
    x.evalGlobalRingHom = (Scheme.ΓSpecIso (.of L)).hom.hom.comp x.hom.appTop.hom := (rfl)

/-- Compatibility of `evalGlobalRingHom` with a `k`-morphism `f : X ⟶ Y` (`f ≫ b = a`). -/
@[simp, grind =]
theorem evalGlobalRingHom_map {f : X ⟶ Y} (hf : f ≫ b = a) (x : a.RationalPoint L) :
    (x.map hf).evalGlobalRingHom = x.evalGlobalRingHom.comp f.appTop.hom := by
  rw [evalGlobalRingHom_def, evalGlobalRingHom_def, map_hom, Scheme.Hom.comp_appTop]
  rfl

/-- Compatibility of `evalGlobalRingHom` with field extensions `ι : L →ₐ[k] M`. -/
@[simp, grind =] theorem evalGlobalRingHom_extendScalars (ι : L →ₐ[k] M) (x : a.RationalPoint L) :
    (x.extendScalars ι).evalGlobalRingHom = ι.toRingHom.comp x.evalGlobalRingHom := by
  rw [evalGlobalRingHom_def, evalGlobalRingHom_def, extendScalars_hom, Scheme.Hom.comp_appTop]
  ext s
  have hnat := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom ι.toRingHom)
  exact congrArg (fun φ : Γ(Spec (.of L), ⊤) ⟶ .of M ↦ φ.hom (x.hom.appTop s)) hnat

/-- Compatibility of `evalGlobalRingHom` with the base structure ring homomorphism
`k → Γ(Spec k, ⊤) → Γ(X, ⊤)`. -/
@[simp, grind =] theorem evalGlobalRingHom_comp_structure (x : a.RationalPoint L) :
    x.evalGlobalRingHom.comp (a.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom) =
      algebraMap k L := by
  rw [evalGlobalRingHom_def]
  ext r
  have hcomp : a.appTop ≫ x.hom.appTop =
      (Spec.map (CommRingCat.ofHom (algebraMap k L))).appTop := by
    rw [← Scheme.Hom.comp_appTop, x.comp_eq]
  have hnat := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap k L))
  have htot : (Scheme.ΓSpecIso (.of k)).inv ≫ a.appTop ≫ x.hom.appTop ≫
      (Scheme.ΓSpecIso (.of L)).hom = CommRingCat.ofHom (algebraMap k L) := by
    rw [reassoc_of% hcomp, Iso.inv_comp_eq]
    exact hnat
  exact congrArg (fun φ : CommRingCat.of k ⟶ .of L ↦ φ.hom r) htot

/-- On an affine `k`-scheme `Spec (.of A)`, `evalGlobalRingHom x` composed with
`(Scheme.ΓSpecIso (.of A)).inv` recovers the `k`-algebra homomorphism corresponding to `x`. -/
@[simp, grind =] theorem evalGlobalRingHom_comp_ΓSpecIso_inv {A : Type u} [CommRing A] [Algebra k A]
    (x : (Spec.map (CommRingCat.ofHom (algebraMap k A))).RationalPoint L) :
    x.evalGlobalRingHom.comp (Scheme.ΓSpecIso (.of A)).inv.hom =
      (rationalPointSpecEquivAlgHom x).toRingHom := by
  rw [evalGlobalRingHom_def, ← specMap_rationalPointSpecEquivAlgHom x]
  ext f
  have hnat := Scheme.ΓSpecIso_naturality
    (CommRingCat.ofHom (rationalPointSpecEquivAlgHom x).toRingHom)
  have htot : (Scheme.ΓSpecIso (.of A)).inv ≫
      (Spec.map (CommRingCat.ofHom (rationalPointSpecEquivAlgHom x).toRingHom)).appTop ≫
      (Scheme.ΓSpecIso (.of L)).hom =
      CommRingCat.ofHom (rationalPointSpecEquivAlgHom x).toRingHom := by
    rw [Iso.inv_comp_eq]
    exact hnat
  exact congrArg (fun φ : CommRingCat.of A ⟶ .of L ↦ φ.hom f) htot

/-- The **Azumaya–Brauer evaluation homomorphism** `⟨-, x⟩_L : Br_Az(Γ(X, ⊤)) →* Br(L)` at an
`L`-rational point `x : a.RationalPoint L`. -/
def brauerEval (x : a.RationalPoint L) : AzumayaBrauerGroup Γ(X, ⊤) →* BrauerGroup.{u, u} L :=
  (AzumayaBrauerGroup.equivBrauerGroup L).toMonoidHom.comp
    (AzumayaBrauerGroup.baseChangeOfRingHom x.evalGlobalRingHom)

/-- Definitional formula for `RationalPoint.brauerEval`. -/
theorem brauerEval_def (x : a.RationalPoint L) : x.brauerEval =
      (AzumayaBrauerGroup.equivBrauerGroup L).toMonoidHom.comp
        (AzumayaBrauerGroup.baseChangeOfRingHom x.evalGlobalRingHom) := (rfl)

/-- Explicit action of `brauerEval` on `[A]_Az`. -/
@[simp] theorem brauerEval_mk (x : a.RationalPoint L) (A : AzumayaAlg.{u, u} Γ(X, ⊤)) :
    x.brauerEval (AzumayaBrauerGroup.mk A) =
      let _ : Algebra Γ(X, ⊤) L := x.evalGlobalRingHom.toAlgebra
      TauCeti.BrauerGroup.mk (A.baseChange L).toCSA := by
  let _ : Algebra Γ(X, ⊤) L := x.evalGlobalRingHom.toAlgebra
  rw [brauerEval_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    AzumayaBrauerGroup.baseChangeOfRingHom_def]
  change AzumayaBrauerGroup.equivBrauerGroup L (AzumayaBrauerGroup.baseChange Γ(X, ⊤) L
    (AzumayaBrauerGroup.mk A)) = TauCeti.BrauerGroup.mk (A.baseChange L).toCSA
  rw [AzumayaBrauerGroup.baseChange_mk, AzumayaBrauerGroup.equivBrauerGroup_mk]

/-- **Contravariant functoriality of Brauer evaluation**: for `f : X ⟶ Y` over `Spec (.of k)`,
`⟨f*(β), x⟩_L = ⟨β, f(x)⟩_L`. -/
theorem brauerEval_pullbackHom {f : X ⟶ Y} (hf : f ≫ b = a) (x : a.RationalPoint L)
    (β : AzumayaBrauerGroup Γ(Y, ⊤)) :
    x.brauerEval (AzumayaBrauerGroup.pullbackHom f β) = (x.map hf).brauerEval β := by
  rw [brauerEval_def, brauerEval_def, AzumayaBrauerGroup.pullbackHom_def, MonoidHom.comp_apply,
    MonoidHom.comp_apply, AzumayaBrauerGroup.baseChangeOfRingHom_apply_comp,
    evalGlobalRingHom_map]

/-- **Compatibility of Brauer evaluation with field extensions**: for `ι : L →ₐ[k] M`,
`⟨α, x_M⟩_M = baseChange_{L → M}(⟨α, x⟩_L)`. -/
@[simp, grind =] theorem brauerEval_extendScalars (ι : L →ₐ[k] M) (x : a.RationalPoint L)
    (α : AzumayaBrauerGroup Γ(X, ⊤)) :
    (x.extendScalars ι).brauerEval α =
      let _ : Algebra L M := ι.toRingHom.toAlgebra
      TauCeti.BrauerGroup.baseChange L M (x.brauerEval α) := by
  let _ : Algebra L M := ι.toRingHom.toAlgebra
  have hbc : AzumayaBrauerGroup.baseChangeOfRingHom ι.toRingHom =
      AzumayaBrauerGroup.baseChange L M :=
    AzumayaBrauerGroup.baseChangeOfRingHom_algebraMap (R := L) (S := M)
  rw [brauerEval_def, brauerEval_def, MonoidHom.comp_apply, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.coe_toMonoidHom, evalGlobalRingHom_extendScalars,
    ← AzumayaBrauerGroup.baseChangeOfRingHom_apply_comp, hbc,
    ← AzumayaBrauerGroup.baseChange_equivBrauerGroup L M]

/-- Compatibility of Brauer evaluation with `IsScalarTower.toAlgHom k L M`
in a tower `k → L → M`. -/
theorem brauerEval_extendScalars_ofId [Algebra L M] [IsScalarTower k L M]
    (x : a.RationalPoint L) (α : AzumayaBrauerGroup Γ(X, ⊤)) :
    (x.extendScalars (IsScalarTower.toAlgHom k L M)).brauerEval α =
      TauCeti.BrauerGroup.baseChange L M (x.brauerEval α) := by
  rw [brauerEval_extendScalars]
  have halg : (IsScalarTower.toAlgHom k L M).toRingHom.toAlgebra = ‹Algebra L M› :=
    Algebra.algebra_ext _ _ fun _ ↦ rfl
  dsimp only
  rw [halg]

/-- **Evaluation of constant base classes**: `⟨π*(α₀), x⟩_L` equals the direct scalar extension of
`α₀ ∈ Br_Az(k)` to `Br(L)`, independently of `x : a.RationalPoint L`. -/
@[simp, grind =]
theorem brauerEval_constBrauerHom (x : a.RationalPoint L) (α₀ : AzumayaBrauerGroup k) :
    x.brauerEval (a.constBrauerHom α₀) =
      AzumayaBrauerGroup.equivBrauerGroup L (AzumayaBrauerGroup.baseChange k L α₀) := by
  rw [brauerEval_def, constBrauerHom_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    AzumayaBrauerGroup.baseChangeOfRingHom_apply_comp, evalGlobalRingHom_comp_structure,
    AzumayaBrauerGroup.baseChangeOfRingHom_algebraMap]

/-- Over a base field `K`, evaluating a lifted constant class `α₀ ∈ Br(K)` at any `K`-rational point
`x : a.RationalPoint K` recovers `α₀`. -/
@[grind =] theorem brauerEval_constBrauerHom_self {K : Type u} [Field K] {X : Scheme.{u}}
    {a : X ⟶ Spec (.of K)} (x : a.RationalPoint K) (α₀ : BrauerGroup.{u, u} K) :
    x.brauerEval (a.constBrauerHom ((AzumayaBrauerGroup.equivBrauerGroup K).symm α₀)) = α₀ := by
  rw [brauerEval_constBrauerHom, AzumayaBrauerGroup.baseChange_self, MonoidHom.id_apply,
    MulEquiv.apply_symm_apply]
end RationalPoint
end BrauerEvaluation

/-! ### Everywhere-local points, Brauer–Manin sets, and global reciprocity over number fields -/

section NumberFieldBrauerManin
variable {K : Type} [Field K] [NumberField K] {X Y : Scheme.{0}}
  {a : X ⟶ Spec (.of K)} {b : Y ⟶ Spec (.of K)}

/-- The type `X(𝔸_K)_loc` of everywhere-local point families over all finite and archimedean
completions of a number field `K`. -/
@[expose] def LocalPointFamily (a : X ⟶ Spec (.of K)) : Type :=
  ((v : HeightOneSpectrum (𝓞 K)) → a.RationalPoint (v.adicCompletion K)) ×
    ((w : InfinitePlace K) → a.RationalPoint w.Completion)

/-- Definitional characterization of `Scheme.Hom.LocalPointFamily`. -/
theorem localPointFamily_def (a : X ⟶ Spec (.of K)) : a.LocalPointFamily =
      (((v : HeightOneSpectrum (𝓞 K)) → a.RationalPoint (v.adicCompletion K)) ×
        ((w : InfinitePlace K) → a.RationalPoint w.Completion)) := (rfl)

namespace LocalPointFamily
/-- Extensionality for `LocalPointFamily` across finite and infinite places. -/
@[ext] theorem ext {P Q : a.LocalPointFamily} (hfin : ∀ v, P.1 v = Q.1 v)
    (hinf : ∀ w, P.2 w = Q.2 w) : P = Q :=
  Prod.ext (funext hfin) (funext hinf)

/-- Covariant pushforward of everywhere-local point families along a `K`-morphism `f : X ⟶ Y`
(`f ≫ b = a`). -/
def map {f : X ⟶ Y} (hf : f ≫ b = a) (P : a.LocalPointFamily) : b.LocalPointFamily :=
  (fun v ↦ (P.1 v).map hf, fun w ↦ (P.2 w).map hf)

/-- Definitional formula for `LocalPointFamily.map`. -/
theorem map_def {f : X ⟶ Y} (hf : f ≫ b = a) (P : a.LocalPointFamily) :
    P.map hf = (fun v ↦ (P.1 v).map hf, fun w ↦ (P.2 w).map hf) := (rfl)

/-- Finite-place projection of `LocalPointFamily.map`. -/
@[simp, grind =] theorem map_fst {f : X ⟶ Y} (hf : f ≫ b = a) (P : a.LocalPointFamily)
    (v : HeightOneSpectrum (𝓞 K)) : (P.map hf).1 v = (P.1 v).map hf := (rfl)

/-- Archimedean-place projection of `LocalPointFamily.map`. -/
@[simp, grind =] theorem map_snd {f : X ⟶ Y} (hf : f ≫ b = a) (P : a.LocalPointFamily)
    (w : InfinitePlace K) : (P.map hf).2 w = (P.2 w).map hf := (rfl)

/-- Pushing forward a local point family along the identity morphism is the identity. -/
@[simp, grind =] theorem map_id (P : a.LocalPointFamily) : P.map (Category.id_comp a) = P := by
  ext <;> simp
end LocalPointFamily

/-- Diagonal localization `Δ_X : X(K) → X(𝔸_K)_loc` sending a global `K`-rational point `x` to its
family of completion points. -/
def diagonalLocalPoint (a : X ⟶ Spec (.of K)) (x : a.RationalPoint K) : a.LocalPointFamily :=
  (fun v : HeightOneSpectrum (𝓞 K) ↦ x.extendScalars (Algebra.ofId K (v.adicCompletion K)),
   fun w : InfinitePlace K ↦ x.extendScalars (Algebra.ofId K w.Completion))

/-- Definitional formula for `Scheme.Hom.diagonalLocalPoint`. -/
theorem diagonalLocalPoint_def (a : X ⟶ Spec (.of K)) (x : a.RationalPoint K) :
    a.diagonalLocalPoint x =
      (fun v : HeightOneSpectrum (𝓞 K) ↦ x.extendScalars (Algebra.ofId K (v.adicCompletion K)),
       fun w : InfinitePlace K ↦ x.extendScalars (Algebra.ofId K w.Completion)) := (rfl)

/-- Finite-place projection of `Scheme.Hom.diagonalLocalPoint`. -/
@[simp, grind =] theorem diagonalLocalPoint_fst (x : a.RationalPoint K)
    (v : HeightOneSpectrum (𝓞 K)) :
    (a.diagonalLocalPoint x).1 v = x.extendScalars (Algebra.ofId K (v.adicCompletion K)) := (rfl)

/-- Archimedean-place projection of `Scheme.Hom.diagonalLocalPoint`. -/
@[simp, grind =] theorem diagonalLocalPoint_snd (x : a.RationalPoint K) (w : InfinitePlace K) :
    (a.diagonalLocalPoint x).2 w = x.extendScalars (Algebra.ofId K w.Completion) := (rfl)

/-- Compatibility of `LocalPointFamily.map` with `diagonalLocalPoint`: `f_𝔸(Δ_X(x)) = Δ_Y(f(x))`. -/
@[simp, grind =] theorem LocalPointFamily.map_diagonalLocalPoint {f : X ⟶ Y} (hf : f ≫ b = a)
    (x : a.RationalPoint K) :
    (a.diagonalLocalPoint x).map hf = b.diagonalLocalPoint (x.map hf) := by ext <;> simp

/-- Local Hasse invariant `inv_v(⟨α, P_v⟩_{K_v}) ∈ ℚ/ℤ` at a finite place `v` of `K`. -/
def localFiniteBrauerInv (P : a.LocalPointFamily) (α : AzumayaBrauerGroup Γ(X, ⊤))
    (v : HeightOneSpectrum (𝓞 K)) : AddCircle (1 : ℚ) :=
  TauCeti.BrauerGroup.localInv (v.adicCompletion K) (Additive.ofMul ((P.1 v).brauerEval α))

/-- Definitional formula for `localFiniteBrauerInv`. -/
theorem localFiniteBrauerInv_def (P : a.LocalPointFamily) (α : AzumayaBrauerGroup Γ(X, ⊤))
    (v : HeightOneSpectrum (𝓞 K)) :
    localFiniteBrauerInv P α v =
      TauCeti.BrauerGroup.localInv (v.adicCompletion K)
        (Additive.ofMul ((P.1 v).brauerEval α)) := (rfl)

/-- The trivial Azumaya–Brauer class has zero local Hasse invariant at every finite place. -/
@[simp, grind =] theorem localFiniteBrauerInv_one (P : a.LocalPointFamily)
    (v : HeightOneSpectrum (𝓞 K)) : localFiniteBrauerInv P 1 v = 0 := by
  simp [localFiniteBrauerInv_def]

/-- Additivity of `localFiniteBrauerInv` in the Azumaya–Brauer class argument. -/
@[simp, grind =] theorem localFiniteBrauerInv_mul (P : a.LocalPointFamily)
    (α β : AzumayaBrauerGroup Γ(X, ⊤)) (v : HeightOneSpectrum (𝓞 K)) :
    localFiniteBrauerInv P (α * β) v = localFiniteBrauerInv P α v + localFiniteBrauerInv P β v := by
  simp [localFiniteBrauerInv_def, ofMul_mul]

/-- Inversion compatibility of `localFiniteBrauerInv` in the Azumaya–Brauer class argument. -/
@[simp, grind =] theorem localFiniteBrauerInv_inv (P : a.LocalPointFamily)
    (α : AzumayaBrauerGroup Γ(X, ⊤)) (v : HeightOneSpectrum (𝓞 K)) :
    localFiniteBrauerInv P α⁻¹ v = -localFiniteBrauerInv P α v := by
  simp [localFiniteBrauerInv_def, ofMul_inv]

/-- Local Hasse invariant `inv_w(⟨α, P_w⟩_{K_w}) ∈ ℚ/ℤ` at an archimedean place `w` of `K`. -/
def localInfiniteBrauerInv (P : a.LocalPointFamily) (α : AzumayaBrauerGroup Γ(X, ⊤))
    (w : InfinitePlace K) : AddCircle (1 : ℚ) :=
  TauCeti.BrauerGroup.archimedeanInv w (Additive.ofMul ((P.2 w).brauerEval α))

/-- Definitional formula for `localInfiniteBrauerInv`. -/
theorem localInfiniteBrauerInv_def (P : a.LocalPointFamily) (α : AzumayaBrauerGroup Γ(X, ⊤))
    (w : InfinitePlace K) :
    localInfiniteBrauerInv P α w =
      TauCeti.BrauerGroup.archimedeanInv w (Additive.ofMul ((P.2 w).brauerEval α)) := (rfl)

/-- The trivial Azumaya–Brauer class has zero archimedean Hasse invariant at every place. -/
@[simp, grind =] theorem localInfiniteBrauerInv_one (P : a.LocalPointFamily) (w : InfinitePlace K) :
    localInfiniteBrauerInv P 1 w = 0 := by simp [localInfiniteBrauerInv_def]

/-- Additivity of `localInfiniteBrauerInv` in the Azumaya–Brauer class argument. -/
@[simp, grind =] theorem localInfiniteBrauerInv_mul (P : a.LocalPointFamily)
    (α β : AzumayaBrauerGroup Γ(X, ⊤)) (w : InfinitePlace K) :
    localInfiniteBrauerInv P (α * β) w =
      localInfiniteBrauerInv P α w + localInfiniteBrauerInv P β w := by
  simp [localInfiniteBrauerInv_def, ofMul_mul]

/-- Inversion compatibility of `localInfiniteBrauerInv` in the Azumaya–Brauer class argument. -/
@[simp, grind =] theorem localInfiniteBrauerInv_inv (P : a.LocalPointFamily)
    (α : AzumayaBrauerGroup Γ(X, ⊤)) (w : InfinitePlace K) :
    localInfiniteBrauerInv P α⁻¹ w = -localInfiniteBrauerInv P α w := by
  simp [localInfiniteBrauerInv_def, ofMul_inv]

/-- **Brauer–Manin orthogonality** `P ⊥_BM α`: finite-place invariants have finite support and the
sum of all finite and archimedean local Hasse invariants vanishes in `ℚ/ℤ`. -/
def IsBrauerManinOrthogonal (P : a.LocalPointFamily) (α : AzumayaBrauerGroup Γ(X, ⊤)) : Prop :=
  (localFiniteBrauerInv P α).HasFiniteSupport ∧
    ∑ᶠ v, localFiniteBrauerInv P α v + ∑ w : InfinitePlace K, localInfiniteBrauerInv P α w = 0

/-- Characterization of `IsBrauerManinOrthogonal`. -/
@[simp, grind =]
theorem isBrauerManinOrthogonal_iff {P : a.LocalPointFamily} {α : AzumayaBrauerGroup Γ(X, ⊤)} :
    IsBrauerManinOrthogonal P α ↔
      (localFiniteBrauerInv P α).HasFiniteSupport ∧
        ∑ᶠ v, localFiniteBrauerInv P α v +
          ∑ w : InfinitePlace K, localInfiniteBrauerInv P α w = 0 := Iff.rfl

/-- Characterization of `IsBrauerManinOrthogonal` via any `Finset` containing the finite support. -/
theorem isBrauerManinOrthogonal_iff_exists_finset {P : a.LocalPointFamily}
    {α : AzumayaBrauerGroup Γ(X, ⊤)} :
    IsBrauerManinOrthogonal P α ↔
      ∃ S : Finset (HeightOneSpectrum (𝓞 K)),
        (∀ v ∉ S, localFiniteBrauerInv P α v = 0) ∧
        ∑ v ∈ S, localFiniteBrauerInv P α v +
          ∑ w : InfinitePlace K, localInfiniteBrauerInv P α w = 0 := by
  rw [isBrauerManinOrthogonal_iff]
  refine ⟨fun ⟨hfin, hsum⟩ ↦ ⟨hfin.toFinset, fun v hv ↦ ?_, ?_⟩, fun ⟨S, hS, hsum⟩ ↦ ?_⟩
  · by_contra hne
    exact hv (hfin.mem_toFinset.mpr hne)
  · have hsub : Function.support (localFiniteBrauerInv P α) ⊆ (hfin.toFinset : Set _) :=
      fun v hv ↦ hfin.mem_toFinset.mpr hv
    rwa [finsum_eq_sum_of_support_subset (localFiniteBrauerInv P α) hsub] at hsum
  · have hsub : Function.support (localFiniteBrauerInv P α) ⊆ (S : Set _) := fun v hv ↦ by
      by_contra hnot
      exact hv (hS v hnot)
    refine ⟨S.finite_toSet.subset hsub, ?_⟩
    rwa [finsum_eq_sum_of_support_subset (localFiniteBrauerInv P α) hsub]

/-- Every local point family is Brauer–Manin orthogonal to `1`. -/
theorem isBrauerManinOrthogonal_one (P : a.LocalPointFamily) : IsBrauerManinOrthogonal P 1 :=
  isBrauerManinOrthogonal_iff_exists_finset.mpr ⟨∅, fun _ _ ↦ by simp, by simp⟩

/-- Closure of `IsBrauerManinOrthogonal P` under multiplication in `AzumayaBrauerGroup Γ(X, ⊤)`. -/
theorem IsBrauerManinOrthogonal.mul {P : a.LocalPointFamily} {α β : AzumayaBrauerGroup Γ(X, ⊤)}
    (hα : IsBrauerManinOrthogonal P α) (hβ : IsBrauerManinOrthogonal P β) :
    IsBrauerManinOrthogonal P (α * β) := by
  classical
  obtain ⟨S₁, hS₁, hsum₁⟩ := isBrauerManinOrthogonal_iff_exists_finset.mp hα
  obtain ⟨S₂, hS₂, hsum₂⟩ := isBrauerManinOrthogonal_iff_exists_finset.mp hβ
  refine isBrauerManinOrthogonal_iff_exists_finset.mpr ⟨S₁ ∪ S₂, fun v hv ↦ ?_, ?_⟩
  · rw [Finset.mem_union, not_or] at hv
    rw [localFiniteBrauerInv_mul, hS₁ v hv.1, hS₂ v hv.2, add_zero]
  · have hext₁ : ∑ v ∈ S₁ ∪ S₂, localFiniteBrauerInv P α v =
        ∑ v ∈ S₁, localFiniteBrauerInv P α v :=
      (Finset.sum_subset Finset.subset_union_left fun v _ hv ↦ hS₁ v hv).symm
    have hext₂ : ∑ v ∈ S₁ ∪ S₂, localFiniteBrauerInv P β v =
        ∑ v ∈ S₂, localFiniteBrauerInv P β v :=
      (Finset.sum_subset Finset.subset_union_right fun v _ hv ↦ hS₂ v hv).symm
    simp only [localFiniteBrauerInv_mul, localInfiniteBrauerInv_mul, Finset.sum_add_distrib]
    rw [hext₁, hext₂]
    calc
      (∑ v ∈ S₁, localFiniteBrauerInv P α v + ∑ v ∈ S₂, localFiniteBrauerInv P β v) +
          (∑ x, localInfiniteBrauerInv P α x + ∑ x, localInfiniteBrauerInv P β x) =
          (∑ v ∈ S₁, localFiniteBrauerInv P α v + ∑ x, localInfiniteBrauerInv P α x) +
            (∑ v ∈ S₂, localFiniteBrauerInv P β v + ∑ x, localInfiniteBrauerInv P β x) := by
        abel
      _ = 0 := by rw [hsum₁, hsum₂, add_zero]

/-- Closure of `IsBrauerManinOrthogonal P` under inversion in `AzumayaBrauerGroup Γ(X, ⊤)`. -/
theorem IsBrauerManinOrthogonal.inv {P : a.LocalPointFamily} {α : AzumayaBrauerGroup Γ(X, ⊤)}
    (hα : IsBrauerManinOrthogonal P α) :
    IsBrauerManinOrthogonal P α⁻¹ := by
  obtain ⟨S, hS, hsum⟩ := isBrauerManinOrthogonal_iff_exists_finset.mp hα
  refine isBrauerManinOrthogonal_iff_exists_finset.mpr ⟨S, fun v hv ↦ ?_, ?_⟩
  · rw [localFiniteBrauerInv_inv, hS v hv, neg_zero]
  · simp only [localFiniteBrauerInv_inv, localInfiniteBrauerInv_inv, Finset.sum_neg_distrib,
      ← neg_add, hsum, neg_zero]

/-- For any everywhere-local point family `P`, the classes Brauer–Manin orthogonal to `P` form a
subgroup of `AzumayaBrauerGroup Γ(X, ⊤)`. -/
def orthogonalBrauerSubgroup (P : a.LocalPointFamily) : Subgroup (AzumayaBrauerGroup Γ(X, ⊤)) where
  carrier := {α | IsBrauerManinOrthogonal P α}
  one_mem' := isBrauerManinOrthogonal_one P
  mul_mem' hα hβ := hα.mul hβ
  inv_mem' hα := hα.inv

/-- Membership characterization for `orthogonalBrauerSubgroup`. -/
@[simp, grind =] theorem mem_orthogonalBrauerSubgroup_iff {P : a.LocalPointFamily}
    {α : AzumayaBrauerGroup Γ(X, ⊤)} :
    α ∈ orthogonalBrauerSubgroup P ↔ IsBrauerManinOrthogonal P α := Iff.rfl

/-- Every constant Brauer class `a.constBrauerHom α₀` from `Br_Az(K)` is Brauer–Manin orthogonal to
every local point family `P ∈ X(𝔸_K)_loc` (constant classes never obstruct local points). -/
theorem constBrauerHom_mem_orthogonalBrauerSubgroup (P : a.LocalPointFamily)
    (α₀ : AzumayaBrauerGroup K) :
    a.constBrauerHom α₀ ∈ orthogonalBrauerSubgroup P := by
  let x₀ : BrauerGroup.{0, 0} K := AzumayaBrauerGroup.equivBrauerGroup K α₀
  have hfin_eq (v : HeightOneSpectrum (𝓞 K)) :
      localFiniteBrauerInv P (a.constBrauerHom α₀) v =
        TauCeti.BrauerGroup.finiteInvAt K v (Additive.ofMul x₀) := by
    rw [localFiniteBrauerInv_def, RationalPoint.brauerEval_constBrauerHom,
      ← AzumayaBrauerGroup.baseChange_equivBrauerGroup K (v.adicCompletion K) α₀,
      TauCeti.BrauerGroup.finiteInvAt_ofMul_eq_localInv_baseChange]
  have hinf_eq (w : InfinitePlace K) :
      localInfiniteBrauerInv P (a.constBrauerHom α₀) w =
        TauCeti.BrauerGroup.infiniteInvAt K w (Additive.ofMul x₀) := by
    rw [localInfiniteBrauerInv_def, RationalPoint.brauerEval_constBrauerHom,
      ← AzumayaBrauerGroup.baseChange_equivBrauerGroup K w.Completion α₀,
      TauCeti.BrauerGroup.infiniteInvAt_ofMul_eq_archimedeanInv_baseChange]
  let S := TauCeti.ClassFieldTheory.brauerSupport K
    (TauCeti.ClassFieldTheory.brauerGroupEquivBr K (Additive.ofMul x₀))
  refine isBrauerManinOrthogonal_iff_exists_finset.mpr ⟨S, fun v hv ↦ ?_, ?_⟩
  · rw [hfin_eq, TauCeti.BrauerGroup.finiteInvAt_apply]
    exact TauCeti.ClassFieldTheory.finiteInvAt_eq_zero_of_notMem_brauerSupport K hv
  · simp_rw [hfin_eq, hinf_eq]
    exact TauCeti.BrauerGroup.sum_finiteInvAt_add_sum_infiniteInvAt_eq_zero K x₀ Finset.Subset.rfl

/-- The **Brauer–Manin subset** `X(𝔸_K)^B` cut out inside `X(𝔸_K)_loc` by a set `B` of global
Azumaya–Brauer classes. -/
def brauerManinSetOf (a : X ⟶ Spec (.of K)) (B : Set (AzumayaBrauerGroup Γ(X, ⊤))) :
    Set a.LocalPointFamily :=
  {P | ∀ α ∈ B, IsBrauerManinOrthogonal P α}

/-- Definitional formula for `Scheme.Hom.brauerManinSetOf`. -/
theorem brauerManinSetOf_def (a : X ⟶ Spec (.of K)) (B : Set (AzumayaBrauerGroup Γ(X, ⊤))) :
    a.brauerManinSetOf B = {P | ∀ α ∈ B, IsBrauerManinOrthogonal P α} := (rfl)

/-- Membership characterization for `Scheme.Hom.brauerManinSetOf`. -/
@[simp, grind =]
theorem mem_brauerManinSetOf_iff {B : Set (AzumayaBrauerGroup Γ(X, ⊤))} {P : a.LocalPointFamily} :
    P ∈ a.brauerManinSetOf B ↔ ∀ α ∈ B, IsBrauerManinOrthogonal P α := Iff.rfl

/-- The full global Azumaya **Brauer–Manin subset** `X(𝔸_K)^{Br_Az}`. -/
def brauerManinSet (a : X ⟶ Spec (.of K)) : Set a.LocalPointFamily :=
  a.brauerManinSetOf Set.univ

/-- Definitional formula for `Scheme.Hom.brauerManinSet`. -/
theorem brauerManinSet_def (a : X ⟶ Spec (.of K)) :
    a.brauerManinSet = a.brauerManinSetOf Set.univ := (rfl)

/-- Membership characterization for `Scheme.Hom.brauerManinSet`. -/
@[simp, grind =] theorem mem_brauerManinSet_iff {P : a.LocalPointFamily} :
    P ∈ a.brauerManinSet ↔ ∀ α : AzumayaBrauerGroup Γ(X, ⊤), IsBrauerManinOrthogonal P α := by
  simp [brauerManinSet_def]

/-- Antitone monotonicity of `brauerManinSetOf`: larger sets of Brauer classes cut out smaller
subsets of local points. -/
theorem brauerManinSetOf_anti {B₁ B₂ : Set (AzumayaBrauerGroup Γ(X, ⊤))} (h : B₁ ⊆ B₂) :
    a.brauerManinSetOf B₂ ⊆ a.brauerManinSetOf B₁ :=
  fun _ hP α hα ↦ hP α (h hα)

/-- Subgroup invariance: replacing `B` by `Subgroup.closure B` leaves `brauerManinSetOf`
unchanged. -/
@[simp] theorem brauerManinSetOf_closure (B : Set (AzumayaBrauerGroup Γ(X, ⊤))) :
    a.brauerManinSetOf (Subgroup.closure B : Set (AzumayaBrauerGroup Γ(X, ⊤))) =
      a.brauerManinSetOf B := by
  refine Set.Subset.antisymm (a.brauerManinSetOf_anti Subgroup.subset_closure) fun P hP α hα ↦ ?_
  have hle : Subgroup.closure B ≤ orthogonalBrauerSubgroup P :=
    (Subgroup.closure_le (orthogonalBrauerSubgroup P)).mpr hP
  exact hle hα

/-- **Manin's global reciprocity theorem**: for every global `K`-rational point `x ∈ X(K)`, its
diagonal family `Δ_X(x)` belongs to the full Brauer–Manin subset `X(𝔸_K)^{Br_Az}`. -/
theorem diagonalLocalPoint_mem_brauerManinSet (x : a.RationalPoint K) :
    a.diagonalLocalPoint x ∈ a.brauerManinSet := by
  rw [mem_brauerManinSet_iff]
  intro α
  let Ax : BrauerGroup.{0, 0} K := x.brauerEval α
  have hfin_eq (v : HeightOneSpectrum (𝓞 K)) :
      localFiniteBrauerInv (a.diagonalLocalPoint x) α v =
        TauCeti.BrauerGroup.finiteInvAt K v (Additive.ofMul Ax) := by
    rw [localFiniteBrauerInv_def, diagonalLocalPoint_fst]
    have hbc := x.brauerEval_extendScalars_ofId (M := v.adicCompletion K) α
    have hpt : (x.extendScalars (Algebra.ofId K (v.adicCompletion K))).brauerEval α =
        TauCeti.BrauerGroup.baseChange K (v.adicCompletion K) Ax := hbc
    rw [hpt, TauCeti.BrauerGroup.finiteInvAt_ofMul_eq_localInv_baseChange]
  have hinf_eq (w : InfinitePlace K) :
      localInfiniteBrauerInv (a.diagonalLocalPoint x) α w =
        TauCeti.BrauerGroup.infiniteInvAt K w (Additive.ofMul Ax) := by
    rw [localInfiniteBrauerInv_def, diagonalLocalPoint_snd]
    have hbc := x.brauerEval_extendScalars_ofId (M := w.Completion) α
    have hpt : (x.extendScalars (Algebra.ofId K w.Completion)).brauerEval α =
        TauCeti.BrauerGroup.baseChange K w.Completion Ax := hbc
    rw [hpt, TauCeti.BrauerGroup.infiniteInvAt_ofMul_eq_archimedeanInv_baseChange]
  let S := TauCeti.ClassFieldTheory.brauerSupport K
    (TauCeti.ClassFieldTheory.brauerGroupEquivBr K (Additive.ofMul Ax))
  refine isBrauerManinOrthogonal_iff_exists_finset.mpr ⟨S, fun v hv ↦ ?_, ?_⟩
  · rw [hfin_eq, TauCeti.BrauerGroup.finiteInvAt_apply]
    exact TauCeti.ClassFieldTheory.finiteInvAt_eq_zero_of_notMem_brauerSupport K hv
  · simp_rw [hfin_eq, hinf_eq]
    exact TauCeti.BrauerGroup.sum_finiteInvAt_add_sum_infiniteInvAt_eq_zero K Ax Finset.Subset.rfl

/-- Inclusion of the diagonal image `Δ_X(X(K))` into `X(𝔸_K)^{Br_Az}`. -/
theorem range_diagonalLocalPoint_subset_brauerManinSet :
    Set.range a.diagonalLocalPoint ⊆ a.brauerManinSet := by
  rintro _ ⟨x, rfl⟩
  exact diagonalLocalPoint_mem_brauerManinSet x

/-- Inclusion of `Δ_X(X(K))` into `X(𝔸_K)^B` for any subset `B` of Azumaya–Brauer classes. -/
theorem range_diagonalLocalPoint_subset_brauerManinSetOf (B : Set (AzumayaBrauerGroup Γ(X, ⊤))) :
    Set.range a.diagonalLocalPoint ⊆ a.brauerManinSetOf B :=
  range_diagonalLocalPoint_subset_brauerManinSet.trans
    (a.brauerManinSetOf_anti (Set.subset_univ B))

/-- **Functoriality of Brauer–Manin sets**: `LocalPointFamily.map` carries `X(𝔸_K)^{Br_Az}` into
`Y(𝔸_K)^{Br_Az}`. -/
theorem LocalPointFamily.map_mem_brauerManinSet {f : X ⟶ Y} (hf : f ≫ b = a)
    {P : a.LocalPointFamily} (hP : P ∈ a.brauerManinSet) :
    P.map hf ∈ b.brauerManinSet := by
  rw [mem_brauerManinSet_iff] at hP ⊢
  intro β
  have hfin (v : HeightOneSpectrum (𝓞 K)) :
      localFiniteBrauerInv (P.map hf) β v =
        localFiniteBrauerInv P (AzumayaBrauerGroup.pullbackHom f β) v := by
    rw [localFiniteBrauerInv_def, localFiniteBrauerInv_def, map_fst,
      ← RationalPoint.brauerEval_pullbackHom hf]
  have hinf (w : InfinitePlace K) :
      localInfiniteBrauerInv (P.map hf) β w =
        localInfiniteBrauerInv P (AzumayaBrauerGroup.pullbackHom f β) w := by
    rw [localInfiniteBrauerInv_def, localInfiniteBrauerInv_def, map_snd,
      ← RationalPoint.brauerEval_pullbackHom hf]
  obtain ⟨S, hS, hsum⟩ :=
    isBrauerManinOrthogonal_iff_exists_finset.mp (hP (AzumayaBrauerGroup.pullbackHom f β))
  refine isBrauerManinOrthogonal_iff_exists_finset.mpr ⟨S, fun v hv ↦ ?_, ?_⟩
  · rw [hfin, hS v hv]
  · simp_rw [hfin, hinf]
    exact hsum

/-- **Brauer–Manin obstruction to rational points**: if `X(𝔸_K)^B = ∅` for some subset `B` of
global Azumaya–Brauer classes, then `X(K)` is empty (`IsEmpty (a.RationalPoint K)`). -/
theorem isEmpty_rationalPoint_of_brauerManinSetOf_eq_empty
    {B : Set (AzumayaBrauerGroup Γ(X, ⊤))} (hempty : a.brauerManinSetOf B = ∅) :
    IsEmpty (a.RationalPoint K) :=
  ⟨fun x ↦ by
    have hmem : a.diagonalLocalPoint x ∈ a.brauerManinSetOf B :=
      range_diagonalLocalPoint_subset_brauerManinSetOf B ⟨x, rfl⟩
    rw [hempty] at hmem
    exact hmem⟩
end NumberFieldBrauerManin
end AlgebraicGeometry.Scheme.Hom

/-! ### Quaternion Azumaya algebras over commutative rings and separation on `𝔾_{m, ℚ}` -/

section QuaternionAzumaya
namespace QuaternionAlgebra
variable {R : Type u} [CommRing R] (a b : Rˣ)

private def stdQuatBasis : Fin 4 → ℍ[R,(a : R),(b : R)]
  | 0 => 1 | 1 => ⟨0, 1, 0, 0⟩ | 2 => ⟨0, 0, 1, 0⟩ | 3 => ⟨0, 0, 0, 1⟩

private def dualQuatBasis : Fin 4 → ℍ[R,(a : R),(b : R)]
  | 0 => 1
  | 1 => ((a⁻¹ : Rˣ) : R) • ⟨0, 1, 0, 0⟩
  | 2 => ((b⁻¹ : Rˣ) : R) • ⟨0, 0, 1, 0⟩
  | 3 => (-((a⁻¹ : Rˣ) * (b⁻¹ : Rˣ) : Rˣ) : R) • ⟨0, 0, 0, 1⟩

private lemma sum_dualQuatBasis_re_smul (y : ℍ[R,(a : R),(b : R)]) :
    ∑ α : Fin 4, ((y * dualQuatBasis a b α).re : R) • stdQuatBasis a b α = y := by
  have ha : ((a⁻¹ : Rˣ) : R) * (a : R) = 1 := a.inv_mul
  have hb : ((b⁻¹ : Rˣ) : R) * (b : R) = 1 := b.inv_mul
  have hab : ((a⁻¹ : Rˣ) : R) * ((b⁻¹ : Rˣ) : R) * ((a : R) * (b : R)) = 1 := by
    linear_combination ((b⁻¹ : Rˣ) : R) * (b : R) * ha + hb
  rw [Fin.sum_univ_four]
  ext
  · simp [stdQuatBasis, dualQuatBasis]
  · simp [stdQuatBasis, dualQuatBasis]; linear_combination y.imI * ha
  · simp [stdQuatBasis, dualQuatBasis]; linear_combination y.imJ * hb
  · simp [stdQuatBasis, dualQuatBasis]; linear_combination y.imK * hab

section InvertibleTwo
variable [Invertible (2 : R)]

private lemma sum_stdQuatBasis_mul_dualQuatBasis (x : ℍ[R,(a : R),(b : R)]) :
    (⅟(2 : R) * ⅟(2 : R)) • ∑ γ : Fin 4, stdQuatBasis a b γ * x * dualQuatBasis a b γ =
      algebraMap R ℍ[R,(a : R),(b : R)] x.re := by
  have ha : ((a⁻¹ : Rˣ) : R) * (a : R) = 1 := a.inv_mul
  have hb : ((b⁻¹ : Rˣ) : R) * (b : R) = 1 := b.inv_mul
  have hab : ((a⁻¹ : Rˣ) : R) * ((b⁻¹ : Rˣ) : R) * ((a : R) * (b : R)) = 1 := by
    linear_combination ((b⁻¹ : Rˣ) : R) * (b : R) * ha + hb
  have h4 : ⅟(2 : R) * ⅟(2 : R) * 4 = 1 := by
    have h2 : ⅟(2 : R) * 2 = 1 := invOf_mul_self (2 : R)
    linear_combination (⅟(2 : R) * 2 + 1) * h2
  rw [Fin.sum_univ_four, QuaternionAlgebra.algebraMap_eq]
  ext
  · simp [stdQuatBasis, dualQuatBasis]
    linear_combination (⅟(2 : R) * ⅟(2 : R) * x.re) * (ha + hb + hab) + x.re * h4
  · simp [stdQuatBasis, dualQuatBasis]
    linear_combination (⅟(2 : R) * ⅟(2 : R) * x.imI * (1 - (b : R) * ((b⁻¹ : Rˣ) : R))) * ha -
      (2 * ⅟(2 : R) * ⅟(2 : R) * x.imI) * hb
  · simp [stdQuatBasis, dualQuatBasis]
    linear_combination -(⅟(2 : R) * ⅟(2 : R) * x.imJ * (1 + (b : R) * ((b⁻¹ : Rˣ) : R))) * ha
  · simp [stdQuatBasis, dualQuatBasis]
    linear_combination -(⅟(2 : R) * ⅟(2 : R) * x.imK * (1 - (b : R) * ((b⁻¹ : Rˣ) : R))) * ha

private def mulLeftRightRightInv (f : Module.End R ℍ[R,(a : R),(b : R)]) :
    ℍ[R,(a : R),(b : R)] ⊗[R] (ℍ[R,(a : R),(b : R)])ᵐᵒᵖ :=
  (⅟(2 : R) * ⅟(2 : R)) •
    ∑ α : Fin 4, ∑ γ : Fin 4,
      (f (stdQuatBasis a b α) * stdQuatBasis a b γ) ⊗ₜ[R]
        MulOpposite.op (dualQuatBasis a b α * dualQuatBasis a b γ)

private lemma mulLeftRight_surjective :
    Function.Surjective (AlgHom.mulLeftRight R ℍ[R,(a : R),(b : R)]) := by
  intro f
  refine ⟨mulLeftRightRightInv a b f, LinearMap.ext fun x ↦ ?_⟩
  simp only [mulLeftRightRightInv, map_smul, map_sum, AlgHom.mulLeftRight_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, MulOpposite.unop_op]
  rw [Finset.smul_sum]
  have hterm (α : Fin 4) :
      (⅟(2 : R) * ⅟(2 : R)) • ∑ γ : Fin 4,
        (f (stdQuatBasis a b α) * stdQuatBasis a b γ) * x *
          (dualQuatBasis a b α * dualQuatBasis a b γ) =
        ((x * dualQuatBasis a b α).re : R) • f (stdQuatBasis a b α) := by
    have hassoc (γ : Fin 4) :
        (f (stdQuatBasis a b α) * stdQuatBasis a b γ) * x *
          (dualQuatBasis a b α * dualQuatBasis a b γ) =
        f (stdQuatBasis a b α) *
          (stdQuatBasis a b γ * (x * dualQuatBasis a b α) * dualQuatBasis a b γ) := by
      simp only [mul_assoc]
    simp_rw [hassoc, ← Finset.mul_sum, ← mul_smul_comm, sum_stdQuatBasis_mul_dualQuatBasis]
    rw [← Algebra.commutes, Algebra.smul_def]
  simp_rw [hterm, ← map_smul, ← map_sum, sum_dualQuatBasis_re_smul]

/-- Over any commutative ring `R` in which `2` is invertible, the quaternion algebra `ℍ[R, a, b]`
with unit parameters `a, b : Rˣ` is an Azumaya `R`-algebra (`IsAzumaya R ℍ[R, a, b]`). -/
theorem isAzumaya_of_units : IsAzumaya R ℍ[R,(a : R),(b : R)] := by
  let bQ := QuaternionAlgebra.basisOneIJK (a : R) 0 (b : R)
  let _ : Module.Finite R ℍ[R,(a : R),(b : R)] := Module.Finite.of_basis bQ
  let _ : Module.Projective R ℍ[R,(a : R),(b : R)] := Module.Projective.of_basis bQ
  let _ : FaithfulSMul R ℍ[R,(a : R),(b : R)] :=
    ⟨fun {r₁ r₂} hr ↦ by simpa using congrArg QuaternionAlgebra.re (hr 1)⟩
  let bOp : Module.Basis (Fin 4) R (ℍ[R,(a : R),(b : R)])ᵐᵒᵖ :=
    bQ.map (MulOpposite.opLinearEquiv R)
  let bTens : Module.Basis (Fin 4 × Fin 4) R
      (ℍ[R,(a : R),(b : R)] ⊗[R] (ℍ[R,(a : R),(b : R)])ᵐᵒᵖ) :=
    bQ.tensorProduct bOp
  let _ : Module.Finite R (ℍ[R,(a : R),(b : R)] ⊗[R] (ℍ[R,(a : R),(b : R)])ᵐᵒᵖ) :=
    Module.Finite.of_basis bTens
  let eUncurry : Matrix (Fin 4) (Fin 4) R ≃ₗ[R] (Fin 4 × Fin 4 → R) :=
    { toFun M p := M p.1 p.2, invFun g i j := g (i, j)
      left_inv _ := rfl, right_inv _ := rfl, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let eMat : Module.End R ℍ[R,(a : R),(b : R)] ≃ₗ[R] (Fin 4 × Fin 4 → R) :=
    (LinearMap.toMatrix bQ bQ).trans eUncurry
  let eRank : (ℍ[R,(a : R),(b : R)] ⊗[R] (ℍ[R,(a : R),(b : R)])ᵐᵒᵖ) ≃ₗ[R]
      Module.End R ℍ[R,(a : R),(b : R)] :=
    bTens.equiv (Module.Basis.ofEquivFun eMat) (Equiv.refl (Fin 4 × Fin 4))
  let φ : Module.End R (ℍ[R,(a : R),(b : R)] ⊗[R] (ℍ[R,(a : R),(b : R)])ᵐᵒᵖ) :=
    eRank.symm.toLinearMap.comp (AlgHom.mulLeftRight R ℍ[R,(a : R),(b : R)]).toLinearMap
  have hsurj : Function.Surjective φ :=
    eRank.symm.surjective.comp (mulLeftRight_surjective a b)
  have hinj : Function.Injective φ :=
    OrzechProperty.injective_of_surjective_endomorphism φ hsurj
  have hbij : Function.Bijective
      (eRank.symm.toEquiv ∘ AlgHom.mulLeftRight R ℍ[R,(a : R),(b : R)]) := ⟨hinj, hsurj⟩
  exact { bij := (Equiv.comp_bijective _ eRank.symm.toEquiv).mp hbij }
end InvertibleTwo
end QuaternionAlgebra

/-- Bundled quaternion Azumaya algebra `ℍ[R, a, b]` over a commutative ring `R` with `2` invertible
and `a, b : Rˣ`. -/
def AzumayaAlg.quaternion {R : Type u} [CommRing R] [Invertible (2 : R)] (a b : Rˣ) :
    AzumayaAlg.{u, u} R :=
  let _ : IsAzumaya R ℍ[R,(a : R),(b : R)] := QuaternionAlgebra.isAzumaya_of_units a b
  AzumayaAlg.of R ℍ[R,(a : R),(b : R)]

/-- Underlying carrier of `AzumayaAlg.quaternion a b` is `ℍ[R, a, b]`. -/
theorem AzumayaAlg.coe_quaternion {R : Type u} [CommRing R] [Invertible (2 : R)] (a b : Rˣ) :
    (AzumayaAlg.quaternion a b : Type u) = ℍ[R,(a : R),(b : R)] := (rfl)

/-- Azumaya–Brauer class `[(a, b)_R]_Az ∈ AzumayaBrauerGroup R` of a quaternion algebra over a
commutative ring `R` with `2` invertible. -/
def AzumayaBrauerGroup.quaternionClass {R : Type u} [CommRing R] [Invertible (2 : R)] (a b : Rˣ) :
    AzumayaBrauerGroup R :=
  AzumayaBrauerGroup.mk (AzumayaAlg.quaternion a b)

/-- Definitional formula for `AzumayaBrauerGroup.quaternionClass`. -/
theorem AzumayaBrauerGroup.quaternionClass_def {R : Type u} [CommRing R] [Invertible (2 : R)]
    (a b : Rˣ) :
    AzumayaBrauerGroup.quaternionClass a b = AzumayaBrauerGroup.mk (AzumayaAlg.quaternion a b) :=
  (rfl)

/-- Base change along `φ : R →+* S` carries `AzumayaBrauerGroup.quaternionClass a b` to the
quaternion class with mapped unit parameters. -/
@[simp] theorem AzumayaBrauerGroup.baseChangeOfRingHom_quaternionClass {R S : Type u} [CommRing R]
    [CommRing S] [Invertible (2 : R)] [Invertible (2 : S)] (φ : R →+* S) (a b : Rˣ) :
    AzumayaBrauerGroup.baseChangeOfRingHom φ (AzumayaBrauerGroup.quaternionClass a b) =
      AzumayaBrauerGroup.quaternionClass (Units.map φ.toMonoidHom a)
        (Units.map φ.toMonoidHom b) := by
  let _ : Algebra R S := φ.toAlgebra
  rw [AzumayaBrauerGroup.baseChangeOfRingHom_def, AzumayaBrauerGroup.quaternionClass_def,
    AzumayaBrauerGroup.quaternionClass_def, AzumayaBrauerGroup.baseChange_mk]
  exact AzumayaBrauerGroup.mk_eq_mk_of_algEquiv
    (A := (AzumayaAlg.quaternion a b).baseChange S)
    (B := AzumayaAlg.quaternion (Units.map φ.toMonoidHom a) (Units.map φ.toMonoidHom b))
    (TauCeti.QuaternionAlgebra.baseChangeTwoParams R S (a : R) (b : R))

/-- Over a field `L` with `2` invertible, `AzumayaBrauerGroup.equivBrauerGroup L` identifies
`AzumayaBrauerGroup.quaternionClass a b` with `TauCeti.BrauerGroup.quaternionClass a b`. -/
@[simp] theorem AzumayaBrauerGroup.equivBrauerGroup_quaternionClass {L : Type u} [Field L]
    [Invertible (2 : L)] (a b : Lˣ) :
    AzumayaBrauerGroup.equivBrauerGroup L (AzumayaBrauerGroup.quaternionClass a b) =
      TauCeti.BrauerGroup.quaternionClass a b := by
  rw [AzumayaBrauerGroup.quaternionClass_def, AzumayaBrauerGroup.equivBrauerGroup_mk,
    TauCeti.BrauerGroup.quaternionClass_def]
  exact TauCeti.BrauerGroup.mk_eq_mk_of_algEquiv (AlgEquiv.refl (A₁ := ℍ[L,(a : L),(b : L)]))
end QuaternionAzumaya

/-! ### Explicit Brauer–Manin separation witness on `𝔾_{m, ℚ} = Spec ℚ[T; T⁻¹]` -/

namespace AlgebraicGeometry
open Scheme.Hom

/-- Structure morphism `𝔾_{m, ℚ} = Spec (.of ℚ[T; T⁻¹]) ⟶ Spec (.of ℚ)`. -/
@[expose] def ratGmHom : Spec (.of ℚ[T;T⁻¹]) ⟶ Spec (.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[T;T⁻¹]))

/-- Definitional formula for `AlgebraicGeometry.ratGmHom`. -/
theorem ratGmHom_def : ratGmHom = Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[T;T⁻¹])) := (rfl)

/-- Canonical bijection between `L`-rational points of `𝔾_{m, ℚ}` over `Spec ℚ` and units `Lˣ`,
with explicit `instAlg : Algebra ℚ L` so completions with non-default `ℚ`-algebra instances unify
definitionally. -/
def ratGmPointEquivUnits (L : Type) [Field L] (instAlg : Algebra ℚ L) :
    @RationalPoint ℚ _ _ ratGmHom L _ instAlg ≃ Lˣ :=
  let _ : Algebra ℚ L := instAlg
  (@rationalPointSpecEquivAlgHom ℚ _ ℚ[T;T⁻¹] L _ _ _ instAlg).trans
    (@TauCeti.laurentEvalEquiv ℚ _ L _ instAlg).symm

/-- Construct an `L`-rational point of `𝔾_{m, ℚ}` from a unit `u : Lˣ` for any `Algebra ℚ L`. -/
def ratGmPointOfUnit {L : Type} [Field L] (instAlg : Algebra ℚ L) (u : Lˣ) :
    @RationalPoint ℚ _ _ ratGmHom L _ instAlg :=
  (@rationalPointSpecEquivAlgHom ℚ _ ℚ[T;T⁻¹] L _ _ _ instAlg).symm
    (@TauCeti.laurentEval ℚ _ L _ instAlg u)

/-- Definitional formula for `AlgebraicGeometry.ratGmPointOfUnit`. -/
theorem ratGmPointOfUnit_def {L : Type} [Field L] (instAlg : Algebra ℚ L) (u : Lˣ) :
    ratGmPointOfUnit instAlg u =
      (@rationalPointSpecEquivAlgHom ℚ _ ℚ[T;T⁻¹] L _ _ _ instAlg).symm
        (@TauCeti.laurentEval ℚ _ L _ instAlg u) := (rfl)

/-- `ratGmHom.RationalPoint ℚ` is `[Nontrivial]`, witnessed by `1, -1 ∈ ℚˣ`. -/
instance instNontrivialRatGmRationalPoint : Nontrivial (ratGmHom.RationalPoint ℚ) :=
  have : Nontrivial ℚˣ := ⟨⟨1, -1, fun h ↦ by have := congrArg Units.val h; norm_num at this⟩⟩
  (ratGmPointEquivUnits ℚ (Algebra.id ℚ)).symm.injective.nontrivial

/-- Invertibility of `2` in `ℚ[T; T⁻¹]`, witnessed by the constant Laurent polynomial `2⁻¹`. -/
@[instance_reducible]
def invertibleTwoLaurentRat : Invertible (2 : ℚ[T;T⁻¹]) where
  invOf := LaurentPolynomial.C (2⁻¹ : ℚ)
  invOf_mul_self := by
    have h2 : (2 : ℚ[T;T⁻¹]) = LaurentPolynomial.C (2 : ℚ) := (map_ofNat _ 2).symm
    rw [h2, ← map_mul]; norm_num
  mul_invOf_self := by
    have h2 : (2 : ℚ[T;T⁻¹]) = LaurentPolynomial.C (2 : ℚ) := (map_ofNat _ 2).symm
    rw [h2, ← map_mul]; norm_num

/-- Global Azumaya–Brauer quaternion class `[(-1, T)_{ℚ[T; T⁻¹]}]_Az` on `𝔾_{m, ℚ}`. -/
def ratGmQuatClass : AzumayaBrauerGroup Γ(Spec (.of ℚ[T;T⁻¹]), ⊤) :=
  let _ : Invertible (2 : ℚ[T;T⁻¹]) := invertibleTwoLaurentRat
  AzumayaBrauerGroup.baseChangeOfRingHom (Scheme.ΓSpecIso (.of ℚ[T;T⁻¹])).inv.hom
    (AzumayaBrauerGroup.quaternionClass (-1 : ℚ[T;T⁻¹]ˣ) (LaurentPolynomial.genericUnit ℚ))

/-- Definitional formula for `AlgebraicGeometry.ratGmQuatClass`. -/
theorem ratGmQuatClass_def : ratGmQuatClass =
      let _ : Invertible (2 : ℚ[T;T⁻¹]) := invertibleTwoLaurentRat
      AzumayaBrauerGroup.baseChangeOfRingHom (Scheme.ΓSpecIso (.of ℚ[T;T⁻¹])).inv.hom
        (AzumayaBrauerGroup.quaternionClass (-1 : ℚ[T;T⁻¹]ˣ)
          (LaurentPolynomial.genericUnit ℚ)) := (rfl)

/-- **Evaluation of `[(-1, T)]_Az` on `𝔾_{m, ℚ}(L)`**: at the point corresponding to `u : Lˣ` over
any characteristic-zero field `L`, `brauerEval` evaluates `ratGmQuatClass` to `[(-1, u)_L]`. -/
@[simp] theorem brauerEval_ratGmQuatClass {L : Type} [Field L] [CharZero L] (instAlg : Algebra ℚ L)
    (u : Lˣ) :
    let _ : Invertible (2 : L) := invertibleOfNonzero (two_ne_zero : (2 : L) ≠ 0)
    (@RationalPoint.brauerEval ℚ _ _ ratGmHom L _ instAlg
      (ratGmPointOfUnit instAlg u) ratGmQuatClass) =
      TauCeti.BrauerGroup.quaternionClass (-1 : Lˣ) u := by
  let _ : Algebra ℚ L := instAlg
  let _ : Invertible (2 : ℚ[T;T⁻¹]) := invertibleTwoLaurentRat
  let _ : Invertible (2 : L) := invertibleOfNonzero (two_ne_zero : (2 : L) ≠ 0)
  rw [ratGmQuatClass_def, RationalPoint.brauerEval_def, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, AzumayaBrauerGroup.baseChangeOfRingHom_apply_comp]
  let pt : (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[T;T⁻¹]))).RationalPoint L :=
    (@rationalPointSpecEquivAlgHom ℚ _ ℚ[T;T⁻¹] L _ _ _ instAlg).symm
      (@TauCeti.laurentEval ℚ _ L _ instAlg u)
  have hev : (@RationalPoint.evalGlobalRingHom ℚ _ _ ratGmHom L _ instAlg
      (ratGmPointOfUnit instAlg u)).comp (Scheme.ΓSpecIso (.of ℚ[T;T⁻¹])).inv.hom =
      (@TauCeti.laurentEval ℚ _ L _ instAlg u).toRingHom := by
    change (@RationalPoint.evalGlobalRingHom ℚ _ _
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[T;T⁻¹]))) L _ instAlg pt).comp
      (Scheme.ΓSpecIso (.of ℚ[T;T⁻¹])).inv.hom = (@TauCeti.laurentEval ℚ _ L _ instAlg u).toRingHom
    rw [@RationalPoint.evalGlobalRingHom_comp_ΓSpecIso_inv ℚ _ L _ instAlg ℚ[T;T⁻¹] _ _ pt,
      Equiv.apply_symm_apply]
  rw [hev, AzumayaBrauerGroup.baseChangeOfRingHom_quaternionClass,
    AzumayaBrauerGroup.equivBrauerGroup_quaternionClass]
  have hu1 : Units.map (@TauCeti.laurentEval ℚ _ L _ instAlg u).toRingHom.toMonoidHom
      (-1 : ℚ[T;T⁻¹]ˣ) = (-1 : Lˣ) := by ext; simp
  have hu2 : Units.map (@TauCeti.laurentEval ℚ _ L _ instAlg u).toRingHom.toMonoidHom
      (LaurentPolynomial.genericUnit ℚ) = u := by ext; simp
  rw [hu1, hu2]

/-- **Positive Brauer–Manin witness on `𝔾_{m, ℚ}`**: the diagonal image of `1 ∈ 𝔾_{m, ℚ}(ℚ)` lies
in the full Brauer–Manin subset `𝔾_{m, ℚ}(𝔸_ℚ)^{Br_Az}`. -/
theorem diagonalLocalPoint_ratGmOne_mem_brauerManinSet :
    ratGmHom.diagonalLocalPoint (ratGmPointOfUnit (Algebra.id ℚ) (1 : ℚˣ)) ∈
      ratGmHom.brauerManinSet :=
  diagonalLocalPoint_mem_brauerManinSet (ratGmPointOfUnit (Algebra.id ℚ) (1 : ℚˣ))

/-- Twisted everywhere-local point family on `𝔾_{m, ℚ}` taking `u_v = 1` at every finite prime `v`
of `ℚ` and `u_w = -1` at every archimedean place `w` of `ℚ`. -/
def ratGmTwistedLocalPoint : ratGmHom.LocalPointFamily :=
  (fun v : HeightOneSpectrum (𝓞 ℚ) ↦
    ratGmPointOfUnit (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v)
      (1 : (v.adicCompletion ℚ)ˣ),
   fun w : InfinitePlace ℚ ↦ ratGmPointOfUnit inferInstance (-1 : (w.Completion)ˣ))

/-- Definitional formula for `AlgebraicGeometry.ratGmTwistedLocalPoint`. -/
theorem ratGmTwistedLocalPoint_def : ratGmTwistedLocalPoint =
      (fun v : HeightOneSpectrum (𝓞 ℚ) ↦
        ratGmPointOfUnit (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v)
          (1 : (v.adicCompletion ℚ)ˣ),
       fun w : InfinitePlace ℚ ↦ ratGmPointOfUnit inferInstance (-1 : (w.Completion)ˣ)) := (rfl)

/-- **Negative Brauer–Manin separation witness on `𝔾_{m, ℚ}`**: `ratGmTwistedLocalPoint` violates
Brauer–Manin orthogonality against `ratGmQuatClass` (total Hasse invariant `1/2 ≠ 0` in `ℚ/ℤ`). -/
theorem ratGmTwistedLocalPoint_notMem_brauerManinSetOf :
    ratGmTwistedLocalPoint ∉ ratGmHom.brauerManinSetOf {ratGmQuatClass} := by
  classical
  rw [mem_brauerManinSetOf_iff]
  intro hmem
  have horth := hmem ratGmQuatClass (Set.mem_singleton ratGmQuatClass)
  rw [isBrauerManinOrthogonal_iff] at horth
  have hfin_zero (v : HeightOneSpectrum (𝓞 ℚ)) :
      localFiniteBrauerInv ratGmTwistedLocalPoint ratGmQuatClass v = 0 := by
    let _ : CharZero (v.adicCompletion ℚ) :=
      (RingHom.charZero_iff (algebraMap ℚ (v.adicCompletion ℚ)).injective).mp inferInstance
    let _ : Invertible (2 : v.adicCompletion ℚ) :=
      invertibleOfNonzero (two_ne_zero : (2 : v.adicCompletion ℚ) ≠ 0)
    rw [localFiniteBrauerInv_def, ratGmTwistedLocalPoint_def, brauerEval_ratGmQuatClass,
      TauCeti.BrauerGroup.quaternionClass_one_right, ofMul_one, map_zero]
  have hfinsum : (∑ᶠ v, localFiniteBrauerInv ratGmTwistedLocalPoint ratGmQuatClass v) = 0 := by
    simp [hfin_zero]
  let w := Rat.infinitePlace
  have hinf_val : localInfiniteBrauerInv ratGmTwistedLocalPoint ratGmQuatClass w =
      ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
    let _ : CharZero w.Completion :=
      (RingHom.charZero_iff (algebraMap ℚ w.Completion).injective).mp inferInstance
    let _ : Invertible (2 : w.Completion) :=
      invertibleOfNonzero (two_ne_zero : (2 : w.Completion) ≠ 0)
    let e : w.Completion ≃+* ℝ := Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace
    let _ : Algebra w.Completion ℝ := e.toRingHom.toAlgebra
    let _ : Invertible (2 : ℝ) := invertibleOfNonzero (two_ne_zero : (2 : ℝ) ≠ 0)
    have hne : TauCeti.BrauerGroup.quaternionClass (-1 : (w.Completion)ˣ) (-1) ≠ 1 := by
      intro h1
      have hbc := congrArg (TauCeti.BrauerGroup.baseChange w.Completion ℝ) h1
      rw [map_one, TauCeti.BrauerGroup.baseChange_quaternionClass] at hbc
      have hu : Units.map (algebraMap w.Completion ℝ).toMonoidHom (-1 : (w.Completion)ˣ) =
          (-1 : ℝˣ) := by ext; simp
      rw [hu, TauCeti.BrauerGroup.quaternionClass_def] at hbc
      exact TauCeti.Quaternion.mk_ne_one hbc
    have hne_add : Additive.ofMul
        (TauCeti.BrauerGroup.quaternionClass (-1 : (w.Completion)ˣ) (-1)) ≠ 0 :=
      ofMul_eq_zero.not.mpr hne
    rw [localInfiniteBrauerInv_def, ratGmTwistedLocalPoint_def, brauerEval_ratGmQuatClass,
      TauCeti.BrauerGroup.archimedeanInv_apply_eq_ite]
    simp only [hne_add, ↓reduceIte]
  have hsum_inf : (∑ w' : InfinitePlace ℚ,
      localInfiniteBrauerInv ratGmTwistedLocalPoint ratGmQuatClass w') =
      ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
    rw [Fintype.sum_subsingleton _ w, hinf_val]
  have hhalf_zero : ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) = 0 := by
    have h := horth.2
    rwa [hfinsum, hsum_inf, zero_add] at h
  have hord := AddCircle.addOrderOf_period_div_of_ne_zero (1 : ℚ) (n := 2) two_pos
  norm_num at hord
  rw [hhalf_zero, addOrderOf_zero] at hord
  omega

/-- Direct negative witness for `IsBrauerManinOrthogonal`: `ratGmTwistedLocalPoint` is not
Brauer–Manin orthogonal to `ratGmQuatClass`. -/
theorem not_isBrauerManinOrthogonal_ratGmTwistedLocalPoint :
    ¬ IsBrauerManinOrthogonal ratGmTwistedLocalPoint ratGmQuatClass :=
  fun h ↦ ratGmTwistedLocalPoint_notMem_brauerManinSetOf fun _ hα ↦
    (Set.mem_singleton_iff.mp hα) ▸ h

/-- On `𝔾_{m, ℚ}`, the Brauer–Manin subset is a strict subset of the space of everywhere-local
points (`𝔾_{m, ℚ}(𝔸_ℚ)^{Br_Az} ≠ 𝔾_{m, ℚ}(𝔸_ℚ)_loc`). -/
theorem brauerManinSet_ratGmHom_ne_univ : ratGmHom.brauerManinSet ≠ Set.univ := by
  intro heq
  apply ratGmTwistedLocalPoint_notMem_brauerManinSetOf
  apply ratGmHom.brauerManinSetOf_anti (Set.subset_univ _)
  rw [← brauerManinSet_def, heq]
  exact Set.mem_univ _
end AlgebraicGeometry
