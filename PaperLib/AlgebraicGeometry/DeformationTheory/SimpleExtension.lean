module

public import PaperLib.AlgebraicGeometry.Derived.ObstructionTheory
public import PaperLib.AlgebraicGeometry.Derived.SimplicialCotangent
public import PaperLib.RepresentationTheory.Tilting.DerivedTilting
public import PaperLib.RingTheory.Smooth.Exal.CotangentClassification
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import TauCeti.RingTheory.Extension.SquareZero.Basic
public import TauCeti.RingTheory.Extension.SquareZero.Pullback

import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Simple Square-Zero Extensions, Curvilinear Extensions, and Shifted Projective Vanishing

This module develops the algebraic theory of simple square-zero extensions, curvilinear
extensions in characteristic zero, simple obstruction factorization through Kähler differentials,
and derived-category vanishing for shifted projective objects:

1. **Conormal differential and simple square-zero extensions**:
   `TauCeti.SquareZeroExtension.toAlgebraExtension`,
   `TauCeti.SquareZeroExtension.moduleEquivCotangent`,
   `TauCeti.SquareZeroExtension.conormalDifferential`,
   `TauCeti.SquareZeroExtension.IsSimpleExtension`,
   `TauCeti.SquareZeroExtension.isSimpleExtension_iff_shortExact_conormal`, and
   `TauCeti.SquareZeroExtension.simpleObstruction_factors_through_kaehler`.
2. **Curvilinear extensions in characteristic zero and characteristic-`2` sharpness**:
   `Algebra.TruncatedPoly`, `Algebra.curvilinearExtension`,
   `Algebra.isSimpleExtension_curvilinearExtension_of_isSMulRegular`,
   `Algebra.isSimpleExtension_curvilinearExtension_of_charZero`, and
   `Algebra.not_isSimpleExtension_curvilinearExtension_charTwo`.
3. **Vanishing of compositions with shifted projective objects in `DerivedCategory`**:
   `DerivedCategory.hom_singleFunctor_shift_eq_zero_of_projective`, and
   `DerivedCategory.comp_singleFunctor_shift_eq_zero_of_projective`.

## Main declarations

* `TauCeti.SquareZeroExtension.toAlgebraExtension`,
  `TauCeti.SquareZeroExtension.moduleEquivCotangent`,
  `TauCeti.SquareZeroExtension.conormalDifferential`,
  `TauCeti.SquareZeroExtension.IsSimpleExtension`,
  `TauCeti.SquareZeroExtension.isSimpleExtension_iff_shortExact_conormal`,
  `TauCeti.SquareZeroExtension.simpleObstruction_factors_through_kaehler`
* `Algebra.TruncatedPoly`, `Algebra.curvilinearExtension`,
  `Algebra.isSimpleExtension_curvilinearExtension_of_isSMulRegular`,
  `Algebra.isSimpleExtension_curvilinearExtension_of_charZero`,
  `Algebra.not_isSimpleExtension_curvilinearExtension_charTwo`
* `DerivedCategory.hom_singleFunctor_shift_eq_zero_of_projective`,
  `DerivedCategory.comp_singleFunctor_shift_eq_zero_of_projective`
-/

@[expose] public section

open CategoryTheory KaehlerDifferential TensorProduct

universe w w₁ u v t

/-! ### 1. Conormal Differential and Simple Square-Zero Extensions -/

namespace TauCeti.SquareZeroExtension

section SimpleExtension

variable {A : Type u} {B : Type v} {M : Type t} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module B M]

/-- View a square-zero extension `E : SquareZeroExtension.{w} A B M` as a surjective `A`-algebra
presentation `E.Ring ↠ B`. -/
noncomputable abbrev toAlgebraExtension (E : SquareZeroExtension.{w} A B M) :
    Algebra.Extension.{w} A B :=
  Algebra.Extension.ofSurjective E.π E.π_surjective

@[simp, grind =]
theorem toAlgebraExtension_ring (E : SquareZeroExtension.{w} A B M) :
    E.toAlgebraExtension.Ring = E.Ring := rfl

private theorem mem_toAlgebraExtension_ker_iff (E : SquareZeroExtension.{w} A B M) (x : E.Ring) :
    x ∈ E.toAlgebraExtension.ker ↔ E.π x = 0 :=
  RingHom.mem_ker

/-- Local `E.toAlgebraExtension.Ring`-module structure on `M` induced via `E.π`. -/
noncomputable local instance instSimpleExtensionRingModule (E : SquareZeroExtension.{w} A B M) :
    Module E.toAlgebraExtension.Ring M :=
  Module.compHom M (algebraMap E.toAlgebraExtension.Ring B)

/-- Auxiliary `E.Ring`-linear identification `ker(E.π) →ₗ[E.Ring] M` used to construct
`moduleEquivCotangent`. -/
noncomputable def kerToModuleLinearMap (E : SquareZeroExtension.{w} A B M) :
    E.toAlgebraExtension.ker →ₗ[E.toAlgebraExtension.Ring] M where
  toFun x := ((E.exact x.1).1 x.2).choose
  map_add' x y := by
    have hx := ((E.exact x.1).1 x.2).choose_spec
    have hy := ((E.exact y.1).1 y.2).choose_spec
    have hxy := ((E.exact (x + y).1).1 (x + y).2).choose_spec
    apply E.ι_injective
    rw [map_add, hx, hy, hxy]
    rfl
  map_smul' r x := by
    have hx := ((E.exact x.1).1 x.2).choose_spec
    have hrx := ((E.exact (r • x).1).1 (r • x).2).choose_spec
    apply E.ι_injective
    have hm : (r • x : E.toAlgebraExtension.ker).1 = (r : E.Ring) * (x.1 : E.Ring) := rfl
    exact hrx.trans
      (hm.trans ((congrArg ((r : E.Ring) * ·) hx.symm).trans (E.mul_ι (r : E.Ring) _)))

/-- For a square-zero extension `E`, the quotient map `I → I / I²` has trivial kernel. -/
theorem ker_toCotangent_eq_bot (E : SquareZeroExtension.{w} A B M) :
    LinearMap.ker E.toAlgebraExtension.ker.toCotangent = ⊥ := by
  ext x
  rw [Ideal.mem_toCotangent_ker, Submodule.mem_bot]
  have hsq : E.toAlgebraExtension.ker ^ 2 = ⊥ := E.sq_ker_π
  rw [hsq, Submodule.mem_bot] at *
  exact ⟨fun hx ↦ Subtype.ext hx, fun hx ↦ congrArg Subtype.val hx⟩

/-- Canonical `B`-linear isomorphism `M ≃ₗ[B] E.toAlgebraExtension.Cotangent` identifying the
kernel module `M` with `I / I² = I` for a square-zero extension `E`. -/
noncomputable def moduleEquivCotangent (E : SquareZeroExtension.{w} A B M) :
    M ≃ₗ[B] E.toAlgebraExtension.Cotangent :=
  let toCotEquiv : E.toAlgebraExtension.ker ≃ₗ[E.toAlgebraExtension.Ring]
      E.toAlgebraExtension.ker.Cotangent :=
    LinearEquiv.ofBijective E.toAlgebraExtension.ker.toCotangent
      ⟨LinearMap.ker_eq_bot.1 (ker_toCotangent_eq_bot E), Ideal.toCotangent_surjective _⟩
  { toFun := fun m ↦
      E.toAlgebraExtension.cotangentEquivCotangentKer.symm
        (toCotEquiv ⟨E.ι m, E.π_ι m⟩)
    invFun := fun c ↦
      kerToModuleLinearMap E
        (toCotEquiv.symm (E.toAlgebraExtension.cotangentEquivCotangentKer c))
    left_inv := fun m ↦ by
      dsimp only
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
      apply E.ι_injective
      exact ((E.exact (E.ι m)).1 (E.π_ι m)).choose_spec
    right_inv := fun c ↦ by
      dsimp only
      apply E.toAlgebraExtension.cotangentEquivCotangentKer.injective
      rw [LinearEquiv.apply_symm_apply]
      obtain ⟨x, hx⟩ :=
        Ideal.toCotangent_surjective _ (E.toAlgebraExtension.cotangentEquivCotangentKer c)
      rw [← hx]
      refine congrArg toCotEquiv (Subtype.ext ?_)
      change E.ι (kerToModuleLinearMap E (toCotEquiv.symm (toCotEquiv x))) = x.1
      rw [LinearEquiv.symm_apply_apply]
      exact ((E.exact x.1).1 x.2).choose_spec
    map_add' := fun m₁ m₂ ↦ by
      have hsub : (⟨E.ι (m₁ + m₂), E.π_ι (m₁ + m₂)⟩ : E.toAlgebraExtension.ker) =
          ⟨E.ι m₁, E.π_ι m₁⟩ + ⟨E.ι m₂, E.π_ι m₂⟩ := by
        ext
        exact map_add E.ι m₁ m₂
      rw [hsub, map_add, map_add]
    map_smul' := fun b m ↦ by
      apply E.toAlgebraExtension.cotangentEquivCotangentKer.injective
      rw [LinearEquiv.apply_symm_apply]
      refine congrArg toCotEquiv (Subtype.ext ?_)
      let s : E.Ring := E.toAlgebraExtension.σ b
      change E.ι ((RingHom.id B) b • m) = s * E.ι m
      rw [RingHom.id_apply, E.mul_ι]
      exact congrArg (fun x ↦ E.ι (x • m)) (E.toAlgebraExtension.algebraMap_σ b).symm }

@[simp, grind =]
theorem moduleEquivCotangent_apply (E : SquareZeroExtension.{w} A B M) (m : M) :
    E.moduleEquivCotangent m =
      E.toAlgebraExtension.cotangentEquivCotangentKer.symm
        (E.toAlgebraExtension.ker.toCotangent ⟨E.ι m, E.π_ι m⟩) := rfl

/-- The conormal differential `d_E : M →ₗ[B] B ⊗[E.Ring] Ω[E.Ring⁄A]` sending `m ↦ 1 ⊗ d(ι m)`. -/
noncomputable def conormalDifferential (E : SquareZeroExtension.{w} A B M) :
    M →ₗ[B] E.toAlgebraExtension.CotangentSpace :=
  E.toAlgebraExtension.cotangentComplex ∘ₗ E.moduleEquivCotangent.toLinearMap

@[simp, grind =]
theorem conormalDifferential_apply (E : SquareZeroExtension.{w} A B M) (m : M) :
    E.conormalDifferential m =
      (1 : B) ⊗ₜ[E.toAlgebraExtension.Ring]
        KaehlerDifferential.D A E.toAlgebraExtension.Ring (E.ι m) := rfl

/-- A square-zero extension `E` of `B` by `M` over `A` is **simple** if its conormal sequence
`0 → M → B ⊗_{E.Ring} Ω[E.Ring⁄A] → Ω[B⁄A] → 0` is exact on the left, i.e.,
`E.conormalDifferential` is injective. -/
def IsSimpleExtension (E : SquareZeroExtension.{w} A B M) : Prop :=
  Function.Injective E.conormalDifferential

/-- Definitional unfolding of `IsSimpleExtension`. -/
lemma isSimpleExtension_def (E : SquareZeroExtension.{w} A B M) :
    E.IsSimpleExtension = Function.Injective E.conormalDifferential := rfl

/-- A square-zero extension `E` is simple if and only if the conormal sequence
`0 → M → B ⊗[E.Ring] Ω[E.Ring⁄A] → Ω[B⁄A] → 0` is short exact. -/
theorem isSimpleExtension_iff_shortExact_conormal (E : SquareZeroExtension.{w} A B M) :
    E.IsSimpleExtension ↔
      Function.Injective E.conormalDifferential ∧
        Function.Exact E.conormalDifferential E.toAlgebraExtension.toKaehler ∧
        Function.Surjective E.toAlgebraExtension.toKaehler := by
  refine ⟨fun hinj ↦ ⟨hinj, ?_, E.toAlgebraExtension.toKaehler_surjective⟩, fun h ↦ h.1⟩
  intro x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := (E.toAlgebraExtension.exact_cotangentComplex_toKaehler x).1 hx
    refine ⟨E.moduleEquivCotangent.symm c, ?_⟩
    rw [conormalDifferential, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
  · obtain ⟨m, rfl⟩ := hx
    exact (E.toAlgebraExtension.exact_cotangentComplex_toKaehler _).2
      ⟨E.moduleEquivCotangent m, rfl⟩

/-- **Simple obstruction factorization through Kähler differentials**: for any simple square-zero
extension `E` of `B` by `M` over `A`, any `A`-algebra `C`, and any `A`-algebra morphism
`φ : C →ₐ[A] B`, the conormal sequence of `E` is short exact and the pullback extension
`E.pullback C` splits if and only if `φ` lifts to an `A`-algebra homomorphism
`C →ₐ[A] E.Ring`. -/
theorem simpleObstruction_factors_through_kaehler (E : SquareZeroExtension.{w} A B M)
    (hE : E.IsSimpleExtension) (C : Type w₁) [CommRing C] [Algebra A C] (φ : C →ₐ[A] B) :
    let _ : Algebra C B := φ.toAlgebra
    let _ : IsScalarTower A C B := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
    let _ : Module C M := Module.compHom M φ.toRingHom
    let _ : IsScalarTower C B M := ⟨fun c b m ↦ mul_smul (φ c) b m⟩
    Function.Injective E.conormalDifferential ∧
      Function.Exact E.conormalDifferential E.toAlgebraExtension.toKaehler ∧
      Function.Surjective E.toAlgebraExtension.toKaehler ∧
      (Nonempty (E.pullback C).Splitting ↔ ∃ s : C →ₐ[A] E.Ring, E.π.comp s = φ) := by
  let _ : Algebra C B := φ.toAlgebra
  let _ : IsScalarTower A C B := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  let _ : Module C M := Module.compHom M φ.toRingHom
  let _ : IsScalarTower C B M := ⟨fun c b m ↦ mul_smul (φ c) b m⟩
  refine ⟨hE, (isSimpleExtension_iff_shortExact_conormal E).1 hE |>.2.1,
    E.toAlgebraExtension.toKaehler_surjective, ?_⟩
  refine (E.splittingPullbackEquiv C).nonempty_congr.trans (nonempty_subtype.trans ?_)
  exact exists_congr fun s ↦ ⟨fun h ↦ AlgHom.ext fun c ↦ AlgHom.congr_fun h c,
    fun h ↦ AlgHom.ext fun c ↦ AlgHom.congr_fun h c⟩

end SimpleExtension

end TauCeti.SquareZeroExtension

/-! ### 2. Curvilinear Extensions in Characteristic Zero and Characteristic-`2` Sharpness -/

namespace Algebra

section Curvilinear

open Polynomial TauCeti

/-- The truncated polynomial `k`-algebra `k[X] / (X^m)`. -/
abbrev TruncatedPoly (k : Type u) [CommRing k] (m : ℕ) : Type u :=
  k[X] ⧸ Ideal.span ({X ^ m} : Set k[X])

/-- The generator `x̄` of `TruncatedPoly k m`. -/
noncomputable def truncatedPolyX (k : Type u) [CommRing k] (m : ℕ) : TruncatedPoly k m :=
  Ideal.Quotient.mk (Ideal.span ({X ^ m} : Set k[X])) X

@[simp, grind =]
theorem truncatedPolyX_pow (k : Type u) [CommRing k] (m : ℕ) :
    (truncatedPolyX k m) ^ m = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)

/-- Augmentation `k[X] / (X^{n+1}) →ₐ[k] k` sending `x̄ ↦ 0`. -/
noncomputable def truncatedPolyAug (k : Type u) [CommRing k] (n : ℕ) :
    TruncatedPoly k (n + 1) →ₐ[k] k :=
  Ideal.Quotient.liftₐ (Ideal.span ({X ^ (n + 1)} : Set k[X])) (Polynomial.aeval (0 : k))
    fun a ha ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 ha
      simp

@[simp, grind =]
theorem truncatedPolyAug_mk (k : Type u) [CommRing k] (n : ℕ) (p : k[X]) :
    truncatedPolyAug k n (Ideal.Quotient.mk (Ideal.span ({X ^ (n + 1)} : Set k[X])) p) =
      p.coeff 0 := by
  change Polynomial.aeval (0 : k) p = p.coeff 0
  rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Algebra.algebraMap_self, RingHom.id_apply]

/-- Module structure on `k` over `TruncatedPoly k (n + 1)` via `truncatedPolyAug k n`. -/
@[instance_reducible]
noncomputable def moduleTruncatedPolyField (k : Type u) [CommRing k] (n : ℕ) :
    Module (TruncatedPoly k (n + 1)) k :=
  RingHom.toModule (truncatedPolyAug k n).toRingHom

/-- Canonical quotient homomorphism `k[X] / (X^{n+2}) →ₐ[k] k[X] / (X^{n+1})`. -/
noncomputable def truncSuccToTrunc (k : Type u) [CommRing k] (n : ℕ) :
    TruncatedPoly k (n + 2) →ₐ[k] TruncatedPoly k (n + 1) :=
  Ideal.Quotient.liftₐ (Ideal.span ({X ^ (n + 2)} : Set k[X]))
    (Ideal.Quotient.mkₐ k (Ideal.span ({X ^ (n + 1)} : Set k[X]))) fun a ha ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 ha
      exact Ideal.Quotient.eq_zero_iff_mem.2
        (Ideal.mem_span_singleton.2 ⟨X * q, by rw [pow_succ]; ring⟩)

/-- Canonical kernel inclusion `k →+ k[X] / (X^{n+2})` sending `c ↦ c x̄^{n+1}`. -/
noncomputable def fieldToTruncSuccAddHom (k : Type u) [CommRing k] (n : ℕ) :
    k →+ TruncatedPoly k (n + 2) where
  toFun c := Ideal.Quotient.mk (Ideal.span ({X ^ (n + 2)} : Set k[X])) (C c * X ^ (n + 1))
  map_zero' := by simp
  map_add' a b := by simp [add_mul]

/-- Injectivity of the kernel inclusion `k →+ k[X] / (X^{n+2})`. -/
theorem fieldToTruncSuccAddHom_injective (k : Type u) [CommRing k] (n : ℕ) :
    Function.Injective (fieldToTruncSuccAddHom k n) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc ↦ ?_
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hc)
  have hcoeff := congrArg (fun p : k[X] ↦ p.coeff (n + 1)) hq
  have h1 : (C c * X ^ (n + 1)).coeff (n + 1) = c := by
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
  have h2 : (X ^ (n + 2) * q).coeff (n + 1) = 0 := by
    rw [Polynomial.coeff_X_pow_mul']
    simp
  rw [h1, h2] at hcoeff
  exact hcoeff

/-- Exactness of `k →+ k[X] / (X^{n+2}) →ₐ[k] k[X] / (X^{n+1})`. -/
theorem exact_fieldToTruncSucc_truncSuccToTrunc (k : Type u) [CommRing k] (n : ℕ) :
    Function.Exact (fieldToTruncSuccAddHom k n) (truncSuccToTrunc k n) := fun z ↦ by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨fun hp ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hp)
    refine ⟨q.coeff 0, Ideal.Quotient.eq.2 <| Ideal.mem_span_singleton.2 ?_⟩
    exact ⟨-q.divX, by
      have hq := X_mul_divX_add q
      rw [pow_succ]
      linear_combination X ^ (n + 1) * hq⟩
  · rw [← hc]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨C c, by ring⟩)

/-- The canonical curvilinear square-zero extension
`0 → k → k[X] / (X^{n+2}) → k[X] / (X^{n+1}) → 0` over `k`. -/
noncomputable def curvilinearExtension (k : Type u) [CommRing k] (n : ℕ) :
    let _ : Module (TruncatedPoly k (n + 1)) k := moduleTruncatedPolyField k n
    SquareZeroExtension.{u} k (TruncatedPoly k (n + 1)) k :=
  let _ : Module (TruncatedPoly k (n + 1)) k := moduleTruncatedPolyField k n
  { Ring := TruncatedPoly k (n + 2)
    π := truncSuccToTrunc k n
    π_surjective := fun b ↦
      let ⟨p, hp⟩ := Ideal.Quotient.mk_surjective b
      ⟨Ideal.Quotient.mk _ p, hp⟩
    ι := fieldToTruncSuccAddHom k n
    ι_injective := fieldToTruncSuccAddHom_injective k n
    exact := exact_fieldToTruncSucc_truncSuccToTrunc k n
    mul_ι := fun z c ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
      change Ideal.Quotient.mk _ p * Ideal.Quotient.mk _ (C c * X ^ (n + 1)) =
        Ideal.Quotient.mk _ (C (truncatedPolyAug k n (Ideal.Quotient.mk _ p) * c) * X ^ (n + 1))
      rw [← map_mul, truncatedPolyAug_mk, C_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨p.divX * C c, by
        have hp := X_mul_divX_add p
        rw [pow_succ]
        linear_combination -(C c * X ^ (n + 1)) * hp⟩ }

private noncomputable def truncConormalToTrunc (k : Type u) [CommRing k] (n : ℕ) :
    let _ : Algebra (TruncatedPoly k (n + 2)) (TruncatedPoly k (n + 1)) :=
      (truncSuccToTrunc k n).toRingHom.toAlgebra
    (TruncatedPoly k (n + 1)) ⊗[TruncatedPoly k (n + 2)]
        Ω[(TruncatedPoly k (n + 2))⁄k] →ₗ[TruncatedPoly k (n + 1)]
      TruncatedPoly k (n + 1) := by
  let B := TruncatedPoly k (n + 1)
  let R' := TruncatedPoly k (n + 2)
  let _ : Algebra R' B := (truncSuccToTrunc k n).toRingHom.toAlgebra
  have _ : IsScalarTower k[X] R' B := IsScalarTower.of_algebraMap_eq' rfl
  let ψ₀ : Ω[k[X]⁄k] →ₗ[k[X]] B :=
    (Algebra.ofId k[X] B).toLinearMap.comp (KaehlerDifferential.polynomialEquiv k).toLinearMap
  have hkill : ∀ p ∈ Ideal.span ({X ^ (n + 2)} : Set k[X]),
      ψ₀ (KaehlerDifferential.D k k[X] p) = 0 := by
    intro p hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 hp
    simp only [ψ₀, LinearMap.comp_apply, LinearEquiv.coe_coe, KaehlerDifferential.polynomialEquiv_D,
      AlgHom.toLinearMap_apply, derivative_mul, derivative_X_pow]
    rw [map_add, map_mul, map_mul, map_natCast]
    have h1 : (Algebra.ofId k[X] B) (X ^ (n + 2 - 1)) = 0 := by
      have hsub : n + 2 - 1 = n + 1 := Nat.add_sub_cancel (n + 1) 1
      rw [hsub]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
    have h2 : (Algebra.ofId k[X] B) (X ^ (n + 2)) = 0 := by
      have hx : (Algebra.ofId k[X] B) X ^ (n + 1) = 0 := by
        rw [← map_pow]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
      rw [map_pow, pow_succ', hx, mul_zero]
    rw [map_mul, h1, h2]
    ring
  let φ : R' ⊗[k[X]] Ω[k[X]⁄k] →ₗ[R'] B := LinearMap.liftBaseChange R' ψ₀
  have hker : LinearMap.ker (KaehlerDifferential.mapBaseChange k k[X] R') ≤ LinearMap.ker φ := by
    intro x hx
    have hx' :
        x ∈ (LinearMap.ker (KaehlerDifferential.mapBaseChange k k[X] R')).restrictScalars k[X] :=
      hx
    rw [← KaehlerDifferential.range_kerCotangentToTensor k k[X] R'
      Ideal.Quotient.mk_surjective] at hx'
    obtain ⟨c, rfl⟩ := hx'
    obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective _ c
    rw [KaehlerDifferential.kerCotangentToTensor_toCotangent, LinearMap.mem_ker]
    change (1 : R') • ψ₀ (KaehlerDifferential.D k k[X] y.1) = 0
    rw [one_smul]
    exact hkill y.1 (Ideal.Quotient.eq_zero_iff_mem.1 y.property)
  let surjEquiv := (KaehlerDifferential.mapBaseChange k k[X] R').quotKerEquivOfSurjective
    (KaehlerDifferential.mapBaseChange_surjective k k[X] R' Ideal.Quotient.mk_surjective)
  let descR' : Ω[R'⁄k] →ₗ[R'] B := (Submodule.liftQ _ φ hker).comp surjEquiv.symm.toLinearMap
  exact LinearMap.liftBaseChange B descR'

private theorem truncConormalToTrunc_one_tmul_D_mk (k : Type u) [CommRing k] (n : ℕ) (p : k[X]) :
    let _ : Algebra (TruncatedPoly k (n + 2)) (TruncatedPoly k (n + 1)) :=
      (truncSuccToTrunc k n).toRingHom.toAlgebra
    truncConormalToTrunc k n
      ((1 : TruncatedPoly k (n + 1)) ⊗ₜ[TruncatedPoly k (n + 2)]
        KaehlerDifferential.D k (TruncatedPoly k (n + 2))
          (Ideal.Quotient.mk (Ideal.span ({X ^ (n + 2)} : Set k[X])) p)) =
      Ideal.Quotient.mk (Ideal.span ({X ^ (n + 1)} : Set k[X])) (derivative p) := by
  let B := TruncatedPoly k (n + 1)
  let R' := TruncatedPoly k (n + 2)
  let _ : Algebra R' B := (truncSuccToTrunc k n).toRingHom.toAlgebra
  have _ : IsScalarTower k[X] R' B := IsScalarTower.of_algebraMap_eq' rfl
  let surjEquiv := (KaehlerDifferential.mapBaseChange k k[X] R').quotKerEquivOfSurjective
    (KaehlerDifferential.mapBaseChange_surjective k k[X] R' Ideal.Quotient.mk_surjective)
  have hmk : surjEquiv
      (Submodule.Quotient.mk ((1 : R') ⊗ₜ[k[X]] KaehlerDifferential.D k k[X] p)) =
      KaehlerDifferential.D k R'
        (Ideal.Quotient.mk (Ideal.span ({X ^ (n + 2)} : Set k[X])) p) := by
    simp [surjEquiv, KaehlerDifferential.mapBaseChange_tmul]
    rfl
  have hsymm : surjEquiv.symm (KaehlerDifferential.D k R'
      (Ideal.Quotient.mk (Ideal.span ({X ^ (n + 2)} : Set k[X])) p)) =
      Submodule.Quotient.mk ((1 : R') ⊗ₜ[k[X]] KaehlerDifferential.D k k[X] p) :=
    surjEquiv.symm_apply_eq.2 hmk.symm
  dsimp only [surjEquiv] at hsymm
  dsimp only [truncConormalToTrunc]
  rw [LinearMap.liftBaseChange_tmul, one_smul, LinearMap.comp_apply, LinearEquiv.coe_coe, hsymm,
    Submodule.liftQ_apply, LinearMap.liftBaseChange_tmul, one_smul, LinearMap.comp_apply,
    LinearEquiv.coe_coe, KaehlerDifferential.polynomialEquiv_D]
  rfl

/-- If multiplication by `n + 1` is injective on `k` (`IsSMulRegular k (n + 1)`), then the
curvilinear extension `0 → k → k[X]/(X^{n+2}) → k[X]/(X^{n+1}) → 0` is a simple square-zero
extension. -/
theorem isSimpleExtension_curvilinearExtension_of_isSMulRegular (k : Type u) [CommRing k]
    (n : ℕ) (hreg : IsSMulRegular k (n + 1)) :
    let _ : Module (TruncatedPoly k (n + 1)) k := moduleTruncatedPolyField k n
    (curvilinearExtension k n).IsSimpleExtension := by
  dsimp only
  let _ : Module (TruncatedPoly k (n + 1)) k := moduleTruncatedPolyField k n
  let _ : Algebra (TruncatedPoly k (n + 2)) (TruncatedPoly k (n + 1)) :=
    (truncSuccToTrunc k n).toRingHom.toAlgebra
  refine (injective_iff_map_eq_zero _).2 fun c hc ↦ ?_
  rw [SquareZeroExtension.conormalDifferential_apply] at hc
  have hzero :
      truncConormalToTrunc k n
        (0 : (curvilinearExtension k n).toAlgebraExtension.CotangentSpace) = 0 :=
    map_zero _
  have hc' : truncConormalToTrunc k n
    ((1 : TruncatedPoly k (n + 1)) ⊗ₜ[TruncatedPoly k (n + 2)]
      KaehlerDifferential.D k (TruncatedPoly k (n + 2))
        (Ideal.Quotient.mk (Ideal.span ({X ^ (n + 2)} : Set k[X])) (C c * X ^ (n + 1)))) = 0 :=
    (congrArg (truncConormalToTrunc k n) hc).trans hzero
  rw [truncConormalToTrunc_one_tmul_D_mk k n] at hc'
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hc')
  have hcoeff := congrArg (fun p : k[X] ↦ p.coeff n) hq
  rw [derivative_C_mul, derivative_X_pow] at hcoeff
  have h1 : (C c * (C ((n + 1 : ℕ) : k) * X ^ (n + 1 - 1))).coeff n = (n + 1) • c := by
    rw [Nat.add_sub_cancel, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow_self, mul_one, mul_comm, nsmul_eq_mul]
  have h2 : (X ^ (n + 1) * q).coeff n = 0 := by
    rw [Polynomial.coeff_X_pow_mul']
    simp
  rw [h1, h2] at hcoeff
  exact hreg (hcoeff.trans (smul_zero (n + 1)).symm)

/-- Over any integral domain (in particular, any field) `k` of characteristic zero (`CharZero k`),
every curvilinear extension `0 → k → k[X]/(X^{n+2}) → k[X]/(X^{n+1}) → 0` is simple. -/
theorem isSimpleExtension_curvilinearExtension_of_charZero (k : Type u) [CommRing k] [IsDomain k]
    [CharZero k] (n : ℕ) :
    let _ : Module (TruncatedPoly k (n + 1)) k := moduleTruncatedPolyField k n
    (curvilinearExtension k n).IsSimpleExtension :=
  isSimpleExtension_curvilinearExtension_of_isSMulRegular k n
    (nsmul_right_injective (Nat.succ_ne_zero n))

/-- Sharpness witness in characteristic `2`: over `ZMod 2`, the length-`2` curvilinear
extension `0 → ZMod 2 → (ZMod 2)[X]/(X^3) → (ZMod 2)[X]/(X^2) → 0` (`n = 1`) is **not** simple. -/
theorem not_isSimpleExtension_curvilinearExtension_charTwo :
    let _ : Module (TruncatedPoly (ZMod 2) 2) (ZMod 2) := moduleTruncatedPolyField (ZMod 2) 1
    ¬ (curvilinearExtension (ZMod 2) 1).IsSimpleExtension := by
  dsimp only
  let _ : Module (TruncatedPoly (ZMod 2) 2) (ZMod 2) := moduleTruncatedPolyField (ZMod 2) 1
  let _ : Algebra (TruncatedPoly (ZMod 2) 3) (TruncatedPoly (ZMod 2) 2) :=
    (truncSuccToTrunc (ZMod 2) 1).toRingHom.toAlgebra
  intro hsim
  have hzero : (curvilinearExtension (ZMod 2) 1).conormalDifferential 1 = 0 := by
    rw [SquareZeroExtension.conormalDifferential_apply]
    have hX2 : (Ideal.Quotient.mk (Ideal.span ({X ^ 3} : Set (ZMod 2)[X]))
        (C (1 : ZMod 2) * X ^ 2)) =
        (Ideal.Quotient.mk (Ideal.span ({X ^ 3} : Set (ZMod 2)[X])) X) *
          (Ideal.Quotient.mk (Ideal.span ({X ^ 3} : Set (ZMod 2)[X])) X) := by
      simp [sq]
    have hadd : ∀ z : Ω[(TruncatedPoly (ZMod 2) 3)⁄ZMod 2], z + z = 0 := fun z ↦ by
      rw [← two_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod 2)]
      have h2 : ((2 : ℕ) : ZMod 2) = 0 := rfl
      rw [h2, zero_smul]
    change (1 : TruncatedPoly (ZMod 2) 2) ⊗ₜ[TruncatedPoly (ZMod 2) 3]
      KaehlerDifferential.D (ZMod 2) (TruncatedPoly (ZMod 2) 3)
        (Ideal.Quotient.mk (Ideal.span ({X ^ 3} : Set (ZMod 2)[X])) (C 1 * X ^ 2)) = 0
    rw [hX2, Derivation.leibniz, hadd, TensorProduct.tmul_zero]
  have h10 : (1 : ZMod 2) = 0 :=
    hsim (hzero.trans (map_zero (curvilinearExtension (ZMod 2) 1).conormalDifferential).symm)
  exact one_ne_zero h10

end Curvilinear

end Algebra

/-! ### 3. Vanishing of Compositions with Shifted Projective Objects in `DerivedCategory` -/

namespace DerivedCategory

section ProjectiveShift

variable (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory.{v} C]

/-- Any morphism `(singleFunctor C 0).obj X ⟶ ((singleFunctor C 0).obj Y)⟦n⟧` out of a
projective object `X` vanishes for every `n ≠ 0`. -/
theorem hom_singleFunctor_shift_eq_zero_of_projective (X Y : C) [Projective X]
    {n : ℤ} (hn : n ≠ 0)
    (f : (singleFunctor C 0).obj X ⟶ ((singleFunctor C 0).obj Y)⟦n⟧) :
    f = 0 := by
  rcases lt_trichotomy n 0 with hlt | rfl | hgt
  · exact hom_singleFunctor_shift_eq_zero_of_neg hlt f
  · exact (hn rfl).elim
  · let e : ((singleFunctor C 0).obj Y)⟦n⟧ ≅
        Q.obj ((CochainComplex.singleFunctor C (-n)).obj Y) :=
      ((singleFunctors C).shiftIso n (-n) 0 (by omega)).app Y
    rw [← cancel_mono e.hom, Limits.zero_comp]
    exact from_singleFunctor_obj_eq_zero_of_projective (f ≫ e.hom) (-n) (by omega)

/-- In `DerivedCategory C`, any composition
`(singleFunctor C 0).obj X ⟶ ((singleFunctor C 0).obj Y)⟦n⟧ ⟶ Z` with `X` projective and
`n ≠ 0` is zero. -/
theorem comp_singleFunctor_shift_eq_zero_of_projective (X Y : C) [Projective X]
    {n : ℤ} (hn : n ≠ 0) {Z : DerivedCategory C}
    (f : (singleFunctor C 0).obj X ⟶ ((singleFunctor C 0).obj Y)⟦n⟧)
    (g : ((singleFunctor C 0).obj Y)⟦n⟧ ⟶ Z) :
    f ≫ g = 0 := by
  rw [hom_singleFunctor_shift_eq_zero_of_projective C X Y hn f, Limits.zero_comp]

end ProjectiveShift

end DerivedCategory
