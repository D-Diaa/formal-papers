module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.AlgebraicGeometry.Fibers
public import TauCeti.RingTheory.MvPolynomial.Initial.Degeneration

import TauCeti.AlgebraicGeometry.SpecialFiber.Components

/-!
# Flat Local Degenerations and Weight-Rees Affine Families

This module formalizes flat local degenerations over local commutative rings and discrete valuation
rings, together with the weight-Rees affine degeneration of an ideal `I ⊆ R[X_i]_{i ∈ σ}` to its
top weight-initial ideal `I.weightInitialIdeal w` over `Spec R[t]`:

1. **Flat local degenerations and fiber disjointness**: building on `TauCeti.specialFiber` and
   `TauCeti.genericFiber`, base change preserves flatness of `(specialFiber R π).hom` and
   `(genericFiber R K π).hom`, and over any local domain with `maximalIdeal R ≠ ⊥` (in particular
   any discrete valuation ring) the images of `genericFiberι R K π` and `specialFiberι R π` in the
   total space are disjoint.
2. **Diamond-free polynomial evaluation algebras**: `Polynomial.PolyEval R c` equips `R` with the
   `R[X]`-algebra structure induced by `Polynomial.evalRingHom c` (`X ↦ c`) without creating global
   `Algebra R[X] R` diamonds when `R` is itself a polynomial ring.
3. **Weight-Rees degeneration algebra and affine family**: `Ideal.WeightReesAlg I w` equips the
   quotient `(MvPolynomial σ R)[X] ⧸ I.weightReesIdeal w` with its canonical `R`- and `R[X]`-algebra
   structures (`IsScalarTower R R[X] (I.WeightReesAlg w)`), `t`-regularity, `k[X]`-flatness over any
   field `k`, canonical `R`-algebra fiber equivalences `weightReesSpecialFiberAlgEquiv` (`t = 0`)
   and `weightReesGeneralFiberAlgEquiv` (`t = 1`), and Cartesian pullback squares
   `isPullback_weightReesSpecialFiber` and `isPullback_weightReesGeneralFiber` for
   `AlgebraicGeometry.weightReesFamily I w`.

## Main declarations

* `TauCeti.instFlatSpecialFiberHom`, `TauCeti.instFlatGenericFiberHom`: flatness permanence for the
  special fiber and scalar-extended fiber of a flat morphism over `Spec R`.
* `TauCeti.disjoint_range_genericFiberι_specialFiberι_of_maximalIdeal_ne_bot`,
  `TauCeti.disjoint_range_genericFiberι_specialFiberι`: set-theoretic disjointness of generic and
  special fiber images over local domains with `maximalIdeal R ≠ ⊥` and over discrete valuation
  rings, with `[Nontrivial]` witnesses `dvr_powerSeries_rat_fibers_nonempty_and_disjoint` and
  `not_disjoint_range_genericFiberι_specialFiberι_poly_rat`.
* `Polynomial.PolyEval`, `Polynomial.PolyEval.ringEquiv`, `Polynomial.PolyEval.algEquiv`: wrapper
  equipping `R` with the `R[X]`-algebra structure `X ↦ c`.
* `Ideal.WeightReesAlg`, `Ideal.toWeightReesAlg`: the weight-Rees degeneration `R[X]`-algebra
  `(MvPolynomial σ R)[X] ⧸ I.weightReesIdeal w` and its quotient `R[X]`-algebra homomorphism.
* `Ideal.smul_X_injective_weightReesAlg`, `Ideal.mul_X_injective_weightReesAlg`,
  `Ideal.instFlatWeightReesAlg`: `t`-regularity over any commutative ring and `k[X]`-flatness over
  any field `k`, with `[Nontrivial]` witnesses `nontrivial_weightReesAlg_bot_rat` and
  `not_flat_weightReesAlg_const_two_int`.
* `Ideal.weightReesFiberHom`, `Ideal.weightReesSpecialFiberHom`, `Ideal.weightReesGeneralFiberHom`,
  `Ideal.weightReesFiberAlgEquiv`, `Ideal.weightReesSpecialFiberAlgEquiv`,
  `Ideal.weightReesGeneralFiberAlgEquiv`: evaluation homomorphisms and canonical `R`-algebra fiber
  isomorphisms at `t = c`, `t = 0` (`MvPolynomial σ R ⧸ I.weightInitialIdeal w`), and `t = 1`
  (`MvPolynomial σ R ⧸ I`).
* `AlgebraicGeometry.weightReesFamily`, `AlgebraicGeometry.instFlatWeightReesFamily`,
  `AlgebraicGeometry.isPullback_weightReesFiber`,
  `AlgebraicGeometry.isPullback_weightReesSpecialFiber`,
  `AlgebraicGeometry.isPullback_weightReesGeneralFiber`: the affine degeneration morphism
  `Spec (I.WeightReesAlg w) ⟶ Spec R[X]`, its flatness over a field, and the Cartesian squares
  identifying its schematic fibers over `t = c`, `t = 0`, and `t = 1`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open scoped Polynomial PowerSeries TensorProduct

namespace TauCeti

section FlatBaseChange

universe u
variable (R : Type u) [CommRing R] {X : Scheme.{u}} (π : X ⟶ Spec (.of R))

/-- Base-change permanence of flatness for the special fiber: if `π : X ⟶ Spec R` is flat over a
local commutative ring `R`, then `(specialFiber R π).hom : X_0 ⟶ Spec (ResidueField R)` is flat. -/
instance instFlatSpecialFiberHom [IsLocalRing R] [Flat π] : Flat (specialFiber R π).hom := by
  rw [specialFiber_hom]; infer_instance

/-- Base-change permanence of flatness for scalar-extended fibers: if `π : X ⟶ Spec R` is flat and
`K` is any commutative `R`-algebra, then `(genericFiber R K π).hom : X_K ⟶ Spec K` is flat. -/
instance instFlatGenericFiberHom (K : Type u) [CommRing K] [Algebra R K] [Flat π] :
    Flat (genericFiber R K π).hom := by
  rw [genericFiber_hom]; infer_instance

end FlatBaseChange
section DisjointFibers

universe u

private lemma range_genericFiberι_eq_preimage_genericPoint
    (R K : Type u) [CommRing R] [IsDomain R] [CommRing K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (π : X ⟶ Spec (.of R)) :
    Set.range (genericFiberι R K π) = π ⁻¹' {genericPoint (Spec (.of R))} :=
  calc Set.range (genericFiberι R K π)
      = Set.range (genericFiberι R K π ∘ (genericFiberIsoFiberGenericPoint (K := K) π).inv) :=
        ((genericFiberIsoFiberGenericPoint (K := K) π).inv.surjective.range_comp _).symm
    _ = Set.range ((genericFiberIsoFiberGenericPoint (K := K) π).inv ≫ genericFiberι R K π) :=
        congrArg Set.range (funext fun x ↦ (Scheme.Hom.comp_apply _ _ x).symm)
    _ = Set.range (π.fiberι (genericPoint (Spec (.of R)))) :=
        congrArg (fun g : π.fiber (genericPoint (Spec (.of R))) ⟶ X ↦ Set.range g)
          (genericFiberIsoFiberGenericPoint_inv_genericFiberι (K := K) π)
    _ = π ⁻¹' {genericPoint (Spec (.of R))} :=
        Scheme.Hom.range_fiberι π (genericPoint (Spec (.of R)))

/-- Over a local integral domain `R` with `maximalIdeal R ≠ ⊥` and fraction ring `K`, the images of
`genericFiberι R K π` and `specialFiberι R π` in `X` are disjoint. -/
theorem disjoint_range_genericFiberι_specialFiberι_of_maximalIdeal_ne_bot
    (R K : Type u) [CommRing R] [IsDomain R] [IsLocalRing R]
    [CommRing K] [Algebra R K] [IsFractionRing R K]
    (hm : maximalIdeal R ≠ ⊥) {X : Scheme.{u}} (π : X ⟶ Spec (.of R)) :
    Disjoint (Set.range (genericFiberι R K π)) (Set.range (specialFiberι R π)) := by
  rw [range_genericFiberι_eq_preimage_genericPoint R K π, range_specialFiberι R π,
    Set.disjoint_left]
  intro x hxg hxs
  have hbot : (π x).asIdeal = ⊥ := by
    have hpt : π x = genericPoint (Spec (.of R)) := hxg
    rw [hpt, genericPoint_eq_bot_of_affine (.of R)]; rfl
  exact hm ((congrArg PrimeSpectrum.asIdeal hxs).symm.trans hbot)

/-- Over a discrete valuation ring `R` with fraction ring `K`, the images in `X` of the open
immersion `genericFiberι R K π` and the closed immersion `specialFiberι R π` are disjoint. -/
theorem disjoint_range_genericFiberι_specialFiberι
    (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing K] [Algebra R K] [IsFractionRing R K] {X : Scheme.{u}} (π : X ⟶ Spec (.of R)) :
    Disjoint (Set.range (genericFiberι R K π)) (Set.range (specialFiberι R π)) :=
  disjoint_range_genericFiberι_specialFiberι_of_maximalIdeal_ne_bot R K
    (IsDiscreteValuationRing.not_a_field R) π

/-- Positive `[Nontrivial]` witness over the discrete valuation ring `ℚ⟦X⟧` with fraction field
`LaurentSeries ℚ`: for `π = 𝟙 (Spec ℚ⟦X⟧)`, `Spec ℚ⟦X⟧` is nontrivial and its generic and special
fibers are both nonempty with disjoint images. -/
theorem dvr_powerSeries_rat_fibers_nonempty_and_disjoint :
    Nontrivial (Spec (.of ℚ⟦X⟧)) ∧ Flat (𝟙 (Spec (.of ℚ⟦X⟧))) ∧
      Nonempty (genericFiber ℚ⟦X⟧ (LaurentSeries ℚ) (𝟙 (Spec (.of ℚ⟦X⟧)))).left ∧
      Nonempty (specialFiber ℚ⟦X⟧ (𝟙 (Spec (.of ℚ⟦X⟧)))).left ∧
      Disjoint (Set.range (genericFiberι ℚ⟦X⟧ (LaurentSeries ℚ) (𝟙 (Spec (.of ℚ⟦X⟧)))))
        (Set.range (specialFiberι ℚ⟦X⟧ (𝟙 (Spec (.of ℚ⟦X⟧))))) := by
  refine ⟨?_, inferInstance, ?_, ?_,
    disjoint_range_genericFiberι_specialFiberι ℚ⟦X⟧ (LaurentSeries ℚ) (𝟙 (Spec (.of ℚ⟦X⟧)))⟩
  · refine ⟨⟨(⟨⊥, inferInstance⟩ : PrimeSpectrum ℚ⟦X⟧), closedPoint ℚ⟦X⟧, fun h ↦ ?_⟩⟩
    have h' : (⊥ : Ideal ℚ⟦X⟧) = maximalIdeal ℚ⟦X⟧ := congrArg PrimeSpectrum.asIdeal h
    rw [PowerSeries.maximalIdeal_eq_span_X] at h'
    exact PowerSeries.X_ne_zero (Ideal.span_singleton_eq_bot.mp h'.symm)
  · have hmem : genericPoint (Spec (.of ℚ⟦X⟧)) ∈
        Set.range (genericFiberι ℚ⟦X⟧ (LaurentSeries ℚ) (𝟙 (Spec (.of ℚ⟦X⟧)))) := by
      rw [range_genericFiberι_eq_preimage_genericPoint]; rfl
    obtain ⟨z, -⟩ := hmem; exact ⟨z⟩
  · have hmem : closedPoint ℚ⟦X⟧ ∈ Set.range (specialFiberι ℚ⟦X⟧ (𝟙 (Spec (.of ℚ⟦X⟧)))) := by
      rw [range_specialFiberι]; rfl
    obtain ⟨z, -⟩ := hmem; exact ⟨z⟩

/-- Negative `[Nontrivial]` witness showing the necessity of `maximalIdeal R ≠ ⊥`: over `R = ℚ`
(`maximalIdeal ℚ = ⊥`), the flat affine line `Spec ℚ[X] ⟶ Spec ℚ` is `[Nontrivial]` with
non-disjoint generic and special fiber images. -/
theorem not_disjoint_range_genericFiberι_specialFiberι_poly_rat :
    Nontrivial (Spec (.of ℚ[X])) ∧ maximalIdeal ℚ = ⊥ ∧ Flat (Spec.algebraMap ℚ ℚ[X]) ∧
      ¬ Disjoint (Set.range (genericFiberι ℚ ℚ (Spec.algebraMap ℚ ℚ[X])))
        (Set.range (specialFiberι ℚ (Spec.algebraMap ℚ ℚ[X]))) := by
  have hm : maximalIdeal ℚ = ⊥ := IsLocalRing.isField_iff_maximalIdeal_eq.mp (Field.toIsField ℚ)
  refine ⟨?_, hm, ?_, ?_⟩
  · have hp : (Ideal.span {Polynomial.X} : Ideal ℚ[X]).IsPrime :=
      (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
    refine ⟨⟨(⟨⊥, inferInstance⟩ : PrimeSpectrum ℚ[X]), ⟨Ideal.span {Polynomial.X}, hp⟩,
      fun h ↦ Polynomial.X_ne_zero (Ideal.span_singleton_eq_bot.mp
        (congrArg PrimeSpectrum.asIdeal h).symm)⟩⟩
  · rw [Spec.algebraMap, Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
    infer_instance
  · rw [range_genericFiberι_eq_preimage_genericPoint ℚ ℚ, range_specialFiberι ℚ,
      Set.not_disjoint_iff]
    let x0 : Spec (.of ℚ[X]) := (⟨⊥, inferInstance⟩ : PrimeSpectrum ℚ[X])
    let q0 : PrimeSpectrum ℚ := Spec.algebraMap ℚ ℚ[X] x0
    have hbot : q0.asIdeal = ⊥ := Ideal.eq_bot_of_prime q0.asIdeal
    refine ⟨x0, PrimeSpectrum.ext ?_, PrimeSpectrum.ext ?_⟩
    · rw [genericPoint_eq_bot_of_affine (.of ℚ)]; exact hbot
    · change q0.asIdeal = maximalIdeal ℚ; rw [hm]; exact hbot

end DisjointFibers

end TauCeti

namespace Polynomial

section PolyEval

universe u

/-- Type wrapper equipping a commutative ring `R` with the `R[X]`-algebra structure induced by
`Polynomial.evalRingHom c` (`X ↦ c`), avoiding global `Algebra R[X] R` diamonds. -/
@[ext]
structure PolyEval (R : Type u) (c : R) where
  /-- Extract the underlying element of `R`. -/
  val : R

namespace PolyEval

/-- Wrap an element of `R` in `PolyEval R c`. -/
def of {R : Type u} (c : R) (r : R) : PolyEval R c := ⟨r⟩

/-- Definitional unfolding of `PolyEval.of`. -/
theorem of_def {R : Type u} (c : R) (r : R) : of c r = ⟨r⟩ := rfl

/-- Extracting the underlying element of `PolyEval.of c r` recovers `r`. -/
@[simp, grind =] theorem val_of {R : Type u} (c : R) (r : R) : (of c r).val = r := rfl

/-- Wrapping `x.val` via `PolyEval.of c` recovers `x`. -/
@[simp, grind =] theorem of_val {R : Type u} (c : R) (x : PolyEval R c) : of c x.val = x := rfl

variable {R : Type u} [CommRing R] (c : R)

/-- Commutative ring structure on `PolyEval R c` inherited from `R`. -/
instance instCommRing : CommRing (PolyEval R c) :=
  let _ : Zero (PolyEval R c) := ⟨⟨0⟩⟩; let _ : One (PolyEval R c) := ⟨⟨1⟩⟩
  let _ : Add (PolyEval R c) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
  let _ : Mul (PolyEval R c) := ⟨fun x y ↦ ⟨x.val * y.val⟩⟩
  let _ : Neg (PolyEval R c) := ⟨fun x ↦ ⟨-x.val⟩⟩
  let _ : Sub (PolyEval R c) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
  let _ : SMul ℕ (PolyEval R c) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
  let _ : SMul ℤ (PolyEval R c) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
  let _ : Pow (PolyEval R c) ℕ := ⟨fun x n ↦ ⟨x.val ^ n⟩⟩
  let _ : NatCast (PolyEval R c) := ⟨fun n ↦ ⟨n⟩⟩; let _ : IntCast (PolyEval R c) := ⟨fun n ↦ ⟨n⟩⟩
  Function.Injective.commRing val (fun _ _ ↦ PolyEval.ext) rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl)

/-- The underlying value of `0 : PolyEval R c` is `0 : R`. -/
@[simp, grind =] theorem val_zero : (0 : PolyEval R c).val = 0 := rfl

/-- The underlying value of `1 : PolyEval R c` is `1 : R`. -/
@[simp, grind =] theorem val_one : (1 : PolyEval R c).val = 1 := rfl

/-- `PolyEval.val` preserves addition. -/
@[simp, grind =] theorem val_add (x y : PolyEval R c) : (x + y).val = x.val + y.val := rfl

/-- `PolyEval.val` preserves multiplication. -/
@[simp, grind =] theorem val_mul (x y : PolyEval R c) : (x * y).val = x.val * y.val := rfl

/-- `PolyEval.val` preserves negation. -/
@[simp, grind =] theorem val_neg (x : PolyEval R c) : (-x).val = -x.val := rfl

/-- `PolyEval.val` preserves subtraction. -/
@[simp, grind =] theorem val_sub (x y : PolyEval R c) : (x - y).val = x.val - y.val := rfl

/-- Canonical ring isomorphism `PolyEval R c ≃+* R`. -/
def ringEquiv : PolyEval R c ≃+* R where
  toFun := val; invFun := of c; left_inv := of_val c; right_inv := val_of c
  map_mul' _ _ := rfl; map_add' _ _ := rfl

/-- Definitional unfolding of `PolyEval.ringEquiv`. -/
theorem ringEquiv_def :
    ringEquiv c = ⟨⟨val, of c, of_val c, val_of c⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ := rfl

/-- Evaluation of `PolyEval.ringEquiv c` extracts the underlying element `x.val`. -/
@[simp, grind =] theorem ringEquiv_apply (x : PolyEval R c) : ringEquiv c x = x.val := rfl

/-- The inverse of `PolyEval.ringEquiv c` wraps `r : R` via `PolyEval.of c`. -/
@[simp, grind =] theorem ringEquiv_symm_apply (r : R) : (ringEquiv c).symm r = of c r := rfl

/-- Nontriviality of `PolyEval R c` inherited from a nontrivial commutative ring `R`. -/
instance instNontrivial [Nontrivial R] : Nontrivial (PolyEval R c) :=
  (ringEquiv c).symm.injective.nontrivial

/-- Tautological `R`-algebra structure on `PolyEval R c`. -/
instance instAlgebraBase : Algebra R (PolyEval R c) := (ringEquiv c).symm.toRingHom.toAlgebra

/-- Evaluation `R[X]`-algebra structure on `PolyEval R c` sending `p : R[X]` to `p.eval c`. -/
instance instAlgebraPoly : Algebra R[X] (PolyEval R c) :=
  ((ringEquiv c).symm.toRingHom.comp (Polynomial.evalRingHom c)).toAlgebra

/-- The base structure map `algebraMap R (PolyEval R c)` sends `r` to `PolyEval.of c r`. -/
@[simp, grind =]
theorem algebraMap_base_apply (r : R) : algebraMap R (PolyEval R c) r = of c r := rfl

/-- The evaluation structure map `algebraMap R[X] (PolyEval R c)` sends `p` to
`PolyEval.of c (p.eval c)`. -/
@[simp, grind =]
theorem algebraMap_poly_apply (p : R[X]) : algebraMap R[X] (PolyEval R c) p = of c (p.eval c) := by
  change (ringEquiv c).symm (Polynomial.evalRingHom c p) = of c (p.eval c)
  rw [coe_evalRingHom, ringEquiv_symm_apply]

/-- Underlying `R`-value of `algebraMap R[X] (PolyEval R c) p`, equal to `p.eval c`. -/
theorem val_algebraMap_poly (p : R[X]) : (algebraMap R[X] (PolyEval R c) p).val = p.eval c := by
  rw [algebraMap_poly_apply, val_of]

/-- Compatibility of the `R`-algebra and `R[X]`-algebra structures on `PolyEval R c`. -/
instance instIsScalarTower : IsScalarTower R R[X] (PolyEval R c) :=
  IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap R (PolyEval R c) r = algebraMap R[X] (PolyEval R c) (Polynomial.C r)
    rw [algebraMap_base_apply, algebraMap_poly_apply, eval_C]

/-- Canonical `R`-algebra isomorphism `PolyEval R c ≃ₐ[R] R`. -/
def algEquiv : PolyEval R c ≃ₐ[R] R where __ := ringEquiv c; commutes' _ := rfl

/-- Definitional unfolding of `PolyEval.algEquiv`. -/
theorem algEquiv_def : algEquiv c = { ringEquiv c with commutes' := fun _ ↦ rfl } := rfl

/-- Evaluation of `PolyEval.algEquiv c` extracts the underlying element `x.val`. -/
@[simp, grind =] theorem algEquiv_apply (x : PolyEval R c) : algEquiv c x = x.val := rfl

/-- The inverse of `PolyEval.algEquiv c` wraps `r : R` via `PolyEval.of c`. -/
@[simp, grind =] theorem algEquiv_symm_apply (r : R) : (algEquiv c).symm r = of c r := rfl

end PolyEval
end PolyEval

end Polynomial

namespace Ideal

section WeightReesAlg

universe u v
variable {R : Type u} [CommRing R] {σ : Type v}
attribute [local instance] Polynomial.algebra

/-- The weight-Rees degeneration algebra `𝒜_w(I) := (MvPolynomial σ R)[X] ⧸ I.weightReesIdeal w` of
an ideal `I ⊆ MvPolynomial σ R` with respect to a weight vector `w : σ → ℕ`, equipped with its
canonical `R[X]`-algebra structure degenerating `MvPolynomial σ R ⧸ I` at `X = 1` to
`MvPolynomial σ R ⧸ I.weightInitialIdeal w` at `X = 0`. -/
def WeightReesAlg (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ) : Type (max u v) :=
  (MvPolynomial σ R)[X] ⧸ I.weightReesIdeal w

/-- Definitional unfolding of `Ideal.WeightReesAlg`. -/
theorem WeightReesAlg_def (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ) :
    I.WeightReesAlg w = ((MvPolynomial σ R)[X] ⧸ I.weightReesIdeal w) := rfl

/-- Commutative ring structure on `I.WeightReesAlg w`. -/
instance instCommRingWeightReesAlg (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ) :
    CommRing (I.WeightReesAlg w) :=
  inferInstanceAs (CommRing ((MvPolynomial σ R)[X] ⧸ I.weightReesIdeal w))

/-- Base `R`-algebra structure on `I.WeightReesAlg w`. -/
instance instAlgebraWeightReesAlg (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ) :
    Algebra R (I.WeightReesAlg w) :=
  inferInstanceAs (Algebra R ((MvPolynomial σ R)[X] ⧸ I.weightReesIdeal w))

/-- Parameter `R[X]`-algebra structure on `I.WeightReesAlg w`, lifted from `Polynomial.algebra R
(MvPolynomial σ R)` so that `p : R[X]` acts via `p.map MvPolynomial.C`. -/
instance instAlgebraPolynomialWeightReesAlg (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ) :
    Algebra R[X] (I.WeightReesAlg w) := Ideal.Quotient.algebra R[X]

/-- Scalar-tower compatibility `R → R[X] → I.WeightReesAlg w`. -/
instance instIsScalarTowerWeightReesAlg (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ) :
    IsScalarTower R R[X] (I.WeightReesAlg w) :=
  Ideal.Quotient.isScalarTower R R[X] (I.weightReesIdeal w)

/-- The quotient `R[X]`-algebra homomorphism `(MvPolynomial σ R)[X] →ₐ[R[X]] I.WeightReesAlg w`
with respect to `Polynomial.algebra R (MvPolynomial σ R)`. -/
def toWeightReesAlg (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ) :
    (MvPolynomial σ R)[X] →ₐ[R[X]] I.WeightReesAlg w :=
  Ideal.Quotient.mkₐ R[X] (I.weightReesIdeal w)

/-- Definitional unfolding of `Ideal.toWeightReesAlg`. -/
theorem toWeightReesAlg_def (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ) :
    toWeightReesAlg I w = Ideal.Quotient.mkₐ R[X] (I.weightReesIdeal w) := rfl

/-- Surjectivity of the quotient map `toWeightReesAlg I w`. -/
theorem toWeightReesAlg_surjective (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ) :
    Function.Surjective (toWeightReesAlg I w) := Ideal.Quotient.mk_surjective

/-- An element `f : (MvPolynomial σ R)[X]` maps to `0` under `toWeightReesAlg I w` if and only if
`f ∈ I.weightReesIdeal w`. -/
@[simp, grind =]
theorem toWeightReesAlg_eq_zero_iff {I : Ideal (MvPolynomial σ R)} {w : σ → ℕ}
    {f : (MvPolynomial σ R)[X]} : toWeightReesAlg I w f = 0 ↔ f ∈ I.weightReesIdeal w :=
  Ideal.Quotient.eq_zero_iff_mem

/-- The ring-homomorphism kernel of `toWeightReesAlg I w` is `I.weightReesIdeal w`. -/
@[simp, grind =]
theorem ker_toWeightReesAlg (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ) :
    RingHom.ker (toWeightReesAlg I w : (MvPolynomial σ R)[X] →+* I.WeightReesAlg w) =
      I.weightReesIdeal w := Ideal.mk_ker

/-- The `R[X]`-algebra structure map into `I.WeightReesAlg w` sends `p : R[X]` to the quotient
class of `p.map MvPolynomial.C`. -/
@[simp]
theorem algebraMap_polynomial_weightReesAlg_apply (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ)
    (p : R[X]) :
    algebraMap R[X] (I.WeightReesAlg w) p = toWeightReesAlg I w (p.map MvPolynomial.C) := rfl

/-- Scalar multiplication by `p : R[X]` on `toWeightReesAlg I w f` multiplies `f` by
`p.map MvPolynomial.C` inside `(MvPolynomial σ R)[X]`. -/
@[simp, grind =]
theorem smul_polynomial_toWeightReesAlg (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ)
    (p : R[X]) (f : (MvPolynomial σ R)[X]) :
    p • toWeightReesAlg I w f = toWeightReesAlg I w (p.map MvPolynomial.C * f) := by
  rw [Algebra.smul_def, algebraMap_polynomial_weightReesAlg_apply, ← map_mul]

/-- Scalar multiplication by the Rees parameter `X : R[X]` on `I.WeightReesAlg w` is injective
(`X`-torsion-freeness of the weight-Rees degeneration algebra over any commutative ring `R`). -/
theorem smul_X_injective_weightReesAlg (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ) :
    Function.Injective (fun z : I.WeightReesAlg w ↦ (Polynomial.X : R[X]) • z) := by
  intro z₁ z₂ hz
  obtain ⟨f₁, rfl⟩ := toWeightReesAlg_surjective I w z₁
  obtain ⟨f₂, rfl⟩ := toWeightReesAlg_surjective I w z₂
  have hsub : (Polynomial.X : R[X]) • toWeightReesAlg I w (f₁ - f₂) = 0 := by
    rw [map_sub, smul_sub, sub_eq_zero]; exact hz
  rw [smul_polynomial_toWeightReesAlg, Polynomial.map_X, toWeightReesAlg_eq_zero_iff,
    X_mul_mem_weightReesIdeal_iff, ← toWeightReesAlg_eq_zero_iff, map_sub, sub_eq_zero] at hsub
  exact hsub

/-- Multiplication by `algebraMap R[X] (I.WeightReesAlg w) Polynomial.X` on `I.WeightReesAlg w` is
injective. -/
theorem mul_X_injective_weightReesAlg (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ) :
    Function.Injective
      (fun z : I.WeightReesAlg w ↦ algebraMap R[X] (I.WeightReesAlg w) Polynomial.X * z) := by
  simpa only [Algebra.smul_def] using smul_X_injective_weightReesAlg I w

/-- Over any field `k`, the weight-Rees degeneration algebra `I.WeightReesAlg w` is flat as a
`k[X]`-module. -/
instance instFlatWeightReesAlg {k : Type u} [Field k] (I : Ideal (MvPolynomial σ k))
    (w : σ → ℕ) : Module.Flat k[X] (I.WeightReesAlg w) := flat_quotient_weightReesIdeal w I

end WeightReesAlg
section FiberEquiv

universe u v
variable {R : Type u} [CommRing R] {σ : Type v}
attribute [local instance] Polynomial.algebra

/-- Evaluation `R`-algebra homomorphism `I.WeightReesAlg w →ₐ[R] MvPolynomial σ R ⧸ K` specializing
the Rees parameter `X` to `c : R`, for `(I.weightReesIdeal w).map (evalRingHom (C c)) = K`. -/
def weightReesFiberHom (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ) (c : R)
    (K : Ideal (MvPolynomial σ R))
    (hK : (I.weightReesIdeal w).map (Polynomial.evalRingHom (MvPolynomial.C c)) = K) :
    I.WeightReesAlg w →ₐ[R] MvPolynomial σ R ⧸ K :=
  Ideal.Quotient.liftₐ (I.weightReesIdeal w)
    ((Ideal.Quotient.mkₐ R K).comp
      ((Polynomial.aeval (MvPolynomial.C c : MvPolynomial σ R)).restrictScalars R))
    fun f hf ↦ by
      change Ideal.Quotient.mk K (Polynomial.aeval (MvPolynomial.C c) f) = 0
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Algebra.algebraMap_self,
        Polynomial.map_id, Ideal.Quotient.eq_zero_iff_mem, ← hK]
      exact Ideal.mem_map_of_mem _ hf

/-- Definitional unfolding of `Ideal.weightReesFiberHom`. -/
theorem weightReesFiberHom_def (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ) (c : R)
    (K : Ideal (MvPolynomial σ R))
    (hK : (I.weightReesIdeal w).map (Polynomial.evalRingHom (MvPolynomial.C c)) = K) :
    weightReesFiberHom I w c K hK = Ideal.Quotient.liftₐ (I.weightReesIdeal w)
      ((Ideal.Quotient.mkₐ R K).comp
        ((Polynomial.aeval (MvPolynomial.C c : MvPolynomial σ R)).restrictScalars R))
      (fun f hf ↦ by
        change Ideal.Quotient.mk K (Polynomial.aeval (MvPolynomial.C c) f) = 0
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Algebra.algebraMap_self,
          Polynomial.map_id, Ideal.Quotient.eq_zero_iff_mem, ← hK]
        exact Ideal.mem_map_of_mem _ hf) := rfl

/-- Evaluating `weightReesFiberHom I w c K hK` on `toWeightReesAlg I w f` gives the quotient class
of `f.eval (MvPolynomial.C c)` modulo `K`. -/
@[simp, grind =]
theorem weightReesFiberHom_toWeightReesAlg (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ) (c : R)
    (K : Ideal (MvPolynomial σ R))
    (hK : (I.weightReesIdeal w).map (Polynomial.evalRingHom (MvPolynomial.C c)) = K)
    (f : (MvPolynomial σ R)[X]) :
    weightReesFiberHom I w c K hK (toWeightReesAlg I w f) =
      Ideal.Quotient.mk K (f.eval (MvPolynomial.C c)) := by
  change Ideal.Quotient.mk K (Polynomial.aeval (MvPolynomial.C c) f) = _
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Algebra.algebraMap_self,
    Polynomial.map_id]

/-- Canonical `R`-algebra isomorphism `(PolyEval R c ⊗[R[X]] I.WeightReesAlg w) ≃ₐ[R]
MvPolynomial σ R ⧸ K` for `(I.weightReesIdeal w).map (Polynomial.evalRingHom (MvPolynomial.C c))
= K`. -/
def weightReesFiberAlgEquiv (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ) (c : R)
    (K : Ideal (MvPolynomial σ R))
    (hK : (I.weightReesIdeal w).map (Polynomial.evalRingHom (MvPolynomial.C c)) = K) :
    (Polynomial.PolyEval R c ⊗[R[X]] I.WeightReesAlg w) ≃ₐ[R] MvPolynomial σ R ⧸ K :=
  let _ : Algebra (Polynomial.PolyEval R c) (MvPolynomial σ R ⧸ K) :=
    ((algebraMap R (MvPolynomial σ R ⧸ K)).comp
      (Polynomial.PolyEval.ringEquiv c).toRingHom).toAlgebra
  let _ : Algebra R[X] (MvPolynomial σ R ⧸ K) :=
    ((algebraMap R (MvPolynomial σ R ⧸ K)).comp (Polynomial.evalRingHom c)).toAlgebra
  let _ : IsScalarTower R[X] (Polynomial.PolyEval R c) (MvPolynomial σ R ⧸ K) :=
    IsScalarTower.of_algebraMap_eq fun p ↦ by
      change algebraMap R (MvPolynomial σ R ⧸ K) (p.eval c) =
        algebraMap R (MvPolynomial σ R ⧸ K) ((algebraMap R[X] (Polynomial.PolyEval R c) p).val)
      rw [Polynomial.PolyEval.algebraMap_poly_apply]; rfl
  let fwdL := Algebra.ofId (Polynomial.PolyEval R c) (MvPolynomial σ R ⧸ K)
  let fwdR : I.WeightReesAlg w →ₐ[R[X]] MvPolynomial σ R ⧸ K :=
    { __ := (weightReesFiberHom I w c K hK).toRingHom
      commutes' p := by
        change weightReesFiberHom I w c K hK (toWeightReesAlg I w (p.map MvPolynomial.C)) =
          Ideal.Quotient.mk K (MvPolynomial.C (p.eval c))
        rw [weightReesFiberHom_toWeightReesAlg, Polynomial.eval_map,
          ← Polynomial.eval₂_hom, Polynomial.eval₂_eq_eval_map] }
  let fwdPoly := Algebra.TensorProduct.lift fwdL fwdR fun _ _ ↦ Commute.all _ _
  let fwd : (Polynomial.PolyEval R c ⊗[R[X]] I.WeightReesAlg w) →ₐ[R] MvPolynomial σ R ⧸ K :=
    { __ := fwdPoly.toRingHom
      commutes' r := by
        have halg : algebraMap R (Polynomial.PolyEval R c ⊗[R[X]] I.WeightReesAlg w) r =
            (algebraMap R (Polynomial.PolyEval R c) r) ⊗ₜ[R[X]] 1 := by
          rw [IsScalarTower.algebraMap_apply R R[X]
              (Polynomial.PolyEval R c ⊗[R[X]] I.WeightReesAlg w),
            Algebra.TensorProduct.algebraMap_apply,
            IsScalarTower.algebraMap_apply R R[X] (Polynomial.PolyEval R c)]
        change fwdPoly (algebraMap R (Polynomial.PolyEval R c ⊗[R[X]] I.WeightReesAlg w) r) =
          algebraMap R (MvPolynomial σ R ⧸ K) r
        rw [halg, Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl }
  let cHom : MvPolynomial σ R →ₐ[R] (MvPolynomial σ R)[X] :=
    { __ := (Polynomial.C : MvPolynomial σ R →+* (MvPolynomial σ R)[X]), commutes' _ := rfl }
  let bwd0 : MvPolynomial σ R →ₐ[R] (Polynomial.PolyEval R c ⊗[R[X]] I.WeightReesAlg w) :=
    (Algebra.TensorProduct.includeRight.restrictScalars R).comp
      (((toWeightReesAlg I w).restrictScalars R).comp cHom)
  let bwd : MvPolynomial σ R ⧸ K →ₐ[R] (Polynomial.PolyEval R c ⊗[R[X]] I.WeightReesAlg w) :=
    Ideal.Quotient.liftₐ K bwd0 (by
      rw [← hK]; intro q hq
      have hsup : ((I.weightReesIdeal w).map (Polynomial.evalRingHom (MvPolynomial.C c))).comap
          (Polynomial.evalRingHom (MvPolynomial.C c)) =
          I.weightReesIdeal w ⊔ RingHom.ker (Polynomial.evalRingHom (MvPolynomial.C c)) :=
        Ideal.comap_map_of_surjective _ (fun a ↦ ⟨Polynomial.C a, Polynomial.eval_C⟩)
          (I.weightReesIdeal w)
      have hCq : Polynomial.C q ∈ I.weightReesIdeal w ⊔
          RingHom.ker (Polynomial.evalRingHom (MvPolynomial.C c)) := by rw [← hsup]; simpa using hq
      obtain ⟨f₁, hf₁, f₂, hf₂, hf12⟩ := Submodule.mem_sup.mp hCq
      change (1 : Polynomial.PolyEval R c) ⊗ₜ[R[X]] toWeightReesAlg I w (Polynomial.C q) = 0
      rw [← hf12, map_add, TensorProduct.tmul_add,
        toWeightReesAlg_eq_zero_iff.mpr hf₁, TensorProduct.tmul_zero, zero_add]
      rw [RingHom.mem_ker, Polynomial.coe_evalRingHom, ← Polynomial.IsRoot.def,
        ← Polynomial.dvd_iff_isRoot] at hf₂
      obtain ⟨g, rfl⟩ := hf₂
      have hlin : (Polynomial.X - Polynomial.C (MvPolynomial.C c) : (MvPolynomial σ R)[X]) =
          (Polynomial.X - Polynomial.C c).map (MvPolynomial.C (σ := σ)) := by simp
      rw [hlin, map_mul, ← algebraMap_polynomial_weightReesAlg_apply, ← Algebra.smul_def,
        ← TensorProduct.smul_tmul]
      have h0 : (Polynomial.X - Polynomial.C c) • (1 : Polynomial.PolyEval R c) = 0 := by
        ext; simp [Algebra.smul_def]
      rw [h0, TensorProduct.zero_tmul])
  AlgEquiv.ofAlgHom fwd bwd
    (by
      ext x; obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
      change fwdPoly (1 ⊗ₜ[R[X]] toWeightReesAlg I w (Polynomial.C q)) = Ideal.Quotient.mk K q
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      change weightReesFiberHom I w c K hK (toWeightReesAlg I w (Polynomial.C q)) = _
      rw [weightReesFiberHom_toWeightReesAlg, Polynomial.eval_C])
    (by
      ext t
      refine TensorProduct.inductionOn (motive := fun s ↦ bwd (fwd s) = s) t
        (fun y z ↦ ?_) (fun u v hu hv ↦ by rw [map_add, map_add, hu, hv])
      obtain ⟨f, rfl⟩ := toWeightReesAlg_surjective I w z
      have hfwd : fwd (y ⊗ₜ[R[X]] toWeightReesAlg I w f) =
          y.val • Ideal.Quotient.mk K (f.eval (MvPolynomial.C c)) := by
        change fwdPoly (y ⊗ₜ[R[X]] toWeightReesAlg I w f) = _
        rw [Algebra.TensorProduct.lift_tmul]
        change algebraMap R (MvPolynomial σ R ⧸ K) y.val *
          weightReesFiberHom I w c K hK (toWeightReesAlg I w f) = _
        rw [weightReesFiberHom_toWeightReesAlg, ← Algebra.smul_def]
      rw [hfwd, map_smul]
      change y.val • ((1 : Polynomial.PolyEval R c) ⊗ₜ[R[X]]
        toWeightReesAlg I w (Polynomial.C (f.eval (MvPolynomial.C c)))) =
        y ⊗ₜ[R[X]] toWeightReesAlg I w f
      have hmod : Polynomial.X - Polynomial.C (MvPolynomial.C c) ∣
          f - Polynomial.C (f.eval (MvPolynomial.C c)) := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]; simp
      obtain ⟨g, hg⟩ := hmod
      have hf_eq : f = Polynomial.C (f.eval (MvPolynomial.C c)) +
          (Polynomial.X - Polynomial.C c).map (MvPolynomial.C (σ := σ)) * g := by
        have hlin : (Polynomial.X - Polynomial.C c).map (MvPolynomial.C (σ := σ)) =
            (Polynomial.X - Polynomial.C (MvPolynomial.C c) : (MvPolynomial σ R)[X]) := by simp
        rw [hlin, ← hg]; abel
      have hrhs_decomp : y ⊗ₜ[R[X]] toWeightReesAlg I w f =
          y ⊗ₜ[R[X]] toWeightReesAlg I w (Polynomial.C (f.eval (MvPolynomial.C c))) +
          ((Polynomial.X - Polynomial.C c) • y) ⊗ₜ[R[X]] toWeightReesAlg I w g := by
        conv_lhs => rw [hf_eq]
        rw [map_add, TensorProduct.tmul_add, map_mul, ← algebraMap_polynomial_weightReesAlg_apply,
          ← Algebra.smul_def, ← TensorProduct.smul_tmul]
      have h0 : (Polynomial.X - Polynomial.C c) • y = 0 := by ext; simp [Algebra.smul_def]
      rw [hrhs_decomp, h0, TensorProduct.zero_tmul, add_zero, Algebra.smul_def,
        IsScalarTower.algebraMap_apply R R[X]
          (Polynomial.PolyEval R c ⊗[R[X]] I.WeightReesAlg w),
        Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul, ← IsScalarTower.algebraMap_apply R R[X] (Polynomial.PolyEval R c)]
      rfl)

/-- Action of `weightReesFiberAlgEquiv I w c K hK` on a pure tensor `y ⊗ₜ[R[X]] z`. -/
@[simp, grind =]
theorem weightReesFiberAlgEquiv_tmul (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ) (c : R)
    (K : Ideal (MvPolynomial σ R))
    (hK : (I.weightReesIdeal w).map (Polynomial.evalRingHom (MvPolynomial.C c)) = K)
    (y : Polynomial.PolyEval R c) (z : I.WeightReesAlg w) :
    weightReesFiberAlgEquiv I w c K hK (y ⊗ₜ[R[X]] z) =
      y.val • weightReesFiberHom I w c K hK z := by rw [Algebra.smul_def]; rfl

/-- Action of `(weightReesFiberAlgEquiv I w c K hK).symm` on a quotient class
`Ideal.Quotient.mk K p`. -/
@[simp, grind =]
theorem weightReesFiberAlgEquiv_symm_mk (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ) (c : R)
    (K : Ideal (MvPolynomial σ R))
    (hK : (I.weightReesIdeal w).map (Polynomial.evalRingHom (MvPolynomial.C c)) = K)
    (p : MvPolynomial σ R) :
    (weightReesFiberAlgEquiv I w c K hK).symm (Ideal.Quotient.mk K p) =
      1 ⊗ₜ[R[X]] toWeightReesAlg I w (Polynomial.C p) := rfl

/-- Evaluating the Rees ideal at `X = 0` (`Polynomial.evalRingHom 0`) recovers the weight-initial
ideal `I.weightInitialIdeal w`. -/
@[simp, grind =]
theorem map_evalRingHom_zero_weightReesIdeal (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ) :
    (I.weightReesIdeal w).map (Polynomial.evalRingHom (0 : MvPolynomial σ R)) =
      I.weightInitialIdeal w := by
  have heq : (Polynomial.evalRingHom (0 : MvPolynomial σ R) :
      (MvPolynomial σ R)[X] →+* MvPolynomial σ R) = Polynomial.constantCoeff := by ext f <;> simp
  rw [heq, map_constantCoeff_weightReesIdeal]

/-- Evaluating the Rees ideal at `X = 0` via `Polynomial.evalRingHom (MvPolynomial.C 0)` recovers
the weight-initial ideal `I.weightInitialIdeal w`. -/
theorem map_evalRingHom_zero_C_weightReesIdeal (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ) :
    (I.weightReesIdeal w).map (Polynomial.evalRingHom (MvPolynomial.C (0 : R))) =
      I.weightInitialIdeal w := by
  rw [map_zero, map_evalRingHom_zero_weightReesIdeal]

/-- Evaluating the Rees ideal at `X = 1` (`Polynomial.evalRingHom (MvPolynomial.C 1)`) recovers
`I`. -/
theorem map_evalRingHom_one_C_weightReesIdeal (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ) :
    (I.weightReesIdeal w).map (Polynomial.evalRingHom (MvPolynomial.C (1 : R))) = I := by
  rw [map_one, map_evalRingHom_one_weightReesIdeal]

/-- The special-fiber `R`-algebra quotient map `I.WeightReesAlg w →ₐ[R] MvPolynomial σ R ⧸
I.weightInitialIdeal w` evaluating the Rees parameter `X` at `0`. -/
def weightReesSpecialFiberHom (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ) :
    I.WeightReesAlg w →ₐ[R] MvPolynomial σ R ⧸ I.weightInitialIdeal w :=
  weightReesFiberHom I w 0 (I.weightInitialIdeal w) (map_evalRingHom_zero_C_weightReesIdeal I w)

/-- Definitional unfolding of `Ideal.weightReesSpecialFiberHom`. -/
theorem weightReesSpecialFiberHom_def (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ) :
    weightReesSpecialFiberHom I w = weightReesFiberHom I w 0 (I.weightInitialIdeal w)
      (map_evalRingHom_zero_C_weightReesIdeal I w) := rfl

/-- Evaluating `weightReesSpecialFiberHom I w` on `toWeightReesAlg I w f` gives the quotient class
of `Polynomial.constantCoeff f` modulo `I.weightInitialIdeal w`. -/
@[simp, grind =]
theorem weightReesSpecialFiberHom_toWeightReesAlg (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ)
    (f : (MvPolynomial σ R)[X]) :
    weightReesSpecialFiberHom I w (toWeightReesAlg I w f) =
      Ideal.Quotient.mk (I.weightInitialIdeal w) (Polynomial.constantCoeff f) := by
  rw [weightReesSpecialFiberHom_def, weightReesFiberHom_toWeightReesAlg, map_zero,
    ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.constantCoeff_apply]

/-- The general-fiber `R`-algebra quotient map `I.WeightReesAlg w →ₐ[R] MvPolynomial σ R ⧸ I`
evaluating the Rees parameter `X` at `1`. -/
def weightReesGeneralFiberHom (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ) :
    I.WeightReesAlg w →ₐ[R] MvPolynomial σ R ⧸ I :=
  weightReesFiberHom I w 1 I (map_evalRingHom_one_C_weightReesIdeal I w)

/-- Definitional unfolding of `Ideal.weightReesGeneralFiberHom`. -/
theorem weightReesGeneralFiberHom_def (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ) :
    weightReesGeneralFiberHom I w =
      weightReesFiberHom I w 1 I (map_evalRingHom_one_C_weightReesIdeal I w) := rfl

/-- Evaluating `weightReesGeneralFiberHom I w` on `toWeightReesAlg I w f` gives the quotient class
of `f.eval 1` modulo `I`. -/
@[simp, grind =]
theorem weightReesGeneralFiberHom_toWeightReesAlg (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ)
    (f : (MvPolynomial σ R)[X]) :
    weightReesGeneralFiberHom I w (toWeightReesAlg I w f) = Ideal.Quotient.mk I (f.eval 1) := by
  rw [weightReesGeneralFiberHom_def, weightReesFiberHom_toWeightReesAlg, map_one]

/-- Canonical `R`-algebra isomorphism identifying `PolyEval R 0 ⊗[R[X]] I.WeightReesAlg w` with the
weight-initial quotient algebra `MvPolynomial σ R ⧸ I.weightInitialIdeal w`. -/
def weightReesSpecialFiberAlgEquiv (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ) :
    (Polynomial.PolyEval R 0 ⊗[R[X]] I.WeightReesAlg w) ≃ₐ[R]
      MvPolynomial σ R ⧸ I.weightInitialIdeal w :=
  weightReesFiberAlgEquiv I w 0 (I.weightInitialIdeal w)
    (map_evalRingHom_zero_C_weightReesIdeal I w)

/-- Definitional unfolding of `Ideal.weightReesSpecialFiberAlgEquiv`. -/
theorem weightReesSpecialFiberAlgEquiv_def (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ) :
    weightReesSpecialFiberAlgEquiv I w = weightReesFiberAlgEquiv I w 0 (I.weightInitialIdeal w)
      (map_evalRingHom_zero_C_weightReesIdeal I w) := rfl

/-- Action of `weightReesSpecialFiberAlgEquiv I w` on a pure tensor `y ⊗ₜ[R[X]] z`. -/
@[simp, grind =]
theorem weightReesSpecialFiberAlgEquiv_tmul (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ)
    (y : Polynomial.PolyEval R 0) (z : I.WeightReesAlg w) :
    weightReesSpecialFiberAlgEquiv I w (y ⊗ₜ[R[X]] z) =
      y.val • weightReesSpecialFiberHom I w z := weightReesFiberAlgEquiv_tmul I w 0 _ _ y z

/-- Action of `(weightReesSpecialFiberAlgEquiv I w).symm` on a quotient class modulo
`I.weightInitialIdeal w`. -/
@[simp, grind =]
theorem weightReesSpecialFiberAlgEquiv_symm_mk (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ)
    (p : MvPolynomial σ R) :
    (weightReesSpecialFiberAlgEquiv I w).symm (Ideal.Quotient.mk (I.weightInitialIdeal w) p) =
      1 ⊗ₜ[R[X]] toWeightReesAlg I w (Polynomial.C p) :=
  weightReesFiberAlgEquiv_symm_mk I w 0 _ _ p

/-- Canonical `R`-algebra isomorphism identifying `PolyEval R 1 ⊗[R[X]] I.WeightReesAlg w` with the
original quotient algebra `MvPolynomial σ R ⧸ I`. -/
def weightReesGeneralFiberAlgEquiv (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ) :
    (Polynomial.PolyEval R 1 ⊗[R[X]] I.WeightReesAlg w) ≃ₐ[R] MvPolynomial σ R ⧸ I :=
  weightReesFiberAlgEquiv I w 1 I (map_evalRingHom_one_C_weightReesIdeal I w)

/-- Definitional unfolding of `Ideal.weightReesGeneralFiberAlgEquiv`. -/
theorem weightReesGeneralFiberAlgEquiv_def (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ) :
    weightReesGeneralFiberAlgEquiv I w =
      weightReesFiberAlgEquiv I w 1 I (map_evalRingHom_one_C_weightReesIdeal I w) := rfl

/-- Action of `weightReesGeneralFiberAlgEquiv I w` on a pure tensor `y ⊗ₜ[R[X]] z`. -/
@[simp, grind =]
theorem weightReesGeneralFiberAlgEquiv_tmul (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ)
    (y : Polynomial.PolyEval R 1) (z : I.WeightReesAlg w) :
    weightReesGeneralFiberAlgEquiv I w (y ⊗ₜ[R[X]] z) =
      y.val • weightReesGeneralFiberHom I w z := weightReesFiberAlgEquiv_tmul I w 1 _ _ y z

/-- Action of `(weightReesGeneralFiberAlgEquiv I w).symm` on a quotient class modulo `I`. -/
@[simp, grind =]
theorem weightReesGeneralFiberAlgEquiv_symm_mk (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ)
    (p : MvPolynomial σ R) :
    (weightReesGeneralFiberAlgEquiv I w).symm (Ideal.Quotient.mk I p) =
      1 ⊗ₜ[R[X]] toWeightReesAlg I w (Polynomial.C p) :=
  weightReesFiberAlgEquiv_symm_mk I w 1 _ _ p

end FiberEquiv
section Witnesses

/-- Positive `[Nontrivial]` witness over the field `ℚ`: for the zero ideal `⊥` in `MvPolynomial
(Fin 2) ℚ` with weight `1`, `WeightReesAlg ⊥ 1` is nontrivial and flat over `ℚ[X]`. -/
theorem nontrivial_weightReesAlg_bot_rat :
    Nontrivial ((⊥ : Ideal (MvPolynomial (Fin 2) ℚ)).WeightReesAlg 1) ∧
      Module.Flat ℚ[X] ((⊥ : Ideal (MvPolynomial (Fin 2) ℚ)).WeightReesAlg 1) := by
  refine ⟨?_, inferInstance⟩
  obtain ⟨a, b, hab⟩ :=
    Ideal.Quotient.nontrivial_iff.mpr (bot_ne_top (α := Ideal (MvPolynomial (Fin 2) ℚ)))
  refine ⟨⟨1, 0, fun h10 ↦ hab ?_⟩⟩
  have hhom := congrArg (weightReesGeneralFiberHom (⊥ : Ideal (MvPolynomial (Fin 2) ℚ)) 1) h10
  rw [map_one, map_zero] at hhom
  exact (by rw [← mul_one a, hhom, mul_zero] : a = 0).trans
    (by rw [← mul_one b, hhom, mul_zero] : b = 0).symm

/-- Negative `[Nontrivial]` witness over `ℤ`: although `X`-multiplication is injective on
`I.WeightReesAlg w`, for `I = Ideal.span {2}` in `MvPolynomial (Fin 2) ℤ` the algebra
`I.WeightReesAlg 1` is `[Nontrivial]` yet not flat over `ℤ[X]`. -/
theorem not_flat_weightReesAlg_const_two_int :
    Nontrivial ((Ideal.span {(2 : MvPolynomial (Fin 2) ℤ)}).WeightReesAlg 1) ∧
      ¬ Module.Flat ℤ[X] ((Ideal.span {(2 : MvPolynomial (Fin 2) ℤ)}).WeightReesAlg 1) := by
  let I : Ideal (MvPolynomial (Fin 2) ℤ) := Ideal.span {2}
  have hI_ne_top : I ≠ ⊤ := by
    intro htop; rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
    obtain ⟨q, hq⟩ := htop; have hev := congrArg (MvPolynomial.eval (0 : Fin 2 → ℤ)) hq
    simp only [map_one, map_mul, map_ofNat] at hev; omega
  obtain ⟨a, b, hab⟩ := Ideal.Quotient.nontrivial_iff.mpr hI_ne_top
  have h1ne0 : (1 : I.WeightReesAlg 1) ≠ 0 := fun h10 ↦ hab <| by
    have hhom := congrArg (weightReesGeneralFiberHom I 1) h10; rw [map_one, map_zero] at hhom
    exact (by rw [← mul_one a, hhom, mul_zero] : a = 0).trans
      (by rw [← mul_one b, hhom, mul_zero] : b = 0).symm
  refine ⟨⟨⟨1, 0, h1ne0⟩⟩, fun hflat ↦ ?_⟩
  have htf : Module.IsTorsionFree ℤ[X] (I.WeightReesAlg 1) := inferInstance
  have hmem2 : (2 : (MvPolynomial (Fin 2) ℤ)[X]) ∈ I.weightReesIdeal 1 := by
    rw [mem_weightReesIdeal_iff, map_ofNat]; intro n; rcases n with _ | n
    · rw [Polynomial.coeff_ofNat_zero]; exact Ideal.subset_span rfl
    · rw [Polynomial.coeff_ofNat_succ]; exact zero_mem I
  have hsmul : (2 : ℤ[X]) • (1 : I.WeightReesAlg 1) = 0 := by
    change toWeightReesAlg I 1 ((2 : ℤ[X]).map MvPolynomial.C * 1) = 0
    rw [Polynomial.map_ofNat, mul_one, toWeightReesAlg_eq_zero_iff]; exact hmem2
  have h2ne : (2 : ℤ[X]) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : ℤ[X] ↦ p.coeff 0) h0; simp at hc
  exact h1ne0 ((smul_eq_zero_iff_right h2ne).mp hsmul)

end Witnesses

end Ideal

namespace AlgebraicGeometry

section PolyEvalPullback

universe w

private lemma isPullback_of_polyEvalAlgEquiv
    {R' B Q : Type w} [CommRing R'] [CommRing B] [Algebra R'[X] B] [CommRing Q] [Algebra R' Q]
    (c : R') (f : B →+* Q) (e : (Polynomial.PolyEval R' c ⊗[R'[X]] B) ≃ₐ[R'] Q)
    (hf : ∀ b : B, e (1 ⊗ₜ[R'[X]] b) = f b) :
    IsPullback (Spec.map (CommRingCat.ofHom f)) (Spec.algebraMap R' Q)
      (Spec.algebraMap R'[X] B) (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom c))) := by
  let isoLeft : Spec (.of (Polynomial.PolyEval R' c ⊗[R'[X]] B)) ≅ Spec (.of Q) :=
    Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.symm.op
  let isoRight : Spec (.of (Polynomial.PolyEval R' c)) ≅ Spec (.of R') :=
    Scheme.Spec.mapIso (Polynomial.PolyEval.ringEquiv c).toCommRingCatIso.symm.op
  have hp0 : IsPullback
      (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
        B →ₐ[R'[X]] Polynomial.PolyEval R' c ⊗[R'[X]] B).toRingHom))
      (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom))
      (Spec.algebraMap R'[X] B) (Spec.algebraMap R'[X] (Polynomial.PolyEval R' c)) :=
    (IsPullback.of_hasPullback (Spec.algebraMap R'[X] (Polynomial.PolyEval R' c))
        (Spec.algebraMap R'[X] B)).flip.of_iso
      (pullbackSpecIso R'[X] (Polynomial.PolyEval R' c) B)
      (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((Category.comp_id _).trans
        (pullbackSpecIso_hom_snd R'[X] (Polynomial.PolyEval R' c) B).symm)
      ((Category.comp_id _).trans
        (pullbackSpecIso_hom_fst R'[X] (Polynomial.PolyEval R' c) B).symm)
      (by simp) (by simp)
  refine hp0.of_iso isoLeft (Iso.refl _) isoRight (Iso.refl _) ?_ ?_ (by simp) ?_
  · rw [Iso.refl_hom, Category.comp_id]; dsimp [isoLeft]; rw [← Spec.map_comp]; congr 1; ext b
    exact (e.toRingEquiv.eq_symm_apply).mpr (hf b)
  · dsimp [isoLeft, isoRight, Spec.algebraMap]; rw [← Spec.map_comp, ← Spec.map_comp]; congr 1
    ext r
    change (Polynomial.PolyEval.ringEquiv c).symm r ⊗ₜ[R'[X]] (1 : B) =
      e.toRingEquiv.symm (algebraMap R' Q r)
    rw [e.toRingEquiv.eq_symm_apply]
    change e (algebraMap R' (Polynomial.PolyEval R' c) r ⊗ₜ[R'[X]] 1) = algebraMap R' Q r
    rw [IsScalarTower.algebraMap_apply R' R'[X] (Polynomial.PolyEval R' c),
      ← Algebra.TensorProduct.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply R' R'[X] (Polynomial.PolyEval R' c ⊗[R'[X]] B),
      AlgEquiv.commutes]
  · rw [Iso.refl_hom, Category.comp_id]; dsimp [isoRight, Spec.algebraMap]
    rw [← Spec.map_comp]; congr 1

end PolyEvalPullback
section WeightReesFamily

universe u v
variable {R : Type (max u v)} [CommRing R] {σ : Type v}

/-- The weight-Rees affine scheme family `π_{I, w} : Spec (I.WeightReesAlg w) ⟶ Spec R[X]` over the
affine line `Spec R[X]`, induced by the `R[X]`-algebra structure on `I.WeightReesAlg w`. -/
def weightReesFamily (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ) :
    Spec (.of (I.WeightReesAlg w)) ⟶ Spec (.of R[X]) :=
  Spec.algebraMap R[X] (I.WeightReesAlg w)

/-- Definitional unfolding of `AlgebraicGeometry.weightReesFamily`. -/
theorem weightReesFamily_def (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ) :
    weightReesFamily I w = Spec.algebraMap R[X] (I.WeightReesAlg w) := rfl

/-- Over any field `k`, the weight-Rees affine degeneration `weightReesFamily I w : Spec
(I.WeightReesAlg w) ⟶ Spec k[X]` is a flat morphism of schemes. -/
instance instFlatWeightReesFamily {k : Type (max u v)} [Field k]
    (I : Ideal (MvPolynomial σ k)) (w : σ → ℕ) : Flat (weightReesFamily I w) := by
  rw [weightReesFamily_def, Spec.algebraMap, Flat.SpecMap_iff, CommRingCat.hom_ofHom,
    RingHom.flat_algebraMap_iff]
  infer_instance

/-- Cartesian pullback square identifying the schematic fiber of `weightReesFamily I w` over any
evaluation point `c : R` (`Spec R ⟶ Spec R[X]` via `Polynomial.evalRingHom c`) with `Spec
(MvPolynomial σ R ⧸ K)` for `(I.weightReesIdeal w).map (Polynomial.evalRingHom (MvPolynomial.C c))
= K`. -/
theorem isPullback_weightReesFiber (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ) (c : R)
    (K : Ideal (MvPolynomial σ R))
    (hK : (I.weightReesIdeal w).map (Polynomial.evalRingHom (MvPolynomial.C c)) = K) :
    IsPullback (Spec.map (CommRingCat.ofHom (I.weightReesFiberHom w c K hK).toRingHom))
      (Spec.algebraMap R (MvPolynomial σ R ⧸ K)) (weightReesFamily I w)
      (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom c))) :=
  isPullback_of_polyEvalAlgEquiv c (I.weightReesFiberHom w c K hK).toRingHom
    (I.weightReesFiberAlgEquiv w c K hK) fun z ↦ by simp

/-- Cartesian pullback square identifying the schematic special fiber of `weightReesFamily I w`
over `t = 0` (`Spec R ⟶ Spec R[X]` via `Polynomial.evalRingHom 0`) with the weight-initial scheme
`Spec (MvPolynomial σ R ⧸ I.weightInitialIdeal w)`. -/
theorem isPullback_weightReesSpecialFiber (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ) :
    IsPullback (Spec.map (CommRingCat.ofHom (I.weightReesSpecialFiberHom w).toRingHom))
      (Spec.algebraMap R (MvPolynomial σ R ⧸ I.weightInitialIdeal w)) (weightReesFamily I w)
      (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0))) :=
  isPullback_weightReesFiber I w 0 (I.weightInitialIdeal w)
    (Ideal.map_evalRingHom_zero_C_weightReesIdeal I w)

/-- Cartesian pullback square identifying the schematic general fiber of `weightReesFamily I w`
over `t = 1` (`Spec R ⟶ Spec R[X]` via `Polynomial.evalRingHom 1`) with the original affine scheme
`Spec (MvPolynomial σ R ⧸ I)`. -/
theorem isPullback_weightReesGeneralFiber (I : Ideal (MvPolynomial σ R)) (w : σ → ℕ) :
    IsPullback (Spec.map (CommRingCat.ofHom (I.weightReesGeneralFiberHom w).toRingHom))
      (Spec.algebraMap R (MvPolynomial σ R ⧸ I)) (weightReesFamily I w)
      (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 1))) :=
  isPullback_weightReesFiber I w 1 I (Ideal.map_evalRingHom_one_C_weightReesIdeal I w)

end WeightReesFamily

end AlgebraicGeometry

end
