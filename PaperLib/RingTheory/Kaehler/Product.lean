/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Unramified.Basic
public import TauCeti.RingTheory.Kaehler.MapSemilinear

import PaperLib.RingTheory.Kaehler.Universal
import Mathlib.RingTheory.Kaehler.Polynomial
import TauCeti.RingTheory.Derivation.Idempotent

/-!
# Kähler Differentials of Direct Products and Orthogonal Idempotent Splittings

For a commutative ring `R` and an indexed family `(A i)_{i ∈ I}` of commutative `R`-algebras, the
Cartesian product `∀ i, A i` carries its pointwise `R`-algebra structure, and `∀ i, Ω[A i⁄R]`
carries its coordinatewise `(∀ i, A i)`-module structure compatible with `R`. Because every
derivation vanishes on idempotents in arbitrary characteristic, Kähler differentials admit
coordinate inclusions `Ω[A i⁄R] →ₗ[R] Ω[(∀ j, A j)⁄R]` whose coproduct map from
`⨁ i, Ω[A i⁄R]` is unconditionally injective for every index type `I`, and whose comparison map
into `∀ i, Ω[A i⁄R]` is an `(∀ i, A i)`-linear isomorphism when `I` is finite. Specializing
to binary products yields the `R`-linear isomorphism `Ω[(A × B)⁄R] ≃ₗ[R] Ω[A⁄R] × Ω[B⁄R]`,
factorwise splitting of `Algebra.FormallyUnramified`, and the orthogonal idempotent splitting
`Ω[S⁄R] ≃ₗ[R] Ω[(S ⧸ Ideal.span {1 - e})⁄R] × Ω[(S ⧸ Ideal.span {e})⁄R]`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.KaehlerDifferential.piDerivation`: the coordinatewise `R`-derivation
  `Derivation R (∀ i, A i) (∀ i, Ω[A i⁄R])` sending `x ↦ fun i ↦ D R (A i) (x i)`.
* `PaperLib.KaehlerDifferential.piComparison`: the `(∀ i, A i)`-linear comparison homomorphism
  into `∀ i, Ω[A i⁄R]` induced by `piDerivation`, evaluated at `i` by
  `mapSemilinear (Pi.evalAlgHom R A i)`.
* `PaperLib.KaehlerDifferential.piSinglePre`, `PaperLib.KaehlerDifferential.piSingle`: the
  pre-quotient lift and `i`-th coordinate `R`-linear differential inclusion
  `Ω[A i⁄R] →ₗ[R] Ω[(∀ j, A j)⁄R]` characterized on generators by
  `c • D R (A i) b ↦ Pi.single i c • D R (∀ j, A j) (Pi.single i b)`.
* `PaperLib.KaehlerDifferential.piEquiv`: the `(∀ i, A i)`-linear isomorphism
  `Ω[(∀ i, A i)⁄R] ≃ₗ[∀ i, A i] ∀ i, Ω[A i⁄R]` for `[Finite I]`.
* `PaperLib.KaehlerDifferential.prodInlPre`, `PaperLib.KaehlerDifferential.prodInl`,
  `PaperLib.KaehlerDifferential.prodInrPre`, `PaperLib.KaehlerDifferential.prodInr`,
  `PaperLib.KaehlerDifferential.prodEquiv`: left/right pre-quotient lifts, differential
  inclusions, and the binary product `R`-linear isomorphism
  `Ω[(A × B)⁄R] ≃ₗ[R] Ω[A⁄R] × Ω[B⁄R]`.
* `PaperLib.KaehlerDifferential.idempotentQuotientProdEquiv`: the `R`-linear splitting of
  `Ω[S⁄R]` into `Ω[(S ⧸ Ideal.span {1 - e})⁄R] × Ω[(S ⧸ Ideal.span {e})⁄R]` for an idempotent
  `e : S`.

## Main results

* `PaperLib.KaehlerDifferential.piComparison_apply`,
  `PaperLib.KaehlerDifferential.piComparison_piSingle_same`,
  `PaperLib.KaehlerDifferential.piComparison_piSingle_of_ne`: evaluation of `piComparison` via
  semilinear coordinate projections and orthogonality with `piSingle`.
* `PaperLib.KaehlerDifferential.piDirectSum_injective`: unconditional injectivity of the induced
  coproduct map `(⨁ i, Ω[A i⁄R]) →ₗ[R] Ω[(∀ i, A i)⁄R]` for arbitrary index types `I`.
* `PaperLib.KaehlerDifferential.piEquiv_D`, `PaperLib.KaehlerDifferential.piEquiv_symm_apply`,
  `PaperLib.KaehlerDifferential.piEquiv_symm_single`: generator and inverse formulas for
  `piEquiv`.
* `PaperLib.KaehlerDifferential.prodEquiv_D`, `PaperLib.KaehlerDifferential.prodEquiv_smul`,
  `PaperLib.KaehlerDifferential.prodEquiv_symm_inl`,
  `PaperLib.KaehlerDifferential.prodEquiv_symm_inr`: generator, scalar, and inverse formulas for
  `prodEquiv`.
* `PaperLib.KaehlerDifferential.fst_idempotentQuotientProdEquiv`,
  `PaperLib.KaehlerDifferential.snd_idempotentQuotientProdEquiv`,
  `PaperLib.KaehlerDifferential.idempotentQuotientProdEquiv_D`: quotient-map and generator
  identities for the orthogonal idempotent splitting.
* `PaperLib.Algebra.FormallyUnramified.prod_iff`,
  `PaperLib.Algebra.FormallyUnramified.prod`: factorwise characterization and scoped instance for
  formal unramifiedness of `A × B` over `R`.
* `PaperLib.Algebra.FormallyUnramified.int_prod_int`,
  `PaperLib.Algebra.FormallyUnramified.not_int_polynomial_prod_int`,
  `PaperLib.KaehlerDifferential.D_int_polynomial_prod_int_X_ne_zero_and_one_eq_zero`: separation
  witnesses over `ℤ` comparing `ℤ × ℤ` with `ℤ[X] × ℤ`.

## References

* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press,
  Ch. 9, §25, doi:10.1017/CBO9781139171762, ISBN 9781139171762.
* [D. Eisenbud, *Commutative algebra*][Eisenbud1995] (1995), Graduate Texts in Mathematics,
  Springer, New York, Ch. 16, doi:10.1007/978-1-4612-5350-1, ISBN 978-0-387-94268-1.
* [The Stacks Project Authors, *Stacks Project*][stacks-project] (2018), Tags 00UM (module of
  differentials) and 00US (unramified morphisms).

## Tags

Kähler differentials, direct product, orthogonal idempotent, formally unramified
-/

public noncomputable section

open scoped DirectSum
open Polynomial

namespace PaperLib

namespace KaehlerDifferential

open _root_.KaehlerDifferential

section PrivateHelpers

private theorem idempotent_smul_D_eq {R T : Type*} [CommRing R] [CommRing T] [Algebra R T]
    {e x : T} (he : D R T e = 0) (hx : e * x = x) :
    e • D R T x = D R T x := by
  have hleib := (D R T).leibniz e x
  rw [hx, he, smul_zero, add_zero] at hleib
  exact hleib.symm

private theorem quotKerTotalEquiv_symm_smul_D (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] (c b : S) :
    (quotKerTotalEquiv R S).symm (c • D R S b) = Submodule.Quotient.mk (Finsupp.single b c) := by
  rw [map_smul]
  have hd := congr($(quotKerTotalEquiv_symm_comp_D R S) b)
  change (quotKerTotalEquiv R S).symm (D R S b) = derivationQuotKerTotal R S b at hd
  rw [hd, derivationQuotKerTotal_apply, ← Submodule.mkQ_apply, ← LinearMap.map_smul,
    Finsupp.smul_single_one]

private theorem pre_smul_eq {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (φ : S → T) (hmul : ∀ x y : S, φ (x * y) = φ x * φ y)
    (pre : (S →₀ S) →ₗ[R] Ω[T⁄R])
    (hpre : ∀ b c : S, pre (Finsupp.single b c) = φ c • D R T (φ b))
    (s : S) (f : S →₀ S) :
    pre (s • f) = φ s • pre f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => rw [smul_add, map_add, map_add, smul_add, ih₁, ih₂]
  | single b c => rw [Finsupp.smul_single, smul_eq_mul, hpre, hpre, hmul, mul_smul]

private theorem pre_eq_zero_of_mem_kerTotal {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (φ : S → T) (e : T) (hDe : D R T e = 0)
    (hadd : ∀ x y : S, φ (x + y) = φ x + φ y) (hmul : ∀ x y : S, φ (x * y) = φ x * φ y)
    (h1 : ∀ a : S, φ 1 • D R T (φ a) = D R T (φ a))
    (hR : ∀ r : R, φ (algebraMap R S r) = r • e) (pre : (S →₀ S) →ₗ[R] Ω[T⁄R])
    (hpre : ∀ b c : S, pre (Finsupp.single b c) = φ c • D R T (φ b))
    (hsmul : ∀ (s : S) (g : S →₀ S), pre (s • g) = φ s • pre g)
    {f : S →₀ S} (hf : f ∈ kerTotal R S) :
    pre f = 0 := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    rcases hg with (⟨⟨x, y⟩, rfl⟩ | ⟨⟨x, y⟩, rfl⟩) | ⟨r, rfl⟩
    · rw [map_sub, map_add, hpre, hpre, hpre, h1, h1, h1, hadd, map_add, sub_self]
    · rw [map_sub, map_add, hpre, hpre, hpre, h1, hmul, Derivation.leibniz, add_comm, sub_self]
    · rw [hpre, hR, (D R T).map_smul, hDe, smul_zero, smul_zero]
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
  | smul s _ _ ih => rw [hsmul, ih, smul_zero]

private theorem ext_addMonoidHom_on_smul_D {R S M : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommMonoid M] {f g : Ω[S⁄R] →+ M}
    (hgen : ∀ c b : S, f (c • D R S b) = g (c • D R S b)) (ω : Ω[S⁄R]) :
    f ω = g ω := by
  obtain ⟨u, rfl⟩ := linearCombination_surjective R S ω
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
  | single b c => rw [Finsupp.linearCombination_single, hgen]

private theorem ext_smul_on_smul_D {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (σ : Ω[S⁄R] →ₗ[R] Ω[T⁄R]) (x : T) (s : S)
    (hgen : ∀ c b : S, x • σ (c • D R S b) = σ (s • (c • D R S b))) (ω : Ω[S⁄R]) :
    x • σ ω = σ (s • ω) :=
  ext_addMonoidHom_on_smul_D
    (f := { toFun := fun η ↦ x • σ η
            map_zero' := by simp
            map_add' := fun η₁ η₂ ↦ by simp [smul_add] })
    (g := { toFun := fun η ↦ σ (s • η)
            map_zero' := by simp
            map_add' := fun η₁ η₂ ↦ by simp [smul_add] })
    hgen ω

end PrivateHelpers

/-! ### Indexed product differential comparison map and coordinate inclusions -/

section Pi

variable (R : Type*) {I : Type*} (A : I → Type*)
  [CommRing R] [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]

/-- The coordinatewise `R`-derivation `(∀ i, A i) → ∀ i, Ω[A i⁄R]` sending `x` to
`fun i ↦ D R (A i) (x i)`. -/
def piDerivation : Derivation R (∀ i, A i) (∀ i, Ω[A i⁄R]) where
  toFun x i := D R (A i) (x i)
  map_add' x y := by ext i; exact (D R (A i)).map_add (x i) (y i)
  map_smul' r x := by ext i; exact (D R (A i)).map_smul r (x i)
  map_one_eq_zero' := by ext i; exact (D R (A i)).map_one_eq_zero
  leibniz' x y := by ext i; exact (D R (A i)).leibniz (x i) (y i)

/-- Definitional characterization of `piDerivation R A` as the coordinatewise universal
derivation. -/
theorem piDerivation_def :
    (piDerivation R A : (∀ i, A i) → ∀ i, Ω[A i⁄R]) = fun x i ↦ D R (A i) (x i) := by
  rfl

/-- Evaluating `piDerivation R A x` at coordinate `i` yields `D R (A i) (x i)`. -/
@[simp, grind =]
theorem piDerivation_apply (x : ∀ i, A i) (i : I) :
    piDerivation R A x i = D R (A i) (x i) := by
  rfl

/-- The `(∀ i, A i)`-linear product differential comparison homomorphism
`Ω[(∀ i, A i)⁄R] →ₗ[∀ i, A i] ∀ i, Ω[A i⁄R]` induced by `piDerivation R A`. -/
def piComparison : Ω[(∀ i, A i)⁄R] →ₗ[∀ i, A i] ∀ i, Ω[A i⁄R] :=
  (piDerivation R A).liftKaehlerDifferential

/-- Definitional unfolding of `piComparison R A` as `(piDerivation R A).liftKaehlerDifferential`. -/
theorem piComparison_def :
    piComparison R A = (piDerivation R A).liftKaehlerDifferential := by
  rfl

/-- Applying `piComparison R A` to `D R (∀ i, A i) x` yields the coordinatewise differential
`fun i ↦ D R (A i) (x i)`. -/
@[simp, grind =]
theorem piComparison_D (x : ∀ i, A i) :
    piComparison R A (D R (∀ i, A i) x) = fun i ↦ D R (A i) (x i) :=
  (piDerivation R A).liftKaehlerDifferential_comp_D x

/-- Evaluating `piComparison R A ω` at coordinate `i` agrees with semilinear pullback of `ω` along
the coordinate evaluation algebra homomorphism `Pi.evalAlgHom R A i`. -/
@[simp, grind =]
theorem piComparison_apply (ω : Ω[(∀ i, A i)⁄R]) (i : I) :
    piComparison R A ω i = mapSemilinear (Pi.evalAlgHom R A i) ω := by
  induction (span_range_derivation R (∀ j, A j) ▸ Submodule.mem_top :
      ω ∈ Submodule.span (∀ j, A j) (Set.range (D R (∀ j, A j))))
    using Submodule.span_induction with
  | mem _ hω =>
    obtain ⟨x, rfl⟩ := hω
    rw [piComparison_D, mapSemilinear_D, Pi.evalAlgHom_apply]
  | zero => rw [map_zero, Pi.zero_apply, map_zero]
  | add _ _ _ _ ih₁ ih₂ => rw [map_add, Pi.add_apply, map_add, ih₁, ih₂]
  | smul x _ _ ih =>
    rw [LinearMap.map_smul, Pi.smul_apply', mapSemilinear_smul, Pi.evalAlgHom_apply, ih]

/-- The universal derivation on `∀ j, A j` vanishes on the `i`-th standard idempotent
`Pi.single i 1`. -/
@[scoped simp, scoped grind =]
theorem D_piSingle_one [DecidableEq I] (i : I) :
    D R (∀ j, A j) (Pi.single i (1 : A i)) = 0 := by
  apply (D R (∀ j, A j)).apply_eq_zero_of_isIdempotentElem
  rw [IsIdempotentElem, ← Pi.single_mul, mul_one]

/-- The `i`-th standard idempotent `Pi.single i 1` absorbs differentials supported in coordinate
`i`: `Pi.single i 1 • D (Pi.single i a) = D (Pi.single i a)`. -/
@[scoped simp, scoped grind =]
theorem piSingle_one_smul_D_piSingle [DecidableEq I] (i : I) (a : A i) :
    Pi.single i (1 : A i) • D R (∀ j, A j) (Pi.single i a) =
      D R (∀ j, A j) (Pi.single i a) :=
  idempotent_smul_D_eq (D_piSingle_one R A i) (by rw [← Pi.single_mul, one_mul])

/-- Pre-quotient `R`-linear lift `(A i →₀ A i) →ₗ[R] Ω[(∀ j, A j)⁄R]` sending
`Finsupp.single b c` to `Pi.single i c • D R (∀ j, A j) (Pi.single i b)`. -/
def piSinglePre [DecidableEq I] (i : I) : (A i →₀ A i) →ₗ[R] Ω[(∀ j, A j)⁄R] :=
  Finsupp.lsum R fun b ↦
    { toFun := fun c ↦ Pi.single i c • D R (∀ j, A j) (Pi.single i b)
      map_add' := fun c₁ c₂ ↦ by rw [Pi.single_add, add_smul]
      map_smul' := fun r c ↦ by
        rw [Pi.single_smul, RingHom.id_apply, IsScalarTower.smul_assoc] }

/-- Evaluating `piSinglePre R A i` on a basis generator `Finsupp.single b c`. -/
@[simp, grind =]
theorem piSinglePre_single [DecidableEq I] (i : I) (b c : A i) :
    piSinglePre R A i (Finsupp.single b c) =
      Pi.single i c • D R (∀ j, A j) (Pi.single i b) :=
  Finsupp.lsum_single _ _ _ _

private theorem piSinglePre_smul [DecidableEq I] (i : I) (s : A i) (f : A i →₀ A i) :
    piSinglePre R A i (s • f) = Pi.single i s • piSinglePre R A i f :=
  pre_smul_eq (Pi.single i) (fun _ _ ↦ Pi.single_mul i _ _) (piSinglePre R A i)
    (piSinglePre_single R A i) s f

/-- The pre-quotient coordinate map `piSinglePre R A i` annihilates the Kähler relation submodule
`kerTotal R (A i)`. -/
theorem piSinglePre_eq_zero_of_mem_kerTotal [DecidableEq I] (i : I)
    {f : A i →₀ A i} (hf : f ∈ kerTotal R (A i)) :
    piSinglePre R A i f = 0 :=
  pre_eq_zero_of_mem_kerTotal (Pi.single i) (Pi.single i (1 : A i)) (D_piSingle_one R A i)
    (Pi.single_add i) (fun _ _ ↦ Pi.single_mul i _ _) (piSingle_one_smul_D_piSingle R A i)
    (fun r ↦ by rw [Algebra.algebraMap_eq_smul_one, Pi.single_smul])
    (piSinglePre R A i) (piSinglePre_single R A i) (piSinglePre_smul R A i) hf

/-- The `i`-th coordinate `R`-linear differential inclusion into `Ω[(∀ j, A j)⁄R]`, sending
`c • D R (A i) b` to `Pi.single i c • D R (∀ j, A j) (Pi.single i b)`. -/
def piSingle (i : I) : Ω[A i⁄R] →ₗ[R] Ω[(∀ j, A j)⁄R] := by
  classical
  exact (((kerTotal R (A i)).restrictScalars R).liftQ (piSinglePre R A i) fun _ hf ↦
    LinearMap.mem_ker.mpr
      (piSinglePre_eq_zero_of_mem_kerTotal R A i
        ((Submodule.restrictScalars_mem _ _ _).mp hf))).comp
    (((Submodule.Quotient.restrictScalarsEquiv R (kerTotal R (A i))).symm.toLinearMap).comp
      ((quotKerTotalEquiv R (A i)).symm.toLinearMap.restrictScalars R))

/-- Explicit quotient-lift formula for `piSingle R A i` with respect to any `[DecidableEq I]`
instance. -/
theorem piSingle_def [DecidableEq I] (i : I) :
    piSingle R A i =
      (((kerTotal R (A i)).restrictScalars R).liftQ (piSinglePre R A i) fun _ hf ↦
        LinearMap.mem_ker.mpr
          (piSinglePre_eq_zero_of_mem_kerTotal R A i
            ((Submodule.restrictScalars_mem _ _ _).mp hf))).comp
        (((Submodule.Quotient.restrictScalarsEquiv R (kerTotal R (A i))).symm.toLinearMap).comp
          ((quotKerTotalEquiv R (A i)).symm.toLinearMap.restrictScalars R)) := by
  dsimp only [piSingle]
  have hdec : Classical.decEq I = ‹DecidableEq I› := Subsingleton.elim _ _
  cases hdec
  rfl

/-- Action of `piSingle R A i` on a scaled generator `c • D R (A i) b`. -/
@[simp, grind =]
theorem piSingle_smul_D [DecidableEq I] (i : I) (c b : A i) :
    piSingle R A i (c • D R (A i) b) = Pi.single i c • D R (∀ j, A j) (Pi.single i b) := by
  rw [piSingle_def, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, quotKerTotalEquiv_symm_smul_D,
    Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.liftQ_apply, piSinglePre_single]

/-- Action of `piSingle R A i` on a universal generator `D R (A i) b`. -/
@[simp, grind =]
theorem piSingle_D [DecidableEq I] (i : I) (b : A i) :
    piSingle R A i (D R (A i) b) = D R (∀ j, A j) (Pi.single i b) := by
  rw [← one_smul (A i) (D R (A i) b), piSingle_smul_D, piSingle_one_smul_D_piSingle]

/-- Scalar multiplication by `x : ∀ j, A j` on `piSingle R A i ω` acts through the `i`-th
coordinate `x i`. -/
theorem smul_piSingle (i : I) (x : ∀ j, A j) (ω : Ω[A i⁄R]) :
    x • piSingle R A i ω = piSingle R A i (x i • ω) := by
  classical
  refine ext_smul_on_smul_D (piSingle R A i) x (x i) (fun c b ↦ ?_) ω
  have hmul : x * Pi.single i c = Pi.single i (x i * c) := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Pi.single_eq_of_ne hj]
  rw [piSingle_smul_D, smul_smul, hmul, smul_smul, piSingle_smul_D]

/-- Pulling `piSingle R A i ω` back along the `i`-th evaluation map `Pi.evalAlgHom R A i` recovers
`ω`. -/
@[simp, grind =]
theorem mapSemilinear_evalAlgHom_piSingle_same (i : I) (ω : Ω[A i⁄R]) :
    mapSemilinear (Pi.evalAlgHom R A i) (piSingle R A i ω) = ω := by
  classical
  refine ext_addMonoidHom_on_smul_D
    (f := ((mapSemilinear (Pi.evalAlgHom R A i)).toAddMonoidHom.comp
      (piSingle R A i).toAddMonoidHom))
    (g := AddMonoidHom.id _) (fun c b ↦ ?_) ω
  change mapSemilinear (Pi.evalAlgHom R A i) (piSingle R A i (c • D R (A i) b)) = c • D R (A i) b
  rw [piSingle_smul_D, mapSemilinear_smul, mapSemilinear_D, Pi.evalAlgHom_apply,
    Pi.evalAlgHom_apply, Pi.single_eq_same, Pi.single_eq_same]

/-- Evaluating `piComparison R A` at coordinate `i` retracts `piSingle R A i`. -/
@[grind =]
theorem piComparison_piSingle_same (i : I) (ω : Ω[A i⁄R]) :
    piComparison R A (piSingle R A i ω) i = ω := by
  rw [piComparison_apply, mapSemilinear_evalAlgHom_piSingle_same]

/-- Evaluating `piComparison R A (piSingle R A i ω)` at any coordinate `j ≠ i` yields `0`. -/
theorem piComparison_piSingle_of_ne {i j : I} (hij : j ≠ i) (ω : Ω[A i⁄R]) :
    piComparison R A (piSingle R A i ω) j = 0 := by
  classical
  rw [piComparison_apply]
  refine ext_addMonoidHom_on_smul_D
    (f := ((mapSemilinear (Pi.evalAlgHom R A j)).toAddMonoidHom.comp
      (piSingle R A i).toAddMonoidHom))
    (g := (0 : Ω[A i⁄R] →+ Ω[A j⁄R])) (fun c b ↦ ?_) ω
  change mapSemilinear (Pi.evalAlgHom R A j) (piSingle R A i (c • D R (A i) b)) = 0
  rw [piSingle_smul_D, mapSemilinear_smul, mapSemilinear_D, Pi.evalAlgHom_apply,
    Pi.evalAlgHom_apply, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij, zero_smul]

/-- For an arbitrary index set `I`, the `R`-linear direct-sum homomorphism
`DirectSum.toModule R I _ (piSingle R A)` into `Ω[(∀ i, A i)⁄R]` is injective. -/
theorem piDirectSum_injective [DecidableEq I] :
    Function.Injective (DirectSum.toModule R I Ω[(∀ i, A i)⁄R] (piSingle R A)) := by
  have hcomp : ∀ (f : ⨁ i, Ω[A i⁄R]) (j : I),
      piComparison R A (DirectSum.toModule R I Ω[(∀ i, A i)⁄R] (piSingle R A) f) j = f j := by
    intro f j
    induction f using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero, Pi.zero_apply, DirectSum.zero_apply]
    | of i ω =>
      rw [← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
      by_cases hj : j = i
      · subst hj
        rw [piComparison_piSingle_same, DirectSum.lof_eq_of, DirectSum.of_eq_same]
      · rw [piComparison_piSingle_of_ne R A hj, DirectSum.lof_eq_of,
          DirectSum.of_eq_of_ne (β := fun k ↦ Ω[A k⁄R]) i j ω hj]
    | add x y ihx ihy =>
      rw [map_add, map_add, Pi.add_apply, DirectSum.add_apply, ihx, ihy]
  intro f g hfg
  ext j
  rw [← hcomp f j, ← hcomp g j, hfg]

end Pi

/-! ### Finite-product isomorphism of Kähler differentials -/

section FinitePi

private theorem piComparison_sum_piSingle {R : Type*} {I : Type*} [Fintype I]
    (A : I → Type*) [CommRing R] [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    (ω : ∀ i, Ω[A i⁄R]) :
    piComparison R A (∑ i, piSingle R A i (ω i)) = ω := by
  ext j
  simp only [map_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · exact piComparison_piSingle_same R A j (ω j)
  · intro i _ hij
    exact piComparison_piSingle_of_ne R A hij.symm (ω i)
  · intro hj
    exact absurd (Finset.mem_univ j) hj

variable (R : Type*) {I : Type*} [Finite I] (A : I → Type*)
  [CommRing R] [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]

/-- When `I` is finite, `piComparison R A` is an `(∀ i, A i)`-linear isomorphism onto
`∀ i, Ω[A i⁄R]` with inverse `fun ω ↦ ∑ i, piSingle R A i (ω i)`. -/
def piEquiv : Ω[(∀ i, A i)⁄R] ≃ₗ[∀ i, A i] ∀ i, Ω[A i⁄R] :=
  let _ := Fintype.ofFinite I
  LinearEquiv.ofLinearMap (piComparison R A)
    { toFun := fun ω ↦ ∑ i, piSingle R A i (ω i)
      map_add' := fun ω₁ ω₂ ↦ by simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun x ω ↦ by
        simp only [RingHom.id_apply, Pi.smul_apply', Finset.smul_sum, smul_piSingle] }
    (by
      ext ω j
      exact congrFun (piComparison_sum_piSingle A ω) j)
    (by
      apply Derivation.liftKaehlerDifferential_unique
      ext x
      classical
      change (∑ i, piSingle R A i (piComparison R A (D R (∀ i, A i) x) i)) = D R (∀ i, A i) x
      simp only [piComparison_D, piSingle_D]
      rw [← map_sum (D R (∀ i, A i)), Finset.univ_sum_single])

/-- The underlying `(∀ i, A i)`-linear map of `piEquiv R A` is `piComparison R A`. -/
theorem piEquiv_def :
    (piEquiv R A).toLinearMap = piComparison R A := by
  rfl

/-- Pointwise evaluation of `piEquiv R A` agrees with `piComparison R A`. -/
@[simp, grind =]
theorem piEquiv_apply (ω : Ω[(∀ i, A i)⁄R]) :
    piEquiv R A ω = piComparison R A ω := by
  rfl

/-- Applying `piEquiv R A` to `D R (∀ i, A i) x` yields `fun i ↦ D R (A i) (x i)`. -/
@[grind =]
theorem piEquiv_D (x : ∀ i, A i) :
    piEquiv R A (D R (∀ i, A i) x) = fun i ↦ D R (A i) (x i) :=
  piComparison_D R A x

end FinitePi

section FintypePi

variable (R : Type*) {I : Type*} [Fintype I] (A : I → Type*)
  [CommRing R] [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]

/-- Explicit finite-sum formula for the inverse of `piEquiv R A` over `[Fintype I]`. -/
theorem piEquiv_symm_apply (ω : ∀ i, Ω[A i⁄R]) :
    (piEquiv R A).symm ω = ∑ i, piSingle R A i (ω i) :=
  (piEquiv R A).injective (by
    rw [LinearEquiv.apply_symm_apply, piEquiv_apply, piComparison_sum_piSingle])

end FintypePi

section FiniteDecidablePi

variable (R : Type*) {I : Type*} [Finite I] [DecidableEq I] (A : I → Type*)
  [CommRing R] [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]

/-- The inverse of `piEquiv R A` sends a single-coordinate tuple `Pi.single i ω` to
`piSingle R A i ω`. -/
@[simp, grind =]
theorem piEquiv_symm_single (i : I) (ω : Ω[A i⁄R]) :
    (piEquiv R A).symm (Pi.single i ω) = piSingle R A i ω := by
  cases nonempty_fintype I
  rw [piEquiv_symm_apply, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji, map_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

end FiniteDecidablePi

/-! ### Binary product decomposition of Kähler differentials -/

section Prod

variable (R A B : Type*) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

private theorem mapSemilinear_smul_base {S T : Type*} [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (f : S →ₐ[R] T) (r : R) (ω : Ω[S⁄R]) :
    mapSemilinear f (r • ω) = r • mapSemilinear f ω := by
  rw [← IsScalarTower.algebraMap_smul S r ω, mapSemilinear_smul, AlgHom.commutes,
    IsScalarTower.algebraMap_smul]

/-- The universal derivation on `A × B` vanishes on the left idempotent `(1, 0)`. -/
@[scoped simp, scoped grind =]
theorem D_prod_one_zero : D R (A × B) (1, 0) = 0 := by
  apply (D R (A × B)).apply_eq_zero_of_isIdempotentElem
  ext <;> simp

/-- The universal derivation on `A × B` vanishes on the right idempotent `(0, 1)`. -/
@[scoped simp, scoped grind =]
theorem D_prod_zero_one : D R (A × B) (0, 1) = 0 := by
  apply (D R (A × B)).apply_eq_zero_of_isIdempotentElem
  ext <;> simp

private theorem prod_one_zero_smul_D (a : A) :
    ((1 : A), (0 : B)) • D R (A × B) (a, 0) = D R (A × B) (a, 0) :=
  idempotent_smul_D_eq (D_prod_one_zero R A B) (by ext <;> simp)

private theorem prod_zero_one_smul_D (b : B) :
    ((0 : A), (1 : B)) • D R (A × B) (0, b) = D R (A × B) (0, b) :=
  idempotent_smul_D_eq (D_prod_zero_one R A B) (by ext <;> simp)

/-- Pre-quotient left factor `R`-linear lift `(A →₀ A) →ₗ[R] Ω[(A × B)⁄R]`. -/
def prodInlPre : (A →₀ A) →ₗ[R] Ω[(A × B)⁄R] :=
  Finsupp.lsum R fun a ↦
    { toFun := fun c ↦ ((c, (0 : B)) : A × B) • D R (A × B) (a, 0)
      map_add' := fun c₁ c₂ ↦ by
        have hadd : ((c₁ + c₂, (0 : B)) : A × B) = (c₁, 0) + (c₂, 0) := by ext <;> simp
        rw [hadd, add_smul]
      map_smul' := fun r c ↦ by
        have hsmul : ((r • c, (0 : B)) : A × B) = r • (c, 0) := by ext <;> simp
        rw [hsmul, RingHom.id_apply, IsScalarTower.smul_assoc] }

/-- Evaluating `prodInlPre R A B` on a basis generator `Finsupp.single a c`. -/
@[simp, grind =]
theorem prodInlPre_single (a c : A) :
    prodInlPre R A B (Finsupp.single a c) = ((c, (0 : B)) : A × B) • D R (A × B) (a, 0) :=
  Finsupp.lsum_single _ _ _ _

private theorem prodInlPre_smul (s : A) (f : A →₀ A) :
    prodInlPre R A B (s • f) = ((s, (0 : B)) : A × B) • prodInlPre R A B f :=
  pre_smul_eq (fun a : A ↦ ((a, (0 : B)) : A × B)) (fun _ _ ↦ by ext <;> simp)
    (prodInlPre R A B) (prodInlPre_single R A B) s f

/-- The pre-quotient left factor map `prodInlPre R A B` annihilates `kerTotal R A`. -/
theorem prodInlPre_eq_zero_of_mem_kerTotal {f : A →₀ A} (hf : f ∈ kerTotal R A) :
    prodInlPre R A B f = 0 :=
  pre_eq_zero_of_mem_kerTotal (fun a : A ↦ ((a, (0 : B)) : A × B)) ((1 : A), (0 : B))
    (D_prod_one_zero R A B) (fun _ _ ↦ by ext <;> simp) (fun _ _ ↦ by ext <;> simp)
    (prod_one_zero_smul_D R A B)
    (fun r ↦ by ext <;> simp [Algebra.algebraMap_eq_smul_one])
    (prodInlPre R A B) (prodInlPre_single R A B) (prodInlPre_smul R A B) hf

/-- Left factor `R`-linear differential inclusion `Ω[A⁄R] →ₗ[R] Ω[(A × B)⁄R]` sending
`c • D R A a` to `(c, 0) • D R (A × B) (a, 0)`. -/
def prodInl : Ω[A⁄R] →ₗ[R] Ω[(A × B)⁄R] :=
  (((kerTotal R A).restrictScalars R).liftQ (prodInlPre R A B) fun _ hf ↦
    LinearMap.mem_ker.mpr
      (prodInlPre_eq_zero_of_mem_kerTotal R A B
        ((Submodule.restrictScalars_mem _ _ _).mp hf))).comp
    (((Submodule.Quotient.restrictScalarsEquiv R (kerTotal R A)).symm.toLinearMap).comp
      ((quotKerTotalEquiv R A).symm.toLinearMap.restrictScalars R))

/-- Definitional quotient-lift formula for `prodInl R A B`. -/
theorem prodInl_def :
    prodInl R A B =
      (((kerTotal R A).restrictScalars R).liftQ (prodInlPre R A B) fun _ hf ↦
        LinearMap.mem_ker.mpr
          (prodInlPre_eq_zero_of_mem_kerTotal R A B
            ((Submodule.restrictScalars_mem _ _ _).mp hf))).comp
        (((Submodule.Quotient.restrictScalarsEquiv R (kerTotal R A)).symm.toLinearMap).comp
          ((quotKerTotalEquiv R A).symm.toLinearMap.restrictScalars R)) := by
  rfl

/-- Action of `prodInl R A B` on a scaled generator `c • D R A a`. -/
@[simp, grind =]
theorem prodInl_smul_D (c a : A) :
    prodInl R A B (c • D R A a) = ((c, (0 : B)) : A × B) • D R (A × B) (a, 0) := by
  rw [prodInl_def, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, quotKerTotalEquiv_symm_smul_D,
    Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.liftQ_apply, prodInlPre_single]

/-- Action of `prodInl R A B` on a universal generator `D R A a`. -/
@[simp, grind =]
theorem prodInl_D (a : A) :
    prodInl R A B (D R A a) = D R (A × B) (a, 0) := by
  rw [← one_smul A (D R A a), prodInl_smul_D, prod_one_zero_smul_D]

/-- Pre-quotient right factor `R`-linear lift `(B →₀ B) →ₗ[R] Ω[(A × B)⁄R]`. -/
def prodInrPre : (B →₀ B) →ₗ[R] Ω[(A × B)⁄R] :=
  Finsupp.lsum R fun b ↦
    { toFun := fun c ↦ (((0 : A), c) : A × B) • D R (A × B) (0, b)
      map_add' := fun c₁ c₂ ↦ by
        have hadd : (((0 : A), c₁ + c₂) : A × B) = (0, c₁) + (0, c₂) := by ext <;> simp
        rw [hadd, add_smul]
      map_smul' := fun r c ↦ by
        have hsmul : (((0 : A), r • c) : A × B) = r • (0, c) := by ext <;> simp
        rw [hsmul, RingHom.id_apply, IsScalarTower.smul_assoc] }

/-- Evaluating `prodInrPre R A B` on a basis generator `Finsupp.single b c`. -/
@[simp, grind =]
theorem prodInrPre_single (b c : B) :
    prodInrPre R A B (Finsupp.single b c) = (((0 : A), c) : A × B) • D R (A × B) (0, b) :=
  Finsupp.lsum_single _ _ _ _

private theorem prodInrPre_smul (s : B) (f : B →₀ B) :
    prodInrPre R A B (s • f) = (((0 : A), s) : A × B) • prodInrPre R A B f :=
  pre_smul_eq (fun b : B ↦ (((0 : A), b) : A × B)) (fun _ _ ↦ by ext <;> simp)
    (prodInrPre R A B) (prodInrPre_single R A B) s f

/-- The pre-quotient right factor map `prodInrPre R A B` annihilates `kerTotal R B`. -/
theorem prodInrPre_eq_zero_of_mem_kerTotal {f : B →₀ B} (hf : f ∈ kerTotal R B) :
    prodInrPre R A B f = 0 :=
  pre_eq_zero_of_mem_kerTotal (fun b : B ↦ (((0 : A), b) : A × B)) ((0 : A), (1 : B))
    (D_prod_zero_one R A B) (fun _ _ ↦ by ext <;> simp) (fun _ _ ↦ by ext <;> simp)
    (prod_zero_one_smul_D R A B)
    (fun r ↦ by ext <;> simp [Algebra.algebraMap_eq_smul_one])
    (prodInrPre R A B) (prodInrPre_single R A B) (prodInrPre_smul R A B) hf

/-- Right factor `R`-linear differential inclusion `Ω[B⁄R] →ₗ[R] Ω[(A × B)⁄R]` sending
`c • D R B b` to `(0, c) • D R (A × B) (0, b)`. -/
def prodInr : Ω[B⁄R] →ₗ[R] Ω[(A × B)⁄R] :=
  (((kerTotal R B).restrictScalars R).liftQ (prodInrPre R A B) fun _ hf ↦
    LinearMap.mem_ker.mpr
      (prodInrPre_eq_zero_of_mem_kerTotal R A B
        ((Submodule.restrictScalars_mem _ _ _).mp hf))).comp
    (((Submodule.Quotient.restrictScalarsEquiv R (kerTotal R B)).symm.toLinearMap).comp
      ((quotKerTotalEquiv R B).symm.toLinearMap.restrictScalars R))

/-- Definitional quotient-lift formula for `prodInr R A B`. -/
theorem prodInr_def :
    prodInr R A B =
      (((kerTotal R B).restrictScalars R).liftQ (prodInrPre R A B) fun _ hf ↦
        LinearMap.mem_ker.mpr
          (prodInrPre_eq_zero_of_mem_kerTotal R A B
            ((Submodule.restrictScalars_mem _ _ _).mp hf))).comp
        (((Submodule.Quotient.restrictScalarsEquiv R (kerTotal R B)).symm.toLinearMap).comp
          ((quotKerTotalEquiv R B).symm.toLinearMap.restrictScalars R)) := by
  rfl

/-- Action of `prodInr R A B` on a scaled generator `c • D R B b`. -/
@[simp, grind =]
theorem prodInr_smul_D (c b : B) :
    prodInr R A B (c • D R B b) = (((0 : A), c) : A × B) • D R (A × B) (0, b) := by
  rw [prodInr_def, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, quotKerTotalEquiv_symm_smul_D,
    Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.liftQ_apply, prodInrPre_single]

/-- Action of `prodInr R A B` on a universal generator `D R B b`. -/
@[simp, grind =]
theorem prodInr_D (b : B) :
    prodInr R A B (D R B b) = D R (A × B) (0, b) := by
  rw [← one_smul B (D R B b), prodInr_smul_D, prod_zero_one_smul_D]

/-- Scalar multiplication by `x : A × B` on `prodInl R A B ω` acts through `x.1`. -/
theorem smul_prodInl (x : A × B) (ω : Ω[A⁄R]) :
    x • prodInl R A B ω = prodInl R A B (x.1 • ω) := by
  refine ext_smul_on_smul_D (prodInl R A B) x x.1 (fun c a ↦ ?_) ω
  have hmul : x * (c, 0) = (x.1 * c, 0) := by ext <;> simp
  rw [prodInl_smul_D, smul_smul, hmul, smul_smul, prodInl_smul_D]

/-- Scalar multiplication by `x : A × B` on `prodInr R A B ω` acts through `x.2`. -/
theorem smul_prodInr (x : A × B) (ω : Ω[B⁄R]) :
    x • prodInr R A B ω = prodInr R A B (x.2 • ω) := by
  refine ext_smul_on_smul_D (prodInr R A B) x x.2 (fun c b ↦ ?_) ω
  have hmul : x * (0, c) = (0, x.2 * c) := by ext <;> simp
  rw [prodInr_smul_D, smul_smul, hmul, smul_smul, prodInr_smul_D]

/-- Projecting `prodInl R A B ω` along `AlgHom.fst R A B` recovers `ω`. -/
@[simp, grind =]
theorem mapSemilinear_fst_prodInl (ω : Ω[A⁄R]) :
    mapSemilinear (AlgHom.fst R A B) (prodInl R A B ω) = ω := by
  refine ext_addMonoidHom_on_smul_D
    (f := ((mapSemilinear (AlgHom.fst R A B)).toAddMonoidHom.comp
      (prodInl R A B).toAddMonoidHom))
    (g := AddMonoidHom.id _) (fun c a ↦ ?_) ω
  change mapSemilinear (AlgHom.fst R A B) (prodInl R A B (c • D R A a)) = c • D R A a
  rw [prodInl_smul_D, mapSemilinear_smul, mapSemilinear_D, AlgHom.fst_apply, AlgHom.fst_apply]

/-- Projecting `prodInl R A B ω` along `AlgHom.snd R A B` yields `0`. -/
@[simp, grind =]
theorem mapSemilinear_snd_prodInl (ω : Ω[A⁄R]) :
    mapSemilinear (AlgHom.snd R A B) (prodInl R A B ω) = 0 := by
  refine ext_addMonoidHom_on_smul_D
    (f := ((mapSemilinear (AlgHom.snd R A B)).toAddMonoidHom.comp
      (prodInl R A B).toAddMonoidHom))
    (g := (0 : Ω[A⁄R] →+ Ω[B⁄R])) (fun c a ↦ ?_) ω
  change mapSemilinear (AlgHom.snd R A B) (prodInl R A B (c • D R A a)) = 0
  rw [prodInl_smul_D, mapSemilinear_smul, mapSemilinear_D, AlgHom.snd_apply, AlgHom.snd_apply,
    zero_smul]

/-- Projecting `prodInr R A B ω` along `AlgHom.fst R A B` yields `0`. -/
@[simp, grind =]
theorem mapSemilinear_fst_prodInr (ω : Ω[B⁄R]) :
    mapSemilinear (AlgHom.fst R A B) (prodInr R A B ω) = 0 := by
  refine ext_addMonoidHom_on_smul_D
    (f := ((mapSemilinear (AlgHom.fst R A B)).toAddMonoidHom.comp
      (prodInr R A B).toAddMonoidHom))
    (g := (0 : Ω[B⁄R] →+ Ω[A⁄R])) (fun c b ↦ ?_) ω
  change mapSemilinear (AlgHom.fst R A B) (prodInr R A B (c • D R B b)) = 0
  rw [prodInr_smul_D, mapSemilinear_smul, mapSemilinear_D, AlgHom.fst_apply, AlgHom.fst_apply,
    zero_smul]

/-- Projecting `prodInr R A B ω` along `AlgHom.snd R A B` recovers `ω`. -/
@[simp, grind =]
theorem mapSemilinear_snd_prodInr (ω : Ω[B⁄R]) :
    mapSemilinear (AlgHom.snd R A B) (prodInr R A B ω) = ω := by
  refine ext_addMonoidHom_on_smul_D
    (f := ((mapSemilinear (AlgHom.snd R A B)).toAddMonoidHom.comp
      (prodInr R A B).toAddMonoidHom))
    (g := AddMonoidHom.id _) (fun c b ↦ ?_) ω
  change mapSemilinear (AlgHom.snd R A B) (prodInr R A B (c • D R B b)) = c • D R B b
  rw [prodInr_smul_D, mapSemilinear_smul, mapSemilinear_D, AlgHom.snd_apply, AlgHom.snd_apply]

/-- Canonical `R`-linear isomorphism `Ω[(A × B)⁄R] ≃ₗ[R] Ω[A⁄R] × Ω[B⁄R]` sending `ω`
to `(mapSemilinear (AlgHom.fst R A B) ω, mapSemilinear (AlgHom.snd R A B) ω)` with inverse
`ω ↦ prodInl R A B ω.1 + prodInr R A B ω.2`. -/
def prodEquiv : Ω[(A × B)⁄R] ≃ₗ[R] Ω[A⁄R] × Ω[B⁄R] where
  toFun ω := (mapSemilinear (AlgHom.fst R A B) ω, mapSemilinear (AlgHom.snd R A B) ω)
  map_add' ω₁ ω₂ := by rw [map_add, map_add, Prod.mk_add_mk]
  map_smul' r ω := by
    rw [RingHom.id_apply, mapSemilinear_smul_base, mapSemilinear_smul_base, Prod.smul_mk]
  invFun ω := prodInl R A B ω.1 + prodInr R A B ω.2
  left_inv ω := by
    dsimp only
    induction (span_range_derivation R (A × B) ▸ Submodule.mem_top :
        ω ∈ Submodule.span (A × B) (Set.range (D R (A × B))))
      using Submodule.span_induction with
    | mem _ hω =>
      obtain ⟨⟨a, b⟩, rfl⟩ := hω
      have hab : ((a, b) : A × B) = (a, 0) + (0, b) := by ext <;> simp
      rw [mapSemilinear_D, mapSemilinear_D, AlgHom.fst_apply, AlgHom.snd_apply, prodInl_D,
        prodInr_D, ← map_add (D R (A × B)), ← hab]
    | zero => rw [map_zero, map_zero, map_zero, map_zero, add_zero]
    | add _ _ _ _ ih₁ ih₂ =>
      rw [map_add, map_add, map_add, map_add, add_add_add_comm, ih₁, ih₂]
    | smul x _ _ ih =>
      rw [mapSemilinear_smul, mapSemilinear_smul, AlgHom.fst_apply, AlgHom.snd_apply,
        ← smul_prodInl, ← smul_prodInr, ← smul_add, ih]
  right_inv ω := by
    dsimp only
    ext
    · dsimp only
      rw [map_add, mapSemilinear_fst_prodInl, mapSemilinear_fst_prodInr, add_zero]
    · dsimp only
      rw [map_add, mapSemilinear_snd_prodInl, mapSemilinear_snd_prodInr, zero_add]

/-- Definitional evaluation of `prodEquiv R A B` into its two coordinate projections. -/
theorem prodEquiv_def (ω : Ω[(A × B)⁄R]) :
    prodEquiv R A B ω =
      (mapSemilinear (AlgHom.fst R A B) ω, mapSemilinear (AlgHom.snd R A B) ω) := by
  rfl

/-- The first component of `prodEquiv R A B ω` is `mapSemilinear (AlgHom.fst R A B) ω`. -/
@[simp, grind =]
theorem fst_prodEquiv (ω : Ω[(A × B)⁄R]) :
    (prodEquiv R A B ω).1 = mapSemilinear (AlgHom.fst R A B) ω := by
  rfl

/-- The second component of `prodEquiv R A B ω` is `mapSemilinear (AlgHom.snd R A B) ω`. -/
@[simp, grind =]
theorem snd_prodEquiv (ω : Ω[(A × B)⁄R]) :
    (prodEquiv R A B ω).2 = mapSemilinear (AlgHom.snd R A B) ω := by
  rfl

/-- `prodEquiv R A B` sends `D R (A × B) x` to `(D R A x.1, D R B x.2)`. -/
@[simp, grind =]
theorem prodEquiv_D (x : A × B) :
    prodEquiv R A B (D R (A × B) x) = (D R A x.1, D R B x.2) := by
  ext
  · rw [fst_prodEquiv, mapSemilinear_D, AlgHom.fst_apply]
  · rw [snd_prodEquiv, mapSemilinear_D, AlgHom.snd_apply]

/-- `prodEquiv R A B` intertwines `(A × B)`-scalar multiplication componentwise. -/
@[simp, grind =]
theorem prodEquiv_smul (x : A × B) (ω : Ω[(A × B)⁄R]) :
    prodEquiv R A B (x • ω) =
      (x.1 • (prodEquiv R A B ω).1, x.2 • (prodEquiv R A B ω).2) := by
  ext
  · rw [fst_prodEquiv, mapSemilinear_smul, AlgHom.fst_apply, fst_prodEquiv]
  · rw [snd_prodEquiv, mapSemilinear_smul, AlgHom.snd_apply, snd_prodEquiv]

/-- Pointwise formula for the inverse of `prodEquiv R A B`. -/
@[simp, grind =]
theorem prodEquiv_symm_apply (ω : Ω[A⁄R] × Ω[B⁄R]) :
    (prodEquiv R A B).symm ω = prodInl R A B ω.1 + prodInr R A B ω.2 := by
  rfl

/-- The inverse of `prodEquiv R A B` restricts on `(ω, 0)` to `prodInl R A B ω`. -/
@[grind =]
theorem prodEquiv_symm_inl (ω : Ω[A⁄R]) :
    (prodEquiv R A B).symm (ω, 0) = prodInl R A B ω := by
  rw [prodEquiv_symm_apply, map_zero, add_zero]

/-- The inverse of `prodEquiv R A B` restricts on `(0, ω)` to `prodInr R A B ω`. -/
@[grind =]
theorem prodEquiv_symm_inr (ω : Ω[B⁄R]) :
    (prodEquiv R A B).symm (0, ω) = prodInr R A B ω := by
  rw [prodEquiv_symm_apply, map_zero, zero_add]

end Prod

/-! ### Orthogonal idempotent quotient factor splitting -/

section Idempotent

variable (R : Type*) {S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- Canonical `R`-linear decomposition of `Ω[S⁄R]` into
`Ω[(S ⧸ Ideal.span {1 - e})⁄R] × Ω[(S ⧸ Ideal.span {e})⁄R]` induced by an idempotent
`e : S` via the Chinese Remainder isomorphism `S ≃ₐ[R] S ⧸ (1 - e) × S ⧸ (e)`. -/
def idempotentQuotientProdEquiv {e : S} (he : IsIdempotentElem e) :
    Ω[S⁄R] ≃ₗ[R] Ω[(S ⧸ Ideal.span {1 - e})⁄R] × Ω[(S ⧸ Ideal.span {e})⁄R] :=
  (algEquivLinearEquiv
    (AlgEquiv.prodQuotientOfIsIdempotentElem R he.one_sub he (sub_add_cancel 1 e)
      he.one_sub_mul_self)).trans
    (prodEquiv R (S ⧸ Ideal.span {1 - e}) (S ⧸ Ideal.span {e}))

/-- Definitional evaluation of `idempotentQuotientProdEquiv R he`. -/
theorem idempotentQuotientProdEquiv_def {e : S} (he : IsIdempotentElem e) (ω : Ω[S⁄R]) :
    idempotentQuotientProdEquiv R he ω =
      prodEquiv R (S ⧸ Ideal.span {1 - e}) (S ⧸ Ideal.span {e})
        (mapSemilinear
          (AlgEquiv.prodQuotientOfIsIdempotentElem R he.one_sub he (sub_add_cancel 1 e)
            he.one_sub_mul_self).toAlgHom ω) := by
  rfl

/-- The first component of `idempotentQuotientProdEquiv R he ω` is the quotient map into
`Ω[(S ⧸ Ideal.span {1 - e})⁄R]`. -/
@[simp, grind =]
theorem fst_idempotentQuotientProdEquiv {e : S} (he : IsIdempotentElem e) (ω : Ω[S⁄R]) :
    (idempotentQuotientProdEquiv R he ω).1 =
      _root_.KaehlerDifferential.map R R S (S ⧸ Ideal.span {1 - e}) ω := by
  rw [idempotentQuotientProdEquiv_def, fst_prodEquiv, ← mapSemilinear_comp_apply]
  have hcomp :
      (AlgHom.fst R (S ⧸ Ideal.span {1 - e}) (S ⧸ Ideal.span {e})).comp
        (AlgEquiv.prodQuotientOfIsIdempotentElem R he.one_sub he (sub_add_cancel 1 e)
          he.one_sub_mul_self).toAlgHom =
        IsScalarTower.toAlgHom R S (S ⧸ Ideal.span {1 - e}) := by
    ext s
    exact AlgEquiv.prodQuotientOfIsIdempotentElem_apply_fst R he.one_sub he
      (sub_add_cancel 1 e) he.one_sub_mul_self s
  rw [hcomp, mapSemilinear_toAlgHom_apply]

/-- The second component of `idempotentQuotientProdEquiv R he ω` is the quotient map into
`Ω[(S ⧸ Ideal.span {e})⁄R]`. -/
@[simp, grind =]
theorem snd_idempotentQuotientProdEquiv {e : S} (he : IsIdempotentElem e) (ω : Ω[S⁄R]) :
    (idempotentQuotientProdEquiv R he ω).2 =
      _root_.KaehlerDifferential.map R R S (S ⧸ Ideal.span {e}) ω := by
  rw [idempotentQuotientProdEquiv_def, snd_prodEquiv, ← mapSemilinear_comp_apply]
  have hcomp :
      (AlgHom.snd R (S ⧸ Ideal.span {1 - e}) (S ⧸ Ideal.span {e})).comp
        (AlgEquiv.prodQuotientOfIsIdempotentElem R he.one_sub he (sub_add_cancel 1 e)
          he.one_sub_mul_self).toAlgHom =
        IsScalarTower.toAlgHom R S (S ⧸ Ideal.span {e}) := by
    ext s
    exact AlgEquiv.prodQuotientOfIsIdempotentElem_apply_snd R he.one_sub he
      (sub_add_cancel 1 e) he.one_sub_mul_self s
  rw [hcomp, mapSemilinear_toAlgHom_apply]

/-- Action of `idempotentQuotientProdEquiv R he` on a universal generator `D R S s`. -/
@[simp, grind =]
theorem idempotentQuotientProdEquiv_D {e : S} (he : IsIdempotentElem e) (s : S) :
    idempotentQuotientProdEquiv R he (D R S s) =
      (D R (S ⧸ Ideal.span {1 - e}) (Ideal.Quotient.mk (Ideal.span {1 - e}) s),
        D R (S ⧸ Ideal.span {e}) (Ideal.Quotient.mk (Ideal.span {e}) s)) := by
  ext
  · rw [fst_idempotentQuotientProdEquiv, _root_.KaehlerDifferential.map_D,
      Ideal.Quotient.algebraMap_eq]
  · rw [snd_idempotentQuotientProdEquiv, _root_.KaehlerDifferential.map_D,
      Ideal.Quotient.algebraMap_eq]

end Idempotent

end KaehlerDifferential

/-! ### Formal unramifiedness of binary products and separation witnesses -/

namespace Algebra.FormallyUnramified

section Prod

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- A binary product `A × B` of commutative `R`-algebras is formally unramified over `R` if and
only if both `A` and `B` are formally unramified over `R`. -/
theorem prod_iff :
    _root_.Algebra.FormallyUnramified R (A × B) ↔
      _root_.Algebra.FormallyUnramified R A ∧ _root_.Algebra.FormallyUnramified R B := by
  simp only [_root_.Algebra.formallyUnramified_iff,
    (KaehlerDifferential.prodEquiv R A B).toEquiv.subsingleton_congr]
  constructor
  · intro h
    refine ⟨⟨fun x y ↦ ?_⟩, ⟨fun x y ↦ ?_⟩⟩
    · exact congrArg Prod.fst (@Subsingleton.elim _ h (x, 0) (y, 0))
    · exact congrArg Prod.snd (@Subsingleton.elim _ h (0, x) (0, y))
  · rintro ⟨hA, hB⟩
    infer_instance

/-- Binary products preserve `Algebra.FormallyUnramified` (scoped to
`PaperLib.Algebra.FormallyUnramified`). -/
scoped instance prod [_root_.Algebra.FormallyUnramified R A]
    [_root_.Algebra.FormallyUnramified R B] :
    _root_.Algebra.FormallyUnramified R (A × B) :=
  prod_iff.mpr ⟨‹_›, ‹_›⟩

end Prod

/-- Positive witness: `ℤ × ℤ` is formally unramified over `ℤ`. -/
theorem int_prod_int : _root_.Algebra.FormallyUnramified ℤ (ℤ × ℤ) :=
  inferInstance

/-- Negative witness: `ℤ[X] × ℤ` is not formally unramified over `ℤ`. -/
theorem not_int_polynomial_prod_int : ¬ _root_.Algebra.FormallyUnramified ℤ (ℤ[X] × ℤ) := by
  rw [prod_iff, not_and_or]
  left
  rw [_root_.Algebra.formallyUnramified_iff, not_subsingleton_iff_nontrivial]
  exact (_root_.KaehlerDifferential.polynomialEquiv ℤ).toEquiv.nontrivial

end Algebra.FormallyUnramified

namespace KaehlerDifferential

open _root_.KaehlerDifferential

/-- Separation witness in `Ω[(ℤ[X] × ℤ)⁄ℤ]`: the coordinate generator `(X, 0)` has nonzero
differential, whereas the nontrivial idempotent `(1, 0)` has zero differential. -/
theorem D_int_polynomial_prod_int_X_ne_zero_and_one_eq_zero :
    D ℤ (ℤ[X] × ℤ) (Polynomial.X, 0) ≠ 0 ∧ D ℤ (ℤ[X] × ℤ) (1, 0) = 0 := by
  refine ⟨?_, D_prod_one_zero ℤ ℤ[X] ℤ⟩
  intro h
  have h1 := congrArg (fun ω ↦ (prodEquiv ℤ ℤ[X] ℤ ω).1) h
  rw [fst_prodEquiv, mapSemilinear_D, AlgHom.fst_apply, fst_prodEquiv, map_zero] at h1
  have h2 := congrArg (polynomialEquiv ℤ) h1
  rw [polynomialEquiv_D, Polynomial.derivative_X, map_zero] at h2
  exact one_ne_zero h2

end KaehlerDifferential

end PaperLib

end
