/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.IdentityComponent
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Smooth.Flat

/-!
# Smooth Identity-Component Dilatation over `PowerSeries k`

Given a smooth commutative Hopf algebra `A` over `PowerSeries k`, this module constructs the
elementary dilatation `dilatationAlg k A := Polynomial A ⧸ ⟨t X - (1 - a), a X - c⟩`, where
`a ∈ A` lifts the identity-component idempotent `e₀ ∈ k ⊗[PowerSeries k] A` and
`a * (1 - a) = t • c`. It equips `dilatationAlg k A` with a smooth commutative Hopf algebra
structure over `PowerSeries k` having unchanged generic fiber, geometrically connected special
fiber, and integral points characterized by specialization into the identity component.

## Main declarations

* `flat_X_smul_eq_zero`: `PowerSeries.X`-torsion-freeness of flat `PowerSeries k`-modules.
* `dilatationIdeal`, `dilatationAlg`, `dilatationInclAlgHom`, `dilatationGen`: defining ideal,
  quotient algebra, structure map, and dilatation generator.
* `dilatation_algHom_ext`, `dilatation_algHom_ext_of_torsionFree`: extensionality lemmas for
  `PowerSeries k`-algebra homomorphisms out of `dilatationAlg k A`.
* `dilatationAlg_finitePresentation`, `dilatationAlg_smooth`, `dilatationAlg_flat`: finite
  presentation, smoothness, and flatness of `dilatationAlg k A` over `PowerSeries k`.
* `dilatationCounit`, `dilatationAntipode`, `dilatationComul`, `instBialgebraDilatationAlg`,
  `instHopfAlgebraDilatationAlg`, `dilatationAlgIncl`: Hopf algebra structure on
  `dilatationAlg k A` and canonical bialgebra inclusion `A →ₐc[PowerSeries k] dilatationAlg k A`.
* `nontrivial_dilatationAlg`: non-vacuity witness showing `Nontrivial (dilatationAlg k A)`.
* `dilatationGenericFiberEquiv`: generic-fiber bialgebra isomorphism over `LaurentSeries k`.
* `dilatationSpecialFiberEquiv`, `geometricallyConnected_dilatationSpecialFiber`: special-fiber
  isomorphism with the identity-component quotient and its geometric connectedness.
* `powerSeriesSpecializeHom`, `dilatationAlg_existsUnique_lift_iff`: specialization modulo `t` and
  unique-lifting characterization of `PowerSeries k`-points.
-/

public section

open scoped TensorProduct
open AlgebraicGeometry TauCeti

namespace AlgebraicGeometry.Parahoric

universe u

/-- Helper algebra homomorphism out of `Polynomial A` over a base ring `R`. -/
private noncomputable def polyEvalAlgHom {R A S : Type*} [CommRing R] [CommRing A] [CommRing S]
    [Algebra R A] [Algebra R S] (f : A →ₐ[R] S) (s : S) : Polynomial A →ₐ[R] S where
  toRingHom := Polynomial.eval₂RingHom f.toRingHom s
  commutes' r := by
    change Polynomial.eval₂ f.toRingHom s (Polynomial.C (algebraMap R A r)) = algebraMap R S r
    rw [Polynomial.eval₂_C]
    exact f.commutes r

private theorem polyEvalAlgHom_C {R A S : Type*} [CommRing R] [CommRing A] [CommRing S]
    [Algebra R A] [Algebra R S] (f : A →ₐ[R] S) (s : S) (a : A) :
    polyEvalAlgHom f s (Polynomial.C a) = f a := by simp [polyEvalAlgHom]

private theorem polyEvalAlgHom_X {R A S : Type*} [CommRing R] [CommRing A] [CommRing S]
    [Algebra R A] [Algebra R S] (f : A →ₐ[R] S) (s : S) :
    polyEvalAlgHom f s Polynomial.X = s := by simp [polyEvalAlgHom]

private theorem powerSeries_exists_eq_X_mul {k : Type u} [CommRing k] {f : PowerSeries k}
    (hf : PowerSeries.constantCoeff f = 0) : ∃ g : PowerSeries k, f = PowerSeries.X * g := by
  refine ⟨PowerSeries.mk fun n => PowerSeries.coeff (n + 1) f, ?_⟩
  ext n; cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff, hf]
  | succ m => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]

private theorem powerSeries_sub_C_constantCoeff (k : Type u) [CommRing k] (f : PowerSeries k) :
    ∃ g : PowerSeries k, f - PowerSeries.C (PowerSeries.constantCoeff f) = PowerSeries.X * g :=
  powerSeries_exists_eq_X_mul (by simp)

/-- For any `PowerSeries k`-algebra `R` (with `k` viewed as a `PowerSeries k`-algebra via
`PowerSeries.constantCoeff`), `k ⊗[PowerSeries k] R ≃ₐ[PowerSeries k] R ⧸ (X)`. -/
private noncomputable def specialFiberQuotEquiv (k : Type u) [Field k]
    (R : Type u) [CommRing R] [Algebra (PowerSeries k) R] :
    let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
    (k ⊗[PowerSeries k] R) ≃ₐ[PowerSeries k]
      (R ⧸ Ideal.span {algebraMap (PowerSeries k) R PowerSeries.X}) := by
  let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
  let I : Ideal R := Ideal.span {algebraMap (PowerSeries k) R PowerSeries.X}
  let kToQ : k →ₐ[PowerSeries k] R ⧸ I :=
    { toRingHom := (Ideal.Quotient.mk I).comp
        ((algebraMap (PowerSeries k) R).comp PowerSeries.C)
      commutes' := fun f => by
        change Ideal.Quotient.mk I (algebraMap (PowerSeries k) R
          (PowerSeries.C (PowerSeries.constantCoeff f))) =
          Ideal.Quotient.mk I (algebraMap (PowerSeries k) R f)
        rw [Ideal.Quotient.eq, ← map_sub]
        obtain ⟨g, hg⟩ := powerSeries_sub_C_constantCoeff k f
        have hneg : PowerSeries.C (PowerSeries.constantCoeff f) - f = PowerSeries.X * (-g) := by
          rw [mul_neg, ← hg]; ring
        rw [hneg, map_mul]
        exact Ideal.mul_mem_right _ I (Ideal.subset_span (Set.mem_singleton _)) }
  let toF : k ⊗[PowerSeries k] R →ₐ[PowerSeries k] R ⧸ I :=
    Algebra.TensorProduct.lift kToQ (Ideal.Quotient.mkₐ (PowerSeries k) I)
      (fun _ _ => Commute.all _ _)
  let invF : (R ⧸ I) →ₐ[PowerSeries k] k ⊗[PowerSeries k] R :=
    Ideal.Quotient.liftₐ I
      (Algebra.TensorProduct.includeRight (R := PowerSeries k) (A := k) (B := R))
      (fun x hx => by
        rw [Ideal.mem_span_singleton] at hx
        obtain ⟨r, rfl⟩ := hx
        change (1 : k) ⊗ₜ[PowerSeries k] (algebraMap (PowerSeries k) R PowerSeries.X * r) = 0
        rw [← Algebra.smul_def, ← TensorProduct.smul_tmul]
        have hX0 : (PowerSeries.X : PowerSeries k) • (1 : k) = 0 := by
          change PowerSeries.constantCoeff (PowerSeries.X : PowerSeries k) * 1 = 0
          simp
        rw [hX0, TensorProduct.zero_tmul])
  refine AlgEquiv.ofAlgHom toF invF ?_ ?_
  · apply Ideal.Quotient.algHom_ext (PowerSeries k)
    apply AlgHom.ext
    intro r
    change toF ((1 : k) ⊗ₜ[PowerSeries k] r) = Ideal.Quotient.mk I r
    simp [toF]
  · apply Algebra.TensorProduct.ext (AlgHom.ext fun c => ?_) (AlgHom.ext fun r => ?_)
    · change invF (toF (c ⊗ₜ[PowerSeries k] 1)) = c ⊗ₜ[PowerSeries k] 1
      have h1 : toF (c ⊗ₜ[PowerSeries k] 1) =
          Ideal.Quotient.mk I (algebraMap (PowerSeries k) R (PowerSeries.C c)) := by
        simp [toF, kToQ]
      rw [h1]
      change (1 : k) ⊗ₜ[PowerSeries k] (algebraMap (PowerSeries k) R (PowerSeries.C c)) =
        c ⊗ₜ[PowerSeries k] 1
      rw [← mul_one (algebraMap (PowerSeries k) R (PowerSeries.C c)), ← Algebra.smul_def,
        ← TensorProduct.smul_tmul]
      have hCc : (PowerSeries.C c : PowerSeries k) • (1 : k) = c := by
        change PowerSeries.constantCoeff (PowerSeries.C c) * 1 = c
        simp
      rw [hCc]
    · change invF (toF ((1 : k) ⊗ₜ[PowerSeries k] r)) = (1 : k) ⊗ₜ[PowerSeries k] r
      have h1 : toF ((1 : k) ⊗ₜ[PowerSeries k] r) = Ideal.Quotient.mk I r := by
        simp [toF]
      rw [h1]
      rfl

private theorem one_tmul_eq_zero_iff_exists_X_smul (k : Type u) [Field k]
    {R : Type u} [CommRing R] [Algebra (PowerSeries k) R] (x : R) :
    let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
    ((1 : k) ⊗ₜ[PowerSeries k] x = 0) ↔ ∃ y : R, x = (PowerSeries.X : PowerSeries k) • y := by
  dsimp only
  let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
  let e := specialFiberQuotEquiv k R
  have h0 : (1 : k) ⊗ₜ[PowerSeries k] x = 0 ↔ e ((1 : k) ⊗ₜ[PowerSeries k] x) = 0 :=
    ⟨fun h => by rw [h, map_zero], fun h => e.injective (by rw [h, map_zero])⟩
  have he : e ((1 : k) ⊗ₜ[PowerSeries k] x) =
      Ideal.Quotient.mk (Ideal.span {algebraMap (PowerSeries k) R PowerSeries.X}) x := by
    simp [e, specialFiberQuotEquiv]
  rw [h0, he, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  simp only [Algebra.smul_def, dvd_def]

private theorem one_tmul_surjective_specialFiber (k : Type u) [Field k]
    (R : Type u) [CommRing R] [Algebra (PowerSeries k) R] :
    let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
    Function.Surjective (fun x : R => (1 : k) ⊗ₜ[PowerSeries k] x) := by
  dsimp only
  let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, TensorProduct.tmul_add _ _ _⟩
  | tmul c r =>
    refine ⟨(PowerSeries.C c : PowerSeries k) • r, ?_⟩
    dsimp only
    rw [← TensorProduct.smul_tmul]
    have hCc : (PowerSeries.C c : PowerSeries k) • (1 : k) = c := by
      change PowerSeries.constantCoeff (PowerSeries.C c) * 1 = c
      simp
    rw [hCc]

/-- Any flat `PowerSeries k`-module is `PowerSeries.X`-torsion-free. -/
theorem flat_X_smul_eq_zero {k : Type u} [Field k] {M : Type u}
    [AddCommGroup M] [Module (PowerSeries k) M] [Module.Flat (PowerSeries k) M]
    {z : M} (hz : (PowerSeries.X : PowerSeries k) • z = 0) : z = 0 := by
  let mulX : PowerSeries k →ₗ[PowerSeries k] PowerSeries k :=
    LinearMap.lsmul (PowerSeries k) (PowerSeries k) PowerSeries.X
  have hmulX_inj : Function.Injective mulX := fun _ _ hab =>
    mul_left_cancel₀ PowerSeries.X_ne_zero hab
  have hrt_inj : Function.Injective (mulX.rTensor M) :=
    Module.Flat.rTensor_preserves_injective_linearMap mulX hmulX_inj
  have h1 : mulX.rTensor M ((1 : PowerSeries k) ⊗ₜ[PowerSeries k] z) = 0 := by
    rw [LinearMap.rTensor_tmul]
    change ((PowerSeries.X : PowerSeries k) • (1 : PowerSeries k)) ⊗ₜ[PowerSeries k] z = 0
    rw [TensorProduct.smul_tmul, hz, TensorProduct.tmul_zero]
  have h2 : (1 : PowerSeries k) ⊗ₜ[PowerSeries k] z = 0 := hrt_inj (by rw [h1, map_zero])
  simpa using congrArg (TensorProduct.lid (PowerSeries k) M) h2

private lemma flat_tensor_of_flat {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module.Flat R S] [Module.Flat R M] :
    Module.Flat R (S ⊗[R] M) :=
  Module.Flat.trans (R := R) (S := S) (M := S ⊗[R] M)

/-- Auxiliary data picking lifts `a, c ∈ A` of the identity-component idempotent `e₀ ∈ k ⊗[O] A`
with `a * (1 - a) = t • c`. -/
private structure DilatationLiftData (k : Type u) [Field k]
    (A : Type u) [CommRing A] [_root_.HopfAlgebra (PowerSeries k) A]
    [Algebra.Smooth (PowerSeries k) A] where
  /-- A lift in `A` of the identity-component idempotent in the special fiber `k ⊗[O] A`. -/
  a : A
  /-- Witness element `c ∈ A` satisfying `a * (1 - a) = X • c`. -/
  c : A
  ha :
    let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
    let _ : IsNoetherianRing (k ⊗[PowerSeries k] A) :=
      Algebra.FiniteType.isNoetherianRing k (k ⊗[PowerSeries k] A)
    let _ : LocallyConnectedSpace (PrimeSpectrum (k ⊗[PowerSeries k] A)) := inferInstance
    (1 : k) ⊗ₜ[PowerSeries k] a =
      PrimeSpectrum.connectedComponentIdempotent
        (Bialgebra.augmentationPoint k (k ⊗[PowerSeries k] A) :
          PrimeSpectrum (k ⊗[PowerSeries k] A))
  hac : a * (1 - a) = (PowerSeries.X : PowerSeries k) • c

/-- Choice of lifts `a, c ∈ A` of the identity-component idempotent of `k ⊗[PowerSeries k] A`. -/
private noncomputable def dilatationLiftData (k : Type u) [Field k]
    (A : Type u) [CommRing A] [_root_.HopfAlgebra (PowerSeries k) A]
    [Algebra.Smooth (PowerSeries k) A] : DilatationLiftData k A := by
  let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
  let _ : IsNoetherianRing (k ⊗[PowerSeries k] A) :=
    Algebra.FiniteType.isNoetherianRing k (k ⊗[PowerSeries k] A)
  let _ : LocallyConnectedSpace (PrimeSpectrum (k ⊗[PowerSeries k] A)) := inferInstance
  let z₀ : PrimeSpectrum (k ⊗[PowerSeries k] A) :=
    Bialgebra.augmentationPoint k (k ⊗[PowerSeries k] A)
  let e₀ : k ⊗[PowerSeries k] A := PrimeSpectrum.connectedComponentIdempotent z₀
  have ha_ex := one_tmul_surjective_specialFiber k A e₀
  let a := ha_ex.choose
  have ha : (1 : k) ⊗ₜ[PowerSeries k] a = e₀ := ha_ex.choose_spec
  have hprod0 : (1 : k) ⊗ₜ[PowerSeries k] (a * (1 - a)) = 0 := by
    have hmul : (1 : k) ⊗ₜ[PowerSeries k] (a * (1 - a)) =
        ((1 : k) ⊗ₜ[PowerSeries k] a) * (1 - (1 : k) ⊗ₜ[PowerSeries k] a) := by
      rw [mul_sub, mul_one, TensorProduct.tmul_sub, mul_sub, mul_one,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [hmul, ha, mul_sub, mul_one,
      (PrimeSpectrum.isIdempotentElem_connectedComponentIdempotent z₀).eq, sub_self]
  have hc_ex := (one_tmul_eq_zero_iff_exists_X_smul k (a * (1 - a))).mp hprod0
  exact ⟨a, hc_ex.choose, ha, hc_ex.choose_spec⟩

/-- The defining ideal `⟨t X - (1 - a), a X - c⟩ ⊆ A[X]` of the elementary dilatation. -/
noncomputable def dilatationIdeal (k : Type u) [Field k]
    (A : Type u) [CommRing A] [_root_.HopfAlgebra (PowerSeries k) A]
    [Algebra.Smooth (PowerSeries k) A] : Ideal (Polynomial A) :=
  let d := dilatationLiftData k A
  Ideal.span
    {Polynomial.C (algebraMap (PowerSeries k) A PowerSeries.X) * Polynomial.X -
        Polynomial.C (1 - d.a),
     Polynomial.C d.a * Polynomial.X - Polynomial.C d.c}

/-- The elementary dilatation `A[X] / ⟨t X - (1 - a), a X - c⟩` of a smooth commutative
`PowerSeries k`-Hopf algebra `A` along the identity component of its special fiber. -/
noncomputable abbrev dilatationAlg (k : Type u) [Field k]
    (A : Type u) [CommRing A] [_root_.HopfAlgebra (PowerSeries k) A]
    [Algebra.Smooth (PowerSeries k) A] : Type u :=
  Polynomial A ⧸ dilatationIdeal k A

section DilatationInstances

variable (k : Type u) [Field k] (A : Type u) [CommRing A]
  [_root_.HopfAlgebra (PowerSeries k) A] [Algebra.Smooth (PowerSeries k) A]

/-- The canonical algebra map `A → dilatationAlg k A`. -/
noncomputable def dilatationInclAlgHom : A →ₐ[PowerSeries k] dilatationAlg k A :=
  IsScalarTower.toAlgHom (PowerSeries k) A (dilatationAlg k A)

/-- The dilatation generator `X̄ ∈ dilatationAlg k A`. -/
noncomputable def dilatationGen : dilatationAlg k A :=
  Ideal.Quotient.mk (dilatationIdeal k A) Polynomial.X

private theorem dilatationGen_mul_X :
    (PowerSeries.X : PowerSeries k) • dilatationGen k A =
      dilatationInclAlgHom k A (1 - (dilatationLiftData k A).a) := by
  rw [Algebra.smul_def, ← (dilatationInclAlgHom k A).commutes]
  symm
  rw [← sub_eq_zero]
  change Ideal.Quotient.mk (dilatationIdeal k A)
      (Polynomial.C (1 - (dilatationLiftData k A).a) -
        Polynomial.C (algebraMap (PowerSeries k) A PowerSeries.X) * Polynomial.X) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, ← neg_mem_iff, neg_sub]
  exact Ideal.subset_span (Set.mem_insert _ _)

private theorem dilatationGen_mul_a :
    dilatationInclAlgHom k A (dilatationLiftData k A).a * dilatationGen k A =
      dilatationInclAlgHom k A (dilatationLiftData k A).c := by
  rw [← sub_eq_zero]
  change Ideal.Quotient.mk (dilatationIdeal k A)
      (Polynomial.C (dilatationLiftData k A).a * Polynomial.X -
        Polynomial.C (dilatationLiftData k A).c) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- Universal lifting property for algebra homomorphisms out of `dilatationAlg k A`. -/
private noncomputable def dilatationLift {S : Type*} [CommRing S] [Algebra (PowerSeries k) S]
    (f : A →ₐ[PowerSeries k] S) (s : S)
    (h1 : (PowerSeries.X : PowerSeries k) • s = f (1 - (dilatationLiftData k A).a))
    (h2 : f (dilatationLiftData k A).a * s = f (dilatationLiftData k A).c) :
    dilatationAlg k A →ₐ[PowerSeries k] S :=
  Ideal.Quotient.liftₐ (dilatationIdeal k A) (polyEvalAlgHom f s) (fun p hp => by
    refine Submodule.span_induction ?_ (map_zero _) (fun x y _ _ hx hy => by rw [map_add, hx, hy,
      add_zero]) (fun r x _ hx => by rw [smul_eq_mul, map_mul, hx, mul_zero]) hp
    intro g hg
    rcases hg with rfl | rfl
    · rw [map_sub, map_mul, polyEvalAlgHom_C, polyEvalAlgHom_C, polyEvalAlgHom_X, f.commutes,
        ← Algebra.smul_def, h1, sub_self]
    · rw [map_sub, map_mul, polyEvalAlgHom_C, polyEvalAlgHom_C, polyEvalAlgHom_X, h2, sub_self])

private theorem dilatationLift_comp_incl {S : Type*} [CommRing S] [Algebra (PowerSeries k) S]
    (f : A →ₐ[PowerSeries k] S) (s : S)
    (h1 : (PowerSeries.X : PowerSeries k) • s = f (1 - (dilatationLiftData k A).a))
    (h2 : f (dilatationLiftData k A).a * s = f (dilatationLiftData k A).c) :
    (dilatationLift k A f s h1 h2).comp (dilatationInclAlgHom k A) = f := by
  ext r
  exact polyEvalAlgHom_C f s r

private theorem dilatationLift_gen {S : Type*} [CommRing S] [Algebra (PowerSeries k) S]
    (f : A →ₐ[PowerSeries k] S) (s : S)
    (h1 : (PowerSeries.X : PowerSeries k) • s = f (1 - (dilatationLiftData k A).a))
    (h2 : f (dilatationLiftData k A).a * s = f (dilatationLiftData k A).c) :
    dilatationLift k A f s h1 h2 (dilatationGen k A) = s :=
  polyEvalAlgHom_X f s

/-- Two `PowerSeries k`-algebra homomorphisms out of `dilatationAlg k A` agree if they agree on the
image of `A` and on `dilatationGen k A`. -/
theorem dilatation_algHom_ext {S : Type*} [CommRing S] [Algebra (PowerSeries k) S]
    {g₁ g₂ : dilatationAlg k A →ₐ[PowerSeries k] S}
    (hA : g₁.comp (dilatationInclAlgHom k A) = g₂.comp (dilatationInclAlgHom k A))
    (hX : g₁ (dilatationGen k A) = g₂ (dilatationGen k A)) : g₁ = g₂ := by
  apply Ideal.Quotient.algHom_ext (PowerSeries k); apply AlgHom.ext; intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow]
    have hC : g₁ (Ideal.Quotient.mk (dilatationIdeal k A) (Polynomial.C r)) =
        g₂ (Ideal.Quotient.mk (dilatationIdeal k A) (Polynomial.C r)) := AlgHom.congr_fun hA r
    change g₁ (Ideal.Quotient.mk (dilatationIdeal k A) (Polynomial.C r)) *
        g₁ (dilatationGen k A) ^ n =
      g₂ (Ideal.Quotient.mk (dilatationIdeal k A) (Polynomial.C r)) *
        g₂ (dilatationGen k A) ^ n
    rw [hC, hX]

/-- Two `PowerSeries k`-algebra homomorphisms from `dilatationAlg k A` into a
`PowerSeries.X`-torsion-free algebra agree if they agree on the image of `A`. -/
theorem dilatation_algHom_ext_of_torsionFree {S : Type*} [CommRing S]
    [Algebra (PowerSeries k) S]
    (htf : ∀ z : S, (PowerSeries.X : PowerSeries k) • z = 0 → z = 0)
    {g₁ g₂ : dilatationAlg k A →ₐ[PowerSeries k] S}
    (hA : g₁.comp (dilatationInclAlgHom k A) = g₂.comp (dilatationInclAlgHom k A)) :
    g₁ = g₂ := by
  refine dilatation_algHom_ext k A hA ?_
  apply sub_eq_zero.mp; apply htf
  rw [smul_sub, ← map_smul, ← map_smul, dilatationGen_mul_X]
  exact sub_eq_zero.mpr (AlgHom.congr_fun hA (1 - (dilatationLiftData k A).a))

/-- `dilatationAlg k A` is finitely presented over `PowerSeries k`. -/
scoped instance dilatationAlg_finitePresentation :
    Algebra.FinitePresentation (PowerSeries k) (dilatationAlg k A) := by
  classical
  have hfg : (dilatationIdeal k A).FG := by
    refine ⟨{Polynomial.C (algebraMap (PowerSeries k) A PowerSeries.X) * Polynomial.X -
          Polynomial.C (1 - (dilatationLiftData k A).a),
        Polynomial.C (dilatationLiftData k A).a * Polynomial.X -
          Polynomial.C (dilatationLiftData k A).c}, ?_⟩
    simp [dilatationIdeal]
  have _ : Algebra.FinitePresentation A (dilatationAlg k A) :=
    Algebra.FinitePresentation.quotient hfg
  exact Algebra.FinitePresentation.trans (PowerSeries k) A (dilatationAlg k A)

/-- Localization of `dilatationAlg k A` away from `a` is isomorphic to `A_a`. -/
private noncomputable def dilatationLocAEquiv :
    Localization.Away (dilatationInclAlgHom k A (dilatationLiftData k A).a) ≃ₐ[PowerSeries k]
      Localization.Away (dilatationLiftData k A).a := by
  let d := dilatationLiftData k A
  let sA : Localization.Away d.a :=
    algebraMap A (Localization.Away d.a) d.c * IsLocalization.Away.invSelf d.a
  have hda_unit : IsUnit (algebraMap A (Localization.Away d.a) d.a) :=
    IsLocalization.Away.algebraMap_isUnit d.a
  have h2 : algebraMap A (Localization.Away d.a) d.a * sA =
      algebraMap A (Localization.Away d.a) d.c := by
    dsimp only [sA]
    rw [mul_left_comm, IsLocalization.Away.mul_invSelf, mul_one]
  have h1 : (PowerSeries.X : PowerSeries k) • sA =
      algebraMap A (Localization.Away d.a) (1 - d.a) := by
    apply hda_unit.mul_left_cancel
    have hsmul : algebraMap A (Localization.Away d.a) d.a *
        ((PowerSeries.X : PowerSeries k) • sA) =
        (PowerSeries.X : PowerSeries k) •
          (algebraMap A (Localization.Away d.a) d.a * sA) := mul_smul_comm _ _ _
    rw [hsmul, h2, ← map_mul, d.hac, Algebra.smul_def, Algebra.smul_def, map_mul,
      IsScalarTower.algebraMap_apply (PowerSeries k) A (Localization.Away d.a)]
  let φ : dilatationAlg k A →ₐ[PowerSeries k] Localization.Away d.a :=
    dilatationLift k A (IsScalarTower.toAlgHom (PowerSeries k) A (Localization.Away d.a)) sA h1 h2
  have hφ_unit : IsUnit (φ.toRingHom (dilatationInclAlgHom k A d.a)) := by
    have : φ (dilatationInclAlgHom k A d.a) = algebraMap A (Localization.Away d.a) d.a :=
      AlgHom.congr_fun (dilatationLift_comp_incl k A _ sA h1 h2) d.a
    exact this ▸ hda_unit
  let toRH : Localization.Away (dilatationInclAlgHom k A d.a) →+* Localization.Away d.a :=
    IsLocalization.Away.lift (dilatationInclAlgHom k A d.a) hφ_unit
  let toF : Localization.Away (dilatationInclAlgHom k A d.a) →ₐ[PowerSeries k]
      Localization.Away d.a :=
    { toRingHom := toRH
      commutes' := fun r => by
        change toRH (algebraMap (dilatationAlg k A) _ (algebraMap (PowerSeries k) _ r)) = _
        exact (IsLocalization.Away.lift_eq (dilatationInclAlgHom k A d.a) hφ_unit _).trans
          (φ.commutes r) }
  let gInv : A →+* Localization.Away (dilatationInclAlgHom k A d.a) :=
    (algebraMap (dilatationAlg k A)
      (Localization.Away (dilatationInclAlgHom k A d.a))).comp (dilatationInclAlgHom k A).toRingHom
  have hι_unit : IsUnit (gInv d.a) :=
    IsLocalization.Away.algebraMap_isUnit (dilatationInclAlgHom k A d.a)
  let invRH : Localization.Away d.a →+* Localization.Away (dilatationInclAlgHom k A d.a) :=
    IsLocalization.Away.lift d.a hι_unit
  let invF : Localization.Away d.a →ₐ[PowerSeries k]
      Localization.Away (dilatationInclAlgHom k A d.a) :=
    { toRingHom := invRH
      commutes' := fun r => by
        change invRH (algebraMap A _ (algebraMap (PowerSeries k) A r)) = _
        rw [IsLocalization.Away.lift_eq d.a hι_unit]
        simp [gInv, IsScalarTower.algebraMap_apply (PowerSeries k) A (dilatationAlg k A),
          IsScalarTower.algebraMap_apply (PowerSeries k) (dilatationAlg k A)] }
  refine AlgEquiv.ofAlgHom toF invF ?_ ?_
  · apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers d.a)
    ext r
    change toRH (invRH (algebraMap A _ r)) = algebraMap A _ r
    rw [IsLocalization.Away.lift_eq d.a hι_unit r]
    change toRH (algebraMap (dilatationAlg k A) _ (dilatationInclAlgHom k A r)) = _
    rw [IsLocalization.Away.lift_eq (dilatationInclAlgHom k A d.a) hφ_unit]
    exact AlgHom.congr_fun (dilatationLift_comp_incl k A _ sA h1 h2) r
  · apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (dilatationInclAlgHom k A d.a))
    apply RingHom.ext
    have halg : ((invF.comp toF).comp
        (IsScalarTower.toAlgHom (PowerSeries k) (dilatationAlg k A) _)) =
        IsScalarTower.toAlgHom (PowerSeries k) (dilatationAlg k A) _ := by
      refine dilatation_algHom_ext k A ?_ ?_
      · ext r
        change invRH (toRH (algebraMap (dilatationAlg k A) _ (dilatationInclAlgHom k A r))) =
          algebraMap (dilatationAlg k A) _ (dilatationInclAlgHom k A r)
        rw [IsLocalization.Away.lift_eq (dilatationInclAlgHom k A d.a) hφ_unit]
        have hφr : φ.toRingHom (dilatationInclAlgHom k A r) = algebraMap A _ r :=
          AlgHom.congr_fun (dilatationLift_comp_incl k A _ sA h1 h2) r
        rw [hφr, IsLocalization.Away.lift_eq d.a hι_unit r]
        rfl
      · change invRH (toRH (algebraMap (dilatationAlg k A) _ (dilatationGen k A))) =
          algebraMap (dilatationAlg k A) _ (dilatationGen k A)
        rw [IsLocalization.Away.lift_eq (dilatationInclAlgHom k A d.a) hφ_unit]
        have hφX : φ.toRingHom (dilatationGen k A) = sA :=
          dilatationLift_gen k A _ sA h1 h2
        rw [hφX]
        apply hι_unit.mul_left_cancel
        have hinv_a : invRH (algebraMap A _ d.a) = gInv d.a :=
          IsLocalization.Away.lift_eq d.a hι_unit d.a
        rw [← hinv_a, ← map_mul, h2, IsLocalization.Away.lift_eq d.a hι_unit d.c, hinv_a]
        dsimp only [gInv]
        rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          ← map_mul, dilatationGen_mul_a]
    intro x
    exact AlgHom.congr_fun halg x

/-- Localization of `dilatationAlg k A` away from `t = PowerSeries.X` is isomorphic to `A_t`. -/
private noncomputable def dilatationLocXEquiv :
    Localization.Away (algebraMap (PowerSeries k) (dilatationAlg k A) PowerSeries.X)
      ≃ₐ[PowerSeries k]
      Localization.Away (algebraMap (PowerSeries k) A PowerSeries.X) := by
  let d := dilatationLiftData k A
  let tA : A := algebraMap (PowerSeries k) A PowerSeries.X
  let tB : dilatationAlg k A := algebraMap (PowerSeries k) (dilatationAlg k A) PowerSeries.X
  let sX : Localization.Away tA :=
    algebraMap A (Localization.Away tA) (1 - d.a) * IsLocalization.Away.invSelf tA
  have htA_unit : IsUnit (algebraMap A (Localization.Away tA) tA) :=
    IsLocalization.Away.algebraMap_isUnit tA
  have h1 : (PowerSeries.X : PowerSeries k) • sX =
      algebraMap A (Localization.Away tA) (1 - d.a) := by
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply (PowerSeries k) A (Localization.Away tA)]
    dsimp only [sX, tA]
    rw [mul_left_comm, IsLocalization.Away.mul_invSelf, mul_one]
  have h2 : algebraMap A (Localization.Away tA) d.a * sX =
      algebraMap A (Localization.Away tA) d.c := by
    apply htA_unit.mul_left_cancel
    have hsmul : algebraMap A (Localization.Away tA) tA *
        (algebraMap A (Localization.Away tA) d.a * sX) =
        algebraMap A (Localization.Away tA) d.a * ((PowerSeries.X : PowerSeries k) • sX) := by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply (PowerSeries k) A (Localization.Away tA),
        mul_left_comm]
    rw [hsmul, h1, ← map_mul, d.hac, Algebra.smul_def, map_mul]
  let φ : dilatationAlg k A →ₐ[PowerSeries k] Localization.Away tA :=
    dilatationLift k A (IsScalarTower.toAlgHom (PowerSeries k) A (Localization.Away tA)) sX h1 h2
  have hφ_unit : IsUnit (φ.toRingHom tB) := by
    have : φ tB = algebraMap A (Localization.Away tA) tA := by
      dsimp only [tB, tA]
      rw [φ.commutes, IsScalarTower.algebraMap_apply (PowerSeries k) A (Localization.Away tA)]
    exact this ▸ htA_unit
  let toRH : Localization.Away tB →+* Localization.Away tA :=
    IsLocalization.Away.lift tB hφ_unit
  let toF : Localization.Away tB →ₐ[PowerSeries k] Localization.Away tA :=
    { toRingHom := toRH
      commutes' := fun r => by
        change toRH (algebraMap (dilatationAlg k A) _ (algebraMap (PowerSeries k) _ r)) = _
        exact (IsLocalization.Away.lift_eq tB hφ_unit _).trans (φ.commutes r) }
  let gInv : A →+* Localization.Away tB :=
    (algebraMap (dilatationAlg k A) (Localization.Away tB)).comp
      (dilatationInclAlgHom k A).toRingHom
  have htB_unit : IsUnit (gInv tA) := by
    have : dilatationInclAlgHom k A tA = tB := (dilatationInclAlgHom k A).commutes PowerSeries.X
    change IsUnit (algebraMap (dilatationAlg k A) (Localization.Away tB)
      (dilatationInclAlgHom k A tA))
    rw [this]; exact IsLocalization.Away.algebraMap_isUnit tB
  let invRH : Localization.Away tA →+* Localization.Away tB :=
    IsLocalization.Away.lift tA htB_unit
  let invF : Localization.Away tA →ₐ[PowerSeries k] Localization.Away tB :=
    { toRingHom := invRH
      commutes' := fun r => by
        change invRH (algebraMap A _ (algebraMap (PowerSeries k) A r)) = _
        rw [IsLocalization.Away.lift_eq tA htB_unit]
        simp [gInv, IsScalarTower.algebraMap_apply (PowerSeries k) A (dilatationAlg k A),
          IsScalarTower.algebraMap_apply (PowerSeries k) (dilatationAlg k A)] }
  refine AlgEquiv.ofAlgHom toF invF ?_ ?_
  · apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers tA)
    ext r
    change toRH (invRH (algebraMap A _ r)) = algebraMap A _ r
    rw [IsLocalization.Away.lift_eq tA htB_unit r]
    change toRH (algebraMap (dilatationAlg k A) _ (dilatationInclAlgHom k A r)) = _
    rw [IsLocalization.Away.lift_eq tB hφ_unit]
    exact AlgHom.congr_fun (dilatationLift_comp_incl k A _ sX h1 h2) r
  · apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers tB)
    apply RingHom.ext
    have halg : ((invF.comp toF).comp
        (IsScalarTower.toAlgHom (PowerSeries k) (dilatationAlg k A) _)) =
        IsScalarTower.toAlgHom (PowerSeries k) (dilatationAlg k A) _ := by
      refine dilatation_algHom_ext k A ?_ ?_
      · ext r
        change invRH (toRH (algebraMap (dilatationAlg k A) _ (dilatationInclAlgHom k A r))) =
          algebraMap (dilatationAlg k A) _ (dilatationInclAlgHom k A r)
        rw [IsLocalization.Away.lift_eq tB hφ_unit]
        have hφr : φ.toRingHom (dilatationInclAlgHom k A r) = algebraMap A _ r :=
          AlgHom.congr_fun (dilatationLift_comp_incl k A _ sX h1 h2) r
        rw [hφr, IsLocalization.Away.lift_eq tA htB_unit r]
        rfl
      · change invRH (toRH (algebraMap (dilatationAlg k A) _ (dilatationGen k A))) =
          algebraMap (dilatationAlg k A) _ (dilatationGen k A)
        rw [IsLocalization.Away.lift_eq tB hφ_unit]
        have hφX : φ.toRingHom (dilatationGen k A) = sX :=
          dilatationLift_gen k A _ sX h1 h2
        rw [hφX]
        apply htB_unit.mul_left_cancel
        have h1' : algebraMap A (Localization.Away tA) tA * sX =
            algebraMap A (Localization.Away tA) (1 - d.a) := by
          rw [← IsScalarTower.algebraMap_apply (PowerSeries k) A (Localization.Away tA),
            ← Algebra.smul_def, h1]
        have hinv_t : invRH (algebraMap A (Localization.Away tA) tA) = gInv tA :=
          IsLocalization.Away.lift_eq tA htB_unit tA
        have hinv_sub : invRH (algebraMap A (Localization.Away tA) (1 - d.a)) = gInv (1 - d.a) :=
          IsLocalization.Away.lift_eq tA htB_unit (1 - d.a)
        have hL : gInv tA * invRH sX = gInv (1 - d.a) := by
          rw [← hinv_t, ← map_mul, h1', hinv_sub]
        rw [hL]
        dsimp only [gInv, tA]
        rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          ← map_mul, (dilatationInclAlgHom k A).commutes, ← Algebra.smul_def, dilatationGen_mul_X]
    intro x
    exact AlgHom.congr_fun halg x

/-- **Smoothness of the elementary dilatation**: `dilatationAlg k A` is smooth over
`PowerSeries k`. -/
scoped instance dilatationAlg_smooth : Algebra.Smooth (PowerSeries k) (dilatationAlg k A) := by
  let d := dilatationLiftData k A
  have hsmoothA_a : Algebra.Smooth (PowerSeries k) (Localization.Away d.a) :=
    Algebra.Smooth.comp (PowerSeries k) A (Localization.Away d.a)
  have hsmoothA_t : Algebra.Smooth (PowerSeries k)
      (Localization.Away (algebraMap (PowerSeries k) A PowerSeries.X)) :=
    Algebra.Smooth.comp (PowerSeries k) A _
  have hsub_a : (PrimeSpectrum.basicOpen (dilatationInclAlgHom k A d.a) :
      Set (PrimeSpectrum (dilatationAlg k A))) ⊆
      Algebra.smoothLocus (PowerSeries k) (dilatationAlg k A) :=
    (Algebra.basicOpen_subset_smoothLocus_iff_smooth).mpr
      (Algebra.Smooth.of_equiv (dilatationLocAEquiv k A).symm)
  have hsub_t : (PrimeSpectrum.basicOpen
      (algebraMap (PowerSeries k) (dilatationAlg k A) PowerSeries.X) :
      Set (PrimeSpectrum (dilatationAlg k A))) ⊆
      Algebra.smoothLocus (PowerSeries k) (dilatationAlg k A) :=
    (Algebra.basicOpen_subset_smoothLocus_iff_smooth).mpr
      (Algebra.Smooth.of_equiv (dilatationLocXEquiv k A).symm)
  have huniv : Algebra.smoothLocus (PowerSeries k) (dilatationAlg k A) = Set.univ := by
    rw [Set.eq_univ_iff_forall]; intro p
    by_cases ha : dilatationInclAlgHom k A d.a ∈ p.asIdeal
    · refine hsub_t ?_
      rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]; intro ht
      have h1 : (1 : dilatationAlg k A) ∈ p.asIdeal := by
        have hsum : dilatationInclAlgHom k A d.a +
            (PowerSeries.X : PowerSeries k) • dilatationGen k A = 1 := by
          rw [dilatationGen_mul_X, map_sub, map_one]; ring
        rw [← hsum]
        exact p.asIdeal.add_mem ha (by rw [Algebra.smul_def]; exact p.asIdeal.mul_mem_right _ ht)
      exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    · exact hsub_a (by simpa [PrimeSpectrum.mem_basicOpen] using ha)
  exact ⟨Algebra.smoothLocus_eq_univ_iff.mp huniv, inferInstance⟩

/-- `dilatationAlg k A` is flat over `PowerSeries k`. -/
scoped instance dilatationAlg_flat : Module.Flat (PowerSeries k) (dilatationAlg k A) :=
  Algebra.Smooth.flat (PowerSeries k) (dilatationAlg k A)

private noncomputable def dilatationCounitPair :
    { f : dilatationAlg k A →ₐ[PowerSeries k] PowerSeries k //
      f.comp (dilatationInclAlgHom k A) = _root_.Bialgebra.counitAlgHom (PowerSeries k) A } := by
  let d := dilatationLiftData k A
  have hε0 : PowerSeries.constantCoeff
      (_root_.Bialgebra.counitAlgHom (PowerSeries k) A (1 - d.a)) = 0 := by
    let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
    let _ : IsNoetherianRing (k ⊗[PowerSeries k] A) :=
      Algebra.FiniteType.isNoetherianRing k (k ⊗[PowerSeries k] A)
    let _ : LocallyConnectedSpace (PrimeSpectrum (k ⊗[PowerSeries k] A)) := inferInstance
    have h1 : (_root_.Bialgebra.counitAlgHom k (k ⊗[PowerSeries k] A))
        ((1 : k) ⊗ₜ[PowerSeries k] d.a) = 1 := by
      rw [d.ha]
      exact AlgHom.map_connectedComponentIdempotent_kernelPoint_eq_one
        (_root_.Bialgebra.counitAlgHom k (k ⊗[PowerSeries k] A))
    have h2 : (_root_.Bialgebra.counitAlgHom k (k ⊗[PowerSeries k] A))
        ((1 : k) ⊗ₜ[PowerSeries k] d.a) =
        PowerSeries.constantCoeff (_root_.Bialgebra.counitAlgHom (PowerSeries k) A d.a) := by
      rw [Bialgebra.counitAlgHom_apply, TensorProduct.counit_tmul, Bialgebra.counit_one,
        Algebra.smul_def, mul_one, Bialgebra.counitAlgHom_apply]; rfl
    rw [map_sub, map_one, map_sub, map_one, ← h2, h1, sub_self]
  have hu_ex := powerSeries_exists_eq_X_mul hε0
  let u := hu_ex.choose
  have hu : (PowerSeries.X : PowerSeries k) • u =
      _root_.Bialgebra.counitAlgHom (PowerSeries k) A (1 - d.a) := hu_ex.choose_spec.symm
  have h2 : _root_.Bialgebra.counitAlgHom (PowerSeries k) A d.a * u =
      _root_.Bialgebra.counitAlgHom (PowerSeries k) A d.c := by
    apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := k))
    have hXu : PowerSeries.X * u = _root_.Bialgebra.counitAlgHom (PowerSeries k) A (1 - d.a) := hu
    rw [mul_left_comm, hXu, ← map_mul, d.hac, map_smul, smul_eq_mul]
  exact ⟨dilatationLift k A (_root_.Bialgebra.counitAlgHom (PowerSeries k) A) u hu h2,
    dilatationLift_comp_incl k A (_root_.Bialgebra.counitAlgHom (PowerSeries k) A) u hu h2⟩

/-- Counit of `dilatationAlg k A`. -/
noncomputable def dilatationCounit :
    dilatationAlg k A →ₐ[PowerSeries k] PowerSeries k :=
  (dilatationCounitPair k A).1

/-- The counit of `dilatationAlg k A` restricts along `dilatationInclAlgHom k A` to the counit
of `A`. -/
theorem dilatationCounit_comp_incl :
    (dilatationCounit k A).comp (dilatationInclAlgHom k A) =
      _root_.Bialgebra.counitAlgHom (PowerSeries k) A :=
  (dilatationCounitPair k A).2

private noncomputable def dilatationAntipodePair :
    { f : dilatationAlg k A →ₐ[PowerSeries k] dilatationAlg k A //
      f.comp (dilatationInclAlgHom k A) =
        (dilatationInclAlgHom k A).comp
          (_root_.HopfAlgebra.antipodeAlgHom (PowerSeries k) A) } := by
  let d := dilatationLiftData k A
  have hd_ex : ∃ y : A, _root_.HopfAlgebra.antipodeAlgHom (PowerSeries k) A d.a - d.a =
      (PowerSeries.X : PowerSeries k) • y := by
    let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
    let _ : IsNoetherianRing (k ⊗[PowerSeries k] A) :=
      Algebra.FiniteType.isNoetherianRing k (k ⊗[PowerSeries k] A)
    let _ : LocallyConnectedSpace (PrimeSpectrum (k ⊗[PowerSeries k] A)) := inferInstance
    have hiff := one_tmul_eq_zero_iff_exists_X_smul k
      (_root_.HopfAlgebra.antipodeAlgHom (PowerSeries k) A d.a - d.a)
    dsimp only at hiff
    rw [← hiff, TensorProduct.tmul_sub]
    have hS : (1 : k) ⊗ₜ[PowerSeries k]
        (_root_.HopfAlgebra.antipodeAlgHom (PowerSeries k) A d.a) =
        HopfAlgebraStruct.antipode k ((1 : k) ⊗ₜ[PowerSeries k] d.a) := by
      rw [TensorProduct.antipode_def, TensorProduct.AlgebraTensorModule.map_tmul]
      simp [HopfAlgebra.antipodeAlgHom_apply]
    rw [hS, d.ha,
      TauCeti.HopfAlgebra.antipode_connectedComponentIdempotent_augmentationPoint_eq_self, sub_self]
  let sX : dilatationAlg k A := dilatationGen k A - dilatationInclAlgHom k A hd_ex.choose
  have h1 : (PowerSeries.X : PowerSeries k) • sX =
      (dilatationInclAlgHom k A).comp (_root_.HopfAlgebra.antipodeAlgHom (PowerSeries k) A)
        (1 - d.a) := by
    dsimp only [sX]
    rw [smul_sub, dilatationGen_mul_X, ← map_smul, ← hd_ex.choose_spec, ← map_sub]
    simp only [AlgHom.comp_apply, map_sub, map_one]; ring
  have h2 : (dilatationInclAlgHom k A).comp (_root_.HopfAlgebra.antipodeAlgHom (PowerSeries k) A)
      d.a * sX =
      (dilatationInclAlgHom k A).comp (_root_.HopfAlgebra.antipodeAlgHom (PowerSeries k) A)
        d.c := by
    apply sub_eq_zero.mp; apply flat_X_smul_eq_zero (k := k)
    rw [smul_sub, ← mul_smul_comm, h1, ← map_mul, ← map_smul, ← d.hac, sub_self]
  let base := (dilatationInclAlgHom k A).comp (_root_.HopfAlgebra.antipodeAlgHom (PowerSeries k) A)
  exact ⟨dilatationLift k A base sX h1 h2, dilatationLift_comp_incl k A base sX h1 h2⟩

/-- Antipode of `dilatationAlg k A`. -/
noncomputable def dilatationAntipode :
    dilatationAlg k A →ₐ[PowerSeries k] dilatationAlg k A :=
  (dilatationAntipodePair k A).1

/-- The antipode of `dilatationAlg k A` intertwines `dilatationInclAlgHom k A` with the antipode
of `A`. -/
theorem dilatationAntipode_comp_incl :
    (dilatationAntipode k A).comp (dilatationInclAlgHom k A) =
      (dilatationInclAlgHom k A).comp (_root_.HopfAlgebra.antipodeAlgHom (PowerSeries k) A) :=
  (dilatationAntipodePair k A).2

private noncomputable def dilatationComulPair :
    { f : dilatationAlg k A →ₐ[PowerSeries k]
        (dilatationAlg k A ⊗[PowerSeries k] dilatationAlg k A) //
      f.comp (dilatationInclAlgHom k A) =
        (Algebra.TensorProduct.map (dilatationInclAlgHom k A) (dilatationInclAlgHom k A)).comp
          (_root_.Bialgebra.comulAlgHom (PowerSeries k) A) } := by
  let d := dilatationLiftData k A
  have hΔ_ex : ∃ (v₁ v₂ w : A ⊗[PowerSeries k] A),
      _root_.Bialgebra.comulAlgHom (PowerSeries k) A (1 - d.a) =
        v₁ * ((1 - d.a) ⊗ₜ[PowerSeries k] 1) +
        v₂ * ((1 : A) ⊗ₜ[PowerSeries k] (1 - d.a)) +
        (PowerSeries.X : PowerSeries k) • w := by
    let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
    let _ : IsNoetherianRing (k ⊗[PowerSeries k] A) :=
      Algebra.FiniteType.isNoetherianRing k (k ⊗[PowerSeries k] A)
    let _ : LocallyConnectedSpace (PrimeSpectrum (k ⊗[PowerSeries k] A)) := inferInstance
    let Ak := k ⊗[PowerSeries k] A
    let z₀ : PrimeSpectrum Ak := Bialgebra.augmentationPoint k Ak
    let e₀ : Ak := PrimeSpectrum.connectedComponentIdempotent z₀
    let I₀ := identityComponentHopfIdealAnyField k Ak
    have hI₀_eq : I₀.toIdeal = Ideal.span {1 - e₀} := Ideal.ext fun r => by
      rw [identityComponentHopfIdealAnyField_toIdeal]
      change r ∈ PrimeSpectrum.connectedComponentIdeal z₀ ↔ r ∈ Ideal.span {1 - e₀}
      rw [PrimeSpectrum.mem_connectedComponentIdeal_iff, Ideal.mem_span_singleton']
    have h1e : 1 - e₀ ∈ I₀.toIdeal := by
      rw [hI₀_eq]
      exact Ideal.subset_span (Set.mem_singleton _)
    have hmem : Coalgebra.comul (R := k) (1 - e₀) ∈
        Ideal.leftTensorIdeal (R := k) (B := Ak) I₀.toIdeal ⊔
          Ideal.rightTensorIdeal (R := k) (A := Ak) I₀.toIdeal :=
      I₀.comul_mem' h1e
    rw [Submodule.mem_sup] at hmem
    obtain ⟨z₁, hz₁, z₂, hz₂, hsum⟩ := hmem
    have hL : Ideal.leftTensorIdeal (R := k) (B := Ak) I₀.toIdeal =
        Ideal.span {(1 - e₀) ⊗ₜ[k] (1 : Ak)} := by
      rw [Ideal.leftTensorIdeal_def, hI₀_eq, Ideal.map_span, Set.image_singleton]
      rfl
    have hR : Ideal.rightTensorIdeal (R := k) (A := Ak) I₀.toIdeal =
        Ideal.span {(1 : Ak) ⊗ₜ[k] (1 - e₀)} := by
      rw [Ideal.rightTensorIdeal_def, hI₀_eq, Ideal.map_span, Set.image_singleton]
      rfl
    rw [hL, Ideal.mem_span_singleton] at hz₁
    rw [hR, Ideal.mem_span_singleton] at hz₂
    obtain ⟨u₁, rfl⟩ := hz₁
    obtain ⟨u₂, rfl⟩ := hz₂
    let red2 : (A ⊗[PowerSeries k] A) →ₐ[PowerSeries k] (Ak ⊗[k] Ak) :=
      Algebra.TensorProduct.lift
        ((Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := Ak) (B := Ak)
          |>.restrictScalars (PowerSeries k)).comp
          (Algebra.TensorProduct.includeRight (R := PowerSeries k) (A := k) (B := A)))
        ((Algebra.TensorProduct.includeRight (R := k) (A := Ak) (B := Ak)
          |>.restrictScalars (PowerSeries k)).comp
          (Algebra.TensorProduct.includeRight (R := PowerSeries k) (A := k) (B := A)))
        (fun _ _ => Commute.all _ _)
    let eqv2 : (k ⊗[PowerSeries k] (A ⊗[PowerSeries k] A)) ≃ₐ[k] (Ak ⊗[k] Ak) := by
      let fwd : (k ⊗[PowerSeries k] (A ⊗[PowerSeries k] A)) →ₐ[k] (Ak ⊗[k] Ak) :=
        Algebra.TensorProduct.lift (Algebra.ofId k _) red2 (fun _ _ => Commute.all _ _)
      let bwd : (Ak ⊗[k] Ak) →ₐ[k] (k ⊗[PowerSeries k] (A ⊗[PowerSeries k] A)) :=
        Algebra.TensorProduct.lift
          (Algebra.TensorProduct.map (AlgHom.id k k)
            (Algebra.TensorProduct.includeLeft (R := PowerSeries k) (S := PowerSeries k)))
          (Algebra.TensorProduct.map (AlgHom.id k k)
            (Algebra.TensorProduct.includeRight (R := PowerSeries k)))
          (fun _ _ => Commute.all _ _)
      refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
      · apply AlgHom.ext
        intro z
        induction z using TensorProduct.inductionOn with
        | add x y hx hy => simp [map_add, hx, hy]
        | tmul a b =>
          induction a using TensorProduct.inductionOn with
          | add u v hu hv => simp [TensorProduct.add_tmul, map_add, hu, hv]
          | tmul c₁ x₁ =>
            induction b using TensorProduct.inductionOn with
            | add u v hu hv => simp [TensorProduct.tmul_add, map_add, hu, hv]
            | tmul c₂ x₂ =>
              change fwd (bwd ((c₁ ⊗ₜ[PowerSeries k] x₁) ⊗ₜ[k] (c₂ ⊗ₜ[PowerSeries k] x₂))) = _
              have hb1 : bwd ((c₁ ⊗ₜ[PowerSeries k] x₁) ⊗ₜ[k] (c₂ ⊗ₜ[PowerSeries k] x₂)) =
                  (c₁ ⊗ₜ[PowerSeries k] (x₁ ⊗ₜ[PowerSeries k] (1 : A))) *
                    (c₂ ⊗ₜ[PowerSeries k] ((1 : A) ⊗ₜ[PowerSeries k] x₂)) := by
                simp only [bwd, Algebra.TensorProduct.lift_tmul]
                rfl
              rw [hb1, map_mul]
              have hf1 : fwd (c₁ ⊗ₜ[PowerSeries k] (x₁ ⊗ₜ[PowerSeries k] (1 : A))) =
                  (c₁ ⊗ₜ[PowerSeries k] x₁) ⊗ₜ[k] (1 : Ak) := by
                simp only [fwd, red2, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply,
                  AlgHom.coe_restrictScalars', Algebra.TensorProduct.includeLeft_apply,
                  map_one, mul_one, Algebra.ofId_apply]
                change (algebraMap k (Ak ⊗[k] Ak) c₁) *
                    (((1 : k) ⊗ₜ[PowerSeries k] x₁) ⊗ₜ[k] (1 : Ak)) = _
                rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
                  Algebra.algebraMap_self, RingHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul,
                  Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, one_mul]
              have hf2 : fwd (c₂ ⊗ₜ[PowerSeries k] ((1 : A) ⊗ₜ[PowerSeries k] x₂)) =
                  (1 : Ak) ⊗ₜ[k] (c₂ ⊗ₜ[PowerSeries k] x₂) := by
                simp only [fwd, red2, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply,
                  AlgHom.coe_restrictScalars', Algebra.TensorProduct.includeRight_apply,
                  map_one, one_mul, Algebra.ofId_apply]
                change (algebraMap k (Ak ⊗[k] Ak) c₂) *
                    ((1 : Ak) ⊗ₜ[k] ((1 : k) ⊗ₜ[PowerSeries k] x₂)) = _
                rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
                  Algebra.algebraMap_self, RingHom.id_apply,
                  show (c₂ ⊗ₜ[PowerSeries k] (1 : A)) ⊗ₜ[k] (1 : Ak) =
                      c₂ • ((1 : Ak) ⊗ₜ[k] (1 : Ak)) by
                    rw [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply,
                      Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
                      RingHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one],
                  smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul,
                  ← TensorProduct.tmul_smul, Algebra.smul_def,
                  Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
                  Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
              rw [hf1, hf2, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
              rfl
      · apply AlgHom.ext
        intro z
        induction z using TensorProduct.inductionOn with
        | add x y hx hy => simp [map_add, hx, hy]
        | tmul c ab =>
          induction ab using TensorProduct.inductionOn with
          | add u v hu hv => simp [TensorProduct.tmul_add, map_add, hu, hv]
          | tmul x₁ x₂ =>
            change bwd (fwd (c ⊗ₜ[PowerSeries k] (x₁ ⊗ₜ[PowerSeries k] x₂))) = _
            have hf : fwd (c ⊗ₜ[PowerSeries k] (x₁ ⊗ₜ[PowerSeries k] x₂)) =
                (c ⊗ₜ[PowerSeries k] x₁) ⊗ₜ[k] ((1 : k) ⊗ₜ[PowerSeries k] x₂) := by
              simp only [fwd, red2, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply,
                AlgHom.coe_restrictScalars', Algebra.TensorProduct.includeLeft_apply,
                Algebra.TensorProduct.includeRight_apply, Algebra.ofId_apply]
              change (algebraMap k (Ak ⊗[k] Ak) c) *
                  (((1 : k) ⊗ₜ[PowerSeries k] x₁ ⊗ₜ[k] (1 : Ak)) *
                    ((1 : Ak) ⊗ₜ[k] ((1 : k) ⊗ₜ[PowerSeries k] x₂))) = _
              rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
                Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
                Algebra.algebraMap_self, RingHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul,
                Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, one_mul]
            rw [hf]
            simp only [bwd, Algebra.TensorProduct.lift_tmul]
            change (c ⊗ₜ[PowerSeries k] (x₁ ⊗ₜ[PowerSeries k] (1 : A))) *
                ((1 : k) ⊗ₜ[PowerSeries k] ((1 : A) ⊗ₜ[PowerSeries k] x₂)) = _
            rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
              mul_one, one_mul, mul_one]
            rfl
    have hred2_eq : ∀ z : A ⊗[PowerSeries k] A,
        eqv2 ((1 : k) ⊗ₜ[PowerSeries k] z) = red2 z := fun z => by
      simp only [eqv2, AlgEquiv.ofAlgHom_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    have hred2_surj : Function.Surjective red2 := by
      intro z
      obtain ⟨v, hv⟩ := one_tmul_surjective_specialFiber k (A ⊗[PowerSeries k] A) (eqv2.symm z)
      dsimp only at hv
      refine ⟨v, ?_⟩
      rw [← hred2_eq v, hv, eqv2.apply_symm_apply]
    obtain ⟨v₁, hv₁⟩ := hred2_surj u₁
    obtain ⟨v₂, hv₂⟩ := hred2_surj u₂
    have hdiff0 : (1 : k) ⊗ₜ[PowerSeries k]
        (_root_.Bialgebra.comulAlgHom (PowerSeries k) A (1 - d.a) -
          (v₁ * ((1 - d.a) ⊗ₜ[PowerSeries k] 1) +
            v₂ * ((1 : A) ⊗ₜ[PowerSeries k] (1 - d.a)))) = 0 := by
      apply eqv2.injective
      rw [map_zero, hred2_eq, map_sub, map_add, map_mul, map_mul, hv₁, hv₂]
      have hcomul_red : red2 (_root_.Bialgebra.comulAlgHom (PowerSeries k) A (1 - d.a)) =
          Coalgebra.comul (R := k) (1 - e₀) := by
        have hgen : ∀ y : A, red2 (_root_.Bialgebra.comulAlgHom (PowerSeries k) A y) =
            Coalgebra.comul (R := k) ((1 : k) ⊗ₜ[PowerSeries k] y) := by
          intro y
          rw [TensorProduct.comul_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
            Bialgebra.comulAlgHom_apply]
          induction Coalgebra.comul (R := PowerSeries k) y using TensorProduct.inductionOn with
          | add x y hx hy => simp [TensorProduct.tmul_add, map_add, hx, hy]
          | tmul a b =>
            simp only [red2, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply,
              AlgHom.coe_restrictScalars', Algebra.TensorProduct.includeLeft_apply,
              Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
              mul_one, one_mul, TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul]
            rfl
        have := hgen (1 - d.a)
        rwa [TensorProduct.tmul_sub, show (1 : k) ⊗ₜ[PowerSeries k] (1 : A) = 1 from rfl,
          d.ha] at this
      have hL_red : red2 ((1 - d.a) ⊗ₜ[PowerSeries k] (1 : A)) = (1 - e₀) ⊗ₜ[k] (1 : Ak) := by
        simp only [red2, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply,
          AlgHom.coe_restrictScalars', Algebra.TensorProduct.includeLeft_apply,
          map_one, mul_one, map_sub]
        rw [show (1 : Ak ⊗[k] Ak) = (1 : Ak) ⊗ₜ[k] (1 : Ak) from rfl, ← TensorProduct.sub_tmul,
          Algebra.TensorProduct.includeRight_apply, d.ha]
      have hR_red : red2 ((1 : A) ⊗ₜ[PowerSeries k] (1 - d.a)) = (1 : Ak) ⊗ₜ[k] (1 - e₀) := by
        simp only [red2, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply,
          AlgHom.coe_restrictScalars', Algebra.TensorProduct.includeRight_apply,
          map_one, one_mul, map_sub]
        rw [show (1 : Ak ⊗[k] Ak) = (1 : Ak) ⊗ₜ[k] (1 : Ak) from rfl, ← TensorProduct.tmul_sub,
          Algebra.TensorProduct.includeRight_apply, d.ha]
      rw [hcomul_red, hL_red, hR_red, ← hsum, mul_comm u₁, mul_comm u₂, sub_self]
    obtain ⟨w, hw⟩ := (one_tmul_eq_zero_iff_exists_X_smul k _).mp hdiff0
    exact ⟨v₁, v₂, w, eq_add_of_sub_eq' hw⟩
  let v₁ := hΔ_ex.choose
  let v₂ := hΔ_ex.choose_spec.choose
  let w := hΔ_ex.choose_spec.choose_spec.choose
  have hΔ_eq := hΔ_ex.choose_spec.choose_spec.choose_spec
  let ι2 : (A ⊗[PowerSeries k] A) →ₐ[PowerSeries k]
      (dilatationAlg k A ⊗[PowerSeries k] dilatationAlg k A) :=
    Algebra.TensorProduct.map (dilatationInclAlgHom k A) (dilatationInclAlgHom k A)
  let dX : dilatationAlg k A ⊗[PowerSeries k] dilatationAlg k A :=
    ι2 v₁ * (dilatationGen k A ⊗ₜ[PowerSeries k] 1) +
    ι2 v₂ * ((1 : dilatationAlg k A) ⊗ₜ[PowerSeries k] dilatationGen k A) +
    ι2 w
  have h1 : (PowerSeries.X : PowerSeries k) • dX =
      ι2.comp (_root_.Bialgebra.comulAlgHom (PowerSeries k) A) (1 - d.a) := by
    rw [AlgHom.comp_apply, hΔ_eq, map_add, map_add, map_mul, map_mul, map_smul]
    dsimp only [dX]
    rw [smul_add, smul_add, ← mul_smul_comm, ← mul_smul_comm, TensorProduct.smul_tmul',
      ← TensorProduct.tmul_smul, dilatationGen_mul_X]
    simp only [ι2, d, v₁, v₂, w, Algebra.TensorProduct.map_tmul, map_one, map_sub]
  have h2 : ι2.comp (_root_.Bialgebra.comulAlgHom (PowerSeries k) A) d.a * dX =
      ι2.comp (_root_.Bialgebra.comulAlgHom (PowerSeries k) A) d.c := by
    apply sub_eq_zero.mp
    let _ : Module.Flat (PowerSeries k) (dilatationAlg k A ⊗[PowerSeries k] dilatationAlg k A) :=
      flat_tensor_of_flat
    apply flat_X_smul_eq_zero (k := k)
    rw [smul_sub, ← mul_smul_comm, h1, ← map_mul, ← map_smul, ← d.hac, sub_self]
  let base := ι2.comp (_root_.Bialgebra.comulAlgHom (PowerSeries k) A)
  exact ⟨dilatationLift k A base dX h1 h2, dilatationLift_comp_incl k A base dX h1 h2⟩

/-- Comultiplication of `dilatationAlg k A`. -/
noncomputable def dilatationComul :
    dilatationAlg k A →ₐ[PowerSeries k] (dilatationAlg k A ⊗[PowerSeries k] dilatationAlg k A) :=
  (dilatationComulPair k A).1

/-- The comultiplication of `dilatationAlg k A` intertwines `dilatationInclAlgHom k A` with the
comultiplication of `A`. -/
theorem dilatationComul_comp_incl :
    (dilatationComul k A).comp (dilatationInclAlgHom k A) =
      (Algebra.TensorProduct.map (dilatationInclAlgHom k A) (dilatationInclAlgHom k A)).comp
        (_root_.Bialgebra.comulAlgHom (PowerSeries k) A) :=
  (dilatationComulPair k A).2

/-- The `PowerSeries k`-bialgebra structure on `dilatationAlg k A`. -/
noncomputable scoped instance instBialgebraDilatationAlg :
    Bialgebra (PowerSeries k) (dilatationAlg k A) :=
  Bialgebra.ofAlgHom (dilatationComul k A) (dilatationCounit k A)
    (by
      let ι := dilatationInclAlgHom k A
      have hΔ_comp := dilatationComul_comp_incl k A
      let _ : Module.Flat (PowerSeries k)
          (dilatationAlg k A ⊗[PowerSeries k] dilatationAlg k A) := flat_tensor_of_flat
      let _ : Module.Flat (PowerSeries k)
          (dilatationAlg k A ⊗[PowerSeries k]
            (dilatationAlg k A ⊗[PowerSeries k] dilatationAlg k A)) := flat_tensor_of_flat
      apply dilatation_algHom_ext_of_torsionFree k A (fun _ => flat_X_smul_eq_zero (k := k))
      have hL : ((Algebra.TensorProduct.assoc (PowerSeries k) (PowerSeries k) (PowerSeries k)
          (dilatationAlg k A) (dilatationAlg k A) (dilatationAlg k A)).toAlgHom.comp
          ((Algebra.TensorProduct.map (dilatationComul k A) (AlgHom.id _ _)).comp
            (dilatationComul k A))).comp ι =
          (Algebra.TensorProduct.map ι (Algebra.TensorProduct.map ι ι)).comp
            (((Algebra.TensorProduct.assoc (PowerSeries k) (PowerSeries k) (PowerSeries k)
                A A A).toAlgHom).comp
              ((Algebra.TensorProduct.map (_root_.Bialgebra.comulAlgHom (PowerSeries k) A)
                (AlgHom.id _ _)).comp (_root_.Bialgebra.comulAlgHom (PowerSeries k) A))) := by
        rw [AlgHom.comp_assoc, AlgHom.comp_assoc, hΔ_comp,
          ← AlgHom.comp_assoc (Algebra.TensorProduct.map (dilatationComul k A) _),
          ← Algebra.TensorProduct.map_comp, hΔ_comp, AlgHom.id_comp, ← AlgHom.comp_assoc,
          ← AlgHom.comp_assoc, ← AlgHom.comp_assoc]
        congr 1; apply AlgHom.ext; intro z
        induction z using TensorProduct.inductionOn with
        | add x y hx hy => simp [map_add, hx, hy]
        | tmul a c =>
          simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
          induction (_root_.Bialgebra.comulAlgHom (PowerSeries k) A) a using
              TensorProduct.inductionOn with
          | add x y hx hy => simp [TensorProduct.add_tmul, map_add, hx, hy]
          | tmul u v => simp; rfl
      have hR : ((Algebra.TensorProduct.map (AlgHom.id _ _) (dilatationComul k A)).comp
          (dilatationComul k A)).comp ι =
          (Algebra.TensorProduct.map ι (Algebra.TensorProduct.map ι ι)).comp
            ((Algebra.TensorProduct.map (AlgHom.id _ _)
              (_root_.Bialgebra.comulAlgHom (PowerSeries k) A)).comp
              (_root_.Bialgebra.comulAlgHom (PowerSeries k) A)) := by
        rw [AlgHom.comp_assoc, hΔ_comp, ← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp,
          AlgHom.id_comp, hΔ_comp, ← AlgHom.comp_assoc (Algebra.TensorProduct.map ι _)]
        congr 1; apply AlgHom.ext; intro z
        induction z using TensorProduct.inductionOn with
        | add x y hx hy => simp [map_add, hx, hy]
        | tmul a b =>
          simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]; rfl
      rw [hL, hR]; congr 1; ext x
      exact LinearMap.congr_fun (Coalgebra.coassoc (R := PowerSeries k) (A := A)) x)
    (by
      let ι := dilatationInclAlgHom k A
      let _ : Module.Flat (PowerSeries k)
          (PowerSeries k ⊗[PowerSeries k] dilatationAlg k A) := flat_tensor_of_flat
      apply dilatation_algHom_ext_of_torsionFree k A (fun _ => flat_X_smul_eq_zero (k := k))
      rw [AlgHom.comp_assoc, dilatationComul_comp_incl, ← AlgHom.comp_assoc,
        ← Algebra.TensorProduct.map_comp, dilatationCounit_comp_incl, AlgHom.id_comp]
      ext x
      have hlin : ∀ z : A ⊗[PowerSeries k] A,
          Algebra.TensorProduct.map (_root_.Bialgebra.counitAlgHom (PowerSeries k) A) ι z =
          Algebra.TensorProduct.map (AlgHom.id (PowerSeries k) (PowerSeries k)) ι
            ((Coalgebra.counit (R := PowerSeries k)).rTensor A z) := fun z => by
        induction z using TensorProduct.inductionOn with
        | add u v hu hv => simp [map_add, hu, hv]
        | tmul a b => simp [Bialgebra.counitAlgHom_apply]
      change Algebra.TensorProduct.map (_root_.Bialgebra.counitAlgHom (PowerSeries k) A) ι
          (Coalgebra.comul (R := PowerSeries k) x) = (1 : PowerSeries k) ⊗ₜ[PowerSeries k] ι x
      rw [hlin, ← LinearMap.comp_apply,
        LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := PowerSeries k) (A := A)) x]
      simp)
    (by
      let ι := dilatationInclAlgHom k A
      let _ : Module.Flat (PowerSeries k)
          (dilatationAlg k A ⊗[PowerSeries k] PowerSeries k) := flat_tensor_of_flat
      apply dilatation_algHom_ext_of_torsionFree k A (fun _ => flat_X_smul_eq_zero (k := k))
      rw [AlgHom.comp_assoc, dilatationComul_comp_incl, ← AlgHom.comp_assoc,
        ← Algebra.TensorProduct.map_comp, dilatationCounit_comp_incl, AlgHom.id_comp]
      ext x
      have hlin : ∀ z : A ⊗[PowerSeries k] A,
          Algebra.TensorProduct.map ι (_root_.Bialgebra.counitAlgHom (PowerSeries k) A) z =
          Algebra.TensorProduct.map ι (AlgHom.id (PowerSeries k) (PowerSeries k))
            ((Coalgebra.counit (R := PowerSeries k)).lTensor A z) := fun z => by
        induction z using TensorProduct.inductionOn with
        | add u v hu hv => simp [map_add, hu, hv]
        | tmul a b => simp [Bialgebra.counitAlgHom_apply]
      change Algebra.TensorProduct.map ι (_root_.Bialgebra.counitAlgHom (PowerSeries k) A)
          (Coalgebra.comul (R := PowerSeries k) x) = ι x ⊗ₜ[PowerSeries k] (1 : PowerSeries k)
      rw [hlin, ← LinearMap.comp_apply,
        LinearMap.congr_fun (Coalgebra.lTensor_counit_comp_comul (R := PowerSeries k) (A := A)) x]
      simp)

/-- The `PowerSeries k`-Hopf algebra structure on `dilatationAlg k A`. -/
noncomputable scoped instance instHopfAlgebraDilatationAlg :
    _root_.HopfAlgebra (PowerSeries k) (dilatationAlg k A) :=
  _root_.HopfAlgebra.ofAlgHom (dilatationAntipode k A)
    (by
      let ι := dilatationInclAlgHom k A
      apply dilatation_algHom_ext_of_torsionFree k A (fun _ => flat_X_smul_eq_zero (k := k))
      ext x
      change (Algebra.TensorProduct.lift (dilatationAntipode k A) (AlgHom.id _ _)
          (fun _ _ => Commute.all _ _)) ((dilatationComul k A) (ι x)) =
        algebraMap (PowerSeries k) (dilatationAlg k A) (dilatationCounit k A (ι x))
      rw [← AlgHom.comp_apply (dilatationComul k A), dilatationComul_comp_incl,
        ← AlgHom.comp_apply (dilatationCounit k A), dilatationCounit_comp_incl, AlgHom.comp_apply]
      have haux : ∀ z : A ⊗[PowerSeries k] A,
          Algebra.TensorProduct.lift (dilatationAntipode k A) (AlgHom.id _ _)
            (fun _ _ => Commute.all _ _) (Algebra.TensorProduct.map ι ι z) =
          ι (LinearMap.mul' (PowerSeries k) A
            ((HopfAlgebraStruct.antipode (PowerSeries k)).rTensor A z)) := fun z => by
        induction z using TensorProduct.inductionOn with
        | add u v hu hv => simp [map_add, hu, hv]
        | tmul a b =>
          simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul,
            AlgHom.id_apply, LinearMap.rTensor_tmul, LinearMap.mul'_apply, map_mul]
          simpa [HopfAlgebra.antipodeAlgHom_apply] using
            congrArg (· * ι b) (AlgHom.congr_fun (dilatationAntipode_comp_incl k A) a)
      rw [haux, Bialgebra.comulAlgHom_apply, _root_.HopfAlgebra.mul_antipode_rTensor_comul_apply,
        ι.commutes]; rfl)
    (by
      let ι := dilatationInclAlgHom k A
      apply dilatation_algHom_ext_of_torsionFree k A (fun _ => flat_X_smul_eq_zero (k := k))
      ext x
      change (Algebra.TensorProduct.lift (AlgHom.id (PowerSeries k) (dilatationAlg k A))
          (dilatationAntipode k A) (fun _ _ => Commute.all _ _)) ((dilatationComul k A) (ι x)) =
        algebraMap (PowerSeries k) (dilatationAlg k A) (dilatationCounit k A (ι x))
      rw [← AlgHom.comp_apply (dilatationComul k A), dilatationComul_comp_incl,
        ← AlgHom.comp_apply (dilatationCounit k A), dilatationCounit_comp_incl, AlgHom.comp_apply]
      have haux : ∀ z : A ⊗[PowerSeries k] A,
          Algebra.TensorProduct.lift (AlgHom.id (PowerSeries k) (dilatationAlg k A))
            (dilatationAntipode k A)
            (fun _ _ => Commute.all _ _) (Algebra.TensorProduct.map ι ι z) =
          ι (LinearMap.mul' (PowerSeries k) A
            ((HopfAlgebraStruct.antipode (PowerSeries k)).lTensor A z)) := fun z => by
        induction z using TensorProduct.inductionOn with
        | add u v hu hv => simp [map_add, hu, hv]
        | tmul a b =>
          simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul,
            AlgHom.id_apply, LinearMap.lTensor_tmul, LinearMap.mul'_apply, map_mul]
          simpa [HopfAlgebra.antipodeAlgHom_apply] using
            congrArg (ι a * ·) (AlgHom.congr_fun (dilatationAntipode_comp_incl k A) b)
      rw [haux, Bialgebra.comulAlgHom_apply, _root_.HopfAlgebra.mul_antipode_lTensor_comul_apply,
        ι.commutes]; rfl)

/-- The canonical bialgebra homomorphism `A →ₐc[PowerSeries k] dilatationAlg k A`. -/
noncomputable def dilatationAlgIncl : A →ₐc[PowerSeries k] dilatationAlg k A :=
  BialgHom.ofAlgHom (dilatationInclAlgHom k A)
    (dilatationCounit_comp_incl k A)
    (dilatationComul_comp_incl k A).symm

/-- The underlying `PowerSeries k`-algebra homomorphism of `dilatationAlgIncl k A` is
`dilatationInclAlgHom k A`. -/
@[simp]
theorem dilatationAlgIncl_toAlgHom :
    (dilatationAlgIncl k A).toAlgHom = dilatationInclAlgHom k A :=
  AlgHom.ext fun _ => rfl

/-- The elementary dilatation `dilatationAlg k A` is nontrivial. -/
theorem nontrivial_dilatationAlg : Nontrivial (dilatationAlg k A) :=
  RingHom.domain_nontrivial (dilatationCounit k A).toRingHom

/-- Generic fiber bialgebra isomorphism
`LaurentSeries k ⊗[PowerSeries k] dilatationAlg k A ≃ₐc[LaurentSeries k]
LaurentSeries k ⊗[PowerSeries k] A`. -/
noncomputable def dilatationGenericFiberEquiv :
    (LaurentSeries k ⊗[PowerSeries k] dilatationAlg k A) ≃ₐc[LaurentSeries k]
      (LaurentSeries k ⊗[PowerSeries k] A) := by
  let d := dilatationLiftData k A
  let tInv : LaurentSeries k := HahnSeries.single (-1 : ℤ) 1
  have htInv : (PowerSeries.X : PowerSeries k) • tInv = 1 := by
    change HahnSeries.ofPowerSeries ℤ k PowerSeries.X * HahnSeries.single (-1 : ℤ) 1 = 1
    rw [HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single, add_neg_cancel, mul_one,
      HahnSeries.single_zero_one]
  let sK : LaurentSeries k ⊗[PowerSeries k] A := tInv ⊗ₜ[PowerSeries k] (1 - d.a)
  have h1 : (PowerSeries.X : PowerSeries k) • sK =
      (1 : LaurentSeries k) ⊗ₜ[PowerSeries k] (1 - d.a) := by
    dsimp only [sK]; rw [TensorProduct.smul_tmul', htInv]
  have h2 : ((1 : LaurentSeries k) ⊗ₜ[PowerSeries k] d.a) * sK =
      (1 : LaurentSeries k) ⊗ₜ[PowerSeries k] d.c := by
    dsimp only [sK]
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, d.hac, ← TensorProduct.smul_tmul, htInv]
  let φB : dilatationAlg k A →ₐ[PowerSeries k] (LaurentSeries k ⊗[PowerSeries k] A) :=
    dilatationLift k A
      (Algebra.TensorProduct.includeRight (R := PowerSeries k) (A := LaurentSeries k) (B := A))
      sK h1 h2
  let fwd : (LaurentSeries k ⊗[PowerSeries k] dilatationAlg k A) →ₐ[LaurentSeries k]
      (LaurentSeries k ⊗[PowerSeries k] A) :=
    Algebra.TensorProduct.lift (Algebra.TensorProduct.includeLeft (R := PowerSeries k)
      (S := LaurentSeries k)) φB (fun _ _ => Commute.all _ _)
  let bwdBialg : (LaurentSeries k ⊗[PowerSeries k] A) →ₐc[LaurentSeries k]
      (LaurentSeries k ⊗[PowerSeries k] dilatationAlg k A) :=
    BialgHom.ofAlgHom
      (Algebra.TensorProduct.map (AlgHom.id (LaurentSeries k) (LaurentSeries k))
        (dilatationInclAlgHom k A))
      (by
        apply Algebra.TensorProduct.ext (AlgHom.ext fun c => by simp) (AlgHom.ext fun r => ?_)
        simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars',
          Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          Bialgebra.counitAlgHom_apply, TensorProduct.counit_tmul, Bialgebra.counit_one]
        have hc' : Coalgebra.counit (R := PowerSeries k) (dilatationInclAlgHom k A r) =
            Coalgebra.counit (R := PowerSeries k) r :=
          AlgHom.congr_fun (dilatationCounit_comp_incl k A) r
        rw [hc'])
      (by
        apply Algebra.TensorProduct.ext (AlgHom.ext fun c => by
          have hcomul : Coalgebra.comul (R := LaurentSeries k) c =
              c ⊗ₜ[LaurentSeries k] (1 : LaurentSeries k) := by
            rw [← mul_one c, ← smul_eq_mul, map_smul, Bialgebra.comul_one,
              Algebra.TensorProduct.one_def, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
            Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one,
            Bialgebra.comulAlgHom_apply, TensorProduct.comul_tmul, Bialgebra.comul_one,
            Algebra.TensorProduct.one_def, hcomul,
            TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul])
          (AlgHom.ext fun r => ?_)
        simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars',
          Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          Bialgebra.comulAlgHom_apply]
        rw [TensorProduct.comul_tmul, TensorProduct.comul_tmul, Bialgebra.comul_one,
          Algebra.TensorProduct.one_def]
        have hΔ : Coalgebra.comul (R := PowerSeries k) (dilatationInclAlgHom k A r) =
            Algebra.TensorProduct.map (dilatationInclAlgHom k A) (dilatationInclAlgHom k A)
              (Coalgebra.comul (R := PowerSeries k) r) :=
          AlgHom.congr_fun (dilatationComul_comp_incl k A) r
        rw [hΔ]
        induction Coalgebra.comul (R := PowerSeries k) r using TensorProduct.inductionOn with
        | add x y hx hy => simp [TensorProduct.tmul_add, map_add, hx, hy]
        | tmul a b => simp [TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul])
  let eqv : (LaurentSeries k ⊗[PowerSeries k] dilatationAlg k A) ≃ₐ[LaurentSeries k]
      (LaurentSeries k ⊗[PowerSeries k] A) :=
    AlgEquiv.ofAlgHom fwd bwdBialg.toAlgHom
      (by
        apply Algebra.TensorProduct.ext (AlgHom.ext fun c => by simp [fwd, bwdBialg])
          (AlgHom.ext fun r => ?_)
        change fwd ((1 : LaurentSeries k) ⊗ₜ[PowerSeries k] dilatationInclAlgHom k A r) =
          (1 : LaurentSeries k) ⊗ₜ[PowerSeries k] r
        simp only [fwd, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
        exact AlgHom.congr_fun (dilatationLift_comp_incl k A
          (Algebra.TensorProduct.includeRight (R := PowerSeries k) (A := LaurentSeries k) (B := A))
          sK h1 h2) r)
      (by
        apply AlgHom.ext; intro z
        induction z using TensorProduct.inductionOn with
        | add x y hx hy => simp [map_add, hx, hy]
        | tmul c b =>
          have hright : ((bwdBialg.toAlgHom.comp fwd).restrictScalars (PowerSeries k)).comp
              (Algebra.TensorProduct.includeRight (R := PowerSeries k) (A := LaurentSeries k)
                (B := dilatationAlg k A)) =
              Algebra.TensorProduct.includeRight (R := PowerSeries k) (A := LaurentSeries k)
                (B := dilatationAlg k A) := by
            refine dilatation_algHom_ext k A ?_ ?_
            · ext r
              simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars',
                Algebra.TensorProduct.includeRight_apply, fwd, Algebra.TensorProduct.lift_tmul,
                map_one, one_mul]
              have hφ : φB (dilatationInclAlgHom k A r) =
                  (1 : LaurentSeries k) ⊗ₜ[PowerSeries k] r :=
                AlgHom.congr_fun (dilatationLift_comp_incl k A _ sK h1 h2) r
              rw [hφ]; simp [bwdBialg]
            · simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars',
                Algebra.TensorProduct.includeRight_apply, fwd, Algebra.TensorProduct.lift_tmul,
                map_one, one_mul]
              have hφ : φB (dilatationGen k A) = sK := dilatationLift_gen k A _ sK h1 h2
              rw [hφ]
              change tInv ⊗ₜ[PowerSeries k] dilatationInclAlgHom k A (1 - d.a) =
                (1 : LaurentSeries k) ⊗ₜ[PowerSeries k] dilatationGen k A
              rw [← dilatationGen_mul_X, ← TensorProduct.smul_tmul, htInv]
          have hc : c ⊗ₜ[PowerSeries k] b =
              algebraMap (LaurentSeries k) _ c * ((1 : LaurentSeries k) ⊗ₜ[PowerSeries k] b) := by
            rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
              Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          rw [hc, map_mul, AlgHom.commutes]; exact congrArg _ (AlgHom.congr_fun hright b))
  exact (BialgEquiv.ofBijective bwdBialg eqv.symm.bijective).symm

/-- The inverse of `dilatationGenericFiberEquiv k A` acts on pure tensors by applying
`dilatationAlgIncl k A` to the right factor. -/
@[simp]
theorem dilatationGenericFiberEquiv_symm_tmul (c : LaurentSeries k) (r : A) :
    (dilatationGenericFiberEquiv k A).symm (c ⊗ₜ[PowerSeries k] r) =
      c ⊗ₜ[PowerSeries k] dilatationAlgIncl k A r := by
  rfl

/-- Special fiber algebra isomorphism
`k ⊗[PowerSeries k] dilatationAlg k A ≃ₐ[k] (k ⊗[PowerSeries k] A) ⧸ I₀`. -/
noncomputable def dilatationSpecialFiberEquiv :
    let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
    (k ⊗[PowerSeries k] dilatationAlg k A) ≃ₐ[k]
      ((k ⊗[PowerSeries k] A) ⧸
        (identityComponentHopfIdealAnyField k (k ⊗[PowerSeries k] A)).toIdeal) := by
  let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
  let _ : IsNoetherianRing (k ⊗[PowerSeries k] A) :=
    Algebra.FiniteType.isNoetherianRing k (k ⊗[PowerSeries k] A)
  let _ : LocallyConnectedSpace (PrimeSpectrum (k ⊗[PowerSeries k] A)) := inferInstance
  let d := dilatationLiftData k A
  let Ak := k ⊗[PowerSeries k] A
  let z₀ : PrimeSpectrum Ak := Bialgebra.augmentationPoint k Ak
  let I₀ := (identityComponentHopfIdealAnyField k Ak).toIdeal
  have hI₀_def : I₀ = PrimeSpectrum.connectedComponentIdeal z₀ :=
    identityComponentHopfIdealAnyField_toIdeal k Ak
  let q : Ak →ₐ[k] Ak ⧸ I₀ := Ideal.Quotient.mkₐ k I₀
  let red : A →ₐ[PowerSeries k] Ak ⧸ I₀ :=
    (q.restrictScalars (PowerSeries k)).comp
      (Algebra.TensorProduct.includeRight (R := PowerSeries k) (A := k) (B := A))
  have hX1 : (PowerSeries.X : PowerSeries k) • (1 : k) = 0 := by
    change PowerSeries.constantCoeff PowerSeries.X * 1 = 0; simp
  have hX_zero : ∀ y : Ak ⧸ I₀, (PowerSeries.X : PowerSeries k) • y = 0 := fun y => by
    rw [← smul_one_smul k (PowerSeries.X : PowerSeries k) y, hX1, zero_smul]
  have hreda : red d.a = 1 := by
    rw [← sub_eq_zero, ← neg_eq_zero, neg_sub]
    change Ideal.Quotient.mk I₀ (1 - (1 : k) ⊗ₜ[PowerSeries k] d.a) = 0
    rw [d.ha, Ideal.Quotient.eq_zero_iff_mem, hI₀_def]
    exact PrimeSpectrum.mem_connectedComponentIdeal_iff.mpr ⟨1, one_mul _⟩
  have h1 : (PowerSeries.X : PowerSeries k) • red d.c = red (1 - d.a) := by
    rw [hX_zero, map_sub, map_one, hreda, sub_self]
  have h2 : red d.a * red d.c = red d.c := by rw [hreda, one_mul]
  let φB : dilatationAlg k A →ₐ[PowerSeries k] Ak ⧸ I₀ :=
    dilatationLift k A red (red d.c) h1 h2
  let fwd : (k ⊗[PowerSeries k] dilatationAlg k A) →ₐ[k] Ak ⧸ I₀ :=
    Algebra.TensorProduct.lift (Algebra.ofId k _) φB (fun _ _ => Commute.all _ _)
  let bwd : (Ak ⧸ I₀) →ₐ[k] (k ⊗[PowerSeries k] dilatationAlg k A) :=
    Ideal.Quotient.liftₐ I₀
      (Algebra.TensorProduct.map (AlgHom.id k k) (dilatationInclAlgHom k A))
      (fun x hx => by
        rw [hI₀_def] at hx
        obtain ⟨r, rfl⟩ := PrimeSpectrum.mem_connectedComponentIdeal_iff.mp hx
        have h1sub : (1 : k ⊗[PowerSeries k] dilatationAlg k A) -
            (1 : k) ⊗ₜ[PowerSeries k] dilatationInclAlgHom k A d.a = 0 := by
          rw [Algebra.TensorProduct.one_def, ← map_one (dilatationInclAlgHom k A),
            ← TensorProduct.tmul_sub, ← map_sub, ← dilatationGen_mul_X, ← TensorProduct.smul_tmul,
            hX1, TensorProduct.zero_tmul]
        rw [map_mul, map_sub, map_one, ← d.ha, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          h1sub, mul_zero])
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply Ideal.Quotient.algHom_ext k
    apply Algebra.TensorProduct.ext
      (AlgHom.ext fun c => by
        have hb : bwd (q (c ⊗ₜ[PowerSeries k] 1)) = c ⊗ₜ[PowerSeries k] 1 := by
          change Algebra.TensorProduct.map (AlgHom.id k k) (dilatationInclAlgHom k A)
            (c ⊗ₜ[PowerSeries k] 1) = _; simp
        change fwd (bwd (q (c ⊗ₜ[PowerSeries k] 1))) = q (c ⊗ₜ[PowerSeries k] 1)
        rw [hb]; simp only [fwd, Algebra.TensorProduct.lift_tmul, map_one, mul_one,
          Algebra.ofId_apply]; rfl)
      (AlgHom.ext fun r => by
        have hb : bwd (q ((1 : k) ⊗ₜ[PowerSeries k] r)) =
            (1 : k) ⊗ₜ[PowerSeries k] dilatationInclAlgHom k A r := by
          change Algebra.TensorProduct.map (AlgHom.id k k) (dilatationInclAlgHom k A)
            ((1 : k) ⊗ₜ[PowerSeries k] r) = _; simp
        change fwd (bwd (q ((1 : k) ⊗ₜ[PowerSeries k] r))) = q ((1 : k) ⊗ₜ[PowerSeries k] r)
        rw [hb]; simp only [fwd, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
        exact AlgHom.congr_fun (dilatationLift_comp_incl k A red (red d.c) h1 h2) r)
  · apply AlgHom.ext; intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp [map_add, hx, hy]
    | tmul c b =>
      have hright : ((bwd.comp fwd).restrictScalars (PowerSeries k)).comp
          (Algebra.TensorProduct.includeRight (R := PowerSeries k) (A := k)
            (B := dilatationAlg k A)) =
          Algebra.TensorProduct.includeRight (R := PowerSeries k) (A := k)
            (B := dilatationAlg k A) := by
        refine dilatation_algHom_ext k A ?_ ?_
        · ext r
          simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars',
            Algebra.TensorProduct.includeRight_apply, fwd, Algebra.TensorProduct.lift_tmul,
            map_one, one_mul]
          have hφ : φB (dilatationInclAlgHom k A r) = red r :=
            AlgHom.congr_fun (dilatationLift_comp_incl k A red (red d.c) h1 h2) r
          rw [hφ]
          change Algebra.TensorProduct.map (AlgHom.id k k) (dilatationInclAlgHom k A)
            ((1 : k) ⊗ₜ[PowerSeries k] r) = _; simp
        · simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars',
            Algebra.TensorProduct.includeRight_apply, fwd, Algebra.TensorProduct.lift_tmul,
            map_one, one_mul]
          have hφ : φB (dilatationGen k A) = red d.c :=
            dilatationLift_gen k A red (red d.c) h1 h2
          rw [hφ]
          change (1 : k) ⊗ₜ[PowerSeries k] dilatationInclAlgHom k A d.c =
            (1 : k) ⊗ₜ[PowerSeries k] dilatationGen k A
          rw [← dilatationGen_mul_a]
          have h1a : (1 : k) ⊗ₜ[PowerSeries k] dilatationInclAlgHom k A d.a = 1 := by
            have hsub : dilatationInclAlgHom k A d.a =
                1 - (PowerSeries.X : PowerSeries k) • dilatationGen k A := by
              rw [dilatationGen_mul_X, map_sub, map_one]; ring
            rw [hsub, TensorProduct.tmul_sub, ← TensorProduct.smul_tmul, hX1,
              TensorProduct.zero_tmul, sub_zero]; rfl
          rw [show (1 : k) ⊗ₜ[PowerSeries k] (dilatationInclAlgHom k A d.a * dilatationGen k A) =
              ((1 : k) ⊗ₜ[PowerSeries k] dilatationInclAlgHom k A d.a) *
                ((1 : k) ⊗ₜ[PowerSeries k] dilatationGen k A) by
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul], h1a, one_mul]
      have hc : c ⊗ₜ[PowerSeries k] b =
          algebraMap k _ c * ((1 : k) ⊗ₜ[PowerSeries k] b) := by
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hc, map_mul, AlgHom.commutes]; exact congrArg _ (AlgHom.congr_fun hright b)

/-- **Geometric connectedness of the special fiber of `dilatationAlg k A`**. -/
theorem geometricallyConnected_dilatationSpecialFiber :
    let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
    TauCeti.geometricallyConnectedCommHopfAlgProperty k
      (TauCeti.CommHopfAlgCat.baseChange (K := k)
        (_root_.CommHopfAlgCat.of (PowerSeries k) (dilatationAlg k A))) := by
  dsimp only
  let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
  rw [TauCeti.geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace_baseChange
    k (AlgebraicClosure k)]
  have hQ := geometricallyConnected_quotient_identityComponentHopfIdealAnyField k
    (k ⊗[PowerSeries k] A)
  rw [TauCeti.geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace_baseChange
    k (AlgebraicClosure k)] at hQ
  let eqv := Algebra.TensorProduct.congr (AlgEquiv.refl (R := k) (A₁ := AlgebraicClosure k))
    ((CommHopfAlgCat.baseChangeAlgEquiv
        (_root_.CommHopfAlgCat.of (PowerSeries k) (dilatationAlg k A))).trans
      (dilatationSpecialFiberEquiv k A))
  exact (PrimeSpectrum.homeomorphOfRingEquiv eqv.toRingEquiv).connectedSpace_iff.mpr hQ

omit [Algebra.Smooth (PowerSeries k) A] in
/-- Reduction modulo `PowerSeries.X` of a `PowerSeries k`-point
`f : A →ₐ[PowerSeries k] PowerSeries k` to a `k`-point of the special fiber
`k ⊗[PowerSeries k] A`. -/
noncomputable def powerSeriesSpecializeHom (f : A →ₐ[PowerSeries k] PowerSeries k) :
    let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
    (k ⊗[PowerSeries k] A) →ₐ[k] k := by
  let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
  let cHom : PowerSeries k →ₐ[PowerSeries k] k := Algebra.ofId (PowerSeries k) k
  exact Algebra.TensorProduct.lift (AlgHom.id k k) (cHom.comp f) (fun _ _ => Commute.all _ _)

omit [Algebra.Smooth (PowerSeries k) A] in
/-- Evaluating `powerSeriesSpecializeHom k A f` on `1 ⊗ₜ r` yields the constant coefficient of
`f r`. -/
@[simp]
theorem powerSeriesSpecializeHom_one_tmul (f : A →ₐ[PowerSeries k] PowerSeries k) (r : A) :
    let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
    powerSeriesSpecializeHom k A f ((1 : k) ⊗ₜ[PowerSeries k] r) =
      PowerSeries.constantCoeff (f r) := by
  simp [powerSeriesSpecializeHom, Algebra.ofId_apply]; rfl

/-- **Integral points characterization of `dilatationAlg k A`**: a `PowerSeries k`-point
`f : A →ₐ[PowerSeries k] PowerSeries k` lifts (uniquely) to `dilatationAlg k A` if and only if
its specialization modulo `t` lies in the identity component of the special fiber `Spec A_k`. -/
theorem dilatationAlg_existsUnique_lift_iff (f : A →ₐ[PowerSeries k] PowerSeries k) :
    (∃! g : dilatationAlg k A →ₐ[PowerSeries k] PowerSeries k,
        g.comp (dilatationAlgIncl k A).toAlgHom = f) ↔
      let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
      (AlgHom.kernelPoint (powerSeriesSpecializeHom k A f) :
          PrimeSpectrum (k ⊗[PowerSeries k] A)) ∈
        connectedComponent (Bialgebra.augmentationPoint k (k ⊗[PowerSeries k] A) :
          PrimeSpectrum (k ⊗[PowerSeries k] A)) := by
  dsimp only
  let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
  let _ : IsNoetherianRing (k ⊗[PowerSeries k] A) :=
    Algebra.FiniteType.isNoetherianRing k (k ⊗[PowerSeries k] A)
  let _ : LocallyConnectedSpace (PrimeSpectrum (k ⊗[PowerSeries k] A)) := inferInstance
  let d := dilatationLiftData k A
  let z₀ : PrimeSpectrum (k ⊗[PowerSeries k] A) :=
    Bialgebra.augmentationPoint k (k ⊗[PowerSeries k] A)
  let p : PrimeSpectrum (k ⊗[PowerSeries k] A) :=
    AlgHom.kernelPoint (powerSeriesSpecializeHom k A f)
  have hmem_iff : p ∈ connectedComponent z₀ ↔ PowerSeries.constantCoeff (f d.a) = 1 := by
    rw [← PrimeSpectrum.basicOpen_connectedComponentIdempotent, SetLike.mem_coe,
      PrimeSpectrum.mem_basicOpen, AlgHom.kernelPoint_asIdeal, RingHom.mem_ker, ← d.ha]
    dsimp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [powerSeriesSpecializeHom_one_tmul]
    have hidem : IsIdempotentElem (PowerSeries.constantCoeff (f d.a)) := by
      have h0 : PowerSeries.constantCoeff (f (d.a * (1 - d.a))) = 0 := by
        rw [d.hac, map_smul, smul_eq_mul, map_mul]; simp
      rw [map_mul, map_sub, map_one, map_mul, map_sub, map_one, mul_sub, mul_one,
        sub_eq_zero] at h0
      exact h0.symm
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp hidem with h | h <;> simp [h]
  change _ ↔ p ∈ connectedComponent z₀
  rw [hmem_iff]
  constructor
  · rintro ⟨g, hg, -⟩
    have h1 : f (1 - d.a) = (PowerSeries.X : PowerSeries k) * g (dilatationGen k A) := by
      rw [← hg, AlgHom.comp_apply, dilatationAlgIncl_toAlgHom, ← dilatationGen_mul_X,
        map_smul, smul_eq_mul]
    have h0 := congrArg PowerSeries.constantCoeff h1
    simp only [map_sub, map_one, map_mul, PowerSeries.constantCoeff_X, zero_mul, sub_eq_zero] at h0
    exact h0.symm
  · intro hfa
    have h0 : PowerSeries.constantCoeff (f (1 - d.a)) = 0 := by
      rw [map_sub, map_one, map_sub, map_one, hfa, sub_self]
    obtain ⟨r, hr⟩ := powerSeries_exists_eq_X_mul h0
    have h1 : (PowerSeries.X : PowerSeries k) • r = f (1 - d.a) := hr.symm
    have h2 : f d.a * r = f d.c := by
      apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := k))
      have hXr : PowerSeries.X * r = f (1 - d.a) := h1
      rw [mul_left_comm, hXr, ← map_mul, d.hac, map_smul, smul_eq_mul]
    refine ⟨dilatationLift k A f r h1 h2, dilatationLift_comp_incl k A f r h1 h2, fun g hg => ?_⟩
    refine dilatation_algHom_ext_of_torsionFree k A
      (fun z hz => mul_left_cancel₀ PowerSeries.X_ne_zero (by simpa using hz)) ?_
    rw [← dilatationAlgIncl_toAlgHom, hg, dilatationAlgIncl_toAlgHom,
      dilatationLift_comp_incl k A f r h1 h2]

end DilatationInstances

end AlgebraicGeometry.Parahoric
