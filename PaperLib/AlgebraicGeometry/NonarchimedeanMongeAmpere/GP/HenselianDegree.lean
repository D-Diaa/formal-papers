module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.Valuation.ValuationRing

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.RingTheory.Henselian.Integral
import TauCeti.RingTheory.Henselization.IndEtale
import TauCeti.RingTheory.Henselization.Local
import TauCeti.RingTheory.Henselization.Quotient

/-!
# Non-Noetherian Ramification–Inertia Degree Formula via Henselization

This module proves the localized ramification–inertia scaling formula over an arbitrary
valuation ring `A₀` (without any Noetherianity or discreteness hypothesis on `A₀`):
for finite extensions `A₀ → R₁ → R₂` of integral domains and any prime ideal `q₁` of `R₁`
lying over `maximalIdeal A₀`,
```
∑_{q₂ | q₁} e(q₂ / A₀) · [κ(q₂) : κ(q₁)] = [K₂ : K₁] · e(q₁ / A₀).
```
The proof base-changes along the faithfully flat Henselization `H` of `A₀` at `maximalIdeal A₀`,
lifts the idempotent cutting out `q₁` in the Artinian fiber `p.Fiber R₁` to `H ⊗[A₀] R₁`,
obtains finite-free direct summands over the local ring `H` via
`Module.free_of_flat_of_isLocalRing`, and compares their ranks over the generic fiber
`H ⊗[A₀] Frac(A₀)` and the special fiber `κ(p)`.

The Gauss valuation ring results on `MvPolynomial (Fin d) O` live in `GaussValuation.lean`.
-/

public section

universe u

open TensorProduct IsLocalRing
open scoped BigOperators nonZeroDivisors

namespace AlgebraicGeometry.HenselianDegree

/-! ### Part 1: Integral Extensions and Generic Tensor Identification -/

section GenericLocalization

private lemma exists_mul_eq_algebraMap_of_isIntegral {A₀ R : Type u}
    [CommRing A₀] [IsDomain A₀] [CommRing R] [IsDomain R] [Algebra A₀ R]
    [FaithfulSMul A₀ R] [Algebra.IsIntegral A₀ R] {r : R} (hr : r ≠ 0) :
    ∃ (s : R) (a : A₀), a ≠ 0 ∧ r * s = algebraMap A₀ R a := by
  obtain ⟨P, hPmonic, hP0⟩ := Algebra.IsIntegral.isIntegral (R := A₀) r
  suffices ∀ n : ℕ, ∀ Q : Polynomial A₀, Q ≠ 0 → Q.natDegree ≤ n →
      Polynomial.aeval r Q = 0 →
      ∃ (s : R) (a : A₀), a ≠ 0 ∧ r * s = algebraMap A₀ R a by
    exact this P.natDegree P hPmonic.ne_zero le_rfl hP0
  intro n
  induction n with
  | zero =>
    intro Q hQne hQdeg hQ0
    rw [Polynomial.natDegree_le_iff_degree_le] at hQdeg
    have hQc : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_degree_le_zero hQdeg
    have hcoeff0 : Q.coeff 0 ≠ 0 := fun h0 ↦ hQne (by rw [hQc, h0, map_zero])
    rw [hQc, Polynomial.aeval_C] at hQ0
    exact absurd ((FaithfulSMul.algebraMap_injective A₀ R).eq_iff.mp
      (hQ0.trans (map_zero _).symm)) hcoeff0
  | succ n ih =>
    intro Q hQne hQdeg hQ0
    by_cases hc0 : Q.coeff 0 = 0
    · have hdiv : Q = Polynomial.X * Q.divX := by
        have h := Polynomial.divX_mul_X_add Q
        rw [hc0, map_zero, add_zero, mul_comm] at h
        exact h.symm
      have hdiv_ne : Q.divX ≠ 0 := fun h0 ↦ hQne (by rw [hdiv, h0, mul_zero])
      have hdiv_deg : Q.divX.natDegree ≤ n := by
        rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
        omega
      have hdiv_0 : Polynomial.aeval r Q.divX = 0 := by
        have hmul : r * Polynomial.aeval r Q.divX = 0 := by
          have := congrArg (Polynomial.aeval r) hdiv
          rw [hQ0, map_mul, Polynomial.aeval_X] at this
          exact this.symm
        exact (mul_eq_zero.mp hmul).resolve_left hr
      exact ih Q.divX hdiv_ne hdiv_deg hdiv_0
    · have hsplit : Polynomial.X * Q.divX + Polynomial.C (Q.coeff 0) = Q := by
        rw [mul_comm Polynomial.X, Polynomial.divX_mul_X_add]
      refine ⟨-Polynomial.aeval r Q.divX, Q.coeff 0, hc0, ?_⟩
      have hmul : r * Polynomial.aeval r Q.divX + algebraMap A₀ R (Q.coeff 0) = 0 := by
        have h := congrArg (Polynomial.aeval r) hsplit
        rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, hQ0] at h
        exact h
      rw [mul_neg]
      linear_combination -hmul

private lemma exists_common_denom_tmul {A₀ R : Type u} [CommRing A₀] [IsDomain A₀]
    [CommRing R] [Algebra A₀ R] (z : FractionRing A₀ ⊗[A₀] R) :
    ∃ (a : A₀) (r : R), a ≠ 0 ∧ a • z = (1 : FractionRing A₀) ⊗ₜ[A₀] r := by
  induction z using TensorProduct.inductionOn with
  | tmul k r =>
    obtain ⟨⟨b, c⟩, hk⟩ := IsLocalization.surj A₀⁰ k
    have hc : (c : A₀) ≠ 0 := nonZeroDivisors.ne_zero c.2
    refine ⟨c, b • r, hc, ?_⟩
    have hsm : ((c : A₀) • k) = algebraMap A₀ (FractionRing A₀) b := by
      rw [Algebra.smul_def, mul_comm]
      exact hk
    rw [TensorProduct.smul_tmul', hsm, ← mul_one (algebraMap A₀ (FractionRing A₀) b),
      ← Algebra.smul_def, TensorProduct.smul_tmul]
  | add x y ihx ihy =>
    obtain ⟨a₁, r₁, ha₁, hx⟩ := ihx
    obtain ⟨a₂, r₂, ha₂, hy⟩ := ihy
    refine ⟨a₁ * a₂, a₂ • r₁ + a₁ • r₂, mul_ne_zero ha₁ ha₂, ?_⟩
    rw [smul_add, mul_comm a₁ a₂, mul_smul, hx, mul_comm a₂ a₁, mul_smul, hy,
      ← TensorProduct.tmul_smul, ← TensorProduct.tmul_smul, ← TensorProduct.tmul_add]

private noncomputable def fractionRingTensorEquiv {A₀ R K : Type u}
    [CommRing A₀] [IsDomain A₀] [CommRing R] [IsDomain R] [Algebra A₀ R]
    [FaithfulSMul A₀ R] [Algebra.IsIntegral A₀ R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra A₀ K] [IsScalarTower A₀ R K]
    [Algebra (FractionRing A₀) K] [IsScalarTower A₀ (FractionRing A₀) K] :
    FractionRing A₀ ⊗[A₀] R ≃ₐ[A₀] K := by
  let φ : FractionRing A₀ ⊗[A₀] R →ₐ[A₀] K :=
    Algebra.TensorProduct.lift (IsScalarTower.toAlgHom A₀ (FractionRing A₀) K)
      (IsScalarTower.toAlgHom A₀ R K) (fun _ _ ↦ Commute.all _ _)
  have hinj : Function.Injective φ := by
    rw [RingHom.injective_iff_ker_eq_bot]
    change RingHom.ker φ.toRingHom = ⊥
    rw [eq_bot_iff]
    intro z hz
    obtain ⟨a, r, ha, hzr⟩ := exists_common_denom_tmul z
    have hφ0 : φ (a • z) = 0 := by rw [map_smul, show φ z = 0 from hz, smul_zero]
    rw [hzr] at hφ0
    have hr0 : algebraMap R K r = 0 := by simpa [φ] using hφ0
    have hr : r = 0 := (IsFractionRing.injective R K) (hr0.trans (map_zero _).symm)
    rw [hr, TensorProduct.tmul_zero] at hzr
    have ha_unit : algebraMap A₀ (FractionRing A₀) a ≠ 0 :=
      fun h ↦ ha ((IsFractionRing.injective A₀ (FractionRing A₀)) (h.trans (map_zero _).symm))
    have hmul :
        ((algebraMap A₀ (FractionRing A₀) a)⁻¹ ⊗ₜ[A₀] (1 : R)) * (a • z) = z := by
      have h1 : (algebraMap A₀ (FractionRing A₀) a ⊗ₜ[A₀] (1 : R)) * z = a • z := by
        rw [← Algebra.TensorProduct.algebraMap_apply, ← Algebra.smul_def]
      rw [← h1, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, inv_mul_cancel₀ ha_unit,
        one_mul, ← Algebra.TensorProduct.one_def, one_mul]
    rw [hzr, mul_zero] at hmul
    exact hmul.symm
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨⟨r, s⟩, hys⟩ := IsLocalization.surj R⁰ y
    have hs0 : (s : R) ≠ 0 := nonZeroDivisors.ne_zero s.2
    obtain ⟨t, a, ha0, hst⟩ := exists_mul_eq_algebraMap_of_isIntegral (A₀ := A₀) hs0
    have haK : algebraMap A₀ K a ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply A₀ R K]
      intro h
      have : algebraMap A₀ R a = 0 :=
        (IsFractionRing.injective R K) (h.trans (map_zero _).symm)
      exact ha0 ((FaithfulSMul.algebraMap_injective A₀ R) (this.trans (map_zero _).symm))
    refine ⟨(algebraMap A₀ (FractionRing A₀) a)⁻¹ ⊗ₜ[A₀] (r * t), ?_⟩
    simp only [φ, Algebra.TensorProduct.lift_tmul, IsScalarTower.coe_toAlgHom',
      map_inv₀, map_mul]
    have htower : algebraMap (FractionRing A₀) K (algebraMap A₀ (FractionRing A₀) a) =
        algebraMap A₀ K a := (IsScalarTower.algebraMap_apply A₀ (FractionRing A₀) K a).symm
    rw [htower]
    have hmul_st : algebraMap R K s * algebraMap R K t = algebraMap A₀ K a := by
      rw [← map_mul, hst, ← IsScalarTower.algebraMap_apply A₀ R K]
    have hy_eq : y * algebraMap A₀ K a = algebraMap R K r * algebraMap R K t := by
      calc y * algebraMap A₀ K a
          = y * (algebraMap R K s * algebraMap R K t) := by rw [hmul_st]
        _ = (y * algebraMap R K s) * algebraMap R K t := by ring
        _ = algebraMap R K r * algebraMap R K t := by rw [hys]
    rw [inv_mul_eq_iff_eq_mul₀ haK, ← hy_eq, mul_comm]
  exact AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩

/-- Flatness of an integral domain algebra over a valuation ring `A₀` with injective structure
map. -/
private lemma flat_of_valuationRing {A₀ R : Type u} [CommRing A₀] [IsDomain A₀]
    [ValuationRing A₀] [CommRing R] [IsDomain R] [Algebra A₀ R] [FaithfulSMul A₀ R] :
    Module.Flat A₀ R := by
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,
    ← Submodule.isTorsionFree_iff_torsion_eq_bot]
  exact ⟨fun a ha r₁ r₂ h ↦ by
    have ha0 : a ≠ 0 :=
      fun h0 ↦ one_ne_zero (ha.left (by dsimp; rw [h0, zero_mul, zero_mul]))
    have haR : algebraMap A₀ R a ≠ 0 :=
      fun h0 ↦ ha0 ((FaithfulSMul.algebraMap_injective A₀ R) (h0.trans (map_zero _).symm))
    exact mul_left_cancel₀ haR (by simpa [Algebra.smul_def] using h)⟩

end GenericLocalization

/-! ### Part 3: Fixed-Point Submodules, Base Change, and Fiber Decompositions -/

section CornerAndFiber

/-- An idempotent in a commutative local ring is either `0` or `1`. -/
private lemma isIdempotentElem_eq_zero_or_one {A : Type u} [CommRing A] [IsLocalRing A]
    {e : A} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  have hmul : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self e with hu | hu
  · right
    have : 1 - e = 0 := hu.mul_right_eq_zero.mp hmul
    exact (sub_eq_zero.mp this).symm
  · left
    exact hu.mul_left_eq_zero.mp hmul

/-- The fixed-point `S`-submodule `{ x : T | e * x = x }` cut out by an idempotent `e : T`. -/
private def fixedSubmodule (S : Type u) [CommRing S] {T : Type u} [CommRing T] [Algebra S T]
    (e : T) : Submodule S T :=
  LinearMap.range (LinearMap.mulLeft S e)

private lemma mem_fixedSubmodule_iff {S T : Type u} [CommRing S] [CommRing T] [Algebra S T]
    {e : T} (he : IsIdempotentElem e) {x : T} :
    x ∈ fixedSubmodule S e ↔ e * x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    simp only [LinearMap.mulLeft_apply, ← mul_assoc, he.eq]
  · intro hx
    exact ⟨x, hx⟩

private lemma finite_fixedSubmodule {S T : Type u} [CommRing S] [CommRing T] [Algebra S T]
    [Module.Finite S T] (e : T) : Module.Finite S (fixedSubmodule S e) :=
  Module.Finite.range (LinearMap.mulLeft S e)

private lemma flat_fixedSubmodule {S T : Type u} [CommRing S] [CommRing T] [Algebra S T]
    [Module.Flat S T] {e : T} (he : IsIdempotentElem e) :
    Module.Flat S (fixedSubmodule S e) := by
  let r : T →ₗ[S] fixedSubmodule S e := (LinearMap.mulLeft S e).rangeRestrict
  let i : fixedSubmodule S e →ₗ[S] T := (fixedSubmodule S e).subtype
  have hri : r.comp i = LinearMap.id := by
    ext ⟨x, hx⟩
    exact (mem_fixedSubmodule_iff he).mp hx
  exact Module.Flat.of_retract i r hri

/-- Base change commutes with taking the fixed-point submodule of an idempotent. -/
private noncomputable def baseChangeFixedSubmoduleEquiv {H B T : Type u}
    [CommRing H] [CommRing B] [Algebra H B] [CommRing T] [Algebra H T]
    {e : T} (he : IsIdempotentElem e) :
    B ⊗[H] fixedSubmodule H e ≃ₗ[B] fixedSubmodule B ((1 : B) ⊗ₜ[H] e) := by
  let i : fixedSubmodule H e →ₗ[H] T := (fixedSubmodule H e).subtype
  let r : T →ₗ[H] fixedSubmodule H e := (LinearMap.mulLeft H e).rangeRestrict
  have heB : IsIdempotentElem ((1 : B) ⊗ₜ[H] e) := by
    change ((1 : B) ⊗ₜ[H] e) * ((1 : B) ⊗ₜ[H] e) = (1 : B) ⊗ₜ[H] e
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, he.eq]
  let fwd : B ⊗[H] fixedSubmodule H e →ₗ[B] fixedSubmodule B ((1 : B) ⊗ₜ[H] e) :=
    LinearMap.codRestrict (fixedSubmodule B ((1 : B) ⊗ₜ[H] e)) (i.baseChange B) fun z ↦ by
      rw [mem_fixedSubmodule_iff heB]
      induction z using TensorProduct.inductionOn with
      | tmul b m =>
        change ((1 : B) ⊗ₜ[H] e) * (b ⊗ₜ[H] (m : T)) = b ⊗ₜ[H] (m : T)
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, (mem_fixedSubmodule_iff he).mp m.2]
      | add x y ihx ihy => rw [map_add, mul_add, ihx, ihy]
  let bwd : fixedSubmodule B ((1 : B) ⊗ₜ[H] e) →ₗ[B] B ⊗[H] fixedSubmodule H e :=
    (r.baseChange B).comp (fixedSubmodule B ((1 : B) ⊗ₜ[H] e)).subtype
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · ext ⟨z, hz⟩
    have hze : ((1 : B) ⊗ₜ[H] e) * z = z := (mem_fixedSubmodule_iff heB).mp hz
    change ((i.baseChange B) ((r.baseChange B) z)) = z
    have hir : ∀ w : B ⊗[H] T, (i.baseChange B) ((r.baseChange B) w) =
        ((1 : B) ⊗ₜ[H] e) * w := by
      intro w
      induction w using TensorProduct.inductionOn with
      | tmul b t =>
        change b ⊗ₜ[H] (e * t) = ((1 : B) ⊗ₜ[H] e) * (b ⊗ₜ[H] t)
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      | add x y ihx ihy => rw [map_add, map_add, mul_add, ihx, ihy]
    rw [hir z, hze]
  · refine LinearMap.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | tmul b m =>
      change (r.baseChange B) (b ⊗ₜ[H] (m : T)) = b ⊗ₜ[H] m
      simp only [LinearMap.baseChange_tmul]
      congr 1
      exact Subtype.ext ((mem_fixedSubmodule_iff he).mp m.2)
    | add x y ihx ihy => rw [map_add, map_add, ihx, ihy]

/-- An `S`-algebra equivalence transports `fixedSubmodule S e` to `fixedSubmodule S (φ e)`. -/
private noncomputable def fixedSubmoduleEquivOfAlgEquiv {S T₁ T₂ : Type u}
    [CommRing S] [CommRing T₁] [Algebra S T₁] [CommRing T₂] [Algebra S T₂]
    (φ : T₁ ≃ₐ[S] T₂) {e : T₁} (he : IsIdempotentElem e) :
    fixedSubmodule S e ≃ₗ[S] fixedSubmodule S (φ e) := by
  have he' : IsIdempotentElem (φ e) := he.map φ.toRingHom
  refine LinearEquiv.ofLinearMap
    (LinearMap.codRestrict _ (φ.toLinearMap.comp (fixedSubmodule S e).subtype)
      fun ⟨x, hx⟩ ↦ by
        rw [mem_fixedSubmodule_iff he']
        change φ e * φ x = φ x
        rw [← map_mul, (mem_fixedSubmodule_iff he).mp hx])
    (LinearMap.codRestrict _ (φ.symm.toLinearMap.comp (fixedSubmodule S (φ e)).subtype)
      fun ⟨y, hy⟩ ↦ by
        rw [mem_fixedSubmodule_iff he]
        change e * φ.symm y = φ.symm y
        have h1 : φ (e * φ.symm y) = y := by
          rw [map_mul, φ.apply_symm_apply]
          exact (mem_fixedSubmodule_iff he').mp hy
        exact φ.injective (h1.trans (φ.apply_symm_apply y).symm))
    (by ext ⟨y, hy⟩; exact φ.apply_symm_apply y)
    (by ext ⟨x, hx⟩; exact φ.symm_apply_apply x)

/-- Base change preserves `Module.finrank` for finite free modules over a ring `H` when the target
commutative `H`-algebra `B` is nontrivial. -/
private lemma finrank_baseChange_eq {H B M : Type u} [CommRing H] [Nontrivial H]
    [CommRing B] [Nontrivial B] [Algebra H B]
    [AddCommGroup M] [Module H M] [Module.Free H M] [Module.Finite H M] :
    Module.finrank B (B ⊗[H] M) = Module.finrank H M := by
  let b := Module.Free.chooseBasis H M
  have _ : Fintype (Module.Free.ChooseBasisIndex H M) := Module.Free.ChooseBasisIndex.fintype H M
  have h1 : Module.finrank B (B ⊗[H] M) = Fintype.card (Module.Free.ChooseBasisIndex H M) :=
    Module.finrank_eq_card_basis (b.baseChange B)
  have h2 : Module.finrank H M = Fintype.card (Module.Free.ChooseBasisIndex H M) :=
    Module.finrank_eq_card_basis b
  exact h1.trans h2.symm

/-- Equal `finrank` across a bijection respecting addition and scalar multiplication along a field
isomorphism `e : F₁ ≃+* F₂`. -/
private lemma finrank_eq_of_ringEquiv {F₁ F₂ M₁ M₂ : Type u} [Field F₁] [Field F₂]
    [AddCommGroup M₁] [Module F₁ M₁] [Module.Finite F₁ M₁]
    [AddCommGroup M₂] [Module F₂ M₂]
    (e : F₁ ≃+* F₂) (f : M₁ ≃+ M₂)
    (hsmul : ∀ (c : F₁) (m : M₁), f (c • m) = e c • f m) :
    Module.finrank F₁ M₁ = Module.finrank F₂ M₂ := by
  let b := Module.Free.chooseBasis F₁ M₁
  let ι := Module.Free.ChooseBasisIndex F₁ M₁
  have _ : Fintype ι := Module.Free.ChooseBasisIndex.fintype F₁ M₁
  have hsymm_smul :
      ∀ (c : F₂) (m : M₂), f.symm (c • m) = e.symm c • f.symm m := fun c m ↦ by
    apply f.injective
    rw [f.apply_symm_apply, hsmul, e.apply_symm_apply, f.apply_symm_apply]
  let repr₂ : M₂ ≃ₗ[F₂] (ι →₀ F₂) :=
    { toFun := fun m ↦ (b.repr (f.symm m)).mapRange e (map_zero e)
      invFun := fun g ↦ f (b.repr.symm (g.mapRange e.symm (map_zero e.symm)))
      map_add' := fun x y ↦ by
        ext i
        simp [map_add]
      map_smul' := fun c x ↦ by
        ext i
        simp only [RingHom.id_apply, Finsupp.mapRange_apply, Finsupp.coe_smul, Pi.smul_apply,
          smul_eq_mul]
        rw [hsymm_smul c x, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, e.apply_symm_apply]
      left_inv := fun m ↦ by
        dsimp only
        have hm : ((b.repr (f.symm m)).mapRange e (map_zero e)).mapRange e.symm
            (map_zero e.symm) = b.repr (f.symm m) := by
          ext i; simp
        rw [hm, b.repr.symm_apply_apply, f.apply_symm_apply]
      right_inv := fun g ↦ by
        dsimp only
        rw [f.symm_apply_apply, b.repr.apply_symm_apply]
        ext i; simp }
  let b₂ : Module.Basis ι F₂ M₂ := Module.Basis.ofRepr repr₂
  rw [Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis b₂]

/-- For a finite `F`-algebra `R` over a field `F`, `Module.finrank F (fixedSubmodule F e)` equals
the sum of `Module.finrank F (Localization.AtPrime P.asIdeal)` over the primes `P` with
`e ∉ P`. -/
private lemma finrank_fixedSubmodule_artinian {F R : Type u} [Field F] [CommRing R] [Algebra F R]
    [Module.Finite F R] {e : R} (he : IsIdempotentElem e)
    [Fintype { P : PrimeSpectrum R // e ∉ P.asIdeal }] :
    Module.finrank F (fixedSubmodule F e) =
      ∑ P : { P : PrimeSpectrum R // e ∉ P.asIdeal },
        Module.finrank F (Localization.AtPrime P.1.asIdeal) := by
  classical
  have _ : IsArtinianRing R := isArtinian_of_tower F inferInstance
  let _ : Fintype (PrimeSpectrum R) := Fintype.ofFinite (PrimeSpectrum R)
  have _ : ∀ P : PrimeSpectrum R, Module.Finite F (Localization.AtPrime P.asIdeal) :=
    fun P ↦ Module.Finite.of_surjective
      (Algebra.algHom F R (Localization.AtPrime P.asIdeal)).toLinearMap
      (IsArtinianRing.localization_surjective P.asIdeal.primeCompl (Localization.AtPrime P.asIdeal))
  let Φ : R ≃ₐ[F] ∀ P : PrimeSpectrum R, Localization.AtPrime P.asIdeal :=
    (PrimeSpectrum.toPiLocalizationEquiv R).restrictScalars F
  have hcoord (P : PrimeSpectrum R) :
      Φ e P = if e ∉ P.asIdeal then (1 : Localization.AtPrime P.asIdeal) else 0 := by
    have hval : Φ e P = algebraMap R (Localization.AtPrime P.asIdeal) e := rfl
    rw [hval]
    have hid : IsIdempotentElem (algebraMap R (Localization.AtPrime P.asIdeal) e) :=
      he.map (algebraMap R _)
    rcases isIdempotentElem_eq_zero_or_one hid with h0 | h1
    · have hmem : e ∈ P.asIdeal := by
        rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P.asIdeal)
          P.asIdeal, h0]
        exact Ideal.zero_mem _
      simp [hmem, h0]
    · have hnmem : e ∉ P.asIdeal := by
        intro hm
        have hm' := (IsLocalization.AtPrime.to_map_mem_maximal_iff
          (Localization.AtPrime P.asIdeal) P.asIdeal e).mpr hm
        rw [h1] at hm'
        exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top
          (Ideal.eq_top_of_isUnit_mem _ hm' isUnit_one)
      simp [hnmem, h1]
  let S := { P : PrimeSpectrum R // e ∉ P.asIdeal }
  let fwd : fixedSubmodule F e →ₗ[F] ∀ P : S, Localization.AtPrime P.1.asIdeal :=
    { toFun := fun x P ↦ Φ x.1 P.1
      map_add' := fun x y ↦ by ext P; simp
      map_smul' := fun c x ↦ by ext P; simp }
  let bwd : (∀ P : S, Localization.AtPrime P.1.asIdeal) →ₗ[F] fixedSubmodule F e :=
    { toFun := fun g ↦
        ⟨Φ.symm (fun P ↦ if hP : e ∉ P.asIdeal then g ⟨P, hP⟩ else 0), by
          rw [mem_fixedSubmodule_iff he]
          apply Φ.injective
          ext P
          simp only [map_mul, Pi.mul_apply, Φ.apply_symm_apply, hcoord P]
          by_cases hP : e ∉ P.asIdeal
          · simp [hP]
          · simp [hP]⟩
      map_add' := fun g₁ g₂ ↦ by
        apply Subtype.ext
        apply Φ.injective
        ext P
        simp only [Submodule.coe_add, map_add, Pi.add_apply, Φ.apply_symm_apply]
        by_cases hP : e ∉ P.asIdeal <;> simp [hP]
      map_smul' := fun c g ↦ by
        apply Subtype.ext
        apply Φ.injective
        ext P
        simp only [RingHom.id_apply, SetLike.val_smul, map_smul, Pi.smul_apply,
          Φ.apply_symm_apply]
        by_cases hP : e ∉ P.asIdeal <;> simp [hP] }
  have eqv : fixedSubmodule F e ≃ₗ[F] ∀ P : S, Localization.AtPrime P.1.asIdeal :=
    LinearEquiv.ofLinearMap fwd bwd
      (by
        refine LinearMap.ext fun g ↦ ?_
        ext P
        rcases P with ⟨P, hP⟩
        change Φ (Φ.symm (fun Q ↦ if hQ : e ∉ Q.asIdeal then g ⟨Q, hQ⟩ else 0)) P = g ⟨P, hP⟩
        rw [Φ.apply_symm_apply]
        simp [hP])
      (by
        refine LinearMap.ext fun ⟨x, hx⟩ ↦ Subtype.ext ?_
        apply Φ.injective
        ext P
        have hxe : e * x = x := (mem_fixedSubmodule_iff he).mp hx
        change Φ (Φ.symm (fun Q ↦ if hQ : e ∉ Q.asIdeal then Φ x Q else 0)) P = Φ x P
        rw [Φ.apply_symm_apply]
        by_cases hP : e ∉ P.asIdeal
        · simp [hP]
        · simp only [hP, ↓reduceDIte]
          have hm : Φ e P * Φ x P = Φ x P := by
            have := congrFun (congrArg Φ hxe) P
            simpa only [map_mul, Pi.mul_apply] using this
          rw [hcoord P, ite_eq_right_iff.mpr (fun h ↦ absurd h hP), zero_mul] at hm
          exact hm)
  exact eqv.finrank_eq.trans (Module.finrank_pi_fintype F)

/-- For any prime `q` of `p.Fiber S`, the `κ(p)`-dimension of `(p.Fiber S)_q` equals
`e(r / R) * f(r / R)` where `r = q ∩ S`. -/
private lemma finrank_localization_fiber_eq {R S : Type u} [CommRing R] (p : Ideal R) [p.IsPrime]
    [CommRing S] [Algebra R S] [Module.Finite R S] (q : PrimeSpectrum (p.Fiber S)) :
    Module.finrank p.ResidueField (Localization.AtPrime q.1) =
      (q.1.comap (Algebra.TensorProduct.includeRight : S →ₐ[R] p.Fiber S)).ramificationIdx R *
      (q.1.comap (Algebra.TensorProduct.includeRight : S →ₐ[R] p.Fiber S)).inertiaDeg R := by
  set r : Ideal S := q.1.comap (Algebra.TensorProduct.includeRight : S →ₐ[R] p.Fiber S)
  have hr_eq : r = (PrimeSpectrum.primesOverOrderIsoFiber R S p).symm q := by
    rw [PrimeSpectrum.coe_primesOverOrderIsoFiber_symm_apply]
  have _ : r.IsPrime := Ideal.IsPrime.comap _
  have _ : r.LiesOver p := hr_eq ▸ ((PrimeSpectrum.primesOverOrderIsoFiber R S p).symm q).2.2
  let _ := Localization.AtPrime.algebraOfLiesOver p r
  rw [Ideal.ramificationIdx_eq p r, Ideal.inertiaDeg_eq p r]
  let Rp := Localization.AtPrime p
  let Sq := Localization.AtPrime q.1
  let Sr := Localization.AtPrime r
  let κp := p.ResidueField
  let κr := r.ResidueField
  let A := Sr ⧸ p.map (algebraMap R Sr)
  suffices Module.length Sr A * Module.finrank κp κr = Module.finrank κp Sq by
    have := congrArg ENat.toNat this
    simpa using this.symm
  calc Module.length Sr A * Module.finrank κp κr
      = Module.length Sr A * Module.length κp κr := by rw [Module.length_eq_finrank]
    _ = Module.length Rp A := (IsLocalRing.length_restrictScalars Rp Sr A).symm
    _ = Module.length Rp Sq :=
        (Ideal.Fiber.localizationAlgEquivQuotient p q.1).toLinearEquiv.length_eq.symm
    _ = Module.length κp Sq := Module.length_eq_of_surjective IsLocalRing.residue_surjective
    _ = Module.finrank κp Sq := Module.length_eq_finrank κp Sq

/-- For a local ring `A₀` with maximal ideal `p`, the canonical map `A₀ ⧸ p → p.ResidueField`
is an `A₀`-algebra equivalence. -/
private noncomputable def quotientMaximalEquivResidueField (A₀ : Type u) [CommRing A₀]
    [IsLocalRing A₀] :
    (A₀ ⧸ IsLocalRing.maximalIdeal A₀) ≃ₐ[A₀]
      (IsLocalRing.maximalIdeal A₀).ResidueField := by
  let p := IsLocalRing.maximalIdeal A₀
  have _ : p.IsMaximal := IsLocalRing.maximalIdeal.isMaximal A₀
  let _ : Field (A₀ ⧸ p) := Ideal.Quotient.field p
  let f : A₀ ⧸ p →ₐ[A₀] p.ResidueField :=
    Ideal.Quotient.liftₐ p (Algebra.ofId A₀ p.ResidueField) fun a ha ↦ by
      change algebraMap A₀ p.ResidueField a = 0
      rw [Ideal.algebraMap_residueField_eq_zero]
      exact ha
  have hinj : Function.Injective f := f.toRingHom.injective
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨⟨a, s⟩, hx_eq⟩ := IsLocalization.mk'_surjective p.primeCompl x
    have hs_unit : IsUnit (s : A₀) := by
      by_contra hnu
      exact s.2 ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    obtain ⟨u, hu⟩ := hs_unit
    refine ⟨Ideal.Quotient.mk p (a * u⁻¹), ?_⟩
    change algebraMap A₀ p.ResidueField (a * u⁻¹) = IsLocalRing.residue _ x
    have hx : x = algebraMap A₀ (Localization.AtPrime p) (a * u⁻¹) := by
      rw [← hx_eq]
      change IsLocalization.mk' (Localization.AtPrime p) a s = _
      rw [IsLocalization.mk'_eq_iff_eq_mul, ← map_mul, mul_assoc, ← hu, Units.inv_mul, mul_one]
    rw [hx]
    rfl
  exact AlgEquiv.ofBijective f ⟨hinj, hsurj⟩

/-- Reusable `A₀`-algebra equivalence `kH ⊗[H] (H ⊗[A₀] R) ≃ₐ[A₀] p.Fiber R` via
`cancelBaseChange`. -/
private noncomputable def fiberTensorEquiv {A₀ H kH R : Type u}
    [CommRing A₀] (p : Ideal A₀) [p.IsPrime]
    [CommRing H] [Algebra A₀ H]
    [CommRing kH] [Algebra A₀ kH] [Algebra H kH] [IsScalarTower A₀ H kH]
    [CommRing R] [Algebra A₀ R]
    (eRes : kH ≃ₐ[A₀] p.ResidueField) :
    kH ⊗[H] (H ⊗[A₀] R) ≃ₐ[A₀] p.Fiber R :=
  ((Algebra.TensorProduct.cancelBaseChange A₀ H kH kH R).restrictScalars A₀).trans
    (Algebra.TensorProduct.congr eRes AlgEquiv.refl)

private lemma fiberTensorEquiv_tmul {A₀ H kH R : Type u}
    [CommRing A₀] (p : Ideal A₀) [p.IsPrime]
    [CommRing H] [Algebra A₀ H]
    [CommRing kH] [Algebra A₀ kH] [Algebra H kH] [IsScalarTower A₀ H kH]
    [CommRing R] [Algebra A₀ R]
    (eRes : kH ≃ₐ[A₀] p.ResidueField) (c : kH) (h : H) (r : R) :
    fiberTensorEquiv p eRes (c ⊗ₜ[H] (h ⊗ₜ[A₀] r)) =
      eRes (algebraMap H kH h * c) ⊗ₜ[A₀] r := by
  simp [fiberTensorEquiv, Algebra.smul_def]

/-- Reusable `(H ⊗[A₀] K₀)`-algebra equivalence
`(H ⊗[A₀] K₀) ⊗[H] (H ⊗[A₀] R) ≃ₐ[H ⊗[A₀] K₀] H ⊗[A₀] K` built from `cancelBaseChange`,
`assoc`, and `congr`. -/
private noncomputable def genericTensorEquiv {A₀ H K₀ R K : Type u}
    [CommRing A₀] [CommRing H] [Algebra A₀ H]
    [CommRing K₀] [Algebra A₀ K₀]
    [CommRing R] [Algebra A₀ R]
    [CommRing K] [Algebra A₀ K] [Algebra K₀ K] [Algebra R K]
    (eK : K₀ ⊗[A₀] R ≃ₐ[A₀] K)
    (heK_tmul : ∀ (k : K₀) (r : R),
      eK (k ⊗ₜ[A₀] r) = algebraMap K₀ K k * algebraMap R K r)
    [Algebra (H ⊗[A₀] K₀) (H ⊗[A₀] K)]
    (hAlg : ∀ (h : H) (k : K₀),
      algebraMap (H ⊗[A₀] K₀) (H ⊗[A₀] K) (h ⊗ₜ[A₀] k) =
        h ⊗ₜ[A₀] algebraMap K₀ K k) :
    (H ⊗[A₀] K₀) ⊗[H] (H ⊗[A₀] R) ≃ₐ[H ⊗[A₀] K₀] (H ⊗[A₀] K) := by
  let HK := H ⊗[A₀] K₀
  let e1 : HK ⊗[H] (H ⊗[A₀] R) ≃ₐ[A₀] HK ⊗[A₀] R :=
    (Algebra.TensorProduct.cancelBaseChange A₀ H H HK R).restrictScalars A₀
  let e2 : HK ⊗[A₀] R ≃ₐ[A₀] H ⊗[A₀] (K₀ ⊗[A₀] R) :=
    Algebra.TensorProduct.assoc A₀ A₀ A₀ H K₀ R
  let e3 : H ⊗[A₀] (K₀ ⊗[A₀] R) ≃ₐ[A₀] H ⊗[A₀] K :=
    Algebra.TensorProduct.congr AlgEquiv.refl eK
  let eAll : HK ⊗[H] (H ⊗[A₀] R) ≃ₐ[A₀] H ⊗[A₀] K := e1.trans (e2.trans e3)
  exact
    { eAll.toRingEquiv with
      commutes' := fun x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul h k =>
          change e3 (e2 (e1 ((h ⊗ₜ[A₀] k) ⊗ₜ[H] ((1 : H) ⊗ₜ[A₀] (1 : R))))) =
            algebraMap HK (H ⊗[A₀] K) (h ⊗ₜ[A₀] k)
          rw [hAlg]
          have h1 : e1 ((h ⊗ₜ[A₀] k) ⊗ₜ[H] ((1 : H) ⊗ₜ[A₀] (1 : R))) =
              (h ⊗ₜ[A₀] k) ⊗ₜ[A₀] (1 : R) := by
            simp [e1]
          have h2 : e2 ((h ⊗ₜ[A₀] k) ⊗ₜ[A₀] (1 : R)) =
              h ⊗ₜ[A₀] (k ⊗ₜ[A₀] (1 : R)) := by
            change Algebra.TensorProduct.assoc A₀ A₀ A₀ H K₀ R
              ((h ⊗ₜ[A₀] k) ⊗ₜ[A₀] (1 : R)) = _
            rw [Algebra.TensorProduct.assoc_tmul]
          rw [h1, h2]
          change (Algebra.TensorProduct.map (AlgHom.id A₀ H) eK.toAlgHom)
            (h ⊗ₜ[A₀] (k ⊗ₜ[A₀] (1 : R))) = h ⊗ₜ[A₀] algebraMap K₀ K k
          rw [Algebra.TensorProduct.map_tmul]
          simp [heK_tmul]
        | add a b iha ihb =>
          change eAll ((a + b) ⊗ₜ[H] (1 : H ⊗[A₀] R)) =
            algebraMap HK (H ⊗[A₀] K) (a + b)
          rw [TensorProduct.add_tmul, map_add, map_add]
          exact congrArg₂ (· + ·) iha ihb }

private lemma genericTensorEquiv_tmul {A₀ H K₀ R K : Type u}
    [CommRing A₀] [CommRing H] [Algebra A₀ H]
    [CommRing K₀] [Algebra A₀ K₀]
    [CommRing R] [Algebra A₀ R]
    [CommRing K] [Algebra A₀ K] [Algebra K₀ K] [Algebra R K]
    (eK : K₀ ⊗[A₀] R ≃ₐ[A₀] K)
    (heK_tmul : ∀ (k : K₀) (r : R),
      eK (k ⊗ₜ[A₀] r) = algebraMap K₀ K k * algebraMap R K r)
    [Algebra (H ⊗[A₀] K₀) (H ⊗[A₀] K)]
    (hAlg : ∀ (h : H) (k : K₀),
      algebraMap (H ⊗[A₀] K₀) (H ⊗[A₀] K) (h ⊗ₜ[A₀] k) =
        h ⊗ₜ[A₀] algebraMap K₀ K k)
    (h : H) (r : R) :
    genericTensorEquiv eK heK_tmul hAlg ((1 : H ⊗[A₀] K₀) ⊗ₜ[H] (h ⊗ₜ[A₀] r)) =
      h ⊗ₜ[A₀] algebraMap R K r := by
  change (Algebra.TensorProduct.congr AlgEquiv.refl eK)
      (Algebra.TensorProduct.assoc A₀ A₀ A₀ H K₀ R
        ((Algebra.TensorProduct.cancelBaseChange A₀ H H (H ⊗[A₀] K₀) R)
          (((1 : H) ⊗ₜ[A₀] (1 : K₀)) ⊗ₜ[H] (h ⊗ₜ[A₀] r)))) =
    h ⊗ₜ[A₀] algebraMap R K r
  rw [Algebra.TensorProduct.cancelBaseChange_tmul]
  have hsm : h • ((1 : H) ⊗ₜ[A₀] (1 : K₀)) = h ⊗ₜ[A₀] (1 : K₀) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hsm, Algebra.TensorProduct.assoc_tmul]
  simp [heK_tmul]

/-- Shared special-fiber `finrank` reduction for a fixed-point summand `M = fixedSubmodule H e`
of `H ⊗[A₀] R` whose reduction in `p.Fiber R` is `eF`. -/
private lemma finrank_special_fixedSubmodule {A₀ H kH R : Type u}
    [CommRing A₀] (p : Ideal A₀) [p.IsPrime]
    [CommRing H] [Nontrivial H] [Algebra A₀ H]
    [Field kH] [Algebra A₀ kH] [Algebra H kH] [IsScalarTower A₀ H kH]
    [CommRing R] [Algebra A₀ R]
    (eRes : kH ≃ₐ[A₀] p.ResidueField)
    {e : H ⊗[A₀] R} (he : IsIdempotentElem e)
    [Module.Finite H (fixedSubmodule H e)] [Module.Free H (fixedSubmodule H e)]
    {eF : p.Fiber R} (heF : IsIdempotentElem eF)
    (he_eq : fiberTensorEquiv p eRes ((1 : kH) ⊗ₜ[H] e) = eF) :
    Module.finrank H (fixedSubmodule H e) =
      Module.finrank p.ResidueField (fixedSubmodule p.ResidueField eF) := by
  let _ : Algebra kH (p.Fiber R) :=
    ((Algebra.TensorProduct.includeLeft : p.ResidueField →ₐ[A₀] p.Fiber R).toRingHom.comp
      eRes.toRingHom).toAlgebra
  let fiberEquiv' : kH ⊗[H] (H ⊗[A₀] R) ≃ₐ[kH] p.Fiber R :=
    { (fiberTensorEquiv (H := H) (R := R) p eRes).toRingEquiv with
      commutes' := fun c ↦ by
        change fiberTensorEquiv p eRes (c ⊗ₜ[H] ((1 : H) ⊗ₜ[A₀] (1 : R))) =
          eRes c ⊗ₜ[A₀] (1 : R)
        rw [fiberTensorEquiv_tmul, map_one, one_mul] }
  have heq : fiberEquiv' ((1 : kH) ⊗ₜ[H] e) = eF := he_eq
  have hM_sp : kH ⊗[H] fixedSubmodule H e ≃ₗ[kH] fixedSubmodule kH eF :=
    (baseChangeFixedSubmoduleEquiv he).trans
      ((fixedSubmoduleEquivOfAlgEquiv fiberEquiv'
        (he.map (Algebra.TensorProduct.includeRight :
          H ⊗[A₀] R →ₐ[H] kH ⊗[H] (H ⊗[A₀] R)).toRingHom)).trans
        (LinearEquiv.ofEq _ _ (by
          change fixedSubmodule kH (fiberEquiv' ((1 : kH) ⊗ₜ[H] e)) = _
          rw [heq])))
  have _ : Module.Finite kH (fixedSubmodule kH eF) := Module.Finite.equiv hM_sp
  rw [← finrank_baseChange_eq (B := kH) (M := fixedSubmodule H e), hM_sp.finrank_eq]
  refine finrank_eq_of_ringEquiv eRes.toRingEquiv
    { toFun := fun x ↦
        ⟨x.1, (mem_fixedSubmodule_iff heF).mpr ((mem_fixedSubmodule_iff heF).mp x.2)⟩
      invFun := fun x ↦
        ⟨x.1, (mem_fixedSubmodule_iff heF).mpr ((mem_fixedSubmodule_iff heF).mp x.2)⟩
      map_add' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    (fun c x ↦ by
      apply Subtype.ext
      change (eRes c ⊗ₜ[A₀] (1 : R)) * x.1 = (eRes c) • x.1
      rw [Algebra.smul_def]
      rfl)

/-- Surjectivity and kernel of `π : H ⊗[A₀] R →ₐ[A₀] p.Fiber R` induced by
`eRes : kH ≃ₐ[A₀] κ(p)`. -/
private lemma surj_and_ker_fiberReduction {A₀ H R : Type u}
    [CommRing A₀] (p : Ideal A₀) [p.IsPrime]
    [CommRing H] [IsLocalRing H] [Algebra A₀ H]
    [CommRing R] [Algebra A₀ R]
    (eRes : IsLocalRing.ResidueField H ≃ₐ[A₀] p.ResidueField) :
    let kH := IsLocalRing.ResidueField H
    let π : H ⊗[A₀] R →ₐ[A₀] p.Fiber R :=
      Algebra.TensorProduct.map (eRes.toAlgHom.comp (IsScalarTower.toAlgHom A₀ H kH))
        (AlgHom.id A₀ R)
    (∀ t, fiberTensorEquiv p eRes ((1 : kH) ⊗ₜ[H] t) = π t) ∧
    Function.Surjective π ∧
    RingHom.ker π.toRingHom = (IsLocalRing.maximalIdeal H).map (algebraMap H (H ⊗[A₀] R)) := by
  let kH := IsLocalRing.ResidueField H
  let T := H ⊗[A₀] R
  let π : T →ₐ[A₀] p.Fiber R :=
    Algebra.TensorProduct.map (eRes.toAlgHom.comp (IsScalarTower.toAlgHom A₀ H kH))
      (AlgHom.id A₀ R)
  have hπ_eq : ∀ t : T, fiberTensorEquiv p eRes ((1 : kH) ⊗ₜ[H] t) = π t := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul h r =>
      rw [fiberTensorEquiv_tmul, mul_one]
      change eRes (algebraMap H kH h) ⊗ₜ[A₀] r =
        (Algebra.TensorProduct.map (eRes.toAlgHom.comp (IsScalarTower.toAlgHom A₀ H kH))
          (AlgHom.id A₀ R)) (h ⊗ₜ[A₀] r)
      rw [Algebra.TensorProduct.map_tmul]
      rfl
    | add x y ihx ihy => rw [TensorProduct.tmul_add, map_add, map_add, ihx, ihy]
  have hsurj : Function.Surjective π := by
    intro y
    obtain ⟨z, rfl⟩ := (fiberTensorEquiv (H := H) (R := R) p eRes).surjective y
    induction z using TensorProduct.inductionOn with
    | tmul c t =>
      obtain ⟨h, rfl⟩ := IsLocalRing.residue_surjective c
      refine ⟨(algebraMap H T h) * t, ?_⟩
      rw [← hπ_eq]
      congr 1
      rw [← Algebra.smul_def, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        Algebra.smul_def, mul_one]
      rfl
    | add x y ihx ihy =>
      obtain ⟨tx, htx⟩ := ihx
      obtain ⟨ty, hty⟩ := ihy
      exact ⟨tx + ty, by rw [map_add, htx, hty, map_add]⟩
  have hker : RingHom.ker π.toRingHom = (IsLocalRing.maximalIdeal H).map (algebraMap H T) := by
    apply le_antisymm
    · intro t ht
      have ht0 : fiberTensorEquiv p eRes ((1 : kH) ⊗ₜ[H] t) = 0 := by rw [hπ_eq]; exact ht
      have htmul0 : (1 : kH) ⊗ₜ[H] t = 0 :=
        (fiberTensorEquiv p eRes).injective (ht0.trans (map_zero _).symm)
      let J := (IsLocalRing.maximalIdeal H).map (algebraMap H T)
      let liftH : kH →+* T ⧸ J :=
        Ideal.Quotient.lift (IsLocalRing.maximalIdeal H)
          ((Ideal.Quotient.mk J).comp (algebraMap H T))
          (fun h hh ↦ by
            rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.mem_map_of_mem _ hh)
      let qmap : kH ⊗[H] T →ₗ[H] T ⧸ J :=
        TensorProduct.lift
          { toFun := fun c ↦
              { toFun := fun x ↦ liftH c * Ideal.Quotient.mk J x
                map_add' := fun x y ↦ by simp [mul_add]
                map_smul' := fun h x ↦ by
                  simp only [Algebra.smul_def, map_mul, RingHom.id_apply]
                  change liftH c * (algebraMap H (T ⧸ J) h * Ideal.Quotient.mk J x) =
                    algebraMap H (T ⧸ J) h * (liftH c * Ideal.Quotient.mk J x)
                  ring }
            map_add' := fun c₁ c₂ ↦ LinearMap.ext fun x ↦ by simp [map_add, add_mul]
            map_smul' := fun h c ↦ LinearMap.ext fun x ↦ by
              simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
                RingHom.id_apply, Algebra.smul_def]
              change liftH (IsLocalRing.residue H h * c) * Ideal.Quotient.mk J x =
                algebraMap H (T ⧸ J) h * (liftH c * Ideal.Quotient.mk J x)
              rw [map_mul, mul_assoc]
              rfl }
      have hquot : Ideal.Quotient.mk J t = 0 := by
        have h0 := congrArg qmap htmul0
        rw [map_zero] at h0
        change liftH 1 * Ideal.Quotient.mk J t = 0 at h0
        rwa [map_one, one_mul] at h0
      exact Ideal.Quotient.eq_zero_iff_mem.mp hquot
    · rw [Ideal.map_le_iff_le_comap]
      intro h hh
      change (Algebra.TensorProduct.map
        (eRes.toAlgHom.comp (IsScalarTower.toAlgHom A₀ H kH)) (AlgHom.id A₀ R))
        (h ⊗ₜ[A₀] (1 : R)) = 0
      rw [Algebra.TensorProduct.map_tmul]
      have h0 : algebraMap H kH h = 0 := (IsLocalRing.residue_eq_zero_iff h).mpr hh
      change eRes (algebraMap H kH h) ⊗ₜ[A₀] (1 : R) = 0
      rw [h0, map_zero, TensorProduct.zero_tmul]
  exact ⟨hπ_eq, hsurj, hker⟩

/-- Given a finite basis of `K₂` over `K₁` (`deg = [K₂ : K₁]`), `H ⊗[A₀] K₂` is
`(H ⊗[A₀] K₀)`-linearly isomorphic to `Fin deg → (H ⊗[A₀] K₁)` compatibly with multiplication
by `H ⊗[A₀] K₁`. -/
private lemma exists_tensor_equiv_pi {A₀ H K₀ K₁ K₂ : Type u}
    [CommRing A₀] [CommRing H] [Algebra A₀ H]
    [Field K₀] [Algebra A₀ K₀]
    [Field K₁] [Algebra A₀ K₁] [Algebra K₀ K₁]
    [Field K₂] [Algebra A₀ K₂] [Algebra K₀ K₂] [Algebra K₁ K₂]
    [IsScalarTower A₀ K₁ K₂] [IsScalarTower K₀ K₁ K₂]
    [FiniteDimensional K₁ K₂]
    [Algebra (H ⊗[A₀] K₀) (H ⊗[A₀] K₁)]
    [Algebra (H ⊗[A₀] K₀) (H ⊗[A₀] K₂)]
    [Algebra (H ⊗[A₀] K₁) (H ⊗[A₀] K₂)]
    (hAlg₁ : ∀ (h : H) (k : K₀),
      algebraMap (H ⊗[A₀] K₀) (H ⊗[A₀] K₁) (h ⊗ₜ[A₀] k) =
        h ⊗ₜ[A₀] algebraMap K₀ K₁ k)
    (hAlg₂ : ∀ (h : H) (k : K₀),
      algebraMap (H ⊗[A₀] K₀) (H ⊗[A₀] K₂) (h ⊗ₜ[A₀] k) =
        h ⊗ₜ[A₀] algebraMap K₀ K₂ k)
    (hAlg₁₂ : ∀ (h : H) (x : K₁),
      algebraMap (H ⊗[A₀] K₁) (H ⊗[A₀] K₂) (h ⊗ₜ[A₀] x) =
        h ⊗ₜ[A₀] algebraMap K₁ K₂ x) :
    ∃ e : (H ⊗[A₀] K₂) ≃ₗ[H ⊗[A₀] K₀]
        (Fin (Module.finrank K₁ K₂) → (H ⊗[A₀] K₁)),
      ∀ (u : H ⊗[A₀] K₁) (z : H ⊗[A₀] K₂) (i : Fin (Module.finrank K₁ K₂)),
        e (algebraMap (H ⊗[A₀] K₁) (H ⊗[A₀] K₂) u * z) i = u * e z i := by
  let HK := H ⊗[A₀] K₀
  let deg := Module.finrank K₁ K₂
  let bK : Module.Basis (Fin deg) K₁ K₂ := Module.finBasis K₁ K₂
  let fwd : H ⊗[A₀] K₂ →ₗ[A₀] (Fin deg → H ⊗[A₀] K₁) :=
    TensorProduct.lift
      { toFun := fun h ↦
          { toFun := fun y i ↦ h ⊗ₜ[A₀] bK.repr y i
            map_add' := fun y₁ y₂ ↦ by ext i; simp [TensorProduct.tmul_add]
            map_smul' := fun a y ↦ by
              ext i
              simp only [RingHom.id_apply, Pi.smul_apply]
              rw [← algebraMap_smul K₁ a y, map_smul, Finsupp.smul_apply, smul_eq_mul,
                ← Algebra.smul_def, TensorProduct.tmul_smul] }
        map_add' := fun h₁ h₂ ↦ by ext y i; simp [TensorProduct.add_tmul]
        map_smul' := fun a h ↦ by ext y i; simp [TensorProduct.smul_tmul'] }
  have hfwd_tmul (h : H) (y : K₂) (i : Fin deg) :
      fwd (h ⊗ₜ[A₀] y) i = h ⊗ₜ[A₀] bK.repr y i := rfl
  let bwd : (Fin deg → H ⊗[A₀] K₁) →ₗ[A₀] H ⊗[A₀] K₂ :=
    { toFun := fun g ↦ ∑ i : Fin deg,
        (TensorProduct.map LinearMap.id
          ((LinearMap.mulRight A₀ (bK i)).comp
            (IsScalarTower.toAlgHom A₀ K₁ K₂).toLinearMap)) (g i)
      map_add' := fun g₁ g₂ ↦ by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun a g ↦ by
        simp only [RingHom.id_apply, Pi.smul_apply, map_smul, Finset.smul_sum] }
  let e0 : (H ⊗[A₀] K₂) ≃ₗ[A₀] (Fin deg → H ⊗[A₀] K₁) :=
    LinearEquiv.ofLinearMap fwd bwd
      (by
        refine LinearMap.ext fun g ↦ ?_
        ext j
        change fwd (bwd g) j = g j
        simp only [bwd, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · induction g j using TensorProduct.inductionOn with
          | tmul h x =>
            rw [TensorProduct.map_tmul]
            change fwd (h ⊗ₜ[A₀] (algebraMap K₁ K₂ x * bK j)) j = h ⊗ₜ[A₀] x
            rw [hfwd_tmul]
            congr 1
            rw [← Algebra.smul_def, map_smul, bK.repr_self, Finsupp.smul_apply,
              Finsupp.single_eq_same, smul_eq_mul, mul_one]
          | add a b iha ihb => simp only [map_add, Pi.add_apply, iha, ihb]
        · intro i _ hij
          induction g i using TensorProduct.inductionOn with
          | tmul h x =>
            rw [TensorProduct.map_tmul]
            change fwd (h ⊗ₜ[A₀] (algebraMap K₁ K₂ x * bK i)) j = 0
            rw [hfwd_tmul]
            have hrep : bK.repr (algebraMap K₁ K₂ x * bK i) j = 0 := by
              rw [← Algebra.smul_def, map_smul, bK.repr_self, Finsupp.smul_apply,
                Finsupp.single_eq_of_ne hij.symm, smul_zero]
            rw [hrep, TensorProduct.tmul_zero]
          | add a b iha ihb => simp only [map_add, Pi.add_apply, iha, ihb, add_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj)
      (by
        refine LinearMap.ext fun z ↦ ?_
        induction z using TensorProduct.inductionOn with
        | tmul h y =>
          change bwd (fwd (h ⊗ₜ[A₀] y)) = h ⊗ₜ[A₀] y
          simp only [bwd, LinearMap.coe_mk, AddHom.coe_mk, hfwd_tmul, TensorProduct.map_tmul,
            LinearMap.id_coe, id_eq, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
            IsScalarTower.coe_toAlgHom', LinearMap.mulRight_apply]
          rw [← TensorProduct.tmul_sum]
          congr 1
          have := bK.sum_repr y
          simpa [Algebra.smul_def] using this
        | add a b iha ihb =>
          change bwd (fwd (a + b)) = a + b
          rw [map_add, map_add]
          exact congrArg₂ (· + ·) iha ihb)
  have hmul : ∀ (u : H ⊗[A₀] K₁) (z : H ⊗[A₀] K₂) (i : Fin deg),
      e0 (algebraMap (H ⊗[A₀] K₁) (H ⊗[A₀] K₂) u * z) i = u * e0 z i := by
    intro u z i
    induction u using TensorProduct.inductionOn with
    | tmul h₁ x₁ =>
      induction z using TensorProduct.inductionOn with
      | tmul h₂ y =>
        change fwd (algebraMap (H ⊗[A₀] K₁) (H ⊗[A₀] K₂) (h₁ ⊗ₜ[A₀] x₁) *
            (h₂ ⊗ₜ[A₀] y)) i =
          (h₁ ⊗ₜ[A₀] x₁) * fwd (h₂ ⊗ₜ[A₀] y) i
        rw [hAlg₁₂, Algebra.TensorProduct.tmul_mul_tmul, hfwd_tmul, hfwd_tmul,
          Algebra.TensorProduct.tmul_mul_tmul]
        congr 1
        rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
      | add a b iha ihb =>
        simp only [mul_add, map_add, Pi.add_apply, iha, ihb]
    | add a b iha ihb =>
      simp only [map_add, add_mul, Pi.add_apply, iha, ihb]
  let e : (H ⊗[A₀] K₂) ≃ₗ[HK] (Fin deg → H ⊗[A₀] K₁) :=
    { toFun := e0
      invFun := e0.symm
      left_inv := e0.left_inv
      right_inv := e0.right_inv
      map_add' := e0.map_add'
      map_smul' := fun hk z ↦ by
        induction hk using TensorProduct.inductionOn with
        | tmul h₁ k₁ =>
          induction z using TensorProduct.inductionOn with
          | tmul h₂ y =>
            ext i
            simp only [RingHom.id_apply, Pi.smul_apply]
            rw [Algebra.smul_def, Algebra.smul_def]
            change fwd (algebraMap HK (H ⊗[A₀] K₂) (h₁ ⊗ₜ[A₀] k₁) * (h₂ ⊗ₜ[A₀] y)) i =
              algebraMap HK (H ⊗[A₀] K₁) (h₁ ⊗ₜ[A₀] k₁) * fwd (h₂ ⊗ₜ[A₀] y) i
            rw [hAlg₂, hAlg₁, Algebra.TensorProduct.tmul_mul_tmul, hfwd_tmul, hfwd_tmul,
              Algebra.TensorProduct.tmul_mul_tmul]
            congr 1
            rw [IsScalarTower.algebraMap_apply K₀ K₁ K₂, ← Algebra.smul_def, map_smul,
              Finsupp.smul_apply, smul_eq_mul]
          | add a b iha ihb =>
            simp only [RingHom.id_apply] at iha ihb ⊢
            rw [smul_add, map_add, map_add, smul_add, iha, ihb]
        | add a b iha ihb =>
          simp only [RingHom.id_apply] at iha ihb ⊢
          rw [add_smul, map_add, add_smul, iha, ihb] }
  exact ⟨e, hmul⟩

/-- Special-fiber rank of `fixedSubmodule p.ResidueField e₀` when `e₀` isolates `q₁'`. -/
private lemma finrank_special_singleton {A₀ R₁ : Type u} [CommRing A₀] (p : Ideal A₀)
    [p.IsPrime] [CommRing R₁] [Algebra A₀ R₁] [Module.Finite A₀ R₁]
    (q₁ : Ideal R₁) [q₁.IsPrime] [q₁.LiesOver p]
    {e₀ : p.Fiber R₁} (he₀_idem : IsIdempotentElem e₀)
    (he₀_notMem : e₀ ∉ (PrimeSpectrum.primesOverOrderIsoFiber A₀ R₁ p
      ⟨q₁, inferInstance, inferInstance⟩).asIdeal)
    (he₀_mem : ∀ P : Ideal (p.Fiber R₁), P.IsPrime →
      P ≠ (PrimeSpectrum.primesOverOrderIsoFiber A₀ R₁ p
        ⟨q₁, inferInstance, inferInstance⟩).asIdeal → e₀ ∈ P) :
    Module.finrank p.ResidueField (fixedSubmodule p.ResidueField e₀) =
      q₁.ramificationIdx A₀ * q₁.inertiaDeg A₀ := by
  classical
  have _ : IsArtinianRing (p.Fiber R₁) := isArtinian_of_tower p.ResidueField inferInstance
  let _ : Fintype (PrimeSpectrum (p.Fiber R₁)) := Fintype.ofFinite _
  let q₁' :=
    PrimeSpectrum.primesOverOrderIsoFiber A₀ R₁ p ⟨q₁, inferInstance, inferInstance⟩
  rw [finrank_fixedSubmodule_artinian he₀_idem]
  have hsingle : (Finset.univ : Finset { P : PrimeSpectrum (p.Fiber R₁) // e₀ ∉ P.asIdeal }) =
      {⟨q₁', he₀_notMem⟩} := by
    ext P
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    apply Subtype.ext
    by_contra hne
    exact P.2 (he₀_mem P.1.asIdeal P.1.isPrime (fun h ↦ hne (PrimeSpectrum.ext h)))
  rw [hsingle, Finset.sum_singleton, finrank_localization_fiber_eq p q₁']
  have hq₁_eq : q₁'.asIdeal.comap
      (Algebra.TensorProduct.includeRight : R₁ →ₐ[A₀] p.Fiber R₁) = q₁ := by
    have h := congrArg Subtype.val
      ((PrimeSpectrum.primesOverOrderIsoFiber A₀ R₁ p).symm_apply_apply
        ⟨q₁, inferInstance, inferInstance⟩)
    rw [PrimeSpectrum.coe_primesOverOrderIsoFiber_symm_apply] at h
    exact h
  rw [hq₁_eq]

/-- Special-fiber rank of `fixedSubmodule p.ResidueField (gF e₀)` over `R₂`. -/
private lemma finrank_special_primesOver {A₀ R₁ R₂ : Type u} [CommRing A₀] (p : Ideal A₀)
    [p.IsPrime] [CommRing R₁] [Algebra A₀ R₁]
    [CommRing R₂] [Algebra A₀ R₂] [Algebra R₁ R₂]
    [IsScalarTower A₀ R₁ R₂] [Module.Finite A₀ R₂]
    (q₁ : Ideal R₁) [q₁.IsPrime] [q₁.LiesOver p] [Fintype (q₁.primesOver R₂)]
    {e₀ : p.Fiber R₁} (he₀_idem : IsIdempotentElem e₀)
    (he₀_notMem : e₀ ∉ (PrimeSpectrum.primesOverOrderIsoFiber A₀ R₁ p
      ⟨q₁, inferInstance, inferInstance⟩).asIdeal)
    (he₀_mem : ∀ P : Ideal (p.Fiber R₁), P.IsPrime →
      P ≠ (PrimeSpectrum.primesOverOrderIsoFiber A₀ R₁ p
        ⟨q₁, inferInstance, inferInstance⟩).asIdeal → e₀ ∈ P) :
    Module.finrank p.ResidueField
      (fixedSubmodule p.ResidueField
        (Algebra.TensorProduct.map (AlgHom.id A₀ p.ResidueField)
          (IsScalarTower.toAlgHom A₀ R₁ R₂) e₀)) =
      ∑ q₂ : q₁.primesOver R₂, q₂.1.ramificationIdx A₀ * q₂.1.inertiaDeg A₀ := by
  classical
  let gF : p.Fiber R₁ →ₐ[A₀] p.Fiber R₂ :=
    Algebra.TensorProduct.map (AlgHom.id A₀ p.ResidueField)
      (IsScalarTower.toAlgHom A₀ R₁ R₂)
  change Module.finrank p.ResidueField (fixedSubmodule p.ResidueField (gF e₀)) = _
  have _ : IsArtinianRing (p.Fiber R₂) := isArtinian_of_tower p.ResidueField inferInstance
  let _ : Fintype (PrimeSpectrum (p.Fiber R₂)) := Fintype.ofFinite _
  let q₁' :=
    PrimeSpectrum.primesOverOrderIsoFiber A₀ R₁ p ⟨q₁, inferInstance, inferInstance⟩
  have hge₀_idem : IsIdempotentElem (gF e₀) := he₀_idem.map gF.toRingHom
  rw [finrank_fixedSubmodule_artinian hge₀_idem]
  let iso₂ := PrimeSpectrum.primesOverOrderIsoFiber A₀ R₂ p
  have hq₁_back : q₁'.asIdeal.comap
      (Algebra.TensorProduct.includeRight : R₁ →ₐ[A₀] p.Fiber R₁) = q₁ := by
    have h := congrArg Subtype.val
      ((PrimeSpectrum.primesOverOrderIsoFiber A₀ R₁ p).symm_apply_apply
        ⟨q₁, inferInstance, inferInstance⟩)
    rw [PrimeSpectrum.coe_primesOverOrderIsoFiber_symm_apply] at h
    exact h
  have hmem_iff (Q : PrimeSpectrum (p.Fiber R₂)) :
      gF e₀ ∉ Q.asIdeal ↔ (iso₂.symm Q).1.LiesOver q₁ := by
    have hcomap_prime : (Q.asIdeal.comap gF.toRingHom).IsPrime := Ideal.IsPrime.comap _
    have hge_iff : gF e₀ ∉ Q.asIdeal ↔ Q.asIdeal.comap gF.toRingHom = q₁'.asIdeal := by
      constructor
      · intro hnm
        by_contra hne
        exact hnm (he₀_mem (Q.asIdeal.comap gF.toRingHom) hcomap_prime hne)
      · intro heq hmem
        exact he₀_notMem (heq ▸ hmem)
    rw [hge_iff]
    have hcomap_eq :
        (Q.asIdeal.comap gF.toRingHom).comap
            (Algebra.TensorProduct.includeRight : R₁ →ₐ[A₀] p.Fiber R₁) =
          (iso₂.symm Q).1.comap (algebraMap R₁ R₂) := by
      rw [PrimeSpectrum.coe_primesOverOrderIsoFiber_symm_apply]
      ext r₁
      simp only [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      change gF (1 ⊗ₜ[A₀] r₁) ∈ Q.asIdeal ↔
        (1 : p.ResidueField) ⊗ₜ[A₀] algebraMap R₁ R₂ r₁ ∈ Q.asIdeal
      simp [gF]
    constructor
    · intro heq
      refine ⟨?_⟩
      rw [← hq₁_back, ← heq, hcomap_eq]
    · intro hover
      let P₁ : PrimeSpectrum (p.Fiber R₁) := ⟨Q.asIdeal.comap gF.toRingHom, hcomap_prime⟩
      have hP₁ : (PrimeSpectrum.primesOverOrderIsoFiber A₀ R₁ p).symm P₁ =
          ⟨q₁, inferInstance, inferInstance⟩ := by
        apply Subtype.ext
        change (Q.asIdeal.comap gF.toRingHom).comap
            (Algebra.TensorProduct.includeRight : R₁ →ₐ[A₀] p.Fiber R₁) = q₁
        rw [hcomap_eq]
        exact hover.over.symm
      have hP₁_eq : P₁ = q₁' := by
        have h := congrArg (PrimeSpectrum.primesOverOrderIsoFiber A₀ R₁ p) hP₁
        rw [OrderIso.apply_symm_apply] at h
        exact h
      exact congrArg PrimeSpectrum.asIdeal hP₁_eq
  let eIdx :
      { Q : PrimeSpectrum (p.Fiber R₂) // gF e₀ ∉ Q.asIdeal } ≃ q₁.primesOver R₂ :=
    { toFun := fun Q ↦ ⟨(iso₂.symm Q.1).1, (iso₂.symm Q.1).2.1, (hmem_iff Q.1).mp Q.2⟩
      invFun := fun q₂ ↦
        ⟨iso₂ ⟨q₂.1, q₂.2.1, Ideal.LiesOver.trans q₂.1 q₁ p⟩, by
          rw [hmem_iff]
          have h := iso₂.symm_apply_apply
            ⟨q₂.1, q₂.2.1, Ideal.LiesOver.trans q₂.1 q₁ p⟩
          rw [h]
          exact q₂.2.2⟩
      left_inv := fun Q ↦ by
        apply Subtype.ext
        exact iso₂.apply_symm_apply Q.1
      right_inv := fun q₂ ↦ by
        dsimp only
        have h := iso₂.symm_apply_apply ⟨q₂.1, q₂.2.1, Ideal.LiesOver.trans q₂.1 q₁ p⟩
        exact Subtype.ext (congrArg (fun x : p.primesOver R₂ ↦ x.1) h) }
  rw [← eIdx.sum_comp]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [finrank_localization_fiber_eq p Q.1]
  change _ = (iso₂.symm Q.1).1.ramificationIdx A₀ * (iso₂.symm Q.1).1.inertiaDeg A₀
  rw [PrimeSpectrum.coe_primesOverOrderIsoFiber_symm_apply]

end CornerAndFiber

/-! ### Part 4: Main Henselian Ramification–Inertia Degree Formula -/

section MainTheorem

/-- Finiteness of primes of `R₂` lying over `q₁` when `R₂` is finite over a local ring `A₀`. -/
theorem finite_primesOver_of_finite {A₀ R₁ R₂ : Type u}
    [CommRing A₀] [IsLocalRing A₀]
    [CommRing R₁] [Algebra A₀ R₁]
    [CommRing R₂] [Algebra A₀ R₂] [Algebra R₁ R₂] [IsScalarTower A₀ R₁ R₂]
    [Module.Finite A₀ R₂]
    (q₁ : Ideal R₁) [q₁.LiesOver (IsLocalRing.maximalIdeal A₀)] :
    (q₁.primesOver R₂).Finite := by
  let p := IsLocalRing.maximalIdeal A₀
  have hsub : q₁.primesOver R₂ ⊆ p.primesOver R₂ := by
    rintro q₂ ⟨hq₂p, hq₂over⟩
    exact ⟨hq₂p, Ideal.LiesOver.trans q₂ q₁ p⟩
  have hfin_p : (p.primesOver R₂).Finite := by
    have _ : Module.Finite p.ResidueField (p.Fiber R₂) := inferInstance
    have _ : IsArtinianRing (p.Fiber R₂) := isArtinian_of_tower p.ResidueField inferInstance
    exact (PrimeSpectrum.primesOverOrderIsoFiber A₀ R₂ p).finite_iff.mpr inferInstance
  exact hfin_p.subset hsub

/-- **Non-Noetherian Localized Ramification–Inertia Scaling Formula**:
for finite extensions `A₀ → R₁ → R₂` of integral domains over a valuation ring `A₀` and any prime
ideal `q₁` of `R₁` lying over `maximalIdeal A₀`,
```
∑_{q₂ | q₁} e(q₂ / A₀) · [κ(q₂) : κ(q₁)] = [K₂ : K₁] · e(q₁ / A₀),
```
where `K₁` and `K₂` are fraction fields of `R₁` and `R₂`. -/
theorem sum_ramificationIdx_mul_inertiaDeg_over_prime {A₀ R₁ R₂ K₁ K₂ : Type u}
    [CommRing A₀] [IsDomain A₀] [ValuationRing A₀]
    [CommRing R₁] [IsDomain R₁] [Algebra A₀ R₁] [Module.Finite A₀ R₁]
    [FaithfulSMul A₀ R₁]
    [CommRing R₂] [IsDomain R₂] [Algebra A₀ R₂] [Algebra R₁ R₂]
    [IsScalarTower A₀ R₁ R₂] [Module.Finite A₀ R₂] [FaithfulSMul R₁ R₂]
    [Field K₁] [Algebra R₁ K₁] [IsFractionRing R₁ K₁]
    [Field K₂] [Algebra R₂ K₂] [IsFractionRing R₂ K₂]
    [Algebra R₁ K₂] [Algebra K₁ K₂]
    [IsScalarTower R₁ K₁ K₂] [IsScalarTower R₁ R₂ K₂]
    (q₁ : Ideal R₁) [q₁.IsPrime] [q₁.LiesOver (IsLocalRing.maximalIdeal A₀)]
    [Fintype (q₁.primesOver R₂)] :
    ∑ q₂ : q₁.primesOver R₂, q₂.1.ramificationIdx A₀ * q₂.1.inertiaDeg R₁ =
      Module.finrank K₁ K₂ * q₁.ramificationIdx A₀ := by
  classical
  let p : Ideal A₀ := IsLocalRing.maximalIdeal A₀
  have _ : p.IsMaximal := IsLocalRing.maximalIdeal.isMaximal A₀
  have _ : FaithfulSMul A₀ R₂ := by
    rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq A₀ R₁ R₂]
    exact (FaithfulSMul.algebraMap_injective R₁ R₂).comp
      (FaithfulSMul.algebraMap_injective A₀ R₁)
  -- Step 1: `R₁` and `R₂` are flat over the valuation ring `A₀`.
  have _ : Module.Flat A₀ R₁ := flat_of_valuationRing
  have _ : Module.Flat A₀ R₂ := flat_of_valuationRing
  -- Step 2: Henselization `H` of `(A₀, p)` is a Henselian local ring, flat over `A₀`.
  let H := TauCeti.Henselization.algebra p
  have _ : IsLocalRing H := inferInstance
  have _ : HenselianLocalRing H := inferInstance
  have _ : Module.Flat A₀ H := inferInstance
  let T₁ := H ⊗[A₀] R₁
  let T₂ := H ⊗[A₀] R₂
  have _ : Module.Finite H T₁ := inferInstance
  have _ : Module.Finite H T₂ := inferInstance
  have _ : Module.Flat H T₁ := inferInstance
  have _ : Module.Flat H T₂ := inferInstance
  have _ : Algebra.IsIntegral H T₁ := Algebra.IsIntegral.of_finite H T₁
  let fT : T₁ →ₐ[H] T₂ :=
    { toRingHom := (Algebra.TensorProduct.map (AlgHom.id A₀ H)
        (IsScalarTower.toAlgHom A₀ R₁ R₂)).toRingHom
      commutes' := fun h ↦ by
        change (Algebra.TensorProduct.map (AlgHom.id A₀ H)
          (IsScalarTower.toAlgHom A₀ R₁ R₂)) (h ⊗ₜ[A₀] (1 : R₁)) =
            h ⊗ₜ[A₀] (1 : R₂)
        rw [Algebra.TensorProduct.map_tmul]
        simp }
  have hfT_tmul (h : H) (r : R₁) :
      fT (h ⊗ₜ[A₀] r) = h ⊗ₜ[A₀] algebraMap R₁ R₂ r := by
    change (Algebra.TensorProduct.map (AlgHom.id A₀ H)
      (IsScalarTower.toAlgHom A₀ R₁ R₂)) (h ⊗ₜ[A₀] r) = _
    rw [Algebra.TensorProduct.map_tmul]
    rfl
  -- Step 3: Residue field identification `kH ≃ₐ[A₀] p.ResidueField`.
  let kH := IsLocalRing.ResidueField H
  let eA_H : IsLocalRing.ResidueField A₀ ≃ₐ[A₀] kH :=
    AlgEquiv.ofBijective
      { toRingHom := IsLocalRing.ResidueField.map (algebraMap A₀ H)
        commutes' := fun a ↦ IsLocalRing.ResidueField.map_residue (algebraMap A₀ H) a }
      (TauCeti.Henselization.residueField_map_bijective A₀)
  let eRes : kH ≃ₐ[A₀] p.ResidueField :=
    eA_H.symm.trans (quotientMaximalEquivResidueField A₀)
  -- Step 4: Lift the idempotent `e₀ ∈ p.Fiber R₁` cutting out `q₁` to `e ∈ T₁`.
  have _ : IsArtinianRing (p.Fiber R₁) := isArtinian_of_tower p.ResidueField inferInstance
  let q₁' : PrimeSpectrum (p.Fiber R₁) :=
    PrimeSpectrum.primesOverOrderIsoFiber A₀ R₁ p ⟨q₁, inferInstance, inferInstance⟩
  obtain ⟨e₀, he₀_notMem, he₀_idem, he₀_mem⟩ :=
    IsArtinianRing.exists_notMem_forall_mem_of_ne q₁'.asIdeal
  obtain ⟨hπ₁_eq, hπ₁_surj, hker_π₁⟩ := surj_and_ker_fiberReduction (R := R₁) p eRes
  let π₁ : T₁ →ₐ[A₀] p.Fiber R₁ :=
    Algebra.TensorProduct.map (eRes.toAlgHom.comp (IsScalarTower.toAlgHom A₀ H kH))
      (AlgHom.id A₀ R₁)
  obtain ⟨t₀, ht₀⟩ := hπ₁_surj e₀
  have ht₀_idem :
      t₀ * t₀ - t₀ ∈ (IsLocalRing.maximalIdeal H).map (algebraMap H T₁) := by
    rw [← hker_π₁]
    change π₁ (t₀ * t₀ - t₀) = 0
    rw [map_sub, map_mul, ht₀, he₀_idem.eq, sub_self]
  obtain ⟨e, he_idem, he_sub⟩ :=
    Ideal.exists_isIdempotentElem_sub_mem_map_of_isIntegral (IsLocalRing.maximalIdeal H) ht₀_idem
  have hπ₁_e : π₁ e = e₀ := by
    have hdiff : π₁ (e - t₀) = 0 := by
      change e - t₀ ∈ RingHom.ker π₁.toRingHom
      rw [hker_π₁]
      exact he_sub
    rw [map_sub, sub_eq_zero] at hdiff
    exact hdiff.trans ht₀
  let e₂ : T₂ := fT e
  have he₂_idem : IsIdempotentElem e₂ := he_idem.map fT.toRingHom
  let gF : p.Fiber R₁ →ₐ[A₀] p.Fiber R₂ :=
    Algebra.TensorProduct.map (AlgHom.id A₀ p.ResidueField)
      (IsScalarTower.toAlgHom A₀ R₁ R₂)
  have hgF_π : ∀ t : T₁,
      fiberTensorEquiv p eRes ((1 : kH) ⊗ₜ[H] fT t) =
        gF (fiberTensorEquiv p eRes ((1 : kH) ⊗ₜ[H] t)) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul h r =>
      rw [hfT_tmul, fiberTensorEquiv_tmul, fiberTensorEquiv_tmul, mul_one]
      change eRes (algebraMap H kH h) ⊗ₜ[A₀] algebraMap R₁ R₂ r =
        (Algebra.TensorProduct.map (AlgHom.id A₀ p.ResidueField)
          (IsScalarTower.toAlgHom A₀ R₁ R₂)) (eRes (algebraMap H kH h) ⊗ₜ[A₀] r)
      rw [Algebra.TensorProduct.map_tmul]
      rfl
    | add x y ihx ihy =>
      simp only [map_add, TensorProduct.tmul_add, ihx, ihy]
  -- Step 5: Direct summands `M₁, M₂` are finite flat over local ring `H`, hence free.
  let M₁ := fixedSubmodule H e
  let M₂ := fixedSubmodule H e₂
  have _ : Module.Finite H M₁ := finite_fixedSubmodule e
  have _ : Module.Finite H M₂ := finite_fixedSubmodule e₂
  have _ : Module.Flat H M₁ := flat_fixedSubmodule he_idem
  have _ : Module.Flat H M₂ := flat_fixedSubmodule he₂_idem
  have _ : Module.Free H M₁ := Module.free_of_flat_of_isLocalRing
  have _ : Module.Free H M₂ := Module.free_of_flat_of_isLocalRing
  -- Step 6: Generic fiber rank comparison.
  let K₀ := FractionRing A₀
  let _ : Algebra A₀ K₁ := ((algebraMap R₁ K₁).comp (algebraMap A₀ R₁)).toAlgebra
  have _ : IsScalarTower A₀ R₁ K₁ := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra A₀ K₂ := ((algebraMap R₂ K₂).comp (algebraMap A₀ R₂)).toAlgebra
  have _ : IsScalarTower A₀ R₂ K₂ := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower A₀ K₁ K₂ := by
    refine IsScalarTower.of_algebraMap_eq fun a ↦ ?_
    change algebraMap R₂ K₂ (algebraMap A₀ R₂ a) =
      algebraMap K₁ K₂ (algebraMap R₁ K₁ (algebraMap A₀ R₁ a))
    rw [IsScalarTower.algebraMap_apply A₀ R₁ R₂,
      ← IsScalarTower.algebraMap_apply R₁ R₂ K₂,
      IsScalarTower.algebraMap_apply R₁ K₁ K₂]
  have hK₀_to_K₁ : ∀ y : A₀⁰, IsUnit (algebraMap A₀ K₁ y) := fun y ↦ by
    refine IsUnit.mk0 _ ?_
    have hy0 : (y : A₀) ≠ 0 := nonZeroDivisors.ne_zero y.2
    have h1 : algebraMap A₀ R₁ y ≠ 0 :=
      fun h ↦ hy0 ((FaithfulSMul.algebraMap_injective A₀ R₁) (h.trans (map_zero _).symm))
    change algebraMap R₁ K₁ (algebraMap A₀ R₁ y) ≠ 0
    exact fun h ↦ h1 ((IsFractionRing.injective R₁ K₁) (h.trans (map_zero _).symm))
  let _ : Algebra K₀ K₁ :=
    (IsLocalization.lift (M := A₀⁰) (S := K₀) hK₀_to_K₁).toAlgebra
  have _ : IsScalarTower A₀ K₀ K₁ := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change algebraMap A₀ K₁ a = IsLocalization.lift hK₀_to_K₁ (algebraMap A₀ K₀ a)
    exact (IsLocalization.lift_eq hK₀_to_K₁ a).symm
  let _ : Algebra K₀ K₂ := ((algebraMap K₁ K₂).comp (algebraMap K₀ K₁)).toAlgebra
  have _ : IsScalarTower K₀ K₁ K₂ := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower A₀ K₀ K₂ := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change algebraMap A₀ K₂ a =
      algebraMap K₁ K₂ (algebraMap K₀ K₁ (algebraMap A₀ K₀ a))
    rw [← IsScalarTower.algebraMap_apply A₀ K₀ K₁,
      ← IsScalarTower.algebraMap_apply A₀ K₁ K₂]
  have _ : Algebra.IsIntegral A₀ R₁ := Algebra.IsIntegral.of_finite A₀ R₁
  have _ : Algebra.IsIntegral A₀ R₂ := Algebra.IsIntegral.of_finite A₀ R₂
  let eK₁ : K₀ ⊗[A₀] R₁ ≃ₐ[A₀] K₁ := fractionRingTensorEquiv
  let eK₂ : K₀ ⊗[A₀] R₂ ≃ₐ[A₀] K₂ := fractionRingTensorEquiv
  let HK := H ⊗[A₀] K₀
  have _ : Nontrivial HK :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left
      (R := A₀) (A := H) (B := K₀) (IsFractionRing.injective A₀ K₀)
  let _ : Algebra HK (H ⊗[A₀] K₁) :=
    (Algebra.TensorProduct.map (AlgHom.id A₀ H)
      (IsScalarTower.toAlgHom A₀ K₀ K₁)).toRingHom.toAlgebra
  let _ : Algebra HK (H ⊗[A₀] K₂) :=
    (Algebra.TensorProduct.map (AlgHom.id A₀ H)
      (IsScalarTower.toAlgHom A₀ K₀ K₂)).toRingHom.toAlgebra
  let _ : Algebra (H ⊗[A₀] K₁) (H ⊗[A₀] K₂) :=
    (Algebra.TensorProduct.map (AlgHom.id A₀ H)
      (IsScalarTower.toAlgHom A₀ K₁ K₂)).toRingHom.toAlgebra
  have hAlg₁ (h : H) (k : K₀) :
      algebraMap HK (H ⊗[A₀] K₁) (h ⊗ₜ[A₀] k) =
        h ⊗ₜ[A₀] algebraMap K₀ K₁ k := by
    change (Algebra.TensorProduct.map (AlgHom.id A₀ H)
      (IsScalarTower.toAlgHom A₀ K₀ K₁)) (h ⊗ₜ[A₀] k) = _
    simp
  have hAlg₂ (h : H) (k : K₀) :
      algebraMap HK (H ⊗[A₀] K₂) (h ⊗ₜ[A₀] k) =
        h ⊗ₜ[A₀] algebraMap K₀ K₂ k := by
    change (Algebra.TensorProduct.map (AlgHom.id A₀ H)
      (IsScalarTower.toAlgHom A₀ K₀ K₂)) (h ⊗ₜ[A₀] k) = _
    simp
  have hAlg₁₂ (h : H) (x : K₁) :
      algebraMap (H ⊗[A₀] K₁) (H ⊗[A₀] K₂) (h ⊗ₜ[A₀] x) =
        h ⊗ₜ[A₀] algebraMap K₁ K₂ x := by
    change (Algebra.TensorProduct.map (AlgHom.id A₀ H)
      (IsScalarTower.toAlgHom A₀ K₁ K₂)) (h ⊗ₜ[A₀] x) = _
    simp
  have heK₁_tmul (k : K₀) (r : R₁) :
      eK₁ (k ⊗ₜ[A₀] r) = algebraMap K₀ K₁ k * algebraMap R₁ K₁ r := rfl
  have heK₂_tmul (k : K₀) (r : R₂) :
      eK₂ (k ⊗ₜ[A₀] r) = algebraMap K₀ K₂ k * algebraMap R₂ K₂ r := rfl
  let hgen₁ : HK ⊗[H] T₁ ≃ₐ[HK] H ⊗[A₀] K₁ :=
    genericTensorEquiv eK₁ heK₁_tmul hAlg₁
  let hgen₂ : HK ⊗[H] T₂ ≃ₐ[HK] H ⊗[A₀] K₂ :=
    genericTensorEquiv eK₂ heK₂_tmul hAlg₂
  have _ : FiniteDimensional K₀ K₂ := by
    have _ : Module.Finite K₀ (K₀ ⊗[A₀] R₂) := inferInstance
    let eK₂' : K₀ ⊗[A₀] R₂ ≃ₗ[K₀] K₂ :=
      { toFun := eK₂
        invFun := eK₂.symm
        left_inv := eK₂.left_inv
        right_inv := eK₂.right_inv
        map_add' := fun x y ↦ map_add eK₂ x y
        map_smul' := fun k z ↦ by
          induction z using TensorProduct.inductionOn with
          | tmul k' r =>
            change eK₂ ((k * k') ⊗ₜ[A₀] r) = k • eK₂ (k' ⊗ₜ[A₀] r)
            rw [heK₂_tmul, heK₂_tmul, map_mul, Algebra.smul_def, mul_assoc]
          | add a b iha ihb =>
            simp only [RingHom.id_apply] at iha ihb ⊢
            rw [smul_add, map_add, map_add, smul_add, iha, ihb] }
    exact Module.Finite.equiv eK₂'
  have _ : FiniteDimensional K₁ K₂ := Module.Finite.of_restrictScalars_finite K₀ K₁ K₂
  let deg := Module.finrank K₁ K₂
  let eHK_idemp : H ⊗[A₀] K₁ := hgen₁ ((1 : HK) ⊗ₜ[H] e)
  have heHK_idem : IsIdempotentElem eHK_idemp :=
    (he_idem.map (Algebra.TensorProduct.includeRight : T₁ →ₐ[H] HK ⊗[H] T₁).toRingHom).map
      hgen₁.toRingHom
  have hgen_compat (t : T₁) :
      hgen₂ ((1 : HK) ⊗ₜ[H] fT t) =
        algebraMap (H ⊗[A₀] K₁) (H ⊗[A₀] K₂) (hgen₁ ((1 : HK) ⊗ₜ[H] t)) := by
    induction t using TensorProduct.inductionOn with
    | tmul h r =>
      rw [hfT_tmul, genericTensorEquiv_tmul, genericTensorEquiv_tmul, hAlg₁₂]
      congr 1
      rw [← IsScalarTower.algebraMap_apply R₁ R₂ K₂,
        IsScalarTower.algebraMap_apply R₁ K₁ K₂]
    | add a b iha ihb => simp only [map_add, TensorProduct.tmul_add, iha, ihb]
  obtain ⟨e_deg, he_deg_mul⟩ := exists_tensor_equiv_pi (A₀ := A₀) (H := H) (K₀ := K₀)
    (K₁ := K₁) (K₂ := K₂) hAlg₁ hAlg₂ hAlg₁₂
  let e_fixed_gen :
      fixedSubmodule HK (algebraMap (H ⊗[A₀] K₁) (H ⊗[A₀] K₂) eHK_idemp) ≃ₗ[HK]
        (Fin deg → fixedSubmodule HK eHK_idemp) := by
    have he2' : IsIdempotentElem (algebraMap (H ⊗[A₀] K₁) (H ⊗[A₀] K₂) eHK_idemp) :=
      heHK_idem.map _
    refine LinearEquiv.ofLinearMap
      { toFun := fun z i ↦ ⟨e_deg z.1 i, by
          rw [mem_fixedSubmodule_iff heHK_idem, ← he_deg_mul]
          exact congrFun (congrArg e_deg ((mem_fixedSubmodule_iff he2').mp z.2)) i⟩
        map_add' := fun x y ↦ by ext i; simp
        map_smul' := fun c x ↦ by ext i; simp }
      { toFun := fun g ↦ ⟨e_deg.symm (fun i ↦ (g i).1), by
          rw [mem_fixedSubmodule_iff he2']
          apply e_deg.injective
          ext i
          rw [he_deg_mul, e_deg.apply_symm_apply]
          exact (mem_fixedSubmodule_iff heHK_idem).mp (g i).2⟩
        map_add' := fun g₁ g₂ ↦ by
          apply Subtype.ext; apply e_deg.injective; ext i; simp
        map_smul' := fun c g ↦ by
          apply Subtype.ext; apply e_deg.injective; ext i; simp }
      (by refine LinearMap.ext fun g ↦ ?_; ext i; simp)
      (by refine LinearMap.ext fun z ↦ Subtype.ext (e_deg.symm_apply_apply z.1))
  have hgen_rank : Module.finrank H M₂ = deg * Module.finrank H M₁ := by
    have hM₁_gen : HK ⊗[H] M₁ ≃ₗ[HK] fixedSubmodule HK eHK_idemp :=
      (baseChangeFixedSubmoduleEquiv he_idem).trans
        (fixedSubmoduleEquivOfAlgEquiv hgen₁
          (he_idem.map (Algebra.TensorProduct.includeRight :
            T₁ →ₐ[H] HK ⊗[H] T₁).toRingHom))
    have hM₂_gen : HK ⊗[H] M₂ ≃ₗ[HK]
        fixedSubmodule HK (algebraMap (H ⊗[A₀] K₁) (H ⊗[A₀] K₂) eHK_idemp) := by
      have heq : hgen₂ ((1 : HK) ⊗ₜ[H] e₂) =
          algebraMap (H ⊗[A₀] K₁) (H ⊗[A₀] K₂) eHK_idemp := hgen_compat e
      exact (baseChangeFixedSubmoduleEquiv he₂_idem).trans
        ((fixedSubmoduleEquivOfAlgEquiv hgen₂
          (by
            change IsIdempotentElem ((1 : HK) ⊗ₜ[H] e₂)
            exact he₂_idem.map
              (Algebra.TensorProduct.includeRight : T₂ →ₐ[H] HK ⊗[H] T₂).toRingHom)).trans
          (LinearEquiv.ofEq _ _ (congrArg (fixedSubmodule HK) heq)))
    have hcomp : HK ⊗[H] M₂ ≃ₗ[HK] (Fin deg → (HK ⊗[H] M₁)) :=
      hM₂_gen.trans (e_fixed_gen.trans (LinearEquiv.piCongrRight fun _ ↦ hM₁_gen.symm))
    let b₁ := Module.Free.chooseBasis H M₁
    have _ : Fintype (Module.Free.ChooseBasisIndex H M₁) :=
      Module.Free.ChooseBasisIndex.fintype H M₁
    let b₁' := b₁.baseChange HK
    have _ : Module.Free HK (HK ⊗[H] M₁) := Module.Free.of_basis b₁'
    have _ : Module.Finite HK (HK ⊗[H] M₁) := Module.Finite.of_basis b₁'
    have h_fin_eq : Module.finrank HK (HK ⊗[H] M₂) =
        deg * Module.finrank HK (HK ⊗[H] M₁) := by
      rw [hcomp.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    rw [← finrank_baseChange_eq (B := HK) (M := M₂),
      ← finrank_baseChange_eq (B := HK) (M := M₁)]
    exact h_fin_eq
  -- Step 7: Special fiber rank comparisons over `p.ResidueField`.
  have hspec₁ : Module.finrank H M₁ = q₁.ramificationIdx A₀ * q₁.inertiaDeg A₀ := by
    rw [finrank_special_fixedSubmodule p eRes he_idem he₀_idem (by rw [hπ₁_eq, hπ₁_e])]
    exact finrank_special_singleton p q₁ he₀_idem he₀_notMem he₀_mem
  have hspec₂ : Module.finrank H M₂ =
      ∑ q₂ : q₁.primesOver R₂, q₂.1.ramificationIdx A₀ * q₂.1.inertiaDeg A₀ := by
    have hge₀_idem : IsIdempotentElem (gF e₀) := he₀_idem.map gF.toRingHom
    rw [finrank_special_fixedSubmodule p eRes he₂_idem hge₀_idem
      (by rw [hgF_π e, hπ₁_eq, hπ₁_e])]
    exact finrank_special_primesOver p q₁ he₀_idem he₀_notMem he₀_mem
  -- Step 8: Factor out `q₁.inertiaDeg A₀ > 0` using `Ideal.inertiaDeg_tower`.
  have hmul_eq :
      (∑ q₂ : q₁.primesOver R₂, q₂.1.ramificationIdx A₀ * q₂.1.inertiaDeg R₁) *
        q₁.inertiaDeg A₀ =
      (deg * q₁.ramificationIdx A₀) * q₁.inertiaDeg A₀ := by
    calc (∑ q₂ : q₁.primesOver R₂, q₂.1.ramificationIdx A₀ * q₂.1.inertiaDeg R₁) *
            q₁.inertiaDeg A₀
        = ∑ q₂ : q₁.primesOver R₂,
            q₂.1.ramificationIdx A₀ * (q₁.inertiaDeg A₀ * q₂.1.inertiaDeg R₁) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun q₂ _ ↦ by ring
      _ = ∑ q₂ : q₁.primesOver R₂,
            q₂.1.ramificationIdx A₀ * q₂.1.inertiaDeg A₀ := by
          refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
          have _ : q₂.1.LiesOver q₁ := q₂.2.2
          rw [← Ideal.inertiaDeg_tower (R := A₀) (S := R₁) (q := q₁) (r := q₂.1)]
      _ = Module.finrank H M₂ := hspec₂.symm
      _ = deg * Module.finrank H M₁ := hgen_rank
      _ = deg * (q₁.ramificationIdx A₀ * q₁.inertiaDeg A₀) := by rw [hspec₁]
      _ = (deg * q₁.ramificationIdx A₀) * q₁.inertiaDeg A₀ := by ring
  have hinertia_pos : 0 < q₁.inertiaDeg A₀ := by
    have hq₁_max : q₁.IsMaximal :=
      Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := A₀) q₁ (by
        rw [← Ideal.over_def q₁ p]
        exact IsLocalRing.maximalIdeal.isMaximal A₀)
    let _ : Field (A₀ ⧸ p) := Ideal.Quotient.field p
    let _ : Field (R₁ ⧸ q₁) := Ideal.Quotient.field q₁
    have _ : Module.Finite (A₀ ⧸ p) (R₁ ⧸ q₁) := by
      have _ : Module.Finite A₀ (R₁ ⧸ q₁) :=
        Module.Finite.of_surjective (Ideal.Quotient.mkₐ A₀ q₁).toLinearMap
          Ideal.Quotient.mk_surjective
      exact Module.Finite.of_restrictScalars_finite A₀ (A₀ ⧸ p) (R₁ ⧸ q₁)
    rw [Ideal.inertiaDeg_eq_of_isMaximal p q₁]
    exact Module.finrank_pos
  exact Nat.eq_of_mul_eq_mul_right hinertia_pos hmul_eq

end MainTheorem

end AlgebraicGeometry.HenselianDegree
