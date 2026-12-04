module

public import PaperLib.RingTheory.Polynomial.IntValued
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.RingTheory.Polynomial.IsIntegral
import TauCeti.FieldTheory.IsAlgClosed.Automorphism

/-!
# Subset-Valued Polynomials and Integral Extensions

Given commutative rings `D`, `K`, `Ω` forming a scalar tower `D → K → Ω`, a `D`-subalgebra
`A : Subalgebra D Ω`, and a subset `S : Set Ω`, this module defines the `D`-subalgebra
`Polynomial.intValuedOn K A S : Subalgebra D K[X]` of polynomials `f : K[X]` whose evaluations
`f.aeval s` lie in `A` for all `s ∈ S`.

We develop the complete lattice and monotonicity API for `Polynomial.intValuedOn`, bridge the
specialization `Ω = K`, `A = ⊥`, `S = Set.range (algebraMap D K)` to `Polynomial.intValued D K`,
and establish fraction-field identification (`IsFractionRing`), Galois invariance under `K`-algebra
automorphisms preserving `A` (and unconditionally for `A = integralClosure D Ω`), normal/integrally
closed structure (`IsIntegrallyClosed`), and the integral closure theorem for
`AlgEquiv K Ω`-invariant subsets `S : Set Ω` across an algebraic field extension `F / K` inside an
algebraically closed ambient field `Ω`.

## Main declarations

* `Polynomial.intValuedOn`: the `D`-subalgebra of `K[X]` consisting of polynomials evaluating into
  `A` on `S`.
* `Polynomial.intValuedOn_def`, `Polynomial.mem_intValuedOn_iff`, `Polynomial.coe_intValuedOn`,
  `Polynomial.intValuedOn_antitone`, `Polynomial.intValuedOn_mono_right`,
  `Polynomial.intValuedOn_empty`, `Polynomial.intValuedOn_singleton`,
  `Polynomial.intValuedOn_union`, `Polynomial.intValuedOn_iUnion`,
  `Polynomial.map_mem_intValuedOn`, and `Polynomial.intValuedOn_self_eq_restrictScalars`:
  membership, lattice, scalar-pushforward, and `Polynomial.intValued` bridge API.
* `Polynomial.isFractionRing_intValuedOn`: `RatFunc K` is the fraction field of
  `intValuedOn K A S` when `IsFractionRing D K` and `S ⊆ A`.
* `Polynomial.intValuedOn_algEquiv_image` and `Polynomial.intValuedOn_galoisClosure`: invariance
  under `K`-algebra automorphisms of `Ω` and Galois-orbit closure for `integralClosure D Ω`.
* `Polynomial.isIntegrallyClosed_intValuedOn`: `intValuedOn F (integralClosure D Ω) S` is an
  integrally closed domain for any field `F`.
* `Polynomial.isIntegral_of_mem_intValuedOn_of_invariant` and
  `Polynomial.isIntegralClosure_intValuedOn`: for an algebraic extension `F / K` inside an
  algebraically closed field `Ω` and an `AlgEquiv K Ω`-invariant subset `S : Set Ω`,
  `intValuedOn F (integralClosure D Ω) S` is the integral closure of
  `intValuedOn K (integralClosure D Ω) S` in `RatFunc F`.
* `Polynomial.instNontrivialIntValuedOn`, `Polynomial.ringChoose_X_two_mem_intValuedOn_int`,
  `Polynomial.half_X_mem_intValuedOn_even`, and
  `Polynomial.half_X_notMem_intValuedOn_singleton_one`: `[Nontrivial]` instance and concrete
  positive and negative membership witnesses.
-/

public section

namespace Polynomial

section Basic

variable {D : Type*} (K : Type*) {Ω : Type*} [CommRing D] [CommRing K] [CommRing Ω]
  [Algebra D K] [Algebra K Ω] [Algebra D Ω] [IsScalarTower D K Ω]

/-- The `D`-subalgebra of `K[X]` consisting of all polynomials `f` whose evaluation `f.aeval s`
lies in `A : Subalgebra D Ω` for every `s ∈ S`. -/
@[expose]
def intValuedOn (A : Subalgebra D Ω) (S : Set Ω) : Subalgebra D K[X] where
  carrier := {f : K[X] | ∀ s ∈ S, f.aeval s ∈ A}
  add_mem' {f g} hf hg s hs := by
    rw [map_add]
    exact A.add_mem (hf s hs) (hg s hs)
  mul_mem' {f g} hf hg s hs := by
    rw [map_mul]
    exact A.mul_mem (hf s hs) (hg s hs)
  algebraMap_mem' d s _ := by
    rw [algebraMap_apply, aeval_C, ← IsScalarTower.algebraMap_apply D K Ω]
    exact A.algebraMap_mem d

/-- Definitional carrier formula for `Polynomial.intValuedOn`. -/
theorem intValuedOn_def (A : Subalgebra D Ω) (S : Set Ω) :
    (intValuedOn K A S).carrier = {f : K[X] | ∀ s ∈ S, f.aeval s ∈ A} := rfl

/-- Membership in `intValuedOn K A S` means `f.aeval s ∈ A` for every `s ∈ S`. -/
theorem mem_intValuedOn_iff {A : Subalgebra D Ω} {S : Set Ω} {f : K[X]} :
    f ∈ intValuedOn K A S ↔ ∀ s ∈ S, f.aeval s ∈ A := Iff.rfl

/-- Carrier set characterization of `intValuedOn K A S`. -/
@[simp]
theorem coe_intValuedOn (A : Subalgebra D Ω) (S : Set Ω) :
    (intValuedOn K A S : Set K[X]) = {f : K[X] | ∀ s ∈ S, f.aeval s ∈ A} := rfl

/-- `intValuedOn K A` is antitone in the evaluation subset `S`. -/
theorem intValuedOn_antitone {A : Subalgebra D Ω} : Antitone (intValuedOn K A) :=
  fun _ _ hS _ hf s hs ↦ hf s (hS hs)

/-- `intValuedOn K · S` is monotone in the target subalgebra `A`. -/
theorem intValuedOn_mono_right {S : Set Ω} :
    Monotone fun A : Subalgebra D Ω ↦ intValuedOn K A S :=
  fun _ _ hA _ hf s hs ↦ hA (hf s hs)

@[simp]
theorem intValuedOn_empty (A : Subalgebra D Ω) : intValuedOn K A ∅ = ⊤ := by
  ext f
  simp [mem_intValuedOn_iff]

/-- Characterization of `intValuedOn K A {s}` as the comap of `A` along evaluation at `s`. -/
theorem intValuedOn_singleton (A : Subalgebra D Ω) (s : Ω) :
    intValuedOn K A {s} = A.comap ((aeval s).restrictScalars D) := by
  ext f
  simp [mem_intValuedOn_iff]

/-- `intValuedOn K A` sends set unions to subalgebra infima. -/
theorem intValuedOn_union (A : Subalgebra D Ω) (S₁ S₂ : Set Ω) :
    intValuedOn K A (S₁ ∪ S₂) = intValuedOn K A S₁ ⊓ intValuedOn K A S₂ := by
  ext f
  simp [mem_intValuedOn_iff, or_imp, forall_and]

/-- `intValuedOn K A` sends indexed unions to subalgebra infima. -/
theorem intValuedOn_iUnion {ι : Sort*} (A : Subalgebra D Ω) (S : ι → Set Ω) :
    intValuedOn K A (⋃ i, S i) = ⨅ i, intValuedOn K A (S i) := by
  ext f
  simp only [mem_intValuedOn_iff, Set.mem_iUnion, forall_exists_index]
  rw [Algebra.mem_iInf]
  exact ⟨fun h i s hs ↦ h s i hs, fun h s i hs ↦ h i s hs⟩

variable {K} in
/-- Pushing forward a polynomial `p : D[X]` along `algebraMap D K` lands in `intValuedOn K A S`
whenever `S ⊆ (A : Set Ω)`. -/
theorem map_mem_intValuedOn {A : Subalgebra D Ω} {S : Set Ω} (hS : ∀ s ∈ S, s ∈ A) (p : D[X]) :
    p.map (algebraMap D K) ∈ intValuedOn K A S := by
  intro s hs
  rw [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq D K Ω]
  have hval : eval₂ (algebraMap D Ω) s p = A.val (eval₂ (algebraMap D A) ⟨s, hS s hs⟩ p) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [eval₂_add, eval₂_add, map_add, hp, hq]
    | monomial n d =>
      rw [eval₂_monomial, eval₂_monomial, map_mul, map_pow]
      rfl
  rw [hval]
  exact SetLike.coe_mem _

/-- Over `Ω = K` and `A = ⊥`, evaluating on `Set.range (algebraMap D K)` recovers
`Polynomial.intValued D K`. -/
theorem intValuedOn_self_eq_restrictScalars :
    intValuedOn K (⊥ : Subalgebra D K) (Set.range (algebraMap D K)) = Polynomial.intValued D K := by
  ext f
  simp [mem_intValuedOn_iff, mem_intValued_iff, Algebra.mem_bot, aeval_def]

end Basic

section FractionRing

variable {D : Type*} (K : Type*) {Ω : Type*} [CommRing D] [IsDomain D] [Field K] [CommRing Ω]
  [Algebra D K] [Algebra K Ω] [Algebra D Ω] [IsScalarTower D K Ω] [IsFractionRing D K]

/-- When `K = Frac(D)` and `S ⊆ A`, `RatFunc K` is a fraction field of `intValuedOn K A S`. -/
theorem isFractionRing_intValuedOn {A : Subalgebra D Ω} {S : Set Ω} (hS : ∀ s ∈ S, s ∈ A) :
    IsFractionRing (intValuedOn K A S) (RatFunc K) := by
  let R := intValuedOn K A S
  have hinj : Function.Injective (algebraMap R (RatFunc K)) :=
    (IsFractionRing.injective K[X] (RatFunc K)).comp Subtype.val_injective
  have : FaithfulSMul R (RatFunc K) :=
    (faithfulSMul_iff_algebraMap_injective R (RatFunc K)).mpr hinj
  refine IsFractionRing.of_field (R := R) (K := RatFunc K) fun z ↦ ?_
  induction z using RatFunc.induction_on with | f p q hq0 =>
  obtain ⟨b₁, hb₁, hp₁⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors D) p
  obtain ⟨b₂, hb₂, hq₂⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors D) q
  set p₁ := IsLocalization.integerNormalization (nonZeroDivisors D) p
  set q₁ := IsLocalization.integerNormalization (nonZeroDivisors D) q
  have hmem₁ : (C b₂ * p₁).map (algebraMap D K) ∈ R := map_mem_intValuedOn hS _
  have hmem₂ : (C b₁ * q₁).map (algebraMap D K) ∈ R := map_mem_intValuedOn hS _
  refine ⟨⟨(C b₂ * p₁).map (algebraMap D K), hmem₁⟩,
    ⟨(C b₁ * q₁).map (algebraMap D K), hmem₂⟩, ?_⟩
  have hbd : algebraMap D K (b₁ * b₂) ≠ 0 := by
    rw [map_ne_zero_iff (algebraMap D K) (IsFractionRing.injective D K)]
    exact mul_ne_zero (nonZeroDivisors.ne_zero hb₁) (nonZeroDivisors.ne_zero hb₂)
  have hC : algebraMap K[X] (RatFunc K) (C (algebraMap D K (b₁ * b₂))) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr (C_ne_zero.mpr hbd)
  have hm₁ : (C b₂ * p₁).map (algebraMap D K) =
      C (algebraMap D K (b₁ * b₂)) * p := by
    rw [Polynomial.map_mul, map_C, hp₁, Algebra.smul_def, Polynomial.algebraMap_apply,
      RingHom.map_mul, C_mul]
    ring
  have hm₂ : (C b₁ * q₁).map (algebraMap D K) =
      C (algebraMap D K (b₁ * b₂)) * q := by
    rw [Polynomial.map_mul, map_C, hq₂, Algebra.smul_def, Polynomial.algebraMap_apply,
      RingHom.map_mul, C_mul]
    ring
  change algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q =
    algebraMap K[X] (RatFunc K) ((C b₂ * p₁).map (algebraMap D K)) /
      algebraMap K[X] (RatFunc K) ((C b₁ * q₁).map (algebraMap D K))
  rw [hm₁, hm₂, map_mul (algebraMap K[X] (RatFunc K)), map_mul (algebraMap K[X] (RatFunc K)),
    mul_div_mul_left _ _ hC]

end FractionRing

section GaloisInvariance

variable {D : Type*} (K : Type*) {Ω : Type*} [CommRing D] [CommRing K] [CommRing Ω]
  [Algebra D K] [Algebra K Ω] [Algebra D Ω] [IsScalarTower D K Ω]

/-- If `σ : Ω ≃ₐ[K] Ω` maps `A` into `A`, then `intValuedOn K A S ≤ intValuedOn K A (σ '' S)`. -/
theorem intValuedOn_le_algEquiv_image (A : Subalgebra D Ω) (S : Set Ω) (σ : Ω ≃ₐ[K] Ω)
    (hσ : ∀ x ∈ A, σ x ∈ A) :
    intValuedOn K A S ≤ intValuedOn K A (σ '' S) := by
  rintro f hf _ ⟨s, hs, rfl⟩
  rw [← AlgEquiv.coe_toAlgHom, aeval_algHom_apply]
  exact hσ _ (hf s hs)

/-- If `σ : Ω ≃ₐ[K] Ω` preserves `A` (`∀ x, σ x ∈ A ↔ x ∈ A`), then
`intValuedOn K A (σ '' S) = intValuedOn K A S`. -/
theorem intValuedOn_algEquiv_image (A : Subalgebra D Ω) (S : Set Ω) (σ : Ω ≃ₐ[K] Ω)
    (hσ : ∀ x, σ x ∈ A ↔ x ∈ A) :
    intValuedOn K A (σ '' S) = intValuedOn K A S := by
  refine le_antisymm ?_ (intValuedOn_le_algEquiv_image K A S σ fun x hx ↦ (hσ x).mpr hx)
  have himg : S = σ.symm '' (σ '' S) := by
    ext x
    simp
  conv_rhs => rw [himg]
  exact intValuedOn_le_algEquiv_image K A (σ '' S) σ.symm fun x hx ↦ by
    rw [← hσ (σ.symm x), σ.apply_symm_apply]
    exact hx

/-- Replacing `S` by its `AlgEquiv K Ω`-orbit does not change
`intValuedOn K (integralClosure D Ω) S`. -/
theorem intValuedOn_galoisClosure (S : Set Ω) :
    intValuedOn K (integralClosure D Ω) (⋃ σ : Ω ≃ₐ[K] Ω, σ '' S) =
      intValuedOn K (integralClosure D Ω) S := by
  rw [intValuedOn_iUnion]
  have hterm : ∀ σ : Ω ≃ₐ[K] Ω,
      intValuedOn K (integralClosure D Ω) (σ '' S) = intValuedOn K (integralClosure D Ω) S := by
    intro σ
    refine intValuedOn_algEquiv_image K (integralClosure D Ω) S σ fun x ↦ ?_
    exact isIntegral_algHom_iff (σ.toAlgHom.restrictScalars D) σ.injective
  simp_rw [hterm, iInf_const]

end GaloisInvariance

section IntegrallyClosed

variable {D : Type*} (F : Type*) {Ω : Type*} [CommRing D] [Field F] [CommRing Ω]
  [Algebra D F] [Algebra F Ω] [Algebra D Ω] [IsScalarTower D F Ω]

/-- `intValuedOn F (integralClosure D Ω) S` is integrally closed in `RatFunc F`. -/
theorem isIntegrallyClosedIn_intValuedOn (S : Set Ω) :
    IsIntegrallyClosedIn (intValuedOn F (integralClosure D Ω) S) (RatFunc F) := by
  let R := intValuedOn F (integralClosure D Ω) S
  have hinj : Function.Injective (algebraMap R (RatFunc F)) :=
    (IsFractionRing.injective F[X] (RatFunc F)).comp Subtype.val_injective
  rw [isIntegrallyClosedIn_iff]
  refine ⟨hinj, fun {x} hx ↦ ?_⟩
  have htower : IsScalarTower R F[X] (RatFunc F) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hxF : IsIntegral F[X] x := hx.tower_top
  obtain ⟨f, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (K := RatFunc F) hxF
  obtain ⟨P, hPmon, hPx⟩ := hx
  have hf_root : eval₂ R.val.toRingHom f P = 0 := by
    apply IsFractionRing.injective F[X] (RatFunc F)
    rw [map_zero, ← hPx, hom_eval₂]
    rfl
  have hf_mem : f ∈ R := by
    intro s hs
    have hs_int : IsIntegral (integralClosure D Ω) (f.aeval s) := by
      let evs : R →+* integralClosure D Ω :=
        (((aeval s).toRingHom).comp R.val.toRingHom).codRestrict (integralClosure D Ω)
          fun r ↦ r.2 s hs
      refine ⟨P.map evs, hPmon.map evs, ?_⟩
      rw [eval₂_map]
      have hcomp : (algebraMap (integralClosure D Ω) Ω).comp evs =
          ((aeval s).toRingHom).comp R.val.toRingHom := by
        ext r
        rfl
      rw [hcomp]
      have hev := congrArg (aeval s).toRingHom hf_root
      rw [map_zero, hom_eval₂] at hev
      exact hev
    obtain ⟨y, hy⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral hs_int
    rw [← hy]
    exact SetLike.coe_mem y
  exact ⟨⟨f, hf_mem⟩, rfl⟩

/-- `intValuedOn F (integralClosure D Ω) S` is an integrally closed domain for any field `F`. -/
theorem isIntegrallyClosed_intValuedOn (S : Set Ω) :
    IsIntegrallyClosed (intValuedOn F (integralClosure D Ω) S) := by
  let R := intValuedOn F (integralClosure D Ω) S
  have hinj : Function.Injective (algebraMap R (RatFunc F)) :=
    (IsFractionRing.injective F[X] (RatFunc F)).comp Subtype.val_injective
  have : IsDomain R := hinj.isDomain
  rw [isIntegrallyClosed_iff (FractionRing R)]
  intro x hx
  let φ : FractionRing R →ₐ[R] RatFunc F :=
    IsFractionRing.liftAlgHom (g := Algebra.ofId R (RatFunc F)) hinj
  have hφ_inj : Function.Injective φ := RingHom.injective φ.toRingHom
  have hx_rat : IsIntegral R (φ x) := hx.map φ
  let : IsIntegrallyClosedIn R (RatFunc F) := isIntegrallyClosedIn_intValuedOn F S
  obtain ⟨y, hy⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral hx_rat
  refine ⟨y, hφ_inj ?_⟩
  rw [AlgHom.commutes]
  exact hy

end IntegrallyClosed

section IntegralClosure

attribute [local instance] Polynomial.algebra

/-- Given an element `x` in an algebraic closure `algebraicClosure K Ω` fixed by all
`K`-algebra automorphisms of `Ω`, some `q ^ n`-th power of `x` (where `q` is the exponential
characteristic of `K`) lies in `K`. -/
private lemma exists_expChar_pow_mem_range_of_fixed {K Ω : Type*} [Field K] [Field Ω]
    [Algebra K Ω] [IsAlgClosed Ω] (q : ℕ) [ExpChar K q] {x : Ω} (hx_alg : IsAlgebraic K x)
    (hfix : ∀ τ : Ω ≃ₐ[K] Ω, τ x = x) :
    ∃ n : ℕ, x ^ q ^ n ∈ Set.range (algebraMap K Ω) := by
  let A := algebraicClosure K Ω
  have : Normal K A := IsAlgClosure.normal K A
  let S := separableClosure K A
  have : IsGalois K S := separableClosure.isGalois K A
  have : IsPurelyInseparable S A := separableClosure.isPurelyInseparable K A
  let y : A := ⟨x, mem_algebraicClosure_iff.mpr hx_alg⟩
  obtain ⟨n, z, hz⟩ := IsPurelyInseparable.pow_mem S q y
  have hz_fix : ∀ g : Gal(S/K), g z = z := by
    intro g
    let gA : Gal(A/K) := g.liftNormal A
    obtain ⟨τ, hτ⟩ := gA.exists_algEquiv_apply_algebraMap (R := A) (Ω := Ω)
    have hzy : algebraMap S A (g z) = (gA y) ^ q ^ n := by
      calc
        algebraMap S A (g z) = gA (algebraMap S A z) := by
          simpa using (g.liftNormal_commutes A z).symm
        _ = gA (y ^ q ^ n) := by rw [hz]
        _ = (gA y) ^ q ^ n := map_pow gA y (q ^ n)
    have hgAy : gA y = y := by
      apply Subtype.ext
      have h1 : algebraMap A Ω (gA y) = τ (algebraMap A Ω y) := (hτ y).symm
      simpa [y] using h1.trans (hfix τ)
    apply (algebraMap S A).injective
    rw [hzy, hgAy, ← hz]
  obtain ⟨k, hk⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) z).mpr hz_fix
  refine ⟨n, k, ?_⟩
  have hpow : algebraMap A Ω (y ^ q ^ n) = x ^ q ^ n := map_pow (algebraMap A Ω) y (q ^ n)
  rw [← hpow, ← hz, ← hk, ← IsScalarTower.algebraMap_apply K S A,
    ← IsScalarTower.algebraMap_apply K A Ω]

/-- Given a polynomial `p : Ω[X]` whose coefficients are algebraic over `K` and fixed by all
`K`-algebra automorphisms of `Ω`, some `q ^ m`-th power of `p` lies in the image of `K[X]`. -/
private lemma exists_expChar_pow_lifts_of_coeff_fixed {K Ω : Type*} [Field K] [Field Ω]
    [Algebra K Ω] [IsAlgClosed Ω] (q : ℕ) [ExpChar K q] {p : Ω[X]}
    (halg : ∀ i, IsAlgebraic K (p.coeff i))
    (hfix : ∀ (τ : Ω ≃ₐ[K] Ω) (i : ℕ), τ (p.coeff i) = p.coeff i) :
    ∃ (m : ℕ) (P₀ : K[X]), P₀.map (algebraMap K Ω) = p ^ q ^ m := by
  have : ExpChar Ω q := expChar_of_injective_algebraMap (algebraMap K Ω).injective q
  have hex : ∀ i : ℕ, ∃ n : ℕ, (p.coeff i) ^ q ^ n ∈ Set.range (algebraMap K Ω) :=
    fun i ↦ exists_expChar_pow_mem_range_of_fixed q (halg i) (fun τ ↦ hfix τ i)
  choose N hN using hex
  let m : ℕ := p.support.sup N
  have hcoeff : ∀ i : ℕ, (p.coeff i) ^ q ^ m ∈ Set.range (algebraMap K Ω) := by
    intro i
    by_cases hi : i ∈ p.support
    · obtain ⟨k, hk⟩ := hN i
      have hle : N i ≤ m := Finset.le_sup hi
      refine ⟨k ^ q ^ (m - N i), ?_⟩
      rw [map_pow, hk, ← pow_mul, ← pow_add, Nat.add_sub_of_le hle]
    · rw [notMem_support_iff.mp hi, zero_pow (expChar_pow_pos Ω q m).ne']
      exact ⟨0, map_zero _⟩
  have hlifts : p.map (iterateFrobenius Ω q m) ∈ lifts (algebraMap K Ω) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_map]
    exact hcoeff i
  obtain ⟨Q, hQ⟩ := hlifts
  rw [coe_mapRingHom] at hQ
  refine ⟨m, expand K (q ^ m) Q, ?_⟩
  rw [Polynomial.map_expand, hQ]
  have hcomm : ∀ r : Ω[X], expand Ω (q ^ m) (r.map (iterateFrobenius Ω q m)) =
      (expand Ω (q ^ m) r).map (iterateFrobenius Ω q m) := fun r ↦ by
    induction r using Polynomial.induction_on' with
    | add a b ha hb =>
      rw [Polynomial.map_add, map_add, map_add, Polynomial.map_add, ha, hb]
    | monomial n c =>
      simp only [map_monomial, expand_monomial]
  rw [hcomm p, map_iterateFrobenius_expand]

private lemma galoisPolyProd_coeff_fixed {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    [IsAlgClosed Ω] (N : IntermediateField K (algebraicClosure K Ω))
    [FiniteDimensional K N] [Normal K N] (fN : N[X]) (j : ℕ) (τ : Ω ≃ₐ[K] Ω) (i : ℕ) :
    let Q_N : Polynomial N[X] := ∏ g : Gal(N/K), (X - C (fN.map g.toRingHom))
    let Q_Ω : Polynomial Ω[X] := Q_N.map (mapRingHom (algebraMap N Ω))
    τ ((Q_Ω.coeff j).coeff i) = (Q_Ω.coeff j).coeff i := by
  let A := algebraicClosure K Ω
  let Q_N : Polynomial N[X] := ∏ g : Gal(N/K), (X - C (fN.map g.toRingHom))
  let mapNΩ : N[X] →+* Ω[X] := mapRingHom (algebraMap N Ω)
  let Q_Ω : Polynomial Ω[X] := Q_N.map mapNΩ
  have : Normal K A := IsAlgClosure.normal K A
  let τA : Gal(A/K) := τ.restrictNormal A
  let τN : Gal(N/K) := τA.restrictNormal N
  have hτ_on_N : ∀ z : N, τ (algebraMap N Ω z) = algebraMap N Ω (τN z) := fun z ↦ by
    have h1 : algebraMap A Ω (τA (algebraMap N A z)) = τ (algebraMap A Ω (algebraMap N A z)) :=
      τ.restrictNormal_commutes A (algebraMap N A z)
    have h2 : algebraMap N A (τN z) = τA (algebraMap N A z) := τA.restrictNormal_commutes N z
    calc
      τ (algebraMap N Ω z) = τ (algebraMap A Ω (algebraMap N A z)) := rfl
      _ = algebraMap A Ω (τA (algebraMap N A z)) := h1.symm
      _ = algebraMap A Ω (algebraMap N A (τN z)) := by rw [h2]
      _ = algebraMap N Ω (τN z) := rfl
  have hQ_N_inv : (Q_N.map (mapRingHom τN.toRingHom)) = Q_N := by
    simp only [Q_N, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      coe_mapRingHom, Polynomial.map_map]
    refine Fintype.prod_equiv (Equiv.mulLeft τN) _ _ fun g ↦ ?_
    congr 1
  calc
    τ ((Q_Ω.coeff j).coeff i) = τ (((Q_N.coeff j).map (algebraMap N Ω)).coeff i) := by
      simp [Q_Ω, mapNΩ]
    _ = τ (algebraMap N Ω ((Q_N.coeff j).coeff i)) := by rw [coeff_map]
    _ = algebraMap N Ω (τN ((Q_N.coeff j).coeff i)) := hτ_on_N _
    _ = algebraMap N Ω (((Q_N.map (mapRingHom τN.toRingHom)).coeff j).coeff i) := by simp
    _ = ((Q_Ω.coeff j).coeff i) := by rw [hQ_N_inv]; simp [Q_Ω, mapNΩ]

variable {D : Type*} (K F : Type*) {Ω : Type*} [CommRing D] [Field K] [Field F] [Field Ω]
  [Algebra D K] [Algebra K F] [Algebra D F]
  [Algebra F Ω] [Algebra K Ω] [Algebra D Ω]
  [IsScalarTower K F Ω] [IsScalarTower D K Ω] [IsScalarTower D F Ω]
  [IsAlgClosed Ω]

private lemma galoisPolyProd_eval_mem_integralClosure
    (N : IntermediateField K (algebraicClosure K Ω)) [FiniteDimensional K N]
    {f : F[X]} {fN : N[X]}
    (hfN : fN.map (algebraMap N Ω) = f.map (IsScalarTower.toAlgHom K F Ω).toRingHom)
    {S : Set Ω} (hS_inv : ∀ (σ : Ω ≃ₐ[K] Ω), ∀ s ∈ S, σ s ∈ S)
    (hf : f ∈ intValuedOn F (integralClosure D Ω) S) (q m j : ℕ) {R₀ : K[X]}
    (hR₀ : R₀.map (algebraMap K Ω) =
      (((∏ g : Gal(N/K), (X - C (fN.map g.toRingHom))).map
        (mapRingHom (algebraMap N Ω))).coeff j) ^ q ^ m) :
    R₀ ∈ intValuedOn K (integralClosure D Ω) S := by
  intro s hs
  let ιF : F →ₐ[K] Ω := IsScalarTower.toAlgHom K F Ω
  let fΩ : Ω[X] := f.map ιF.toRingHom
  let A := algebraicClosure K Ω
  let Q_N : Polynomial N[X] := ∏ g : Gal(N/K), (X - C (fN.map g.toRingHom))
  let mapNΩ : N[X] →+* Ω[X] := mapRingHom (algebraMap N Ω)
  let Q_Ω : Polynomial Ω[X] := Q_N.map mapNΩ
  have : Normal K A := IsAlgClosure.normal K A
  have hev : R₀.aeval s = (Q_Ω.coeff j).eval s ^ q ^ m := by
    rw [aeval_def, ← eval_map, hR₀, eval_pow]
  rw [hev]
  refine (integralClosure D Ω).pow_mem ?_ (q ^ m)
  have hfactor_mem : ∀ g : Gal(N/K),
      ((fN.map g.toRingHom).map (algebraMap N Ω)).eval s ∈ integralClosure D Ω := fun g ↦ by
    let gA : Gal(A/K) := g.liftNormal A
    obtain ⟨τ, hτ⟩ := gA.exists_algEquiv_apply_algebraMap (R := A) (Ω := Ω)
    have hτ_N : ∀ z : N, algebraMap N Ω (g z) = τ (algebraMap N Ω z) := fun z ↦ by
      have h1 : algebraMap A Ω (gA (algebraMap N A z)) = algebraMap N Ω (g z) :=
        congrArg (algebraMap A Ω) (g.liftNormal_commutes A z)
      exact h1.symm.trans (hτ (algebraMap N A z)).symm
    have hmap_eq : (fN.map g.toRingHom).map (algebraMap N Ω) = fΩ.map τ.toRingHom := by
      dsimp only [fΩ, ιF]; rw [← hfN, Polynomial.map_map, Polynomial.map_map]
      congr 1; ext z; exact hτ_N z
    rw [hmap_eq]
    have hev_τ : (fΩ.map τ.toRingHom).eval s = τ (fΩ.eval (τ.symm s)) := by
      conv_lhs => rw [← τ.apply_symm_apply s]
      rw [eval_map, eval]
      exact (hom_eval₂ fΩ (RingHom.id Ω) τ.toRingHom (τ.symm s)).symm
    rw [hev_τ]
    have hfΩ_ev : fΩ.eval (τ.symm s) = f.aeval (τ.symm s) := by
      simp [fΩ, ιF, eval_map, aeval_def]
    rw [hfΩ_ev]
    exact (hf (τ.symm s) (hS_inv τ.symm s hs)).map (τ.toAlgHom.restrictScalars D)
  let evs_hom : Ω[X] →+* Ω := evalRingHom s
  have hcoeff_ev : (Q_Ω.coeff j).eval s = (Q_Ω.map evs_hom).coeff j := by
    symm; rw [coeff_map]; rfl
  rw [hcoeff_ev]
  have hprod_ev : Q_Ω.map evs_hom =
      ∏ g : Gal(N/K), (X - C (((fN.map g.toRingHom).map (algebraMap N Ω)).eval s)) := by
    simp [Q_Ω, Q_N, mapNΩ, evs_hom, Polynomial.map_prod]
  rw [hprod_ev]
  refine isIntegral_coeff_prod Finset.univ _ (fun g _ k ↦ ?_) j
  rw [coeff_sub]
  refine IsIntegral.sub ?_ ?_
  · rw [coeff_X]; split_ifs <;> [exact isIntegral_one; exact isIntegral_zero]
  · rw [coeff_C]; split_ifs <;> [exact hfactor_mem g; exact isIntegral_zero]

omit [Algebra D F] [IsScalarTower D F Ω] [IsAlgClosed Ω] in
private lemma isIntegral_of_galoisPolyProd_lift
    (N : IntermediateField K (algebraicClosure K Ω)) [FiniteDimensional K N]
    {S : Set Ω} {f : F[X]} {fN : N[X]}
    (hfN : fN.map (algebraMap N Ω) = f.map (IsScalarTower.toAlgHom K F Ω).toRingHom)
    (q m : ℕ) [ExpChar K q] (R₀ : ℕ → K[X])
    (hR₀ : ∀ j, (R₀ j).map (algebraMap K Ω) =
      (((∏ g : Gal(N/K), (X - C (fN.map g.toRingHom))).map
        (mapRingHom (algebraMap N Ω))).coeff j) ^ q ^ m)
    (hR₀_mem : ∀ j, R₀ j ∈ intValuedOn K (integralClosure D Ω) S) :
    IsIntegral (intValuedOn K (integralClosure D Ω) S) f := by
  let ιF : F →ₐ[K] Ω := IsScalarTower.toAlgHom K F Ω
  let fΩ : Ω[X] := f.map ιF.toRingHom
  let Q_N : Polynomial N[X] := ∏ g : Gal(N/K), (X - C (fN.map g.toRingHom))
  let mapNΩ : N[X] →+* Ω[X] := mapRingHom (algebraMap N Ω)
  let Q_Ω : Polynomial Ω[X] := Q_N.map mapNΩ
  have hQ_monic : Q_N.Monic := monic_prod_of_monic _ _ fun g _ ↦ monic_X_sub_C _
  have hQ_root_N : Q_N.eval fN = 0 := by
    rw [eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (1 : Gal(N/K))) ?_
    have hid : (1 : Gal(N/K)).toRingHom = RingHom.id N := rfl
    rw [eval_sub, eval_X, eval_C, hid, Polynomial.map_id, sub_self]
  have : ExpChar Ω q := expChar_of_injective_algebraMap (algebraMap K Ω).injective q
  have : ExpChar Ω[X] q := expChar_of_injective_algebraMap C_injective q
  let Q_frob : Polynomial K[X] := ∑ j ∈ Q_Ω.support, monomial j (R₀ j)
  have hQ_frob_map : Q_frob.map (mapRingHom (algebraMap K Ω)) =
      Q_Ω.map (iterateFrobenius Ω[X] q m) := by
    ext j i
    rw [coeff_map, coeff_map, coe_mapRingHom, iterateFrobenius_def]
    have hsum : Q_frob.coeff j = ∑ b ∈ Q_Ω.support, (monomial b (R₀ b)).coeff j :=
      finsetSum_coeff _ _ _
    rw [hsum]
    simp only [coeff_monomial_apply, Finset.sum_ite_eq']
    by_cases hj : j ∈ Q_Ω.support
    · dsimp only [Q_Ω, Q_N, mapNΩ] at *; simp only [hj, ↓reduceIte, hR₀ j]
    · simp only [hj, ↓reduceIte, notMem_support_iff.mp hj,
        zero_pow (expChar_pow_pos Ω[X] q m).ne', Polynomial.map_zero]
  let P_K : Polynomial K[X] := expand K[X] (q ^ m) Q_frob
  have hP_K_monic : P_K.Monic := by
    have hinj_map : Function.Injective (mapRingHom (algebraMap K Ω)) :=
      Polynomial.map_injective _ (algebraMap K Ω).injective
    have hmap_monic : (Q_frob.map (mapRingHom (algebraMap K Ω))).Monic := by
      rw [hQ_frob_map]; exact (hQ_monic.map mapNΩ).map (iterateFrobenius Ω[X] q m)
    have hQ_frob_monic : Q_frob.Monic := by
      rw [Monic, ← hinj_map.eq_iff, map_one, ← leadingCoeff_map_of_injective hinj_map]
      exact hmap_monic
    exact hQ_frob_monic.expand (expChar_pow_pos Ω[X] q m)
  let RK := intValuedOn K (integralClosure D Ω) S
  have hP_K_coeffs : ∀ k : ℕ, P_K.coeff k ∈ RK := fun k ↦ by
    have hexp_sum : P_K = ∑ j ∈ Q_Ω.support, monomial (j * q ^ m) (R₀ j) := by
      simp only [P_K, Q_frob, map_sum, expand_monomial]
    rw [hexp_sum, finsetSum_coeff]
    refine RK.sum_mem fun j _ ↦ ?_
    rw [coeff_monomial_apply]
    split_ifs <;> [exact hR₀_mem j; exact RK.zero_mem]
  let P_RK : Polynomial RK := ∑ k ∈ P_K.support, monomial k ⟨P_K.coeff k, hP_K_coeffs k⟩
  have hP_RK_map : P_RK.map RK.val.toRingHom = P_K := by
    ext k i
    have hmap_sum : P_RK.map RK.val.toRingHom =
        ∑ b ∈ P_K.support, monomial b (P_K.coeff b) := by
      simp only [P_RK, Polynomial.map_sum, map_monomial]; rfl
    rw [hmap_sum, finsetSum_coeff]
    simp only [coeff_monomial_apply, Finset.sum_ite_eq']
    by_cases hk : k ∈ P_K.support
    · simp only [hk, ↓reduceIte]
    · simp only [hk, ↓reduceIte, notMem_support_iff.mp hk]
  have hP_RK_monic : P_RK.Monic := by
    have hinj : Function.Injective RK.val.toRingHom := Subtype.val_injective
    have hlead : (P_RK.map RK.val.toRingHom).leadingCoeff = 1 := hP_RK_map.symm ▸ hP_K_monic
    rw [Monic, ← hinj.eq_iff, map_one, ← leadingCoeff_map_of_injective hinj]; exact hlead
  refine ⟨P_RK, hP_RK_monic, ?_⟩
  apply Polynomial.map_injective ιF.toRingHom ιF.injective
  rw [Polynomial.map_zero]
  have haeval_eq : (eval₂ (algebraMap RK F[X]) f P_RK).map ιF.toRingHom =
      (P_K.map (mapRingHom (algebraMap K Ω))).eval fΩ := by
    have halg_RK : algebraMap RK F[X] = (mapRingHom (algebraMap K F)).comp RK.val.toRingHom := rfl
    rw [halg_RK, ← eval₂_map, hP_RK_map]
    change mapRingHom ιF.toRingHom (eval₂ (mapRingHom (algebraMap K F)) f P_K) = _
    rw [hom_eval₂, eval_map]; congr 1
    ext k i <;> simp [ιF, IsScalarTower.algebraMap_apply K F Ω]
  have hexp_eq : P_K.map (mapRingHom (algebraMap K Ω)) = Q_Ω ^ q ^ m := by
    dsimp [P_K]; rw [Polynomial.map_expand, hQ_frob_map]
    have hcomm : ∀ r : Polynomial Ω[X],
        expand Ω[X] (q ^ m) (r.map (iterateFrobenius Ω[X] q m)) =
          (expand Ω[X] (q ^ m) r).map (iterateFrobenius Ω[X] q m) := fun r ↦ by
      induction r using Polynomial.induction_on' with
      | add a b ha hb => rw [Polynomial.map_add, map_add, map_add, Polynomial.map_add, ha, hb]
      | monomial n c => simp only [map_monomial, expand_monomial]
    rw [hcomm Q_Ω, map_iterateFrobenius_expand]
  have hfΩ_root : Q_Ω.eval fΩ = 0 := by
    have h1 : Q_Ω.eval fΩ = mapNΩ (Q_N.eval fN) := by
      dsimp [Q_Ω, fΩ, ιF]; rw [eval_map, ← AlgHom.toRingHom_eq_coe, ← hfN, eval]
      exact (hom_eval₂ Q_N (RingHom.id N[X]) mapNΩ fN).symm
    rw [h1, hQ_root_N, map_zero]
  rw [haeval_eq, hexp_eq, eval_pow, hfΩ_root, zero_pow (expChar_pow_pos Ω[X] q m).ne']

variable [Algebra.IsAlgebraic K F]

/-- Over an algebraic field extension `F / K` inside an algebraically closed field `Ω`, if
`S : Set Ω` is invariant under `AlgEquiv K Ω`, then every
`f ∈ intValuedOn F (integralClosure D Ω) S` is integral over
`intValuedOn K (integralClosure D Ω) S` (viewed inside `F[X]`). -/
theorem isIntegral_of_mem_intValuedOn_of_invariant {S : Set Ω}
    (hS_inv : ∀ (σ : Ω ≃ₐ[K] Ω), ∀ s ∈ S, σ s ∈ S)
    {f : F[X]} (hf : f ∈ intValuedOn F (integralClosure D Ω) S) :
    IsIntegral (intValuedOn K (integralClosure D Ω) S) f := by
  classical
  obtain ⟨q, hq_char⟩ := ExpChar.exists K
  let ιF : F →ₐ[K] Ω := IsScalarTower.toAlgHom K F Ω
  let fΩ : Ω[X] := f.map ιF.toRingHom
  let coeffSet : Set F := (Finset.image f.coeff f.support : Set F)
  let E₀ : IntermediateField K F := IntermediateField.adjoin K coeffSet
  have : FiniteDimensional K E₀ :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  let A := algebraicClosure K Ω
  have : Normal K A := IsAlgClosure.normal K A
  let ιE₀ : E₀ →ₐ[K] A :=
    (ιF.comp E₀.val).codRestrict A.toSubalgebra fun x ↦
      mem_algebraicClosure_iff.mpr ((isAlgebraic_algHom_iff ιF ιF.injective).mpr
        (Algebra.IsAlgebraic.isAlgebraic (E₀.val x)))
  let N : IntermediateField K A := IntermediateField.normalClosure K E₀ A
  have : FiniteDimensional K N := normalClosure.is_finiteDimensional K E₀ A
  have : Normal K N := normalClosure.normal K E₀ A
  have hf_in_N : ∀ i, fΩ.coeff i ∈ Set.range (algebraMap N Ω) := fun i ↦ by
    rw [coeff_map]
    by_cases hi : i ∈ f.support
    · have hmemE₀ : f.coeff i ∈ E₀ :=
        IntermediateField.subset_adjoin K coeffSet (Finset.mem_image_of_mem f.coeff hi)
      have hmemN : ιE₀ ⟨f.coeff i, hmemE₀⟩ ∈ N :=
        ιE₀.fieldRange_le_normalClosure ⟨⟨f.coeff i, hmemE₀⟩, rfl⟩
      exact ⟨⟨ιE₀ ⟨f.coeff i, hmemE₀⟩, hmemN⟩, rfl⟩
    · rw [notMem_support_iff.mp hi, map_zero]; exact ⟨0, map_zero _⟩
  obtain ⟨fN, hfN⟩ := (lifts_iff_coeff_lifts fΩ).mpr hf_in_N
  rw [coe_mapRingHom] at hfN
  let Q_N : Polynomial N[X] := ∏ g : Gal(N/K), (X - C (fN.map g.toRingHom))
  let Q_Ω : Polynomial Ω[X] := Q_N.map (mapRingHom (algebraMap N Ω))
  have hQ_alg : ∀ (j i : ℕ), IsAlgebraic K ((Q_Ω.coeff j).coeff i) := fun j i ↦ by
    simp only [Q_Ω, coeff_map, coe_mapRingHom]
    exact (isAlgebraic_algHom_iff A.val A.val.injective).mpr
      (Algebra.IsAlgebraic.isAlgebraic (algebraMap N A ((Q_N.coeff j).coeff i)))
  have hex_j : ∀ j : ℕ, ∃ (m : ℕ) (P₀ : K[X]),
      P₀.map (algebraMap K Ω) = (Q_Ω.coeff j) ^ q ^ m := fun j ↦
    exists_expChar_pow_lifts_of_coeff_fixed q (hQ_alg j) (galoisPolyProd_coeff_fixed N fN j)
  choose M P₀ hP₀ using hex_j
  let m : ℕ := Q_Ω.support.sup M
  have : ExpChar Ω q := expChar_of_injective_algebraMap (algebraMap K Ω).injective q
  have : ExpChar Ω[X] q := expChar_of_injective_algebraMap C_injective q
  have hlifts_m : ∀ j : ℕ, ∃ R₀ : K[X], R₀.map (algebraMap K Ω) = (Q_Ω.coeff j) ^ q ^ m := by
    intro j
    by_cases hj : j ∈ Q_Ω.support
    · refine ⟨(P₀ j) ^ q ^ (m - M j), ?_⟩
      rw [Polynomial.map_pow, hP₀ j, ← pow_mul, ← pow_add, Nat.add_sub_of_le (Finset.le_sup hj)]
    · refine ⟨0, ?_⟩
      rw [notMem_support_iff.mp hj, Polynomial.map_zero,
        zero_pow (expChar_pow_pos Ω[X] q m).ne']
  choose R₀ hR₀ using hlifts_m
  exact isIntegral_of_galoisPolyProd_lift K F N hfN q m R₀ hR₀
    fun j ↦ galoisPolyProd_eval_mem_integralClosure K F N hfN hS_inv hf q m j (hR₀ j)

/-- Over an algebraic field extension `F / K` inside an algebraically closed field `Ω`, if
`S : Set Ω` is `AlgEquiv K Ω`-invariant, then `intValuedOn F (integralClosure D Ω) S` is the
integral closure of `intValuedOn K (integralClosure D Ω) S` in `RatFunc F`. -/
theorem isIntegralClosure_intValuedOn {S : Set Ω}
    (hS_inv : ∀ (σ : Ω ≃ₐ[K] Ω), ∀ s ∈ S, σ s ∈ S) :
    IsIntegralClosure (intValuedOn F (integralClosure D Ω) S)
      (intValuedOn K (integralClosure D Ω) S) (RatFunc F) := by
  let RK := intValuedOn K (integralClosure D Ω) S
  let RF := intValuedOn F (integralClosure D Ω) S
  have hinj_RF : Function.Injective (algebraMap RF (RatFunc F)) :=
    (IsFractionRing.injective F[X] (RatFunc F)).comp Subtype.val_injective
  refine ⟨hinj_RF, fun {x} ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
  · let ιK_F : RK →+* RF :=
      ((mapRingHom (algebraMap K F)).comp RK.val.toRingHom).codRestrict RF fun r s hs ↦ by
        change ((r : K[X]).map (algebraMap K F)).aeval s ∈ integralClosure D Ω
        rw [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq K F Ω, ← aeval_def]
        exact r.2 s hs
    let : Algebra RK RF := RingHom.toAlgebra ιK_F
    have h_tower : IsScalarTower RK RF (RatFunc F) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hx_RF : IsIntegral RF x := hx.tower_top
    let : IsIntegrallyClosedIn RF (RatFunc F) := isIntegrallyClosedIn_intValuedOn F S
    exact IsIntegrallyClosedIn.algebraMap_eq_of_integral hx_RF
  · rintro ⟨⟨f, hf⟩, rfl⟩
    have hf_int : IsIntegral RK f := isIntegral_of_mem_intValuedOn_of_invariant K F hS_inv hf
    have h_tower_poly : IsScalarTower RK F[X] (RatFunc F) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    exact hf_int.map (IsScalarTower.toAlgHom RK F[X] (RatFunc F))

end IntegralClosure

section Witnesses

/-- Whenever the polynomial ring `K[X]` is nontrivial (equivalently, `K` is nontrivial), every
subset-valued subalgebra `intValuedOn K A S` is nontrivial. -/
instance instNontrivialIntValuedOn {D K Ω : Type*} [CommRing D] [CommRing K] [CommRing Ω]
    [Nontrivial K] [Algebra D K] [Algebra K Ω] [Algebra D Ω] [IsScalarTower D K Ω]
    (A : Subalgebra D Ω) (S : Set Ω) : Nontrivial (intValuedOn K A S) :=
  Subsemiring.nontrivial _

/-- Positive non-constant witness: the binomial polynomial `Ring.choose X 2` in `ℚ[X]` lies in
`intValuedOn ℚ (⊥ : Subalgebra ℤ ℚ) (Set.range (algebraMap ℤ ℚ))`. -/
theorem ringChoose_X_two_mem_intValuedOn_int :
    Ring.choose (X : ℚ[X]) 2 ∈
      intValuedOn ℚ (⊥ : Subalgebra ℤ ℚ) (Set.range (algebraMap ℤ ℚ)) := by
  rw [intValuedOn_self_eq_restrictScalars]
  exact ringChoose_X_mem_intValued_int ℚ 2

/-- Positive subset-restricted witness: `(2⁻¹ : ℚ) • X` evaluates into `(⊥ : Subalgebra ℤ ℚ)` on
the even integers `{(2 * n : ℚ) | n : ℤ}`. -/
theorem half_X_mem_intValuedOn_even :
    (2⁻¹ : ℚ) • (X : ℚ[X]) ∈
      intValuedOn ℚ (⊥ : Subalgebra ℤ ℚ) {x : ℚ | ∃ n : ℤ, x = 2 * (n : ℚ)} := by
  rintro x ⟨n, rfl⟩
  rw [Algebra.mem_bot]
  refine ⟨n, ?_⟩
  simp [aeval_def]

/-- Negative witness: `(2⁻¹ : ℚ) • X` does not belong to
`intValuedOn ℚ (⊥ : Subalgebra ℤ ℚ) {(1 : ℚ)}`. -/
theorem half_X_notMem_intValuedOn_singleton_one :
    (2⁻¹ : ℚ) • (X : ℚ[X]) ∉ intValuedOn ℚ (⊥ : Subalgebra ℤ ℚ) {(1 : ℚ)} := by
  rw [mem_intValuedOn_iff]
  rintro h
  have h1 := h 1 rfl
  rw [Algebra.mem_bot] at h1
  obtain ⟨n, hn⟩ := h1
  have hval : ((2⁻¹ : ℚ) • (X : ℚ[X])).aeval (1 : ℚ) = (2⁻¹ : ℚ) := by simp
  have hmul : (2 : ℚ) * (n : ℚ) = 1 := by
    have hn' : (n : ℚ) = ((2⁻¹ : ℚ) • (X : ℚ[X])).aeval (1 : ℚ) := by simpa using hn
    rw [hn', hval]
    norm_num
  have hint : 2 * n = 1 := by exact_mod_cast hmul
  omega

end Witnesses

end Polynomial
