/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SurfacePointBlowup
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.Length
public import TauCeti.RingTheory.Japanese
public import TauCeti.RingTheory.RegularLocalRing.DimensionTwo

import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Foundations of the Curve `δ`-Invariant and Affine Blowup Strict Transforms

This module provides the core commutative algebra for `CurveDeltaInvariant.lean` and
`CurveDesingularization.lean`:

1. **`deltaInvariant A` & `deltaAtQuotient`**: normalization colength of a domain, its invariance
   under fraction-field change and ring isomorphisms, finiteness for 1-dimensional Noetherian local
   N-1 domains, vanishing iff regular (`deltaInvariant_eq_zero_iff_isRegularLocalRing`), the
   endomorphism overring lemma `exists_endomorphism_maximalIdeal_notMem`, and the localization
   length inequality `sum_length_localizedModule_le`.
2. **Integral closure and localization comparisons**: `mem_of_forall_maximal_mem_localization`,
   `integralClosure_localization_subalgebra_eq`, `length_localizedModule_quot_eq_deltaInvariant`,
   `localization_quotient_equiv_subalgebra`, and `div_pow_mem_of_mem_span_pair_pow`.
3. **Affine blowup strict transform primes and regular-curve stability**:
   `notMem_singular_prime_of_notMem_sq`, `affineBlowupToFractionRing`,
   `affineBlowupStrictTransformPrime`, `eq_affineBlowupStrictTransformPrime_of_comap`,
   `isPrime_span_param_affineBlowup`, and `regularCurve_strictTransform_regular`.
-/

@[expose] public section

universe u v

open IsLocalRing
open TauCeti TauCeti.Localization

namespace AlgebraicGeometry

/-! ### 1. The `δ`-Invariant and Finite-Length Localization Bound -/

section DeltaInvariant

/-- The `δ`-invariant (normalization colength) of a commutative ring `A`: the length of
`integralClosure A (FractionRing A) ⧸ A` as an `A`-module, converted to `ℕ`. -/
noncomputable def deltaInvariant (A : Type u) [CommRing A] : ℕ :=
  (Module.length A
    (integralClosure A (FractionRing A) ⧸
      LinearMap.range (Algebra.linearMap A (integralClosure A (FractionRing A))))).toNat

/-- The `δ`-invariant of the localization of `B ⧸ P` at a prime `Q`. -/
noncomputable def deltaAtQuotient {B : Type u} [CommRing B] (P Q : Ideal B) [Q.IsPrime] : ℕ :=
  deltaInvariant (Localization.AtPrime Q ⧸ P.map (algebraMap B (Localization.AtPrime Q)))

@[simp]
theorem deltaAtQuotient_eq_deltaInvariant {B : Type u} [CommRing B] (P Q : Ideal B) [Q.IsPrime] :
    deltaAtQuotient P Q =
      deltaInvariant (Localization.AtPrime Q ⧸ P.map (algebraMap B (Localization.AtPrime Q))) :=
  rfl

/-- `deltaInvariant A` can be computed inside any fraction field `K` of `A`. -/
theorem deltaInvariant_eq_of_isFractionRing (A : Type u) [CommRing A]
    (K : Type v) [Field K] [Algebra A K] [IsFractionRing A K] :
    deltaInvariant A =
      (Module.length A
        (integralClosure A K ⧸
          LinearMap.range (Algebra.linearMap A (integralClosure A K)))).toNat := by
  let eK : FractionRing A ≃ₐ[A] K := IsLocalization.algEquiv (nonZeroDivisors A) _ _
  let eIC : integralClosure A (FractionRing A) ≃ₗ[A] integralClosure A K :=
    { toFun := fun x ↦ ⟨eK x.1, x.2.map eK.toAlgHom⟩
      invFun := fun y ↦ ⟨eK.symm y.1, y.2.map eK.symm.toAlgHom⟩
      left_inv := fun x ↦ Subtype.ext (eK.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eK.apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add eK x.1 y.1)
      map_smul' := fun a x ↦ Subtype.ext (by simp [Algebra.smul_def]) }
  have hmap : Submodule.map eIC.toLinearMap
      (LinearMap.range (Algebra.linearMap A (integralClosure A (FractionRing A)))) =
      LinearMap.range (Algebra.linearMap A (integralClosure A K)) := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, Subtype.ext (by simp [eIC])⟩
    · rintro ⟨a, rfl⟩
      exact ⟨Algebra.linearMap A _ a, ⟨a, rfl⟩, Subtype.ext (by simp [eIC])⟩
  let eQ := Submodule.Quotient.equiv _ _ eIC hmap
  dsimp only [deltaInvariant]
  rw [eQ.length_eq]

/-- Ring isomorphism preserves module length via `Module.compHom`. -/
private theorem length_eq_of_ringEquiv_compHom {A : Type u} {B : Type v} [Ring A] [Ring B]
    (e : A ≃+* B) (M : Type*) [AddCommGroup M] [Module B M] :
    let _ : Module A M := Module.compHom M e.toRingHom
    Module.length A M = Module.length B M := by
  let _ : Module A M := Module.compHom M e.toRingHom
  let iso : Submodule A M ≃o Submodule B M :=
    { toFun := fun S ↦
        { carrier := S
          add_mem' := S.add_mem'
          zero_mem' := S.zero_mem'
          smul_mem' := fun b x hx ↦ by
            have h := S.smul_mem (e.symm b) hx
            change e (e.symm b) • x ∈ S at h
            rwa [e.apply_symm_apply] at h }
      invFun := fun T ↦
        { carrier := T
          add_mem' := T.add_mem'
          zero_mem' := T.zero_mem'
          smul_mem' := fun a x hx ↦ T.smul_mem (e a) hx }
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact WithBot.coe_injective (by
    rw [Module.coe_length, Module.coe_length]
    exact Order.krullDim_eq_of_orderIso iso)

/-- `deltaInvariant` is invariant under ring isomorphisms between domains. -/
theorem deltaInvariant_eq_of_ringEquiv {A : Type u} {B : Type v}
    [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] (e : A ≃+* B) :
    deltaInvariant A = deltaInvariant B := by
  let _ : Algebra A (FractionRing B) := ((algebraMap B (FractionRing B)).comp e.toRingHom).toAlgebra
  have _ : IsFractionRing A (FractionRing B) :=
    { map_units := fun x ↦ by
        have hx : e x.1 ∈ nonZeroDivisors B := mem_nonZeroDivisors_of_ne_zero
          (fun h0 ↦ nonZeroDivisors.ne_zero x.2 (e.injective (h0.trans (map_zero e).symm)))
        exact IsLocalization.map_units (FractionRing B) ⟨e x.1, hx⟩
      surj := fun z ↦ by
        obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.surj (nonZeroDivisors B) z
        have hs' : e.symm s.1 ∈ nonZeroDivisors A := mem_nonZeroDivisors_of_ne_zero
          (fun h0 ↦ nonZeroDivisors.ne_zero s.2 (e.symm.injective (h0.trans (map_zero _).symm)))
        refine ⟨(e.symm b, ⟨e.symm s.1, hs'⟩), ?_⟩
        change z * algebraMap B (FractionRing B) (e (e.symm s.1)) =
          algebraMap B (FractionRing B) (e (e.symm b))
        rw [e.apply_symm_apply, e.apply_symm_apply]
        exact hbs
      exists_of_eq := fun {a₁ a₂} h ↦ by
        have h' : algebraMap B (FractionRing B) (e a₁) = algebraMap B (FractionRing B) (e a₂) := h
        exact ⟨1, by simp [e.injective (IsFractionRing.injective B (FractionRing B) h')]⟩ }
  rw [deltaInvariant_eq_of_isFractionRing A (FractionRing B), deltaInvariant]
  have hIC_eq : (integralClosure A (FractionRing B) : Set (FractionRing B)) =
      (integralClosure B (FractionRing B) : Set (FractionRing B)) := by
    ext z
    simp only [SetLike.mem_coe, mem_integralClosure_iff]
    constructor
    · rintro ⟨p, hp, hpe⟩
      refine ⟨p.map e.toRingHom, hp.map e.toRingHom, ?_⟩
      rw [Polynomial.eval₂_map]; exact hpe
    · rintro ⟨p, hp, hpe⟩
      refine ⟨p.map e.symm.toRingHom, hp.map e.symm.toRingHom, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : (algebraMap A (FractionRing B)).comp e.symm.toRingHom =
          algebraMap B (FractionRing B) := by
        ext b
        change algebraMap B (FractionRing B) (e (e.symm b)) = algebraMap B (FractionRing B) b
        rw [e.apply_symm_apply]
      rw [hcomp]; exact hpe
  let R₁ := LinearMap.range (Algebra.linearMap A (integralClosure A (FractionRing B)))
  let R₂ := LinearMap.range (Algebra.linearMap B (integralClosure B (FractionRing B)))
  let Q₁ := integralClosure A (FractionRing B) ⧸ R₁
  let Q₂ := integralClosure B (FractionRing B) ⧸ R₂
  let _ : Module A Q₂ := Module.compHom Q₂ e.toRingHom
  let f₁ : Q₁ →ₗ[A] Q₂ := Submodule.liftQ R₁
    { toFun := fun x ↦ Submodule.Quotient.mk (p := R₂) ⟨x.1, (Set.ext_iff.mp hIC_eq x.1).mp x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun a x ↦ by
        change Submodule.Quotient.mk (p := R₂) _ = e a • Submodule.Quotient.mk (p := R₂) _
        rw [← Submodule.Quotient.mk_smul]; congr 1; apply Subtype.ext
        simp only [Algebra.smul_def]; rfl }
    (by
      rintro _ ⟨a, rfl⟩
      change Submodule.Quotient.mk (p := R₂) _ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨e a, Subtype.ext rfl⟩)
  let _ : Module B Q₁ := Module.compHom Q₁ e.symm.toRingHom
  let f₂B : Q₂ →ₗ[B] Q₁ :=
    Submodule.liftQ R₂
      { toFun := fun y ↦ Submodule.Quotient.mk (p := R₁) ⟨y.1, (Set.ext_iff.mp hIC_eq y.1).mpr y.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun b y ↦ by
          change Submodule.Quotient.mk (p := R₁) _ = e.symm b • Submodule.Quotient.mk (p := R₁) _
          rw [← Submodule.Quotient.mk_smul]; congr 1; apply Subtype.ext
          simp only [Algebra.smul_def]
          change algebraMap B (FractionRing B) b * y.1 =
            algebraMap B (FractionRing B) (e (e.symm b)) * y.1
          rw [e.apply_symm_apply] }
      (by
        rintro _ ⟨b, rfl⟩
        change Submodule.Quotient.mk (p := R₁) _ = 0
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨e.symm b, Subtype.ext ?_⟩
        change algebraMap B (FractionRing B) (e (e.symm b)) = algebraMap B (FractionRing B) b
        rw [e.apply_symm_apply])
  let eQ : Q₁ ≃ₗ[A] Q₂ :=
    { toFun := f₁
      invFun := f₂B
      left_inv := fun x ↦ by
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl
      right_inv := fun y ↦ by
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y; rfl
      map_add' := f₁.map_add'
      map_smul' := f₁.map_smul' }
  rw [eQ.length_eq, length_eq_of_ringEquiv_compHom e Q₂]

/-- In a local domain `A` of Krull dimension `≤ 1`, every nonzero prime ideal equals
`maximalIdeal A`. -/
private lemma eq_maximalIdeal_of_ne_bot_of_ringKrullDim_le_one {A : Type u} [CommRing A]
    [IsDomain A] [IsLocalRing A] (hdim : ringKrullDim A ≤ 1) {p : Ideal A}
    [p.IsPrime] (hp0 : p ≠ ⊥) : p = maximalIdeal A := by
  by_contra hne
  have hlt1 : (⊥ : Ideal A) < p := bot_lt_iff_ne_bot.mpr hp0
  have hlt2 : p < maximalIdeal A :=
    lt_of_le_of_ne (IsLocalRing.le_maximalIdeal (‹p.IsPrime›).ne_top) hne
  let ser : LTSeries (PrimeSpectrum A) :=
    { length := 2
      toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨p, inferInstance⟩,
        ⟨maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩]
      step := fun i ↦ by fin_cases i <;> assumption }
  have h2 : (2 : WithBot ℕ∞) ≤ ringKrullDim A := by
    rw [ringKrullDim, Order.krullDim_eq_iSup_length]
    exact WithBot.coe_le_coe.mpr
      (le_iSup (fun t : LTSeries (PrimeSpectrum A) ↦ (t.length : ℕ∞)) ser)
  exact absurd (h2.trans hdim) (by decide)

/-- For a 1-dimensional Noetherian local N-1 domain `A`, the normalization quotient
`integralClosure A K ⧸ A` has finite length over `A`. -/
theorem length_integralClosure_quot_ne_top {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A]
    [IsNoetherianRing A] [TauCeti.Ring.IsN1 A] (hdim : ringKrullDim A ≤ 1)
    (K : Type v) [Field K] [Algebra A K] [IsFractionRing A K] :
    Module.length A
      (integralClosure A K ⧸
        LinearMap.range (Algebra.linearMap A (integralClosure A K))) ≠ ⊤ := by
  classical
  have hfin : Module.Finite A (integralClosure A K) := TauCeti.Ring.IsN1.finite_integralClosure K
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := integralClosure A K)
  have hex : ∀ g : integralClosure A K, ∃ d : A, d ≠ 0 ∧
      d • g ∈ LinearMap.range (Algebra.linearMap A (integralClosure A K)) := by
    intro g
    obtain ⟨⟨a, d⟩, hgd⟩ := IsLocalization.surj (nonZeroDivisors A) g.1
    refine ⟨d.1, nonZeroDivisors.ne_zero d.2, a, Subtype.ext ?_⟩
    simpa [Algebra.smul_def, mul_comm] using hgd.symm
  choose d hd0 hdg using hex
  let c : A := ∏ g ∈ s, d g
  have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ ↦ hd0 g
  let L := LinearMap.range (Algebra.linearMap A (integralClosure A K))
  let Q := integralClosure A K ⧸ L
  have hc_ann : ∀ x : Q, c • x = 0 := by
    intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective L x
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    have hy : y ∈ Submodule.span A (s : Set (integralClosure A K)) := by
      rw [hs]; exact Submodule.mem_top
    refine Submodule.span_induction (p := fun y _ ↦ c • y ∈ L) ?_ ?_ ?_ ?_ hy
    · intro g hg
      have hfac : c = (∏ g' ∈ s.erase g, d g') * d g := by
        rw [mul_comm, Finset.mul_prod_erase s d hg]
      rw [hfac, mul_smul]
      exact L.smul_mem _ (hdg g)
    · rw [smul_zero]; exact zero_mem L
    · intro y₁ y₂ _ _ h₁ h₂; rw [smul_add]; exact add_mem h₁ h₂
    · intro a y _ hy; rw [smul_comm]; exact L.smul_mem a hy
  by_cases hcu : IsUnit c
  · have : Subsingleton Q := ⟨fun x y ↦ by
      have h0 : ∀ z : Q, z = 0 := fun z ↦ by
        have h := congrArg (fun w : Q ↦ ((hcu.unit⁻¹ : Aˣ) : A) • w) (hc_ann z)
        rw [← mul_smul, IsUnit.val_inv_mul, one_smul, smul_zero] at h
        exact h
      rw [h0 x, h0 y]⟩
    rw [Module.length_eq_zero]
    exact ENat.zero_ne_top
  · let I : Ideal A := Ideal.span {c}
    have hdimI : Ring.KrullDimLE 0 (A ⧸ I) := by
      rw [Ring.krullDimLE_zero_iff]
      intro P hP
      let q : Ideal A := P.comap (Ideal.Quotient.mk I)
      have hq_prime : q.IsPrime := P.comap_isPrime _
      have hcq : c ∈ q := by
        change Ideal.Quotient.mk I c ∈ P
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self c)]
        exact P.zero_mem
      have hq_ne_bot : q ≠ ⊥ := fun h0 ↦ hc0 (by
        have hm : c ∈ (⊥ : Ideal A) := h0 ▸ hcq
        exact Ideal.mem_bot.mp hm)
      have hq_max : q.IsMaximal :=
        (eq_maximalIdeal_of_ne_bot_of_ringKrullDim_le_one hdim hq_ne_bot) ▸
          IsLocalRing.maximalIdeal.isMaximal A
      have hP_eq : P = q.map (Ideal.Quotient.mk I) :=
        (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective P).symm
      rw [hP_eq]
      have hker : I ≤ q := (Ideal.span_singleton_le_iff_mem q).mpr hcq
      let e := DoubleQuot.quotQuotEquivQuotOfLE hker
      have hf : IsField (A ⧸ q) := (Ideal.Quotient.maximal_ideal_iff_isField_quotient q).mp hq_max
      exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr
        ⟨⟨e.symm 0, e.symm 1, fun h ↦ hf.exists_pair_ne.elim fun x hx ↦ hx.elim fun y hxy ↦
          hxy (by
            have h01 : (0 : A ⧸ q) = 1 := e.symm.injective h
            have hzero : ∀ z : A ⧸ q, z = 0 := fun z ↦ by rw [← mul_one z, ← h01, mul_zero]
            rw [hzero x, hzero y])⟩,
          mul_comm, fun {x} hx ↦ by
            obtain ⟨w, hw⟩ := hf.mul_inv_cancel (show e x ≠ 0 from fun h0 ↦
              hx (by rw [← e.symm_apply_apply x, h0, map_zero]))
            exact ⟨e.symm w, by rw [← e.symm_apply_apply x, ← map_mul, hw, map_one]⟩⟩
    have : IsArtinianRing (A ⧸ I) := isArtinianRing_iff_krullDimLE_zero.mpr hdimI
    have hI_ann : ∀ r ∈ I, ∀ x : Q, r • x = 0 := fun r hr x ↦ by
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hr
      rw [mul_comm, mul_smul, hc_ann x, smul_zero]
    let _ : SMul (A ⧸ I) Q :=
      ⟨fun r x ↦ Quotient.liftOn' r (fun a ↦ a • x) (fun a b hab ↦ by
        rw [← sub_eq_zero, ← sub_smul]
        exact hI_ann (a - b) ((Submodule.quotientRel_def I).mp hab) x)⟩
    let _ : Module (A ⧸ I) Q :=
      { one_smul := fun x ↦ one_smul A x
        mul_smul := fun r s x ↦ Quotient.inductionOn₂' r s fun a b ↦ mul_smul a b x
        smul_zero := fun r ↦ Quotient.inductionOn' r fun a ↦ smul_zero a
        smul_add := fun r x y ↦ Quotient.inductionOn' r fun a ↦ smul_add a x y
        add_smul := fun r s x ↦ Quotient.inductionOn₂' r s fun a b ↦ add_smul a b x
        zero_smul := fun x ↦ zero_smul A x }
    have _ : IsScalarTower A (A ⧸ I) Q :=
      ⟨fun a r x ↦ Quotient.inductionOn' r fun b ↦ mul_smul a b x⟩
    have _ : Module.Finite (A ⧸ I) Q := Module.Finite.of_restrictScalars_finite A (A ⧸ I) Q
    obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin (R := A ⧸ I) (M := Q)
    let g : (Fin m → A ⧸ I) →ₗ[A ⧸ I] Q := Fintype.linearCombination (A ⧸ I) f
    have hg_surj : Function.Surjective g := by
      rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hf]
    have _ : IsArtinian (A ⧸ I) Q := isArtinian_of_surjective (Fin m → A ⧸ I) g hg_surj
    have _ : _root_.IsNoetherian (A ⧸ I) Q :=
      isNoetherian_of_surjective _ (LinearMap.range_eq_top.mpr hg_surj)
    have hlen : Module.length A Q = Module.length (A ⧸ I) Q :=
      Module.length_eq_of_surjective Ideal.Quotient.mk_surjective
    rw [hlen]
    exact Module.length_ne_top

/-- A 1-dimensional Noetherian local N-1 domain `A` has `deltaInvariant A = 0` iff it is a regular
local ring (equivalently a DVR). -/
theorem deltaInvariant_eq_zero_iff_isRegularLocalRing {A : Type u} [CommRing A] [IsDomain A]
    [IsLocalRing A] [IsNoetherianRing A] [TauCeti.Ring.IsN1 A] (hdim : ringKrullDim A = 1) :
    deltaInvariant A = 0 ↔ IsRegularLocalRing A := by
  let Q := integralClosure A (FractionRing A) ⧸
    LinearMap.range (Algebra.linearMap A (integralClosure A (FractionRing A)))
  have hne : Module.length A Q ≠ ⊤ := length_integralClosure_quot_ne_top hdim.le (FractionRing A)
  have hzero : deltaInvariant A = 0 ↔ Module.length A Q = 0 := by
    dsimp only [deltaInvariant]
    exact ⟨fun h ↦ by rw [← ENat.natCast_toNat hne, h, Nat.cast_zero],
      fun h ↦ by rw [h]; rfl⟩
  rw [hzero, Module.length_eq_zero_iff]
  constructor
  · intro hsub
    have hIC : IsIntegrallyClosed A := by
      rw [isIntegrallyClosed_iff (FractionRing A)]
      intro x hx
      have hmem : (⟨x, hx⟩ : integralClosure A (FractionRing A)) ∈
          LinearMap.range (Algebra.linearMap A (integralClosure A (FractionRing A))) := by
        rw [← Submodule.Quotient.mk_eq_zero]
        exact Subsingleton.elim _ _
      obtain ⟨a, ha⟩ := hmem
      exact ⟨a, congrArg Subtype.val ha⟩
    have hdimLE : Ring.DimensionLEOne A :=
      ⟨fun {_} hp0 _ ↦
        (eq_maximalIdeal_of_ne_bot_of_ringKrullDim_le_one hdim.le hp0) ▸
          IsLocalRing.maximalIdeal.isMaximal A⟩
    have _ : IsDedekindDomain A :=
      (isDedekindDomain_iff A (FractionRing A)).mpr
        ⟨inferInstance, inferInstance, hdimLE, fun {_} hx ↦
          (IsIntegrallyClosed.isIntegral_iff (R := A) (K := FractionRing A)).mp hx⟩
    have hmax_ne : maximalIdeal A ≠ ⊥ := fun h0 ↦ by
      let _ : Field A := (IsLocalRing.isField_iff_maximalIdeal_eq.mpr h0).toField
      have : ringKrullDim A = 0 := ringKrullDim_eq_zero_of_isField (Field.toIsField A)
      rw [this] at hdim
      exact absurd hdim (by decide)
    have : IsDiscreteValuationRing (Localization.AtPrime (maximalIdeal A)) :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hmax_ne _
    let eLoc : A ≃ₐ[A] Localization.AtPrime (maximalIdeal A) :=
      IsLocalization.atUnits A (maximalIdeal A).primeCompl
        (S := Localization.AtPrime (maximalIdeal A))
        (fun _ hs ↦ IsLocalRing.notMem_maximalIdeal.mp hs)
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible
      (Localization.AtPrime (maximalIdeal A))
    have hmax_loc : maximalIdeal (Localization.AtPrime (maximalIdeal A)) = Ideal.span {ϖ} :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
    have hmax_A : maximalIdeal A = Ideal.span {eLoc.symm ϖ} := by
      have hm := IsLocalRing.map_maximalIdeal_of_surjective eLoc.symm.toRingHom eLoc.symm.surjective
      calc maximalIdeal A
          = (maximalIdeal (Localization.AtPrime (maximalIdeal A))).map eLoc.symm.toRingHom :=
              hm.symm
        _ = Ideal.span {eLoc.symm ϖ} := by
              rw [hmax_loc, Ideal.map_span, Set.image_singleton]; rfl
    have hϖ0 : eLoc.symm ϖ ≠ 0 := fun h0 ↦
      hmax_ne (by rw [hmax_A, h0, Ideal.span_singleton_zero])
    exact IsRegularLocalRing.of_maximalIdeal_eq_span_singleton
      (mem_nonZeroDivisors_of_ne_zero hϖ0) hmax_A
  · intro hreg
    have : IsDiscreteValuationRing A :=
      (IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one).mpr hdim
    refine ⟨fun x y ↦ ?_⟩
    suffices h0 : ∀ z : Q, z = 0 by rw [h0 x, h0 y]
    intro z
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [Submodule.Quotient.mk_eq_zero]
    obtain ⟨a, ha⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (K := FractionRing A)).mp w.2
    exact ⟨a, Subtype.ext ha⟩

/-- For any singular 1-dimensional Noetherian local domain `A`, the endomorphism ring
`(𝔪_A :_K 𝔪_A)` inside any fraction field `K` strictly contains `A`. -/
theorem exists_endomorphism_maximalIdeal_notMem {A : Type u} [CommRing A] [IsDomain A]
    [IsLocalRing A] [IsNoetherianRing A] (hdim : ringKrullDim A = 1)
    (hnotreg : ¬ IsRegularLocalRing A)
    (K : Type v) [Field K] [Algebra A K] [IsFractionRing A K] :
    ∃ u : K, u ∉ Set.range (algebraMap A K) ∧
      ∀ m ∈ maximalIdeal A, ∃ m' ∈ maximalIdeal A,
        u * algebraMap A K m = algebraMap A K m' := by
  classical
  have hmax_ne : maximalIdeal A ≠ ⊥ := fun h0 ↦ by
    let _ : Field A := (IsLocalRing.isField_iff_maximalIdeal_eq.mpr h0).toField
    have : ringKrullDim A = 0 := ringKrullDim_eq_zero_of_isField (Field.toIsField A)
    rw [this] at hdim
    exact absurd hdim (by decide)
  obtain ⟨a, ham, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hmax_ne
  have hrad : (Ideal.span {a}).radical = maximalIdeal A := by
    apply le_antisymm
    · rw [(IsLocalRing.maximalIdeal.isMaximal A).isPrime.isRadical.radical_le_iff]
      exact (Ideal.span_singleton_le_iff_mem _).mpr ham
    · rw [Ideal.radical_eq_sInf]
      refine le_sInf fun P ⟨hPa, hPprime⟩ ↦ ?_
      have hP0 : P ≠ ⊥ := fun h0 ↦ ha0 (by
        have hm : a ∈ (⊥ : Ideal A) := h0 ▸ hPa (Ideal.mem_span_singleton_self a)
        exact Ideal.mem_bot.mp hm)
      exact (eq_maximalIdeal_of_ne_bot_of_ringKrullDim_le_one hdim.le hP0).symm.le
  have hex_n : ∃ n : ℕ, maximalIdeal A ^ n ≤ Ideal.span {a} := by
    have hfg : (maximalIdeal A).FG := IsNoetherian.noetherian _
    exact Ideal.exists_pow_le_of_le_radical_of_fg hrad.symm.le hfg
  let n := Nat.find hex_n
  have hn_le : maximalIdeal A ^ n ≤ Ideal.span {a} := Nat.find_spec hex_n
  have hn_ge2 : 2 ≤ n := by
    by_contra hlt
    interval_cases n
    · have h1 : (1 : A) ∈ Ideal.span {a} := hn_le (by simp)
      exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top
        (Ideal.eq_top_of_isUnit_mem _ ham (Ideal.span_singleton_eq_top.mp
          (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)))
    · have hmax_eq : maximalIdeal A = Ideal.span {a} :=
        le_antisymm (by simpa using hn_le) ((Ideal.span_singleton_le_iff_mem _).mpr ham)
      exact hnotreg (IsRegularLocalRing.of_maximalIdeal_eq_span_singleton
        (mem_nonZeroDivisors_of_ne_zero ha0) hmax_eq)
  have hprev : ¬ maximalIdeal A ^ (n - 1) ≤ Ideal.span {a} := Nat.find_min hex_n (by omega)
  obtain ⟨b, hb_mem, hb_not⟩ := IsConcreteLE.not_le_iff_exists.mp hprev
  have haK : algebraMap A K a ≠ 0 := fun h0 ↦
    ha0 (IsFractionRing.injective A K (h0.trans (map_zero _).symm))
  let u : K := algebraMap A K b / algebraMap A K a
  refine ⟨u, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have hba : algebraMap A K b = algebraMap A K (a * c) := by
      rw [map_mul, hc]
      dsimp only [u]
      rw [mul_div_cancel₀ _ haK]
    exact hb_not (Ideal.mem_span_singleton.mpr ⟨c, IsFractionRing.injective A K hba⟩)
  · intro m hm
    have hbm : b * m ∈ Ideal.span {a} := by
      have hpow : maximalIdeal A ^ (n - 1) * maximalIdeal A = maximalIdeal A ^ n := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      exact hn_le (hpow ▸ Ideal.mul_mem_mul hb_mem hm)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hbm
    have hum : u * algebraMap A K m = algebraMap A K c := by
      apply mul_left_cancel₀ haK
      calc algebraMap A K a * (u * algebraMap A K m)
          = algebraMap A K (b * m) := by
              rw [map_mul, ← mul_assoc, mul_div_cancel₀ _ haK]
        _ = algebraMap A K a * algebraMap A K c := by rw [hc, map_mul]
    by_cases hcm : c ∈ maximalIdeal A
    · exact ⟨c, hcm, hum⟩
    · exfalso
      have hcu : IsUnit c := IsLocalRing.notMem_maximalIdeal.mp hcm
      have hmax_eq : maximalIdeal A = Ideal.span {m} := by
        apply le_antisymm _ ((Ideal.span_singleton_le_iff_mem _).mpr hm)
        intro m₁ hm₁
        have hbm₁ : b * m₁ ∈ Ideal.span {a} := by
          have hpow : maximalIdeal A ^ (n - 1) * maximalIdeal A = maximalIdeal A ^ n := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          exact hn_le (hpow ▸ Ideal.mul_mem_mul hb_mem hm₁)
        obtain ⟨c₁, hc₁⟩ := Ideal.mem_span_singleton.mp hbm₁
        have hum₁ : u * algebraMap A K m₁ = algebraMap A K c₁ := by
          apply mul_left_cancel₀ haK
          calc algebraMap A K a * (u * algebraMap A K m₁)
              = algebraMap A K (b * m₁) := by
                  rw [map_mul, ← mul_assoc, mul_div_cancel₀ _ haK]
            _ = algebraMap A K a * algebraMap A K c₁ := by rw [hc₁, map_mul]
        have hmul : algebraMap A K (c * m₁) = algebraMap A K (c₁ * m) := by
          rw [map_mul, map_mul, ← hum, ← hum₁]; ring
        have heq : c * m₁ = c₁ * m := IsFractionRing.injective A K hmul
        refine Ideal.mem_span_singleton.mpr ⟨((hcu.unit⁻¹ : Aˣ) : A) * c₁, ?_⟩
        have h := congrArg (((hcu.unit⁻¹ : Aˣ) : A) * ·) heq
        rw [← mul_assoc, IsUnit.val_inv_mul, one_mul] at h
        rw [h]; ring
      have hm0 : m ≠ 0 := fun h0 ↦ hmax_ne (by rw [hmax_eq, h0, Ideal.span_singleton_zero])
      exact hnotreg (IsRegularLocalRing.of_maximalIdeal_eq_span_singleton
        (mem_nonZeroDivisors_of_ne_zero hm0) hmax_eq)

/-- Localization length bound: for any finite-length `R`-module `M` and any finite set `S` of
maximal ideals in `PrimeSpectrum R`, the sum of localized lengths is at most `Module.length R M`. -/
theorem sum_length_localizedModule_le {R : Type u} [CommRing R] {M : Type u}
    [AddCommGroup M] [Module R M] (hfin : Module.length R M ≠ ⊤)
    (S : Finset (PrimeSpectrum R)) (hS : ∀ 𝔫 ∈ S, 𝔫.asIdeal.IsMaximal) :
    ∑ 𝔫 ∈ S, Module.length (Localization.AtPrime 𝔫.asIdeal)
      (LocalizedModule 𝔫.asIdeal.primeCompl M) ≤ Module.length R M := by
  classical
  suffices aux : ∀ (n : ℕ) (N : Type u) [AddCommGroup N] [Module R N],
      Module.length R N = n →
      ∑ 𝔫 ∈ S, Module.length (Localization.AtPrime 𝔫.asIdeal)
        (LocalizedModule 𝔫.asIdeal.primeCompl N) ≤ n by
    have hEq : Module.length R M = (Module.length R M).toNat := (ENat.natCast_toNat hfin).symm
    have hsum := aux (Module.length R M).toNat M hEq
    rwa [← hEq] at hsum
  intro n
  induction n with
  | zero =>
    intro N _ _ hlen
    have hsub : Subsingleton N := Module.length_eq_zero_iff.mp (by simpa using hlen)
    have h0 : ∀ 𝔫 ∈ S, Module.length (Localization.AtPrime 𝔫.asIdeal)
        (LocalizedModule 𝔫.asIdeal.primeCompl N) = 0 := fun 𝔫 _ ↦ by
      have : Subsingleton (LocalizedModule 𝔫.asIdeal.primeCompl N) := ⟨fun x y ↦ by
        induction x using LocalizedModule.induction_on with
        | _ x' s =>
          induction y using LocalizedModule.induction_on with
          | _ y' t =>
            rw [Subsingleton.elim x' 0, Subsingleton.elim y' 0,
              LocalizedModule.zero_mk, LocalizedModule.zero_mk]⟩
      exact Module.length_eq_zero
    rw [Finset.sum_eq_zero h0]
    exact bot_le
  | succ k ih =>
    intro N _ _ hlen
    have hne : Module.length R N ≠ ⊤ := by rw [hlen]; exact ENat.natCast_ne_top _
    obtain ⟨cs, hhead, hlast⟩ :=
      isFiniteLength_iff_exists_compositionSeries.mp (Module.length_ne_top_iff.mp hne)
    have hcs_len : cs.length = k + 1 := by
      have h := Module.length_compositionSeries cs hhead hlast
      rw [hlen] at h
      exact Nat.cast_injective h
    let L : Submodule R N := cs ⟨1, by omega⟩
    have hcov : (⊥ : Submodule R N) ⋖ L := by
      have hstep : cs ⟨0, by omega⟩ ⋖ cs ⟨1, by omega⟩ := cs.step ⟨0, by omega⟩
      have h0 : cs ⟨0, by omega⟩ = ⊥ := hhead
      rwa [h0] at hstep
    have hL_atom : IsAtom L :=
      ⟨bot_lt_iff_ne_bot.mp hcov.lt, fun b hb ↦ (hcov.eq_or_eq bot_le hb.le).resolve_right hb.ne⟩
    have _ : IsSimpleModule R L := isSimpleModule_iff_isAtom.mpr hL_atom
    have _ : Nontrivial L := IsSimpleModule.nontrivial R L
    have hL_len : Module.length R L = 1 := Module.length_eq_one R L
    have hQ_len : Module.length R (N ⧸ L) = k := by
      have hex := Module.length_eq_add_of_exact L.subtype L.mkQ
        (Submodule.subtype_injective L) (Submodule.mkQ_surjective L)
        (LinearMap.exact_subtype_mkQ L)
      rw [hlen, hL_len] at hex
      have hneQ : Module.length R (N ⧸ L) ≠ ⊤ := fun htop ↦ by
        rw [htop] at hex; simp at hex
      rw [← ENat.natCast_toNat hneQ] at hex ⊢
      norm_cast at hex ⊢
      omega
    obtain ⟨v, hv0⟩ := exists_ne (0 : L)
    let f : R →ₗ[R] L := LinearMap.toSpanSingleton R L v
    have hf_surj : Function.Surjective f := by
      have hne_range : LinearMap.range f ≠ ⊥ := fun h0 ↦
        hv0 (by
          have : v ∈ LinearMap.range f := ⟨1, by simp [f]⟩
          rw [h0] at this; exact this)
      have htop : LinearMap.range f = ⊤ :=
        (eq_bot_or_eq_top (LinearMap.range f)).resolve_left hne_range
      intro x
      exact LinearMap.mem_range.mp (htop ▸ Submodule.mem_top)
    let 𝔪 : Ideal R := LinearMap.ker f
    have h𝔪_max : 𝔪.IsMaximal := by
      have eL : (R ⧸ 𝔪) ≃ₗ[R] L := f.quotKerEquivOfSurjective hf_surj
      have _ : IsSimpleModule R (R ⧸ 𝔪) := IsSimpleModule.congr eL
      have _ : Nontrivial (R ⧸ 𝔪) := eL.symm.injective.nontrivial
      refine ⟨⟨fun htop ↦ ?_, fun J hJ ↦ ?_⟩⟩
      · have : Subsingleton (R ⧸ 𝔪) := Submodule.Quotient.subsingleton_iff.mpr htop
        exact not_subsingleton (R ⧸ 𝔪) this
      · let Jq : Submodule R (R ⧸ 𝔪) := Submodule.map (Submodule.mkQ 𝔪) J
        rcases eq_bot_or_eq_top Jq with hbot | htop
        · exfalso
          refine hJ.ne (le_antisymm hJ.le fun r hr ↦ ?_)
          have hmem : Submodule.Quotient.mk (p := 𝔪) r ∈ Jq :=
            Submodule.mem_map_of_mem hr
          rw [hbot, Submodule.mem_bot] at hmem
          exact (Submodule.Quotient.mk_eq_zero 𝔪).mp hmem
        · ext r
          simp only [Submodule.mem_top, iff_true]
          have hmem : Submodule.Quotient.mk (p := 𝔪) r ∈ Jq := htop ▸ trivial
          obtain ⟨j, hj, hje⟩ := Submodule.mem_map.mp hmem
          have hje' : Submodule.Quotient.mk (p := 𝔪) j = Submodule.Quotient.mk r := hje
          have hsub : r - j ∈ 𝔪 := (Submodule.Quotient.mk_eq_zero 𝔪).mp
            (by rw [Submodule.Quotient.mk_sub, hje', sub_self])
          have : r = (r - j) + j := by ring
          exact this ▸ J.add_mem (hJ.le hsub) hj
    have hL_ann : ∀ r ∈ 𝔪, ∀ x : L, r • x = 0 := by
      intro r hr x
      obtain ⟨a, rfl⟩ := hf_surj x
      change r • (a • v) = 0
      rw [smul_comm, show r • v = 0 from hr, smul_zero]
    have hsplit : ∀ 𝔫 : PrimeSpectrum R,
        Module.length (Localization.AtPrime 𝔫.asIdeal) (LocalizedModule 𝔫.asIdeal.primeCompl N) =
        Module.length (Localization.AtPrime 𝔫.asIdeal) (LocalizedModule 𝔫.asIdeal.primeCompl L) +
        Module.length (Localization.AtPrime 𝔫.asIdeal)
          (LocalizedModule 𝔫.asIdeal.primeCompl (N ⧸ L)) := fun 𝔫 ↦ by
      let Rₙ := Localization.AtPrime 𝔫.asIdeal
      let g₁R := IsLocalizedModule.map 𝔫.asIdeal.primeCompl
        (LocalizedModule.mkLinearMap 𝔫.asIdeal.primeCompl L)
        (LocalizedModule.mkLinearMap 𝔫.asIdeal.primeCompl N) L.subtype
      let g₂R := IsLocalizedModule.map 𝔫.asIdeal.primeCompl
        (LocalizedModule.mkLinearMap 𝔫.asIdeal.primeCompl N)
        (LocalizedModule.mkLinearMap 𝔫.asIdeal.primeCompl (N ⧸ L)) L.mkQ
      let g₁ : LocalizedModule 𝔫.asIdeal.primeCompl L →ₗ[Rₙ]
          LocalizedModule 𝔫.asIdeal.primeCompl N :=
        g₁R.extendScalarsOfIsLocalization 𝔫.asIdeal.primeCompl Rₙ
      let g₂ : LocalizedModule 𝔫.asIdeal.primeCompl N →ₗ[Rₙ]
          LocalizedModule 𝔫.asIdeal.primeCompl (N ⧸ L) :=
        g₂R.extendScalarsOfIsLocalization 𝔫.asIdeal.primeCompl Rₙ
      have hg₁_inj : Function.Injective g₁ :=
        IsLocalizedModule.map_injective 𝔫.asIdeal.primeCompl
          (LocalizedModule.mkLinearMap 𝔫.asIdeal.primeCompl L)
          (LocalizedModule.mkLinearMap 𝔫.asIdeal.primeCompl N) L.subtype
          (Submodule.subtype_injective L)
      have hg₂_surj : Function.Surjective g₂ :=
        IsLocalizedModule.map_surjective 𝔫.asIdeal.primeCompl
          (LocalizedModule.mkLinearMap 𝔫.asIdeal.primeCompl N)
          (LocalizedModule.mkLinearMap 𝔫.asIdeal.primeCompl (N ⧸ L)) L.mkQ
          (Submodule.mkQ_surjective L)
      have hg_ex : Function.Exact g₁ g₂ :=
        IsLocalizedModule.map_exact 𝔫.asIdeal.primeCompl
          (LocalizedModule.mkLinearMap 𝔫.asIdeal.primeCompl L)
          (LocalizedModule.mkLinearMap 𝔫.asIdeal.primeCompl N)
          (LocalizedModule.mkLinearMap 𝔫.asIdeal.primeCompl (N ⧸ L))
          L.subtype L.mkQ (LinearMap.exact_subtype_mkQ L)
      exact Module.length_eq_add_of_exact g₁ g₂ hg₁_inj hg₂_surj hg_ex
    let 𝔪P : PrimeSpectrum R := ⟨𝔪, h𝔪_max.isPrime⟩
    have hL_bound : ∀ 𝔫 ∈ S,
        Module.length (Localization.AtPrime 𝔫.asIdeal) (LocalizedModule 𝔫.asIdeal.primeCompl L) ≤
          if 𝔫 = 𝔪P then 1 else 0 := fun 𝔫 h𝔫 ↦ by
      by_cases heq : 𝔫 = 𝔪P
      · simp only [heq, ↓reduceIte]
        have heqI : 𝔫.asIdeal = 𝔪 := congrArg PrimeSpectrum.asIdeal heq
        let Rₙ := Localization.AtPrime 𝔫.asIdeal
        let φ : Rₙ →ₗ[Rₙ] LocalizedModule 𝔫.asIdeal.primeCompl L :=
          LinearMap.toSpanSingleton Rₙ _ (LocalizedModule.mk v 1)
        have hφ_surj : Function.Surjective φ := by
          intro z
          induction z using LocalizedModule.induction_on with
          | _ x s =>
            obtain ⟨a, rfl⟩ := hf_surj x
            refine ⟨Localization.mk a s, ?_⟩
            change Localization.mk a s • LocalizedModule.mk v 1 =
              LocalizedModule.mk (a • v) s
            rw [LocalizedModule.mk_smul_mk, mul_one]
        have hmax_le : maximalIdeal Rₙ ≤ LinearMap.ker φ := by
          rw [← IsLocalization.AtPrime.map_eq_maximalIdeal 𝔫.asIdeal Rₙ, Ideal.map_le_iff_le_comap]
          intro r hr
          rw [Ideal.mem_comap, LinearMap.mem_ker]
          simp only [φ, LinearMap.toSpanSingleton_apply]
          rw [algebraMap_smul, LocalizedModule.smul'_mk, show r • v = 0 from hL_ann r (heqI ▸ hr) v,
            LocalizedModule.zero_mk]
        let ψ : (Rₙ ⧸ maximalIdeal Rₙ) →ₗ[Rₙ] LocalizedModule 𝔫.asIdeal.primeCompl L :=
          Submodule.liftQ (maximalIdeal Rₙ) φ hmax_le
        have hψ_surj : Function.Surjective ψ := fun z ↦ by
          obtain ⟨r, rfl⟩ := hφ_surj z
          exact ⟨Submodule.Quotient.mk r, rfl⟩
        have h1 : Module.length Rₙ (Rₙ ⧸ maximalIdeal Rₙ) = 1 := by
          rw [Module.length_eq_one_iff, isSimpleModule_iff]
          have _ : Nontrivial (Submodule Rₙ (Rₙ ⧸ maximalIdeal Rₙ)) :=
            ⟨⟨⊥, ⊤, fun h ↦ by
              have h1 := congrArg (Submodule.comap (Submodule.mkQ (maximalIdeal Rₙ))) h
              rw [Submodule.comap_bot, Submodule.ker_mkQ, Submodule.comap_top] at h1
              exact (IsLocalRing.maximalIdeal.isMaximal Rₙ).ne_top h1⟩⟩
          refine ⟨fun T ↦ ?_⟩
          have hle : maximalIdeal Rₙ ≤ T.comap (Submodule.mkQ (maximalIdeal Rₙ)) := fun r hr ↦ by
            change Submodule.Quotient.mk r ∈ T
            rw [(Submodule.Quotient.mk_eq_zero (maximalIdeal Rₙ)).mpr hr]
            exact T.zero_mem
          by_cases htop : T.comap (Submodule.mkQ (maximalIdeal Rₙ)) = ⊤
          · right
            exact Submodule.comap_injective_of_surjective
              (Submodule.mkQ_surjective (maximalIdeal Rₙ)) (by simp [htop])
          · left
            have heqM := (IsLocalRing.maximalIdeal.isMaximal Rₙ).eq_of_le htop hle
            exact Submodule.comap_injective_of_surjective
              (Submodule.mkQ_surjective (maximalIdeal Rₙ))
              (by rw [← heqM]; simp [Submodule.ker_mkQ])
        exact (Module.length_le_of_surjective ψ hψ_surj).trans h1.le
      · simp only [heq, ↓reduceIte]
        have hneI : 𝔫.asIdeal ≠ 𝔪 := fun h ↦ heq (PrimeSpectrum.ext h)
        have hnot_le : ¬ 𝔪 ≤ 𝔫.asIdeal := fun hle ↦
          hneI ((h𝔪_max.eq_of_le (hS 𝔫 h𝔫).ne_top hle).symm)
        obtain ⟨s, hs_m, hs_n⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
        have : Subsingleton (LocalizedModule 𝔫.asIdeal.primeCompl L) := ⟨fun x y ↦ by
          suffices h0 : ∀ z : LocalizedModule 𝔫.asIdeal.primeCompl L, z = 0 by rw [h0 x, h0 y]
          intro z
          induction z using LocalizedModule.induction_on with
          | _ w t =>
            rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
            refine ⟨⟨s, hs_n⟩, ?_⟩
            simp only [one_smul, smul_zero]
            exact hL_ann s hs_m w⟩
        exact (Module.length_eq_zero).le
    have hsum_L : (∑ 𝔫 ∈ S, Module.length (Localization.AtPrime 𝔫.asIdeal)
        (LocalizedModule 𝔫.asIdeal.primeCompl L)) ≤ 1 := by
      calc _ ≤ ∑ 𝔫 ∈ S, (if 𝔫 = 𝔪P then (1 : ℕ∞) else 0) :=
            Finset.sum_le_sum hL_bound
        _ ≤ 1 := by by_cases hmem : 𝔪P ∈ S <;> simp [hmem]
    calc ∑ 𝔫 ∈ S, Module.length (Localization.AtPrime 𝔫.asIdeal)
            (LocalizedModule 𝔫.asIdeal.primeCompl N)
        = (∑ 𝔫 ∈ S, Module.length (Localization.AtPrime 𝔫.asIdeal)
            (LocalizedModule 𝔫.asIdeal.primeCompl L)) +
          (∑ 𝔫 ∈ S, Module.length (Localization.AtPrime 𝔫.asIdeal)
            (LocalizedModule 𝔫.asIdeal.primeCompl (N ⧸ L))) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun 𝔫 _ ↦ hsplit 𝔫
      _ ≤ 1 + (k : ℕ∞) := add_le_add hsum_L (ih (N ⧸ L) hQ_len)
      _ = ((k + 1 : ℕ) : ℕ∞) := by push_cast; ring

end DeltaInvariant

/-! ### 2. Localization, Integral Closure, and Ideal Power Division Helpers -/

section LocalizationHelpers

/-- For a prime ideal `p` of a domain `D`, `p.primeCompl ≤ nonZeroDivisors D`. -/
theorem primeCompl_le_nonZeroDivisors {D : Type u} [CommRing D] [IsDomain D]
    (p : Ideal D) [p.IsPrime] : p.primeCompl ≤ nonZeroDivisors D :=
  fun _ hs ↦ mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hs (h0 ▸ p.zero_mem)

/-- Every domain `D` inside its fraction field `K` equals the intersection of its localizations at
all maximal ideals `M` of `D`. -/
theorem mem_of_forall_maximal_mem_localization {D : Type u} {K : Type v}
    [CommRing D] [Field K] [Algebra D K]
    {x : K} (hx : ∀ (M : Ideal D) [M.IsMaximal],
      ∃ s ∈ M.primeCompl, ∃ a : D, algebraMap D K s * x = algebraMap D K a) :
    ∃ a : D, algebraMap D K a = x := by
  let I : Ideal D :=
    { carrier := { s : D | ∃ a : D, algebraMap D K s * x = algebraMap D K a }
      add_mem' := fun {s₁ s₂} ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ ↦
        ⟨a₁ + a₂, by rw [map_add, add_mul, h₁, h₂, map_add]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun r {s} ⟨a, h⟩ ↦
        ⟨r * a, by
          change algebraMap D K (r * s) * x = algebraMap D K (r * a)
          rw [map_mul, mul_assoc, h, ← map_mul]⟩ }
  have htop : I = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hne
    obtain ⟨s, hs, a, hsa⟩ := hx M
    exact hs (hIM ⟨a, hsa⟩)
  obtain ⟨a, ha⟩ := (Ideal.eq_top_iff_one I).mp htop
  exact ⟨a, by simpa using ha.symm⟩

/-- If `W ⊆ K` is a subring containing `algebraMap A K a` for all `a ∈ A` and containing `v / u`,
then `c / u ^ d ∈ W` for every `c ∈ Ideal.span {u, v} ^ d`. -/
theorem div_pow_mem_of_mem_span_pair_pow {A : Type u} {K : Type v}
    [CommRing A] [Field K] [Algebra A K]
    (W : Subring K) (hA : ∀ a : A, algebraMap A K a ∈ W)
    {u v : A} (hu0 : algebraMap A K u ≠ 0) (hr : algebraMap A K v / algebraMap A K u ∈ W)
    {d : ℕ} {c : A} (hc : c ∈ Ideal.span ({u, v} : Set A) ^ d) :
    algebraMap A K c / algebraMap A K u ^ d ∈ W := by
  have hgen : ∀ n : ℕ, Ideal.span ({u, v} : Set A) ^ n =
      Ideal.span { w : A | ∃ i ≤ n, w = u ^ (n - i) * v ^ i } := by
    intro n
    induction n with
    | zero =>
      ext z; simp only [pow_zero, Ideal.one_eq_top, Submodule.mem_top, true_iff]
      have h1 : (1 : A) ∈ ({ w : A | ∃ i ≤ 0, w = u ^ (0 - i) * v ^ i } : Set A) :=
        ⟨0, le_rfl, by simp⟩
      exact (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span h1) isUnit_one) ▸ Submodule.mem_top
    | succ m ih =>
      rw [pow_succ, ih]
      apply le_antisymm
      · rw [Ideal.mul_le]
        intro w₁ hw₁ w₂ hw₂
        refine Submodule.span_induction (p := fun w₁ _ ↦ w₁ * w₂ ∈ _) ?_ ?_ ?_ ?_ hw₁
        · rintro _ ⟨i, him, rfl⟩
          refine Submodule.span_induction (p := fun w₂ _ ↦ (u ^ (m - i) * v ^ i) * w₂ ∈ _)
            ?_ ?_ ?_ ?_ hw₂
          · rintro w₂ (rfl | rfl)
            · refine Ideal.subset_span ⟨i, Nat.le_succ_of_le him, ?_⟩
              rw [Nat.succ_sub him, pow_succ]; ring
            · refine Ideal.subset_span ⟨i + 1, Nat.succ_le_succ him, ?_⟩
              rw [Nat.succ_sub_succ, pow_succ]; ring
          · simp
          · intro _ _ _ _ h1 h2; rw [mul_add]; exact Ideal.add_mem _ h1 h2
          · intro s _ _ h1; rw [smul_eq_mul, ← mul_assoc, mul_comm _ s, mul_assoc]
            exact Ideal.mul_mem_left _ _ h1
        · simp
        · intro _ _ _ _ h1 h2; rw [add_mul]; exact Ideal.add_mem _ h1 h2
        · intro s _ _ h1; rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ h1
      · rw [Ideal.span_le]
        rintro _ ⟨i, him, rfl⟩
        by_cases hi : i = 0
        · subst hi
          rw [Nat.sub_zero, pow_zero, mul_one, pow_succ]
          exact Ideal.mul_mem_mul (Ideal.subset_span ⟨0, Nat.zero_le m, by simp⟩)
            (Ideal.subset_span (by simp))
        · have hi1 : i - 1 ≤ m := by omega
          have hexp1 : m + 1 - i = m - (i - 1) := by omega
          have hexp2 : i = (i - 1) + 1 := by omega
          rw [hexp1, hexp2, pow_succ, ← mul_assoc]
          exact Ideal.mul_mem_mul (Ideal.subset_span ⟨i - 1, hi1, rfl⟩)
            (Ideal.subset_span (by simp))
  rw [hgen d] at hc
  refine Submodule.span_induction
    (p := fun c _ ↦ algebraMap A K c / algebraMap A K u ^ d ∈ W) ?_ ?_ ?_ ?_ hc
  · rintro _ ⟨i, hid, rfl⟩
    have heq : algebraMap A K (u ^ (d - i) * v ^ i) / algebraMap A K u ^ d =
        (algebraMap A K v / algebraMap A K u) ^ i := by
      rw [map_mul, map_pow, map_pow, div_pow]
      have hpow : algebraMap A K u ^ d = algebraMap A K u ^ (d - i) * algebraMap A K u ^ i := by
        rw [← pow_add, Nat.sub_add_cancel hid]
      rw [hpow, mul_div_mul_left _ _ (pow_ne_zero _ hu0)]
    rw [heq]
    exact pow_mem hr i
  · simp [zero_mem]
  · intro c₁ c₂ _ _ h1 h2; rw [map_add, add_div]; exact add_mem h1 h2
  · intro s c _ hc'
    rw [smul_eq_mul, map_mul, mul_div_assoc]
    exact mul_mem (hA s) hc'

/-- For any domain `D` with fraction field `K` and prime `𝔫 : Ideal D`, the integral closure of
the localization `D_𝔫` in `K` equals the localization of `integralClosure D K` at `𝔫.primeCompl`. -/
theorem integralClosure_localization_eq {D : Type u} {K : Type v}
    [CommRing D] [IsDomain D] [Field K] [Algebra D K] [IsFractionRing D K]
    (𝔫 : Ideal D) [𝔫.IsPrime] :
    let Dn : Subalgebra D K :=
      Localization.subalgebra.ofField K 𝔫.primeCompl (primeCompl_le_nonZeroDivisors 𝔫)
    ∀ x : K, x ∈ integralClosure Dn K ↔
      ∃ s ∈ 𝔫.primeCompl, algebraMap D K s * x ∈ integralClosure D K := by
  classical
  intro Dn x
  constructor
  · rintro ⟨q, hq_monic, hq_eval⟩
    have hcoeff : ∀ i ∈ q.support,
        ∃ s ∈ 𝔫.primeCompl, ∃ r : D, algebraMap D K s * (q.coeff i : K) = algebraMap D K r := by
      intro i _
      obtain ⟨r, s, hs, hsr⟩ := (q.coeff i).2
      have hs0 : algebraMap D K s ≠ 0 := fun h0 ↦ hs (by
        have h : s = 0 := IsFractionRing.injective D K (h0.trans (map_zero _).symm)
        rw [h]; exact 𝔫.zero_mem)
      refine ⟨s, hs, r, ?_⟩
      rw [hsr, mul_comm (algebraMap D K r), ← mul_assoc, mul_inv_cancel₀ hs0, one_mul]
    choose s hs r hr using fun i : q.support ↦ hcoeff i.1 i.2
    let S : D := ∏ i : q.support, s i
    have hS : S ∈ 𝔫.primeCompl := Submonoid.prod_mem 𝔫.primeCompl fun i _ ↦ hs i
    have hS_mul : ∀ i : ℕ, ∃ a : D, algebraMap D K S * (q.coeff i : K) = algebraMap D K a := by
      intro i
      by_cases hi : i ∈ q.support
      · let j : q.support := ⟨i, hi⟩
        have hfac : S = (∏ k ∈ Finset.univ.erase j, s k) * s j := by
          rw [mul_comm, Finset.mul_prod_erase Finset.univ s (Finset.mem_univ j)]
        refine ⟨(∏ k ∈ Finset.univ.erase j, s k) * r j, ?_⟩
        rw [hfac, map_mul, map_mul, mul_assoc, hr j]
      · refine ⟨0, ?_⟩
        have h0 : q.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
        simp [h0]
    choose a ha using hS_mul
    let d := q.natDegree
    let Q : Polynomial D :=
      Polynomial.X ^ d + ∑ i ∈ Finset.range d, Polynomial.C (S ^ (d - 1 - i) * a i) *
        Polynomial.X ^ i
    have hQ_monic : Q.Monic := by
      have hdeg : (∑ i ∈ Finset.range d,
          Polynomial.C (S ^ (d - 1 - i) * a i) * Polynomial.X ^ i).degree <
          (Polynomial.X ^ d : Polynomial D).degree := by
        rw [Polynomial.degree_X_pow]
        refine (Polynomial.degree_sum_le _ _).trans_lt ?_
        refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun i hi ↦ ?_
        refine (Polynomial.degree_C_mul_X_pow_le i _).trans_lt ?_
        exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi)
      exact (Polynomial.monic_X_pow d).add_of_left hdeg
    have hQ_eval : Polynomial.eval₂ (algebraMap D K) (algebraMap D K S * x) Q = 0 := by
      rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow]
      change (algebraMap D K S * x) ^ d +
        Polynomial.eval₂RingHom (algebraMap D K) (algebraMap D K S * x)
          (∑ i ∈ Finset.range d, Polynomial.C (S ^ (d - 1 - i) * a i) * Polynomial.X ^ i) = 0
      rw [map_sum]
      simp only [Polynomial.coe_eval₂RingHom]
      have hterm : ∀ i ∈ Finset.range d,
          Polynomial.eval₂ (algebraMap D K) (algebraMap D K S * x)
            (Polynomial.C (S ^ (d - 1 - i) * a i) * Polynomial.X ^ i) =
            algebraMap D K S ^ d * ((q.coeff i : K) * x ^ i) := by
        intro i hi
        have hid : i < d := Finset.mem_range.mp hi
        rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, map_pow,
          mul_pow, ← ha i]
        have hexp : d - 1 - i + 1 + i = d := by omega
        calc (algebraMap D K S ^ (d - 1 - i) * (algebraMap D K S * (q.coeff i : K))) *
              (algebraMap D K S ^ i * x ^ i)
            = (algebraMap D K S ^ (d - 1 - i) * algebraMap D K S ^ 1 * algebraMap D K S ^ i) *
                ((q.coeff i : K) * x ^ i) := by ring
          _ = algebraMap D K S ^ (d - 1 - i + 1 + i) * ((q.coeff i : K) * x ^ i) := by
              rw [← pow_add, ← pow_add]
          _ = algebraMap D K S ^ d * ((q.coeff i : K) * x ^ i) := by rw [hexp]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_pow, ← mul_add]
      have hsum_q : (q.eval₂ (algebraMap Dn K) x) = 0 := hq_eval
      rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hq_monic.coeff_natDegree,
        map_one, one_mul, add_comm] at hsum_q
      change algebraMap D K S ^ d * (x ^ q.natDegree +
        ∑ i ∈ Finset.range q.natDegree, algebraMap Dn K (q.coeff i) * x ^ i) = 0
      rw [hsum_q, mul_zero]
    exact ⟨S, hS, Q, hQ_monic, hQ_eval⟩
  · rintro ⟨s, hs, hsx⟩
    have hsx_Dn : _root_.IsIntegral Dn (algebraMap D K s * x) := by
      obtain ⟨p, hp, hpe⟩ := hsx
      refine ⟨p.map (algebraMap D Dn), hp.map _, ?_⟩
      rw [Polynomial.eval₂_map]; exact hpe
    have hs0 : algebraMap D K s ≠ 0 := fun h0 ↦ hs (by
      have h : s = 0 := IsFractionRing.injective D K (h0.trans (map_zero _).symm)
      rw [h]; exact 𝔫.zero_mem)
    have hinv_mem : (algebraMap D K s)⁻¹ ∈ Dn := ⟨1, s, hs, by simp⟩
    have hinv_int : _root_.IsIntegral Dn (algebraMap D K s)⁻¹ :=
      isIntegral_algebraMap (x := (⟨(algebraMap D K s)⁻¹, hinv_mem⟩ : Dn))
    have hprod := hinv_int.mul hsx_Dn
    rwa [← mul_assoc, inv_mul_cancel₀ hs0, one_mul] at hprod

/-- For any intermediate ring `A ≤ R' ≤ integralClosure A K`, the integral closure of `R'` in `K`
has the same carrier as `integralClosure A K`. -/
theorem integralClosure_subalgebra_eq_of_le_integralClosure
    {A : Type u} {K : Type v} [CommRing A] [Field K] [Algebra A K]
    (R' : Subalgebra A K) (hR'_le : R' ≤ integralClosure A K) :
    (integralClosure R' K : Set K) = (integralClosure A K : Set K) := by
  ext x
  simp only [SetLike.mem_coe, mem_integralClosure_iff]
  constructor
  · intro hx
    have _ : Algebra.IsIntegral A R' := ⟨fun r ↦
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom A R' K) Subtype.val_injective).mp
        (hR'_le r.2)⟩
    exact isIntegral_trans (R := A) x hx
  · rintro ⟨p, hp, hpe⟩
    refine ⟨p.map (algebraMap A R'), hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]; exact hpe

/-- Exact length comparison between `LocalizedModule 𝔫.primeCompl (integralClosure D K ⧸ D)` and
`deltaInvariant (Localization.AtPrime 𝔫)` for any domain `D` with fraction field `K`. -/
theorem length_localizedModule_quot_eq_deltaInvariant
    {D : Type u} {K : Type v} [CommRing D] [IsDomain D] [Field K] [Algebra D K]
    [IsFractionRing D K] (𝔫 : Ideal D) [𝔫.IsPrime] :
    (Module.length (Localization.AtPrime 𝔫)
      (LocalizedModule 𝔫.primeCompl
        (integralClosure D K ⧸
          LinearMap.range (Algebra.linearMap D (integralClosure D K))))).toNat =
      deltaInvariant (Localization.AtPrime 𝔫) := by
  let L := Localization.AtPrime 𝔫
  have hunit : ∀ s : 𝔫.primeCompl, IsUnit (algebraMap D K s.1) := fun s ↦
    isUnit_iff_ne_zero.mpr fun h0 ↦ s.2 (by
      have h : s.1 = 0 := IsFractionRing.injective D K (h0.trans (map_zero _).symm)
      rw [h]; exact 𝔫.zero_mem)
  let _ : Algebra L K := (IsLocalization.lift (M := 𝔫.primeCompl) hunit).toAlgebra
  have h_alg : ∀ d : D, algebraMap L K (algebraMap D L d) = algebraMap D K d :=
    fun d ↦ IsLocalization.lift_eq hunit d
  have _ : IsScalarTower D L K :=
    ⟨fun d l k ↦ by
      simp only [Algebra.smul_def]
      change algebraMap L K (algebraMap D L d * l) * k = algebraMap D K d * (algebraMap L K l * k)
      rw [map_mul, h_alg, mul_assoc]⟩
  have hL_inj : Function.Injective (algebraMap L K) := by
    rw [injective_iff_map_eq_zero]
    intro l hl
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj 𝔫.primeCompl l
    dsimp only at hrs
    have hr0 : algebraMap D K r = 0 := by
      rw [← h_alg, ← hrs, map_mul, hl, zero_mul]
    have hr : r = 0 := IsFractionRing.injective D K (hr0.trans (map_zero _).symm)
    rw [hr, map_zero] at hrs
    exact (IsLocalization.map_units L s).mul_left_eq_zero.mp hrs
  have _ : IsDomain L := Function.Injective.isDomain (algebraMap L K) hL_inj
  have _ : IsFractionRing L K :=
    { map_units := fun x ↦ isUnit_iff_ne_zero.mpr fun h0 ↦
        nonZeroDivisors.ne_zero x.2 (hL_inj (h0.trans (map_zero _).symm))
      surj := fun z ↦ by
        obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (nonZeroDivisors D) z
        dsimp only at hrs
        have hs' : algebraMap D L s.1 ∈ nonZeroDivisors L := mem_nonZeroDivisors_of_ne_zero
          fun h0 ↦ nonZeroDivisors.ne_zero s.2 (IsFractionRing.injective D K (by
            rw [← h_alg, h0, map_zero, map_zero]))
        refine ⟨(algebraMap D L r, ⟨algebraMap D L s.1, hs'⟩), ?_⟩
        change z * algebraMap L K (algebraMap D L s.1) = algebraMap L K (algebraMap D L r)
        rw [h_alg, h_alg]; exact hrs
      exists_of_eq := fun h ↦ ⟨1, by simp [hL_inj h]⟩ }
  rw [deltaInvariant_eq_of_isFractionRing L K]
  have hIC : ∀ x : K, x ∈ integralClosure L K ↔
      ∃ s ∈ 𝔫.primeCompl, algebraMap D K s * x ∈ integralClosure D K := by
    let B : Subalgebra D K :=
      Localization.subalgebra.ofField K 𝔫.primeCompl (primeCompl_le_nonZeroDivisors 𝔫)
    let eLoc : L ≃ₐ[D] B := IsLocalization.algEquiv 𝔫.primeCompl L B
    have heLoc_val : ∀ l : L, (eLoc l : K) = algebraMap L K l := fun l ↦ by
      obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj 𝔫.primeCompl l
      dsimp only at hrs
      have hs0 : algebraMap D K s.1 ≠ 0 := (hunit s).ne_zero
      apply mul_right_cancel₀ hs0
      have h1 : (eLoc l : K) * algebraMap D K s.1 = algebraMap D K r := by
        have hmul := congrArg (fun u : L ↦ (eLoc u : K)) hrs
        rw [map_mul, Subalgebra.coe_mul, eLoc.commutes, eLoc.commutes] at hmul
        exact hmul
      have h2 : algebraMap L K l * algebraMap D K s.1 = algebraMap D K r := by
        rw [← h_alg s.1, ← map_mul, hrs, h_alg]
      exact h1.trans h2.symm
    intro x
    rw [← integralClosure_localization_eq (D := D) (K := K) 𝔫 x]
    simp only [mem_integralClosure_iff]
    constructor
    · rintro ⟨p, hp, hpe⟩
      refine ⟨p.map eLoc.toRingHom, hp.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : (algebraMap B K).comp eLoc.toRingHom = algebraMap L K :=
        RingHom.ext heLoc_val
      rw [hcomp]; exact hpe
    · rintro ⟨p, hp, hpe⟩
      refine ⟨p.map eLoc.symm.toRingHom, hp.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : (algebraMap L K).comp eLoc.symm.toRingHom = algebraMap B K :=
        RingHom.ext fun b ↦ (heLoc_val (eLoc.symm b)).symm.trans (congrArg Subtype.val
          (eLoc.apply_symm_apply b))
      rw [hcomp]; exact hpe
  let R₁ := LinearMap.range (Algebra.linearMap D (integralClosure D K))
  let R₂ := LinearMap.range (Algebra.linearMap L (integralClosure L K))
  let Q₁ := integralClosure D K ⧸ R₁
  let Q₂ := integralClosure L K ⧸ R₂
  let f : Q₁ →ₗ[D] Q₂ :=
    Submodule.liftQ R₁
      { toFun := fun x ↦ Submodule.Quotient.mk (p := R₂)
          ⟨x.1, (hIC x.1).mpr ⟨1, 𝔫.primeCompl.one_mem, by simp [x.2]⟩⟩
        map_add' := fun _ _ ↦ by rw [← Submodule.Quotient.mk_add R₂]; rfl
        map_smul' := fun r x ↦ by
          simp only [RingHom.id_apply]
          rw [← algebraMap_smul L r (Submodule.Quotient.mk (p := R₂) _),
            ← Submodule.Quotient.mk_smul]
          congr 1; apply Subtype.ext
          simp only [Algebra.smul_def]
          change algebraMap D K r * x.1 = algebraMap L K (algebraMap D L r) * x.1
          rw [h_alg] }
      (by
        rintro _ ⟨r, rfl⟩
        change Submodule.Quotient.mk (p := R₂) _ = 0
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨algebraMap D L r, Subtype.ext ?_⟩
        change algebraMap L K (algebraMap D L r) = algebraMap D K r
        exact h_alg r)
  have hisLoc : IsLocalizedModule 𝔫.primeCompl f := by
    refine ⟨?_, ?_, ?_⟩
    · intro s
      rw [Module.End.isUnit_iff]
      have hu : IsUnit (algebraMap D L s.1) := IsLocalization.map_units L s
      refine ⟨fun x y h ↦ ?_, fun y ↦ ?_⟩
      · have h1 : algebraMap D L s.1 • x = algebraMap D L s.1 • y := by
          rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply,
            ← algebraMap_smul L s.1, ← algebraMap_smul L s.1] at h
          exact h
        have h2 := congrArg (fun z : Q₂ ↦ ((hu.unit⁻¹ : Lˣ) : L) • z) h1
        rw [← mul_smul, ← mul_smul, IsUnit.val_inv_mul, one_smul, one_smul] at h2
        exact h2
      · refine ⟨((hu.unit⁻¹ : Lˣ) : L) • y, ?_⟩
        rw [Module.algebraMap_end_apply, ← algebraMap_smul L s.1, ← mul_smul,
          IsUnit.mul_val_inv, one_smul]
    · intro y
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      obtain ⟨s, hs, hsx⟩ := (hIC x.1).mp x.2
      refine ⟨(Submodule.Quotient.mk (p := R₁)
        (⟨algebraMap D K s * x.1, hsx⟩ : integralClosure D K), ⟨s, hs⟩), ?_⟩
      dsimp only
      rw [Submonoid.smul_def, ← algebraMap_smul L s, ← Submodule.Quotient.mk_smul]
      congr 1; apply Subtype.ext
      change algebraMap L K (algebraMap D L s) * x.1 = algebraMap D K s * x.1
      rw [h_alg]
    · intro x₁ x₂ h
      obtain ⟨a₁, rfl⟩ := Submodule.Quotient.mk_surjective _ x₁
      obtain ⟨a₂, rfl⟩ := Submodule.Quotient.mk_surjective _ x₂
      have hsub : Submodule.Quotient.mk (p := R₂)
          (⟨a₁.1 - a₂.1, sub_mem ((hIC a₁.1).mpr ⟨1, 𝔫.primeCompl.one_mem, by simp [a₁.2]⟩)
            ((hIC a₂.1).mpr ⟨1, 𝔫.primeCompl.one_mem, by simp [a₂.2]⟩)⟩ :
              integralClosure L K) = 0 := by
        change f (Submodule.Quotient.mk a₁) - f (Submodule.Quotient.mk a₂) = 0
        exact sub_eq_zero.mpr h
      rw [Submodule.Quotient.mk_eq_zero] at hsub
      obtain ⟨l, hl⟩ := hsub
      obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj 𝔫.primeCompl l
      dsimp only at hrs
      refine ⟨s, ?_⟩
      rw [← sub_eq_zero, ← smul_sub, ← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_eq_zero]
      refine ⟨r, Subtype.ext ?_⟩
      change algebraMap D K r = (s • (a₁ - a₂) : integralClosure D K).1
      rw [Submonoid.smul_def, Subalgebra.coe_smul, Algebra.smul_def]
      have hla : algebraMap L K l = a₁.1 - a₂.1 := congrArg Subtype.val hl
      change algebraMap D K r = algebraMap D K s.1 * (a₁.1 - a₂.1)
      rw [← hla, ← h_alg r, ← hrs, map_mul, h_alg, mul_comm]
  let eModD : LocalizedModule 𝔫.primeCompl Q₁ ≃ₗ[D] Q₂ :=
    IsLocalizedModule.iso 𝔫.primeCompl f
  let eModLoc : LocalizedModule 𝔫.primeCompl Q₁ ≃ₗ[L] Q₂ :=
    { eModD with
      map_smul' := fun c x ↦ by
        obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj 𝔫.primeCompl c
        dsimp only at hrs
        have hs : IsUnit (algebraMap D L s.1) := IsLocalization.map_units L s
        apply (IsUnit.smul_left_cancel hs).mp
        simp only [RingHom.id_apply]
        change algebraMap D L s.1 • eModD (c • x) = algebraMap D L s.1 • (c • eModD x)
        rw [← mul_smul, mul_comm _ c, hrs, algebraMap_smul, algebraMap_smul, ← map_smul, ← map_smul]
        congr 1
        rw [← algebraMap_smul L s.1, ← algebraMap_smul L r, ← smul_assoc, smul_eq_mul,
          mul_comm, hrs] }
  rw [eModLoc.length_eq]

/-- Localization of `B ⧸ ker φ` at a prime `Q ≥ ker φ` is isomorphic to the localization subalgebra
of `φ.range ⊆ K` at `Q.map φ.rangeRestrict`. -/
theorem localization_quotient_equiv_subalgebra {B K : Type u} [CommRing B] [Field K]
    (φ : B →+* K) [IsFractionRing φ.range K] (Q : Ideal B) [Q.IsPrime] (hker : RingHom.ker φ ≤ Q) :
    let q : Ideal φ.range := Q.map φ.rangeRestrict
    have _ : q.IsPrime := Ideal.map_isPrime_of_surjective φ.rangeRestrict_surjective
      (fun _ hb ↦ hker (RingHom.mem_ker.mpr (congrArg Subtype.val hb)))
    let Aq : Subalgebra φ.range K :=
      Localization.subalgebra.ofField K q.primeCompl (primeCompl_le_nonZeroDivisors q)
    Nonempty ((Localization.AtPrime Q ⧸
      (RingHom.ker φ).map (algebraMap B (Localization.AtPrime Q))) ≃+* Aq) := by
  intro q hq Aq
  have _ : q.IsPrime := hq
  have hsurj : Function.Surjective φ.rangeRestrict := φ.rangeRestrict_surjective
  have hcomap : q.comap φ.rangeRestrict = Q := by
    ext b
    simp only [q, Ideal.mem_comap, Ideal.mem_map_iff_of_surjective _ hsurj]
    constructor
    · rintro ⟨b', hb', heq⟩
      have hdiff : b - b' ∈ RingHom.ker φ := by
        rw [RingHom.mem_ker, map_sub, sub_eq_zero]
        exact (congrArg Subtype.val heq).symm
      have : b = (b - b') + b' := by ring
      rw [this]
      exact Q.add_mem (hker hdiff) hb'
    · intro hb
      exact ⟨b, hb, rfl⟩
  let f : B →+* Aq := (algebraMap φ.range Aq).comp φ.rangeRestrict
  have hf_unit : ∀ s : Q.primeCompl, IsUnit (f s.1) := fun s ↦ by
    have hs : φ.rangeRestrict s.1 ∈ q.primeCompl := fun hm ↦ s.2 (hcomap.le hm)
    exact IsLocalization.map_units Aq ⟨φ.rangeRestrict s.1, hs⟩
  let g : Localization.AtPrime Q →+* Aq := IsLocalization.lift hf_unit
  have hg_surj : Function.Surjective g := by
    intro y
    obtain ⟨r, s, hs, hsr⟩ := y.2
    obtain ⟨b, hb⟩ := hsurj r
    obtain ⟨t, ht⟩ := hsurj s
    have htQ : t ∈ Q.primeCompl := fun hm ↦ hs (ht ▸ Ideal.mem_map_of_mem _ hm)
    have ht0 : (φ t : K) ≠ 0 := fun h0 ↦ hs (by
      have h : s = 0 := Subtype.ext (by rw [← ht]; exact h0); rw [h]; exact q.zero_mem)
    refine ⟨IsLocalization.mk' (Localization.AtPrime Q) b ⟨t, htQ⟩, ?_⟩
    have hts : IsUnit (f t) := hf_unit ⟨t, htQ⟩
    apply hts.mul_right_cancel
    have hmul : IsLocalization.mk' (Localization.AtPrime Q) b ⟨t, htQ⟩ *
        algebraMap B (Localization.AtPrime Q) t = algebraMap B (Localization.AtPrime Q) b := by
      rw [mul_comm]; exact IsLocalization.mk'_spec' _ b ⟨t, htQ⟩
    have hgt : g (algebraMap B (Localization.AtPrime Q) t) = f t := IsLocalization.lift_eq hf_unit t
    have hgb : g (algebraMap B (Localization.AtPrime Q) b) = f b := IsLocalization.lift_eq hf_unit b
    calc g (IsLocalization.mk' (Localization.AtPrime Q) b ⟨t, htQ⟩) * f t
        = g (IsLocalization.mk' (Localization.AtPrime Q) b ⟨t, htQ⟩ *
            algebraMap B (Localization.AtPrime Q) t) := by rw [← hgt, map_mul]
      _ = f b := by rw [hmul, hgb]
      _ = y * f t := Subtype.ext (by
          change (φ b : K) = y.1 * (φ t : K)
          rw [hsr]
          have hrb : (r : K) = φ b := congrArg Subtype.val hb.symm
          have hst : (s : K) = φ t := congrArg Subtype.val ht.symm
          change (φ b : K) = ((r : K) * (s : K)⁻¹) * (φ t : K)
          rw [hrb, hst, mul_assoc, inv_mul_cancel₀ ht0, mul_one])
  have hg_ker : RingHom.ker g = (RingHom.ker φ).map (algebraMap B (Localization.AtPrime Q)) := by
    apply le_antisymm
    · intro z hz
      obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.mk'_surjective Q.primeCompl z
      subst hbs
      rw [RingHom.mem_ker] at hz
      have hb0 : f b = 0 := by
        have hmul : g (IsLocalization.mk' (Localization.AtPrime Q) b s *
            algebraMap B (Localization.AtPrime Q) s.1) = 0 := by
          rw [map_mul, hz, zero_mul]
        rw [mul_comm, IsLocalization.mk'_spec', IsLocalization.lift_eq] at hmul
        exact hmul
      have hbker : b ∈ RingHom.ker φ := by
        rw [RingHom.mem_ker]
        exact congrArg Subtype.val hb0
      have hmk : IsLocalization.mk' (Localization.AtPrime Q) b s =
          IsLocalization.mk' (Localization.AtPrime Q) 1 s *
            algebraMap B (Localization.AtPrime Q) b := by
        rw [mul_comm, ← IsLocalization.mk'_eq_mul_mk'_one]
      change IsLocalization.mk' (Localization.AtPrime Q) b s ∈ _
      rw [hmk]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hbker)
    · rw [Ideal.map_le_iff_le_comap]
      intro b hb
      rw [Ideal.mem_comap, RingHom.mem_ker, IsLocalization.lift_eq]
      exact Subtype.ext hb
  exact ⟨(Ideal.quotEquivOfEq hg_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hg_surj)⟩

end LocalizationHelpers

/-! ### 3. Affine Blowup Strict Transforms and Regular-Curve Stability -/

section AffineBlowupStrictTransform

/-- A regular parameter `a ∈ 𝔪 \ 𝔪²` cannot lie in a singular height-1 prime `p`. -/
theorem notMem_singular_prime_of_notMem_sq {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R = 2) {a : R} (ham : a ∈ maximalIdeal R) (ha2 : a ∉ maximalIdeal R ^ 2)
    (p : Ideal R) [p.IsPrime] (hp_dim : ringKrullDim (R ⧸ p) = 1)
    (hp_sing : ¬ IsRegularLocalRing (R ⧸ p)) : a ∉ p := by
  intro hap
  have ha_prime : (Ideal.span {a}).IsPrime :=
    IsRegularLocalRing.span_singleton_isPrime_of_notMem_sq ham ha2
  have hle : Ideal.span {a} ≤ p := (Ideal.span_singleton_le_iff_mem p).mpr hap
  have hp_ne_max : p ≠ maximalIdeal R := fun hmax ↦ by
    rw [hmax] at hp_dim
    have : ringKrullDim (R ⧸ maximalIdeal R) = 0 :=
      ringKrullDim_eq_zero_of_isField
        ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp
          (IsLocalRing.maximalIdeal.isMaximal R))
    rw [this] at hp_dim; exact absurd hp_dim (by decide)
  have hEq : p = Ideal.span {a} := by
    by_contra hne
    have hlt1 : (⊥ : Ideal R) < Ideal.span {a} := bot_lt_iff_ne_bot.mpr fun h0 ↦
      ha2 (by rw [Ideal.span_singleton_eq_bot.mp h0]; exact zero_mem _)
    have hlt2 : Ideal.span {a} < p := lt_of_le_of_ne hle (fun h ↦ hne h.symm)
    have hlt3 : p < maximalIdeal R :=
      lt_of_le_of_ne (IsLocalRing.le_maximalIdeal (‹p.IsPrime›).ne_top) hp_ne_max
    let ser : LTSeries (PrimeSpectrum R) :=
      { length := 3
        toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨Ideal.span {a}, ha_prime⟩, ⟨p, inferInstance⟩,
          ⟨maximalIdeal R, (IsLocalRing.maximalIdeal.isMaximal R).isPrime⟩]
        step := fun i ↦ by fin_cases i <;> assumption }
    have h3 : (3 : WithBot ℕ∞) ≤ ringKrullDim R := by
      rw [ringKrullDim, Order.krullDim_eq_iSup_length]
      exact WithBot.coe_le_coe.mpr
        (le_iSup (fun s : LTSeries (PrimeSpectrum R) ↦ (s.length : ℕ∞)) ser)
    rw [hdim] at h3; exact absurd h3 (by decide)
  exact hp_sing (hEq ▸ IsRegularLocalRing.quotient_span_singleton ham ha2)

/-- The canonical ring homomorphism from the affine blowup chart
`B = (maximalIdeal R).affineBlowup a (Localization.Away a)` to `FractionRing (R ⧸ p)` when
`a ∉ p`. -/
noncomputable def affineBlowupToFractionRing {R : Type u} [CommRing R] [IsLocalRing R]
    (p : Ideal R) [p.IsPrime] {a : R} (hap : a ∉ p) :
    (maximalIdeal R).affineBlowup a (Localization.Away a) →+* FractionRing (R ⧸ p) :=
  let lift : Localization.Away a →+* FractionRing (R ⧸ p) :=
    IsLocalization.Away.lift a (g := (algebraMap (R ⧸ p) (FractionRing (R ⧸ p))).comp
      (Ideal.Quotient.mk p))
      (isUnit_iff_ne_zero.mpr fun h0 ↦ hap (Ideal.Quotient.eq_zero_iff_mem.mp
        (IsFractionRing.injective (R ⧸ p) (FractionRing (R ⧸ p))
          (h0.trans (map_zero _).symm))))
  lift.comp ((maximalIdeal R).affineBlowup a (Localization.Away a)).val.toRingHom

/-- The strict transform prime of `p` on the affine blowup chart
`B = (maximalIdeal R).affineBlowup a (Localization.Away a)` when `a ∉ p`. -/
noncomputable def affineBlowupStrictTransformPrime {R : Type u} [CommRing R] [IsLocalRing R]
    (p : Ideal R) [p.IsPrime] {a : R} (hap : a ∉ p) :
    Ideal ((maximalIdeal R).affineBlowup a (Localization.Away a)) :=
  RingHom.ker (affineBlowupToFractionRing p hap)

instance affineBlowupStrictTransformPrime_isPrime {R : Type u} [CommRing R] [IsLocalRing R]
    (p : Ideal R) [p.IsPrime] {a : R} (hap : a ∉ p) :
    (affineBlowupStrictTransformPrime p hap).IsPrime :=
  RingHom.ker_isPrime _

/-- `affineBlowupToFractionRing` maps `algebraMap R B r` to `algebraMap (R ⧸ p) K (mk p r)`. -/
@[simp]
theorem affineBlowupToFractionRing_algebraMap {R : Type u} [CommRing R] [IsLocalRing R]
    (p : Ideal R) [p.IsPrime] {a : R} (hap : a ∉ p) (r : R) :
    affineBlowupToFractionRing p hap
      (algebraMap R ((maximalIdeal R).affineBlowup a (Localization.Away a)) r) =
      algebraMap (R ⧸ p) (FractionRing (R ⧸ p)) (Ideal.Quotient.mk p r) := by
  dsimp only [affineBlowupToFractionRing, RingHom.comp_apply]
  exact IsLocalization.Away.lift_eq (x := a) (S := Localization.Away a) _ _

/-- `affineBlowupToFractionRing` maps `divBy b a` to `(b̄) / (ā)`. -/
@[simp]
theorem affineBlowupToFractionRing_divBy {R : Type u} [CommRing R] [IsLocalRing R]
    (p : Ideal R) [p.IsPrime] {a b : R} (hap : a ∉ p) (hbm : b ∈ maximalIdeal R) :
    affineBlowupToFractionRing p hap
      ⟨divBy b a, Ideal.divBy_mem_affineBlowup hbm⟩ =
      algebraMap (R ⧸ p) (FractionRing (R ⧸ p)) (Ideal.Quotient.mk p b) /
        algebraMap (R ⧸ p) (FractionRing (R ⧸ p)) (Ideal.Quotient.mk p a) := by
  have ha0 : algebraMap (R ⧸ p) (FractionRing (R ⧸ p)) (Ideal.Quotient.mk p a) ≠ 0 :=
    fun h0 ↦ hap (Ideal.Quotient.eq_zero_iff_mem.mp
      (IsFractionRing.injective (R ⧸ p) (FractionRing (R ⧸ p)) (h0.trans (map_zero _).symm)))
  apply mul_left_cancel₀ ha0
  rw [mul_div_cancel₀ _ ha0, ← affineBlowupToFractionRing_algebraMap p hap a, ← map_mul]
  have hmul : algebraMap R ((maximalIdeal R).affineBlowup a (Localization.Away a)) a *
      ⟨divBy b a, Ideal.divBy_mem_affineBlowup hbm⟩ =
      algebraMap R ((maximalIdeal R).affineBlowup a (Localization.Away a)) b := by
    ext
    change algebraMap R (Localization.Away a) a * divBy b a = algebraMap R (Localization.Away a) b
    exact algebraMap_mul_divBy b a
  rw [hmul, affineBlowupToFractionRing_algebraMap]

/-- When `Ideal.span {u, v} = maximalIdeal R`, the affine blowup chart `B_u` equals
`Algebra.adjoin R {divBy v u}`. -/
theorem affineBlowup_eq_adjoin_singleton {R : Type u} [CommRing R] [IsLocalRing R]
    {u v : R} (huv : Ideal.span {u, v} = maximalIdeal R) :
    (maximalIdeal R).affineBlowup u (Localization.Away u) =
      Algebra.adjoin R ({divBy v u} : Set (Localization.Away u)) := by
  have h1 := Ideal.affineBlowup_eq_adjoin_of_span_eq (a := u) (S := Localization.Away u) huv
  rw [h1]
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨w, hw | hw, rfl⟩
    · rw [hw]
      have hu : IsUnit (algebraMap R (Localization.Away u) u) :=
        IsLocalization.map_units (M := Submonoid.powers u) (Localization.Away u)
          ⟨u, Submonoid.mem_powers u⟩
      have : divBy u u = (1 : Localization.Away u) := by
        apply hu.mul_left_cancel
        rw [algebraMap_mul_divBy u u, mul_one]
      dsimp only
      rw [this]; exact one_mem _
    · rw [hw]; exact Algebra.subset_adjoin (Set.mem_singleton _)
  · exact Algebra.adjoin_mono (by simp)

/-- The strict transform prime avoids `algebraMap R B a`. -/
theorem notMem_affineBlowupStrictTransformPrime_param {R : Type u} [CommRing R] [IsLocalRing R]
    (p : Ideal R) [p.IsPrime] {a : R} (hap : a ∉ p) :
    algebraMap R ((maximalIdeal R).affineBlowup a (Localization.Away a)) a ∉
      affineBlowupStrictTransformPrime p hap := by
  intro hmem
  rw [affineBlowupStrictTransformPrime, RingHom.mem_ker,
    affineBlowupToFractionRing_algebraMap] at hmem
  exact hap (Ideal.Quotient.eq_zero_iff_mem.mp
    (IsFractionRing.injective (R ⧸ p) (FractionRing (R ⧸ p)) (hmem.trans (map_zero _).symm)))

/-- The strict transform prime contracts to `p` in `R`. -/
theorem affineBlowupStrictTransformPrime_comap {R : Type u} [CommRing R] [IsLocalRing R]
    (p : Ideal R) [p.IsPrime] {a : R} (hap : a ∉ p) :
    (affineBlowupStrictTransformPrime p hap).comap
      (algebraMap R ((maximalIdeal R).affineBlowup a (Localization.Away a))) = p := by
  ext r
  simp only [Ideal.mem_comap, affineBlowupStrictTransformPrime, RingHom.mem_ker,
    affineBlowupToFractionRing_algebraMap]
  constructor
  · intro h
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      (IsFractionRing.injective (R ⧸ p) (FractionRing (R ⧸ p)) (h.trans (map_zero _).symm))
  · intro h
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr h, map_zero]

/-- Uniqueness: `affineBlowupStrictTransformPrime p hap` is the unique prime ideal of `B`
contracting to `p` in `R` and avoiding `algebraMap R B a`. -/
theorem eq_affineBlowupStrictTransformPrime_of_comap {R : Type u} [CommRing R] [IsLocalRing R]
    (p : Ideal R) [p.IsPrime] {a : R} (ham : a ∈ maximalIdeal R) (hap : a ∉ p)
    (P : Ideal ((maximalIdeal R).affineBlowup a (Localization.Away a))) [P.IsPrime]
    (hcomap : P.comap (algebraMap R _) = p)
    (haP : algebraMap R _ a ∉ P) :
    P = affineBlowupStrictTransformPrime p hap := by
  let B := (maximalIdeal R).affineBlowup a (Localization.Away a)
  ext z
  obtain ⟨k, w, _, hzk⟩ := (Ideal.mem_affineBlowup_iff (S := Localization.Away a) ham).mp z.2
  have hzkB : algebraMap R B a ^ k * z = algebraMap R B w := Subtype.ext (by
    simpa [Subalgebra.coe_mul, Subalgebra.coe_pow] using hzk)
  have hzkP : z ∈ P ↔ w ∈ p := by
    constructor
    · intro hz
      have : algebraMap R B w ∈ P := hzkB ▸ P.mul_mem_left _ hz
      exact hcomap ▸ this
    · intro hw
      have hmul : algebraMap R B a ^ k * z ∈ P := by
        rw [hzkB]
        have : w ∈ P.comap (algebraMap R B) := hcomap.symm ▸ hw
        exact this
      exact ((‹P.IsPrime›).mem_or_mem hmul).resolve_left
        (fun hpow ↦ haP ((‹P.IsPrime›).mem_of_pow_mem k hpow))
  have hzkS : z ∈ affineBlowupStrictTransformPrime p hap ↔ w ∈ p := by
    let pS := affineBlowupStrictTransformPrime p hap
    have haS : algebraMap R B a ∉ pS := notMem_affineBlowupStrictTransformPrime_param p hap
    have hcomapS : pS.comap (algebraMap R B) = p := affineBlowupStrictTransformPrime_comap p hap
    have hpS_prime : pS.IsPrime := affineBlowupStrictTransformPrime_isPrime p hap
    constructor
    · intro hz
      have : algebraMap R B w ∈ pS := hzkB ▸ pS.mul_mem_left _ hz
      exact hcomapS ▸ this
    · intro hw
      have hmul : algebraMap R B a ^ k * z ∈ pS := by
        rw [hzkB]
        have : w ∈ pS.comap (algebraMap R B) := hcomapS.symm ▸ hw
        exact this
      exact (hpS_prime.mem_or_mem hmul).resolve_left
        (fun hpow ↦ haS (hpS_prime.mem_of_pow_mem k hpow))
  exact hzkP.trans hzkS.symm

/-- On `B = (maximalIdeal R).affineBlowup a (Localization.Away a)` (where `Ideal.span {a, b} = 𝔪`),
`Ideal.span {algebraMap R B a}` is a prime ideal whose quotient is isomorphic to `κ(R)[T]`. -/
theorem isPrime_span_param_affineBlowup {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R = 2) {a b : R} (hab : Ideal.span {a, b} = maximalIdeal R) :
    let B := (maximalIdeal R).affineBlowup a (Localization.Away a)
    (Ideal.span {algebraMap R B a}).IsPrime := by
  intro B
  let e := affineBlowupQuotSpanEquivPolynomial hdim hab
  have : IsDomain (B ⧸ Ideal.span {algebraMap R B a}) := e.injective.isDomain
  exact (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance

/-- Two prime ideals of an integral domain `D` whose localizations inside its fraction field `K`
agree as subsets of `K` must be equal. -/
theorem prime_eq_of_ofField_eq {D K : Type u} [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K] (q₁ q₂ : Ideal D) [q₁.IsPrime] [q₂.IsPrime]
    (hEq : (Localization.subalgebra.ofField K q₁.primeCompl
        (primeCompl_le_nonZeroDivisors q₁) : Set K) =
      (Localization.subalgebra.ofField K q₂.primeCompl
        (primeCompl_le_nonZeroDivisors q₂) : Set K)) : q₁ = q₂ := by
  have hle : ∀ (p₁ p₂ : Ideal D) [p₁.IsPrime] [p₂.IsPrime],
      (Localization.subalgebra.ofField K p₁.primeCompl
        (primeCompl_le_nonZeroDivisors p₁) : Set K) =
      (Localization.subalgebra.ofField K p₂.primeCompl
        (primeCompl_le_nonZeroDivisors p₂) : Set K) → p₁ ≤ p₂ := fun p₁ p₂ _ _ h s hs ↦ by
    by_contra hs'
    have hs0 : algebraMap D K s ≠ 0 := fun h0 ↦ hs' (by
      rw [IsFractionRing.injective D K (h0.trans (map_zero _).symm)]; exact p₂.zero_mem)
    have hinv_p₂ : (algebraMap D K s)⁻¹ ∈ Localization.subalgebra.ofField K p₂.primeCompl
        (primeCompl_le_nonZeroDivisors p₂) := ⟨1, s, hs', by simp⟩
    obtain ⟨r₁, t₁, ht₁, hr₁⟩ := (Set.ext_iff.mp h _).mpr hinv_p₂
    have ht₁0 : algebraMap D K t₁ ≠ 0 := fun h0 ↦ ht₁ (by
      rw [IsFractionRing.injective D K (h0.trans (map_zero _).symm)]; exact p₁.zero_mem)
    have ht₁_eq : t₁ = r₁ * s := IsFractionRing.injective D K (by
      rw [map_mul]
      have h1 : (algebraMap D K s)⁻¹ * (algebraMap D K s * algebraMap D K t₁) =
          (algebraMap D K r₁ * (algebraMap D K t₁)⁻¹) * (algebraMap D K s * algebraMap D K t₁) := by
        rw [hr₁]
      field_simp [hs0, ht₁0] at h1
      rw [h1, mul_comm])
    exact ht₁ (ht₁_eq ▸ p₁.mul_mem_left r₁ hs)
  exact le_antisymm (hle q₁ q₂ hEq) (hle q₂ q₁ hEq.symm)

/-- Abstract length-to-delta-sum bridge over a domain `D` with fraction field `K`. -/
theorem sum_deltaInvariant_atPrime_lt {D K : Type u} [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K] {n : ℕ}
    (hlen_lt : Module.length D
        (integralClosure D K ⧸ LinearMap.range (Algebra.linearMap D (integralClosure D K))) <
      (n : ℕ∞))
    (S : Finset (PrimeSpectrum D)) (hS : ∀ 𝔫 ∈ S, 𝔫.asIdeal.IsMaximal) :
    ∑ 𝔫 ∈ S, deltaInvariant (Localization.AtPrime 𝔫.asIdeal) < n := by
  let Q_D := integralClosure D K ⧸ LinearMap.range (Algebra.linearMap D (integralClosure D K))
  have hlen_ne : Module.length D Q_D ≠ ⊤ := ne_top_of_lt (hlen_lt.trans_le le_top)
  have hbound : ∑ 𝔫 ∈ S, Module.length (Localization.AtPrime 𝔫.asIdeal)
      (LocalizedModule 𝔫.asIdeal.primeCompl Q_D) ≤ Module.length D Q_D :=
    sum_length_localizedModule_le hlen_ne S hS
  have hlt : ∑ 𝔫 ∈ S, Module.length (Localization.AtPrime 𝔫.asIdeal)
      (LocalizedModule 𝔫.asIdeal.primeCompl Q_D) < (n : ℕ∞) := hbound.trans_lt hlen_lt
  have hterm_ne : ∀ 𝔫 ∈ S, Module.length (Localization.AtPrime 𝔫.asIdeal)
      (LocalizedModule 𝔫.asIdeal.primeCompl Q_D) ≠ ⊤ := fun 𝔫 h𝔫 htop ↦ by
    have hle := Finset.single_le_sum (f := fun 𝔪 : PrimeSpectrum D ↦
      Module.length (Localization.AtPrime 𝔪.asIdeal) (LocalizedModule 𝔪.asIdeal.primeCompl Q_D))
      (fun _ _ ↦ bot_le) h𝔫
    rw [htop] at hle
    exact hlen_ne (top_le_iff.mp (hle.trans hbound))
  have hsum_cast : ((∑ 𝔫 ∈ S, deltaInvariant (Localization.AtPrime 𝔫.asIdeal) : ℕ) : ℕ∞) =
      ∑ 𝔫 ∈ S, Module.length (Localization.AtPrime 𝔫.asIdeal)
        (LocalizedModule 𝔫.asIdeal.primeCompl Q_D) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun 𝔫 h𝔫 ↦ ?_
    have _ : 𝔫.asIdeal.IsMaximal := hS 𝔫 h𝔫
    rw [← length_localizedModule_quot_eq_deltaInvariant (D := D) (K := K) 𝔫.asIdeal]
    exact ENat.natCast_toNat (hterm_ne 𝔫 h𝔫)
  rw [← Nat.cast_lt (α := ℕ∞), hsum_cast]
  exact hlt

end AffineBlowupStrictTransform

end AlgebraicGeometry
