/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RoquetteTracePullback

import TauCeti.FieldTheory.FunctionField.Differential.CanonicalDivisor
import TauCeti.FieldTheory.FunctionField.Divisor.Equiv
import TauCeti.FieldTheory.FunctionField.Place.Existence

/-!
# Point Places and Constant-Field Base Change on Double Function Fields

Over an algebraically closed base field `Ω` and a one-variable algebraic function field `F / Ω`,
this module constructs:

1. Point places `pointPlace hF φ : Place K (DoubleField Ω K F)` attached to `φ : F →ₐ[Ω] K`.
2. Constant-field base change `constBaseMap`, `doubleFieldBaseChangeEquiv`, `constBasePlace`,
   and `constBaseDivisor` along any embedding `σ : K₁ →ₐ[Ω] K₂` of algebraically closed fields,
   preserving Riemann–Roch dimension, degrees, and principal divisors.
3. Algebraicity and restriction descent criteria (`mem_range_constBasePlace_of_eval_mem`,
   `placeRestrictAlgHom_constBasePlace`, `mem_range_constBasePlace_of_restrict_mem`) and
   canonical-divisor base change (`isRiemannRochDivisor_constConorm`).

## References

* P. Roquette, *Arithmetischer Beweis der Riemannschen Vermutung in Kongruenzfunktionenkörpern
  beliebigen Geschlechts*, J. Reine Angew. Math. **191** (1953), 199–252.
* A. Weil, *Sur les courbes algébriques et les variétés qui s'en déduisent*, Hermann, 1948.
-/

public section

open TauCeti TauCeti.AlgebraicGeometry
open scoped BigOperators TensorProduct

universe u

namespace PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity

section BaseChange

variable {Ω F M K K₁ K₂ : Type u} [Field Ω] [IsAlgClosed Ω]
  [Field F] [Algebra Ω F] [Field M] [Algebra Ω M]
  [Field K] [IsAlgClosed K] [Algebra Ω K]
  [Field K₁] [IsAlgClosed K₁] [Algebra Ω K₁]
  [Field K₂] [IsAlgClosed K₂] [Algebra Ω K₂]

/-! ### 1. Point Places Attached to `φ : F →ₐ[Ω] K` -/

/-- Evaluation homomorphism `K ⊗[Ω] F →ₐ[K] K` sending `k ⊗ x ↦ k * φ x`. -/
noncomputable def pointEvalHom (φ : F →ₐ[Ω] K) : (K ⊗[Ω] F) →ₐ[K] K :=
  let fΩ : (K ⊗[Ω] F) →ₐ[Ω] K :=
    Algebra.TensorProduct.lift (AlgHom.id Ω K) φ fun _ _ ↦ Commute.all _ _
  { fΩ.toRingHom with
    commutes' := fun k ↦ by
      change fΩ (k ⊗ₜ[Ω] (1 : F)) = k
      rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, map_one, mul_one] }

omit [IsAlgClosed Ω] [IsAlgClosed K] in
@[simp]
theorem pointEvalHom_tmul (φ : F →ₐ[Ω] K) (k : K) (x : F) :
    pointEvalHom φ (k ⊗ₜ[Ω] x) = k * φ x := by
  change Algebra.TensorProduct.lift (AlgHom.id Ω K) φ (fun _ _ ↦ Commute.all _ _) (k ⊗ₜ[Ω] x) = _
  rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply]

omit [IsAlgClosed Ω] [IsAlgClosed K] in
theorem pointEvalHom_surjective (φ : F →ₐ[Ω] K) : Function.Surjective (pointEvalHom φ) :=
  fun k ↦ ⟨k ⊗ₜ[Ω] (1 : F), by simp⟩

omit [IsAlgClosed Ω] [IsAlgClosed K] in
theorem ker_pointEvalHom_isMaximal (φ : F →ₐ[Ω] K) :
    (RingHom.ker (pointEvalHom φ).toRingHom).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (pointEvalHom_surjective φ)

omit [IsAlgClosed Ω] [IsAlgClosed K] in
theorem ker_pointEvalHom_ne_bot (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)]
    (φ : F →ₐ[Ω] K) : RingHom.ker (pointEvalHom φ).toRingHom ≠ ⊥ := by
  obtain ⟨t, ht⟩ := hF.exists_transcendental
  intro hbot
  have hmem : (1 : K) ⊗ₜ[Ω] t - φ t ⊗ₜ[Ω] (1 : F) ∈ RingHom.ker (pointEvalHom φ).toRingHom := by
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, pointEvalHom_tmul,
      pointEvalHom_tmul, one_mul, map_one, mul_one, sub_self]
  rw [hbot, Ideal.mem_bot] at hmem
  have h0 := congrArg (algebraMap (K ⊗[Ω] F) (DoubleField Ω K F)) hmem
  rw [map_zero, map_sub, algebraMap_tmul_eq, algebraMap_tmul_eq, map_one, one_mul, map_one,
    mul_one] at h0
  have htr := transcendental_includeRightDF (K := K) ht
  exact htr (by rw [sub_eq_zero.mp h0]; exact isAlgebraic_algebraMap _)

/-- Non-constant place `pointPlace hF φ : Place K (DoubleField Ω K F)` attached to
`φ : F →ₐ[Ω] K`. -/
noncomputable def pointPlace (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)] (φ : F →ₐ[Ω] K) :
    Place K (DoubleField Ω K F) :=
  let _ : IsDedekindDomain (K ⊗[Ω] F) := isDedekindDomain_tensorProduct hF
  Place.ofPrime K (DoubleField Ω K F)
    ⟨RingHom.ker (pointEvalHom φ).toRingHom, (ker_pointEvalHom_isMaximal φ).isPrime,
      ker_pointEvalHom_ne_bot hF φ⟩

omit [IsAlgClosed K] in
theorem pointPlace_integers_tensor (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)]
    (φ : F →ₐ[Ω] K) (r : K ⊗[Ω] F) :
    algebraMap (K ⊗[Ω] F) (DoubleField Ω K F) r ∈ (pointPlace hF φ).integers := by
  let _ : IsDedekindDomain (K ⊗[Ω] F) := isDedekindDomain_tensorProduct hF
  exact Place.algebraMap_mem_integers_ofPrime K (DoubleField Ω K F) _ r

omit [IsAlgClosed K] in
theorem pointPlace_not_mem_range_constPlace (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)]
    (φ : F →ₐ[Ω] K) : pointPlace hF φ ∉ Set.range (constPlace K hF) :=
  (mem_nonConstPlace_iff hF (pointPlace hF φ)).mp (pointPlace_integers_tensor hF φ)

omit [IsAlgClosed K] in
theorem includeRightDF_mem_integers_pointPlace (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)]
    (φ : F →ₐ[Ω] K) (x : F) : includeRightDF Ω K F x ∈ (pointPlace hF φ).integers := by
  have h := pointPlace_integers_tensor hF φ ((1 : K) ⊗ₜ[Ω] x)
  rwa [algebraMap_tmul_eq, map_one, one_mul] at h

@[simp]
theorem evalAtPlace_pointPlace_includeRight (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)]
    (φ : F →ₐ[Ω] K) (x : F) :
    evalAtPlace (isFunctionField_doubleField (K := K) hF) (pointPlace hF φ)
      ⟨includeRightDF Ω K F x, includeRightDF_mem_integers_pointPlace hF φ x⟩ = φ x := by
  let _ : IsDedekindDomain (K ⊗[Ω] F) := isDedekindDomain_tensorProduct hF
  let hE := isFunctionField_doubleField (K := K) hF
  let 𝔭 : IsDedekindDomain.HeightOneSpectrum (K ⊗[Ω] F) :=
    ⟨RingHom.ker (pointEvalHom φ).toRingHom, (ker_pointEvalHom_isMaximal φ).isPrime,
      ker_pointEvalHom_ne_bot hF φ⟩
  have hmem : (1 : K) ⊗ₜ[Ω] x - φ x ⊗ₜ[Ω] (1 : F) ∈ 𝔭.asIdeal := by
    rw [show 𝔭.asIdeal = RingHom.ker (pointEvalHom φ).toRingHom from rfl, RingHom.mem_ker,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, pointEvalHom_tmul, pointEvalHom_tmul,
      one_mul, map_one, mul_one, sub_self]
  have hlt : (pointPlace hF φ).valuation (includeRightDF Ω K F x - includeLeftDF Ω K F (φ x)) < 1 :=
    by
      have h1 := (Place.valuation_ofPrime_algebraMap_lt_one_iff (k := K) (F := DoubleField Ω K F)
        (p := 𝔭) (r := (1 : K) ⊗ₜ[Ω] x - φ x ⊗ₜ[Ω] (1 : F))).mpr hmem
      rwa [map_sub, algebraMap_tmul_eq, algebraMap_tmul_eq, map_one, one_mul, map_one,
        mul_one] at h1
  have h0 := (evalAtPlace_eq_zero_iff hE (pointPlace hF φ)
    (⟨includeRightDF Ω K F x, includeRightDF_mem_integers_pointPlace hF φ x⟩ -
      ⟨includeLeftDF Ω K F (φ x), (pointPlace hF φ).algebraMap_mem_integers (φ x)⟩)).mpr hlt
  rw [map_sub, show (⟨includeLeftDF Ω K F (φ x), (pointPlace hF φ).algebraMap_mem_integers (φ x)⟩ :
      (pointPlace hF φ).integers) = algebraMap K _ (φ x) from rfl, evalAtPlace_algebraMap,
    sub_eq_zero] at h0
  exact h0

theorem eq_pointPlace_of_evalAtPlace_eq (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)]
    (φ : F →ₐ[Ω] K) (Q : Place K (DoubleField Ω K F))
    (hQ_nc : Q ∉ Set.range (constPlace K hF))
    (heval : ∀ x : F, evalAtPlace (isFunctionField_doubleField (K := K) hF) Q
      ⟨includeRightDF Ω K F x, by
        have h := (mem_nonConstPlace_iff hF Q).mpr hQ_nc ((1 : K) ⊗ₜ[Ω] x)
        rwa [algebraMap_tmul_eq, map_one, one_mul] at h⟩ = φ x) :
    Q = pointPlace hF φ := by
  let _ : IsDedekindDomain (K ⊗[Ω] F) := isDedekindDomain_tensorProduct hF
  let hE := isFunctionField_doubleField (K := K) hF
  have hQ_int : ∀ r : K ⊗[Ω] F, algebraMap (K ⊗[Ω] F) (DoubleField Ω K F) r ∈ Q.integers :=
    (mem_nonConstPlace_iff hF Q).mpr hQ_nc
  let 𝔮 : IsDedekindDomain.HeightOneSpectrum (K ⊗[Ω] F) := Q.center hQ_int
  let 𝔭 : IsDedekindDomain.HeightOneSpectrum (K ⊗[Ω] F) :=
    ⟨RingHom.ker (pointEvalHom φ).toRingHom, (ker_pointEvalHom_isMaximal φ).isPrime,
      ker_pointEvalHom_ne_bot hF φ⟩
  have hev_all : ∀ r : K ⊗[Ω] F,
      evalAtPlace hE Q ⟨algebraMap (K ⊗[Ω] F) (DoubleField Ω K F) r, hQ_int r⟩ =
        pointEvalHom φ r := fun r ↦ by
    induction r using TensorProduct.inductionOn with
    | tmul k x =>
      have hsub : (⟨algebraMap (K ⊗[Ω] F) _ (k ⊗ₜ[Ω] x), hQ_int _⟩ : Q.integers) =
          algebraMap K Q.integers k * ⟨includeRightDF Ω K F x, by
            have h := hQ_int ((1 : K) ⊗ₜ[Ω] x)
            rwa [algebraMap_tmul_eq, map_one, one_mul] at h⟩ :=
        Subtype.ext (by
          change algebraMap (K ⊗[Ω] F) (DoubleField Ω K F) (k ⊗ₜ[Ω] x) =
            algebraMap K (DoubleField Ω K F) k * includeRightDF Ω K F x
          rw [algebraMap_tmul_eq])
      rw [hsub, map_mul, evalAtPlace_algebraMap, heval x, pointEvalHom_tmul]
    | add r₁ r₂ h₁ h₂ =>
      have hsub : (⟨algebraMap (K ⊗[Ω] F) _ (r₁ + r₂), hQ_int _⟩ : Q.integers) =
          ⟨algebraMap (K ⊗[Ω] F) _ r₁, hQ_int r₁⟩ + ⟨algebraMap (K ⊗[Ω] F) _ r₂, hQ_int r₂⟩ :=
        Subtype.ext (map_add _ _ _)
      rw [hsub, map_add, map_add, h₁, h₂]
  have hle : 𝔭.asIdeal ≤ 𝔮.asIdeal := by
    intro r hr
    have hr0 : pointEvalHom φ r = 0 := hr
    have hlt := (evalAtPlace_eq_zero_iff hE Q _).mp ((hev_all r).trans hr0)
    by_cases hr_zero : r = 0
    · rw [hr_zero]; exact zero_mem _
    · rw [Place.mem_center_asIdeal_iff_ord_pos Q hQ_int hr_zero]
      exact (Q.valuation_lt_one_iff_ord_pos fun h0 ↦ hr_zero
        (IsFractionRing.injective (K ⊗[Ω] F) (DoubleField Ω K F) (h0.trans (map_zero _).symm))).mp
        hlt
  have heq_id : 𝔭 = 𝔮 := IsDedekindDomain.HeightOneSpectrum.ext
    ((ker_pointEvalHom_isMaximal φ).eq_of_le 𝔮.isPrime.ne_top hle)
  rw [← Place.ofPrime_center K (DoubleField Ω K F) Q hQ_int]
  change Place.ofPrime K (DoubleField Ω K F) 𝔮 = pointPlace hF φ
  rw [← heq_id]; rfl

/-! ### 2. Constant-Field Base Change Along `σ : K₁ →ₐ[Ω] K₂` -/

omit [IsAlgClosed Ω] [IsAlgClosed K₁] [IsAlgClosed K₂] in
theorem tensorMapLeft_injective (σ : K₁ →ₐ[Ω] K₂) :
    Function.Injective (Algebra.TensorProduct.map σ (AlgHom.id Ω F)) := by
  let b := Module.Basis.ofVectorSpace Ω F
  rw [injective_iff_map_eq_zero]
  intro r hr
  obtain ⟨c, rfl⟩ := exists_finsupp_tmul_basis (M := K₁) b r
  have hsum : ∑ i ∈ c.support, σ (c i) ⊗ₜ[Ω] b i = (0 : K₂ ⊗[Ω] F) := by
    rw [← hr, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ rfl
  suffices hc0 : ∀ i, c i = 0 by
    rw [Finsupp.sum]; exact Finset.sum_eq_zero fun i _ ↦ by rw [hc0 i, TensorProduct.zero_tmul]
  intro i₀
  let L : (K₂ ⊗[Ω] F) →ₗ[K₂] K₂ :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun k ↦
          { toFun := fun x ↦ k * algebraMap Ω K₂ (b.repr x i₀)
            map_add' := fun x y ↦ by rw [map_add, Finsupp.add_apply, map_add, mul_add]
            map_smul' := fun a x ↦ by
              simp only [RingHom.id_apply]
              rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def]; ring }
        map_add' := fun k₁ k₂ ↦ LinearMap.ext fun x ↦ add_mul _ _ _
        map_smul' := fun k₁ k₂ ↦ LinearMap.ext fun x ↦ by
          simp only [smul_eq_mul, RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.smul_apply]
          ring }
  by_cases hi₀ : i₀ ∈ c.support
  · have hL0 := congrArg L hsum
    rw [map_zero, map_sum] at hL0
    have h1 : ∑ i ∈ c.support, L (σ (c i) ⊗ₜ[Ω] b i) = σ (c i₀) := by
      rw [Finset.sum_eq_single i₀]
      · change σ (c i₀) * algebraMap Ω K₂ (b.repr (b i₀) i₀) = σ (c i₀)
        simp [b.repr_self]
      · intro i _ hne
        change σ (c i) * algebraMap Ω K₂ (b.repr (b i) i₀) = 0
        simp [b.repr_self, hne]
      · intro hnot; exact (hnot hi₀).elim
    rw [h1] at hL0
    exact σ.injective (hL0.trans (map_zero σ).symm)
  · exact Finsupp.notMem_support_iff.mp hi₀

/-- Constant-field base change `DoubleField Ω K₁ F →ₐ[Ω] DoubleField Ω K₂ F` along
`σ : K₁ →ₐ[Ω] K₂`. -/
noncomputable def constBaseMap (σ : K₁ →ₐ[Ω] K₂) [IsDomain (K₁ ⊗[Ω] F)] [IsDomain (K₂ ⊗[Ω] F)] :
    DoubleField Ω K₁ F →ₐ[Ω] DoubleField Ω K₂ F :=
  let g : (K₁ ⊗[Ω] F) →+* DoubleField Ω K₂ F :=
    (algebraMap (K₂ ⊗[Ω] F) (DoubleField Ω K₂ F)).comp
      (Algebra.TensorProduct.map σ (AlgHom.id Ω F)).toRingHom
  have hginj : Function.Injective g :=
    (IsFractionRing.injective (K₂ ⊗[Ω] F) (DoubleField Ω K₂ F)).comp (tensorMapLeft_injective σ)
  { (IsFractionRing.lift hginj) with
    commutes' := fun c ↦ by
      change IsFractionRing.lift hginj
        (algebraMap (K₁ ⊗[Ω] F) (DoubleField Ω K₁ F) (algebraMap Ω (K₁ ⊗[Ω] F) c)) = _
      rw [IsFractionRing.lift_algebraMap]
      change algebraMap (K₂ ⊗[Ω] F) (DoubleField Ω K₂ F)
        (Algebra.TensorProduct.map σ (AlgHom.id Ω F) (algebraMap Ω (K₁ ⊗[Ω] F) c)) = _
      rw [AlgHom.commutes]; rfl }

omit [IsAlgClosed Ω] [IsAlgClosed K₁] [IsAlgClosed K₂] in
@[simp]
theorem constBaseMap_algebraMap_tmul (σ : K₁ →ₐ[Ω] K₂) [IsDomain (K₁ ⊗[Ω] F)]
    [IsDomain (K₂ ⊗[Ω] F)] (k : K₁) (x : F) :
    constBaseMap (F := F) σ (algebraMap (K₁ ⊗[Ω] F) (DoubleField Ω K₁ F) (k ⊗ₜ[Ω] x)) =
      algebraMap (K₂ ⊗[Ω] F) (DoubleField Ω K₂ F) (σ k ⊗ₜ[Ω] x) :=
  IsFractionRing.lift_algebraMap
    (g := (algebraMap (K₂ ⊗[Ω] F) (DoubleField Ω K₂ F)).comp
      (Algebra.TensorProduct.map σ (AlgHom.id Ω F)).toRingHom)
    ((IsFractionRing.injective (K₂ ⊗[Ω] F) (DoubleField Ω K₂ F)).comp (tensorMapLeft_injective σ))
    (k ⊗ₜ[Ω] x)

omit [IsAlgClosed Ω] [IsAlgClosed K₁] [IsAlgClosed K₂] in
theorem constBaseMap_includeLeft (σ : K₁ →ₐ[Ω] K₂) [IsDomain (K₁ ⊗[Ω] F)] [IsDomain (K₂ ⊗[Ω] F)]
    (k : K₁) : constBaseMap (F := F) σ (includeLeftDF Ω K₁ F k) = includeLeftDF Ω K₂ F (σ k) := by
  have h := constBaseMap_algebraMap_tmul (F := F) σ k (1 : F)
  simpa [algebraMap_tmul_eq, includeLeftDF_apply] using h

omit [IsAlgClosed Ω] [IsAlgClosed K₁] [IsAlgClosed K₂] in
@[simp]
theorem constBaseMap_includeRight (σ : K₁ →ₐ[Ω] K₂) [IsDomain (K₁ ⊗[Ω] F)] [IsDomain (K₂ ⊗[Ω] F)]
    (x : F) : constBaseMap (F := F) σ (includeRightDF Ω K₁ F x) = includeRightDF Ω K₂ F x := by
  have h := constBaseMap_algebraMap_tmul (F := F) σ (1 : K₁) x
  simpa [algebraMap_tmul_eq] using h

/-- Canonical `K₁`-algebra homomorphism `K₂ ⊗[K₁] DoubleField Ω K₁ F →ₐ[K₁] DoubleField Ω K₂ F`. -/
noncomputable def bcFwdTensor [Algebra K₁ K₂] [IsScalarTower Ω K₁ K₂]
    [IsDomain (K₁ ⊗[Ω] F)] [IsDomain (K₂ ⊗[Ω] F)] :
    (K₂ ⊗[K₁] DoubleField Ω K₁ F) →ₐ[K₁] DoubleField Ω K₂ F :=
  let σ : K₁ →ₐ[Ω] K₂ := IsScalarTower.toAlgHom Ω K₁ K₂
  let φF : DoubleField Ω K₁ F →ₐ[K₁] DoubleField Ω K₂ F :=
    { (constBaseMap (F := F) σ).toRingHom with
      commutes' := fun k ↦ by
        change constBaseMap (F := F) σ (includeLeftDF Ω K₁ F k) =
          algebraMap K₂ (DoubleField Ω K₂ F) (algebraMap K₁ K₂ k)
        rw [constBaseMap_includeLeft]; rfl }
  Algebra.TensorProduct.lift (IsScalarTower.toAlgHom K₁ K₂ (DoubleField Ω K₂ F)) φF
    fun _ _ ↦ Commute.all _ _

omit [IsAlgClosed Ω] [IsAlgClosed K₁] [IsAlgClosed K₂] in
theorem bcFwdTensor_tmul [Algebra K₁ K₂] [IsScalarTower Ω K₁ K₂]
    [IsDomain (K₁ ⊗[Ω] F)] [IsDomain (K₂ ⊗[Ω] F)] (k₂ : K₂) (z : DoubleField Ω K₁ F) :
    bcFwdTensor (Ω := Ω) (F := F) (K₁ := K₁) (K₂ := K₂) (k₂ ⊗ₜ[K₁] z) =
      algebraMap K₂ (DoubleField Ω K₂ F) k₂ *
        constBaseMap (F := F) (IsScalarTower.toAlgHom Ω K₁ K₂) z := by
  rw [bcFwdTensor, Algebra.TensorProduct.lift_tmul]; rfl

/-- Canonical `Ω`-algebra map `K₂ ⊗[Ω] F →ₐ[Ω] DoubleField K₁ K₂ (DoubleField Ω K₁ F)`. -/
noncomputable def bcBwdTensor [Algebra K₁ K₂] [IsScalarTower Ω K₁ K₂]
    [IsDomain (K₁ ⊗[Ω] F)] :
    (K₂ ⊗[Ω] F) →ₐ[Ω] DoubleField K₁ K₂ (DoubleField Ω K₁ F) :=
  let F₁ := DoubleField Ω K₁ F
  Algebra.TensorProduct.lift
    (IsScalarTower.toAlgHom Ω K₂ (DoubleField K₁ K₂ F₁))
    (((includeRightDF K₁ K₂ F₁).restrictScalars Ω).comp
      ((includeRightDF Ω K₁ F).restrictScalars Ω)) fun _ _ ↦ Commute.all _ _

omit [IsAlgClosed Ω] [IsAlgClosed K₁] [IsAlgClosed K₂] in
theorem bcBwdTensor_tmul [Algebra K₁ K₂] [IsScalarTower Ω K₁ K₂]
    [IsDomain (K₁ ⊗[Ω] F)] (k₂ : K₂) (x : F) :
    bcBwdTensor (Ω := Ω) (F := F) (K₁ := K₁) (K₂ := K₂) (k₂ ⊗ₜ[Ω] x) =
      algebraMap K₂ (DoubleField K₁ K₂ (DoubleField Ω K₁ F)) k₂ *
        includeRightDF K₁ K₂ (DoubleField Ω K₁ F) (includeRightDF Ω K₁ F x) := by
  rw [bcBwdTensor, Algebra.TensorProduct.lift_tmul]; rfl

omit [IsAlgClosed Ω] [IsAlgClosed K₁] [IsAlgClosed K₂] in
theorem bcBwdTensor_injective [Algebra K₁ K₂] [IsScalarTower Ω K₁ K₂]
    [IsDomain (K₁ ⊗[Ω] F)] [IsDomain (K₂ ⊗[Ω] F)] :
    Function.Injective (bcBwdTensor (Ω := Ω) (F := F) (K₁ := K₁) (K₂ := K₂)) := by
  let F₁ := DoubleField Ω K₁ F
  let bwdToTensor : (K₂ ⊗[Ω] F) →ₐ[Ω] (K₂ ⊗[K₁] F₁) :=
    Algebra.TensorProduct.lift
      ((Algebra.TensorProduct.includeLeft (R := K₁) (S := K₁) (A := K₂) (B := F₁)).restrictScalars
        Ω)
      (((Algebra.TensorProduct.includeRight (R := K₁) (A := K₂) (B := F₁)).restrictScalars Ω).comp
        ((includeRightDF Ω K₁ F).restrictScalars Ω)) fun _ _ ↦ Commute.all _ _
  have hbwdToTensor_tmul : ∀ (k₂ : K₂) (x : F),
      bwdToTensor (k₂ ⊗ₜ[Ω] x) = k₂ ⊗ₜ[K₁] includeRightDF Ω K₁ F x := fun k₂ x ↦ by
    dsimp only [bwdToTensor]
    rw [Algebra.TensorProduct.lift_tmul]
    change (k₂ ⊗ₜ[K₁] (1 : F₁)) * ((1 : K₂) ⊗ₜ[K₁] includeRightDF Ω K₁ F x) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hcomp : ∀ r : K₂ ⊗[Ω] F,
      bcFwdTensor (Ω := Ω) (F := F) (K₁ := K₁) (K₂ := K₂) (bwdToTensor r) =
        algebraMap (K₂ ⊗[Ω] F) (DoubleField Ω K₂ F) r := fun r ↦ by
    induction r using TensorProduct.inductionOn with
    | tmul k₂ x =>
      rw [hbwdToTensor_tmul, bcFwdTensor_tmul, constBaseMap_includeRight, algebraMap_tmul_eq]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  have hfactor : ∀ r : K₂ ⊗[Ω] F,
      bcBwdTensor (Ω := Ω) (F := F) (K₁ := K₁) (K₂ := K₂) r =
        algebraMap (K₂ ⊗[K₁] F₁) (DoubleField K₁ K₂ F₁) (bwdToTensor r) := fun r ↦ by
    induction r using TensorProduct.inductionOn with
    | tmul k₂ x =>
      rw [bcBwdTensor_tmul, hbwdToTensor_tmul, algebraMap_tmul_eq]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  intro r₁ r₂ h
  have h1 : bwdToTensor r₁ = bwdToTensor r₂ :=
    IsFractionRing.injective (K₂ ⊗[K₁] F₁) (DoubleField K₁ K₂ F₁)
      (by rw [← hfactor r₁, ← hfactor r₂, h])
  exact IsFractionRing.injective (K₂ ⊗[Ω] F) (DoubleField Ω K₂ F)
    (by rw [← hcomp r₁, ← hcomp r₂, h1])

/-- Backward base-change map `DoubleField Ω K₂ F →ₐ[K₂] DoubleField K₁ K₂ (DoubleField Ω K₁ F)`. -/
noncomputable def bcBwd [Algebra K₁ K₂] [IsScalarTower Ω K₁ K₂]
    [IsDomain (K₁ ⊗[Ω] F)] [IsDomain (K₂ ⊗[Ω] F)] [IsDomain (K₂ ⊗[K₁] DoubleField Ω K₁ F)] :
    DoubleField Ω K₂ F →ₐ[K₂] DoubleField K₁ K₂ (DoubleField Ω K₁ F) :=
  let hbwd_inj := bcBwdTensor_injective (Ω := Ω) (F := F) (K₁ := K₁) (K₂ := K₂)
  { (IsFractionRing.lift hbwd_inj) with
    commutes' := fun k₂ ↦ by
      change IsFractionRing.lift hbwd_inj
        (algebraMap (K₂ ⊗[Ω] F) (DoubleField Ω K₂ F) (k₂ ⊗ₜ[Ω] (1 : F))) = _
      rw [IsFractionRing.lift_algebraMap]
      exact (bcBwdTensor_tmul k₂ (1 : F)).trans (by rw [map_one, map_one, mul_one]) }

omit [IsAlgClosed Ω] [IsAlgClosed K₁] [IsAlgClosed K₂] in
theorem bcBwd_constBaseMap [Algebra K₁ K₂] [IsScalarTower Ω K₁ K₂]
    [IsDomain (K₁ ⊗[Ω] F)] [IsDomain (K₂ ⊗[Ω] F)] [IsDomain (K₂ ⊗[K₁] DoubleField Ω K₁ F)]
    (z : DoubleField Ω K₁ F) :
    bcBwd (Ω := Ω) (F := F) (K₁ := K₁) (K₂ := K₂)
        (constBaseMap (F := F) (IsScalarTower.toAlgHom Ω K₁ K₂) z) =
      includeRightDF K₁ K₂ (DoubleField Ω K₁ F) z := by
  let σ : K₁ →ₐ[Ω] K₂ := IsScalarTower.toAlgHom Ω K₁ K₂
  let F₁ := DoubleField Ω K₁ F
  let F₂ := DoubleField Ω K₂ F
  let hbwd_inj := bcBwdTensor_injective (Ω := Ω) (F := F) (K₁ := K₁) (K₂ := K₂)
  have hring : (bcBwd (Ω := Ω) (F := F) (K₁ := K₁) (K₂ := K₂)).toRingHom.comp
      (constBaseMap (F := F) σ).toRingHom = (includeRightDF K₁ K₂ F₁).toRingHom := by
    apply IsFractionRing.ringHom_ext (A := K₁ ⊗[Ω] F)
    intro r
    induction r using TensorProduct.inductionOn with
    | tmul k₁ x =>
      change bcBwd (constBaseMap (F := F) σ (algebraMap (K₁ ⊗[Ω] F) F₁ (k₁ ⊗ₜ[Ω] x))) =
        includeRightDF K₁ K₂ F₁ (algebraMap (K₁ ⊗[Ω] F) F₁ (k₁ ⊗ₜ[Ω] x))
      rw [constBaseMap_algebraMap_tmul, show bcBwd (algebraMap (K₂ ⊗[Ω] F) F₂ (σ k₁ ⊗ₜ[Ω] x)) =
        bcBwdTensor (Ω := Ω) (F := F) (K₁ := K₁) (K₂ := K₂) (σ k₁ ⊗ₜ[Ω] x) from
          IsFractionRing.lift_algebraMap hbwd_inj _, bcBwdTensor_tmul, algebraMap_tmul_eq, map_mul]
      congr 1
      change algebraMap K₂ (DoubleField K₁ K₂ F₁) (algebraMap K₁ K₂ k₁) =
        includeRightDF K₁ K₂ F₁ (algebraMap K₁ F₁ k₁)
      rw [← IsScalarTower.algebraMap_apply K₁ K₂ (DoubleField K₁ K₂ F₁) k₁,
        (includeRightDF K₁ K₂ F₁).commutes k₁]
    | add a b h₁ h₂ =>
      change bcBwd (constBaseMap (F := F) σ (algebraMap (K₁ ⊗[Ω] F) F₁ (a + b))) =
        includeRightDF K₁ K₂ F₁ (algebraMap (K₁ ⊗[Ω] F) F₁ (a + b))
      rw [map_add (algebraMap (K₁ ⊗[Ω] F) F₁), map_add (constBaseMap (F := F) σ),
        map_add (bcBwd (Ω := Ω) (F := F) (K₁ := K₁) (K₂ := K₂)),
        map_add (includeRightDF K₁ K₂ F₁)]
      exact congrArg₂ (· + ·) h₁ h₂
  exact RingHom.congr_fun hring z

omit [IsAlgClosed Ω] [IsAlgClosed K₁] [IsAlgClosed K₂] in
theorem bcBwd_bcFwdTensor [Algebra K₁ K₂] [IsScalarTower Ω K₁ K₂]
    [IsDomain (K₁ ⊗[Ω] F)] [IsDomain (K₂ ⊗[Ω] F)] [IsDomain (K₂ ⊗[K₁] DoubleField Ω K₁ F)]
    (r : K₂ ⊗[K₁] DoubleField Ω K₁ F) :
    bcBwd (Ω := Ω) (F := F) (K₁ := K₁) (K₂ := K₂)
        (bcFwdTensor (Ω := Ω) (F := F) (K₁ := K₁) (K₂ := K₂) r) =
      algebraMap (K₂ ⊗[K₁] DoubleField Ω K₁ F) (DoubleField K₁ K₂ (DoubleField Ω K₁ F)) r := by
  induction r using TensorProduct.inductionOn with
  | tmul k₂ z =>
    rw [bcFwdTensor_tmul, map_mul, (bcBwd (Ω := Ω) (F := F) (K₁ := K₁) (K₂ := K₂)).commutes k₂,
      bcBwd_constBaseMap z, algebraMap_tmul_eq]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

omit [IsAlgClosed Ω] [IsAlgClosed K₁] [IsAlgClosed K₂] in
theorem bcFwdTensor_injective [Algebra K₁ K₂] [IsScalarTower Ω K₁ K₂]
    [IsDomain (K₁ ⊗[Ω] F)] [IsDomain (K₂ ⊗[Ω] F)] [IsDomain (K₂ ⊗[K₁] DoubleField Ω K₁ F)] :
    Function.Injective (bcFwdTensor (Ω := Ω) (F := F) (K₁ := K₁) (K₂ := K₂)) :=
  fun r₁ r₂ h ↦ IsFractionRing.injective (K₂ ⊗[K₁] DoubleField Ω K₁ F)
    (DoubleField K₁ K₂ (DoubleField Ω K₁ F))
    (by rw [← bcBwd_bcFwdTensor r₁, ← bcBwd_bcFwdTensor r₂, h])

/-- Canonical `K₂`-isomorphism
`DoubleField K₁ K₂ (DoubleField Ω K₁ F) ≃ₐ[K₂] DoubleField Ω K₂ F`. -/
noncomputable def doubleFieldBaseChangeEquiv [Algebra K₁ K₂] [IsScalarTower Ω K₁ K₂]
    [IsDomain (K₁ ⊗[Ω] F)] [IsDomain (K₂ ⊗[Ω] F)] [IsDomain (K₂ ⊗[K₁] DoubleField Ω K₁ F)] :
    DoubleField K₁ K₂ (DoubleField Ω K₁ F) ≃ₐ[K₂] DoubleField Ω K₂ F := by
  let F₁ := DoubleField Ω K₁ F
  let F₂ := DoubleField Ω K₂ F
  let bwd := bcBwd (Ω := Ω) (F := F) (K₁ := K₁) (K₂ := K₂)
  let hfwdT_inj := bcFwdTensor_injective (Ω := Ω) (F := F) (K₁ := K₁) (K₂ := K₂)
  let hbwd_inj := bcBwdTensor_injective (Ω := Ω) (F := F) (K₁ := K₁) (K₂ := K₂)
  let fwd : DoubleField K₁ K₂ F₁ →ₐ[K₂] F₂ :=
    { (IsFractionRing.lift hfwdT_inj) with
      commutes' := fun k₂ ↦ by
        change IsFractionRing.lift hfwdT_inj (algebraMap (K₂ ⊗[K₁] F₁) _ (k₂ ⊗ₜ[K₁] (1 : F₁))) = _
        rw [IsFractionRing.lift_algebraMap]
        exact (bcFwdTensor_tmul k₂ (1 : F₁)).trans (by rw [map_one, mul_one]) }
  have hleft : Function.LeftInverse bwd fwd := by
    have hring : bwd.toRingHom.comp fwd.toRingHom = RingHom.id _ := by
      apply IsFractionRing.ringHom_ext (A := K₂ ⊗[K₁] F₁)
      intro r
      change bwd (IsFractionRing.lift hfwdT_inj (algebraMap (K₂ ⊗[K₁] F₁) _ r)) = _
      rw [IsFractionRing.lift_algebraMap]; exact bcBwd_bcFwdTensor r
    exact fun z ↦ RingHom.congr_fun hring z
  have hright : Function.RightInverse bwd fwd := by
    have hring : fwd.toRingHom.comp bwd.toRingHom = RingHom.id _ := by
      apply IsFractionRing.ringHom_ext (A := K₂ ⊗[Ω] F)
      intro r
      induction r using TensorProduct.inductionOn with
      | tmul k₂ x =>
        change fwd (IsFractionRing.lift hbwd_inj (algebraMap (K₂ ⊗[Ω] F) F₂ (k₂ ⊗ₜ[Ω] x))) = _
        rw [IsFractionRing.lift_algebraMap]
        change fwd (bcBwdTensor (Ω := Ω) (F := F) (K₁ := K₁) (K₂ := K₂) (k₂ ⊗ₜ[Ω] x)) = _
        rw [bcBwdTensor_tmul, map_mul, fwd.commutes k₂]
        have hr : fwd (includeRightDF K₁ K₂ F₁ (includeRightDF Ω K₁ F x)) =
            includeRightDF Ω K₂ F x := by
          change IsFractionRing.lift hfwdT_inj
            (algebraMap (K₂ ⊗[K₁] F₁) _ ((1 : K₂) ⊗ₜ[K₁] includeRightDF Ω K₁ F x)) = _
          rw [IsFractionRing.lift_algebraMap]
          exact (bcFwdTensor_tmul (1 : K₂) (includeRightDF Ω K₁ F x)).trans
            (by rw [map_one, one_mul, constBaseMap_includeRight])
        rw [hr, algebraMap_tmul_eq]; rfl
      | add a b h₁ h₂ =>
        change fwd (bwd (algebraMap (K₂ ⊗[Ω] F) F₂ (a + b))) =
          algebraMap (K₂ ⊗[Ω] F) F₂ (a + b)
        rw [map_add (algebraMap (K₂ ⊗[Ω] F) F₂), map_add bwd, map_add fwd]
        exact congrArg₂ (· + ·) h₁ h₂
    exact fun z ↦ RingHom.congr_fun hring z
  exact AlgEquiv.ofAlgHom fwd bwd (AlgHom.ext hright) (AlgHom.ext hleft)

omit [IsAlgClosed Ω] [IsAlgClosed K₁] [IsAlgClosed K₂] in
theorem doubleFieldBaseChangeEquiv_includeRight [Algebra K₁ K₂] [IsScalarTower Ω K₁ K₂]
    [IsDomain (K₁ ⊗[Ω] F)] [IsDomain (K₂ ⊗[Ω] F)] [IsDomain (K₂ ⊗[K₁] DoubleField Ω K₁ F)]
    (z : DoubleField Ω K₁ F) :
    doubleFieldBaseChangeEquiv (Ω := Ω) (F := F) (K₁ := K₁) (K₂ := K₂)
        (includeRightDF K₁ K₂ (DoubleField Ω K₁ F) z) =
      constBaseMap (F := F) (IsScalarTower.toAlgHom Ω K₁ K₂) z := by
  have h1 : doubleFieldBaseChangeEquiv (Ω := Ω) (F := F) (K₁ := K₁) (K₂ := K₂)
      (algebraMap (K₂ ⊗[K₁] DoubleField Ω K₁ F) (DoubleField K₁ K₂ (DoubleField Ω K₁ F))
        ((1 : K₂) ⊗ₜ[K₁] z)) =
      bcFwdTensor (Ω := Ω) (F := F) (K₁ := K₁) (K₂ := K₂) ((1 : K₂) ⊗ₜ[K₁] z) :=
    IsFractionRing.lift_algebraMap
      (bcFwdTensor_injective (Ω := Ω) (F := F) (K₁ := K₁) (K₂ := K₂)) ((1 : K₂) ⊗ₜ[K₁] z)
  exact h1.trans ((bcFwdTensor_tmul (1 : K₂) z).trans (by rw [map_one, one_mul]))

/-- Place base change `Place K₁ (DoubleField Ω K₁ F) → Place K₂ (DoubleField Ω K₂ F)`. -/
noncomputable def constBasePlace (hF : IsFunctionField Ω F) [Algebra K₁ K₂]
    [IsScalarTower Ω K₁ K₂] [IsDomain (K₁ ⊗[Ω] F)] [IsDomain (K₂ ⊗[Ω] F)]
    [IsDomain (K₂ ⊗[K₁] DoubleField Ω K₁ F)]
    (Q : Place K₁ (DoubleField Ω K₁ F)) : Place K₂ (DoubleField Ω K₂ F) :=
  Place.mapEquiv (doubleFieldBaseChangeEquiv (Ω := Ω) (F := F) (K₁ := K₁) (K₂ := K₂))
    (constPlace K₂ (isFunctionField_doubleField (K := K₁) hF) Q)

/-- Divisor base change `Divisor K₁ (DoubleField Ω K₁ F) →+ Divisor K₂ (DoubleField Ω K₂ F)`. -/
noncomputable def constBaseDivisor (hF : IsFunctionField Ω F) [Algebra K₁ K₂]
    [IsScalarTower Ω K₁ K₂] [IsDomain (K₁ ⊗[Ω] F)] [IsDomain (K₂ ⊗[Ω] F)]
    [IsDomain (K₂ ⊗[K₁] DoubleField Ω K₁ F)] :
    Divisor K₁ (DoubleField Ω K₁ F) →+ Divisor K₂ (DoubleField Ω K₂ F) :=
  (Finsupp.domCongr (Place.mapEquiv
      (doubleFieldBaseChangeEquiv (Ω := Ω) (F := F) (K₁ := K₁) (K₂ := K₂)))).toAddMonoidHom.comp
    (constConorm K₂ (isFunctionField_doubleField (K := K₁) hF))

omit [IsAlgClosed Ω] [IsAlgClosed K₂] in
@[simp]
theorem constBaseDivisor_ofPoint (hF : IsFunctionField Ω F) [Algebra K₁ K₂]
    [IsScalarTower Ω K₁ K₂] [IsDomain (K₁ ⊗[Ω] F)] [IsDomain (K₂ ⊗[Ω] F)]
    [IsDomain (K₂ ⊗[K₁] DoubleField Ω K₁ F)] (Q : Place K₁ (DoubleField Ω K₁ F)) :
    constBaseDivisor (K₁ := K₁) (K₂ := K₂) hF (WeilDivisor.ofPoint Q) =
      WeilDivisor.ofPoint (constBasePlace hF Q) := by
  let e := doubleFieldBaseChangeEquiv (Ω := Ω) (F := F) (K₁ := K₁) (K₂ := K₂)
  refine WeilDivisor.ext fun R ↦ ?_
  rw [constBaseDivisor, AddMonoidHom.comp_apply, constConorm_ofPoint, AddEquiv.coe_toAddMonoidHom]
  change (Finsupp.domCongr (Place.mapEquiv e) (WeilDivisor.ofPoint (constPlace K₂ _ Q))) R = _
  rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
  by_cases hR : R = constBasePlace hF Q
  · subst hR
    have hsymm : (Place.mapEquiv e).symm (constBasePlace hF Q) = constPlace K₂ _ Q :=
      (Place.mapEquiv e).symm_apply_apply _
    rw [hsymm]
    change (WeilDivisor.ofPoint (constPlace K₂ _ Q)).coeff (constPlace K₂ _ Q) = _
    rw [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_self]
  · have hne : (Place.mapEquiv e).symm R ≠ constPlace K₂ _ Q := fun h ↦
      hR (by
        change R = Place.mapEquiv e (constPlace K₂ _ Q)
        rw [← h, (Place.mapEquiv e).apply_symm_apply])
    change (WeilDivisor.ofPoint (constPlace K₂ _ Q)).coeff ((Place.mapEquiv e).symm R) = _
    rw [WeilDivisor.coeff_ofPoint_of_ne hne, WeilDivisor.coeff_ofPoint_of_ne hR]

omit [IsAlgClosed Ω] [IsAlgClosed K₂] in
theorem constBasePlace_injective (hF : IsFunctionField Ω F) [Algebra K₁ K₂]
    [IsScalarTower Ω K₁ K₂] [IsDomain (K₁ ⊗[Ω] F)] [IsDomain (K₂ ⊗[Ω] F)]
    [IsDomain (K₂ ⊗[K₁] DoubleField Ω K₁ F)] :
    Function.Injective (constBasePlace (K₁ := K₁) (K₂ := K₂) hF) :=
  (Place.mapEquiv
    (doubleFieldBaseChangeEquiv (Ω := Ω) (F := F) (K₁ := K₁) (K₂ := K₂))).injective.comp
    (constPlace_injective (isFunctionField_doubleField (K := K₁) hF))

omit [IsAlgClosed Ω] [IsAlgClosed K₂] in
theorem coeff_constBaseDivisor_of_not_mem_range (hF : IsFunctionField Ω F) [Algebra K₁ K₂]
    [IsScalarTower Ω K₁ K₂] [IsDomain (K₁ ⊗[Ω] F)] [IsDomain (K₂ ⊗[Ω] F)]
    [IsDomain (K₂ ⊗[K₁] DoubleField Ω K₁ F)] (D : Divisor K₁ (DoubleField Ω K₁ F))
    {Q : Place K₂ (DoubleField Ω K₂ F)}
    (hnot : Q ∉ Set.range (constBasePlace (K₁ := K₁) (K₂ := K₂) hF)) :
    (constBaseDivisor (K₁ := K₁) (K₂ := K₂) hF D).coeff Q = 0 := by
  let e := doubleFieldBaseChangeEquiv (Ω := Ω) (F := F) (K₁ := K₁) (K₂ := K₂)
  change (Finsupp.domCongr (Place.mapEquiv e)
    (constConorm K₂ (isFunctionField_doubleField (K := K₁) hF) D)) Q = 0
  rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
  refine coeff_constConorm_of_not_mem_range _ _ ?_
  rintro ⟨Q₁, hQ₁⟩
  apply hnot; refine ⟨Q₁, ?_⟩
  change Place.mapEquiv e (constPlace K₂ _ Q₁) = Q
  rw [hQ₁, (Place.mapEquiv e).apply_symm_apply Q]

omit [IsAlgClosed Ω] [IsAlgClosed K₂] in
theorem constBaseDivisor_nonneg (hF : IsFunctionField Ω F) [Algebra K₁ K₂]
    [IsScalarTower Ω K₁ K₂] [IsDomain (K₁ ⊗[Ω] F)] [IsDomain (K₂ ⊗[Ω] F)]
    [IsDomain (K₂ ⊗[K₁] DoubleField Ω K₁ F)] {D : Divisor K₁ (DoubleField Ω K₁ F)} (hD : 0 ≤ D) :
    0 ≤ constBaseDivisor (K₁ := K₁) (K₂ := K₂) hF D := by
  let e := doubleFieldBaseChangeEquiv (Ω := Ω) (F := F) (K₁ := K₁) (K₂ := K₂)
  intro Q
  change 0 ≤ (Finsupp.domCongr (Place.mapEquiv e)
    (constConorm K₂ (isFunctionField_doubleField (K := K₁) hF) D)) Q
  rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
  by_cases h : (Place.mapEquiv e).symm Q ∈
      Set.range (constPlace K₂ (isFunctionField_doubleField (K := K₁) hF))
  · rcases h with ⟨Q₁, hQ₁⟩
    change 0 ≤ (constConorm K₂ _ D).coeff ((Place.mapEquiv e).symm Q)
    rw [← hQ₁, coeff_constConorm_constPlace]; exact hD Q₁
  · change 0 ≤ (constConorm K₂ _ D).coeff ((Place.mapEquiv e).symm Q)
    rw [coeff_constConorm_of_not_mem_range _ _ h]

omit [IsAlgClosed Ω] [IsAlgClosed K₂] in
theorem constBaseDivisor_principal (hF : IsFunctionField Ω F) [Algebra K₁ K₂]
    [IsScalarTower Ω K₁ K₂] [IsDomain (K₁ ⊗[Ω] F)] [IsDomain (K₂ ⊗[Ω] F)]
    [IsDomain (K₂ ⊗[K₁] DoubleField Ω K₁ F)] (z : (DoubleField Ω K₁ F)ˣ) :
    constBaseDivisor (K₁ := K₁) (K₂ := K₂) hF
      (Divisor.principal (isFunctionField_doubleField (K := K₁) hF) z) =
      Divisor.principal (isFunctionField_doubleField (K := K₂) hF)
        (Units.map (constBaseMap (F := F) (IsScalarTower.toAlgHom Ω K₁ K₂)).toRingHom.toMonoidHom
          z) := by
  let e := doubleFieldBaseChangeEquiv (Ω := Ω) (F := F) (K₁ := K₁) (K₂ := K₂)
  rw [constBaseDivisor, AddMonoidHom.comp_apply, constConorm_principal]
  refine WeilDivisor.ext fun Q ↦ ?_
  change (Finsupp.domCongr (Place.mapEquiv e) _) Q = _
  rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
  change (Divisor.principal _ _).coeff ((Place.mapEquiv e).symm Q) = _
  rw [Divisor.coeff_principal, Divisor.coeff_principal, Place.mapEquiv_symm_apply, Place.ord_map,
    AlgEquiv.symm_symm]
  exact congrArg Q.ord
    (doubleFieldBaseChangeEquiv_includeRight (Ω := Ω) (F := F) (K₁ := K₁) (K₂ := K₂)
      (z : DoubleField Ω K₁ F))

omit [IsAlgClosed Ω] [IsAlgClosed K₂] in
theorem dim_constBaseDivisor (hF : IsFunctionField Ω F) [Algebra K₁ K₂]
    [IsScalarTower Ω K₁ K₂] [IsDomain (K₁ ⊗[Ω] F)] [IsDomain (K₂ ⊗[Ω] F)]
    [IsDomain (K₂ ⊗[K₁] DoubleField Ω K₁ F)] (D : Divisor K₁ (DoubleField Ω K₁ F)) :
    (constBaseDivisor (K₁ := K₁) (K₂ := K₂) hF D).dim = D.dim := by
  let e := doubleFieldBaseChangeEquiv (Ω := Ω) (F := F) (K₁ := K₁) (K₂ := K₂)
  let D' : Divisor K₂ (DoubleField K₁ K₂ (DoubleField Ω K₁ F)) :=
    constConorm K₂ (isFunctionField_doubleField (K := K₁) hF) D
  let D'' : Divisor K₂ (DoubleField Ω K₂ F) := Finsupp.domCongr (Place.mapEquiv e) D'
  have hle : D''.dim = D'.dim := by
    let eqL : riemannRochSpace D' ≃ₗ[K₂] riemannRochSpace D'' :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨e x, by
          rw [mem_riemannRochSpace_iff] at hx ⊢
          intro Q
          have h1 := hx ((Place.mapEquiv e).symm Q)
          rw [Place.mapEquiv_symm_apply, Place.valuation_map, AlgEquiv.symm_symm] at h1
          have hcoeff : D''.coeff Q = D'.coeff (Place.map e.symm Q) := by
            change (Finsupp.domCongr (Place.mapEquiv e) D') Q = _
            rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Place.mapEquiv_symm_apply]
            rfl
          rwa [hcoeff]⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨e.symm y, by
          rw [mem_riemannRochSpace_iff] at hy ⊢
          intro Q
          have h1 := hy (Place.mapEquiv e Q)
          rw [Place.mapEquiv_apply, Place.valuation_map] at h1
          have hcoeff : D''.coeff (Place.map e Q) = D'.coeff Q := by
            rw [← Place.mapEquiv_apply e Q]
            change (Finsupp.domCongr (Place.mapEquiv e) D') (Place.mapEquiv e Q) = _
            rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]; rfl
          rwa [hcoeff] at h1⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul e _ _)
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y) }
    rw [Divisor.dim_def, Divisor.dim_def]
    exact eqL.finrank_eq.symm
  exact hle.trans (dim_constConorm (K := K₂) (isFunctionField_doubleField (K := K₁) hF) D)

omit [IsAlgClosed Ω] in
theorem degree_constBaseDivisor (hF : IsFunctionField Ω F) [Algebra K₁ K₂]
    [IsScalarTower Ω K₁ K₂] [IsDomain (K₁ ⊗[Ω] F)] [IsDomain (K₂ ⊗[Ω] F)]
    [IsDomain (K₂ ⊗[K₁] DoubleField Ω K₁ F)] (D : Divisor K₁ (DoubleField Ω K₁ F)) :
    Divisor.degree (constBaseDivisor (K₁ := K₁) (K₂ := K₂) hF D) = Divisor.degree D := by
  let e := doubleFieldBaseChangeEquiv (Ω := Ω) (F := F) (K₁ := K₁) (K₂ := K₂)
  rw [constBaseDivisor, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    Divisor.degree_apply, Finsupp.domCongr_apply, Finsupp.sum_equivMapDomain]
  have h1 : ∀ Q ∈ (constConorm K₂ (isFunctionField_doubleField (K := K₁) hF) D).support,
      (constConorm K₂ (isFunctionField_doubleField (K := K₁) hF) D) Q *
        ((Place.mapEquiv e Q).degree : ℤ) =
      (constConorm K₂ (isFunctionField_doubleField (K := K₁) hF) D) Q * (Q.degree : ℤ) :=
    fun Q _ ↦ by
      rw [place_degree_eq_one (isFunctionField_doubleField (K := K₂) hF),
        place_degree_eq_one (isFunctionField_doubleField (K := K₂)
          (isFunctionField_doubleField (K := K₁) hF))]
  rw [Finsupp.sum, Finset.sum_congr rfl h1]
  rw [← degree_constConorm (K := K₂) (isFunctionField_doubleField (K := K₁) hF) D,
    Divisor.degree_apply, Finsupp.sum]

omit [IsAlgClosed Ω] [IsAlgClosed K₂] in
theorem constBasePlace_valuation (hF : IsFunctionField Ω F) [Algebra K₁ K₂]
    [IsScalarTower Ω K₁ K₂] [IsDomain (K₁ ⊗[Ω] F)] [IsDomain (K₂ ⊗[Ω] F)]
    [IsDomain (K₂ ⊗[K₁] DoubleField Ω K₁ F)] (Q : Place K₁ (DoubleField Ω K₁ F))
    (z : DoubleField Ω K₁ F) :
    (constBasePlace hF Q).valuation
      (constBaseMap (F := F) (IsScalarTower.toAlgHom Ω K₁ K₂) z) = Q.valuation z := by
  rw [constBasePlace, Place.mapEquiv_apply, Place.valuation_map,
    ← doubleFieldBaseChangeEquiv_includeRight z, AlgEquiv.symm_apply_apply,
    constPlace_valuation_includeRight]

omit [IsAlgClosed Ω] in
theorem evalAtPlace_constBasePlace_includeRight (hF : IsFunctionField Ω F) [Algebra K₁ K₂]
    [IsScalarTower Ω K₁ K₂] [IsDomain (K₁ ⊗[Ω] F)] [IsDomain (K₂ ⊗[Ω] F)]
    [IsDomain (K₂ ⊗[K₁] DoubleField Ω K₁ F)] (Q₁ : Place K₁ (DoubleField Ω K₁ F))
    {Q₂ : Place K₂ (DoubleField Ω K₂ F)} (hQ : constBasePlace (K₁ := K₁) (K₂ := K₂) hF Q₁ = Q₂)
    (t : F) (hmem : includeRightDF Ω K₂ F t ∈ Q₂.integers) :
    evalAtPlace (isFunctionField_doubleField (K := K₂) hF) Q₂ ⟨_, hmem⟩ ∈
      Set.range (algebraMap K₁ K₂) := by
  subst hQ
  have hmem₁ : includeRightDF Ω K₁ F t ∈ Q₁.integers := by
    rw [Place.mem_integers_iff, ← constBasePlace_valuation (K₁ := K₁) (K₂ := K₂) hF Q₁,
      constBaseMap_includeRight]
    exact (constBasePlace hF Q₁).mem_integers_iff.mp hmem
  let c₁ : K₁ := evalAtPlace (isFunctionField_doubleField (K := K₁) hF) Q₁ ⟨_, hmem₁⟩
  refine ⟨c₁, ?_⟩
  have hlt₁ : Q₁.valuation (includeRightDF Ω K₁ F t - includeLeftDF Ω K₁ F c₁) < 1 :=
    (evalAtPlace_eq_zero_iff (isFunctionField_doubleField (K := K₁) hF) Q₁
      (⟨includeRightDF Ω K₁ F t, hmem₁⟩ -
        ⟨includeLeftDF Ω K₁ F c₁, Q₁.algebraMap_mem_integers c₁⟩)).mp (by
      rw [map_sub, show (⟨includeLeftDF Ω K₁ F c₁, _⟩ : Q₁.integers) = algebraMap K₁ _ c₁ from rfl,
        evalAtPlace_algebraMap, sub_self])
  have hlt₂ : (constBasePlace (K₁ := K₁) (K₂ := K₂) hF Q₁).valuation
      (includeRightDF Ω K₂ F t - includeLeftDF Ω K₂ F (algebraMap K₁ K₂ c₁)) < 1 := by
    rw [← constBaseMap_includeRight (IsScalarTower.toAlgHom Ω K₁ K₂) t,
      show algebraMap K₁ K₂ c₁ = IsScalarTower.toAlgHom Ω K₁ K₂ c₁ from rfl,
      ← constBaseMap_includeLeft (IsScalarTower.toAlgHom Ω K₁ K₂) c₁, ← map_sub,
      constBasePlace_valuation]
    exact hlt₁
  have h0 := (evalAtPlace_eq_zero_iff (isFunctionField_doubleField (K := K₂) hF)
    (constBasePlace (K₁ := K₁) (K₂ := K₂) hF Q₁)
    (⟨includeRightDF Ω K₂ F t, hmem⟩ -
      ⟨includeLeftDF Ω K₂ F (algebraMap K₁ K₂ c₁),
        (constBasePlace hF Q₁).algebraMap_mem_integers _⟩)).mpr hlt₂
  rw [map_sub, show (⟨includeLeftDF Ω K₂ F (algebraMap K₁ K₂ c₁), _⟩ :
      (constBasePlace hF Q₁).integers) = algebraMap K₂ _ (algebraMap K₁ K₂ c₁) from rfl,
    evalAtPlace_algebraMap, sub_eq_zero] at h0
  exact h0.symm

theorem constBasePlace_pointPlace (hF : IsFunctionField Ω F) [Algebra K₁ K₂]
    [IsScalarTower Ω K₁ K₂] [IsDomain (K₁ ⊗[Ω] F)] [IsDomain (K₂ ⊗[Ω] F)]
    [IsDomain (K₂ ⊗[K₁] DoubleField Ω K₁ F)] (φ : F →ₐ[Ω] K₁) :
    constBasePlace (K₁ := K₁) (K₂ := K₂) hF (pointPlace hF φ) =
      pointPlace hF ((IsScalarTower.toAlgHom Ω K₁ K₂).comp φ) := by
  let σ := IsScalarTower.toAlgHom Ω K₁ K₂
  have hnc : constBasePlace (K₁ := K₁) (K₂ := K₂) hF (pointPlace hF φ) ∉
      Set.range (constPlace K₂ hF) := by
    rw [← mem_nonConstPlace_iff]
    intro r
    obtain ⟨c, rfl⟩ := exists_finsupp_tmul_basis (M := K₂) (Module.Basis.ofVectorSpace Ω F) r
    rw [Finsupp.sum, map_sum]
    refine sum_mem fun i _ ↦ ?_
    rw [algebraMap_tmul_eq]
    refine mul_mem ((constBasePlace hF (pointPlace hF φ)).algebraMap_mem_integers _) ?_
    rw [Place.mem_integers_iff, ← constBaseMap_includeRight σ, constBasePlace_valuation]
    exact (pointPlace hF φ).mem_integers_iff.mp (includeRightDF_mem_integers_pointPlace hF φ _)
  refine eq_pointPlace_of_evalAtPlace_eq hF (σ.comp φ) _ hnc fun x ↦ ?_
  have hlt : (constBasePlace hF (pointPlace hF φ)).valuation
      (includeRightDF Ω K₂ F x - includeLeftDF Ω K₂ F (σ (φ x))) < 1 := by
    rw [← constBaseMap_includeRight σ x, ← constBaseMap_includeLeft σ (φ x), ← map_sub,
      constBasePlace_valuation]
    exact (evalAtPlace_eq_zero_iff (isFunctionField_doubleField hF) (pointPlace hF φ)
      (⟨includeRightDF Ω K₁ F x, includeRightDF_mem_integers_pointPlace hF φ x⟩ -
        ⟨includeLeftDF Ω K₁ F (φ x), (pointPlace hF φ).algebraMap_mem_integers (φ x)⟩)).mp
      (by
        rw [map_sub, evalAtPlace_pointPlace_includeRight,
          show (⟨includeLeftDF Ω K₁ F (φ x), _⟩ : (pointPlace hF φ).integers) =
            algebraMap K₁ _ (φ x) from rfl, evalAtPlace_algebraMap, sub_self])
  have hmem_x : includeRightDF Ω K₂ F x ∈ (constBasePlace hF (pointPlace hF φ)).integers := by
    rw [Place.mem_integers_iff, ← constBaseMap_includeRight σ, constBasePlace_valuation]
    exact (pointPlace hF φ).mem_integers_iff.mp (includeRightDF_mem_integers_pointPlace hF φ x)
  have h0 := (evalAtPlace_eq_zero_iff (isFunctionField_doubleField hF)
    (constBasePlace hF (pointPlace hF φ))
    (⟨includeRightDF Ω K₂ F x, hmem_x⟩ -
      ⟨includeLeftDF Ω K₂ F (σ (φ x)),
        (constBasePlace hF (pointPlace hF φ)).algebraMap_mem_integers _⟩)).mpr hlt
  rw [map_sub,
    show (⟨includeLeftDF Ω K₂ F (σ (φ x)), _⟩ : (constBasePlace hF (pointPlace hF φ)).integers) =
      algebraMap K₂ _ (σ (φ x)) from rfl, evalAtPlace_algebraMap, sub_eq_zero] at h0
  exact h0

omit [IsAlgClosed Ω] in
/-- **Algebraicity criterion for base-changed places**: if `t ∈ F` is transcendental over `Ω` and
`Q : Place K₂ (DoubleField Ω K₂ F)` has either a pole at `1 ⊗ t` or its value at `1 ⊗ t` lies in
`K₁`, then `Q` lies in the range of `constBasePlace`. -/
theorem mem_range_constBasePlace_of_eval_mem (hF : IsFunctionField Ω F) [Algebra K₁ K₂]
    [IsScalarTower Ω K₁ K₂] [IsDomain (K₁ ⊗[Ω] F)] [IsDomain (K₂ ⊗[Ω] F)]
    [IsDomain (K₂ ⊗[K₁] DoubleField Ω K₁ F)] {t : F} (ht : Transcendental Ω t)
    (Q : Place K₂ (DoubleField Ω K₂ F))
    (hQ : ∀ (hmem : includeRightDF Ω K₂ F t ∈ Q.integers),
      evalAtPlace (isFunctionField_doubleField (K := K₂) hF) Q ⟨_, hmem⟩ ∈
        Set.range (algebraMap K₁ K₂)) :
    Q ∈ Set.range (constBasePlace (K₁ := K₁) (K₂ := K₂) hF) := by
  let e := doubleFieldBaseChangeEquiv (Ω := Ω) (F := F) (K₁ := K₁) (K₂ := K₂)
  let Q' : Place K₂ (DoubleField K₁ K₂ (DoubleField Ω K₁ F)) := (Place.mapEquiv e).symm Q
  suffices h' : Q' ∈ Set.range (constPlace K₂ (isFunctionField_doubleField (K := K₁) hF)) by
    rcases h' with ⟨Q₁, hQ₁⟩
    refine ⟨Q₁, ?_⟩
    change Place.mapEquiv e (constPlace K₂ _ Q₁) = Q
    rw [hQ₁]; exact (Place.mapEquiv e).apply_symm_apply Q
  by_contra hnot
  have hint := (mem_nonConstPlace_iff (isFunctionField_doubleField (K := K₁) hF) Q').mpr hnot
  have hQ_all : ∀ z : DoubleField Ω K₁ F,
      constBaseMap (F := F) (IsScalarTower.toAlgHom Ω K₁ K₂) z ∈ Q.integers := fun z ↦ by
    have h1 := hint ((1 : K₂) ⊗ₜ[K₁] z)
    rw [algebraMap_tmul_eq, map_one, one_mul] at h1
    rw [Place.mem_integers_iff] at h1 ⊢
    have h2 : Q'.valuation (includeRightDF K₁ K₂ (DoubleField Ω K₁ F) z) =
        Q.valuation (constBaseMap (F := F) (IsScalarTower.toAlgHom Ω K₁ K₂) z) := by
      dsimp only [Q']
      rw [Place.mapEquiv_symm_apply, Place.valuation_map, AlgEquiv.symm_symm,
        doubleFieldBaseChangeEquiv_includeRight z]
    rwa [h2] at h1
  have ht_mem : includeRightDF Ω K₂ F t ∈ Q.integers := by
    have := hQ_all (includeRightDF Ω K₁ F t)
    rwa [constBaseMap_includeRight] at this
  obtain ⟨c, hc⟩ := hQ ht_mem
  let z₁ : DoubleField Ω K₁ F := includeRightDF Ω K₁ F t - includeLeftDF Ω K₁ F c
  have hz₁_ne : z₁ ≠ 0 := fun h0 ↦
    transcendental_includeRightDF (K := K₁) ht
      (by rw [sub_eq_zero.mp h0]; exact isAlgebraic_algebraMap c)
  have hinv_mem := hQ_all z₁⁻¹
  have hlt : Q.valuation (constBaseMap (F := F) (IsScalarTower.toAlgHom Ω K₁ K₂) z₁) < 1 := by
    rw [map_sub, constBaseMap_includeRight, constBaseMap_includeLeft]
    exact (evalAtPlace_eq_zero_iff (isFunctionField_doubleField hF) Q
      (⟨includeRightDF Ω K₂ F t, ht_mem⟩ -
        ⟨includeLeftDF Ω K₂ F (algebraMap K₁ K₂ c), Q.algebraMap_mem_integers _⟩)).mp
      (by
        rw [map_sub, show (⟨includeLeftDF Ω K₂ F (algebraMap K₁ K₂ c), _⟩ : Q.integers) =
          algebraMap K₂ _ (algebraMap K₁ K₂ c) from rfl, evalAtPlace_algebraMap, hc, sub_self])
  have hmul : Q.valuation (constBaseMap (F := F) (IsScalarTower.toAlgHom Ω K₁ K₂) z₁) *
      Q.valuation (constBaseMap (F := F) (IsScalarTower.toAlgHom Ω K₁ K₂) z₁⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hz₁_ne, map_one, map_one]
  have hle1 : Q.valuation (constBaseMap (F := F) (IsScalarTower.toAlgHom Ω K₁ K₂) z₁⁻¹) ≤ 1 :=
    Q.mem_integers_iff.mp hinv_mem
  have hlt1 : Q.valuation (constBaseMap (F := F) (IsScalarTower.toAlgHom Ω K₁ K₂) z₁) *
      Q.valuation (constBaseMap (F := F) (IsScalarTower.toAlgHom Ω K₁ K₂) z₁⁻¹) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle1 zero_le) (by rwa [mul_one])
  rw [hmul] at hlt1
  exact lt_irrefl _ hlt1

omit [IsAlgClosed Ω] [IsAlgClosed K₂] in
theorem placeRestrictAlgHom_constBasePlace (hF : IsFunctionField Ω F) (hM : IsFunctionField Ω M)
    [Algebra K₁ K₂] [IsScalarTower Ω K₁ K₂]
    [IsDomain (K₁ ⊗[Ω] F)] [IsDomain (K₂ ⊗[Ω] F)] [IsDomain (K₁ ⊗[Ω] M)] [IsDomain (K₂ ⊗[Ω] M)]
    [IsDomain (K₂ ⊗[K₁] DoubleField Ω K₁ F)] [IsDomain (K₂ ⊗[K₁] DoubleField Ω K₁ M)]
    (f : F →ₐ[Ω] M) (P : Place K₁ (DoubleField Ω K₁ M)) :
    placeRestrictAlgHom (isFunctionField_doubleField (K := K₂) hF)
      (isFunctionField_doubleField (K := K₂) hM) (doubleMapRight (M := K₂) f)
      (constBasePlace hM P) =
      constBasePlace hF (placeRestrictAlgHom (isFunctionField_doubleField (K := K₁) hF)
        (isFunctionField_doubleField (K := K₁) hM) (doubleMapRight (M := K₁) f) P) := by
  let σ := IsScalarTower.toAlgHom Ω K₁ K₂
  have hcomm : ∀ z : DoubleField Ω K₁ F,
      doubleMapRight (M := K₂) f (constBaseMap (F := F) σ z) =
        constBaseMap (F := M) σ (doubleMapRight (M := K₁) f z) := by
    have hring : (doubleMapRight (M := K₂) f).toRingHom.comp (constBaseMap (F := F) σ).toRingHom =
        (constBaseMap (F := M) σ).toRingHom.comp (doubleMapRight (M := K₁) f).toRingHom := by
      apply IsFractionRing.ringHom_ext (A := K₁ ⊗[Ω] F)
      intro r
      induction r using TensorProduct.inductionOn with
      | tmul k x =>
        change doubleMapRight (M := K₂) f (constBaseMap (F := F) σ
          (algebraMap (K₁ ⊗[Ω] F) _ (k ⊗ₜ[Ω] x))) =
          constBaseMap (F := M) σ (doubleMapRight (M := K₁) f
            (algebraMap (K₁ ⊗[Ω] F) _ (k ⊗ₜ[Ω] x)))
        rw [constBaseMap_algebraMap_tmul, doubleMapRight_algebraMap_tmul,
          doubleMapRight_algebraMap_tmul, constBaseMap_algebraMap_tmul]
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    exact fun z ↦ RingHom.congr_fun hring z
  let eF := doubleFieldBaseChangeEquiv (Ω := Ω) (F := F) (K₁ := K₁) (K₂ := K₂)
  let _ := (doubleMapRight (M := K₂) f).toRingHom.toAlgebra
  have _ : IsScalarTower K₂ (DoubleField Ω K₂ F) (DoubleField Ω K₂ M) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((doubleMapRight (M := K₂) f).commutes c).symm
  have _ := finiteDimensional_of_isFunctionField (isFunctionField_doubleField (K := K₂) hF)
    (isFunctionField_doubleField (K := K₂) hM) (doubleMapRight (M := K₂) f)
  let _ := (doubleMapRight (M := K₁) f).toRingHom.toAlgebra
  have _ : IsScalarTower K₁ (DoubleField Ω K₁ F) (DoubleField Ω K₁ M) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((doubleMapRight (M := K₁) f).commutes c).symm
  have _ := finiteDimensional_of_isFunctionField (isFunctionField_doubleField (K := K₁) hF)
    (isFunctionField_doubleField (K := K₁) hM) (doubleMapRight (M := K₁) f)
  let Q₁ := placeRestrictAlgHom (isFunctionField_doubleField (K := K₁) hF)
    (isFunctionField_doubleField (K := K₁) hM) (doubleMapRight (M := K₁) f) P
  let Q₂ := placeRestrictAlgHom (isFunctionField_doubleField (K := K₂) hF)
    (isFunctionField_doubleField (K := K₂) hM) (doubleMapRight (M := K₂) f) (constBasePlace hM P)
  let Q₂' : Place K₂ (DoubleField K₁ K₂ (DoubleField Ω K₁ F)) := (Place.mapEquiv eF).symm Q₂
  have hQ₂'_val : ∀ z : DoubleField Ω K₁ F,
      Q₂'.valuation (includeRightDF K₁ K₂ (DoubleField Ω K₁ F) z) =
        Q₂.valuation (constBaseMap (F := F) σ z) := fun z ↦ by
    dsimp only [Q₂']
    rw [Place.mapEquiv_symm_apply, Place.valuation_map, AlgEquiv.symm_symm,
      doubleFieldBaseChangeEquiv_includeRight z]
  have hQ₂'_int : ∀ z : DoubleField Ω K₁ F,
      includeRightDF K₁ K₂ (DoubleField Ω K₁ F) z ∈ Q₂'.integers ↔ z ∈ Q₁.integers := fun z ↦ by
    rw [Place.mem_integers_iff, hQ₂'_val, ← Place.mem_integers_iff]
    constructor
    · intro hz
      have h1 := (Place.mem_integers_restrict_iff (k := K₂) (F := DoubleField Ω K₂ F)
        (constBasePlace hM P) (constBaseMap (F := F) σ z)).mp hz
      change doubleMapRight (M := K₂) f (constBaseMap (F := F) σ z) ∈
        (constBasePlace hM P).integers at h1
      rw [hcomm z, Place.mem_integers_iff, constBasePlace_valuation, ← Place.mem_integers_iff] at h1
      exact (Place.mem_integers_restrict_iff (k := K₁) (F := DoubleField Ω K₁ F) P z).mpr h1
    · intro hz
      have h1 := (Place.mem_integers_restrict_iff (k := K₁) (F := DoubleField Ω K₁ F) P z).mp hz
      change doubleMapRight (M := K₁) f z ∈ P.integers at h1
      rw [Place.mem_integers_iff, ← constBasePlace_valuation (K₁ := K₁) (K₂ := K₂) hM P,
        ← hcomm z, ← Place.mem_integers_iff] at h1
      exact (Place.mem_integers_restrict_iff (k := K₂) (F := DoubleField Ω K₂ F)
        (constBasePlace hM P) (constBaseMap (F := F) σ z)).mpr h1
  obtain ⟨π₁, _hπ₁_ne, hπ₁_ord⟩ := Q₁.exists_ne_zero_ord_eq 1
  have hπ₁_inv_not : includeRightDF K₁ K₂ (DoubleField Ω K₁ F) π₁⁻¹ ∉ Q₂'.integers := by
    rw [hQ₂'_int, Q₁.mem_integers_iff_ord_nonneg, Q₁.ord_inv, hπ₁_ord]; omega
  obtain ⟨Q', hQ'⟩ := exists_constPlace_eq_of_not_mem_integers
    (isFunctionField_doubleField (K := K₁) hF) hπ₁_inv_not
  have hQ'_eq : Q' = Q₁ := by
    refine Place.eq_of_integers_le fun z hz ↦ ?_
    have h1 : includeRightDF K₁ K₂ (DoubleField Ω K₁ F) z ∈ Q₂'.integers := by
      rw [hQ', Place.mem_integers_iff, constPlace_valuation_includeRight]
      exact Q'.mem_integers_iff.mp hz
    exact (hQ₂'_int z).mp h1
  change Q₂ = Place.mapEquiv eF (constPlace K₂ _ Q₁)
  rw [← hQ'_eq, ← hQ']
  exact ((Place.mapEquiv eF).apply_symm_apply Q₂).symm

omit [IsAlgClosed Ω] in
theorem mem_range_constBasePlace_of_restrict_mem (hF : IsFunctionField Ω F)
    (hM : IsFunctionField Ω M) [Algebra K₁ K₂] [IsScalarTower Ω K₁ K₂]
    [IsDomain (K₁ ⊗[Ω] F)] [IsDomain (K₂ ⊗[Ω] F)] [IsDomain (K₁ ⊗[Ω] M)] [IsDomain (K₂ ⊗[Ω] M)]
    [IsDomain (K₂ ⊗[K₁] DoubleField Ω K₁ F)] [IsDomain (K₂ ⊗[K₁] DoubleField Ω K₁ M)]
    (f : F →ₐ[Ω] M) (P : Place K₂ (DoubleField Ω K₂ M))
    (hP : placeRestrictAlgHom (isFunctionField_doubleField (K := K₂) hF)
      (isFunctionField_doubleField (K := K₂) hM) (doubleMapRight (M := K₂) f) P ∈
        Set.range (constBasePlace (K₁ := K₁) (K₂ := K₂) hF)) :
    P ∈ Set.range (constBasePlace (K₁ := K₁) (K₂ := K₂) hM) := by
  obtain ⟨t, ht⟩ := hF.exists_transcendental
  have hft : Transcendental Ω (f t) := by
    rw [transcendental_iff] at ht ⊢
    intro p hp
    apply ht p
    apply f.injective
    rw [map_zero, ← hp, Polynomial.aeval_algHom_apply]; rfl
  refine mem_range_constBasePlace_of_eval_mem hM hft P fun hmem ↦ ?_
  rcases hP with ⟨Q₁, hQ₁⟩
  let _ := (doubleMapRight (M := K₂) f).toRingHom.toAlgebra
  have _ : IsScalarTower K₂ (DoubleField Ω K₂ F) (DoubleField Ω K₂ M) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((doubleMapRight (M := K₂) f).commutes c).symm
  have _ := finiteDimensional_of_isFunctionField (isFunctionField_doubleField (K := K₂) hF)
    (isFunctionField_doubleField (K := K₂) hM) (doubleMapRight (M := K₂) f)
  let Q₂ := placeRestrictAlgHom (isFunctionField_doubleField (K := K₂) hF)
    (isFunctionField_doubleField (K := K₂) hM) (doubleMapRight (M := K₂) f) P
  have hmemQ₂ : includeRightDF Ω K₂ F t ∈ Q₂.integers := by
    refine (Place.mem_integers_restrict_iff (k := K₂) (F := DoubleField Ω K₂ F) P
      (includeRightDF Ω K₂ F t)).mpr ?_
    change doubleMapRight (M := K₂) f (includeRightDF Ω K₂ F t) ∈ P.integers
    rwa [doubleMapRight_includeRight]
  obtain ⟨c₁, hc₁⟩ :=
    evalAtPlace_constBasePlace_includeRight (K₁ := K₁) (K₂ := K₂) hF Q₁ hQ₁ t hmemQ₂
  refine ⟨c₁, ?_⟩
  have hlt₂ : Q₂.valuation (includeRightDF Ω K₂ F t -
      includeLeftDF Ω K₂ F (algebraMap K₁ K₂ c₁)) < 1 :=
    (evalAtPlace_eq_zero_iff (isFunctionField_doubleField (K := K₂) hF) Q₂
      (⟨includeRightDF Ω K₂ F t, hmemQ₂⟩ -
        ⟨includeLeftDF Ω K₂ F (algebraMap K₁ K₂ c₁), Q₂.algebraMap_mem_integers _⟩)).mp (by
      rw [map_sub, show (⟨includeLeftDF Ω K₂ F (algebraMap K₁ K₂ c₁), _⟩ : Q₂.integers) =
        algebraMap K₂ _ (algebraMap K₁ K₂ c₁) from rfl, evalAtPlace_algebraMap, ← hc₁, sub_self])
  have hltP : P.valuation (includeRightDF Ω K₂ M (f t) -
      includeLeftDF Ω K₂ M (algebraMap K₁ K₂ c₁)) < 1 := by
    have hval := Place.valuation_algebraMap_restrict (k := K₂) (F := DoubleField Ω K₂ F) (P' := P)
      (includeRightDF Ω K₂ F t - includeLeftDF Ω K₂ F (algebraMap K₁ K₂ c₁))
    change P.valuation (doubleMapRight (M := K₂) f _) = Q₂.valuation _ ^ _ at hval
    rw [map_sub, doubleMapRight_includeRight,
      show doubleMapRight (M := K₂) f (includeLeftDF Ω K₂ F (algebraMap K₁ K₂ c₁)) =
        includeLeftDF Ω K₂ M (algebraMap K₁ K₂ c₁) from
          (doubleMapRight (M := K₂) f).commutes _] at hval
    rw [hval]
    exact pow_lt_one₀ zero_le hlt₂ (Place.ramificationIdx_pos _ _).ne'
  have h0 := (evalAtPlace_eq_zero_iff (isFunctionField_doubleField (K := K₂) hM) P
    (⟨includeRightDF Ω K₂ M (f t), hmem⟩ -
      ⟨includeLeftDF Ω K₂ M (algebraMap K₁ K₂ c₁), P.algebraMap_mem_integers _⟩)).mpr hltP
  rw [map_sub, show (⟨includeLeftDF Ω K₂ M (algebraMap K₁ K₂ c₁), _⟩ : P.integers) =
      algebraMap K₂ _ (algebraMap K₁ K₂ c₁) from rfl, evalAtPlace_algebraMap, sub_eq_zero] at h0
  exact h0.symm

omit [IsAlgClosed K₂] in
theorem constBasePlace_constPlace (hF : IsFunctionField Ω F) [Algebra K₁ K₂]
    [IsScalarTower Ω K₁ K₂] [IsDomain (K₁ ⊗[Ω] F)] [IsDomain (K₂ ⊗[Ω] F)]
    [IsDomain (K₂ ⊗[K₁] DoubleField Ω K₁ F)] (Q : Place Ω F) :
    constBasePlace (K₁ := K₁) (K₂ := K₂) hF (constPlace K₁ hF Q) = constPlace K₂ hF Q := by
  let σ := IsScalarTower.toAlgHom Ω K₁ K₂
  have hQ₁ : constBasePlace (K₁ := K₁) (K₂ := K₂) hF (constPlace K₁ hF Q) ∈
      Set.range (constPlace K₂ hF) := by
    obtain ⟨πQ, _hπQ_ne, hπQ_ord⟩ := Q.exists_ne_zero_ord_eq 1
    have hnot : includeRightDF Ω K₂ F πQ⁻¹ ∉
        (constBasePlace (K₁ := K₁) (K₂ := K₂) hF (constPlace K₁ hF Q)).integers := by
      rw [Place.mem_integers_iff, ← constBaseMap_includeRight σ, constBasePlace_valuation,
        constPlace_valuation_includeRight, ← Place.mem_integers_iff,
        Q.mem_integers_iff_ord_nonneg, Q.ord_inv, hπQ_ord]; omega
    obtain ⟨Q', hQ'⟩ := exists_constPlace_eq_of_not_mem_integers hF hnot
    exact ⟨Q', hQ'.symm⟩
  rcases hQ₁ with ⟨Q', hQ'⟩
  have hQ'_eq : Q' = Q := by
    refine Place.eq_of_integers_le fun x hx ↦ ?_
    have h1 : includeRightDF Ω K₂ F x ∈
        (constBasePlace (K₁ := K₁) (K₂ := K₂) hF (constPlace K₁ hF Q)).integers := by
      rw [← hQ', Place.mem_integers_iff, constPlace_valuation_includeRight]
      exact Q'.mem_integers_iff.mp hx
    rw [Place.mem_integers_iff, ← constBaseMap_includeRight σ, constBasePlace_valuation,
      constPlace_valuation_includeRight, ← Place.mem_integers_iff] at h1
    exact h1
  rw [← hQ', hQ'_eq]

omit [IsAlgClosed K₂] in
theorem constBaseDivisor_constConorm (hF : IsFunctionField Ω F) [Algebra K₁ K₂]
    [IsScalarTower Ω K₁ K₂] [IsDomain (K₁ ⊗[Ω] F)] [IsDomain (K₂ ⊗[Ω] F)]
    [IsDomain (K₂ ⊗[K₁] DoubleField Ω K₁ F)] (D : Divisor Ω F) :
    constBaseDivisor (K₁ := K₁) (K₂ := K₂) hF (constConorm K₁ hF D) = constConorm K₂ hF D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | single Q n =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul, map_zsmul,
      constConorm_ofPoint, constBaseDivisor_ofPoint, constBasePlace_constPlace, constConorm_ofPoint]

omit [IsAlgClosed K] in
theorem isRiemannRochDivisor_constConorm (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)]
    {W : Divisor Ω F} (hW : W.IsRiemannRochDivisor (genus Ω F)) :
    (constConorm K hF W).IsRiemannRochDivisor (genus Ω F) := by
  let hE := isFunctionField_doubleField (K := K) hF
  let hexE := isIntegrallyClosedIn_doubleField (K := K) hF
  obtain ⟨W', hW'⟩ := exists_isRiemannRochDivisor hE hexE
  rw [genus_doubleField (K := K) hF] at hW'
  have hRR := Divisor.isRiemannRochDivisor_iff.mp hW' (constConorm K hF W)
  rw [dim_constConorm, degree_constConorm,
    hW.dim_eq hF isIntegrallyClosedIn_of_isAlgClosed,
    hW.degree_eq hF isIntegrallyClosedIn_of_isAlgClosed] at hRR
  have hdim1 : 1 ≤ (W' - constConorm K hF W).dim := by omega
  have hdeg0 : Divisor.degree (W' - constConorm K hF W) = 0 := by
    rw [Divisor.degree_sub, hW'.degree_eq hE hexE, degree_constConorm,
      hW.degree_eq hF isIntegrallyClosedIn_of_isAlgClosed, sub_self]
  obtain ⟨z, hz⟩ :=
    (Divisor.one_le_dim_iff_exists_principal_eq_of_degree_eq_zero hE hdeg0).mp hdim1
  have hlin : (Place.orderSystem hE).LinearlyEquivalent W' (constConorm K hF W) :=
    (Divisor.linearlyEquivalent_iff hE).mpr ⟨z, hz⟩
  exact hW'.of_linearlyEquivalent hE hlin


end BaseChange

end PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity
