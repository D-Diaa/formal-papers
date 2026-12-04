module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import PaperLib.Algebra.CentralSimple.ReducedCharpoly
public import PaperLib.RingTheory.IntegralClosure.IntegralOrder.BaseChangeOrder
public import TauCeti.RingTheory.IntegralOrder.Maximal

import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.SimpleRing.Congr
import PaperLib.Algebra.CentralSimple.ReducedTrace
import PaperLib.NumberTheory.GlobalBrauerAdmissibility.HasseMaassSchilling
import PaperLib.RingTheory.IntegralOrder.LocalCommutatorApprox
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Weak Approximation for `SL₁(A)` over `ℚ`

Establishes local order unit stability modulo maximal-ideal powers and proves weak approximation
for the reduced norm-one group `SL₁(A)` at any finite set of finite places of `ℚ`, combining
local Nakayama–Matsushima commutator approximation (`LocalCommutatorApprox`) with global weak
approximation in `ℚ` (`HasseMaassSchilling`), under standard Lean axioms.

## Main results
* `PaperLib.IntegralOrder.exists_norm_one_weak_approx_rat`: weak approximation for `SL₁(A)` at any
  finite set of finite places of `ℚ`.
* `PaperLib.IntegralOrder.exists_pow_maximalIdeal_mul_le_localBaseChangeOrder`,
  `PaperLib.IntegralOrder.mem_localBaseChangeOrder_of_nat_smul_mem_and_notMem`: local-order
  denominator-clearing and integrality helpers over `ℚ`.

## References
* M. Eichler, *Über die Idealklassenzahl hyperkomplexer Systeme*, Math. Z. 43 (1938), 481–494.
* I. Reiner, *Maximal Orders*, LMS Monogr. 28, Oxford Univ. Press, 2003, §34.
-/

public section

open Polynomial Matrix Module IsDedekindDomain NumberField IsDiscreteValuationRing
open TauCeti TauCeti.Algebra TauCeti.IntegralOrder
open scoped TensorProduct ValuativeRel IsLocalRing Pointwise commutatorElement

namespace PaperLib.IntegralOrder

section WeakApproxRat

/-- The `ℚ`-algebra structure on `v.adicCompletion ℚ` induced by the adic completion of `𝓞 ℚ`,
matching the instance used by `localBaseChangeOrder`. -/
noncomputable local instance instAlgebraRatAdicCompletion (v : HeightOneSpectrum (𝓞 ℚ)) :
    Algebra ℚ (v.adicCompletion ℚ) :=
  HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v

private theorem mul_ideal_pow_smul_right_of_pow_mul_mem
    {E B : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Ring B] [Algebra E B] (Λ : Subalgebra 𝒪[E] B) {k e : ℕ} {u x : B}
    (hu : u ∈ (𝓂[E] ^ (k + e)) • Subalgebra.toSubmodule Λ)
    (hx : ∀ r ∈ 𝓂[E] ^ e, (r : 𝒪[E]) • x ∈ Subalgebra.toSubmodule Λ) :
    u * x ∈ (𝓂[E] ^ k) • Subalgebra.toSubmodule Λ := by
  rw [pow_add, mul_smul] at hu
  refine Submodule.smul_induction_on hu (fun r hr z hz ↦ ?_) (fun _ _ ha hb ↦ by
    rw [add_mul]; exact Submodule.add_mem _ ha hb)
  rw [smul_mul_assoc]
  have hzx : z * x ∈ Λ := by
    refine Submodule.smul_induction_on hz (fun r₂ hr₂ y₂ hy₂ ↦ ?_) (fun _ _ ha hb ↦ by
      rw [add_mul]; exact Λ.add_mem ha hb)
    have hr₂' : ((r₂ : 𝒪[E]) • y₂) * x = y₂ * ((r₂ : 𝒪[E]) • x) := by
      rw [smul_mul_assoc, mul_smul_comm]
    rw [hr₂']; exact Λ.mul_mem hy₂ (hx r₂ hr₂)
  exact Submodule.smul_mem_smul hr hzx

private theorem mul_ideal_pow_smul_left_of_pow_mul_mem
    {E B : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Ring B] [Algebra E B] (Λ : Subalgebra 𝒪[E] B) {k e : ℕ} {x u : B}
    (hx : ∀ r ∈ 𝓂[E] ^ e, (r : 𝒪[E]) • x ∈ Subalgebra.toSubmodule Λ)
    (hu : u ∈ (𝓂[E] ^ (k + e)) • Subalgebra.toSubmodule Λ) :
    x * u ∈ (𝓂[E] ^ k) • Subalgebra.toSubmodule Λ := by
  rw [pow_add, mul_smul] at hu
  refine Submodule.smul_induction_on hu (fun r hr z hz ↦ ?_) (fun _ _ ha hb ↦ by
    rw [mul_add]; exact Submodule.add_mem _ ha hb)
  rw [mul_smul_comm]
  have hxz : x * z ∈ Λ := by
    refine Submodule.smul_induction_on hz (fun r₂ hr₂ y₂ hy₂ ↦ ?_) (fun _ _ ha hb ↦ by
      rw [mul_add]; exact Λ.add_mem ha hb)
    rw [mul_smul_comm, ← smul_mul_assoc]
    exact Λ.mul_mem (hx r₂ hr₂) hy₂
  exact Submodule.smul_mem_smul hr hxz

private theorem mul_mem_ideal_smul_left {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (Λ : Subalgebra R B) (I : Ideal R) {x u : B} (hx : x ∈ Λ)
    (hu : u ∈ I • Subalgebra.toSubmodule Λ) : x * u ∈ I • Subalgebra.toSubmodule Λ := by
  refine Submodule.smul_induction_on hu (fun r hr y hy ↦ ?_) (fun _ _ ha hb ↦ by
    rw [mul_add]; exact Submodule.add_mem _ ha hb)
  rw [mul_smul_comm]; exact Submodule.smul_mem_smul hr (Λ.mul_mem hx hy)

private theorem exists_isUnit_one_add_of_mem_maximalIdeal_pow
    {E B : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Ring B] [Algebra E B] {Λ : Subalgebra 𝒪[E] B} (hΛ : TauCeti.IntegralOrder.IsOrder E Λ)
    {k : ℕ} (hk : 1 ≤ k) {δ : B}
    (hδ : δ ∈ (𝓂[E] ^ k) • Subalgebra.toSubmodule Λ) :
    ∃ u : Λˣ, (u : B) = 1 + δ ∧
      ((↑u⁻¹ : B) - 1) ∈ (𝓂[E] ^ k) • Subalgebra.toSubmodule Λ := by
  have hδ1 : δ ∈ 𝓂[E] • Subalgebra.toSubmodule Λ :=
    Submodule.smul_mono_left (Ideal.pow_le_self (by omega)) hδ
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  have hϖ_span : 𝓂[E] = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hδ_varpi : ∃ y : Λ, δ = ϖ • (y : B) := by
    rw [hϖ_span] at hδ1
    refine Submodule.smul_induction_on hδ1 (fun r hr x hx ↦ ?_) ?_
    · obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hr
      exact ⟨⟨q • x, Λ.smul_mem hx q⟩, by
        change (ϖ * q) • x = ϖ • (q • x); rw [mul_smul]⟩
    · rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
      exact ⟨y₁ + y₂, by change ϖ • (y₁ : B) + ϖ • (y₂ : B) = ϖ • ((y₁ + y₂ : Λ) : B); simp⟩
  obtain ⟨y, hy⟩ := hδ_varpi
  have hy_int : IsIntegral 𝒪[E] y := by
    have hyB : IsIntegral 𝒪[E] (y : B) := hΛ.isIntegral y.2
    exact (isIntegral_algHom_iff (Λ.val.restrictScalars 𝒪[E]) Subtype.val_injective).mp hyB
  obtain ⟨Q, hQ_mon, hQ_eval⟩ := hy_int
  let m := Q.natDegree
  let z : Λ := 1 + ϖ • y
  have hz_eq : (z : B) = 1 + δ := by
    change (1 : B) + (ϖ • y : Λ).1 = 1 + δ; rw [hy]; rfl
  let R : 𝒪[E][X] := ∑ j ∈ Finset.range (m + 1), C (Q.coeff j * ϖ ^ (m - j)) * (X - 1) ^ j
  have hR_eval : Polynomial.aeval z R = 0 := by
    simp only [R, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, map_sub,
      map_one]
    have hz1 : z - 1 = ϖ • y := by simp [z]
    simp_rw [hz1, smul_pow, Algebra.smul_def]
    have hsum : (∑ j ∈ Finset.range (m + 1),
        (algebraMap 𝒪[E] Λ (Q.coeff j) * algebraMap 𝒪[E] Λ ϖ ^ (m - j)) *
          (algebraMap 𝒪[E] Λ (ϖ ^ j) * y ^ j)) =
        algebraMap 𝒪[E] Λ (ϖ ^ m) * Polynomial.aeval y Q := by
      rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Algebra.smul_def, ← map_pow, ← map_mul,
        ← mul_assoc (algebraMap 𝒪[E] Λ (Q.coeff j * ϖ ^ (m - j))), ← map_mul,
        show Q.coeff j * ϖ ^ (m - j) * ϖ ^ j = ϖ ^ m * Q.coeff j by
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hjm, mul_comm],
        map_mul, mul_assoc]
    rw [hsum, Polynomial.aeval_def, hQ_eval, mul_zero]
  have hdvd : X ∣ R - C (R.eval 0) :=
    Polynomial.X_dvd_iff.mpr (by
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_zero_eq_eval_zero,
        sub_self])
  obtain ⟨R₁, hR₁⟩ := hdvd
  have hR_eq : R = C (R.eval 0) + X * R₁ := eq_add_of_sub_eq' hR₁
  have hR0_ev : R.eval 0 = (-1 : 𝒪[E]) ^ m + ∑ j ∈ Finset.range m,
      Q.coeff j * ϖ ^ (m - j) * (-1 : 𝒪[E]) ^ j := by
    have hev : ∀ s : Finset ℕ, ∀ f : ℕ → (𝒪[E])[X],
        (∑ j ∈ s, f j).eval 0 = ∑ j ∈ s, (f j).eval 0 := fun s f ↦ by
      change Polynomial.evalRingHom 0 (∑ j ∈ s, f j) = ∑ j ∈ s, Polynomial.evalRingHom 0 (f j)
      exact map_sum (Polynomial.evalRingHom 0) f s
    dsimp only [R]
    rw [hev]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one, zero_sub]
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
      show Q.coeff m = 1 from hQ_mon.leadingCoeff, one_mul, add_comm]
  have hsum_mem : (∑ j ∈ Finset.range m, Q.coeff j * ϖ ^ (m - j) * (-1 : 𝒪[E]) ^ j) ∈ 𝓂[E] :=
    Ideal.sum_mem _ fun j hj ↦ by
      have hjm : j < m := Finset.mem_range.mp hj
      have hsub : 1 ≤ m - j := by omega
      have hϖ_m : ϖ ∈ 𝓂[E] := hϖ_span ▸ Ideal.subset_span (Set.mem_singleton ϖ)
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hϖ_m _ hsub))
  have hR0_unit : IsUnit (R.eval 0) := by
    rw [← not_not (a := IsUnit _), ← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal,
      ← IsLocalRing.residue_eq_zero_iff, hR0_ev, map_add,
      (IsLocalRing.residue_eq_zero_iff _).mpr hsum_mem, add_zero, map_pow, map_neg, map_one]
    exact pow_ne_zero m (neg_ne_zero.mpr one_ne_zero)
  obtain ⟨u₀, hu₀⟩ := hR0_unit
  let w : Λ := -(((u₀⁻¹ : 𝒪[E]ˣ) : 𝒪[E]) • Polynomial.aeval z R₁)
  have hw_mul : z * w = 1 := by
    have h0 : algebraMap 𝒪[E] Λ (R.eval 0) + z * Polynomial.aeval z R₁ = 0 := by
      have := congrArg (Polynomial.aeval z) hR_eq
      rw [hR_eval, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at this
      exact this.symm
    have h1 : z * Polynomial.aeval z R₁ = -algebraMap 𝒪[E] Λ (R.eval 0) :=
      eq_neg_of_add_eq_zero_right h0
    calc z * w
        = -(z * (((u₀⁻¹ : 𝒪[E]ˣ) : 𝒪[E]) • Polynomial.aeval z R₁)) :=
          Subtype.ext (by simp only [w, MulMemClass.coe_mul, NegMemClass.coe_neg, _root_.mul_neg])
      _ = -(((u₀⁻¹ : 𝒪[E]ˣ) : 𝒪[E]) • (z * Polynomial.aeval z R₁)) := by
          rw [mul_smul_comm]
      _ = -(((u₀⁻¹ : 𝒪[E]ˣ) : 𝒪[E]) • (-algebraMap 𝒪[E] Λ (R.eval 0))) := by rw [h1]
      _ = ((u₀⁻¹ : 𝒪[E]ˣ) : 𝒪[E]) • algebraMap 𝒪[E] Λ (R.eval 0) := by rw [smul_neg, neg_neg]
      _ = algebraMap 𝒪[E] Λ (((u₀⁻¹ : 𝒪[E]ˣ) : 𝒪[E]) * (u₀ : 𝒪[E])) := by
          rw [Algebra.smul_def, map_mul, hu₀]
      _ = 1 := by
          have : (((u₀⁻¹ : 𝒪[E]ˣ) : 𝒪[E]) * (u₀ : 𝒪[E])) = 1 := by
            exact_mod_cast Units.inv_mul u₀
          rw [this, map_one]
  have hw_comm : Commute z (Polynomial.aeval z R₁) := by
    clear w hw_mul hR_eq hR₁
    induction R₁ using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add]; exact hp.add_right hq
    | monomial n a =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X]
      exact (Algebra.commute_algebraMap_right a z).mul_right (Commute.pow_right rfl n)
  have hw_mul' : w * z = 1 := by
    have : w * z = z * w := by
      have h1 : (Polynomial.aeval z R₁) * z = z * Polynomial.aeval z R₁ := hw_comm.symm.eq
      calc w * z = -((((u₀⁻¹ : 𝒪[E]ˣ) : 𝒪[E]) • Polynomial.aeval z R₁) * z) :=
            Subtype.ext (by
              simp only [w, MulMemClass.coe_mul, NegMemClass.coe_neg, _root_.neg_mul])
        _ = -(((u₀⁻¹ : 𝒪[E]ˣ) : 𝒪[E]) • ((Polynomial.aeval z R₁) * z)) := by
            rw [smul_mul_assoc]
        _ = -(((u₀⁻¹ : 𝒪[E]ˣ) : 𝒪[E]) • (z * Polynomial.aeval z R₁)) := by rw [h1]
        _ = -(z * (((u₀⁻¹ : 𝒪[E]ˣ) : 𝒪[E]) • Polynomial.aeval z R₁)) := by
            rw [← mul_smul_comm]
        _ = z * w :=
            Subtype.ext (by
              simp only [w, MulMemClass.coe_mul, NegMemClass.coe_neg, _root_.mul_neg])
    rw [this, hw_mul]
  let u : Λˣ := ⟨z, w, hw_mul, hw_mul'⟩
  refine ⟨u, hz_eq, ?_⟩
  have hinv_diff : (↑u⁻¹ : B) - 1 = -((↑u⁻¹ : B) * δ) := by
    have hmul : (↑u⁻¹ : B) * (u : B) = 1 := congrArg (fun t : Λ ↦ (t : B)) (Units.inv_mul u)
    rw [hz_eq, mul_add, mul_one] at hmul
    exact eq_neg_of_add_eq_zero_left (by
      calc (↑u⁻¹ : B) - 1 + (↑u⁻¹ : B) * δ = ((↑u⁻¹ : B) + (↑u⁻¹ : B) * δ) - 1 := by abel
        _ = 1 - 1 := by rw [hmul]
        _ = 0 := sub_self 1)
  rw [hinv_diff]
  exact Submodule.neg_mem _ (mul_mem_ideal_smul_left Λ (𝓂[E] ^ k) (u⁻¹ : Λˣ).1.2 hδ)

private noncomputable def localBaseChangeOrderInt
    {A : Type*} [Ring A] [Algebra ℚ A]
    (v : HeightOneSpectrum (𝓞 ℚ)) (Λ : Subalgebra (𝓞 ℚ) A) :
    Subalgebra 𝒪[v.adicCompletion ℚ] ((v.adicCompletion ℚ) ⊗[ℚ] A) where
  carrier := (localBaseChangeOrder ℚ v Λ : Set ((v.adicCompletion ℚ) ⊗[ℚ] A))
  mul_mem' ha hb := (localBaseChangeOrder ℚ v Λ).mul_mem ha hb
  one_mem' := (localBaseChangeOrder ℚ v Λ).one_mem
  add_mem' ha hb := (localBaseChangeOrder ℚ v Λ).add_mem ha hb
  zero_mem' := (localBaseChangeOrder ℚ v Λ).zero_mem
  algebraMap_mem' r := by
    let r' := v.integerEquivAdicCompletionIntegers r
    have hr : algebraMap 𝒪[v.adicCompletion ℚ] ((v.adicCompletion ℚ) ⊗[ℚ] A) r =
        algebraMap (v.adicCompletionIntegers ℚ) ((v.adicCompletion ℚ) ⊗[ℚ] A) r' := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        ← algebraMap_smul (v.adicCompletion ℚ) r,
        ← algebraMap_smul (v.adicCompletion ℚ) r']
      congr 1; exact (v.coe_integerEquivAdicCompletionIntegers r).symm
    rw [hr]
    exact (localBaseChangeOrder ℚ v Λ).algebraMap_mem r'

private lemma module_finite_of_ringEquiv
    {R₁ R₂ M₁ M₂ : Type*} [Ring R₁] [Ring R₂] [AddCommGroup M₁] [AddCommGroup M₂]
    [Module R₁ M₁] [Module R₂ M₂]
    (eR : R₁ ≃+* R₂) (eM : M₁ ≃+ M₂)
    (hsmul : ∀ (r : R₁) (m : M₁), eM (r • m) = eR r • eM m)
    (h : Module.Finite R₁ M₁) : Module.Finite R₂ M₂ := by
  classical
  obtain ⟨s, hs⟩ := @Module.Finite.fg_top R₁ M₁ _ _ _ h
  refine Module.finite_def.mpr ⟨s.image eM, eq_top_iff.mpr fun y _ ↦ ?_⟩
  have hx : eM.symm y ∈ Submodule.span R₁ (s : Set M₁) := by rw [hs]; trivial
  have hmem : eM (eM.symm y) ∈ Submodule.span R₂ ((s.image eM : Finset M₂) : Set M₂) := by
    refine Submodule.span_induction (p := fun x _ ↦
        eM x ∈ Submodule.span R₂ ((s.image eM : Finset M₂) : Set M₂))
      (fun x hx ↦ Submodule.subset_span (Finset.mem_image_of_mem eM hx))
      (by simp)
      (fun x₁ x₂ _ _ h1 h2 ↦ by rw [map_add]; exact Submodule.add_mem _ h1 h2)
      (fun r x _ hx ↦ by rw [hsmul]; exact Submodule.smul_mem _ (eR r) hx) hx
  simpa using hmem

private theorem isOrder_localBaseChangeOrderInt
    {A : Type*} [Ring A] [Algebra ℚ A]
    (v : HeightOneSpectrum (𝓞 ℚ)) {Λ : Subalgebra (𝓞 ℚ) A}
    (hΛ : TauCeti.IntegralOrder.IsOrder ℚ Λ) :
    TauCeti.IntegralOrder.IsOrder (v.adicCompletion ℚ) (localBaseChangeOrderInt v Λ) := by
  have hord := isOrder_localBaseChangeOrder ℚ v hΛ
  have hfin : Module.Finite (v.adicCompletionIntegers ℚ) (localBaseChangeOrder ℚ v Λ) :=
    hord.finite
  let eM : localBaseChangeOrder ℚ v Λ ≃+ localBaseChangeOrderInt v Λ :=
    { toFun x := ⟨x.1, x.2⟩
      invFun x := ⟨x.1, x.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  have hfg : Module.Finite 𝒪[v.adicCompletion ℚ] (localBaseChangeOrderInt v Λ) :=
    module_finite_of_ringEquiv
      (h := hfin)
      v.integerEquivAdicCompletionIntegers.symm eM
      (fun r x ↦ Subtype.ext <| by
        have hcoe : ((r : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) =
            ((v.integerEquivAdicCompletionIntegers.symm r : 𝒪[v.adicCompletion ℚ]) :
              v.adicCompletion ℚ) := by simp
        change ((r : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) •
            (x : (v.adicCompletion ℚ) ⊗[ℚ] A) =
          ((v.integerEquivAdicCompletionIntegers.symm r : 𝒪[v.adicCompletion ℚ]) :
            v.adicCompletion ℚ) • (x : (v.adicCompletion ℚ) ⊗[ℚ] A)
        rw [hcoe])
  exact (TauCeti.IntegralOrder.isOrder_iff (F := v.adicCompletion ℚ)
    (Λ := localBaseChangeOrderInt v Λ)).mpr ⟨hfg, hord.span_eq_top⟩

/-- Given an `𝒪 ℚ`-order `Λ ⊆ A`, a finite place `v`, and `x ∈ ℚ_v ⊗_ℚ A`, some power of
`𝓂[ℚ_v]` clears `x` into `localBaseChangeOrder ℚ v Λ`. -/
theorem exists_pow_maximalIdeal_mul_le_localBaseChangeOrder
    (A : Type*) [Ring A] [Algebra ℚ A]
    (Λ : Subalgebra (𝓞 ℚ) A) (hΛ : TauCeti.IntegralOrder.IsOrder ℚ Λ)
    (v : HeightOneSpectrum (𝓞 ℚ)) (x : (v.adicCompletion ℚ) ⊗[ℚ] A) :
    ∃ e : ℕ, ∀ r ∈ 𝓂[v.adicCompletion ℚ] ^ e,
      (r : 𝒪[v.adicCompletion ℚ]) • x ∈ Subalgebra.toSubmodule (localBaseChangeOrder ℚ v Λ) := by
  let E := v.adicCompletion ℚ
  let Λv := localBaseChangeOrderInt v Λ
  have hΛv_ord : TauCeti.IntegralOrder.IsOrder E Λv := isOrder_localBaseChangeOrderInt v hΛ
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  have hϖ_span : 𝓂[E] = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hclear : ∃ c : 𝒪[E], c ≠ 0 ∧ (c : E) • x ∈ Λv := by
    have hx : x ∈ Submodule.span E (Λv : Set (E ⊗[ℚ] A)) := by
      rw [hΛv_ord.span_eq_top]; trivial
    refine Submodule.span_induction
      (fun a ha ↦ ⟨1, one_ne_zero, by simpa using ha⟩) ⟨1, one_ne_zero, by simp⟩
      (fun a b _ _ ⟨ca, hca0, hca⟩ ⟨cb, hcb0, hcb⟩ ↦
        ⟨ca * cb, mul_ne_zero hca0 hcb0, by
          have h1 : ((ca * cb : 𝒪[E]) : E) • (a + b) =
              cb • ((ca : E) • a) + ca • ((cb : E) • b) := by
            rw [Subring.coe_mul, smul_add, mul_smul, mul_smul, smul_comm (ca : E) (cb : E) a,
              ← algebraMap_smul E cb, ← algebraMap_smul E ca]; rfl
          rw [h1]; exact Λv.add_mem (Λv.smul_mem hca cb) (Λv.smul_mem hcb ca)⟩)
      (fun e a _ ⟨ca, hca0, hca⟩ ↦ by
        obtain ⟨num, den, hden, hfrac⟩ := IsFractionRing.div_surjective (A := 𝒪[E]) e
        have hden0 : den ≠ 0 := nonZeroDivisors.ne_zero hden
        have hdenE : (den : E) ≠ 0 := fun h ↦ hden0 (Subtype.ext h)
        refine ⟨den * ca, mul_ne_zero hden0 hca0, ?_⟩
        have h1 : ((den * ca : 𝒪[E]) : E) • (e • a) = num • ((ca : E) • a) := by
          rw [smul_smul, ← algebraMap_smul E num, smul_smul, ← hfrac, Subring.coe_mul]
          congr 1; change (den : E) * (ca : E) * ((num : E) / (den : E)) = (num : E) * (ca : E)
          field_simp [hdenE]
        rw [h1]; exact Λv.smul_mem hca num) hx
  obtain ⟨c, hc0, hc⟩ := hclear
  obtain ⟨e, u, hcu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc0 hϖ
  refine ⟨e, fun r hr ↦ ?_⟩
  rw [hϖ_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hr
  obtain ⟨q, rfl⟩ := hr
  have heq : (ϖ ^ e * q) • x = (q * ((u⁻¹ : 𝒪[E]ˣ) : 𝒪[E])) • ((c : E) • x) := by
    have hcoe : (c : E) = ((u : 𝒪[E]) : E) * (ϖ : E) ^ e := by
      rw [hcu, Subring.coe_mul, Subring.coe_pow]
    have hinv : (((u⁻¹ : 𝒪[E]ˣ) : 𝒪[E]) : E) * ((u : 𝒪[E]) : E) = 1 := by
      exact_mod_cast congrArg Subtype.val (Units.inv_mul u)
    rw [← algebraMap_smul E (ϖ ^ e * q), ← algebraMap_smul E (q * ((u⁻¹ : 𝒪[E]ˣ) : 𝒪[E])),
      smul_smul, map_mul, map_mul, map_pow, hcoe]
    congr 1
    change (ϖ : E) ^ e * (q : E) =
      ((q : E) * (((u⁻¹ : 𝒪[E]ˣ) : 𝒪[E]) : E)) * (((u : 𝒪[E]) : E) * (ϖ : E) ^ e)
    calc (ϖ : E) ^ e * (q : E)
        = (q : E) * (1 * (ϖ : E) ^ e) := by ring
      _ = (q : E) * (((((u⁻¹ : 𝒪[E]ˣ) : 𝒪[E]) : E) * ((u : 𝒪[E]) : E)) * (ϖ : E) ^ e) := by
          rw [hinv]
      _ = ((q : E) * (((u⁻¹ : 𝒪[E]ˣ) : 𝒪[E]) : E)) * (((u : 𝒪[E]) : E) * (ϖ : E) ^ e) := by
          ring
  rw [heq]; exact Λv.smul_mem hc _

private theorem exists_pow_maximalIdeal_le_span_nat
    (v : HeightOneSpectrum (𝓞 ℚ)) {N : ℕ} (hN : 0 < N) :
    ∃ e : ℕ, 𝓂[v.adicCompletion ℚ] ^ e ≤ Ideal.span {(N : 𝒪[v.adicCompletion ℚ])} := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[v.adicCompletion ℚ]
  have hN0 : (N : 𝒪[v.adicCompletion ℚ]) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  obtain ⟨e, u, hNu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hN0 hϖ
  refine ⟨e, fun r hr ↦ ?_⟩
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at hr
  obtain ⟨q, rfl⟩ := hr
  rw [Ideal.mem_span_singleton]
  refine ⟨((u⁻¹ : 𝒪[v.adicCompletion ℚ]ˣ) : 𝒪[v.adicCompletion ℚ]) * q, ?_⟩
  have h1 : (u : 𝒪[v.adicCompletion ℚ]) * ((u⁻¹ : 𝒪[v.adicCompletion ℚ]ˣ) : 𝒪[v.adicCompletion ℚ]) =
      1 := Units.mul_inv u
  calc ϖ ^ e * q
      = ((u : 𝒪[v.adicCompletion ℚ]) * ((u⁻¹ : 𝒪[v.adicCompletion ℚ]ˣ) : 𝒪[v.adicCompletion ℚ])) *
          (ϖ ^ e * q) := by rw [h1, one_mul]
    _ = ((u : 𝒪[v.adicCompletion ℚ]) * ϖ ^ e) *
          (((u⁻¹ : 𝒪[v.adicCompletion ℚ]ˣ) : 𝒪[v.adicCompletion ℚ]) * q) := by ring
    _ = (N : 𝒪[v.adicCompletion ℚ]) *
          (((u⁻¹ : 𝒪[v.adicCompletion ℚ]ˣ) : 𝒪[v.adicCompletion ℚ]) * q) := by rw [← hNu]

/-- Every finite place `v` of `ℚ` is generated by a rational prime `p : ℕ`. -/
private theorem exists_prime_asIdeal_eq_span_rat (v : HeightOneSpectrum (𝓞 ℚ)) :
    ∃ p : ℕ, Nat.Prime p ∧ v.asIdeal = Ideal.span {(p : 𝓞 ℚ)} := by
  let e := Rat.ringOfIntegersEquiv
  let I : Ideal ℤ := v.asIdeal.map e.toRingHom
  have hI_prime : I.IsPrime := Ideal.map_isPrime_of_equiv e
  have hI_ne : I ≠ ⊥ := fun hbot ↦ v.ne_bot (eq_bot_iff.mpr fun x hx ↦ by
    have h1 : e x ∈ I := Ideal.mem_map_of_mem e.toRingHom hx
    rw [hbot, Ideal.mem_bot] at h1
    exact Ideal.mem_bot.mpr (e.injective (h1.trans (map_zero e).symm)))
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal I
  have hg_ne : g ≠ 0 := fun h0 ↦ hI_ne (by rw [hg, h0, Ideal.span_singleton_eq_bot])
  have hg_prime : Prime g :=
    (Ideal.span_singleton_prime hg_ne).mp (by convert hI_prime using 1; exact hg.symm)
  refine ⟨g.natAbs, Int.prime_iff_natAbs_prime.mp hg_prime, ?_⟩
  have hI_eq : I = Ideal.span {(g.natAbs : ℤ)} := by
    rw [hg, Ideal.span_singleton_eq_span_singleton]; exact Int.associated_natAbs g
  ext x
  constructor
  · intro hx
    have h1 : e x ∈ I := Ideal.mem_map_of_mem e.toRingHom hx
    rw [hI_eq, Ideal.mem_span_singleton] at h1
    obtain ⟨c, hc⟩ := h1
    exact Ideal.mem_span_singleton.mpr
      ⟨e.symm c, e.injective (by simpa [map_mul, map_natCast] using hc)⟩
  · intro hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
    have h1 : e ((g.natAbs : 𝓞 ℚ) * c) ∈ I := by
      rw [hI_eq, Ideal.mem_span_singleton]; exact ⟨e c, by simp⟩
    rcases (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp h1 with ⟨y, hy, hyx⟩
    exact e.injective hyx ▸ hy

private theorem exists_nat_mul_mem_integer_completion_forall
    {T : Finset (HeightOneSpectrum (𝓞 ℚ))} {ι : Type*} [Finite ι]
    (c : ∀ v ∈ T, ι → v.adicCompletion ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ v (hv : v ∈ T) (j : ι),
      (D : v.adicCompletion ℚ) * c v hv j ∈ 𝒪[v.adicCompletion ℚ] := by
  classical
  have hex : ∀ p : {v // v ∈ T} × ι,
      ∃ m : ℕ, 0 < m ∧ (m : p.1.1.adicCompletion ℚ) * c p.1.1 p.1.2 p.2 ∈
        𝒪[p.1.1.adicCompletion ℚ] := fun ⟨⟨v, hv⟩, j⟩ ↦ by
    obtain ⟨q, hq, hv_span⟩ := exists_prime_asIdeal_eq_span_rat v
    have hq_val : Valued.v (q : v.adicCompletion ℚ) = WithZero.exp (-1) := by
      have hle1 : Valued.v (q : v.adicCompletion ℚ) ≤ WithZero.exp (-1) := by
        have h1 : (q : 𝓞 ℚ) ∈ v.asIdeal ^ 1 := by
          rw [pow_one, hv_span]; exact Ideal.subset_span rfl
        simpa [map_natCast] using (v.mem_asIdeal_pow_iff_valued_algebraMap_le (K := ℚ)).mp h1
      have hnot2 : ¬ Valued.v (q : v.adicCompletion ℚ) ≤ WithZero.exp (-2) := fun hle2 ↦ by
        have hmem2 : (q : 𝓞 ℚ) ∈ v.asIdeal ^ 2 :=
          (v.mem_asIdeal_pow_iff_valued_algebraMap_le (K := ℚ)).mpr
            (by simpa [map_natCast] using hle2)
        rw [hv_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem2
        obtain ⟨d, hd⟩ := hmem2
        have h1 := congrArg Rat.ringOfIntegersEquiv hd
        simp only [map_natCast, map_mul, map_pow] at h1
        nlinarith [Nat.le_of_dvd hq.pos
          (Int.natCast_dvd_natCast.mp ⟨Rat.ringOfIntegersEquiv d, h1⟩), hq.two_le]
      obtain ⟨l, hl⟩ := WithZero.ne_zero_iff_exists.mp
        ((Valuation.ne_zero_iff (Valued.v (R := v.adicCompletion ℚ))).mpr
          (Nat.cast_ne_zero.mpr hq.ne_zero))
      rw [← hl] at hle1 hnot2 ⊢
      have h1 : Multiplicative.toAdd l ≤ -1 := WithZero.coe_le_coe.mp hle1
      have h2 : ¬ Multiplicative.toAdd l ≤ -2 := fun h ↦ hnot2 (WithZero.coe_le_coe.mpr h)
      exact congrArg WithZero.coe
        (Multiplicative.toAdd.injective (by omega : Multiplicative.toAdd l = -1))
    obtain ⟨m, hm⟩ : ∃ m : ℕ,
        Valued.v (q : v.adicCompletion ℚ) ^ m * Valued.v (c v hv j) ≤ 1 := by
      by_cases hc0 : Valued.v (c v hv j) = 0
      · exact ⟨0, by simp [hc0]⟩
      · obtain ⟨l, hl⟩ := WithZero.ne_zero_iff_exists.mp hc0
        by_cases hneg : Multiplicative.toAdd l ≤ 0
        · refine ⟨0, ?_⟩
          rw [pow_zero, one_mul, ← hl]
          exact WithZero.coe_le_coe.mpr hneg
        · refine ⟨(Multiplicative.toAdd l).natAbs, ?_⟩
          rw [hq_val, ← hl]
          change (WithZero.coe (Multiplicative.ofAdd (-1)) : WithZero (Multiplicative ℤ)) ^
            (Multiplicative.toAdd l).natAbs * WithZero.coe l ≤ WithZero.coe 1
          rw [← WithZero.coe_pow, ← WithZero.coe_mul, WithZero.coe_le_coe]
          change (Multiplicative.toAdd l).natAbs • (-1 : ℤ) + Multiplicative.toAdd l ≤ 0
          rw [nsmul_eq_mul]
          omega
    refine ⟨q ^ m, pow_pos hq.pos m, ?_⟩
    have hval : Valued.v (((q ^ m : ℕ) : v.adicCompletion ℚ) * c v hv j) ≤ 1 := by
      rw [Nat.cast_pow, map_mul, map_pow]; exact hm
    let z : 𝒪[v.adicCompletion ℚ] :=
      v.integerEquivAdicCompletionIntegers.symm ⟨_, hval⟩
    have hz : (z : v.adicCompletion ℚ) = ((q ^ m : ℕ) : v.adicCompletion ℚ) * c v hv j := by
      rw [← v.coe_integerEquivAdicCompletionIntegers, RingEquiv.apply_symm_apply]
    exact hz ▸ z.prop
  choose mf hmf_pos hmf_mem using hex
  let instFin : Fintype ({v // v ∈ T} × ι) := @instFintypeProd _ _ _ (Fintype.ofFinite ι)
  let D : ℕ := (@Finset.univ ({v // v ∈ T} × ι) instFin).prod mf
  have hD_pos : 0 < D := Finset.prod_pos (s := @Finset.univ ({v // v ∈ T} × ι) instFin)
    fun p _ ↦ hmf_pos p
  refine ⟨D, hD_pos, fun v hv j ↦ ?_⟩
  obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem mf
    (s := @Finset.univ ({v // v ∈ T} × ι) instFin) (@Finset.mem_univ _ instFin (⟨v, hv⟩, j))
  rw [show D = mf (⟨v, hv⟩, j) * q from hq, Nat.cast_mul,
    mul_comm (mf (⟨v, hv⟩, j) : v.adicCompletion ℚ), mul_assoc]
  exact (𝒪[v.adicCompletion ℚ]).mul_mem (natCast_mem _ q) (hmf_mem (⟨v, hv⟩, j))

private theorem exists_global_unit_approx_single
    (A : Type*) [Ring A] [Algebra ℚ A] [Algebra.IsCentral ℚ A] [IsSimpleRing A]
    [FiniteDimensional ℚ A] (Λ : Subalgebra (𝓞 ℚ) A) (hΛ : TauCeti.IntegralOrder.IsOrder ℚ Λ)
    {T : Finset (HeightOneSpectrum (𝓞 ℚ))} (hT : T.Nonempty)
    (u : ∀ v ∈ T, ((v.adicCompletion ℚ) ⊗[ℚ] A)ˣ) (K : ℕ) :
    ∃ a : Aˣ, ∀ v (hv : v ∈ T),
      (((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (a : A)) - (u v hv : _) ∈
        (𝓂[v.adicCompletion ℚ] ^ K) • Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ)) ∧
      (((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (↑a⁻¹ : A)) - (↑(u v hv)⁻¹ : _) ∈
        (𝓂[v.adicCompletion ℚ] ^ K) • Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ)) := by
  classical
  let b := Module.finBasis ℚ A
  let c : ∀ v ∈ T, Fin (Module.finrank ℚ A) → v.adicCompletion ℚ := fun v hv j ↦
    (b.baseChange (v.adicCompletion ℚ)).repr (u v hv : (v.adicCompletion ℚ) ⊗[ℚ] A) j
  obtain ⟨D, hD_pos, hD_mem⟩ := exists_nat_mul_mem_integer_completion_forall c
  have hex_b : ∀ p : {v // v ∈ T} × Fin (Module.finrank ℚ A), ∃ eb : ℕ,
      ∀ r ∈ 𝓂[p.1.1.adicCompletion ℚ] ^ eb, (r : 𝒪[p.1.1.adicCompletion ℚ]) •
        ((1 : p.1.1.adicCompletion ℚ) ⊗ₜ[ℚ] b p.2) ∈
          Subalgebra.toSubmodule (localBaseChangeOrderInt p.1.1 Λ) := fun p ↦
    exists_pow_maximalIdeal_mul_le_localBaseChangeOrder A Λ hΛ p.1.1
      ((1 : p.1.1.adicCompletion ℚ) ⊗ₜ[ℚ] b p.2)
  have hex_uinv : ∀ p : {v // v ∈ T}, ∃ eu : ℕ,
      ∀ r ∈ 𝓂[p.1.adicCompletion ℚ] ^ eu, (r : 𝒪[p.1.adicCompletion ℚ]) •
        (↑(u p.1 p.2)⁻¹ : (p.1.adicCompletion ℚ) ⊗[ℚ] A) ∈
          Subalgebra.toSubmodule (localBaseChangeOrderInt p.1 Λ) := fun p ↦
    exists_pow_maximalIdeal_mul_le_localBaseChangeOrder A Λ hΛ p.1 (↑(u p.1 p.2)⁻¹ : _)
  have hex_D : ∀ p : {v // v ∈ T}, ∃ eD : ℕ,
      𝓂[p.1.adicCompletion ℚ] ^ eD ≤ Ideal.span {(D : 𝒪[p.1.adicCompletion ℚ])} := fun p ↦
    exists_pow_maximalIdeal_le_span_nat p.1 hD_pos
  choose eb heb using hex_b
  choose eu heu using hex_uinv
  choose eD heD using hex_D
  let K₂ : ℕ := max 1 K + Finset.univ.sup eu
  let K₁ : ℕ := K₂ + Finset.univ.sup eu
  let M : ℕ := K₁ + Finset.univ.sup eb + Finset.univ.sup eD
  have happrox_j : ∀ j : Fin (Module.finrank ℚ A), ∃ q : ℚ,
      ∀ v (hv : v ∈ T), ∃ δ : 𝒪[v.adicCompletion ℚ],
        δ ∈ 𝓂[v.adicCompletion ℚ] ^ M ∧
        algebraMap ℚ (v.adicCompletion ℚ) q - c v hv j = (δ : v.adicCompletion ℚ) / D := by
    intro j
    let αj : ∀ v : HeightOneSpectrum (𝓞 ℚ), 𝒪[v.adicCompletion ℚ] := fun v ↦
      if hv : v ∈ T then ⟨(D : v.adicCompletion ℚ) * c v hv j, hD_mem v hv j⟩ else 0
    obtain ⟨q₀, hq₀_int, hq₀_sub, _⟩ :=
      Algebra.exists_weak_approx_finite_and_infinite ℚ T αj M zero_lt_one
    refine ⟨q₀ / D, fun v hv ↦ ?_⟩
    let δ : 𝒪[v.adicCompletion ℚ] :=
      ⟨algebraMap ℚ (v.adicCompletion ℚ) q₀, hq₀_int v hv⟩ - αj v
    refine ⟨δ, hq₀_sub v hv, ?_⟩
    have hD_ne : (D : v.adicCompletion ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    have hα_val : (αj v : v.adicCompletion ℚ) = (D : v.adicCompletion ℚ) * c v hv j := by
      simp [αj, hv]
    have hδ_val : (δ : v.adicCompletion ℚ) =
        algebraMap ℚ (v.adicCompletion ℚ) q₀ - (D : v.adicCompletion ℚ) * c v hv j := by
      change algebraMap ℚ (v.adicCompletion ℚ) q₀ - (αj v : v.adicCompletion ℚ) = _
      rw [hα_val]
    rw [map_div₀, map_natCast, hδ_val, sub_div, mul_div_cancel_left₀ _ hD_ne]
  choose q hq using happrox_j
  let a₀ : A := ∑ j, q j • b j
  have ha₀_diff : ∀ v (hv : v ∈ T),
      ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] a₀) - (u v hv : _) ∈
        (𝓂[v.adicCompletion ℚ] ^ K₁) • Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ) := by
    intro v hv
    let E := v.adicCompletion ℚ
    have hsum : ((1 : E) ⊗ₜ[ℚ] a₀) - (u v hv : _) =
        ∑ j, (algebraMap ℚ E (q j) - c v hv j) • ((1 : E) ⊗ₜ[ℚ] b j) := by
      conv_lhs => rhs; rw [← (b.baseChange E).sum_repr (u v hv : _)]
      simp only [a₀, TensorProduct.tmul_sum, TensorProduct.tmul_smul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← algebraMap_smul E (q j), Basis.baseChange_apply, sub_smul]
    rw [hsum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    obtain ⟨δ, hδ_mem, hδ_eq⟩ := hq j v hv
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
    have hϖ_span : 𝓂[E] = Ideal.span {ϖ} :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
    let eb_v := eb (⟨v, hv⟩, j)
    let eD_v := eD ⟨v, hv⟩
    have hleb : eb_v ≤ Finset.univ.sup eb := Finset.le_sup (Finset.mem_univ _)
    have hleD : eD_v ≤ Finset.univ.sup eD := Finset.le_sup (Finset.mem_univ _)
    have hδ_le : δ ∈ 𝓂[E] ^ (K₁ + eb_v + eD_v) :=
      Ideal.pow_le_pow_right (by dsimp only [M]; omega) hδ_mem
    rw [hϖ_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hδ_le
    obtain ⟨t, ht⟩ := hδ_le
    have hϖeD : ϖ ^ eD_v ∈ Ideal.span {(D : 𝒪[E])} := by
      apply heD ⟨v, hv⟩
      rw [hϖ_span, Ideal.span_singleton_pow]
      exact Ideal.subset_span (Set.mem_singleton _)
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hϖeD
    have hD_ne : (D : E) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    have hcoeff : (δ : E) / D = ((ϖ ^ K₁ * (s * t) : 𝒪[E]) : E) * (ϖ ^ eb_v : E) := by
      have hδE : (δ : E) = (ϖ : E) ^ K₁ * (ϖ : E) ^ eb_v * ((ϖ : E) ^ eD_v * (t : E)) := by
        have h1 := congrArg (fun z : 𝒪[E] ↦ (z : E)) ht
        simp only [Subring.coe_mul, Subring.coe_pow, pow_add] at h1
        rw [h1]; ring
      have hsE : (ϖ : E) ^ eD_v = (D : E) * (s : E) := by
        have h1 := congrArg (fun z : 𝒪[E] ↦ (z : E)) hs
        simpa only [Subring.coe_mul, Subring.coe_pow, Subring.coe_natCast] using h1
      rw [hδE, hsE, Subring.coe_mul, Subring.coe_mul, Subring.coe_pow]
      field_simp [hD_ne]
    have h1 : (ϖ ^ K₁ * (s * t)) ∈ 𝓂[E] ^ K₁ := by
      rw [hϖ_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact ⟨s * t, rfl⟩
    have h2 : (ϖ ^ eb_v) • ((1 : E) ⊗ₜ[ℚ] b j) ∈
        Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ) := by
      apply heb (⟨v, hv⟩, j)
      rw [hϖ_span, Ideal.span_singleton_pow]
      exact Ideal.subset_span (Set.mem_singleton _)
    have hsm : ((ϖ ^ K₁ * (s * t) : 𝒪[E]) : E) • ((ϖ : E) ^ eb_v • ((1 : E) ⊗ₜ[ℚ] b j)) =
        (ϖ ^ K₁ * (s * t) : 𝒪[E]) • ((ϖ ^ eb_v : 𝒪[E]) • ((1 : E) ⊗ₜ[ℚ] b j)) := by
      have hL : ((ϖ ^ K₁ * (s * t) : 𝒪[E]) : E) • ((ϖ : E) ^ eb_v • ((1 : E) ⊗ₜ[ℚ] b j)) =
          (ϖ ^ K₁ * (s * t) : 𝒪[E]) • ((ϖ : E) ^ eb_v • ((1 : E) ⊗ₜ[ℚ] b j)) := rfl
      have hR : (ϖ : E) ^ eb_v • ((1 : E) ⊗ₜ[ℚ] b j) =
          (ϖ ^ eb_v : 𝒪[E]) • ((1 : E) ⊗ₜ[ℚ] b j) := by
        rw [← Subring.coe_pow]; rfl
      rw [hL, hR]
    rw [hδ_eq, hcoeff, mul_smul, hsm]
    exact Submodule.smul_mem_smul h1 h2
  have hunit_loc : ∀ v (hv : v ∈ T),
      ∃ wv : (localBaseChangeOrderInt v Λ)ˣ,
        (wv : (v.adicCompletion ℚ) ⊗[ℚ] A) =
          (↑(u v hv)⁻¹ : _) * ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] a₀) ∧
        ((↑wv⁻¹ : (v.adicCompletion ℚ) ⊗[ℚ] A) - 1) ∈
          (𝓂[v.adicCompletion ℚ] ^ K₂) •
            Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ) := by
    intro v hv
    let E := v.adicCompletion ℚ
    let Λv := localBaseChangeOrderInt v Λ
    have hΛv_ord : TauCeti.IntegralOrder.IsOrder E Λv := isOrder_localBaseChangeOrderInt v hΛ
    have hdelta_mem : (↑(u v hv)⁻¹ : E ⊗[ℚ] A) * (((1 : E) ⊗ₜ[ℚ] a₀) - (u v hv : _)) ∈
        (𝓂[E] ^ K₂) • Subalgebra.toSubmodule Λv := by
      refine mul_ideal_pow_smul_left_of_pow_mul_mem Λv (e := Finset.univ.sup eu) (fun r hr ↦
        heu ⟨v, hv⟩ r (Ideal.pow_le_pow_right (Finset.le_sup (Finset.mem_univ _)) hr)) ?_
      change _ ∈ (𝓂[v.adicCompletion ℚ] ^ (K₂ + Finset.univ.sup eu)) •
        Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ)
      exact ha₀_diff v hv
    obtain ⟨wv, hwv_eq, hwv_inv⟩ :=
      exists_isUnit_one_add_of_mem_maximalIdeal_pow hΛv_ord
        (by dsimp only [K₂]; exact le_trans (le_max_left 1 K) (Nat.le_add_right _ _)) hdelta_mem
    refine ⟨wv, ?_, hwv_inv⟩
    rw [hwv_eq, mul_sub, Units.inv_mul, add_sub_cancel]
  obtain ⟨v₀, hv₀⟩ := hT
  obtain ⟨wv₀, hwv₀_eq, _⟩ := hunit_loc v₀ hv₀
  have hunit_a₀ : IsUnit a₀ := by
    rw [TauCeti.Algebra.isUnit_iff_reducedNorm_ne_zero ℚ a₀]
    intro h0
    let E₀ := v₀.adicCompletion ℚ
    have hnorm0 : TauCeti.Algebra.reducedNorm E₀ (E₀ ⊗[ℚ] A) ((1 : E₀) ⊗ₜ[ℚ] a₀) = 0 := by
      rw [TauCeti.Algebra.reducedNorm_includeRight, h0, map_zero]
    have hunit_v₀ : IsUnit ((1 : E₀) ⊗ₜ[ℚ] a₀) := by
      have heq : (1 : E₀) ⊗ₜ[ℚ] a₀ = (u v₀ hv₀ : E₀ ⊗[ℚ] A) * (wv₀ : E₀ ⊗[ℚ] A) := by
        rw [hwv₀_eq, ← mul_assoc, Units.mul_inv, one_mul]
      rw [heq]
      exact (u v₀ hv₀).isUnit.mul
        (Units.map (localBaseChangeOrderInt v₀ Λ).val.toMonoidHom wv₀).isUnit
    have hne : TauCeti.Algebra.reducedNorm E₀ (E₀ ⊗[ℚ] A) ((1 : E₀) ⊗ₜ[ℚ] a₀) ≠ 0 :=
      (TauCeti.Algebra.isUnit_iff_reducedNorm_ne_zero E₀ _).mp hunit_v₀
    exact hne hnorm0
  obtain ⟨a, ha⟩ := hunit_a₀
  refine ⟨a, fun v hv ↦ ⟨?_, ?_⟩⟩
  · rw [ha]
    exact Submodule.smul_mono_left (Ideal.pow_le_pow_right (by dsimp only [K₁, K₂]; omega))
      (ha₀_diff v hv)
  · obtain ⟨wv, hwv_eq, hwv_inv⟩ := hunit_loc v hv
    let E := v.adicCompletion ℚ
    let Λv := localBaseChangeOrderInt v Λ
    have hinv_eq : ((1 : E) ⊗ₜ[ℚ] (↑a⁻¹ : A)) = (↑wv⁻¹ : E ⊗[ℚ] A) * (↑(u v hv)⁻¹ : E ⊗[ℚ] A) := by
      have hm1 : ((1 : E) ⊗ₜ[ℚ] (a : A)) * ((1 : E) ⊗ₜ[ℚ] (↑a⁻¹ : A)) = 1 := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Units.mul_inv]; rfl
      have hm2 : ((↑wv⁻¹ : E ⊗[ℚ] A) * (↑(u v hv)⁻¹ : E ⊗[ℚ] A)) * ((1 : E) ⊗ₜ[ℚ] (a : A)) = 1 := by
        have ha' : (1 : E) ⊗ₜ[ℚ] (a : A) = (u v hv : E ⊗[ℚ] A) * (wv : E ⊗[ℚ] A) := by
          rw [ha, hwv_eq, ← mul_assoc, Units.mul_inv, one_mul]
        rw [ha', mul_assoc, ← mul_assoc (↑(u v hv)⁻¹ : E ⊗[ℚ] A), Units.inv_mul, one_mul]
        exact congrArg (fun t : Λv ↦ (t : E ⊗[ℚ] A)) (Units.inv_mul wv)
      calc ((1 : E) ⊗ₜ[ℚ] (↑a⁻¹ : A))
          = (((↑wv⁻¹ : E ⊗[ℚ] A) * (↑(u v hv)⁻¹ : E ⊗[ℚ] A)) * ((1 : E) ⊗ₜ[ℚ] (a : A))) *
              ((1 : E) ⊗ₜ[ℚ] (↑a⁻¹ : A)) := by rw [hm2, one_mul]
        _ = (↑wv⁻¹ : E ⊗[ℚ] A) * (↑(u v hv)⁻¹ : E ⊗[ℚ] A) := by rw [mul_assoc, hm1, mul_one]
    rw [hinv_eq, show (↑wv⁻¹ : E ⊗[ℚ] A) * (↑(u v hv)⁻¹ : E ⊗[ℚ] A) - (↑(u v hv)⁻¹ : E ⊗[ℚ] A) =
        ((↑wv⁻¹ : E ⊗[ℚ] A) - 1) * (↑(u v hv)⁻¹ : E ⊗[ℚ] A) by rw [sub_mul, one_mul]]
    exact Submodule.smul_mono_left (Ideal.pow_le_pow_right (le_max_right 1 K))
      (mul_ideal_pow_smul_right_of_pow_mul_mem Λv (e := Finset.univ.sup eu) hwv_inv fun r hr ↦
        heu ⟨v, hv⟩ r (Ideal.pow_le_pow_right (Finset.le_sup (Finset.mem_univ _)) hr))

private theorem tmul_mul_sub_mul_mem_pow_smul
    (A : Type*) [Ring A] [Algebra ℚ A]
    (Λ : Subalgebra (𝓞 ℚ) A) (_hΛ : TauCeti.IntegralOrder.IsOrder ℚ Λ)
    (T : Finset (HeightOneSpectrum (𝓞 ℚ)))
    {x₁ x₂ : A} {y : ∀ v ∈ T, ((v.adicCompletion ℚ) ⊗[ℚ] A) × ((v.adicCompletion ℚ) ⊗[ℚ] A)}
    {k e₁ e₂ : ℕ}
    (hx₁ : ∀ v ∈ T, ∀ r ∈ 𝓂[v.adicCompletion ℚ] ^ e₁,
      (r : 𝒪[v.adicCompletion ℚ]) • ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] x₁) ∈
        Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ))
    (hy₂ : ∀ v (hv : v ∈ T), ∀ r ∈ 𝓂[v.adicCompletion ℚ] ^ e₂,
      (r : 𝒪[v.adicCompletion ℚ]) • (y v hv).2 ∈
        Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ))
    (h1 : ∀ v (hv : v ∈ T), ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] x₁) - (y v hv).1 ∈
      (𝓂[v.adicCompletion ℚ] ^ (k + e₂)) • Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ))
    (h2 : ∀ v (hv : v ∈ T), ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] x₂) - (y v hv).2 ∈
      (𝓂[v.adicCompletion ℚ] ^ (k + e₁)) • Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ)) :
    ∀ v (hv : v ∈ T),
      ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (x₁ * x₂)) - ((y v hv).1 * (y v hv).2) ∈
        (𝓂[v.adicCompletion ℚ] ^ k) • Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ) := by
  intro v hv
  have hrew : ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (x₁ * x₂)) - ((y v hv).1 * (y v hv).2) =
      ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] x₁) * (((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] x₂) - (y v hv).2) +
      (((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] x₁) - (y v hv).1) * (y v hv).2 := by
    rw [mul_sub, sub_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]; abel
  rw [hrew]
  exact Submodule.add_mem _
    (mul_ideal_pow_smul_left_of_pow_mul_mem _ (hx₁ v hv) (h2 v hv))
    (mul_ideal_pow_smul_right_of_pow_mul_mem _ (h1 v hv) (hy₂ v hv))

private theorem exists_commutator_approx_single
    (A : Type*) [Ring A] [Algebra ℚ A] [Algebra.IsCentral ℚ A] [IsSimpleRing A]
    [FiniteDimensional ℚ A] (Λ : Subalgebra (𝓞 ℚ) A) (hΛ : TauCeti.IntegralOrder.IsOrder ℚ Λ)
    {T : Finset (HeightOneSpectrum (𝓞 ℚ))} (hT : T.Nonempty)
    (a_v b_v : ∀ v ∈ T, ((v.adicCompletion ℚ) ⊗[ℚ] A)ˣ) (k : ℕ) :
    ∃ a b : Aˣ, ∀ v (hv : v ∈ T),
      ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (⁅a, b⁆ : Aˣ).1) - (⁅a_v v hv, b_v v hv⁆ : _).1 ∈
        (𝓂[v.adicCompletion ℚ] ^ k) • Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ) := by
  classical
  have hex_ea : ∀ p : {v // v ∈ T}, ∃ e : ℕ, ∀ r ∈ 𝓂[p.1.adicCompletion ℚ] ^ e,
      (r : 𝒪[p.1.adicCompletion ℚ]) • (a_v p.1 p.2 : (p.1.adicCompletion ℚ) ⊗[ℚ] A) ∈
        Subalgebra.toSubmodule (localBaseChangeOrderInt p.1 Λ) := fun p ↦
    exists_pow_maximalIdeal_mul_le_localBaseChangeOrder A Λ hΛ p.1 (a_v p.1 p.2 : _)
  have hex_eai : ∀ p : {v // v ∈ T}, ∃ e : ℕ, ∀ r ∈ 𝓂[p.1.adicCompletion ℚ] ^ e,
      (r : 𝒪[p.1.adicCompletion ℚ]) • (↑(a_v p.1 p.2)⁻¹ : (p.1.adicCompletion ℚ) ⊗[ℚ] A) ∈
        Subalgebra.toSubmodule (localBaseChangeOrderInt p.1 Λ) := fun p ↦
    exists_pow_maximalIdeal_mul_le_localBaseChangeOrder A Λ hΛ p.1 (↑(a_v p.1 p.2)⁻¹ : _)
  have hex_eb : ∀ p : {v // v ∈ T}, ∃ e : ℕ, ∀ r ∈ 𝓂[p.1.adicCompletion ℚ] ^ e,
      (r : 𝒪[p.1.adicCompletion ℚ]) • (b_v p.1 p.2 : (p.1.adicCompletion ℚ) ⊗[ℚ] A) ∈
        Subalgebra.toSubmodule (localBaseChangeOrderInt p.1 Λ) := fun p ↦
    exists_pow_maximalIdeal_mul_le_localBaseChangeOrder A Λ hΛ p.1 (b_v p.1 p.2 : _)
  have hex_ebi : ∀ p : {v // v ∈ T}, ∃ e : ℕ, ∀ r ∈ 𝓂[p.1.adicCompletion ℚ] ^ e,
      (r : 𝒪[p.1.adicCompletion ℚ]) • (↑(b_v p.1 p.2)⁻¹ : (p.1.adicCompletion ℚ) ⊗[ℚ] A) ∈
        Subalgebra.toSubmodule (localBaseChangeOrderInt p.1 Λ) := fun p ↦
    exists_pow_maximalIdeal_mul_le_localBaseChangeOrder A Λ hΛ p.1 (↑(b_v p.1 p.2)⁻¹ : _)
  choose ea hea using hex_ea
  choose eai heai using hex_eai
  choose eb heb using hex_eb
  choose ebi hebi using hex_ebi
  let eL : ℕ := max (Finset.univ.sup ea) (max (Finset.univ.sup eai)
    (max (Finset.univ.sup eb) (Finset.univ.sup ebi)))
  obtain ⟨a, ha⟩ := exists_global_unit_approx_single A Λ hΛ hT a_v (k + 4 * eL)
  obtain ⟨b, hb⟩ := exists_global_unit_approx_single A Λ hΛ hT b_v (k + 4 * eL)
  have hclear_prod : ∀ {z₁ z₂ : ∀ v ∈ T, (v.adicCompletion ℚ) ⊗[ℚ] A} {m₁ m₂ : ℕ},
      (∀ v (hv : v ∈ T), ∀ r ∈ 𝓂[v.adicCompletion ℚ] ^ m₁,
        (r : 𝒪[v.adicCompletion ℚ]) • z₁ v hv ∈
          Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ)) →
      (∀ v (hv : v ∈ T), ∀ r ∈ 𝓂[v.adicCompletion ℚ] ^ m₂,
        (r : 𝒪[v.adicCompletion ℚ]) • z₂ v hv ∈
          Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ)) →
      ∀ v (hv : v ∈ T), ∀ r ∈ 𝓂[v.adicCompletion ℚ] ^ (m₁ + m₂),
        (r : 𝒪[v.adicCompletion ℚ]) • (z₁ v hv * z₂ v hv) ∈
          Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ) := by
    intro z₁ z₂ m₁ m₂ hz₁ hz₂ v hv r hr
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[v.adicCompletion ℚ]
    have hϖ_span : 𝓂[v.adicCompletion ℚ] = Ideal.span {ϖ} :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
    rw [hϖ_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hr
    obtain ⟨q, rfl⟩ := hr
    have hr1 : ϖ ^ m₁ * q ∈ 𝓂[v.adicCompletion ℚ] ^ m₁ := by
      rw [hϖ_span, Ideal.span_singleton_pow]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    have hr2 : ϖ ^ m₂ ∈ 𝓂[v.adicCompletion ℚ] ^ m₂ := by
      rw [hϖ_span, Ideal.span_singleton_pow]; exact Ideal.subset_span rfl
    have heq : (ϖ ^ (m₁ + m₂) * q : 𝒪[v.adicCompletion ℚ]) • (z₁ v hv * z₂ v hv) =
        ((ϖ ^ m₁ * q : 𝒪[v.adicCompletion ℚ]) • z₁ v hv) *
          ((ϖ ^ m₂ : 𝒪[v.adicCompletion ℚ]) • z₂ v hv) := by
      change ((ϖ ^ (m₁ + m₂) * q : 𝒪[v.adicCompletion ℚ]) : v.adicCompletion ℚ) •
          (z₁ v hv * z₂ v hv) =
        (((ϖ ^ m₁ * q : 𝒪[v.adicCompletion ℚ]) : v.adicCompletion ℚ) • z₁ v hv) *
          (((ϖ ^ m₂ : 𝒪[v.adicCompletion ℚ]) : v.adicCompletion ℚ) • z₂ v hv)
      rw [smul_mul_smul_comm]
      congr 1; simp only [Subring.coe_mul, Subring.coe_pow, pow_add]; ring
    rw [heq]; exact (localBaseChangeOrderInt v Λ).mul_mem (hz₁ v hv _ hr1) (hz₂ v hv _ hr2)
  have ha_L : ∀ v (hv : v ∈ T), ∀ r ∈ 𝓂[v.adicCompletion ℚ] ^ eL,
      (r : 𝒪[v.adicCompletion ℚ]) • (a_v v hv : (v.adicCompletion ℚ) ⊗[ℚ] A) ∈
        Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ) := fun v hv r hr ↦
    hea ⟨v, hv⟩ r (Ideal.pow_le_pow_right
      (le_trans (Finset.le_sup (Finset.mem_univ _)) (le_max_left _ _)) hr)
  have hai_L : ∀ v (hv : v ∈ T), ∀ r ∈ 𝓂[v.adicCompletion ℚ] ^ eL,
      (r : 𝒪[v.adicCompletion ℚ]) • (↑(a_v v hv)⁻¹ : (v.adicCompletion ℚ) ⊗[ℚ] A) ∈
        Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ) := fun v hv r hr ↦
    heai ⟨v, hv⟩ r (Ideal.pow_le_pow_right
      (le_trans (Finset.le_sup (Finset.mem_univ _))
        (le_trans (le_max_left _ _) (le_max_right _ _))) hr)
  have hb_L : ∀ v (hv : v ∈ T), ∀ r ∈ 𝓂[v.adicCompletion ℚ] ^ eL,
      (r : 𝒪[v.adicCompletion ℚ]) • (b_v v hv : (v.adicCompletion ℚ) ⊗[ℚ] A) ∈
        Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ) := fun v hv r hr ↦
    heb ⟨v, hv⟩ r (Ideal.pow_le_pow_right
      (le_trans (Finset.le_sup (Finset.mem_univ _))
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hr)
  have hbi_L : ∀ v (hv : v ∈ T), ∀ r ∈ 𝓂[v.adicCompletion ℚ] ^ eL,
      (r : 𝒪[v.adicCompletion ℚ]) • (↑(b_v v hv)⁻¹ : (v.adicCompletion ℚ) ⊗[ℚ] A) ∈
        Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ) := fun v hv r hr ↦
    hebi ⟨v, hv⟩ r (Ideal.pow_le_pow_right
      (le_trans (Finset.le_sup (Finset.mem_univ _))
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hr)
  have ha_gL : ∀ v ∈ T, ∀ r ∈ 𝓂[v.adicCompletion ℚ] ^ eL,
      (r : 𝒪[v.adicCompletion ℚ]) • ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (a : A)) ∈
        Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ) := fun v hv r hr ↦ by
    have hdiff := (ha v hv).1
    have hmem : ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (a : A)) - (a_v v hv : _) ∈
        Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ) := Submodule.smul_le_right hdiff
    have hrew : (r : 𝒪[v.adicCompletion ℚ]) • ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (a : A)) =
        r • (((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (a : A)) - (a_v v hv : _)) +
          (r : 𝒪[v.adicCompletion ℚ]) • (a_v v hv : _) := by
      rw [smul_sub, sub_add_cancel]
    rw [hrew]; exact (localBaseChangeOrderInt v Λ).add_mem
      ((localBaseChangeOrderInt v Λ).smul_mem hmem r) (ha_L v hv r hr)
  have hab_gL : ∀ v ∈ T, ∀ r ∈ 𝓂[v.adicCompletion ℚ] ^ (2 * eL),
      (r : 𝒪[v.adicCompletion ℚ]) • ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] ((a * b : Aˣ) : A)) ∈
        Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ) := fun v hv r hr ↦ by
    rw [Units.val_mul, show (1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] ((a : A) * (b : A)) =
        ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (a : A)) * ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (b : A)) by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]]
    rw [two_mul] at hr
    exact hclear_prod (fun v' hv' r' hr' ↦ ha_gL v' hv' r' hr')
      (fun v' hv' r' hr' ↦ by
        have hrew : (r' : 𝒪[v'.adicCompletion ℚ]) • ((1 : v'.adicCompletion ℚ) ⊗ₜ[ℚ] (b : A)) =
            r' • (((1 : v'.adicCompletion ℚ) ⊗ₜ[ℚ] (b : A)) - (b_v v' hv' : _)) +
              (r' : 𝒪[v'.adicCompletion ℚ]) • (b_v v' hv' : _) := by
          rw [smul_sub, sub_add_cancel]
        rw [hrew]; exact (localBaseChangeOrderInt v' Λ).add_mem
          ((localBaseChangeOrderInt v' Λ).smul_mem (Submodule.smul_le_right (hb v' hv').1) r')
          (hb_L v' hv' r' hr')) v hv r hr
  have habai_gL : ∀ v ∈ T, ∀ r ∈ 𝓂[v.adicCompletion ℚ] ^ (3 * eL),
      (r : 𝒪[v.adicCompletion ℚ]) • ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] ((a * b * a⁻¹ : Aˣ) : A)) ∈
        Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ) := fun v hv r hr ↦ by
    rw [Units.val_mul, show (1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (((a * b : Aˣ) : A) * (↑a⁻¹ : A)) =
        ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] ((a * b : Aˣ) : A)) *
          ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (↑a⁻¹ : A)) by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]]
    rw [show 3 * eL = 2 * eL + eL by ring] at hr
    exact hclear_prod hab_gL (fun v' hv' r' hr' ↦ by
      have hrew : (r' : 𝒪[v'.adicCompletion ℚ]) • ((1 : v'.adicCompletion ℚ) ⊗ₜ[ℚ] (↑a⁻¹ : A)) =
          r' • (((1 : v'.adicCompletion ℚ) ⊗ₜ[ℚ] (↑a⁻¹ : A)) - (↑(a_v v' hv')⁻¹ : _)) +
            (r' : 𝒪[v'.adicCompletion ℚ]) • (↑(a_v v' hv')⁻¹ : _) := by
        rw [smul_sub, sub_add_cancel]
      rw [hrew]; exact (localBaseChangeOrderInt v' Λ).add_mem
        ((localBaseChangeOrderInt v' Λ).smul_mem (Submodule.smul_le_right (ha v' hv').2) r')
        (hai_L v' hv' r' hr')) v hv r hr
  have hab_diff : ∀ v (hv : v ∈ T),
      ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] ((a * b : Aˣ) : A)) - (↑(a_v v hv * b_v v hv) : _) ∈
        (𝓂[v.adicCompletion ℚ] ^ (k + 3 * eL)) •
          Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ) := by
    refine tmul_mul_sub_mul_mem_pow_smul A Λ hΛ T
      (y := fun v hv ↦ ((a_v v hv : _), (b_v v hv : _)))
      (k := k + 3 * eL) (e₁ := eL) (e₂ := eL) ha_gL hb_L (fun v hv ↦ ?_) (fun v hv ↦ ?_)
    · exact Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega)) (ha v hv).1
    · exact Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega)) (hb v hv).1
  have habai_diff : ∀ v (hv : v ∈ T),
      ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] ((a * b * a⁻¹ : Aˣ) : A)) -
          (↑(a_v v hv * b_v v hv * (a_v v hv)⁻¹) : _) ∈
        (𝓂[v.adicCompletion ℚ] ^ (k + eL)) •
          Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ) := by
    have h := tmul_mul_sub_mul_mem_pow_smul A Λ hΛ T
      (x₁ := ((a * b : Aˣ) : A)) (x₂ := (↑a⁻¹ : A))
      (y := fun v hv ↦ ((↑(a_v v hv * b_v v hv) : _), (↑(a_v v hv)⁻¹ : _)))
      (k := k + eL) (e₁ := 2 * eL) (e₂ := eL) hab_gL hai_L
      (fun v hv ↦
        Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega)) (hab_diff v hv))
      (fun v hv ↦
        Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega)) (ha v hv).2)
    intro v hv
    simpa only [Units.val_mul] using h v hv
  have hcomm_diff : ∀ v (hv : v ∈ T),
      ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (⁅a, b⁆ : Aˣ).1) - (⁅a_v v hv, b_v v hv⁆ : _).1 ∈
        (𝓂[v.adicCompletion ℚ] ^ k) • Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ) := by
    have h := tmul_mul_sub_mul_mem_pow_smul A Λ hΛ T
      (x₁ := ((a * b * a⁻¹ : Aˣ) : A)) (x₂ := (↑b⁻¹ : A))
      (y := fun v hv ↦ ((↑(a_v v hv * b_v v hv * (a_v v hv)⁻¹) : _), (↑(b_v v hv)⁻¹ : _)))
      (k := k) (e₁ := 3 * eL) (e₂ := eL) habai_gL hbi_L
      (fun v hv ↦
        Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega)) (habai_diff v hv))
      (fun v hv ↦
        Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega)) (hb v hv).2)
    intro v hv
    simpa only [commutatorElement_def, mul_assoc, Units.val_mul] using h v hv
  exact ⟨a, b, hcomm_diff⟩

private theorem exists_commutator_prod_approx
    (A : Type*) [Ring A] [Algebra ℚ A] [Algebra.IsCentral ℚ A] [IsSimpleRing A]
    [FiniteDimensional ℚ A] (Λ : Subalgebra (𝓞 ℚ) A) (hΛ : TauCeti.IntegralOrder.IsOrder ℚ Λ)
    {T : Finset (HeightOneSpectrum (𝓞 ℚ))} (hT : T.Nonempty) :
    ∀ (m : ℕ) (a_v b_v : ∀ v ∈ T, Fin m → ((v.adicCompletion ℚ) ⊗[ℚ] A)ˣ) (k : ℕ),
      ∃ x : Aˣ, x ∈ commutator Aˣ ∧ ∀ v (hv : v ∈ T),
        ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (x : A)) -
          ((List.ofFn fun i : Fin m ↦ ⁅a_v v hv i, b_v v hv i⁆).prod : _).1 ∈
          (𝓂[v.adicCompletion ℚ] ^ k) • Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ) := by
  intro m
  induction m with
  | zero =>
    intro a_v b_v k
    refine ⟨1, Subgroup.one_mem _, fun v hv ↦ ?_⟩
    rw [Units.val_one, List.ofFn_zero, List.prod_nil, Units.val_one]
    change (1 : (v.adicCompletion ℚ) ⊗[ℚ] A) - 1 ∈ _
    rw [sub_self]; exact Submodule.zero_mem _
  | succ m ih =>
    intro a_v b_v k
    classical
    let a0 : ∀ v ∈ T, ((v.adicCompletion ℚ) ⊗[ℚ] A)ˣ := fun v hv ↦ a_v v hv 0
    let b0 : ∀ v ∈ T, ((v.adicCompletion ℚ) ⊗[ℚ] A)ˣ := fun v hv ↦ b_v v hv 0
    let a' : ∀ v ∈ T, Fin m → ((v.adicCompletion ℚ) ⊗[ℚ] A)ˣ := fun v hv i ↦ a_v v hv i.succ
    let b' : ∀ v ∈ T, Fin m → ((v.adicCompletion ℚ) ⊗[ℚ] A)ˣ := fun v hv i ↦ b_v v hv i.succ
    let p_tail : ∀ v ∈ T, ((v.adicCompletion ℚ) ⊗[ℚ] A)ˣ := fun v hv ↦
      (List.ofFn fun i : Fin m ↦ ⁅a' v hv i, b' v hv i⁆).prod
    have hex_e2 : ∀ p : {v // v ∈ T}, ∃ e : ℕ, ∀ r ∈ 𝓂[p.1.adicCompletion ℚ] ^ e,
        (r : 𝒪[p.1.adicCompletion ℚ]) • (p_tail p.1 p.2 : (p.1.adicCompletion ℚ) ⊗[ℚ] A) ∈
          Subalgebra.toSubmodule (localBaseChangeOrderInt p.1 Λ) := fun p ↦
      exists_pow_maximalIdeal_mul_le_localBaseChangeOrder A Λ hΛ p.1 (p_tail p.1 p.2 : _)
    choose e2f he2f using hex_e2
    let e₂ := Finset.univ.sup e2f
    obtain ⟨a, b, hab⟩ := exists_commutator_approx_single A Λ hΛ hT a0 b0 (k + e₂)
    have h0_mem : ⁅a, b⁆ ∈ commutator Aˣ :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have hex_e1 : ∀ p : {v // v ∈ T}, ∃ e : ℕ, ∀ r ∈ 𝓂[p.1.adicCompletion ℚ] ^ e,
        (r : 𝒪[p.1.adicCompletion ℚ]) • ((1 : p.1.adicCompletion ℚ) ⊗ₜ[ℚ] (⁅a, b⁆ : Aˣ).1) ∈
          Subalgebra.toSubmodule (localBaseChangeOrderInt p.1 Λ) := fun p ↦
      exists_pow_maximalIdeal_mul_le_localBaseChangeOrder A Λ hΛ p.1
        ((1 : p.1.adicCompletion ℚ) ⊗ₜ[ℚ] (⁅a, b⁆ : Aˣ).1)
    choose e1f he1f using hex_e1
    let e₁ := Finset.univ.sup e1f
    obtain ⟨xt, hxt_comm, hxt⟩ := ih a' b' (k + e₁)
    refine ⟨⁅a, b⁆ * xt, Subgroup.mul_mem _ h0_mem hxt_comm, fun v hv ↦ ?_⟩
    have h := tmul_mul_sub_mul_mem_pow_smul A Λ hΛ T
      (x₁ := (⁅a, b⁆ : Aˣ).1) (x₂ := (xt : Aˣ).1)
      (y := fun v' hv' ↦ ((⁅a0 v' hv', b0 v' hv'⁆ : _).1, (p_tail v' hv' : _).1))
      (fun v' hv' r hr ↦ he1f ⟨v', hv'⟩ r
        (Ideal.pow_le_pow_right (Finset.le_sup (Finset.mem_univ _)) hr))
      (fun v' hv' r hr ↦ he2f ⟨v', hv'⟩ r
        (Ideal.pow_le_pow_right (Finset.le_sup (Finset.mem_univ _)) hr))
      hab hxt v hv
    simpa only [List.ofFn_succ, List.prod_cons, Units.val_mul] using h

private theorem prod_comm_reverse_eq_inv {G : Type*} [Group G] (l : List (G × G)) :
    ((l.reverse.map fun p ↦ (p.2, p.1)).map fun p ↦ ⁅p.1, p.2⁆).prod =
      ((l.map fun p ↦ ⁅p.1, p.2⁆).prod)⁻¹ := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons, _root_.mul_inv_rev, List.reverse_cons,
      List.map_append, List.prod_append]
    rw [ih]; simp [commutatorElement_def, mul_assoc]

private theorem exists_list_commutator_of_mem_commutator {G : Type*} [Group G] {c : G}
    (hc : c ∈ commutator G) :
    ∃ l : List (G × G), (l.map fun p ↦ ⁅p.1, p.2⁆).prod = c := by
  rw [commutator, Subgroup.commutator_def] at hc
  refine Subgroup.closure_induction (p := fun g _ ↦ ∃ l : List (G × G),
      (l.map fun p ↦ ⁅p.1, p.2⁆).prod = g)
    (fun g hg ↦ by obtain ⟨a, _, b, _, rfl⟩ := hg; exact ⟨[(a, b)], by simp⟩)
    ⟨[], rfl⟩
    (fun _ _ _ _ ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ ↦ ⟨l₁ ++ l₂, by simp [hl₁, hl₂]⟩)
    (fun _ _ ⟨l, hl⟩ ↦ ⟨l.reverse.map fun p ↦ (p.2, p.1), by
      subst hl; exact prod_comm_reverse_eq_inv l⟩) hc

private theorem mem_maximalIdeal_pow_smul_to_completionIntegers
    {A : Type*} [Ring A] [Algebra ℚ A]
    (v : HeightOneSpectrum (𝓞 ℚ)) (Λ : Subalgebra (𝓞 ℚ) A) (k : ℕ)
    {z : (v.adicCompletion ℚ) ⊗[ℚ] A}
    (hz : z ∈ (𝓂[v.adicCompletion ℚ] ^ k) • Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ)) :
    z ∈ (IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) ^ k) •
      Subalgebra.toSubmodule (localBaseChangeOrder ℚ v Λ) := by
  let e := v.integerEquivAdicCompletionIntegers (K := ℚ)
  have hmax : (𝓂[v.adicCompletion ℚ]).map e.toRingHom ≤
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hr
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact fun hu ↦ hr (by simpa [e] using e.symm.toRingHom.isUnit_map hu)
  refine Submodule.smul_induction_on
    (p := fun w ↦ w ∈ (IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) ^ k) •
      Subalgebra.toSubmodule (localBaseChangeOrder ℚ v Λ))
    hz (fun r hr y hy ↦ ?_) (fun _ _ ha hb ↦ Submodule.add_mem _ ha hb)
  have her : e r ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) ^ k := by
    have hpow : ∀ n : ℕ, (𝓂[v.adicCompletion ℚ] ^ n).map e.toRingHom ≤
        IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) ^ n := fun n ↦ by
      rw [Ideal.map_pow]
      induction n with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ, pow_succ]
        exact Ideal.mul_mono ihm hmax
    exact hpow k (Ideal.mem_map_of_mem e.toRingHom hr)
  have hsm : (r : 𝒪[v.adicCompletion ℚ]) • y = (e r : v.adicCompletionIntegers ℚ) • y := by
    have hcoe : ((r : 𝒪[v.adicCompletion ℚ]) : v.adicCompletion ℚ) =
        ((e r : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) :=
      (v.coe_integerEquivAdicCompletionIntegers r).symm
    change ((r : 𝒪[v.adicCompletion ℚ]) : v.adicCompletion ℚ) • y =
      ((e r : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) • y
    rw [hcoe]
  rw [hsm]
  exact Submodule.smul_mem_smul her hy

private structure SmallCopy (E : Type) (n : ℕ) : Type where
  val : Fin n → E

private theorem exists_commutator_mul_mem_pow_local_of_algEquiv
    {E : Type} {A : Type*} {A₀ : Type} [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Ring A] [Algebra E A] [Algebra.IsCentral E A] [IsSimpleRing A] [FiniteDimensional E A]
    [Ring A₀] [Algebra E A₀] (φ : A ≃ₐ[E] A₀)
    {Λ : Subalgebra 𝒪[E] A} (hΛ : TauCeti.IntegralOrder.IsOrder E Λ)
    (g : Aˣ) (hg : TauCeti.Algebra.reducedNorm E A (g : A) = 1) (k : ℕ) :
    ∃ c ∈ commutator Aˣ,
      ((c : A) - (g : A)) ∈ (𝓂[E] ^ k) • (Subalgebra.toSubmodule Λ) := by
  have : FiniteDimensional E A₀ := Module.Finite.equiv φ.toLinearEquiv
  have : IsSimpleRing A₀ := IsSimpleRing.of_ringEquiv φ.toRingEquiv inferInstance
  have : Algebra.IsCentral E A₀ :=
    { out x hx := by
        have hx' : φ.symm x ∈ Subalgebra.center E A := by
          rw [Subalgebra.mem_center_iff] at hx ⊢
          intro a
          have h := congrArg φ.symm (hx (φ a))
          simpa only [map_mul, AlgEquiv.symm_apply_apply] using h
        obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (Algebra.IsCentral.out hx')
        exact Algebra.mem_bot.mpr ⟨c, by
          have h := congrArg φ hc
          simpa only [AlgEquiv.commutes, AlgEquiv.apply_symm_apply] using h⟩ }
  let Λ₀ : Subalgebra 𝒪[E] A₀ := Λ.map (φ.toAlgHom.restrictScalars 𝒪[E])
  have hΛ₀ : TauCeti.IntegralOrder.IsOrder E Λ₀ := by
    let eΛ : Λ ≃+ Λ₀ :=
      { toFun x := ⟨φ x.1, x.1, x.2, rfl⟩
        invFun y := ⟨φ.symm y.1, by
          rcases y.2 with ⟨a, ha, hfa⟩
          have hya : φ.symm y.1 = a := by rw [← hfa]; exact φ.symm_apply_apply a
          exact hya ▸ ha⟩
        left_inv x := Subtype.ext (φ.symm_apply_apply x.1)
        right_inv y := Subtype.ext (φ.apply_symm_apply y.1)
        map_add' _ _ := Subtype.ext (map_add φ _ _) }
    have hfin : Module.Finite 𝒪[E] Λ₀ :=
      module_finite_of_ringEquiv (RingEquiv.refl 𝒪[E]) eΛ
        (fun r x ↦ Subtype.ext (by
          change φ ((r : E) • (x : A)) = (r : E) • φ (x : A)
          exact map_smul φ (r : E) (x : A)))
        hΛ.finite
    have hspan : Submodule.span E (Λ₀ : Set A₀) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      have hy : φ.symm y ∈ Submodule.span E (Λ : Set A) := by
        rw [hΛ.span_eq_top]; trivial
      have hmem : φ (φ.symm y) ∈ Submodule.span E (Λ₀ : Set A₀) := by
        refine Submodule.span_induction
          (p := fun x _ ↦ φ x ∈ Submodule.span E (Λ₀ : Set A₀))
          (fun x hx ↦ Submodule.subset_span ⟨x, hx, rfl⟩)
          (by rw [map_zero]; exact Submodule.zero_mem _)
          (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact Submodule.add_mem _ h1 h2)
          (fun r _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hx) hy
      rwa [φ.apply_symm_apply] at hmem
    exact (TauCeti.IntegralOrder.isOrder_iff (F := E) (Λ := Λ₀)).mpr ⟨hfin, hspan⟩
  let g₀ : A₀ˣ := Units.map φ.toMonoidHom g
  have hg₀ : TauCeti.Algebra.reducedNorm E A₀ (g₀ : A₀) = 1 := by
    change TauCeti.Algebra.reducedNorm E A₀ (φ (g : A)) = 1
    rw [TauCeti.Algebra.reducedNorm_algEquiv, hg]
  obtain ⟨c₀, hc₀_comm, hc₀_diff⟩ := exists_commutator_mul_mem_pow_local hΛ₀ g₀ hg₀ k
  let c : Aˣ := Units.map φ.symm.toMonoidHom c₀
  have hc_comm : c ∈ commutator Aˣ := by
    obtain ⟨l, hl⟩ := exists_list_commutator_of_mem_commutator hc₀_comm
    have hc_eq : c = (l.map fun p ↦ ⁅Units.map φ.symm.toMonoidHom p.1,
        Units.map φ.symm.toMonoidHom p.2⁆).prod := by
      change Units.map φ.symm.toMonoidHom c₀ = _
      rw [← hl, map_list_prod, List.map_map]
      congr 1
      exact List.map_congr_left fun p _ ↦ by
        simp only [Function.comp_apply, commutatorElement_def, map_mul, map_inv]
    rw [hc_eq]
    refine Subgroup.list_prod_mem _ fun u hu ↦ ?_
    rcases List.mem_map.mp hu with ⟨p, _, rfl⟩
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  refine ⟨c, hc_comm, ?_⟩
  have hdiff_eq : (c : A) - (g : A) = φ.symm ((c₀ : A₀) - (g₀ : A₀)) := by
    rw [map_sub]; congr 1
    exact (φ.symm_apply_apply (g : A)).symm
  rw [hdiff_eq]
  refine Submodule.smul_induction_on
    (p := fun w ↦ φ.symm w ∈ (𝓂[E] ^ k) • Subalgebra.toSubmodule Λ)
    hc₀_diff (fun r hr y hy ↦ ?_)
    (fun _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
  have hsm : φ.symm ((r : 𝒪[E]) • y) = (r : 𝒪[E]) • φ.symm y := by
    change φ.symm ((r : E) • y) = (r : E) • φ.symm y
    exact map_smul φ.symm (r : E) y
  rw [hsm]
  rcases hy with ⟨a, ha, hya⟩
  have ha' : φ.symm y = a := by rw [← hya]; exact φ.symm_apply_apply a
  rw [ha']
  exact Submodule.smul_mem_smul hr ha

private theorem exists_commutator_mul_mem_pow_local_u
    {E : Type} {A : Type*} [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Ring A] [Algebra E A] [Algebra.IsCentral E A] [IsSimpleRing A] [FiniteDimensional E A]
    {Λ : Subalgebra 𝒪[E] A} (hΛ : TauCeti.IntegralOrder.IsOrder E Λ)
    (g : Aˣ) (hg : TauCeti.Algebra.reducedNorm E A (g : A) = 1) (k : ℕ) :
    ∃ c ∈ commutator Aˣ,
      ((c : A) - (g : A)) ∈ (𝓂[E] ^ k) • (Subalgebra.toSubmodule Λ) := by
  let n := Module.finrank E A
  let b := Module.finBasis E A
  let e : SmallCopy E n ≃ A :=
    ⟨fun x ↦ b.equivFun.symm x.val,
     fun a ↦ ⟨b.equivFun a⟩,
     fun ⟨v⟩ ↦ congrArg SmallCopy.mk (b.equivFun.apply_symm_apply v),
     fun a ↦ b.equivFun.symm_apply_apply a⟩
  let _ : Ring (SmallCopy E n) := e.ring
  let eR : SmallCopy E n ≃+* A :=
    { toEquiv := e
      map_mul' _ _ := e.apply_symm_apply _
      map_add' _ _ := e.apply_symm_apply _ }
  let _ : Algebra E (SmallCopy E n) :=
    { smul r x := eR.symm (r • eR x)
      algebraMap := eR.symm.toRingHom.comp (algebraMap E A)
      commutes' r x := eR.injective (by
        rw [map_mul, map_mul]
        change eR (eR.symm (algebraMap E A r)) * eR x = eR x * eR (eR.symm (algebraMap E A r))
        rw [eR.apply_symm_apply, Algebra.commutes])
      smul_def' r x := eR.injective (by
        change eR (eR.symm (r • eR x)) = eR (eR.symm (algebraMap E A r) * x)
        rw [eR.apply_symm_apply, map_mul, eR.apply_symm_apply, Algebra.smul_def]) }
  let φ : A ≃ₐ[E] SmallCopy E n :=
    { eR.symm with
      commutes' _ := rfl }
  exact exists_commutator_mul_mem_pow_local_of_algEquiv φ hΛ g hg k

/-- **Weak Approximation for `SL₁(A)` over `ℚ`**: for any finite-dimensional central simple
`ℚ`-algebra `A`, any `𝓞 ℚ`-order `Λ ⊆ A`, any finite set `T` of finite places of `ℚ`, any tuple of
local reduced norm-`1` units `g_v ∈ (ℚ_v ⊗_ℚ A)ˣ` (`v ∈ T`), and any `k : ℕ`, there exists a
global unit `x : Aˣ` with `reducedNorm ℚ A x = 1` approximating `g_v` modulo `𝓂_v ^ k • Λ_v` for
every `v ∈ T`.

Note: the statement uses the `HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v` instance on
`v.adicCompletion ℚ` (matching `localBaseChangeOrder`), which is propositionally equal to but
not definitionally equal to `DivisionRing.toRatAlgebra`. -/
theorem exists_norm_one_weak_approx_rat
    (A : Type*) [Ring A] [Algebra ℚ A] [Algebra.IsCentral ℚ A] [IsSimpleRing A]
    [FiniteDimensional ℚ A] (Λ : Subalgebra (𝓞 ℚ) A) (hΛ : TauCeti.IntegralOrder.IsOrder ℚ Λ)
    (T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (g : ∀ v ∈ T, ((v.adicCompletion ℚ) ⊗[ℚ] A)ˣ)
    (hg : ∀ v (hv : v ∈ T),
      TauCeti.Algebra.reducedNorm (v.adicCompletion ℚ) ((v.adicCompletion ℚ) ⊗[ℚ] A)
        (g v hv : (v.adicCompletion ℚ) ⊗[ℚ] A) = 1)
    (k : ℕ) :
    ∃ x : Aˣ,
      TauCeti.Algebra.reducedNorm ℚ A (x : A) = 1 ∧
      ∀ v (hv : v ∈ T),
        ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (x : A)) - (g v hv : (v.adicCompletion ℚ) ⊗[ℚ] A) ∈
          (IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) ^ k) •
            Subalgebra.toSubmodule (localBaseChangeOrder ℚ v Λ) := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | hT
  · exact ⟨1, map_one _, fun v hv ↦ absurd hv (Finset.notMem_empty v)⟩
  have hloc : ∀ p : {v // v ∈ T},
      ∃ c ∈ commutator ((p.1.adicCompletion ℚ) ⊗[ℚ] A)ˣ,
        (c : (p.1.adicCompletion ℚ) ⊗[ℚ] A) - (g p.1 p.2 : _) ∈
          (𝓂[p.1.adicCompletion ℚ] ^ k) •
            Subalgebra.toSubmodule (localBaseChangeOrderInt p.1 Λ) := fun ⟨v, hv⟩ ↦
    exists_commutator_mul_mem_pow_local_u
      (E := v.adicCompletion ℚ) (A := (v.adicCompletion ℚ) ⊗[ℚ] A)
      (isOrder_localBaseChangeOrderInt v hΛ) (g v hv) (hg v hv) k
  choose c hc_comm hc_diff using hloc
  choose l hl using fun p : {v // v ∈ T} ↦ exists_list_commutator_of_mem_commutator (hc_comm p)
  let M : ℕ := Finset.univ.sup fun p : {v // v ∈ T} ↦ (l p).length
  let a_v : ∀ v ∈ T, Fin M → ((v.adicCompletion ℚ) ⊗[ℚ] A)ˣ := fun v hv i ↦
    if hi : i.1 < (l ⟨v, hv⟩).length then ((l ⟨v, hv⟩)[i.1]'hi).1 else 1
  let b_v : ∀ v ∈ T, Fin M → ((v.adicCompletion ℚ) ⊗[ℚ] A)ˣ := fun v hv i ↦
    if hi : i.1 < (l ⟨v, hv⟩).length then ((l ⟨v, hv⟩)[i.1]'hi).2 else 1
  have hprod_eq : ∀ p : {v // v ∈ T},
      (List.ofFn fun i : Fin M ↦ ⁅a_v p.1 p.2 i, b_v p.1 p.2 i⁆).prod = c p := by
    intro p
    have hlen : (l p).length ≤ M :=
      Finset.le_sup (f := fun p : {v // v ∈ T} ↦ (l p).length) (Finset.mem_univ p)
    have hlist_eq : (List.ofFn fun i : Fin M ↦ ⁅a_v p.1 p.2 i, b_v p.1 p.2 i⁆) =
        ((l p).map fun q ↦ ⁅q.1, q.2⁆) ++ List.replicate (M - (l p).length) 1 := by
      refine List.ext_getElem (by simp [hlen]) fun j hj1 _ ↦ ?_
      simp only [List.getElem_ofFn, a_v, b_v]
      by_cases hj : j < (l p).length
      · simp [hj, List.getElem_append_left]
      · have hj' : ((l p).map fun q ↦ ⁅q.1, q.2⁆).length ≤ j := by
          simpa using Nat.le_of_not_lt hj
        simp [hj, List.getElem_append_right hj']
    rw [hlist_eq, List.prod_append, List.prod_replicate, one_pow, mul_one, hl p]
  obtain ⟨x, hx_comm, hx⟩ := exists_commutator_prod_approx A Λ hΛ hT M a_v b_v k
  refine ⟨x, (PaperLib.Algebra.mem_reducedNormOneSubgroup_iff).mp
    (PaperLib.Algebra.commutator_units_le_reducedNormOneSubgroup ℚ A hx_comm), fun v hv ↦ ?_⟩
  have h1 := hx v hv
  rw [hprod_eq ⟨v, hv⟩] at h1
  have hrew : ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (x : A)) - (g v hv : _) =
      (((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (x : A)) - (c ⟨v, hv⟩ : _)) +
        ((c ⟨v, hv⟩ : _) - (g v hv : _)) := by abel
  rw [hrew]
  exact mem_maximalIdeal_pow_smul_to_completionIntegers v Λ k
    (Submodule.add_mem _ h1 (hc_diff ⟨v, hv⟩))

/-- If `(N : ℚ) • x ∈ Λ` with `0 < N` and `(N : 𝓞 ℚ) ∉ v.asIdeal`, then `1 ⊗ₜ x` belongs to
`localBaseChangeOrder ℚ v Λ`. -/
theorem mem_localBaseChangeOrder_of_nat_smul_mem_and_notMem
    {A : Type*} [Ring A] [Algebra ℚ A] {Λ : Subalgebra (𝓞 ℚ) A}
    (v : HeightOneSpectrum (𝓞 ℚ)) {N : ℕ} (hN : 0 < N) {x : A}
    (hx : (N : ℚ) • x ∈ Λ) (hv : (N : 𝓞 ℚ) ∉ v.asIdeal) :
    ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] x) ∈ localBaseChangeOrder ℚ v Λ := by
  rw [tmul_mem_localBaseChangeOrder_iff]
  have hNu : IsUnit (N : v.adicCompletionIntegers ℚ) := by
    rw [← not_not (a := IsUnit _), ← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal]
    intro hm
    have hlt : Valued.v (N : v.adicCompletion ℚ) < 1 := by
      by_contra hge
      have heq1 : Valued.v (N : v.adicCompletion ℚ) = 1 :=
        le_antisymm (N : v.adicCompletionIntegers ℚ).prop (not_lt.mp hge)
      have hne0 : (N : v.adicCompletion ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have hinv : (N : v.adicCompletion ℚ)⁻¹ ∈ v.adicCompletionIntegers ℚ := by
        change Valued.v (N : v.adicCompletion ℚ)⁻¹ ≤ 1; rw [map_inv₀, heq1, inv_one]
      exact hm (isUnit_iff_exists.mpr ⟨⟨_, hinv⟩,
        Subtype.ext (mul_inv_cancel₀ hne0), Subtype.ext (inv_mul_cancel₀ hne0)⟩)
    have hmem1 : (N : 𝓞 ℚ) ∈ v.asIdeal := by
      rw [← pow_one v.asIdeal, v.mem_asIdeal_pow_iff_valued_algebraMap_le (K := ℚ)]
      obtain ⟨l, hl⟩ := WithZero.ne_zero_iff_exists.mp
        ((Valuation.ne_zero_iff (Valued.v (R := v.adicCompletion ℚ))).mpr
          (Nat.cast_ne_zero.mpr hN.ne'))
      have hl_lt : Multiplicative.toAdd l < 0 := by
        have hlt' : (l : WithZero (Multiplicative ℤ)) < (1 : WithZero (Multiplicative ℤ)) :=
          hl ▸ hlt
        exact WithZero.coe_lt_coe.mp hlt'
      have hle' : Multiplicative.toAdd l ≤ -1 := by omega
      change Valued.v (algebraMap (𝓞 ℚ) (v.adicCompletion ℚ) (N : 𝓞 ℚ)) ≤ WithZero.exp (-1)
      rw [map_natCast, ← hl]
      exact WithZero.coe_le_coe.mpr hle'
    exact hv hmem1
  obtain ⟨u, hu⟩ := hNu
  have h1 : ((1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] x) =
      ((u⁻¹ : (v.adicCompletionIntegers ℚ)ˣ) : v.adicCompletionIntegers ℚ) •
        ((1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] ((N : ℚ) • x)) := by
    rw [show (N : ℚ) • x = (N : 𝓞 ℚ) • x from rfl, TensorProduct.tmul_smul,
      ← IsScalarTower.algebraMap_smul (v.adicCompletionIntegers ℚ) (N : 𝓞 ℚ), smul_smul]
    have hN_eq : ((u⁻¹ : (v.adicCompletionIntegers ℚ)ˣ) : v.adicCompletionIntegers ℚ) *
        algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ) (N : 𝓞 ℚ) = 1 := by
      have hu' : algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ) (N : 𝓞 ℚ) =
          (u : v.adicCompletionIntegers ℚ) := by simpa using hu.symm
      rw [hu']; exact Units.inv_mul u
    rw [hN_eq, one_smul]
  rw [h1]
  refine (Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ).smul_mem ?_ _
  exact Submodule.tmul_mem_baseChange_of_mem (p := Λ.toSubmodule) 1 hx

end WeakApproxRat

end PaperLib.IntegralOrder
