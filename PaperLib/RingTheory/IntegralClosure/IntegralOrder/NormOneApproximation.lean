module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import PaperLib.Algebra.CentralSimple.ReducedCharpoly
public import PaperLib.RingTheory.IntegralClosure.IntegralOrder.BaseChangeOrder
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Extension
public import TauCeti.RingTheory.IntegralOrder.LeftOrder
public import TauCeti.RingTheory.IntegralOrder.Maximal

import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.SimpleRing.Congr
import PaperLib.NumberTheory.GlobalBrauerAdmissibility.HasseMaassSchilling
import PaperLib.NumberTheory.GlobalBrauerAdmissibility.LocalGlobalIndex
import PaperLib.RingTheory.IntegralOrder.LocalMaximalOrder
import PaperLib.RingTheory.IntegralOrder.RightOrder
import PaperLib.RingTheory.IntegralClosure.IntegralOrder.SplitPlaceApproximation
import PaperLib.RingTheory.IntegralClosure.IntegralOrder.SplitPlaceValuation
import PaperLib.RingTheory.IntegralClosure.IntegralOrder.WeakNormApprox
import TauCeti.Algebra.CentralSimple.BaseChange
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Global Norm-One Strong Approximation and Eichler's Principal Lattice Theorem over `ℚ`

Combines weak approximation (`WeakNormApprox`) with single split-place strong approximation
(`SplitPlaceApproximation`) to prove full strong approximation for `SL₁(A)` over `ℚ` under the
Eichler condition, together with Eichler's principal left-lattice theorem over `ℚ` (for algebras
of degree `≥ 2` in `Type`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

## Main results
* `PaperLib.IntegralOrder.eichler_strongApprox_rat`: full strong approximation for `SL₁(A)` over `ℚ`
  under the Eichler condition (degree `≥ 2` and `deg ≠ 2` or real splitting).
* `PaperLib.IntegralOrder.eichler_leftLattice_principal_rat_zero`: Eichler's principal left-lattice
  theorem over `ℚ` for central simple `ℚ`-algebras of degree `≥ 2` in `Type`.

## References
* M. Eichler, *Über die Idealklassenzahl hyperkomplexer Systeme*, Math. Z. 43 (1938), 481–494.
* M. Kneser, *Starke Approximation in algebraischen Gruppen I*, J. Reine Angew. Math. 218 (1965),
  190–203.
* I. Reiner, *Maximal Orders*, LMS Monogr. 28, Oxford Univ. Press, 2003, §§34–35.
-/

public section

open Polynomial Matrix Module IsDedekindDomain NumberField IsDiscreteValuationRing
open TauCeti TauCeti.Algebra TauCeti.IntegralOrder TauCeti.BrauerGroup
open scoped TensorProduct MatrixGroups ValuativeRel IsLocalRing Pointwise

namespace PaperLib.IntegralOrder

/-! ### Part 1: Full Strong Approximation for `SL₁(A)` over `ℚ` under the Eichler Condition -/

section RatNormOneApprox

private noncomputable local instance instAlgebraRatAdicCompletionNormOne
    (v : HeightOneSpectrum (𝓞 ℚ)) : Algebra ℚ (v.adicCompletion ℚ) :=
  HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v

section StrongApproxRat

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
    let r' := v.integerEquivAdicCompletionIntegers (K := ℚ) r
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

private theorem isMaximalOrder_localBaseChangeOrderInt
    {A : Type*} [Ring A] [Algebra ℚ A]
    (v : HeightOneSpectrum (𝓞 ℚ)) {Λ : Subalgebra (𝓞 ℚ) A}
    (hΛ : TauCeti.IntegralOrder.IsMaximalOrder ℚ Λ) :
    TauCeti.IntegralOrder.IsMaximalOrder (v.adicCompletion ℚ) (localBaseChangeOrderInt v Λ) := by
  refine ⟨isOrder_localBaseChangeOrderInt v hΛ.isOrder, fun Γ hΓ hle ↦ ?_⟩
  let Γ' : Subalgebra (v.adicCompletionIntegers ℚ) ((v.adicCompletion ℚ) ⊗[ℚ] A) :=
    { carrier := (Γ : Set _)
      mul_mem' := Γ.mul_mem
      one_mem' := Γ.one_mem
      add_mem' := Γ.add_mem
      zero_mem' := Γ.zero_mem
      algebraMap_mem' := fun r ↦ by
        let r' := v.integerEquivAdicCompletionIntegers.symm r
        have hr : algebraMap (v.adicCompletionIntegers ℚ) ((v.adicCompletion ℚ) ⊗[ℚ] A) r =
            algebraMap 𝒪[v.adicCompletion ℚ] ((v.adicCompletion ℚ) ⊗[ℚ] A) r' := by
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
          change (r : v.adicCompletion ℚ) • (1 : (v.adicCompletion ℚ) ⊗[ℚ] A) =
            (r' : v.adicCompletion ℚ) • 1
          rw [show (r' : v.adicCompletion ℚ) = (r : v.adicCompletion ℚ) by simp [r']]
        rw [hr]; exact Γ.algebraMap_mem r' }
  have hΓ'_ord : TauCeti.IntegralOrder.IsOrder (v.adicCompletion ℚ) Γ' := by
    let eM : Γ ≃+ Γ' :=
      { toFun x := ⟨x.1, x.2⟩, invFun x := ⟨x.1, x.2⟩, left_inv _ := rfl, right_inv _ := rfl,
        map_add' _ _ := rfl }
    have hfg : Module.Finite (v.adicCompletionIntegers ℚ) Γ' :=
      module_finite_of_ringEquiv (h := hΓ.finite) v.integerEquivAdicCompletionIntegers eM
        (fun r y ↦ Subtype.ext <| by
          change (r : v.adicCompletion ℚ) • (y : (v.adicCompletion ℚ) ⊗[ℚ] A) =
            (v.integerEquivAdicCompletionIntegers r : v.adicCompletion ℚ) •
              (y : (v.adicCompletion ℚ) ⊗[ℚ] A)
          rw [v.coe_integerEquivAdicCompletionIntegers])
    exact (TauCeti.IntegralOrder.isOrder_iff (F := v.adicCompletion ℚ) (Λ := Γ')).mpr
      ⟨hfg, hΓ.span_eq_top⟩
  have hle' : localBaseChangeOrder ℚ v Λ ≤ Γ' := fun x hx ↦ hle hx
  have heq := (isMaximalOrder_baseChange_rat hΛ v).eq_of_le hΓ'_ord hle'
  exact fun x hx ↦ (SetLike.ext_iff.mp heq x).mpr hx

private lemma map_maximalIdeal_pow_mem_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) {k : ℕ} {r : R}
    (hr : r ∈ IsLocalRing.maximalIdeal R ^ k) : e r ∈ IsLocalRing.maximalIdeal S ^ k := by
  have hmax : (IsLocalRing.maximalIdeal R).map e.toRingHom ≤ IsLocalRing.maximalIdeal S := by
    rw [Ideal.map_le_iff_le_comap]
    intro t ht
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ht
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact fun hu ↦ ht (by simpa using e.symm.toRingHom.isUnit_map hu)
  have hpow : ∀ n : ℕ, (IsLocalRing.maximalIdeal R ^ n).map e.toRingHom ≤
      IsLocalRing.maximalIdeal S ^ n := fun n ↦ by
    rw [Ideal.map_pow]
    induction n with
    | zero => simp
    | succ m ihm => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ihm hmax
  exact hpow k (Ideal.mem_map_of_mem e.toRingHom hr)

private theorem mem_maximalIdeal_pow_smul_to_completionIntegers
    {A : Type*} [Ring A] [Algebra ℚ A]
    (v : HeightOneSpectrum (𝓞 ℚ)) (Λ : Subalgebra (𝓞 ℚ) A) (k : ℕ)
    {z : (v.adicCompletion ℚ) ⊗[ℚ] A}
    (hz : z ∈ (𝓂[v.adicCompletion ℚ] ^ k) • Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ)) :
    z ∈ (IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) ^ k) •
      Subalgebra.toSubmodule (localBaseChangeOrder ℚ v Λ) := by
  let e := v.integerEquivAdicCompletionIntegers (K := ℚ)
  refine Submodule.smul_induction_on
    (p := fun w ↦ w ∈ (IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) ^ k) •
      Subalgebra.toSubmodule (localBaseChangeOrder ℚ v Λ))
    hz (fun r hr y hy ↦ ?_) (fun _ _ ha hb ↦ Submodule.add_mem _ ha hb)
  have her : e r ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) ^ k :=
    map_maximalIdeal_pow_mem_of_ringEquiv e hr
  have hsm : (r : 𝒪[v.adicCompletion ℚ]) • y = (e r : v.adicCompletionIntegers ℚ) • y := by
    change ((r : 𝒪[v.adicCompletion ℚ]) : v.adicCompletion ℚ) • y =
      ((e r : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) • y
    rw [← v.coe_integerEquivAdicCompletionIntegers r]
  rw [hsm]; exact Submodule.smul_mem_smul her hy

private theorem mem_maximalIdeal_pow_smul_from_completionIntegers
    {A : Type*} [Ring A] [Algebra ℚ A]
    (v : HeightOneSpectrum (𝓞 ℚ)) (Λ : Subalgebra (𝓞 ℚ) A) (k : ℕ)
    {z : (v.adicCompletion ℚ) ⊗[ℚ] A}
    (hz : z ∈ (IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) ^ k) •
      Subalgebra.toSubmodule (localBaseChangeOrder ℚ v Λ)) :
    z ∈ (𝓂[v.adicCompletion ℚ] ^ k) •
      Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ) := by
  let e := v.integerEquivAdicCompletionIntegers (K := ℚ)
  refine Submodule.smul_induction_on
    (p := fun w ↦ w ∈ (𝓂[v.adicCompletion ℚ] ^ k) •
      Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ))
    hz (fun r hr y hy ↦ ?_) (fun _ _ ha hb ↦ Submodule.add_mem _ ha hb)
  have her : e.symm r ∈ 𝓂[v.adicCompletion ℚ] ^ k :=
    map_maximalIdeal_pow_mem_of_ringEquiv e.symm hr
  have hsm : (r : v.adicCompletionIntegers ℚ) • y = (e.symm r : 𝒪[v.adicCompletion ℚ]) • y := by
    change ((r : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) • y =
      ((e.symm r : 𝒪[v.adicCompletion ℚ]) : v.adicCompletion ℚ) • y
    simp [e]
  rw [hsm]; exact Submodule.smul_mem_smul her hy

private theorem rat_algebra_eq {E : Type*} [Field E] (a₁ a₂ : Algebra ℚ E) :
    a₁ = a₂ :=
  Algebra.algebra_ext a₁ a₂ fun q ↦ by
    rw [← Rat.num_div_den q, map_div₀, map_div₀, map_intCast, map_intCast, map_natCast,
      map_natCast]

private theorem isSplittingField_rat_congr {A : Type*} [Ring A] [Algebra ℚ A]
    (E : Type*) [Field E] (a₁ a₂ : Algebra ℚ E)
    (h : @TauCeti.Algebra.IsSplittingField ℚ A E _ _ _ _ a₁) :
    @TauCeti.Algebra.IsSplittingField ℚ A E _ _ _ _ a₂ := by
  cases rat_algebra_eq a₁ a₂; exact h

private theorem exists_norm_one_approx_single_split_place_inst
    (A : Type*) [Ring A] [Algebra ℚ A] [Algebra.IsCentral ℚ A] [IsSimpleRing A]
    [FiniteDimensional ℚ A] (hn : 2 ≤ TauCeti.Algebra.deg ℚ A)
    (hE : TauCeti.Algebra.deg ℚ A ≠ 2 ∨
      ∃ w₀ : NumberField.InfinitePlace ℚ, TauCeti.Algebra.IsSplittingField ℚ A w₀.Completion)
    (Λ : Subalgebra (𝓞 ℚ) A) (hΛ : TauCeti.IntegralOrder.IsOrder ℚ Λ)
    (v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (e₀ : (v₀.adicCompletion ℚ) ⊗[ℚ] A ≃ₐ[v₀.adicCompletion ℚ]
      Matrix (Fin (TauCeti.Algebra.deg ℚ A)) (Fin (TauCeti.Algebra.deg ℚ A))
        (v₀.adicCompletion ℚ))
    (g₀ : Matrix.SpecialLinearGroup (Fin (TauCeti.Algebra.deg ℚ A)) (v₀.adicCompletion ℚ))
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))) (hv₀S : v₀ ∉ S) (k : ℕ) :
    ∃ x : Aˣ,
      TauCeti.Algebra.reducedNorm ℚ A (x : A) = 1 ∧
      (∀ i j, ∃ z ∈ IsLocalRing.maximalIdeal (v₀.adicCompletionIntegers ℚ) ^ k,
        (z : v₀.adicCompletion ℚ) =
          (e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (x : A)) - g₀.val) i j) ∧
      (∀ v ∈ S,
        ((1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (x : A)) - 1 ∈
          (IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) ^ k) •
            Subalgebra.toSubmodule (Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ)) ∧
      (∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ), v ∉ S → v ≠ v₀ →
        (1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (x : A) ∈
          Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ) :=
  exists_norm_one_approx_single_split_place A hn hE Λ hΛ v₀ e₀ g₀ S hv₀S k

private lemma ideal_smul_mono_left {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    {I J : Ideal R} {N : Submodule R M} (h : I ≤ J) {x : M} (hx : x ∈ I • N) : x ∈ J • N :=
  Submodule.smul_induction_on hx (fun _ hr _ hy ↦ Submodule.smul_mem_smul (h hr) hy)
    (fun _ _ ha hb ↦ Submodule.add_mem _ ha hb)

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

private theorem exists_matrix_maximalIdeal_bound_split
    (A : Type*) [Ring A] [Algebra ℚ A]
    (Λ : Subalgebra (𝓞 ℚ) A) (hΛ : TauCeti.IntegralOrder.IsOrder ℚ Λ)
    (v₀ : HeightOneSpectrum (𝓞 ℚ))
    (e₀ : (v₀.adicCompletion ℚ) ⊗[ℚ] A ≃ₐ[v₀.adicCompletion ℚ]
      Matrix (Fin (TauCeti.Algebra.deg ℚ A)) (Fin (TauCeti.Algebra.deg ℚ A))
        (v₀.adicCompletion ℚ)) :
    ∃ M₀ : ℕ, ∀ M : Matrix (Fin (TauCeti.Algebra.deg ℚ A)) (Fin (TauCeti.Algebra.deg ℚ A))
        (v₀.adicCompletion ℚ),
      (∀ i j, ∃ z ∈ 𝓂[v₀.adicCompletion ℚ] ^ M₀, (z : v₀.adicCompletion ℚ) = M i j) →
      e₀.symm M ∈ localBaseChangeOrderInt v₀ Λ := by
  classical
  let E₀ := v₀.adicCompletion ℚ
  let n := TauCeti.Algebra.deg ℚ A
  have hex : ∀ p : Fin n × Fin n, ∃ e : ℕ, ∀ r ∈ 𝓂[E₀] ^ e,
      (r : 𝒪[E₀]) • e₀.symm (Matrix.single p.1 p.2 (1 : E₀)) ∈
        Subalgebra.toSubmodule (localBaseChangeOrderInt v₀ Λ) := fun p ↦
    exists_pow_maximalIdeal_mul_le_localBaseChangeOrder A Λ hΛ v₀
      (e₀.symm (Matrix.single p.1 p.2 (1 : E₀)))
  choose ef hef using hex
  let M₀ := Finset.univ.sup ef
  refine ⟨M₀, fun M hM ↦ ?_⟩
  have hM_sum : M = ∑ p : Fin n × Fin n, M p.1 p.2 • Matrix.single p.1 p.2 (1 : E₀) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    rw [Finset.sum_eq_single (i, j)]
    · simp
    · intro p _ hp
      have hne : ¬ (p.1 = i ∧ p.2 = j) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)
      simp [hne]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [hM_sum, map_sum]
  refine (localBaseChangeOrderInt v₀ Λ).sum_mem fun p _ ↦ ?_
  obtain ⟨z, hz, hz_eq⟩ := hM p.1 p.2
  rw [map_smul, ← hz_eq]
  change (z : 𝒪[E₀]) • e₀.symm (Matrix.single p.1 p.2 (1 : E₀)) ∈
    Subalgebra.toSubmodule (localBaseChangeOrderInt v₀ Λ)
  exact hef p z (Ideal.pow_le_pow_right (Finset.le_sup (Finset.mem_univ p)) hz)

private theorem exists_matrix_denom_bound
    {E₀ : Type*} [Field E₀] [ValuativeRel E₀] [TopologicalSpace E₀]
    [IsNonarchimedeanLocalField E₀] {n : ℕ} (M : Matrix (Fin n) (Fin n) E₀) :
    ∃ e : ℕ, ∀ i j, ∀ z ∈ 𝓂[E₀] ^ e, ∃ z' : 𝒪[E₀], (z' : E₀) = M i j * (z : E₀) := by
  classical
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E₀]
  have hϖ_span : 𝓂[E₀] = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hex : ∀ p : Fin n × Fin n, ∃ e : ℕ, (ϖ : E₀) ^ e * M p.1 p.2 ∈ 𝒪[E₀] := fun p ↦ by
    obtain ⟨num, den, hden, hfrac⟩ := IsFractionRing.div_surjective (A := 𝒪[E₀]) (M p.1 p.2)
    have hden0 : den ≠ 0 := nonZeroDivisors.ne_zero hden
    obtain ⟨e, u, hden_eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hden0 hϖ
    refine ⟨e, ?_⟩
    have heq : (ϖ : E₀) ^ e * M p.1 p.2 =
        ((((u⁻¹ : 𝒪[E₀]ˣ) : 𝒪[E₀]) * num : 𝒪[E₀]) : E₀) := by
      have hcoe : (den : E₀) = ((u : 𝒪[E₀]) : E₀) * (ϖ : E₀) ^ e := by
        rw [hden_eq, Subring.coe_mul, Subring.coe_pow]
      have hinv : ((u : 𝒪[E₀]) : E₀) * (((u⁻¹ : 𝒪[E₀]ˣ) : 𝒪[E₀]) : E₀) = 1 := by
        exact_mod_cast congrArg Subtype.val (Units.mul_inv u)
      have hu0 : ((u : 𝒪[E₀]) : E₀) ≠ 0 := fun h ↦ u.ne_zero (Subtype.ext h)
      have hϖ0 : (ϖ : E₀) ≠ 0 := fun h ↦ hϖ.ne_zero (Subtype.ext h)
      rw [← hfrac]; change (ϖ : E₀) ^ e * ((num : E₀) / (den : E₀)) = _
      rw [hcoe, Subring.coe_mul]
      field_simp [hu0, pow_ne_zero e hϖ0]
      rw [mul_assoc, hinv, mul_one]
    rw [heq]; exact Subtype.prop _
  choose ef hef using hex
  let e₀ := Finset.univ.sup ef
  refine ⟨e₀, fun i j z hz ↦ ?_⟩
  have hle : z ∈ 𝓂[E₀] ^ ef (i, j) :=
    Ideal.pow_le_pow_right (Finset.le_sup (Finset.mem_univ (i, j))) hz
  rw [hϖ_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hle
  obtain ⟨q, rfl⟩ := hle
  refine ⟨⟨(ϖ : E₀) ^ ef (i, j) * M i j, hef (i, j)⟩ * q, ?_⟩
  simp only [Subring.coe_mul, Subring.coe_pow]; ring

private theorem strongApprox_pole_clear_ind
    [DecidableEq (HeightOneSpectrum (𝓞 ℚ))]
    (A : Type*) [Ring A] [Algebra ℚ A] [Algebra.IsCentral ℚ A] [IsSimpleRing A]
    [FiniteDimensional ℚ A] (hn : 2 ≤ TauCeti.Algebra.deg ℚ A)
    (hE : TauCeti.Algebra.deg ℚ A ≠ 2 ∨
      ∃ w₀ : NumberField.InfinitePlace ℚ, TauCeti.Algebra.IsSplittingField ℚ A w₀.Completion)
    (Λ : Subalgebra (𝓞 ℚ) A) (hΛ : TauCeti.IntegralOrder.IsOrder ℚ Λ)
    (S S_ram : Finset (HeightOneSpectrum (𝓞 ℚ)))
    (hram : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ S_ram →
      TauCeti.Algebra.IsSplittingField ℚ A (v.adicCompletion ℚ))
    (g : ∀ v ∈ S, ((v.adicCompletion ℚ) ⊗[ℚ] A)ˣ)
    (k : ℕ) :
    ∀ (T : Finset (HeightOneSpectrum (𝓞 ℚ))), Disjoint T (S ∪ S_ram) →
      ∀ (x₀ : Aˣ), TauCeti.Algebra.reducedNorm ℚ A (x₀ : A) = 1 →
      (∀ v (hv : v ∈ S), ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (x₀ : A)) - (g v hv : _) ∈
        (𝓂[v.adicCompletion ℚ] ^ k) • Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ)) →
      (∀ v ∈ S_ram \ S, ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (x₀ : A)) ∈ localBaseChangeOrderInt v Λ) →
      (∀ v, v ∉ S ∪ S_ram ∪ T →
        ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (x₀ : A)) ∈ localBaseChangeOrderInt v Λ) →
      ∃ x : Aˣ,
        TauCeti.Algebra.reducedNorm ℚ A (x : A) = 1 ∧
        (∀ v (hv : v ∈ S),
          ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (x : A)) - (g v hv : _) ∈
            (𝓂[v.adicCompletion ℚ] ^ k) • Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ)) ∧
        (∀ v, v ∉ S →
          ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (x : A)) ∈ localBaseChangeOrderInt v Λ) := by
  classical
  intro T
  induction T using Finset.induction with
  | empty =>
    intro _ x₀ hx₀_n hx₀_S hx₀_ram hx₀_out
    refine ⟨x₀, hx₀_n, hx₀_S, fun v hvS ↦ ?_⟩
    by_cases hv_ram : v ∈ S_ram
    · exact hx₀_ram v (Finset.mem_sdiff.mpr ⟨hv_ram, hvS⟩)
    · exact hx₀_out v (by simp [hvS, hv_ram])
  | @insert v₀ T' hv₀T' ih =>
    intro hdisj x₀ hx₀_n hx₀_S hx₀_ram hx₀_out
    have hv₀_not_SSram : v₀ ∉ S ∪ S_ram :=
      Finset.disjoint_left.mp hdisj (Finset.mem_insert_self v₀ T')
    have hv₀_not_ram : v₀ ∉ S_ram := fun h ↦ hv₀_not_SSram (Finset.mem_union_right _ h)
    have hsplit_v₀ : TauCeti.Algebra.IsSplittingField ℚ A (v₀.adicCompletion ℚ) :=
      hram v₀ hv₀_not_ram
    obtain ⟨e₀'⟩ :=
      (TauCeti.Algebra.isSplittingField_iff_deg ℚ A (v₀.adicCompletion ℚ)).mp hsplit_v₀
    obtain ⟨M₀, hM₀⟩ := exists_matrix_maximalIdeal_bound_split A Λ hΛ v₀ e₀'
    let X₀ : Matrix (Fin (TauCeti.Algebra.deg ℚ A)) (Fin (TauCeti.Algebra.deg ℚ A))
        (v₀.adicCompletion ℚ) := e₀' ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (x₀ : A))
    obtain ⟨e_X₀, he_X₀⟩ := exists_matrix_denom_bound X₀
    let S' : Finset (HeightOneSpectrum (𝓞 ℚ)) := (S ∪ S_ram) ∪ T'
    have hv₀_S' : v₀ ∉ S' := fun h ↦ (Finset.mem_union.mp h).elim hv₀_not_SSram hv₀T'
    have hex_ex : ∀ p : {v // v ∈ S'}, ∃ e : ℕ, ∀ r ∈ 𝓂[p.1.adicCompletion ℚ] ^ e,
        (r : 𝒪[p.1.adicCompletion ℚ]) • ((1 : p.1.adicCompletion ℚ) ⊗ₜ[ℚ] (x₀ : A)) ∈
          Subalgebra.toSubmodule (localBaseChangeOrderInt p.1 Λ) := fun p ↦
      exists_pow_maximalIdeal_mul_le_localBaseChangeOrder A Λ hΛ p.1
        ((1 : p.1.adicCompletion ℚ) ⊗ₜ[ℚ] (x₀ : A))
    choose ef hef using hex_ex
    let e_S' := Finset.univ.sup ef
    let K := max (k + e_S') (M₀ + e_X₀)
    have : NeZero (TauCeti.Algebra.deg ℚ A) := ⟨(TauCeti.Algebra.deg_pos ℚ A).ne'⟩
    have hdet_inv : (e₀' ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (↑x₀⁻¹ : A))).det = 1 := by
      have h1 : (e₀' ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (↑x₀⁻¹ : A))).det =
          TauCeti.Algebra.reducedNorm (v₀.adicCompletion ℚ) _
            (e₀' ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (↑x₀⁻¹ : A))) :=
        (TauCeti.Algebra.reducedNorm_matrix _ _).symm
      rw [h1, TauCeti.Algebra.reducedNorm_algEquiv, TauCeti.Algebra.reducedNorm_includeRight]
      have hx₀_inv_n : TauCeti.Algebra.reducedNorm ℚ A (↑x₀⁻¹ : A) = 1 := by
        have hm := map_mul (TauCeti.Algebra.reducedNorm ℚ A) (x₀ : A) (↑x₀⁻¹ : A)
        rw [Units.mul_inv, map_one, hx₀_n, one_mul] at hm; exact hm.symm
      rw [hx₀_inv_n, map_one]
    let g₀ : Matrix.SpecialLinearGroup (Fin (TauCeti.Algebra.deg ℚ A)) (v₀.adicCompletion ℚ) :=
      ⟨e₀' ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (↑x₀⁻¹ : A)), hdet_inv⟩
    obtain ⟨z, hz_n, hz_v₀, hz_S', hz_out⟩ :=
      exists_norm_one_approx_single_split_place_inst A hn hE Λ hΛ v₀ e₀' g₀ S' hv₀_S' K
    have hx₀z_n : TauCeti.Algebra.reducedNorm ℚ A ((x₀ * z : Aˣ) : A) = 1 := by
      rw [Units.val_mul, map_mul, hx₀_n, hz_n, mul_one]
    have hx₀z_v₀ : ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] ((x₀ * z : Aˣ) : A)) ∈
        localBaseChangeOrderInt v₀ Λ := by
      let Δ := e₀' ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] ((x₀ * z : Aˣ) : A)) - 1
      have hΔ_eq : Δ = X₀ * (e₀' ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (z : A)) - g₀.val) := by
        dsimp only [Δ, X₀, g₀]
        rw [Units.val_mul, show (1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] ((x₀ : A) * (z : A)) =
            ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (x₀ : A)) *
              ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (z : A)) by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul], map_mul, mul_sub]
        have h1 : e₀' ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (x₀ : A)) *
            e₀' ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (↑x₀⁻¹ : A)) = 1 := by
          rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, Units.mul_inv]
          exact map_one _
        rw [h1]
      have hΔ_mem : ∀ i j,
          ∃ w ∈ 𝓂[v₀.adicCompletion ℚ] ^ M₀, (w : v₀.adicCompletion ℚ) = Δ i j := by
        intro i j
        rw [hΔ_eq, Matrix.mul_apply]
        have hterm : ∀ r : Fin (TauCeti.Algebra.deg ℚ A),
            ∃ w ∈ 𝓂[v₀.adicCompletion ℚ] ^ M₀,
              (w : v₀.adicCompletion ℚ) =
                X₀ i r * (e₀' ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (z : A)) - g₀.val) r j := by
          intro r
          obtain ⟨w₀, hw₀, hw₀_eq⟩ := hz_v₀ r j
          let e_v₀ := v₀.integerEquivAdicCompletionIntegers (K := ℚ)
          let w₀' : 𝒪[v₀.adicCompletion ℚ] := e_v₀.symm w₀
          have hw₀'_mem : w₀' ∈ 𝓂[v₀.adicCompletion ℚ] ^ K :=
            map_maximalIdeal_pow_mem_of_ringEquiv e_v₀.symm hw₀
          have hw₀'_eq : (w₀' : v₀.adicCompletion ℚ) =
              (e₀' ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (z : A)) - g₀.val) r j := by
            rw [← hw₀_eq, ← v₀.coe_integerEquivAdicCompletionIntegers w₀',
              RingEquiv.apply_symm_apply]
          have hw₀_K : w₀' ∈ 𝓂[v₀.adicCompletion ℚ] ^ (M₀ + e_X₀) :=
            Ideal.pow_le_pow_right (by dsimp only [K]; omega) hw₀'_mem
          obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[v₀.adicCompletion ℚ]
          have hϖ_span : 𝓂[v₀.adicCompletion ℚ] = Ideal.span {ϖ} :=
            (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
          rw [hϖ_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hw₀_K
          obtain ⟨q, hq⟩ := hw₀_K
          have hw₀_fac : (w₀' : v₀.adicCompletion ℚ) =
              ((ϖ ^ M₀ * q : 𝒪[v₀.adicCompletion ℚ]) : v₀.adicCompletion ℚ) *
                ((ϖ ^ e_X₀ : 𝒪[v₀.adicCompletion ℚ]) : v₀.adicCompletion ℚ) := by
            have h1 := congrArg (fun t : 𝒪[v₀.adicCompletion ℚ] ↦ (t : v₀.adicCompletion ℚ)) hq
            simp only [Subring.coe_mul, Subring.coe_pow, pow_add] at h1
            rw [h1]; simp only [Subring.coe_mul, Subring.coe_pow]; ring
          have hϖe : ϖ ^ e_X₀ ∈ 𝓂[v₀.adicCompletion ℚ] ^ e_X₀ := by
            rw [hϖ_span, Ideal.span_singleton_pow]; exact Ideal.subset_span rfl
          obtain ⟨s, hs⟩ := he_X₀ i r (ϖ ^ e_X₀) hϖe
          refine ⟨(ϖ ^ M₀ * q) * s, Ideal.mul_mem_right _ _ ?_, ?_⟩
          · rw [hϖ_span, Ideal.span_singleton_pow]
            exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
          · rw [← hw₀'_eq, hw₀_fac, Subring.coe_mul, hs]; ring
        choose wf hwf_mem hwf_eq using hterm
        refine ⟨∑ r, wf r, Ideal.sum_mem _ fun r _ ↦ hwf_mem r, ?_⟩
        push_cast; exact Finset.sum_congr rfl fun r _ ↦ hwf_eq r
      have hΔ_ord : e₀'.symm Δ ∈ localBaseChangeOrderInt v₀ Λ := hM₀ Δ hΔ_mem
      have heq : (1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] ((x₀ * z : Aˣ) : A) = 1 + e₀'.symm Δ := by
        dsimp only [Δ]; rw [map_sub, map_one, AlgEquiv.symm_apply_apply]; abel
      rw [heq]
      exact (localBaseChangeOrderInt v₀ Λ).add_mem (localBaseChangeOrderInt v₀ Λ).one_mem hΔ_ord
    have hdisj' : Disjoint T' (S ∪ S_ram) :=
      Finset.disjoint_of_subset_left (Finset.subset_insert v₀ T') hdisj
    have hx₀_diff : ∀ v ∈ S',
        ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] ((x₀ * z : Aˣ) : A)) -
          ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (x₀ : A)) ∈
            (𝓂[v.adicCompletion ℚ] ^ k) •
              Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ) := fun v hvS' ↦ by
      have hzs := mem_maximalIdeal_pow_smul_from_completionIntegers v Λ K
        ((tmul_sub_one_mem_pow_smul_localBaseChangeOrder_iff ℚ v Λ _ _).mpr (hz_S' v hvS'))
      have hrew : ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] ((x₀ * z : Aˣ) : A)) -
          ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (x₀ : A)) =
          ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (x₀ : A)) *
            (((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (z : A)) - 1) := by
        rw [Units.val_mul, show (1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] ((x₀ : A) * (z : A)) =
            ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (x₀ : A)) *
              ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (z : A)) by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul], mul_sub, mul_one]
      rw [hrew]
      refine mul_ideal_pow_smul_left_of_pow_mul_mem _ (e := e_S') (fun r hr ↦ hef ⟨v, hvS'⟩ r
        (Ideal.pow_le_pow_right (Finset.le_sup (Finset.mem_univ _)) hr)) ?_
      exact ideal_smul_mono_left (Ideal.pow_le_pow_right (by dsimp only [K]; omega)) hzs
    refine ih hdisj' (x₀ * z) hx₀z_n (fun v hvS ↦ ?_) (fun v hv_ram ↦ ?_) (fun v hv_out ↦ ?_)
    · have hvS' : v ∈ S' := Finset.mem_union_left _ (Finset.mem_union_left _ hvS)
      rw [show ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] ((x₀ * z : Aˣ) : A)) - (g v hvS : _) =
          (((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] ((x₀ * z : Aˣ) : A)) -
            ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (x₀ : A))) +
            (((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (x₀ : A)) - (g v hvS : _)) by abel]
      exact Submodule.add_mem _ (hx₀_diff v hvS') (hx₀_S v hvS)
    · have hvS' : v ∈ S' :=
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mp hv_ram).1)
      rw [show (1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] ((x₀ * z : Aˣ) : A) =
          (((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] ((x₀ * z : Aˣ) : A)) -
            ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (x₀ : A))) +
            ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (x₀ : A)) by abel]
      exact (localBaseChangeOrderInt v Λ).add_mem (Submodule.smul_le_right (hx₀_diff v hvS'))
        (hx₀_ram v hv_ram)
    · by_cases hv_v₀ : v = v₀
      · subst hv_v₀; exact hx₀z_v₀
      · have hvS' : v ∉ S' := by
          intro hmem; apply hv_out; simp only [S', Finset.mem_union] at hmem
          rcases hmem with (h1 | h2) | h3
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
          · exact Finset.mem_union_right _ h3
        have hv_ins : v ∉ S ∪ S_ram ∪ insert v₀ T' := fun hmem ↦
          hv_out (by simp only [Finset.mem_union, Finset.mem_insert] at hmem ⊢; tauto)
        rw [Units.val_mul, show (1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] ((x₀ : A) * (z : A)) =
            ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (x₀ : A)) *
              ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (z : A)) by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]]
        exact (localBaseChangeOrderInt v Λ).mul_mem (hx₀_out v hv_ins)
          ((tmul_mem_localBaseChangeOrder_iff ℚ v Λ _).mpr (hz_out v hvS' hv_v₀))

private structure NormApproxLowered (m : ℕ) : Type where
  coords : Fin m → ℚ

/-- **Full Strong Approximation for `SL₁(A)` over `ℚ` under the Eichler Condition** (Eichler 1938;
Kneser 1965; Reiner 2003, Theorem 34.9): for a finite-dimensional central simple `ℚ`-algebra `A` of
degree `≥ 2` satisfying `deg ℚ A ≠ 2` or splitting at an archimedean place, any `𝓞 ℚ`-order `Λ`,
any finite set `S` of finite places, any tuple `(g_v)_{v ∈ S}` of reduced norm-`1` local units, and
any `k : ℕ`, there exists `x : Aˣ` with `reducedNorm ℚ A x = 1` approximating `g_v` modulo
`𝓂_v ^ k • Λ_v` for `v ∈ S` and lying in `Λ_v` for all `v ∉ S`.

Note: the statement uses the `HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v` instance on
`v.adicCompletion ℚ` (matching `localBaseChangeOrder`), which is propositionally equal to but
not definitionally equal to `DivisionRing.toRatAlgebra`. -/
theorem eichler_strongApprox_rat
    (A : Type*) [Ring A] [Algebra ℚ A] [Algebra.IsCentral ℚ A] [IsSimpleRing A]
    [FiniteDimensional ℚ A] (hn : 2 ≤ TauCeti.Algebra.deg ℚ A)
    (hE : TauCeti.Algebra.deg ℚ A ≠ 2 ∨
      ∃ w₀ : NumberField.InfinitePlace ℚ, TauCeti.Algebra.IsSplittingField ℚ A w₀.Completion)
    (Λ : Subalgebra (𝓞 ℚ) A) (hΛ : TauCeti.IntegralOrder.IsOrder ℚ Λ)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (g : ∀ v ∈ S, ((v.adicCompletion ℚ) ⊗[ℚ] A)ˣ)
    (hg : ∀ v (hv : v ∈ S),
      TauCeti.Algebra.reducedNorm (v.adicCompletion ℚ) ((v.adicCompletion ℚ) ⊗[ℚ] A)
        (g v hv : (v.adicCompletion ℚ) ⊗[ℚ] A) = 1)
    (k : ℕ) :
    ∃ x : Aˣ,
      TauCeti.Algebra.reducedNorm ℚ A (x : A) = 1 ∧
      (∀ v (hv : v ∈ S),
        ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (x : A)) - (g v hv : (v.adicCompletion ℚ) ⊗[ℚ] A) ∈
          (IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) ^ k) •
            Subalgebra.toSubmodule (localBaseChangeOrder ℚ v Λ)) ∧
      (∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ), v ∉ S →
        ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (x : A)) ∈ localBaseChangeOrder ℚ v Λ) := by
  classical
  let b := Module.finBasis ℚ A
  let B := NormApproxLowered (Module.finrank ℚ A)
  let φ : B ≃ A :=
    ⟨fun c ↦ b.equivFun.symm c.coords, fun a ↦ ⟨b.equivFun a⟩,
      fun ⟨c⟩ ↦ congrArg NormApproxLowered.mk (b.equivFun.apply_symm_apply c), fun a ↦ by simp⟩
  let _ : Ring B := φ.ring
  let _ : Algebra ℚ B := φ.algebra ℚ
  let eAlg : B ≃ₐ[ℚ] A := φ.algEquiv ℚ
  have : Algebra.IsCentral ℚ B := ⟨fun d hd ↦ by
    have hdA : eAlg d ∈ Subalgebra.center ℚ A := by
      rw [Subalgebra.mem_center_iff]; intro a; obtain ⟨y, rfl⟩ := eAlg.surjective a
      rw [← map_mul, ← map_mul, Subalgebra.mem_center_iff.mp hd y]
    obtain ⟨c, hc⟩ := Algebra.IsCentral.out hdA
    exact ⟨c, eAlg.injective (by simpa using hc)⟩⟩
  have : IsSimpleRing B := IsSimpleRing.of_ringEquiv eAlg.symm.toRingEquiv inferInstance
  have : FiniteDimensional ℚ B := Module.Finite.equiv eAlg.symm.toLinearEquiv
  let f_inv : HeightOneSpectrum (𝓞 ℚ) → AddCircle (1 : ℚ) := fun v ↦
    TauCeti.BrauerGroup.finiteInvAt ℚ v (Additive.ofMul (BrauerGroup.mk (CSA.of ℚ B)))
  have hf_fin : f_inv.HasFiniteSupport := TauCeti.BrauerGroup.hasFiniteSupport_finiteInvAt ℚ _
  let S_ram : Finset (HeightOneSpectrum (𝓞 ℚ)) := hf_fin.toFinset
  have hram : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ S_ram →
      TauCeti.Algebra.IsSplittingField ℚ A (v.adicCompletion ℚ) := fun v hv ↦ by
    have h0 : f_inv v = 0 := Classical.byContradiction fun hne ↦ hv (hf_fin.mem_toFinset.mpr hne)
    exact (TauCeti.Algebra.isSplittingField_congr ℚ B (v.adicCompletion ℚ) eAlg).mp
      (isSplittingField_rat_congr (v.adicCompletion ℚ) _ _
        ((Algebra.finiteInvAt_mk_eq_zero_iff_isSplittingField ℚ v B).mp h0))
  let T₀ : Finset (HeightOneSpectrum (𝓞 ℚ)) := S ∪ S_ram
  let g₀ : ∀ v ∈ T₀, ((v.adicCompletion ℚ) ⊗[ℚ] A)ˣ := fun v _ ↦
    if hv : v ∈ S then g v hv else 1
  have hg₀ : ∀ v (hv : v ∈ T₀),
      TauCeti.Algebra.reducedNorm (v.adicCompletion ℚ) ((v.adicCompletion ℚ) ⊗[ℚ] A)
        (g₀ v hv : _) = 1 := fun v hv ↦ by
    dsimp only [g₀]; split_ifs with hvS; exacts [hg v hvS, map_one _]
  obtain ⟨y, hy_n, hy_T₀⟩ := exists_norm_one_weak_approx_rat A Λ hΛ T₀ g₀ hg₀ k
  obtain ⟨N_y, hNy_pos, hNy_mem⟩ := exists_pos_nat_smul_mem_order hΛ (y : A)
  have hNy_ideal : Ideal.span {(N_y : 𝓞 ℚ)} ≠ 0 := by
    rw [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hNy_pos.ne'
  have hfin_bad : {v : HeightOneSpectrum (𝓞 ℚ) | (N_y : 𝓞 ℚ) ∈ v.asIdeal}.Finite :=
    (Ideal.finite_factors hNy_ideal).subset fun _ hv ↦
      Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv))
  let S_bad : Finset (HeightOneSpectrum (𝓞 ℚ)) := hfin_bad.toFinset
  let T : Finset (HeightOneSpectrum (𝓞 ℚ)) := S_bad \ T₀
  have hdisj : Disjoint T T₀ := Finset.sdiff_disjoint
  have hy_S : ∀ v (hv : v ∈ S), ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (y : A)) - (g v hv : _) ∈
      (𝓂[v.adicCompletion ℚ] ^ k) • Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ) := by
    intro v hv
    have h1 := hy_T₀ v (Finset.mem_union_left _ hv)
    dsimp only [g₀] at h1; split_ifs at h1
    exact mem_maximalIdeal_pow_smul_from_completionIntegers v Λ k h1
  have hy_ram : ∀ v ∈ S_ram \ S,
      ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (y : A)) ∈ localBaseChangeOrderInt v Λ := by
    intro v hv
    have hvS : v ∉ S := (Finset.mem_sdiff.mp hv).2
    have h1 := hy_T₀ v (Finset.mem_union_right _ (Finset.mem_sdiff.mp hv).1)
    dsimp only [g₀] at h1; split_ifs at h1
    have hmem := Submodule.smul_le_right h1
    have hadd := (localBaseChangeOrder ℚ v Λ).add_mem hmem (localBaseChangeOrder ℚ v Λ).one_mem
    change (1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (y : A) ∈ localBaseChangeOrder ℚ v Λ
    simpa only [Units.val_one, sub_add_cancel] using hadd
  have hy_out : ∀ v, v ∉ S ∪ S_ram ∪ T →
      ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (y : A)) ∈ localBaseChangeOrderInt v Λ := by
    intro v hv
    have hv_not_Sbad : v ∉ S_bad := fun hmem ↦ hv (by
      by_cases hvT₀ : v ∈ T₀
      · exact Finset.mem_union_left _ hvT₀
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hmem, hvT₀⟩))
    have hv_not_Ny : (N_y : 𝓞 ℚ) ∉ v.asIdeal := fun h ↦ hv_not_Sbad (hfin_bad.mem_toFinset.mpr h)
    exact mem_localBaseChangeOrder_of_nat_smul_mem_and_notMem v hNy_pos hNy_mem hv_not_Ny
  obtain ⟨x, hx_n, hx_S, hx_out⟩ := strongApprox_pole_clear_ind A hn hE Λ hΛ S S_ram hram g k T
    hdisj y hy_n hy_S hy_ram hy_out
  exact ⟨x, hx_n, fun v hv ↦ mem_maximalIdeal_pow_smul_to_completionIntegers v Λ k (hx_S v hv),
    hx_out⟩

end StrongApproxRat

/-! ### Part 2: Eichler's Principal Left-Lattice Theorem over `ℚ` in `Type` -/

section EichlerPrincipalZero

private noncomputable def orderIntToRingOfIntegers {A : Type} [Ring A] [Algebra ℚ A]
    (Λ : Subalgebra ℤ A) : Subalgebra (𝓞 ℚ) A where
  carrier := (Λ : Set A)
  mul_mem' := Λ.mul_mem
  add_mem' := Λ.add_mem
  algebraMap_mem' r := by
    change algebraMap (𝓞 ℚ) A r ∈ Λ
    have h1 : algebraMap (𝓞 ℚ) A r = algebraMap ℤ A (Rat.ringOfIntegersEquiv r) := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        ← Int.cast_smul_eq_zsmul ℚ]
      change (r : ℚ) • (1 : A) = ((Rat.ringOfIntegersEquiv r : ℤ) : ℚ) • (1 : A)
      simp
    rw [h1]; exact Λ.algebraMap_mem _

private noncomputable def submoduleIntToRingOfIntegers {A : Type} [Ring A] [Algebra ℚ A]
    (I : Submodule ℤ A) : Submodule (𝓞 ℚ) A where
  carrier := (I : Set A)
  add_mem' := I.add_mem
  zero_mem' := I.zero_mem
  smul_mem' r x hx := by
    change (r : ℚ) • x ∈ I
    have h1 : (r : ℚ) = ((Rat.ringOfIntegersEquiv r : ℤ) : ℚ) := by simp
    rw [h1, Int.cast_smul_eq_zsmul ℚ]
    exact I.smul_mem (Rat.ringOfIntegersEquiv r) hx

private lemma fg_of_carrier_eq_int_ringOfIntegers
    {A : Type} [Ring A] {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
    [Algebra R₁ A] [Algebra R₂ A] (eR : R₁ ≃+* R₂)
    (hsm : ∀ (r : R₁) (a : A), r • a = eR r • a)
    {M₁ : Submodule R₁ A} {M₂ : Submodule R₂ A} (hcar : (M₁ : Set A) = (M₂ : Set A))
    (h1 : M₁.FG) : M₂.FG := by
  obtain ⟨s, hs⟩ := h1
  refine ⟨s, le_antisymm (Submodule.span_le.mpr fun y hy ↦ by
    rw [← hcar]; exact hs ▸ Submodule.subset_span hy) fun x hx ↦ ?_⟩
  have hx' : x ∈ Submodule.span R₁ (s : Set A) := by
    have : M₁ = Submodule.span R₁ (s : Set A) := hs.symm
    rw [← this]; change x ∈ (M₁ : Set A); rw [hcar]; exact hx
  refine Submodule.span_induction (fun y hy ↦ Submodule.subset_span hy)
    (Submodule.zero_mem _) (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
    (fun r y _ hy ↦ by rw [hsm r y]; exact Submodule.smul_mem _ (eR r) hy) hx'

private theorem isOrder_orderIntToRingOfIntegers {A : Type} [Ring A] [Algebra ℚ A]
    {Λ : Subalgebra ℤ A} (hΛ : TauCeti.IntegralOrder.IsOrder ℚ Λ) :
    TauCeti.IntegralOrder.IsOrder ℚ (orderIntToRingOfIntegers Λ) := by
  have hfg : (Subalgebra.toSubmodule (orderIntToRingOfIntegers Λ)).FG :=
    fg_of_carrier_eq_int_ringOfIntegers Rat.ringOfIntegersEquiv.symm
      (fun z a ↦ by
        rw [← Int.cast_smul_eq_zsmul ℚ]
        change (z : ℚ) • a = ((Rat.ringOfIntegersEquiv.symm z : 𝓞 ℚ) : ℚ) • a
        simp)
      rfl ((Module.Finite.iff_fg (N := Subalgebra.toSubmodule Λ)).mp hΛ.finite)
  exact (TauCeti.IntegralOrder.isOrder_iff (F := ℚ) (Λ := orderIntToRingOfIntegers Λ)).mpr
    ⟨(Module.Finite.iff_fg (N := Subalgebra.toSubmodule _)).mpr hfg, by
      change Submodule.span ℚ (Λ : Set A) = ⊤; exact hΛ.span_eq_top⟩

private theorem isMaximalOrder_orderIntToRingOfIntegers {A : Type} [Ring A] [Algebra ℚ A]
    {Λ : Subalgebra ℤ A} (hΛ : TauCeti.IntegralOrder.IsMaximalOrder ℚ Λ) :
    TauCeti.IntegralOrder.IsMaximalOrder ℚ (orderIntToRingOfIntegers Λ) := by
  refine ⟨isOrder_orderIntToRingOfIntegers hΛ.isOrder, fun Λ' hΛ' hle ↦ ?_⟩
  let Λ'Z : Subalgebra ℤ A :=
    { carrier := (Λ' : Set A), mul_mem' := Λ'.mul_mem, add_mem' := Λ'.add_mem
      algebraMap_mem' := fun z ↦ by
        have h1 : algebraMap ℤ A z = algebraMap (𝓞 ℚ) A (Rat.ringOfIntegersEquiv.symm z) := by
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
            ← Int.cast_smul_eq_zsmul ℚ]
          change (z : ℚ) • (1 : A) = ((Rat.ringOfIntegersEquiv.symm z : 𝓞 ℚ) : ℚ) • (1 : A)
          simp
        rw [h1]; exact Λ'.algebraMap_mem _ }
  have hfg : (Subalgebra.toSubmodule Λ'Z).FG :=
    fg_of_carrier_eq_int_ringOfIntegers Rat.ringOfIntegersEquiv
      (fun r a ↦ by
        rw [← Int.cast_smul_eq_zsmul ℚ]
        change ((r : 𝓞 ℚ) : ℚ) • a = ((Rat.ringOfIntegersEquiv r : ℤ) : ℚ) • a
        simp)
      rfl ((Module.Finite.iff_fg (N := Subalgebra.toSubmodule Λ')).mp hΛ'.finite)
  have hΛ'Z_ord : TauCeti.IntegralOrder.IsOrder ℚ Λ'Z :=
    (TauCeti.IntegralOrder.isOrder_iff (F := ℚ) (Λ := Λ'Z)).mpr
      ⟨(Module.Finite.iff_fg (N := Subalgebra.toSubmodule Λ'Z)).mpr hfg, hΛ'.span_eq_top⟩
  have heq := hΛ.eq_of_le hΛ'Z_ord (fun x hx ↦ hle hx)
  exact fun x hx ↦ (SetLike.ext_iff.mp heq x).mpr hx

private theorem isFullLattice_submoduleIntToRingOfIntegers {A : Type} [Ring A] [Algebra ℚ A]
    {I : Submodule ℤ A} (hI : I.IsFullLattice ℚ) :
    (submoduleIntToRingOfIntegers I).IsFullLattice ℚ := by
  have hfg : (submoduleIntToRingOfIntegers I).FG :=
    fg_of_carrier_eq_int_ringOfIntegers Rat.ringOfIntegersEquiv.symm
      (fun z a ↦ by
        rw [← Int.cast_smul_eq_zsmul ℚ]
        change (z : ℚ) • a = ((Rat.ringOfIntegersEquiv.symm z : 𝓞 ℚ) : ℚ) • a
        simp)
      rfl ((Module.Finite.iff_fg).mp hI.finite)
  have : (submoduleIntToRingOfIntegers I).IsLattice ℚ := Submodule.IsLattice.of_fg ℚ hfg
  exact ⟨by change Submodule.span ℚ (I : Set A) = ⊤; exact hI.span_eq_top⟩

private noncomputable def localBaseChangeSubmodule
    {A : Type} [Ring A] [Algebra ℚ A] (v : HeightOneSpectrum (𝓞 ℚ))
    (I₀ : Submodule (𝓞 ℚ) A) :
    Submodule 𝒪[v.adicCompletion ℚ] ((v.adicCompletion ℚ) ⊗[ℚ] A) where
  carrier := ((Submodule.baseChange (v.adicCompletionIntegers ℚ) I₀).map
    (adicCompletionTensorAlgEquiv ℚ v).toLinearEquiv.toLinearMap : Set _)
  add_mem' ha hb := Submodule.add_mem _ ha hb
  zero_mem' := Submodule.zero_mem _
  smul_mem' r x hx := by
    let r' := v.integerEquivAdicCompletionIntegers r
    have hsm : (r : 𝒪[v.adicCompletion ℚ]) • x = (r' : v.adicCompletionIntegers ℚ) • x := by
      change (r : v.adicCompletion ℚ) • x = (r' : v.adicCompletion ℚ) • x
      rw [v.coe_integerEquivAdicCompletionIntegers]
    rw [hsm]
    exact Submodule.smul_mem _ r' hx

private theorem localBaseChangeSubmodule_mulRight
    {A : Type} [Ring A] [Algebra ℚ A] (v : HeightOneSpectrum (𝓞 ℚ))
    (Λ₀ : Subalgebra (𝓞 ℚ) A) (u : Aˣ) :
    localBaseChangeSubmodule v
        ((Subalgebra.toSubmodule Λ₀).map (LinearMap.mulRight (𝓞 ℚ) (u : A))) =
      (Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ₀)).map
        (LinearMap.mulRight 𝒪[v.adicCompletion ℚ] ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (u : A))) := by
  apply le_antisymm
  · rintro _ ⟨y, hy, rfl⟩
    rw [Submodule.baseChange_eq_span] at hy
    induction hy using Submodule.span_induction with
    | mem _ hmem =>
      rcases hmem with ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      dsimp only [TensorProduct.mk_apply]
      change (adicCompletionTensorAlgEquiv ℚ v)
        ((1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (b * (u : A))) ∈ _
      rw [adicCompletionTensorAlgEquiv_tmul, show ((1 : v.adicCompletionIntegers ℚ) :
          v.adicCompletion ℚ) ⊗ₜ[ℚ] (b * (u : A)) =
          ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] b) * ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (u : A)) by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]; rfl]
      refine Submodule.mem_map_of_mem ?_
      change (1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] b ∈ localBaseChangeOrder ℚ v Λ₀
      rw [tmul_mem_localBaseChangeOrder_iff]
      exact Submodule.tmul_mem_baseChange_of_mem (p := Λ₀.toSubmodule) 1 hb
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
    | smul r x _ ih =>
      rw [map_smul]
      let r' : 𝒪[v.adicCompletion ℚ] := v.integerEquivAdicCompletionIntegers.symm r
      convert Submodule.smul_mem _ r' ih using 1
      rw [← algebraMap_smul (v.adicCompletion ℚ) r, ← algebraMap_smul (v.adicCompletion ℚ) r']
      congr 1
      change (r : v.adicCompletion ℚ) = (r' : v.adicCompletion ℚ)
      rw [← v.coe_integerEquivAdicCompletionIntegers r',
        show v.integerEquivAdicCompletionIntegers r' = r from RingEquiv.apply_symm_apply _ r]
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨t, rfl⟩ := (adicCompletionTensorAlgEquiv ℚ v).surjective z
    change (adicCompletionTensorAlgEquiv ℚ v) t ∈ localBaseChangeOrder ℚ v Λ₀ at hz
    rw [mem_localBaseChangeOrder_iff, AlgEquiv.symm_apply_apply] at hz
    change t ∈ Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ₀ at hz
    change (adicCompletionTensorAlgEquiv ℚ v) t * ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (u : A)) ∈
      (Submodule.baseChange (v.adicCompletionIntegers ℚ)
        ((Subalgebra.toSubmodule Λ₀).map (LinearMap.mulRight (𝓞 ℚ) (u : A)))).map
        (adicCompletionTensorAlgEquiv ℚ v).toLinearEquiv.toLinearMap
    rw [show (adicCompletionTensorAlgEquiv ℚ v) t * ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (u : A)) =
        (adicCompletionTensorAlgEquiv ℚ v)
          (t * ((1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (u : A))) by
      rw [map_mul, adicCompletionTensorAlgEquiv_tmul]; rfl]
    refine Submodule.mem_map_of_mem ?_
    rw [← Subalgebra.mem_toSubmodule, Subalgebra.toSubmodule_baseChange,
      Submodule.baseChange_eq_span] at hz
    induction hz using Submodule.span_induction with
    | mem _ hmem =>
      rcases hmem with ⟨x, hx, rfl⟩
      dsimp only [TensorProduct.mk_apply]
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      exact Submodule.tmul_mem_baseChange_of_mem _ (Submodule.mem_map_of_mem hx)
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add _ _ _ _ ihx ihy => rw [add_mul]; exact Submodule.add_mem _ ihx ihy
    | smul r _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ih

private lemma mem_localBaseChangeOrderInt_of_approx
    {A : Type} [Ring A] [Algebra ℚ A] (Λ₀ : Subalgebra (𝓞 ℚ) A)
    (v : HeightOneSpectrum (𝓞 ℚ)) (k k_v : ℕ) (hk : k_v ≤ k)
    (x g g_inv : (v.adicCompletion ℚ) ⊗[ℚ] A) (hgg : g * g_inv = 1)
    (hx : x - g ∈ (IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) ^ k) •
      Subalgebra.toSubmodule (localBaseChangeOrder ℚ v Λ₀))
    (hg_inv : ∀ r ∈ 𝓂[v.adicCompletion ℚ] ^ k_v,
      (r : 𝒪[v.adicCompletion ℚ]) • g_inv ∈ Subalgebra.toSubmodule (localBaseChangeOrder ℚ v Λ₀)) :
    x * g_inv ∈ localBaseChangeOrderInt v Λ₀ := by
  rw [show x * g_inv = 1 + (x - g) * g_inv by rw [sub_mul, hgg, add_sub_cancel]]
  refine (localBaseChangeOrderInt v Λ₀).add_mem (localBaseChangeOrderInt v Λ₀).one_mem ?_
  have hdiff := ideal_smul_mono_left (Ideal.pow_le_pow_right hk) hx
  refine Submodule.smul_induction_on
    (p := fun t ↦ t * g_inv ∈ localBaseChangeOrderInt v Λ₀) hdiff
    (fun r hr z hz ↦ ?_)
    (fun _ _ ha hb ↦ by rw [add_mul]; exact (localBaseChangeOrderInt v Λ₀).add_mem ha hb)
  let e := v.integerEquivAdicCompletionIntegers (K := ℚ)
  let r' : 𝒪[v.adicCompletion ℚ] := e.symm r
  have hr' : r' ∈ 𝓂[v.adicCompletion ℚ] ^ k_v := map_maximalIdeal_pow_mem_of_ringEquiv e.symm hr
  have hrz : r • z = (r' : 𝒪[v.adicCompletion ℚ]) • z := by
    change ((r : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) • z =
      ((r' : 𝒪[v.adicCompletion ℚ]) : v.adicCompletion ℚ) • z
    rw [← v.coe_integerEquivAdicCompletionIntegers r', show e r' = r from e.apply_symm_apply r]
  rw [hrz, smul_mul_assoc, ← mul_smul_comm]
  exact (localBaseChangeOrderInt v Λ₀).mul_mem hz (hg_inv r' hr')

private lemma map_mulRight_eq_of_unit_mul
    {A : Type} [Ring A] [Algebra ℚ A] (Λ₀ : Subalgebra (𝓞 ℚ) A)
    (v : HeightOneSpectrum (𝓞 ℚ)) (u : Aˣ) (α' : ((v.adicCompletion ℚ) ⊗[ℚ] A)ˣ)
    (w : (localBaseChangeOrderInt v Λ₀)ˣ)
    (hw : (w : (v.adicCompletion ℚ) ⊗[ℚ] A) =
      ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (u : A)) * (↑α'⁻¹ : (v.adicCompletion ℚ) ⊗[ℚ] A)) :
    (Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ₀)).map
        (LinearMap.mulRight 𝒪[v.adicCompletion ℚ] ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (u : A))) =
      (Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ₀)).map
        (LinearMap.mulRight 𝒪[v.adicCompletion ℚ] (α' : (v.adicCompletion ℚ) ⊗[ℚ] A)) := by
  ext z; simp only [Submodule.mem_map, LinearMap.mulRight_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨a * (w : (v.adicCompletion ℚ) ⊗[ℚ] A),
      (localBaseChangeOrderInt v Λ₀).mul_mem ha w.1.2, ?_⟩
    change (a * (w : (v.adicCompletion ℚ) ⊗[ℚ] A)) * (α' : (v.adicCompletion ℚ) ⊗[ℚ] A) =
      a * ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (u : A))
    rw [mul_assoc, hw, mul_assoc, Units.inv_mul, mul_one]
  · rintro ⟨a, ha, rfl⟩
    refine ⟨a * (↑(w⁻¹ : (localBaseChangeOrderInt v Λ₀)ˣ) : (v.adicCompletion ℚ) ⊗[ℚ] A),
      (localBaseChangeOrderInt v Λ₀).mul_mem ha (w⁻¹).1.2, ?_⟩
    have hwi : (↑(w⁻¹ : (localBaseChangeOrderInt v Λ₀)ˣ) : (v.adicCompletion ℚ) ⊗[ℚ] A) *
        (w : (v.adicCompletion ℚ) ⊗[ℚ] A) = 1 :=
      congrArg (fun t : localBaseChangeOrderInt v Λ₀ ↦
        (t : (v.adicCompletion ℚ) ⊗[ℚ] A)) (Units.inv_mul w)
    have hwu : (↑(w⁻¹ : (localBaseChangeOrderInt v Λ₀)ˣ) : (v.adicCompletion ℚ) ⊗[ℚ] A) *
        ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (u : A)) = (α' : (v.adicCompletion ℚ) ⊗[ℚ] A) := by
      calc _ = (↑(w⁻¹ : (localBaseChangeOrderInt v Λ₀)ˣ) : (v.adicCompletion ℚ) ⊗[ℚ] A) *
              (((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (u : A)) *
                (↑α'⁻¹ : (v.adicCompletion ℚ) ⊗[ℚ] A)) * (α' : (v.adicCompletion ℚ) ⊗[ℚ] A) := by
            rw [mul_assoc, mul_assoc, Units.inv_mul, mul_one]
        _ = ((↑(w⁻¹ : (localBaseChangeOrderInt v Λ₀)ˣ) : (v.adicCompletion ℚ) ⊗[ℚ] A) *
              (w : (v.adicCompletion ℚ) ⊗[ℚ] A)) * (α' : (v.adicCompletion ℚ) ⊗[ℚ] A) := by
            rw [← hw]
        _ = (α' : (v.adicCompletion ℚ) ⊗[ℚ] A) := by rw [hwi, one_mul]
    change (a * (↑(w⁻¹ : (localBaseChangeOrderInt v Λ₀)ˣ) : (v.adicCompletion ℚ) ⊗[ℚ] A)) *
        ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (u : A)) = a * (α' : (v.adicCompletion ℚ) ⊗[ℚ] A)
    rw [mul_assoc, hwu]

private lemma eichler_principal_local_unit_and_glue
    {A : Type} [Ring A] [Algebra ℚ A] [Algebra.IsCentral ℚ A]
    [IsSimpleRing A] [FiniteDimensional ℚ A]
    (Λ₀ : Subalgebra (𝓞 ℚ) A) (hΛ₀_max : TauCeti.IntegralOrder.IsMaximalOrder ℚ Λ₀)
    (I₀ : Submodule (𝓞 ℚ) A) (S₀ : Finset (HeightOneSpectrum (𝓞 ℚ)))
    (α' : ∀ v : HeightOneSpectrum (𝓞 ℚ), ((v.adicCompletion ℚ) ⊗[ℚ] A)ˣ)
    (hα'_lat : ∀ v, localBaseChangeSubmodule v I₀ =
      (Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ₀)).map
        (LinearMap.mulRight 𝒪[v.adicCompletion ℚ] (α' v : (v.adicCompletion ℚ) ⊗[ℚ] A)))
    (hα'_out : ∀ v, v ∉ S₀ →
      (↑(α' v)⁻¹ : (v.adicCompletion ℚ) ⊗[ℚ] A) ∈ localBaseChangeOrderInt v Λ₀)
    (β : Aˣ) (N₁ : ℕ) (hN₁_pos : 0 < N₁) (hN₁_mem : (N₁ : ℚ) • (β : A) ∈ Λ₀)
    (S : Finset (HeightOneSpectrum (𝓞 ℚ))) (hS₀ : ∀ v, v ∈ S₀ → v ∈ S)
    (hS₁ : ∀ v, v ∉ S → (N₁ : 𝓞 ℚ) ∉ v.asIdeal)
    (g_v : ∀ v : HeightOneSpectrum (𝓞 ℚ), ((v.adicCompletion ℚ) ⊗[ℚ] A)ˣ)
    (hg_def : ∀ v, g_v v = α' v *
      (Units.map (Algebra.TensorProduct.includeRight (R := ℚ)
        (A := v.adicCompletion ℚ) (B := A)).toMonoidHom β)⁻¹)
    (hg_norm : ∀ v, TauCeti.Algebra.reducedNorm (v.adicCompletion ℚ) _
      (g_v v : (v.adicCompletion ℚ) ⊗[ℚ] A) = 1)
    (k : ℕ) (kf : {v // v ∈ S} → ℕ) (hk_le : ∀ p, kf p ≤ k)
    (hkf : ∀ p : {v // v ∈ S}, ∀ r ∈ 𝓂[p.1.adicCompletion ℚ] ^ kf p,
      (r : 𝒪[p.1.adicCompletion ℚ]) • (↑(g_v p.1)⁻¹ : (p.1.adicCompletion ℚ) ⊗[ℚ] A) ∈
        Subalgebra.toSubmodule (localBaseChangeOrder ℚ p.1 Λ₀))
    (x : Aˣ) (hx_norm : TauCeti.Algebra.reducedNorm ℚ A (x : A) = 1)
    (hx_S : ∀ v ∈ S, ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (x : A)) -
        (g_v v : (v.adicCompletion ℚ) ⊗[ℚ] A) ∈
      (IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) ^ k) •
        Subalgebra.toSubmodule (localBaseChangeOrder ℚ v Λ₀))
    (hx_out : ∀ v, v ∉ S → ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (x : A)) ∈
      localBaseChangeOrder ℚ v Λ₀)
    {Λ : Subalgebra ℤ A} {I : Submodule ℤ A}
    (hiff : ∀ z, (z ∈ I₀ ↔ z ∈ (Subalgebra.toSubmodule Λ₀).map
        (LinearMap.mulRight (𝓞 ℚ) (x * β : Aˣ).1)) →
      (z ∈ I ↔ z ∈ (Subalgebra.toSubmodule Λ).map (LinearMap.mulRight ℤ ((x * β : Aˣ) : A)))) :
    ∃ u : Aˣ, I = (Subalgebra.toSubmodule Λ).map (LinearMap.mulRight ℤ (u : A)) := by
  let u : Aˣ := x * β
  have hu_loc : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      ∃ w : (localBaseChangeOrderInt v Λ₀)ˣ,
        (w : (v.adicCompletion ℚ) ⊗[ℚ] A) =
          ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (u : A)) *
            (↑(α' v)⁻¹ : (v.adicCompletion ℚ) ⊗[ℚ] A) := fun v ↦ by
    let E := v.adicCompletion ℚ
    let Λv := localBaseChangeOrderInt v Λ₀
    let incl : Aˣ →* (E ⊗[ℚ] A)ˣ := Units.map
      (Algebra.TensorProduct.includeRight (R := ℚ) (A := E) (B := A)).toMonoidHom
    have hΛv_ord : TauCeti.IntegralOrder.IsOrder E Λv :=
      (isMaximalOrder_localBaseChangeOrderInt v hΛ₀_max).isOrder
    have hunit_eq : incl u * (α' v)⁻¹ = incl x * (g_v v)⁻¹ := by
      dsimp only [u, incl]; rw [map_mul, hg_def v]; group
    have heq_val : ((1 : E) ⊗ₜ[ℚ] (u : A)) * (↑(α' v)⁻¹ : E ⊗[ℚ] A) =
        (incl x : E ⊗[ℚ] A) * (↑(g_v v)⁻¹ : E ⊗[ℚ] A) := by
      have h1 : (incl u : E ⊗[ℚ] A) = (1 : E) ⊗ₜ[ℚ] (u : A) := rfl
      rw [← h1, ← Units.val_mul, ← Units.val_mul]
      exact congrArg Units.val hunit_eq
    have hnr_one : TauCeti.Algebra.reducedNorm E _
        (((1 : E) ⊗ₜ[ℚ] (u : A)) * (↑(α' v)⁻¹ : E ⊗[ℚ] A)) = 1 := by
      rw [heq_val, map_mul]
      have hx_v : TauCeti.Algebra.reducedNorm E _ (incl x : E ⊗[ℚ] A) = 1 := by
        change TauCeti.Algebra.reducedNorm E _ ((1 : E) ⊗ₜ[ℚ] (x : A)) = 1
        rw [TauCeti.Algebra.reducedNorm_includeRight, hx_norm, map_one]
      have hgi_v : TauCeti.Algebra.reducedNorm E _ (↑(g_v v)⁻¹ : E ⊗[ℚ] A) = 1 := by
        have hm := map_mul (TauCeti.Algebra.reducedNorm E (E ⊗[ℚ] A))
          (g_v v : E ⊗[ℚ] A) (↑(g_v v)⁻¹ : E ⊗[ℚ] A)
        rw [Units.mul_inv, map_one, hg_norm v, one_mul] at hm; exact hm.symm
      rw [hx_v, hgi_v, mul_one]
    have hmem : ((1 : E) ⊗ₜ[ℚ] (u : A)) * (↑(α' v)⁻¹ : E ⊗[ℚ] A) ∈ Λv := by
      by_cases hvS : v ∈ S
      · rw [heq_val]
        exact mem_localBaseChangeOrderInt_of_approx Λ₀ v k (kf ⟨v, hvS⟩) (hk_le ⟨v, hvS⟩)
          (incl x : E ⊗[ℚ] A) (g_v v : E ⊗[ℚ] A) (↑(g_v v)⁻¹ : E ⊗[ℚ] A)
          (Units.mul_inv (g_v v)) (hx_S v hvS) (hkf ⟨v, hvS⟩)
      · have hβ_mem : (1 : E) ⊗ₜ[ℚ] (β : A) ∈ Λv :=
          mem_localBaseChangeOrder_of_nat_smul_mem_and_notMem v hN₁_pos hN₁_mem (hS₁ v hvS)
        have hxu_mem : (incl u : E ⊗[ℚ] A) ∈ Λv := by
          dsimp only [u, incl]; rw [map_mul, Units.val_mul]
          exact Λv.mul_mem (hx_out v hvS) hβ_mem
        exact Λv.mul_mem hxu_mem (hα'_out v fun h ↦ hvS (hS₀ v h))
    obtain ⟨w, hw⟩ := isUnit_of_mem_order_of_reducedNorm_one hΛv_ord hmem hnr_one
    exact ⟨w, congrArg Subtype.val hw⟩
  have hI₀_eq : I₀ = (Subalgebra.toSubmodule Λ₀).map (LinearMap.mulRight (𝓞 ℚ) (u : A)) := by
    apply eq_of_baseChange_eq_rat
    intro v
    apply Submodule.map_injective_of_injective
      (adicCompletionTensorAlgEquiv ℚ v).toLinearEquiv.injective
    have hloc : localBaseChangeSubmodule v I₀ =
        localBaseChangeSubmodule v
          ((Subalgebra.toSubmodule Λ₀).map (LinearMap.mulRight (𝓞 ℚ) (u : A))) := by
      rw [localBaseChangeSubmodule_mulRight, hα'_lat v]
      obtain ⟨w, hw⟩ := hu_loc v
      exact (map_mulRight_eq_of_unit_mul Λ₀ v u (α' v) w hw).symm
    ext z
    exact SetLike.ext_iff.mp hloc z
  exact ⟨u, SetLike.ext fun z ↦ hiff z (SetLike.ext_iff.mp hI₀_eq z)⟩

/-- **Eichler's Principal Left-Lattice Theorem over `ℚ` in `Type` (`deg ≥ 2`)** (Eichler 1938;
Reiner 2003, Theorem 34.9 & Corollary 34.21): for any finite-dimensional central simple `ℚ`-algebra
`A` in `Type` with `deg ℚ A ≥ 2` satisfying the Eichler condition (`deg ℚ A ≠ 2` or real
splitting), every full `ℤ`-lattice `I` whose left order contains a maximal `ℤ`-order `Λ` has the
form `Λ · u` for some `u : Aˣ`. -/
theorem eichler_leftLattice_principal_rat_zero
    (A : Type) [Ring A] [Algebra ℚ A] [Algebra.IsCentral ℚ A]
    [IsSimpleRing A] [FiniteDimensional ℚ A] (hn : 2 ≤ TauCeti.Algebra.deg ℚ A)
    (hE : TauCeti.Algebra.deg ℚ A ≠ 2 ∨
      ∃ w₀ : NumberField.InfinitePlace ℚ, TauCeti.Algebra.IsSplittingField ℚ A w₀.Completion)
    (Λ : Subalgebra ℤ A) (hΛ : TauCeti.IntegralOrder.IsMaximalOrder ℚ Λ)
    (I : Submodule ℤ A) [I.IsFullLattice ℚ] (hI : Λ ≤ I.leftOrder) :
    ∃ u : Aˣ, I = (Subalgebra.toSubmodule Λ).map (LinearMap.mulRight ℤ (u : A)) := by
  classical
  let Λ₀ : Subalgebra (𝓞 ℚ) A := orderIntToRingOfIntegers Λ
  let I₀ : Submodule (𝓞 ℚ) A := submoduleIntToRingOfIntegers I
  have hΛ₀_max : TauCeti.IntegralOrder.IsMaximalOrder ℚ Λ₀ :=
    isMaximalOrder_orderIntToRingOfIntegers hΛ
  have hI₀_full : I₀.IsFullLattice ℚ := isFullLattice_submoduleIntToRingOfIntegers ‹_›
  have hI₀_left : Λ₀ ≤ I₀.leftOrder := fun _ hx ↦
    Submodule.mem_leftOrder_iff.mpr fun y hy ↦ (Submodule.mem_leftOrder_iff.mp (hI hx)) y hy
  have hN_clear : ∃ N₀ : ℕ, 0 < N₀ ∧
      (∀ x ∈ Λ₀, (N₀ : ℚ) • x ∈ I₀) ∧ (∀ y ∈ I₀, (N₀ : ℚ) • y ∈ Λ₀) := by
    have hclear_I : ∀ (M : Submodule (𝓞 ℚ) A), M.FG → ∀ (N : Submodule (𝓞 ℚ) A),
        Submodule.span ℚ (N : Set A) = ⊤ →
        ∃ c : ℕ, 0 < c ∧ ∀ x ∈ M, (c : ℚ) • x ∈ N := by
      intro M hM N hN
      obtain ⟨s, hs⟩ := hM
      have hgen : ∀ z ∈ s, ∃ c : ℕ, 0 < c ∧ (c : ℚ) • z ∈ N := fun z _ ↦ by
        have hz : z ∈ Submodule.span ℚ (N : Set A) := by rw [hN]; trivial
        refine Submodule.span_induction (fun a ha ↦ ⟨1, Nat.one_pos, by simpa using ha⟩)
          ⟨1, Nat.one_pos, by simp⟩
          (fun a b _ _ ⟨ca, hca, ha⟩ ⟨cb, hcb, hb⟩ ↦ ⟨ca * cb, Nat.mul_pos hca hcb, by
            have h1 : ((ca * cb : ℕ) : ℚ) • (a + b) =
                (cb : 𝓞 ℚ) • ((ca : ℚ) • a) + (ca : 𝓞 ℚ) • ((cb : ℚ) • b) := by
              rw [smul_add, Nat.cast_mul, mul_smul, mul_smul, ← algebraMap_smul ℚ (cb : 𝓞 ℚ),
                ← algebraMap_smul ℚ (ca : 𝓞 ℚ), smul_comm (ca : ℚ) (cb : ℚ) a]; simp
            rw [h1]; exact N.add_mem (N.smul_mem _ ha) (N.smul_mem _ hb)⟩)
          (fun q a _ ⟨ca, hca, ha⟩ ↦ ⟨q.den * ca, Nat.mul_pos q.den_pos hca, by
            have h1 : ((q.den * ca : ℕ) : ℚ) • (q • a) = (q.num : 𝓞 ℚ) • ((ca : ℚ) • a) := by
              rw [smul_smul, Nat.cast_mul, ← algebraMap_smul ℚ (q.num : 𝓞 ℚ), smul_smul]
              congr 1; have hq : (q.den : ℚ) * q = q.num := by rw [mul_comm, Rat.mul_den_eq_num]
              calc (q.den : ℚ) * (ca : ℚ) * q = (q.den : ℚ) * q * (ca : ℚ) := by ring
                _ = (q.num : ℚ) * (ca : ℚ) := by rw [hq]
                _ = ((q.num : 𝓞 ℚ) : ℚ) * (ca : ℚ) := by simp
            rw [h1]; exact N.smul_mem _ ha⟩) hz
      choose cf hcf_pos hcf_mem using hgen
      let C := ∏ z ∈ s.attach, cf z.1 z.2
      have hC_pos : 0 < C := Finset.prod_pos fun z _ ↦ hcf_pos z.1 z.2
      refine ⟨C, hC_pos, fun x hx ↦ ?_⟩
      rw [← hs] at hx
      refine Submodule.span_induction (fun a ha ↦ ?_) (by simp)
        (fun a b _ _ ha hb ↦ by rw [smul_add]; exact N.add_mem ha hb)
        (fun r a _ ha ↦ by rw [smul_comm (C : ℚ) r a]; exact N.smul_mem r ha) hx
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun z : {z // z ∈ s} ↦ cf z.1 z.2)
        (Finset.mem_attach s ⟨a, ha⟩)
      rw [show C = cf a ha * q from hq, Nat.cast_mul, mul_comm, mul_smul,
        ← map_natCast (algebraMap (𝓞 ℚ) ℚ) q, algebraMap_smul]
      exact N.smul_mem _ (hcf_mem a ha)
    obtain ⟨N₁, hN₁, h1⟩ := hclear_I (Subalgebra.toSubmodule Λ₀)
      ((Module.Finite.iff_fg).mp hΛ₀_max.isOrder.finite) I₀ hI₀_full.span_eq_top
    obtain ⟨N₂, hN₂, h2⟩ := hclear_I I₀ ((Module.Finite.iff_fg).mp hI₀_full.finite)
      (Subalgebra.toSubmodule Λ₀) hΛ₀_max.isOrder.span_eq_top
    refine ⟨N₁ * N₂, Nat.mul_pos hN₁ hN₂, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · rw [Nat.cast_mul, mul_comm, mul_smul, ← map_natCast (algebraMap (𝓞 ℚ) ℚ) N₂,
        algebraMap_smul]
      exact I₀.smul_mem _ (h1 x hx)
    · rw [Nat.cast_mul, mul_smul, ← map_natCast (algebraMap (𝓞 ℚ) ℚ) N₁, algebraMap_smul]
      exact (Subalgebra.toSubmodule Λ₀).smul_mem _ (h2 y hy)
  obtain ⟨N₀, hN₀_pos, hN₀_ΛI, hN₀_IΛ⟩ := hN_clear
  have hN₀_ideal : Ideal.span {(N₀ : 𝓞 ℚ)} ≠ 0 := by
    rw [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hN₀_pos.ne'
  have hfin_N₀ : {v : HeightOneSpectrum (𝓞 ℚ) | (N₀ : 𝓞 ℚ) ∈ v.asIdeal}.Finite :=
    (Ideal.finite_factors hN₀_ideal).subset fun _ hv ↦
      Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv))
  let S₀ : Finset (HeightOneSpectrum (𝓞 ℚ)) := hfin_N₀.toFinset
  have hIv_full : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      (localBaseChangeSubmodule v I₀).IsFullLattice (v.adicCompletion ℚ) := fun v ↦ by
    let E := v.adicCompletion ℚ
    let Λv := localBaseChangeOrderInt v Λ₀
    have hΛv_ord : TauCeti.IntegralOrder.IsOrder E Λv :=
      (isMaximalOrder_localBaseChangeOrderInt v hΛ₀_max).isOrder
    have hIv_fg : (localBaseChangeSubmodule v I₀).FG := by
      obtain ⟨s, hs⟩ := (Module.Finite.iff_fg).mp hI₀_full.finite
      have hbc : Submodule.baseChange (v.adicCompletionIntegers ℚ) I₀ =
          Submodule.span (v.adicCompletionIntegers ℚ)
            ((TensorProduct.mk (𝓞 ℚ) (v.adicCompletionIntegers ℚ) A 1) '' (s : Set A)) := by
        rw [← hs, Submodule.baseChange_span]
      have hmap_span : (Submodule.baseChange (v.adicCompletionIntegers ℚ) I₀).map
          (adicCompletionTensorAlgEquiv ℚ v).toLinearEquiv.toLinearMap =
          Submodule.span (v.adicCompletionIntegers ℚ)
            ((s.image (fun x ↦ (adicCompletionTensorAlgEquiv ℚ v)
              ((1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] x)) : Finset _) : Set _) := by
        rw [hbc, Submodule.map_span]; simp [Set.image_image]
      refine ⟨s.image (fun x ↦ (adicCompletionTensorAlgEquiv ℚ v)
        ((1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] x)),
        le_antisymm (Submodule.span_le.mpr ?_) fun z hz ↦ ?_⟩
      · rintro z hz
        rw [Finset.mem_coe, Finset.mem_image] at hz
        rcases hz with ⟨y, hy, rfl⟩
        exact ⟨(1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] y,
          Submodule.tmul_mem_baseChange_of_mem _ (hs ▸ Submodule.subset_span hy), rfl⟩
      change z ∈ (Submodule.baseChange (v.adicCompletionIntegers ℚ) I₀).map
        (adicCompletionTensorAlgEquiv ℚ v).toLinearEquiv.toLinearMap at hz
      rw [hmap_span] at hz
      exact Submodule.span_induction (p := fun w _ ↦ w ∈ Submodule.span 𝒪[E] _)
        (fun _ hw ↦ Submodule.subset_span hw) (Submodule.zero_mem _)
        (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
        (fun r w _ hw ↦ by
          let r' : 𝒪[E] := v.integerEquivAdicCompletionIntegers.symm r
          have hsm : r • w = r' • w := by
            change (r : E) • w = (r' : E) • w
            simp [r']
          rw [hsm]; exact Submodule.smul_mem _ r' hw) hz
    have hΛv_in_Iv : ∀ x ∈ Λv, (N₀ : 𝒪[E]) • x ∈ localBaseChangeSubmodule v I₀ := fun x hx ↦ by
      obtain ⟨t, rfl⟩ := (adicCompletionTensorAlgEquiv ℚ v).surjective x
      change (adicCompletionTensorAlgEquiv ℚ v) t ∈ localBaseChangeOrder ℚ v Λ₀ at hx
      rw [mem_localBaseChangeOrder_iff, AlgEquiv.symm_apply_apply] at hx
      change t ∈ Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ₀ at hx
      change (N₀ : 𝒪[E]) • ((adicCompletionTensorAlgEquiv ℚ v) t) ∈
        (Submodule.baseChange (v.adicCompletionIntegers ℚ) I₀).map
          (adicCompletionTensorAlgEquiv ℚ v).toLinearEquiv.toLinearMap
      rw [show (N₀ : 𝒪[E]) • ((adicCompletionTensorAlgEquiv ℚ v) t) =
          (N₀ : v.adicCompletionIntegers ℚ) • ((adicCompletionTensorAlgEquiv ℚ v) t) by
        rw [← algebraMap_smul E (N₀ : 𝒪[E]), ← algebraMap_smul E (N₀ : v.adicCompletionIntegers ℚ)]
        simp, ← map_smul]
      refine Submodule.mem_map_of_mem ?_
      rw [← Subalgebra.mem_toSubmodule, Subalgebra.toSubmodule_baseChange,
        Submodule.baseChange_eq_span] at hx
      induction hx using Submodule.span_induction with
      | mem _ hmem =>
        rcases hmem with ⟨a, ha, rfl⟩
        dsimp only [TensorProduct.mk_apply]
        rw [show (N₀ : v.adicCompletionIntegers ℚ) •
            ((1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] a) =
            (1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] ((N₀ : ℚ) • a) by
          rw [show (N₀ : ℚ) • a = (N₀ : 𝓞 ℚ) • a from rfl, TensorProduct.tmul_smul,
            ← algebraMap_smul (v.adicCompletionIntegers ℚ) (N₀ : 𝓞 ℚ), map_natCast]]
        exact Submodule.tmul_mem_baseChange_of_mem _ (hN₀_ΛI a ha)
      | zero => rw [smul_zero]; exact Submodule.zero_mem _
      | add _ _ _ _ ihx ihy => rw [smul_add]; exact Submodule.add_mem _ ihx ihy
      | smul r _ _ ih => rw [smul_comm]; exact Submodule.smul_mem _ r ih
    have hspan_top : Submodule.span E ((localBaseChangeSubmodule v I₀ : Set (E ⊗[ℚ] A))) = ⊤ := by
      rw [eq_top_iff, ← hΛv_ord.span_eq_top, Submodule.span_le]
      intro x hx
      have h1 := Submodule.subset_span (R := E) (hΛv_in_Iv x hx)
      have h2 : (N₀ : E)⁻¹ • ((N₀ : E) • x) ∈ Submodule.span E
          (localBaseChangeSubmodule v I₀ : Set (E ⊗[ℚ] A)) :=
        Submodule.smul_mem _ _ h1
      have hN₀E : (N₀ : E) ≠ 0 := Nat.cast_ne_zero.mpr hN₀_pos.ne'
      rwa [smul_smul, inv_mul_cancel₀ hN₀E, one_smul] at h2
    have : (localBaseChangeSubmodule v I₀).IsLattice E := Submodule.IsLattice.of_fg E hIv_fg
    exact ⟨hspan_top⟩
  have hIv_left : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      localBaseChangeOrderInt v Λ₀ ≤ (localBaseChangeSubmodule v I₀).leftOrder := by
    intro v x hx
    rw [Submodule.mem_leftOrder_iff]; intro y hy
    change x ∈ localBaseChangeOrder ℚ v Λ₀ at hx
    rw [mem_localBaseChangeOrder_iff] at hx
    obtain ⟨tx, rfl⟩ := (adicCompletionTensorAlgEquiv ℚ v).surjective x
    change y ∈ (Submodule.baseChange (v.adicCompletionIntegers ℚ) I₀).map
      (adicCompletionTensorAlgEquiv ℚ v).toLinearEquiv.toLinearMap at hy
    obtain ⟨ty, hty, rfl⟩ := hy
    rw [AlgEquiv.symm_apply_apply] at hx
    change tx ∈ Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ₀ at hx
    change ty ∈ Submodule.baseChange (v.adicCompletionIntegers ℚ) I₀ at hty
    change (adicCompletionTensorAlgEquiv ℚ v) tx * (adicCompletionTensorAlgEquiv ℚ v) ty ∈
      (Submodule.baseChange (v.adicCompletionIntegers ℚ) I₀).map
        (adicCompletionTensorAlgEquiv ℚ v).toLinearEquiv.toLinearMap
    rw [← map_mul]; refine Submodule.mem_map_of_mem ?_
    rw [← Subalgebra.mem_toSubmodule, Subalgebra.toSubmodule_baseChange,
      Submodule.baseChange_eq_span] at hx
    induction hx using Submodule.span_induction with
    | mem _ hmem =>
      rcases hmem with ⟨a, ha, rfl⟩
      dsimp only [TensorProduct.mk_apply]
      rw [Submodule.baseChange_eq_span] at hty
      induction hty using Submodule.span_induction with
      | mem _ hmem_b =>
        rcases hmem_b with ⟨b, hb, rfl⟩
        dsimp only [TensorProduct.mk_apply]
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        exact Submodule.tmul_mem_baseChange_of_mem _
          ((Submodule.mem_leftOrder_iff.mp (hI₀_left ha)) b hb)
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul s _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ s ih
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
    | smul r _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ih
  have hIv_eq_out : ∀ v, v ∉ S₀ →
      localBaseChangeSubmodule v I₀ = Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ₀) := by
    intro v hv
    have hv_not : (N₀ : 𝓞 ℚ) ∉ v.asIdeal := fun h ↦ hv (hfin_N₀.mem_toFinset.mpr h)
    have hNu : IsUnit (N₀ : v.adicCompletionIntegers ℚ) := by
      rw [← not_not (a := IsUnit _), ← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal]
      intro hm
      have hlt : Valued.v (N₀ : v.adicCompletion ℚ) < 1 := by
        by_contra hge
        have heq1 : Valued.v (N₀ : v.adicCompletion ℚ) = 1 :=
          le_antisymm (N₀ : v.adicCompletionIntegers ℚ).prop (not_lt.mp hge)
        have hne0 : (N₀ : v.adicCompletion ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN₀_pos.ne'
        have hinv : (N₀ : v.adicCompletion ℚ)⁻¹ ∈ v.adicCompletionIntegers ℚ := by
          change Valued.v (N₀ : v.adicCompletion ℚ)⁻¹ ≤ 1; rw [map_inv₀, heq1, inv_one]
        exact hm (isUnit_iff_exists.mpr ⟨⟨_, hinv⟩,
          Subtype.ext (mul_inv_cancel₀ hne0), Subtype.ext (inv_mul_cancel₀ hne0)⟩)
      have hmem1 : (N₀ : 𝓞 ℚ) ∈ v.asIdeal := by
        rw [← pow_one v.asIdeal, v.mem_asIdeal_pow_iff_valued_algebraMap_le (K := ℚ)]
        obtain ⟨l, hl⟩ := WithZero.ne_zero_iff_exists.mp
          ((Valuation.ne_zero_iff (Valued.v (R := v.adicCompletion ℚ))).mpr
            (Nat.cast_ne_zero.mpr hN₀_pos.ne'))
        have hl_lt : Multiplicative.toAdd l < 0 := by
          have hlt' : (l : WithZero (Multiplicative ℤ)) < (1 : WithZero (Multiplicative ℤ)) :=
            hl ▸ hlt
          exact WithZero.coe_lt_coe.mp hlt'
        have hle' : Multiplicative.toAdd l ≤ -1 := by omega
        simp only [Nat.cast_one, map_natCast, ← hl]
        exact WithZero.coe_le_coe.mpr hle'
      exact hv_not hmem1
    obtain ⟨u, hu⟩ := hNu
    apply le_antisymm
    · rintro z ⟨y, hy, rfl⟩
      have hy' : y ∈ (Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ₀).toSubmodule := by
        rw [Submodule.baseChange_eq_span] at hy
        induction hy using Submodule.span_induction with
        | mem _ hmem =>
          rcases hmem with ⟨a, ha, rfl⟩
          dsimp only [TensorProduct.mk_apply]
          have hmem := mem_localBaseChangeOrder_of_nat_smul_mem_and_notMem v hN₀_pos
            (hN₀_IΛ a ha) hv_not
          rwa [tmul_mem_localBaseChangeOrder_iff] at hmem
        | zero => exact Submodule.zero_mem _
        | add _ _ _ _ ihx ihy => exact Submodule.add_mem _ ihx ihy
        | smul r _ _ ih => exact Submodule.smul_mem _ r ih
      change (adicCompletionTensorAlgEquiv ℚ v) y ∈ localBaseChangeOrder ℚ v Λ₀
      rw [mem_localBaseChangeOrder_iff, AlgEquiv.symm_apply_apply]
      exact hy'
    · intro x hx
      obtain ⟨t, rfl⟩ := (adicCompletionTensorAlgEquiv ℚ v).surjective x
      change (adicCompletionTensorAlgEquiv ℚ v) t ∈ localBaseChangeOrder ℚ v Λ₀ at hx
      rw [mem_localBaseChangeOrder_iff, AlgEquiv.symm_apply_apply] at hx
      change t ∈ Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ₀ at hx
      change (adicCompletionTensorAlgEquiv ℚ v) t ∈
        (Submodule.baseChange (v.adicCompletionIntegers ℚ) I₀).map
          (adicCompletionTensorAlgEquiv ℚ v).toLinearEquiv.toLinearMap
      refine Submodule.mem_map_of_mem ?_
      rw [← Subalgebra.mem_toSubmodule, Subalgebra.toSubmodule_baseChange,
        Submodule.baseChange_eq_span] at hx
      induction hx using Submodule.span_induction with
      | mem _ hmem =>
        rcases hmem with ⟨a, ha, rfl⟩
        dsimp only [TensorProduct.mk_apply]
        rw [show (1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] a =
            (u⁻¹ : (v.adicCompletionIntegers ℚ)ˣ).1 •
              ((1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] ((N₀ : ℚ) • a)) by
          rw [show (N₀ : ℚ) • a = (N₀ : 𝓞 ℚ) • a from rfl, TensorProduct.tmul_smul,
            ← algebraMap_smul (v.adicCompletionIntegers ℚ) (N₀ : 𝓞 ℚ), map_natCast, smul_smul,
            show (u⁻¹ : (v.adicCompletionIntegers ℚ)ˣ).1 * (N₀ : v.adicCompletionIntegers ℚ) =
              1 from by rw [← hu]; exact Units.inv_mul u, one_smul]]
        exact Submodule.smul_mem _ _ (Submodule.tmul_mem_baseChange_of_mem _ (hN₀_ΛI a ha))
      | zero => exact Submodule.zero_mem _
      | add _ _ _ _ ihx ihy => exact Submodule.add_mem _ ihx ihy
      | smul r _ _ ih => exact Submodule.smul_mem _ r ih
  have hα_ex : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      ∃ α : ((v.adicCompletion ℚ) ⊗[ℚ] A)ˣ,
        localBaseChangeSubmodule v I₀ =
          (Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ₀)).map
            (LinearMap.mulRight 𝒪[v.adicCompletion ℚ] (α : (v.adicCompletion ℚ) ⊗[ℚ] A)) :=
    fun v ↦ by
      by_cases hv : v ∈ S₀
      · exact @exists_leftLattice_principal_local (v.adicCompletion ℚ)
          ((v.adicCompletion ℚ) ⊗[ℚ] A) _ _ _ _ _ _ _ _ _
          (localBaseChangeOrderInt v Λ₀)
          (isMaximalOrder_localBaseChangeOrderInt v hΛ₀_max)
          (localBaseChangeSubmodule v I₀) (hIv_full v) (hIv_left v)
      · refine ⟨1, ?_⟩
        rw [hIv_eq_out v hv]; ext x; simp
  choose α₀ hα₀ using hα_ex
  let α : ∀ v : HeightOneSpectrum (𝓞 ℚ), ((v.adicCompletion ℚ) ⊗[ℚ] A)ˣ := fun v ↦
    if v ∈ S₀ then α₀ v else 1
  have hα : ∀ v, localBaseChangeSubmodule v I₀ =
      (Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ₀)).map
        (LinearMap.mulRight 𝒪[v.adicCompletion ℚ] (α v : (v.adicCompletion ℚ) ⊗[ℚ] A)) :=
    fun v ↦ by
      dsimp only [α]
      split_ifs with hv
      · exact hα₀ v
      · rw [hIv_eq_out v hv]; ext x; simp
  have hex_exp : ∀ v : HeightOneSpectrum (𝓞 ℚ), ∃ e : ℤ,
      Valued.v (TauCeti.Algebra.reducedNorm (v.adicCompletion ℚ) _
        (α v : (v.adicCompletion ℚ) ⊗[ℚ] A)) = WithZero.exp e := fun v ↦ by
    have hne : TauCeti.Algebra.reducedNorm (v.adicCompletion ℚ) _
        (α v : (v.adicCompletion ℚ) ⊗[ℚ] A) ≠ 0 :=
      (TauCeti.Algebra.isUnit_iff_reducedNorm_ne_zero (v.adicCompletion ℚ) _).mp (α v).isUnit
    have hv0 : Valued.v (TauCeti.Algebra.reducedNorm (v.adicCompletion ℚ) _
        (α v : (v.adicCompletion ℚ) ⊗[ℚ] A)) ≠ 0 :=
      (Valuation.ne_zero_iff (Valued.v (R := v.adicCompletion ℚ))).mpr hne
    exact WithZero.ne_zero_iff_exists.mp hv0 |> fun ⟨e, he⟩ ↦ ⟨Multiplicative.toAdd e, he.symm⟩
  choose e_v he_v using hex_exp
  choose p_v hp_v hvp_span using exists_prime_asIdeal_eq_span_rat
  let q : ℚ := ∏ v ∈ S₀, (p_v v : ℚ) ^ (-e_v v)
  have hq_pos : 0 < q := Finset.prod_pos fun v _ ↦ by
    have hp_pos : (0 : ℚ) < (p_v v : ℚ) := Nat.cast_pos.mpr (hp_v v).pos
    exact zpow_pos hp_pos _
  obtain ⟨β₀, hβ₀⟩ := (Algebra.exists_reducedNorm_eq_iff_of_ne_zero ℚ A hq_pos.ne').mpr
    fun w hw _ ↦ by
      have : (w.embedding_of_isReal hw) q = (q : ℝ) := by simp
      rw [this]; exact_mod_cast hq_pos
  have hβ_unit : IsUnit β₀ :=
    (TauCeti.Algebra.isUnit_iff_reducedNorm_ne_zero ℚ β₀).mpr (hβ₀ ▸ hq_pos.ne')
  obtain ⟨β, hβ⟩ := hβ_unit
  have hβ_norm : TauCeti.Algebra.reducedNorm ℚ A (β : A) = q := hβ ▸ hβ₀
  have hval_q : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      Valued.v (algebraMap ℚ (v.adicCompletion ℚ) q) =
        Valued.v (TauCeti.Algebra.reducedNorm (v.adicCompletion ℚ) _
          (α v : (v.adicCompletion ℚ) ⊗[ℚ] A)) := by
    intro v
    have hq_eq : algebraMap ℚ (v.adicCompletion ℚ) q =
        ∏ w ∈ S₀, (p_v w : v.adicCompletion ℚ) ^ (-e_v w) := by
      simp only [q, map_prod, map_zpow₀, map_natCast]
    rw [hq_eq, map_prod]
    have hterm : ∀ w ∈ S₀, Valued.v ((p_v w : v.adicCompletion ℚ) ^ (-e_v w)) =
        if w = v then WithZero.exp (e_v v) else 1 := fun w _ ↦ by
      rw [map_zpow₀]
      by_cases hwv : w = v
      · subst hwv
        have hvp : Valued.v (p_v w : w.adicCompletion ℚ) = WithZero.exp (-1) :=
          valued_p_eq_exp_neg_one_rat w (hp_v w) (hvp_span w)
        simp only [↓reduceIte, hvp]
        change (WithZero.coe (Multiplicative.ofAdd (-1)) : WithZero (Multiplicative ℤ)) ^
            (-e_v w) = WithZero.coe (Multiplicative.ofAdd (e_v w))
        rw [← WithZero.coe_zpow, WithZero.coe_inj]
        apply Multiplicative.toAdd.injective
        rw [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul]; simp
      · simp only [hwv, ↓reduceIte]
        have hnot : (p_v w : 𝓞 ℚ) ∉ v.asIdeal := fun hmem ↦ by
          have hle : w.asIdeal ≤ v.asIdeal := by
            rw [hvp_span w, Ideal.span_le, Set.singleton_subset_iff]; exact hmem
          exact hwv (IsDedekindDomain.HeightOneSpectrum.ext
            ((w.isPrime.isMaximal w.ne_bot).eq_of_le v.isPrime.ne_top hle))
        have hnot_le : ¬ Valued.v (p_v w : v.adicCompletion ℚ) ≤ WithZero.exp (-1) := fun hle ↦
          hnot (by
            have h1 := (v.mem_asIdeal_pow_iff_valued_algebraMap_le (K := ℚ)
              (r := (p_v w : 𝓞 ℚ)) (n := 1)).mpr (by simpa [map_natCast] using hle)
            rwa [pow_one] at h1)
        have hle1 : Valued.v (p_v w : v.adicCompletion ℚ) ≤ 1 :=
          (p_v w : v.adicCompletionIntegers ℚ).prop
        obtain ⟨l, hl⟩ := WithZero.ne_zero_iff_exists.mp
          ((Valuation.ne_zero_iff (Valued.v (R := v.adicCompletion ℚ))).mpr
            (Nat.cast_ne_zero.mpr (hp_v w).ne_zero))
        have hv1 : Valued.v (p_v w : v.adicCompletion ℚ) = 1 := by
          rw [← hl] at hnot_le hle1 ⊢
          have h1 : Multiplicative.toAdd l ≤ 0 := WithZero.coe_le_coe.mp hle1
          have h2 : ¬ Multiplicative.toAdd l ≤ -1 := fun h ↦ hnot_le (WithZero.coe_le_coe.mpr h)
          exact congrArg WithZero.coe
            (Multiplicative.toAdd.injective (by omega : Multiplicative.toAdd l = 0))
        rw [hv1, _root_.one_zpow]
    rw [Finset.prod_congr rfl hterm]
    by_cases hvS₀ : v ∈ S₀
    · rw [Finset.prod_eq_single v (fun w _ hne ↦ by simp [hne]) (fun h ↦ absurd hvS₀ h)]
      simp [← he_v v]
    · have h1 : ∏ w ∈ S₀,
          (if w = v then WithZero.exp (e_v v) else (1 : WithZero (Multiplicative ℤ))) = 1 :=
        Finset.prod_eq_one fun w hw ↦ by simp [show w ≠ v from fun h ↦ hvS₀ (h ▸ hw)]
      rw [h1]
      have hα1 : α v = 1 := ite_eq_right_iff.mpr (fun h ↦ absurd h hvS₀)
      rw [hα1, Units.val_one, map_one, map_one]
  have hu_ex : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      ∃ u_v : 𝒪[v.adicCompletion ℚ]ˣ,
        (u_v : v.adicCompletion ℚ) =
          (TauCeti.Algebra.reducedNorm (v.adicCompletion ℚ) _
            (α v : (v.adicCompletion ℚ) ⊗[ℚ] A))⁻¹ * algebraMap ℚ (v.adicCompletion ℚ) q :=
    fun v ↦ by
      let E := v.adicCompletion ℚ
      let r : E := (TauCeti.Algebra.reducedNorm E _
        (α v : E ⊗[ℚ] A))⁻¹ * algebraMap ℚ E q
      have hr_val : Valued.v r = 1 := by
        dsimp only [r]
        rw [map_mul, map_inv₀, hval_q v, inv_mul_cancel₀]
        exact (Valuation.ne_zero_iff (Valued.v (R := E))).mpr
          ((TauCeti.Algebra.isUnit_iff_reducedNorm_ne_zero E _).mp (α v).isUnit)
      have hr_mem : r ∈ v.adicCompletionIntegers ℚ := le_of_eq hr_val
      have hri_mem : r⁻¹ ∈ v.adicCompletionIntegers ℚ := by
        change Valued.v r⁻¹ ≤ 1; rw [map_inv₀, hr_val, inv_one]
      have hr_ne : r ≠ 0 := fun h0 ↦ by simp [h0] at hr_val
      let u_c : (v.adicCompletionIntegers ℚ)ˣ :=
        ⟨⟨r, hr_mem⟩, ⟨r⁻¹, hri_mem⟩, Subtype.ext (mul_inv_cancel₀ hr_ne),
          Subtype.ext (inv_mul_cancel₀ hr_ne)⟩
      refine ⟨Units.map v.integerEquivAdicCompletionIntegers.symm.toMonoidHom u_c, ?_⟩
      change ((v.integerEquivAdicCompletionIntegers.symm ⟨r, hr_mem⟩ : 𝒪[E]) : E) = r
      rw [← v.coe_integerEquivAdicCompletionIntegers, RingEquiv.apply_symm_apply]
  choose u_v hu_v using hu_ex
  have hw_ex : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      ∃ w : (localBaseChangeOrderInt v Λ₀)ˣ,
        TauCeti.Algebra.reducedNorm (v.adicCompletion ℚ) _ (w : (v.adicCompletion ℚ) ⊗[ℚ] A) =
          (u_v v : v.adicCompletion ℚ) := fun v ↦
    reducedNorm_units_surjective_localMaximalOrder
      (isMaximalOrder_localBaseChangeOrderInt v hΛ₀_max) (u_v v)
  choose w_v hw_v using hw_ex
  let α' : ∀ v : HeightOneSpectrum (𝓞 ℚ), ((v.adicCompletion ℚ) ⊗[ℚ] A)ˣ := fun v ↦
    Units.map (localBaseChangeOrderInt v Λ₀).val.toMonoidHom (w_v v) * α v
  have hα'_lat : ∀ v, localBaseChangeSubmodule v I₀ =
      (Subalgebra.toSubmodule (localBaseChangeOrderInt v Λ₀)).map
        (LinearMap.mulRight 𝒪[v.adicCompletion ℚ]
          (α' v : (v.adicCompletion ℚ) ⊗[ℚ] A)) := fun v ↦ by
    rw [hα v]
    ext z; simp only [Submodule.mem_map, LinearMap.mulRight_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x * (↑(w_v v)⁻¹ : (v.adicCompletion ℚ) ⊗[ℚ] A),
        (localBaseChangeOrderInt v Λ₀).mul_mem hx ((w_v v)⁻¹).1.2, ?_⟩
      have hwi : (↑(w_v v)⁻¹ : (v.adicCompletion ℚ) ⊗[ℚ] A) *
          (w_v v : (v.adicCompletion ℚ) ⊗[ℚ] A) = 1 :=
        congrArg (fun t : localBaseChangeOrderInt v Λ₀ ↦
          (t : (v.adicCompletion ℚ) ⊗[ℚ] A)) (Units.inv_mul (w_v v))
      change (x * (↑(w_v v)⁻¹ : (v.adicCompletion ℚ) ⊗[ℚ] A)) *
          ((w_v v : (v.adicCompletion ℚ) ⊗[ℚ] A) * (α v : (v.adicCompletion ℚ) ⊗[ℚ] A)) =
        x * (α v : (v.adicCompletion ℚ) ⊗[ℚ] A)
      rw [mul_assoc, ← mul_assoc _ _ (α v : (v.adicCompletion ℚ) ⊗[ℚ] A), hwi, one_mul]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x * (w_v v : (v.adicCompletion ℚ) ⊗[ℚ] A),
        (localBaseChangeOrderInt v Λ₀).mul_mem hx (w_v v).1.2, ?_⟩
      change (x * (w_v v : (v.adicCompletion ℚ) ⊗[ℚ] A)) *
          (α v : (v.adicCompletion ℚ) ⊗[ℚ] A) =
        x * ((w_v v : (v.adicCompletion ℚ) ⊗[ℚ] A) * (α v : (v.adicCompletion ℚ) ⊗[ℚ] A))
      rw [mul_assoc]
  have hα'_norm : ∀ v, TauCeti.Algebra.reducedNorm (v.adicCompletion ℚ) _
        (α' v : (v.adicCompletion ℚ) ⊗[ℚ] A) = algebraMap ℚ (v.adicCompletion ℚ) q :=
    fun v ↦ by
      dsimp only [α']
      rw [Units.val_mul, map_mul]
      change TauCeti.Algebra.reducedNorm _ _ (w_v v : (v.adicCompletion ℚ) ⊗[ℚ] A) *
        TauCeti.Algebra.reducedNorm _ _ (α v : (v.adicCompletion ℚ) ⊗[ℚ] A) = _
      rw [hw_v v, hu_v v]
      have hne : TauCeti.Algebra.reducedNorm (v.adicCompletion ℚ) _
          (α v : (v.adicCompletion ℚ) ⊗[ℚ] A) ≠ 0 :=
        (TauCeti.Algebra.isUnit_iff_reducedNorm_ne_zero _ _).mp (α v).isUnit
      rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  let incl_v : ∀ v : HeightOneSpectrum (𝓞 ℚ), Aˣ →* ((v.adicCompletion ℚ) ⊗[ℚ] A)ˣ :=
    fun v ↦ Units.map
      (Algebra.TensorProduct.includeRight (R := ℚ) (A := v.adicCompletion ℚ) (B := A)).toMonoidHom
  let g_v : ∀ v : HeightOneSpectrum (𝓞 ℚ), ((v.adicCompletion ℚ) ⊗[ℚ] A)ˣ := fun v ↦
    α' v * (incl_v v β)⁻¹
  have hg_norm : ∀ v,
      TauCeti.Algebra.reducedNorm (v.adicCompletion ℚ) _
        (g_v v : (v.adicCompletion ℚ) ⊗[ℚ] A) = 1 := fun v ↦ by
    dsimp only [g_v]
    rw [Units.val_mul, map_mul, hα'_norm v]
    have hinv_n : TauCeti.Algebra.reducedNorm (v.adicCompletion ℚ) _
        (↑(incl_v v β)⁻¹ : (v.adicCompletion ℚ) ⊗[ℚ] A) =
        (algebraMap ℚ (v.adicCompletion ℚ) q)⁻¹ := by
      have hm := map_mul (TauCeti.Algebra.reducedNorm (v.adicCompletion ℚ)
          ((v.adicCompletion ℚ) ⊗[ℚ] A))
        (incl_v v β : (v.adicCompletion ℚ) ⊗[ℚ] A)
        (↑(incl_v v β)⁻¹ : (v.adicCompletion ℚ) ⊗[ℚ] A)
      rw [Units.mul_inv, map_one] at hm
      have hb_n : TauCeti.Algebra.reducedNorm (v.adicCompletion ℚ) _
          (incl_v v β : (v.adicCompletion ℚ) ⊗[ℚ] A) =
          algebraMap ℚ (v.adicCompletion ℚ) q := by
        change TauCeti.Algebra.reducedNorm _ _ ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (β : A)) = _
        rw [TauCeti.Algebra.reducedNorm_includeRight, hβ_norm]
      rw [hb_n] at hm
      have hne : algebraMap ℚ (v.adicCompletion ℚ) q ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap ℚ _).injective).mpr hq_pos.ne'
      exact mul_left_cancel₀ hne (hm.symm.trans (mul_inv_cancel₀ hne).symm)
    rw [hinv_n, mul_inv_cancel₀ ((map_ne_zero_iff _ (algebraMap ℚ _).injective).mpr hq_pos.ne')]
  obtain ⟨N₁, hN₁_pos, hN₁_mem⟩ := exists_pos_nat_smul_mem_order hΛ₀_max.isOrder (β : A)
  have hN₁_ideal : Ideal.span {(N₁ : 𝓞 ℚ)} ≠ 0 := by
    rw [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hN₁_pos.ne'
  have hfin_β : {v : HeightOneSpectrum (𝓞 ℚ) | (N₁ : 𝓞 ℚ) ∈ v.asIdeal}.Finite :=
    (Ideal.finite_factors hN₁_ideal).subset fun _ hv ↦
      Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv))
  let S : Finset (HeightOneSpectrum (𝓞 ℚ)) := S₀ ∪ hfin_β.toFinset
  have hex_k : ∀ p : {v // v ∈ S}, ∃ k_v : ℕ, ∀ r ∈ 𝓂[p.1.adicCompletion ℚ] ^ k_v,
      (r : 𝒪[p.1.adicCompletion ℚ]) • (↑(g_v p.1)⁻¹ : (p.1.adicCompletion ℚ) ⊗[ℚ] A) ∈
        Subalgebra.toSubmodule (localBaseChangeOrder ℚ p.1 Λ₀) := fun p ↦
    exists_pow_maximalIdeal_mul_le_localBaseChangeOrder A Λ₀ hΛ₀_max.isOrder p.1
      (↑(g_v p.1)⁻¹ : (p.1.adicCompletion ℚ) ⊗[ℚ] A)
  choose kf hkf using hex_k
  let k := max 1 (Finset.univ.sup kf)
  obtain ⟨x, hx_norm, hx_S, hx_out⟩ :=
    eichler_strongApprox_rat A hn hE Λ₀ hΛ₀_max.isOrder S (fun v _ ↦ g_v v) (fun v _ ↦ hg_norm v) k
  exact eichler_principal_local_unit_and_glue Λ₀ hΛ₀_max I₀ S₀ α' hα'_lat
    (fun v hvS₀ ↦ by
      have hαv : α v = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h hvS₀
      dsimp only [α']; rw [hαv, mul_one, ← map_inv, Units.coe_map]
      exact ((w_v v)⁻¹ : (localBaseChangeOrderInt v Λ₀)ˣ).1.2)
    β N₁ hN₁_pos hN₁_mem S (fun _ hv ↦ Finset.mem_union_left _ hv)
    (fun _ hvS h ↦ hvS (Finset.mem_union_right _ (hfin_β.mem_toFinset.mpr h)))
    g_v (fun _ ↦ rfl) hg_norm k kf (fun p ↦ le_trans (Finset.le_sup (Finset.mem_univ p))
      (le_max_right _ _)) hkf x hx_norm hx_S hx_out
    (fun _ h ↦ ⟨fun hz ↦ let ⟨y, hy, hyz⟩ := h.mp hz; ⟨y, hy, hyz⟩,
      fun ⟨y, hy, hyz⟩ ↦ h.mpr ⟨y, hy, hyz⟩⟩)

end EichlerPrincipalZero

end RatNormOneApprox

end PaperLib.IntegralOrder
