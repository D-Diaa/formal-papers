module

public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.RingTheory.AdicCompletion.Algebra
public import TauCeti.RingTheory.AdicCompletion.CofinalLimit
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete
public import TauCeti.RingTheory.RegularLocalRing.Basic

import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Ideal.Operations
import TauCeti.RingTheory.AdicCompletion.IdealIndependence
import TauCeti.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.AdicCompletion.Pow

/-!
# Derived Completeness, Cofinal Ideal Filtrations, and DVR Adic Completions

This module unifies `TauCeti.RingTheory.AdicCompletion.{Algebra, CofinalLimit, DerivedComplete}`
and bridges classical `I`-adic completeness, derived `I`-completeness, cofinal ideal filtrations,
derived Nakayama vanishing, and discrete valuation ring completions over commutative rings:

1. **Classical vs. derived completeness (`adicComplete_implies_derivedComplete_bridge`)**: connects
   `IsAdicComplete I M`, `TauCeti.IsDerivedComplete I M`, `IsPrecomplete I M`, and the derived
   category subcategory `TauCeti.derivedComplete I`, and proves unconditionally (without finite
   generation of `I`) that `AdicCompletion I M` is derived `I`-complete.
2. **Categorical closure properties**: packages closure of `TauCeti.IsDerivedComplete` under
   kernels, equalizers, cokernels, short exact extensions, arbitrary products, binary products, and
   power-annihilated modules.
3. **Cofinal ideal filtrations & radical equivalence (`cofinalIdealPower_adicEquiv_radical`)**:
   proves invariance of both `TauCeti.IsDerivedComplete` and `IsAdicComplete` across cofinal power
   filtrations (`J ^ k ≤ I` and `I ^ l ≤ J`), ideal powers `I ^ n` (`n ≠ 0`), and radical
   equality (`I.radical = J.radical`), constructs canonical `R`-algebra and `R`-linear
   isomorphisms `AdicCompletion I R ≃ₐ[R] AdicCompletion J R` and
   `AdicCompletion I M ≃ₗ[R] AdicCompletion J M` without topological hypotheses, proves uniqueness
   of `R`-algebra maps between completions of finitely generated radical-equivalent ideals, and
   reconciles them with `AdicCompletion.toQuotient` and `IsAdic.adicCompletionEquiv`.
4. **Derived Nakayama vanishing (`derivedComplete_nakayama_vanishing`)**: proves that for any
   finitely generated ideal `I` and any derived `I`-complete module `M`, `I • ⊤ = ⊤` implies
   `Subsingleton M` (hence `IsZero` in `D(R)` and surjectivity of morphisms surjective modulo `I`).
5. **Discrete valuation ring completions (`dvr_adicCompletion_isLocalDomain`)**: proves that the
   maximal-ideal completion `AdicCompletion (IsLocalRing.maximalIdeal R) R` of any discrete
   valuation ring `R` is a complete regular local integral domain of Krull dimension `1` (hence
   a discrete valuation ring) with isomorphic residue field and injective canonical map from `R`.

## Main declarations

- `RingTheory.AdicValuationInterop.adicComplete_implies_derivedComplete_bridge`
- `RingTheory.AdicValuationInterop.adicComplete_iff_derivedComplete_and_hausdorff`
- `RingTheory.AdicValuationInterop.adicCompletion_isDerivedComplete`
- `RingTheory.AdicValuationInterop.derivedComplete_of_shortExact`
- `RingTheory.AdicValuationInterop.derivedComplete_pi`
- `RingTheory.AdicValuationInterop.derivedComplete_of_pow_annihilator`
- `RingTheory.AdicValuationInterop.isDerivedComplete_radical_iff`
- `RingTheory.AdicValuationInterop.isDerivedComplete_of_radical_eq`
- `RingTheory.AdicValuationInterop.cofinalPowAlgEquiv`
- `RingTheory.AdicValuationInterop.cofinalIdealPower_adicEquiv_radical`
- `RingTheory.AdicValuationInterop.derivedComplete_nakayama_vanishing`
- `RingTheory.AdicValuationInterop.dvr_adicCompletion_isLocalDomain`
- `RingTheory.AdicValuationInterop.dvr_adicCompletion_isDiscreteValuationRing`
-/

public section

namespace RingTheory.AdicValuationInterop

open CategoryTheory DerivedCategory Finset Function Ideal IsLocalRing Limits Submodule

universe u v w

/-! ### 1. Classical and Derived Completeness Bridge -/

section ClassicalAndDerived

variable {R : Type u} [CommRing R]

/-- Any `I`-adically complete `R`-module `M` is derived `I`-complete. -/
theorem adicComplete_implies_derivedComplete_bridge (I : Ideal R)
    (M : Type v) [AddCommGroup M] [Module R M] [IsAdicComplete I M] :
    TauCeti.IsDerivedComplete I M :=
  TauCeti.IsDerivedComplete.of_isAdicComplete

/-- For a finitely generated ideal `I`, `I`-adic completeness of `M` is equivalent to derived
`I`-completeness together with `I`-adic Hausdorffness. -/
theorem adicComplete_iff_derivedComplete_and_hausdorff {I : Ideal R} (hI : I.FG)
    (M : Type v) [AddCommGroup M] [Module R M] :
    IsAdicComplete I M ↔ TauCeti.IsDerivedComplete I M ∧ IsHausdorff I M :=
  TauCeti.isAdicComplete_iff_isDerivedComplete_and_isHausdorff hI

/-- For a finitely generated ideal `I`, every derived `I`-complete `R`-module is `I`-adically
precomplete. -/
theorem derivedComplete_isPrecomplete_of_fg {I : Ideal R} (hI : I.FG)
    {M : Type v} [AddCommGroup M] [Module R M] (hM : TauCeti.IsDerivedComplete I M) :
    IsPrecomplete I M :=
  hM.isPrecomplete hI

/-- A module `M : ModuleCat.{u} R` placed in degree `m : ℤ` is derived `I`-complete in `D(R)` if
and only if `M` is a derived `I`-complete `R`-module. -/
@[simp]
theorem derivedComplete_singleFunctor_bridge (I : Ideal R) (M : ModuleCat.{u} R)
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] (m : ℤ) :
    TauCeti.derivedComplete I ((singleFunctor (ModuleCat.{u} R) m).obj M) ↔
      TauCeti.IsDerivedComplete I M :=
  TauCeti.derivedComplete_singleFunctor_iff

/-- An `I`-adically complete module `M : ModuleCat.{u} R`, placed in any degree `m : ℤ`, is
derived `I`-complete in `D(R)`. -/
theorem adicComplete_singleFunctor_bridge (I : Ideal R) (M : ModuleCat.{u} R)
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] [IsAdicComplete I M] (m : ℤ) :
    TauCeti.derivedComplete I ((singleFunctor (ModuleCat.{u} R) m).obj M) :=
  TauCeti.derivedComplete_singleFunctor_of_isAdicComplete

private noncomputable def adicCompletionShiftDiff (I : Ideal R)
    (M : Type v) [AddCommGroup M] [Module R M] :
    (∀ n : ℕ, M ⧸ (I ^ n • (⊤ : Submodule R M))) →ₗ[R]
      (∀ n : ℕ, M ⧸ (I ^ n • (⊤ : Submodule R M))) where
  toFun x n := x n - Submodule.factor
    (Submodule.smul_mono_left (Ideal.pow_le_pow_right n.le_succ)) (x (n + 1))
  map_add' x y := by
    ext n
    simp only [Pi.add_apply, map_add]
    abel
  map_smul' r x := by
    ext n
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul, smul_sub]

private noncomputable def adicCompletionLinearEquivKerShiftDiff (I : Ideal R)
    (M : Type v) [AddCommGroup M] [Module R M] :
    AdicCompletion I M ≃ₗ[R] LinearMap.ker (adicCompletionShiftDiff I M) where
  toFun x := ⟨x.val, by
    rw [LinearMap.mem_ker]
    ext n
    simp only [adicCompletionShiftDiff, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    rw [x.property n.le_succ, sub_self]⟩
  invFun y := ⟨y.1, by
    intro m n hmn
    induction hmn with
    | refl => simp
    | @step k hk ih =>
      have hk1 : Submodule.factor
          (Submodule.smul_mono_left (Ideal.pow_le_pow_right k.le_succ)) (y.1 (k + 1)) = y.1 k := by
        have h0 := congr_fun (LinearMap.mem_ker.mp y.2) k
        simp only [adicCompletionShiftDiff, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
        exact (sub_eq_zero.mp h0).symm
      rw [← ih, ← hk1, Submodule.factor_comp_apply]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- For any ideal `I` of a commutative ring `R` (without finite-generation hypotheses) and any
`R`-module `M`, the `I`-adic completion `AdicCompletion I M` is derived `I`-complete. -/
theorem adicCompletion_isDerivedComplete (I : Ideal R)
    (M : Type v) [AddCommGroup M] [Module R M] :
    TauCeti.IsDerivedComplete I (AdicCompletion I M) := by
  have hpi : TauCeti.IsDerivedComplete I (∀ n : ℕ, M ⧸ (I ^ n • (⊤ : Submodule R M))) := by
    refine TauCeti.IsDerivedComplete.pi fun n ↦
      TauCeti.IsDerivedComplete.of_pow_smul_eq_bot (k := n) ?_
    rw [eq_bot_iff, Submodule.smul_le]
    intro r hr q _
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective (p := I ^ n • (⊤ : Submodule R M)) q
    rw [← Submodule.Quotient.mk_smul]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul hr trivial)
  exact (hpi.ker hpi (adicCompletionShiftDiff I M)).of_linearEquiv
    (adicCompletionLinearEquivKerShiftDiff I M).symm

end ClassicalAndDerived

/-! ### 2. Closure Properties of Derived Completeness -/

section ClosureProperties

variable {R : Type u} [CommRing R] {I : Ideal R}

/-- The kernel of an `R`-linear map between derived `I`-complete modules is derived `I`-complete. -/
theorem derivedComplete_ker {M : Type v} {N : Type w} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (hM : TauCeti.IsDerivedComplete I M) (hN : TauCeti.IsDerivedComplete I N) (g : M →ₗ[R] N) :
    TauCeti.IsDerivedComplete I (LinearMap.ker g) :=
  hM.ker hN g

/-- The equalizer `LinearMap.ker (f - g)` of two `R`-linear maps between derived `I`-complete
modules is derived `I`-complete. -/
theorem derivedComplete_equalizer {M : Type v} {N : Type w} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (hM : TauCeti.IsDerivedComplete I M) (hN : TauCeti.IsDerivedComplete I N)
    (f g : M →ₗ[R] N) :
    TauCeti.IsDerivedComplete I (LinearMap.ker (f - g)) :=
  hM.ker hN (f - g)

/-- The cokernel `N ⧸ LinearMap.range g` of an `R`-linear map between derived `I`-complete modules
is derived `I`-complete. -/
theorem derivedComplete_quotient_range {M : Type v} {N : Type w} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (hM : TauCeti.IsDerivedComplete I M) (hN : TauCeti.IsDerivedComplete I N) (g : M →ₗ[R] N) :
    TauCeti.IsDerivedComplete I (N ⧸ LinearMap.range g) :=
  hM.quotient_range hN g

/-- Derived `I`-completeness is closed under extensions in short exact sequences
`0 → M₁ → M → M₂ → 0`. -/
theorem derivedComplete_of_shortExact {M₁ M M₂ : Type*}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M] [Module R M] [AddCommGroup M₂] [Module R M₂]
    {g : M₁ →ₗ[R] M} {g' : M →ₗ[R] M₂}
    (hg : Injective g) (hgg' : Exact g g') (hg' : Surjective g')
    (h₁ : TauCeti.IsDerivedComplete I M₁) (h₂ : TauCeti.IsDerivedComplete I M₂) :
    TauCeti.IsDerivedComplete I M :=
  TauCeti.IsDerivedComplete.of_exact hg hgg' hg' h₁ h₂

/-- Arbitrary direct products of derived `I`-complete modules are derived `I`-complete. -/
theorem derivedComplete_pi {ι : Type*} {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (h : ∀ i, TauCeti.IsDerivedComplete I (M i)) :
    TauCeti.IsDerivedComplete I (∀ i, M i) :=
  TauCeti.IsDerivedComplete.pi h

private lemma telescope_prod_apply (f : R)
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (x : ℕ → M₁ × M₂) (n : ℕ) :
    TauCeti.telescope (M₁ × M₂) f x n =
      (TauCeti.telescope M₁ f (fun k ↦ (x k).1) n,
       TauCeti.telescope M₂ f (fun k ↦ (x k).2) n) := by
  simp only [TauCeti.telescope_apply]
  rfl

/-- Binary direct products of derived `I`-complete modules are derived `I`-complete. -/
theorem derivedComplete_prod {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (h₁ : TauCeti.IsDerivedComplete I M₁) (h₂ : TauCeti.IsDerivedComplete I M₂) :
    TauCeti.IsDerivedComplete I (M₁ × M₂) := by
  rw [TauCeti.isDerivedComplete_iff]
  intro f hf
  refine ⟨fun x y hxy ↦ funext fun n ↦ Prod.ext ?_ ?_, fun y ↦ ?_⟩
  · refine congr_fun ((h₁.bijective hf).1 (a₁ := fun k ↦ (x k).1) (a₂ := fun k ↦ (y k).1)
      (funext fun k ↦ ?_)) n
    have hk := congr_arg Prod.fst (congr_fun hxy k)
    rwa [telescope_prod_apply, telescope_prod_apply] at hk
  · refine congr_fun ((h₂.bijective hf).1 (a₁ := fun k ↦ (x k).2) (a₂ := fun k ↦ (y k).2)
      (funext fun k ↦ ?_)) n
    have hk := congr_arg Prod.snd (congr_fun hxy k)
    rwa [telescope_prod_apply, telescope_prod_apply] at hk
  · obtain ⟨x₁, hx₁⟩ := (h₁.bijective hf).2 fun k ↦ (y k).1
    obtain ⟨x₂, hx₂⟩ := (h₂.bijective hf).2 fun k ↦ (y k).2
    refine ⟨fun k ↦ (x₁ k, x₂ k), funext fun k ↦ ?_⟩
    rw [telescope_prod_apply, congr_fun hx₁ k, congr_fun hx₂ k]

/-- Any `R`-module annihilated by a power `I ^ k` is derived `I`-complete. -/
theorem derivedComplete_of_pow_annihilator {M : Type v} [AddCommGroup M] [Module R M]
    {k : ℕ} (hk : I ^ k • (⊤ : Submodule R M) = ⊥) :
    TauCeti.IsDerivedComplete I M :=
  TauCeti.IsDerivedComplete.of_pow_smul_eq_bot hk

end ClosureProperties

/-! ### 3. Cofinal Ideal Filtrations, Radical Invariance, and Completion Equivalences -/

section CofinalFiltrations

variable {R : Type u} [CommRing R]

private def stridePartialSum (g : R) (k : ℕ)
    (M : Type v) [AddCommGroup M] [Module R M] :
    (ℕ → M) →ₗ[R] (ℕ → M) where
  toFun y n := ∑ j ∈ Finset.range k, g ^ j • y (n + j)
  map_add' y₁ y₂ := by
    ext n
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' r y := by
    ext n
    simp [Finset.smul_sum, smul_comm r]

private def strideShiftMap (g : R) (k : ℕ)
    (M : Type v) [AddCommGroup M] [Module R M] :
    (ℕ → M) →ₗ[R] (ℕ → M) where
  toFun x n := x n - g ^ k • x (n + k)
  map_add' x₁ x₂ := by
    ext n
    simp only [Pi.add_apply, smul_add]
    abel
  map_smul' r x := by
    ext n
    simp only [Pi.smul_apply, RingHom.id_apply, smul_sub, smul_comm r]

private lemma stridePartialSum_comp_telescope (g : R) (k : ℕ)
    (M : Type v) [AddCommGroup M] [Module R M] :
    stridePartialSum g k M ∘ₗ TauCeti.telescope M g = strideShiftMap g k M := by
  ext x n
  simp only [LinearMap.comp_apply, stridePartialSum, strideShiftMap, LinearMap.coe_mk,
    AddHom.coe_mk, TauCeti.telescope_apply]
  have hterm : ∀ j ∈ Finset.range k,
      g ^ j • (x (n + j) - g • x (n + j + 1)) =
        g ^ j • x (n + j) - g ^ (j + 1) • x (n + (j + 1)) := fun j _ ↦ by
    rw [smul_sub, smul_smul, ← pow_succ, add_assoc]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub' (fun j ↦ g ^ j • x (n + j)) k,
    pow_zero, one_smul, add_zero]

private lemma telescope_comp_stridePartialSum (g : R) (k : ℕ)
    (M : Type v) [AddCommGroup M] [Module R M] :
    TauCeti.telescope M g ∘ₗ stridePartialSum g k M = strideShiftMap g k M := by
  ext y n
  simp only [LinearMap.comp_apply, stridePartialSum, strideShiftMap, LinearMap.coe_mk,
    AddHom.coe_mk, TauCeti.telescope_apply, Finset.smul_sum]
  have hterm : ∀ j ∈ Finset.range k,
      g • (g ^ j • y (n + 1 + j)) = g ^ (j + 1) • y (n + (j + 1)) := fun j _ ↦ by
    rw [smul_smul, ← pow_succ', Nat.add_right_comm n 1 j, add_assoc]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_sub_distrib,
    Finset.sum_range_sub' (fun j ↦ g ^ j • y (n + j)) k, pow_zero, one_smul, add_zero]

private def strideSeqEquiv (m : ℕ) (M : Type v) :
    (ℕ → M) ≃ (Fin (m + 1) → ℕ → M) where
  toFun x r q := x ((m + 1) * q + r.1)
  invFun z n := z ⟨n % (m + 1), Nat.mod_lt n (Nat.succ_pos m)⟩ (n / (m + 1))
  left_inv x := funext fun n ↦ congrArg x (Nat.div_add_mod n (m + 1))
  right_inv z := funext fun r ↦ funext fun q ↦ by
    have hmod : ((m + 1) * q + r.1) % (m + 1) = r.1 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
    have hdiv : ((m + 1) * q + r.1) / (m + 1) = q := by
      rw [Nat.mul_add_div (Nat.succ_pos m), Nat.div_eq_of_lt r.2, add_zero]
    simp [hmod, hdiv]

private lemma bijective_telescope_of_pow {g : R} {k : ℕ} (hk : k ≠ 0)
    (M : Type v) [AddCommGroup M] [Module R M]
    (hgk : Bijective (TauCeti.telescope M (g ^ k))) :
    Bijective (TauCeti.telescope M g) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hshift : Bijective (strideShiftMap g (m + 1) M) := by
    let e := strideSeqEquiv m M
    have hcomm : e ∘ strideShiftMap g (m + 1) M =
        (fun z (r : Fin (m + 1)) ↦ TauCeti.telescope M (g ^ (m + 1)) (z r)) ∘ e := by
      ext x r q
      simp only [e, strideSeqEquiv, Equiv.coe_fn_mk, Function.comp_apply, strideShiftMap,
        LinearMap.coe_mk, AddHom.coe_mk, TauCeti.telescope_apply]
      ring_nf
    have hpi : Bijective (fun (z : Fin (m + 1) → ℕ → M) (r : Fin (m + 1)) ↦
        TauCeti.telescope M (g ^ (m + 1)) (z r)) :=
      ⟨fun z₁ z₂ hz ↦ funext fun r ↦ hgk.1 (congr_fun hz r), fun w ↦ by
        choose z hz using fun r ↦ hgk.2 (w r)
        exact ⟨z, funext hz⟩⟩
    rw [← e.bijective.of_comp_iff', hcomm]
    exact hpi.comp e.bijective
  refine ⟨?_, ?_⟩
  · have hinj : Injective (stridePartialSum g (m + 1) M ∘ₗ TauCeti.telescope M g) := by
      rw [stridePartialSum_comp_telescope]
      exact hshift.1
    rw [LinearMap.coe_comp] at hinj
    exact hinj.of_comp
  · have hsurj : Surjective (TauCeti.telescope M g ∘ₗ stridePartialSum g (m + 1) M) := by
      rw [telescope_comp_stridePartialSum]
      exact hshift.2
    rw [LinearMap.coe_comp] at hsurj
    exact hsurj.of_comp

/-- Derived completeness is invariant under passing to the radical of an ideal, for arbitrary
universes and modules. -/
@[simp]
theorem isDerivedComplete_radical_iff {I : Ideal R}
    {M : Type v} [AddCommGroup M] [Module R M] :
    TauCeti.IsDerivedComplete I.radical M ↔ TauCeti.IsDerivedComplete I M := by
  refine ⟨fun h ↦ h.of_le Ideal.le_radical, fun h ↦ TauCeti.isDerivedComplete_iff.mpr fun g hg ↦ ?_⟩
  obtain ⟨k, hk⟩ := hg
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [pow_zero] at hk
    have htop : I = ⊤ := Ideal.eq_top_of_isUnit_mem I hk isUnit_one
    have hsub : Subsingleton M := TauCeti.isDerivedComplete_top_iff.mp (h.of_le htop.ge)
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨y, Subsingleton.elim _ _⟩⟩
  · exact bijective_telescope_of_pow hk0 M (h.bijective hk)

/-- Two ideals with equal radicals have the same derived complete modules. -/
theorem isDerivedComplete_of_radical_eq {I J : Ideal R} (h : I.radical = J.radical)
    (M : Type v) [AddCommGroup M] [Module R M] :
    TauCeti.IsDerivedComplete I M ↔ TauCeti.IsDerivedComplete J M := by
  rw [← isDerivedComplete_radical_iff (I := I), h, isDerivedComplete_radical_iff]

/-- Derived completeness is invariant across mutually power-cofinal ideals (`J ^ k ≤ I` and
`I ^ l ≤ J`). -/
theorem isDerivedComplete_of_pow_le_of_pow_le {I J : Ideal R} {k l : ℕ}
    (hJI : J ^ k ≤ I) (hIJ : I ^ l ≤ J) (M : Type v) [AddCommGroup M] [Module R M] :
    TauCeti.IsDerivedComplete I M ↔ TauCeti.IsDerivedComplete J M := by
  refine isDerivedComplete_of_radical_eq ?_ M
  have hIrad : I ≤ (I ^ l).radical := fun _ hx ↦ ⟨l, Ideal.pow_mem_pow hx l⟩
  have hJrad : J ≤ (J ^ k).radical := fun _ hx ↦ ⟨k, Ideal.pow_mem_pow hx k⟩
  exact le_antisymm
    (Ideal.radical_le_radical_iff.mpr (hIrad.trans (Ideal.radical_mono hIJ)))
    (Ideal.radical_le_radical_iff.mpr (hJrad.trans (Ideal.radical_mono hJI)))

/-- For `n ≠ 0`, a module is derived `(I ^ n)`-complete if and only if it is derived
`I`-complete. -/
@[simp]
theorem isDerivedComplete_pow_iff (I : Ideal R) {n : ℕ} (hn : n ≠ 0)
    (M : Type v) [AddCommGroup M] [Module R M] :
    TauCeti.IsDerivedComplete (I ^ n) M ↔ TauCeti.IsDerivedComplete I M := by
  rw [← isDerivedComplete_radical_iff (I := I ^ n), Ideal.radical_pow I hn,
    isDerivedComplete_radical_iff]

/-- `I`-adic completeness is invariant across mutually power-cofinal ideals (`J ^ k ≤ I` and
`I ^ l ≤ J`), even when `k = 0` or `l = 0`. -/
theorem isAdicComplete_of_pow_le_of_pow_le {I J : Ideal R} {k l : ℕ}
    (hJI : J ^ k ≤ I) (hIJ : I ^ l ≤ J) (M : Type v) [AddCommGroup M] [Module R M] :
    IsAdicComplete I M ↔ IsAdicComplete J M :=
  ⟨fun _ ↦ IsAdicComplete.of_pow_le_of_pow_le hJI hIJ,
    fun _ ↦ IsAdicComplete.of_pow_le_of_pow_le hIJ hJI⟩

/-- Two finitely generated ideals with the same radical have the same `I`-adically complete
modules. -/
theorem isAdicComplete_of_radical_eq_of_fg {I J : Ideal R} (hIfg : I.FG) (hJfg : J.FG)
    (hrad : I.radical = J.radical) (M : Type v) [AddCommGroup M] [Module R M] :
    IsAdicComplete I M ↔ IsAdicComplete J M := by
  obtain ⟨k, hk⟩ :=
    Ideal.exists_pow_le_of_le_radical_of_fg ((Ideal.le_radical (I := J)).trans_eq hrad.symm) hJfg
  obtain ⟨l, hl⟩ :=
    Ideal.exists_pow_le_of_le_radical_of_fg ((Ideal.le_radical (I := I)).trans_eq hrad) hIfg
  exact isAdicComplete_of_pow_le_of_pow_le hk hl M

/-- For `n ≠ 0`, `I ^ n`-adic completeness of `M` is equivalent to `I`-adic completeness of `M`. -/
@[simp]
theorem isAdicComplete_pow_iff (I : Ideal R) {n : ℕ} (hn : n ≠ 0)
    (M : Type v) [AddCommGroup M] [Module R M] :
    IsAdicComplete (I ^ n) M ↔ IsAdicComplete I M :=
  isAdicComplete_of_pow_le_of_pow_le (I := I ^ n) (J := I) (k := n) (l := 1)
    le_rfl ((pow_one (I ^ n)).trans_le (Ideal.pow_le_self hn)) M

private lemma pow_mul_ideal_le {A B : Ideal R} {m : ℕ} (hAB : A ^ m ≤ B) (n : ℕ) :
    A ^ (m * n) ≤ B ^ n := by
  rw [pow_mul]
  exact Ideal.pow_right_mono hAB n

private noncomputable def cofinalPowLevelHom {I J : Ideal R} {l : ℕ} (hIJ : I ^ l ≤ J) (n : ℕ) :
    AdicCompletion I R →+* R ⧸ J ^ n :=
  (Ideal.Quotient.factor (pow_mul_ideal_le hIJ n)).comp (AdicCompletion.evalₐ I (l * n)).toRingHom

private lemma cofinalPowLevelHom_compatible {I J : Ideal R} {l : ℕ} (hIJ : I ^ l ≤ J)
    {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorPow J h).comp (cofinalPowLevelHom hIJ n) = cofinalPowLevelHom hIJ m := by
  ext x
  simp only [cofinalPowLevelHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, Ideal.Quotient.factorPow, Ideal.Quotient.factor_comp_apply]
  rw [← AdicCompletion.factor_evalₐ (I := I) (Nat.mul_le_mul_left l h) x,
    Ideal.Quotient.factor_comp_apply]

private noncomputable def cofinalPowAlgHom {I J : Ideal R} {l : ℕ} (hIJ : I ^ l ≤ J) :
    AdicCompletion I R →ₐ[R] AdicCompletion J R :=
  { AdicCompletion.liftRingHom J (cofinalPowLevelHom hIJ) (cofinalPowLevelHom_compatible hIJ) with
    commutes' := fun r ↦ AdicCompletion.ext_evalₐ fun n ↦ by
      change AdicCompletion.evalₐ J n
          (AdicCompletion.liftRingHom J (cofinalPowLevelHom hIJ)
            (cofinalPowLevelHom_compatible hIJ) (AdicCompletion.of I R r)) =
        AdicCompletion.evalₐ J n (AdicCompletion.of J R r)
      rw [AdicCompletion.evalₐ_liftRingHom J (cofinalPowLevelHom hIJ)
        (cofinalPowLevelHom_compatible hIJ) n (AdicCompletion.of I R r)]
      simp [cofinalPowLevelHom, Ideal.Quotient.factor_mk] }

private lemma evalₐ_cofinalPowAlgHom {I J : Ideal R} {l : ℕ} (hIJ : I ^ l ≤ J)
    (x : AdicCompletion I R) (n : ℕ) :
    AdicCompletion.evalₐ J n (cofinalPowAlgHom hIJ x) =
      Ideal.Quotient.factor (pow_mul_ideal_le hIJ n) (AdicCompletion.evalₐ I (l * n) x) :=
  AdicCompletion.evalₐ_liftRingHom J (cofinalPowLevelHom hIJ)
    (cofinalPowLevelHom_compatible hIJ) n x

/-- Canonical `R`-algebra isomorphism `AdicCompletion I R ≃ₐ[R] AdicCompletion J R` between
completions of mutually power-cofinal ideals (`J ^ k ≤ I` and `I ^ l ≤ J` with `k, l ≠ 0`),
requiring neither finite generation nor topological hypotheses. -/
noncomputable def cofinalPowAlgEquiv {I J : Ideal R} {k l : ℕ}
    (hk : k ≠ 0) (hl : l ≠ 0) (hJI : J ^ k ≤ I) (hIJ : I ^ l ≤ J) :
    AdicCompletion I R ≃ₐ[R] AdicCompletion J R :=
  AlgEquiv.ofAlgHom (cofinalPowAlgHom hIJ) (cofinalPowAlgHom hJI)
    (AlgHom.ext fun y ↦ AdicCompletion.ext_evalₐ fun n ↦ by
      have hn : n ≤ k * (l * n) := by
        rw [← mul_assoc]
        exact Nat.le_mul_of_pos_left n
          (Nat.mul_pos (Nat.pos_of_ne_zero hk) (Nat.pos_of_ne_zero hl))
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq,
        evalₐ_cofinalPowAlgHom, Ideal.Quotient.factor_comp_apply]
      exact AdicCompletion.factor_evalₐ (I := J) hn y)
    (AlgHom.ext fun x ↦ AdicCompletion.ext_evalₐ fun n ↦ by
      have hn : n ≤ l * (k * n) := by
        rw [← mul_assoc]
        exact Nat.le_mul_of_pos_left n
          (Nat.mul_pos (Nat.pos_of_ne_zero hl) (Nat.pos_of_ne_zero hk))
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq,
        evalₐ_cofinalPowAlgHom, Ideal.Quotient.factor_comp_apply]
      exact AdicCompletion.factor_evalₐ (I := I) hn x)

/-- Definitional evaluation formula for `cofinalPowAlgEquiv`. -/
theorem cofinalPowAlgEquiv_def {I J : Ideal R} {k l : ℕ}
    (hk : k ≠ 0) (hl : l ≠ 0) (hJI : J ^ k ≤ I) (hIJ : I ^ l ≤ J)
    (x : AdicCompletion I R) (n : ℕ) :
    AdicCompletion.evalₐ J n (cofinalPowAlgEquiv hk hl hJI hIJ x) =
      Ideal.Quotient.factor ((pow_mul I l n).le.trans (Ideal.pow_right_mono hIJ n))
        (AdicCompletion.evalₐ I (l * n) x) :=
  evalₐ_cofinalPowAlgHom hIJ x n

/-- Evaluation at level `n` of `cofinalPowAlgEquiv` factors `evalₐ I (l * n)`. -/
@[simp]
theorem evalₐ_cofinalPowAlgEquiv {I J : Ideal R} {k l : ℕ}
    (hk : k ≠ 0) (hl : l ≠ 0) (hJI : J ^ k ≤ I) (hIJ : I ^ l ≤ J)
    (x : AdicCompletion I R) (n : ℕ) :
    AdicCompletion.evalₐ J n (cofinalPowAlgEquiv hk hl hJI hIJ x) =
      Ideal.Quotient.factor ((pow_mul I l n).le.trans (Ideal.pow_right_mono hIJ n))
        (AdicCompletion.evalₐ I (l * n) x) :=
  evalₐ_cofinalPowAlgHom hIJ x n

/-- `cofinalPowAlgEquiv` commutes with the canonical embeddings `AdicCompletion.of`. -/
@[simp]
theorem cofinalPowAlgEquiv_of {I J : Ideal R} {k l : ℕ}
    (hk : k ≠ 0) (hl : l ≠ 0) (hJI : J ^ k ≤ I) (hIJ : I ^ l ≤ J) (r : R) :
    cofinalPowAlgEquiv hk hl hJI hIJ (AdicCompletion.of I R r) = AdicCompletion.of J R r :=
  (cofinalPowAlgEquiv hk hl hJI hIJ).commutes r

/-- Reversing the ideals in `cofinalPowAlgEquiv` gives the inverse isomorphism. -/
@[simp]
theorem cofinalPowAlgEquiv_symm {I J : Ideal R} {k l : ℕ}
    (hk : k ≠ 0) (hl : l ≠ 0) (hJI : J ^ k ≤ I) (hIJ : I ^ l ≤ J) :
    (cofinalPowAlgEquiv hk hl hJI hIJ).symm = cofinalPowAlgEquiv hl hk hIJ hJI := by
  unfold cofinalPowAlgEquiv
  rfl

/-- `cofinalPowAlgEquiv` with equal ideals and exponents `1` is the identity. -/
@[simp]
theorem cofinalPowAlgEquiv_self (I : Ideal R) :
    cofinalPowAlgEquiv (I := I) (J := I) (k := 1) (l := 1)
      one_ne_zero one_ne_zero (by simp) (by simp) = AlgEquiv.refl := by
  refine AlgEquiv.ext fun x ↦ AdicCompletion.ext_evalₐ fun n ↦ ?_
  simp

/-- `cofinalPowAlgEquiv` composes multiplicatively across chains of power-cofinal ideals. -/
theorem cofinalPowAlgEquiv_trans {I J K : Ideal R} {k₁ l₁ k₂ l₂ : ℕ}
    (hk₁ : k₁ ≠ 0) (hl₁ : l₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hl₂ : l₂ ≠ 0)
    (hJI : J ^ k₁ ≤ I) (hIJ : I ^ l₁ ≤ J) (hKJ : K ^ k₂ ≤ J) (hJK : J ^ l₂ ≤ K) :
    (cofinalPowAlgEquiv hk₁ hl₁ hJI hIJ).trans (cofinalPowAlgEquiv hk₂ hl₂ hKJ hJK) =
      cofinalPowAlgEquiv (mul_ne_zero hk₂ hk₁) (mul_ne_zero hl₁ hl₂)
        (by rw [pow_mul]; exact (Ideal.pow_right_mono hKJ k₁).trans hJI)
        (by rw [pow_mul]; exact (Ideal.pow_right_mono hIJ l₂).trans hJK) := by
  refine AlgEquiv.ext fun x ↦ AdicCompletion.ext_evalₐ fun n ↦ ?_
  simp only [AlgEquiv.trans_apply, evalₐ_cofinalPowAlgEquiv, Ideal.Quotient.factor_comp_apply]
  rw [← AdicCompletion.factor_evalₐ (I := I) (mul_assoc l₁ l₂ n).ge x,
    Ideal.Quotient.factor_comp_apply]

/-- Compatibility of `cofinalPowAlgEquiv` with `AdicCompletion.toQuotient` from
`TauCeti.RingTheory.AdicCompletion.CofinalLimit`. -/
theorem toQuotient_comp_cofinalPowAlgEquiv {I J : Ideal R} {k l : ℕ}
    (hk : k ≠ 0) (hl : l ≠ 0) (hJI : J ^ k ≤ I) (hIJ : I ^ l ≤ J)
    {K : Ideal R} (hKJ : ∃ n : ℕ, J ^ n ≤ K) (hKI : ∃ m : ℕ, I ^ m ≤ K) :
    (AdicCompletion.toQuotient J hKJ).comp
        (cofinalPowAlgEquiv hk hl hJI hIJ : AdicCompletion I R →+* AdicCompletion J R) =
      AdicCompletion.toQuotient I hKI := by
  ext x
  rcases hKJ with ⟨n, hn⟩
  rw [RingHom.comp_apply, AdicCompletion.toQuotient_eq J ⟨n, hn⟩ hn,
    AdicCompletion.toQuotient_eq I hKI ((pow_mul_ideal_le hIJ n).trans hn)]
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    evalₐ_cofinalPowAlgEquiv, Ideal.Quotient.factor_comp_apply]

private noncomputable def cofinalPowLinearMap {I J : Ideal R} {l : ℕ} (hIJ : I ^ l ≤ J)
    (M : Type v) [AddCommGroup M] [Module R M] :
    AdicCompletion I M →ₗ[R] AdicCompletion J M where
  toFun x :=
    { val := fun n ↦ Submodule.factor (Submodule.smul_mono_left (pow_mul_ideal_le hIJ n))
        (AdicCompletion.eval I M (l * n) x)
      property := fun {m n} hmn ↦ by
        change Submodule.factor (Submodule.smul_mono_left (Ideal.pow_le_pow_right hmn))
            (Submodule.factor (Submodule.smul_mono_left (pow_mul_ideal_le hIJ n))
              (x.val (l * n))) =
          Submodule.factor (Submodule.smul_mono_left (pow_mul_ideal_le hIJ m))
            (x.val (l * m))
        rw [Submodule.factor_comp_apply, ← x.property (Nat.mul_le_mul_left l hmn),
          Submodule.factor_comp_apply] }
  map_add' x y := by
    refine Subtype.ext (funext fun n ↦ ?_)
    exact map_add (Submodule.factor (Submodule.smul_mono_left (pow_mul_ideal_le hIJ n)))
      (x.val (l * n)) (y.val (l * n))
  map_smul' r x := by
    refine Subtype.ext (funext fun n ↦ ?_)
    exact map_smul (Submodule.factor (Submodule.smul_mono_left (pow_mul_ideal_le hIJ n)))
      r (x.val (l * n))

/-- Canonical `R`-linear isomorphism `AdicCompletion I M ≃ₗ[R] AdicCompletion J M` between
completions of any `R`-module `M` along mutually power-cofinal ideals (`J ^ k ≤ I` and
`I ^ l ≤ J` with `k, l ≠ 0`). -/
noncomputable def cofinalPowLinearEquiv {I J : Ideal R} {k l : ℕ}
    (hk : k ≠ 0) (hl : l ≠ 0) (hJI : J ^ k ≤ I) (hIJ : I ^ l ≤ J)
    (M : Type v) [AddCommGroup M] [Module R M] :
    AdicCompletion I M ≃ₗ[R] AdicCompletion J M :=
  LinearEquiv.ofLinearMap (cofinalPowLinearMap hIJ M) (cofinalPowLinearMap hJI M)
    (LinearMap.ext fun y ↦ Subtype.ext (funext fun n ↦ by
      have hn : n ≤ k * (l * n) := by
        rw [← mul_assoc]
        exact Nat.le_mul_of_pos_left n
          (Nat.mul_pos (Nat.pos_of_ne_zero hk) (Nat.pos_of_ne_zero hl))
      change Submodule.factor (Submodule.smul_mono_left (pow_mul_ideal_le hIJ n))
          (Submodule.factor (Submodule.smul_mono_left (pow_mul_ideal_le hJI (l * n)))
            (y.val (k * (l * n)))) =
        y.val n
      rw [Submodule.factor_comp_apply]
      exact y.property hn))
    (LinearMap.ext fun x ↦ Subtype.ext (funext fun n ↦ by
      have hn : n ≤ l * (k * n) := by
        rw [← mul_assoc]
        exact Nat.le_mul_of_pos_left n
          (Nat.mul_pos (Nat.pos_of_ne_zero hl) (Nat.pos_of_ne_zero hk))
      change Submodule.factor (Submodule.smul_mono_left (pow_mul_ideal_le hJI n))
          (Submodule.factor (Submodule.smul_mono_left (pow_mul_ideal_le hIJ (k * n)))
            (x.val (l * (k * n)))) =
        x.val n
      rw [Submodule.factor_comp_apply]
      exact x.property hn))

/-- Definitional evaluation formula for `cofinalPowLinearEquiv`. -/
theorem cofinalPowLinearEquiv_def {I J : Ideal R} {k l : ℕ}
    (hk : k ≠ 0) (hl : l ≠ 0) (hJI : J ^ k ≤ I) (hIJ : I ^ l ≤ J)
    (M : Type v) [AddCommGroup M] [Module R M] (x : AdicCompletion I M) (n : ℕ) :
    AdicCompletion.eval J M n (cofinalPowLinearEquiv hk hl hJI hIJ M x) =
      Submodule.factor
        (Submodule.smul_mono_left ((pow_mul I l n).le.trans (Ideal.pow_right_mono hIJ n)))
        (AdicCompletion.eval I M (l * n) x) := by
  unfold cofinalPowLinearEquiv
  rfl

/-- Evaluation at level `n` of `cofinalPowLinearEquiv` factors `eval I M (l * n)`. -/
@[simp]
theorem eval_cofinalPowLinearEquiv {I J : Ideal R} {k l : ℕ}
    (hk : k ≠ 0) (hl : l ≠ 0) (hJI : J ^ k ≤ I) (hIJ : I ^ l ≤ J)
    (M : Type v) [AddCommGroup M] [Module R M] (x : AdicCompletion I M) (n : ℕ) :
    AdicCompletion.eval J M n (cofinalPowLinearEquiv hk hl hJI hIJ M x) =
      Submodule.factor
        (Submodule.smul_mono_left ((pow_mul I l n).le.trans (Ideal.pow_right_mono hIJ n)))
        (AdicCompletion.eval I M (l * n) x) :=
  cofinalPowLinearEquiv_def hk hl hJI hIJ M x n

/-- `cofinalPowLinearEquiv` commutes with `AdicCompletion.of`. -/
@[simp]
theorem cofinalPowLinearEquiv_of {I J : Ideal R} {k l : ℕ}
    (hk : k ≠ 0) (hl : l ≠ 0) (hJI : J ^ k ≤ I) (hIJ : I ^ l ≤ J)
    (M : Type v) [AddCommGroup M] [Module R M] (m : M) :
    cofinalPowLinearEquiv hk hl hJI hIJ M (AdicCompletion.of I M m) = AdicCompletion.of J M m := by
  refine Subtype.ext (funext fun n ↦ ?_)
  change Submodule.factor _ (AdicCompletion.eval I M (l * n) (AdicCompletion.of I M m)) =
    AdicCompletion.eval J M n (AdicCompletion.of J M m)
  simp

/-- Reversing the ideals in `cofinalPowLinearEquiv` gives the inverse isomorphism. -/
@[simp]
theorem cofinalPowLinearEquiv_symm {I J : Ideal R} {k l : ℕ}
    (hk : k ≠ 0) (hl : l ≠ 0) (hJI : J ^ k ≤ I) (hIJ : I ^ l ≤ J)
    (M : Type v) [AddCommGroup M] [Module R M] :
    (cofinalPowLinearEquiv hk hl hJI hIJ M).symm = cofinalPowLinearEquiv hl hk hIJ hJI M := by
  unfold cofinalPowLinearEquiv
  rfl

/-- `cofinalPowLinearEquiv` is semilinear over `cofinalPowAlgEquiv`. -/
theorem cofinalPowLinearEquiv_smul {I J : Ideal R} {k l : ℕ}
    (hk : k ≠ 0) (hl : l ≠ 0) (hJI : J ^ k ≤ I) (hIJ : I ^ l ≤ J)
    (M : Type v) [AddCommGroup M] [Module R M]
    (a : AdicCompletion I R) (x : AdicCompletion I M) :
    cofinalPowLinearEquiv hk hl hJI hIJ M (a • x) =
      cofinalPowAlgEquiv hk hl hJI hIJ a • cofinalPowLinearEquiv hk hl hJI hIJ M x := by
  refine Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I (l * n) a)
  have h1 : (cofinalPowLinearEquiv hk hl hJI hIJ M (a • x)).val n =
      r • Submodule.factor (Submodule.smul_mono_left (pow_mul_ideal_le hIJ n)) (x.val (l * n)) := by
    have hsmul : (a • x).val (l * n) = r • x.val (l * n) := by
      rw [AdicCompletion.smul_eval, AdicCompletion.val_smul_eq_evalₐ_smul, ← hr]
      rfl
    change Submodule.factor (Submodule.smul_mono_left (pow_mul_ideal_le hIJ n))
        ((a • x).val (l * n)) = _
    rw [hsmul, map_smul]
  have h2 : (cofinalPowAlgEquiv hk hl hJI hIJ a • cofinalPowLinearEquiv hk hl hJI hIJ M x).val n =
      r • Submodule.factor (Submodule.smul_mono_left (pow_mul_ideal_le hIJ n)) (x.val (l * n)) := by
    rw [AdicCompletion.smul_eval, AdicCompletion.val_smul_eq_evalₐ_smul,
      evalₐ_cofinalPowAlgEquiv, ← hr, Ideal.Quotient.factor_mk]
    rfl
  exact h1.trans h2.symm

/-- Canonical `R`-algebra isomorphism `AdicCompletion (I ^ k) R ≃ₐ[R] AdicCompletion I R` for
any `k ≠ 0`. -/
noncomputable def powAdicCompletionAlgEquiv (I : Ideal R) {k : ℕ} (hk : k ≠ 0) :
    AdicCompletion (I ^ k) R ≃ₐ[R] AdicCompletion I R :=
  cofinalPowAlgEquiv (I := I ^ k) (J := I) hk one_ne_zero le_rfl
    ((pow_one (I ^ k)).trans_le (Ideal.pow_le_self hk))

/-- `powAdicCompletionAlgEquiv` commutes with `AdicCompletion.of`. -/
@[simp]
theorem powAdicCompletionAlgEquiv_of (I : Ideal R) {k : ℕ} (hk : k ≠ 0) (r : R) :
    powAdicCompletionAlgEquiv I hk (AdicCompletion.of (I ^ k) R r) = AdicCompletion.of I R r :=
  cofinalPowAlgEquiv_of hk one_ne_zero le_rfl
    ((pow_one (I ^ k)).trans_le (Ideal.pow_le_self hk)) r

/-- Inverse of `powAdicCompletionAlgEquiv`. -/
@[simp]
theorem powAdicCompletionAlgEquiv_symm (I : Ideal R) {k : ℕ} (hk : k ≠ 0) :
    (powAdicCompletionAlgEquiv I hk).symm =
      cofinalPowAlgEquiv (I := I) (J := I ^ k) one_ne_zero hk
        ((pow_one (I ^ k)).trans_le (Ideal.pow_le_self hk)) le_rfl := by
  unfold powAdicCompletionAlgEquiv cofinalPowAlgEquiv
  rfl

/-- Canonical `R`-linear isomorphism `AdicCompletion (I ^ k) M ≃ₗ[R] AdicCompletion I M` for
any `k ≠ 0` and any `R`-module `M`. -/
noncomputable def powAdicCompletionLinearEquiv (I : Ideal R) {k : ℕ} (hk : k ≠ 0)
    (M : Type v) [AddCommGroup M] [Module R M] :
    AdicCompletion (I ^ k) M ≃ₗ[R] AdicCompletion I M :=
  cofinalPowLinearEquiv (I := I ^ k) (J := I) hk one_ne_zero le_rfl
    ((pow_one (I ^ k)).trans_le (Ideal.pow_le_self hk)) M

/-- `powAdicCompletionLinearEquiv` commutes with `AdicCompletion.of`. -/
@[simp]
theorem powAdicCompletionLinearEquiv_of (I : Ideal R) {k : ℕ} (hk : k ≠ 0)
    (M : Type v) [AddCommGroup M] [Module R M] (m : M) :
    powAdicCompletionLinearEquiv I hk M (AdicCompletion.of (I ^ k) M m) =
      AdicCompletion.of I M m :=
  cofinalPowLinearEquiv_of hk one_ne_zero le_rfl
    ((pow_one (I ^ k)).trans_le (Ideal.pow_le_self hk)) M m

private lemma algHom_ext_of_radical_eq_of_fg {I J : Ideal R} (hIfg : I.FG)
    (hrad : I.radical = J.radical)
    (φ ψ : AdicCompletion I R →ₐ[R] AdicCompletion J R) :
    φ = ψ := by
  refine AlgHom.ext fun x ↦ AdicCompletion.ext_evalₐ fun n ↦ ?_
  obtain ⟨m, hm⟩ :=
    Ideal.exists_pow_le_of_le_radical_of_fg ((Ideal.le_radical (I := I)).trans_eq hrad) hIfg
  obtain ⟨y, hy⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow hIfg (m * n) x
  have hmem : ∀ f : AdicCompletion I R →ₐ[R] AdicCompletion J R,
      AdicCompletion.evalₐ J n (f x) = Ideal.Quotient.mk (J ^ n) y := fun f ↦ by
    have hmap : f x - algebraMap R (AdicCompletion J R) y ∈
        (J ^ n).map (algebraMap R (AdicCompletion J R)) := by
      have h1 : f (x - algebraMap R (AdicCompletion I R) y) ∈
          ((I ^ (m * n)).map (algebraMap R (AdicCompletion I R))).map f.toRingHom :=
        Ideal.mem_map_of_mem f.toRingHom hy
      rw [map_sub, f.commutes, Ideal.map_map,
        show f.toRingHom.comp (algebraMap R (AdicCompletion I R)) =
          algebraMap R (AdicCompletion J R) from RingHom.ext f.commutes] at h1
      exact Ideal.map_mono (pow_mul_ideal_le hm n) h1
    have hker : (J ^ n).map (algebraMap R (AdicCompletion J R)) ≤
        RingHom.ker (AdicCompletion.evalₐ J n) := by
      rw [Ideal.map_le_iff_le_comap]
      intro z hz
      simp [AdicCompletion.algebraMap_apply, Ideal.Quotient.eq_zero_iff_mem, hz]
    have h0 := RingHom.mem_ker.mp (hker hmap)
    rw [map_sub, sub_eq_zero, AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of] at h0
    exact h0
  exact (hmem φ).trans (hmem ψ).symm

/-- Canonical `R`-algebra isomorphism `AdicCompletion I R ≃ₐ[R] AdicCompletion J R` for any two
finitely generated ideals `I` and `J` with `I.radical = J.radical`. Unifies `TauCeti`'s
algebraic, cofinal-limit, and ideal-independence completion comparisons without requiring a
topological structure on `R`. -/
noncomputable def cofinalRadicalAdicCompletionAlgEquiv {I J : Ideal R}
    (hIfg : I.FG) (hJfg : J.FG) (hrad : I.radical = J.radical) :
    AdicCompletion I R ≃ₐ[R] AdicCompletion J R :=
  let hk₀ :=
    Ideal.exists_pow_le_of_le_radical_of_fg ((Ideal.le_radical (I := J)).trans_eq hrad.symm) hJfg
  let hl₀ :=
    Ideal.exists_pow_le_of_le_radical_of_fg ((Ideal.le_radical (I := I)).trans_eq hrad) hIfg
  cofinalPowAlgEquiv (Nat.succ_ne_zero hk₀.choose) (Nat.succ_ne_zero hl₀.choose)
    ((Ideal.pow_le_pow_right (Nat.le_succ _)).trans hk₀.choose_spec)
    ((Ideal.pow_le_pow_right (Nat.le_succ _)).trans hl₀.choose_spec)

/-- `cofinalRadicalAdicCompletionAlgEquiv` commutes with `AdicCompletion.of`. -/
@[simp]
theorem cofinalRadicalAdicCompletionAlgEquiv_of {I J : Ideal R}
    (hIfg : I.FG) (hJfg : J.FG) (hrad : I.radical = J.radical) (r : R) :
    cofinalRadicalAdicCompletionAlgEquiv hIfg hJfg hrad (AdicCompletion.of I R r) =
      AdicCompletion.of J R r :=
  (cofinalRadicalAdicCompletionAlgEquiv hIfg hJfg hrad).commutes r

/-- Reversing `I` and `J` in `cofinalRadicalAdicCompletionAlgEquiv` gives the inverse isomorphism
(independently of chosen radical exponents, by uniqueness of `R`-algebra maps). -/
@[simp]
theorem cofinalRadicalAdicCompletionAlgEquiv_symm {I J : Ideal R}
    (hIfg : I.FG) (hJfg : J.FG) (hrad : I.radical = J.radical) :
    (cofinalRadicalAdicCompletionAlgEquiv hIfg hJfg hrad).symm =
      cofinalRadicalAdicCompletionAlgEquiv hJfg hIfg hrad.symm :=
  AlgEquiv.coe_toAlgHom_injective <| algHom_ext_of_radical_eq_of_fg hJfg hrad.symm _ _

/-- On ideal powers `I ^ k` (`k ≠ 0`), `cofinalRadicalAdicCompletionAlgEquiv` agrees with
`powAdicCompletionAlgEquiv`. -/
theorem cofinalRadicalAdicCompletionAlgEquiv_pow {I : Ideal R} (hIfg : I.FG) {k : ℕ} (hk : k ≠ 0) :
    cofinalRadicalAdicCompletionAlgEquiv (Ideal.FG.pow hIfg : (I ^ k).FG) hIfg
        (Ideal.radical_pow I hk) =
      powAdicCompletionAlgEquiv I hk :=
  AlgEquiv.coe_toAlgHom_injective <|
    algHom_ext_of_radical_eq_of_fg (Ideal.FG.pow hIfg : (I ^ k).FG) (Ideal.radical_pow I hk) _ _

/-- Existence and canonicality of the `R`-algebra isomorphism
`AdicCompletion I R ≃ₐ[R] AdicCompletion J R` for radical-equivalent finitely generated ideals. -/
theorem cofinalIdealPower_adicEquiv_radical {I J : Ideal R}
    (hIfg : I.FG) (hJfg : J.FG) (hrad : I.radical = J.radical) :
    Nonempty (AdicCompletion I R ≃ₐ[R] AdicCompletion J R) ∧
      ∀ r : R,
        cofinalRadicalAdicCompletionAlgEquiv hIfg hJfg hrad (AdicCompletion.of I R r) =
          AdicCompletion.of J R r :=
  ⟨⟨cofinalRadicalAdicCompletionAlgEquiv hIfg hJfg hrad⟩,
    cofinalRadicalAdicCompletionAlgEquiv_of hIfg hJfg hrad⟩

/-- Canonical `R`-linear isomorphism `AdicCompletion I M ≃ₗ[R] AdicCompletion J M` for any two
finitely generated ideals `I` and `J` with `I.radical = J.radical` and any `R`-module `M`. -/
noncomputable def cofinalRadicalAdicCompletionLinearEquiv {I J : Ideal R}
    (hIfg : I.FG) (hJfg : J.FG) (hrad : I.radical = J.radical)
    (M : Type v) [AddCommGroup M] [Module R M] :
    AdicCompletion I M ≃ₗ[R] AdicCompletion J M :=
  let hk₀ :=
    Ideal.exists_pow_le_of_le_radical_of_fg ((Ideal.le_radical (I := J)).trans_eq hrad.symm) hJfg
  let hl₀ :=
    Ideal.exists_pow_le_of_le_radical_of_fg ((Ideal.le_radical (I := I)).trans_eq hrad) hIfg
  cofinalPowLinearEquiv (Nat.succ_ne_zero hk₀.choose) (Nat.succ_ne_zero hl₀.choose)
    ((Ideal.pow_le_pow_right (Nat.le_succ _)).trans hk₀.choose_spec)
    ((Ideal.pow_le_pow_right (Nat.le_succ _)).trans hl₀.choose_spec) M

/-- `cofinalRadicalAdicCompletionLinearEquiv` commutes with `AdicCompletion.of`. -/
@[simp]
theorem cofinalRadicalAdicCompletionLinearEquiv_of {I J : Ideal R}
    (hIfg : I.FG) (hJfg : J.FG) (hrad : I.radical = J.radical)
    (M : Type v) [AddCommGroup M] [Module R M] (m : M) :
    cofinalRadicalAdicCompletionLinearEquiv hIfg hJfg hrad M (AdicCompletion.of I M m) =
      AdicCompletion.of J M m :=
  cofinalPowLinearEquiv_of (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) _ _ M m

/-- In a Noetherian ring `R`, completion at `I.radical` is canonically `R`-algebra isomorphic to
completion at `I`. -/
noncomputable def radicalAdicCompletionAlgEquiv [IsNoetherianRing R] (I : Ideal R) :
    AdicCompletion I.radical R ≃ₐ[R] AdicCompletion I R :=
  cofinalRadicalAdicCompletionAlgEquiv (IsNoetherian.noetherian I.radical)
    (IsNoetherian.noetherian I) (Ideal.radical_idem I)

end CofinalFiltrations

/-! ### 4. Derived Nakayama Vanishing -/

section DerivedNakayama

variable {R : Type u} [CommRing R]

private lemma mem_span_singleton_smul_top (f : R)
    {M : Type v} [AddCommGroup M] [Module R M] (z : M) :
    z ∈ Ideal.span {f} • (⊤ : Submodule R M) ↔ ∃ w : M, f • w = z := by
  refine ⟨fun hz ↦ ?_, ?_⟩
  · refine Submodule.smul_induction_on (M := M) (p := fun z ↦ ∃ w : M, f • w = z) hz
      (fun r hr m _ ↦ ?_)
      (fun _ _ ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ ↦ ⟨w₁ + w₂, by rw [smul_add, h₁, h₂]⟩)
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
    exact ⟨c • m, by rw [← mul_smul, mul_comm]⟩
  · rintro ⟨w, rfl⟩
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self f) trivial

private lemma derivedComplete_singleton_nakayama (f : R)
    {N : Type v} [AddCommGroup N] [Module R N]
    (hN : TauCeti.IsDerivedComplete (Ideal.span {f}) N)
    (hfN : Ideal.span {f} • (⊤ : Submodule R N) = ⊤) :
    Subsingleton N := by
  have hsurj : ∀ z : N, ∃ w : N, f • w = z := fun z ↦ by
    have hz : z ∈ (⊤ : Submodule R N) := Submodule.mem_top
    rw [← hfN] at hz
    exact (mem_span_singleton_smul_top f z).mp hz
  refine ⟨fun x y ↦ ?_⟩
  suffices hzero : ∀ z : N, z = 0 by rw [hzero x, hzero y]
  intro z₀
  let seq : ℕ → N := Nat.rec z₀ fun _ cur ↦ (hsurj cur).choose
  have htel : TauCeti.telescope N f seq = 0 := by
    ext n
    simp only [TauCeti.telescope_apply, Pi.zero_apply, seq]
    rw [(hsurj _).choose_spec, sub_self]
  have hinj := (hN.bijective (Ideal.mem_span_singleton_self f)).1
  have hseq0 : seq = 0 := hinj (htel.trans (map_zero _).symm)
  exact congr_fun hseq0 0

private lemma derivedComplete_finset_span_nakayama (s : Finset R) :
    ∀ {M : Type v} [AddCommGroup M] [Module R M],
      TauCeti.IsDerivedComplete (Ideal.span (s : Set R)) M →
      Ideal.span (s : Set R) • (⊤ : Submodule R M) = ⊤ →
      Subsingleton M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro M _ _ _ hbot
    rw [Finset.coe_empty, Ideal.span_empty, bot_smul] at hbot
    refine ⟨fun x y ↦ ?_⟩
    have hx : x ∈ (⊤ : Submodule R M) := Submodule.mem_top
    have hy : y ∈ (⊤ : Submodule R M) := Submodule.mem_top
    rw [← hbot] at hx hy
    simp only [Submodule.mem_bot] at hx hy
    rw [hx, hy]
  | @insert f s _ ih =>
    intro M _ _ hM hIM
    rw [Finset.coe_insert, Ideal.span_insert] at hM hIM
    set J : Ideal R := Ideal.span (s : Set R)
    let φ : (s → M) →ₗ[R] M :=
      { toFun := fun x ↦ ∑ i : s, (i : R) • x i
        map_add' := fun x y ↦ by simp [smul_add, Finset.sum_add_distrib]
        map_smul' := fun r x ↦ by simp [Finset.smul_sum, smul_comm r] }
    have hrange : LinearMap.range φ = J • (⊤ : Submodule R M) := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨x, rfl⟩
        exact Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem_smul (Ideal.subset_span i.2) trivial
      · rw [Submodule.smul_le]
        intro r hr m _
        induction hr using Submodule.span_induction with
        | mem a ha =>
          have hsum : (∑ i : s, (i : R) • (if i.1 = a then m else 0)) = a • m := by
            rw [Finset.sum_eq_single ⟨a, ha⟩
              (fun i _ hi ↦ by simp [Subtype.ext_iff.not.mp hi])
              (fun h ↦ absurd (Finset.mem_univ _) h)]
            simp
          exact ⟨fun i : s ↦ if i.1 = a then m else 0, hsum⟩
        | zero => simp
        | add a b _ _ iha ihb =>
          rw [add_smul]
          exact Submodule.add_mem _ iha ihb
        | smul c a _ iha =>
          rw [smul_eq_mul, mul_smul]
          exact Submodule.smul_mem _ c iha
    let N := M ⧸ LinearMap.range φ
    have hNdc : TauCeti.IsDerivedComplete (Ideal.span {f} ⊔ J) N :=
      (TauCeti.IsDerivedComplete.pi fun _ : s ↦ hM).quotient_range hM φ
    have hNf : Ideal.span {f} • (⊤ : Submodule R N) = ⊤ := by
      rw [eq_top_iff]
      rintro q _
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective (p := LinearMap.range φ) q
      have hm : m ∈ Ideal.span {f} • (⊤ : Submodule R M) ⊔ J • (⊤ : Submodule R M) := by
        rw [← Submodule.sup_smul, hIM]
        exact Submodule.mem_top
      obtain ⟨u, hu, y, hy, hxy⟩ := Submodule.mem_sup.mp hm
      obtain ⟨x, rfl⟩ := (mem_span_singleton_smul_top f u).mp hu
      have hy0 : (LinearMap.range φ).mkQ y = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (hrange ▸ hy)
      have hmk : Submodule.Quotient.mk (p := LinearMap.range φ) (f • x + y) =
          f • Submodule.Quotient.mk (p := LinearMap.range φ) x := by
        change (LinearMap.range φ).mkQ (f • x + y) = f • (LinearMap.range φ).mkQ x
        rw [map_add, map_smul, hy0, add_zero]
      rw [← hxy, hmk]
      exact (mem_span_singleton_smul_top f _).mpr ⟨_, rfl⟩
    have hNsub : Subsingleton N :=
      derivedComplete_singleton_nakayama f (hNdc.of_le le_sup_left) hNf
    have hJtop : J • (⊤ : Submodule R M) = ⊤ := by
      rw [← hrange, ← Submodule.Quotient.subsingleton_iff]
      exact hNsub
    exact ih (hM.of_le le_sup_right) hJtop

/-- **Derived Nakayama vanishing**: for any finitely generated ideal `I` of a commutative ring `R`
and any derived `I`-complete `R`-module `M`, if `I • ⊤ = ⊤`, then `M` is trivial (`Subsingleton M`).
Does not require `M` to be finitely generated or `I`-adically Hausdorff, nor `I` to lie in the
Jacobson radical. -/
theorem derivedComplete_nakayama_vanishing {I : Ideal R} (hI : I.FG)
    {M : Type v} [AddCommGroup M] [Module R M]
    (hM : TauCeti.IsDerivedComplete I M) (hIM : I • (⊤ : Submodule R M) = ⊤) :
    Subsingleton M := by
  obtain ⟨s, rfl⟩ := hI
  exact derivedComplete_finset_span_nakayama s hM hIM

/-- Derived Nakayama vanishing formulated in terms of `M ⧸ (I • ⊤)`. -/
theorem derivedComplete_nakayama_of_subsingleton_quotient {I : Ideal R} (hI : I.FG)
    {M : Type v} [AddCommGroup M] [Module R M]
    (hM : TauCeti.IsDerivedComplete I M)
    (hq : Subsingleton (M ⧸ (I • (⊤ : Submodule R M)))) :
    Subsingleton M :=
  derivedComplete_nakayama_vanishing hI hM (Submodule.Quotient.subsingleton_iff.mp hq)

/-- Classical `I`-adic completeness Nakayama vanishing for non-finitely-generated modules over a
finitely generated ideal `I`. -/
theorem adicComplete_nakayama_vanishing {I : Ideal R} (hI : I.FG)
    {M : Type v} [AddCommGroup M] [Module R M] [IsAdicComplete I M]
    (hIM : I • (⊤ : Submodule R M) = ⊤) :
    Subsingleton M :=
  derivedComplete_nakayama_vanishing hI TauCeti.IsDerivedComplete.of_isAdicComplete hIM

/-- Derived Nakayama surjectivity: a morphism `g : M →ₗ[R] N` between derived `I`-complete
modules (`I.FG`) that is surjective modulo `I` (`LinearMap.range g ⊔ I • ⊤ = ⊤`) is
surjective. -/
theorem derivedComplete_nakayama_surjective {I : Ideal R} (hI : I.FG)
    {M : Type v} {N : Type w} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (hM : TauCeti.IsDerivedComplete I M) (hN : TauCeti.IsDerivedComplete I N)
    {g : M →ₗ[R] N} (hsurj : LinearMap.range g ⊔ I • (⊤ : Submodule R N) = ⊤) :
    Surjective g := by
  rw [← LinearMap.range_eq_top, ← Submodule.Quotient.subsingleton_iff]
  refine derivedComplete_nakayama_vanishing hI (hM.quotient_range hN g) ?_
  rw [eq_top_iff]
  rintro q _
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (p := LinearMap.range g) q
  have hy : y ∈ (⊤ : Submodule R N) := Submodule.mem_top
  rw [← hsurj] at hy
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hy
  have hmk_uv : (LinearMap.range g).mkQ (u + v) = (LinearMap.range g).mkQ v := by
    rw [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hu, zero_add]
  change (LinearMap.range g).mkQ (u + v) ∈ I • (⊤ : Submodule R (N ⧸ LinearMap.range g))
  rw [hmk_uv]
  refine Submodule.smul_induction_on (M := N)
    (p := fun w ↦ (LinearMap.range g).mkQ w ∈ I • (⊤ : Submodule R (N ⧸ LinearMap.range g)))
    hv (fun r hr n _ ↦ ?_)
    (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
  rw [map_smul]
  exact Submodule.smul_mem_smul hr trivial

/-- Derived-category form of Derived Nakayama vanishing: if `I.FG`, `M : ModuleCat.{u} R`,
`TauCeti.derivedComplete I ((singleFunctor (ModuleCat.{u} R) m).obj M)`, and `I • ⊤ = ⊤`, then
`(singleFunctor (ModuleCat.{u} R) m).obj M` is a zero object in `D(R)`. -/
theorem derivedComplete_nakayama_isZero_singleFunctor
    {I : Ideal R} (hI : I.FG) (M : ModuleCat.{u} R)
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] (m : ℤ)
    (hM : TauCeti.derivedComplete I ((singleFunctor (ModuleCat.{u} R) m).obj M))
    (hIM : I • (⊤ : Submodule R M) = ⊤) :
    IsZero ((singleFunctor (ModuleCat.{u} R) m).obj M) := by
  have hsub : Subsingleton M :=
    derivedComplete_nakayama_vanishing hI (TauCeti.derivedComplete_singleFunctor_iff.mp hM) hIM
  exact (singleFunctor (ModuleCat.{u} R) m).map_isZero (ModuleCat.isZero_iff_subsingleton.mpr hsub)

end DerivedNakayama

/-! ### 5. Maximal-Ideal Adic Completions of Discrete Valuation Rings -/

section DVRCompletion

/-- Every discrete valuation ring `R` is a regular local ring in the sense of `TauCeti`. -/
theorem dvr_isRegularLocalRing (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] :
    IsRegularLocalRing R := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  exact TauCeti.IsRegularLocalRing.of_maximalIdeal_eq_span_singleton
    (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero) hϖ.maximalIdeal_eq

/-- The maximal-ideal adic completion `AdicCompletion (IsLocalRing.maximalIdeal R) R` of a
discrete valuation ring `R` is a regular local ring in the sense of `TauCeti`. -/
theorem dvr_adicCompletion_isRegularLocalRing (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] :
    IsRegularLocalRing (AdicCompletion (IsLocalRing.maximalIdeal R) R) := by
  let inst1 : IsLocalRing (AdicCompletion (IsLocalRing.maximalIdeal R) R) :=
    AdicCompletion.isLocalRing_of_fg (IsNoetherian.noetherian _)
  let inst2 : IsRegularLocalRing R := dvr_isRegularLocalRing R
  exact TauCeti.AdicCompletion.isRegularLocalRing_iff.mpr inferInstance

/-- The maximal-ideal adic completion `AdicCompletion (IsLocalRing.maximalIdeal R) R` of a
discrete valuation ring `R` is a local integral domain. -/
theorem dvr_adicCompletion_isLocalDomain (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] :
    IsLocalRing (AdicCompletion (IsLocalRing.maximalIdeal R) R) ∧
      IsDomain (AdicCompletion (IsLocalRing.maximalIdeal R) R) := by
  let inst1 : IsLocalRing (AdicCompletion (IsLocalRing.maximalIdeal R) R) :=
    AdicCompletion.isLocalRing_of_fg (IsNoetherian.noetherian _)
  let inst2 : IsRegularLocalRing (AdicCompletion (IsLocalRing.maximalIdeal R) R) :=
    dvr_adicCompletion_isRegularLocalRing R
  exact ⟨inferInstance, inferInstance⟩

/-- The maximal-ideal adic completion `AdicCompletion (IsLocalRing.maximalIdeal R) R` of a
discrete valuation ring `R` has Krull dimension `1`. -/
theorem dvr_adicCompletion_ringKrullDim (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] :
    ringKrullDim (AdicCompletion (IsLocalRing.maximalIdeal R) R) = 1 := by
  let inst1 : IsRegularLocalRing R := dvr_isRegularLocalRing R
  rw [TauCeti.AdicCompletion.ringKrullDim_eq]
  exact TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.mp inferInstance

/-- The maximal-ideal adic completion `AdicCompletion (IsLocalRing.maximalIdeal R) R` of a
discrete valuation ring `R` is itself a discrete valuation ring. -/
theorem dvr_adicCompletion_isDiscreteValuationRing (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] :
    @IsDiscreteValuationRing (AdicCompletion (IsLocalRing.maximalIdeal R) R) _
      (dvr_adicCompletion_isLocalDomain R).2 := by
  let inst1 : IsLocalRing (AdicCompletion (IsLocalRing.maximalIdeal R) R) :=
    (dvr_adicCompletion_isLocalDomain R).1
  let inst2 : IsDomain (AdicCompletion (IsLocalRing.maximalIdeal R) R) :=
    (dvr_adicCompletion_isLocalDomain R).2
  let inst3 : IsRegularLocalRing (AdicCompletion (IsLocalRing.maximalIdeal R) R) :=
    dvr_adicCompletion_isRegularLocalRing R
  exact TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.mpr
    (dvr_adicCompletion_ringKrullDim R)

/-- The maximal-ideal adic completion `R̂ = AdicCompletion (IsLocalRing.maximalIdeal R) R` of a
discrete valuation ring `R` is `maximalIdeal R̂`-adically complete. -/
theorem dvr_adicCompletion_isAdicComplete (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] :
    IsAdicComplete
      (@IsLocalRing.maximalIdeal (AdicCompletion (IsLocalRing.maximalIdeal R) R) _
        (dvr_adicCompletion_isLocalDomain R).1)
      (AdicCompletion (IsLocalRing.maximalIdeal R) R) := by
  let _inst1 : IsLocalRing (AdicCompletion (IsLocalRing.maximalIdeal R) R) :=
    (dvr_adicCompletion_isLocalDomain R).1
  rw [AdicCompletion.maximalIdeal_eq_map]
  exact AdicCompletion.isAdicComplete_self (I := IsLocalRing.maximalIdeal R)
    (IsNoetherian.noetherian _)

/-- The maximal-ideal adic completion `R̂ = AdicCompletion (IsLocalRing.maximalIdeal R) R` of a
discrete valuation ring `R` is derived `maximalIdeal R̂`-complete. -/
theorem dvr_adicCompletion_isDerivedComplete (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] :
    TauCeti.IsDerivedComplete
      (@IsLocalRing.maximalIdeal (AdicCompletion (IsLocalRing.maximalIdeal R) R) _
        (dvr_adicCompletion_isLocalDomain R).1)
      (AdicCompletion (IsLocalRing.maximalIdeal R) R) :=
  let _inst1 : IsAdicComplete
      (@IsLocalRing.maximalIdeal (AdicCompletion (IsLocalRing.maximalIdeal R) R) _
        (dvr_adicCompletion_isLocalDomain R).1)
      (AdicCompletion (IsLocalRing.maximalIdeal R) R) :=
    dvr_adicCompletion_isAdicComplete R
  TauCeti.IsDerivedComplete.of_isAdicComplete

/-- For any discrete valuation ring `R`, the canonical algebra map
`R →+* AdicCompletion (IsLocalRing.maximalIdeal R) R` is injective. -/
theorem dvr_adicCompletion_algebraMap_injective (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] :
    Injective (algebraMap R (AdicCompletion (IsLocalRing.maximalIdeal R) R)) := by
  let _inst1 : IsHausdorff (IsLocalRing.maximalIdeal R) R := by
    refine ⟨fun x hx ↦ ?_⟩
    have hmem : x ∈ ⨅ n : ℕ, IsLocalRing.maximalIdeal R ^ n := by
      rw [Ideal.mem_iInf]
      intro n
      have h1 := SModEq.zero.mp (hx n)
      simpa using h1
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal R)
      (IsLocalRing.maximalIdeal.isMaximal R).ne_top, Ideal.mem_bot] at hmem
    exact hmem
  exact AdicCompletion.of_injective (IsLocalRing.maximalIdeal R) R

/-- The residue field of `AdicCompletion (IsLocalRing.maximalIdeal R) R` is canonically
ring-isomorphic to the residue field of `R`. -/
noncomputable def dvrAdicCompletionResidueFieldEquiv (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] :
    @IsLocalRing.ResidueField (AdicCompletion (IsLocalRing.maximalIdeal R) R) _
        (dvr_adicCompletion_isLocalDomain R).1 ≃+*
      IsLocalRing.ResidueField R := by
  let _inst1 : IsLocalRing (AdicCompletion (IsLocalRing.maximalIdeal R) R) :=
    (dvr_adicCompletion_isLocalDomain R).1
  let e1 : IsLocalRing.ResidueField (AdicCompletion (IsLocalRing.maximalIdeal R) R) ≃+*
      AdicCompletion (IsLocalRing.maximalIdeal R) R ⧸
        (IsLocalRing.maximalIdeal R ^ 1).map
          (algebraMap R (AdicCompletion (IsLocalRing.maximalIdeal R) R)) :=
    Ideal.quotEquivOfEq (by rw [pow_one, AdicCompletion.maximalIdeal_eq_map])
  let e2 : (AdicCompletion (IsLocalRing.maximalIdeal R) R ⧸
        (IsLocalRing.maximalIdeal R ^ 1).map
          (algebraMap R (AdicCompletion (IsLocalRing.maximalIdeal R) R))) ≃+*
      R ⧸ IsLocalRing.maximalIdeal R ^ 1 :=
    (AdicCompletion.quotientMapPowAlgEquiv (IsNoetherian.noetherian _) 1).toRingEquiv
  let e3 : (R ⧸ IsLocalRing.maximalIdeal R ^ 1) ≃+* IsLocalRing.ResidueField R :=
    Ideal.quotEquivOfEq (pow_one _)
  exact e1.trans (e2.trans e3)

end DVRCompletion

/-! ### 6. Concrete Witnesses and Non-Vacuity -/

section Witnesses

/-- Concrete DVR completion and cofinal equivalence witness: for any prime `p`, the maximal-ideal
adic completion of `ℤ_{(p)}` is a nontrivial discrete valuation ring, is derived complete, and
agrees with its `𝔪²`-adic completion via `cofinalIdealPower_adicEquiv_radical`. -/
theorem intSpanPrime_adicCompletion_isDVR_and_derivedComplete (p : ℕ) [Fact p.Prime] :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
      (_ : IsLocalRing (AdicCompletion (IsLocalRing.maximalIdeal R) R))
      (_ : IsDomain (AdicCompletion (IsLocalRing.maximalIdeal R) R)),
      Nontrivial (AdicCompletion (IsLocalRing.maximalIdeal R) R) ∧
        IsDiscreteValuationRing (AdicCompletion (IsLocalRing.maximalIdeal R) R) ∧
        TauCeti.IsDerivedComplete
          (IsLocalRing.maximalIdeal (AdicCompletion (IsLocalRing.maximalIdeal R) R))
          (AdicCompletion (IsLocalRing.maximalIdeal R) R) ∧
        Nonempty
          (AdicCompletion (IsLocalRing.maximalIdeal R ^ 2) R ≃ₐ[R]
            AdicCompletion (IsLocalRing.maximalIdeal R) R) := by
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  let instPrime : P.IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast (Fact.out : p.Prime).ne_zero)).mpr
      (Iff.mp Nat.prime_iff_prime_int Fact.out)
  let R := Localization.AtPrime P
  have hp0 : P ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
    exact (Fact.out : p.Prime).ne_zero
  let instDVR : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ hp0 R
  let instLoc : IsLocalRing (AdicCompletion (IsLocalRing.maximalIdeal R) R) :=
    (dvr_adicCompletion_isLocalDomain R).1
  let instDom : IsDomain (AdicCompletion (IsLocalRing.maximalIdeal R) R) :=
    (dvr_adicCompletion_isLocalDomain R).2
  have hfg : (IsLocalRing.maximalIdeal R).FG := IsNoetherian.noetherian _
  refine ⟨R, inferInstance, inferInstance, instDVR, instLoc, instDom,
    instLoc.toNontrivial, dvr_adicCompletion_isDiscreteValuationRing R,
    dvr_adicCompletion_isDerivedComplete R,
    (cofinalIdealPower_adicEquiv_radical (Ideal.FG.pow hfg : (IsLocalRing.maximalIdeal R ^ 2).FG)
      hfg (Ideal.radical_pow _ two_ne_zero)).1⟩

/-- Non-vacuity and sharpness witness for `derivedComplete_nakayama_vanishing`: because
`(2 : ℤ) • ℚ = ℚ` and `ℚ` is nontrivial, `ℚ` is not derived `(2)`-complete over `ℤ`. -/
theorem not_isDerivedComplete_span_two_rat :
    ¬ TauCeti.IsDerivedComplete (Ideal.span {(2 : ℤ)}) ℚ := by
  intro hdc
  have h2q : Ideal.span {(2 : ℤ)} • (⊤ : Submodule ℤ ℚ) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    exact (mem_span_singleton_smul_top (2 : ℤ) q).mpr
      ⟨q / 2, by rw [zsmul_eq_mul, Int.cast_ofNat]; ring⟩
  have hsub : Subsingleton ℚ :=
    derivedComplete_nakayama_vanishing ⟨{2}, by simp⟩ hdc h2q
  exact zero_ne_one (Subsingleton.elim (0 : ℚ) 1)

end Witnesses

end RingTheory.AdicValuationInterop
