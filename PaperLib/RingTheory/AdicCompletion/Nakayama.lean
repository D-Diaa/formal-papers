/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import PaperLib.RingTheory.LocalRing.Semilocal.Basic
public import TauCeti.RingTheory.RegularLocalRing.PowerSeries

import Mathlib.Algebra.Field.ZMod
import PaperLib.RingTheory.AdicCompletion.Module
import PaperLib.RingTheory.AdicCompletion.Semilocal
import PaperLib.RingTheory.MatlisDuality.CompleteEquivalence
import PaperLib.RingTheory.MatlisDuality.InjectiveStructure
import PaperLib.RingTheory.Support.BaseChange
import TauCeti.Algebra.Module.Injective.Envelope.Existence

/-!
# Adic Nakayama Lemma and Complete Semilocal Torsion Cosupports

This module establishes the adic Nakayama lemma (Matsumura, *Commutative Ring Theory*,
Theorem 8.4), the Zariski zero-locus formula for the annihilator of ideal-torsion submodules of
Artinian modules over complete Noetherian local and semilocal rings, and concrete witnesses and
sharpness counterexamples. All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

- `Module.finite_of_finite_quotient_smul_top_of_isPrecomplete`: if `R` is `I`-adically
  precomplete (`IsPrecomplete I R`), `M` is `I`-adically separated (`IsHausdorff I M`), and
  `M ⧸ (I • ⊤)` is finitely generated over `R`, then `M` is finitely generated over `R`.
- `Module.finite_of_finite_quotient_smul_top_of_isAdicComplete`: specialization to
  `IsAdicComplete I R`.
- `Module.finite_of_finite_quotient_map_smul_top_of_isAdicComplete_of_fg`,
  `Module.finite_of_finite_quotient_map_smul_top_of_isAdicComplete`: adic Nakayama lemma over
  `AdicCompletion I R` for a finitely generated ideal `I` (in particular over a Noetherian ring).
- `AdicCompletion.finite_of_finite_quotient_smul_top_of_fg`,
  `AdicCompletion.finite_of_finite_quotient_smul_top`: finiteness of `AdicCompletion I M` over
  `AdicCompletion I R` when `I` is finitely generated and `M ⧸ (I • ⊤)` is finite over `R`.
- `IsLocalRing.zeroLocus_annihilator_torsionBySet_eq`: over a complete Noetherian local ring `A`,
  for any ideal `I` and Artinian `A`-module `N`,
  `V(Ann_A(N[I])) = V(I) ∩ V(Ann_A(N))` in `PrimeSpectrum A`.
- `Ideal.zeroLocus_annihilator_torsionBySet_eq_of_isSemilocalRing`: extension of the torsion
  cosupport formula to complete Noetherian semilocal rings via the Chinese Remainder product
  decomposition into complete local stalks and orthogonal idempotent splitting.
- `PowerSeries.finite_of_quotient_maximalIdeal_smul_top`,
  `PowerSeries.not_isHausdorff_and_not_finite_fractionRing`,
  `AdicCompletion.not_finite_and_not_isPrecomplete_int_span_two`,
  `PowerSeries.zeroLocus_annihilator_torsionBySet_injectiveEnvelope_rat`,
  `ZMod.zeroLocus_annihilator_torsionBySet_six`,
  `Int.zeroLocus_annihilator_torsionBySet_pruferTwo_ne`: positive witnesses and sharpness
  counterexamples.

## References

- H. Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics **8**,
  Cambridge University Press, 1986, Theorem 8.4.
- N. Bourbaki, *Commutative Algebra, Chapters 1–7*, Springer, 1989, Ch. III, §2, no. 11.
- D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics **150**, Springer, 1995.
- M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Addison-Wesley, 1969.

## Tags

adic completion, Nakayama lemma, precomplete, Artinian module, Matlis duality, semilocal ring,
torsion cosupport
-/

public section

noncomputable section

open IsLocalRing TensorProduct

/-! ### 1. Adic Nakayama Lemma (Matsumura, Theorem 8.4) -/

namespace Module

section AdicNakayama

private theorem exists_coeff_sub_mem_pow_succ_smul_top
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) {k : ℕ} (v : (Fin k → R) →ₗ[R] M ⧸ (I • (⊤ : Submodule R M)))
    (hv : Function.Surjective v) (e : Fin k → M)
    (he : ∀ j : Fin k,
      Submodule.Quotient.mk (p := I • (⊤ : Submodule R M)) (e j) = v (Pi.single j 1))
    (n : ℕ) {y : M} (hy : y ∈ I ^ n • (⊤ : Submodule R M)) :
    ∃ c : Fin k → R, (∀ j, c j ∈ I ^ n) ∧
      y - ∑ j : Fin k, c j • e j ∈ I ^ (n + 1) • (⊤ : Submodule R M) := by
  classical
  refine Submodule.smul_induction_on hy ?_ ?_
  · intro a ha z _
    obtain ⟨d, hd⟩ := hv ((I • (⊤ : Submodule R M)).mkQ z)
    have hd_sum : d = ∑ j : Fin k, d j • Pi.single j (1 : R) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    have hz_sub : z - ∑ j : Fin k, d j • e j ∈ I • (⊤ : Submodule R M) := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change (I • (⊤ : Submodule R M)).mkQ (z - ∑ j : Fin k, d j • e j) = 0
      rw [map_sub, map_sum]
      simp_rw [Submodule.mkQ_apply, Submodule.Quotient.mk_smul, he, ← map_smul, ← map_sum,
        ← hd_sum, ← Submodule.mkQ_apply, hd, sub_self]
    refine ⟨fun j ↦ a * d j, fun j ↦ (I ^ n).mul_mem_right (d j) ha, ?_⟩
    have hEq : a • z - ∑ j : Fin k, (a * d j) • e j = a • (z - ∑ j : Fin k, d j • e j) := by
      simp only [smul_sub, Finset.smul_sum, mul_smul]
    rw [hEq, pow_succ, Submodule.mul_smul]
    exact Submodule.smul_mem_smul ha hz_sub
  · rintro y₁ y₂ ⟨c₁, hc₁, hy₁⟩ ⟨c₂, hc₂, hy₂⟩
    refine ⟨fun j ↦ c₁ j + c₂ j, fun j ↦ (I ^ n).add_mem (hc₁ j) (hc₂ j), ?_⟩
    have hEq : (y₁ + y₂) - ∑ j : Fin k, (c₁ j + c₂ j) • e j =
        (y₁ - ∑ j : Fin k, c₁ j • e j) + (y₂ - ∑ j : Fin k, c₂ j • e j) := by
      simp only [add_smul, Finset.sum_add_distrib]
      abel
    rw [hEq]
    exact Submodule.add_mem _ hy₁ hy₂

/-- **Adic Nakayama Lemma** (Matsumura, *Commutative Ring Theory*, Theorem 8.4): if `R` is
`I`-adically precomplete (`[IsPrecomplete I R]`), `M` is `I`-adically separated
(`[IsHausdorff I M]`), and `M ⧸ (I • ⊤)` is finitely generated over `R`, then `M` is finitely
generated over `R`. -/
theorem finite_of_finite_quotient_smul_top_of_isPrecomplete
    {R : Type*} [CommRing R] (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M]
    [IsPrecomplete I R] [IsHausdorff I M]
    [Module.Finite R (M ⧸ (I • (⊤ : Submodule R M)))] :
    Module.Finite R M := by
  classical
  obtain ⟨k, v, hv⟩ := Module.Finite.exists_fin' R (M ⧸ (I • (⊤ : Submodule R M)))
  choose e he using fun j : Fin k ↦
    Submodule.mkQ_surjective (I • (⊤ : Submodule R M)) (v (Pi.single j 1))
  let φ : (Fin k → R) →ₗ[R] M :=
    { toFun := fun L ↦ ∑ j : Fin k, L j • e j
      map_add' := fun L₁ L₂ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r L ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  refine Module.Finite.of_surjective φ fun x ↦ ?_
  have step : ∀ n : ℕ, ∀ y ∈ I ^ n • (⊤ : Submodule R M),
      Σ' r : Fin k → R, (∀ j, r j ∈ I ^ n) ∧
        y - ∑ j : Fin k, r j • e j ∈ I ^ (n + 1) • (⊤ : Submodule R M) := by
    intro n y hy
    have hex := exists_coeff_sub_mem_pow_succ_smul_top I v hv e he n hy
    exact ⟨Classical.choose hex, Classical.choose_spec hex⟩
  let state : (n : ℕ) → Σ' s : Fin k → R,
      x - ∑ j : Fin k, s j • e j ∈ I ^ n • (⊤ : Submodule R M) :=
    Nat.rec (motive := fun n ↦ Σ' s : Fin k → R,
        x - ∑ j : Fin k, s j • e j ∈ I ^ n • (⊤ : Submodule R M))
      ⟨0, by simp⟩ fun n ⟨s, hs⟩ ↦
      let st := step n (x - ∑ j : Fin k, s j • e j) hs
      ⟨fun j ↦ s j + st.1 j, by
        have hEq : x - ∑ j : Fin k, (s j + st.1 j) • e j =
            (x - ∑ j : Fin k, s j • e j) - ∑ j : Fin k, st.1 j • e j := by
          simp only [add_smul, Finset.sum_add_distrib]
          abel
        rw [hEq]
        exact st.2.2⟩
  let s : ℕ → Fin k → R := fun n ↦ (state n).1
  have hs_mem : ∀ n, x - ∑ j : Fin k, s n j • e j ∈ I ^ n • (⊤ : Submodule R M) :=
    fun n ↦ (state n).2
  have hcauchy : ∀ j : Fin k, ∀ {m n : ℕ}, m ≤ n →
      s m j ≡ s n j [SMOD (I ^ m • ⊤ : Submodule R R)] := by
    intro j
    change AdicCompletion.IsAdicCauchy I R (fun n ↦ s n j)
    rw [AdicCompletion.isAdicCauchy_iff]
    intro n
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    have hdiff : s n j - s (n + 1) j =
        -(step n (x - ∑ i : Fin k, s n i • e i) (state n).2).1 j := by
      simp [s, state]
    rw [hdiff]
    exact (I ^ n).neg_mem
      ((step n (x - ∑ i : Fin k, s n i • e i) (state n).2).2.1 j)
  choose L hL using fun j : Fin k ↦ IsPrecomplete.prec inferInstance (hcauchy j)
  refine ⟨L, ?_⟩
  change ∑ j : Fin k, L j • e j = x
  symm
  rw [← sub_eq_zero]
  refine IsHausdorff.haus' (I := I) (x - ∑ j : Fin k, L j • e j) fun n ↦ ?_
  rw [SModEq.zero]
  have hEq : x - ∑ j : Fin k, L j • e j =
      (x - ∑ j : Fin k, s n j • e j) - ∑ j : Fin k, (L j - s n j) • e j := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    abel
  rw [hEq]
  refine Submodule.sub_mem _ (hs_mem n) (Submodule.sum_mem _ fun j _ ↦ ?_)
  have hLj : L j - s n j ∈ I ^ n := by
    have hsn : s n j - L j ∈ (I ^ n • ⊤ : Submodule R R) := SModEq.sub_mem.mp (hL j n)
    rw [smul_eq_mul, Ideal.mul_top] at hsn
    simpa using (I ^ n).neg_mem hsn
  exact Submodule.smul_mem_smul hLj Submodule.mem_top

/-- **Adic Nakayama Lemma** over an `I`-adically complete ring (`[IsAdicComplete I R]`): if `M`
is `I`-adically separated (`[IsHausdorff I M]`) and `M ⧸ (I • ⊤)` is finitely generated over `R`,
then `M` is finitely generated over `R`. -/
theorem finite_of_finite_quotient_smul_top_of_isAdicComplete
    {R : Type*} [CommRing R] (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M]
    [IsAdicComplete I R] [IsHausdorff I M]
    [Module.Finite R (M ⧸ (I • (⊤ : Submodule R M)))] :
    Module.Finite R M :=
  finite_of_finite_quotient_smul_top_of_isPrecomplete I M

/-- **Adic Nakayama Lemma over `AdicCompletion I R`** for a finitely generated ideal `I`: if `M`
is an `AdicCompletion I R`-module that is `I`-adically separated (`[IsHausdorff I M]`) and
`M ⧸ ((I.map (algebraMap R (AdicCompletion I R))) • ⊤)` is finite over `AdicCompletion I R`, then
`M` is finite over `AdicCompletion I R`. -/
theorem finite_of_finite_quotient_map_smul_top_of_isAdicComplete_of_fg
    {R : Type*} [CommRing R] {I : Ideal R} (hI : I.FG) (M : Type*)
    [AddCommGroup M] [Module R M] [Module (AdicCompletion I R) M]
    [IsScalarTower R (AdicCompletion I R) M] [IsHausdorff I M]
    [Module.Finite (AdicCompletion I R)
      (M ⧸ ((I.map (algebraMap R (AdicCompletion I R))) •
        (⊤ : Submodule (AdicCompletion I R) M)))] :
    Module.Finite (AdicCompletion I R) M := by
  have : IsAdicComplete I (AdicCompletion I R) := AdicCompletion.isAdicComplete hI
  have : IsAdicComplete (I.map (algebraMap R (AdicCompletion I R))) (AdicCompletion I R) :=
    (IsAdicComplete.map_algebraMap_iff I (AdicCompletion I R)).mpr inferInstance
  have : IsHausdorff (I.map (algebraMap R (AdicCompletion I R))) M :=
    (IsHausdorff.map_algebraMap_iff (R := R) (S := AdicCompletion I R) (I := I)
      (M := M)).mpr inferInstance
  exact finite_of_finite_quotient_smul_top_of_isAdicComplete
    (I.map (algebraMap R (AdicCompletion I R))) M

/-- **Adic Nakayama Lemma over `AdicCompletion I R`** over a Noetherian ring `R`: if `M` is an
`AdicCompletion I R`-module that is `I`-adically separated (`[IsHausdorff I M]`) and
`M ⧸ ((I.map (algebraMap R (AdicCompletion I R))) • ⊤)` is finite over `AdicCompletion I R`, then
`M` is finite over `AdicCompletion I R`. -/
theorem finite_of_finite_quotient_map_smul_top_of_isAdicComplete
    {R : Type*} [CommRing R] [IsNoetherianRing R] (I : Ideal R) (M : Type*)
    [AddCommGroup M] [Module R M] [Module (AdicCompletion I R) M]
    [IsScalarTower R (AdicCompletion I R) M] [IsHausdorff I M]
    [Module.Finite (AdicCompletion I R)
      (M ⧸ ((I.map (algebraMap R (AdicCompletion I R))) •
        (⊤ : Submodule (AdicCompletion I R) M)))] :
    Module.Finite (AdicCompletion I R) M :=
  finite_of_finite_quotient_map_smul_top_of_isAdicComplete_of_fg (IsNoetherian.noetherian I) M

end AdicNakayama

end Module

namespace AdicCompletion

/-- For a finitely generated ideal `I` of `R` and any `R`-module `M`, if `M ⧸ (I • ⊤)` is finitely
generated over `R`, then `AdicCompletion I M` is finitely generated over `AdicCompletion I R`. -/
theorem finite_of_finite_quotient_smul_top_of_fg
    {R : Type*} [CommRing R] {I : Ideal R} (hI : I.FG) (M : Type*)
    [AddCommGroup M] [Module R M] [Module.Finite R (M ⧸ (I • (⊤ : Submodule R M)))] :
    Module.Finite (AdicCompletion I R) (AdicCompletion I M) := by
  let K : Submodule (AdicCompletion I R) (AdicCompletion I M) :=
    (I.map (algebraMap R (AdicCompletion I R))) •
      (⊤ : Submodule (AdicCompletion I R) (AdicCompletion I M))
  have hQ₁_fin : Module.Finite R (M ⧸ (I ^ 1 • (⊤ : Submodule R M))) :=
    Module.Finite.equiv (Submodule.quotEquivOfEq _ _ (by rw [pow_one])).symm
  have hQ₂_fin : Module.Finite R
      (AdicCompletion I M ⧸ (I ^ 1 • (⊤ : Submodule R (AdicCompletion I M)))) :=
    Module.Finite.equiv (AdicCompletion.quotientPowSMulTopLinearEquiv hI M 1).symm
  have hsub : K.restrictScalars R = I ^ 1 • (⊤ : Submodule R (AdicCompletion I M)) := by
    simpa only [pow_one] using AdicCompletion.restrictScalars_map_pow_smul_top I M 1
  have hQ₃_finR : Module.Finite R (AdicCompletion I M ⧸ K) := by
    have hK_fin : Module.Finite R (AdicCompletion I M ⧸ K.restrictScalars R) :=
      Module.Finite.equiv (Submodule.quotEquivOfEq _ _ hsub).symm
    let fR : (AdicCompletion I M ⧸ K.restrictScalars R) →ₗ[R] (AdicCompletion I M ⧸ K) :=
      Submodule.liftQ (K.restrictScalars R) (K.mkQ.restrictScalars R) fun x hx ↦
        (Submodule.Quotient.mk_eq_zero K).mpr hx
    exact Module.Finite.of_surjective fR fun z ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      exact ⟨Submodule.Quotient.mk x, rfl⟩
  have : Module.Finite (AdicCompletion I R) (AdicCompletion I M ⧸ K) :=
    Module.Finite.of_restrictScalars_finite R (AdicCompletion I R) (AdicCompletion I M ⧸ K)
  exact Module.finite_of_finite_quotient_map_smul_top_of_isAdicComplete_of_fg hI
    (AdicCompletion I M)

/-- Over a Noetherian commutative ring `R`, for any ideal `I` and `R`-module `M`, if `M ⧸ (I • ⊤)`
is finitely generated over `R`, then `AdicCompletion I M` is finitely generated over
`AdicCompletion I R`. -/
theorem finite_of_finite_quotient_smul_top
    {R : Type*} [CommRing R] [IsNoetherianRing R] (I : Ideal R) (M : Type*)
    [AddCommGroup M] [Module R M] [Module.Finite R (M ⧸ (I • (⊤ : Submodule R M)))] :
    Module.Finite (AdicCompletion I R) (AdicCompletion I M) :=
  finite_of_finite_quotient_smul_top_of_fg (IsNoetherian.noetherian I) M

end AdicCompletion

/-! ### 2. Complete Local and Semilocal Torsion Cosupports -/

section LocalAndSemilocalCosupport

private theorem annihilator_linearMap_eq_of_injective_applyₗ
    {R M E : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup E] [Module R E]
    (hinj : Function.Injective (LinearMap.applyₗ : M →ₗ[R] (M →ₗ[R] E) →ₗ[R] E)) :
    Module.annihilator R (M →ₗ[R] E) = Module.annihilator R M := by
  refine le_antisymm ?_ ?_
  · intro r hr
    rw [Module.mem_annihilator] at hr ⊢
    intro m
    refine hinj ?_
    rw [map_zero]
    ext φ
    rw [LinearMap.applyₗ_apply_apply, LinearMap.zero_apply, map_smul, ← LinearMap.smul_apply,
      hr φ, LinearMap.zero_apply]
  · intro r hr
    rw [Module.mem_annihilator] at hr ⊢
    intro φ
    ext m
    change (r • φ) m = 0
    rw [LinearMap.smul_apply, ← LinearMap.map_smul, hr m, map_zero]

/-- **Complete local torsion cosupport formula**: over a complete Noetherian local ring `A`, for any
ideal `I : Ideal A` and any Artinian `A`-module `N`,
`PrimeSpectrum.zeroLocus (Module.annihilator A (Submodule.torsionBySet A N I) : Set A) =`
`PrimeSpectrum.zeroLocus (I : Set A) ∩ PrimeSpectrum.zeroLocus (Module.annihilator A N : Set A)`. -/
theorem IsLocalRing.zeroLocus_annihilator_torsionBySet_eq
    {A : Type*} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    (I : Ideal A) (N : Type*) [AddCommGroup N] [Module A N] [IsArtinian A N] :
    PrimeSpectrum.zeroLocus (Module.annihilator A (Submodule.torsionBySet A N I) : Set A) =
      PrimeSpectrum.zeroLocus (I : Set A) ∩
        PrimeSpectrum.zeroLocus (Module.annihilator A N : Set A) := by
  obtain ⟨E, _, _, ι, hι⟩ := TauCeti.exists_isInjectiveEnvelope A (IsLocalRing.ResidueField A)
  have : Module.Injective A E := hι.moduleInjective
  let D := N →ₗ[A] E
  have hD_fin : Module.Finite A D := hι.finite_linearMap_iff_isArtinian.mpr inferInstance
  have hD_ann : Module.annihilator A D = Module.annihilator A N :=
    annihilator_linearMap_eq_of_injective_applyₗ
      (TauCeti.injective_applyₗ_of_injective hι.injective)
  let T := Submodule.torsionBySet A N I
  have hT_ann : Module.annihilator A (T →ₗ[A] E) = Module.annihilator A T :=
    annihilator_linearMap_eq_of_injective_applyₗ
      (TauCeti.injective_applyₗ_of_injective hι.injective)
  let e₁ : (D ⧸ (I • (⊤ : Submodule A D))) ≃ₗ[A] (T →ₗ[A] E) :=
    Submodule.quotientSmulTopEquivTorsionBySetDual I.fg_of_isNoetherianRing
  let e₂ : (D ⧸ (I • (⊤ : Submodule A D))) ≃ₗ[A] ((A ⧸ I) ⊗[A] D) :=
    (TensorProduct.quotTensorEquivQuotSMul D I).symm
  have hTD_ann : Module.annihilator A T = Module.annihilator A ((A ⧸ I) ⊗[A] D) :=
    hT_ann.symm.trans (e₁.symm.trans e₂).annihilator_eq
  have hQuot_fin : Module.Finite A (A ⧸ I) :=
    Module.Finite.of_surjective (Algebra.linearMap A (A ⧸ I)) Ideal.Quotient.mk_surjective
  have hSupp_quot : Module.support A (A ⧸ I) = PrimeSpectrum.zeroLocus (I : Set A) := by
    rw [Module.support_of_algebra, Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]
  rw [hTD_ann, ← Module.support_eq_zeroLocus, Module.support_tensorProduct, hSupp_quot,
    Module.support_eq_zeroLocus, hD_ann]

private def idempotentSubmodule {R ι : Type*} {A : ι → Type*}
    [CommRing R] [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] [DecidableEq ι]
    (e : R ≃ₐ[R] ∀ i, A i) (i : ι) (M : Type*) [AddCommGroup M] [Module R M] :
    Submodule R M where
  carrier := {x | (e.symm (Pi.single i (1 : A i))) • x = x}
  zero_mem' := smul_zero _
  add_mem' hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [smul_add, hx, hy]
  smul_mem' r x hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [smul_comm, hx]

namespace IdempotentCompAux

variable {R ι : Type*} {A : ι → Type*} [CommRing R] [∀ i, CommRing (A i)]
  [∀ i, Algebra R (A i)]

private lemma algebraMap_surjective (e : R ≃ₐ[R] ∀ i, A i) (i : ι) :
    Function.Surjective (algebraMap R (A i)) := by
  classical
  intro a
  refine ⟨e.symm (Pi.single i a), ?_⟩
  have hcomm := congrFun (e.commutes (e.symm (Pi.single i a))) i
  simpa using hcomm.symm

variable [DecidableEq ι] {e : R ≃ₐ[R] ∀ i, A i} {i : ι}

private def liftScalar (e : R ≃ₐ[R] ∀ i, A i) (i : ι) (a : A i) : R :=
  e.symm (Pi.single i a)

private lemma liftScalar_zero : liftScalar e i (0 : A i) = 0 := by
  simp [liftScalar]

private lemma liftScalar_one : liftScalar e i (1 : A i) = e.symm (Pi.single i (1 : A i)) :=
  rfl

private lemma liftScalar_add (a b : A i) :
    liftScalar e i (a + b) = liftScalar e i a + liftScalar e i b := by
  apply e.injective
  ext j
  by_cases hj : i = j
  · subst hj
    simp [liftScalar]
  · simp [liftScalar, hj]

private lemma liftScalar_mul (a b : A i) :
    liftScalar e i (a * b) = liftScalar e i a * liftScalar e i b := by
  apply e.injective
  ext j
  by_cases hj : i = j
  · subst hj
    simp [liftScalar]
  · simp [liftScalar, hj]

private lemma liftScalar_algebraMap (r : R) :
    liftScalar e i (algebraMap R (A i) r) = r * e.symm (Pi.single i (1 : A i)) := by
  apply e.injective
  have hcomm : ∀ j, (e r) j = algebraMap R (A j) r := fun j ↦ congrFun (e.commutes r) j
  ext j
  by_cases hj : i = j
  · subst hj
    simp [liftScalar, hcomm]
  · simp [liftScalar, hj, hcomm]

private lemma algebraMap_liftScalar (a : A i) :
    algebraMap R (A i) (liftScalar e i a) = a := by
  have hcomm := congrFun (e.commutes (liftScalar e i a)) i
  simpa [liftScalar] using hcomm.symm

private lemma liftScalar_mul_idempotent_of_ne {j : ι} (hij : j ≠ i) (a : A i) :
    liftScalar e i a * e.symm (Pi.single j (1 : A j)) = 0 := by
  apply e.injective
  ext k
  by_cases hk : k = i
  · subst hk
    simp [liftScalar, hij]
  · simp [liftScalar, hk]

private lemma sum_idempotent [Fintype ι] :
    (∑ j : ι, e.symm (Pi.single j (1 : A j))) = 1 := by
  apply e.injective
  rw [map_sum, map_one]
  ext j
  simp

section ModuleAlgebra

variable {M : Type*} [AddCommGroup M] [Module R M]

private instance instSMulComponent : SMul (A i) (idempotentSubmodule e i M) where
  smul a x := ⟨liftScalar e i a • x.1, by
    change (e.symm (Pi.single i (1 : A i))) • (liftScalar e i a • x.1) = liftScalar e i a • x.1
    rw [← mul_smul, ← liftScalar_one, ← liftScalar_mul, one_mul]⟩

private instance instModuleComponent : Module (A i) (idempotentSubmodule e i M) where
  smul_zero a := Subtype.ext (smul_zero _)
  smul_add a x y := Subtype.ext (smul_add _ _ _)
  add_smul a b x := Subtype.ext (by
    change liftScalar e i (a + b) • x.1 = liftScalar e i a • x.1 + liftScalar e i b • x.1
    rw [liftScalar_add, add_smul])
  zero_smul x := Subtype.ext (by
    change liftScalar e i 0 • x.1 = 0
    rw [liftScalar_zero, zero_smul])
  one_smul x := Subtype.ext (by
    change liftScalar e i 1 • x.1 = x.1
    rw [liftScalar_one]
    exact x.2)
  mul_smul a b x := Subtype.ext (by
    change liftScalar e i (a * b) • x.1 = liftScalar e i a • (liftScalar e i b • x.1)
    rw [liftScalar_mul, mul_smul])

private instance instIsScalarTowerComponent :
    IsScalarTower R (A i) (idempotentSubmodule e i M) where
  smul_assoc r a x := Subtype.ext (by
    change liftScalar e i (r • a) • x.1 = r • (liftScalar e i a • x.1)
    rw [Algebra.smul_def, liftScalar_mul, liftScalar_algebraMap, mul_right_comm, mul_assoc,
      ← liftScalar_one, ← liftScalar_mul, mul_one, mul_smul])

private theorem isArtinian_component [IsArtinian R M] :
    IsArtinian (A i) (idempotentSubmodule e i M) :=
  (OrderEmbedding.ofMapLEIff
    (fun P : Submodule (A i) (idempotentSubmodule e i M) ↦ P.restrictScalars R)
    (fun _ _ ↦ Iff.rfl)).wellFoundedLT

end ModuleAlgebra

private def torsionBySetEquiv (I : Ideal R) (N : Type*) [AddCommGroup N] [Module R N] :
    idempotentSubmodule e i (Submodule.torsionBySet R N I) ≃ₗ[A i]
      Submodule.torsionBySet (A i) (idempotentSubmodule e i N)
        (I.map (algebraMap R (A i))) where
  toFun x := ⟨⟨x.1.1, Subtype.ext_iff.mp x.2⟩,
    (Submodule.mem_torsionBySet_iff (I.map (algebraMap R (A i)) : Set (A i)) _).mpr
      fun ⟨a, ha⟩ ↦ by
        obtain ⟨r, hr, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (algebraMap_surjective e i)).mp ha
        change algebraMap R (A i) r • (⟨x.1.1, Subtype.ext_iff.mp x.2⟩ :
          idempotentSubmodule e i N) = 0
        rw [algebraMap_smul]
        exact Subtype.ext ((Submodule.mem_torsionBySet_iff (I : Set R) x.1.1).mp x.1.2 ⟨r, hr⟩)⟩
  invFun y := ⟨⟨y.1.1, (Submodule.mem_torsionBySet_iff (I : Set R) y.1.1).mpr
      fun ⟨r, hr⟩ ↦ by
        have hy := (Submodule.mem_torsionBySet_iff
          (I.map (algebraMap R (A i)) : Set (A i)) y.1).mp y.2
          ⟨algebraMap R (A i) r, Ideal.mem_map_of_mem _ hr⟩
        change algebraMap R (A i) r • y.1 = 0 at hy
        rw [algebraMap_smul] at hy
        exact congrArg Subtype.val hy⟩,
    Subtype.ext y.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem annihilator_le_iff_of_prime [Finite ι]
    (p : PrimeSpectrum R) (i₀ : ι) (q : PrimeSpectrum (A i₀))
    (hq : q.asIdeal.comap (algebraMap R (A i₀)) = p.asIdeal)
    (M : Type*) [AddCommGroup M] [Module R M] :
    Module.annihilator R M ≤ p.asIdeal ↔
      Module.annihilator (A i₀) (idempotentSubmodule e i₀ M) ≤ q.asIdeal := by
  have := Fintype.ofFinite ι
  refine ⟨fun h a ha ↦ ?_, fun h r hr ↦ ?_⟩
  · have hr_ann : liftScalar e i₀ a ∈ Module.annihilator R M := by
      rw [Module.mem_annihilator]
      intro x
      have hx_sum : x = ∑ j : ι, (e.symm (Pi.single j (1 : A j))) • x := by
        rw [← Finset.sum_smul, sum_idempotent, one_smul]
      rw [hx_sum, Finset.smul_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j = i₀
      · subst hj
        let y : idempotentSubmodule e j M :=
          ⟨(e.symm (Pi.single j (1 : A j))) • x, by
            change (e.symm (Pi.single j (1 : A j))) • ((e.symm (Pi.single j (1 : A j))) • x) = _
            rw [← mul_smul, ← liftScalar_one, ← liftScalar_mul, one_mul]⟩
        change (a • y).1 = 0
        rw [Module.mem_annihilator.mp ha y]
        rfl
      · rw [← mul_smul, liftScalar_mul_idempotent_of_ne hj a, zero_smul]
    rw [← algebraMap_liftScalar (e := e) a, ← Ideal.mem_comap, hq]
    exact h hr_ann
  · have hr_ann : algebraMap R (A i₀) r ∈ Module.annihilator (A i₀)
        (idempotentSubmodule e i₀ M) := by
      rw [Module.mem_annihilator]
      intro x
      rw [algebraMap_smul]
      exact Subtype.ext (Module.mem_annihilator.mp hr x.1)
    rw [← hq, Ideal.mem_comap]
    exact h hr_ann

end IdempotentCompAux

private abbrev StalkCompletion (R : Type*) [CommRing R] (m : MaximalSpectrum R) : Type _ :=
  AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime m.asIdeal))
    (Localization.AtPrime m.asIdeal)

/-- **Complete semilocal torsion cosupport formula**: over a complete Noetherian semilocal ring
`R`, for any ideal `I : Ideal R` and any Artinian `R`-module `N`,
`PrimeSpectrum.zeroLocus (Module.annihilator R (Submodule.torsionBySet R N I) : Set R) =`
`PrimeSpectrum.zeroLocus (I : Set R) ∩ PrimeSpectrum.zeroLocus (Module.annihilator R N : Set R)`. -/
theorem Ideal.zeroLocus_annihilator_torsionBySet_eq_of_isSemilocalRing
    {R : Type*} [CommRing R] [IsNoetherianRing R] [PaperLib.IsSemilocalRing R]
    [IsAdicComplete (Ring.jacobson R) R]
    (I : Ideal R) (N : Type*) [AddCommGroup N] [Module R N] [IsArtinian R N] :
    PrimeSpectrum.zeroLocus (Module.annihilator R (Submodule.torsionBySet R N I) : Set R) =
      PrimeSpectrum.zeroLocus (I : Set R) ∩
        PrimeSpectrum.zeroLocus (Module.annihilator R N : Set R) := by
  classical
  have : Finite (MaximalSpectrum R) := PaperLib.CommRing.finite_maximalSpectrum_of_isSemilocalRing R
  have := Fintype.ofFinite (MaximalSpectrum R)
  let e₀ : R ≃ₐ[R] AdicCompletion (Ring.jacobson R) R :=
    AlgEquiv.ofBijective (Algebra.ofId R (AdicCompletion (Ring.jacobson R) R))
      (AdicCompletion.of_bijective (Ring.jacobson R) R)
  let e : R ≃ₐ[R] ∀ m : MaximalSpectrum R, StalkCompletion R m :=
    e₀.trans (AdicCompletion.semilocalJacobsonStalkAlgEquiv R)
  ext p
  simp only [Set.mem_inter_iff, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
  have hex_m : ∃ m : MaximalSpectrum R,
      e.symm (Pi.single m (1 : StalkCompletion R m)) ∉ p.asIdeal := by
    by_contra! hall
    have h1 : (1 : R) ∈ p.asIdeal := by
      rw [← IdempotentCompAux.sum_idempotent (e := e)]
      exact Ideal.sum_mem _ fun m _ ↦ hall m
    exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  obtain ⟨m, hm⟩ := hex_m
  have hsurj : Function.Surjective (algebraMap R (StalkCompletion R m)) :=
    IdempotentCompAux.algebraMap_surjective e m
  have hker : RingHom.ker (algebraMap R (StalkCompletion R m)) ≤ p.asIdeal := by
    intro r hr
    rw [RingHom.mem_ker] at hr
    have hru : r * e.symm (Pi.single m (1 : StalkCompletion R m)) = 0 := by
      rw [← IdempotentCompAux.liftScalar_algebraMap, hr, IdempotentCompAux.liftScalar_zero]
    have hr_sum : r = ∑ k : MaximalSpectrum R,
        r * e.symm (Pi.single k (1 : StalkCompletion R k)) := by
      rw [← Finset.mul_sum, IdempotentCompAux.sum_idempotent, mul_one]
    rw [hr_sum]
    refine Ideal.sum_mem _ fun k _ ↦ ?_
    by_cases hk : k = m
    · subst hk
      rw [hru]
      exact p.asIdeal.zero_mem
    · have huk : e.symm (Pi.single k (1 : StalkCompletion R k)) ∈ p.asIdeal := by
        have hmul : e.symm (Pi.single k (1 : StalkCompletion R k)) *
            e.symm (Pi.single m (1 : StalkCompletion R m)) = 0 :=
          IdempotentCompAux.liftScalar_mul_idempotent_of_ne (Ne.symm hk) 1
        exact (p.isPrime.mem_or_mem (hmul ▸ p.asIdeal.zero_mem)).resolve_right hm
      exact p.asIdeal.mul_mem_left r huk
  let q₀ : Ideal (StalkCompletion R m) := p.asIdeal.map (algebraMap R (StalkCompletion R m))
  have hq₀_comap : q₀.comap (algebraMap R (StalkCompletion R m)) = p.asIdeal := by
    rw [Ideal.comap_map_of_surjective _ hsurj]
    exact sup_eq_left.mpr hker
  have hq₀_prime : q₀.IsPrime := Ideal.map_isPrime_of_surjective hsurj hker
  let q : PrimeSpectrum (StalkCompletion R m) := ⟨q₀, hq₀_prime⟩
  have hArtNm : IsArtinian (StalkCompletion R m) (idempotentSubmodule e m N) :=
    IdempotentCompAux.isArtinian_component
  have hlocal := IsLocalRing.zeroLocus_annihilator_torsionBySet_eq
    (I.map (algebraMap R (StalkCompletion R m))) (idempotentSubmodule e m N)
  have hlocal_mem := Set.ext_iff.mp hlocal q
  simp only [Set.mem_inter_iff, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe] at hlocal_mem
  have hT_ann :
      Module.annihilator (StalkCompletion R m)
          (idempotentSubmodule e m (Submodule.torsionBySet R N I)) =
        Module.annihilator (StalkCompletion R m)
          (Submodule.torsionBySet (StalkCompletion R m) (idempotentSubmodule e m N)
            (I.map (algebraMap R (StalkCompletion R m)))) :=
    (IdempotentCompAux.torsionBySetEquiv I N).annihilator_eq
  rw [IdempotentCompAux.annihilator_le_iff_of_prime p m q hq₀_comap
      (Submodule.torsionBySet R N I),
    hT_ann, hlocal_mem, Ideal.map_le_iff_le_comap, hq₀_comap,
    IdempotentCompAux.annihilator_le_iff_of_prime p m q hq₀_comap N]

end LocalAndSemilocalCosupport

/-! ### 3. Concrete Witnesses and Sharpness Counterexamples -/

section Witnesses

namespace PowerSeries

open scoped _root_.PowerSeries

/-- Positive adic Nakayama witness on `PowerSeries ℚ`: any `(X)`-adically separated
`PowerSeries ℚ`-module `M` whose quotient `M ⧸ (maximalIdeal (PowerSeries ℚ) • ⊤)` is finitely
generated over `PowerSeries ℚ` is finitely generated over `PowerSeries ℚ`. -/
theorem finite_of_quotient_maximalIdeal_smul_top (M : Type*) [AddCommGroup M]
    [Module (PowerSeries ℚ) M] [IsHausdorff (maximalIdeal (PowerSeries ℚ)) M]
    [Module.Finite (PowerSeries ℚ)
      (M ⧸ (maximalIdeal (PowerSeries ℚ) • (⊤ : Submodule (PowerSeries ℚ) M)))] :
    Module.Finite (PowerSeries ℚ) M :=
  Module.finite_of_finite_quotient_smul_top_of_isAdicComplete
    (maximalIdeal (PowerSeries ℚ)) M

/-- Sharpness witness for `[IsHausdorff I M]` in the adic Nakayama lemma: over the complete
Noetherian local ring `R = PowerSeries ℚ` with `I = maximalIdeal R`, the fraction field
`M = FractionRing (PowerSeries ℚ)` is nontrivial and satisfies
`Module.Finite R (M ⧸ (I • ⊤))` (in fact `I • ⊤ = ⊤`), yet `M` is neither `I`-adically separated
nor finitely generated over `R`. -/
theorem not_isHausdorff_and_not_finite_fractionRing :
    let R := PowerSeries ℚ
    let I := maximalIdeal R
    let M := FractionRing R
    Nontrivial M ∧
      IsAdicComplete I R ∧
      Module.Finite R (M ⧸ (I • (⊤ : Submodule R M))) ∧
      ¬ IsHausdorff I M ∧
      ¬ Module.Finite R M := by
  let R := PowerSeries ℚ
  let I := maximalIdeal R
  let M := FractionRing R
  have hX_mem : (PowerSeries.X : R) ∈ I := by
    change (PowerSeries.X : R) ∈ maximalIdeal R
    rw [TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff, Ideal.mem_comap,
      maximalIdeal_eq_bot, Ideal.mem_bot, PowerSeries.constantCoeff_X]
  have hX_unit : IsUnit (algebraMap R M (PowerSeries.X : R)) :=
    IsLocalization.map_units M ⟨PowerSeries.X, mem_nonZeroDivisors_of_ne_zero PowerSeries.X_ne_zero⟩
  have hsmul : I • (⊤ : Submodule R M) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro m
    obtain ⟨u, hu⟩ := hX_unit
    have hm : (PowerSeries.X : R) • (((u⁻¹ : Mˣ) : M) * m) = m := by
      rw [Algebra.smul_def, ← hu, ← mul_assoc, Units.mul_inv, one_mul]
    rw [← hm]
    exact Submodule.smul_mem_smul hX_mem Submodule.mem_top
  have hsub : Subsingleton (M ⧸ (I • (⊤ : Submodule R M))) :=
    Submodule.Quotient.subsingleton_iff.mpr hsmul
  have hfinQ : Module.Finite R (M ⧸ (I • (⊤ : Submodule R M))) := inferInstance
  have hpow_top : ∀ n : ℕ, I ^ n • (⊤ : Submodule R M) = ⊤ := fun n ↦ by
    induction n with
    | zero => rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
    | succ n ih => rw [pow_succ', Submodule.mul_smul, ih, hsmul]
  have hnot_haus : ¬ IsHausdorff I M := fun h ↦ by
    have h0 : (1 : M) = 0 := h.haus 1 fun n ↦ by
      rw [SModEq.zero, hpow_top n]
      exact Submodule.mem_top
    exact one_ne_zero h0
  have hnot_fin : ¬ Module.Finite R M := fun hfin ↦ by
    have hle : I ≤ Ring.jacobson R := by
      rw [← Ideal.jacobson_bot]
      exact IsLocalRing.maximalIdeal_le_jacobson ⊥
    have hbot : (⊤ : Submodule R M) = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson I ⊤ Module.Finite.fg_top (by rw [hsmul]) hle
    have hsubM : Subsingleton M := subsingleton_iff_forall_eq 0 |>.mpr fun m ↦
      (Submodule.mem_bot R).mp (hbot ▸ Submodule.mem_top)
    exact false_of_nontrivial_of_subsingleton M
  exact ⟨inferInstance, inferInstance, hfinQ, hnot_haus, hnot_fin⟩

/-- Complete local torsion cosupport witness on `PowerSeries ℚ`: for an injective hull
`ι : ResidueField (PowerSeries ℚ) →ₗ[PowerSeries ℚ] E`, `E` is Artinian (and not finitely
generated), and the Zariski zero locus of `Module.annihilator (PowerSeries ℚ) (E[𝔪])` equals
`PrimeSpectrum.zeroLocus 𝔪 ∩ PrimeSpectrum.zeroLocus (Module.annihilator (PowerSeries ℚ) E)`. -/
theorem zeroLocus_annihilator_torsionBySet_injectiveEnvelope_rat :
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module (PowerSeries ℚ) E)
      (ι : ResidueField (PowerSeries ℚ) →ₗ[PowerSeries ℚ] E),
      TauCeti.IsInjectiveEnvelope ι ∧
      IsArtinian (PowerSeries ℚ) E ∧
      ¬ Module.Finite (PowerSeries ℚ) E ∧
      PrimeSpectrum.zeroLocus
          (Module.annihilator (PowerSeries ℚ)
            (Submodule.torsionBySet (PowerSeries ℚ) E
              (maximalIdeal (PowerSeries ℚ))) : Set (PowerSeries ℚ)) =
        PrimeSpectrum.zeroLocus (maximalIdeal (PowerSeries ℚ) : Set (PowerSeries ℚ)) ∩
          PrimeSpectrum.zeroLocus (Module.annihilator (PowerSeries ℚ) E : Set (PowerSeries ℚ)) := by
  obtain ⟨_, _, _, _, E, _, _, ι, hι, hArt, hnotFin⟩ :=
    TauCeti.exists_isInjectiveEnvelope_powerSeries_rat_isArtinian_and_not_finite
  exact ⟨E, _, _, ι, hι, hArt, hnotFin,
    IsLocalRing.zeroLocus_annihilator_torsionBySet_eq (maximalIdeal (PowerSeries ℚ)) E⟩

end PowerSeries

namespace AdicCompletion

/-- Sharpness witness for `[IsPrecomplete I R]` in the adic Nakayama lemma: over `R = ℤ` and
`I = Ideal.span {(2 : ℤ)}`, the completion `M = AdicCompletion I ℤ` is `I`-adically separated
and `M ⧸ (I • ⊤)` is finitely generated over `ℤ`, yet `M` is not finitely generated over `ℤ`
(and hence `ℤ` is not `(2)`-adically precomplete). -/
theorem not_finite_and_not_isPrecomplete_int_span_two :
    let I : Ideal ℤ := Ideal.span {(2 : ℤ)}
    let M := AdicCompletion I ℤ
    Nontrivial M ∧
      IsHausdorff I M ∧
      Module.Finite ℤ (M ⧸ (I • (⊤ : Submodule ℤ M))) ∧
      ¬ Module.Finite ℤ M ∧
      ¬ IsPrecomplete I ℤ := by
  let I : Ideal ℤ := Ideal.span {(2 : ℤ)}
  let M := AdicCompletion I ℤ
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnt : Nontrivial M := AdicCompletion.nontrivial_int_span_two
  have hhaus : IsHausdorff I M := inferInstance
  have hI_fg : I.FG := Submodule.fg_span_singleton (2 : ℤ)
  have hfinQ : Module.Finite ℤ (M ⧸ (I • (⊤ : Submodule ℤ M))) := by
    have e : (M ⧸ (I ^ 1 • (⊤ : Submodule ℤ M))) ≃ₗ[ℤ]
        (ℤ ⧸ (I ^ 1 • (⊤ : Submodule ℤ ℤ))) :=
      AdicCompletion.quotientPowSMulTopLinearEquiv hI_fg ℤ 1
    have hfin1 : Module.Finite ℤ (ℤ ⧸ (I ^ 1 • (⊤ : Submodule ℤ ℤ))) :=
      Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
    have hfin2 : Module.Finite ℤ (M ⧸ (I ^ 1 • (⊤ : Submodule ℤ M))) :=
      Module.Finite.equiv e.symm
    exact Module.Finite.equiv (Submodule.quotEquivOfEq (I ^ 1 • (⊤ : Submodule ℤ M))
      (I • (⊤ : Submodule ℤ M)) (by rw [pow_one]))
  have hnot_fin : ¬ Module.Finite ℤ M := fun hfin ↦ by
    have hI_max : I.IsMaximal :=
      (Nat.prime_iff_prime_int.mp Nat.prime_two).isMaximal_span_singleton
    have hloc : IsLocalRing (AdicCompletion I ℤ) :=
      AdicCompletion.instIsLocalRingIntSpanNatPrime 2
    have hmax_map : (I.map (algebraMap ℤ (AdicCompletion I ℤ))).IsMaximal :=
      AdicCompletion.isMaximal_map_of_le I I le_rfl hI_fg
    have hmax_eq : maximalIdeal (AdicCompletion I ℤ) =
        I.map (algebraMap ℤ (AdicCompletion I ℤ)) :=
      (IsLocalRing.eq_maximalIdeal hmax_map).symm
    have h3_not_mem : (3 : AdicCompletion I ℤ) ∉ maximalIdeal (AdicCompletion I ℤ) := by
      rw [hmax_eq]
      intro hmem
      have h3_eq : (3 : AdicCompletion I ℤ) = algebraMap ℤ (AdicCompletion I ℤ) 3 := by simp
      rw [h3_eq] at hmem
      have hle : I.map (algebraMap ℤ (AdicCompletion I ℤ)) ≤
          RingHom.ker (AdicCompletion.evalOneₐ I).toRingHom := by
        rw [Ideal.map_le_iff_le_comap]
        intro x hx
        rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        have heval := RingHom.congr_fun (AdicCompletion.evalOneₐ_comp_algebraMap_eq_mk I) x
        rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at heval
        rw [heval, Ideal.Quotient.eq_zero_iff_mem]
        exact hx
      have h3_ker := hle hmem
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h3_ker
      have heval3 := RingHom.congr_fun (AdicCompletion.evalOneₐ_comp_algebraMap_eq_mk I) 3
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at heval3
      rw [heval3, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h3_ker
      omega
    have h3_unit : IsUnit (3 : AdicCompletion I ℤ) :=
      (IsLocalRing.notMem_maximalIdeal).mp h3_not_mem
    have hsmul3 : Ideal.span {(3 : ℤ)} • (⊤ : Submodule ℤ (AdicCompletion I ℤ)) = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro m
      obtain ⟨u, hu⟩ := h3_unit
      have hm : (3 : ℤ) • (((u⁻¹ : (AdicCompletion I ℤ)ˣ) : AdicCompletion I ℤ) * m) = m := by
        rw [zsmul_eq_mul, Int.cast_ofNat, ← mul_assoc, ← hu, Units.mul_inv, one_mul]
      rw [← hm]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self (3 : ℤ)) Submodule.mem_top
    obtain ⟨r, hr1, hrM⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
      (Ideal.span {(3 : ℤ)}) ⊤ hfin.fg_top (by rw [hsmul3])
    have hr_zero : r = 0 := by
      let n := r.natAbs + 1
      have hval : (r • (1 : AdicCompletion I ℤ)).val n = 0 := by
        rw [hrM 1 Submodule.mem_top]
        rfl
      have hof : (r • (1 : AdicCompletion I ℤ)) = AdicCompletion.of I ℤ r := by
        rw [← Algebra.algebraMap_eq_smul_one, AdicCompletion.algebraMap_apply]
        rfl
      rw [hof, AdicCompletion.of_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hval
      have habs : |r| < (2 : ℤ) ^ n := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast (Nat.lt_pow_self (by decide : 1 < 2) (n := r.natAbs)).trans
          (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self r.natAbs))
      exact Int.eq_zero_of_abs_lt_dvd hval habs
    rw [hr_zero, zero_sub, Ideal.neg_mem_iff, Ideal.mem_span_singleton] at hr1
    omega
  have hnot_prec : ¬ IsPrecomplete I ℤ := fun hprec ↦
    hnot_fin (Module.finite_of_finite_quotient_smul_top_of_isPrecomplete I M)
  exact ⟨hnt, hhaus, hfinQ, hnot_fin, hnot_prec⟩

end AdicCompletion

namespace ZMod

/-- Complete semilocal non-local torsion cosupport witness on `ZMod 6`: `ZMod 6` is a nontrivial
complete Noetherian semilocal ring that is not local, and for `I = Ideal.span {(2 : ZMod 6)}` and
`N = ZMod 6`, the Zariski zero locus of `Module.annihilator (ZMod 6) (N[I])` equals
`PrimeSpectrum.zeroLocus (I : Set (ZMod 6)) ∩`
`PrimeSpectrum.zeroLocus (Module.annihilator (ZMod 6) (ZMod 6) : Set (ZMod 6))`
and is nonempty. -/
theorem zeroLocus_annihilator_torsionBySet_six :
    let I : Ideal (ZMod 6) := Ideal.span {(2 : ZMod 6)}
    PaperLib.IsSemilocalRing (ZMod 6) ∧
      ¬ IsLocalRing (ZMod 6) ∧
      IsAdicComplete (Ring.jacobson (ZMod 6)) (ZMod 6) ∧
      PrimeSpectrum.zeroLocus
          (Module.annihilator (ZMod 6)
            (Submodule.torsionBySet (ZMod 6) (ZMod 6) I) : Set (ZMod 6)) =
        PrimeSpectrum.zeroLocus (I : Set (ZMod 6)) ∩
          PrimeSpectrum.zeroLocus
            (Module.annihilator (ZMod 6) (ZMod 6) : Set (ZMod 6)) ∧
      (PrimeSpectrum.zeroLocus
          (Module.annihilator (ZMod 6)
            (Submodule.torsionBySet (ZMod 6) (ZMod 6) I) : Set (ZMod 6))).Nonempty := by
  let I : Ideal (ZMod 6) := Ideal.span {(2 : ZMod 6)}
  have hjac : Ring.jacobson (ZMod 6) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Ideal.mem_bot]
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp (Ring.mem_jacobson_iff.mp hx (-x))
    have hy' : (1 + x * -x) * y = 1 := by simpa [add_comm] using hy
    have hcube_all : ∀ z : ZMod 6, z ^ 3 = z := by decide
    have hcube : x ^ 3 = x := hcube_all x
    calc x = x * 1 := (mul_one x).symm
      _ = x * ((1 + x * -x) * y) := by rw [hy']
      _ = (x - x ^ 3) * y := by ring
      _ = 0 := by rw [hcube, sub_self, zero_mul]
  have hcomp : IsAdicComplete (Ring.jacobson (ZMod 6)) (ZMod 6) := by
    rw [hjac]
    exact IsAdicComplete.bot (R := ZMod 6) (M := ZMod 6)
  have heq :
      PrimeSpectrum.zeroLocus
          (Module.annihilator (ZMod 6)
            (Submodule.torsionBySet (ZMod 6) (ZMod 6) I) : Set (ZMod 6)) =
        PrimeSpectrum.zeroLocus (I : Set (ZMod 6)) ∩
          PrimeSpectrum.zeroLocus
            (Module.annihilator (ZMod 6) (ZMod 6) : Set (ZMod 6)) :=
    Ideal.zeroLocus_annihilator_torsionBySet_eq_of_isSemilocalRing I (ZMod 6)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let φ : ZMod 6 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)
  let p₂ : PrimeSpectrum (ZMod 6) := ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩
  have hne :
      (PrimeSpectrum.zeroLocus
          (Module.annihilator (ZMod 6)
            (Submodule.torsionBySet (ZMod 6) (ZMod 6) I) : Set (ZMod 6))).Nonempty := by
    rw [heq]
    refine ⟨p₂, ?_, ?_⟩
    · rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Ideal.span_le,
        Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
      simp [φ]
      rfl
    · rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
      intro r hr
      have hr1 : r = 0 := by simpa using Module.mem_annihilator.mp hr 1
      subst hr1
      exact p₂.asIdeal.zero_mem
  exact ⟨PaperLib.isSemilocalRing_zmod_six, PaperLib.isSemilocalRing_and_not_isLocalRing_zmod_six.2,
    hcomp, heq, hne⟩

end ZMod

namespace Int

/-- Sharpness counterexample showing semilocality cannot be dropped from the torsion cosupport
formula: over `ℤ` (Noetherian and `Ring.jacobson ℤ`-adically complete since `Ring.jacobson ℤ = ⊥`,
yet not semilocal), the Prüfer `2`-group `P` is an Artinian `ℤ`-module (`IsArtinian ℤ P`),
yet for `I = Ideal.span {(3 : ℤ)}`, `P[I] = ⊥` has Zariski zero locus `∅` whereas
`V(I) ∩ V(Ann_ℤ(P))` is nonempty (containing `Ideal.span {(3 : ℤ)}`). -/
theorem zeroLocus_annihilator_torsionBySet_pruferTwo_ne :
    let P := (Ideal.span {(2 : ℤ)}).primaryComponent
      (ℚ ⧸ LinearMap.range (Algebra.linearMap ℤ ℚ))
    let I : Ideal ℤ := Ideal.span {(3 : ℤ)}
    IsArtinian ℤ P ∧
      PrimeSpectrum.zeroLocus (Module.annihilator ℤ (Submodule.torsionBySet ℤ P I) : Set ℤ) ≠
        PrimeSpectrum.zeroLocus (I : Set ℤ) ∩
          PrimeSpectrum.zeroLocus (Module.annihilator ℤ P : Set ℤ) := by
  let P := (Ideal.span {(2 : ℤ)}).primaryComponent
    (ℚ ⧸ LinearMap.range (Algebra.linearMap ℤ ℚ))
  let I : Ideal ℤ := Ideal.span {(3 : ℤ)}
  have hArt : IsArtinian ℤ P := Module.isArtinian_pruferTwo
  have htor : Submodule.torsionBySet ℤ P I = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx3 : (3 : ℤ) • x = 0 :=
      (Submodule.mem_torsionBySet_iff _ _).mp hx ⟨3, Ideal.mem_span_singleton_self (3 : ℤ)⟩
    have hx2_mem : (x : ℚ ⧸ LinearMap.range (Algebra.linearMap ℤ ℚ)) ∈
        Ideal.primaryComponent (ℚ ⧸ LinearMap.range (Algebra.linearMap ℤ ℚ))
          (Ideal.span (({2} : Finset ℤ) : Set ℤ)) := by
      simp
    obtain ⟨n, hn⟩ := (Ideal.mem_primaryComponent_span_iff {(2 : ℤ)}).mp hx2_mem 2 (by simp)
    have hx2 : ((2 : ℤ) ^ n) • x = 0 := Subtype.ext hn
    have hcop23 : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
    obtain ⟨u, v, huv⟩ := hcop23.pow_left (m := n)
    calc x = (1 : ℤ) • x := (one_smul ℤ x).symm
      _ = (u * (2 : ℤ) ^ n + v * 3) • x := by rw [huv]
      _ = u • (((2 : ℤ) ^ n) • x) + v • ((3 : ℤ) • x) := by
        rw [add_smul, mul_smul, mul_smul]
      _ = 0 := by rw [hx2, hx3, smul_zero, smul_zero, add_zero]
  have hann_tor : Module.annihilator ℤ (Submodule.torsionBySet ℤ P I) = ⊤ := by
    rw [htor, eq_top_iff]
    intro r _
    rw [Module.mem_annihilator]
    intro x
    exact Subsingleton.elim _ 0
  have hann_P : Module.annihilator ℤ P = ⊥ := by
    rw [eq_bot_iff]
    intro k hk
    rw [Ideal.mem_bot]
    let n := k.natAbs + 1
    let q : ℚ ⧸ LinearMap.range (Algebra.linearMap ℤ ℚ) :=
      Submodule.Quotient.mk ((1 : ℚ) / (2 : ℚ) ^ n)
    have hq_mem : q ∈ P := by
      have hq' : q ∈ Ideal.primaryComponent (ℚ ⧸ LinearMap.range (Algebra.linearMap ℤ ℚ))
          (Ideal.span (({2} : Finset ℤ) : Set ℤ)) := by
        refine (Ideal.mem_primaryComponent_span_iff {(2 : ℤ)}).mpr fun g hg ↦ ?_
        rw [Finset.mem_singleton] at hg
        subst hg
        refine ⟨n, ?_⟩
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        refine ⟨1, ?_⟩
        have h2 : ((2 : ℚ) ^ n) ≠ 0 := by positivity
        simp [zsmul_eq_mul, h2]
      simpa [P] using hq'
    have hkq : k • q = 0 := congrArg Subtype.val (Module.mem_annihilator.mp hk ⟨q, hq_mem⟩)
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hkq
    obtain ⟨m, hm⟩ := hkq
    have h2 : ((2 : ℚ) ^ n) ≠ 0 := by positivity
    have hkq_eq : (k : ℚ) = (2 : ℚ) ^ n * (m : ℚ) := by
      have hm' : (m : ℚ) = (k : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ n) := by
        simpa [zsmul_eq_mul] using hm
      field_simp [h2] at hm' ⊢
      linarith
    have hdvd : (2 : ℤ) ^ n ∣ k := ⟨m, by exact_mod_cast hkq_eq⟩
    have habs : |k| < (2 : ℤ) ^ n := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast (Nat.lt_pow_self (by decide : 1 < 2) (n := k.natAbs)).trans
        (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self k.natAbs))
    exact Int.eq_zero_of_abs_lt_dvd hdvd habs
  have hne : PrimeSpectrum.zeroLocus
      (Module.annihilator ℤ (Submodule.torsionBySet ℤ P I) : Set ℤ) ≠
      PrimeSpectrum.zeroLocus (I : Set ℤ) ∩
        PrimeSpectrum.zeroLocus (Module.annihilator ℤ P : Set ℤ) := by
    intro heq
    have hp3 : (Ideal.span {(3 : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by decide : (3 : ℤ) ≠ 0)).mpr Int.prime_three
    let p₃ : PrimeSpectrum ℤ := ⟨Ideal.span {(3 : ℤ)}, hp3⟩
    have hp₃_rhs : p₃ ∈ PrimeSpectrum.zeroLocus (I : Set ℤ) ∩
        PrimeSpectrum.zeroLocus (Module.annihilator ℤ P : Set ℤ) := by
      refine ⟨?_, ?_⟩
      · rw [PrimeSpectrum.mem_zeroLocus]
      · rw [hann_P, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
        exact bot_le
    rw [← heq, hann_tor, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe,
      top_le_iff] at hp₃_rhs
    exact hp3.ne_top hp₃_rhs
  exact ⟨hArt, hne⟩

end Int

end Witnesses
