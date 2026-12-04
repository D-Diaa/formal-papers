/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.CohenRing
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs

import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.Finiteness.NilpotentKer
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Limit
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.KrullDimension.LocalRing
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.KrullDimension.Regular
import TauCeti.RingTheory.PowerSeries.AdicComplete
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Power-Series Lifting and Cohen Noether Normalization in Dimension at Most Two

This module builds on `CohenRing` to prove Cohen Noether normalization for complete Noetherian
local domains of Krull dimension at most `2` across all characteristics (equicharacteristic `0`,
equicharacteristic `p`, and mixed characteristic `(0, p)`, with arbitrary possibly imperfect
residue fields):

* `powerSeriesLift`: continuous lifting `R⟦X⟧ →+* A` of a homomorphism `φ : R →+* A` sending `X`
  to any element `t ∈ maximalIdeal A` of a complete local ring `A`.
* `exists_cohen_normalization_dim_two`: every complete Noetherian local domain of Krull dimension
  `2` is finite over a complete regular local subring of Krull dimension `2` (`k⟦X⟧⟦Y⟧` in
  equicharacteristic, `(CohenRing k p)⟦X⟧` in mixed characteristic).
* `exists_cohen_normalization_dim_le_two`: the same result for Krull dimension `≤ 2`.

## References

* H. Matsumura, *Commutative Ring Theory*, Section 29 (Theorems 29.1–29.4).
* The Stacks Project, Section 10.160 (Tag 0323).
-/

public section

universe u v

namespace AlgebraicGeometry

open IsLocalRing Polynomial
open scoped PowerSeries

/-! ### Section 4: Power-series lifting and Cohen Noether normalization -/

section PowerSeriesLift

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [IsLocalRing A]
  [IsAdicComplete (maximalIdeal A) A]

omit [IsAdicComplete (maximalIdeal A) A] in
private theorem pow_mk_eq_zero_of_mem_maximalIdeal {t : A} (ht : t ∈ maximalIdeal A)
    {n k : ℕ} (hk : n ≤ k) :
    (Ideal.Quotient.mk (maximalIdeal A ^ n) t) ^ k = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_le_pow_right hk (Ideal.pow_mem_pow ht k)

omit [IsAdicComplete (maximalIdeal A) A] in
private theorem eval₂_trunc_coe_eq (φ : R →+* A) {t : A} (ht : t ∈ maximalIdeal A)
    (n : ℕ) (P : R[X]) :
    Polynomial.eval₂RingHom ((Ideal.Quotient.mk (maximalIdeal A ^ n)).comp φ)
        (Ideal.Quotient.mk (maximalIdeal A ^ n) t) (PowerSeries.trunc n (P : R⟦X⟧)) =
      Polynomial.eval₂RingHom ((Ideal.Quotient.mk (maximalIdeal A ^ n)).comp φ)
        (Ideal.Quotient.mk (maximalIdeal A ^ n) t) P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.coe_add, map_add, map_add, map_add, hp, hq]
  | monomial d r =>
    by_cases hd : d < n
    · have htr : PowerSeries.trunc n ((Polynomial.monomial d r : R[X]) : R⟦X⟧) =
          Polynomial.monomial d r := by
        ext k
        simp only [PowerSeries.coeff_trunc, Polynomial.coeff_coe, Polynomial.coeff_monomial,
          Finsupp.single_apply]
        split_ifs with hk hdk <;> first | rfl | omega
      rw [htr]
    · have htr : PowerSeries.trunc n ((Polynomial.monomial d r : R[X]) : R⟦X⟧) = 0 := by
        ext k
        simp only [PowerSeries.coeff_trunc, Polynomial.coeff_coe, Polynomial.coeff_monomial,
          Finsupp.single_apply, Polynomial.coeff_zero]
        split_ifs with hk hdk <;> first | rfl | omega
      rw [htr, map_zero, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
        pow_mk_eq_zero_of_mem_maximalIdeal ht (not_lt.mp hd), mul_zero]

private theorem trunc_mul_eq_trunc_mul_trunc (n : ℕ) (f g : R⟦X⟧) :
    PowerSeries.trunc n (f * g) =
      PowerSeries.trunc n (((PowerSeries.trunc n f * PowerSeries.trunc n g : R[X]) : R⟦X⟧)) := by
  ext k
  simp only [PowerSeries.coeff_trunc]
  split_ifs with hk
  · rw [PowerSeries.coeff_mul, Polynomial.coe_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hij
    have h1 : ij.1 < n := by omega
    have h2 : ij.2 < n := by omega
    simp [Polynomial.coeff_coe, PowerSeries.coeff_trunc, h1, h2]
  · rfl

omit [IsAdicComplete (maximalIdeal A) A] in
private noncomputable def powerSeriesEvalMod (φ : R →+* A) {t : A} (ht : t ∈ maximalIdeal A)
    (n : ℕ) : R⟦X⟧ →+* A ⧸ maximalIdeal A ^ n where
  toFun f := Polynomial.eval₂RingHom ((Ideal.Quotient.mk (maximalIdeal A ^ n)).comp φ)
    (Ideal.Quotient.mk (maximalIdeal A ^ n) t) (PowerSeries.trunc n f)
  map_one' := by
    have h1 : (1 : R⟦X⟧) = ((1 : R[X]) : R⟦X⟧) := Polynomial.coe_one.symm
    rw [h1, eval₂_trunc_coe_eq φ ht n 1, map_one]
  map_mul' f g := by
    rw [trunc_mul_eq_trunc_mul_trunc, eval₂_trunc_coe_eq φ ht n, map_mul]
  map_zero' := by rw [map_zero, map_zero]
  map_add' f g := by rw [map_add, map_add]

omit [IsAdicComplete (maximalIdeal A) A] in
private theorem powerSeriesEvalMod_compat (φ : R →+* A) {t : A} (ht : t ∈ maximalIdeal A)
    {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow (maximalIdeal A) hmn).comp (powerSeriesEvalMod φ ht n) =
      powerSeriesEvalMod φ ht m := by
  ext f
  simp only [RingHom.comp_apply, powerSeriesEvalMod, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk]
  have hcomp : ((Ideal.Quotient.factorPow (maximalIdeal A) hmn).comp
      ((Ideal.Quotient.mk (maximalIdeal A ^ n)).comp φ)) =
      (Ideal.Quotient.mk (maximalIdeal A ^ m)).comp φ := rfl
  have hfac : Ideal.Quotient.factorPow (maximalIdeal A) hmn
      (Ideal.Quotient.mk (maximalIdeal A ^ n) t) =
      Ideal.Quotient.mk (maximalIdeal A ^ m) t := rfl
  rw [Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂, hcomp, hfac,
    ← Polynomial.coe_eval₂RingHom, ← eval₂_trunc_coe_eq φ ht m (PowerSeries.trunc n f)]
  congr 1
  ext k
  simp only [PowerSeries.coeff_trunc, Polynomial.coeff_coe]
  split_ifs with h1 h2 <;> first | rfl | omega

/-- The continuous ring homomorphism `R⟦X⟧ →+* A` lifting `φ : R →+* A` and sending `X ↦ t`
for any topologically nilpotent element `t ∈ maximalIdeal A` of a complete local ring `A`. -/
noncomputable def powerSeriesLift (φ : R →+* A) {t : A} (ht : t ∈ maximalIdeal A) : R⟦X⟧ →+* A :=
  IsAdicComplete.liftRingHom (maximalIdeal A) (powerSeriesEvalMod φ ht)
    (powerSeriesEvalMod_compat φ ht)

private theorem mk_powerSeriesLift (φ : R →+* A) {t : A} (ht : t ∈ maximalIdeal A)
    (n : ℕ) (f : R⟦X⟧) :
    Ideal.Quotient.mk (maximalIdeal A ^ n) (powerSeriesLift φ ht f) =
      powerSeriesEvalMod φ ht n f :=
  IsAdicComplete.mk_liftRingHom (maximalIdeal A) (powerSeriesEvalMod φ ht)
    (powerSeriesEvalMod_compat φ ht) n f

@[simp]
theorem powerSeriesLift_C (φ : R →+* A) {t : A} (ht : t ∈ maximalIdeal A) (r : R) :
    powerSeriesLift φ ht (PowerSeries.C r) = φ r := by
  rw [← sub_eq_zero]
  refine IsHausdorff.haus' (I := maximalIdeal A) (x := powerSeriesLift φ ht (PowerSeries.C r) - φ r)
    fun n ↦ ?_
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq,
    mk_powerSeriesLift, ← Polynomial.coe_C]
  change Polynomial.eval₂RingHom ((Ideal.Quotient.mk (maximalIdeal A ^ n)).comp φ)
      (Ideal.Quotient.mk (maximalIdeal A ^ n) t)
      (PowerSeries.trunc n ((Polynomial.C r : R[X]) : R⟦X⟧)) = _
  rw [eval₂_trunc_coe_eq φ ht n, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  rfl

@[simp]
theorem powerSeriesLift_X (φ : R →+* A) {t : A} (ht : t ∈ maximalIdeal A) :
    powerSeriesLift φ ht PowerSeries.X = t := by
  rw [← sub_eq_zero]
  refine IsHausdorff.haus' (I := maximalIdeal A) (x := powerSeriesLift φ ht PowerSeries.X - t)
    fun n ↦ ?_
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq,
    mk_powerSeriesLift, ← Polynomial.coe_X]
  change Polynomial.eval₂RingHom ((Ideal.Quotient.mk (maximalIdeal A ^ n)).comp φ)
      (Ideal.Quotient.mk (maximalIdeal A ^ n) t)
      (PowerSeries.trunc n ((Polynomial.X : R[X]) : R⟦X⟧)) = _
  rw [eval₂_trunc_coe_eq φ ht n, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

theorem powerSeriesLift_comp_C (φ : R →+* A) {t : A} (ht : t ∈ maximalIdeal A) :
    (powerSeriesLift φ ht).comp PowerSeries.C = φ :=
  RingHom.ext (powerSeriesLift_C φ ht)

theorem residue_powerSeriesLift (φ : R →+* A) {t : A} (ht : t ∈ maximalIdeal A) (f : R⟦X⟧) :
    residue A (powerSeriesLift φ ht f) = residue A (φ (PowerSeries.constantCoeff f)) := by
  let q1 : A ⧸ maximalIdeal A ^ 1 →+* ResidueField A :=
    Ideal.Quotient.lift (maximalIdeal A ^ 1) (residue A) (by
      rw [pow_one]; intro a ha; exact (residue_eq_zero_iff a).mpr ha)
  change q1 (Ideal.Quotient.mk (maximalIdeal A ^ 1) (powerSeriesLift φ ht f)) = _
  rw [mk_powerSeriesLift]
  have htr : PowerSeries.trunc 1 f = Polynomial.C (PowerSeries.constantCoeff f) := by
    ext k
    simp only [PowerSeries.coeff_trunc, Polynomial.coeff_C]
    cases k with
    | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
    | succ k => simp
  change q1 (Polynomial.eval₂RingHom ((Ideal.Quotient.mk (maximalIdeal A ^ 1)).comp φ)
      (Ideal.Quotient.mk (maximalIdeal A ^ 1) t) (PowerSeries.trunc 1 f)) = _
  rw [htr, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  rfl

theorem isLocalHom_powerSeriesLift (φ : R →+* A) [IsLocalHom φ]
    {t : A} (ht : t ∈ maximalIdeal A) : IsLocalHom (powerSeriesLift φ ht) := by
  refine ⟨fun f hf ↦ ?_⟩
  rw [PowerSeries.isUnit_iff_constantCoeff]
  apply isUnit_of_map_unit φ
  rw [← residue_ne_zero_iff_isUnit, ← residue_powerSeriesLift φ ht f]
  exact (residue_ne_zero_iff_isUnit _).mpr hf

end PowerSeriesLift

section CohenNormalization

/-- Complete Nakayama finiteness: if `φ : R →+* A` is a local homomorphism from a complete local
ring `R` to a Hausdorff Noetherian local ring `A` such that `R → ResidueField A` is surjective and
`𝔪_A^N ⊆ 𝔪_R · A`, then `A` is a finite `R`-module. -/
private theorem module_finite_of_surjective_residue_of_pow_le {R A : Type u}
    [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    [CommRing A] [IsNoetherianRing A] [IsLocalRing A] [IsHausdorff (maximalIdeal A) A]
    (φ : R →+* A) [IsLocalHom φ] (hsurj : Function.Surjective ((residue A).comp φ))
    {N : ℕ} (hpow : maximalIdeal A ^ N ≤ (maximalIdeal R).map φ) :
    let _ : Algebra R A := φ.toAlgebra
    Module.Finite R A := by
  let _ : Algebra R A := φ.toAlgebra
  let I : Ideal R := maximalIdeal R
  let J : Ideal A := I.map φ
  have hJ_le : J ≤ maximalIdeal A := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact (IsLocalRing.mem_maximalIdeal r).mp hr (isUnit_of_map_unit φ r hu)
  have hfin_res : Module.Finite R (ResidueField A) :=
    Module.Finite.of_surjective (Algebra.linearMap R (ResidueField A)) hsurj
  have hfin_quot : Module.Finite R (A ⧸ J) := by
    let π : A ⧸ J →ₐ[R] ResidueField A :=
      Ideal.Quotient.liftₐ J (IsScalarTower.toAlgHom R A (ResidueField A)) fun a ha ↦ by
        exact (residue_eq_zero_iff a).mpr (hJ_le ha)
    have hπ_surj : Function.Surjective π := fun y ↦ by
      obtain ⟨a, rfl⟩ := residue_surjective y
      exact ⟨Ideal.Quotient.mk J a, rfl⟩
    have hπ_nil : RingHom.ker π.toRingHom ≤ nilradical (A ⧸ J) := by
      intro x hx
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      have ha : a ∈ maximalIdeal A := (residue_eq_zero_iff a).mp hx
      refine ⟨N, ?_⟩
      change (Ideal.Quotient.mk J a) ^ N ∈ (⊥ : Ideal (A ⧸ J))
      rw [Ideal.mem_bot, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact hpow (Ideal.pow_mem_pow ha N)
    exact Module.finite_of_surjective_of_ker_le_nilradical π hπ_surj hπ_nil
      (IsNoetherian.noetherian _)
  obtain ⟨m, y, hy⟩ := Module.Finite.exists_fin (R := R) (M := A ⧸ J)
  choose lift hlift using fun i : Fin m ↦ Ideal.Quotient.mk_surjective (y i)
  let g : (Fin m → R) →ₗ[R] A :=
    { toFun := fun c ↦ ∑ i, c i • lift i
      map_add' := fun c d ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by simp [mul_smul, Finset.smul_sum] }
  have hHaus : IsHausdorff I A := by
    refine ⟨fun a ha ↦ ?_⟩
    refine IsHausdorff.haus' (I := maximalIdeal A) (x := a) fun n ↦ ?_
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
    have han := SModEq.sub_mem.mp (ha n)
    rw [sub_zero] at han
    have hle : ((I ^ n • (⊤ : Submodule R A) : Submodule R A) : Set A) ⊆
        ((maximalIdeal A ^ n : Ideal A) : Set A) := by
      intro x hx
      refine Submodule.smul_induction_on hx (fun r hr b _ ↦ ?_) (fun _ _ hx₁ hx₂ ↦ add_mem hx₁ hx₂)
      rw [Algebra.smul_def]
      refine Ideal.mul_mem_right b _ ?_
      have hrJ : φ r ∈ J ^ n := by
        rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem φ hr
      have hJn : ∀ k : ℕ, J ^ k ≤ maximalIdeal A ^ k := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, pow_succ]
          exact Ideal.mul_le.mpr fun a ha b hb ↦ Ideal.mul_mem_mul (ih ha) (hJ_le hb)
      exact hJn n hrJ
    exact hle han
  have hPre : IsPrecomplete I (Fin m → R) := IsPrecomplete.of_finite I (Fin m → R)
  have hmkQ : Function.Surjective ((I • (⊤ : Submodule R A)).mkQ.comp g) := by
    intro z
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    have hmem : Ideal.Quotient.mk J a ∈ Submodule.span R (Set.range y) := by
      rw [hy]; exact Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    refine ⟨c, ?_⟩
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    have hdiff : Ideal.Quotient.mk J (g c - a) = 0 := by
      rw [map_sub, sub_eq_zero]
      calc Ideal.Quotient.mk J (g c) = ∑ i, c i • Ideal.Quotient.mk J (lift i) := by
            simp [g, Algebra.smul_def]
        _ = ∑ i, c i • y i := by simp [hlift]
        _ = Ideal.Quotient.mk J a := hc
    rw [Ideal.Quotient.eq_zero_iff_mem] at hdiff
    have hJeq : (J : Set A) ⊆ ((I • (⊤ : Submodule R A) : Submodule R A) : Set A) := by
      intro x hx
      refine Submodule.span_induction (fun b hb ↦ ?_) (zero_mem _)
        (fun _ _ _ _ h1 h2 ↦ add_mem h1 h2) (fun b _ _ h ↦ ?_) hx
      · rcases hb with ⟨r, hr, rfl⟩
        have : φ r = r • (1 : A) := by rw [Algebra.smul_def, mul_one]; rfl
        rw [this]; exact Submodule.smul_mem_smul hr Submodule.mem_top
      · refine Submodule.smul_induction_on h (fun r hr a' _ ↦ ?_)
          (fun _ _ h1 h2 ↦ by rw [smul_add]; exact add_mem h1 h2)
        have : b • (r • a') = r • (b * a') := by simp [Algebra.smul_def]; ring
        rw [this]; exact Submodule.smul_mem_smul hr Submodule.mem_top
    exact hJeq hdiff
  exact Module.Finite.of_surjective g (surjective_of_mkQ_comp_surjective (I := I) hmkQ)

/-- Injectivity of a finite local homomorphism between domains of the same finite Krull
dimension. -/
private theorem injective_of_finite_of_ringKrullDim_eq {R A : Type u} [CommRing R] [IsDomain R]
    [CommRing A] [IsDomain A] (φ : R →+* A) (d : ℕ)
    (hfin : let _ : Algebra R A := φ.toAlgebra; Module.Finite R A)
    (hR : ringKrullDim R = d) (hA : ringKrullDim A = d) :
    Function.Injective φ := by
  let _ : Algebra R A := φ.toAlgebra
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra hne
  have hlt : (⊥ : Ideal R) < RingHom.ker φ := bot_lt_iff_ne_bot.mpr hne
  have hprime : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  let _ : Algebra (R ⧸ RingHom.ker φ) A := (RingHom.kerLift φ).toAlgebra
  have hfaith : FaithfulSMul (R ⧸ RingHom.ker φ) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.kerLift_injective φ)
  have hint : Algebra.IsIntegral (R ⧸ RingHom.ker φ) A := by
    have : IsScalarTower R (R ⧸ RingHom.ker φ) A :=
      IsScalarTower.of_algebraMap_eq fun r ↦ rfl
    have : Module.Finite (R ⧸ RingHom.ker φ) A := Module.Finite.of_restrictScalars_finite R _ A
    infer_instance
  have hdimQ : ringKrullDim (R ⧸ RingHom.ker φ) = d := by
    rw [← TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := R ⧸ RingHom.ker φ) (S := A),
      hA]
  have hstep := TauCeti.ringKrullDim_quotient_add_one_le_of_lt hlt
  have hbot : ringKrullDim (R ⧸ (⊥ : Ideal R)) = d := by
    rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R), hR]
  rw [hdimQ, hbot] at hstep
  have : ((d + 1 : ℕ) : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := by simpa using hstep
  have : d + 1 ≤ d := by exact_mod_cast this
  omega

/-- Every nonzero element `x ∈ maximalIdeal A` of a 2-dimensional Noetherian local domain `A`
extends to a system of parameters `(x, y)` with `maximalIdeal A ^ N ≤ Ideal.span {x, y}`. -/
private theorem exists_second_param_dim_two {A : Type u} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsLocalRing A] (hdim : ringKrullDim A = 2)
    {x : A} (hx : x ∈ maximalIdeal A) (hx0 : x ≠ 0) :
    ∃ y ∈ maximalIdeal A, ∃ N : ℕ, maximalIdeal A ^ N ≤ Ideal.span {x, y} := by
  classical
  let B := A ⧸ Ideal.span {x}
  let q : A →+* B := Ideal.Quotient.mk (Ideal.span {x})
  have hspan_ne : Ideal.span {x} ≠ ⊤ :=
    ne_top_of_le_ne_top Ideal.IsPrime.ne_top' ((Ideal.span_singleton_le_iff_mem _).mpr hx)
  let _ : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr hspan_ne
  let _ : IsLocalRing B := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  have hdimB : ringKrullDim B = 1 :=
    TauCeti.ringKrullDim_quotient_span_singleton_eq_one hdim hx (mem_nonZeroDivisors_of_ne_zero hx0)
  have hfin : (minimalPrimes B).Finite := minimalPrimes.finite_of_isNoetherianRing B
  let S : Finset (Ideal B) := hfin.toFinset
  have hnotle : ∀ 𝔭 ∈ S, ¬ maximalIdeal B ≤ 𝔭 := by
    intro 𝔭 h𝔭 hle
    have hmem : 𝔭 ∈ minimalPrimes B := hfin.mem_toFinset.mp h𝔭
    have heq : 𝔭 = maximalIdeal B :=
      le_antisymm (IsLocalRing.le_maximalIdeal hmem.1.1.ne_top) hle
    subst heq
    have hle0 : ringKrullDim B ≤ 0 := by
      refine iSup_le fun l ↦ ?_
      by_contra hl
      have hlen : 1 ≤ l.length := by
        cases hl' : l.length with
        | zero => exfalso; exact hl (by simp [hl'])
        | succ _ => omega
      have h01 : l 0 < l ⟨1, by omega⟩ :=
        l.strictMono (show (0 : Fin (l.length + 1)) < ⟨1, by omega⟩ from Nat.zero_lt_one)
      have hmax : (l ⟨1, by omega⟩).asIdeal ≤ maximalIdeal B :=
        IsLocalRing.le_maximalIdeal (l ⟨1, by omega⟩).isPrime.ne_top
      have hlt : (l 0).asIdeal < maximalIdeal B := lt_of_lt_of_le h01 hmax
      exact hlt.not_ge (hmem.2 ⟨(l 0).isPrime, bot_le⟩ hlt.le)
    rw [hdimB] at hle0
    exact absurd hle0 (by decide)
  have hnsub : ¬ ((maximalIdeal B : Set B) ⊆ ⋃ 𝔭 ∈ (S : Set (Ideal B)), (𝔭 : Set B)) := by
    rw [Ideal.subset_union_prime (a := ⊤) (b := ⊤) fun 𝔭 h𝔭 _ _ ↦
      (hfin.mem_toFinset.mp h𝔭).1.1]
    push Not
    exact hnotle
  rw [Set.not_subset] at hnsub
  obtain ⟨ybar, hybar_max, hybar_not⟩ := hnsub
  obtain ⟨y, hyq⟩ := Ideal.Quotient.mk_surjective ybar
  have hy_max : y ∈ maximalIdeal A := by
    by_contra hnu
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hnu
    have hunit : IsUnit ybar := hyq ▸ hnu.map q
    exact (IsLocalRing.mem_maximalIdeal ybar).mp hybar_max hunit
  have hrad : maximalIdeal A ≤ (Ideal.span {x, y}).radical := by
    rw [Ideal.radical_eq_sInf, le_sInf_iff]
    rintro 𝔮 ⟨hxy_le, h𝔮_prime⟩
    have hx𝔮 : Ideal.span {x} ≤ 𝔮 :=
      (Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert x {y}))).trans hxy_le
    let 𝔮' : Ideal B := 𝔮.map q
    have h𝔮'_prime : 𝔮'.IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
    obtain ⟨𝔭', h𝔭'_min, h𝔭'_le⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := 𝔮') bot_le
    have hybar_mem : ybar ∈ 𝔮' := by
      rw [← hyq]; exact Ideal.mem_map_of_mem q (hxy_le (Ideal.subset_span (by simp)))
    have hybar_nmem : ybar ∉ 𝔭' := fun h ↦
      hybar_not (Set.mem_biUnion (hfin.mem_toFinset.mpr h𝔭'_min) h)
    have hlt1 : 𝔭' < 𝔮' := lt_of_le_of_ne h𝔭'_le fun heq ↦ hybar_nmem (heq ▸ hybar_mem)
    have h𝔮'_eq : 𝔮' = maximalIdeal B := by
      by_contra hne
      have hlt2 : 𝔮' < maximalIdeal B :=
        lt_of_le_of_ne (IsLocalRing.le_maximalIdeal h𝔮'_prime.ne_top) hne
      let c : LTSeries (PrimeSpectrum B) :=
        { length := 2
          toFun := ![⟨𝔭', h𝔭'_min.1.1⟩, ⟨𝔮', h𝔮'_prime⟩, ⟨maximalIdeal B, inferInstance⟩]
          step := fun i ↦ by fin_cases i <;> assumption }
      have h2 : (2 : WithBot ℕ∞) ≤ ringKrullDim B :=
        le_iSup (fun s : LTSeries _ ↦ (s.length : WithBot ℕ∞)) c
      rw [hdimB] at h2
      exact absurd h2 (by decide)
    intro a ha
    have ha' : q a ∈ 𝔮' := by
      rw [h𝔮'_eq, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨b, hb⟩ := hu.exists_right_inv
      obtain ⟨b₀, rfl⟩ := Ideal.Quotient.mk_surjective b
      have h1 : a * b₀ - 1 ∈ Ideal.span {x} := by
        rw [← Ideal.Quotient.eq, map_mul, map_one]; exact hb
      have h2 : a * b₀ - 1 ∈ maximalIdeal A :=
        (Ideal.span_singleton_le_iff_mem _).mpr hx h1
      have h3 : (1 : A) ∈ maximalIdeal A := by
        have : (1 : A) = a * b₀ - (a * b₀ - 1) := by ring
        rw [this]; exact sub_mem (Ideal.mul_mem_right b₀ _ ha) h2
      exact Ideal.IsPrime.ne_top' (Ideal.eq_top_of_isUnit_mem _ h3 isUnit_one)
    rw [Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective] at ha'
    obtain ⟨a', ha'𝔮, hqa⟩ := ha'
    have hdiff : a - a' ∈ 𝔮 := hx𝔮 (Ideal.Quotient.eq.mp hqa.symm)
    have : a = a' + (a - a') := by ring
    rw [this]; exact add_mem ha'𝔮 hdiff
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg_radical hrad (IsNoetherian.noetherian _)
  exact ⟨y, hy_max, N, hN⟩

/-- Shared helper for equicharacteristic 2-dimensional Cohen normalization given a coefficient
field `σ : ResidueField A →+* A`. -/
private theorem exists_cohen_normalization_dim_two_of_coeffField (A : Type u) [CommRing A]
    [IsDomain A] [IsNoetherianRing A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A]
    (hdim : ringKrullDim A = 2) (σ : ResidueField A →+* A)
    (hσ : (residue A).comp σ = RingHom.id (ResidueField A)) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : IsNoetherianRing R)
      (_ : IsLocalRing R) (_ : IsRegularLocalRing R) (_ : IsAdicComplete (maximalIdeal R) R)
      (φ : R →+* A),
      Function.Injective φ ∧ IsLocalHom φ ∧
      ringKrullDim R = 2 ∧
      (let _ : Algebra R A := φ.toAlgebra; Module.Finite R A) := by
  have hmax_ne : maximalIdeal A ≠ ⊥ := by
    intro hbot
    have hfield : IsField A := by
      refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha ↦ ?_⟩
      by_contra hnu
      have hmem : a ∈ maximalIdeal A := (IsLocalRing.mem_maximalIdeal a).mpr fun hu ↦
        hnu hu.exists_right_inv
      rw [hbot, Ideal.mem_bot] at hmem
      exact ha hmem
    rw [ringKrullDim_eq_zero_of_isField hfield] at hdim
    exact absurd hdim (by decide)
  obtain ⟨x, hx_max, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hmax_ne
  obtain ⟨y, hy_max, N, hN⟩ := exists_second_param_dim_two hdim hx_max hx0
  let k := ResidueField A
  let R := PowerSeries (PowerSeries k)
  let φ₁ : PowerSeries k →+* A := powerSeriesLift σ hx_max
  let _ : IsLocalHom σ :=
    ⟨fun a ha ↦ isUnit_iff_ne_zero.mpr fun h0 ↦ by
      rw [h0, map_zero] at ha; exact not_isUnit_zero ha⟩
  have : IsLocalHom φ₁ := isLocalHom_powerSeriesLift σ hx_max
  let φ : R →+* A := powerSeriesLift φ₁ hy_max
  have hφ_loc : IsLocalHom φ := isLocalHom_powerSeriesLift φ₁ hy_max
  have hφ_surj : Function.Surjective ((residue A).comp φ) := fun α ↦ by
    refine ⟨PowerSeries.C (PowerSeries.C α), ?_⟩
    change residue A (powerSeriesLift φ₁ hy_max (PowerSeries.C (PowerSeries.C α))) = α
    rw [powerSeriesLift_C, show φ₁ (PowerSeries.C α) = σ α from powerSeriesLift_C σ hx_max α]
    exact RingHom.congr_fun hσ α
  have hmaxR : maximalIdeal R = Ideal.span {PowerSeries.C PowerSeries.X, PowerSeries.X} :=
    TauCeti.PowerSeries.maximalIdeal_eq_span_C_X
      (hϖ := PowerSeries.irreducible_X (R := k))
  have hpow : maximalIdeal A ^ N ≤ (maximalIdeal R).map φ := by
    refine hN.trans ?_
    rw [hmaxR, Ideal.map_span]
    refine Ideal.span_mono ?_
    rintro z (hz | hz)
    · rw [hz]
      refine ⟨PowerSeries.C PowerSeries.X, Set.mem_insert _ _, ?_⟩
      change powerSeriesLift φ₁ hy_max (PowerSeries.C PowerSeries.X) = x
      rw [powerSeriesLift_C]; exact powerSeriesLift_X σ hx_max
    · rw [hz]
      refine ⟨PowerSeries.X, Set.mem_insert_of_mem _ rfl, ?_⟩
      exact powerSeriesLift_X φ₁ hy_max
  have hfin : let _ : Algebra R A := φ.toAlgebra; Module.Finite R A :=
    module_finite_of_surjective_residue_of_pow_le φ hφ_surj hpow
  have hdimR : ringKrullDim R = 2 :=
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing (R := PowerSeries k)
  have hinj : Function.Injective φ :=
    injective_of_finite_of_ringKrullDim_eq φ 2 hfin hdimR hdim
  exact ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, φ, hinj, hφ_loc, hdimR, hfin⟩

/-- **Cohen Noether normalization in dimension 2**: every complete Noetherian local domain of
Krull dimension `2` (in characteristic `0`, equicharacteristic `p`, or mixed characteristic
`(0, p)`, with arbitrary possibly imperfect residue field) is finite over a complete regular
local subring of Krull dimension `2`. -/
theorem exists_cohen_normalization_dim_two (A : Type u) [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A]
    (hdim : ringKrullDim A = 2) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : IsNoetherianRing R)
      (_ : IsLocalRing R) (_ : IsRegularLocalRing R) (_ : IsAdicComplete (maximalIdeal R) R)
      (φ : R →+* A),
      Function.Injective φ ∧ IsLocalHom φ ∧
      ringKrullDim R = 2 ∧
      (let _ : Algebra R A := φ.toAlgebra; Module.Finite R A) := by
  obtain h0 | ⟨p, hp, hkp⟩ := CharP.exists' (ResidueField A)
  · obtain ⟨σ, hσ⟩ := exists_coefficientField_of_charZero A
    exact exists_cohen_normalization_dim_two_of_coeffField A hdim σ hσ
  · by_cases hpA : (p : A) = 0
    · have : CharP A p := ⟨fun n ↦
        ⟨fun hn ↦ (CharP.cast_eq_zero_iff (ResidueField A) p n).mp
            (by rw [← map_natCast (residue A), hn, map_zero]),
          fun ⟨k, hk⟩ ↦ by rw [hk, Nat.cast_mul, hpA, zero_mul]⟩⟩
      obtain ⟨σ, hσ⟩ := exists_coefficientField_of_charP A p
      exact exists_cohen_normalization_dim_two_of_coeffField A hdim σ hσ
    · have hp_max : (p : A) ∈ maximalIdeal A := by
        rw [← residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]
      obtain ⟨y, hy_max, N, hN⟩ := exists_second_param_dim_two hdim hp_max hpA
      let k := ResidueField A
      obtain ⟨ψ, hψ_loc, hψ_res⟩ := exists_cohenRing_hom (k := k) (p := p) (A := A) (RingHom.id k)
      let R := PowerSeries (CohenRing k p)
      let φ : R →+* A := powerSeriesLift ψ hy_max
      have hφ_loc : IsLocalHom φ := isLocalHom_powerSeriesLift ψ hy_max
      have hφ_surj : Function.Surjective ((residue A).comp φ) := fun α ↦ by
        obtain ⟨c, hc⟩ := cohenResidue_surjective k p α
        refine ⟨PowerSeries.C c, ?_⟩
        change residue A (powerSeriesLift ψ hy_max (PowerSeries.C c)) = α
        rw [powerSeriesLift_C]
        have := RingHom.congr_fun hψ_res c
        simpa [hc] using this
      have hp_irr : Irreducible (p : CohenRing k p) :=
        (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr (maximalIdeal_cohenRing k p)
      have hmaxR : maximalIdeal R = Ideal.span {PowerSeries.C (p : CohenRing k p), PowerSeries.X} :=
        TauCeti.PowerSeries.maximalIdeal_eq_span_C_X (hϖ := hp_irr)
      have hpow : maximalIdeal A ^ N ≤ (maximalIdeal R).map φ := by
        refine hN.trans ?_
        rw [hmaxR, Ideal.map_span]
        refine Ideal.span_mono ?_
        rintro _ (rfl | rfl)
        · refine ⟨PowerSeries.C (p : CohenRing k p), Set.mem_insert _ _, ?_⟩
          change powerSeriesLift ψ hy_max (PowerSeries.C (p : CohenRing k p)) = (p : A)
          rw [powerSeriesLift_C, map_natCast]
        · refine ⟨PowerSeries.X, Set.mem_insert_of_mem _ rfl, ?_⟩
          exact powerSeriesLift_X ψ hy_max
      have hfin : let _ : Algebra R A := φ.toAlgebra; Module.Finite R A :=
        module_finite_of_surjective_residue_of_pow_le φ hφ_surj hpow
      have hdimR : ringKrullDim R = 2 :=
        TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing (R := CohenRing k p)
      have hinj : Function.Injective φ :=
        injective_of_finite_of_ringKrullDim_eq φ 2 hfin hdimR hdim
      exact ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, φ, hinj, hφ_loc, hdimR, hfin⟩

/-- **Cohen Noether normalization in dimension `≤ 2`**: every complete Noetherian local domain of
Krull dimension at most `2` is finite over a complete regular local subring of the same Krull
dimension. -/
theorem exists_cohen_normalization_dim_le_two (A : Type u) [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A]
    (hdim : ringKrullDim A ≤ 2) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : IsNoetherianRing R)
      (_ : IsLocalRing R) (_ : IsRegularLocalRing R) (_ : IsAdicComplete (maximalIdeal R) R)
      (φ : R →+* A),
      Function.Injective φ ∧ IsLocalHom φ ∧
      ringKrullDim R = ringKrullDim A ∧
      (let _ : Algebra R A := φ.toAlgebra; Module.Finite R A) := by
  have hge0 : (0 : WithBot ℕ∞) ≤ ringKrullDim A := ringKrullDim_nonneg_of_nontrivial
  have hcases : ringKrullDim A = 0 ∨ ringKrullDim A = 1 ∨ ringKrullDim A = 2 := by
    cases h : ringKrullDim A with
    | bot => rw [h] at hge0; exact absurd hge0 (by decide)
    | coe e =>
      cases e with
      | top => rw [h] at hdim; exact absurd hdim (by decide)
      | coe n =>
        rw [h] at hdim
        have hn : n ≤ 2 := by
          have h1 : (n : ℕ∞) ≤ (2 : ℕ∞) := WithBot.coe_le_coe.mp hdim
          exact_mod_cast h1
        interval_cases n
        · left; rfl
        · right; left; rfl
        · right; right; rfl
  rcases hcases with h0 | h1 | h2
  · have hfield : IsField A := by
      refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha ↦ ?_⟩
      by_contra hnu
      have hmax_ne : maximalIdeal A ≠ ⊥ := fun hbot ↦ by
        have hmem : a ∈ maximalIdeal A := (IsLocalRing.mem_maximalIdeal a).mpr fun hu ↦
          hnu hu.exists_right_inv
        rw [hbot, Ideal.mem_bot] at hmem
        exact ha hmem
      have hbot_lt : (⊥ : Ideal A) < maximalIdeal A := bot_lt_iff_ne_bot.mpr hmax_ne
      let c : LTSeries (PrimeSpectrum A) :=
        { length := 1
          toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨maximalIdeal A, inferInstance⟩]
          step := fun i ↦ by fin_cases i; exact hbot_lt }
      have h1le : (1 : WithBot ℕ∞) ≤ ringKrullDim A :=
        le_iSup (fun s : LTSeries _ ↦ (s.length : WithBot ℕ∞)) c
      rw [h0] at h1le
      exact absurd h1le (by decide)
    let _ : Field A := hfield.toField
    exact ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, RingHom.id A, Function.injective_id, inferInstance, rfl, inferInstance⟩
  · have hpow_of_ne : ∀ {x : A}, x ∈ maximalIdeal A → x ≠ 0 →
        ∃ N : ℕ, maximalIdeal A ^ N ≤ Ideal.span {x} := by
      intro x hx hx0
      have hrad : maximalIdeal A ≤ (Ideal.span {x}).radical := by
        rw [Ideal.radical_eq_sInf, le_sInf_iff]
        rintro 𝔮 ⟨hx𝔮, h𝔮_prime⟩
        have hlt1 : (⊥ : Ideal A) < 𝔮 := bot_lt_iff_ne_bot.mpr fun hbot ↦
          hx0 (Ideal.mem_bot.mp (hbot ▸ hx𝔮 (Ideal.mem_span_singleton_self x)))
        by_contra hnotle
        have hlt2 : 𝔮 < maximalIdeal A :=
          lt_of_le_of_ne (IsLocalRing.le_maximalIdeal h𝔮_prime.ne_top) fun heq ↦ hnotle heq.ge
        let c : LTSeries (PrimeSpectrum A) :=
          { length := 2
            toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨𝔮, h𝔮_prime⟩, ⟨maximalIdeal A, inferInstance⟩]
            step := fun i ↦ by fin_cases i <;> assumption }
        have h2le : (2 : WithBot ℕ∞) ≤ ringKrullDim A :=
          le_iSup (fun s : LTSeries _ ↦ (s.length : WithBot ℕ∞)) c
        rw [h1] at h2le
        exact absurd h2le (by decide)
      exact Ideal.exists_pow_le_of_le_radical_of_fg_radical hrad (IsNoetherian.noetherian _)
    have hmax_ne : maximalIdeal A ≠ ⊥ := fun hbot ↦ by
      have hfield : IsField A := ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha ↦ by
        by_contra hnu
        have hmem : a ∈ maximalIdeal A := (IsLocalRing.mem_maximalIdeal a).mpr fun hu ↦
          hnu hu.exists_right_inv
        rw [hbot, Ideal.mem_bot] at hmem; exact ha hmem⟩
      rw [ringKrullDim_eq_zero_of_isField hfield] at h1
      exact absurd h1 (by decide)
    have hdim1_coeff : ∀ (σ : ResidueField A →+* A),
        (residue A).comp σ = RingHom.id (ResidueField A) →
        ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : IsNoetherianRing R)
          (_ : IsLocalRing R) (_ : IsRegularLocalRing R) (_ : IsAdicComplete (maximalIdeal R) R)
          (φ : R →+* A),
          Function.Injective φ ∧ IsLocalHom φ ∧ ringKrullDim R = ringKrullDim A ∧
          (let _ : Algebra R A := φ.toAlgebra; Module.Finite R A) := by
      intro σ hσ
      obtain ⟨x, hx_max, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hmax_ne
      obtain ⟨N, hN⟩ := hpow_of_ne hx_max hx0
      let R := PowerSeries (ResidueField A)
      let _ : IsLocalHom σ :=
        ⟨fun a ha ↦ isUnit_iff_ne_zero.mpr fun h0 ↦ by
          rw [h0, map_zero] at ha; exact not_isUnit_zero ha⟩
      let φ : R →+* A := powerSeriesLift σ hx_max
      have hφ_loc : IsLocalHom φ := isLocalHom_powerSeriesLift σ hx_max
      have hφ_surj : Function.Surjective ((residue A).comp φ) := fun α ↦ by
        refine ⟨PowerSeries.C α, ?_⟩
        change residue A (powerSeriesLift σ hx_max (PowerSeries.C α)) = α
        rw [powerSeriesLift_C]
        exact RingHom.congr_fun hσ α
      have hpow : maximalIdeal A ^ N ≤ (maximalIdeal R).map φ := by
        refine hN.trans ?_
        rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.map_span, Set.image_singleton,
          powerSeriesLift_X]
      have hfin : let _ : Algebra R A := φ.toAlgebra; Module.Finite R A :=
        module_finite_of_surjective_residue_of_pow_le φ hφ_surj hpow
      have hdimR : ringKrullDim R = 1 := IsDiscreteValuationRing.ringKrullDim_eq_one R
      have hinj : Function.Injective φ :=
        injective_of_finite_of_ringKrullDim_eq φ 1 hfin hdimR h1
      exact ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, φ, hinj, hφ_loc, hdimR.trans h1.symm, hfin⟩
    obtain hchar0 | ⟨p, hp, hkp⟩ := CharP.exists' (ResidueField A)
    · obtain ⟨σ, hσ⟩ := exists_coefficientField_of_charZero A
      exact hdim1_coeff σ hσ
    · by_cases hpA : (p : A) = 0
      · have : CharP A p := ⟨fun n ↦
          ⟨fun hn ↦ (CharP.cast_eq_zero_iff (ResidueField A) p n).mp
              (by rw [← map_natCast (residue A), hn, map_zero]),
            fun ⟨k, hk⟩ ↦ by rw [hk, Nat.cast_mul, hpA, zero_mul]⟩⟩
        obtain ⟨σ, hσ⟩ := exists_coefficientField_of_charP A p
        exact hdim1_coeff σ hσ
      · have hp_max : (p : A) ∈ maximalIdeal A := by
          rw [← residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]
        obtain ⟨N, hN⟩ := hpow_of_ne hp_max hpA
        let k := ResidueField A
        obtain ⟨φ, hφ_loc, hφ_res⟩ :=
          exists_cohenRing_hom (k := k) (p := p) (A := A) (RingHom.id k)
        let R := CohenRing k p
        have hφ_surj : Function.Surjective ((residue A).comp φ) := fun α ↦ by
          obtain ⟨c, hc⟩ := cohenResidue_surjective k p α
          exact ⟨c, by simpa [hc] using RingHom.congr_fun hφ_res c⟩
        have hpow : maximalIdeal A ^ N ≤ (maximalIdeal R).map φ := by
          refine hN.trans ?_
          rw [maximalIdeal_cohenRing, Ideal.map_span, Set.image_singleton, map_natCast]
        have hfin : let _ : Algebra R A := φ.toAlgebra; Module.Finite R A :=
          module_finite_of_surjective_residue_of_pow_le φ hφ_surj hpow
        have hdimR : ringKrullDim R = 1 := IsDiscreteValuationRing.ringKrullDim_eq_one R
        have hinj : Function.Injective φ :=
          injective_of_finite_of_ringKrullDim_eq φ 1 hfin hdimR h1
        exact ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
          inferInstance, φ, hinj, hφ_loc, hdimR.trans h1.symm, hfin⟩
  · obtain ⟨R, _, _, _, _, _, _, φ, hinj, hloc, hdimR, hfin⟩ :=
      exists_cohen_normalization_dim_two A h2
    exact ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, φ, hinj, hloc, hdimR.trans h2.symm, hfin⟩

end CohenNormalization

end AlgebraicGeometry
