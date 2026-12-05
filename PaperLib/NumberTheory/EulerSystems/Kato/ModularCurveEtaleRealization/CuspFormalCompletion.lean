/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Substitution
public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.CuspBaseChange
public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.TateDiscOverlap
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.JInvariant

/-!
# Formal Cusp Branch Algebras and Punctured Tate Disc Splitting over `ℤ[1/L, ζ_L]`

This file develops the formal power-series branch algebras and punctured Tate disc splitting
used in the formal completion of `X₁(L)` along the cusps over the cyclotomic base
`D := CycloBase L = ℤ[1/L, ζ_L]`.

For a commutative ring `A` and `m ≠ 0`, `TateBranchSeries A m` is `A⟦v⟧` endowed with the
`A⟦t⟧`-algebra structure `t ↦ TauCeti.tateReciprocalJ(v^m)` (`tateRecJPowerSeries A m`).
Over the punctured Tate disc `TatePuncturedDisc D L`, we establish the Vandermonde Kummer
splitting of each cusp branch and of the product over all cusps `c : CuspIndex L`.

## Main definitions and results

* `mem_powerSeries_of_isIntegral_powerSeriesLoc`: over any integral domain `A`, `A⟦X⟧` is
  integrally closed in `PowerSeriesLoc A = A⟦X⟧[1/X]`.
* `tateRecJPowerSeries`, `tateRecJEquiv`, `tateRecJSubstAlgHom`: the reciprocal `j`-invariant
  power-series embedding `A⟦t⟧ →ₐ[A] A⟦v⟧`, factoring as the `A`-algebra automorphism
  `t ↦ tateReciprocalJ(q)` followed by `q ↦ v^m`.
* `TateBranchSeries`, `tateBranchBasis`, `tateBranchBaseChangeEquiv`: `A⟦v⟧` as a free
  `A⟦t⟧`-module of rank `m` with basis `{1, v, …, v^{m - 1}}`, stable under arbitrary base change
  `A →+* B`.
* `TatePuncturedDisc`, `TatePuncturedDisc.isLocalization_away_t`: `PowerSeriesLoc A = A⟦u⟧[1/u]`
  as an `A⟦t⟧`-algebra via `t ↦ algebraMap (tateRecJPowerSeries A L)`, shown to be the
  localization of `TateBranchSeries A L` away from the image of `PowerSeries.X`.
* `cuspBranchToDiscHom`, `tateBranchTensorDiscEquiv`: Vandermonde Kummer splitting at each cusp
  `c : CuspIndex L`, giving
  `TatePuncturedDisc D L ⊗[D⟦X⟧] TateBranchSeries D (cuspWidth c) ≃ₐ (Fin (cuspWidth c) → …)`.
* `cuspOrbitEquiv`, `cuspProductTensorDiscEquiv`: orbit decomposition and product splitting
  `TatePuncturedDisc D L ⊗[D⟦X⟧] ((c : CuspIndex L) → TateBranchSeries D (cuspWidth c))`
  as a `TatePuncturedDisc D L`-algebra isomorphic to
  `SignedExactOrderPair L → TatePuncturedDisc D L`.

## References

* P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, Lecture Notes in
  Mathematics 349, Springer, 1973, Chapitre VII.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, Chapter 8.
-/

public noncomputable section

open scoped Polynomial PowerSeries NumberField TensorProduct
open CategoryTheory AlgebraicGeometry TauCeti

namespace PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

/-! ### Section 1: Power-Series Integrality, `t ↔ q` Automorphism, and `TateBranchSeries` -/

section PowerSeriesBasis

/-- Over any integral domain `A`, `A⟦X⟧` is integrally closed in `PowerSeriesLoc A = A⟦X⟧[1/X]`. -/
theorem mem_powerSeries_of_isIntegral_powerSeriesLoc {A : Type*} [CommRing A] [IsDomain A]
    (z : PowerSeriesLoc A) (hz : IsIntegral A⟦X⟧ z) :
    z ∈ Set.range (algebraMap A⟦X⟧ (PowerSeriesLoc A)) := by
  classical
  have hX_reg : PowerSeries.X ∈ nonZeroDivisors A⟦X⟧ :=
    mem_nonZeroDivisors_of_ne_zero PowerSeries.X_ne_zero
  have hinj : Function.Injective (algebraMap A⟦X⟧ (PowerSeriesLoc A)) :=
    IsLocalization.injective (PowerSeriesLoc A) (Submonoid.powers_le.mpr hX_reg)
  have hex : ∃ k : ℕ, ∃ f : A⟦X⟧,
      z * algebraMap A⟦X⟧ (PowerSeriesLoc A) (PowerSeries.X ^ k) =
        algebraMap A⟦X⟧ (PowerSeriesLoc A) f := by
    obtain ⟨⟨f, ⟨s, k, rfl⟩⟩, hf⟩ :=
      IsLocalization.surj (Submonoid.powers (PowerSeries.X : A⟦X⟧)) z
    exact ⟨k, f, hf⟩
  set k := Nat.find hex
  obtain ⟨f, hf⟩ := Nat.find_spec hex
  change z * algebraMap A⟦X⟧ (PowerSeriesLoc A) (PowerSeries.X ^ k) =
    algebraMap A⟦X⟧ (PowerSeriesLoc A) f at hf
  cases hk : k with
  | zero =>
    rw [hk, pow_zero, map_one, mul_one] at hf
    exact ⟨f, hf.symm⟩
  | succ k' =>
    exfalso
    obtain ⟨p, hp_monic, hp_eval⟩ := hz
    set n := p.natDegree
    have hcoeff_eq :
        f ^ n + ∑ i ∈ Finset.range n,
          p.coeff i * f ^ i * PowerSeries.X ^ (k * (n - i)) = 0 := by
      apply hinj
      rw [map_zero, map_add, map_pow, ← hf, mul_pow, map_sum]
      have hterm : ∀ i ∈ Finset.range n,
          algebraMap A⟦X⟧ (PowerSeriesLoc A)
            (p.coeff i * f ^ i * PowerSeries.X ^ (k * (n - i))) =
          algebraMap A⟦X⟧ (PowerSeriesLoc A) (p.coeff i) * z ^ i *
            algebraMap A⟦X⟧ (PowerSeriesLoc A) (PowerSeries.X ^ k) ^ n := by
        intro i hi
        have hlt : i < n := Finset.mem_range.mp hi
        rw [map_mul, map_mul, map_pow, ← hf, mul_pow]
        have hpow :
            algebraMap A⟦X⟧ (PowerSeriesLoc A) (PowerSeries.X ^ k) ^ i *
              algebraMap A⟦X⟧ (PowerSeriesLoc A) (PowerSeries.X ^ (k * (n - i))) =
            algebraMap A⟦X⟧ (PowerSeriesLoc A) (PowerSeries.X ^ k) ^ n := by
          rw [← map_pow, ← map_mul, ← pow_mul, ← pow_add, ← mul_add, Nat.add_sub_cancel' hlt.le,
            pow_mul, map_pow]
        calc algebraMap A⟦X⟧ (PowerSeriesLoc A) (p.coeff i) *
              (z ^ i * algebraMap A⟦X⟧ (PowerSeriesLoc A) (PowerSeries.X ^ k) ^ i) *
              algebraMap A⟦X⟧ (PowerSeriesLoc A) (PowerSeries.X ^ (k * (n - i)))
            = algebraMap A⟦X⟧ (PowerSeriesLoc A) (p.coeff i) * z ^ i *
              (algebraMap A⟦X⟧ (PowerSeriesLoc A) (PowerSeries.X ^ k) ^ i *
                algebraMap A⟦X⟧ (PowerSeriesLoc A) (PowerSeries.X ^ (k * (n - i)))) := by ring
          _ = algebraMap A⟦X⟧ (PowerSeriesLoc A) (p.coeff i) * z ^ i *
              algebraMap A⟦X⟧ (PowerSeriesLoc A) (PowerSeries.X ^ k) ^ n := by rw [hpow]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      have hsum : (z ^ n + ∑ i ∈ Finset.range n,
          algebraMap A⟦X⟧ (PowerSeriesLoc A) (p.coeff i) * z ^ i) = 0 := by
        have h1 : Polynomial.aeval z p = 0 := hp_eval
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
          hp_monic.coeff_natDegree, map_one, one_mul, add_comm] at h1
        exact h1
      calc z ^ n * algebraMap A⟦X⟧ (PowerSeriesLoc A) (PowerSeries.X ^ k) ^ n +
            (∑ i ∈ Finset.range n, algebraMap A⟦X⟧ (PowerSeriesLoc A) (p.coeff i) * z ^ i) *
              algebraMap A⟦X⟧ (PowerSeriesLoc A) (PowerSeries.X ^ k) ^ n
          = (z ^ n + ∑ i ∈ Finset.range n,
              algebraMap A⟦X⟧ (PowerSeriesLoc A) (p.coeff i) * z ^ i) *
            algebraMap A⟦X⟧ (PowerSeriesLoc A) (PowerSeries.X ^ k) ^ n := by ring
        _ = 0 := by rw [hsum, zero_mul]
    have hconst : (PowerSeries.constantCoeff f) ^ n = 0 := by
      have hc := congrArg PowerSeries.constantCoeff hcoeff_eq
      rw [map_zero, map_add, map_pow, map_sum] at hc
      have hzero_sum :
          ∑ i ∈ Finset.range n,
            PowerSeries.constantCoeff (p.coeff i * f ^ i * PowerSeries.X ^ (k * (n - i))) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hlt : i < n := Finset.mem_range.mp hi
        have hpos : 0 < k * (n - i) := Nat.mul_pos (by omega) (Nat.sub_pos_of_lt hlt)
        rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow hpos.ne', mul_zero]
      rwa [hzero_sum, add_zero] at hc
    have hfc0 : PowerSeries.constantCoeff f = 0 := eq_zero_of_pow_eq_zero hconst
    obtain ⟨g, rfl⟩ := PowerSeries.X_dvd_iff.mpr hfc0
    have hlt : k' < k := by omega
    refine Nat.find_min hex hlt ⟨g, ?_⟩
    have hXu : IsUnit (algebraMap A⟦X⟧ (PowerSeriesLoc A) PowerSeries.X) :=
      IsLocalization.Away.algebraMap_isUnit (S := PowerSeriesLoc A) (PowerSeries.X : A⟦X⟧)
    apply hXu.mul_right_cancel
    rw [mul_assoc, ← map_mul, ← pow_succ, ← hk, hf, map_mul, mul_comm]

/-- Reciprocal `j`-invariant power series `TauCeti.tateReciprocalJ(v^m) ∈ A⟦X⟧`. -/
noncomputable def tateRecJPowerSeries (A : Type*) [CommRing A] (m : ℕ) [NeZero m] : A⟦X⟧ :=
  PowerSeries.map (Int.castRingHom A) (PowerSeries.expand m (NeZero.ne m) TauCeti.tateReciprocalJ)

theorem tateRecJPowerSeries_eq (A : Type*) [CommRing A] (m : ℕ) [NeZero m] :
    tateRecJPowerSeries A m =
      PowerSeries.map (Int.castRingHom A)
        (PowerSeries.expand m (NeZero.ne m) TauCeti.tateReciprocalJ) := by
  rfl

@[simp]
theorem constantCoeff_tateRecJPowerSeries (A : Type*) [CommRing A] (m : ℕ) [NeZero m] :
    PowerSeries.constantCoeff (tateRecJPowerSeries A m) = 0 := by
  unfold tateRecJPowerSeries
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_expand,
    TauCeti.constantCoeff_tateReciprocalJ, map_zero]

theorem hasSubst_tateRecJPowerSeries (A : Type*) [CommRing A] (m : ℕ) [NeZero m] :
    PowerSeries.HasSubst (tateRecJPowerSeries A m) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_tateRecJPowerSeries A m)

/-- `tateRecJPowerSeries A m = X ^ m * u` for a unit `u` of `A⟦X⟧`. -/
theorem exists_unit_tateRecJPowerSeries (A : Type*) [CommRing A] (m : ℕ) [NeZero m] :
    ∃ u : (A⟦X⟧)ˣ, tateRecJPowerSeries A m = PowerSeries.X ^ m * (u : A⟦X⟧) := by
  obtain ⟨w, hw⟩ := PowerSeries.X_dvd_iff.mpr TauCeti.constantCoeff_tateReciprocalJ
  have hw0 : PowerSeries.constantCoeff w = 1 := by
    have h1 := congrArg (PowerSeries.coeff 1) hw
    rw [TauCeti.coeff_one_tateReciprocalJ, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_eq_constantCoeff] at h1
    exact h1.symm
  have hwu : IsUnit w := PowerSeries.isUnit_iff_constantCoeff.mpr (hw0 ▸ isUnit_one)
  have hu : IsUnit (PowerSeries.map (Int.castRingHom A)
      (PowerSeries.expand m (NeZero.ne m) w)) :=
    (hwu.map (PowerSeries.expand m (NeZero.ne m)).toRingHom).map _
  refine ⟨hu.unit, ?_⟩
  unfold tateRecJPowerSeries
  rw [hw, map_mul, PowerSeries.expand_X, map_mul, map_pow, PowerSeries.map_X]
  rfl

/-- `A`-algebra automorphism of `A⟦X⟧` sending `t ↦ tateReciprocalJ(q)`, with inverse
`q ↦ tateParameterSeries(t)`. -/
noncomputable def tateRecJEquiv (A : Type*) [CommRing A] : A⟦X⟧ ≃ₐ[A] A⟦X⟧ :=
  let recJ : A⟦X⟧ := PowerSeries.map (Int.castRingHom A) TauCeti.tateReciprocalJ
  let parQ : A⟦X⟧ := PowerSeries.map (Int.castRingHom A) TauCeti.tateParameterSeries
  have hrec0 : PowerSeries.constantCoeff recJ = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, TauCeti.constantCoeff_tateReciprocalJ, map_zero]
  have hpar0 : PowerSeries.constantCoeff parQ = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, TauCeti.constantCoeff_tateParameterSeries, map_zero]
  have hrec : PowerSeries.HasSubst recJ := PowerSeries.HasSubst.of_constantCoeff_zero' hrec0
  have hpar : PowerSeries.HasSubst parQ := PowerSeries.HasSubst.of_constantCoeff_zero' hpar0
  have hrecZ : PowerSeries.HasSubst TauCeti.tateReciprocalJ :=
    PowerSeries.HasSubst.of_constantCoeff_zero' TauCeti.constantCoeff_tateReciprocalJ
  have hparZ : PowerSeries.HasSubst TauCeti.tateParameterSeries :=
    PowerSeries.HasSubst.of_constantCoeff_zero' TauCeti.constantCoeff_tateParameterSeries
  have hlr : parQ.subst recJ = PowerSeries.X := by
    have h1 := congrArg (PowerSeries.map (Int.castRingHom A))
      TauCeti.tateParameterSeries_subst_tateReciprocalJ
    have h2 := PowerSeries.map_subst (h := Int.castRingHom A) hrecZ TauCeti.tateParameterSeries
    exact h2.symm.trans (h1.trans (PowerSeries.map_X _))
  have hrl : recJ.subst parQ = PowerSeries.X := by
    have h1 := congrArg (PowerSeries.map (Int.castRingHom A))
      TauCeti.tateReciprocalJ_subst_tateParameterSeries
    have h2 := PowerSeries.map_subst (h := Int.castRingHom A) hparZ TauCeti.tateReciprocalJ
    exact h2.symm.trans (h1.trans (PowerSeries.map_X _))
  AlgEquiv.ofAlgHom (PowerSeries.substAlgHom hrec) (PowerSeries.substAlgHom hpar)
    (AlgHom.ext fun f ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, PowerSeries.coe_substAlgHom]
      rw [PowerSeries.subst_comp_subst_apply hpar hrec f, hlr, PowerSeries.X_subst])
    (AlgHom.ext fun f ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, PowerSeries.coe_substAlgHom]
      rw [PowerSeries.subst_comp_subst_apply hrec hpar f, hrl, PowerSeries.X_subst])

/-- Explicit action of `tateRecJEquiv A` as power-series substitution by `tateReciprocalJ`. -/
theorem tateRecJEquiv_apply (A : Type*) [CommRing A] (f : A⟦X⟧) :
    tateRecJEquiv A f =
      PowerSeries.subst (PowerSeries.map (Int.castRingHom A) TauCeti.tateReciprocalJ) f := by
  unfold tateRecJEquiv
  simp only [AlgEquiv.ofAlgHom_apply, PowerSeries.coe_substAlgHom]

/-- The `A`-algebra homomorphism `A⟦t⟧ →ₐ[A] A⟦v⟧` sending `t ↦ tateRecJPowerSeries A m`. -/
noncomputable def tateRecJSubstAlgHom (A : Type*) [CommRing A] (m : ℕ) [NeZero m] :
    A⟦X⟧ →ₐ[A] A⟦X⟧ :=
  PowerSeries.substAlgHom (hasSubst_tateRecJPowerSeries A m)

@[simp]
theorem tateRecJSubstAlgHom_X (A : Type*) [CommRing A] (m : ℕ) [NeZero m] :
    tateRecJSubstAlgHom A m PowerSeries.X = tateRecJPowerSeries A m := by
  unfold tateRecJSubstAlgHom
  rw [PowerSeries.coe_substAlgHom, PowerSeries.subst_X (hasSubst_tateRecJPowerSeries A m)]

/-- Factorization `tateRecJSubstAlgHom A m = (PowerSeries.expand m _).comp (tateRecJEquiv A)`. -/
theorem tateRecJSubstAlgHom_eq_expand_comp (A : Type*) [CommRing A] (m : ℕ) [NeZero m] :
    tateRecJSubstAlgHom A m =
      (PowerSeries.expand m (NeZero.ne m)).comp (tateRecJEquiv A).toAlgHom := by
  apply AlgHom.ext
  intro f
  rw [AlgHom.comp_apply, PowerSeries.expand_apply]
  change tateRecJSubstAlgHom A m f = PowerSeries.subst (PowerSeries.X ^ m) (tateRecJEquiv A f)
  rw [tateRecJSubstAlgHom, PowerSeries.coe_substAlgHom, tateRecJEquiv_apply]
  have hrec : PowerSeries.HasSubst
      (PowerSeries.map (Int.castRingHom A) TauCeti.tateReciprocalJ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff, TauCeti.constantCoeff_tateReciprocalJ, map_zero])
  have hXm : PowerSeries.HasSubst (PowerSeries.X ^ m : A⟦X⟧) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (NeZero.ne m)])
  rw [PowerSeries.subst_comp_subst_apply hrec hXm f]
  congr 1
  rw [← PowerSeries.expand_apply (hp := NeZero.ne m)]
  unfold tateRecJPowerSeries
  rw [PowerSeries.map_expand]

/-- Naturality of `tateRecJSubstAlgHom` under any ring homomorphism `φ : A →+* B`. -/
theorem map_tateRecJSubstAlgHom {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (m : ℕ) [NeZero m] (f : A⟦X⟧) :
    PowerSeries.map φ (tateRecJSubstAlgHom A m f) =
      tateRecJSubstAlgHom B m (PowerSeries.map φ f) := by
  have hrec : PowerSeries.map φ (tateRecJPowerSeries A m) = tateRecJPowerSeries B m := by
    unfold tateRecJPowerSeries
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map]
    exact RingHom.congr_fun (RingHom.ext_int (φ.comp (Int.castRingHom A)) (Int.castRingHom B)) _
  have h1 := PowerSeries.map_subst (h := φ) (hasSubst_tateRecJPowerSeries A m) f
  unfold tateRecJSubstAlgHom
  rw [PowerSeries.coe_substAlgHom, PowerSeries.coe_substAlgHom]
  exact h1.trans (congrArg (fun g ↦ PowerSeries.subst g (PowerSeries.map φ f)) hrec)

/-- Wrapper type representing `A⟦v⟧` as an `A⟦t⟧`-algebra via `t ↦ tateRecJPowerSeries A m`,
avoiding typeclass diamonds with `Algebra.id A⟦X⟧`. -/
@[ext]
structure TateBranchSeries (A : Type*) [CommRing A] (m : ℕ) [NeZero m] where
  /-- Underlying formal power series in `A⟦X⟧`. -/
  val : A⟦X⟧

namespace TateBranchSeries

variable {A : Type*} [CommRing A] {m : ℕ} [NeZero m]

instance : Zero (TateBranchSeries A m) := ⟨⟨0⟩⟩

instance : One (TateBranchSeries A m) := ⟨⟨1⟩⟩

instance : Add (TateBranchSeries A m) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

instance : Neg (TateBranchSeries A m) := ⟨fun x ↦ ⟨-x.val⟩⟩

instance : Sub (TateBranchSeries A m) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

instance : Mul (TateBranchSeries A m) := ⟨fun x y ↦ ⟨x.val * y.val⟩⟩

instance : NatCast (TateBranchSeries A m) := ⟨fun n ↦ ⟨n⟩⟩

instance : IntCast (TateBranchSeries A m) := ⟨fun n ↦ ⟨n⟩⟩

instance : Pow (TateBranchSeries A m) ℕ := ⟨fun x n ↦ ⟨x.val ^ n⟩⟩

instance : SMul ℕ (TateBranchSeries A m) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

instance : SMul ℤ (TateBranchSeries A m) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

instance : CommRing (TateBranchSeries A m) :=
  Function.Injective.commRing TateBranchSeries.val (fun _ _ h ↦ TateBranchSeries.ext h)
    rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Ring equivalence `TateBranchSeries A m ≃+* A⟦X⟧`. -/
def toPowerSeriesEquiv (A : Type*) [CommRing A] (m : ℕ) [NeZero m] :
    TateBranchSeries A m ≃+* A⟦X⟧ where
  toFun := TateBranchSeries.val
  invFun := TateBranchSeries.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp] theorem val_zero : (0 : TateBranchSeries A m).val = 0 := rfl

@[simp] theorem val_one : (1 : TateBranchSeries A m).val = 1 := rfl

@[simp] theorem val_add (x y : TateBranchSeries A m) : (x + y).val = x.val + y.val := rfl

@[simp] theorem val_sub (x y : TateBranchSeries A m) : (x - y).val = x.val - y.val := rfl

@[simp] theorem val_mul (x y : TateBranchSeries A m) : (x * y).val = x.val * y.val := rfl

@[simp] theorem val_pow (x : TateBranchSeries A m) (n : ℕ) : (x ^ n).val = x.val ^ n := rfl

/-- Canonical `A⟦X⟧`-algebra structure sending `t ↦ tateRecJPowerSeries A m`. -/
noncomputable instance instAlgebraPowerSeries (A : Type*) [CommRing A] (m : ℕ) [NeZero m] :
    Algebra A⟦X⟧ (TateBranchSeries A m) :=
  ((toPowerSeriesEquiv A m).symm.toRingHom.comp (tateRecJSubstAlgHom A m).toRingHom).toAlgebra

/-- Canonical `A`-algebra structure compatible with `A → A⟦X⟧ → TateBranchSeries A m`. -/
noncomputable instance instAlgebraBase (A : Type*) [CommRing A] (m : ℕ) [NeZero m] :
    Algebra A (TateBranchSeries A m) :=
  ((algebraMap A⟦X⟧ (TateBranchSeries A m)).comp PowerSeries.C).toAlgebra

instance instIsScalarTowerBase (A : Type*) [CommRing A] (m : ℕ) [NeZero m] :
    IsScalarTower A A⟦X⟧ (TateBranchSeries A m) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

@[simp]
theorem val_algebraMap_powerSeries (f : A⟦X⟧) :
    (algebraMap A⟦X⟧ (TateBranchSeries A m) f).val = tateRecJSubstAlgHom A m f := by
  rfl

@[simp]
theorem val_smul_powerSeries (f : A⟦X⟧) (x : TateBranchSeries A m) :
    (f • x).val = tateRecJSubstAlgHom A m f * x.val := by
  rfl

/-- Uniformizer `v = ⟨PowerSeries.X⟩` of `TateBranchSeries A m`. -/
def var (A : Type*) [CommRing A] (m : ℕ) [NeZero m] : TateBranchSeries A m :=
  ⟨PowerSeries.X⟩

end TateBranchSeries

/-- Explicit `A⟦t⟧`-basis `{1, v, …, v^{m - 1}}` of `TateBranchSeries A m`. -/
noncomputable def tateBranchBasis (A : Type*) [CommRing A] (m : ℕ) [NeZero m] :
    Module.Basis (Fin m) A⟦X⟧ (TateBranchSeries A m) :=
  let eqR := tateRecJEquiv A
  let reprExp (f : A⟦X⟧) : Fin m →₀ A⟦X⟧ :=
    Finsupp.equivFunOnFinite.symm fun i : Fin m ↦
      PowerSeries.mk fun k ↦ PowerSeries.coeff (k * m + (i : ℕ)) f
  have hrepr : ∀ (f : A⟦X⟧) (i : Fin m) (k : ℕ),
      PowerSeries.coeff k (reprExp f i) = PowerSeries.coeff (k * m + (i : ℕ)) f := fun f i k ↦ by
    change PowerSeries.coeff k (PowerSeries.mk fun j ↦ PowerSeries.coeff (j * m + (i : ℕ)) f) = _
    exact PowerSeries.coeff_mk k _
  have hmul_exp : ∀ (a f : A⟦X⟧) (i : Fin m),
      reprExp (PowerSeries.expand m (NeZero.ne m) a * f) i = a * reprExp f i := fun a f i ↦ by
    ext n
    rw [hrepr, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y ↦ PowerSeries.coeff x (PowerSeries.expand m (NeZero.ne m) a) *
          PowerSeries.coeff y f),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y ↦ PowerSeries.coeff x a * PowerSeries.coeff y (reprExp f i))]
    have hsum :
        ∑ k ∈ Finset.range (n * m + (i : ℕ) + 1),
          PowerSeries.coeff k (PowerSeries.expand m (NeZero.ne m) a) *
            PowerSeries.coeff (n * m + (i : ℕ) - k) f =
        ∑ j ∈ Finset.range (n + 1),
          PowerSeries.coeff j a * PowerSeries.coeff ((n - j) * m + (i : ℕ)) f := by
      have hfilt :
          ∑ k ∈ Finset.range (n * m + (i : ℕ) + 1),
            PowerSeries.coeff k (PowerSeries.expand m (NeZero.ne m) a) *
              PowerSeries.coeff (n * m + (i : ℕ) - k) f =
          ∑ k ∈ (Finset.range (n * m + (i : ℕ) + 1)).filter (m ∣ ·),
            PowerSeries.coeff k (PowerSeries.expand m (NeZero.ne m) a) *
              PowerSeries.coeff (n * m + (i : ℕ) - k) f := by
        symm
        refine Finset.sum_filter_of_ne fun k _ hne ↦ ?_
        by_contra hnd
        exact hne (by rw [PowerSeries.coeff_expand, ite_eq_right_iff.mpr (fun h ↦ (hnd h).elim),
          zero_mul])
      rw [hfilt]
      symm
      refine Finset.sum_nbij' (fun j ↦ j * m) (fun k ↦ k / m) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter, Finset.mem_range]
        have hle : j * m ≤ n * m :=
          Nat.mul_le_mul_right m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        exact ⟨by omega, dvd_mul_left m j⟩
      · intro k hk
        rw [Finset.mem_filter, Finset.mem_range] at hk
        rw [Finset.mem_range]
        have hpos : 0 < m := NeZero.pos m
        have hk1 : k ≤ n * m + (i : ℕ) := Nat.lt_succ_iff.mp hk.1
        have hk2 : k / m ≤ n := by
          rw [Nat.div_le_iff_le_mul_add_pred hpos, mul_comm m n]
          have hi : (i : ℕ) ≤ m - 1 := Nat.le_sub_one_of_lt i.2
          omega
        omega
      · intro j _; exact Nat.mul_div_cancel j (NeZero.pos m)
      · intro k hk
        exact Nat.div_mul_cancel (Finset.mem_filter.mp hk).2
      · intro j hj
        rw [PowerSeries.coeff_expand, ite_eq_left_iff.mpr (fun h ↦ (h (dvd_mul_left m j)).elim),
          Nat.mul_div_cancel j (NeZero.pos m)]
        congr 2
        have hle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [Nat.sub_mul, ← Nat.sub_add_comm (Nat.mul_le_mul_right m hle)]
    exact hsum.trans (Finset.sum_congr rfl fun j _ ↦ by rw [hrepr])
  have hleft_exp : ∀ f : A⟦X⟧,
      ∑ i : Fin m, PowerSeries.expand m (NeZero.ne m) (reprExp f i) *
        PowerSeries.X ^ (i : ℕ) = f := fun f ↦ by
    ext n
    rw [map_sum]
    have hpos : 0 < m := NeZero.pos m
    have hterm : ∀ i : Fin m,
        PowerSeries.coeff n
          (PowerSeries.expand m (NeZero.ne m) (reprExp f i) * PowerSeries.X ^ (i : ℕ)) =
        if i = ⟨n % m, Nat.mod_lt n hpos⟩ then PowerSeries.coeff n f else 0 := fun i ↦ by
      rw [mul_comm, PowerSeries.coeff_X_pow_mul']
      split_ifs with h1 h2 h2
      · rw [PowerSeries.coeff_expand]
        have hEq : (i : ℕ) = n % m := congrArg Fin.val h2
        have hdm : m * (n / m) + n % m = n := Nat.div_add_mod n m
        have hsub : n - (i : ℕ) = (n / m) * m := by
          have : (n / m) * m + (i : ℕ) = n := by rw [mul_comm, hEq, hdm]
          omega
        rw [hsub, ite_eq_left_iff.mpr (fun h ↦ (h (dvd_mul_left m (n / m))).elim),
          Nat.mul_div_cancel (n / m) hpos, hrepr, hEq, mul_comm, hdm]
      · rw [PowerSeries.coeff_expand]
        have hnd : ¬ m ∣ n - (i : ℕ) := by
          intro ⟨q, hq⟩
          apply h2
          apply Fin.ext
          have hn : n = m * q + (i : ℕ) := by omega
          change (i : ℕ) = n % m
          rw [hn, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt i.2]
        exact ite_eq_right_iff.mpr fun h ↦ (hnd h).elim
      · exfalso
        have hEq : (i : ℕ) = n % m := congrArg Fin.val h2
        have := Nat.mod_le n m
        omega
      · rfl
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_ite_eq' Finset.univ]
    simp
  have hright_exp : ∀ (c : Fin m →₀ A⟦X⟧) (i : Fin m),
      reprExp (∑ j : Fin m, PowerSeries.expand m (NeZero.ne m) (c j) *
        PowerSeries.X ^ (j : ℕ)) i = c i := fun c i ↦ by
    ext k
    rw [hrepr, map_sum]
    have hpos : 0 < m := NeZero.pos m
    have hterm : ∀ j : Fin m,
        PowerSeries.coeff (k * m + (i : ℕ))
          (PowerSeries.expand m (NeZero.ne m) (c j) * PowerSeries.X ^ (j : ℕ)) =
        if j = i then PowerSeries.coeff k (c i) else 0 := fun j ↦ by
      rw [mul_comm (PowerSeries.expand m (NeZero.ne m) (c j)), PowerSeries.coeff_X_pow_mul']
      split_ifs with h1 h2 h2
      · subst h2
        rw [Nat.add_sub_cancel, PowerSeries.coeff_expand,
          ite_eq_left_iff.mpr (fun h ↦ (h (dvd_mul_left m k)).elim),
          Nat.mul_div_cancel k hpos]
      · rw [PowerSeries.coeff_expand]
        have hnd : ¬ m ∣ k * m + (i : ℕ) - (j : ℕ) := by
          intro ⟨q, hq⟩
          apply h2
          apply Fin.ext
          have hmod := congrArg (· % m) (show k * m + (i : ℕ) = m * q + (j : ℕ) by omega)
          rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_left,
            Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at hmod
          exact hmod.symm
        exact ite_eq_right_iff.mpr fun h ↦ (hnd h).elim
      · subst h2; omega
      · rfl
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_eq' Finset.univ]
    simp
  let e : TateBranchSeries A m ≃ₗ[A⟦X⟧] (Fin m →₀ A⟦X⟧) :=
    { toFun := fun x ↦ (reprExp x.val).mapRange eqR.symm (map_zero _)
      map_add' := fun x y ↦ by
        refine Finsupp.ext fun i ↦ ?_
        simp only [Finsupp.mapRange_apply, Finsupp.add_apply, TateBranchSeries.val_add]
        have hadd : reprExp (x.val + y.val) i = reprExp x.val i + reprExp y.val i := by
          ext k
          rw [map_add, hrepr, hrepr, hrepr, map_add]
        rw [hadd, map_add]
      map_smul' := fun a x ↦ by
        refine Finsupp.ext fun i ↦ ?_
        simp only [Finsupp.mapRange_apply, RingHom.id_apply, Finsupp.coe_smul, Pi.smul_apply,
          smul_eq_mul, TateBranchSeries.val_smul_powerSeries]
        rw [tateRecJSubstAlgHom_eq_expand_comp]
        change eqR.symm (reprExp (PowerSeries.expand m (NeZero.ne m) (eqR a) * x.val) i) = _
        rw [hmul_exp, map_mul, AlgEquiv.symm_apply_apply]
      invFun := fun c ↦
        ⟨∑ i : Fin m, PowerSeries.expand m (NeZero.ne m) (eqR (c i)) * PowerSeries.X ^ (i : ℕ)⟩
      left_inv := fun x ↦ by
        apply TateBranchSeries.ext
        have h1 : ∀ i : Fin m, eqR (((reprExp x.val).mapRange eqR.symm (map_zero _)) i) =
            reprExp x.val i := fun i ↦ by
          simp [Finsupp.mapRange_apply]
        simpa only [h1] using hleft_exp x.val
      right_inv := fun c ↦ by
        refine Finsupp.ext fun i ↦ ?_
        simp only [Finsupp.mapRange_apply]
        have h1 := hright_exp (c.mapRange eqR (map_zero _)) i
        simp only [Finsupp.mapRange_apply] at h1
        rw [h1, AlgEquiv.symm_apply_apply] }
  ⟨e⟩

@[simp]
theorem tateBranchBasis_apply (A : Type*) [CommRing A] (m : ℕ) [NeZero m] (i : Fin m) :
    tateBranchBasis A m i = (TateBranchSeries.var A m) ^ (i : ℕ) := by
  apply TateBranchSeries.ext
  change ∑ j : Fin m, PowerSeries.expand m (NeZero.ne m)
      (tateRecJEquiv A (Finsupp.single i (1 : A⟦X⟧) j)) * PowerSeries.X ^ (j : ℕ) =
    PowerSeries.X ^ (i : ℕ)
  have hterm : ∀ j : Fin m,
      PowerSeries.expand m (NeZero.ne m) (tateRecJEquiv A (Finsupp.single i (1 : A⟦X⟧) j)) *
        PowerSeries.X ^ (j : ℕ) =
      if j = i then PowerSeries.X ^ (i : ℕ) else 0 := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp
    · rw [Finsupp.single_eq_of_ne hji, ite_eq_right_iff.mpr (fun h ↦ (hji h).elim),
        map_zero, map_zero, zero_mul]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_eq' Finset.univ]
  simp

/-- `TateBranchSeries A m` is free and finite over `A⟦X⟧`. -/
instance instModuleFreeTateBranchSeries (A : Type*) [CommRing A] (m : ℕ) [NeZero m] :
    Module.Free A⟦X⟧ (TateBranchSeries A m) :=
  Module.Free.of_basis (tateBranchBasis A m)

instance instModuleFiniteTateBranchSeries (A : Type*) [CommRing A] (m : ℕ) [NeZero m] :
    Module.Finite A⟦X⟧ (TateBranchSeries A m) :=
  Module.Finite.of_basis (tateBranchBasis A m)

/-- Projection onto the `0`-th basis coordinate `TateBranchSeries A m →ₗ[A⟦X⟧] A⟦X⟧` satisfying
`tateBranchProj0 A m 1 = 1`. -/
noncomputable def tateBranchProj0 (A : Type*) [CommRing A] (m : ℕ) [NeZero m] :
    TateBranchSeries A m →ₗ[A⟦X⟧] A⟦X⟧ :=
  (tateBranchBasis A m).coord ⟨0, NeZero.pos m⟩

@[simp]
theorem tateBranchProj0_one (A : Type*) [CommRing A] (m : ℕ) [NeZero m] :
    tateBranchProj0 A m 1 = 1 := by
  have h1 : (1 : TateBranchSeries A m) = tateBranchBasis A m ⟨0, NeZero.pos m⟩ := by
    rw [tateBranchBasis_apply, pow_zero]
  rw [h1, tateBranchProj0, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same]

/-- Base-change homomorphism `TateBranchSeries A m →ₐ[A⟦X⟧] TateBranchSeries B m` along
`φ : A →+* B`. -/
noncomputable def tateBranchMap {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (m : ℕ) [NeZero m] :
    let _ : Algebra A⟦X⟧ B⟦X⟧ := (PowerSeries.map φ).toAlgebra
    let _ : Algebra A⟦X⟧ (TateBranchSeries B m) :=
      ((algebraMap B⟦X⟧ (TateBranchSeries B m)).comp (PowerSeries.map φ)).toAlgebra
    TateBranchSeries A m →ₐ[A⟦X⟧] TateBranchSeries B m :=
  let _ : Algebra A⟦X⟧ B⟦X⟧ := (PowerSeries.map φ).toAlgebra
  let _ : Algebra A⟦X⟧ (TateBranchSeries B m) :=
    ((algebraMap B⟦X⟧ (TateBranchSeries B m)).comp (PowerSeries.map φ)).toAlgebra
  { toFun := fun x ↦ ⟨PowerSeries.map φ x.val⟩
    map_one' := TateBranchSeries.ext (map_one _)
    map_mul' := fun _ _ ↦ TateBranchSeries.ext (map_mul _ _ _)
    map_zero' := TateBranchSeries.ext (map_zero _)
    map_add' := fun _ _ ↦ TateBranchSeries.ext (map_add _ _ _)
    commutes' := fun f ↦ TateBranchSeries.ext (map_tateRecJSubstAlgHom φ m f) }

/-- Base-change isomorphism `B⟦X⟧ ⊗[A⟦X⟧] TateBranchSeries A m ≃ₐ[B⟦X⟧] TateBranchSeries B m` along
any ring homomorphism `φ : A →+* B`. -/
noncomputable def tateBranchBaseChangeEquiv {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (m : ℕ) [NeZero m] :
    let _ : Algebra A⟦X⟧ B⟦X⟧ := (PowerSeries.map φ).toAlgebra
    B⟦X⟧ ⊗[A⟦X⟧] TateBranchSeries A m ≃ₐ[B⟦X⟧] TateBranchSeries B m := by
  let _ : Algebra A⟦X⟧ B⟦X⟧ := (PowerSeries.map φ).toAlgebra
  let _ : Algebra A⟦X⟧ (TateBranchSeries B m) :=
    ((algebraMap B⟦X⟧ (TateBranchSeries B m)).comp (PowerSeries.map φ)).toAlgebra
  have _ : IsScalarTower A⟦X⟧ B⟦X⟧ (TateBranchSeries B m) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let f : B⟦X⟧ ⊗[A⟦X⟧] TateBranchSeries A m →ₐ[B⟦X⟧] TateBranchSeries B m :=
    Algebra.TensorProduct.lift (Algebra.ofId B⟦X⟧ (TateBranchSeries B m))
      (tateBranchMap φ m) (fun _ _ ↦ Commute.all _ _)
  have hbij : Function.Bijective f := by
    let b1 : Module.Basis (Fin m) B⟦X⟧ (B⟦X⟧ ⊗[A⟦X⟧] TateBranchSeries A m) :=
      (tateBranchBasis A m).baseChange B⟦X⟧
    let b2 : Module.Basis (Fin m) B⟦X⟧ (TateBranchSeries B m) := tateBranchBasis B m
    have hmap : ∀ i : Fin m, f.toLinearMap (b1 i) = b2 i := fun i ↦ by
      simp only [AlgHom.toLinearMap_apply, b1, b2, Module.Basis.baseChange_apply]
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, tateBranchBasis_apply,
        tateBranchBasis_apply]
      apply TateBranchSeries.ext
      change PowerSeries.map φ (PowerSeries.X ^ (i : ℕ)) = PowerSeries.X ^ (i : ℕ)
      rw [map_pow, PowerSeries.map_X]
    have hEq : f.toLinearMap = (b1.equiv b2 (Equiv.refl (Fin m))).toLinearMap := by
      apply b1.ext
      intro i
      rw [hmap i]
      simp
    have : Function.Bijective f.toLinearMap := hEq ▸ (b1.equiv b2 (Equiv.refl (Fin m))).bijective
    exact this
  exact AlgEquiv.ofBijective f hbij

@[simp]
theorem tateBranchBaseChangeEquiv_tmul {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (m : ℕ) [NeZero m] (g : B⟦X⟧) (x : TateBranchSeries A m) :
    let _ : Algebra A⟦X⟧ B⟦X⟧ := (PowerSeries.map φ).toAlgebra
    (tateBranchBaseChangeEquiv φ m (g ⊗ₜ[A⟦X⟧] x)).val =
      tateRecJSubstAlgHom B m g * PowerSeries.map φ x.val := by
  let _ : Algebra A⟦X⟧ B⟦X⟧ := (PowerSeries.map φ).toAlgebra
  let _ : Algebra A⟦X⟧ (TateBranchSeries B m) :=
    ((algebraMap B⟦X⟧ (TateBranchSeries B m)).comp (PowerSeries.map φ)).toAlgebra
  have _ : IsScalarTower A⟦X⟧ B⟦X⟧ (TateBranchSeries B m) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  change (Algebra.TensorProduct.lift (Algebra.ofId B⟦X⟧ (TateBranchSeries B m))
      (tateBranchMap φ m) (fun _ _ ↦ Commute.all _ _) (g ⊗ₜ[A⟦X⟧] x)).val = _
  rw [Algebra.TensorProduct.lift_tmul]
  rfl

end PowerSeriesBasis

/-! ### Section 2: Punctured Tate Disc and Vandermonde Kummer Splitting -/

section VandermondeSplitting

/-- Wrapper type representing `PowerSeriesLoc A = A⟦u⟧[1/u]` as an `A⟦t⟧`-algebra via
`t ↦ algebraMap (tateRecJPowerSeries A L) = (tateCurveOverLoc A L).j⁻¹` and as a
`TateBranchSeries A L`-algebra via `algebraMap A⟦u⟧ (PowerSeriesLoc A)`. -/
@[ext]
structure TatePuncturedDisc (A : Type*) [CommRing A] (L : ℕ) [NeZero L] where
  /-- Underlying element of the localized power series ring `PowerSeriesLoc A`. -/
  val : PowerSeriesLoc A

namespace TatePuncturedDisc

variable {A : Type*} [CommRing A] {L : ℕ} [NeZero L]

instance : Zero (TatePuncturedDisc A L) := ⟨⟨0⟩⟩

instance : One (TatePuncturedDisc A L) := ⟨⟨1⟩⟩

instance : Add (TatePuncturedDisc A L) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

instance : Neg (TatePuncturedDisc A L) := ⟨fun x ↦ ⟨-x.val⟩⟩

instance : Sub (TatePuncturedDisc A L) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

instance : Mul (TatePuncturedDisc A L) := ⟨fun x y ↦ ⟨x.val * y.val⟩⟩

instance : NatCast (TatePuncturedDisc A L) := ⟨fun n ↦ ⟨n⟩⟩

instance : IntCast (TatePuncturedDisc A L) := ⟨fun n ↦ ⟨n⟩⟩

instance : Pow (TatePuncturedDisc A L) ℕ := ⟨fun x n ↦ ⟨x.val ^ n⟩⟩

instance : SMul ℕ (TatePuncturedDisc A L) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

instance : SMul ℤ (TatePuncturedDisc A L) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

instance : CommRing (TatePuncturedDisc A L) :=
  Function.Injective.commRing TatePuncturedDisc.val (fun _ _ h ↦ TatePuncturedDisc.ext h)
    rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Ring equivalence `TatePuncturedDisc A L ≃+* PowerSeriesLoc A`. -/
def toLocEquiv (A : Type*) [CommRing A] (L : ℕ) [NeZero L] :
    TatePuncturedDisc A L ≃+* PowerSeriesLoc A where
  toFun := TatePuncturedDisc.val
  invFun := TatePuncturedDisc.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp]
theorem toLocEquiv_apply (A : Type*) [CommRing A] (L : ℕ) [NeZero L]
    (x : TatePuncturedDisc A L) :
    toLocEquiv A L x = x.val := by
  rfl

@[simp]
theorem toLocEquiv_symm_val (A : Type*) [CommRing A] (L : ℕ) [NeZero L]
    (x : TatePuncturedDisc A L) :
    (toLocEquiv A L).symm x.val = x := by
  rfl

@[simp]
theorem val_toLocEquiv_symm (A : Type*) [CommRing A] (L : ℕ) [NeZero L]
    (z : PowerSeriesLoc A) :
    ((toLocEquiv A L).symm z).val = z := by
  rfl

@[simp]
theorem val_mul (x y : TatePuncturedDisc A L) : (x * y).val = x.val * y.val := by
  rfl

@[simp]
theorem val_add (x y : TatePuncturedDisc A L) : (x + y).val = x.val + y.val := by
  rfl

@[simp]
theorem val_one : (1 : TatePuncturedDisc A L).val = 1 := by
  rfl

@[simp]
theorem val_zero : (0 : TatePuncturedDisc A L).val = 0 := by
  rfl

/-- `TateBranchSeries A L`-algebra structure via `A⟦u⟧ → PowerSeriesLoc A`. -/
noncomputable instance instAlgebraBranch (A : Type*) [CommRing A] (L : ℕ) [NeZero L] :
    Algebra (TateBranchSeries A L) (TatePuncturedDisc A L) :=
  ((toLocEquiv A L).symm.toRingHom.comp
    ((algebraMap A⟦X⟧ (PowerSeriesLoc A)).comp
      (TateBranchSeries.toPowerSeriesEquiv A L).toRingHom)).toAlgebra

/-- `A⟦t⟧`-algebra structure sending `t ↦ algebraMap (tateRecJPowerSeries A L)`. -/
noncomputable instance instAlgebraPowerSeries (A : Type*) [CommRing A] (L : ℕ) [NeZero L] :
    Algebra A⟦X⟧ (TatePuncturedDisc A L) :=
  ((algebraMap (TateBranchSeries A L) (TatePuncturedDisc A L)).comp
    (algebraMap A⟦X⟧ (TateBranchSeries A L))).toAlgebra

instance instIsScalarTowerPowerSeriesBranch (A : Type*) [CommRing A] (L : ℕ) [NeZero L] :
    IsScalarTower A⟦X⟧ (TateBranchSeries A L) (TatePuncturedDisc A L) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- Base `A`-algebra structure compatible with `A → A⟦X⟧ → TatePuncturedDisc A L`. -/
noncomputable instance instAlgebraBase (A : Type*) [CommRing A] (L : ℕ) [NeZero L] :
    Algebra A (TatePuncturedDisc A L) :=
  ((algebraMap A⟦X⟧ (TatePuncturedDisc A L)).comp PowerSeries.C).toAlgebra

instance instIsScalarTowerBase (A : Type*) [CommRing A] (L : ℕ) [NeZero L] :
    IsScalarTower A A⟦X⟧ (TatePuncturedDisc A L) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

@[simp]
theorem val_algebraMap_branch (x : TateBranchSeries A L) :
    (algebraMap (TateBranchSeries A L) (TatePuncturedDisc A L) x).val =
      algebraMap A⟦X⟧ (PowerSeriesLoc A) x.val := by
  rfl

@[simp]
theorem val_algebraMap_powerSeries (f : A⟦X⟧) :
    (algebraMap A⟦X⟧ (TatePuncturedDisc A L) f).val =
      algebraMap A⟦X⟧ (PowerSeriesLoc A) (tateRecJSubstAlgHom A L f) := by
  rfl

/-- `TatePuncturedDisc A L` is a localization of `TateBranchSeries A L` away from
`algebraMap A⟦X⟧ (TateBranchSeries A L) PowerSeries.X`, since
`tateRecJPowerSeries A L = u^L * unit`. -/
theorem isLocalization_away_t (A : Type*) [CommRing A] (L : ℕ) [NeZero L] :
    IsLocalization.Away (algebraMap A⟦X⟧ (TateBranchSeries A L) PowerSeries.X)
      (TatePuncturedDisc A L) := by
  obtain ⟨u, hu⟩ := exists_unit_tateRecJPowerSeries A L
  let tB : TateBranchSeries A L := algebraMap A⟦X⟧ (TateBranchSeries A L) PowerSeries.X
  have htB_val : tB.val = PowerSeries.X ^ L * (u : A⟦X⟧) := by
    change tateRecJSubstAlgHom A L PowerSeries.X = _
    rw [tateRecJSubstAlgHom_X, hu]
  have hXu : IsUnit (algebraMap A⟦X⟧ (PowerSeriesLoc A) PowerSeries.X) :=
    IsLocalization.Away.algebraMap_isUnit (S := PowerSeriesLoc A) (PowerSeries.X : A⟦X⟧)
  have hu_loc : IsUnit (algebraMap A⟦X⟧ (PowerSeriesLoc A) (u : A⟦X⟧)) :=
    u.isUnit.map (algebraMap A⟦X⟧ (PowerSeriesLoc A))
  have ht_unit : IsUnit (algebraMap (TateBranchSeries A L) (TatePuncturedDisc A L) tB) := by
    have hval : IsUnit ((algebraMap (TateBranchSeries A L) (TatePuncturedDisc A L) tB).val) := by
      rw [val_algebraMap_branch, htB_val, map_mul, map_pow]
      exact (hXu.pow L).mul hu_loc
    exact hval.map (toLocEquiv A L).symm.toRingHom
  refine ⟨fun ⟨_, n, hn⟩ ↦ ?_, fun z ↦ ?_, fun {x y} hxy ↦ ?_⟩
  · subst hn; rw [map_pow]; exact ht_unit.pow n
  · obtain ⟨⟨f, ⟨s, k, rfl⟩⟩, hf⟩ :=
      IsLocalization.surj (Submonoid.powers (PowerSeries.X : A⟦X⟧)) z.val
    let g : TateBranchSeries A L :=
      ⟨f * PowerSeries.X ^ (k * L - k) * (u : A⟦X⟧) ^ k⟩
    refine ⟨⟨g, ⟨tB ^ k, k, rfl⟩⟩, ?_⟩
    apply TatePuncturedDisc.ext
    change z.val * algebraMap A⟦X⟧ (PowerSeriesLoc A) (tB.val ^ k) =
      algebraMap A⟦X⟧ (PowerSeriesLoc A) g.val
    have hle : k ≤ k * L := Nat.le_mul_of_pos_right k (NeZero.pos L)
    have hpow : tB.val ^ k = PowerSeries.X ^ (k * L) * (u : A⟦X⟧) ^ k := by
      rw [htB_val, mul_pow, ← pow_mul, mul_comm L k]
    have hsplit : (PowerSeries.X : A⟦X⟧) ^ (k * L) =
        PowerSeries.X ^ k * PowerSeries.X ^ (k * L - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    have hmul : algebraMap A⟦X⟧ (PowerSeriesLoc A) (tB.val ^ k) =
        algebraMap A⟦X⟧ (PowerSeriesLoc A) (PowerSeries.X ^ k) *
          algebraMap A⟦X⟧ (PowerSeriesLoc A) (PowerSeries.X ^ (k * L - k) * (u : A⟦X⟧) ^ k) := by
      rw [hpow, hsplit, mul_assoc, map_mul]
    rw [hmul, ← mul_assoc, hf, ← map_mul]
    congr 1
    change f * (PowerSeries.X ^ (k * L - k) * (u : A⟦X⟧) ^ k) =
      f * PowerSeries.X ^ (k * L - k) * (u : A⟦X⟧) ^ k
    ring
  · have hval : algebraMap A⟦X⟧ (PowerSeriesLoc A) x.val =
        algebraMap A⟦X⟧ (PowerSeriesLoc A) y.val :=
      congrArg TatePuncturedDisc.val hxy
    obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
      IsLocalization.exists_of_eq (M := Submonoid.powers (PowerSeries.X : A⟦X⟧)) hval
    have hk' : (PowerSeries.X : A⟦X⟧) ^ k * x.val = PowerSeries.X ^ k * y.val := hk
    refine ⟨⟨tB ^ k, k, rfl⟩, TateBranchSeries.ext ?_⟩
    change tB.val ^ k * x.val = tB.val ^ k * y.val
    have hle : k ≤ k * L := Nat.le_mul_of_pos_right k (NeZero.pos L)
    have hpow : tB.val ^ k =
        (PowerSeries.X ^ (k * L - k) * (u : A⟦X⟧) ^ k) * PowerSeries.X ^ k := by
      rw [htB_val, mul_pow, ← pow_mul, mul_comm L k]
      have hsplit : (PowerSeries.X : A⟦X⟧) ^ (k * L) =
          PowerSeries.X ^ (k * L - k) * PowerSeries.X ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hsplit]
      ring
    rw [hpow, mul_assoc, mul_assoc, hk']
    ring

end TatePuncturedDisc

/-- `PowerSeries.rescale (cycloZeta L ^ k.val)` fixes the image of `PowerSeries.expand L`. -/
theorem rescale_cycloZeta_expand (L : ℕ) [NeZero L] (k : ZMod L) (g : (CycloBase L)⟦X⟧) :
    PowerSeries.rescale (cycloZeta L ^ k.val) (PowerSeries.expand L (NeZero.ne L) g) =
      PowerSeries.expand L (NeZero.ne L) g := by
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_expand]
  split_ifs with hn
  · obtain ⟨q, rfl⟩ := hn
    have hpow : (cycloZeta L ^ k.val) ^ (L * q) = 1 := by
      rw [← pow_mul, mul_left_comm, pow_mul, pow_mul,
        (isPrimitiveRoot_cycloZeta L).pow_eq_one, one_pow, one_pow]
    rw [hpow, one_mul]
  · simp

/-- For each cusp `c : CuspIndex L` and `k : ZMod L`, the `D⟦t⟧`-algebra homomorphism
`TateBranchSeries D (cuspWidth c) →ₐ[D⟦X⟧] TatePuncturedDisc D L` given by `v ↦ (ζ^k u)^s`. -/
noncomputable def cuspBranchToDiscHom (L : ℕ) [NeZero L] (c : CuspIndex L) (k : ZMod L) :
    have : NeZero (cuspWidth c : ℕ) := ⟨(cuspWidth c).ne_zero⟩
    TateBranchSeries (CycloBase L) (cuspWidth c : ℕ) →ₐ[(CycloBase L)⟦X⟧]
      TatePuncturedDisc (CycloBase L) L :=
  let D := CycloBase L
  let d : ℕ := cuspWidth c
  let s : ℕ := cuspStabCard c
  let _ : NeZero d := ⟨(cuspWidth c).ne_zero⟩
  let _ : NeZero s := ⟨(cuspStabCard c).ne_zero⟩
  let φ : D⟦X⟧ →+* PowerSeriesLoc D :=
    ((rescaleLocAut L k).toRingHom.comp (expandLoc (A := D) s)).comp
      (algebraMap D⟦X⟧ (PowerSeriesLoc D))
  { toFun := fun x ↦ ⟨φ x.val⟩
    map_one' := TatePuncturedDisc.ext (map_one φ)
    map_mul' := fun x y ↦ TatePuncturedDisc.ext (map_mul φ x.val y.val)
    map_zero' := TatePuncturedDisc.ext (map_zero φ)
    map_add' := fun x y ↦ TatePuncturedDisc.ext (map_add φ x.val y.val)
    commutes' := fun f ↦ by
      apply TatePuncturedDisc.ext
      change (rescaleLocAut L k) (expandLoc (A := D) s
        (algebraMap D⟦X⟧ (PowerSeriesLoc D) (tateRecJSubstAlgHom D d f))) =
        algebraMap D⟦X⟧ (PowerSeriesLoc D) (tateRecJSubstAlgHom D L f)
      rw [expandLoc_algebraMap, rescaleLocAut_algebraMap,
        tateRecJSubstAlgHom_eq_expand_comp D d, tateRecJSubstAlgHom_eq_expand_comp D L]
      simp only [AlgHom.comp_apply]
      rw [← PowerSeries.expand_mul (p := s) (q := d) (NeZero.ne s) (NeZero.ne d)]
      have hsd : s * d = L := (mul_comm s d).trans (cuspWidth_mul_cuspStabCard c)
      have hexp : ∀ {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0), m = n →
          ∀ g : D⟦X⟧, PowerSeries.expand m hm g = PowerSeries.expand n hn g := by
        rintro m n _ _ rfl _; rfl
      rw [hexp (mul_ne_zero (NeZero.ne s) (NeZero.ne d)) (NeZero.ne L) hsd,
        rescale_cycloZeta_expand] }

theorem cuspBranchToDiscHom_val (L : ℕ) [NeZero L] (c : CuspIndex L) (k : ZMod L)
    (x : @TateBranchSeries (CycloBase L) _ (cuspWidth c : ℕ) ⟨(cuspWidth c).ne_zero⟩) :
    let _ : NeZero (cuspWidth c : ℕ) := ⟨(cuspWidth c).ne_zero⟩
    let _ : NeZero (cuspStabCard c : ℕ) := ⟨(cuspStabCard c).ne_zero⟩
    (cuspBranchToDiscHom L c k x).val =
      rescaleLocAut L k (expandLoc (cuspStabCard c : ℕ)
        (algebraMap (CycloBase L)⟦X⟧ (PowerSeriesLoc (CycloBase L)) x.val)) := by
  rfl

/-- Explicit image of `v^i` under `cuspBranchToDiscHom L c (j : ZMod L)` for `j : Fin d`. -/
theorem cuspBranchToDiscHom_var_pow (L : ℕ) [NeZero L] (c : CuspIndex L)
    (j i : Fin (cuspWidth c : ℕ)) :
    let D := CycloBase L
    let _ : NeZero (cuspWidth c : ℕ) := ⟨(cuspWidth c).ne_zero⟩
    let s : ℕ := cuspStabCard c
    let ζS : TatePuncturedDisc D L := algebraMap D (TatePuncturedDisc D L) (cycloZeta L)
    let uS : TatePuncturedDisc D L := ⟨algebraMap D⟦X⟧ (PowerSeriesLoc D) PowerSeries.X⟩
    cuspBranchToDiscHom L c ((j : ℕ) : ZMod L) ((TateBranchSeries.var D (cuspWidth c : ℕ)) ^
        (i : ℕ)) =
      ((ζS ^ s) ^ (j : ℕ)) ^ (i : ℕ) * (uS ^ s) ^ (i : ℕ) := by
  dsimp only
  let D := CycloBase L
  let d : ℕ := cuspWidth c
  let s : ℕ := cuspStabCard c
  let _ : NeZero d := ⟨(cuspWidth c).ne_zero⟩
  let _ : NeZero s := ⟨(cuspStabCard c).ne_zero⟩
  rw [map_pow, ← mul_pow]
  congr 1
  apply TatePuncturedDisc.ext
  rw [cuspBranchToDiscHom_val]
  have hζ_val : (algebraMap D (TatePuncturedDisc D L) (cycloZeta L)).val =
      algebraMap D⟦X⟧ (PowerSeriesLoc D) (PowerSeries.C (cycloZeta L)) := by
    change algebraMap D⟦X⟧ (PowerSeriesLoc D)
      (tateRecJSubstAlgHom D L (PowerSeries.C (cycloZeta L))) = _
    congr 1
    exact (tateRecJSubstAlgHom D L).commutes (cycloZeta L)
  have hrhs : (((algebraMap D (TatePuncturedDisc D L) (cycloZeta L) ^ s) ^ (j : ℕ)) *
      (⟨algebraMap D⟦X⟧ (PowerSeriesLoc D) PowerSeries.X⟩ : TatePuncturedDisc D L) ^ s).val =
      (algebraMap D⟦X⟧ (PowerSeriesLoc D) (PowerSeries.C (cycloZeta L)) ^ s) ^ (j : ℕ) *
        (algebraMap D⟦X⟧ (PowerSeriesLoc D) PowerSeries.X) ^ s := by
    change ((algebraMap D (TatePuncturedDisc D L) (cycloZeta L)).val ^ s) ^ (j : ℕ) *
      (algebraMap D⟦X⟧ (PowerSeriesLoc D) PowerSeries.X) ^ s = _
    rw [hζ_val]
  rw [hrhs]
  change rescaleLocAut L ((j : ℕ) : ZMod L)
      (expandLoc s (algebraMap D⟦X⟧ (PowerSeriesLoc D) PowerSeries.X)) = _
  rw [expandLoc_algebraMap, PowerSeries.expand_X, rescaleLocAut_algebraMap,
    map_pow, PowerSeries.rescale_X]
  have hdL : d ≤ L := by
    have hds := cuspWidth_mul_cuspStabCard c
    have hs : 1 ≤ s := (cuspStabCard c).pos
    nlinarith
  have hjL : (j : ℕ) < L := lt_of_lt_of_le j.2 hdL
  have hjval : (((j : ℕ) : ZMod L)).val = (j : ℕ) := ZMod.val_natCast_of_lt hjL
  rw [hjval, mul_pow, map_mul, map_pow, map_pow, map_pow, map_pow, ← pow_mul, ← pow_mul,
    mul_comm (j : ℕ) s]

private theorem tateBranch_tensor_disc_bijective (L : ℕ) [NeZero L] (c : CuspIndex L) :
    let D := CycloBase L
    let S := TatePuncturedDisc D L
    let _ : NeZero (cuspWidth c : ℕ) := ⟨(cuspWidth c).ne_zero⟩
    Function.Bijective
      (AlgHom.pi fun j : Fin (cuspWidth c : ℕ) ↦
        Algebra.TensorProduct.lift (AlgHom.id S S) (cuspBranchToDiscHom L c ((j : ℕ) : ZMod L))
          (fun _ _ ↦ Commute.all _ _)) := by
  let D := CycloBase L
  let S := TatePuncturedDisc D L
  let d : ℕ := cuspWidth c
  let s : ℕ := cuspStabCard c
  let _ : NeZero d := ⟨(cuspWidth c).ne_zero⟩
  let φ : S ⊗[D⟦X⟧] TateBranchSeries D d →ₐ[S] (Fin d → S) :=
    AlgHom.pi fun j ↦
      Algebra.TensorProduct.lift (AlgHom.id S S) (cuspBranchToDiscHom L c ((j : ℕ) : ZMod L))
        (fun _ _ ↦ Commute.all _ _)
  let b1 : Module.Basis (Fin d) S (S ⊗[D⟦X⟧] TateBranchSeries D d) :=
    (tateBranchBasis D d).baseChange S
  let b2 : Module.Basis (Fin d) S (Fin d → S) := Pi.basisFun S (Fin d)
  let ζS : S := algebraMap D S (cycloZeta L)
  let uS : S := ⟨algebraMap D⟦X⟧ (PowerSeriesLoc D) PowerSeries.X⟩
  let v : Fin d → S := fun j ↦ (ζS ^ s) ^ (j : ℕ)
  let diag : Fin d → S := fun i ↦ (uS ^ s) ^ (i : ℕ)
  let M : Matrix (Fin d) (Fin d) S := Matrix.vandermonde v * Matrix.diagonal diag
  have hM_entry : ∀ j i : Fin d, M j i = v j ^ (i : ℕ) * diag i := fun j i ↦ by
    simp [M, Matrix.mul_diagonal, Matrix.vandermonde_apply]
  have hφ_eq : φ.toLinearMap = Matrix.toLin b1 b2 M := by
    apply b1.ext
    intro i
    funext j
    have hR : Matrix.toLin b1 b2 M (b1 i) j = M j i := by
      rw [Matrix.toLin_self]
      simp [b2, Pi.single_apply]
    rw [hR]
    simp only [AlgHom.toLinearMap_apply, b1, Module.Basis.baseChange_apply]
    change Algebra.TensorProduct.lift (AlgHom.id S S)
      (cuspBranchToDiscHom L c ((j : ℕ) : ZMod L)) (fun _ _ ↦ Commute.all _ _)
      ((1 : S) ⊗ₜ[D⟦X⟧] tateBranchBasis D d i) = M j i
    rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, one_mul, tateBranchBasis_apply,
      cuspBranchToDiscHom_var_pow, hM_entry]
  have huS : IsUnit uS := by
    have hX : IsUnit (algebraMap D⟦X⟧ (PowerSeriesLoc D) PowerSeries.X) :=
      IsLocalization.Away.algebraMap_isUnit (S := PowerSeriesLoc D) (PowerSeries.X : D⟦X⟧)
    exact hX.map (TatePuncturedDisc.toLocEquiv D L).symm.toRingHom
  have hζ_unit : IsUnit (cycloZeta L) :=
    isUnit_iff_exists_inv.mpr ⟨cycloZeta L ^ (L - 1), by
      rw [← pow_succ', Nat.sub_add_cancel (NeZero.pos L), (isPrimitiveRoot_cycloZeta L).pow_eq_one]⟩
  have hdet_vand : IsUnit (Matrix.vandermonde v).det := by
    rw [Matrix.det_vandermonde]
    refine IsUnit.prod_iff.mpr fun i _ ↦ IsUnit.prod_iff.mpr fun j hj ↦ ?_
    have hij : (i : ℕ) < (j : ℕ) := Fin.lt_def.mp (Finset.mem_Ioi.mp hj)
    have hds : d * s = L := cuspWidth_mul_cuspStabCard c
    have hdiff_pos : 0 < s * ((j : ℕ) - (i : ℕ)) :=
      Nat.mul_pos (cuspStabCard c).pos (Nat.sub_pos_of_lt hij)
    have hdiff_lt : s * ((j : ℕ) - (i : ℕ)) < L := by
      have h1 : (j : ℕ) - (i : ℕ) < d := lt_of_le_of_lt (Nat.sub_le _ _) j.2
      calc s * ((j : ℕ) - (i : ℕ)) < s * d := Nat.mul_lt_mul_of_pos_left h1 (cuspStabCard c).pos
        _ = L := (mul_comm s d).trans hds
    have h1sub : IsUnit (1 - cycloZeta L ^ (s * ((j : ℕ) - (i : ℕ)))) :=
      isUnit_one_sub_cycloZeta_pow L hdiff_pos hdiff_lt
    have hD_unit : IsUnit ((cycloZeta L ^ s) ^ (j : ℕ) - (cycloZeta L ^ s) ^ (i : ℕ)) := by
      have hfac : (cycloZeta L ^ s) ^ (j : ℕ) - (cycloZeta L ^ s) ^ (i : ℕ) =
          -(cycloZeta L ^ s) ^ (i : ℕ) * (1 - cycloZeta L ^ (s * ((j : ℕ) - (i : ℕ)))) := by
        have hexp : (cycloZeta L ^ s) ^ (i : ℕ) * cycloZeta L ^ (s * ((j : ℕ) - (i : ℕ))) =
            (cycloZeta L ^ s) ^ (j : ℕ) := by
          rw [← pow_mul, ← pow_add, ← mul_add, Nat.add_sub_cancel' hij.le, pow_mul]
        linear_combination -hexp
      rw [hfac]
      exact (((hζ_unit.pow s).pow (i : ℕ)).neg).mul h1sub
    have hmap := hD_unit.map (algebraMap D S)
    simpa only [v, ζS, map_sub, map_pow] using hmap
  have hdet_diag : IsUnit (Matrix.diagonal diag).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_iff.mpr fun i _ ↦ (huS.pow s).pow (i : ℕ)
  have hdetM : IsUnit M.det := by
    rw [Matrix.det_mul]
    exact hdet_vand.mul hdet_diag
  have hlin : Function.Bijective φ.toLinearMap := by
    rw [hφ_eq]
    refine Function.bijective_iff_has_inverse.mpr ⟨Matrix.toLin b2 b1 M⁻¹, ?_, ?_⟩
    · intro x
      have h1 := LinearMap.congr_fun
        ((Matrix.toLin_mul b1 b2 b1 M⁻¹ M).symm.trans
          (by rw [Matrix.nonsing_inv_mul M hdetM, Matrix.toLin_one])) x
      exact h1
    · intro y
      have h1 := LinearMap.congr_fun
        ((Matrix.toLin_mul b2 b1 b2 M M⁻¹).symm.trans
          (by rw [Matrix.mul_nonsing_inv M hdetM, Matrix.toLin_one])) y
      exact h1
  exact hlin

/-- Vandermonde Kummer splitting at cusp `c`:
`TatePuncturedDisc D L ⊗[D⟦X⟧] TateBranchSeries D (cuspWidth c) ≃ₐ (Fin (cuspWidth c) → …)`. -/
noncomputable def tateBranchTensorDiscEquiv (L : ℕ) [NeZero L] (c : CuspIndex L) :
    let D := CycloBase L
    let S := TatePuncturedDisc D L
    let _ : NeZero (cuspWidth c : ℕ) := ⟨(cuspWidth c).ne_zero⟩
    S ⊗[D⟦X⟧] TateBranchSeries D (cuspWidth c : ℕ) ≃ₐ[S]
      (Fin (cuspWidth c : ℕ) → S) :=
  let D := CycloBase L
  let S := TatePuncturedDisc D L
  let _ : NeZero (cuspWidth c : ℕ) := ⟨(cuspWidth c).ne_zero⟩
  AlgEquiv.ofBijective
    (AlgHom.pi fun j : Fin (cuspWidth c : ℕ) ↦
      Algebra.TensorProduct.lift (AlgHom.id S S) (cuspBranchToDiscHom L c ((j : ℕ) : ZMod L))
        (fun _ _ ↦ Commute.all _ _))
    (tateBranch_tensor_disc_bijective L c)

theorem tateBranch_tensor_disc_equiv_tmul (L : ℕ) [NeZero L] (c : CuspIndex L)
    (a : TatePuncturedDisc (CycloBase L) L)
    (x : @TateBranchSeries (CycloBase L) _ (cuspWidth c : ℕ) ⟨(cuspWidth c).ne_zero⟩)
    (j : Fin (cuspWidth c : ℕ)) :
    let _ : NeZero (cuspWidth c : ℕ) := ⟨(cuspWidth c).ne_zero⟩
    tateBranchTensorDiscEquiv L c (a ⊗ₜ[(CycloBase L)⟦X⟧] x) j =
      a * cuspBranchToDiscHom L c ((j : ℕ) : ZMod L) x := by
  let _ : NeZero (cuspWidth c : ℕ) := ⟨(cuspWidth c).ne_zero⟩
  unfold tateBranchTensorDiscEquiv
  rw [AlgEquiv.ofBijective_apply]
  change Algebra.TensorProduct.lift (AlgHom.id _ _) (cuspBranchToDiscHom L c ((j : ℕ) : ZMod L))
      (fun _ _ ↦ Commute.all _ _) (a ⊗ₜ[(CycloBase L)⟦X⟧] x) = _
  rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply]

/-- Orbit decomposition `SignedExactOrderPair L ≃ Σ c : CuspIndex L, Fin (cuspWidth c)` sending
`⟨c, j⟩ ↦ (j : ZMod L) +ᵥ c.out`. -/
noncomputable def cuspOrbitEquiv (L : ℕ) [NeZero L] :
    (Σ c : CuspIndex L, Fin (cuspWidth c : ℕ)) ≃ SignedExactOrderPair L := by
  classical
  let f : (Σ c : CuspIndex L, Fin (cuspWidth c : ℕ)) → SignedExactOrderPair L :=
    fun p ↦ ((p.2 : ℕ) : ZMod L) +ᵥ p.1.out
  have hsurj : Function.Surjective f := by
    intro s
    let c : CuspIndex L := Quotient.mk (AddAction.orbitRel (ZMod L) (SignedExactOrderPair L)) s
    have hrel : (AddAction.orbitRel (ZMod L) (SignedExactOrderPair L)).r s c.out :=
      Quotient.exact (Quotient.out_eq c).symm
    obtain ⟨k, hk⟩ := hrel
    let d : ℕ := cuspWidth c
    let q : ℕ := k.val / d
    let r : ℕ := k.val % d
    have hr : r < d := Nat.mod_lt k.val (cuspWidth c).pos
    have hstab_d : (d : ZMod L) ∈ AddAction.stabilizer (ZMod L) c.out := cuspWidth_mem_stabilizer c
    have hstab_qd : ((q * d : ℕ) : ZMod L) ∈ AddAction.stabilizer (ZMod L) c.out := by
      have h1 := (AddAction.stabilizer (ZMod L) c.out).nsmul_mem hstab_d q
      simpa only [nsmul_eq_mul, Nat.cast_mul] using h1
    refine ⟨⟨c, ⟨r, hr⟩⟩, ?_⟩
    change (r : ZMod L) +ᵥ c.out = s
    have hk_eq : k = (r : ZMod L) + ((q * d : ℕ) : ZMod L) := by
      have hdm : d * q + r = k.val := Nat.div_add_mod k.val d
      have h1 : ((r + q * d : ℕ) : ZMod L) = k := by
        rw [show r + q * d = k.val by linarith, ZMod.natCast_zmod_val]
      simpa only [Nat.cast_add] using h1.symm
    have hfix : ((q * d : ℕ) : ZMod L) +ᵥ c.out = c.out := hstab_qd
    have hk' : k +ᵥ c.out = s := hk
    rw [← hk', hk_eq, add_vadd, hfix]
  have hcard : Fintype.card (Σ c : CuspIndex L, Fin (cuspWidth c : ℕ)) =
      Fintype.card (SignedExactOrderPair L) := by
    rw [Fintype.card_sigma]
    simpa only [Fintype.card_fin] using sum_cuspWidth L
  exact Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard⟩)

@[simp]
theorem cuspOrbitEquiv_apply (L : ℕ) [NeZero L]
    (p : Σ c : CuspIndex L, Fin (cuspWidth c : ℕ)) :
    cuspOrbitEquiv L p = ((p.2 : ℕ) : ZMod L) +ᵥ p.1.out := by
  rfl

/-- Product splitting over the punctured Tate disc:
`TatePuncturedDisc D L ⊗[D⟦X⟧] ((c : CuspIndex L) → TateBranchSeries D (cuspWidth c))`
is isomorphic as a `TatePuncturedDisc D L`-algebra to
`SignedExactOrderPair L → TatePuncturedDisc D L`. -/
noncomputable def cuspProductTensorDiscEquiv (L : ℕ) [NeZero L] :
    let D := CycloBase L
    let S := TatePuncturedDisc D L
    S ⊗[D⟦X⟧] ((c : CuspIndex L) →
        @TateBranchSeries D _ (cuspWidth c : ℕ) ⟨(cuspWidth c).ne_zero⟩) ≃ₐ[S]
      (SignedExactOrderPair L → S) := by
  classical
  let D := CycloBase L
  let S := TatePuncturedDisc D L
  let B : CuspIndex L → Type := fun c ↦
    @TateBranchSeries D _ (cuspWidth c : ℕ) ⟨(cuspWidth c).ne_zero⟩
  let _ : ∀ c : CuspIndex L, NeZero (cuspWidth c : ℕ) := fun c ↦ ⟨(cuspWidth c).ne_zero⟩
  let φ : S ⊗[D⟦X⟧] ((c : CuspIndex L) → B c) →ₐ[S] (SignedExactOrderPair L → S) :=
    AlgHom.pi fun s ↦
      let p := (cuspOrbitEquiv L).symm s
      Algebra.TensorProduct.lift (AlgHom.id S S)
        ((cuspBranchToDiscHom L p.1 ((p.2 : ℕ) : ZMod L)).comp
          (Pi.evalAlgHom D⟦X⟧ B p.1))
        (fun _ _ ↦ Commute.all _ _)
  let e1 : S ⊗[D⟦X⟧] ((c : CuspIndex L) → B c) ≃ₗ[S]
      ((c : CuspIndex L) → S ⊗[D⟦X⟧] B c) :=
    TensorProduct.piRight D⟦X⟧ S S B
  let e2 : ((c : CuspIndex L) → S ⊗[D⟦X⟧] B c) ≃ₗ[S]
      ((c : CuspIndex L) → Fin (cuspWidth c : ℕ) → S) :=
    LinearEquiv.piCongrRight fun c ↦ (tateBranchTensorDiscEquiv L c).toLinearEquiv
  let e3 : ((c : CuspIndex L) → Fin (cuspWidth c : ℕ) → S) ≃ₗ[S]
      (SignedExactOrderPair L → S) :=
    { toFun := fun g s ↦ g ((cuspOrbitEquiv L).symm s).1 ((cuspOrbitEquiv L).symm s).2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun h c j ↦ h (cuspOrbitEquiv L ⟨c, j⟩)
      left_inv := fun g ↦ by funext c j; dsimp only; rw [Equiv.symm_apply_apply]
      right_inv := fun h ↦ by funext s; simp }
  let eLin : S ⊗[D⟦X⟧] ((c : CuspIndex L) → B c) ≃ₗ[S] (SignedExactOrderPair L → S) :=
    e1.trans (e2.trans e3)
  have hEq : φ.toLinearMap = eLin.toLinearMap := by
    apply LinearMap.restrictScalars_injective D⟦X⟧
    apply TensorProduct.ext'
    intro a f
    funext s
    change Algebra.TensorProduct.lift (AlgHom.id S S)
        ((cuspBranchToDiscHom L ((cuspOrbitEquiv L).symm s).1
          ((((cuspOrbitEquiv L).symm s).2 : ℕ) : ZMod L)).comp
          (Pi.evalAlgHom D⟦X⟧ B ((cuspOrbitEquiv L).symm s).1))
        (fun _ _ ↦ Commute.all _ _) (a ⊗ₜ[D⟦X⟧] f) =
      tateBranchTensorDiscEquiv L ((cuspOrbitEquiv L).symm s).1
        (a ⊗ₜ[D⟦X⟧] f ((cuspOrbitEquiv L).symm s).1) ((cuspOrbitEquiv L).symm s).2
    rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, AlgHom.comp_apply,
      Pi.evalAlgHom_apply, tateBranch_tensor_disc_equiv_tmul]
  have hbij : Function.Bijective φ := by
    change Function.Bijective φ.toLinearMap
    rw [hEq]
    exact eLin.bijective
  exact AlgEquiv.ofBijective φ hbij

theorem cuspProduct_tensor_disc_equiv_tmul (L : ℕ) [NeZero L]
    (a : TatePuncturedDisc (CycloBase L) L)
    (f : (c : CuspIndex L) →
      @TateBranchSeries (CycloBase L) _ (cuspWidth c : ℕ) ⟨(cuspWidth c).ne_zero⟩)
    (s : SignedExactOrderPair L) :
    let _ : NeZero (cuspWidth ((cuspOrbitEquiv L).symm s).1 : ℕ) :=
      ⟨(cuspWidth ((cuspOrbitEquiv L).symm s).1).ne_zero⟩
    cuspProductTensorDiscEquiv L (a ⊗ₜ[(CycloBase L)⟦X⟧] f) s =
      a * cuspBranchToDiscHom L ((cuspOrbitEquiv L).symm s).1
        ((((cuspOrbitEquiv L).symm s).2 : ℕ) : ZMod L)
        (f ((cuspOrbitEquiv L).symm s).1) := by
  let D := CycloBase L
  let S := TatePuncturedDisc D L
  let B : CuspIndex L → Type := fun c ↦
    @TateBranchSeries D _ (cuspWidth c : ℕ) ⟨(cuspWidth c).ne_zero⟩
  let _ : ∀ c : CuspIndex L, NeZero (cuspWidth c : ℕ) := fun c ↦ ⟨(cuspWidth c).ne_zero⟩
  dsimp only [cuspProductTensorDiscEquiv]
  rw [AlgEquiv.ofBijective_apply]
  change Algebra.TensorProduct.lift (AlgHom.id S S)
      ((cuspBranchToDiscHom L ((cuspOrbitEquiv L).symm s).1
        ((((cuspOrbitEquiv L).symm s).2 : ℕ) : ZMod L)).comp
        (Pi.evalAlgHom D⟦X⟧ B ((cuspOrbitEquiv L).symm s).1))
      (fun _ _ ↦ Commute.all _ _) (a ⊗ₜ[D⟦X⟧] f) = _
  rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, AlgHom.comp_apply, Pi.evalAlgHom_apply]

end VandermondeSplitting

end PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

end
