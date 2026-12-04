module

public import PaperLib.FieldTheory.ArtinSchreier.SchmidWittPairingCyclic.WittCyclicDuality
public import Mathlib.RingTheory.LaurentSeries

import PaperLib.RingTheory.WittVector.Dwork
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.WittPolynomial
import TauCeti.RingTheory.HahnSeries.Map
import TauCeti.RingTheory.LaurentSeries.Derivative
import TauCeti.RingTheory.LaurentSeries.HasseDeriv
import TauCeti.RingTheory.LaurentSeries.Ramified
import TauCeti.RingTheory.LaurentSeries.ResiduePairing

/-!
# Schmid–Witt Residue Symbol Pairing over `k⸨X⸩` and Cyclic `p^n`-Tower Witnesses

The Schmid–Witt residue symbol pairing `[·, ·)_n : W_n(k⸨X⸩)/℘ W_n(k⸨X⸩) × k⸨X⸩ˣ → ℤ/p^nℤ`
over finite-residue Laurent series fields `k⸨X⸩` of characteristic `p`, its compatibility with
truncation, Frobenius, Verschiebung, length-1 Artin–Schreier residues, unramified and
Teichmüller evaluations, and unconditional non-vacuity witnesses attaining exact order `p ^ n`.
All results use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace PaperLib.FieldTheory.SchmidWittKrullPfister

open TruncatedWittVector
open scoped LaurentSeries PowerSeries

/-- Characteristic-`p` structure on `k⸨X⸩` inherited from `k`. -/
scoped instance instCharPLaurentSeries {p : ℕ} {k : Type*} [CommRing k] [CharP k p] :
    CharP (k⸨X⸩) p :=
  ⟨fun n ↦ by
    rw [← map_natCast (HahnSeries.C : k →+* k⸨X⸩), ← map_zero (HahnSeries.C : k →+* k⸨X⸩),
      HahnSeries.C_injective.eq_iff, CharP.cast_eq_zero_iff k p n]⟩

/-! ### 4. The Schmid–Witt Residue Symbol Pairing over `k⸨X⸩` -/

section SchmidWittResidueSymbol

private theorem finiteField_perfectRing (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [Finite k]
    [CharP k p] : PerfectRing k p :=
  PerfectRing.ofSurjective k p
    ((Finite.injective_iff_surjective (f := _root_.frobenius k p)).mp
      (RingHom.injective (_root_.frobenius k p)))

private theorem isSMulRegular_wittVector_p (p : ℕ) [Fact p.Prime] (k : Type*) [Field k]
    [CharP k p] : IsSMulRegular (WittVector p k) (p : WittVector p k) :=
  fun _ _ h ↦ mul_left_cancel₀ (WittVector.p_ne_zero p k) h

private theorem isUnit_natCast_wittVector {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    [CharP k p] {u : ℕ} (hu : ¬ p ∣ u) : IsUnit (u : WittVector p k) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  change WittVector.constantCoeff (u : WittVector p k) ≠ 0; rw [map_natCast]
  exact mt (CharP.cast_eq_zero_iff k p u).mp hu

private theorem dvd_wittVector_of_coeff_zero_eq_zero {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    [CharP k p] [PerfectRing k p] {x : WittVector p k} (hx : x.coeff 0 = 0) :
    (p : WittVector p k) ∣ x := by
  by_cases hx0 : x = 0; · simp [hx0]
  obtain ⟨m, b, hb0, rfl⟩ := WittVector.exists_eq_pow_p_mul x hx0
  cases m with
  | zero => rw [pow_zero, one_mul] at hx; exact absurd hx hb0
  | succ m => exact ⟨(p : WittVector p k) ^ m * b, by rw [pow_succ', mul_assoc]⟩

private theorem laurent_smul_eq_C_mul {R : Type*} [CommRing R] (c : R) (f : R⸨X⸩) :
    c • f = HahnSeries.C c * f :=
  HahnSeries.ext (funext fun _ ↦ by simp)

private theorem laurent_p_dvd_iff {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    [PerfectRing k p] {f : LaurentSeries (WittVector p k)} :
    (p : LaurentSeries (WittVector p k)) ∣ f ↔ ∀ m : ℤ, (f.coeff m).coeff 0 = 0 := by
  classical
  constructor
  · rintro ⟨g, rfl⟩ m
    rw [← nsmul_eq_mul, HahnSeries.coeff_nsmul, Pi.smul_apply, nsmul_eq_mul]
    change WittVector.constantCoeff ((p : WittVector p k) * g.coeff m) = 0
    rw [map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  · intro h
    let q : ℤ → WittVector p k := fun m ↦
      if f.coeff m = 0 then 0 else (dvd_wittVector_of_coeff_zero_eq_zero (h m)).choose
    refine ⟨⟨q, f.isPWO_support.mono fun m hm ↦ ?_⟩, HahnSeries.ext (funext fun m ↦ ?_)⟩
    · simp only [Function.mem_support, q] at hm ⊢
      exact fun h0 ↦ by simp [h0] at hm
    · rw [← nsmul_eq_mul, HahnSeries.coeff_nsmul, Pi.smul_apply, nsmul_eq_mul]; dsimp only [q]
      split_ifs with hm0
      · rw [mul_zero, hm0]
      · exact (dvd_wittVector_of_coeff_zero_eq_zero (h m)).choose_spec

private theorem laurent_pow_prime_eq_expand_map {p : ℕ} [hp : Fact p.Prime] {k : Type*} [Field k]
    [CharP k p] (f : k⸨X⸩) :
    f ^ p = LaurentSeries.expand k ⟨p, hp.out.pos⟩
      (HahnSeries.mapRingHom (_root_.frobenius k p) f) := by
  let pPos : ℕ+ := ⟨p, hp.out.pos⟩
  conv_lhs => rw [← LaurentSeries.single_order_mul_powerSeriesPart f]
  conv_rhs => rw [← LaurentSeries.single_order_mul_powerSeriesPart f]
  rw [mul_pow, map_mul, map_mul]
  have hs : (HahnSeries.single f.order (1 : k)) ^ p = LaurentSeries.expand k pPos
      (HahnSeries.mapRingHom (_root_.frobenius k p) (HahnSeries.single f.order 1)) := by
    rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul]
    have hmap : HahnSeries.mapRingHom (_root_.frobenius k p) (HahnSeries.single f.order (1 : k)) =
        HahnSeries.single f.order 1 := HahnSeries.ext (funext fun j ↦ by
      rw [HahnSeries.coeff_mapRingHom, HahnSeries.coeff_single]; split_ifs <;> simp)
    rw [hmap, LaurentSeries.expand_single]; rfl
  have hp_coe : ((f.powerSeriesPart : k⸨X⸩) ^ p) = LaurentSeries.expand k pPos
      (HahnSeries.mapRingHom (_root_.frobenius k p) (f.powerSeriesPart : k⸨X⸩)) := by
    rw [← map_pow, HahnSeries.mapRingHom_apply, HahnSeries.map_ofPowerSeries,
      LaurentSeries.expand_coe]; congr 1
    dsimp only [pPos]
    rw [← PowerSeries.map_frobenius_expand (p := p) hp.out.ne_zero (f := f.powerSeriesPart)]
    refine PowerSeries.ext fun n ↦ ?_
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_expand, PNat.mk_coe]
    split_ifs <;> simp
  rw [hs, hp_coe]

private noncomputable def laurentFrobLift (p : ℕ) [hp : Fact p.Prime] (k : Type*) [Field k] :
    LaurentSeries (WittVector p k) →+* LaurentSeries (WittVector p k) :=
  (LaurentSeries.expand (WittVector p k) ⟨p, hp.out.pos⟩).toRingHom.comp
    (HahnSeries.mapRingHom (WittVector.frobenius (p := p) (R := k)))

private theorem laurentFrobLift_coeff_mul {p : ℕ} [hp : Fact p.Prime] {k : Type*} [Field k]
    (f : LaurentSeries (WittVector p k)) (m : ℤ) :
    (laurentFrobLift p k f).coeff ((p : ℤ) * m) = WittVector.frobenius (f.coeff m) := by
  let pPos : ℕ+ := ⟨p, hp.out.pos⟩
  change ((LaurentSeries.expand (WittVector p k) pPos)
    (HahnSeries.mapRingHom WittVector.frobenius f)).coeff (↑pPos * m) = _
  rw [LaurentSeries.coeff_expand_mul, HahnSeries.coeff_mapRingHom]

private theorem laurentFrobLift_coeff_of_not_dvd {p : ℕ} [hp : Fact p.Prime] {k : Type*} [Field k]
    (f : LaurentSeries (WittVector p k)) {m : ℤ} (hm : ¬ (p : ℤ) ∣ m) :
    (laurentFrobLift p k f).coeff m = 0 :=
  LaurentSeries.coeff_expand_of_not_dvd ⟨p, hp.out.pos⟩ _ hm

private theorem isModPFrobeniusLift_laurentFrobLift {p : ℕ} [hp : Fact p.Prime] {k : Type*}
    [Field k] [CharP k p] [PerfectRing k p] :
    WittVector.IsModPFrobeniusLift p (laurentFrobLift p k) :=
  ⟨fun F ↦ laurent_p_dvd_iff.mpr fun m ↦ by
  let pPos : ℕ+ := ⟨p, hp.out.pos⟩
  let π : LaurentSeries (WittVector p k) →+* k⸨X⸩ :=
    HahnSeries.mapRingHom (WittVector.constantCoeff (p := p) (R := k))
  change WittVector.constantCoeff ((laurentFrobLift p k F - F ^ p).coeff m) = 0
  rw [← HahnSeries.coeff_mapRingHom (WittVector.constantCoeff (p := p) (R := k))]
  change (π (laurentFrobLift p k F - F ^ p)).coeff m = 0
  rw [map_sub, map_pow, laurent_pow_prime_eq_expand_map]
  suffices h : π (laurentFrobLift p k F) =
      LaurentSeries.expand k pPos (HahnSeries.mapRingHom (_root_.frobenius k p) (π F))
    by rw [h, sub_self, HahnSeries.coeff_zero]
  refine HahnSeries.ext (funext fun j ↦ ?_); by_cases hj : (p : ℤ) ∣ j
  · obtain ⟨q, rfl⟩ := hj
    rw [HahnSeries.coeff_mapRingHom, show (p : ℤ) * q = (pPos : ℤ) * q from rfl,
      LaurentSeries.coeff_expand_mul, HahnSeries.coeff_mapRingHom]
    change ((laurentFrobLift p k F).coeff ((p : ℤ) * q)).coeff 0 = _
    rw [laurentFrobLift_coeff_mul, WittVector.coeff_frobenius_charP, _root_.frobenius_def,
      HahnSeries.coeff_mapRingHom, WittVector.constantCoeff_apply]
  · rw [HahnSeries.coeff_mapRingHom, LaurentSeries.coeff_expand_of_not_dvd pPos _ hj]
    change ((laurentFrobLift p k F).coeff j).coeff 0 = _
    rw [laurentFrobLift_coeff_of_not_dvd F hj, WittVector.zero_coeff]⟩

private theorem derivative_laurentFrobLift {p : ℕ} [hp : Fact p.Prime] {k : Type*} [Field k]
    (f : LaurentSeries (WittVector p k)) :
    LaurentSeries.derivative (WittVector p k) (laurentFrobLift p k f) =
      (p : LaurentSeries (WittVector p k)) * HahnSeries.single ((p : ℤ) - 1) 1 *
        laurentFrobLift p k (LaurentSeries.derivative (WittVector p k) f) := by
  refine HahnSeries.ext (funext fun m ↦ ?_)
  rw [LaurentSeries.coeff_derivative, mul_assoc, ← nsmul_eq_mul, HahnSeries.coeff_nsmul,
    Pi.smul_apply, HahnSeries.coeff_single_mul, nsmul_eq_mul]
  by_cases hm : (p : ℤ) ∣ m + 1
  · obtain ⟨j, hj⟩ := hm; have hj' : m - ((p : ℤ) - 1) = (p : ℤ) * (j - 1) := by linarith
    rw [hj, laurentFrobLift_coeff_mul, hj', laurentFrobLift_coeff_mul,
      LaurentSeries.coeff_derivative, sub_add_cancel, map_zsmul, one_mul, zsmul_eq_mul,
      zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_assoc]
  · have hm' : ¬ (p : ℤ) ∣ m - ((p : ℤ) - 1) := fun ⟨q, hq⟩ ↦ hm ⟨q + 1, by linarith⟩
    rw [laurentFrobLift_coeff_of_not_dvd f hm, laurentFrobLift_coeff_of_not_dvd _ hm',
      zsmul_zero, mul_zero, mul_zero]

private theorem residuePairing_laurentFrobLift {p : ℕ} [hp : Fact p.Prime] {k : Type*} [Field k]
    (f g : LaurentSeries (WittVector p k)) :
    LaurentSeries.residuePairing (WittVector p k) (laurentFrobLift p k f)
        (laurentFrobLift p k g) =
      p • WittVector.frobenius (LaurentSeries.residuePairing (WittVector p k) f g) := by
  rw [LaurentSeries.residuePairing_apply, LaurentSeries.residuePairing_apply,
    derivative_laurentFrobLift, mul_left_comm, ← map_mul, mul_assoc, ← nsmul_eq_mul]
  change (p • (HahnSeries.single ((p : ℤ) - 1) 1 *
    laurentFrobLift p k (f * LaurentSeries.derivative (WittVector p k) g))).coeff (-1) = _
  rw [HahnSeries.coeff_nsmul, Pi.smul_apply, HahnSeries.coeff_single_mul,
    show (-1 : ℤ) - ((p : ℤ) - 1) = (p : ℤ) * (-1) by ring, laurentFrobLift_coeff_mul, one_mul]

private theorem laurent_derivative_pow {R : Type*} [CommRing R] (f : R⸨X⸩) :
    ∀ m : ℕ, LaurentSeries.derivative R (f ^ m) =
      (m : R⸨X⸩) * f ^ (m - 1) * LaurentSeries.derivative R f
  | 0 => by
    have h1 : LaurentSeries.derivative R (1 : R⸨X⸩) = 0 := HahnSeries.ext (funext fun m ↦ by
      rw [LaurentSeries.coeff_derivative, HahnSeries.coeff_one]; split_ifs with h
      · rw [h, zero_zsmul, HahnSeries.coeff_zero]
      · simp)
    simp [h1]
  | m + 1 => by
    rw [pow_succ, LaurentSeries.derivative_mul, laurent_derivative_pow f m]
    cases m with | zero => simp | succ m => push_cast; simp [pow_succ]; ring

private theorem residuePairing_inv_pow {R : Type*} [CommRing R] (B : R⸨X⸩ˣ) (f : R⸨X⸩) :
    ∀ m : ℕ, LaurentSeries.residuePairing R (f * ((B⁻¹ : R⸨X⸩ˣ) : R⸨X⸩) ^ m) ((B : R⸨X⸩) ^ m) =
      m • LaurentSeries.residuePairing R (f * ((B⁻¹ : R⸨X⸩ˣ) : R⸨X⸩)) (B : R⸨X⸩)
  | 0 => by simpa using LaurentSeries.residuePairing_single_zero_right R f (1 : R)
  | m + 1 => by
    rw [pow_succ, pow_succ, LaurentSeries.residuePairing_mul_right]
    have h1 : f * (((B⁻¹ : R⸨X⸩ˣ) : R⸨X⸩) ^ m * ((B⁻¹ : R⸨X⸩ˣ) : R⸨X⸩)) * (B : R⸨X⸩) =
        f * ((B⁻¹ : R⸨X⸩ˣ) : R⸨X⸩) ^ m := by
      rw [← mul_assoc, mul_assoc (f * _), Units.inv_mul, mul_one]
    have h2 : f * (((B⁻¹ : R⸨X⸩ˣ) : R⸨X⸩) ^ m * ((B⁻¹ : R⸨X⸩ˣ) : R⸨X⸩)) * (B : R⸨X⸩) ^ m =
        f * ((B⁻¹ : R⸨X⸩ˣ) : R⸨X⸩) := by
      calc f * (((B⁻¹ : R⸨X⸩ˣ) : R⸨X⸩) ^ m * ((B⁻¹ : R⸨X⸩ˣ) : R⸨X⸩)) * (B : R⸨X⸩) ^ m
          = f * ((B⁻¹ : R⸨X⸩ˣ) : R⸨X⸩) * ((((B⁻¹ : R⸨X⸩ˣ) : R⸨X⸩) * (B : R⸨X⸩)) ^ m) := by
            rw [mul_pow]; ring
        _ = f * ((B⁻¹ : R⸨X⸩ˣ) : R⸨X⸩) := by rw [Units.inv_mul, one_pow, mul_one]
    rw [h1, h2, residuePairing_inv_pow B f m, succ_nsmul]

private theorem wittVector_ghostComponent_eq_sum {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (m : ℕ) (x : WittVector p R) :
    WittVector.ghostComponent m x =
      ∑ i ∈ Finset.range (m + 1), (p : R) ^ i * x.coeff i ^ p ^ (m - i) := by
  rw [WittVector.ghostComponent_apply, wittPolynomial_eq_sum_C_mul_X_pow]; simp

private theorem wittVector_ghostComponent_map {p : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R]
    [CommRing S] (f : R →+* S) (m : ℕ) (x : WittVector p R) :
    WittVector.ghostComponent m (WittVector.map f x) = f (WittVector.ghostComponent m x) := by
  rw [wittVector_ghostComponent_eq_sum, wittVector_ghostComponent_eq_sum, map_sum]
  simp [WittVector.map_coeff]

private theorem pow_dvd_derivative_ghostComponent {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (x : WittVector p (LaurentSeries R)) (m : ℕ) :
    (p : LaurentSeries R) ^ m ∣ LaurentSeries.derivative R (WittVector.ghostComponent m x) := by
  rw [wittVector_ghostComponent_eq_sum, map_sum]; refine Finset.dvd_sum fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [← Nat.cast_pow p i, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, Nat.cast_pow,
    laurent_derivative_pow, Nat.cast_pow p (m - i),
    show (p : R⸨X⸩) ^ m = (p : R⸨X⸩) ^ i * (p : R⸨X⸩) ^ (m - i) by
      rw [← pow_add, Nat.add_sub_cancel' him]]
  exact ⟨x.coeff i ^ (p ^ (m - i) - 1) * LaurentSeries.derivative R (x.coeff i), by ring⟩

private theorem lt_prime_pow_self {p : ℕ} (hp : 1 < p) : ∀ j : ℕ, j < p ^ j
  | 0 => one_pos
  | j + 1 => by
    have := lt_prime_pow_self hp j
    calc j + 1 < p ^ j + p ^ j := by omega
      _ ≤ p * p ^ j := by nlinarith [Nat.one_le_pow j p (by omega)]
      _ = p ^ (j + 1) := (pow_succ' p j).symm

private theorem pow_dvd_pow_prime_pow_mul {p : ℕ} (hp : 1 < p) {R : Type*} [CommRing R]
    {i m : ℕ} (him : i ≤ m) {x : R} (hx : (p : R) ∣ x) :
    (p : R) ^ (m + 1) ∣ (p : R) ^ i * x ^ p ^ (m - i) := by
  obtain ⟨c, rfl⟩ := hx
  have hle : m + 1 ≤ i + p ^ (m - i) := by have := lt_prime_pow_self hp (m - i); omega
  rw [mul_pow, ← mul_assoc, ← pow_add]
  exact dvd_mul_of_dvd_left (pow_dvd_pow (p : R) hle) _

private theorem geom_sum_neg_mul {R : Type*} [CommRing R] (y : R) :
    ∀ m : ℕ, (1 + y) * ∑ j ∈ Finset.range (m + 1), (-y) ^ j = 1 - (-y) ^ (m + 1)
  | 0 => by simp
  | m + 1 => by rw [Finset.sum_range_succ, mul_add, geom_sum_neg_mul y m]; ring

private theorem pieceB_dvd {p : ℕ} [hp : Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    {r s : ℕ} {g D : LaurentSeries (WittVector p k)}
    (hg : (p : LaurentSeries (WittVector p k)) ^ r ∣ LaurentSeries.derivative (WittVector p k) g)
    (hU : IsUnit (1 + (p : LaurentSeries (WittVector p k)) * D)) :
    (p : WittVector p k) ^ (r + s) ∣ (p : WittVector p k) ^ s *
      LaurentSeries.residuePairing (WittVector p k)
        (g * ((hU.unit⁻¹ : (LaurentSeries (WittVector p k))ˣ) : LaurentSeries (WittVector p k)))
        D := by
  let A := WittVector p k; let L := LaurentSeries A
  have hUU : (1 + (p : L) * D) * ((hU.unit⁻¹ : Lˣ) : L) = 1 := Units.mul_inv hU.unit
  have hUU' : ((hU.unit⁻¹ : Lˣ) : L) * (1 + (p : L) * D) = 1 := Units.inv_mul hU.unit
  have hinv : ((hU.unit⁻¹ : Lˣ) : L) = (∑ j ∈ Finset.range (r + 1), (-((p : L) * D)) ^ j) +
      (-((p : L) * D)) ^ (r + 1) * ((hU.unit⁻¹ : Lˣ) : L) := by
    have h2 : (1 + (p : L) * D) * ((∑ j ∈ Finset.range (r + 1), (-((p : L) * D)) ^ j) +
        (-((p : L) * D)) ^ (r + 1) * ((hU.unit⁻¹ : Lˣ) : L)) = 1 := by
      rw [mul_add, geom_sum_neg_mul, ← mul_assoc, mul_comm (1 + (p : L) * D),
        mul_assoc ((-((p : L) * D)) ^ (r + 1)), hUU]; ring
    have h3 := congrArg (((hU.unit⁻¹ : Lˣ) : L) * ·) h2
    rw [← mul_assoc, hUU', one_mul, mul_one] at h3; exact h3.symm
  rw [hinv, mul_add, Finset.mul_sum, map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply,
    mul_add, Finset.mul_sum]
  refine dvd_add (Finset.dvd_sum fun j _ ↦ ?_) ?_
  · have hterm : g * (-((p : L) * D)) ^ j = ((-1 : A) ^ j * (p : A) ^ j) • (g * D ^ j) := by
      rw [laurent_smul_eq_C_mul, map_mul, map_pow, map_pow, map_neg, map_one, map_natCast,
        neg_pow ((p : L) * D) j, mul_pow]
      change _ = (-1 : L) ^ j * (p : L) ^ j * (g * D ^ j); ring
    rw [hterm, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul,
      show (p : A) ^ s * ((-1 : A) ^ j * (p : A) ^ j * LaurentSeries.residuePairing A
          (g * D ^ j) D) =
        (-1 : A) ^ j * ((p : A) ^ (s + j) * LaurentSeries.residuePairing A (g * D ^ j) D) by
      rw [pow_add]; ring]
    refine dvd_mul_of_dvd_right ?_ _
    let e := (j + 1).factorization p; let v := ordCompl[p] (j + 1)
    have hj_eq : p ^ e * v = j + 1 := Nat.ordProj_mul_ordCompl_eq_self (j + 1) p
    have hv_unit : IsUnit (v : A) :=
      isUnit_natCast_wittVector (Nat.not_dvd_ordCompl hp.out (Nat.succ_ne_zero j))
    have he_le : e ≤ j := (Nat.pow_le_pow_iff_right hp.out.one_lt).mp <|
      (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun hv0 ↦ by simp [hv0] at hj_eq)).trans
        (hj_eq.le.trans (lt_prime_pow_self hp.out.one_lt j))
    obtain ⟨h_der, hh_der⟩ := hg
    have hmul : ((j + 1 : ℕ) : A) * LaurentSeries.residuePairing A (g * D ^ j) D =
        (p : A) ^ r * (-(D ^ (j + 1) * h_der).coeff (-1)) := by
      have hdp := laurent_derivative_pow D (j + 1); simp only [Nat.add_sub_cancel] at hdp
      rw [← nsmul_eq_mul, ← map_nsmul (LaurentSeries.residuePairing A (g * D ^ j)) (j + 1) D,
        LaurentSeries.residuePairing_apply, map_nsmul (LaurentSeries.derivative A) (j + 1) D,
        nsmul_eq_mul,
        show g * D ^ j * ((j + 1 : ℕ) * LaurentSeries.derivative A D) =
          g * LaurentSeries.derivative A (D ^ (j + 1)) by rw [hdp]; ring,
        ← LaurentSeries.residuePairing_apply, LaurentSeries.residuePairing_eq_neg_swap,
        LaurentSeries.residuePairing_apply, hh_der,
        show D ^ (j + 1) * ((p : L) ^ r * h_der) = (p : L) ^ r * (D ^ (j + 1) * h_der) by ring,
        ← Nat.cast_pow p r, ← nsmul_eq_mul, HahnSeries.coeff_nsmul,
        Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow, mul_neg]
    have hpow_j : (p : A) ^ (s + j) = (p : A) ^ (j - e) * (p : A) ^ e * (p : A) ^ s := by
      rw [← pow_add, ← pow_add, show j - e + e + s = s + j by omega]
    have hmul2 : (v : A) * ((p : A) ^ (s + j) * LaurentSeries.residuePairing A (g * D ^ j) D) =
        (p : A) ^ (r + s) * (-(D ^ (j + 1) * h_der).coeff (-1) * (p : A) ^ (j - e)) := by
      calc (v : A) * ((p : A) ^ (s + j) * LaurentSeries.residuePairing A (g * D ^ j) D)
          = (p : A) ^ s * (p : A) ^ (j - e) *
              (((p ^ e * v : ℕ) : A) * LaurentSeries.residuePairing A (g * D ^ j) D) := by
            push_cast; rw [hpow_j]; ring
        _ = (p : A) ^ s * (p : A) ^ (j - e) * ((p : A) ^ r * -(D ^ (j + 1) * h_der).coeff (-1)) :=
            by rw [hj_eq, hmul]
        _ = _ := by rw [pow_add]; ring
    have hmul3 := congrArg (((hv_unit.unit⁻¹ : Aˣ) : A) * ·) hmul2
    change ((hv_unit.unit⁻¹ : Aˣ) : A) * (((hv_unit.unit : Aˣ) : A) * _) = _ at hmul3
    rw [← mul_assoc, Units.inv_mul, one_mul] at hmul3
    exact ⟨((hv_unit.unit⁻¹ : Aˣ) : A) * (-(D ^ (j + 1) * h_der).coeff (-1) * (p : A) ^ (j - e)),
      by rw [hmul3]; ring⟩
  · have hrem : g * ((-((p : L) * D)) ^ (r + 1) * ((hU.unit⁻¹ : Lˣ) : L)) =
        ((-1 : A) ^ (r + 1) * (p : A) ^ (r + 1)) • (g * D ^ (r + 1) * ((hU.unit⁻¹ : Lˣ) : L)) := by
      rw [laurent_smul_eq_C_mul, map_mul, map_pow, map_pow, map_neg, map_one, map_natCast,
        neg_pow ((p : L) * D) (r + 1), mul_pow]
      change _ = (-1 : L) ^ (r + 1) * (p : L) ^ (r + 1) * _; ring
    rw [hrem, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact ⟨(-1 : A) ^ (r + 1) * (p : A) *
        LaurentSeries.residuePairing A (g * D ^ (r + 1) * ((hU.unit⁻¹ : Lˣ) : L)) D, by
      rw [pow_succ, pow_add]; ring⟩

private theorem ghostComponent_zero_verschiebung {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]
    (y : WittVector p S) : WittVector.ghostComponent 0 (WittVector.verschiebung y) = 0 := by
  rw [wittVector_ghostComponent_eq_sum]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, tsub_zero,
    pow_zero, pow_one, one_mul]
  have h0 := WittVector.coeff_truncate (n := 1) (WittVector.verschiebung y) (0 : Fin 1)
  rw [Fin.val_zero, ← verschiebung_wittVector_truncate, coeff_verschiebung_zero] at h0
  exact h0.symm

private noncomputable def wittResidueSeq (p : ℕ) [Fact p.Prime] (k : Type*) [Field k]
    (a : WittVector p (LaurentSeries (WittVector p k))) (B : (LaurentSeries (WittVector p k))ˣ)
    (m : ℕ) : WittVector p k :=
  LaurentSeries.residuePairing (WittVector p k)
    (WittVector.ghostComponent m a * ((B⁻¹ : _ˣ) : _)) (B : _)

private theorem frob_wittResidueSeq_eq {p : ℕ} [hp : Fact p.Prime] {k : Type*} [Field k]
    [CharP k p] [PerfectRing k p] (a : WittVector p (LaurentSeries (WittVector p k)))
    (B : (LaurentSeries (WittVector p k))ˣ) (m : ℕ) :
    (p : WittVector p k) ^ (m + 1) ∣ WittVector.frobenius (wittResidueSeq p k a B m) -
      wittResidueSeq p k (WittVector.map (laurentFrobLift p k) a) B m := by
  let A := WittVector p k; let L := LaurentSeries A
  obtain ⟨H, hH⟩ := (WittVector.isModPFrobeniusLift_iff.mp
    (isModPFrobeniusLift_laurentFrobLift (p := p) (k := k))) (B : L)
  let D : L := H * ((B⁻¹ : Lˣ) : L) ^ p
  have h1pD : (1 : L) + (p : L) * D = laurentFrobLift p k (B : L) * ((B⁻¹ : Lˣ) : L) ^ p := by
    have hbp : (B : L) ^ p * ((B⁻¹ : Lˣ) : L) ^ p = 1 := by rw [← mul_pow, Units.mul_inv, one_pow]
    dsimp only [D]; linear_combination -hbp - ((B⁻¹ : Lˣ) : L) ^ p * hH
  have hU : IsUnit ((1 : L) + (p : L) * D) :=
    h1pD ▸ ((B.map (laurentFrobLift p k).toMonoidHom).isUnit).mul (B⁻¹ ^ p).isUnit
  have hUU : (1 + (p : L) * D) * ((hU.unit⁻¹ : Lˣ) : L) = 1 := Units.mul_inv hU.unit
  let Φa := WittVector.ghostComponent m (WittVector.map (laurentFrobLift p k) a)
  have hΦa_eq : Φa = laurentFrobLift p k (WittVector.ghostComponent m a) :=
    wittVector_ghostComponent_map (laurentFrobLift p k) m a
  have hFrob_eq : WittVector.frobenius (wittResidueSeq p k a B m) =
      wittResidueSeq p k (WittVector.map (laurentFrobLift p k) a) B m +
        LaurentSeries.residuePairing A (Φa * ((hU.unit⁻¹ : Lˣ) : L)) D := by
    apply isSMulRegular_wittVector_p p k
    have hlhs := (residuePairing_laurentFrobLift
      (WittVector.ghostComponent m a * ((B⁻¹ : Lˣ) : L)) (B : L)).symm
    have hΦB_mul : laurentFrobLift p k (B : L) = (B : L) ^ p * (1 + (p : L) * D) := by
      rw [h1pD, mul_comm (laurentFrobLift p k _), ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow,
        one_mul]
    have hΦinv : laurentFrobLift p k (WittVector.ghostComponent m a * ((B⁻¹ : Lˣ) : L)) =
        Φa * ((hU.unit⁻¹ : Lˣ) : L) * ((B⁻¹ : Lˣ) : L) ^ p := by
      apply mul_left_cancel₀ (B.map (laurentFrobLift p k).toMonoidHom).ne_zero
      calc laurentFrobLift p k (B : L) *
            laurentFrobLift p k (WittVector.ghostComponent m a * ((B⁻¹ : Lˣ) : L))
          = laurentFrobLift p k (WittVector.ghostComponent m a * ((B : L) * ((B⁻¹ : Lˣ) : L))) := by
            rw [← map_mul]; congr 1; ring
        _ = Φa := by rw [Units.mul_inv, mul_one, hΦa_eq]
        _ = Φa * (((B : L) ^ p * ((B⁻¹ : Lˣ) : L) ^ p) *
              ((1 + (p : L) * D) * ((hU.unit⁻¹ : Lˣ) : L))) := by
            rw [← mul_pow, Units.mul_inv, one_pow, hUU, mul_one, mul_one]
        _ = laurentFrobLift p k (B : L) * (Φa * ((hU.unit⁻¹ : Lˣ) : L) * ((B⁻¹ : Lˣ) : L) ^ p) := by
            rw [hΦB_mul]; ring
    have ht1 : Φa * ((hU.unit⁻¹ : Lˣ) : L) * ((B⁻¹ : Lˣ) : L) ^ p * (1 + (p : L) * D) =
        Φa * ((B⁻¹ : Lˣ) : L) ^ p := by linear_combination Φa * ((B⁻¹ : Lˣ) : L) ^ p * hUU
    have ht2 : Φa * ((hU.unit⁻¹ : Lˣ) : L) * ((B⁻¹ : Lˣ) : L) ^ p * (B : L) ^ p =
        Φa * ((hU.unit⁻¹ : Lˣ) : L) := by
      rw [mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
    have htD : LaurentSeries.residuePairing A (Φa * ((hU.unit⁻¹ : Lˣ) : L)) (1 + (p : L) * D) =
        p • LaurentSeries.residuePairing A (Φa * ((hU.unit⁻¹ : Lˣ) : L)) D := by
      conv_lhs => arg 2; rw [← nsmul_eq_mul p]
      rw [map_add, map_nsmul,
        show LaurentSeries.residuePairing A (Φa * ((hU.unit⁻¹ : Lˣ) : L)) (1 : L) = 0 by
          simpa using LaurentSeries.residuePairing_single_zero_right A
            (Φa * ((hU.unit⁻¹ : Lˣ) : L)) (1 : A), zero_add]
    dsimp only; rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
    dsimp only [wittResidueSeq]
    rw [hlhs, hΦinv, hΦB_mul, LaurentSeries.residuePairing_mul_right,
      ht1, ht2, residuePairing_inv_pow, htD, ← smul_add]
  rw [hFrob_eq, add_sub_cancel_left]
  have hder_Φ : (p : L) ^ (m + 1) ∣ LaurentSeries.derivative A Φa := by
    rw [hΦa_eq, derivative_laurentFrobLift]
    obtain ⟨h_g, hh_g⟩ := pow_dvd_derivative_ghostComponent a m
    rw [hh_g]; refine ⟨HahnSeries.single ((p : ℤ) - 1) 1 * laurentFrobLift p k h_g, ?_⟩
    rw [map_mul, map_pow, map_natCast, pow_succ']; ring
  simpa using pieceB_dvd (r := m + 1) (s := 0) hder_Φ hU

private theorem wittResidueSeq_mem_dworkSubring (p : ℕ) [Fact p.Prime] (k : Type*) [Field k]
    [CharP k p] [PerfectRing k p] (a : WittVector p (LaurentSeries (WittVector p k)))
    (B : (LaurentSeries (WittVector p k))ˣ) :
    wittResidueSeq p k a B ∈
      WittVector.dworkSubring p (WittVector.frobenius (p := p) (R := k)) := by
  let A := WittVector p k; let L := LaurentSeries A
  let _ : WittVector.IsModPFrobeniusLift p (laurentFrobLift p k) :=
    isModPFrobeniusLift_laurentFrobLift
  rw [WittVector.mem_dworkSubring_iff]; intro m
  have hdiff : wittResidueSeq p k a B (m + 1) - WittVector.frobenius (wittResidueSeq p k a B m) =
      LaurentSeries.residuePairing A ((WittVector.ghostComponent (m + 1) a -
        WittVector.ghostComponent m (WittVector.map (laurentFrobLift p k) a)) *
          ((B⁻¹ : Lˣ) : L)) (B : L) - (WittVector.frobenius (wittResidueSeq p k a B m) -
        wittResidueSeq p k (WittVector.map (laurentFrobLift p k) a) B m) := by
    dsimp only [wittResidueSeq]; rw [sub_mul, map_sub, LinearMap.sub_apply]; ring
  rw [hdiff]; refine dvd_sub ?_ (frob_wittResidueSeq_eq a B m)
  obtain ⟨q, hq⟩ := WittVector.pow_succ_dvd_ghostComponent_succ_sub_apply
    (σ := laurentFrobLift p k) a m
  rw [← wittVector_ghostComponent_map (laurentFrobLift p k) m a] at hq
  rw [hq, show (p : L) ^ (m + 1) * q * ((B⁻¹ : Lˣ) : L) =
      ((p : A) ^ (m + 1)) • (q * ((B⁻¹ : Lˣ) : L)) by
    rw [laurent_smul_eq_C_mul, map_pow, map_natCast, mul_assoc]]
  rw [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]; exact dvd_mul_right _ _

private noncomputable def wittResidueVec (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    [PerfectRing k p] (a : WittVector p (LaurentSeries (WittVector p k)))
    (B : (LaurentSeries (WittVector p k))ˣ) : WittVector p (WittVector p k) :=
  (WittVector.dworkRingEquiv (σ := WittVector.frobenius (p := p) (R := k))
    (isSMulRegular_wittVector_p p k)).symm
    ⟨wittResidueSeq p k a B, wittResidueSeq_mem_dworkSubring p k a B⟩

@[simp] private theorem ghostComponent_wittResidueVec (p : ℕ) [Fact p.Prime] (k : Type*) [Field k]
    [CharP k p] [PerfectRing k p] (a : WittVector p (LaurentSeries (WittVector p k)))
    (B : (LaurentSeries (WittVector p k))ˣ) (m : ℕ) :
    WittVector.ghostComponent m (wittResidueVec p k a B) = wittResidueSeq p k a B m :=
  WittVector.ghostComponent_dworkRingEquiv_symm _ _ _

private theorem wittResidueVec_ext (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    {x y : WittVector p (WittVector p k)}
    (h : ∀ m : ℕ, WittVector.ghostComponent m x = WittVector.ghostComponent m y) : x = y :=
  (WittVector.ext_of_isSMulRegular (isSMulRegular_wittVector_p p k)).mpr h

private theorem wittResidueVec_add_left (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    [PerfectRing k p] (a₁ a₂ : WittVector p (LaurentSeries (WittVector p k)))
    (B : (LaurentSeries (WittVector p k))ˣ) :
    wittResidueVec p k (a₁ + a₂) B = wittResidueVec p k a₁ B + wittResidueVec p k a₂ B := by
  apply wittResidueVec_ext; intro m
  simp only [map_add, ghostComponent_wittResidueVec, wittResidueSeq, add_mul, LinearMap.add_apply]

private theorem wittResidueVec_mul_right (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    [PerfectRing k p] (a : WittVector p (LaurentSeries (WittVector p k)))
    (B₁ B₂ : (LaurentSeries (WittVector p k))ˣ) :
    wittResidueVec p k a (B₁ * B₂) = wittResidueVec p k a B₁ + wittResidueVec p k a B₂ := by
  apply wittResidueVec_ext; intro m
  simp only [map_add, ghostComponent_wittResidueVec, wittResidueSeq, Units.val_mul]
  rw [show (((B₁ * B₂)⁻¹ : (LaurentSeries (WittVector p k))ˣ) : LaurentSeries (WittVector p k)) =
      ((B₁⁻¹ : _ˣ) : _) * ((B₂⁻¹ : _ˣ) : _) by rw [mul_inv_rev, Units.val_mul, mul_comm],
    LaurentSeries.residuePairing_mul_right]
  have h1 : WittVector.ghostComponent m a * (((B₁⁻¹ : _ˣ) : _) * ((B₂⁻¹ : _ˣ) : _)) * (B₂ : _) =
      WittVector.ghostComponent m a * ((B₁⁻¹ : _ˣ) : _) := by
    calc _ = WittVector.ghostComponent m a * ((B₁⁻¹ : _ˣ) : _) *
        (((B₂⁻¹ : _ˣ) : _) * (B₂ : _)) := by ring
      _ = _ := by rw [Units.inv_mul, mul_one]
  have h2 : WittVector.ghostComponent m a * (((B₁⁻¹ : _ˣ) : _) * ((B₂⁻¹ : _ˣ) : _)) * (B₁ : _) =
      WittVector.ghostComponent m a * ((B₂⁻¹ : _ˣ) : _) := by
    calc _ = WittVector.ghostComponent m a * ((B₂⁻¹ : _ˣ) : _) *
        (((B₁⁻¹ : _ˣ) : _) * (B₁ : _)) := by ring
      _ = _ := by rw [Units.inv_mul, mul_one]
  rw [h1, h2]

private noncomputable def resMod (p n : ℕ) [Fact p.Prime] (k : Type*) [Field k] :
    WittVector p (WittVector p k) →+ TruncatedWittVector p n k :=
  (TruncatedWittVector.map (WittVector.constantCoeff (p := p) (R := k))).toAddMonoidHom.comp
    (WittVector.truncate n).toAddMonoidHom

private theorem dvd_coeff_of_ghost_dvd {p n : ℕ} [hp : Fact p.Prime] {k : Type*} [Field k]
    [CharP k p] {u : WittVector p (WittVector p k)}
    (hu : ∀ m : ℕ, m < n → (p : WittVector p k) ^ (m + 1) ∣ WittVector.ghostComponent m u) :
    ∀ m : ℕ, m < n → (p : WittVector p k) ∣ u.coeff m := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm; have hsum := wittVector_ghostComponent_eq_sum m u
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one] at hsum
    have hrest : (p : WittVector p k) ^ (m + 1) ∣
        ∑ i ∈ Finset.range m, (p : WittVector p k) ^ i * u.coeff i ^ p ^ (m - i) := by
      refine Finset.dvd_sum fun i hi ↦ ?_
      have him : i < m := Finset.mem_range.mp hi
      exact pow_dvd_pow_prime_pow_mul hp.out.one_lt him.le (ih i him (him.trans hm))
    have hterm : (p : WittVector p k) ^ (m + 1) ∣ (p : WittVector p k) ^ m * u.coeff m := by
      rw [show (p : WittVector p k) ^ m * u.coeff m = WittVector.ghostComponent m u -
          ∑ i ∈ Finset.range m, (p : WittVector p k) ^ i * u.coeff i ^ p ^ (m - i) by
        rw [hsum]; ring]
      exact dvd_sub (hu m hm) hrest
    obtain ⟨c, hc⟩ := hterm
    refine ⟨c, mul_left_cancel₀ (pow_ne_zero m (WittVector.p_ne_zero p k)) ?_⟩
    rw [← mul_assoc, ← pow_succ, hc]

private theorem resMod_eq_zero_of_ghost_dvd {p n : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    [CharP k p] {u : WittVector p (WittVector p k)}
    (hu : ∀ m : ℕ, m < n → (p : WittVector p k) ^ (m + 1) ∣ WittVector.ghostComponent m u) :
    resMod p n k u = 0 := by
  refine TruncatedWittVector.ext fun i ↦ ?_; dsimp only [resMod]
  change (TruncatedWittVector.map (WittVector.constantCoeff (p := p) (R := k))
    (WittVector.truncate n u)).coeff i = (0 : TruncatedWittVector p n k).coeff i
  rw [TruncatedWittVector.coeff_map, WittVector.coeff_truncate, coeff_zero]
  obtain ⟨c, hc⟩ := dvd_coeff_of_ghost_dvd hu i.1 i.2; rw [hc]
  change WittVector.constantCoeff ((p : WittVector p k) * c) = 0
  rw [map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]

private theorem resMod_wittResidueVec_eq_of_eq_mod {p n : ℕ} [hp : Fact p.Prime] {k : Type*}
    [Field k] [CharP k p] [PerfectRing k p] {a₁ a₂ : WittVector p (LaurentSeries (WittVector p k))}
    (ha : WittVector.truncate n
        (WittVector.map (HahnSeries.mapRingHom (WittVector.constantCoeff (p := p) (R := k))) a₁) =
      WittVector.truncate n
        (WittVector.map (HahnSeries.mapRingHom (WittVector.constantCoeff (p := p) (R := k))) a₂))
    (B : (LaurentSeries (WittVector p k))ˣ) :
    resMod p n k (wittResidueVec p k a₁ B) = resMod p n k (wittResidueVec p k a₂ B) := by
  rw [← sub_eq_zero, ← map_sub, show wittResidueVec p k a₁ B - wittResidueVec p k a₂ B =
    wittResidueVec p k (a₁ - a₂) B by
    rw [sub_eq_iff_eq_add, ← wittResidueVec_add_left, sub_add_cancel]]
  apply resMod_eq_zero_of_ghost_dvd; intro m hm
  rw [ghostComponent_wittResidueVec]; dsimp only [wittResidueSeq]
  have ha0 : WittVector.truncate n (WittVector.map
      (HahnSeries.mapRingHom (WittVector.constantCoeff (p := p) (R := k))) (a₁ - a₂)) = 0 := by
    rw [map_sub, map_sub, ha, sub_self]
  have hdvd : (p : LaurentSeries (WittVector p k)) ^ (m + 1) ∣
      WittVector.ghostComponent m (a₁ - a₂) := by
    rw [wittVector_ghostComponent_eq_sum]; refine Finset.dvd_sum fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    refine pow_dvd_pow_prime_pow_mul hp.out.one_lt him (laurent_p_dvd_iff.mpr fun j ↦ ?_)
    have h0 := congrArg (fun x : TruncatedWittVector p n (k⸨X⸩) ↦
      (x.coeff ⟨i, him.trans_lt hm⟩).coeff j) ha0
    simpa only [WittVector.coeff_truncate, WittVector.map_coeff, HahnSeries.coeff_mapRingHom,
      WittVector.constantCoeff_apply, coeff_zero, HahnSeries.coeff_zero] using h0
  obtain ⟨q, hq⟩ := hdvd
  rw [hq, show (p : LaurentSeries (WittVector p k)) ^ (m + 1) * q * ((B⁻¹ : _ˣ) : _) =
      ((p : WittVector p k) ^ (m + 1)) • (q * ((B⁻¹ : _ˣ) : _)) by
    rw [laurent_smul_eq_C_mul, map_pow, map_natCast, mul_assoc],
    LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact dvd_mul_right _ _

private theorem resMod_wittResidueVec_eq_of_unit_eq_mod {p n : ℕ} [Fact p.Prime] {k : Type*}
    [Field k] [CharP k p] [PerfectRing k p] (a : WittVector p (LaurentSeries (WittVector p k)))
    {B₁ B₂ : (LaurentSeries (WittVector p k))ˣ}
    (hB : HahnSeries.mapRingHom (WittVector.constantCoeff (p := p) (R := k))
        (B₁ : LaurentSeries (WittVector p k)) =
      HahnSeries.mapRingHom (WittVector.constantCoeff (p := p) (R := k))
        (B₂ : LaurentSeries (WittVector p k))) :
    resMod p n k (wittResidueVec p k a B₁) = resMod p n k (wittResidueVec p k a B₂) := by
  rw [← sub_eq_zero, ← map_sub, show wittResidueVec p k a B₁ - wittResidueVec p k a B₂ =
    wittResidueVec p k a (B₁ * B₂⁻¹) by
    rw [sub_eq_iff_eq_add, ← wittResidueVec_mul_right, mul_assoc, inv_mul_cancel, mul_one]]
  apply resMod_eq_zero_of_ghost_dvd; intro m _
  rw [ghostComponent_wittResidueVec]; dsimp only [wittResidueSeq]
  let U := B₁ * B₂⁻¹
  have hU_sub : (p : LaurentSeries (WittVector p k)) ∣ ((U : _) - 1) := by
    rw [laurent_p_dvd_iff]; intro j
    have hU1 : HahnSeries.mapRingHom (WittVector.constantCoeff (p := p) (R := k))
        ((U : LaurentSeries (WittVector p k)) - 1) = 0 := by
      rw [map_sub, map_one, show (U : LaurentSeries (WittVector p k)) =
        (B₁ : LaurentSeries (WittVector p k)) * ((B₂⁻¹ : _ˣ) : _) from rfl, map_mul, hB,
        ← map_mul, Units.mul_inv, map_one, sub_self]
    simpa only [HahnSeries.coeff_mapRingHom, HahnSeries.coeff_zero,
      WittVector.constantCoeff_apply] using congrArg (fun x : k⸨X⸩ ↦ x.coeff j) hU1
  obtain ⟨H, hH⟩ := hU_sub
  have hU_eq : (U : LaurentSeries (WittVector p k)) = 1 + (p : _) * H := by rw [← hH]; ring
  have hU_unit : IsUnit (1 + (p : LaurentSeries (WittVector p k)) * H) := hU_eq ▸ U.isUnit
  have hu_eq : U = hU_unit.unit := Units.ext hU_eq
  have hder : LaurentSeries.residuePairing (WittVector p k)
      (WittVector.ghostComponent m a * ((U⁻¹ : _ˣ) : _)) (U : _) =
      (p : WittVector p k) * LaurentSeries.residuePairing (WittVector p k)
        (WittVector.ghostComponent m a * ((hU_unit.unit⁻¹ : _ˣ) : _)) H := by
    conv_lhs => rw [hu_eq]
    have hval : (hU_unit.unit : LaurentSeries (WittVector p k)) = 1 + (p : _) * H := rfl
    conv_lhs => arg 2; rw [hval, ← nsmul_eq_mul p]
    rw [map_add, map_nsmul,
      show LaurentSeries.residuePairing (WittVector p k)
        (WittVector.ghostComponent m a * ((hU_unit.unit⁻¹ : _ˣ) : _))
        (1 : LaurentSeries (WittVector p k)) = 0 by
      simpa using LaurentSeries.residuePairing_single_zero_right (WittVector p k) _
        (1 : WittVector p k), zero_add, nsmul_eq_mul]
  rw [hder]
  simpa only [pow_one] using
    pieceB_dvd (r := m) (s := 1) (pow_dvd_derivative_ghostComponent a m) hU_unit

private theorem resMod_wittResidueVec_frob {p n : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    [CharP k p] [PerfectRing k p] (c : WittVector p (LaurentSeries (WittVector p k)))
    (B : (LaurentSeries (WittVector p k))ˣ) :
    resMod p n k (wittResidueVec p k (WittVector.map (laurentFrobLift p k) c) B) =
      frobeniusEnd (resMod p n k (wittResidueVec p k c B)) := by
  have hfrob_eq : resMod p n k (WittVector.map WittVector.frobenius (wittResidueVec p k c B)) =
      frobeniusEnd (resMod p n k (wittResidueVec p k c B)) := by
    refine TruncatedWittVector.ext fun i ↦ ?_; dsimp only [resMod]
    simp only [AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_ofClass, TruncatedWittVector.coeff_map, WittVector.coeff_truncate,
      WittVector.map_coeff,
      WittVector.constantCoeff_apply, WittVector.coeff_frobenius_charP, coeff_frobeniusEnd]
  rw [← hfrob_eq, ← sub_eq_zero, ← map_sub]
  apply resMod_eq_zero_of_ghost_dvd; intro m _
  rw [map_sub, ghostComponent_wittResidueVec, wittVector_ghostComponent_map,
    ghostComponent_wittResidueVec, ← neg_sub, dvd_neg]
  exact frob_wittResidueSeq_eq c B m

private noncomputable def laurentTeichLift (p : ℕ) [Fact p.Prime] (k : Type*) [Field k]
    (f : k⸨X⸩) : LaurentSeries (WittVector p k) :=
  f.map ({ toFun := WittVector.teichmuller p, map_zero' := WittVector.teichmuller_zero p } :
    ZeroHom k (WittVector p k))

private theorem map_laurentTeichLift (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] (f : k⸨X⸩) :
    HahnSeries.mapRingHom (WittVector.constantCoeff (p := p) (R := k)) (laurentTeichLift p k f) =
      f :=
  HahnSeries.ext (funext fun m ↦ by
    rw [HahnSeries.coeff_mapRingHom]; exact WittVector.teichmuller_coeff_zero p (f.coeff m))

private noncomputable def wittLift {p n : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    (a : TruncatedWittVector p n (k⸨X⸩)) : WittVector p (LaurentSeries (WittVector p k)) :=
  WittVector.mk p fun m ↦ laurentTeichLift p k (a.out.coeff m)

private theorem truncate_map_wittLift {p n : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    (a : TruncatedWittVector p n (k⸨X⸩)) :
    WittVector.truncate n (WittVector.map
        (HahnSeries.mapRingHom (WittVector.constantCoeff (p := p) (R := k))) (wittLift a)) = a := by
  have hm : WittVector.map (HahnSeries.mapRingHom (WittVector.constantCoeff (p := p) (R := k)))
      (wittLift a) = a.out :=
    WittVector.ext fun m ↦ by
      rw [WittVector.map_coeff]; exact map_laurentTeichLift p k (a.out.coeff m)
  rw [hm]; exact truncateFun_out a

private noncomputable def unitLift (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    (b : k⸨X⸩ˣ) : (LaurentSeries (WittVector p k))ˣ :=
  let A := WittVector p k
  let U : A⟦X⟧ :=
    PowerSeries.mk fun m ↦ WittVector.teichmuller p ((b : k⸨X⸩).powerSeriesPart.coeff m)
  have hu0 : (b : k⸨X⸩).powerSeriesPart.coeff 0 ≠ 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (PowerSeries.isUnit_iff_constantCoeff.mp
      (TauCeti.LaurentSeries.isUnit_powerSeriesPart b.ne_zero)).ne_zero
  have hU_unit : IsUnit (U : A⟦X⟧) := PowerSeries.isUnit_iff_constantCoeff.mpr <|
    WittVector.isUnit_of_coeff_zero_ne_zero _ <| by
      change (WittVector.teichmuller p ((b : k⸨X⸩).powerSeriesPart.coeff 0)).coeff 0 ≠ 0
      rw [WittVector.teichmuller_coeff_zero p]; exact hu0
  let B₀ : (LaurentSeries A)ˣ := ⟨HahnSeries.single (b : k⸨X⸩).order 1,
    HahnSeries.single (-(b : k⸨X⸩).order) 1,
    by rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]; rfl,
    by rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]; rfl⟩
  B₀ * Units.map (HahnSeries.ofPowerSeries ℤ A).toMonoidHom hU_unit.unit

private theorem map_unitLift (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    (b : k⸨X⸩ˣ) :
    HahnSeries.mapRingHom (WittVector.constantCoeff (p := p) (R := k))
        (unitLift p k b : LaurentSeries (WittVector p k)) = (b : k⸨X⸩) := by
  dsimp only [unitLift]; rw [Units.val_mul, map_mul, Units.coe_map]
  have hs : HahnSeries.mapRingHom (WittVector.constantCoeff (p := p) (R := k))
      (HahnSeries.single (b : k⸨X⸩).order (1 : WittVector p k)) =
      HahnSeries.single (b : k⸨X⸩).order (1 : k) :=
    HahnSeries.ext (funext fun j ↦ by
      rw [HahnSeries.coeff_mapRingHom, HahnSeries.coeff_single, HahnSeries.coeff_single]
      split_ifs <;> simp)
  change HahnSeries.mapRingHom (WittVector.constantCoeff (p := p) (R := k))
      (HahnSeries.single (b : k⸨X⸩).order (1 : WittVector p k)) *
    HahnSeries.mapRingHom (WittVector.constantCoeff (p := p) (R := k))
      (HahnSeries.ofPowerSeries ℤ (WittVector p k) _) = _
  rw [hs, HahnSeries.mapRingHom_apply, HahnSeries.map_ofPowerSeries,
    show PowerSeries.map (WittVector.constantCoeff (p := p) (R := k)) _ =
      (b : k⸨X⸩).powerSeriesPart from PowerSeries.ext fun m ↦ by
    rw [PowerSeries.coeff_map, IsUnit.unit_spec, PowerSeries.coeff_mk,
      WittVector.constantCoeff_apply]
    exact WittVector.teichmuller_coeff_zero p _]
  exact LaurentSeries.single_order_mul_powerSeriesPart (b : k⸨X⸩)

private noncomputable def schmidWittWitt (p n : ℕ) [Fact p.Prime] (k : Type*) [Field k]
    [CharP k p] [PerfectRing k p] (a : TruncatedWittVector p n (k⸨X⸩)) (b : k⸨X⸩ˣ) :
    TruncatedWittVector p n k :=
  resMod p n k (wittResidueVec p k (wittLift a) (unitLift p k b))

private theorem schmidWittWitt_eq_of_lifts {p n : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    [CharP k p] [PerfectRing k p] {a : TruncatedWittVector p n (k⸨X⸩)} {b : k⸨X⸩ˣ}
    {aLift : WittVector p (LaurentSeries (WittVector p k))} {B : (LaurentSeries (WittVector p k))ˣ}
    (ha : WittVector.truncate n (WittVector.map
      (HahnSeries.mapRingHom (WittVector.constantCoeff (p := p) (R := k))) aLift) = a)
    (hB : HahnSeries.mapRingHom (WittVector.constantCoeff (p := p) (R := k))
      (B : LaurentSeries (WittVector p k)) = (b : k⸨X⸩)) :
    schmidWittWitt p n k a b = resMod p n k (wittResidueVec p k aLift B) := by
  dsimp only [schmidWittWitt]
  rw [resMod_wittResidueVec_eq_of_eq_mod ((truncate_map_wittLift a).trans ha.symm) _,
    resMod_wittResidueVec_eq_of_unit_eq_mod _ ((map_unitLift p k b).trans hB.symm)]

private theorem frob_iter_sub {p n : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    (x y : TruncatedWittVector p n k) : ∀ d : ℕ,
    (frobeniusEnd (p := p) (n := n) (R := k))^[d] (x - y) =
      frobeniusEnd^[d] x - frobeniusEnd^[d] y
  | 0 => rfl
  | d + 1 => by simp only [Function.iterate_succ_apply', frob_iter_sub x y d, map_sub]

private theorem sum_range_frob_sub {p n : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    (z : TruncatedWittVector p n k) : ∀ d : ℕ,
    ∑ j ∈ Finset.range d, (frobeniusEnd (p := p) (n := n) (R := k))^[j] (frobeniusEnd z - z) =
      frobeniusEnd^[d] z - z
  | 0 => by simp
  | d + 1 => by
    rw [Finset.sum_range_succ, sum_range_frob_sub z d, frob_iter_sub,
      ← Function.iterate_succ_apply (frobeniusEnd (p := p) (n := n) (R := k)) d z]; abel

private theorem frob_finrank_eq_self {p n : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Finite k]
    [CharP k p] [Algebra (ZMod p) k] (z : TruncatedWittVector p n k) :
    (frobeniusEnd (p := p) (n := n) (R := k))^[Module.finrank (ZMod p) k] z = z := by
  let _ := Fintype.ofFinite k; refine TruncatedWittVector.ext fun i ↦ ?_
  have hcard : Fintype.card k = p ^ Module.finrank (ZMod p) k := by
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod p) (V := k)
  have hcoef : ∀ m, ((frobeniusEnd (p := p) (n := n) (R := k))^[m] z).coeff i =
      z.coeff i ^ p ^ m := fun m ↦ by
    induction m with | zero => simp | succ m ihm =>
      rw [Function.iterate_succ_apply', coeff_frobeniusEnd, ihm, ← pow_mul, ← pow_succ]
  rw [hcoef, ← hcard, FiniteField.pow_card]

private theorem wittTrace_mem_range (p n : ℕ) [Fact p.Prime] (k : Type*) [Field k] [Finite k]
    [CharP k p] [Algebra (ZMod p) k] (z : TruncatedWittVector p n k) :
    (∑ j ∈ Finset.range (Module.finrank (ZMod p) k),
        (frobeniusEnd (p := p) (n := n) (R := k))^[j] z) ∈
      (aswPrimeHom p n k).toAddMonoidHom.range := by
  rw [← ker_aswFrobMinusId_eq_range_aswPrimeHom, AddMonoidHom.mem_ker, aswFrobMinusId_apply,
    sub_eq_zero, map_sum]
  have hsum := sum_range_frob_sub z (Module.finrank (ZMod p) k)
  rw [frob_finrank_eq_self, sub_self] at hsum
  have hsum2 : ∑ j ∈ Finset.range (Module.finrank (ZMod p) k),
      (frobeniusEnd ((frobeniusEnd^[j]) z) - (frobeniusEnd^[j]) z) = 0 :=
    hsum.symm ▸ Finset.sum_congr rfl fun j _ ↦ by
      rw [frob_iter_sub,
        ← Function.iterate_succ_apply' (frobeniusEnd (p := p) (n := n) (R := k)) j z,
        Function.iterate_succ_apply]
  simpa [Finset.sum_sub_distrib, sub_eq_zero] using hsum2

private noncomputable def wittTrace (p n : ℕ) [Fact p.Prime] (k : Type*) [Field k]
    [Finite k] [CharP k p] [Algebra (ZMod p) k] : TruncatedWittVector p n k →+ ZMod (p ^ n) where
  toFun z := (wittTrace_mem_range p n k z).choose
  map_zero' := aswPrimeHom_injective p n k <| by
    have h0 : aswPrimeHom p n k (wittTrace_mem_range p n k 0).choose = _ :=
      (wittTrace_mem_range p n k 0).choose_spec
    rw [map_zero, h0, Finset.sum_eq_zero]
    intro j _; clear * -; induction j with
    | zero => rfl | succ j ih => rw [Function.iterate_succ_apply', ih, map_zero]
  map_add' x y := aswPrimeHom_injective p n k <| by
    have hxy : aswPrimeHom p n k (wittTrace_mem_range p n k (x + y)).choose = _ :=
      (wittTrace_mem_range p n k (x + y)).choose_spec
    have hx : aswPrimeHom p n k (wittTrace_mem_range p n k x).choose = _ :=
      (wittTrace_mem_range p n k x).choose_spec
    have hy : aswPrimeHom p n k (wittTrace_mem_range p n k y).choose = _ :=
      (wittTrace_mem_range p n k y).choose_spec
    rw [map_add, hxy, hx, hy, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    clear * -; induction j with
    | zero => rfl | succ j ih => simp only [Function.iterate_succ_apply', ih, map_add]

private theorem aswPrimeHom_wittTrace {p n : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Finite k]
    [CharP k p] [Algebra (ZMod p) k] (z : TruncatedWittVector p n k) :
    aswPrimeHom p n k (wittTrace p n k z) =
      ∑ j ∈ Finset.range (Module.finrank (ZMod p) k),
        (frobeniusEnd (p := p) (n := n) (R := k))^[j] z :=
  (wittTrace_mem_range p n k z).choose_spec

private theorem wittTrace_aswFrobMinusId {p n : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Finite k]
    [CharP k p] [Algebra (ZMod p) k] (z : TruncatedWittVector p n k) :
    wittTrace p n k (aswFrobMinusId p n k z) = 0 := by
  apply aswPrimeHom_injective p n k
  rw [aswPrimeHom_wittTrace, map_zero, aswFrobMinusId_apply, sum_range_frob_sub,
    frob_finrank_eq_self, sub_self]

private noncomputable def schmidWittPre (p n : ℕ) [Fact p.Prime] (k : Type*) [Field k] [Finite k]
    [CharP k p] :
    TruncatedWittVector p n (k⸨X⸩) →+ Additive (k⸨X⸩ˣ →* Multiplicative (ZMod (p ^ n))) :=
  let _ := finiteField_perfectRing p k; let _ := ZMod.algebra k p
  { toFun a := Additive.ofMul
      { toFun b := Multiplicative.ofAdd (wittTrace p n k (schmidWittWitt p n k a b))
        map_one' := Multiplicative.toAdd.injective <| by
          have h1 : schmidWittWitt p n k a 1 = 0 := by
            rw [schmidWittWitt_eq_of_lifts (aLift := wittLift a) (B := 1) (truncate_map_wittLift a)
              (map_one _), show wittResidueVec p k (wittLift a) 1 = 0 from
                wittResidueVec_ext _ _ fun m ↦ by
                  simpa [wittResidueSeq] using LaurentSeries.residuePairing_single_zero_right
                    (WittVector p k) (WittVector.ghostComponent m (wittLift a)) (1 : _), map_zero]
          change wittTrace p n k (schmidWittWitt p n k a 1) = 0; rw [h1, map_zero]
        map_mul' b₁ b₂ := Multiplicative.toAdd.injective <| by
          have hm : schmidWittWitt p n k a (b₁ * b₂) =
              schmidWittWitt p n k a b₁ + schmidWittWitt p n k a b₂ := by
            rw [schmidWittWitt_eq_of_lifts (aLift := wittLift a)
              (B := unitLift p k b₁ * unitLift p k b₂) (truncate_map_wittLift a)
              (by rw [Units.val_mul, map_mul, map_unitLift, map_unitLift, Units.val_mul]),
              wittResidueVec_mul_right, map_add]; rfl
          change wittTrace p n k (schmidWittWitt p n k a (b₁ * b₂)) =
            wittTrace p n k (schmidWittWitt p n k a b₁) +
              wittTrace p n k (schmidWittWitt p n k a b₂)
          rw [hm, map_add] }
    map_zero' := Additive.toMul.injective <| MonoidHom.ext fun b ↦
      Multiplicative.toAdd.injective <| by
        have hz : schmidWittWitt p n k 0 b = 0 := by
          rw [schmidWittWitt_eq_of_lifts (aLift := 0) (B := unitLift p k b)
            (by simp) (map_unitLift p k b), show wittResidueVec p k 0 (unitLift p k b) = 0 from
              wittResidueVec_ext _ _ fun m ↦ by simp [wittResidueSeq], map_zero]
        change wittTrace p n k (schmidWittWitt p n k 0 b) = 0; rw [hz, map_zero]
    map_add' a₁ a₂ := Additive.toMul.injective <| MonoidHom.ext fun b ↦
      Multiplicative.toAdd.injective <| by
        have ha : schmidWittWitt p n k (a₁ + a₂) b =
            schmidWittWitt p n k a₁ b + schmidWittWitt p n k a₂ b := by
          rw [schmidWittWitt_eq_of_lifts (aLift := wittLift a₁ + wittLift a₂) (B := unitLift p k b)
            (by rw [map_add, map_add, truncate_map_wittLift, truncate_map_wittLift])
            (map_unitLift p k b), wittResidueVec_add_left, map_add]; rfl
        change wittTrace p n k (schmidWittWitt p n k (a₁ + a₂) b) =
          wittTrace p n k (schmidWittWitt p n k a₁ b) + wittTrace p n k (schmidWittWitt p n k a₂ b)
        rw [ha, map_add] }

private theorem truncate_wittVector_teichmuller {p n : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (r : R) : WittVector.truncate n (WittVector.teichmuller p r) = teichmuller r := by
  refine TruncatedWittVector.ext fun i ↦ ?_; rw [WittVector.coeff_truncate]
  cases hi : (i : ℕ) with
  | zero =>
    have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp (hi ▸ i.isLt)⟩
    rw [show i = 0 from Fin.ext hi, TruncatedWittVector.coeff_teichmuller_zero]
    exact WittVector.teichmuller_coeff_zero p r
  | succ _ =>
    rw [TruncatedWittVector.coeff_teichmuller_of_ne_zero r (by omega)]
    exact WittVector.teichmuller_coeff_pos p r _ (by omega)

/-- **The Schmid–Witt residue symbol pairing**
`[·, ·)_n : AswCoker p n (k⸨X⸩) →+ Additive ((k⸨X⸩)ˣ →* Multiplicative (ZMod (p ^ n)))`
over a finite field `k` of characteristic `p`. -/
noncomputable def schmidWittSymbol (p n : ℕ) [Fact p.Prime] (k : Type*) [Field k] [Finite k]
    [CharP k p] :
    AswCoker p n (k⸨X⸩) →+ Additive (k⸨X⸩ˣ →* Multiplicative (ZMod (p ^ n))) :=
  let _ := finiteField_perfectRing p k; let _ := ZMod.algebra k p
  QuotientAddGroup.lift (aswFrobMinusId p n (k⸨X⸩)).range (schmidWittPre p n k) (by
    rintro _ ⟨c, rfl⟩; rw [AddMonoidHom.mem_ker]; apply Additive.toMul.injective
    apply MonoidHom.ext; intro b; apply Multiplicative.toAdd.injective
    let _ : WittVector.IsModPFrobeniusLift p (laurentFrobLift p k) :=
      isModPFrobeniusLift_laurentFrobLift
    have hc_frob : schmidWittWitt p n k (aswFrobMinusId p n (k⸨X⸩) c) b =
        aswFrobMinusId p n k (schmidWittWitt p n k c b) := by
      have hf_lift : WittVector.truncate n (WittVector.map
          (HahnSeries.mapRingHom (WittVector.constantCoeff (p := p) (R := k)))
          (WittVector.map (laurentFrobLift p k) (wittLift c))) = frobeniusEnd c := by
        let π : LaurentSeries (WittVector p k) →+* k⸨X⸩ :=
          HahnSeries.mapRingHom (WittVector.constantCoeff (p := p) (R := k))
        have hcomm : WittVector.map π (WittVector.map (laurentFrobLift p k) (wittLift c)) =
            WittVector.frobenius (WittVector.map π (wittLift c)) := by
          refine WittVector.ext fun m ↦ ?_
          rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.coeff_frobenius_charP,
            WittVector.map_coeff]
          have hmod := (WittVector.isModPFrobeniusLift_iff.mp
            (isModPFrobeniusLift_laurentFrobLift (p := p) (k := k))) ((wittLift c).coeff m)
          have hq := laurent_p_dvd_iff.mp hmod
          refine HahnSeries.ext (funext fun j ↦ ?_)
          have h0 : (π (laurentFrobLift p k ((wittLift c).coeff m) -
              (wittLift c).coeff m ^ p)).coeff j = 0 :=
            (HahnSeries.coeff_mapRingHom _ _ j).trans (hq j)
          rw [map_sub, map_pow, HahnSeries.coeff_sub, sub_eq_zero] at h0; exact h0
        rw [hcomm, ← frobeniusEnd_wittVector_truncate, truncate_map_wittLift]
      rw [aswFrobMinusId_apply, schmidWittWitt_eq_of_lifts (aLift := WittVector.map
          (laurentFrobLift p k) (wittLift c) - wittLift c) (B := unitLift p k b)
        (by rw [map_sub, map_sub, hf_lift, truncate_map_wittLift]) (map_unitLift p k b)]
      have hsub : wittResidueVec p k (WittVector.map (laurentFrobLift p k) (wittLift c) -
          wittLift c) (unitLift p k b) =
          wittResidueVec p k (WittVector.map (laurentFrobLift p k) (wittLift c)) (unitLift p k b) -
          wittResidueVec p k (wittLift c) (unitLift p k b) := by
        rw [eq_sub_iff_add_eq, ← wittResidueVec_add_left, sub_add_cancel]
      rw [hsub, map_sub, resMod_wittResidueVec_frob]; rfl
    change wittTrace p n k (schmidWittWitt p n k (aswFrobMinusId p n (k⸨X⸩) c) b) = 0
    rw [hc_frob, wittTrace_aswFrobMinusId])

/-- Scalar value `[q, b)_n ∈ ZMod (p ^ n)` of the Schmid–Witt residue symbol. -/
@[expose] noncomputable def schmidWittRes {p n : ℕ} [Fact p.Prime] (k : Type*) [Field k] [Finite k]
    [CharP k p] (q : AswCoker p n (k⸨X⸩)) (b : k⸨X⸩ˣ) : ZMod (p ^ n) :=
  Multiplicative.toAdd (Additive.toMul (schmidWittSymbol p n k q) b)

private theorem schmidWittRes_mk {p n : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Finite k]
    [CharP k p] [Algebra (ZMod p) k] (a : TruncatedWittVector p n (k⸨X⸩)) (b : k⸨X⸩ˣ) :
    let _ := finiteField_perfectRing p k
    schmidWittRes k (aswCokerMk p n (k⸨X⸩) a) b = wittTrace p n k (schmidWittWitt p n k a b) := by
  have h : schmidWittSymbol p n k (aswCokerMk p n (k⸨X⸩) a) = schmidWittPre p n k a := by
    unfold schmidWittSymbol; exact QuotientAddGroup.lift_mk (aswFrobMinusId p n (k⸨X⸩)).range _ a
  unfold schmidWittRes; rw [h]
  let _ := finiteField_perfectRing p k
  exact congrArg (fun inst ↦ @wittTrace p n _ k _ _ _ inst (schmidWittWitt p n k a b))
    (Subsingleton.elim (ZMod.algebra k p) ‹Algebra (ZMod p) k›)

@[simp] theorem schmidWittRes_add_left {p n : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Finite k]
    [CharP k p] (q₁ q₂ : AswCoker p n (k⸨X⸩)) (b : k⸨X⸩ˣ) :
    schmidWittRes k (q₁ + q₂) b = schmidWittRes k q₁ b + schmidWittRes k q₂ b := by
  dsimp only [schmidWittRes]; rw [map_add, toMul_add]; rfl

@[simp] theorem schmidWittRes_mul_right {p n : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Finite k]
    [CharP k p] (q : AswCoker p n (k⸨X⸩)) (b₁ b₂ : k⸨X⸩ˣ) :
    schmidWittRes k q (b₁ * b₂) = schmidWittRes k q b₁ + schmidWittRes k q b₂ := by
  dsimp only [schmidWittRes]; rw [map_mul, toAdd_mul]

@[simp] theorem schmidWittRes_cokerTruncate {p n m : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    [Finite k] [CharP k p] (hm : m ≤ n) (q : AswCoker p n (k⸨X⸩)) (b : k⸨X⸩ˣ) :
    schmidWittRes k (cokerTruncate (k⸨X⸩) hm q) b =
      ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ m)) (schmidWittRes k q b) := by
  let _ := finiteField_perfectRing p k; let _ := ZMod.algebra k p
  obtain ⟨a, rfl⟩ := aswCokerMk_surjective p n (k⸨X⸩) q
  rw [cokerTruncate_mk, schmidWittRes_mk, schmidWittRes_mk]
  let aLift := wittLift a
  have htr : WittVector.truncate m (WittVector.map
      (HahnSeries.mapRingHom (WittVector.constantCoeff (p := p) (R := k))) aLift) =
      truncate hm a := by rw [← truncate_wittVector_truncate hm, truncate_map_wittLift]
  rw [schmidWittWitt_eq_of_lifts (aLift := aLift) (B := unitLift p k b) (truncate_map_wittLift a)
    (map_unitLift p k b), schmidWittWitt_eq_of_lifts (aLift := aLift) (B := unitLift p k b) htr
    (map_unitLift p k b)]
  apply aswPrimeHom_injective p m k
  rw [aswPrimeHom_wittTrace, ← truncate_aswPrimeHom p n hm, aswPrimeHom_wittTrace, map_sum]
  have hiter : ∀ (j : ℕ) (u : TruncatedWittVector p n k),
      truncate hm ((frobeniusEnd (p := p) (n := n) (R := k))^[j] u) =
      (frobeniusEnd (p := p) (n := m) (R := k))^[j] (truncate hm u) := fun j u ↦ by
    induction j with | zero => simp | succ j ihj =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', truncate_frobeniusEnd, ihj]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hiter]; congr 1
  change TruncatedWittVector.map WittVector.constantCoeff (WittVector.truncate m _) =
    truncate hm (TruncatedWittVector.map WittVector.constantCoeff (WittVector.truncate n _))
  rw [← map_truncate, truncate_wittVector_truncate hm]

@[simp] theorem schmidWittRes_cokerVerschiebung {p n : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    [Finite k] [CharP k p] (q : AswCoker p n (k⸨X⸩)) (b : k⸨X⸩ˣ) :
    schmidWittRes k (cokerVerschiebung p n (k⸨X⸩) q) b = zmodPowMulP p n (schmidWittRes k q b) := by
  let _ := finiteField_perfectRing p k; let _ := ZMod.algebra k p
  obtain ⟨a, rfl⟩ := aswCokerMk_surjective p n (k⸨X⸩) q
  rw [cokerVerschiebung_mk, schmidWittRes_mk, schmidWittRes_mk]
  let aLift := wittLift a
  have hva : WittVector.truncate (n + 1) (WittVector.map
      (HahnSeries.mapRingHom (WittVector.constantCoeff (p := p) (R := k)))
      (WittVector.verschiebung aLift)) = verschiebung a := by
    rw [WittVector.map_verschiebung, ← verschiebung_wittVector_truncate, truncate_map_wittLift]
  have hv_vec : wittResidueVec p k (WittVector.verschiebung aLift) (unitLift p k b) =
      WittVector.verschiebung (wittResidueVec p k aLift (unitLift p k b)) := by
    apply wittResidueVec_ext; intro m; cases m with
    | zero =>
      rw [ghostComponent_wittResidueVec, ghostComponent_zero_verschiebung]
      simp [wittResidueSeq, ghostComponent_zero_verschiebung]
    | succ m =>
      rw [ghostComponent_wittResidueVec, WittVector.ghostComponent_verschiebung]
      dsimp only [wittResidueSeq]
      rw [WittVector.ghostComponent_verschiebung, ← nsmul_eq_mul, smul_mul_assoc, map_nsmul,
        LinearMap.smul_apply, nsmul_eq_mul, ghostComponent_wittResidueVec]; rfl
  rw [schmidWittWitt_eq_of_lifts (aLift := WittVector.verschiebung aLift) (B := unitLift p k b) hva
    (map_unitLift p k b), hv_vec,
    schmidWittWitt_eq_of_lifts (aLift := aLift) (B := unitLift p k b) (truncate_map_wittLift a)
      (map_unitLift p k b)]
  apply aswPrimeHom_injective p (n + 1) k
  rw [aswPrimeHom_wittTrace, ← verschiebung_aswPrimeHom p n, aswPrimeHom_wittTrace, map_sum]
  have hiter : ∀ (j : ℕ) (u : TruncatedWittVector p n k),
      verschiebung ((frobeniusEnd (p := p) (n := n) (R := k))^[j] u) =
      (frobeniusEnd (p := p) (n := n + 1) (R := k))^[j] (verschiebung u) := fun j u ↦ by
    induction j with | zero => simp | succ j ihj =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', verschiebung_frobeniusEnd,
        ihj]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hres_v : resMod p (n + 1) k
      (WittVector.verschiebung (wittResidueVec p k aLift (unitLift p k b))) =
      verschiebung (resMod p n k (wittResidueVec p k aLift (unitLift p k b))) := by
    change TruncatedWittVector.map WittVector.constantCoeff
        (WittVector.truncate (n + 1) (WittVector.verschiebung _)) =
      verschiebung (TruncatedWittVector.map WittVector.constantCoeff (WittVector.truncate n _))
    rw [← verschiebung_wittVector_truncate, map_verschiebung]
  rw [hres_v, ← hiter]

/-- At length `1`, `[a, b)_1` equals `Tr_{k/𝔽_p}(Res_X(a₀ db/b))`. -/
theorem schmidWittRes_lengthOne {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Finite k]
    [CharP k p] [Algebra (ZMod p) k] (x₀ : k⸨X⸩) (b : k⸨X⸩ˣ) :
    (ZMod.cast (schmidWittRes k (aswCokerMk p 1 (k⸨X⸩) (lengthOneRingEquiv.symm x₀)) b) : ZMod p) =
      Algebra.trace (ZMod p) k ((x₀ * ((b⁻¹ : k⸨X⸩ˣ) : k⸨X⸩) *
        LaurentSeries.derivative k (b : k⸨X⸩)).coeff (-1)) := by
  let _ := Fintype.ofFinite k; let _ := finiteField_perfectRing p k
  have hsw : lengthOneRingEquiv (schmidWittWitt p 1 k (lengthOneRingEquiv.symm x₀) b) =
      (x₀ * ((b⁻¹ : k⸨X⸩ˣ) : k⸨X⸩) * LaurentSeries.derivative k (b : k⸨X⸩)).coeff (-1) := by
    rw [schmidWittWitt_eq_of_lifts (aLift := wittLift (lengthOneRingEquiv.symm x₀))
      (B := unitLift p k b) (truncate_map_wittLift _) (map_unitLift p k b)]
    rw [lengthOneRingEquiv_apply]
    change (TruncatedWittVector.map WittVector.constantCoeff
      (WittVector.truncate 1 (wittResidueVec p k _ _))).coeff 0 = _
    rw [TruncatedWittVector.coeff_map, WittVector.coeff_truncate]
    change WittVector.constantCoeff ((wittResidueVec p k _ _).coeff 0) = _
    have h0 : (wittResidueVec p k (wittLift (lengthOneRingEquiv.symm x₀))
        (unitLift p k b)).coeff 0 =
        wittResidueSeq p k (wittLift (lengthOneRingEquiv.symm x₀)) (unitLift p k b) 0 := by
      have hg := ghostComponent_wittResidueVec p k (wittLift (lengthOneRingEquiv.symm x₀))
        (unitLift p k b) 0
      rw [wittVector_ghostComponent_eq_sum] at hg
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, tsub_zero,
        pow_one] at hg
      exact hg
    rw [h0]; dsimp only [wittResidueSeq]
    rw [wittVector_ghostComponent_eq_sum]
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, tsub_zero,
      pow_one]
    rw [LaurentSeries.residuePairing_apply, mul_assoc]
    change (WittVector.constantCoeff (p := p) (R := k)) _ = _
    have ha0 : HahnSeries.mapRingHom (WittVector.constantCoeff (p := p) (R := k))
        ((wittLift (lengthOneRingEquiv.symm x₀)).coeff 0) = x₀ := by
      dsimp only [wittLift]
      have htr := congrArg (fun t : TruncatedWittVector p 1 (k⸨X⸩) ↦ t.coeff 0)
        (truncateFun_out (lengthOneRingEquiv.symm x₀))
      change (WittVector.truncate 1 (lengthOneRingEquiv.symm x₀).out).coeff 0 = _ at htr
      rw [WittVector.coeff_truncate, Fin.val_zero] at htr
      rw [WittVector.coeff_mk, map_laurentTeichLift, htr, ← lengthOneRingEquiv_apply,
        lengthOneRingEquiv.apply_symm_apply]
    have hb_inv : HahnSeries.mapRingHom (WittVector.constantCoeff (p := p) (R := k))
        (((unitLift p k b)⁻¹ : (LaurentSeries (WittVector p k))ˣ) :
          LaurentSeries (WittVector p k)) = ((b⁻¹ : k⸨X⸩ˣ) : k⸨X⸩) := by
      apply mul_left_cancel₀ (a := (b : k⸨X⸩)) b.ne_zero
      conv_lhs => rw [← map_unitLift p k b, ← map_mul, Units.mul_inv, map_one]
      conv_rhs => rw [Units.mul_inv]
    have hb_der : HahnSeries.mapRingHom (WittVector.constantCoeff (p := p) (R := k))
        (LaurentSeries.derivative (WittVector p k)
          (unitLift p k b : LaurentSeries (WittVector p k))) =
        LaurentSeries.derivative k (b : k⸨X⸩) := by
      refine HahnSeries.ext (funext fun j ↦ ?_)
      rw [HahnSeries.coeff_mapRingHom, LaurentSeries.coeff_derivative,
        LaurentSeries.coeff_derivative, map_zsmul, ← map_unitLift p k b,
        HahnSeries.coeff_mapRingHom]
    rw [← HahnSeries.coeff_mapRingHom, map_mul, map_mul, ← mul_assoc, ha0, hb_inv, hb_der]
  have hc_eq := aswPrimeHom_wittTrace (p := p) (n := 1) (k := k)
    (schmidWittWitt p 1 k (lengthOneRingEquiv.symm x₀) b)
  apply ZMod.castHom_injective k
  have hlhs : ZMod.castHom (dvd_rfl : p ∣ p) k (ZMod.cast (schmidWittRes k (aswCokerMk p 1 (k⸨X⸩)
      (lengthOneRingEquiv.symm x₀)) b) : ZMod p) =
      (aswPrimeHom p 1 k (schmidWittRes k (aswCokerMk p 1 (k⸨X⸩)
        (lengthOneRingEquiv.symm x₀)) b)).coeff 0 := by
    let r := schmidWittRes k (aswCokerMk p 1 (k⸨X⸩) (lengthOneRingEquiv.symm x₀)) b
    change ZMod.castHom (dvd_rfl : p ∣ p) k (ZMod.cast r : ZMod p) = (aswPrimeHom p 1 k r).coeff 0
    have hl : ZMod.castHom (dvd_rfl : p ∣ p) k (ZMod.cast r : ZMod p) = (r.val : k) := by
      rw [ZMod.cast_eq_val, map_natCast]
    have hr : (aswPrimeHom p 1 k r).coeff 0 = (r.val : k) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val r]
      rw [map_natCast, ← lengthOneRingEquiv_apply, map_natCast]
    exact hl.trans hr.symm
  rw [hlhs, schmidWittRes_mk, hc_eq, ← lengthOneRingEquiv_apply, map_sum]
  have htr_alg : ZMod.castHom (dvd_rfl : p ∣ p) k (Algebra.trace (ZMod p) k
      ((x₀ * ((b⁻¹ : k⸨X⸩ˣ) : k⸨X⸩) * LaurentSeries.derivative k (b : k⸨X⸩)).coeff (-1))) =
      ∑ i ∈ Finset.range (Module.finrank (ZMod p) k),
        ((x₀ * ((b⁻¹ : k⸨X⸩ˣ) : k⸨X⸩) * LaurentSeries.derivative k (b : k⸨X⸩)).coeff (-1)) ^
          p ^ i := by
    have halg : algebraMap (ZMod p) k = ZMod.castHom dvd_rfl k := RingHom.ext_zmod _ _
    simpa [ZMod.card, halg] using FiniteField.algebraMap_trace_eq_sum_pow (K := ZMod p) (L := k)
      ((x₀ * ((b⁻¹ : k⸨X⸩ˣ) : k⸨X⸩) * LaurentSeries.derivative k (b : k⸨X⸩)).coeff (-1))
  rw [htr_alg]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcoef : ∀ m (u : TruncatedWittVector p 1 k),
      ((frobeniusEnd (p := p) (n := 1) (R := k))^[m] u).coeff 0 = (u.coeff 0) ^ p ^ m := by
    intro m; induction m with | zero => simp | succ m ihm =>
      intro u; rw [Function.iterate_succ_apply', coeff_frobeniusEnd, ihm, ← pow_mul, ← pow_succ]
  rw [lengthOneRingEquiv_apply, hcoef j, ← lengthOneRingEquiv_apply, hsw]

/-- Unramified vanishing: `[x, u)_n = 0` for `x ∈ W_n(k⟦X⟧)` and `u ∈ k⟦X⟧ˣ`. -/
theorem schmidWittRes_unramified {p n : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Finite k]
    [CharP k p] (x : TruncatedWittVector p n (k⟦X⟧)) (u : k⟦X⟧ˣ) :
    schmidWittRes k
      (aswCokerMk p n (k⸨X⸩) (TruncatedWittVector.map (HahnSeries.ofPowerSeries ℤ k) x))
      (Units.map (HahnSeries.ofPowerSeries ℤ k).toMonoidHom u) = 0 := by
  let _ := finiteField_perfectRing p k; let _ := ZMod.algebra k p; let A := WittVector p k
  let xLift : WittVector p (A⟦X⟧) := WittVector.mk p fun m ↦
    PowerSeries.mk fun j ↦ WittVector.teichmuller p ((x.out.coeff m).coeff j)
  let aLift : WittVector p (LaurentSeries A) := WittVector.map (HahnSeries.ofPowerSeries ℤ A) xLift
  let U : A⟦X⟧ := PowerSeries.mk fun j ↦ WittVector.teichmuller p ((u : k⟦X⟧).coeff j)
  have hU_unit : IsUnit U := PowerSeries.isUnit_iff_constantCoeff.mpr <|
    WittVector.isUnit_of_coeff_zero_ne_zero _ <| by
      have hu0 := (PowerSeries.isUnit_iff_constantCoeff.mp u.isUnit).ne_zero
      change (WittVector.teichmuller p (PowerSeries.coeff 0 (u : k⟦X⟧))).coeff 0 ≠ 0
      rwa [WittVector.teichmuller_coeff_zero p, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  let B := Units.map (HahnSeries.ofPowerSeries ℤ A).toMonoidHom hU_unit.unit
  have ha_eq : WittVector.truncate n (WittVector.map
      (HahnSeries.mapRingHom (WittVector.constantCoeff (p := p) (R := k))) aLift) =
      TruncatedWittVector.map (HahnSeries.ofPowerSeries ℤ k) x := by
    have hx_out : WittVector.truncate n (WittVector.map
        (PowerSeries.map (WittVector.constantCoeff (p := p) (R := k))) xLift) = x := by
      have hm : WittVector.map (PowerSeries.map (WittVector.constantCoeff (p := p) (R := k)))
          xLift = x.out := WittVector.ext fun m ↦ by
        rw [WittVector.map_coeff]; refine PowerSeries.ext fun j ↦ ?_
        rw [PowerSeries.coeff_map, WittVector.coeff_mk, PowerSeries.coeff_mk,
          WittVector.constantCoeff_apply]; exact WittVector.teichmuller_coeff_zero p _
      rw [hm]; exact truncateFun_out x
    rw [show WittVector.map (HahnSeries.mapRingHom (WittVector.constantCoeff (p := p) (R := k)))
        aLift = WittVector.map (HahnSeries.ofPowerSeries ℤ k)
          (WittVector.map (PowerSeries.map (WittVector.constantCoeff (p := p) (R := k))) xLift) from
      WittVector.ext fun m ↦ by
        rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff,
          HahnSeries.mapRingHom_apply, HahnSeries.map_ofPowerSeries],
      ← map_wittVector_truncate (f := HahnSeries.ofPowerSeries ℤ k), hx_out]
  have hB_eq : HahnSeries.mapRingHom (WittVector.constantCoeff (p := p) (R := k)) (B : _) =
      ((Units.map (HahnSeries.ofPowerSeries ℤ k).toMonoidHom u : k⸨X⸩ˣ) : k⸨X⸩) := by
    rw [HahnSeries.mapRingHom_apply, show (B : LaurentSeries A) =
      HahnSeries.ofPowerSeries ℤ A U from rfl, HahnSeries.map_ofPowerSeries]
    change HahnSeries.ofPowerSeries ℤ k _ = HahnSeries.ofPowerSeries ℤ k (u : k⟦X⟧)
    congr 1; refine PowerSeries.ext fun j ↦ ?_
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, WittVector.constantCoeff_apply]
    exact WittVector.teichmuller_coeff_zero p _
  have hres0 : wittResidueVec p k aLift B = 0 := by
    apply wittResidueVec_ext; intro m
    rw [ghostComponent_wittResidueVec, map_zero]; dsimp only [wittResidueSeq]
    rw [show WittVector.ghostComponent m aLift * ((B⁻¹ : _ˣ) : _) =
        (HahnSeries.ofPowerSeries ℤ A) (WittVector.ghostComponent m xLift *
          ((hU_unit.unit⁻¹ : A⟦X⟧ˣ) : A⟦X⟧)) by rw [map_mul, ← wittVector_ghostComponent_map]; rfl]
    exact LaurentSeries.residuePairing_coe_powerSeries A _ _
  rw [schmidWittRes_mk, schmidWittWitt_eq_of_lifts ha_eq hB_eq, hres0, map_zero, map_zero]

/-- Evaluation on constant prime Witt vectors: `[κ_n(c), b)_n = [k : 𝔽_p] * c * v_X(b)`. -/
theorem schmidWittRes_aswPrimeHom {p n : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Finite k]
    [CharP k p] [Algebra (ZMod p) k] (c : ZMod (p ^ n)) (b : k⸨X⸩ˣ) :
    schmidWittRes k (aswCokerMk p n (k⸨X⸩) (aswPrimeHom p n (k⸨X⸩) c)) b =
      (Module.finrank (ZMod p) k : ZMod (p ^ n)) * c * ((b : k⸨X⸩).order : ZMod (p ^ n)) := by
  let _ := finiteField_perfectRing p k; let A := WittVector p k
  let aLift : WittVector p (LaurentSeries A) := (c.val : ℕ)
  have ha_eq : WittVector.truncate n (WittVector.map
      (HahnSeries.mapRingHom (WittVector.constantCoeff (p := p) (R := k))) aLift) =
      aswPrimeHom p n (k⸨X⸩) c := by
    rw [show aLift = (c.val : WittVector p (LaurentSeries A)) from rfl, map_natCast, map_natCast,
      ← map_natCast (aswPrimeHom p n (k⸨X⸩)), ZMod.natCast_zmod_val]
  let B := unitLift p k b; let o := (b : k⸨X⸩).order
  let U : A⟦X⟧ := PowerSeries.mk fun j ↦
    WittVector.teichmuller p ((b : k⸨X⸩).powerSeriesPart.coeff j)
  have hu0 : (b : k⸨X⸩).powerSeriesPart.coeff 0 ≠ 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (PowerSeries.isUnit_iff_constantCoeff.mp
      (TauCeti.LaurentSeries.isUnit_powerSeriesPart b.ne_zero)).ne_zero
  have hU_unit : IsUnit U := PowerSeries.isUnit_iff_constantCoeff.mpr <|
    WittVector.isUnit_of_coeff_zero_ne_zero _ <| by
      change (WittVector.teichmuller p ((b : k⸨X⸩).powerSeriesPart.coeff 0)).coeff 0 ≠ 0
      rw [WittVector.teichmuller_coeff_zero p]; exact hu0
  let Bo : (LaurentSeries A)ˣ := ⟨HahnSeries.single o 1, HahnSeries.single (-o) 1,
    by rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]; rfl,
    by rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]; rfl⟩
  let Bu : (LaurentSeries A)ˣ := Units.map (HahnSeries.ofPowerSeries ℤ A).toMonoidHom hU_unit.unit
  have hres_eq : wittResidueVec p k aLift B = ((c.val : ℤ) * o : WittVector p A) := by
    apply wittResidueVec_ext; intro m
    rw [ghostComponent_wittResidueVec, ← Int.cast_natCast c.val, ← Int.cast_mul, map_intCast]
    dsimp only [wittResidueSeq]
    have hB_inv : (((Bo * Bu)⁻¹ : (LaurentSeries A)ˣ) : LaurentSeries A) =
        ((Bo⁻¹ : _ˣ) : _) * ((Bu⁻¹ : _ˣ) : _) := by rw [mul_inv_rev, Units.val_mul]; ring
    rw [show WittVector.ghostComponent m aLift = (c.val : LaurentSeries A) by
        dsimp only [aLift]; rw [map_natCast],
      show B = Bo * Bu from rfl, hB_inv, Units.val_mul, LaurentSeries.residuePairing_mul_right,
      show (c.val : LaurentSeries A) * (((Bo⁻¹ : _ˣ) : _) * ((Bu⁻¹ : _ˣ) : _)) * (Bu : _) =
        (c.val : LaurentSeries A) * ((Bo⁻¹ : _ˣ) : _) by
        rw [mul_assoc, mul_assoc, Units.inv_mul, mul_one],
      show (c.val : LaurentSeries A) * (((Bo⁻¹ : _ˣ) : _) * ((Bu⁻¹ : _ˣ) : _)) * (Bo : _) =
        (c.val : LaurentSeries A) * ((Bu⁻¹ : _ˣ) : _) by
        calc _ = (c.val : LaurentSeries A) * ((Bu⁻¹ : _ˣ) : _) * (((Bo⁻¹ : _ˣ) : _) * (Bo : _)) :=
            by ring
          _ = _ := by rw [Units.inv_mul, mul_one]]
    have hps : LaurentSeries.residuePairing A ((c.val : LaurentSeries A) * ((Bu⁻¹ : _ˣ) : _))
        (Bu : _) = 0 := by
      have hBu_inv : ((Bu⁻¹ : (LaurentSeries A)ˣ) : LaurentSeries A) =
          HahnSeries.ofPowerSeries ℤ A ((hU_unit.unit⁻¹ : A⟦X⟧ˣ) : A⟦X⟧) := by
        dsimp only [Bu]; rw [← map_inv, Units.coe_map]; rfl
      rw [show (Bu : LaurentSeries A) = HahnSeries.ofPowerSeries ℤ A U from rfl, hBu_inv,
        show (c.val : LaurentSeries A) =
          HahnSeries.ofPowerSeries ℤ A (c.val : A⟦X⟧) from (map_natCast _ _).symm, ← map_mul]
      exact LaurentSeries.residuePairing_coe_powerSeries A _ _
    have hsing : LaurentSeries.residuePairing A ((c.val : LaurentSeries A) * ((Bo⁻¹ : _ˣ) : _))
        (Bo : _) = ((c.val : ℤ) * o : A) := by
      change LaurentSeries.residuePairing A ((c.val : LaurentSeries A) * HahnSeries.single (-o) 1)
        (HahnSeries.single o 1) = _
      rw [show (c.val : LaurentSeries A) * HahnSeries.single (-o) 1 =
          HahnSeries.single (-o) (c.val : A) from HahnSeries.ext (funext fun j ↦ by
        rw [← nsmul_eq_mul, HahnSeries.coeff_nsmul, Pi.smul_apply, HahnSeries.coeff_single,
          HahnSeries.coeff_single]; split_ifs <;> simp),
        LaurentSeries.residuePairing_single, neg_add_cancel]
      simp [zsmul_eq_mul, mul_comm]
    rw [hps, add_zero, hsing]; push_cast; rfl
  have hmod : schmidWittWitt p n k (aswPrimeHom p n (k⸨X⸩) c) b =
      aswPrimeHom p n k (c * (o : ZMod (p ^ n))) := by
    rw [schmidWittWitt_eq_of_lifts ha_eq (map_unitLift p k b), hres_eq]
    dsimp only [resMod]
    change TruncatedWittVector.map WittVector.constantCoeff
      (WittVector.truncate n ((c.val : ℤ) * o : WittVector p A)) = _
    rw [show ((c.val : ℤ) * o : WittVector p A) = (((c.val : ℤ) * o : ℤ) : WittVector p A) by
        push_cast; rfl,
      map_intCast, map_intCast, ← map_intCast (aswPrimeHom p n k), Int.cast_mul,
      Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [schmidWittRes_mk, hmod]; apply aswPrimeHom_injective p n k
  have hfix : ∀ m, (frobeniusEnd (p := p) (n := n) (R := k))^[m]
      (aswPrimeHom p n k (c * (o : ZMod (p ^ n)))) =
        aswPrimeHom p n k (c * (o : ZMod (p ^ n))) := fun m ↦ by
    induction m with | zero => simp | succ m ihm =>
      rw [Function.iterate_succ_apply', ihm, frobeniusEnd_aswPrimeHom]
  rw [aswPrimeHom_wittTrace, Finset.sum_congr rfl (fun j _ ↦ hfix j), Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, map_mul, map_mul,
    ← map_natCast (aswPrimeHom p n k) (Module.finrank (ZMod p) k), ← mul_assoc, ← map_mul]

/-- Teichmüller self-annihilation: `[[b], b)_n = 0` for every `b ∈ k⸨X⸩ˣ`. -/
theorem schmidWittRes_teichmuller_self {p n : ℕ} [hp : Fact p.Prime] {k : Type*} [Field k]
    [Finite k] [CharP k p] (b : k⸨X⸩ˣ) :
    schmidWittRes k (aswCokerMk p n (k⸨X⸩) (teichmuller (b : k⸨X⸩))) b = 0 := by
  let _ := finiteField_perfectRing p k; let _ := ZMod.algebra k p; let A := WittVector p k
  let B := unitLift p k b
  let aLift : WittVector p (LaurentSeries A) := WittVector.teichmuller p (B : _)
  have ha_eq : WittVector.truncate n (WittVector.map
      (HahnSeries.mapRingHom (WittVector.constantCoeff (p := p) (R := k))) aLift) =
      teichmuller (b : k⸨X⸩) := by
    rw [WittVector.map_teichmuller, map_unitLift p k b, truncate_wittVector_teichmuller]
  have hres0 : wittResidueVec p k aLift B = 0 := by
    apply wittResidueVec_ext; intro m
    rw [ghostComponent_wittResidueVec, map_zero]; dsimp only [wittResidueSeq]
    rw [WittVector.ghostComponent_teichmuller]
    have hpow_ge : 1 ≤ p ^ m := Nat.one_le_pow m p hp.out.pos
    have hmul : (p : A) ^ m * LaurentSeries.residuePairing A
        ((B : LaurentSeries A) ^ p ^ m * ((B⁻¹ : _ˣ) : _)) (B : _) = 0 := by
      have hlin := map_nsmul (LaurentSeries.residuePairing A
        ((B : LaurentSeries A) ^ p ^ m * ((B⁻¹ : _ˣ) : _))) (p ^ m) (B : LaurentSeries A)
      rw [← Nat.cast_pow p m, ← nsmul_eq_mul (p ^ m), ← hlin,
        LaurentSeries.residuePairing_apply, map_nsmul (LaurentSeries.derivative A) (p ^ m),
        nsmul_eq_mul]
      have hdp := laurent_derivative_pow (B : LaurentSeries A) (p ^ m)
      have hpow_split : (B : LaurentSeries A) ^ p ^ m =
          (B : LaurentSeries A) * (B : LaurentSeries A) ^ (p ^ m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hpow_ge, pow_succ']
      rw [show (B : LaurentSeries A) ^ p ^ m * ((B⁻¹ : _ˣ) : _) *
            (((p ^ m : ℕ) : LaurentSeries A) * LaurentSeries.derivative A (B : LaurentSeries A)) =
          LaurentSeries.derivative A ((B : LaurentSeries A) ^ p ^ m) by
        rw [hdp, hpow_split, show (B : LaurentSeries A) * (B : LaurentSeries A) ^ (p ^ m - 1) *
            ((B⁻¹ : _ˣ) : _) = ((B : LaurentSeries A) * ((B⁻¹ : _ˣ) : _)) *
              (B : LaurentSeries A) ^ (p ^ m - 1) by ring,
          Units.mul_inv, one_mul]; ring]
      exact LaurentSeries.coeff_neg_one_derivative _
    exact ((isSMulRegular_wittVector_p p k).pow m).eq_iff.mp (by simpa [mul_zero] using hmul)
  rw [schmidWittRes_mk, schmidWittWitt_eq_of_lifts ha_eq (map_unitLift p k b), hres0, map_zero,
    map_zero]

end SchmidWittResidueSymbol

/-! ### 5. Non-Vacuity and Concrete Witnesses -/

section SchmidWittNonVacuity

private noncomputable def oneSubXUnit (R : Type*) [CommRing R] : R⸨X⸩ˣ :=
  let u : R⟦X⟧ := 1 - PowerSeries.X
  have hu : IsUnit u := PowerSeries.isUnit_iff_constantCoeff.mpr <| by simp [u]
  Units.map (HahnSeries.ofPowerSeries ℤ R).toMonoidHom hu.unit

private theorem oneSubXUnit_val (R : Type*) [CommRing R] :
    (oneSubXUnit R : R⸨X⸩) = 1 - HahnSeries.single 1 (1 : R) := by
  change (HahnSeries.ofPowerSeries ℤ R (1 - PowerSeries.X) : R⸨X⸩) = _
  rw [map_sub, map_one, HahnSeries.ofPowerSeries_X]

private theorem coeff_oneSubXUnit_inv (R : Type*) [CommRing R] (j : ℕ) :
    (((oneSubXUnit R)⁻¹ : R⸨X⸩ˣ) : R⸨X⸩).coeff (j : ℤ) = 1 := by
  let u : R⟦X⟧ := 1 - PowerSeries.X
  have hu : IsUnit u := PowerSeries.isUnit_iff_constantCoeff.mpr <| by simp [u]
  change (HahnSeries.ofPowerSeries ℤ R ((hu.unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)).coeff (j : ℤ) = 1
  rw [HahnSeries.ofPowerSeries_apply_coeff]
  induction j with
  | zero =>
    have h0 := congrArg PowerSeries.constantCoeff (Units.mul_inv hu.unit)
    rw [map_mul, show (hu.unit : R⟦X⟧) = 1 - PowerSeries.X from rfl,
      map_sub, map_one, PowerSeries.constantCoeff_X, sub_zero, one_mul] at h0
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact h0
  | succ j ih =>
    have hmul := congrArg (PowerSeries.coeff (j + 1)) (Units.mul_inv hu.unit)
    have hX : PowerSeries.coeff (j + 1) (PowerSeries.X * ((hu.unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) =
        PowerSeries.coeff j ((hu.unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
      rw [PowerSeries.coeff_mul, Finset.sum_eq_single (1, j)]
      · simp
      · rintro ⟨a, b⟩ hab hne
        have ha : a ≠ 1 := fun ha1 ↦ hne (Prod.ext ha1 (by simp at hab; omega))
        simp [PowerSeries.coeff_X, ha]
      · intro hnot; simp at hnot; omega
    rw [show (hu.unit : R⟦X⟧) = 1 - PowerSeries.X from rfl, sub_mul, one_mul,
      map_sub, hX, PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega)] at hmul
    exact (sub_eq_zero.mp hmul).trans ih

/-- Explicit witness `[ [X⁻¹], 1 - X )_n = -1` in `ZMod (p ^ n)` over `𝔽_p((X))`, attaining
exact additive order `p ^ n`. -/
theorem schmidWittRes_zmod_invX_oneSubX (p n : ℕ) [hp : Fact p.Prime] :
    let q : AswCoker p n ((ZMod p)⸨X⸩) :=
      aswCokerMk p n ((ZMod p)⸨X⸩) (teichmuller (HahnSeries.single (-1 : ℤ) (1 : ZMod p)))
    ∃ b : (ZMod p)⸨X⸩ˣ, (b : (ZMod p)⸨X⸩) = 1 - HahnSeries.single 1 1 ∧
      schmidWittRes (ZMod p) q b = -1 ∧ addOrderOf (schmidWittRes (ZMod p) q b) = p ^ n := by
  intro q; let _ := finiteField_perfectRing p (ZMod p); let _ := ZMod.algebra (ZMod p) p
  let A := WittVector p (ZMod p)
  let aLift : WittVector p (LaurentSeries A) :=
    WittVector.teichmuller p (HahnSeries.single (-1 : ℤ) 1)
  let b := oneSubXUnit (ZMod p); let B := oneSubXUnit A
  have ha_eq : WittVector.truncate n (WittVector.map
      (HahnSeries.mapRingHom (WittVector.constantCoeff (p := p) (R := ZMod p))) aLift) =
      teichmuller (HahnSeries.single (-1 : ℤ) (1 : ZMod p)) := by
    rw [WittVector.map_teichmuller, show HahnSeries.mapRingHom
        (WittVector.constantCoeff (p := p) (R := ZMod p)) (HahnSeries.single (-1 : ℤ) (1 : A)) =
        HahnSeries.single (-1 : ℤ) (1 : ZMod p) from HahnSeries.ext (funext fun j ↦ by
      rw [HahnSeries.coeff_mapRingHom, HahnSeries.coeff_single, HahnSeries.coeff_single]
      split_ifs <;> simp), truncate_wittVector_teichmuller]
  have hB_eq : HahnSeries.mapRingHom (WittVector.constantCoeff (p := p) (R := ZMod p)) (B : _) =
      (b : (ZMod p)⸨X⸩) := by
    rw [oneSubXUnit_val, oneSubXUnit_val, map_sub, map_one]; congr 1
    exact HahnSeries.ext (funext fun j ↦ by
      rw [HahnSeries.coeff_mapRingHom, HahnSeries.coeff_single, HahnSeries.coeff_single]
      split_ifs <;> simp)
  have hres_eq : wittResidueVec p (ZMod p) aLift B = (-1 : WittVector p A) := by
    apply wittResidueVec_ext; intro m
    rw [ghostComponent_wittResidueVec, map_neg, map_one]; dsimp only [wittResidueSeq]
    rw [WittVector.ghostComponent_teichmuller, HahnSeries.single_pow, one_pow, nsmul_eq_mul,
      LaurentSeries.residuePairing_apply, oneSubXUnit_val, map_sub]
    have hder0 : LaurentSeries.derivative A (1 : LaurentSeries A) = 0 :=
      HahnSeries.ext (funext fun j ↦ by
        rw [LaurentSeries.coeff_derivative, HahnSeries.coeff_one]; split_ifs with h
        · rw [h, zero_zsmul, HahnSeries.coeff_zero]
        · simp)
    have hder1 : LaurentSeries.derivative A (HahnSeries.single 1 (1 : A)) = (1 : LaurentSeries A) :=
      HahnSeries.ext (funext fun j ↦ by
        rw [LaurentSeries.coeff_derivative, HahnSeries.coeff_single, HahnSeries.coeff_one]
        split_ifs with h1 h2 h2 <;> simp_all)
    have hpow_ge : 1 ≤ p ^ m := Nat.one_le_pow m p hp.out.pos
    rw [hder0, hder1, zero_sub, mul_neg, mul_one, HahnSeries.coeff_neg, mul_neg_one,
      HahnSeries.coeff_single_mul, one_mul,
      show (-1 : ℤ) - -((p ^ m : ℕ) : ℤ) = ((p ^ m - 1 : ℕ) : ℤ) by omega,
      coeff_oneSubXUnit_inv]
  have hval : schmidWittRes (ZMod p) q b = -1 := by
    rw [schmidWittRes_mk, schmidWittWitt_eq_of_lifts ha_eq hB_eq, hres_eq,
      show resMod p n (ZMod p) (-1) = -1 from by
        change TruncatedWittVector.map WittVector.constantCoeff (WittVector.truncate n (-1)) = -1
        rw [map_neg, map_one, map_neg, map_one]]
    apply aswPrimeHom_injective p n (ZMod p)
    have hfr : @Module.finrank (ZMod p) (ZMod p) _ _ (ZMod.algebra (ZMod p) p).toModule = 1 := by
      rw [Subsingleton.elim (ZMod.algebra (ZMod p) p) (Algebra.id (ZMod p))]
      exact Module.finrank_self (ZMod p)
    rw [aswPrimeHom_wittTrace, hfr, Finset.range_one, Finset.sum_singleton,
      Function.iterate_zero_apply, map_neg, map_one]
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  exact ⟨b, oneSubXUnit_val (ZMod p), hval, by rw [hval, addOrderOf_neg, ZMod.addOrderOf_one]⟩

/-- Unconditional witness of a cyclic Artin–Schreier–Witt field extension `wittField p n K Ω q`
of exact degree `p ^ n` and cyclic subgroup of cardinality `p ^ n`. -/
theorem wittField_nonVacuous_exactOrder (p n : ℕ) [hp : Fact p.Prime] (hn : 1 ≤ n) :
    let K := (ZMod p)⸨X⸩
    let Ω := SeparableClosure K
    let q : AswCoker p n K :=
      aswCokerMk p n K (teichmuller (HahnSeries.single (-1 : ℤ) (1 : ZMod p)))
    cokerTruncate K hn q ≠ 0 ∧
      Module.finrank K (wittField p n K Ω q) = p ^ n ∧
      Nat.card (AddSubgroup.zmultiples q) = p ^ n := by
  intro K Ω q
  have htr_ne : cokerTruncate K hn q ≠ 0 := by
    intro h0
    have hsw := schmidWittRes_cokerTruncate (p := p) (n := n) (m := 1) (k := ZMod p) hn q
      (oneSubXUnit (ZMod p))
    rw [h0, show schmidWittRes (ZMod p) (0 : AswCoker p 1 K) (oneSubXUnit (ZMod p)) = 0 from by
      change Multiplicative.toAdd (Additive.toMul (schmidWittSymbol p 1 (ZMod p) 0) _) = 0
      rw [map_zero, toMul_zero]; rfl] at hsw
    obtain ⟨b, hb, hval, _⟩ := schmidWittRes_zmod_invX_oneSubX p n
    rw [Units.ext (hb.trans (oneSubXUnit_val (ZMod p)).symm)] at hval
    rw [hval, map_neg, map_one] at hsw
    have : NeZero p := ⟨hp.out.ne_zero⟩
    have h1 : (1 : ZMod (p ^ 1)) = 0 := neg_eq_zero.mp hsw.symm
    rw [pow_one] at h1
    exact Nat.not_dvd_of_pos_of_lt Nat.zero_lt_one hp.out.one_lt
      ((ZMod.natCast_eq_zero_iff 1 p).mp (by simp [h1]))
  have hdeg := finrank_wittField_eq_pow_of_cokerTruncate_ne_zero
    (p := p) (K := K) (Ω := Ω) hn htr_ne
  have hord := finrank_wittField_eq_addOrderOf (p := p) (n := n) (K := K) (Ω := Ω) q
  exact ⟨htr_ne, hdeg, by rw [Nat.card_zmultiples, ← hord, hdeg]⟩

end SchmidWittNonVacuity

end PaperLib.FieldTheory.SchmidWittKrullPfister
