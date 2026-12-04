module

public import PaperLib.RingTheory.Noncommutative.Commutativity.Basic
public import PaperLib.RingTheory.NonUnitalSubring.Quotient
public import Mathlib.Algebra.DualNumber
public import Mathlib.Data.Matrix.Basic

import PaperLib.RingTheory.Noncommutative.Commutativity.Jacobson
import Mathlib.Algebra.Algebra.Unitization
import Mathlib.Tactic.Abel

/-!
# Herstein's Central-Nilpotent Periodicity Commutativity Theorem

This module formalizes the two-sided nilpotent ideal `PaperLib.Ring.centralNilpotentIdeal` of an
associative non-unital ring whose nilpotent elements lie in `NonUnitalSubring.center R`, proves
that periodic non-unital reduced rings are potent
(`PaperLib.Ring.isPotent_of_isPeriodic_of_isNonUnitalReduced`), and deduces Herstein's 1954
central-nilpotent commutativity theorems both in quotient-potent form and in periodic form, under
standard Lean axioms. Concrete witnesses (`DualNumber (ZMod 2)` and `Matrix (Fin 2) (Fin 2)
(ZMod 2)`) establish strict separation from Jacobson's potent theorem and sharpness of the
central-nilpotent hypothesis.

## Main declarations

- `PaperLib.Ring.centralNilpotentIdeal`, `PaperLib.Ring.centralNilpotentIdeal_def`,
  `PaperLib.Ring.coe_centralNilpotentIdeal`, `PaperLib.Ring.mem_centralNilpotentIdeal_iff`,
  `PaperLib.Ring.instIsNonUnitalReducedQuotientCentralNilpotentIdeal`: the two-sided ideal of
  nilpotent elements when all nilpotent elements lie in `NonUnitalSubring.center R`, and
  non-unital reducedness of the quotient `R ⧸ centralNilpotentIdeal hcent`.
- `PaperLib.Ring.isPotent_of_isPeriodic_of_isNonUnitalReduced`,
  `PaperLib.Ring.isPotent_quotient_centralNilpotentIdeal_of_isPeriodic`: periodic non-unital
  reduced rings are potent, and for periodic `R` with central nilpotents the quotient
  `R ⧸ centralNilpotentIdeal hcent` is potent.
- `PaperLib.Ring.mul_comm_of_nilpotent_mem_center_of_isPotent_quotient`,
  `PaperLib.Ring.mul_comm_of_isPeriodic_of_nilpotent_mem_center`: Herstein's central-nilpotent
  commutativity theorem in quotient-potent form and in 1954 periodicity form.
- `PaperLib.Ring.isPeriodic_dualNumber_zmod_two`,
  `PaperLib.Ring.nilpotent_mem_center_dualNumber_zmod_two`,
  `PaperLib.Ring.not_isPotent_dualNumber_zmod_two`,
  `PaperLib.Ring.isPeriodic_matrix_fin_two_zmod_two`,
  `PaperLib.Ring.exists_nilpotent_notMem_center_matrix_fin_two_zmod_two`,
  `PaperLib.Ring.exists_mul_ne_comm_matrix_fin_two_zmod_two`: concrete witnesses and hypothesis
  sharpness counterexamples.
-/

public section

open Semigroup

namespace PaperLib

namespace Ring

/-! ### 1. Central Nilpotents and Reduced Quotients -/

section CentralNilpotent

private def unitizationInrHom (R : Type*) [NonUnitalRing R] : R →ₙ+* Unitization ℤ R where
  toFun := Unitization.inr
  map_mul' a b := Unitization.inr_mul ℤ a b
  map_zero' := Unitization.inr_zero ℤ
  map_add' a b := Unitization.inr_add ℤ a b

private lemma unitizationInrHom_ppow {R : Type*} [NonUnitalRing R] (z : R) (k : ℕ+) :
    unitizationInrHom R (ppow z k) = (unitizationInrHom R z) ^ (k : ℕ) := by
  induction k using PNat.recOn with
  | one => simp [unitizationInrHom]
  | succ k ih => rw [ppow_succ, map_mul, ih, PNat.add_coe, PNat.one_coe, pow_succ]

private lemma ppow_mul_of_mem_center_right {R : Type*} [NonUnitalRing R] {x y : R}
    (hy : y ∈ NonUnitalSubring.center R) (k : ℕ+) :
    ppow (x * y) k = ppow x k * ppow y k := by
  have hcomm : ∀ z : R, z * y = y * z := NonUnitalSubring.mem_center_iff.mp hy
  induction k using PNat.recOn with
  | one => rfl
  | succ k ih =>
    have hy_pow_comm : ∀ r : ℕ+, x * ppow y r = ppow y r * x := by
      intro r; induction r using PNat.recOn with
      | one => exact hcomm x
      | succ r ihr =>
        rw [ppow_succ, ← mul_assoc, ihr, mul_assoc, hcomm x, ← mul_assoc, ← ppow_succ]
    calc ppow (x * y) (k + 1) = (ppow x k * ppow y k) * (x * y) := by rw [ppow_succ, ih]
      _ = ppow x k * ((ppow y k * x) * y) := by simp only [mul_assoc]
      _ = ppow x k * ((x * ppow y k) * y) := by rw [← hy_pow_comm k]
      _ = (ppow x k * x) * (ppow y k * y) := by simp only [mul_assoc]
      _ = ppow x (k + 1) * ppow y (k + 1) := by rw [← ppow_succ, ← ppow_succ]

/-- When every nilpotent element of a non-unital ring `R` lies in `NonUnitalSubring.center R`,
the set `{x : R | ∃ n : ℕ+, ppow x n = 0}` of nilpotent elements forms a two-sided ideal of `R`. -/
def centralNilpotentIdeal {R : Type*} [NonUnitalRing R]
    (hcent : ∀ x : R, (∃ n : ℕ+, ppow x n = 0) → x ∈ NonUnitalSubring.center R) :
    TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {x : R | ∃ n : ℕ+, ppow x n = 0} ⟨1, ppow_one 0⟩
    (fun {x y} ⟨nx, hnx⟩ ⟨ny, hny⟩ ↦ by
      have hcomm : Commute x y :=
        (NonUnitalSubring.mem_center_iff.mp (hcent x ⟨nx, hnx⟩) y).symm
      let emb := unitizationInrHom R
      have hxU : IsNilpotent (emb x) := ⟨nx, by rw [← unitizationInrHom_ppow, hnx, map_zero]⟩
      have hyU : IsNilpotent (emb y) := ⟨ny, by rw [← unitizationInrHom_ppow, hny, map_zero]⟩
      have hcommU : Commute (emb x) (emb y) := by
        change emb x * emb y = emb y * emb x; rw [← map_mul, ← map_mul, hcomm.eq]
      obtain ⟨m, hm⟩ := @Commute.isNilpotent_add (Unitization ℤ R) _ _ _ hcommU hxU hyU
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · rw [pow_zero] at hm
        exact False.elim (one_ne_zero (congrArg (fun u : Unitization ℤ R ↦ u.fst) hm))
      · let mp : ℕ+ := ⟨m, hm_pos⟩
        have hemb0 : emb (ppow (x + y) mp) = emb 0 := by
          rw [unitizationInrHom_ppow, map_add, map_zero]; exact hm
        exact ⟨mp, Unitization.inr_injective (R := ℤ) hemb0⟩)
    (fun {x} ⟨n, hn⟩ ↦ by
      have hsign : ∀ k : ℕ+, ppow (-x) k = ppow x k ∨ ppow (-x) k = -ppow x k := by
        intro k; induction k using PNat.recOn with
        | one => right; rfl
        | succ k ih =>
          rcases ih with hk | hk
          · right; rw [ppow_succ, hk, mul_neg, ← ppow_succ]
          · left; rw [ppow_succ, hk, neg_mul_neg, ← ppow_succ]
      rcases hsign n with hpos | hneg
      · exact ⟨n, by rw [hpos, hn]⟩
      · exact ⟨n, by rw [hneg, hn, neg_zero]⟩)
    (fun {x y} ⟨ny, hny⟩ ↦
      ⟨ny, by rw [ppow_mul_of_mem_center_right (hcent y ⟨ny, hny⟩) ny, hny, mul_zero]⟩)
    (fun {x y} ⟨nx, hnx⟩ ↦
      ⟨nx, by
        rw [(NonUnitalSubring.mem_center_iff.mp (hcent x ⟨nx, hnx⟩) y).symm,
          ppow_mul_of_mem_center_right (hcent x ⟨nx, hnx⟩) nx, hnx, mul_zero]⟩)

/-- Definitional unfolding of `PaperLib.Ring.centralNilpotentIdeal` as a carrier set. -/
theorem centralNilpotentIdeal_def {R : Type*} [NonUnitalRing R]
    (hcent : ∀ x : R, (∃ n : ℕ+, ppow x n = 0) → x ∈ NonUnitalSubring.center R) :
    (centralNilpotentIdeal hcent : Set R) = {x : R | ∃ n : ℕ+, ppow x n = 0} := by
  simp [centralNilpotentIdeal]

/-- Carrier set of `PaperLib.Ring.centralNilpotentIdeal`. -/
@[simp] theorem coe_centralNilpotentIdeal {R : Type*} [NonUnitalRing R]
    (hcent : ∀ x : R, (∃ n : ℕ+, ppow x n = 0) → x ∈ NonUnitalSubring.center R) :
    (centralNilpotentIdeal hcent : Set R) = {x : R | ∃ n : ℕ+, ppow x n = 0} :=
  centralNilpotentIdeal_def hcent

/-- Membership in `PaperLib.Ring.centralNilpotentIdeal`: `x ∈ centralNilpotentIdeal hcent` iff
`x` is nilpotent (`∃ n : ℕ+, ppow x n = 0`). -/
@[grind =] theorem mem_centralNilpotentIdeal_iff {R : Type*} [NonUnitalRing R]
    {hcent : ∀ x : R, (∃ n : ℕ+, ppow x n = 0) → x ∈ NonUnitalSubring.center R} {x : R} :
    x ∈ centralNilpotentIdeal hcent ↔ ∃ n : ℕ+, ppow x n = 0 := by
  simp [centralNilpotentIdeal]

private lemma quotient_mk_ppow {R : Type*} [NonUnitalRing R] (I : TwoSidedIdeal R) (x : R)
    (n : ℕ+) :
    TwoSidedIdeal.Quotient.mk I (ppow x n) = ppow (TwoSidedIdeal.Quotient.mk I x) n := by
  induction n using PNat.recOn with
  | one => rfl
  | succ k ih => rw [ppow_succ, map_mul, ih, ppow_succ]

/-- The quotient `R ⧸ centralNilpotentIdeal hcent` is non-unitally reduced. -/
instance instIsNonUnitalReducedQuotientCentralNilpotentIdeal {R : Type*} [NonUnitalRing R]
    (hcent : ∀ x : R, (∃ n : ℕ+, ppow x n = 0) → x ∈ NonUnitalSubring.center R) :
    IsNonUnitalReduced (R ⧸ centralNilpotentIdeal hcent) where
  eq_zero_of_mul_self_eq_zero := by
    refine TwoSidedIdeal.Quotient.forall.mpr fun x hx ↦ ?_
    rw [← map_mul, TwoSidedIdeal.Quotient.eq_zero_iff_mem, mem_centralNilpotentIdeal_iff] at hx
    obtain ⟨m, hm⟩ := hx
    rw [show x * x = ppow x 2 by simp [show (2 : ℕ+) = 1 + 1 from rfl, ppow_succ],
      ← ppow_mul] at hm
    exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr (mem_centralNilpotentIdeal_iff.mpr ⟨2 * m, hm⟩)

/-! ### 2. Periodicity, Potent Quotients, and Herstein's 1954 Theorem -/

/-- In any periodic non-unital reduced ring, every element is potent (`PaperLib.Ring.IsPotent`).
-/
theorem isPotent_of_isPeriodic_of_isNonUnitalReduced {S : Type*} [NonUnitalRing S]
    [IsNonUnitalReduced S] (hper : Semigroup.IsPeriodic S) : IsPotent S := by
  refine ⟨fun x ↦ ?_⟩
  have hex : ∀ z : S, ∃ m r : ℕ+, ppow z m = ppow z (m + r) :=
    ((Semigroup.isPeriodic_tfae (S := S)).out 1 2).mp hper
  obtain ⟨m, r, hmr⟩ := hex x
  have hiter : ∀ k : ℕ+, ppow x (m + k * r) = ppow x m := by
    intro k; induction k using PNat.recOn with
    | one => simpa using hmr.symm
    | succ k ih =>
      have hsplit : m + (k + 1) * r = (m + k * r) + r := PNat.eq (by
        simp only [PNat.add_coe, PNat.mul_coe, PNat.one_coe]; ring)
      rw [hsplit, ppow_add, ih, ← ppow_add, hmr.symm]
  let d : ℕ+ := m * r
  let np : ℕ+ := d + 1
  refine ⟨np, Nat.lt_succ_of_le d.pos, ?_⟩
  let emb := unitizationInrHom S
  have hstepU : (emb x) ^ (m : ℕ) * ((emb x) ^ (d : ℕ) - 1) = 0 := by
    rw [mul_sub, mul_one, ← pow_add]
    have hemb_md := congrArg emb (hiter m)
    rw [unitizationInrHom_ppow, unitizationInrHom_ppow, PNat.add_coe] at hemb_md
    exact sub_eq_zero.mpr hemb_md
  have hu_pow : (emb (ppow x np - x)) ^ ((m : ℕ) + 1) = 0 := by
    have hu_eq : emb (ppow x np - x) = emb x * ((emb x) ^ (d : ℕ) - 1) := by
      rw [map_sub, unitizationInrHom_ppow, PNat.add_coe, PNat.one_coe, pow_succ', mul_sub, mul_one]
    have hcommU : Commute (emb x) ((emb x) ^ (d : ℕ) - 1) :=
      (Commute.pow_right (Commute.refl (emb x)) (d : ℕ)).sub_right (Commute.one_right _)
    calc (emb (ppow x np - x)) ^ ((m : ℕ) + 1)
        = (emb x * (emb x) ^ (m : ℕ)) *
            (((emb x) ^ (d : ℕ) - 1) * ((emb x) ^ (d : ℕ) - 1) ^ (m : ℕ)) := by
            rw [hu_eq, @Commute.mul_pow (Unitization ℤ S) _ _ _ hcommU, pow_succ', pow_succ']
      _ = emb x * ((emb x) ^ (m : ℕ) * ((emb x) ^ (d : ℕ) - 1)) *
            ((emb x) ^ (d : ℕ) - 1) ^ (m : ℕ) := by
            rw [@mul_assoc (Unitization ℤ S) _, @mul_assoc (Unitization ℤ S) _,
              ← @mul_assoc (Unitization ℤ S) _ ((emb x) ^ (m : ℕ))]
      _ = 0 := by rw [hstepU, mul_zero, zero_mul]
  let mp : ℕ+ := ⟨(m : ℕ) + 1, Nat.succ_pos _⟩
  have hemb0 : emb (ppow (ppow x np - x) mp) = emb 0 := by
    rw [unitizationInrHom_ppow, map_zero]; exact hu_pow
  have hppow_u : ppow (ppow x np - x) mp = 0 := Unitization.inr_injective (R := ℤ) hemb0
  exact sub_eq_zero.mp (eq_zero_of_ppow_eq_zero hppow_u)

/-- If `R` is periodic and all nilpotent elements of `R` are central, then the quotient
`R ⧸ centralNilpotentIdeal hcent` is potent. -/
theorem isPotent_quotient_centralNilpotentIdeal_of_isPeriodic {R : Type*} [NonUnitalRing R]
    (hper : Semigroup.IsPeriodic R)
    (hcent : ∀ x : R, (∃ n : ℕ+, ppow x n = 0) → x ∈ NonUnitalSubring.center R) :
    IsPotent (R ⧸ centralNilpotentIdeal hcent) :=
  isPotent_of_isPeriodic_of_isNonUnitalReduced
    (hper.of_surjective _ (TwoSidedIdeal.Quotient.mk_surjective _))

private lemma eq_zero_of_coprime_nsmul {G : Type*} [AddCommGroup G] {a b : ℕ}
    (hcop : Nat.Coprime a b) {c : G} (ha : a • c = 0) (hb : b • c = 0) : c = 0 := by
  have hbez := Nat.gcd_eq_gcd_ab a b
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  calc c = ((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b) • c := by rw [← hbez, one_zsmul]
    _ = ((a : ℤ) * Nat.gcdA a b) • c + ((b : ℤ) * Nat.gcdB a b) • c := add_zsmul c _ _
    _ = Nat.gcdA a b • ((a : ℤ) • c) + Nat.gcdB a b • ((b : ℤ) • c) := by
        rw [mul_comm (a : ℤ), mul_zsmul, mul_comm (b : ℤ), mul_zsmul]
    _ = 0 := by rw [natCast_zsmul, ha, natCast_zsmul, hb, smul_zero, smul_zero, add_zero]

private lemma comm_ppow_succ_of_comm_mem_center {R : Type*} [NonUnitalRing R] {a b : R}
    (hc : ∀ z : R, z * (a * b - b * a) = (a * b - b * a) * z) (m : ℕ+) :
    ppow a (m + 1) * b - b * ppow a (m + 1) =
      ((m : ℕ) + 1) • (ppow a m * (a * b - b * a)) := by
  let c : R := a * b - b * a
  induction m using PNat.recOn with
  | one =>
    rw [ppow_succ, ppow_one, PNat.one_coe]
    have hsplit : (a * a) * b - b * (a * a) = a * c + c * a := by
      simp only [c, mul_sub, sub_mul, mul_assoc]; abel
    rw [hsplit, ← hc a, add_nsmul, one_nsmul]
  | succ m ih =>
    have hsplit : ppow a (m + 1 + 1) * b - b * ppow a (m + 1 + 1) =
        ppow a (m + 1) * c + (ppow a (m + 1) * b - b * ppow a (m + 1)) * a := by
      rw [ppow_succ]; simp only [c, mul_sub, sub_mul, mul_assoc]; abel
    have hsecond : (((m : ℕ) + 1) • (ppow a m * c)) * a =
        ((m : ℕ) + 1) • (ppow a (m + 1) * c) := by
      rw [smul_mul_assoc, mul_assoc, ← hc a, ← mul_assoc, ← ppow_succ]
    rw [hsplit, ih, hsecond, PNat.add_coe, PNat.one_coe, add_comm (ppow a (m + 1) * c),
      ← succ_nsmul]

/-- **Herstein's Central-Nilpotent Commutativity Theorem (Quotient-Potent Form)** (Herstein 1954):
Let `R` be a non-unital ring in which every nilpotent element lies in `NonUnitalSubring.center R`.
If the quotient `R ⧸ centralNilpotentIdeal hcent` is potent, then `R` is commutative. -/
theorem mul_comm_of_nilpotent_mem_center_of_isPotent_quotient {R : Type*} [NonUnitalRing R]
    (hcent : ∀ x : R, (∃ n : ℕ+, ppow x n = 0) → x ∈ NonUnitalSubring.center R)
    [IsPotent (R ⧸ centralNilpotentIdeal hcent)] (x y : R) :
    x * y = y * x := by
  let N := centralNilpotentIdeal hcent
  have hN_cent : ∀ u : R, u ∈ N → ∀ z : R, z * u = u * z := fun u hu ↦
    NonUnitalSubring.mem_center_iff.mp (hcent u (mem_centralNilpotentIdeal_iff.mp hu))
  have hcomm_mem_N : ∀ a b : R, a * b - b * a ∈ N := fun a b ↦ by
    rw [← TwoSidedIdeal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul,
      IsPotent.mul_comm (TwoSidedIdeal.Quotient.mk N a) (TwoSidedIdeal.Quotient.mk N b), sub_self]
  obtain ⟨q, hq_pos, hqxQ⟩ :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mp (IsPotent.isOfFinAddOrder (TwoSidedIdeal.Quotient.mk N x))
  have hqx_mem : q • x ∈ N := by rw [← TwoSidedIdeal.Quotient.eq_zero_iff_mem, map_nsmul, hqxQ]
  have hqc_zero : q • (x * y - y * x) = 0 := by
    rw [smul_sub, ← smul_mul_assoc, ← mul_smul_comm, sub_eq_zero]
    exact (hN_cent (q • x) hqx_mem y).symm
  suffices hann : ∀ n : ℕ, 0 < n → ∀ b : R, n • (x * b - b * x) = 0 → x * b = b * x from
    hann q hq_pos y hqc_zero
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn_pos b hnc
    by_cases hn1 : n = 1
    · exact sub_eq_zero.mp (by simpa [hn1] using hnc)
    · obtain ⟨p, hp, r, hrn⟩ := Nat.exists_prime_and_dvd hn1
      have hr_pos : 0 < r := by
        by_contra hr0; rw [Nat.eq_zero_of_not_pos hr0, mul_zero] at hrn; exact hn_pos.ne' hrn
      have hr_lt : r < n := by rw [hrn]; exact lt_mul_of_one_lt_left hr_pos hp.one_lt
      let b' : R := r • b
      have hpc' : p • (x * b' - b' * x) = 0 := by
        change p • (x * (r • b) - (r • b) * x) = 0
        rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, ← mul_nsmul', ← hrn]; exact hnc
      obtain ⟨k, s, hps, hq_eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hq_pos.ne' p hp.ne_one
      have hcop : Nat.Coprime p s := hp.coprime_iff_not_dvd.mpr hps
      let x' : R := s • x
      have hx'Q_pk : (p ^ k) • TwoSidedIdeal.Quotient.mk N x' = 0 := by
        rw [← map_nsmul, ← mul_nsmul', ← hq_eq, map_nsmul, hqxQ]
      obtain ⟨_, d, hd_pos, hx'Q_pd⟩ :=
        IsPotent.exists_ppow_prime_pow_eq_of_prime_pow_nsmul hp hx'Q_pk
      have hpd_gt1 : 1 < p ^ d := one_lt_pow₀ hp.one_lt hd_pos.ne'
      let pd_pnat : ℕ+ := ⟨p ^ d, pow_pos hp.pos d⟩
      let m_pred : ℕ+ := ⟨p ^ d - 1, Nat.sub_pos_of_lt hpd_gt1⟩
      have hm_succ : m_pred + 1 = pd_pnat :=
        PNat.eq (Nat.sub_add_cancel (pow_pos hp.pos d))
      have hu_mem : ppow x' (m_pred + 1) - x' ∈ N := by
        rw [hm_succ, ← TwoSidedIdeal.Quotient.eq_zero_iff_mem, map_sub, quotient_mk_ppow]
        exact sub_eq_zero.mpr hx'Q_pd
      have hx'b'_eq :
          ppow x' (m_pred + 1) * b' - b' * ppow x' (m_pred + 1) = x' * b' - b' * x' := by
        have hu_comm := (hN_cent _ hu_mem b').symm
        calc ppow x' (m_pred + 1) * b' - b' * ppow x' (m_pred + 1)
            = (ppow x' (m_pred + 1) - x') * b' - b' * (ppow x' (m_pred + 1) - x') +
                (x' * b' - b' * x') := by simp only [sub_mul, mul_sub]; abel
          _ = x' * b' - b' * x' := by rw [hu_comm, sub_self, zero_add]
      have hderiv := comm_ppow_succ_of_comm_mem_center (hN_cent _ (hcomm_mem_N x' b')) m_pred
      rw [hx'b'_eq] at hderiv
      have hpc'' : p • (x' * b' - b' * x') = 0 := by
        have hsb' : x' * b' - b' * x' = s • (x * b' - b' * x) := by
          rw [smul_sub, ← smul_mul_assoc, ← mul_smul_comm]
        rw [hsb', ← mul_nsmul', mul_comm p s, mul_nsmul', hpc', smul_zero]
      have hcoef : (m_pred : ℕ) + 1 = p ^ (d - 1) * p := by
        change p ^ d - 1 + 1 = p ^ (d - 1) * p
        rw [Nat.sub_add_cancel (pow_pos hp.pos d), ← pow_succ, Nat.sub_add_cancel hd_pos]
      have hc''_zero : x' * b' - b' * x' = 0 := by
        rw [hderiv, hcoef, mul_nsmul', ← mul_smul_comm, hpc'', mul_zero, smul_zero]
      have hs_c' : s • (x * b' - b' * x) = 0 := by
        rw [smul_sub, ← smul_mul_assoc, ← mul_smul_comm]; exact hc''_zero
      have hc'_zero : x * b' - b' * x = 0 := eq_zero_of_coprime_nsmul hcop hpc' hs_c'
      have hrc_zero : r • (x * b - b * x) = 0 := by
        rw [smul_sub, ← mul_smul_comm, ← smul_mul_assoc]; exact hc'_zero
      exact ih r hr_lt hr_pos b hrc_zero

/-- **Herstein's 1954 Periodicity Commutativity Theorem** (Herstein 1954):
If `R` is a periodic non-unital ring (`Semigroup.IsPeriodic R`) in which every nilpotent element
lies in `NonUnitalSubring.center R`, then `R` is commutative. -/
theorem mul_comm_of_isPeriodic_of_nilpotent_mem_center {R : Type*} [NonUnitalRing R]
    (hper : Semigroup.IsPeriodic R)
    (hcent : ∀ x : R, (∃ n : ℕ+, ppow x n = 0) → x ∈ NonUnitalSubring.center R) (x y : R) :
    x * y = y * x := by
  let _ : IsPotent (R ⧸ centralNilpotentIdeal hcent) :=
    isPotent_quotient_centralNilpotentIdeal_of_isPeriodic hper hcent
  exact mul_comm_of_nilpotent_mem_center_of_isPotent_quotient hcent x y

end CentralNilpotent

/-! ### 3. Concrete Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- The finite ring `DualNumber (ZMod 2)` is periodic (`Semigroup.IsPeriodic`). -/
theorem isPeriodic_dualNumber_zmod_two : Semigroup.IsPeriodic (DualNumber (ZMod 2)) := by
  have _ : Finite (DualNumber (ZMod 2)) :=
    Finite.of_injective (fun x : DualNumber (ZMod 2) ↦ (x.fst, x.snd))
      (fun _ _ h ↦ TrivSqZeroExt.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  exact Semigroup.IsPeriodic.of_finite _

/-- Every nilpotent element of the commutative ring `DualNumber (ZMod 2)` is central, satisfying
all hypotheses of Herstein's central-nilpotent theorem. -/
theorem nilpotent_mem_center_dualNumber_zmod_two (x : DualNumber (ZMod 2))
    (_ : ∃ n : ℕ+, ppow x n = 0) :
    x ∈ NonUnitalSubring.center (DualNumber (ZMod 2)) :=
  NonUnitalSubring.mem_center_iff.mpr fun z ↦ mul_comm z x

/-- `DualNumber (ZMod 2)` is NOT potent (`DualNumber.eps` is nonzero with `eps * eps = 0`),
witnessing that Herstein's central-nilpotent periodicity theorem strictly generalizes Jacobson's
potent commutativity theorem. -/
theorem not_isPotent_dualNumber_zmod_two : ¬ IsPotent (DualNumber (ZMod 2)) := by
  intro hpot
  have hred : IsReduced (DualNumber (ZMod 2)) :=
    (isNonUnitalReduced_iff_isReduced (R := DualNumber (ZMod 2))).mp hpot.toIsNonUnitalReduced
  have heps_zero : (DualNumber.eps : DualNumber (ZMod 2)) = 0 :=
    hred.eq_zero _ ⟨2, by rw [sq, DualNumber.eps_mul_eps]⟩
  exact one_ne_zero (congrArg TrivSqZeroExt.snd heps_zero)

/-- The finite ring `Matrix (Fin 2) (Fin 2) (ZMod 2)` is periodic (`Semigroup.IsPeriodic`). -/
theorem isPeriodic_matrix_fin_two_zmod_two :
    Semigroup.IsPeriodic (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
  Semigroup.IsPeriodic.of_finite _

/-- In `Matrix (Fin 2) (Fin 2) (ZMod 2)`, the nilpotent matrix `Matrix.single 0 1 1` is not central,
and the ring is noncommutative, witnessing sharpness of the central-nilpotent hypothesis in
Herstein's periodicity theorem. -/
theorem exists_nilpotent_notMem_center_matrix_fin_two_zmod_two :
    ∃ M : Matrix (Fin 2) (Fin 2) (ZMod 2),
      (∃ n : ℕ+, ppow M n = 0) ∧ M ∉ NonUnitalSubring.center (Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  refine ⟨Matrix.single 0 1 1, ⟨(2 : ℕ+), ?_⟩, ?_⟩
  · change Matrix.single 0 1 (1 : ZMod 2) * Matrix.single 0 1 1 = 0
    ext i j; fin_cases i <;> fin_cases j <;> decide
  · rw [NonUnitalSubring.mem_center_iff]; intro hcent
    have hentry := congrFun (congrFun (hcent (Matrix.single 1 0 1)) 0) 0
    revert hentry; decide

/-- Explicit noncommuting pair in the finite periodic ring `Matrix (Fin 2) (Fin 2) (ZMod 2)`. -/
theorem exists_mul_ne_comm_matrix_fin_two_zmod_two :
    ∃ A B : Matrix (Fin 2) (Fin 2) (ZMod 2), A * B ≠ B * A := by
  refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, fun h ↦ ?_⟩
  have hentry := congrFun (congrFun h 0) 0
  revert hentry; decide

end Witnesses

end Ring

end PaperLib
