module

public import PaperLib.RingTheory.WittVector.GaloisRing.Categoricity
public import PaperLib.RingTheory.LocalRing.ChainRing
public import PaperLib.RingTheory.QuasiFrobenius.Defs

import PaperLib.RingTheory.LocalRing.Noncommutative
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.RingTheory.WittVector.Complete

/-!
# Galois Rings: Truncated `p`-adic Valuation, Principal Ideal Chain, and Quasi-Frobenius Structure

Over a field `K` of prime characteristic `p`, `TruncatedWittVector p n K` (`n ≥ 1`) is a
finite local ring when `K` is finite. When `K` is perfect, `(p : W_n(K)) ^ r ∣ x` is governed by
vanishing of the first `r` Witt coordinates, giving the residue-field identifications
`W_n(K) ⧸ (p) ≃+* K` and `IsLocalRing.ResidueField W_n(K) ≃+* K`, the truncated `p`-adic
valuation `pValuation x ∈ {0, …, n}`, unit factorizations `x = p ^ v * u`, the strict principal
ideal chain `(0) = (p ^ n) < ⋯ < (p) < (1)` (`ideal_le_or_le`, `existsUnique_ideal_eq_span_pow_p`),
annihilator duality `ann((p ^ r)) = (p ^ (n - r))`, quasi-Frobenius (`isQuasiFrobeniusRing`,
`isQuasiFrobenius`) and finite chain ring (`isFiniteChainRing`) structure, valuation-shell and
unit/nonunit cardinalities over finite fields, and zero-divisor and `Fintype.card` formulas for
`PaperLib.GaloisRing p n s`.

## Main declarations

* `PaperLib.TruncatedWittVector.finite`,
  `PaperLib.TruncatedWittVector.isUnit_iff_coeff_zero_ne_zero`,
  `PaperLib.TruncatedWittVector.pow_p_dvd_iff`,
  `PaperLib.TruncatedWittVector.p_dvd_iff_coeff_zero_eq_zero`,
  `PaperLib.TruncatedWittVector.isUnit_iff_not_p_dvd`.
* `PaperLib.TruncatedWittVector.quotientSpanPEquiv`,
  `PaperLib.TruncatedWittVector.residueFieldEquiv`.
* `PaperLib.TruncatedWittVector.pValuation`,
  `PaperLib.TruncatedWittVector.exists_eq_pow_p_mul_unit`,
  `PaperLib.TruncatedWittVector.existsUnique_ideal_eq_span_pow_p`,
  `PaperLib.TruncatedWittVector.ideal_le_or_le`,
  `PaperLib.TruncatedWittVector.annihilator_span_pow_p`.
* `PaperLib.TruncatedWittVector.isQuasiFrobeniusRing`,
  `PaperLib.TruncatedWittVector.isQuasiFrobenius`,
  `PaperLib.TruncatedWittVector.isFiniteChainRing`.
* `PaperLib.TruncatedWittVector.natCard_pValuation_eq`,
  `PaperLib.TruncatedWittVector.natCard_units`,
  `PaperLib.TruncatedWittVector.fintypeCard_units`,
  `PaperLib.TruncatedWittVector.natCard_nonunits_ne_zero`,
  `PaperLib.TruncatedWittVector.zeroDivisors_union_zero_eq_span_p`.
* `PaperLib.GaloisRing.card_eq`, `PaperLib.GaloisRing.card_eq_pow`,
  `PaperLib.GaloisRing.zeroDivisors_union_zero_eq_span_p`.
-/

public section

universe u

namespace PaperLib

open scoped PaperLib.TruncatedWittVector

namespace TruncatedWittVector

open _root_.TruncatedWittVector

/-! ### 1. Finiteness, `p`-Divisibility, and Residue Field Identifications -/

/-- Coordinatewise `Finite` property of `TruncatedWittVector p n R` when `Finite R`. -/
theorem finite (p n : ℕ) (R : Type u) [Finite R] : Finite (TruncatedWittVector p n R) :=
  Finite.of_equiv (Fin n → R) ⟨mk p, fun x i ↦ x.coeff i, fun _ ↦ rfl, mk_coeff⟩

/-- Over a field `K` of characteristic `p` (`n ≠ 0`), `IsUnit x ↔ x.coeff 0 ≠ 0`. -/
theorem isUnit_iff_coeff_zero_ne_zero {p n : ℕ} [Fact p.Prime] [NeZero n]
    {K : Type u} [Field K] [CharP K p] {x : TruncatedWittVector p n K} :
    IsUnit x ↔ x.coeff 0 ≠ 0 :=
  (isUnit_iff_isUnit_coeff_zero (p := p) (n := n)).trans isUnit_iff_ne_zero

section PerfectFieldDivisibility

variable {p n : ℕ} [hp : Fact p.Prime] {K : Type u} [Field K] [CharP K p] [PerfectRing K p]

private theorem teichmullerDigit_pow (x : TruncatedWittVector p n K) (i : Fin n) :
    teichmullerDigit x i ^ p ^ (i : ℕ) = x.coeff i := by
  rw [teichmullerDigit_def, WittVector.teichmullerCoeff_pow, coeff_out]

private theorem teichmullerDigit_eq_zero_iff (x : TruncatedWittVector p n K) (i : Fin n) :
    teichmullerDigit x i = 0 ↔ x.coeff i = 0 := by
  rw [← teichmullerDigit_pow, pow_eq_zero_iff (pow_ne_zero _ hp.out.ne_zero)]

private theorem teichmullerDigit_wittVector_truncate (w : WittVector p K) (i : Fin n) :
    teichmullerDigit (WittVector.truncate n w) i = w.teichmullerCoeff i := by
  rw [teichmullerDigit_def, WittVector.teichmullerCoeff_eq_iff, coeff_out,
    WittVector.coeff_truncate, WittVector.teichmullerCoeff_pow]

omit [CharP K p] [PerfectRing K p] in
private theorem wittVector_truncate_out (x : TruncatedWittVector p n K) :
    WittVector.truncate n x.out = x :=
  truncateFun_out x

/-- For any `r : ℕ`, `(p : W_n(K)) ^ r ∣ x` iff `x.coeff i = 0` for all `(i : ℕ) < r`. -/
theorem pow_p_dvd_iff {r : ℕ} {x : TruncatedWittVector p n K} :
    (p : TruncatedWittVector p n K) ^ r ∣ x ↔ ∀ i : Fin n, (i : ℕ) < r → x.coeff i = 0 := by
  refine ⟨fun ⟨y, hy⟩ i hi ↦ ?_, fun h ↦ ?_⟩
  · have htr : x = WittVector.truncate n ((p : WittVector p K) ^ r * y.out) := by
      rw [map_mul, map_pow, map_natCast, wittVector_truncate_out, hy]
    rw [htr, WittVector.coeff_truncate]
    exact (WittVector.mem_span_p_pow_iff_le_coeff_eq_zero _ r).mp
      (Ideal.mem_span_singleton.mpr ⟨y.out, rfl⟩) i hi
  · let w : WittVector p K := WittVector.mk p fun m ↦ if hm : m < n then x.coeff ⟨m, hm⟩ else 0
    have hw_mem : w ∈ Ideal.span {((p : WittVector p K) ^ r)} := by
      rw [WittVector.mem_span_p_pow_iff_le_coeff_eq_zero]
      intro m hm
      rw [WittVector.coeff_mk]
      split_ifs with hmn
      · exact h ⟨m, hmn⟩ hm
      · rfl
    have htr_w : WittVector.truncate n w = x := by
      ext i
      rw [WittVector.coeff_truncate, WittVector.coeff_mk, dite_eq_left i.is_lt]
    simpa only [map_pow, map_natCast, htr_w] using
      map_dvd (WittVector.truncate n) (Ideal.mem_span_singleton.mp hw_mem)

/-- For `n ≠ 0`, `(p : W_n(K)) ∣ x ↔ x.coeff 0 = 0`. -/
theorem p_dvd_iff_coeff_zero_eq_zero [NeZero n] {x : TruncatedWittVector p n K} :
    (p : TruncatedWittVector p n K) ∣ x ↔ x.coeff 0 = 0 := by
  simpa only [pow_one] using (pow_p_dvd_iff (p := p) (n := n) (K := K) (r := 1) (x := x)).trans
    ⟨fun h ↦ h (0 : Fin n) (by simp), fun h i hi ↦
      Fin.ext ((Nat.lt_one_iff.mp hi).trans (Fin.val_zero (n := n)).symm) ▸ h⟩

/-- Over a perfect field `K` of characteristic `p` (`n ≠ 0`), `IsUnit x ↔ ¬ (p ∣ x)`. -/
theorem isUnit_iff_not_p_dvd [NeZero n] {x : TruncatedWittVector p n K} :
    IsUnit x ↔ ¬ ((p : TruncatedWittVector p n K) ∣ x) := by
  rw [isUnit_iff_coeff_zero_ne_zero, p_dvd_iff_coeff_zero_eq_zero]

end PerfectFieldDivisibility

section ExplicitResidueAPI

variable (p n : ℕ) [Fact p.Prime] (K : Type u) [Field K] [CharP K p] [PerfectRing K p]

/-- Canonical ring isomorphism `(W_n(K) ⧸ Ideal.span {p}) ≃+* K` (`n ≠ 0`). -/
noncomputable def quotientSpanPEquiv [NeZero n] :
    (TruncatedWittVector p n K ⧸ Ideal.span {(p : TruncatedWittVector p n K)}) ≃+* K :=
  have hker : ∀ a ∈ Ideal.span {(p : TruncatedWittVector p n K)}, constantCoeff p n K a = 0 :=
    fun _ ha ↦ p_dvd_iff_coeff_zero_eq_zero.mp (Ideal.mem_span_singleton.mp ha)
  { Ideal.Quotient.lift (Ideal.span {(p : TruncatedWittVector p n K)}) (constantCoeff p n K) hker
      with
    toFun := Ideal.Quotient.lift (Ideal.span {(p : TruncatedWittVector p n K)})
      (constantCoeff p n K) hker
    invFun := fun a ↦
      Ideal.Quotient.mk (Ideal.span {(p : TruncatedWittVector p n K)}) (teichmuller a)
    left_inv := fun q ↦ Quotient.inductionOn' q fun x ↦ Ideal.Quotient.eq.mpr <| by
      rw [Ideal.mem_span_singleton, p_dvd_iff_coeff_zero_eq_zero]
      change (teichmuller (p := p) (n := n) (x.coeff 0) - x).coeff 0 = 0
      have hsub : (teichmuller (p := p) (n := n) (x.coeff 0) - x).coeff 0 =
          (teichmuller (p := p) (n := n) (x.coeff 0)).coeff 0 - x.coeff 0 := by
        simpa only [constantCoeff_apply] using
          map_sub (constantCoeff p n K) (teichmuller (x.coeff 0)) x
      rw [hsub, coeff_teichmuller_zero, sub_self]
    right_inv := fun a ↦ coeff_teichmuller_zero (p := p) (n := n) a }

variable {p n K} in
@[simp, grind =] theorem quotientSpanPEquiv_mk [NeZero n] (x : TruncatedWittVector p n K) :
    quotientSpanPEquiv p n K
      (Ideal.Quotient.mk (Ideal.span {(p : TruncatedWittVector p n K)}) x) = x.coeff 0 := by rfl

variable {p n K} in
@[simp, grind =] theorem quotientSpanPEquiv_symm_apply [NeZero n] (a : K) :
    (quotientSpanPEquiv p n K).symm a =
      Ideal.Quotient.mk (Ideal.span {(p : TruncatedWittVector p n K)}) (teichmuller a) := by rfl

/-- Canonical ring isomorphism `IsLocalRing.ResidueField (TruncatedWittVector p n K) ≃+* K`. -/
noncomputable def residueFieldEquiv [NeZero n] :
    IsLocalRing.ResidueField (TruncatedWittVector p n K) ≃+* K :=
  (Ideal.quotEquivOfEq maximalIdeal_eq_span_p).trans (quotientSpanPEquiv p n K)

variable {p n K} in
@[simp, grind =] theorem residueFieldEquiv_residue [NeZero n] (x : TruncatedWittVector p n K) :
    residueFieldEquiv p n K (IsLocalRing.residue (TruncatedWittVector p n K) x) = x.coeff 0 := by
  change quotientSpanPEquiv p n K
    (Ideal.quotEquivOfEq maximalIdeal_eq_span_p (Ideal.Quotient.mk _ x)) = x.coeff 0
  rw [Ideal.quotEquivOfEq_mk, quotientSpanPEquiv_mk]

variable {p n K} in
@[simp, grind =] theorem residueFieldEquiv_symm_apply [NeZero n] (a : K) :
    (residueFieldEquiv p n K).symm a =
      IsLocalRing.residue (TruncatedWittVector p n K) (teichmuller a) := by
  apply (residueFieldEquiv p n K).injective
  rw [RingEquiv.apply_symm_apply, residueFieldEquiv_residue, coeff_teichmuller_zero]

end ExplicitResidueAPI

/-! ### 2. Truncated `p`-adic Valuation, Principal Ideal Chain, Annihilators, and QF Structure -/

/-- Truncated `p`-adic valuation `pValuation x ∈ {0, …, n}` of `x : TruncatedWittVector p n R`,
defined as the largest `r ≤ n` such that `(p : TruncatedWittVector p n R) ^ r ∣ x`. -/
noncomputable def pValuation {p n : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    (x : TruncatedWittVector p n R) : ℕ := by
  classical
  exact ((Finset.Iic n).filter fun r ↦ (p : TruncatedWittVector p n R) ^ r ∣ x).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le n), by simp⟩⟩

section GeneralValuation

variable {p n : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]

/-- `pValuation x` is always at most `n`. -/
theorem pValuation_le (x : TruncatedWittVector p n R) : pValuation x ≤ n := by
  classical exact Finset.mem_Iic.mp (Finset.mem_of_mem_filter _ (Finset.max'_mem _ _))

/-- For `r ≤ n`, `(p : W_n(R)) ^ r ∣ x ↔ r ≤ pValuation x`. -/
theorem pow_p_dvd_iff_le_pValuation {r : ℕ} (hr : r ≤ n) {x : TruncatedWittVector p n R} :
    (p : TruncatedWittVector p n R) ^ r ∣ x ↔ r ≤ pValuation x := by
  classical
  let S := (Finset.Iic n).filter fun s ↦ (p : TruncatedWittVector p n R) ^ s ∣ x
  have hne : S.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le n), by simp⟩⟩
  change (p : TruncatedWittVector p n R) ^ r ∣ x ↔ r ≤ S.max' hne
  refine ⟨fun hdvd ↦ Finset.le_max' S r (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hr, hdvd⟩),
    fun hle ↦ dvd_trans (pow_dvd_pow _ hle) (Finset.mem_filter.mp (S.max'_mem hne)).2⟩

@[simp, grind =] theorem pValuation_zero : pValuation (0 : TruncatedWittVector p n R) = n :=
  le_antisymm (pValuation_le 0) ((pow_p_dvd_iff_le_pValuation le_rfl).mp (dvd_zero _))

/-- For `r ≤ n`, `x ∈ Ideal.span {p ^ r} ↔ r ≤ pValuation x`. -/
theorem mem_span_pow_p_iff_le_pValuation {r : ℕ} (hr : r ≤ n) {x : TruncatedWittVector p n R} :
    x ∈ Ideal.span {(p : TruncatedWittVector p n R) ^ r} ↔ r ≤ pValuation x :=
  Ideal.mem_span_singleton.trans (pow_p_dvd_iff_le_pValuation hr)

end GeneralValuation

section ValuationAndIdealChain

variable {p n : ℕ} [hp : Fact p.Prime] {K : Type u} [Field K] [CharP K p] [PerfectRing K p]

/-- For `r ≤ n`, `r ≤ pValuation x` iff the first `r` Witt coordinates of `x` vanish. -/
theorem le_pValuation_iff_forall_coeff_eq_zero {r : ℕ} (hr : r ≤ n)
    {x : TruncatedWittVector p n K} :
    r ≤ pValuation x ↔ ∀ i : Fin n, (i : ℕ) < r → x.coeff i = 0 :=
  (pow_p_dvd_iff_le_pValuation hr).symm.trans pow_p_dvd_iff

/-- When `h : pValuation x < n`, the Witt coordinate at index `pValuation x` is nonzero. -/
theorem coeff_pValuation_ne_zero {x : TruncatedWittVector p n K} (h : pValuation x < n) :
    x.coeff ⟨pValuation x, h⟩ ≠ 0 := fun hc ↦ by
  have hle : pValuation x + 1 ≤ pValuation x :=
    (le_pValuation_iff_forall_coeff_eq_zero h).mpr fun i hi ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact (le_pValuation_iff_forall_coeff_eq_zero h.le).mp le_rfl i hlt
      · have hi_eq : i = ⟨pValuation x, h⟩ := Fin.ext heq; exact hi_eq ▸ hc
  omega

/-- `pValuation x = n` if and only if `x = 0`. -/
theorem pValuation_eq_n_iff {x : TruncatedWittVector p n K} : pValuation x = n ↔ x = 0 := by
  refine ⟨fun h ↦ ext fun i ↦ ?_, fun hx ↦ hx ▸ pValuation_zero⟩
  exact ((le_pValuation_iff_forall_coeff_eq_zero le_rfl).mp h.symm.le i i.is_lt).trans
    (coeff_zero p n K i).symm

/-- `pValuation x < n` if and only if `x ≠ 0`. -/
theorem pValuation_lt_iff_ne_zero {x : TruncatedWittVector p n K} : pValuation x < n ↔ x ≠ 0 := by
  rw [← not_iff_not, not_lt, not_ne_iff, ← pValuation_eq_n_iff]
  exact ⟨fun h ↦ le_antisymm (pValuation_le x) h, fun h ↦ h.symm.le⟩

/-- For `n ≠ 0`, `pValuation x = 0 ↔ IsUnit x`. -/
theorem pValuation_eq_zero_iff_isUnit [NeZero n] {x : TruncatedWittVector p n K} :
    pValuation x = 0 ↔ IsUnit x := by
  rw [isUnit_iff_not_p_dvd, ← pow_one (p : TruncatedWittVector p n K),
    pow_p_dvd_iff_le_pValuation (NeZero.pos n), not_le, Nat.lt_one_iff]

private theorem teichmullerDigit_pow_p_mul [NeZero n] {r : ℕ} (hr : r < n)
    (u : TruncatedWittVector p n K) :
    teichmullerDigit ((p : TruncatedWittVector p n K) ^ r * u) ⟨r, hr⟩ = u.coeff 0 := by
  have htr : (p : TruncatedWittVector p n K) ^ r * u =
      WittVector.truncate n (u.out * (p : WittVector p K) ^ r) := by
    rw [mul_comm, map_mul, map_pow, map_natCast, wittVector_truncate_out]
  rw [htr, teichmullerDigit_wittVector_truncate, Fin.val_mk]
  have hsh := WittVector.teichmullerCoeff_mul_natCast_pow_add u.out r 0
  rwa [zero_add, WittVector.teichmullerCoeff_zero, ← Fin.val_zero (n := n), coeff_out] at hsh

/-- Multiplying `(p : W_n(K)) ^ r` (`r < n`) by a unit produces a nonzero element. -/
theorem pow_p_mul_isUnit_ne_zero {r : ℕ} (hr : r < n) {u : TruncatedWittVector p n K}
    (hu : IsUnit u) : (p : TruncatedWittVector p n K) ^ r * u ≠ 0 := by
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_le r |>.trans_lt hr)⟩
  have hd := teichmullerDigit_pow_p_mul hr u; intro h0
  rw [h0, zero_teichmullerDigit] at hd
  exact isUnit_iff_coeff_zero_ne_zero.mp hu hd.symm

@[simp, grind =] theorem pValuation_pow_p_mul_isUnit {r : ℕ} (hr : r < n)
    {u : TruncatedWittVector p n K} (hu : IsUnit u) :
    pValuation ((p : TruncatedWittVector p n K) ^ r * u) = r := by
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_le r |>.trans_lt hr)⟩
  refine le_antisymm ?_ ((pow_p_dvd_iff_le_pValuation hr.le).mp ⟨u, rfl⟩)
  by_contra hnot
  have hgt : r + 1 ≤ pValuation ((p : TruncatedWittVector p n K) ^ r * u) := by omega
  have h0 := (le_pValuation_iff_forall_coeff_eq_zero hr).mp hgt ⟨r, hr⟩ (Nat.lt_succ_self r)
  exact isUnit_iff_coeff_zero_ne_zero.mp hu
    ((teichmullerDigit_pow_p_mul hr u).symm.trans
      ((teichmullerDigit_eq_zero_iff _ _).mpr h0))

/-- Every nonzero `x : TruncatedWittVector p n K` factors as `x = p ^ (pValuation x) * u`. -/
theorem exists_eq_pow_p_mul_unit {x : TruncatedWittVector p n K} (hx : x ≠ 0) :
    ∃ u : (TruncatedWittVector p n K)ˣ,
      x = (p : TruncatedWittVector p n K) ^ pValuation x * (u : TruncatedWittVector p n K) := by
  classical
  set r := pValuation x; have hr : r < n := pValuation_lt_iff_ne_zero.mpr hx
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_le r |>.trans_lt hr)⟩
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ r ≤ (i : ℕ)
  let w : TruncatedWittVector p n K :=
    ∑ i ∈ S, teichmuller (teichmullerDigit x i) * (p : TruncatedWittVector p n K) ^ ((i : ℕ) - r)
  have hxw : x = (p : TruncatedWittVector p n K) ^ r * w := by
    conv_lhs => rw [← teichmullerExpand_teichmullerDigit x, teichmullerExpand_def]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ r ≤ (i : ℕ))]
    have hlow : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ r ≤ (i : ℕ)),
        teichmuller (teichmullerDigit x i) * (p : TruncatedWittVector p n K) ^ (i : ℕ)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hc0 := (le_pValuation_iff_forall_coeff_eq_zero hr.le).mp le_rfl i
          (not_le.mp (Finset.mem_filter.mp hi).2)
        rw [(teichmullerDigit_eq_zero_iff x i).mpr hc0, teichmuller_zero, zero_mul]
    rw [hlow, add_zero, Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    conv_lhs => rw [← Nat.add_sub_of_le (Finset.mem_filter.mp hi).2, pow_add]
    ring
  have hw_unit : IsUnit w := by
    rw [isUnit_iff_coeff_zero_ne_zero]
    have hw0 : w.coeff 0 = ∑ i ∈ S, constantCoeff p n K (teichmuller (teichmullerDigit x i) *
        (p : TruncatedWittVector p n K) ^ ((i : ℕ) - r)) := by
      simpa only [constantCoeff_apply] using map_sum (constantCoeff p n K) _ S
    rw [hw0, Finset.sum_eq_single ⟨r, hr⟩]
    · simp only [Nat.sub_self, pow_zero, mul_one, constantCoeff_apply, coeff_teichmuller_zero]
      exact mt (teichmullerDigit_eq_zero_iff x ⟨r, hr⟩).mp (coeff_pValuation_ne_zero hr)
    · intro i hi hne
      have hir := lt_of_le_of_ne (Finset.mem_filter.mp hi).2 fun heq ↦ hne (Fin.ext heq.symm)
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hir)
      rw [hk, pow_succ', ← mul_assoc, mul_comm _ (p : TruncatedWittVector p n K), mul_assoc,
        map_mul, constantCoeff_apply, p_dvd_iff_coeff_zero_eq_zero.mp dvd_rfl, zero_mul]
    · exact fun hnot ↦
        absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨r, hr⟩ : Fin n), le_rfl⟩) hnot
  exact ⟨hw_unit.unit, by rw [IsUnit.unit_spec, hxw]⟩

/-- Uniqueness of the exponent `r < n` in a factorization `x = p ^ r * u` with `IsUnit u`. -/
theorem eq_pValuation_of_eq_pow_p_mul_isUnit {x u : TruncatedWittVector p n K} {r : ℕ}
    (hr : r < n) (hu : IsUnit u) (hx : x = (p : TruncatedWittVector p n K) ^ r * u) :
    r = pValuation x := by
  rw [hx, pValuation_pow_p_mul_isUnit hr hu]

/-- Every principal ideal `Ideal.span {x}` equals `Ideal.span {p ^ pValuation x}`. -/
theorem span_singleton_eq_span_pow_p (x : TruncatedWittVector p n K) :
    Ideal.span {x} = Ideal.span {(p : TruncatedWittVector p n K) ^ pValuation x} := by
  by_cases hx : x = 0
  · rw [hx, pValuation_zero, ← Nat.cast_pow, natCast_pow_char_eq_zero]
  · obtain ⟨u, hu⟩ := exists_eq_pow_p_mul_unit hx
    refine le_antisymm (Ideal.span_singleton_le_span_singleton.mpr ⟨u, hu⟩)
      (Ideal.span_singleton_le_span_singleton.mpr ⟨↑u⁻¹, ?_⟩)
    conv_rhs => rw [hu]
    rw [mul_assoc, Units.mul_inv, mul_one]

/-- Antitone order characterization of the principal ideals `(p ^ r)` (`r ≤ n`). -/
theorem span_pow_p_le_span_pow_p_iff {r s : ℕ} (hr : r ≤ n) (hs : s ≤ n) :
    Ideal.span {(p : TruncatedWittVector p n K) ^ r} ≤
      Ideal.span {(p : TruncatedWittVector p n K) ^ s} ↔ s ≤ r := by
  refine ⟨fun h ↦ ?_, fun hsr ↦ Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ hsr)⟩
  rcases hr.eq_or_lt with rfl | hlt
  · exact hs
  · have hmem : (p : TruncatedWittVector p n K) ^ r * 1 ∈
        Ideal.span {(p : TruncatedWittVector p n K) ^ s} := by
      rw [mul_one]; exact h (Ideal.subset_span rfl)
    have hval := (mem_span_pow_p_iff_le_pValuation hs).mp hmem
    rwa [pValuation_pow_p_mul_isUnit hlt isUnit_one] at hval

/-- Strict inclusion characterization `(p ^ r) < (p ^ s) ↔ s < r` for `r, s ≤ n`. -/
theorem span_pow_p_lt_span_pow_p_iff {r s : ℕ} (hr : r ≤ n) (hs : s ≤ n) :
    Ideal.span {(p : TruncatedWittVector p n K) ^ r} <
      Ideal.span {(p : TruncatedWittVector p n K) ^ s} ↔ s < r := by
  rw [lt_iff_le_not_ge, span_pow_p_le_span_pow_p_iff hr hs, span_pow_p_le_span_pow_p_iff hs hr]
  omega

/-- **Principal ideal chain theorem**: every ideal `I` of `TruncatedWittVector p n K` over a
perfect field `K` of characteristic `p` is uniquely of the form `Ideal.span {p ^ r}` with `r ≤ n`.
-/
theorem existsUnique_ideal_eq_span_pow_p (I : Ideal (TruncatedWittVector p n K)) :
    ∃! r : ℕ, r ≤ n ∧ I = Ideal.span {(p : TruncatedWittVector p n K) ^ r} := by
  classical
  have hex : ∃ k : ℕ, k ≤ n ∧ ∃ x ∈ I, pValuation x = k :=
    ⟨n, le_rfl, 0, I.zero_mem, pValuation_zero⟩
  obtain ⟨r, ⟨hr_le, x₀, hx₀I, hx₀v⟩, hr_min⟩ :
      ∃ r : ℕ, (r ≤ n ∧ ∃ x ∈ I, pValuation x = r) ∧
        ∀ k : ℕ, (k ≤ n ∧ ∃ x ∈ I, pValuation x = k) → r ≤ k :=
    ⟨Nat.find hex, Nat.find_spec hex, fun _ ↦ Nat.find_min' hex⟩
  have hI_eq : I = Ideal.span {(p : TruncatedWittVector p n K) ^ r} :=
    le_antisymm (fun x hxI ↦ (mem_span_pow_p_iff_le_pValuation hr_le).mpr
      (hr_min (pValuation x) ⟨pValuation_le x, x, hxI, rfl⟩))
      (by rw [← hx₀v, ← span_singleton_eq_span_pow_p]
          exact (Submodule.span_singleton_le_iff_mem _ _).mpr hx₀I)
  refine ⟨r, ⟨hr_le, hI_eq⟩, fun s ⟨hs_le, hsI⟩ ↦ ?_⟩
  have heq := hsI.symm.trans hI_eq
  exact le_antisymm ((span_pow_p_le_span_pow_p_iff hr_le hs_le).mp heq.symm.le)
    ((span_pow_p_le_span_pow_p_iff hs_le hr_le).mp heq.le)

/-- Over a perfect field `K` of characteristic `p`, the ideals of `TruncatedWittVector p n K` are
totally ordered by inclusion. -/
theorem ideal_le_or_le (I J : Ideal (TruncatedWittVector p n K)) : I ≤ J ∨ J ≤ I := by
  obtain ⟨r, ⟨hr, rfl⟩, _⟩ := existsUnique_ideal_eq_span_pow_p I
  obtain ⟨s, ⟨hs, rfl⟩, _⟩ := existsUnique_ideal_eq_span_pow_p J
  rcases le_total s r with hsr | hrs
  · exact Or.inl ((span_pow_p_le_span_pow_p_iff hr hs).mpr hsr)
  · exact Or.inr ((span_pow_p_le_span_pow_p_iff hs hr).mpr hrs)

/-- For `r ≤ n`, `p ^ r * x = 0 ↔ p ^ (n - r) ∣ x` in `TruncatedWittVector p n K`. -/
theorem mul_pow_p_eq_zero_iff_dvd {r : ℕ} (hr : r ≤ n) {x : TruncatedWittVector p n K} :
    (p : TruncatedWittVector p n K) ^ r * x = 0 ↔
      (p : TruncatedWittVector p n K) ^ (n - r) ∣ x := by
  refine ⟨fun h0 ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · by_cases hx : x = 0
    · rw [hx]; exact dvd_zero _
    · obtain ⟨u, hu⟩ := exists_eq_pow_p_mul_unit hx
      rw [hu, ← mul_assoc, ← pow_add] at h0
      have hge : n ≤ r + pValuation x := by
        by_contra hlt; exact pow_p_mul_isUnit_ne_zero (not_le.mp hlt) u.isUnit h0
      exact (pow_p_dvd_iff_le_pValuation (Nat.sub_le n r)).mpr (by omega)
  · rw [hy, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hr, ← Nat.cast_pow,
      natCast_pow_char_eq_zero, zero_mul]

/-- Exact annihilator duality `ann((p ^ r)) = (p ^ (n - r))` for `r ≤ n`. -/
theorem annihilator_span_pow_p {r : ℕ} (hr : r ≤ n) :
    (Ideal.span {(p : TruncatedWittVector p n K) ^ r}).annihilator =
      Ideal.span {(p : TruncatedWittVector p n K) ^ (n - r)} := by
  ext x; rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul, mul_comm,
    mul_pow_p_eq_zero_iff_dvd hr, Ideal.mem_span_singleton]

end ValuationAndIdealChain

/-- Commutative `IsQuasiFrobeniusRing` property on `TruncatedWittVector p n K` over a perfect
field `K` of characteristic `p`. -/
theorem isQuasiFrobeniusRing (p n : ℕ) [Fact p.Prime] (K : Type u) [Field K] [CharP K p]
    [PerfectRing K p] : IsQuasiFrobeniusRing (TruncatedWittVector p n K) := by
  rw [isQuasiFrobeniusRing_iff_forall_exists_fg_annihilator]
  intro J
  obtain ⟨r, ⟨hr, rfl⟩, _⟩ := existsUnique_ideal_eq_span_pow_p J
  refine ⟨Ideal.span {(p : TruncatedWittVector p n K) ^ (n - r)},
    Submodule.fg_span_singleton _, ?_⟩
  rw [annihilator_span_pow_p (Nat.sub_le n r), Nat.sub_sub_self hr]

/-- Over a perfect field `K` of characteristic `p`, `TruncatedWittVector p n K` is a
quasi-Frobenius ring (`Ring.IsQuasiFrobenius`). -/
theorem isQuasiFrobenius (p n : ℕ) [Fact p.Prime] (K : Type u) [Field K] [CharP K p]
    [PerfectRing K p] : Ring.IsQuasiFrobenius (TruncatedWittVector p n K) :=
  have _ := isQuasiFrobeniusRing p n K
  IsQuasiFrobeniusRing.isQuasiFrobenius

/-- Over a finite field `K` of characteristic `p` (`n ≠ 0`), `TruncatedWittVector p n K` is a
finite chain ring (`Ring.IsFiniteChainRing`). -/
theorem isFiniteChainRing (p n : ℕ) [Fact p.Prime] [NeZero n] (K : Type u) [Field K] [Finite K]
    [CharP K p] : Ring.IsFiniteChainRing (TruncatedWittVector p n K) where
  finite := finite p n K
  isPrincipal_jacobson := by
    have hjac : Ring.jacobson (TruncatedWittVector p n K) =
        Ideal.span {(p : TruncatedWittVector p n K)} := by
      apply SetLike.coe_injective
      rw [IsLocalRing.coe_jacobson_eq_nonunits, ← maximalIdeal_eq_span_p]
      rfl
    rw [hjac]
    exact ⟨⟨(p : TruncatedWittVector p n K), rfl⟩⟩

/-! ### 3. Valuation Shell Cardinalities and Zero-Divisor Characterization -/

section Cardinalities

/-- Over a finite field `K` of characteristic `p`, `{x // pValuation x = r}` (`r < n`) has
cardinality `(|K| - 1) * |K| ^ (n - r - 1)`. -/
theorem natCard_pValuation_eq (p n : ℕ) [Fact p.Prime] (K : Type u) [Field K] [Fintype K]
    [CharP K p] {r : ℕ} (hr : r < n) :
    Nat.card {x : TruncatedWittVector p n K // pValuation x = r} =
      (Fintype.card K - 1) * Fintype.card K ^ (n - r - 1) := by
  classical
  have hval_iff : ∀ x : TruncatedWittVector p n K, pValuation x = r ↔
      (∀ i : Fin n, (i : ℕ) < r → teichmullerDigit x i = 0) ∧
        teichmullerDigit x ⟨r, hr⟩ ≠ 0 := fun x ↦ by
    refine ⟨fun hv ↦ ⟨fun i hi ↦ (teichmullerDigit_eq_zero_iff x i).mpr <|
        (le_pValuation_iff_forall_coeff_eq_zero hr.le).mp (Eq.symm hv).le i hi,
        mt (teichmullerDigit_eq_zero_iff x ⟨r, hr⟩).mp <| by
          simpa only [hv] using coeff_pValuation_ne_zero (x := x) (hv.symm ▸ hr)⟩,
      fun ⟨h0, hne⟩ ↦ le_antisymm ?_ ((le_pValuation_iff_forall_coeff_eq_zero hr.le).mpr
        fun i hi ↦ (teichmullerDigit_eq_zero_iff x i).mp (h0 i hi))⟩
    by_contra hgt; have hr1 : r + 1 ≤ pValuation x := by omega
    exact hne ((teichmullerDigit_eq_zero_iff x ⟨r, hr⟩).mpr <|
      (le_pValuation_iff_forall_coeff_eq_zero hr).mp hr1 ⟨r, hr⟩ (Nat.lt_succ_self r))
  let build : Kˣ × (Fin (n - r - 1) → K) → Fin n → K := fun ⟨u, f⟩ i ↦
    if hlt : (i : ℕ) < r then 0 else if heq : (i : ℕ) = r then (u : K)
    else f ⟨(i : ℕ) - r - 1, by omega⟩
  have hbuild : ∀ uf : Kˣ × (Fin (n - r - 1) → K),
      pValuation (teichmullerExpand (p := p) (build uf)) = r := fun ⟨u, _⟩ ↦ by
    rw [hval_iff, teichmullerDigit_teichmullerExpand]
    refine ⟨fun i hi ↦ dite_eq_left hi, ?_⟩
    change (if hlt : r < r then (0 : K) else if heq : r = r then (u : K) else _) ≠ 0
    rw [dite_eq_right (lt_irrefl r), dite_eq_left rfl]; exact u.ne_zero
  let e : {x : TruncatedWittVector p n K // pValuation x = r} ≃
      Kˣ × (Fin (n - r - 1) → K) :=
    { toFun := fun ⟨x, hx⟩ ↦ (Units.mk0 (teichmullerDigit x ⟨r, hr⟩) ((hval_iff x).mp hx).2,
        fun j ↦ teichmullerDigit x ⟨r + 1 + j, by omega⟩)
      invFun := fun uf ↦ ⟨teichmullerExpand (build uf), hbuild uf⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        apply Subtype.ext; dsimp only; have ⟨h0, _⟩ := (hval_iff x).mp hx
        conv_rhs => rw [← teichmullerExpand_teichmullerDigit x]
        congr 1; ext i; dsimp only [build]; split_ifs with hlt heq
        · exact (h0 i hlt).symm
        · have hi_eq : i = ⟨r, hr⟩ := Fin.ext heq; subst hi_eq; exact Units.val_mk0 _
        · congr 1; ext; dsimp only; omega
      right_inv := fun ⟨u, f⟩ ↦ Prod.ext
        (Units.ext <| by
          dsimp only; rw [Units.val_mk0, teichmullerDigit_teichmullerExpand]
          dsimp only [build]
          rw [dite_eq_right (lt_irrefl r), dite_eq_left rfl])
        (funext fun j ↦ by
          dsimp only; rw [teichmullerDigit_teichmullerExpand]; dsimp only [build]
          rw [dite_eq_right (by omega : ¬ r + 1 + (j : ℕ) < r),
            dite_eq_right (by omega : ¬ r + 1 + (j : ℕ) = r)]
          congr 1; ext; dsimp only; omega) }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_units, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

/-- `Nat.card` of `(TruncatedWittVector p n K)ˣ` (`n ≠ 0`) over a finite field `K` of
characteristic `p`. -/
theorem natCard_units (p n : ℕ) [Fact p.Prime] [NeZero n] (K : Type u) [Field K] [Finite K]
    [CharP K p] :
    Nat.card (TruncatedWittVector p n K)ˣ = (Nat.card K - 1) * Nat.card K ^ (n - 1) := by
  let _ : Fintype K := Fintype.ofFinite K
  let e : (TruncatedWittVector p n K)ˣ ≃ {x : TruncatedWittVector p n K // pValuation x = 0} :=
    ⟨fun u ↦ ⟨u, pValuation_eq_zero_iff_isUnit.mpr u.isUnit⟩,
      fun ⟨_, hx⟩ ↦ (pValuation_eq_zero_iff_isUnit.mp hx).unit,
      fun _ ↦ Units.ext rfl, fun ⟨_, _⟩ ↦ Subtype.ext rfl⟩
  rw [Nat.card_congr e, natCard_pValuation_eq p n K (NeZero.pos n), Nat.sub_zero,
    Nat.card_eq_fintype_card]

/-- Cardinality of `(TruncatedWittVector p n K)ˣ` (`n ≠ 0`) over a finite field `K` of
characteristic `p`. -/
theorem fintypeCard_units (p n : ℕ) [Fact p.Prime] [NeZero n] (K : Type u) [Field K] [Fintype K]
    [CharP K p] [Fintype (TruncatedWittVector p n K)ˣ] :
    Fintype.card (TruncatedWittVector p n K)ˣ =
      (Fintype.card K - 1) * Fintype.card K ^ (n - 1) := by
  rw [Fintype.card_eq_nat_card, natCard_units p n K, Nat.card_eq_fintype_card]

/-- Cardinality of the set of nonzero nonunits in `TruncatedWittVector p n K` (`n ≠ 0`) over a
finite field `K` of characteristic `p`. -/
theorem natCard_nonunits_ne_zero (p n : ℕ) [Fact p.Prime] [NeZero n] (K : Type u) [Field K]
    [Fintype K] [CharP K p] :
    Nat.card {x : TruncatedWittVector p n K // x ≠ 0 ∧ ¬ IsUnit x} =
      Fintype.card K ^ (n - 1) - 1 := by
  classical
  let R := TruncatedWittVector p n K
  let eu : {x : R // IsUnit x} ≃ Rˣ :=
    ⟨fun ⟨_, hx⟩ ↦ hx.unit, fun u ↦ ⟨u, u.isUnit⟩, fun ⟨_, _⟩ ↦ Subtype.ext rfl,
      fun _ ↦ Units.ext rfl⟩
  have hnu_sub : Fintype.card {x : R // ¬ IsUnit x} = Fintype.card K ^ (n - 1) := by
    rw [Fintype.card_subtype_compl, show Fintype.card R = Fintype.card K ^ n from
        TruncatedWittVector.card p n, Fintype.card_congr eu, fintypeCard_units p n K]
    have hpow : Fintype.card K ^ n = Fintype.card K * Fintype.card K ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)), pow_succ']
    have hmul : (Fintype.card K - 1) * Fintype.card K ^ (n - 1) + Fintype.card K ^ (n - 1) =
        Fintype.card K * Fintype.card K ^ (n - 1) := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel Fintype.card_pos]
    omega
  have h0mem : (0 : R) ∈ Finset.univ.filter (fun x : R ↦ ¬ IsUnit x) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_isUnit_zero⟩
  have herase : ((Finset.univ.filter (fun x : R ↦ ¬ IsUnit x)).erase 0).card =
      Fintype.card K ^ (n - 1) - 1 := by
    rw [Finset.card_erase_of_mem h0mem, ← Fintype.card_subtype, hnu_sub]
  have heq : (Finset.univ.filter (fun x : R ↦ ¬ IsUnit x)).erase 0 =
      Finset.univ.filter (fun x : R ↦ x ≠ 0 ∧ ¬ IsUnit x) := by ext x; simp [and_comm]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← heq, herase]

/-- In `TruncatedWittVector p n K` (`n ≠ 0`) over a perfect field `K` of characteristic `p`,
`{0}` union the zero divisors equals `Ideal.span {p}`. -/
theorem zeroDivisors_union_zero_eq_span_p (p n : ℕ) [Fact p.Prime] [NeZero n] (K : Type u)
    [Field K] [CharP K p] [PerfectRing K p] :
    {x : TruncatedWittVector p n K |
        x = 0 ∨ ∃ y : TruncatedWittVector p n K, y ≠ 0 ∧ x * y = 0} =
      (Ideal.span {(p : TruncatedWittVector p n K)} : Set (TruncatedWittVector p n K)) := by
  ext x
  rw [Set.mem_ofPred, SetLike.mem_coe, Ideal.mem_span_singleton]
  refine ⟨fun h ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
  · by_contra hndvd
    have hu : IsUnit x := isUnit_iff_not_p_dvd.mpr hndvd
    rcases h with rfl | ⟨y, hy0, hxy⟩
    · exact not_isUnit_zero hu
    · exact hy0 (hu.mul_right_eq_zero.mp hxy)
  · refine Or.inr ⟨(p : TruncatedWittVector p n K) ^ (n - 1) * 1,
      pow_p_mul_isUnit_ne_zero (Nat.sub_lt (NeZero.pos n) Nat.one_pos) isUnit_one, ?_⟩
    rw [mul_one, hz, mul_comm (p : TruncatedWittVector p n K) z, mul_assoc, ← pow_succ',
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)), ← Nat.cast_pow,
      natCast_pow_char_eq_zero, mul_zero]

end Cardinalities

end TruncatedWittVector

/-! ### 4. Specializations to `GaloisRing` -/

namespace GaloisRing

/-- Cardinality of `GaloisRing p n s` (`s ≠ 0`) equals `(p ^ s) ^ n`. -/
theorem card_eq (p n s : ℕ) [Fact p.Prime] [NeZero s] [Fintype (GaloisRing p n s)] :
    Fintype.card (GaloisRing p n s) = (p ^ s) ^ n := by
  let _ : Fintype (GaloisField p s) := Fintype.ofFinite (GaloisField p s)
  rw [Fintype.card_eq_nat_card, TruncatedWittVector.natCard_eq,
    GaloisField.card p s (NeZero.ne s)]

/-- Cardinality of `GaloisRing p n s` (`s ≠ 0`) written as `p ^ (n * s)`. -/
theorem card_eq_pow (p n s : ℕ) [Fact p.Prime] [NeZero s] [Fintype (GaloisRing p n s)] :
    Fintype.card (GaloisRing p n s) = p ^ (n * s) := by
  rw [Fintype.card_eq_nat_card, natCard_eq]

/-- In `GaloisRing p n s` (`n ≠ 0`), `{0}` union the zero divisors equals `Ideal.span {p}`. -/
theorem zeroDivisors_union_zero_eq_span_p (p n s : ℕ) [Fact p.Prime] [NeZero n] :
    {x : GaloisRing p n s | x = 0 ∨ ∃ y : GaloisRing p n s, y ≠ 0 ∧ x * y = 0} =
      (Ideal.span {(p : GaloisRing p n s)} : Set (GaloisRing p n s)) :=
  TruncatedWittVector.zeroDivisors_union_zero_eq_span_p p n (GaloisField p s)

end GaloisRing

end PaperLib
