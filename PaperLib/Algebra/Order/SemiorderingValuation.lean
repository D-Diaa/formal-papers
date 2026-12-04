/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import PaperLib.Algebra.Order.QuadraticModule.RealRadical

import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.NoetherNormalization
import TauCeti.Algebra.Polynomial.Degree.Map
import TauCeti.Algebra.Polynomial.RealClosed.Map
import TauCeti.FieldTheory.FunctionField.Place.OfValuationSubring
import TauCeti.FieldTheory.RealClosure.Hom
import TauCeti.Geometry.RealAlgebraic.SignDetermination.Roots
import TauCeti.Geometry.RealAlgebraic.SignDetermination.WholeLine
import TauCeti.RingTheory.Polynomial.Subresultant.CauchyIndex
import TauCeti.RingTheory.Valuation.AlgebraicExtension

/-!
# Semiordering Valuations, the Bröcker–Scheiderer Theorem, and Marshall's Curve Nullstellensatz

This module develops the valuation theory of semiorderings on fields, proves the
Bröcker–Scheiderer theorem in Krull dimension at most `1`, and deduces both the real-spectrum
and point-evaluation forms of Marshall's Real Nullstellensatz for quadratic modules in Krull
dimension at most `1`, together with a non-finitely-generated counterexample showing sharpness of
finite generation.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.AddSubmonoid.IsSemiordering.toSubsemiring`: upgrades a multiplicatively closed
  semiordering on a field to a `Subsemiring`.

## Main results

* `PaperLib.AddSubmonoid.IsSemiordering.charZero`,
  `PaperLib.AddSubmonoid.IsSemiordering.valuation_lt_one_iff_forall_pos_nat`,
  `PaperLib.AddSubmonoid.IsSemiordering.mem_maximalIdeal_valuationSubring_iff`,
  `PaperLib.AddSubmonoid.IsSemiordering.isOrdering_toSubsemiring`: characteristic-zero property,
  maximal-ideal characterization of `hS.valuationSubring`, and upgrade of multiplicatively closed
  semiorderings to field orderings.
* `PaperLib.AddSubmonoid.IsSemiordering.algebraMap_real_mem_of_nonneg`,
  `PaperLib.AddSubmonoid.IsSemiordering.algebraMap_real_mem_valuationSubring`,
  `PaperLib.AddSubmonoid.IsSemiordering.valuation_lt_one_iff_forall_pos_real`,
  `PaperLib.AddSubmonoid.IsSemiordering.exists_real_valuation_sub_lt_one`,
  `PaperLib.AddSubmonoid.IsSemiordering.mul_mem_of_valuationSubring_eq_top`,
  `PaperLib.AddSubmonoid.IsSemiordering.exists_isOrdering_of_valuationSubring_eq_top`,
  `PaperLib.AddSubmonoid.IsSemiordering.valuationSubring_eq_top_of_isAlgebraic`: Dedekind-cut real
  residue approximation and the Archimedean / trivial-valuation case over `ℝ`-algebra fields.
* `PaperLib.AddSubmonoid.IsSemiordering.mul_mem_of_isDiscreteValuationRing`,
  `PaperLib.AddSubmonoid.IsSemiordering.mul_mem_of_krullDimLE_one`,
  `PaperLib.AddSubmonoid.IsSemiordering.exists_isOrdering_of_krullDimLE_one`: discrete valuation
  ring case and the Bröcker–Scheiderer theorem in Krull dimension `≤ 1`.
* `PaperLib.AddSubmonoid.IsQuadraticModule.forall_mem_supportIdeal_iff_of_krullDimLE_one`,
  `PaperLib.MvPolynomial.forall_eval_eq_zero_of_quadraticModuleClosure_iff_of_krullDimLE_one`,
  `PaperLib.MvPolynomial.forall_eval_eq_zero_iff_exists_mem_of_fg_krullDimLE_one`,
  `PaperLib.MvPolynomial.exists_isQuadraticModule_krullDimLE_one_not_eval_nullstellensatz`:
  real-spectrum and point-evaluation forms of Marshall's Real Nullstellensatz in Krull dimension
  `≤ 1`, and sharpness of finite generation on `MvPolynomial (Fin 1) ℝ`.

## References

* A. Prestel, *Quadratische Semi-Ordnungen und quadratische Formen*, Math. Z. **133** (1973),
  319–342, doi:10.1007/bf01177872.
* T. Y. Lam, *Orderings, Valuations and Quadratic Forms*, CBMS Regional Conference Series in
  Mathematics **52**, Amer. Math. Soc., Providence, RI, 1983, doi:10.1090/cbms/052.
* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer-Verlag, Berlin, 1998,
  doi:10.1007/978-3-662-03718-8.
* M. A. Marshall, *Extending the Archimedean Positivstellensatz to the Non-Compact Case*,
  Canad. Math. Bull. **44** (2001), 223–230, doi:10.4153/cmb-2001-022-2.
* A. Prestel, C. N. Delzell, *Positive Polynomials*, Springer-Verlag, Berlin, 2001,
  doi:10.1007/978-3-662-04648-7.
* C. Scheiderer, *Sums of squares on real algebraic curves*, Math. Z. **245** (2003),
  725–760, doi:10.1007/s00209-003-0568-1.
* M. A. Marshall, *Positive Polynomials and Sums of Squares*, Mathematical Surveys and
  Monographs **146**, Amer. Math. Soc., Providence, RI, 2008, doi:10.1090/surv/146.

## Tags

semiordering, valuation subring, discrete valuation ring, Brocker-Scheiderer theorem,
quadratic module, real nullstellensatz
-/

public section

namespace PaperLib

namespace AddSubmonoid.IsSemiordering

/-! ### General field semiorderings and valuation maximal ideals -/

section GeneralField

variable {K : Type*} [Field K] {S : AddSubmonoid K}

/-- Every field admitting a semiordering has characteristic zero. -/
theorem charZero (hS : S.IsSemiordering) : CharZero K := by
  obtain ⟨hQ, hp, -⟩ := AddSubmonoid.isSemiordering_iff.mp hS
  refine charZero_of_inj_zero fun n hn ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · rfl
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  push_cast at hn
  exact (hQ.isPointed_iff_neg_one_notMem.mp hp
    ((show (-1 : K) = (m : K) by linear_combination -hn) ▸ hQ.natCast_mem m)).elim

private theorem valuation_lt_one_iff_of_mem (hS : S.IsSemiordering) {y : K} (hy : y ∈ S) :
    hS.valuationSubring.valuation y < 1 ↔
      ∀ n : ℕ, 0 < n → (1 : K) - (n : K) * y ∈ S ∧ (1 : K) + (n : K) * y ∈ S := by
  have _ : CharZero K := charZero hS
  obtain ⟨hQ, hp, hspan⟩ := AddSubmonoid.isSemiordering_iff.mp hS
  rcases eq_or_ne y 0 with rfl | hy0
  · simp [hQ.one_mem]
  have hyinvS : y⁻¹ ∈ S := (show y⁻¹ = (y⁻¹) ^ 2 * y by field_simp) ▸ hQ.sq_mul_mem y⁻¹ hy
  refine ⟨fun hlt n hn ↦ ?_, fun hall ↦ ?_⟩
  · have hn_sub : (n : K) - y⁻¹ ∉ S := fun hsub ↦ by
      have hle := (hS.valuationSubring.valuation_le_one_iff y⁻¹).mpr
        (hS.mem_valuationSubring_iff.mpr ⟨n, hsub, S.add_mem (hQ.natCast_mem n) hyinvS⟩)
      rw [map_inv₀] at hle
      exact hle.not_gt (one_lt_inv_iff₀.mpr ⟨(Valuation.pos_iff _).mpr hy0, hlt⟩)
    have hinv_sub : y⁻¹ - (n : K) ∈ S := by
      simpa [neg_sub] using (hspan ((n : K) - y⁻¹)).resolve_left hn_sub
    have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hdiff := hS.inv_sub_inv_mem hn0 (inv_ne_zero hy0) (hQ.natCast_mem n) hinv_sub
    have hrew : n • ((n : K)⁻¹ - y⁻¹⁻¹) = (1 : K) - (n : K) * y := by
      rw [inv_inv, nsmul_eq_mul]; field_simp
    exact ⟨hrew ▸ S.nsmul_mem hdiff n,
      S.add_mem hQ.one_mem (nsmul_eq_mul n y ▸ S.nsmul_mem hy n)⟩
  · have hyV : y ∈ hS.valuationSubring := hS.mem_valuationSubring_iff.mpr
      ⟨1, by simpa using (hall 1 Nat.one_pos).1, by simpa using (hall 1 Nat.one_pos).2⟩
    refine lt_of_le_of_ne ((hS.valuationSubring.valuation_le_one_iff y).mpr hyV) fun heq ↦ ?_
    obtain ⟨m, hm_sub, -⟩ := hS.mem_valuationSubring_iff.mp
      ((hS.valuationSubring.valuation_le_one_iff y⁻¹).mp (by rw [map_inv₀, heq, inv_one]))
    have hN0 : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hN_sub : ((m + 1 : ℕ) : K) - y⁻¹ ∈ S :=
      (show ((m + 1 : ℕ) : K) - y⁻¹ = ((m : K) - y⁻¹) + 1 by push_cast; ring) ▸
        S.add_mem hm_sub hQ.one_mem
    have hdiff := hS.inv_sub_inv_mem (inv_ne_zero hy0) hN0 hyinvS hN_sub
    have hrew : (2 * (m + 1)) • (y⁻¹⁻¹ - ((m + 1 : ℕ) : K)⁻¹) =
        ((2 * (m + 1) : ℕ) : K) * y - 2 := by
      rw [inv_inv, nsmul_eq_mul]; push_cast; field_simp
    exact hQ.isPointed_iff_neg_one_notMem.mp hp
      ((show (-1 : K) = (1 - ((2 * (m + 1) : ℕ) : K) * y) + (((2 * (m + 1) : ℕ) : K) * y - 2) by
        ring) ▸ S.add_mem (hall (2 * (m + 1)) (by omega)).1 (hrew ▸ S.nsmul_mem hdiff _))

/-- Valuation `< 1` in `hS.valuationSubring` iff `(1 : K) ± (n : K) * x ∈ S` for all `0 < n`. -/
theorem valuation_lt_one_iff_forall_pos_nat (hS : S.IsSemiordering) {x : K} :
    hS.valuationSubring.valuation x < 1 ↔
      ∀ n : ℕ, 0 < n → (1 : K) - (n : K) * x ∈ S ∧ (1 : K) + (n : K) * x ∈ S := by
  rcases (AddSubmonoid.isSemiordering_iff.mp hS).2.2 x with hx | hnx
  · exact valuation_lt_one_iff_of_mem hS hx
  · rw [← Valuation.map_neg, valuation_lt_one_iff_of_mem hS hnx]
    exact forall₂_congr fun n _ ↦ ⟨fun ⟨h1, h2⟩ ↦
      ⟨by simpa [mul_neg, ← sub_eq_add_neg] using h2,
        by simpa [mul_neg, sub_neg_eq_add] using h1⟩,
      fun ⟨h1, h2⟩ ↦
      ⟨by simpa [mul_neg, sub_neg_eq_add] using h2,
        by simpa [mul_neg, ← sub_eq_add_neg] using h1⟩⟩

/-- Characterization of `IsLocalRing.maximalIdeal hS.valuationSubring`. -/
theorem mem_maximalIdeal_valuationSubring_iff (hS : S.IsSemiordering) {x : hS.valuationSubring} :
    x ∈ IsLocalRing.maximalIdeal hS.valuationSubring ↔
      ∀ n : ℕ, 0 < n → (1 : K) - (n : K) * (x : K) ∈ S ∧ (1 : K) + (n : K) * (x : K) ∈ S := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hS.valuationSubring.valuation_eq_one_iff,
    ← ne_eq, ← ((hS.valuationSubring.valuation_le_one_iff (x : K)).mpr x.2).lt_iff_ne,
    valuation_lt_one_iff_forall_pos_nat hS]

private theorem valuation_eq_one_of_eq_top (hS : S.IsSemiordering)
    (htop : hS.valuationSubring = ⊤) {z : K} (hz : z ≠ 0) :
    hS.valuationSubring.valuation z = 1 := by
  have hle1 := (hS.valuationSubring.valuation_le_one_iff z).mpr (htop ▸ trivial)
  have hle2 := (hS.valuationSubring.valuation_le_one_iff z⁻¹).mpr (htop ▸ trivial)
  rw [map_inv₀] at hle2
  exact le_antisymm hle1
    ((inv_le_one_iff₀.mp hle2).resolve_left ((Valuation.pos_iff _).mpr hz).not_ge)

/-- Any semiordering `S` closed under multiplication upgrades to a `Subsemiring K`. -/
@[expose] def toSubsemiring (hS : S.IsSemiordering)
    (hmul : ∀ ⦃x y : K⦄, x ∈ S → y ∈ S → x * y ∈ S) : Subsemiring K where
  __ := S
  one_mem' := (AddSubmonoid.isSemiordering_iff.mp hS).1.one_mem
  mul_mem' hx hy := hmul hx hy

/-- The underlying additive submonoid of `toSubsemiring hS hmul` is `S`. -/
@[simp] theorem toAddSubmonoid_toSubsemiring (hS : S.IsSemiordering)
    (hmul : ∀ ⦃x y : K⦄, x ∈ S → y ∈ S → x * y ∈ S) :
    (toSubsemiring hS hmul).toAddSubmonoid = S := rfl

/-- Membership characterization of `PaperLib.AddSubmonoid.IsSemiordering.toSubsemiring`. -/
@[simp, grind =] theorem mem_toSubsemiring_iff (hS : S.IsSemiordering)
    (hmul : ∀ ⦃x y : K⦄, x ∈ S → y ∈ S → x * y ∈ S) {x : K} :
    x ∈ toSubsemiring hS hmul ↔ x ∈ S := Iff.rfl

/-- Every multiplicatively closed semiordering on a field is a field ordering (`IsOrdering`). -/
theorem isOrdering_toSubsemiring (hS : S.IsSemiordering)
    (hmul : ∀ ⦃x y : K⦄, x ∈ S → y ∈ S → x * y ∈ S) :
    (toSubsemiring hS hmul).IsOrdering := by
  obtain ⟨hQ, hp, hspan⟩ := AddSubmonoid.isSemiordering_iff.mp hS
  exact ({ mem_of_isSquare := by rintro x ⟨a, rfl⟩; simpa [sq] using hQ.sq_mem a
           neg_one_notMem := hQ.isPointed_iff_neg_one_notMem.mp hp } :
    (toSubsemiring hS hmul).IsPreordering).isOrdering_of_isSpanning
      (Subsemiring.isSpanning_def.mpr hspan)

end GeneralField

/-! ### `ℝ`-algebra fields, Dedekind-cut residues, and discrete valuation rings -/

section RealAlgebra

variable {K : Type*} [Field K] [Algebra ℝ K] {S : AddSubmonoid K}

/-- Nonnegative real scalars lie in any semiordering `S` of an `ℝ`-algebra field `K`. -/
theorem algebraMap_real_mem_of_nonneg (hS : S.IsSemiordering) {r : ℝ} (hr : 0 ≤ r) :
    algebraMap ℝ K r ∈ S :=
  Real.sq_sqrt hr ▸ map_pow (algebraMap ℝ K) (Real.sqrt r) 2 ▸
    (AddSubmonoid.isSemiordering_iff.mp hS).1.sq_mem _

/-- Every real scalar embeds into `hS.valuationSubring`. -/
theorem algebraMap_real_mem_valuationSubring (hS : S.IsSemiordering) (r : ℝ) :
    algebraMap ℝ K r ∈ hS.valuationSubring :=
  hS.mem_valuationSubring_iff.mpr ⟨⌈|r|⌉₊,
    by
      rw [← map_natCast (algebraMap ℝ K), ← map_sub]
      exact algebraMap_real_mem_of_nonneg hS (by linarith [le_abs_self r, Nat.le_ceil |r|]),
    by
      rw [← map_natCast (algebraMap ℝ K), ← map_add]
      exact algebraMap_real_mem_of_nonneg hS (by linarith [neg_abs_le r, Nat.le_ceil |r|])⟩

private theorem algebraMap_add_mem_of_valuation_lt_one (hS : S.IsSemiordering) {y : K}
    (hy : hS.valuationSubring.valuation y < 1) {ε : ℝ} (hε : 0 < ε) :
    algebraMap ℝ K ε + y ∈ S := by
  have _ : CharZero K := charZero hS
  obtain ⟨hQ, -, -⟩ := AddSubmonoid.isSemiordering_iff.mp hS
  obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.cast_zero] at hn
    linarith [inv_pos.mpr hε]
  have hinv_lt : (n : ℝ)⁻¹ < ε := (inv_lt_comm₀ hε (Nat.cast_pos.mpr hn_pos)).mp hn
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have h1 := hQ.sq_mul_mem (algebraMap ℝ K (n : ℝ)⁻¹) (nsmul_eq_mul n (1 + (n : K) * y) ▸
    S.nsmul_mem ((valuation_lt_one_iff_forall_pos_nat hS).mp hy n hn_pos).2 n)
  have hrew : algebraMap ℝ K (n : ℝ)⁻¹ ^ 2 * ((n : K) * (1 + (n : K) * y)) =
      algebraMap ℝ K (n : ℝ)⁻¹ + y := by
    rw [map_inv₀, map_natCast]; field_simp
  exact (show algebraMap ℝ K ε + y = algebraMap ℝ K (ε - (n : ℝ)⁻¹) +
      (algebraMap ℝ K (n : ℝ)⁻¹ + y) by rw [map_sub]; ring) ▸
    S.add_mem (algebraMap_real_mem_of_nonneg hS (by linarith)) (hrew ▸ h1)

/-- Over an `ℝ`-algebra field `K`, `v x < 1` iff `algebraMap ℝ K ε ± x ∈ S` for all `ε > 0`. -/
theorem valuation_lt_one_iff_forall_pos_real (hS : S.IsSemiordering) {x : K} :
    hS.valuationSubring.valuation x < 1 ↔
      ∀ ε : ℝ, 0 < ε → algebraMap ℝ K ε - x ∈ S ∧ algebraMap ℝ K ε + x ∈ S := by
  have _ : CharZero K := charZero hS
  refine ⟨fun hx ε hε ↦ ⟨by simpa [← sub_eq_add_neg] using
    algebraMap_add_mem_of_valuation_lt_one hS (y := -x) (by rwa [Valuation.map_neg]) hε,
    algebraMap_add_mem_of_valuation_lt_one hS hx hε⟩, fun h ↦ ?_⟩
  rw [valuation_lt_one_iff_forall_pos_nat hS]
  intro n hn
  obtain ⟨hsub, hadd⟩ := h (n : ℝ)⁻¹ (inv_pos.mpr (Nat.cast_pos.mpr hn))
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hr1 : n • (algebraMap ℝ K (n : ℝ)⁻¹ - x) = 1 - (n : K) * x := by
    rw [nsmul_eq_mul, map_inv₀, map_natCast]; field_simp
  have hr2 : n • (algebraMap ℝ K (n : ℝ)⁻¹ + x) = 1 + (n : K) * x := by
    rw [nsmul_eq_mul, map_inv₀, map_natCast]; field_simp
  exact ⟨hr1 ▸ S.nsmul_mem hsub n, hr2 ▸ S.nsmul_mem hadd n⟩

/-- **Dedekind-Cut Real Residue Approximation**: every `u ∈ hS.valuationSubring` is congruent to a
real scalar modulo the maximal ideal of `hS.valuationSubring`. -/
theorem exists_real_valuation_sub_lt_one (hS : S.IsSemiordering) {u : K}
    (hu : u ∈ hS.valuationSubring) :
    ∃ c : ℝ, hS.valuationSubring.valuation (u - algebraMap ℝ K c) < 1 := by
  obtain ⟨hQ, hp, hspan⟩ := AddSubmonoid.isSemiordering_iff.mp hS
  obtain ⟨M, hM_sub, hM_add⟩ := hS.mem_valuationSubring_iff.mp hu
  -- Step 1: Form the Dedekind cut `A = {r ∈ ℝ | u - r ∈ S}` bounded inside `[-M, M]`.
  let A : Set ℝ := {r : ℝ | u - algebraMap ℝ K r ∈ S}
  have hne : A.Nonempty :=
    ⟨-(M : ℝ), by simpa [A, map_neg, map_natCast, sub_neg_eq_add, add_comm] using hM_add⟩
  have hbdd : BddAbove A := ⟨(M : ℝ), fun r hr ↦ by
    by_contra! hgt
    have hsum : -algebraMap ℝ K (r - (M : ℝ)) ∈ S :=
      (show -algebraMap ℝ K (r - (M : ℝ)) = ((M : K) - u) + (u - algebraMap ℝ K r) by
        rw [map_sub, map_natCast]; ring) ▸ S.add_mem hM_sub hr
    have hpos : 0 < r - (M : ℝ) := by linarith
    have hrew : algebraMap ℝ K (Real.sqrt (r - (M : ℝ)))⁻¹ ^ 2 *
        (-algebraMap ℝ K (r - (M : ℝ))) = -1 := by
      rw [← map_pow, inv_pow, Real.sq_sqrt hpos.le, ← map_neg, ← map_mul,
        mul_neg, inv_mul_cancel₀ hpos.ne', map_neg, map_one]
    exact hQ.isPointed_iff_neg_one_notMem.mp hp (hrew ▸ hQ.sq_mul_mem _ hsum)⟩
  -- Step 2: Show `c = sSup A` satisfies `ε ± (u - c) ∈ S` for every `ε > 0`.
  refine ⟨sSup A, (valuation_lt_one_iff_forall_pos_real hS).mpr fun ε hε ↦ ⟨?_, ?_⟩⟩
  · exact (show algebraMap ℝ K ε - (u - algebraMap ℝ K (sSup A)) =
      -(u - algebraMap ℝ K (sSup A + ε)) by rw [map_add]; ring) ▸
      (hspan (u - algebraMap ℝ K (sSup A + ε))).resolve_left
        fun hm ↦ (lt_add_of_pos_right _ hε).not_ge (le_csSup hbdd hm)
  · obtain ⟨r, hrA, hr_gt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup A) hε)
    exact (show algebraMap ℝ K ε + (u - algebraMap ℝ K (sSup A)) =
      (u - algebraMap ℝ K r) + algebraMap ℝ K (r - (sSup A - ε)) by
        rw [map_sub, map_sub]; ring) ▸
      S.add_mem hrA (algebraMap_real_mem_of_nonneg hS (by linarith))

private theorem mem_of_valuation_sub_lt_one (hS : S.IsSemiordering) {u : K} {c : ℝ} (hc : 0 < c)
    (hu : hS.valuationSubring.valuation (u - algebraMap ℝ K c) < 1) : u ∈ S :=
  (show u = algebraMap ℝ K (c / 2) + (algebraMap ℝ K (c / 2) + (u - algebraMap ℝ K c)) by
    rw [← add_assoc, ← map_add, add_halves]; ring) ▸
    S.add_mem (algebraMap_real_mem_of_nonneg hS (half_pos hc).le)
      (algebraMap_add_mem_of_valuation_lt_one hS hu (half_pos hc))

private theorem pos_of_mul_mem_of_valuation_sub_lt_one (hS : S.IsSemiordering) {a u : K} {c : ℝ}
    (ha0 : a ≠ 0) (hau : a * u ∈ S) (hu1 : hS.valuationSubring.valuation u = 1)
    (hsub : hS.valuationSubring.valuation (u - algebraMap ℝ K c) < 1)
    (hneg : ∀ {v : K} {d : ℝ}, 0 < d →
      hS.valuationSubring.valuation (v - algebraMap ℝ K d) < 1 → a * v ∈ S) : 0 < c := by
  rcases lt_trichotomy c 0 with hlt | rfl | hgt
  · have hnu : -(a * u) ∈ S := mul_neg a u ▸ hneg (neg_pos.mpr hlt)
      (by rw [← Valuation.map_neg]; convert hsub using 2; rw [map_neg]; ring)
    have h0 := (AddSubmonoid.isSemiordering_iff.mp hS).2.1.eq_zero_of_mem_of_neg_mem
      hau hnu
    rw [(mul_eq_zero.mp h0).resolve_left ha0, Valuation.map_zero] at hu1
    exact (zero_ne_one hu1).elim
  · rw [map_zero, sub_zero, hu1] at hsub
    exact (lt_irrefl _ hsub).elim
  · exact hgt

private theorem valuation_mul_sub_lt_one (hS : S.IsSemiordering) {u₁ u₂ : K} {c₁ c₂ : ℝ}
    (hu₁ : hS.valuationSubring.valuation u₁ ≤ 1)
    (h₁ : hS.valuationSubring.valuation (u₁ - algebraMap ℝ K c₁) < 1)
    (h₂ : hS.valuationSubring.valuation (u₂ - algebraMap ℝ K c₂) < 1) :
    hS.valuationSubring.valuation (u₁ * u₂ - algebraMap ℝ K (c₁ * c₂)) < 1 := by
  rw [show u₁ * u₂ - algebraMap ℝ K (c₁ * c₂) =
    u₁ * (u₂ - algebraMap ℝ K c₂) + (u₁ - algebraMap ℝ K c₁) * algebraMap ℝ K c₂ by
      rw [map_mul]; ring]
  refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
  · rw [Valuation.map_mul, mul_comm]
    exact mul_lt_one_of_lt_of_le h₂ hu₁
  · rw [Valuation.map_mul]
    exact mul_lt_one_of_lt_of_le h₁
      ((hS.valuationSubring.valuation_le_one_iff _).mpr
        (algebraMap_real_mem_valuationSubring hS c₂))

/-- **Archimedean / Trivial-Valuation Case**: if `hS.valuationSubring = ⊤` on an `ℝ`-algebra field
`K`, then `S` is closed under multiplication. -/
theorem mul_mem_of_valuationSubring_eq_top (hS : S.IsSemiordering)
    (htop : hS.valuationSubring = ⊤) {x y : K} (hx : x ∈ S) (hy : y ∈ S) : x * y ∈ S := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [S.zero_mem]
  rcases eq_or_ne y 0 with rfl | hy0
  · simp [S.zero_mem]
  have hvx := valuation_eq_one_of_eq_top hS htop hx0
  have hvy := valuation_eq_one_of_eq_top hS htop hy0
  obtain ⟨c₁, hc₁⟩ := exists_real_valuation_sub_lt_one hS (htop ▸ trivial : x ∈ _)
  obtain ⟨c₂, hc₂⟩ := exists_real_valuation_sub_lt_one hS (htop ▸ trivial : y ∈ _)
  have h1m : ∀ {v : K} {d : ℝ}, 0 < d →
      hS.valuationSubring.valuation (v - algebraMap ℝ K d) < 1 → 1 * v ∈ S :=
    fun hd hv ↦ by simpa using mem_of_valuation_sub_lt_one hS hd hv
  exact mem_of_valuation_sub_lt_one hS
    (mul_pos (pos_of_mul_mem_of_valuation_sub_lt_one hS one_ne_zero (by simpa using hx) hvx hc₁ h1m)
      (pos_of_mul_mem_of_valuation_sub_lt_one hS one_ne_zero (by simpa using hy) hvy hc₂ h1m))
    (valuation_mul_sub_lt_one hS hvx.le hc₁ hc₂)

/-- When `hS.valuationSubring = ⊤` on an `ℝ`-algebra field `K`, `S` comes from a field ordering. -/
theorem exists_isOrdering_of_valuationSubring_eq_top (hS : S.IsSemiordering)
    (htop : hS.valuationSubring = ⊤) : ∃ P : Subsemiring K, P.toAddSubmonoid = S ∧ P.IsOrdering :=
  ⟨toSubsemiring hS (fun _ _ hx hy ↦ mul_mem_of_valuationSubring_eq_top hS htop hx hy), rfl,
    isOrdering_toSubsemiring hS (fun _ _ hx hy ↦ mul_mem_of_valuationSubring_eq_top hS htop hx hy)⟩

/-- Every semiordering on an algebraic extension `K / ℝ` satisfies `hS.valuationSubring = ⊤`. -/
theorem valuationSubring_eq_top_of_isAlgebraic [Algebra.IsAlgebraic ℝ K]
    (hS : S.IsSemiordering) : hS.valuationSubring = ⊤ :=
  ValuationSubring.eq_of_le_of_comap_eq (K := ℝ) le_top <| by
    ext r
    simp [ValuationSubring.mem_comap, algebraMap_real_mem_valuationSubring hS r]

private theorem uniformizer_mul_mem_of_valuation_sub_lt_one (hS : S.IsSemiordering)
    [IsDiscreteValuationRing hS.valuationSubring] {ϖ : hS.valuationSubring} (hϖ : Irreducible ϖ)
    (hπS : (ϖ : K) ∈ S) {u : K} {c : ℝ} (hc : 0 < c)
    (hu : hS.valuationSubring.valuation (u - algebraMap ℝ K c) < 1) : (ϖ : K) * u ∈ S := by
  have _ : CharZero K := charZero hS
  obtain ⟨hQ, -, -⟩ := AddSubmonoid.isSemiordering_iff.mp hS
  let π : K := (ϖ : K)
  have hπ0 : π ≠ 0 := fun h ↦ hϖ.ne_zero (Subtype.ext h)
  have hπ_lt : hS.valuationSubring.valuation π < 1 :=
    ((hS.valuationSubring.valuation_le_one_iff π).mpr ϖ.2).lt_of_ne fun h1 ↦
      hϖ.not_isUnit ((hS.valuationSubring.valuation_eq_one_iff ϖ).mpr h1)
  -- Step 1: Factor `δ = u - c` in the maximal ideal `(ϖ)` as `δ = π * w`.
  let δ := u - algebraMap ℝ K c
  have hδA : δ ∈ hS.valuationSubring := (hS.valuationSubring.valuation_le_one_iff δ).mp hu.le
  have hδ_max : (⟨δ, hδA⟩ : hS.valuationSubring) ∈ IsLocalRing.maximalIdeal hS.valuationSubring :=
    (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr fun hu_unit ↦
      hu.ne ((hS.valuationSubring.valuation_eq_one_iff _).mp hu_unit))
  rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hδ_max
  obtain ⟨w, hw⟩ := hδ_max
  have hw_eq : δ * π⁻¹ = (w : K) := by
    rw [show δ = π * (w : K) from congrArg Subtype.val hw, mul_comm π, mul_inv_cancel_right₀ hπ0]
  -- Step 2: Bound `δ * π⁻¹` below by `-(N + 1)` and combine with `c * π⁻¹ - (N + 1) ∈ S`.
  obtain ⟨N, -, hN_add⟩ := hS.mem_valuationSubring_iff.mp (hw_eq.symm ▸ w.2)
  have hM_add : ((N + 1 : ℕ) : K) + δ * π⁻¹ ∈ S :=
    (show ((N + 1 : ℕ) : K) + δ * π⁻¹ = ((N : K) + δ * π⁻¹) + 1 by push_cast; ring) ▸
      S.add_mem hN_add hQ.one_mem
  have hM_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  have hsub_π : algebraMap ℝ K (c / (N + 1 : ℕ)) - π ∈ S := by
    simpa [← sub_eq_add_neg] using algebraMap_add_mem_of_valuation_lt_one hS (y := -π)
      (by rwa [Valuation.map_neg]) (div_pos hc hM_pos)
  have hcM_ne := (map_ne_zero_iff _ (algebraMap ℝ K).injective).mpr (div_pos hc hM_pos).ne'
  have hcK_ne := (map_ne_zero_iff _ (algebraMap ℝ K).injective).mpr hc.ne'
  have hrew1 : algebraMap ℝ K (Real.sqrt c) ^ 2 * (π⁻¹ - (algebraMap ℝ K (c / (N + 1 : ℕ)))⁻¹) =
      algebraMap ℝ K c * π⁻¹ - ((N + 1 : ℕ) : K) := by
    rw [← map_pow, Real.sq_sqrt hc.le, map_div₀, map_natCast]; field_simp
  have hsum : algebraMap ℝ K c * π⁻¹ + δ * π⁻¹ ∈ S :=
    (show algebraMap ℝ K c * π⁻¹ + δ * π⁻¹ =
        (algebraMap ℝ K c * π⁻¹ - ((N + 1 : ℕ) : K)) + (((N + 1 : ℕ) : K) + δ * π⁻¹) by ring) ▸
      S.add_mem (hrew1 ▸ hQ.sq_mul_mem _ (hS.inv_sub_inv_mem hπ0 hcM_ne hπS hsub_π)) hM_add
  exact (show π ^ 2 * (algebraMap ℝ K c * π⁻¹ + δ * π⁻¹) = π * u by dsimp [δ]; field_simp; ring) ▸
    hQ.sq_mul_mem π hsum

/-- **Discrete Valuation Case**: if `hS.valuationSubring` is a discrete valuation ring on an
`ℝ`-algebra field `K`, then `S` is closed under multiplication. -/
theorem mul_mem_of_isDiscreteValuationRing (hS : S.IsSemiordering)
    [IsDiscreteValuationRing hS.valuationSubring] {x₁ x₂ : K} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) :
    x₁ * x₂ ∈ S := by
  classical
  obtain ⟨hQ, -, hspan⟩ := AddSubmonoid.isSemiordering_iff.mp hS
  rcases eq_or_ne x₁ 0 with rfl | hx₁0
  · simp [S.zero_mem]
  rcases eq_or_ne x₂ 0 with rfl | hx₂0
  · simp [S.zero_mem]
  -- Step 1: Choose a uniformizer `ϖ` lying in `S`.
  obtain ⟨ϖ₀, hϖ₀⟩ := IsDiscreteValuationRing.exists_irreducible hS.valuationSubring
  let ϖ : hS.valuationSubring := if (ϖ₀ : K) ∈ S then ϖ₀ else -ϖ₀
  have hπS : (ϖ : K) ∈ S := by
    by_cases h : (ϖ₀ : K) ∈ S
    · simp [ϖ, h]
    · simpa [ϖ, h] using (hspan (ϖ₀ : K)).resolve_left h
  have hϖ : Irreducible ϖ := by
    by_cases h : (ϖ₀ : K) ∈ S
    · simp [ϖ, h, hϖ₀]
    · simpa [ϖ, h] using (Associated.neg_right (Associated.refl ϖ₀)).irreducible hϖ₀
  let π : K := (ϖ : K)
  have hπ0 : π ≠ 0 := fun h ↦ hϖ.ne_zero (Subtype.ext h)
  have hpow_mem : ∀ {e : ℕ} (_ : e ≤ 1) {u : K} {c : ℝ}, 0 < c →
      hS.valuationSubring.valuation (u - algebraMap ℝ K c) < 1 → π ^ e * u ∈ S := fun {e} he ↦ by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with rfl | rfl
    · intro u c hc hu; simpa using mem_of_valuation_sub_lt_one hS hc hu
    · intro u c hc hu; simpa using uniformizer_mul_mem_of_valuation_sub_lt_one hS hϖ hπS hc hu
  -- Step 2: Reduce every nonzero `x ∈ S` up to a nonzero square to `π ^ e * u` (`e ≤ 1`, `c > 0`).
  have hdecomp : ∀ x : K, x ∈ S → x ≠ 0 → ∃ z : K, z ≠ 0 ∧ ∃ e ≤ 1, ∃ u : K, ∃ c : ℝ, 0 < c ∧
      hS.valuationSubring.valuation u = 1 ∧
      hS.valuationSubring.valuation (u - algebraMap ℝ K c) < 1 ∧ z ^ 2 * x = π ^ e * u :=
    fun x hxS hx0 ↦ by
      obtain ⟨n, u₀, hxn⟩ :=
        IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible (K := K) hϖ hx0
      let u : K := ((u₀ : hS.valuationSubring) : K)
      let e : ℕ := (n % 2).toNat
      have he_le : e ≤ 1 := by
        have := Int.emod_nonneg n (by decide : (2 : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos n (by decide : (0 : ℤ) < 2)
        omega
      have hprod : (π ^ (-(n / 2))) ^ 2 * x = π ^ e * u := by
        have hx_eq : x = u * π ^ n := by simpa [u, π, Units.smul_def, Algebra.smul_def] using hxn
        have he_z : (e : ℤ) = n % 2 := Int.toNat_of_nonneg (Int.emod_nonneg n (by decide))
        rw [sq, hx_eq, ← zpow_add₀ hπ0, mul_left_comm _ u, ← zpow_add₀ hπ0,
          show -(n / 2) + -(n / 2) + n = (e : ℤ) by omega, zpow_natCast, mul_comm]
      have hu1 := (hS.valuationSubring.valuation_eq_one_iff _).mp u₀.isUnit
      obtain ⟨c, hc⟩ := exists_real_valuation_sub_lt_one hS (u₀ : hS.valuationSubring).2
      exact ⟨π ^ (-(n / 2)), zpow_ne_zero _ hπ0, e, he_le, u, c,
        pos_of_mul_mem_of_valuation_sub_lt_one hS (pow_ne_zero e hπ0)
          (hprod ▸ hQ.sq_mul_mem _ hxS) hu1 hc (hpow_mem he_le), hu1, hc, hprod⟩
  -- Step 3: Multiply the parity-reduced decompositions and divide out `(z₁ * z₂) ^ 2`.
  obtain ⟨z₁, hz₁0, e₁, _, u₁, c₁, hc₁, hu₁1, hsub₁, heq₁⟩ := hdecomp x₁ hx₁ hx₁0
  obtain ⟨z₂, hz₂0, e₂, _, u₂, c₂, hc₂, -, hsub₂, heq₂⟩ := hdecomp x₂ hx₂ hx₂0
  have hscaled_mem : (z₁ * z₂) ^ 2 * (x₁ * x₂) ∈ S := by
    have hdiv : e₁ + e₂ = 2 * ((e₁ + e₂) / 2) + (e₁ + e₂) % 2 := (Nat.div_add_mod _ 2).symm
    have hrew : (z₁ * z₂) ^ 2 * (x₁ * x₂) =
        (π ^ ((e₁ + e₂) / 2)) ^ 2 * (π ^ ((e₁ + e₂) % 2) * (u₁ * u₂)) := by
      calc (z₁ * z₂) ^ 2 * (x₁ * x₂) = (z₁ ^ 2 * x₁) * (z₂ ^ 2 * x₂) := by ring
        _ = π ^ (2 * ((e₁ + e₂) / 2) + (e₁ + e₂) % 2) * (u₁ * u₂) := by
          rw [heq₁, heq₂, ← hdiv, pow_add]; ring
        _ = _ := by rw [pow_add, pow_mul']; ring
    rw [hrew]
    exact hQ.sq_mul_mem _ (hpow_mem (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))
      (mul_pos hc₁ hc₂) (valuation_mul_sub_lt_one hS hu₁1.le hsub₁ hsub₂))
  exact (show ((z₁ * z₂)⁻¹) ^ 2 * ((z₁ * z₂) ^ 2 * (x₁ * x₂)) = x₁ * x₂ by field_simp) ▸
    hQ.sq_mul_mem (z₁ * z₂)⁻¹ hscaled_mem

end RealAlgebra

/-! ### The Bröcker–Scheiderer theorem in Krull dimension `≤ 1` -/

section BrockerScheiderer

open IntermediateField Polynomial

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

private lemma krullDimLE_one_of_injective_of_isIntegral {A₀ D : Type*} [CommRing A₀] [CommRing D]
    [IsDomain D] [Algebra A₀ D] [Algebra.IsIntegral A₀ D] [Ring.KrullDimLE 1 D]
    (h_inj : Function.Injective (algebraMap A₀ D)) : Ring.KrullDimLE 1 A₀ := by
  refine Ring.KrullDimLE.mk₁' fun P hP_ne hP_prime ↦ ?_
  obtain ⟨Q, hQ_prime, hQ_under⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S := D) P (by rw [(RingHom.injective_iff_ker_eq_bot _).mp h_inj]; exact bot_le)
  have _ : Q.IsMaximal := hQ_prime.isMaximal_of_ne_bot fun h0 ↦
    hP_ne (hQ_under.symm.trans (h0 ▸ Ideal.comap_bot_of_injective (algebraMap A₀ D) h_inj))
  exact hQ_under ▸ Ideal.isMaximal_under_of_isIntegral_of_isMaximal Q

private lemma finiteDimensional_fractionRing_of_finite {A₀ D : Type*} [CommRing A₀] [IsDomain A₀]
    [CommRing D] [IsDomain D] [Algebra A₀ D] [Module.Finite A₀ D]
    [FaithfulSMul A₀ (FractionRing D)] : FiniteDimensional (FractionRing A₀) (FractionRing D) := by
  classical
  obtain ⟨⟨T, hT⟩⟩ := ‹Module.Finite A₀ D›
  refine ⟨⟨T.image (algebraMap D (FractionRing D)), eq_top_iff.mpr fun x _ ↦ ?_⟩⟩
  rw [Finset.coe_image]
  exact IsFractionRing.ideal_span_singleton_map_subset A₀ (S := D) (K := FractionRing A₀)
    (L := FractionRing D) (FaithfulSMul.algebraMap_injective A₀ (FractionRing D))
    (a := (1 : D)) (b := (T : Set D)) (by rw [hT]; exact Set.subset_univ _)
    (Ideal.mem_span_singleton.mpr ⟨x, by simp⟩)

private lemma isAlgebraic_or_exists_finite_inj_polynomial (D : Type*) [CommRing D] [IsDomain D]
    [Algebra ℝ D] [Algebra.FiniteType ℝ D] [Ring.KrullDimLE 1 D] :
    Algebra.IsAlgebraic ℝ (FractionRing D) ∨
      ∃ g : ℝ[X] →ₐ[ℝ] D, Function.Injective g ∧ g.toRingHom.Finite := by
  -- Step 1: Apply Noether normalization and bound the transcendence degree `s ≤ 1`.
  obtain ⟨s, g₀, hg₀_inj, hg₀_fin⟩ := exists_finite_inj_algHom_of_fg ℝ D
  let A₀ := MvPolynomial (Fin s) ℝ
  let _ : Algebra A₀ D := g₀.toRingHom.toAlgebra
  have _ : IsScalarTower ℝ A₀ D := IsScalarTower.of_algebraMap_eq fun r ↦ (g₀.commutes r).symm
  have _ : Module.Finite A₀ D := hg₀_fin
  have _ : Algebra.IsIntegral A₀ D := Algebra.IsIntegral.of_finite A₀ D
  have hs_le : s ≤ 1 := by
    have h1 : ringKrullDim A₀ ≤ 1 :=
      Ring.krullDimLE_iff.mp (krullDimLE_one_of_injective_of_isIntegral hg₀_inj)
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field ℝ, zero_add, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
    exact_mod_cast h1
  -- Step 2: Split into `s = 0` (algebraic over `ℝ`) and `s = 1` (finite over `ℝ[X]`).
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs_le with hs0 | hs1
  · left
    have _ : IsEmpty (Fin s) := hs0 ▸ inferInstance
    have _ : Algebra.IsIntegral ℝ A₀ := ⟨fun a ↦ by
      rw [MvPolynomial.eq_C_of_isEmpty a, ← MvPolynomial.algebraMap_eq]
      exact isIntegral_algebraMap⟩
    have _ : Algebra.IsIntegral ℝ D := Algebra.IsIntegral.trans A₀
    exact isAlgebraic_of_isFractionRing ℝ D ℝ (FractionRing D)
  · right
    let Φ : ℝ[X] →ₐ[ℝ] A₀ := Polynomial.aeval (MvPolynomial.X ⟨0, by omega⟩)
    let Ψ : A₀ →ₐ[ℝ] ℝ[X] := MvPolynomial.aeval fun _ ↦ Polynomial.X
    let e : ℝ[X] ≃ₐ[ℝ] A₀ := AlgEquiv.ofAlgHom Φ Ψ (MvPolynomial.algHom_ext fun i ↦ by
        rw [show i = ⟨0, by omega⟩ by ext; omega, AlgHom.comp_apply, AlgHom.id_apply]
        dsimp [Φ, Ψ]
        rw [MvPolynomial.aeval_X, Polynomial.aeval_X]) (Polynomial.algHom_ext <| by
        rw [AlgHom.comp_apply, AlgHom.id_apply]
        dsimp [Φ, Ψ]
        rw [Polynomial.aeval_X, MvPolynomial.aeval_X])
    refine ⟨g₀.comp e.toAlgHom, hg₀_inj.comp e.injective, ?_⟩
    let _ : Algebra ℝ[X] D := (g₀.comp e.toAlgHom).toRingHom.toAlgebra
    change Module.Finite ℝ[X] D
    obtain ⟨⟨T, hT⟩⟩ := hg₀_fin
    refine ⟨⟨T, eq_top_iff.mpr fun x _ ↦ Submodule.span_induction
      (fun _ hy ↦ Submodule.subset_span hy) (Submodule.zero_mem _)
      (fun _ _ _ _ h1 h2 ↦ Submodule.add_mem _ h1 h2) (fun a y _ hy ↦ ?_)
      (hT.symm ▸ Submodule.mem_top : x ∈ Submodule.span A₀ (T : Set D))⟩⟩
    have hsmul : a • y = (g₀.comp e.toAlgHom) (e.symm a) * y := by
      change g₀ a * y = g₀ (e (e.symm a)) * y
      rw [e.apply_symm_apply]
    rw [hsmul]
    exact Submodule.smul_mem (Submodule.span ℝ[X] (T : Set D)) (e.symm a) hy

private lemma isFunctionField_fractionRing_of_finite_polynomial {D : Type*} [CommRing D]
    [IsDomain D] [Algebra ℝ D] (g : ℝ[X] →ₐ[ℝ] D) (hg_inj : Function.Injective g)
    (hg_fin : g.toRingHom.Finite) : TauCeti.IsFunctionField ℝ (FractionRing D) := by
  let _ : Algebra ℝ[X] D := g.toRingHom.toAlgebra
  have _ : IsScalarTower ℝ ℝ[X] D := IsScalarTower.of_algebraMap_eq fun r ↦ (g.commutes r).symm
  have _ : Module.Finite ℝ[X] D := hg_fin
  have _ : FaithfulSMul ℝ[X] D := (faithfulSMul_iff_algebraMap_injective ℝ[X] D).mpr hg_inj
  let F₁ := FractionRing ℝ[X]
  have _ : IsScalarTower ℝ ℝ[X] (FractionRing D) := IsScalarTower.to₁₂₄ ℝ ℝ[X] D (FractionRing D)
  have _ : FiniteDimensional F₁ (FractionRing D) := finiteDimensional_fractionRing_of_finite
  let x₀ : F₁ := algebraMap ℝ[X] F₁ Polynomial.X
  have haeval : Polynomial.aeval x₀ = IsScalarTower.toAlgHom ℝ ℝ[X] F₁ :=
    Polynomial.algHom_ext (by simp [x₀])
  have hx₀_trans : Transcendental ℝ x₀ :=
    transcendental_iff_injective.mpr (haeval.symm ▸ IsFractionRing.injective ℝ[X] F₁)
  have hmem : ∀ p : ℝ[X], algebraMap ℝ[X] F₁ p ∈ ℝ⟮x₀⟯ := fun p ↦ by
    have hp : Polynomial.aeval x₀ p ∈ ℝ⟮x₀⟯.toSubalgebra := Algebra.adjoin_le
      (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self ℝ x₀))
      (Polynomial.aeval_mem_adjoin_singleton ℝ x₀)
    rwa [haeval] at hp
  have hadj : ℝ⟮x₀⟯ = ⊤ := eq_top_iff.mpr fun z _ ↦ by
    obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective ℝ[X] z
    exact div_mem (hmem p) (hmem q)
  have _ : FiniteDimensional ℝ⟮x₀⟯ F₁ := hadj ▸ Module.Finite.top_left F₁ F₁
  exact (TauCeti.IsFunctionField.of_finiteDimensional_adjoin hx₀_trans).finite_extension

/-- **Bröcker–Scheiderer Theorem**: every semiordering on the fraction field of a finitely
generated `ℝ`-algebra domain of Krull dimension `≤ 1` is closed under multiplication. -/
theorem mul_mem_of_krullDimLE_one {A : Type*} [CommRing A] [IsDomain A] [Algebra ℝ A]
    [Algebra.FiniteType ℝ A] [Ring.KrullDimLE 1 A] {S : AddSubmonoid (FractionRing A)}
    (hS : S.IsSemiordering) {x y : FractionRing A} (hx : x ∈ S) (hy : y ∈ S) : x * y ∈ S := by
  rcases isAlgebraic_or_exists_finite_inj_polynomial A with halg | ⟨g, hg_inj, hg_fin⟩
  · exact mul_mem_of_valuationSubring_eq_top hS (valuationSubring_eq_top_of_isAlgebraic hS) hx hy
  · by_cases htop : hS.valuationSubring = ⊤
    · exact mul_mem_of_valuationSubring_eq_top hS htop hx hy
    · have _ : IsDiscreteValuationRing hS.valuationSubring :=
        TauCeti.isDiscreteValuationRing_of_isFunctionField
          (isFunctionField_fractionRing_of_finite_polynomial g hg_inj hg_fin)
          (algebraMap_real_mem_valuationSubring hS) htop
      exact mul_mem_of_isDiscreteValuationRing hS hx hy

/-- **Bröcker–Scheiderer Theorem** (bundled ordering form). -/
theorem exists_isOrdering_of_krullDimLE_one {A : Type*} [CommRing A] [IsDomain A] [Algebra ℝ A]
    [Algebra.FiniteType ℝ A] [Ring.KrullDimLE 1 A] {S : AddSubmonoid (FractionRing A)}
    (hS : S.IsSemiordering) :
    ∃ P : Subsemiring (FractionRing A), P.toAddSubmonoid = S ∧ P.IsOrdering :=
  ⟨toSubsemiring hS (fun _ _ hx hy ↦ mul_mem_of_krullDimLE_one hS hx hy), rfl,
    isOrdering_toSubsemiring hS (fun _ _ hx hy ↦ mul_mem_of_krullDimLE_one hS hx hy)⟩

end BrockerScheiderer

end AddSubmonoid.IsSemiordering

/-! ### Algebraic Bröcker–Scheiderer–Marshall Nullstellensatz in Krull dimension `≤ 1` -/

section MarshallKrullDimOne

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

private noncomputable def localizedQuadraticModule {R : Type*} [CommRing R]
    {M : AddSubmonoid R} (hM : M.IsQuadraticModule) (𝔭 : Ideal R) [𝔭.IsPrime] :
    AddSubmonoid (FractionRing (R ⧸ 𝔭)) where
  carrier := {x | ∃ m ∈ M, ∃ d ∉ 𝔭, (𝔭.quotientToFractionRing d) ^ 2 * x =
    𝔭.quotientToFractionRing m}
  zero_mem' := ⟨0, M.zero_mem, 1, ‹𝔭.IsPrime›.one_notMem, by simp⟩
  add_mem' := by
    rintro x y ⟨m₁, hm₁, d₁, hd₁, hx⟩ ⟨m₂, hm₂, d₂, hd₂, hy⟩
    refine ⟨d₂ ^ 2 * m₁ + d₁ ^ 2 * m₂, M.add_mem (hM.sq_mul_mem d₂ hm₁) (hM.sq_mul_mem d₁ hm₂),
      d₁ * d₂, ‹𝔭.IsPrime›.mul_notMem hd₁ hd₂, ?_⟩
    simp only [map_add, map_mul, map_pow]
    linear_combination (𝔭.quotientToFractionRing d₂) ^ 2 * hx +
      (𝔭.quotientToFractionRing d₁) ^ 2 * hy

private lemma exists_isOrdering_fractionRing_quotient_of_mem_minimalPrimes
    {R : Type*} [CommRing R] [Algebra ℝ R] [Algebra.FiniteType ℝ R] {M : AddSubmonoid R}
    (hM : M.IsQuadraticModule) (h2 : IsUnit (2 : R)) [Ring.KrullDimLE 1 (R ⧸ hM.supportIdeal h2)]
    {𝔭 : Ideal R} (h𝔭 : 𝔭 ∈ (hM.supportIdeal h2).minimalPrimes) :
    ∃ (_ : 𝔭.IsPrime) (_ : Ring.KrullDimLE 1 (R ⧸ 𝔭)) (Q : Subsemiring (FractionRing (R ⧸ 𝔭))),
      Q.IsOrdering ∧ ∀ m ∈ M, 𝔭.quotientToFractionRing m ∈ Q := by
  have hprime : 𝔭.IsPrime := h𝔭.isPrime
  have hconv : 𝔭.IsConvexWith M := (Ideal.isConvexWith_iff.mpr fun x y hx hy hxy ↦
    (hM.mem_supportIdeal_iff h2).mpr ⟨hx, (show -x = -(x + y) + y by ring) ▸
      M.add_mem ((hM.mem_supportIdeal_iff h2).mp hxy).2 hy⟩).of_mem_minimalPrimes hM h𝔭
  have hKrull : Ring.KrullDimLE 1 (R ⧸ 𝔭) := Ring.krullDimLE_iff.mpr
    ((ringKrullDim_le_of_surjective (Ideal.quotientMap 𝔭 (RingHom.id R) h𝔭.le)
      (Ideal.quotientMap_surjective Function.surjective_id)).trans
      (Ring.krullDimLE_iff.mp ‹Ring.KrullDimLE 1 (R ⧸ hM.supportIdeal h2)›))
  have hQ₀ : (localizedQuadraticModule hM 𝔭).IsQuadraticModule :=
    AddSubmonoid.isQuadraticModule_iff.mpr
      ⟨⟨1, hM.one_mem, 1, hprime.one_notMem, by simp⟩, by
        rintro z x ⟨m, hm, d, hd, hx⟩
        obtain ⟨aQ, bQ, hbQ, rfl⟩ := IsFractionRing.div_surjective (A := R ⧸ 𝔭) z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective aQ
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective bQ
        have hb_not : b ∉ 𝔭 := Ideal.Quotient.eq_zero_iff_mem.not.mp (nonZeroDivisors.ne_zero hbQ)
        have hιb : 𝔭.quotientToFractionRing b ≠ 0 :=
          fun h0 ↦ hb_not (Ideal.ker_quotientToFractionRing 𝔭 ▸ RingHom.mem_ker.mpr h0)
        refine ⟨a ^ 2 * m, hM.sq_mul_mem a hm, b * d, hprime.mul_notMem hb_not hd, ?_⟩
        rw [← Ideal.quotientToFractionRing_apply, ← Ideal.quotientToFractionRing_apply, map_mul,
          show (𝔭.quotientToFractionRing b * 𝔭.quotientToFractionRing d) ^ 2 *
              ((𝔭.quotientToFractionRing a / 𝔭.quotientToFractionRing b) ^ 2 * x) =
            ((𝔭.quotientToFractionRing a / 𝔭.quotientToFractionRing b) *
              𝔭.quotientToFractionRing b) ^ 2 * ((𝔭.quotientToFractionRing d) ^ 2 * x) by ring,
          div_mul_cancel₀ _ hιb, hx, map_mul, map_pow]⟩
  have hneg₀ : (-1 : FractionRing (R ⧸ 𝔭)) ∉ localizedQuadraticModule hM 𝔭 := by
    rintro ⟨m, hm, d, hd, hneg⟩
    exact hd (hprime.mem_of_pow_mem 2 (Ideal.isConvexWith_iff.mp hconv (hM.sq_mem d) hm
      (Ideal.ker_quotientToFractionRing 𝔭 ▸ RingHom.mem_ker.mpr
        (by rw [map_add, map_pow]; linear_combination -hneg))))
  obtain ⟨S, hS₀S, hS⟩ := hQ₀.exists_le_isSemiordering hneg₀
  obtain ⟨Q, hQ_carrier, hQ⟩ := AddSubmonoid.IsSemiordering.exists_isOrdering_of_krullDimLE_one hS
  exact ⟨hprime, hKrull, Q, hQ, fun m hm ↦ by
    rw [← Subsemiring.mem_toAddSubmonoid, hQ_carrier]
    exact hS₀S ⟨m, hm, 1, hprime.one_notMem, by simp⟩⟩

private lemma mem_radical_supportIdeal_iff_exists_neg_even_pow {R : Type*} [CommRing R]
    {M : AddSubmonoid R} (hM : M.IsQuadraticModule) (h2 : IsUnit (2 : R)) (f : R) :
    f ∈ (hM.supportIdeal h2).radical ↔ ∃ (k : ℕ) (m : R), m ∈ M ∧ f ^ (2 * k) + m = 0 := by
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, -(f ^ (2 * n)), ((hM.mem_supportIdeal_iff h2).mp
    (by rw [mul_comm, pow_mul]; exact Ideal.pow_mem_of_mem _ hn 2 (by decide))).2, by ring⟩,
    fun ⟨k, m, hm, heq⟩ ↦ ?_⟩
  have hnf : -(f ^ (2 * k)) = m := neg_eq_iff_add_eq_zero.mpr (add_comm (f ^ (2 * k)) m ▸ heq)
  exact ⟨2 * k, (hM.mem_supportIdeal_iff h2).mpr ⟨pow_mul' f 2 k ▸ hM.sq_mem (f ^ k), hnf ▸ hm⟩⟩

/-- **Algebraic Bröcker–Scheiderer–Marshall Nullstellensatz** in Krull dimension `≤ 1`. -/
theorem AddSubmonoid.IsQuadraticModule.forall_mem_supportIdeal_iff_of_krullDimLE_one
    {R : Type*} [CommRing R] [Algebra ℝ R] [Algebra.FiniteType ℝ R] {M : AddSubmonoid R}
    (hM : M.IsQuadraticModule) (h2 : IsUnit (2 : R)) [Ring.KrullDimLE 1 (R ⧸ hM.supportIdeal h2)]
    (f : R) :
    (∀ (P : Subsemiring R) (hP : P.IsOrdering),
      (M : Set R) ⊆ (P : Set R) → f ∈ P.supportIdeal hP.isSpanning) ↔
      ∃ (k : ℕ) (m : R), m ∈ M ∧ f ^ (2 * k) + m = 0 := by
  rw [← mem_radical_supportIdeal_iff_exists_neg_even_pow hM h2 f, ← Ideal.sInf_minimalPrimes,
    Ideal.mem_sInf]
  refine ⟨fun hall 𝔭 h𝔭 ↦ ?_, fun hmin P hP hMP ↦ ?_⟩
  · obtain ⟨_, _, Q, hQ, hMQ⟩ :=
      exists_isOrdering_fractionRing_quotient_of_mem_minimalPrimes hM h2 h𝔭
    have hfP := hall (Q.comap 𝔭.quotientToFractionRing) (hQ.comap 𝔭.quotientToFractionRing) hMQ
    have hsuppQ : Q.supportIdeal hQ.isSpanning = ⊥ := le_antisymm
      (fun z hz ↦ Ideal.mem_bot.mpr (hQ.isPreordering.isPointed.eq_zero_of_mem_of_neg_mem
        (Subsemiring.mem_support.mp ((Subsemiring.mem_supportIdeal hQ.isSpanning).mp hz)).1
        (Subsemiring.mem_support.mp ((Subsemiring.mem_supportIdeal hQ.isSpanning).mp hz)).2))
      bot_le
    rwa [Subsemiring.supportIdeal_comap Q hQ.isSpanning 𝔭.quotientToFractionRing, hsuppQ,
      ← RingHom.ker_eq_comap_bot, Ideal.ker_quotientToFractionRing] at hfP
  · have hle : hM.supportIdeal h2 ≤ P.supportIdeal hP.isSpanning := fun x hx ↦
      (Subsemiring.mem_supportIdeal hP.isSpanning).mpr (Subsemiring.mem_support.mpr
        ⟨hMP ((hM.mem_supportIdeal_iff h2).mp hx).1, hMP ((hM.mem_supportIdeal_iff h2).mp hx).2⟩)
    have _ : (P.supportIdeal hP.isSpanning).IsPrime := hP.isPrime_supportIdeal
    obtain ⟨𝔭, h𝔭_min, h𝔭_le⟩ := Ideal.exists_minimalPrimes_le hle
    exact h𝔭_le (hmin h𝔭_min)

end MarshallKrullDimOne

/-! ### Curve specialization and Marshall's point-evaluation Nullstellensatz -/

section CurveSpecialization

open IntermediateField Polynomial
open scoped Matrix

private lemma exists_real_sign_eq_one_var {S : Type*} [Field S] [LinearOrder S]
    [IsStrictOrderedRing S] [IsRealClosed S] (ρ : ℝ →+* S) (𝒞 : Finset ℝ[X]) (t : S) :
    ∃ t₀ : ℝ, ∀ c ∈ 𝒞, SignType.sign ((c.map ρ).eval t) = SignType.sign (c.eval t₀) := by
  classical
  have hρ : StrictMono ρ := ρ.strictMono_of_isRealClosed
  let Q : 𝒞 → ℝ[X] := fun c ↦ c.1
  obtain ⟨y, hy, hsign⟩ := TauCeti.SignDetermination.exists_mem_signSamples_sign_eq
    (fun c : 𝒞 ↦ (Q c).map ρ) t
  let u := TauCeti.SignDetermination.sampleProduct Q
  have hprod : TauCeti.SignDetermination.sampleProduct (fun c : 𝒞 ↦ (Q c).map ρ) = u.map ρ := by
    dsimp [u]
    rw [TauCeti.SignDetermination.sampleProduct_def, TauCeti.SignDetermination.sampleProduct_def,
      Polynomial.map_prod]
    exact Finset.prod_congr (by ext c; simp [Polynomial.map_eq_zero_iff ρ.injective])
      fun _ _ ↦ rfl
  rw [hprod] at hy
  have hsum : (∑ z ∈ (u.map ρ).roots.toFinset, |z|) + 1 =
      ρ ((∑ x ∈ u.roots.toFinset, |x|) + 1) := by
    rw [Polynomial.roots_toFinset_map_of_isRealClosed ρ u,
      Finset.sum_image (fun _ _ _ _ h ↦ hρ.injective h), map_add, map_one, map_sum]
    refine congrArg (· + 1) (Finset.sum_congr rfl fun x _ ↦ ?_)
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx, abs_of_nonneg (by simpa using hρ.monotone hx)]
    · rw [abs_of_neg hx, abs_of_neg (by simpa using hρ hx), map_neg]
  obtain ⟨t₀, rfl⟩ : ∃ t₀ : ℝ, ρ t₀ = y := by
    rw [Polynomial.mem_signSamples, hsum, Polynomial.roots_toFinset_map_of_isRealClosed ρ u,
      Polynomial.derivative_map, Polynomial.roots_toFinset_map_of_isRealClosed ρ u.derivative,
      ← map_neg] at hy
    rcases hy with hy | hy | rfl | rfl
    · obtain ⟨t₀, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨t₀, rfl⟩
    · obtain ⟨t₀, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨t₀, rfl⟩
    · exact ⟨-((∑ x ∈ u.roots.toFinset, |x|) + 1), rfl⟩
    · exact ⟨(∑ x ∈ u.roots.toFinset, |x|) + 1, rfl⟩
  exact ⟨t₀, fun c hc ↦ (hsign ⟨c, hc⟩).symm.trans (c.sign_eval_map ρ hρ t₀)⟩

private lemma exists_real_of_monic_root_sign {S J : Type*} [Field S] [LinearOrder S]
    [IsStrictOrderedRing S] [IsRealClosed S] [Finite J] (ρ : ℝ →+* S) {P : (ℝ[X])[X]}
    (hP : P.Monic) (Q : J → (ℝ[X])[X]) {D₀ : ℝ[X]} {t a : S} (hD₀ : (D₀.map ρ).eval t ≠ 0)
    (ha : (P.map (Polynomial.eval₂RingHom ρ t)).eval a = 0) :
    ∃ t₀ a₀ : ℝ, D₀.eval t₀ ≠ 0 ∧ (P.map (Polynomial.evalRingHom t₀)).eval a₀ = 0 ∧
      ∀ j : J, SignType.sign (((Q j).map (Polynomial.evalRingHom t₀)).eval a₀) =
        SignType.sign (((Q j).map (Polynomial.eval₂RingHom ρ t)).eval a) := by
  classical
  let _ : Fintype J := Fintype.ofFinite J
  let ev₁ : ℝ[X] →+* S := Polynomial.eval₂RingHom ρ t
  have hev₁ : ∀ c : ℝ[X], ev₁ c = (c.map ρ).eval t := fun c ↦ by simp [ev₁, Polynomial.eval_map]
  -- Step 1: Collect coefficients and signed subresultant PSCs in `𝒞`, and reflect `t ↦ t₀ ∈ ℝ`.
  let H : (J → Fin 3) → (ℝ[X])[X] := fun e ↦ ∏ j : J, (Q j) ^ (e j).val
  let R : (J → Fin 3) → (ℝ[X])[X] := fun e ↦ (Polynomial.derivative P * H e) %ₘ P
  let 𝒞 : Finset ℝ[X] := insert D₀ ((Finset.univ.biUnion fun e : J → Fin 3 ↦
      (Finset.range ((R e).natDegree + 1)).image ((R e).coeff)) ∪
    (Finset.univ.biUnion fun e : J → Fin 3 ↦ ((R e).reducta).biUnion fun r ↦
      (Finset.range (P.natDegree + 1)).image (Polynomial.signedPsc P r P.natDegree r.natDegree)))
  obtain ⟨t₀, ht₀⟩ := exists_real_sign_eq_one_var ρ 𝒞 t
  let ev₀ : ℝ[X] →+* ℝ := Polynomial.evalRingHom t₀
  have hsign𝒞 : ∀ c ∈ 𝒞, SignType.sign (ev₁ c) = SignType.sign (ev₀ c) := fun c hc ↦
    hev₁ c ▸ ht₀ c hc
  have hD₀_ne : D₀.eval t₀ ≠ 0 := sign_ne_zero.mp
    ((hev₁ D₀ ▸ hsign𝒞 D₀ (Finset.mem_insert_self _ _)) ▸ sign_ne_zero.mpr hD₀)
  -- Step 2: Deduce equality of all Tarski queries at `t` and `t₀` via signed PSC preservation.
  have htq : ∀ e : J → Fin 3, Polynomial.tarskiQuery (P.map ev₁) ((H e).map ev₁) =
      Polynomial.tarskiQuery (P.map ev₀) ((H e).map ev₀) := fun e ↦ by
    have hd₁ : (P.map ev₁).natDegree = P.natDegree := hP.natDegree_map ev₁
    have hd₀ : (P.map ev₀).natDegree = P.natDegree := hP.natDegree_map ev₀
    have hmod₁ :
        Polynomial.derivative (P.map ev₁) * (H e).map ev₁ % (P.map ev₁) = (R e).map ev₁ := by
      rw [← Polynomial.modByMonic_eq_mod _ (hP.map ev₁), Polynomial.derivative_map,
        ← Polynomial.map_mul, ← Polynomial.map_modByMonic _ hP]
    have hmod₀ :
        Polynomial.derivative (P.map ev₀) * (H e).map ev₀ % (P.map ev₀) = (R e).map ev₀ := by
      rw [← Polynomial.modByMonic_eq_mod _ (hP.map ev₀), Polynomial.derivative_map,
        ← Polynomial.map_mul, ← Polynomial.map_modByMonic _ hP]
    have hdegR : ((R e).map ev₁).natDegree = ((R e).map ev₀).natDegree :=
      Polynomial.natDegree_map_eq_of_map_coeff_eq_zero_iff fun i hi ↦ by
        have hc : (R e).coeff i ∈ 𝒞 := Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e,
            Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩⟩))
        simpa only [sign_eq_zero_iff] using (congrArg (· = 0) (hsign𝒞 _ hc)).to_iff
    let r := (R e).reductum (((R e).map ev₁).natDegree + 1)
    have hr₁ : r.map ev₁ = (R e).map ev₁ := Polynomial.map_reductum_natDegree_map_add_one ev₁ (R e)
    have hr₀ : r.map ev₀ = (R e).map ev₀ := by
      dsimp [r]; rw [hdegR]; exact Polynomial.map_reductum_natDegree_map_add_one ev₀ (R e)
    have hrd₁ : r.natDegree = (r.map ev₁).natDegree :=
      hr₁ ▸ Polynomial.natDegree_reductum_natDegree_map_add_one ev₁ (R e)
    have hrd₀ : r.natDegree = (r.map ev₀).natDegree := by
      rw [hr₀, ← hdegR]; exact Polynomial.natDegree_reductum_natDegree_map_add_one ev₁ (R e)
    rw [Polynomial.tarskiQuery_eq_permanencesMinusVariations_signedPsc,
      Polynomial.tarskiQuery_eq_permanencesMinusVariations_signedPsc,
      hmod₁, hmod₀, hd₁, hd₀, ← hr₁, ← hr₀]
    refine List.permanencesMinusVariations_congr ?_
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun j hj ↦ ?_
    rw [List.mem_reverse, List.mem_range] at hj
    have hpsc₁ := Polynomial.signedPsc_map_of_natDegree_eq ev₁ hd₁ hrd₁.symm j
    have hpsc₀ := Polynomial.signedPsc_map_of_natDegree_eq ev₀ hd₀ hrd₀.symm j
    rw [hd₁] at hpsc₁
    rw [hd₀] at hpsc₀
    dsimp [Function.comp]
    rw [hpsc₁, hpsc₀]
    exact hsign𝒞 _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, Finset.mem_biUnion.mpr
        ⟨r, (R e).reductum_mem_reducta _,
          Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩⟩⟩)))
  -- Step 3: Invert the Tarski sign-determination matrix to obtain a real root `a₀` with signs `σ`.
  let σ : J → SignType := fun j ↦ SignType.sign (((Q j).map ev₁).eval a)
  have hpos₁ : 0 < ((P.map ev₁).roots.toFinset.signCount (fun j ↦ (Q j).map ev₁) σ : ℚ) := by
    rw [Nat.cast_pos, Polynomial.signCount_roots_pos (hP.map ev₁).ne_zero]
    exact ⟨a, ha, fun _ ↦ rfl⟩
  have heq_vec : (fun e : J → Fin 3 ↦
      (Polynomial.tarskiQuery (P.map ev₁) (∏ j, ((Q j).map ev₁) ^ (e j).val) : ℚ)) =
      fun e : J → Fin 3 ↦
        (Polynomial.tarskiQuery (P.map ev₀) (∏ j, ((Q j).map ev₀) ^ (e j).val) : ℚ) := by
    ext e
    simp only [← Polynomial.map_pow, ← Polynomial.map_prod]
    exact_mod_cast htq e
  rw [← congrFun (Polynomial.fullInverse_mulVec_tarskiQuery (P.map ev₁)
    (fun j ↦ (Q j).map ev₁)) σ, heq_vec,
    congrFun (Polynomial.fullInverse_mulVec_tarskiQuery (P.map ev₀) (fun j ↦ (Q j).map ev₀)) σ,
    Nat.cast_pos, Polynomial.signCount_roots_pos (hP.map ev₀).ne_zero] at hpos₁
  obtain ⟨a₀, ha₀, hsign₀⟩ := hpos₁
  exact ⟨t₀, a₀, hD₀_ne, ha₀, hsign₀⟩

private noncomputable def scaledCurvePoly {σ : Type*} [Fintype σ]
    (D₀ : ℝ[X]) (U : σ → (ℝ[X])[X]) (h : MvPolynomial σ ℝ) : (ℝ[X])[X] :=
  ∑ m ∈ h.support, Polynomial.C (Polynomial.C (h.coeff m) *
    D₀ ^ (2 * h.totalDegree - m.sum fun _ e ↦ e)) * ∏ i : σ, (U i) ^ (m i)

private lemma eval_scaledCurvePoly {σ F' : Type*} [Fintype σ] [Field F']
    (D₀ : ℝ[X]) (U : σ → (ℝ[X])[X]) (ev : ℝ[X] →+* F') (a' : F') (hd : ev D₀ ≠ 0)
    (h : MvPolynomial σ ℝ) :
    ((scaledCurvePoly D₀ U h).map ev).eval a' = (ev D₀ ^ h.totalDegree) ^ 2 *
      MvPolynomial.eval₂ (ev.comp Polynomial.C) (fun i ↦ ((U i).map ev).eval a' / ev D₀) h := by
  let td := h.totalDegree
  change ((scaledCurvePoly D₀ U h).map ev).eval a' = (ev D₀ ^ td) ^ 2 *
    MvPolynomial.eval₂Hom (ev.comp Polynomial.C) (fun i ↦ ((U i).map ev).eval a' / ev D₀) h
  rw [scaledCurvePoly, Polynomial.map_sum,
    show ∀ (s : Finset (σ →₀ ℕ)) (g : (σ →₀ ℕ) → F'[X]), (∑ m ∈ s, g m).eval a' =
      ∑ m ∈ s, (g m).eval a' from fun s g ↦ map_sum (Polynomial.evalRingHom a') g s]
  conv_rhs => rw [h.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
    map_mul, map_pow, Polynomial.map_prod, Polynomial.eval_prod]
  simp only [Polynomial.map_pow, Polynomial.eval_pow, MvPolynomial.coe_eval₂Hom,
    RingHom.comp_apply, MvPolynomial.eval₂_monomial]
  rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
  have hprod : (∏ i : σ, (((U i).map ev).eval a' / ev D₀) ^ m i) * ev D₀ ^ (m.sum fun _ e ↦ e) =
      ∏ i : σ, (((U i).map ev).eval a') ^ m i := by
    rw [Finsupp.sum_of_support_subset m (Finset.subset_univ _) _ (fun _ _ ↦ rfl),
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hd)]
  have hpow : ev D₀ ^ (2 * td - m.sum fun _ e ↦ e) * ev D₀ ^ (m.sum fun _ e ↦ e) =
      (ev D₀ ^ td) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel
      ((MvPolynomial.le_totalDegree hm).trans (Nat.le_mul_of_pos_left _ (by decide))), pow_mul']
  rw [← hprod]
  linear_combination
    ev (Polynomial.C (h.coeff m)) * (∏ i, (((U i).map ev).eval a' / ev D₀) ^ m i) * hpow

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

private lemma exists_eval_nonneg_and_ne_zero_of_krullDimLE_one {σ : Type*} [Finite σ]
    (𝔭 : Ideal (MvPolynomial σ ℝ)) [𝔭.IsPrime] [Ring.KrullDimLE 1 (MvPolynomial σ ℝ ⧸ 𝔭)]
    {Q : Subsemiring (FractionRing (MvPolynomial σ ℝ ⧸ 𝔭))} (hQ : Q.IsOrdering)
    {G : Set (MvPolynomial σ ℝ)} (hG : G.Finite)
    (hGQ : ∀ g ∈ G, 𝔭.quotientToFractionRing g ∈ Q) {f : MvPolynomial σ ℝ} (hf : f ∉ 𝔭) :
    ∃ x : σ → ℝ, (∀ g ∈ G, 0 ≤ MvPolynomial.eval x g) ∧ MvPolynomial.eval x f ≠ 0 := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  let D := MvPolynomial σ ℝ ⧸ 𝔭
  let K := FractionRing D
  let ι : MvPolynomial σ ℝ →+* K := 𝔭.quotientToFractionRing
  have hιf : ι f ≠ 0 := fun h0 ↦ hf (Ideal.ker_quotientToFractionRing 𝔭 ▸ RingHom.mem_ker.mpr h0)
  have hS : Q.toAddSubmonoid.IsSemiordering := hQ.isSemiordering
  have hι_C : ∀ r : ℝ, ι (MvPolynomial.C r) = algebraMap ℝ K r := fun r ↦ by
    rw [← MvPolynomial.algebraMap_eq, Ideal.quotientToFractionRing_apply]
    exact (IsScalarTower.algebraMap_apply ℝ D K r).symm
  rcases AddSubmonoid.IsSemiordering.isAlgebraic_or_exists_finite_inj_polynomial D with
    halg | ⟨g₁, hg₁_inj, hg₁_fin⟩
  · -- Case 1: `K / ℝ` is algebraic; `algebraMap ℝ K` is surjective, giving `x : σ → ℝ` directly.
    have htop : hS.valuationSubring = ⊤ :=
      AddSubmonoid.IsSemiordering.valuationSubring_eq_top_of_isAlgebraic hS
    have hsurj : Function.Surjective (algebraMap ℝ K) := fun u ↦ by
      obtain ⟨c, hc⟩ :=
        AddSubmonoid.IsSemiordering.exists_real_valuation_sub_lt_one hS (htop ▸ trivial : u ∈ _)
      change hS.valuationSubring.valuation (u - algebraMap ℝ K c) < 1 at hc
      exact ⟨c, by_contra fun hne ↦
        hc.ne (AddSubmonoid.IsSemiordering.valuation_eq_one_of_eq_top hS htop
          (sub_ne_zero.mpr (Ne.symm hne)))⟩
    choose x hx using fun i : σ ↦ hsurj (ι (MvPolynomial.X i))
    have heval_eq : ∀ p : MvPolynomial σ ℝ, algebraMap ℝ K (MvPolynomial.eval x p) = ι p :=
      fun p ↦ RingHom.congr_fun (f := (algebraMap ℝ K).comp (MvPolynomial.eval x)) (g := ι)
        (MvPolynomial.ringHom_ext (fun r ↦ by simp [hι_C r]) (fun i ↦ by simp [hx i])) p
    refine ⟨x, fun g hg ↦ ?_, fun h0 ↦ hιf (by rw [← heval_eq f, h0, map_zero])⟩
    by_contra! hlt
    have hneg : -ι g ∈ Q := heval_eq g ▸ Subsemiring.mem_toAddSubmonoid.mp
      (map_neg (algebraMap ℝ K) _ ▸
        AddSubmonoid.IsSemiordering.algebraMap_real_mem_of_nonneg hS (neg_pos.mpr hlt).le)
    exact hlt.ne ((algebraMap ℝ K).injective (by
      rw [heval_eq g, hQ.isPreordering.isPointed.eq_zero_of_mem_of_neg_mem (hGQ g hg) hneg,
        map_zero]))
  · -- Case 2: `K` is finite over `F₁ = FractionRing ℝ[X]`.
    -- Step 1: Choose an integral primitive element `α` of `K / F₁` with monic `P ∈ (ℝ[X])[X]`.
    let _ : Algebra ℝ[X] D := g₁.toRingHom.toAlgebra
    have _ : IsScalarTower ℝ ℝ[X] D := IsScalarTower.of_algebraMap_eq fun r ↦ (g₁.commutes r).symm
    have _ : FaithfulSMul ℝ[X] D := (faithfulSMul_iff_algebraMap_injective ℝ[X] D).mpr hg₁_inj
    have _ : Module.Finite ℝ[X] D := hg₁_fin
    let F₁ := FractionRing ℝ[X]
    have _ : IsScalarTower ℝ ℝ[X] K := IsScalarTower.to₁₂₄ ℝ ℝ[X] D K
    have _ : FiniteDimensional F₁ K :=
      AddSubmonoid.IsSemiordering.finiteDimensional_fractionRing_of_finite
    have _ : CharZero F₁ := charZero_of_inj_zero fun n hn ↦ Nat.cast_eq_zero.mp <|
      ((IsFractionRing.injective ℝ[X] F₁).comp (algebraMap ℝ ℝ[X]).injective) (by simpa using hn)
    obtain ⟨α₀, hα₀⟩ := Field.exists_primitive_element F₁ K
    obtain ⟨c₀, hc₀_ne, P, hP_monic, hP_eval⟩ := ((IsFractionRing.isAlgebraic_iff ℝ[X] F₁ K).mpr
        (Algebra.IsAlgebraic.isAlgebraic α₀)).exists_integral_multiple
    let α : K := c₀ • α₀
    have hc₀_K : algebraMap ℝ[X] K c₀ ≠ 0 :=
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℝ[X] K)).mpr hc₀_ne
    have hα_top : F₁⟮α⟯ = ⊤ := by
      rw [eq_top_iff, ← hα₀, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      have hmem : algebraMap F₁ K (algebraMap ℝ[X] F₁ c₀)⁻¹ * (c₀ • α₀) ∈ F₁⟮α⟯ :=
        mul_mem (F₁⟮α⟯.algebraMap_mem _) (IntermediateField.mem_adjoin_simple_self F₁ α)
      rwa [map_inv₀, ← IsScalarTower.algebraMap_apply ℝ[X] F₁ K, Algebra.smul_def,
        inv_mul_cancel_left₀ hc₀_K] at hmem
    -- Step 2: Express every coordinate `ι (X i)` over a common denominator `D₀ ∈ ℝ[X]`.
    have hrepr : ∀ z : K, ∃ d : ℝ[X], d ≠ 0 ∧ ∃ N : (ℝ[X])[X],
        algebraMap ℝ[X] K d * z = Polynomial.aeval α N := fun z ↦ by
      have hz_mem : z ∈ F₁⟮α⟯.toSubalgebra := by rw [hα_top]; trivial
      rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic α), Algebra.adjoin_singleton_eq_range_aeval] at hz_mem
      obtain ⟨qz, hqz⟩ := hz_mem
      change Polynomial.aeval α qz = z at hqz
      subst hqz
      obtain ⟨d, hdM, hdq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℝ[X]) qz
      let N := IsLocalization.integerNormalization (nonZeroDivisors ℝ[X]) qz
      exact ⟨d, nonZeroDivisors.ne_zero hdM, N, by
        rw [← Polynomial.aeval_map_algebraMap F₁ α N, hdq, ← IsScalarTower.algebraMap_smul F₁ d qz,
          map_smul, IsScalarTower.algebraMap_smul, Algebra.smul_def]⟩
    choose d hd0 N hN using fun i : σ ↦ hrepr (ι (MvPolynomial.X i))
    let D₀ : ℝ[X] := ∏ i : σ, d i
    let U : σ → (ℝ[X])[X] := fun i ↦ Polynomial.C (∏ j ∈ Finset.univ.erase i, d j) * N i
    have hU : ∀ i : σ, algebraMap ℝ[X] K D₀ * ι (MvPolynomial.X i) = Polynomial.aeval α (U i) :=
      fun i ↦ by
        rw [show U i = Polynomial.C (∏ j ∈ Finset.univ.erase i, d j) * N i from rfl,
          map_mul, Polynomial.aeval_C, ← hN i, ← mul_assoc, ← map_mul,
          Finset.prod_erase_mul Finset.univ d (Finset.mem_univ i)]
    -- Step 3: Embed `(K, Q)` into its real closure `S` and reflect signs to `(t₀, a₀) ∈ ℝ²`.
    let _ := LinearOrder.ofAddSubmonoid hQ.isPreordering.isPointed hQ.isSpanning
    have _ : IsOrderedRing K := IsOrderedRing.ofSubsemiring hQ.isPreordering.isPointed
    obtain ⟨S, fieldS, orderS, _, _, φ, hφ_mono, -⟩ := TauCeti.RealClosure.exists_realClosure K
    let _ : Field S := fieldS
    let _ : LinearOrder S := orderS
    let ψ : MvPolynomial σ ℝ →+* S := φ.comp ι
    let ρ : ℝ →+* S := φ.comp (algebraMap ℝ K)
    let ev₁ : ℝ[X] →+* S := Polynomial.eval₂RingHom ρ (φ (algebraMap ℝ[X] K Polynomial.X))
    have hev₁_eq : ev₁ = φ.comp (algebraMap ℝ[X] K) := Polynomial.ringHom_ext (fun r ↦ by
        change Polynomial.eval₂ ρ _ (Polynomial.C r) = φ (algebraMap ℝ[X] K (algebraMap ℝ ℝ[X] r))
        rw [Polynomial.eval₂_C, ← IsScalarTower.algebraMap_apply ℝ ℝ[X] K]; rfl) (by simp [ev₁])
    have hev_a : ∀ p : (ℝ[X])[X], (p.map ev₁).eval (φ α) = φ (Polynomial.aeval α p) := fun p ↦ by
      rw [Polynomial.eval_map, hev₁_eq, Polynomial.aeval_def, ← Polynomial.hom_eval₂]
    have hD₀_φ : φ (algebraMap ℝ[X] K D₀) ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℝ[X] K)).mpr
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd0 i))
    have hD₀_t : (D₀.map ρ).eval (φ (algebraMap ℝ[X] K Polynomial.X)) ≠ 0 := by
      rw [Polynomial.eval_map]
      change ev₁ D₀ ≠ 0
      rwa [hev₁_eq, RingHom.comp_apply]
    let polyOf : Option hG.toFinset → MvPolynomial σ ℝ | none => f | some g => g.1
    obtain ⟨t₀, a₀, hD₀_t₀, -, hsigns⟩ := exists_real_of_monic_root_sign ρ hP_monic
      (fun j ↦ scaledCurvePoly D₀ U (polyOf j)) hD₀_t
      (by rw [hev_a, Polynomial.aeval_def, hP_eval, map_zero])
    -- Step 4: Evaluate at `x i = U i (t₀, a₀) / D₀(t₀)` and read off the preserved signs.
    let ev₀ : ℝ[X] →+* ℝ := Polynomial.evalRingHom t₀
    let x : σ → ℝ := fun i ↦ ((U i).map ev₀).eval a₀ / ev₀ D₀
    have hx_S :
        (fun i : σ ↦ ((U i).map ev₁).eval (φ α) / ev₁ D₀) = fun i ↦ ψ (MvPolynomial.X i) := by
      ext i
      rw [hev_a (U i), ← hU i, hev₁_eq, RingHom.comp_apply, map_mul,
        mul_div_cancel_left₀ _ hD₀_φ]
      rfl
    have heval₂_S : ∀ h : MvPolynomial σ ℝ, MvPolynomial.eval₂ (ev₁.comp Polynomial.C)
        (fun i ↦ ((U i).map ev₁).eval (φ α) / ev₁ D₀) h = ψ h := fun h ↦ by
      rw [hx_S]
      exact RingHom.congr_fun
        (f := MvPolynomial.eval₂Hom (ev₁.comp Polynomial.C) (fun i ↦ ψ (MvPolynomial.X i)))
        (g := ψ) (MvPolynomial.ringHom_ext (fun r ↦ by
          simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, RingHom.comp_apply,
            hev₁_eq, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℝ ℝ[X] K,
            ψ, hι_C]) (fun i ↦ by simp)) h
    have hsign_eq : ∀ j : Option hG.toFinset,
        SignType.sign (MvPolynomial.eval x (polyOf j)) = SignType.sign (ψ (polyOf j)) := fun j ↦ by
      have hsj := hsigns j
      have hev₀_D₀ : ev₀ D₀ ≠ 0 := hD₀_t₀
      have hev₁_D₀ : ev₁ D₀ ≠ 0 := by simpa [ev₁, Polynomial.eval_map] using hD₀_t
      rw [eval_scaledCurvePoly D₀ U ev₀ a₀ hev₀_D₀, eval_scaledCurvePoly D₀ U ev₁ (φ α) hev₁_D₀,
        heval₂_S, sign_mul, sign_pos (sq_pos_of_ne_zero (pow_ne_zero _ hev₀_D₀)), one_mul,
        sign_mul, sign_pos (sq_pos_of_ne_zero (pow_ne_zero _ hev₁_D₀)), one_mul,
        show ev₀.comp Polynomial.C = RingHom.id ℝ from RingHom.ext fun _ ↦ by simp [ev₀],
        MvPolynomial.eval₂_id] at hsj
      exact hsj
    refine ⟨x, fun g hg ↦ ?_, ?_⟩
    · have hnonneg_S : (0 : S) ≤ ψ g := by
        simpa [ψ] using hφ_mono.monotone (show (0 : K) ≤ ι g by
          change ι g - 0 ∈ Q; rw [sub_zero]; exact hGQ g hg)
      have hs_g := hsign_eq (some ⟨g, hG.mem_toFinset.mpr hg⟩)
      dsimp [polyOf] at hs_g
      by_contra! hlt
      rw [sign_neg hlt] at hs_g
      exact not_lt_of_ge hnonneg_S (sign_eq_neg_one_iff.mp hs_g.symm)
    · have hs_f := hsign_eq none
      dsimp [polyOf] at hs_f
      exact sign_ne_zero.mp
        (hs_f.symm ▸ sign_ne_zero.mpr ((map_ne_zero_iff φ φ.injective).mpr hιf))

end CurveSpecialization

/-! ### Marshall's quadratic-module Real Nullstellensatz over `MvPolynomial σ ℝ` -/

section MvPolynomialNullstellensatz

private lemma eval_nonneg_quadraticModuleClosure_iff {σ : Type*} {G : Set (MvPolynomial σ ℝ)}
    {x : σ → ℝ} :
    (∀ g ∈ _root_.AddSubmonoid.quadraticModuleClosure G, 0 ≤ MvPolynomial.eval x g) ↔
      ∀ g ∈ G, 0 ≤ MvPolynomial.eval x g := by
  refine ⟨fun h g hg ↦ h g (_root_.AddSubmonoid.subset_quadraticModuleClosure G hg), fun h ↦ ?_⟩
  let M_x : AddSubmonoid (MvPolynomial σ ℝ) :=
    { carrier := {p | 0 ≤ MvPolynomial.eval x p}
      zero_mem' := by simp
      add_mem' := fun {p q} hp hq ↦ by
        change 0 ≤ MvPolynomial.eval x (p + q)
        rw [map_add]
        exact add_nonneg hp hq }
  have hQM : M_x.IsQuadraticModule := _root_.AddSubmonoid.isQuadraticModule_iff.mpr
    ⟨by simp [M_x], fun a p hp ↦ by
      change 0 ≤ MvPolynomial.eval x (a ^ 2 * p)
      rw [map_mul, map_pow]
      exact mul_nonneg (sq_nonneg _) hp⟩
  exact (_root_.AddSubmonoid.quadraticModuleClosure_le_iff hQM).mpr h

/-- **Marshall's Quadratic-Module Real Nullstellensatz in Krull Dimension `≤ 1`** (generator
closure form): if `hG : G.Finite` and the support quotient of `quadraticModuleClosure G` has Krull
dimension `≤ 1`, then `f` vanishes wherever `quadraticModuleClosure G` is nonnegative on `σ → ℝ`
iff `f ^ (2 * k) + m = 0` for some `k : ℕ` and `m ∈ quadraticModuleClosure G`. -/
theorem MvPolynomial.forall_eval_eq_zero_of_quadraticModuleClosure_iff_of_krullDimLE_one
    {σ : Type*} [Finite σ] {G : Set (MvPolynomial σ ℝ)} (hG : G.Finite)
    (h2 : IsUnit (2 : MvPolynomial σ ℝ)) [Ring.KrullDimLE 1 (MvPolynomial σ ℝ ⧸
        (_root_.AddSubmonoid.isQuadraticModule_quadraticModuleClosure G).supportIdeal h2)]
    (f : MvPolynomial σ ℝ) :
    (∀ x : σ → ℝ,
        (∀ g ∈ _root_.AddSubmonoid.quadraticModuleClosure G, 0 ≤ MvPolynomial.eval x g) →
        MvPolynomial.eval x f = 0) ↔
      ∃ (k : ℕ) (m : MvPolynomial σ ℝ),
        m ∈ _root_.AddSubmonoid.quadraticModuleClosure G ∧ f ^ (2 * k) + m = 0 := by
  have hM := _root_.AddSubmonoid.isQuadraticModule_quadraticModuleClosure G
  refine ⟨fun heval ↦ ?_, fun ⟨k, m, hm, heq⟩ x hxM ↦ ?_⟩
  · rw [← mem_radical_supportIdeal_iff_exists_neg_even_pow hM h2 f, ← Ideal.sInf_minimalPrimes,
      Ideal.mem_sInf]
    intro 𝔭 h𝔭
    by_contra hf_notMem
    obtain ⟨_, _, Q, hQ, hMQ⟩ :=
      exists_isOrdering_fractionRing_quotient_of_mem_minimalPrimes hM h2 h𝔭
    obtain ⟨x, hxG, hxf⟩ := exists_eval_nonneg_and_ne_zero_of_krullDimLE_one 𝔭 hQ hG
      (fun g hg ↦ hMQ g (_root_.AddSubmonoid.subset_quadraticModuleClosure G hg)) hf_notMem
    exact hxf (heval x (eval_nonneg_quadraticModuleClosure_iff.mpr hxG))
  · have hsum_zero : (MvPolynomial.eval x f ^ k) ^ 2 + MvPolynomial.eval x m = 0 := by
      simpa [pow_mul'] using congrArg (MvPolynomial.eval x) heq
    exact eq_zero_of_pow_eq_zero (eq_zero_of_pow_eq_zero
      (le_antisymm (by linarith [hxM m hm]) (sq_nonneg (MvPolynomial.eval x f ^ k))))

/-- **Marshall's Quadratic-Module Real Nullstellensatz in Krull Dimension `≤ 1`**. -/
theorem MvPolynomial.forall_eval_eq_zero_iff_exists_mem_of_fg_krullDimLE_one
    {σ : Type*} [Finite σ] {M : AddSubmonoid (MvPolynomial σ ℝ)} (hM : M.IsQuadraticModule)
    (hfg : ∃ G : Set (MvPolynomial σ ℝ),
      G.Finite ∧ _root_.AddSubmonoid.quadraticModuleClosure G = M)
    (h2 : IsUnit (2 : MvPolynomial σ ℝ))
    [Ring.KrullDimLE 1 (MvPolynomial σ ℝ ⧸ hM.supportIdeal h2)] (f : MvPolynomial σ ℝ) :
    (∀ x : σ → ℝ, (∀ g ∈ M, 0 ≤ MvPolynomial.eval x g) → MvPolynomial.eval x f = 0) ↔
      ∃ (k : ℕ) (m : MvPolynomial σ ℝ), m ∈ M ∧ f ^ (2 * k) + m = 0 := by
  obtain ⟨G, hG, rfl⟩ := hfg
  exact MvPolynomial.forall_eval_eq_zero_of_quadraticModuleClosure_iff_of_krullDimLE_one hG h2 f

/-- Sharpness counterexample: a non-finitely-generated quadratic module on `MvPolynomial (Fin 1) ℝ`
with Krull-dimension-`1` support quotient failing the point-evaluation Nullstellensatz. -/
theorem MvPolynomial.exists_isQuadraticModule_krullDimLE_one_not_eval_nullstellensatz :
    ∃ (M : AddSubmonoid (MvPolynomial (Fin 1) ℝ)) (hM : M.IsQuadraticModule)
      (h2 : IsUnit (2 : MvPolynomial (Fin 1) ℝ)),
      Ring.KrullDimLE 1 (MvPolynomial (Fin 1) ℝ ⧸ hM.supportIdeal h2) ∧
        (∀ x : Fin 1 → ℝ, (∀ g ∈ M, 0 ≤ MvPolynomial.eval x g) →
          MvPolynomial.eval x (1 : MvPolynomial (Fin 1) ℝ) = 0) ∧
        ¬ ∃ (k : ℕ) (m : MvPolynomial (Fin 1) ℝ),
            m ∈ M ∧ (1 : MvPolynomial (Fin 1) ℝ) ^ (2 * k) + m = 0 := by
  let M : AddSubmonoid (MvPolynomial (Fin 1) ℝ) :=
    { carrier := {q | ∃ N : ℕ, ∀ t : ℝ, (N : ℝ) ≤ t → 0 ≤ MvPolynomial.eval (fun _ ↦ t) q}
      zero_mem' := ⟨0, fun _ _ ↦ by simp⟩
      add_mem' := fun ⟨N₁, h₁⟩ ⟨N₂, h₂⟩ ↦ ⟨max N₁ N₂, fun t ht ↦ by
        rw [map_add]
        exact add_nonneg (h₁ t ((Nat.cast_le.mpr (le_max_left _ _)).trans ht))
          (h₂ t ((Nat.cast_le.mpr (le_max_right _ _)).trans ht))⟩ }
  have hM : M.IsQuadraticModule := _root_.AddSubmonoid.isQuadraticModule_iff.mpr
    ⟨⟨0, fun _ _ ↦ by simp⟩, fun a p ⟨N, hN⟩ ↦ ⟨N, fun t ht ↦ by
      change 0 ≤ MvPolynomial.eval (fun _ ↦ t) (a ^ 2 * p)
      rw [map_mul, map_pow]
      exact mul_nonneg (sq_nonneg _) (hN t ht)⟩⟩
  have h2 : IsUnit (2 : MvPolynomial (Fin 1) ℝ) :=
    (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : ℝ) ≠ 0)).map MvPolynomial.C
  have hKrull : Ring.KrullDimLE 1 (MvPolynomial (Fin 1) ℝ ⧸ hM.supportIdeal h2) :=
    Ring.krullDimLE_iff.mpr ((ringKrullDim_le_of_surjective _ Ideal.Quotient.mk_surjective).trans
      (by rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
            ringKrullDim_eq_zero_of_field ℝ, zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]))
  refine ⟨M, hM, h2, hKrull, fun x hx ↦ ?_, ?_⟩
  · have hge := hx (MvPolynomial.X 0 - MvPolynomial.C ((⌈|x 0|⌉₊ + 1 : ℕ) : ℝ))
      ⟨⌈|x 0|⌉₊ + 1, fun t ht ↦ by
        simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_nonneg]
        exact ht⟩
    simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, Nat.cast_add, Nat.cast_one] at hge
    linarith [le_abs_self (x 0), Nat.le_ceil |x 0|]
  · rintro ⟨k, m, ⟨N, hN⟩, heq⟩
    rw [one_pow] at heq
    have hge := hN (N : ℝ) le_rfl
    rw [eq_neg_of_add_eq_zero_right heq, map_neg, map_one] at hge
    linarith

end MvPolynomialNullstellensatz

end PaperLib
