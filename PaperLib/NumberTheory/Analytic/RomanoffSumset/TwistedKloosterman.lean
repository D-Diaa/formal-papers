module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import PaperLib.NumberTheory.Analytic.RomanoffSumset.GaussSum

import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Twisted Kloosterman Sums and Elementary Weil-Type Bounds

This file defines twisted Kloosterman sums modulo `q` and establishes elementary `O(q^(3/4))`
bounds at primes (via the fourth-moment / Stepanov-style method) and at prime powers `p ^ s` with
`s ≥ 2` (via Hensel lifting / stationary phase), together with a prime-power reduction identity
for common factors of the two linear parameters.

## Main definitions

* `PaperLib.NumberTheory.RomanoffSumset.twistedKloosterman`: twisted Kloosterman sum
  `∑ a ∈ (ZMod q)ˣ, χ a * e_q(A * a + B * a⁻¹)`.

## Main results

* `PaperLib.NumberTheory.RomanoffSumset.norm_twistedKloosterman_le_card`:
  trivial cardinality bound `‖twistedKloosterman q χ A B‖ ≤ q`.
* `PaperLib.NumberTheory.RomanoffSumset.norm_twistedKloosterman_prime_le`:
  elementary fourth-moment bound `‖twistedKloosterman p χ A B‖ ≤ 2 * p ^ (3 / 4)` for prime `p`.
* `PaperLib.NumberTheory.RomanoffSumset.norm_twistedKloosterman_prime_pow_coprime_le`:
  stationary-phase bound `‖twistedKloosterman (p ^ s) χ A B‖ ≤ 4 * (p ^ s) ^ (3 / 4)` for `s ≥ 2`.
* `PaperLib.NumberTheory.RomanoffSumset.twistedKloosterman_prime_pow_factor`:
  factoring out a common prime-power divisor `p ^ t` from `A` and `B`.

## References

* K. Gong, *The Romanoff-type representation of integers*, Section 2 (Lemma 2.5).
-/

public section

namespace PaperLib.NumberTheory.RomanoffSumset

private noncomputable def eMod (q : ℕ) (x : ZMod q) : ℂ :=
  addCharZMod q (ZMod.val x : ℤ)

private theorem eMod_intCast {q : ℕ} [NeZero q] (a : ℤ) :
    eMod q (a : ZMod q) = addCharZMod q a := by
  dsimp only [eMod]
  refine addCharZMod_eq_of_dvd_sub ?_
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_natCast, ZMod.natCast_zmod_val]

private theorem eMod_add {q : ℕ} [NeZero q] (x y : ZMod q) :
    eMod q (x + y) = eMod q x * eMod q y := by
  have hx : ((ZMod.val x : ℤ) : ZMod q) = x := by simp
  have hy : ((ZMod.val y : ℤ) : ZMod q) = y := by simp
  rw [← hx, ← hy, ← Int.cast_add, eMod_intCast, eMod_intCast, eMod_intCast, addCharZMod_add]

private theorem eMod_neg {q : ℕ} [NeZero q] (x : ZMod q) :
    eMod q (-x) = star (eMod q x) := by
  have hx : ((ZMod.val x : ℤ) : ZMod q) = x := by simp
  rw [← hx, ← Int.cast_neg, eMod_intCast, eMod_intCast, addCharZMod_neg, Complex.star_def,
    ← Complex.inv_eq_conj (norm_addCharZMod q (ZMod.val x : ℤ))]

private theorem sum_range_eq_sum_zmod {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    ∑ r ∈ Finset.range q, f (r : ZMod q) = ∑ x : ZMod q, f x := by
  refine Finset.sum_bij (fun r _ ↦ (r : ZMod q)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
  · intro a ha b hb h
    rw [Finset.mem_range] at ha hb
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
  · intro x _
    exact ⟨ZMod.val x, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩

private theorem sum_eMod_mul {q : ℕ} [NeZero q] (k : ZMod q) :
    ∑ x : ZMod q, eMod q (k * x) = if k = 0 then (q : ℂ) else 0 := by
  rw [← sum_range_eq_sum_zmod]
  have h1 : ∀ r : ℕ, eMod q (k * (r : ZMod q)) = addCharZMod q ((ZMod.val k : ℤ) * (r : ℤ)) :=
    fun r ↦ by rw [← eMod_intCast]; congr 1; simp
  simp_rw [h1]; rw [sum_addCharZMod_range (Nat.pos_of_ne_zero (NeZero.ne q))]
  have hiff : (q : ℤ) ∣ (ZMod.val k : ℤ) ↔ k = 0 := by
    rw [Int.natCast_dvd_natCast, ← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]
  simp only [hiff]

private theorem sum_coprime_zmod {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q), f (r : ZMod q) =
      ∑ a : (ZMod q)ˣ, f (a : ZMod q) := by
  refine Finset.sum_bij
    (fun r hr ↦ ZMod.unitOfCoprime r (Finset.mem_filter.mp hr).2)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ by simp)
  · intro a ha b hb h
    have hv := congrArg (fun u : (ZMod q)ˣ ↦ ZMod.val (u : ZMod q)) h
    simp only [ZMod.coe_unitOfCoprime] at hv
    rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha).1),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)] at hv
  · intro a _
    have hcop : Nat.Coprime (ZMod.val (a : ZMod q)) q :=
      (ZMod.isUnit_iff_coprime (ZMod.val (a : ZMod q)) q).mp (by
        rw [ZMod.natCast_zmod_val]; exact a.isUnit)
    refine ⟨ZMod.val (a : ZMod q),
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), hcop⟩, ?_⟩
    exact Units.ext (by simp)

private theorem sum_range_mul {a b : ℕ} (ha : 0 < a) (f : ℕ → ℂ) :
    ∑ x ∈ Finset.range (a * b), f x =
      ∑ r ∈ Finset.range a, ∑ k ∈ Finset.range b, f (r + a * k) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ ↦ ⟨x % a, x / a⟩) ?_ ?_ ?_ (fun x _ ↦ by
    congr 1; rw [add_comm, Nat.div_add_mod])
  · intro x hx
    exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x ha),
      Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul ha).mpr
        (by rw [mul_comm]; exact Finset.mem_range.mp hx))⟩
  · intro x _ y _ h
    have h1 : x % a = y % a := congrArg Sigma.fst h
    have h2 : x / a = y / a := by
      have := eq_of_heq (Sigma.ext_iff.mp h).2; exact this
    have hx := Nat.div_add_mod x a; have hy := Nat.div_add_mod y a
    rw [h1, h2] at hx; linarith
  · intro ⟨r, k⟩ h
    rcases Finset.mem_sigma.mp h with ⟨hr, hk⟩
    rw [Finset.mem_range] at hr hk
    refine ⟨r + a * k, Finset.mem_range.mpr (by nlinarith), ?_⟩
    refine Sigma.ext ?_ (heq_of_eq ?_)
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    · rw [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt hr, zero_add]

/-- Twisted Kloosterman sum modulo `q` with character weight `χ` and integer parameters `A, B`. -/
noncomputable def twistedKloosterman (q : ℕ) [NeZero q] (χ : (ZMod q)ˣ → ℂ)
    (A B : ℤ) : ℂ :=
  ∑ a : (ZMod q)ˣ,
    χ a * addCharZMod q
      (A * (ZMod.val (a : ZMod q) : ℤ) + B * (ZMod.val ((a⁻¹ : (ZMod q)ˣ) : ZMod q) : ℤ))

/-- Definitional equality for `twistedKloosterman`. -/
theorem twistedKloosterman_def (q : ℕ) [NeZero q] (χ : (ZMod q)ˣ → ℂ) (A B : ℤ) :
    twistedKloosterman q χ A B =
      ∑ a : (ZMod q)ˣ,
        χ a * addCharZMod q
          (A * (ZMod.val (a : ZMod q) : ℤ) + B * (ZMod.val ((a⁻¹ : (ZMod q)ˣ) : ZMod q) : ℤ)) := by
  rfl

private theorem twistedKloosterman_eq_eMod {q : ℕ} [NeZero q] (χ : (ZMod q)ˣ → ℂ) (A B : ℤ) :
    twistedKloosterman q χ A B =
      ∑ a : (ZMod q)ˣ,
        χ a * eMod q ((A : ZMod q) * (a : ZMod q) +
          (B : ZMod q) * ((a⁻¹ : (ZMod q)ˣ) : ZMod q)) := by
  rw [twistedKloosterman]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1; rw [← eMod_intCast]; congr 1
  push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

/-- Trivial cardinality bound `‖twistedKloosterman q χ A B‖ ≤ q` when `‖χ a‖ ≤ 1`. -/
theorem norm_twistedKloosterman_le_card {q : ℕ} [NeZero q] (χ : (ZMod q)ˣ → ℂ)
    (hχ : ∀ a, ‖χ a‖ ≤ 1) (A B : ℤ) :
    ‖twistedKloosterman q χ A B‖ ≤ (q : ℝ) := by
  rw [twistedKloosterman_eq_eMod]
  calc ‖∑ a : (ZMod q)ˣ,
          χ a * eMod q ((A : ZMod q) * (a : ZMod q) +
            (B : ZMod q) * ((a⁻¹ : (ZMod q)ˣ) : ZMod q))‖
      ≤ ∑ a : (ZMod q)ˣ,
          ‖χ a * eMod q ((A : ZMod q) * (a : ZMod q) +
            (B : ZMod q) * ((a⁻¹ : (ZMod q)ˣ) : ZMod q))‖ := norm_sum_le _ _
    _ ≤ ∑ _a : (ZMod q)ˣ, (1 : ℝ) := Finset.sum_le_sum fun a _ ↦ by
        rw [norm_mul, eMod, norm_addCharZMod, mul_one]; exact hχ a
    _ = (Fintype.card (ZMod q)ˣ : ℝ) := by simp
    _ ≤ (q : ℝ) := by
        rw [ZMod.card_units_eq_totient]; exact_mod_cast Nat.totient_le q

/-- Elementary fourth-moment bound `‖twistedKloosterman p χ A B‖ ≤ 2 * p ^ (3 / 4)` for prime `p`
and a multiplicative quadratic weight `χ` with square-root Gauss sum bound. -/
theorem norm_twistedKloosterman_prime_le {p : ℕ} [Fact p.Prime]
    (χ : (ZMod p)ˣ → ℂ) (hχ_mul : ∀ x y, χ (x * y) = χ x * χ y)
    (hχ_norm : ∀ x, ‖χ x‖ = 1) (hχ_inv : ∀ x, χ x⁻¹ = χ x)
    (hχ_sum : ∀ c : (ZMod p)ˣ,
      ‖∑ a : (ZMod p)ˣ,
        χ a * addCharZMod p ((ZMod.val (c : ZMod p) : ℤ) * (ZMod.val (a : ZMod p) : ℤ))‖ ≤
        Real.sqrt (p : ℝ))
    {A B : ℤ} (hAB : ¬ ((p : ℤ) ∣ A ∧ (p : ℤ) ∣ B)) :
    ‖twistedKloosterman p χ A B‖ ≤ 2 * (p : ℝ) ^ ((3 : ℝ) / 4) := by
  have hp : p.Prime := Fact.out
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hχ_sum' : ∀ c : (ZMod p)ˣ,
      ‖∑ a : (ZMod p)ˣ, χ a * eMod p ((c : ZMod p) * (a : ZMod p))‖ ≤ Real.sqrt (p : ℝ) := by
    intro c
    have heq : ∑ a : (ZMod p)ˣ, χ a * eMod p ((c : ZMod p) * (a : ZMod p)) =
        ∑ a : (ZMod p)ˣ,
          χ a * addCharZMod p ((ZMod.val (c : ZMod p) : ℤ) * (ZMod.val (a : ZMod p) : ℤ)) :=
      Finset.sum_congr rfl fun a _ ↦ by
        congr 1; rw [← eMod_intCast]; congr 1; push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [heq]; exact hχ_sum c
  have hsqrt_le : Real.sqrt (p : ℝ) ≤ 2 * (p : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow]
    calc (p : ℝ) ^ ((1 : ℝ) / 2) ≤ (p : ℝ) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow_of_exponent_le hpR (by norm_num)
      _ ≤ 2 * (p : ℝ) ^ ((3 : ℝ) / 4) := by
          linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ p) ((3 : ℝ) / 4)]
  by_cases hB : (p : ℤ) ∣ B
  · have hA0 : (A : ZMod p) ≠ 0 := fun h ↦
      hAB ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd A p).mp h, hB⟩
    have hB0 : (B : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd B p).mpr hB
    have hEq : twistedKloosterman p χ A B =
        ∑ a : (ZMod p)ˣ,
          χ a * eMod p (((Units.mk0 (A : ZMod p) hA0 : (ZMod p)ˣ) : ZMod p) * a) := by
      rw [twistedKloosterman_eq_eMod]
      simp only [hB0, zero_mul, add_zero, Units.val_mk0]
    rw [hEq]; exact (hχ_sum' _).trans hsqrt_le
  · by_cases hA : (p : ℤ) ∣ A
    · have hA0 : (A : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd A p).mpr hA
      have hB0 : (B : ZMod p) ≠ 0 := fun h ↦ hB ((ZMod.intCast_zmod_eq_zero_iff_dvd B p).mp h)
      have hEq : twistedKloosterman p χ A B =
          ∑ a : (ZMod p)ˣ,
            χ a * eMod p (((Units.mk0 (B : ZMod p) hB0 : (ZMod p)ˣ) : ZMod p) * a) := by
        rw [twistedKloosterman_eq_eMod, ← Equiv.sum_comp (Equiv.inv (ZMod p)ˣ)]
        refine Finset.sum_congr rfl fun a _ ↦ by
          simp only [Equiv.inv_apply, hA0, zero_mul, zero_add, inv_inv, hχ_inv, Units.val_mk0]
      rw [hEq]; exact (hχ_sum' _).trans hsqrt_le
    · rw [twistedKloosterman_eq_eMod]
      let v (a : (ZMod p)ˣ) : ZMod p := (a : ZMod p)
      let iv (a : (ZMod p)ˣ) : ZMod p := ((a⁻¹ : (ZMod p)ˣ) : ZMod p)
      let K (X Y : ZMod p) : ℂ := ∑ a : (ZMod p)ˣ, χ a * eMod p (X * v a + Y * iv a)
      have hA0 : (A : ZMod p) ≠ 0 := fun h ↦ hA ((ZMod.intCast_zmod_eq_zero_iff_dvd A p).mp h)
      have hB0 : (B : ZMod p) ≠ 0 := fun h ↦ hB ((ZMod.intCast_zmod_eq_zero_iff_dvd B p).mp h)
      let uA : (ZMod p)ˣ := Units.mk0 (A : ZMod p) hA0
      let uB : (ZMod p)ˣ := Units.mk0 (B : ZMod p) hB0
      have hK_scale : ∀ c : (ZMod p)ˣ,
          ‖K (v (c * uA)) (v (c⁻¹ * uB))‖ = ‖K (A : ZMod p) (B : ZMod p)‖ := fun c ↦ by
        have hEq : K (v (c * uA)) (v (c⁻¹ * uB)) = χ c⁻¹ * K (A : ZMod p) (B : ZMod p) := by
          simp only [K, Finset.mul_sum]; rw [← Equiv.sum_comp (Equiv.mulLeft c⁻¹)]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp only [Equiv.coe_mulLeft, hχ_mul, mul_assoc]; congr 2
          simp only [v, iv, Units.val_mul, mul_inv_rev, inv_inv, uA, uB, Units.val_mk0]
          congr 1
          have hc1 : (c : ZMod p) * ((c⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := Units.mul_inv c
          calc (c : ZMod p) * (A : ZMod p) * (((c⁻¹ : (ZMod p)ˣ) : ZMod p) * (a : ZMod p)) +
                ((c⁻¹ : (ZMod p)ˣ) : ZMod p) * (B : ZMod p) *
                  (((a⁻¹ : (ZMod p)ˣ) : ZMod p) * (c : ZMod p))
              = ((c : ZMod p) * ((c⁻¹ : (ZMod p)ˣ) : ZMod p)) *
                  ((A : ZMod p) * a + (B : ZMod p) * ((a⁻¹ : (ZMod p)ˣ) : ZMod p)) := by ring
            _ = _ := by rw [hc1, one_mul]
        rw [hEq, norm_mul, hχ_norm, one_mul]
      have hcard_u : Fintype.card (ZMod p)ˣ = p - 1 := by
        rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
      have hinj : Function.Injective (fun c : (ZMod p)ˣ ↦ (v (c * uA), v (c⁻¹ * uB))) :=
        fun _ _ h ↦ mul_right_cancel (Units.ext (congrArg Prod.fst h))
      have hlow : (Fintype.card (ZMod p)ˣ : ℝ) * ‖K (A : ZMod p) (B : ZMod p)‖ ^ 4 ≤
          ∑ X : ZMod p, ∑ Y : ZMod p, ‖K X Y‖ ^ 4 := by
        rw [← Fintype.sum_prod_type']
        calc (Fintype.card (ZMod p)ˣ : ℝ) * ‖K (A : ZMod p) (B : ZMod p)‖ ^ 4
            = ∑ c : (ZMod p)ˣ, ‖K (v (c * uA)) (v (c⁻¹ * uB))‖ ^ 4 := by
              simp_rw [hK_scale, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = ∑ xy ∈ Finset.univ.image (fun c : (ZMod p)ˣ ↦ (v (c * uA), v (c⁻¹ * uB))),
                ‖K xy.1 xy.2‖ ^ 4 :=
              (Finset.sum_image (f := fun xy : ZMod p × ZMod p ↦ ‖K xy.1 xy.2‖ ^ 4)
                (fun _ _ _ _ h ↦ hinj h)).symm
          _ ≤ ∑ xy : ZMod p × ZMod p, ‖K xy.1 xy.2‖ ^ 4 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun _ _ _ ↦ by positivity)
      let d1 (q : (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ) : ZMod p :=
        v q.1 + v q.2.1 - v q.2.2.1 - v q.2.2.2
      let d2 (q : (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ) : ZMod p :=
        iv q.1 + iv q.2.1 - iv q.2.2.1 - iv q.2.2.2
      let S := (Finset.univ : Finset ((ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ)).filter
        (fun q ↦ d1 q = 0 ∧ d2 q = 0)
      have hmom : ∑ X : ZMod p, ∑ Y : ZMod p, ‖K X Y‖ ^ 4 ≤ (S.card : ℝ) * (p : ℝ) ^ 2 := by
        have hC : ∑ X : ZMod p, ∑ Y : ZMod p, ((‖K X Y‖ ^ 4 : ℝ) : ℂ) =
            ∑ q : (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ,
              χ q.1 * χ q.2.1 * star (χ q.2.2.1) * star (χ q.2.2.2) *
              (if d1 q = 0 then (p : ℂ) else 0) * (if d2 q = 0 then (p : ℂ) else 0) := by
          have hnorm4 : ∀ z : ℂ, ((‖z‖ ^ 4 : ℝ) : ℂ) = (z * z) * (star z * star z) := fun z ↦ by
            have h2 : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
              rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            calc ((‖z‖ ^ 4 : ℝ) : ℂ) = ((‖z‖ ^ 2 : ℝ) : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by
                  push_cast; ring
              _ = (z * star z) * (z * star z) := by rw [h2]
              _ = _ := by ring
          have hexp : ∀ X Y : ZMod p, ((‖K X Y‖ ^ 4 : ℝ) : ℂ) =
              ∑ q : (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ,
                (χ q.1 * χ q.2.1 * star (χ q.2.2.1) * star (χ q.2.2.2)) *
                eMod p (d1 q * X) * eMod p (d2 q * Y) := fun X Y ↦ by
            have hK2 : K X Y * K X Y = ∑ a₁ : (ZMod p)ˣ, ∑ a₂ : (ZMod p)ˣ,
                (χ a₁ * eMod p (X * v a₁ + Y * iv a₁)) *
                (χ a₂ * eMod p (X * v a₂ + Y * iv a₂)) := by
              simp only [K]; rw [Finset.sum_mul_sum]
            have hKs2 : star (K X Y) * star (K X Y) = ∑ a₃ : (ZMod p)ˣ, ∑ a₄ : (ZMod p)ˣ,
                (star (χ a₃) * eMod p (-(X * v a₃ + Y * iv a₃))) *
                (star (χ a₄) * eMod p (-(X * v a₄ + Y * iv a₄))) := by
              simp only [K, star_sum, star_mul, ← eMod_neg]; rw [Finset.sum_mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [hnorm4, hK2, hKs2]
            simp only [Fintype.sum_prod_type]
            simp_rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦
              Finset.sum_congr rfl fun a₃ _ ↦ Finset.sum_congr rfl fun a₄ _ ↦ ?_
            have he : eMod p (X * v a₁ + Y * iv a₁) * eMod p (X * v a₂ + Y * iv a₂) *
                eMod p (-(X * v a₃ + Y * iv a₃)) * eMod p (-(X * v a₄ + Y * iv a₄)) =
                eMod p (d1 (a₁, a₂, a₃, a₄) * X) * eMod p (d2 (a₁, a₂, a₃, a₄) * Y) := by
              simp only [← eMod_add, d1, d2]; congr 1; ring
            calc _ = (χ a₁ * χ a₂ * star (χ a₃) * star (χ a₄)) *
                  (eMod p (X * v a₁ + Y * iv a₁) * eMod p (X * v a₂ + Y * iv a₂) *
                   eMod p (-(X * v a₃ + Y * iv a₃)) * eMod p (-(X * v a₄ + Y * iv a₄))) := by ring
              _ = _ := by rw [he]; ring
          simp_rw [hexp]
          trans (∑ X : ZMod p, ∑ q : (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ,
              ∑ Y : ZMod p, (χ q.1 * χ q.2.1 * star (χ q.2.2.1) * star (χ q.2.2.2)) *
                eMod p (d1 q * X) * eMod p (d2 q * Y))
          · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            trans (∑ X : ZMod p, ((χ q.1 * χ q.2.1 * star (χ q.2.2.1) * star (χ q.2.2.2)) *
                eMod p (d1 q * X)) * (∑ Y : ZMod p, eMod p (d2 q * Y)))
            · exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
            · rw [← Finset.sum_mul, ← Finset.mul_sum, sum_eMod_mul, sum_eMod_mul]
        have hnorm_lhs : ∑ X : ZMod p, ∑ Y : ZMod p, ‖K X Y‖ ^ 4 =
            ‖∑ X : ZMod p, ∑ Y : ZMod p, ((‖K X Y‖ ^ 4 : ℝ) : ℂ)‖ := by
          simp_rw [← Complex.ofReal_sum]
          rw [Complex.norm_real, Real.norm_of_nonneg
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
        rw [hnorm_lhs, hC]
        calc ‖_‖ ≤ ∑ q : (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ,
              ‖χ q.1 * χ q.2.1 * star (χ q.2.2.1) * star (χ q.2.2.2) *
                (if d1 q = 0 then (p : ℂ) else 0) * (if d2 q = 0 then (p : ℂ) else 0)‖ :=
              norm_sum_le _ _
          _ = (S.card : ℝ) * (p : ℝ) ^ 2 := by
              rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              simp only [norm_mul, norm_star, hχ_norm, one_mul]
              by_cases h1 : d1 q = 0 <;> by_cases h2 : d2 q = 0 <;> simp [h1, h2, sq]
      have hScard : S.card ≤ 3 * (Fintype.card (ZMod p)ˣ) ^ 2 := by
        let S₁ := (Finset.univ : Finset ((ZMod p)ˣ × (ZMod p)ˣ)).image
          (fun x ↦ (x.1, -x.1, x.2, -x.2))
        let S₂ := (Finset.univ : Finset ((ZMod p)ˣ × (ZMod p)ˣ)).image
          (fun x ↦ (x.1, x.2, x.1, x.2))
        let S₃ := (Finset.univ : Finset ((ZMod p)ˣ × (ZMod p)ˣ)).image
          (fun x ↦ (x.1, x.2, x.2, x.1))
        have hsub : S ⊆ S₁ ∪ S₂ ∪ S₃ := by
          intro ⟨a₁, a₂, a₃, a₄⟩ hq
          rcases (Finset.mem_filter.mp hq).2 with ⟨hd1, hd2⟩
          have hadd : v a₁ + v a₂ = v a₃ + v a₄ := by
            dsimp only [d1] at hd1; linear_combination hd1
          have hinv : iv a₁ + iv a₂ = iv a₃ + iv a₄ := by
            dsimp only [d2] at hd2; linear_combination hd2
          by_cases hs : v a₁ + v a₂ = 0
          · apply Finset.mem_union_left; apply Finset.mem_union_left
            refine Finset.mem_image.mpr ⟨(a₁, a₃), Finset.mem_univ _, ?_⟩
            have h2 : a₂ = -a₁ := Units.ext (by change v a₂ = -v a₁; linear_combination hs)
            have h4 : a₄ = -a₃ := Units.ext (by change v a₄ = -v a₃; linear_combination -hadd + hs)
            simp [h2, h4]
          · have hprod : v a₁ * v a₂ = v a₃ * v a₄ := by
              have h1 : (v a₁ + v a₂) * (v a₃ * v a₄) = (v a₃ + v a₄) * (v a₁ * v a₂) := by
                have hm := congrArg (· * (v a₁ * v a₂ * v a₃ * v a₄)) hinv
                have hi1 : iv a₁ * v a₁ = 1 := Units.inv_mul a₁
                have hi2 : iv a₂ * v a₂ = 1 := Units.inv_mul a₂
                have hi3 : iv a₃ * v a₃ = 1 := Units.inv_mul a₃
                have hi4 : iv a₄ * v a₄ = 1 := Units.inv_mul a₄
                linear_combination hm - (v a₂ * v a₃ * v a₄) * hi1 - (v a₁ * v a₃ * v a₄) * hi2 +
                  (v a₁ * v a₂ * v a₄) * hi3 + (v a₁ * v a₂ * v a₃) * hi4
              rw [hadd] at h1; exact (mul_left_cancel₀ (by rwa [← hadd]) h1).symm
            have hfac : (v a₃ - v a₁) * (v a₃ - v a₂) = 0 := by
              linear_combination -v a₃ * hadd + hprod
            rcases mul_eq_zero.mp hfac with h31 | h32
            · have ha3 : a₃ = a₁ := Units.ext (sub_eq_zero.mp h31)
              have ha4 : a₄ = a₂ := Units.ext (by
                change v a₄ = v a₂; linear_combination -hadd - h31)
              apply Finset.mem_union_left; apply Finset.mem_union_right
              exact Finset.mem_image.mpr ⟨(a₁, a₂), Finset.mem_univ _, by simp [ha3, ha4]⟩
            · have ha3 : a₃ = a₂ := Units.ext (sub_eq_zero.mp h32)
              have ha4 : a₄ = a₁ := Units.ext (by
                change v a₄ = v a₁; linear_combination -hadd - h32)
              apply Finset.mem_union_right
              exact Finset.mem_image.mpr ⟨(a₁, a₂), Finset.mem_univ _, by simp [ha3, ha4]⟩
        have hle : ∀ (f : (ZMod p)ˣ × (ZMod p)ˣ → (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ),
            ((Finset.univ : Finset ((ZMod p)ˣ × (ZMod p)ˣ)).image f).card ≤
              (Fintype.card (ZMod p)ˣ) ^ 2 := fun f ↦
          Finset.card_image_le.trans (by simp [sq])
        have h1 : S₁.card ≤ (Fintype.card (ZMod p)ˣ) ^ 2 := hle _
        have h2 : S₂.card ≤ (Fintype.card (ZMod p)ˣ) ^ 2 := hle _
        have h3 : S₃.card ≤ (Fintype.card (ZMod p)ˣ) ^ 2 := hle _
        calc S.card ≤ (S₁ ∪ S₂ ∪ S₃).card := Finset.card_le_card hsub
          _ ≤ S₁.card + S₂.card + S₃.card :=
              (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
          _ ≤ _ := by omega
      have hcard_pos : (0 : ℝ) < (Fintype.card (ZMod p)ˣ : ℝ) := by
        rw [hcard_u]; have := hp.two_le; exact_mod_cast (show 0 < p - 1 by omega)
      have h4 : ‖K (A : ZMod p) (B : ZMod p)‖ ^ 4 ≤ (2 * (p : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 := by
        have hScardR : (S.card : ℝ) ≤ 3 * (Fintype.card (ZMod p)ˣ : ℝ) ^ 2 := by
          exact_mod_cast hScard
        have h2 : ‖K (A : ZMod p) (B : ZMod p)‖ ^ 4 ≤
            3 * (Fintype.card (ZMod p)ˣ : ℝ) * (p : ℝ) ^ 2 :=
          le_of_mul_le_mul_left (by
            calc (Fintype.card (ZMod p)ˣ : ℝ) * ‖K (A : ZMod p) (B : ZMod p)‖ ^ 4
                ≤ (S.card : ℝ) * (p : ℝ) ^ 2 := hlow.trans hmom
              _ ≤ (3 * (Fintype.card (ZMod p)ˣ : ℝ) ^ 2) * (p : ℝ) ^ 2 := by gcongr
              _ = _ := by ring) hcard_pos
        have h3 : (Fintype.card (ZMod p)ˣ : ℝ) ≤ (p : ℝ) := by
          rw [hcard_u]; exact_mod_cast Nat.sub_le p 1
        rw [mul_pow, show (2 : ℝ) ^ 4 = 16 by norm_num,
          ← Real.rpow_natCast ((p : ℝ) ^ ((3 : ℝ) / 4)) 4,
          ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ p)]
        norm_num; nlinarith [sq_nonneg (p : ℝ)]
      exact le_of_pow_le_pow_left₀ (by decide) (by positivity) h4

private theorem card_quad_congr_prime_pow_le {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) {A B : ℤ}
    (hAB : ¬ ((p : ℤ) ∣ A ∧ (p : ℤ) ∣ B)) :
    ((Finset.range (p ^ k)).filter
      (fun x : ℕ ↦ Nat.Coprime x p ∧ ((p ^ k : ℕ) : ℤ) ∣ A * (x : ℤ) ^ 2 - B)).card ≤ 4 := by
  set S₀ := (Finset.range (p ^ k)).filter
    (fun x : ℕ ↦ Nat.Coprime x p ∧ ((p ^ k : ℕ) : ℤ) ∣ A * (x : ℤ) ^ 2 - B)
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  by_cases hA : (p : ℤ) ∣ A
  · have hB : ¬ (p : ℤ) ∣ B := fun h ↦ hAB ⟨hA, h⟩
    have hempty : S₀ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      have hd := (Finset.mem_filter.mp hx).2.2
      have hp1 : (p : ℤ) ∣ A * (x : ℤ) ^ 2 - B :=
        (Int.natCast_dvd_natCast.mpr (dvd_pow_self p (by omega))).trans hd
      exact hB ((dvd_sub_right (dvd_mul_of_dvd_left hA _)).mp hp1)
    simp [hempty]
  by_cases hne : S₀.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  rcases hne with ⟨x₁, hx₁⟩
  rcases Finset.mem_filter.mp hx₁ with ⟨hx₁r, hx₁c, hx₁d⟩
  have hcopA : Nat.Coprime (p ^ k) A.natAbs :=
    (hp.coprime_iff_not_dvd.mpr fun hd ↦ hA (Int.natCast_dvd.mpr hd)).pow_left k
  have hprod : ∀ x ∈ S₀, ((p ^ k : ℕ) : ℤ) ∣ ((x : ℤ) - x₁) * ((x : ℤ) + x₁) := fun x hx ↦ by
    have h1 : ((p ^ k : ℕ) : ℤ) ∣ A * (((x : ℤ) - x₁) * ((x : ℤ) + x₁)) := by
      rw [show A * (((x : ℤ) - x₁) * ((x : ℤ) + x₁)) =
          (A * (x : ℤ) ^ 2 - B) - (A * (x₁ : ℤ) ^ 2 - B) by ring]
      exact dvd_sub (Finset.mem_filter.mp hx).2.2 hx₁d
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast] at h1
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact hcopA.dvd_of_dvd_mul_left h1
  by_cases hp2 : p = 2
  · subst hp2
    by_cases hk1 : k = 1
    · subst hk1; exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    have : NeZero (2 ^ (k - 1)) := ⟨pow_ne_zero _ (by decide)⟩
    set r₁ := x₁ % 2 ^ (k - 1); set r₂ := ZMod.val (-(x₁ : ZMod (2 ^ (k - 1))))
    have hsub : S₀ ⊆ {r₁, r₁ + 2 ^ (k - 1), r₂, r₂ + 2 ^ (k - 1)} := fun x hx ↦ by
      have hxlt : x < 2 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      have h4not : ¬ ((4 : ℤ) ∣ (x : ℤ) - x₁ ∧ (4 : ℤ) ∣ (x : ℤ) + x₁) := fun ⟨h1, h2⟩ ↦ by
        rcases dvd_sub h2 h1 with ⟨c, hc⟩
        have h2x1 : (2 : ℤ) ∣ (x₁ : ℤ) := ⟨c, by linarith⟩
        exact (Nat.prime_two.coprime_iff_not_dvd.mp hx₁c.symm) (Int.ofNat_dvd.mp h2x1)
      have haux : ∀ u v : ℤ, ((2 ^ k : ℕ) : ℤ) ∣ u * v → ¬ (4 : ℤ) ∣ u →
          ((2 ^ (k - 1) : ℕ) : ℤ) ∣ v := fun u v huv hu4 ↦ by
        by_cases hu2 : (2 : ℤ) ∣ u
        · rcases hu2 with ⟨u', rfl⟩
          have hu'o : Odd u'.natAbs := Nat.odd_iff.mpr (by
            by_contra h
            have h2u : 2 ∣ u'.natAbs := by omega
            rcases Int.natCast_dvd.mpr h2u with ⟨t, ht⟩
            exact hu4 ⟨t, by rw [ht]; push_cast; ring⟩)
          have h2k : ((2 ^ k : ℕ) : ℤ) = 2 * ((2 ^ (k - 1) : ℕ) : ℤ) := by
            exact_mod_cast (show 2 ^ k = 2 * 2 ^ (k - 1) by
              rw [← pow_succ', Nat.sub_add_cancel (by omega)])
          rw [h2k, mul_assoc, mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)] at huv
          rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast] at huv
          rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
          exact ((Nat.coprime_two_left.mpr hu'o).pow_left _).dvd_of_dvd_mul_left huv
        · have huo : Odd u.natAbs := Nat.odd_iff.mpr (by
            have : ¬ 2 ∣ u.natAbs := fun h ↦ hu2 (Int.natCast_dvd.mpr h); omega)
          rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast] at huv
          exact Int.natCast_dvd.mpr ((Nat.pow_dvd_pow 2 (by omega)).trans
            (((Nat.coprime_two_left.mpr huo).pow_left k).dvd_of_dvd_mul_left huv))
      have hor : ((2 ^ (k - 1) : ℕ) : ℤ) ∣ (x : ℤ) - x₁ ∨
          ((2 ^ (k - 1) : ℕ) : ℤ) ∣ (x : ℤ) + x₁ := by
        by_cases h4 : (4 : ℤ) ∣ (x : ℤ) - x₁
        · exact Or.inl (haux _ _ (by rw [mul_comm]; exact hprod x hx) fun h ↦ h4not ⟨h4, h⟩)
        · exact Or.inr (haux _ _ (hprod x hx) h4)
      have hq : x / 2 ^ (k - 1) = 0 ∨ x / 2 ^ (k - 1) = 1 := by
        have hlt2 : x / 2 ^ (k - 1) < 2 := (Nat.div_lt_iff_lt_mul (pow_pos (by decide) _)).mpr
          (by rw [show 2 * 2 ^ (k - 1) = 2 ^ k by
                rw [← pow_succ', Nat.sub_add_cancel (by omega)]]; exact hxlt)
        generalize x / 2 ^ (k - 1) = q at hlt2 ⊢; omega
      have hxm : x = x % 2 ^ (k - 1) + 2 ^ (k - 1) * (x / 2 ^ (k - 1)) := by
        rw [add_comm, Nat.div_add_mod]
      rcases hor with hm | hp'
      · have hmod : x % 2 ^ (k - 1) = r₁ := by
          have hz : (x : ZMod (2 ^ (k - 1))) = (x₁ : ZMod (2 ^ (k - 1))) := by
            simpa using ((ZMod.intCast_eq_intCast_iff_dvd_sub (x₁ : ℤ) (x : ℤ) _).mpr hm).symm
          simpa [r₁, ZMod.val_natCast] using congrArg ZMod.val hz
        rcases hq with h0 | h1
        · rw [hxm, hmod, h0]; simp
        · rw [hxm, hmod, h1]; simp
      · have hmod : x % 2 ^ (k - 1) = r₂ := by
          have hz : (x : ZMod (2 ^ (k - 1))) = -(x₁ : ZMod (2 ^ (k - 1))) := by
            simpa using ((ZMod.intCast_eq_intCast_iff_dvd_sub (-(x₁ : ℤ)) (x : ℤ) _).mpr
              (by simpa [sub_neg_eq_add] using hp')).symm
          simpa [r₂, ZMod.val_natCast] using congrArg ZMod.val hz
        rcases hq with h0 | h1
        · rw [hxm, hmod, h0]; simp
        · rw [hxm, hmod, h1]; simp
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp))))))
  · have hsub : S₀ ⊆ {x₁, ZMod.val (-(x₁ : ZMod (p ^ k)))} := fun x hx ↦ by
      have hxlt : x < p ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      have hpnot : ¬ ((p : ℤ) ∣ (x : ℤ) - x₁ ∧ (p : ℤ) ∣ (x : ℤ) + x₁) := fun ⟨h1, h2⟩ ↦ by
        have h2x : (p : ℤ) ∣ 2 * (x₁ : ℤ) := by
          have := dvd_sub h2 h1
          rwa [show (x : ℤ) + x₁ - ((x : ℤ) - x₁) = 2 * x₁ by ring] at this
        rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h2x with h2' | hx1
        · have hle : p ≤ 2 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp h2')
          have hge : 2 ≤ p := hp.two_le; omega
        · exact (hp.coprime_iff_not_dvd.mp hx₁c.symm) (Int.ofNat_dvd.mp hx1)
      have hdv := hprod x hx
      have hor : ((p ^ k : ℕ) : ℤ) ∣ (x : ℤ) - x₁ ∨ ((p ^ k : ℕ) : ℤ) ∣ (x : ℤ) + x₁ := by
        by_cases h1 : (p : ℤ) ∣ (x : ℤ) - x₁
        · left; have h2 : ¬ (p : ℤ) ∣ (x : ℤ) + x₁ := fun h2 ↦ hpnot ⟨h1, h2⟩
          rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast] at hdv
          rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
          have hc2 : Nat.Coprime (p ^ k) ((x : ℤ) + x₁).natAbs :=
            (hp.coprime_iff_not_dvd.mpr fun hd ↦ h2 (Int.natCast_dvd.mpr hd)).pow_left k
          exact hc2.dvd_of_dvd_mul_right hdv
        · right
          rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast] at hdv
          rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
          have hc1 : Nat.Coprime (p ^ k) ((x : ℤ) - x₁).natAbs :=
            (hp.coprime_iff_not_dvd.mpr fun hd ↦ h1 (Int.natCast_dvd.mpr hd)).pow_left k
          exact hc1.dvd_of_dvd_mul_left hdv
      rcases hor with hm | hp'
      · have hz : (x : ZMod (p ^ k)) = (x₁ : ZMod (p ^ k)) := by
          simpa using ((ZMod.intCast_eq_intCast_iff_dvd_sub (x₁ : ℤ) (x : ℤ) _).mpr hm).symm
        have := congrArg ZMod.val hz
        rw [ZMod.val_natCast_of_lt hxlt, ZMod.val_natCast_of_lt (Finset.mem_range.mp hx₁r)] at this
        simp [this]
      · have hz : (x : ZMod (p ^ k)) = -(x₁ : ZMod (p ^ k)) := by
          simpa using ((ZMod.intCast_eq_intCast_iff_dvd_sub (-(x₁ : ℤ)) (x : ℤ) _).mpr
            (by simpa [sub_neg_eq_add] using hp')).symm
        have := congrArg ZMod.val hz
        rw [ZMod.val_natCast_of_lt hxlt] at this; simp [this]
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))

/-- Stationary-phase bound `‖twistedKloosterman (p ^ s) χ A B‖ ≤ 4 * (p ^ s) ^ (3 / 4)` for `s ≥ 2`,
coprime `(A, B)` mod `p`, and a weight `χ` depending only on residues modulo `p ^ (s - s / 2)`. -/
theorem norm_twistedKloosterman_prime_pow_coprime_le {p s : ℕ} (hp : p.Prime) [NeZero (p ^ s)]
    (hs : 2 ≤ s) (χ : (ZMod (p ^ s))ˣ → ℂ) (hχ_norm : ∀ a, ‖χ a‖ ≤ 1)
    {A B : ℤ} (hAB : ¬ ((p : ℤ) ∣ A ∧ (p : ℤ) ∣ B))
    (hχ_mod : ∀ a b : (ZMod (p ^ s))ˣ,
      (ZMod.cast (a : ZMod (p ^ s)) : ZMod (p ^ (s - s / 2))) =
        (ZMod.cast (b : ZMod (p ^ s)) : ZMod (p ^ (s - s / 2))) → χ a = χ b) :
    ‖twistedKloosterman (p ^ s) χ A B‖ ≤ 4 * ((p ^ s : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
  set k : ℕ := s / 2
  set m : ℕ := s - k
  have hk1 : 1 ≤ k := by omega
  have hkm : k ≤ m := by omega
  have hms : m + k = s := by omega
  have hm_pos : 0 < p ^ m := pow_pos hp.pos m
  have hk_pos : 0 < p ^ k := pow_pos hp.pos k
  have : NeZero (p ^ m) := ⟨ne_of_gt hm_pos⟩
  have : NeZero (p ^ k) := ⟨ne_of_gt hk_pos⟩
  have hcop_iff : ∀ n : ℕ, Nat.Coprime n (p ^ s) ↔ Nat.Coprime n p := fun n ↦
    Nat.coprime_pow_right_iff (by omega) n p
  let f : ℕ → ℂ := fun n ↦ if h : Nat.Coprime n (p ^ s) then
    χ (ZMod.unitOfCoprime n h) *
      eMod (p ^ s) ((A : ZMod (p ^ s)) * (n : ZMod (p ^ s)) +
        (B : ZMod (p ^ s)) * (((ZMod.unitOfCoprime n h)⁻¹ : (ZMod (p ^ s))ˣ) : ZMod (p ^ s)))
    else 0
  have hK_eq : twistedKloosterman (p ^ s) χ A B =
      ∑ x ∈ Finset.range (p ^ m), ∑ y ∈ Finset.range (p ^ k), f (x + p ^ m * y) := by
    rw [← sum_range_mul hm_pos, ← pow_add, hms, twistedKloosterman_eq_eMod]
    let g : ZMod (p ^ s) → ℂ := fun x ↦ if h : IsUnit x then
      χ h.unit * eMod (p ^ s) ((A : ZMod (p ^ s)) * x +
        (B : ZMod (p ^ s)) * ((h.unit⁻¹ : (ZMod (p ^ s))ˣ) : ZMod (p ^ s))) else 0
    trans (∑ a : (ZMod (p ^ s))ˣ, g (a : ZMod (p ^ s)))
    · refine Finset.sum_congr rfl fun a _ ↦ ?_; dsimp only [g]
      have hu : IsUnit (a : ZMod (p ^ s)) := a.isUnit
      simp [hu]
    · rw [← sum_coprime_zmod g, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [g, f]
      split_ifs with hc hu
      · have heq : hu.unit = ZMod.unitOfCoprime n hc := Units.ext (by simp)
        rw [heq]
      · exact absurd ((ZMod.isUnit_iff_coprime n (p ^ s)).mpr hc) hu
      · rfl
  rw [hK_eq]
  have hinner : ∀ x ∈ Finset.range (p ^ m),
      ‖∑ y ∈ Finset.range (p ^ k), f (x + p ^ m * y)‖ ≤
        if (Nat.Coprime x p ∧ ((p ^ k : ℕ) : ℤ) ∣ A * (x : ℤ) ^ 2 - B)
        then ((p ^ k : ℕ) : ℝ) else 0 := fun x _ ↦ by
    have hcop_xy : ∀ y : ℕ, Nat.Coprime (x + p ^ m * y) (p ^ s) ↔ Nat.Coprime x p := fun y ↦ by
      rw [hcop_iff, Nat.coprime_comm, hp.coprime_iff_not_dvd, Nat.coprime_comm,
        hp.coprime_iff_not_dvd]
      exact not_congr (Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) y))
    by_cases hx : Nat.Coprime x p
    · set xU : (ZMod (p ^ s))ˣ := ZMod.unitOfCoprime x ((hcop_iff x).mpr hx)
      set xInv : ZMod (p ^ s) := ((xU⁻¹ : (ZMod (p ^ s))ˣ) : ZMod (p ^ s))
      have hterm : ∀ y : ℕ, f (x + p ^ m * y) =
          (χ xU * eMod (p ^ s) ((A : ZMod (p ^ s)) * (xU : ZMod (p ^ s)) +
            (B : ZMod (p ^ s)) * xInv)) *
          addCharZMod (p ^ k) ((A - B * (ZMod.val xInv : ℤ) ^ 2) * (y : ℤ)) := fun y ↦ by
        have hxy : Nat.Coprime (x + p ^ m * y) (p ^ s) := (hcop_xy y).mpr hx
        dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true hxy)]
        set aU : (ZMod (p ^ s))ˣ := ZMod.unitOfCoprime (x + p ^ m * y) hxy
        have hχ_eq : χ aU = χ xU := hχ_mod aU xU (by
          simp only [aU, xU, ZMod.coe_unitOfCoprime,
            ZMod.cast_natCast (Nat.pow_dvd_pow p (by omega : m ≤ s))]
          rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero])
        have hinv_eq : ((aU⁻¹ : (ZMod (p ^ s))ˣ) : ZMod (p ^ s)) =
            xInv - xInv ^ 2 * ((p ^ m : ℕ) : ZMod (p ^ s)) * (y : ZMod (p ^ s)) := by
          have hpm2 : (((p ^ m : ℕ) : ZMod (p ^ s)) ^ 2) = 0 := by
            rw [← Nat.cast_pow, ← pow_mul, ZMod.natCast_eq_zero_iff]
            exact Nat.pow_dvd_pow p (by omega)
          have hmul1 : (aU : ZMod (p ^ s)) *
              (xInv - xInv ^ 2 * ((p ^ m : ℕ) : ZMod (p ^ s)) * (y : ZMod (p ^ s))) = 1 := by
            have hx1 : (xU : ZMod (p ^ s)) * xInv = 1 := Units.mul_inv xU
            have ha : (aU : ZMod (p ^ s)) = (xU : ZMod (p ^ s)) +
                ((p ^ m : ℕ) : ZMod (p ^ s)) * (y : ZMod (p ^ s)) := by
              simp only [aU, xU, ZMod.coe_unitOfCoprime]; push_cast; rfl
            rw [ha]
            linear_combination (1 - xInv * ((p ^ m : ℕ) : ZMod (p ^ s)) * (y : ZMod (p ^ s))) *
              hx1 - xInv ^ 2 * (y : ZMod (p ^ s)) ^ 2 * hpm2
          simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_one] using
            (congrArg (((aU⁻¹ : (ZMod (p ^ s))ˣ) : ZMod (p ^ s)) * ·) hmul1).symm
        rw [hχ_eq, hinv_eq]
        have he1 : eMod (p ^ s) ((A : ZMod (p ^ s)) * ((x + p ^ m * y : ℕ) : ZMod (p ^ s)) +
            (B : ZMod (p ^ s)) *
              (xInv - xInv ^ 2 * ((p ^ m : ℕ) : ZMod (p ^ s)) * (y : ZMod (p ^ s)))) =
            eMod (p ^ s) ((A : ZMod (p ^ s)) * (xU : ZMod (p ^ s)) + (B : ZMod (p ^ s)) * xInv) *
            eMod (p ^ s) ((((p ^ m : ℕ) : ℤ) * ((A - B * (ZMod.val xInv : ℤ) ^ 2) * (y : ℤ)) : ℤ) :
              ZMod (p ^ s)) := by
          rw [← eMod_add]; congr 1
          simp only [xU, ZMod.coe_unitOfCoprime]; push_cast; rw [ZMod.natCast_zmod_val]; ring
        rw [he1, ← mul_assoc]; congr 1
        rw [eMod_intCast]
        set z : ℤ := (A - B * (ZMod.val xInv : ℤ) ^ 2) * (y : ℤ)
        rw [show p ^ s = p ^ m * p ^ k by rw [← pow_add, hms],
          addCharZMod_mul_left (ne_of_gt hm_pos)]
      simp_rw [hterm, ← Finset.mul_sum, sum_addCharZMod_range hk_pos]
      have hdiv_iff : ((p ^ k : ℕ) : ℤ) ∣ A - B * (ZMod.val xInv : ℤ) ^ 2 ↔
          ((p ^ k : ℕ) : ℤ) ∣ A * (x : ℤ) ^ 2 - B := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hxinvk : (x : ZMod (p ^ k)) * ((ZMod.val xInv : ℕ) : ZMod (p ^ k)) = 1 := by
          let πk : ZMod (p ^ s) →+* ZMod (p ^ k) :=
            ZMod.castHom (Nat.pow_dvd_pow p (by omega : k ≤ s)) (ZMod (p ^ k))
          have h2 := congrArg πk
            (show (x : ZMod (p ^ s)) * ((ZMod.val xInv : ℕ) : ZMod (p ^ s)) = 1 by
              rw [ZMod.natCast_zmod_val]; exact Units.mul_inv xU)
          simpa only [map_mul, map_natCast, map_one] using h2
        have hux : IsUnit (x : ZMod (p ^ k)) :=
          isUnit_iff_exists_inv.mpr ⟨((ZMod.val xInv : ℕ) : ZMod (p ^ k)), hxinvk⟩
        push_cast
        have hmul : (x : ZMod (p ^ k)) ^ 2 *
            ((A : ZMod (p ^ k)) - (B : ZMod (p ^ k)) * ((ZMod.val xInv : ℕ) : ZMod (p ^ k)) ^ 2) =
            (A : ZMod (p ^ k)) * (x : ZMod (p ^ k)) ^ 2 - (B : ZMod (p ^ k)) := by
          linear_combination -(B : ZMod (p ^ k)) *
            ((x : ZMod (p ^ k)) * ((ZMod.val xInv : ℕ) : ZMod (p ^ k)) + 1) * hxinvk
        exact ⟨fun h ↦ by rw [← hmul, h, mul_zero],
          fun h ↦ (hux.pow 2).mul_left_eq_zero.mp (by rw [mul_comm, hmul]; exact h)⟩
      rw [norm_mul, norm_mul, eMod, norm_addCharZMod, mul_one]
      split_ifs with h1 h2 h2
      · rw [Complex.norm_natCast]
        calc ‖χ xU‖ * ((p ^ k : ℕ) : ℝ) ≤ 1 * ((p ^ k : ℕ) : ℝ) := by gcongr; exact hχ_norm xU
          _ = ((p ^ k : ℕ) : ℝ) := one_mul _
      · exact absurd ⟨hx, hdiv_iff.mp h1⟩ h2
      · exact absurd (hdiv_iff.mpr h2.2) h1
      · simp
    · have h0 : ∀ y ∈ Finset.range (p ^ k), f (x + p ^ m * y) = 0 := fun y _ ↦ by
        dsimp only [f]; simp [mt (hcop_xy y).mp hx]
      rw [Finset.sum_eq_zero h0, norm_zero]; simp [hx]
  set S := (Finset.range (p ^ m)).filter
    (fun x : ℕ ↦ Nat.Coprime x p ∧ ((p ^ k : ℕ) : ℤ) ∣ A * (x : ℤ) ^ 2 - B)
  set S₀ := (Finset.range (p ^ k)).filter
    (fun x : ℕ ↦ Nat.Coprime x p ∧ ((p ^ k : ℕ) : ℤ) ∣ A * (x : ℤ) ^ 2 - B)
  have hS_le : S.card ≤ 4 * p ^ (m - k) := by
    have hsub : S ⊆ (S₀ ×ˢ Finset.range (p ^ (m - k))).image (fun q ↦ q.1 + p ^ k * q.2) := by
      intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxm, hxc, hxd⟩
      refine Finset.mem_image.mpr ⟨(x % p ^ k, x / p ^ k), Finset.mem_product.mpr ⟨?_, ?_⟩,
        by rw [add_comm, Nat.div_add_mod]⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hk_pos), ?_, ?_⟩
        · dsimp only; rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
          rw [Nat.coprime_comm, hp.coprime_iff_not_dvd] at hxc
          exact fun hd ↦ hxc ((Nat.dvd_mod_iff (dvd_pow_self p (by omega))).mp hd)
        · have hmod : ((p ^ k : ℕ) : ℤ) ∣ ((x : ℤ) - ((x % p ^ k : ℕ) : ℤ)) :=
            ⟨(x / p ^ k : ℕ), by have := Nat.div_add_mod x (p ^ k); omega⟩
          exact (dvd_sub_right hxd).mp (by
            rw [show (A * (x : ℤ) ^ 2 - B) - (A * ((x % p ^ k : ℕ) : ℤ) ^ 2 - B) =
              A * ((x : ℤ) + ((x % p ^ k : ℕ) : ℤ)) * ((x : ℤ) - ((x % p ^ k : ℕ) : ℤ)) by ring]
            exact dvd_mul_of_dvd_right hmod _)
      · rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hk_pos, ← pow_add, Nat.sub_add_cancel hkm]
        exact Finset.mem_range.mp hxm
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by
      rw [Finset.card_product, Finset.card_range]
      exact Nat.mul_le_mul_right _ (card_quad_congr_prime_pow_le hp hk1 hAB)))
  calc ‖∑ x ∈ Finset.range (p ^ m), ∑ y ∈ Finset.range (p ^ k), f (x + p ^ m * y)‖
      ≤ ∑ x ∈ Finset.range (p ^ m), ‖∑ y ∈ Finset.range (p ^ k), f (x + p ^ m * y)‖ :=
        norm_sum_le _ _
    _ ≤ (S.card : ℝ) * ((p ^ k : ℕ) : ℝ) := by
        refine (Finset.sum_le_sum hinner).trans (le_of_eq ?_)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((4 * p ^ (m - k) : ℕ) : ℝ) * ((p ^ k : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hS_le) (by positivity)
    _ = 4 * ((p ^ m : ℕ) : ℝ) := by push_cast; rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hkm]
    _ ≤ 4 * ((p ^ s : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
        gcongr
        rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ p)]
        refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) ?_
        have h4mR : (4 : ℝ) * (m : ℝ) ≤ 3 * (s : ℝ) := by
          exact_mod_cast (show 4 * m ≤ 3 * s by omega)
        linarith

/-- Factoring out a common prime-power divisor `p ^ t` from `A` and `B` when `χ` factors through
reduction modulo `p ^ s`. -/
theorem twistedKloosterman_prime_pow_factor {p s t : ℕ} (hp : p.Prime)
    [NeZero (p ^ (s + t))] [NeZero (p ^ s)] (hs : 1 ≤ s)
    {χ : (ZMod (p ^ (s + t)))ˣ → ℂ} {χs : (ZMod (p ^ s))ˣ → ℂ}
    (hχ : ∀ a : (ZMod (p ^ (s + t)))ˣ,
      χ a = χs (Units.map (ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_add_right s t))
        (ZMod (p ^ s))).toMonoidHom a))
    {A B A' B' : ℤ} (hA : A = ((p ^ t : ℕ) : ℤ) * A') (hB : B = ((p ^ t : ℕ) : ℤ) * B') :
    twistedKloosterman (p ^ (s + t)) χ A B =
      ((p ^ t : ℕ) : ℂ) * twistedKloosterman (p ^ s) χs A' B' := by
  let π : ZMod (p ^ (s + t)) →+* ZMod (p ^ s) :=
    ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_add_right s t)) (ZMod (p ^ s))
  let πU : (ZMod (p ^ (s + t)))ˣ →* (ZMod (p ^ s))ˣ := Units.map π.toMonoidHom
  have hs_pos : 0 < p ^ s := pow_pos hp.pos s
  have ht_pos : 0 < p ^ t := pow_pos hp.pos t
  have hterm : ∀ a : (ZMod (p ^ (s + t)))ˣ,
      χ a * eMod (p ^ (s + t)) ((A : ZMod (p ^ (s + t))) * (a : ZMod (p ^ (s + t))) +
        (B : ZMod (p ^ (s + t))) * ((a⁻¹ : (ZMod (p ^ (s + t)))ˣ) : ZMod (p ^ (s + t)))) =
      χs (πU a) * eMod (p ^ s) ((A' : ZMod (p ^ s)) * ((πU a : (ZMod (p ^ s))ˣ) : ZMod (p ^ s)) +
        (B' : ZMod (p ^ s)) * (((πU a)⁻¹ : (ZMod (p ^ s))ˣ) : ZMod (p ^ s))) := fun a ↦ by
    rw [hχ a]; congr 1
    set x := ZMod.val (a : ZMod (p ^ (s + t)))
    set y := ZMod.val ((a⁻¹ : (ZMod (p ^ (s + t)))ˣ) : ZMod (p ^ (s + t)))
    have he1 : eMod (p ^ (s + t)) ((A : ZMod (p ^ (s + t))) * (a : ZMod (p ^ (s + t))) +
        (B : ZMod (p ^ (s + t))) * ((a⁻¹ : (ZMod (p ^ (s + t)))ˣ) : ZMod (p ^ (s + t)))) =
        addCharZMod (p ^ s) (A' * (x : ℤ) + B' * (y : ℤ)) := by
      have harg : (A : ZMod (p ^ (s + t))) * (a : ZMod (p ^ (s + t))) +
          (B : ZMod (p ^ (s + t))) * ((a⁻¹ : (ZMod (p ^ (s + t)))ˣ) : ZMod (p ^ (s + t))) =
          ((((p ^ t : ℕ) : ℤ) * (A' * (x : ℤ) + B' * (y : ℤ)) : ℤ) : ZMod (p ^ (s + t))) := by
        rw [hA, hB]; push_cast; simp [x, y]; ring
      rw [harg, eMod_intCast, show p ^ (s + t) = p ^ t * p ^ s by rw [← pow_add, add_comm],
        addCharZMod_mul_left (ne_of_gt ht_pos)]
    have hx_eq : ((πU a : (ZMod (p ^ s))ˣ) : ZMod (p ^ s)) = (x : ZMod (p ^ s)) := by
      change π (a : ZMod (p ^ (s + t))) = (x : ZMod (p ^ s))
      rw [← ZMod.natCast_zmod_val (a : ZMod (p ^ (s + t))), map_natCast]
    have hy_eq : (((πU a)⁻¹ : (ZMod (p ^ s))ˣ) : ZMod (p ^ s)) = (y : ZMod (p ^ s)) := by
      rw [← map_inv]
      change π ((a⁻¹ : (ZMod (p ^ (s + t)))ˣ) : ZMod (p ^ (s + t))) = (y : ZMod (p ^ s))
      rw [← ZMod.natCast_zmod_val ((a⁻¹ : (ZMod (p ^ (s + t)))ˣ) : ZMod (p ^ (s + t))),
        map_natCast]
    rw [he1, hx_eq, hy_eq, ← eMod_intCast]; congr 1; push_cast; rfl
  rw [twistedKloosterman_eq_eMod, twistedKloosterman_eq_eMod]
  trans (∑ a : (ZMod (p ^ (s + t)))ˣ, χs (πU a) *
      eMod (p ^ s) ((A' : ZMod (p ^ s)) * ((πU a : (ZMod (p ^ s))ˣ) : ZMod (p ^ s)) +
        (B' : ZMod (p ^ s)) * (((πU a)⁻¹ : (ZMod (p ^ s))ˣ) : ZMod (p ^ s))))
  · exact Finset.sum_congr rfl fun a _ ↦ hterm a
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (ZMod (p ^ (s + t)))ˣ) πU, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  trans (∑ _a ∈ Finset.univ.filter (fun a : (ZMod (p ^ (s + t)))ˣ ↦ πU a = u),
      χs u * eMod (p ^ s) ((A' : ZMod (p ^ s)) * (u : ZMod (p ^ s)) +
        (B' : ZMod (p ^ s)) * ((u⁻¹ : (ZMod (p ^ s))ˣ) : ZMod (p ^ s))))
  · exact Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
  rw [Finset.sum_const, nsmul_eq_mul]; congr 1
  have hfib : Finset.univ.filter (fun a : (ZMod (p ^ (s + t)))ˣ ↦ πU a = u) =
      (Finset.range (p ^ t)).image (fun y ↦
        ZMod.unitOfCoprime (ZMod.val (u : ZMod (p ^ s)) + p ^ s * y) (by
          have hcu : Nat.Coprime (ZMod.val (u : ZMod (p ^ s))) p :=
            (Nat.coprime_pow_right_iff (by omega) _ p).mp
              ((ZMod.isUnit_iff_coprime (ZMod.val (u : ZMod (p ^ s))) (p ^ s)).mp
                (by rw [ZMod.natCast_zmod_val]; exact u.isUnit))
          rw [Nat.coprime_pow_right_iff (by omega), Nat.coprime_comm, hp.coprime_iff_not_dvd]
          rw [Nat.coprime_comm, hp.coprime_iff_not_dvd] at hcu
          exact fun hd ↦ hcu
            ((Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) y)).mp hd))) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ha
      have hva : ZMod.val (a : ZMod (p ^ (s + t))) % p ^ s = ZMod.val (u : ZMod (p ^ s)) := by
        have h1 : ((ZMod.val (a : ZMod (p ^ (s + t))) : ℕ) : ZMod (p ^ s)) =
            (u : ZMod (p ^ s)) := by
          rw [← map_natCast π, ZMod.natCast_zmod_val]; exact congrArg Units.val ha
        simpa only [ZMod.val_natCast] using congrArg ZMod.val h1
      refine ⟨ZMod.val (a : ZMod (p ^ (s + t))) / p ^ s, ?_, Units.ext ?_⟩
      · rw [Nat.div_lt_iff_lt_mul hs_pos]
        calc ZMod.val (a : ZMod (p ^ (s + t))) < p ^ (s + t) := ZMod.val_lt _
          _ = p ^ t * p ^ s := by rw [pow_add, mul_comm]
      · simp only [ZMod.coe_unitOfCoprime]
        rw [← hva, show ZMod.val (a : ZMod (p ^ (s + t))) % p ^ s +
            p ^ s * (ZMod.val (a : ZMod (p ^ (s + t))) / p ^ s) =
            ZMod.val (a : ZMod (p ^ (s + t))) by rw [add_comm, Nat.div_add_mod],
          ZMod.natCast_zmod_val]
    · rintro ⟨y, _, rfl⟩; apply Units.ext
      change π ((ZMod.val (u : ZMod (p ^ s)) + p ^ s * y : ℕ) : ZMod (p ^ (s + t))) =
        (u : ZMod (p ^ s))
      rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
        ZMod.natCast_zmod_val]
  have hcard : (Finset.univ.filter (fun a : (ZMod (p ^ (s + t)))ˣ ↦ πU a = u)).card = p ^ t := by
    rw [hfib, Finset.card_image_of_injOn, Finset.card_range]
    intro y₁ hy₁ y₂ hy₂ h; rw [Finset.mem_coe, Finset.mem_range] at hy₁ hy₂
    have hlt : ∀ y < p ^ t, ZMod.val (u : ZMod (p ^ s)) + p ^ s * y < p ^ (s + t) := fun y hy ↦ by
      have := ZMod.val_lt (u : ZMod (p ^ s))
      rw [pow_add]; nlinarith
    have h2 := congrArg ZMod.val
      (show ((ZMod.val (u : ZMod (p ^ s)) + p ^ s * y₁ : ℕ) : ZMod (p ^ (s + t))) =
        ((ZMod.val (u : ZMod (p ^ s)) + p ^ s * y₂ : ℕ) : ZMod (p ^ (s + t))) by
          simpa using congrArg Units.val h)
    rw [ZMod.val_natCast_of_lt (hlt _ hy₁), ZMod.val_natCast_of_lt (hlt _ hy₂)] at h2
    exact mul_left_cancel₀ (ne_of_gt hs_pos) (by omega)
  exact_mod_cast hcard

end PaperLib.NumberTheory.RomanoffSumset
