/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ArithmeticFunction.RamanujanSum
public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
public import PaperLib.NumberTheory.Kloosterman.Defs
public import PaperLib.NumberTheory.Sieve.Kloosterman

import PaperLib.NumberTheory.ExponentialSum.CharacterInterop.RamanujanGaussBridge
import Mathlib.Data.ZMod.Units

/-!
# Interoperability Bridges and Selberg Identity for Kloosterman Sums

This module establishes cross-stack interoperability bridges between the analytic integer
Kloosterman sum `Int.kloostermanSum` and the algebraic additive-character Kloosterman sum
`AddChar.kloostermanSum` against `ZMod.stdAddChar`, connects degenerate Kloosterman sums to all
Ramanujan-sum carriers, transfers Chinese-remainder twisted multiplicativity across both carriers,
and proves prime-power reduction and Selberg's identity for Kloosterman sums. All results are
proved unconditionally under standard Lean axioms.

## Main results

### Dual Carrier Identification
- `PaperLib.NumberTheory.ExpSumInterop.intKloostermanSum_eq_addCharKloostermanSum`,
  `PaperLib.NumberTheory.ExpSumInterop.intKloostermanSum_eq_sum_stdExp`, and
  `PaperLib.NumberTheory.ExpSumInterop.intKloostermanSum_comm_transfer`:
  identify `Int.kloostermanSum` with `AddChar.kloostermanSum ZMod.stdAddChar` and the explicit
  `CircleMethod.stdExp` unit sum, and transfer symmetry across carriers.
- `PaperLib.NumberTheory.ExpSumInterop.kloostermanSum_real_conj_eq`,
  `PaperLib.NumberTheory.ExpSumInterop.im_intKloostermanSum_eq_zero`,
  `PaperLib.NumberTheory.ExpSumInterop.ofReal_re_intKloostermanSum`, and
  `PaperLib.NumberTheory.ExpSumInterop.conj_addCharKloostermanSum_stdAddChar`:
  establish real-valuedness across both Kloosterman sum carriers.

### Degenerate-Parameter Reductions to Ramanujan Sums
- `PaperLib.NumberTheory.ExpSumInterop.addCharKloostermanSum_zero_right_eq_ramanujanSum`,
  `PaperLib.NumberTheory.ExpSumInterop.addCharKloostermanSum_zero_left_eq_ramanujanSum`,
  `PaperLib.NumberTheory.ExpSumInterop.kloostermanSum_zero_left_int_eq_ramanujanSum`,
  `PaperLib.NumberTheory.ExpSumInterop.kloostermanSum_zero_right_int_eq_ramanujanSum`,
  `PaperLib.NumberTheory.ExpSumInterop.kloostermanSum_zero_left_eq_natRamanujanSum`,
  `PaperLib.NumberTheory.ExpSumInterop.kloostermanSum_zero_left_eq_ramanujanSum`,
  `PaperLib.NumberTheory.ExpSumInterop.kloostermanSum_zero_left_eq_arithmeticFunction_ramanujanSum`,
  and `PaperLib.NumberTheory.ExpSumInterop.kloostermanSum_zero_zero_eq_totient`:
  reduce degenerate Kloosterman sums $S(0, n; q)$ and $S(n, 0; q)$ to `PaperLib.Nat.ramanujanSum`,
  `ZMod.ramanujanSum`, `ArithmeticFunction.ramanujanSum`, and Euler's totient.

### CRT Twisted Multiplicativity Across Both Carriers
- `PaperLib.NumberTheory.ExpSumInterop.kloostermanSum_twisted_multiplicativity_bridge` and
  `PaperLib.NumberTheory.ExpSumInterop.addCharKloostermanSum_stdAddChar_mul_of_coprime`:
  transfer Chinese-remainder twisted multiplicativity between `Int.kloostermanSum` and
  `AddChar.kloostermanSum ZMod.stdAddChar`.

### Prime-Power Reduction and Selberg's Identity
- `PaperLib.NumberTheory.ExpSumInterop.intKloostermanSum_prime_pow_mul_self`:
  establishes $S(pm, pn; p^k) = p\,S(m, n; p^{k-1})$ for prime $p$ and $k \ge 2$.
- `PaperLib.NumberTheory.ExpSumInterop.intKloostermanSum_one_mul_prime_eq_zero`:
  establishes $S(1, pr; p^k) = 0$ for prime $p$ and $k \ge 2$.
- `PaperLib.NumberTheory.ExpSumInterop.kloostermanSum_selberg_prime_pow` and
  `PaperLib.NumberTheory.ExpSumInterop.kloostermanSum_selberg`:
  prove Selberg's identity
  $S(m, n; c) = \sum_{d \mid \gcd(|m|, |n|, c)} d\,S(1, mn/d^2; c/d)$ first for prime powers and
  then for every modulus $c \ge 1$.

## References

* A. Selberg, *Über die Fourierkoeffizienten elliptischer Modulformen negativer Dimension*,
  C. R. Neuvième Congrès des Mathématiciens Scandinaves (Helsingfors, 1938), pp. 320--322.
* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, American Mathematical Society Colloquium
  Publications 53, Providence, RI, 2004, Section 4.3, ISBN 978-0-8218-3633-0.
* [G. H. Hardy, E. M. Wright, D. R. Heath-Brown, and J. H. Silverman, *An Introduction to the
  Theory of Numbers*][hardy2008introduction] (2008), 6th ed., Oxford University Press,
  Sections 5.6 and 16.6.

## Tags

Kloosterman sum, Ramanujan sum, Chinese remainder theorem, Selberg identity, exponential sum
-/

public section

namespace PaperLib.NumberTheory.ExpSumInterop

/-! ### Section 1: Dual Carrier Identification -/

section DualCarrier

/-- Identifies `Int.kloostermanSum m n q` with `AddChar.kloostermanSum ZMod.stdAddChar` at the
cast residues `(m : ZMod q)` and `(n : ZMod q)`. -/
theorem intKloostermanSum_eq_addCharKloostermanSum (q : ℕ) [NeZero q] (m n : ℤ) :
    Int.kloostermanSum m n q =
      AddChar.kloostermanSum (ZMod.stdAddChar (N := q)) (m : ZMod q) (n : ZMod q) :=
  (ZMod.kloostermanSum_stdAddChar_eq_intKloostermanSum q m n).symm

/-- Expresses `Int.kloostermanSum m n q` directly as a sum of `CircleMethod.stdExp` values over
units `u : (ZMod q)ˣ`. -/
theorem intKloostermanSum_eq_sum_stdExp (q : ℕ) [NeZero q] (m n : ℤ) :
    Int.kloostermanSum m n q =
      ∑ u : (ZMod q)ˣ,
        CircleMethod.stdExp
          (((m * ((u : ZMod q).val : ℤ) +
              n * (((u⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ) : ℤ) : ℝ) / q) := by
  rw [Int.kloostermanSum_eq_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← ZMod.stdExpChar_intCast q]
  congr 1
  simp

/-- Symmetry `S(m, n; q) = S(n, m; q)` transferred across the `AddChar` carrier. -/
theorem intKloostermanSum_comm_transfer (q : ℕ) [NeZero q] (m n : ℤ) :
    Int.kloostermanSum m n q = Int.kloostermanSum n m q := by
  rw [intKloostermanSum_eq_addCharKloostermanSum, intKloostermanSum_eq_addCharKloostermanSum,
    AddChar.kloostermanSum_comm]

/-- Complex conjugation invariance of `Int.kloostermanSum m n q`. -/
theorem kloostermanSum_real_conj_eq (m n : ℤ) (q : ℕ) :
    starRingEnd ℂ (Int.kloostermanSum m n q) = Int.kloostermanSum m n q :=
  Int.star_kloostermanSum m n q

/-- Every integer Kloosterman sum has zero imaginary part. -/
theorem im_intKloostermanSum_eq_zero (m n : ℤ) (q : ℕ) :
    (Int.kloostermanSum m n q).im = 0 :=
  Complex.conj_eq_iff_im.mp (kloostermanSum_real_conj_eq m n q)

/-- Every integer Kloosterman sum equals the complex coercion of its real part. -/
theorem ofReal_re_intKloostermanSum (m n : ℤ) (q : ℕ) :
    ((Int.kloostermanSum m n q).re : ℂ) = Int.kloostermanSum m n q :=
  Complex.conj_eq_iff_re.mp (kloostermanSum_real_conj_eq m n q)

/-- Complex conjugation invariance of `AddChar.kloostermanSum ZMod.stdAddChar a b`. -/
theorem conj_addCharKloostermanSum_stdAddChar (q : ℕ) [NeZero q] (a b : ZMod q) :
    starRingEnd ℂ (AddChar.kloostermanSum (ZMod.stdAddChar (N := q)) a b) =
      AddChar.kloostermanSum (ZMod.stdAddChar (N := q)) a b :=
  AddChar.star_kloostermanSum (ZMod.stdAddChar (N := q)) a b

end DualCarrier

/-! ### Section 2: Degenerate-Parameter Reductions to Ramanujan Sums -/

section RamanujanReduction

/-- Degenerate right parameter reduces `AddChar.kloostermanSum ZMod.stdAddChar a 0` to
`ZMod.ramanujanSum q a`. -/
theorem addCharKloostermanSum_zero_right_eq_ramanujanSum (q : ℕ) [NeZero q] (a : ZMod q) :
    AddChar.kloostermanSum (ZMod.stdAddChar (N := q)) a 0 = ZMod.ramanujanSum q a := by
  rw [AddChar.kloostermanSum_def, ZMod.ramanujanSum_eq_sum_units]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp

/-- Degenerate left parameter reduces `AddChar.kloostermanSum ZMod.stdAddChar 0 a` to
`ZMod.ramanujanSum q a`. -/
theorem addCharKloostermanSum_zero_left_eq_ramanujanSum (q : ℕ) [NeZero q] (a : ZMod q) :
    AddChar.kloostermanSum (ZMod.stdAddChar (N := q)) 0 a = ZMod.ramanujanSum q a := by
  rw [AddChar.kloostermanSum_comm, addCharKloostermanSum_zero_right_eq_ramanujanSum]

/-- Degenerate left parameter reduces `Int.kloostermanSum 0 n q` to `ZMod.ramanujanSum q n`. -/
theorem kloostermanSum_zero_left_int_eq_ramanujanSum (q : ℕ) [NeZero q] (n : ℤ) :
    Int.kloostermanSum 0 n q = ZMod.ramanujanSum q (n : ZMod q) := by
  rw [intKloostermanSum_eq_addCharKloostermanSum, Int.cast_zero,
    addCharKloostermanSum_zero_left_eq_ramanujanSum]

/-- Degenerate right parameter reduces `Int.kloostermanSum n 0 q` to `ZMod.ramanujanSum q n`. -/
theorem kloostermanSum_zero_right_int_eq_ramanujanSum (q : ℕ) [NeZero q] (n : ℤ) :
    Int.kloostermanSum n 0 q = ZMod.ramanujanSum q (n : ZMod q) := by
  rw [intKloostermanSum_eq_addCharKloostermanSum, Int.cast_zero,
    addCharKloostermanSum_zero_right_eq_ramanujanSum]

/-- Degenerate left parameter reduces `Int.kloostermanSum 0 (n : ℤ) q` to
`(PaperLib.Nat.ramanujanSum q n : ℂ)`. -/
theorem kloostermanSum_zero_left_eq_natRamanujanSum (q : ℕ) [NeZero q] (n : ℕ) :
    Int.kloostermanSum 0 (n : ℤ) q = (PaperLib.Nat.ramanujanSum q n : ℂ) := by
  rw [Int.kloostermanSum_comm, Int.kloostermanSum_natCast_zero_right_eq_ramanujanSum]

/-- Degenerate left parameter reduces `Int.kloostermanSum 0 (n : ℤ) q` to
`ZMod.ramanujanSum q (n : ZMod q)`. -/
theorem kloostermanSum_zero_left_eq_ramanujanSum (q : ℕ) [NeZero q] (n : ℕ) :
    Int.kloostermanSum 0 (n : ℤ) q = ZMod.ramanujanSum q (n : ZMod q) := by
  rw [kloostermanSum_zero_left_eq_natRamanujanSum,
    _root_.NumberTheory.ExpSumInterop.cast_natRamanujanSum_eq_zmodRamanujanSum]

/-- Degenerate left parameter reduces `Int.kloostermanSum 0 (n : ℤ) q` to
`(ArithmeticFunction.ramanujanSum n q : ℂ)`. -/
theorem kloostermanSum_zero_left_eq_arithmeticFunction_ramanujanSum (q : ℕ) [NeZero q] (n : ℕ) :
    Int.kloostermanSum 0 (n : ℤ) q = (ArithmeticFunction.ramanujanSum n q : ℂ) := by
  rw [kloostermanSum_zero_left_eq_natRamanujanSum,
    _root_.NumberTheory.ExpSumInterop.natRamanujanSum_eq_arithmeticFunction_ramanujanSum]

/-- Double-zero specialization `S(0, 0; q) = φ(q)`. -/
theorem kloostermanSum_zero_zero_eq_totient (q : ℕ) [NeZero q] :
    Int.kloostermanSum 0 0 q = (q.totient : ℂ) := by
  rw [kloostermanSum_zero_left_int_eq_ramanujanSum, Int.cast_zero, ZMod.ramanujanSum_zero]

end RamanujanReduction

/-! ### Section 3: CRT Twisted Multiplicativity Across Both Carriers -/

section CRTMultiplicativity

/-- CRT twisted multiplicativity for `AddChar.kloostermanSum ZMod.stdAddChar` with explicit modular
inverses `qbar₂`, `qbar₁`. -/
private theorem addCharKloostermanSum_stdAddChar_crt {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    {qbar₂ qbar₁ : ℤ} (hcop : q₁.Coprime q₂)
    (h₁ : (q₂ : ℤ) * qbar₂ ≡ 1 [ZMOD (q₁ : ℤ)])
    (h₂ : (q₁ : ℤ) * qbar₁ ≡ 1 [ZMOD (q₂ : ℤ)]) (m n : ℤ) :
    AddChar.kloostermanSum (ZMod.stdAddChar (N := q₁ * q₂)) (m : ZMod (q₁ * q₂))
        (n : ZMod (q₁ * q₂)) =
      AddChar.kloostermanSum (ZMod.stdAddChar (N := q₁)) ((m * qbar₂ : ℤ) : ZMod q₁)
          ((n * qbar₂ : ℤ) : ZMod q₁) *
        AddChar.kloostermanSum (ZMod.stdAddChar (N := q₂)) ((m * qbar₁ : ℤ) : ZMod q₂)
          ((n * qbar₁ : ℤ) : ZMod q₂) := by
  rw [ZMod.kloostermanSum_stdAddChar_eq_intKloostermanSum,
    ZMod.kloostermanSum_stdAddChar_eq_intKloostermanSum,
    ZMod.kloostermanSum_stdAddChar_eq_intKloostermanSum]
  exact Int.kloostermanSum_mul_of_coprime hcop h₁ h₂ m n

/-- Chinese-remainder twisted multiplicativity bridge for `Int.kloostermanSum`:
$S(m, n; q_1 q_2) = S(m \bar{q}_2, n \bar{q}_2; q_1)\,S(m \bar{q}_1, n \bar{q}_1; q_2)$ for
coprime positive moduli $q_1, q_2$ with $q_2 \bar{q}_2 \equiv 1 \pmod{q_1}$ and
$q_1 \bar{q}_1 \equiv 1 \pmod{q_2}$. -/
theorem kloostermanSum_twisted_multiplicativity_bridge {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    {qbar₂ qbar₁ : ℤ} (hcop : q₁.Coprime q₂)
    (h₁ : (q₂ : ℤ) * qbar₂ ≡ 1 [ZMOD (q₁ : ℤ)])
    (h₂ : (q₁ : ℤ) * qbar₁ ≡ 1 [ZMOD (q₂ : ℤ)]) (m n : ℤ) :
    Int.kloostermanSum m n (q₁ * q₂) =
      Int.kloostermanSum (m * qbar₂) (n * qbar₂) q₁ *
        Int.kloostermanSum (m * qbar₁) (n * qbar₁) q₂ := by
  rw [intKloostermanSum_eq_addCharKloostermanSum (q₁ * q₂),
    intKloostermanSum_eq_addCharKloostermanSum q₁,
    intKloostermanSum_eq_addCharKloostermanSum q₂]
  exact addCharKloostermanSum_stdAddChar_crt hcop h₁ h₂ m n

/-- Chinese-remainder twisted multiplicativity for `AddChar.kloostermanSum ZMod.stdAddChar`
expressed using ring inverses `(q₂ : ZMod q₁)⁻¹` and `(q₁ : ZMod q₂)⁻¹`. -/
theorem addCharKloostermanSum_stdAddChar_mul_of_coprime {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (hcop : q₁.Coprime q₂) (m n : ℤ) :
    AddChar.kloostermanSum (ZMod.stdAddChar (N := q₁ * q₂)) (m : ZMod (q₁ * q₂))
        (n : ZMod (q₁ * q₂)) =
      AddChar.kloostermanSum (ZMod.stdAddChar (N := q₁))
          ((m : ZMod q₁) * (q₂ : ZMod q₁)⁻¹) ((n : ZMod q₁) * (q₂ : ZMod q₁)⁻¹) *
        AddChar.kloostermanSum (ZMod.stdAddChar (N := q₂))
          ((m : ZMod q₂) * (q₁ : ZMod q₂)⁻¹) ((n : ZMod q₂) * (q₁ : ZMod q₂)⁻¹) := by
  have h₁ : (q₂ : ℤ) * (Nat.modInvNat q₂ q₁ : ℤ) ≡ 1 [ZMOD (q₁ : ℤ)] := by
    exact_mod_cast Nat.mul_modInvNat_modEq_one hcop.symm
  have h₂ : (q₁ : ℤ) * (Nat.modInvNat q₁ q₂ : ℤ) ≡ 1 [ZMOD (q₂ : ℤ)] := by
    exact_mod_cast Nat.mul_modInvNat_modEq_one hcop
  have hcrt := addCharKloostermanSum_stdAddChar_crt hcop h₁ h₂ m n
  simpa only [Int.cast_mul, Int.cast_natCast, Nat.natCast_modInvNat] using hcrt

end CRTMultiplicativity

/-! ### Section 4: Prime-Power Reduction and Selberg's Identity -/

section PrimePowerAndSelberg

/-- Every fiber of a surjective group homomorphism `f : G →* H` between finite groups has the same
cardinality as the kernel fiber `f⁻¹(1)`, and `∑ x : G, g (f x) = c * ∑ y : H, g y` where
`c * |H| = |G|`. -/
private theorem sum_comp_surjective_monoidHom {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H]
    (f : G →* H) (hf : Function.Surjective f) (g : H → ℂ) :
    ∃ c : ℕ, Fintype.card H * c = Fintype.card G ∧
      (∑ x : G, g (f x)) = (c : ℂ) * ∑ y : H, g y := by
  classical
  let kerFin : Finset G := Finset.univ.filter fun x ↦ f x = 1
  have hcard : ∀ y : H, (Finset.univ.filter fun x : G ↦ f x = y).card = kerFin.card := by
    intro y
    rcases hf y with ⟨x₀, rfl⟩
    refine Finset.card_bij (fun x _ ↦ x₀⁻¹ * x) ?_ ?_ ?_
    · intro x hx
      simp only [kerFin, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [map_mul, map_inv, hx, inv_mul_cancel]
    · intro x₁ _ x₂ _ h
      exact mul_left_cancel h
    · intro z hz
      simp only [kerFin, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine ⟨x₀ * z, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [map_mul, hz, mul_one]
  refine ⟨kerFin.card, ?_, ?_⟩
  · have hsum : Fintype.card G = ∑ y : H, (Finset.univ.filter fun x : G ↦ f x = y).card := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)]
      intro _ _
      exact Finset.mem_univ _
    rw [hsum]
    simp [hcard]
  · calc
      ∑ x : G, g (f x)
          = ∑ y : H, ∑ x ∈ Finset.univ.filter (fun x : G ↦ f x = y), g (f x) :=
              (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
      _ = ∑ y : H, ((kerFin.card : ℂ) * g y) := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            have hconst : ∀ x ∈ Finset.univ.filter (fun x : G ↦ f x = y), g (f x) = g y :=
              fun x hx ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
                rw [hx]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard y, nsmul_eq_mul]
      _ = (kerFin.card : ℂ) * ∑ y : H, g y := by
            rw [Finset.mul_sum]

/-- Prime-power scaling identity: for prime $p$ and $k \ge 2$,
$S(pm, pn; p^k) = p\,S(m, n; p^{k-1})$. -/
theorem intKloostermanSum_prime_pow_mul_self {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (m n : ℤ) :
    Int.kloostermanSum ((p : ℤ) * m) ((p : ℤ) * n) (p ^ k) =
      (p : ℂ) * Int.kloostermanSum m n (p ^ (k - 1)) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ (k - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  -- Step 1: reduce units modulo `p ^ k` surjectively onto units modulo `p ^ (k - 1)`.
  let hdvd : p ^ (k - 1) ∣ p ^ k := pow_dvd_pow p (Nat.sub_le k 1)
  let φ : ZMod (p ^ k) →+* ZMod (p ^ (k - 1)) := ZMod.castHom hdvd (ZMod (p ^ (k - 1)))
  let π : (ZMod (p ^ k))ˣ →* (ZMod (p ^ (k - 1)))ˣ := ZMod.unitsMap hdvd
  have hπ_surj : Function.Surjective π := ZMod.unitsMap_surjective hdvd
  -- Step 2: match each `p ^ k`-summand with the pushed-forward `p ^ (k - 1)`-summand.
  have hterm : ∀ u : (ZMod (p ^ k))ˣ,
      ZMod.stdExpChar (p ^ k)
          ((((p : ℤ) * m : ℤ) : ZMod (p ^ k)) * (u : ZMod (p ^ k)) +
            (((p : ℤ) * n : ℤ) : ZMod (p ^ k)) * (↑u⁻¹ : ZMod (p ^ k))) =
        ZMod.stdExpChar (p ^ (k - 1))
          ((m : ZMod (p ^ (k - 1))) * (π u : ZMod (p ^ (k - 1))) +
            (n : ZMod (p ^ (k - 1))) * (↑(π u)⁻¹ : ZMod (p ^ (k - 1)))) := by
    intro u
    let z : ℤ := m * ((u : ZMod (p ^ k)).val : ℤ) + n * (((↑u⁻¹ : ZMod (p ^ k)).val : ℤ))
    have hpow : p ^ k = p ^ (k - 1) * p := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ]
    have hlhs :
        ((((p : ℤ) * m : ℤ) : ZMod (p ^ k)) * (u : ZMod (p ^ k)) +
          (((p : ℤ) * n : ℤ) : ZMod (p ^ k)) * (↑u⁻¹ : ZMod (p ^ k))) =
        (((p : ℤ) * z : ℤ) : ZMod (p ^ k)) := by
      simp only [z, Int.cast_mul, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
      ring
    have hrhs :
        ((m : ZMod (p ^ (k - 1))) * (π u : ZMod (p ^ (k - 1))) +
          (n : ZMod (p ^ (k - 1))) * (↑(π u)⁻¹ : ZMod (p ^ (k - 1)))) =
        (z : ZMod (p ^ (k - 1))) := by
      have h1 : (π u : ZMod (p ^ (k - 1))) = φ (u : ZMod (p ^ k)) := ZMod.unitsMap_val hdvd u
      have h2 : (↑(π u)⁻¹ : ZMod (p ^ (k - 1))) = φ (↑u⁻¹ : ZMod (p ^ k)) := by
        rw [← map_inv]
        exact ZMod.unitsMap_val hdvd u⁻¹
      rw [h1, h2]
      have hz : (z : ZMod (p ^ k)) =
          (m : ZMod (p ^ k)) * (u : ZMod (p ^ k)) +
            (n : ZMod (p ^ k)) * (↑u⁻¹ : ZMod (p ^ k)) := by
        simp [z]
      have hφz : φ (z : ZMod (p ^ k)) = (z : ZMod (p ^ (k - 1))) := map_intCast φ z
      rw [← hφz, hz, map_add, map_mul, map_mul, map_intCast, map_intCast]
    rw [hlhs, hrhs, ZMod.stdExpChar_intCast, ZMod.stdExpChar_intCast]
    congr 1
    rw [hpow]
    push_cast
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    field_simp [hp0]
  -- Step 3: evaluate the common fiber cardinality `φ(p^k) / φ(p^(k-1)) = p`.
  rw [Int.kloostermanSum_eq_sum, Int.kloostermanSum_eq_sum]
  calc
    ∑ u : (ZMod (p ^ k))ˣ,
        ZMod.stdExpChar (p ^ k)
          ((((p : ℤ) * m : ℤ) : ZMod (p ^ k)) * (u : ZMod (p ^ k)) +
            (((p : ℤ) * n : ℤ) : ZMod (p ^ k)) * (↑u⁻¹ : ZMod (p ^ k)))
        = ∑ u : (ZMod (p ^ k))ˣ,
            ZMod.stdExpChar (p ^ (k - 1))
              ((m : ZMod (p ^ (k - 1))) * (π u : ZMod (p ^ (k - 1))) +
                (n : ZMod (p ^ (k - 1))) * (↑(π u)⁻¹ : ZMod (p ^ (k - 1)))) :=
          Finset.sum_congr rfl fun u _ ↦ hterm u
    _ = (p : ℂ) * ∑ v : (ZMod (p ^ (k - 1)))ˣ,
          ZMod.stdExpChar (p ^ (k - 1))
            ((m : ZMod (p ^ (k - 1))) * (v : ZMod (p ^ (k - 1))) +
              (n : ZMod (p ^ (k - 1))) * (↑v⁻¹ : ZMod (p ^ (k - 1)))) := by
          obtain ⟨c, hcard, hsum⟩ := sum_comp_surjective_monoidHom π hπ_surj
            (fun v ↦ ZMod.stdExpChar (p ^ (k - 1))
              ((m : ZMod (p ^ (k - 1))) * (v : ZMod (p ^ (k - 1))) +
                (n : ZMod (p ^ (k - 1))) * (↑v⁻¹ : ZMod (p ^ (k - 1)))))
          have hc : c = p := by
            rw [ZMod.card_units_eq_totient, ZMod.card_units_eq_totient] at hcard
            have ht1 : (p ^ k).totient = p ^ (k - 1) * (p - 1) :=
              Nat.totient_prime_pow hp (by omega)
            have ht2 : (p ^ (k - 1)).totient = p ^ (k - 2) * (p - 1) :=
              Nat.totient_prime_pow hp (by omega)
            have htot_pos : 0 < (p ^ (k - 1)).totient :=
              Nat.totient_pos.mpr (pow_pos hp.pos _)
            have htot_mul : (p ^ k).totient = (p ^ (k - 1)).totient * p := by
              rw [ht1, ht2]
              have hexp : p ^ (k - 1) = p ^ (k - 2) * p := by
                have hk1 : k - 1 = (k - 2) + 1 := by omega
                rw [hk1, pow_succ]
              rw [hexp]
              ring
            rw [htot_mul] at hcard
            exact Nat.eq_of_mul_eq_mul_left htot_pos hcard
          rw [hsum, hc]

/-- Unit translation by a square-zero element `s : ZMod N` (`s * s = 0`) on `(ZMod N)ˣ`. -/
private def shiftUnitZMod {N : ℕ} (s : ZMod N) (hs : s * s = 0) (u : (ZMod N)ˣ) : (ZMod N)ˣ :=
  have hprod : ((u : ZMod N) + s) * ((↑u⁻¹ : ZMod N) - s * (↑u⁻¹ : ZMod N) ^ 2) = 1 := by
    have hu : (u : ZMod N) * (↑u⁻¹ : ZMod N) = 1 := u.val_inv
    calc
      ((u : ZMod N) + s) * ((↑u⁻¹ : ZMod N) - s * (↑u⁻¹ : ZMod N) ^ 2)
          = (u : ZMod N) * (↑u⁻¹ : ZMod N) +
              s * (↑u⁻¹ : ZMod N) * (1 - (u : ZMod N) * (↑u⁻¹ : ZMod N)) -
              (s * s) * (↑u⁻¹ : ZMod N) ^ 2 := by ring
      _ = 1 := by rw [hu, hs]; ring
  { val := (u : ZMod N) + s
    inv := (↑u⁻¹ : ZMod N) - s * (↑u⁻¹ : ZMod N) ^ 2
    val_inv := hprod
    inv_val := mul_comm _ ((u : ZMod N) + s) ▸ hprod }

/-- Prime-power vanishing identity: for prime $p$, $k \ge 2$, and any $r \in \mathbb{Z}$,
$S(1, pr; p^k) = 0$. -/
theorem intKloostermanSum_one_mul_prime_eq_zero {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (r : ℤ) :
    Int.kloostermanSum 1 ((p : ℤ) * r) (p ^ k) = 0 := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  -- Step 1: set `z = p^(k-1) mod p^k` (`z^2 = 0` and `p * z = 0`) and form the shift bijection.
  let z : ZMod (p ^ k) := ((p ^ (k - 1) : ℕ) : ZMod (p ^ k))
  have hzz : z * z = 0 := by
    change ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) * ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) = 0
    rw [← Nat.cast_mul, ← pow_add, ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow p (by omega)
  have hneg_zz : (-z) * (-z) = 0 := by
    rw [neg_mul_neg]
    exact hzz
  have hpz : (p : ZMod (p ^ k)) * z = 0 := by
    change (p : ZMod (p ^ k)) * ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) = 0
    rw [← Nat.cast_mul, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k), ZMod.natCast_self]
  let e : (ZMod (p ^ k))ˣ ≃ (ZMod (p ^ k))ˣ :=
    { toFun := shiftUnitZMod z hzz
      invFun := shiftUnitZMod (-z) hneg_zz
      left_inv := fun u ↦ by ext; dsimp [shiftUnitZMod]; ring
      right_inv := fun u ↦ by ext; dsimp [shiftUnitZMod]; ring }
  -- Step 2: reindex the Kloosterman sum by `e` to pull out the factor `stdExpChar (p^k) z`.
  have hshift :
      Int.kloostermanSum 1 ((p : ℤ) * r) (p ^ k) =
        Int.kloostermanSum 1 ((p : ℤ) * r) (p ^ k) * ZMod.stdExpChar (p ^ k) z := by
    rw [Int.kloostermanSum_eq_sum, Finset.sum_mul]
    symm
    refine Fintype.sum_equiv e _ _ fun u ↦ ?_
    rw [← ZMod.stdExpChar_add]
    congr 1
    have h1 : (e u : ZMod (p ^ k)) = (u : ZMod (p ^ k)) + z := rfl
    have h2 : (↑(e u)⁻¹ : ZMod (p ^ k)) =
        (↑u⁻¹ : ZMod (p ^ k)) - z * (↑u⁻¹ : ZMod (p ^ k)) ^ 2 := rfl
    rw [h1, h2]
    push_cast
    calc
      (1 : ZMod (p ^ k)) * (u : ZMod (p ^ k)) +
          (p : ZMod (p ^ k)) * (r : ZMod (p ^ k)) * (↑u⁻¹ : ZMod (p ^ k)) + z
          = (1 : ZMod (p ^ k)) * ((u : ZMod (p ^ k)) + z) +
              (p : ZMod (p ^ k)) * (r : ZMod (p ^ k)) *
                ((↑u⁻¹ : ZMod (p ^ k)) - z * (↑u⁻¹ : ZMod (p ^ k)) ^ 2) +
              ((p : ZMod (p ^ k)) * z) * (r : ZMod (p ^ k)) * (↑u⁻¹ : ZMod (p ^ k)) ^ 2 := by ring
      _ = (1 : ZMod (p ^ k)) * ((u : ZMod (p ^ k)) + z) +
            (p : ZMod (p ^ k)) * (r : ZMod (p ^ k)) *
              ((↑u⁻¹ : ZMod (p ^ k)) - z * (↑u⁻¹ : ZMod (p ^ k)) ^ 2) := by
          rw [hpz]; ring
  -- Step 3: show `stdExpChar (p^k) z = exp(2πi / p) ≠ 1` and cancel.
  have hζ_ne : ZMod.stdExpChar (p ^ k) z ≠ 1 := by
    rw [ZMod.stdExpChar_natCast, CircleMethod.stdExp_eq_circleExp]
    have hpow : ((p ^ (k - 1) : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ) = 1 / (p : ℝ) := by
      have hk1 : p ^ k = p ^ (k - 1) * p := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ]
      rw [hk1]
      push_cast
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hpk0 : (p : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ hp0
      field_simp [hp0, hpk0]
    rw [hpow]
    intro h
    have h1 : Complex.exp ((2 * Real.pi * (1 / (p : ℝ)) : ℝ) * Complex.I) = 1 := by
      simpa [Circle.coe_exp] using h
    rcases Complex.exp_eq_one_iff.mp h1 with ⟨t, ht⟩
    have him : 2 * Real.pi * (1 / (p : ℝ)) = (t : ℝ) * (2 * Real.pi) := by
      have := congr_arg Complex.im ht
      simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.intCast_re, Complex.intCast_im] using this
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have ht1 : (t : ℝ) = 1 / (p : ℝ) := by
      have : (t : ℝ) * (2 * Real.pi) = (1 / (p : ℝ)) * (2 * Real.pi) := by linarith
      exact mul_right_cancel₀ hpi this
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hgt : (0 : ℝ) < (t : ℝ) := by
      rw [ht1]
      positivity
    have hlt : (t : ℝ) < 1 := by
      rw [ht1, div_lt_one (by positivity : (0 : ℝ) < p)]
      linarith
    have ht_pos : 0 < t := by exact_mod_cast hgt
    have ht_lt : t < 1 := by exact_mod_cast hlt
    omega
  have hmul : Int.kloostermanSum 1 ((p : ℤ) * r) (p ^ k) * (1 - ZMod.stdExpChar (p ^ k) z) = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hζ_ne.symm)

/-- Divisors of `p * g` when `g` divides a power of a prime `p`: they split disjointly into `1`
and `p * d'` for `d' ∣ g`. -/
private theorem divisors_prime_mul_of_dvd_pow {p k g : ℕ} (hp : p.Prime) (hg : g ∣ p ^ k) :
    (p * g).divisors = insert 1 (g.divisors.image (p * ·)) := by
  obtain ⟨e, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp hg
  have hpe_ne : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
  have hppe_ne : p * p ^ e ≠ 0 := mul_ne_zero hp.ne_zero hpe_ne
  ext d
  simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_image, ne_eq, hppe_ne, hpe_ne,
    not_false_eq_true, and_true]
  constructor
  · intro hd
    have hd' : d ∣ p ^ (e + 1) := by simpa [pow_succ'] using hd
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd'
    rcases j with _ | j
    · left
      simp
    · right
      refine ⟨p ^ j, pow_dvd_pow p (by omega), ?_⟩
      rw [pow_succ']
  · rintro (rfl | ⟨d', hd', rfl⟩)
    · exact one_dvd _
    · exact Nat.mul_dvd_mul_left p hd'

/-- Prime-modulus Selberg identity when `p` divides both arguments `m = p * m'` and
`n = p * n'`. -/
private theorem kloostermanSum_selberg_prime_dvd {p : ℕ} (hp : p.Prime) (m' n' : ℤ) :
    Int.kloostermanSum ((p : ℤ) * m') ((p : ℤ) * n') (p ^ 1) =
      ∑ d ∈ (Nat.gcd (Nat.gcd ((p : ℤ) * m').natAbs ((p : ℤ) * n').natAbs) (p ^ 1)).divisors,
        (d : ℂ) *
          Int.kloostermanSum 1 (((p : ℤ) * m') * ((p : ℤ) * n') / ((d : ℤ) ^ 2)) (p ^ 1 / d) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hgcd : Nat.gcd (Nat.gcd ((p : ℤ) * m').natAbs ((p : ℤ) * n').natAbs) (p ^ 1) = p := by
    have hd1 : p ∣ ((p : ℤ) * m').natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact dvd_mul_right p _
    have hd2 : p ∣ ((p : ℤ) * n').natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact dvd_mul_right p _
    rw [pow_one]
    exact Nat.gcd_eq_right (Nat.dvd_gcd hd1 hd2)
  rw [hgcd, hp.divisors, Finset.sum_pair hp.ne_one.symm]
  have h00 : Int.kloostermanSum ((p : ℤ) * m') ((p : ℤ) * n') (p ^ 1) =
      Int.kloostermanSum 0 0 p := by
    rw [pow_one]
    exact Int.kloostermanSum_congr
      (Int.modEq_zero_iff_dvd.mpr ⟨m', rfl⟩)
      (Int.modEq_zero_iff_dvd.mpr ⟨n', rfl⟩)
  have h10 :
      Int.kloostermanSum 1 (((p : ℤ) * m') * ((p : ℤ) * n') / (1 : ℤ) ^ 2) (p ^ 1 / 1) =
        Int.kloostermanSum 1 0 p := by
    simp only [one_pow, Int.ediv_one, pow_one, Nat.div_one]
    exact Int.kloostermanSum_congr rfl
      (Int.modEq_zero_iff_dvd.mpr ⟨m' * ((p : ℤ) * n'), by ring⟩)
  have h11 :
      Int.kloostermanSum 1 (((p : ℤ) * m') * ((p : ℤ) * n') / (p : ℤ) ^ 2) (p ^ 1 / p) = 1 := by
    rw [pow_one, Nat.div_self hp.pos]
    simp [Int.kloostermanSum_eq_sum]
  simp only [Nat.cast_one]
  rw [h00, h10, h11, kloostermanSum_zero_zero_eq_totient,
    kloostermanSum_zero_right_int_eq_ramanujanSum, Int.cast_one, ZMod.ramanujanSum_prime]
  simp only [one_ne_zero, ↓reduceIte, Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
  ring

/-- Prime-power Selberg identity when `p` does not divide the left argument `m`. -/
private theorem kloostermanSum_selberg_prime_pow_of_not_dvd_left {p k : ℕ} (hp : p.Prime)
    {m n : ℤ} (hm : ¬ (p : ℤ) ∣ m) :
    Int.kloostermanSum m n (p ^ (k + 1)) =
      ∑ d ∈ (Nat.gcd (Nat.gcd m.natAbs n.natAbs) (p ^ (k + 1))).divisors,
        (d : ℂ) * Int.kloostermanSum 1 (m * n / ((d : ℤ) ^ 2)) (p ^ (k + 1) / d) := by
  have hcop_m : Nat.Coprime m.natAbs (p ^ (k + 1)) := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm.pow_right (k + 1)
    intro hpm
    exact hm (Int.natCast_dvd.mpr hpm)
  have hgcd : Nat.gcd (Nat.gcd m.natAbs n.natAbs) (p ^ (k + 1)) = 1 := by
    have hdvd : Nat.gcd (Nat.gcd m.natAbs n.natAbs) (p ^ (k + 1)) ∣
        Nat.gcd m.natAbs (p ^ (k + 1)) :=
      Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
        (Nat.gcd_dvd_right _ _)
    rw [hcop_m.gcd_eq_one] at hdvd
    exact Nat.eq_one_of_dvd_one hdvd
  rw [hgcd]
  simp only [Nat.divisors_one, Finset.sum_singleton, Nat.cast_one, one_mul, one_pow,
    Int.ediv_one, Nat.div_one]
  have hswap := Int.kloostermanSum_mul_unit_swap hcop_m 1 n
  simpa [one_mul, mul_comm] using hswap

/-- **Selberg's identity for prime powers**: for any prime $p$, $k \in \mathbb{N}$, and
$m, n \in \mathbb{Z}$,
$S(m, n; p^k) = \sum_{d \mid \gcd(|m|, |n|, p^k)} d\,S(1, mn / d^2; p^k / d)$. -/
theorem kloostermanSum_selberg_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) (m n : ℤ) :
    Int.kloostermanSum m n (p ^ k) =
      ∑ d ∈ (Nat.gcd (Nat.gcd m.natAbs n.natAbs) (p ^ k)).divisors,
        (d : ℂ) * Int.kloostermanSum 1 (m * n / ((d : ℤ) ^ 2)) (p ^ k / d) := by
  induction k generalizing m n with
  | zero =>
    simp [Int.kloostermanSum_eq_sum]
  | succ k ih =>
    by_cases hm : (p : ℤ) ∣ m
    · by_cases hn : (p : ℤ) ∣ n
      · rcases hm with ⟨m', rfl⟩
        rcases hn with ⟨n', rfl⟩
        cases k with
        | zero =>
          exact kloostermanSum_selberg_prime_dvd hp m' n'
        | succ k' =>
          have hk2 : 2 ≤ k' + 2 := by omega
          rw [intKloostermanSum_prime_pow_mul_self hp hk2 m' n']
          have hsub : k' + 2 - 1 = k' + 1 := by omega
          rw [hsub, ih m' n', Finset.mul_sum]
          set g' : ℕ := Nat.gcd (Nat.gcd m'.natAbs n'.natAbs) (p ^ (k' + 1))
          have hg_eq :
              Nat.gcd (Nat.gcd ((p : ℤ) * m').natAbs ((p : ℤ) * n').natAbs) (p ^ (k' + 2)) =
                p * g' := by
            simp only [g', Int.natAbs_mul, Int.natAbs_natCast, pow_succ']
            rw [Nat.gcd_mul_left, Nat.gcd_mul_left]
          rw [hg_eq, divisors_prime_mul_of_dvd_pow hp (Nat.gcd_dvd_right _ _)]
          have h1_not_mem : (1 : ℕ) ∉ g'.divisors.image (p * ·) := by
            simp only [Finset.mem_image, not_exists, not_and]
            intro d' hd'_mem hd'
            have hle : p ≤ p * d' :=
              Nat.le_mul_of_pos_right p (Nat.pos_of_mem_divisors hd'_mem)
            have hp2 := hp.two_le
            omega
          rw [Finset.sum_insert h1_not_mem]
          have hterm1 :
              ((1 : ℕ) : ℂ) * Int.kloostermanSum 1
                  (((p : ℤ) * m') * ((p : ℤ) * n') / (((1 : ℕ) : ℤ) ^ 2))
                  (p ^ (k' + 1 + 1) / 1) = 0 := by
            simp only [Nat.cast_one, one_mul, one_pow, Int.ediv_one, Nat.div_one]
            have hfac :
                ((p : ℤ) * m') * ((p : ℤ) * n') = (p : ℤ) * ((p : ℤ) * m' * n') := by ring
            rw [hfac]
            exact intKloostermanSum_one_mul_prime_eq_zero hp hk2 ((p : ℤ) * m' * n')
          rw [hterm1, zero_add, Finset.sum_image (fun x _ y _ hxy ↦
            Nat.eq_of_mul_eq_mul_left hp.pos hxy)]
          refine Finset.sum_congr rfl fun d' _ ↦ ?_
          have hdiv_int :
              ((p : ℤ) * m') * ((p : ℤ) * n') / (((p * d' : ℕ) : ℤ) ^ 2) =
                m' * n' / ((d' : ℤ) ^ 2) := by
            have hnum : ((p : ℤ) * m') * ((p : ℤ) * n') = (p : ℤ) ^ 2 * (m' * n') := by ring
            have hden : (((p * d' : ℕ) : ℤ) ^ 2) = (p : ℤ) ^ 2 * (d' : ℤ) ^ 2 := by
              push_cast; ring
            rw [hnum, hden]
            exact Int.mul_ediv_mul_of_pos _ _ (pow_pos (Nat.cast_pos.mpr hp.pos) 2)
          have hdiv_nat : p ^ (k' + 2) / (p * d') = p ^ (k' + 1) / d' := by
            rw [pow_succ', Nat.mul_div_mul_left _ _ hp.pos]
          rw [hdiv_int, hdiv_nat]
          push_cast
          ring
      · rw [Int.kloostermanSum_comm, kloostermanSum_selberg_prime_pow_of_not_dvd_left hp hn,
          Nat.gcd_comm m.natAbs n.natAbs, mul_comm m n]
    · exact kloostermanSum_selberg_prime_pow_of_not_dvd_left hp hm

/-- Any integer `a` admitting a modular inverse modulo `c` (`b * a ≡ 1 [ZMOD c]`) satisfies
`Nat.Coprime a.natAbs c`. -/
private lemma coprime_natAbs_of_mul_modEq_one {a b : ℤ} {c : ℕ}
    (h : b * a ≡ 1 [ZMOD (c : ℤ)]) : Nat.Coprime a.natAbs c := by
  rcases Int.modEq_iff_dvd.mp h.symm with ⟨t, ht⟩
  have hc : IsCoprime a (c : ℤ) := ⟨b, -t, by linarith⟩
  simpa [Int.gcd] using Int.isCoprime_iff_gcd_eq_one.mp hc

/-- Multiplicative step for Selberg's identity across coprime positive moduli `c₁`, `c₂`. -/
private theorem kloostermanSum_selberg_mul_of_coprime {c₁ c₂ : ℕ} (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (hcop : c₁.Coprime c₂)
    (ih₁ : ∀ m n : ℤ, Int.kloostermanSum m n c₁ =
      ∑ d ∈ (Nat.gcd (Nat.gcd m.natAbs n.natAbs) c₁).divisors,
        (d : ℂ) * Int.kloostermanSum 1 (m * n / ((d : ℤ) ^ 2)) (c₁ / d))
    (ih₂ : ∀ m n : ℤ, Int.kloostermanSum m n c₂ =
      ∑ d ∈ (Nat.gcd (Nat.gcd m.natAbs n.natAbs) c₂).divisors,
        (d : ℂ) * Int.kloostermanSum 1 (m * n / ((d : ℤ) ^ 2)) (c₂ / d))
    (m n : ℤ) :
    Int.kloostermanSum m n (c₁ * c₂) =
      ∑ d ∈ (Nat.gcd (Nat.gcd m.natAbs n.natAbs) (c₁ * c₂)).divisors,
        (d : ℂ) * Int.kloostermanSum 1 (m * n / ((d : ℤ) ^ 2)) (c₁ * c₂ / d) := by
  -- Step 1: set up modular inverses and split `S(m, n; c₁ * c₂)` via CRT multiplicativity.
  let qbar₂ : ℤ := (Nat.modInvNat c₂ c₁ : ℤ)
  let qbar₁ : ℤ := (Nat.modInvNat c₁ c₂ : ℤ)
  have h₁ : (c₂ : ℤ) * qbar₂ ≡ 1 [ZMOD (c₁ : ℤ)] := by
    simpa [qbar₂, Nat.cast_mul, Nat.cast_one] using
      Int.natCast_modEq_iff.mpr (Nat.mul_modInvNat_modEq_one hcop.symm)
  have h₂ : (c₁ : ℤ) * qbar₁ ≡ 1 [ZMOD (c₂ : ℤ)] := by
    simpa [qbar₁, Nat.cast_mul, Nat.cast_one] using
      Int.natCast_modEq_iff.mpr (Nat.mul_modInvNat_modEq_one hcop)
  have hcop_qbar₂ : Nat.Coprime qbar₂.natAbs c₁ := coprime_natAbs_of_mul_modEq_one h₁
  have hcop_qbar₁ : Nat.Coprime qbar₁.natAbs c₂ := coprime_natAbs_of_mul_modEq_one h₂
  set g₁ : ℕ := Nat.gcd (Nat.gcd m.natAbs n.natAbs) c₁
  set g₂ : ℕ := Nat.gcd (Nat.gcd m.natAbs n.natAbs) c₂
  have hgcd₁ : Nat.gcd (Nat.gcd (m * qbar₂).natAbs (n * qbar₂).natAbs) c₁ = g₁ := by
    simp only [g₁, Int.natAbs_mul]
    rw [Nat.gcd_mul_right, hcop_qbar₂.gcd_mul_right_cancel]
  have hgcd₂ : Nat.gcd (Nat.gcd (m * qbar₁).natAbs (n * qbar₁).natAbs) c₂ = g₂ := by
    simp only [g₂, Int.natAbs_mul]
    rw [Nat.gcd_mul_right, hcop_qbar₁.gcd_mul_right_cancel]
  have hgcd_mul : Nat.gcd (Nat.gcd m.natAbs n.natAbs) (c₁ * c₂) = g₁ * g₂ :=
    hcop.gcd_mul _
  have hcop_g : g₁.Coprime g₂ :=
    (hcop.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right (Nat.gcd_dvd_right _ _)
  rw [Int.kloostermanSum_mul_of_coprime hcop h₁ h₂ m n, ih₁, ih₂, hgcd₁, hgcd₂, hgcd_mul,
    Finset.sum_mul_sum, ← Finset.sum_product']
  -- Step 2: biject divisor pairs `(d₁, d₂)` onto divisors `d = d₁ * d₂` of `g₁ * g₂`.
  refine Finset.sum_bij (fun p _ ↦ p.1 * p.2) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Nat.mem_divisors] at hp
    rw [Nat.mem_divisors]
    exact ⟨Nat.mul_dvd_mul hp.1.1 hp.2.1, mul_ne_zero hp.1.2 hp.2.2⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_product, Nat.mem_divisors] at hp₁ hp₂
    have hd1 : p₁.1 ∣ p₂.1 :=
      ((hcop_g.coprime_dvd_left hp₁.1.1).coprime_dvd_right hp₂.2.1).dvd_of_dvd_mul_right
        ⟨p₁.2, heq.symm⟩
    have hd1' : p₂.1 ∣ p₁.1 :=
      ((hcop_g.coprime_dvd_left hp₂.1.1).coprime_dvd_right hp₁.2.1).dvd_of_dvd_mul_right
        ⟨p₂.2, heq⟩
    have hfst : p₁.1 = p₂.1 := Nat.dvd_antisymm hd1 hd1'
    have hp1_pos : 0 < p₁.1 := Nat.pos_of_dvd_of_pos hp₁.1.1 (Nat.pos_of_ne_zero hp₁.1.2)
    have hsnd : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left hp1_pos (hfst ▸ heq)
    exact Prod.ext hfst hsnd
  · intro d hd
    rw [Nat.mem_divisors] at hd
    refine ⟨(Nat.gcd d g₁, Nat.gcd d g₂), ?_, ?_⟩
    · simp only [Finset.mem_product, Nat.mem_divisors]
      have hg1_ne : g₁ ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_right _ (by omega))
      have hg2_ne : g₂ ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_right _ (by omega))
      exact ⟨⟨Nat.gcd_dvd_right _ _, hg1_ne⟩, ⟨Nat.gcd_dvd_right _ _, hg2_ne⟩⟩
    · exact (hcop_g.gcd_mul d).symm.trans (Nat.gcd_eq_left hd.1)
  -- Step 3: recombine the Kloosterman factors via squared-inverse CRT multiplicativity.
  · intro ⟨d₁, d₂⟩ hp
    simp only [Finset.mem_product, Nat.mem_divisors] at hp
    have hd₁_c₁ : d₁ ∣ c₁ := dvd_trans hp.1.1 (Nat.gcd_dvd_right _ _)
    have hd₂_c₂ : d₂ ∣ c₂ := dvd_trans hp.2.1 (Nat.gcd_dvd_right _ _)
    have hd₁_m : (d₁ : ℤ) ∣ m := Int.natCast_dvd.mpr
      (dvd_trans hp.1.1 (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)))
    have hd₁_n : (d₁ : ℤ) ∣ n := Int.natCast_dvd.mpr
      (dvd_trans hp.1.1 (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)))
    have hd₂_m : (d₂ : ℤ) ∣ m := Int.natCast_dvd.mpr
      (dvd_trans hp.2.1 (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)))
    have hd₂_n : (d₂ : ℤ) ∣ n := Int.natCast_dvd.mpr
      (dvd_trans hp.2.1 (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)))
    have hcop_d : d₁.Coprime d₂ :=
      (hcop_g.coprime_dvd_left hp.1.1).coprime_dvd_right hp.2.1
    have hd12_m : ((d₁ * d₂ : ℕ) : ℤ) ∣ m := by
      rw [Int.natCast_dvd]
      exact hcop_d.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp hd₁_m) (Int.natCast_dvd.mp hd₂_m)
    have hd12_n : ((d₁ * d₂ : ℕ) : ℤ) ∣ n := by
      rw [Int.natCast_dvd]
      exact hcop_d.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp hd₁_n) (Int.natCast_dvd.mp hd₂_n)
    have hd12_sq_mn : (((d₁ * d₂ : ℕ) : ℤ) ^ 2) ∣ m * n := by
      rw [sq]
      exact mul_dvd_mul hd12_m hd12_n
    set M : ℤ := m * n / (((d₁ * d₂ : ℕ) : ℤ) ^ 2)
    have hmn_eq : m * n = M * (((d₁ * d₂ : ℕ) : ℤ) ^ 2) := (Int.ediv_mul_cancel hd12_sq_mn).symm
    have hd₁_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos hd₁_c₁ (by omega)
    have hd₂_pos : 0 < d₂ := Nat.pos_of_dvd_of_pos hd₂_c₂ (by omega)
    have harg₁ : m * qbar₂ * (n * qbar₂) / ((d₁ : ℤ) ^ 2) = M * ((d₂ : ℤ) * qbar₂) ^ 2 := by
      have hnum : m * qbar₂ * (n * qbar₂) = (d₁ : ℤ) ^ 2 * (M * ((d₂ : ℤ) * qbar₂) ^ 2) := by
        have hmul : m * qbar₂ * (n * qbar₂) = (m * n) * qbar₂ ^ 2 := by ring
        rw [hmul, hmn_eq]
        push_cast
        ring
      rw [hnum]
      exact Int.mul_ediv_cancel_left _ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hd₁_pos.ne'))
    have harg₂ : m * qbar₁ * (n * qbar₁) / ((d₂ : ℤ) ^ 2) = M * ((d₁ : ℤ) * qbar₁) ^ 2 := by
      have hnum : m * qbar₁ * (n * qbar₁) = (d₂ : ℤ) ^ 2 * (M * ((d₁ : ℤ) * qbar₁) ^ 2) := by
        have hmul : m * qbar₁ * (n * qbar₁) = (m * n) * qbar₁ ^ 2 := by ring
        rw [hmul, hmn_eq]
        push_cast
        ring
      rw [hnum]
      exact Int.mul_ediv_cancel_left _ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hd₂_pos.ne'))
    have hdiv_c : c₁ * c₂ / (d₁ * d₂) = (c₁ / d₁) * (c₂ / d₂) :=
      Nat.mul_div_mul_comm hd₁_c₁ hd₂_c₂
    have hcop_q : (c₁ / d₁).Coprime (c₂ / d₂) :=
      (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hd₁_c₁)).coprime_dvd_right
        (Nat.div_dvd_of_dvd hd₂_c₂)
    have hq₁ : ((c₂ / d₂ : ℕ) : ℤ) * ((d₂ : ℤ) * qbar₂) ≡ 1 [ZMOD ((c₁ / d₁ : ℕ) : ℤ)] := by
      have hmul : ((c₂ / d₂ : ℕ) : ℤ) * ((d₂ : ℤ) * qbar₂) = (c₂ : ℤ) * qbar₂ := by
        rw [← mul_assoc]
        congr 1
        exact_mod_cast Nat.div_mul_cancel hd₂_c₂
      rw [hmul]
      exact h₁.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.div_dvd_of_dvd hd₁_c₁))
    have hq₂ : ((c₁ / d₁ : ℕ) : ℤ) * ((d₁ : ℤ) * qbar₁) ≡ 1 [ZMOD ((c₂ / d₂ : ℕ) : ℤ)] := by
      have hmul : ((c₁ / d₁ : ℕ) : ℤ) * ((d₁ : ℤ) * qbar₁) = (c₁ : ℤ) * qbar₁ := by
        rw [← mul_assoc]
        congr 1
        exact_mod_cast Nat.div_mul_cancel hd₁_c₁
      rw [hmul]
      exact h₂.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.div_dvd_of_dvd hd₂_c₂))
    have hfac := Int.kloostermanSum_mul_of_coprime_sq hcop_q hq₁ hq₂ 1 M
    rw [harg₁, harg₂, hdiv_c]
    push_cast
    calc
      (d₁ : ℂ) * Int.kloostermanSum 1 (M * ((d₂ : ℤ) * qbar₂) ^ 2) (c₁ / d₁) *
          ((d₂ : ℂ) * Int.kloostermanSum 1 (M * ((d₁ : ℤ) * qbar₁) ^ 2) (c₂ / d₂))
          = (d₁ : ℂ) * (d₂ : ℂ) *
              (Int.kloostermanSum 1 (M * ((d₂ : ℤ) * qbar₂) ^ 2) (c₁ / d₁) *
                Int.kloostermanSum 1 (M * ((d₁ : ℤ) * qbar₁) ^ 2) (c₂ / d₂)) := by ring
      _ = (d₁ : ℂ) * (d₂ : ℂ) * Int.kloostermanSum 1 M (c₁ / d₁ * (c₂ / d₂)) := by rw [← hfac]

/-- **Selberg's identity for general moduli**: for every modulus $c \ge 1$ and
$m, n \in \mathbb{Z}$,
$S(m, n; c) = \sum_{d \mid \gcd(|m|, |n|, c)} d\,S(1, mn / d^2; c / d)$. -/
theorem kloostermanSum_selberg {c : ℕ} (hc : 1 ≤ c) (m n : ℤ) :
    Int.kloostermanSum m n c =
      ∑ d ∈ (Nat.gcd (Nat.gcd m.natAbs n.natAbs) c).divisors,
        (d : ℂ) * Int.kloostermanSum 1 (m * n / ((d : ℤ) ^ 2)) (c / d) := by
  revert hc m n
  refine Nat.recOnPosPrimePosCoprime
    (motive := fun c ↦ 1 ≤ c → ∀ m n : ℤ, Int.kloostermanSum m n c =
      ∑ d ∈ (Nat.gcd (Nat.gcd m.natAbs n.natAbs) c).divisors,
        (d : ℂ) * Int.kloostermanSum 1 (m * n / ((d : ℤ) ^ 2)) (c / d))
    ?_ ?_ ?_ ?_ c
  · intro p k hp _ _ m n
    exact kloostermanSum_selberg_prime_pow hp k m n
  · intro h0
    omega
  · intro _ m n
    simpa [pow_zero] using kloostermanSum_selberg_prime_pow Nat.prime_two 0 m n
  · intro a b ha hb hcop iha ihb _ m n
    exact kloostermanSum_selberg_mul_of_coprime (by omega) (by omega) hcop
      (iha (by omega)) (ihb (by omega)) m n

end PrimePowerAndSelberg

/-! ### Section 5: Concrete Non-Degenerate Examples -/

section Examples

private lemma intKloostermanSum_one_one_two : Int.kloostermanSum 1 1 2 = 1 := by
  rw [Int.kloostermanSum_eq_sum]
  have hcard : (Finset.univ : Finset (ZMod 2)ˣ) = {1} := by decide
  rw [hcard, Finset.sum_singleton]
  have h0 : ((1 : ZMod 2) + (1 : ZMod 2)) = 0 := by decide
  simp [h0]

private lemma intKloostermanSum_two_two_four : Int.kloostermanSum 2 2 4 = 2 := by
  have h := intKloostermanSum_prime_pow_mul_self Nat.prime_two (k := 2) le_rfl 1 1
  simpa [intKloostermanSum_one_one_two] using h

-- Concrete Ramanujan-Kloosterman bridge check at composite modulus `q = 6`, `n = 2`.
example :
    Int.kloostermanSum 0 2 6 = -1 ∧
      AddChar.kloostermanSum (ZMod.stdAddChar (N := 6)) 0 2 = -1 ∧
      ZMod.ramanujanSum 6 (2 : ZMod 6) = -1 ∧
      PaperLib.Nat.ramanujanSum 6 2 = -1 ∧
      ArithmeticFunction.ramanujanSum 2 6 = -1 := by
  have hnat : PaperLib.Nat.ramanujanSum 6 2 = -1 := by
    have h2 : PaperLib.Nat.ramanujanSum 2 2 = 1 := by
      have := Nat.ramanujanSum_prime_pow_eq Nat.prime_two (k := 1) (n := 2) le_rfl
      simpa using this
    have h3 : PaperLib.Nat.ramanujanSum 3 2 = -1 := by
      have := Nat.ramanujanSum_prime_pow_eq Nat.prime_three (k := 1) (n := 2) le_rfl
      simpa using this
    have hmul := _root_.NumberTheory.ExpSumInterop.natRamanujanSum_mul_of_coprime
      (by decide : Nat.Coprime 2 3) 2
    rw [show (2 : ℕ) * 3 = 6 by norm_num, h2, h3] at hmul
    simpa using hmul
  have hk : Int.kloostermanSum 0 2 6 = -1 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, kloostermanSum_zero_left_eq_natRamanujanSum, hnat]
    norm_num
  have hadd : AddChar.kloostermanSum (ZMod.stdAddChar (N := 6)) 0 2 = -1 := by
    have := intKloostermanSum_eq_addCharKloostermanSum 6 0 2
    simpa [hk] using this.symm
  have hzmod : ZMod.ramanujanSum 6 (2 : ZMod 6) = -1 := by
    have := kloostermanSum_zero_left_eq_ramanujanSum 6 2
    simpa [hk] using this.symm
  have harith : ArithmeticFunction.ramanujanSum 2 6 = -1 := by
    rw [← _root_.NumberTheory.ExpSumInterop.natRamanujanSum_eq_arithmeticFunction_ramanujanSum,
      hnat]
  exact ⟨hk, hadd, hzmod, hnat, harith⟩

-- Concrete prime-power modulus `4 = 2^2` checks: `S(2, 2; 4) = 2`, `S(2, 0; 4) = -2`,
-- `S(1, 2; 4) = 0`.
example :
    Int.kloostermanSum 2 2 4 = 2 ∧
      Int.kloostermanSum 2 0 4 = -2 ∧
      Int.kloostermanSum 1 2 4 = 0 := by
  have h102 : Int.kloostermanSum 1 0 2 = -1 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [kloostermanSum_zero_right_int_eq_ramanujanSum, Int.cast_one, ZMod.ramanujanSum_prime]
    simp
  have h204 : Int.kloostermanSum 2 0 4 = -2 := by
    have h := intKloostermanSum_prime_pow_mul_self Nat.prime_two (k := 2) le_rfl 1 0
    simpa [h102] using h
  have h124 : Int.kloostermanSum 1 2 4 = 0 := by
    have h := intKloostermanSum_one_mul_prime_eq_zero Nat.prime_two (k := 2) le_rfl 1
    simpa using h
  exact ⟨intKloostermanSum_two_two_four, h204, h124⟩

-- Concrete CRT and Selberg checks at composite moduli `6 = 2 * 3` and `12 = 4 * 3`.
example :
    Int.kloostermanSum 1 1 6 = -1 ∧ Int.kloostermanSum 2 2 12 = -2 := by
  have h223 : Int.kloostermanSum 2 2 3 = -1 := by
    have hadd := Int.kloostermanSum_eq_sum 2 2 3
    have hram : ZMod.ramanujanSum 3 (1 : ZMod 3) = -1 := by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      rw [ZMod.ramanujanSum_prime]
      simp
    rw [← hram, ZMod.ramanujanSum_eq_sum_units, hadd]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [ZMod.stdExpChar_eq_stdAddChar]
    congr 1
    fin_cases u <;> decide
  have h116 : Int.kloostermanSum 1 1 6 = -1 := by
    have hcrt := kloostermanSum_twisted_multiplicativity_bridge
      (q₁ := 2) (q₂ := 3) (qbar₂ := 1) (qbar₁ := 2)
      (by decide) (by decide) (by decide) 1 1
    simpa [intKloostermanSum_one_one_two, h223] using hcrt
  have h2212 : Int.kloostermanSum 2 2 12 = -2 := by
    have hcrt := kloostermanSum_twisted_multiplicativity_bridge
      (q₁ := 4) (q₂ := 3) (qbar₂ := 3) (qbar₁ := 1)
      (by decide) (by decide) (by decide) 2 2
    have h664 : Int.kloostermanSum 6 6 4 = Int.kloostermanSum 2 2 4 :=
      Int.kloostermanSum_congr (by decide) (by decide)
    rw [show (4 : ℕ) * 3 = 12 by norm_num] at hcrt
    simpa [h664, intKloostermanSum_two_two_four, h223] using hcrt
  exact ⟨h116, h2212⟩

end Examples

end PaperLib.NumberTheory.ExpSumInterop
