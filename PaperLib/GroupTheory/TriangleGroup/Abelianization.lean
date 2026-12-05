module

public import Mathlib.GroupTheory.IsPerfect
public import TauCeti.GroupTheory.TriangleGroup.Basic

import TauCeti.Data.ZMod.MonoidHomEquiv

/-!
# Abelianization, Commutator Index, and Perfectness of Triangle Groups

For arbitrary natural numbers `a b c : ℕ` (including cuspidal parameters equal to `0`), this module
computes the abelianization of the oriented triangle group `TauCeti.TriangleGroup a b c` via an
explicit Bézout change of generators, deduces its cardinality, commutator index, finiteness, and
Chinese remainder cyclicity criteria, and proves the pairwise-coprime perfectness characterization.

## Main declarations

* `TauCeti.TriangleGroup.abelianizationHom`, `TauCeti.TriangleGroup.abelianizationInvHom`,
  `TauCeti.TriangleGroup.abelianizationEquiv`: explicit Bézout group isomorphism
  `Abelianization (TriangleGroup a b c) ≃* Multiplicative (ZMod g) × Multiplicative (ZMod q)`
  for `g = Nat.gcd a b` and `q = Nat.gcd (Nat.lcm a b) c`, unconditional across `ℕ³`.
* `TauCeti.TriangleGroup.gcd_mul_gcd_lcm_eq`, `TauCeti.TriangleGroup.natCard_abelianization`,
  `TauCeti.TriangleGroup.index_commutator`, `TauCeti.TriangleGroup.finite_abelianization_iff`:
  unconditional identity `g * q = Nat.gcd (a * b) (Nat.gcd (b * c) (c * a))`, abelianization
  cardinality, commutator subgroup index, and finiteness characterization.
* `TauCeti.TriangleGroup.coprime_gcd_gcd_lcm_of_gcd_eq_one`,
  `TauCeti.TriangleGroup.abelianizationEquivCyclicOfGcdEqOne`,
  `TauCeti.TriangleGroup.isCyclic_abelianization_of_gcd_eq_one`: Chinese remainder cyclic
  isomorphism and cyclicity when `Nat.gcd (Nat.gcd a b) c = 1`.
* `TauCeti.TriangleGroup.isPerfect_iff_gcd_eq_one`, `TauCeti.TriangleGroup.isPerfect_iff`,
  `TauCeti.TriangleGroup.instIsPerfectTwoThreeSeven`: perfectness of `TriangleGroup a b c` holds if
  and only if `a, b, c` are pairwise coprime.
-/

public section

namespace TauCeti.TriangleGroup

/-! ### Explicit Bézout abelianization isomorphism and perfectness -/

section Abelianization

private def bezoutU (a b : ℕ) : ℕ := if Nat.gcd a b = 0 then 1 else a / Nat.gcd a b

private def bezoutV (a b : ℕ) : ℕ := if Nat.gcd a b = 0 then 0 else b / Nat.gcd a b

private def bezoutR (a b : ℕ) : ℤ :=
  if Nat.gcd a b = 0 then 1 else Nat.gcdA (a / Nat.gcd a b) (b / Nat.gcd a b)

private def bezoutS (a b : ℕ) : ℤ :=
  if Nat.gcd a b = 0 then 0 else Nat.gcdB (a / Nat.gcd a b) (b / Nat.gcd a b)

private theorem gcd_mul_bezoutU (a b : ℕ) : Nat.gcd a b * bezoutU a b = a := by
  dsimp only [bezoutU]; split_ifs with hg
  exacts [by rw [hg, zero_mul, (Nat.gcd_eq_zero_iff.mp hg).1],
    Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)]

private theorem gcd_mul_bezoutV (a b : ℕ) : Nat.gcd a b * bezoutV a b = b := by
  dsimp only [bezoutV]; split_ifs with hg
  exacts [by rw [hg, zero_mul, (Nat.gcd_eq_zero_iff.mp hg).2],
    Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)]

private theorem gcd_mul_bezoutU_mul_bezoutV (a b : ℕ) :
    Nat.gcd a b * bezoutU a b * bezoutV a b = Nat.lcm a b := by
  by_cases hg : Nat.gcd a b = 0
  · obtain ⟨rfl, rfl⟩ := Nat.gcd_eq_zero_iff.mp hg; simp [bezoutV]
  · refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hg) ?_
    rw [show Nat.gcd a b * (Nat.gcd a b * bezoutU a b * bezoutV a b) =
      (Nat.gcd a b * bezoutU a b) * (Nat.gcd a b * bezoutV a b) by ring,
      gcd_mul_bezoutU, gcd_mul_bezoutV, ← Nat.gcd_mul_lcm]

private theorem bezout_linear_comb (a b : ℕ) :
    bezoutR a b * (bezoutU a b : ℤ) + bezoutS a b * (bezoutV a b : ℤ) = 1 := by
  dsimp only [bezoutR, bezoutS, bezoutU, bezoutV]; split_ifs with hg
  · norm_num
  · have hcop : Nat.Coprime (a / Nat.gcd a b) (b / Nat.gcd a b) :=
      Nat.coprime_div_gcd_div_gcd (Nat.pos_of_ne_zero hg)
    have hab := Nat.gcd_eq_gcd_ab (a / Nat.gcd a b) (b / Nat.gcd a b)
    rw [hcop.gcd_eq_one, Nat.cast_one] at hab; linarith

private theorem bezoutRU_eq (a b : ℕ) :
    (if Nat.gcd a b = 0 then (1 : ℤ)
      else Nat.gcdA (a / Nat.gcd a b) (b / Nat.gcd a b) * ↑(a / Nat.gcd a b)) =
      bezoutR a b * (bezoutU a b : ℤ) := by
  dsimp only [bezoutR, bezoutU]; split_ifs <;> simp only [one_mul, Nat.cast_one]

private theorem bezoutSV_eq (a b : ℕ) :
    (if Nat.gcd a b = 0 then (0 : ℤ)
      else Nat.gcdB (a / Nat.gcd a b) (b / Nat.gcd a b) * ↑(b / Nat.gcd a b)) =
      bezoutS a b * (bezoutV a b : ℤ) := by
  dsimp only [bezoutS, bezoutV]; split_ifs <;> simp only [zero_mul, Nat.cast_zero]

private theorem bezoutRU_zmod_eq (a b m : ℕ) :
    ((if Nat.gcd a b = 0 then (1 : ℤ)
      else Nat.gcdA (a / Nat.gcd a b) (b / Nat.gcd a b) * ↑(a / Nat.gcd a b)) : ZMod m) =
      ((bezoutR a b * (bezoutU a b : ℤ) : ℤ) : ZMod m) := by
  dsimp only [bezoutR, bezoutU]
  split_ifs <;> simp only [one_mul, Nat.cast_one, Int.cast_one, Int.cast_mul, Int.cast_natCast]

private theorem bezoutSV_zmod_eq (a b m : ℕ) :
    ((if Nat.gcd a b = 0 then (0 : ℤ)
      else Nat.gcdB (a / Nat.gcd a b) (b / Nat.gcd a b) * ↑(b / Nat.gcd a b)) : ZMod m) =
      ((bezoutS a b * (bezoutV a b : ℤ) : ℤ) : ZMod m) := by
  dsimp only [bezoutS, bezoutV]
  split_ifs <;> simp only [zero_mul, Nat.cast_zero, Int.cast_zero, Int.cast_mul, Int.cast_natCast]

private theorem ofAdd_intCast_pow_eq_one {m k : ℕ} {z : ℤ} (h : (m : ℤ) ∣ (k : ℤ) * z) :
    (Multiplicative.ofAdd (z : ZMod m)) ^ k = 1 :=
  Multiplicative.toAdd.injective <| by
    rwa [toAdd_pow, nsmul_eq_mul, toAdd_ofAdd, toAdd_one, ← Int.cast_natCast, ← Int.cast_mul,
      ZMod.intCast_zmod_eq_zero_iff_dvd]

private theorem ofAdd_one_pow_eq_one {m k : ℕ} (h : m ∣ k) :
    (Multiplicative.ofAdd (1 : ZMod m)) ^ k = 1 :=
  Int.cast_one (R := ZMod m) ▸ ofAdd_intCast_pow_eq_one (by simpa using Int.natCast_dvd_natCast.2 h)

private theorem ofAdd_neg_one_pow_eq_one {m k : ℕ} (h : m ∣ k) :
    (Multiplicative.ofAdd (-1 : ZMod m)) ^ k = 1 := by
  rw [ofAdd_neg, inv_pow, ofAdd_one_pow_eq_one h, inv_one]

private theorem ofAdd_intCast_zpow (m : ℕ) (z n : ℤ) :
    (Multiplicative.ofAdd (z : ZMod m)) ^ n = Multiplicative.ofAdd (((n * z : ℤ) : ZMod m)) :=
  Multiplicative.toAdd.injective (by simp [zsmul_eq_mul])

/-- The explicit Bézout homomorphism from `Abelianization (TriangleGroup a b c)` to
`Multiplicative (ZMod (Nat.gcd a b)) × Multiplicative (ZMod (Nat.gcd (Nat.lcm a b) c))`. -/
def abelianizationHom (a b c : ℕ) :
    Group.Abelianization (TriangleGroup a b c) →*
      Multiplicative (ZMod (Nat.gcd a b)) ×
        Multiplicative (ZMod (Nat.gcd (Nat.lcm a b) c)) :=
  Group.Abelianization.lift <| lift
    (Multiplicative.ofAdd 1, Multiplicative.ofAdd
      ((if Nat.gcd a b = 0 then (0 : ℤ)
        else Nat.gcdB (a / Nat.gcd a b) (b / Nat.gcd a b) * ↑(b / Nat.gcd a b)) :
        ZMod (Nat.gcd (Nat.lcm a b) c)))
    (Multiplicative.ofAdd (-1), Multiplicative.ofAdd
      ((if Nat.gcd a b = 0 then (1 : ℤ)
        else Nat.gcdA (a / Nat.gcd a b) (b / Nat.gcd a b) * ↑(a / Nat.gcd a b)) :
        ZMod (Nat.gcd (Nat.lcm a b) c)))
    (1, Multiplicative.ofAdd (-1))
    (by
      rw [Prod.pow_mk, bezoutSV_zmod_eq]
      refine Prod.ext (ofAdd_one_pow_eq_one (Nat.gcd_dvd_left a b))
        (ofAdd_intCast_pow_eq_one (dvd_trans
          (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left (Nat.lcm a b) c)) ⟨bezoutS a b, ?_⟩))
      have hlcm : ((Nat.lcm a b : ℕ) : ℤ) = (a : ℤ) * bezoutV a b := by
        rw [← gcd_mul_bezoutU_mul_bezoutV a b, gcd_mul_bezoutU]; push_cast; ring
      rw [hlcm]; ring)
    (by
      rw [Prod.pow_mk, bezoutRU_zmod_eq]
      refine Prod.ext (ofAdd_neg_one_pow_eq_one (Nat.gcd_dvd_right a b))
        (ofAdd_intCast_pow_eq_one (dvd_trans
          (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left (Nat.lcm a b) c)) ⟨bezoutR a b, ?_⟩))
      have h3 : Nat.lcm a b = b * bezoutU a b := by
        rw [← gcd_mul_bezoutU_mul_bezoutV a b, mul_right_comm, gcd_mul_bezoutV]
      have hlcm : ((Nat.lcm a b : ℕ) : ℤ) = (b : ℤ) * bezoutU a b := by exact_mod_cast h3
      rw [hlcm]; ring)
    (by
      rw [Prod.pow_mk]
      exact Prod.ext (one_pow c) (ofAdd_neg_one_pow_eq_one (Nat.gcd_dvd_right (Nat.lcm a b) c)))
    (by
      refine Prod.ext ?_ ?_
      · change 1 * Multiplicative.ofAdd (-1 : ZMod (Nat.gcd a b)) * Multiplicative.ofAdd 1 = 1
        rw [one_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero]
      · change Multiplicative.ofAdd (-1 : ZMod _) * Multiplicative.ofAdd _ *
          Multiplicative.ofAdd _ = 1
        rw [bezoutRU_zmod_eq, bezoutSV_zmod_eq, ← ofAdd_add, ← ofAdd_add, add_assoc,
          ← Int.cast_add, bezout_linear_comb a b, Int.cast_one, neg_add_cancel, ofAdd_zero])

/-- Evaluation of `abelianizationHom` on `Abelianization.of (x a b c)`. -/
@[simp, grind =] theorem abelianizationHom_of_x (a b c : ℕ) :
    abelianizationHom a b c (Group.Abelianization.of (x a b c)) =
      (Multiplicative.ofAdd 1, Multiplicative.ofAdd
        ((if Nat.gcd a b = 0 then (0 : ℤ)
          else Nat.gcdB (a / Nat.gcd a b) (b / Nat.gcd a b) * ↑(b / Nat.gcd a b)) :
          ZMod (Nat.gcd (Nat.lcm a b) c))) := by simp [abelianizationHom]

/-- Evaluation of `abelianizationHom` on `Abelianization.of (y a b c)`. -/
@[simp, grind =] theorem abelianizationHom_of_y (a b c : ℕ) :
    abelianizationHom a b c (Group.Abelianization.of (y a b c)) =
      (Multiplicative.ofAdd (-1), Multiplicative.ofAdd
        ((if Nat.gcd a b = 0 then (1 : ℤ)
          else Nat.gcdA (a / Nat.gcd a b) (b / Nat.gcd a b) * ↑(a / Nat.gcd a b)) :
          ZMod (Nat.gcd (Nat.lcm a b) c))) := by simp [abelianizationHom]

/-- Evaluation of `abelianizationHom` on `Abelianization.of (z a b c)`. -/
@[simp, grind =] theorem abelianizationHom_of_z (a b c : ℕ) :
    abelianizationHom a b c (Group.Abelianization.of (z a b c)) =
      (1, Multiplicative.ofAdd (-1)) := by
  simp [abelianizationHom]

private def zmodMulHom {A : Type*} [CommGroup A] (m : ℕ) (w : A) (hw : w ^ m = 1) :
    Multiplicative (ZMod m) →* A :=
  AddMonoidHom.toMultiplicativeLeft <| ZMod.lift m
    ⟨{ toFun := fun z : ℤ ↦ Additive.ofMul (w ^ z)
       map_zero' := by simp
       map_add' := fun z₁ z₂ ↦ by simp [zpow_add, ofMul_mul] },
      Additive.toMul.injective (by simp [hw])⟩

private theorem zmodMulHom_ofAdd_intCast {A : Type*} [CommGroup A] (m : ℕ) (w : A)
    (hw : w ^ m = 1) (z : ℤ) :
    zmodMulHom m w hw (Multiplicative.ofAdd (z : ZMod m)) = w ^ z := by simp [zmodMulHom]

private theorem zmodMulHom_ofAdd_one {A : Type*} [CommGroup A] (m : ℕ) (w : A) (hw : w ^ m = 1) :
    zmodMulHom m w hw (Multiplicative.ofAdd (1 : ZMod m)) = w := by
  simpa using zmodMulHom_ofAdd_intCast m w hw 1

private theorem mul_x_y_abelianization_pow_q (a b c : ℕ) :
    (Group.Abelianization.of (x a b c) * Group.Abelianization.of (y a b c)) ^
        Nat.gcd (Nat.lcm a b) c = 1 := by
  set xbar : Group.Abelianization (TriangleGroup a b c) := Group.Abelianization.of (x a b c)
  set ybar : Group.Abelianization (TriangleGroup a b c) := Group.Abelianization.of (y a b c)
  have hxa : xbar ^ a = 1 := by rw [← map_pow, x_pow, map_one]
  have hyb : ybar ^ b = 1 := by rw [← map_pow, y_pow, map_one]
  have hlcm : (xbar * ybar) ^ Nat.lcm a b = 1 := by
    rw [mul_pow, ← gcd_mul_bezoutU_mul_bezoutV a b]
    have h1 : xbar ^ (Nat.gcd a b * bezoutU a b * bezoutV a b) = 1 := by
      rw [gcd_mul_bezoutU, pow_mul, hxa, one_pow]
    have h2 : ybar ^ (Nat.gcd a b * bezoutU a b * bezoutV a b) = 1 := by
      rw [mul_right_comm, gcd_mul_bezoutV, pow_mul, hyb, one_pow]
    rw [h1, h2, one_mul]
  have hc : (xbar * ybar) ^ c = 1 := by
    rw [mul_comm xbar ybar, ← map_mul, ← map_pow, y_mul_x_pow, map_one]
  exact orderOf_dvd_iff_pow_eq_one.mp
    (Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hlcm) (orderOf_dvd_of_pow_eq_one hc))

private theorem bezoutGen_pow_gcd (a b c : ℕ) :
    (Group.Abelianization.of (x a b c) ^
        (if Nat.gcd a b = 0 then (1 : ℤ)
          else Nat.gcdA (a / Nat.gcd a b) (b / Nat.gcd a b) * ↑(a / Nat.gcd a b)) *
      Group.Abelianization.of (y a b c) ^
        (-(if Nat.gcd a b = 0 then (0 : ℤ)
          else Nat.gcdB (a / Nat.gcd a b) (b / Nat.gcd a b) * ↑(b / Nat.gcd a b)))) ^
        Nat.gcd a b = 1 := by
  set xbar : Group.Abelianization (TriangleGroup a b c) := Group.Abelianization.of (x a b c)
  set ybar : Group.Abelianization (TriangleGroup a b c) := Group.Abelianization.of (y a b c)
  rw [bezoutRU_eq, bezoutSV_eq, mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
  have hxa : xbar ^ (a : ℤ) = 1 := by rw [zpow_natCast, ← map_pow, x_pow, map_one]
  have hyb : ybar ^ (b : ℤ) = 1 := by rw [zpow_natCast, ← map_pow, y_pow, map_one]
  have ha : (a : ℤ) = ↑(Nat.gcd a b) * ↑(bezoutU a b) := by
    exact_mod_cast (gcd_mul_bezoutU a b).symm
  have hb : (b : ℤ) = ↑(Nat.gcd a b) * ↑(bezoutV a b) := by
    exact_mod_cast (gcd_mul_bezoutV a b).symm
  have h1 : xbar ^ (bezoutR a b * ↑(bezoutU a b) * ↑(Nat.gcd a b)) = 1 := by
    rw [show bezoutR a b * ↑(bezoutU a b) * ↑(Nat.gcd a b) = (a : ℤ) * bezoutR a b by rw [ha]; ring,
      zpow_mul, hxa, one_zpow]
  have h2 : ybar ^ (-(bezoutS a b * ↑(bezoutV a b)) * ↑(Nat.gcd a b)) = 1 := by
    rw [show -(bezoutS a b * ↑(bezoutV a b)) * ↑(Nat.gcd a b) = (b : ℤ) * (-bezoutS a b) by
      rw [hb]; ring, zpow_mul, hyb, one_zpow]
  rw [h1, h2, one_mul]

/-- The explicit Bézout inverse homomorphism from
`Multiplicative (ZMod (Nat.gcd a b)) × Multiplicative (ZMod (Nat.gcd (Nat.lcm a b) c))` to
`Abelianization (TriangleGroup a b c)`. -/
def abelianizationInvHom (a b c : ℕ) :
    Multiplicative (ZMod (Nat.gcd a b)) ×
        Multiplicative (ZMod (Nat.gcd (Nat.lcm a b) c)) →*
      Group.Abelianization (TriangleGroup a b c) :=
  (zmodMulHom (Nat.gcd a b)
    (Group.Abelianization.of (x a b c) ^
        (if Nat.gcd a b = 0 then (1 : ℤ)
          else Nat.gcdA (a / Nat.gcd a b) (b / Nat.gcd a b) * ↑(a / Nat.gcd a b)) *
      Group.Abelianization.of (y a b c) ^
        (-(if Nat.gcd a b = 0 then (0 : ℤ)
          else Nat.gcdB (a / Nat.gcd a b) (b / Nat.gcd a b) * ↑(b / Nat.gcd a b))))
    (bezoutGen_pow_gcd a b c)).coprod
    (zmodMulHom (Nat.gcd (Nat.lcm a b) c)
      (Group.Abelianization.of (x a b c) * Group.Abelianization.of (y a b c))
      (mul_x_y_abelianization_pow_q a b c))

/-- Evaluation of `abelianizationInvHom` on the left generator `(Multiplicative.ofAdd 1, 1)`. -/
@[simp, grind =] theorem abelianizationInvHom_ofAdd_one_left (a b c : ℕ) :
    abelianizationInvHom a b c (Multiplicative.ofAdd 1, 1) =
      Group.Abelianization.of (x a b c) ^
        (if Nat.gcd a b = 0 then (1 : ℤ)
          else Nat.gcdA (a / Nat.gcd a b) (b / Nat.gcd a b) * ↑(a / Nat.gcd a b)) *
      Group.Abelianization.of (y a b c) ^
        (-(if Nat.gcd a b = 0 then (0 : ℤ)
          else Nat.gcdB (a / Nat.gcd a b) (b / Nat.gcd a b) * ↑(b / Nat.gcd a b))) := by
  simp [abelianizationInvHom, zmodMulHom_ofAdd_one]

/-- Evaluation of `abelianizationInvHom` on the right generator `(1, Multiplicative.ofAdd 1)`. -/
@[simp, grind =] theorem abelianizationInvHom_ofAdd_one_right (a b c : ℕ) :
    abelianizationInvHom a b c (1, Multiplicative.ofAdd 1) =
      Group.Abelianization.of (x a b c) * Group.Abelianization.of (y a b c) := by
  simp [abelianizationInvHom, zmodMulHom_ofAdd_one]

private theorem zmod_prod_monoidHom_ext {G : Type*} [Group G] {m n : ℕ}
    {f g : Multiplicative (ZMod m) × Multiplicative (ZMod n) →* G}
    (h₁ : f (Multiplicative.ofAdd 1, 1) = g (Multiplicative.ofAdd 1, 1))
    (h₂ : f (1, Multiplicative.ofAdd 1) = g (1, Multiplicative.ofAdd 1)) : f = g := by
  refine MonoidHom.ext fun ⟨u, v⟩ ↦ ?_
  obtain ⟨k, rfl⟩ := Multiplicative.mem_zpowers_ofAdd_one u
  obtain ⟨l, rfl⟩ := Multiplicative.mem_zpowers_ofAdd_one v
  rw [show (Multiplicative.ofAdd (1 : ZMod m) ^ k, Multiplicative.ofAdd (1 : ZMod n) ^ l) =
    (Multiplicative.ofAdd 1, 1) ^ k * (1, Multiplicative.ofAdd 1) ^ l by simp,
    map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_zpow, h₁, h₂]

private theorem comm_zpow_cancel_left {A : Type*} [CommGroup A] (p q : A) (m n : ℤ)
    (h : m + n = 1) : (p ^ m * q ^ (-n)) * (p * q) ^ n = p := by
  rw [mul_zpow]
  calc (p ^ m * q ^ (-n)) * (p ^ n * q ^ n) = (p ^ m * p ^ n) * (q ^ (-n) * q ^ n) := by ac_rfl
    _ = p ^ (m + n) * q ^ (-n + n) := by rw [← zpow_add, ← zpow_add]
    _ = p := by rw [h, zpow_one, neg_add_cancel, zpow_zero, mul_one]

private theorem comm_zpow_cancel_right {A : Type*} [CommGroup A] (p q : A) (m n : ℤ)
    (h : m + n = 1) : (p ^ m * q ^ (-n))⁻¹ * (p * q) ^ m = q := by
  rw [mul_inv, mul_zpow, ← zpow_neg, ← zpow_neg, neg_neg]
  calc (p ^ (-m) * q ^ n) * (p ^ m * q ^ m) = (p ^ (-m) * p ^ m) * (q ^ n * q ^ m) := by ac_rfl
    _ = p ^ (-m + m) * q ^ (n + m) := by rw [← zpow_add, ← zpow_add]
    _ = q := by rw [neg_add_cancel, zpow_zero, one_mul, add_comm, h, zpow_one]

/-- **Explicit Bézout abelianization isomorphism.** For arbitrary natural numbers `a b c : ℕ`
(including `0`), `Abelianization (TriangleGroup a b c)` is explicitly isomorphic to
`Multiplicative (ZMod (Nat.gcd a b)) × Multiplicative (ZMod (Nat.gcd (Nat.lcm a b) c))`. -/
def abelianizationEquiv (a b c : ℕ) :
    Group.Abelianization (TriangleGroup a b c) ≃*
      Multiplicative (ZMod (Nat.gcd a b)) ×
        Multiplicative (ZMod (Nat.gcd (Nat.lcm a b) c)) :=
  MonoidHom.toMulEquiv (abelianizationHom a b c) (abelianizationInvHom a b c)
    (by
      apply Group.Abelianization.hom_ext; ext
      · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, abelianizationHom_of_x,
          abelianizationInvHom, MonoidHom.coprod_apply, zmodMulHom_ofAdd_one]
        rw [bezoutSV_zmod_eq, zmodMulHom_ofAdd_intCast, bezoutRU_eq, bezoutSV_eq]
        exact comm_zpow_cancel_left _ _ _ _ (bezout_linear_comb a b)
      · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, abelianizationHom_of_y,
          abelianizationInvHom, MonoidHom.coprod_apply, ofAdd_neg, map_inv, zmodMulHom_ofAdd_one]
        rw [bezoutRU_zmod_eq, zmodMulHom_ofAdd_intCast, bezoutRU_eq, bezoutSV_eq]
        exact comm_zpow_cancel_right _ _ _ _ (bezout_linear_comb a b))
    (by
      refine zmod_prod_monoidHom_ext ?_ ?_
      · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, abelianizationInvHom_ofAdd_one_left,
          map_mul, map_zpow, abelianizationHom_of_x, abelianizationHom_of_y, bezoutRU_eq,
          bezoutSV_eq, Prod.pow_mk, Prod.mk_mul_mk]
        refine Prod.ext ?_ ?_
        · rw [ofAdd_neg, inv_zpow, ← zpow_neg, neg_neg, ← zpow_add, bezout_linear_comb a b,
            zpow_one]
        · rw [bezoutSV_zmod_eq, bezoutRU_zmod_eq, ofAdd_intCast_zpow, ofAdd_intCast_zpow,
            ← ofAdd_add]
          have h0 : (bezoutR a b * ↑(bezoutU a b) * (bezoutS a b * ↑(bezoutV a b)) : ℤ) +
              -(bezoutS a b * ↑(bezoutV a b)) * (bezoutR a b * ↑(bezoutU a b)) = 0 := by ring
          rw [← Int.cast_add, h0, Int.cast_zero, ofAdd_zero]
      · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, abelianizationInvHom_ofAdd_one_right,
          map_mul, abelianizationHom_of_x, abelianizationHom_of_y, Prod.mk_mul_mk]
        refine Prod.ext (by rw [← ofAdd_add, add_neg_cancel, ofAdd_zero]) ?_
        dsimp only
        rw [bezoutSV_zmod_eq, bezoutRU_zmod_eq, ← ofAdd_add, ← Int.cast_add, add_comm,
          bezout_linear_comb, Int.cast_one])

/-- Defining formula for `abelianizationEquiv` on elements. -/
theorem abelianizationEquiv_def (a b c : ℕ) (w : Group.Abelianization (TriangleGroup a b c)) :
    abelianizationEquiv a b c w = abelianizationHom a b c w := (rfl)

/-- Defining formula for `(abelianizationEquiv a b c).symm` on elements. -/
theorem abelianizationEquiv_symm_def (a b c : ℕ)
    (p : Multiplicative (ZMod (Nat.gcd a b)) × Multiplicative (ZMod (Nat.gcd (Nat.lcm a b) c))) :
    (abelianizationEquiv a b c).symm p = abelianizationInvHom a b c p := (rfl)

/-- Evaluation of `abelianizationEquiv` on `Abelianization.of (x a b c)`. -/
@[simp, grind =] theorem abelianizationEquiv_of_x (a b c : ℕ) :
    abelianizationEquiv a b c (Group.Abelianization.of (x a b c)) =
      (Multiplicative.ofAdd 1, Multiplicative.ofAdd
        ((if Nat.gcd a b = 0 then (0 : ℤ)
          else Nat.gcdB (a / Nat.gcd a b) (b / Nat.gcd a b) * ↑(b / Nat.gcd a b)) :
          ZMod (Nat.gcd (Nat.lcm a b) c))) := abelianizationHom_of_x a b c

/-- Evaluation of `abelianizationEquiv` on `Abelianization.of (y a b c)`. -/
@[simp, grind =] theorem abelianizationEquiv_of_y (a b c : ℕ) :
    abelianizationEquiv a b c (Group.Abelianization.of (y a b c)) =
      (Multiplicative.ofAdd (-1), Multiplicative.ofAdd
        ((if Nat.gcd a b = 0 then (1 : ℤ)
          else Nat.gcdA (a / Nat.gcd a b) (b / Nat.gcd a b) * ↑(a / Nat.gcd a b)) :
          ZMod (Nat.gcd (Nat.lcm a b) c))) := abelianizationHom_of_y a b c

/-- Evaluation of `abelianizationEquiv` on `Abelianization.of (z a b c)`. -/
@[simp, grind =] theorem abelianizationEquiv_of_z (a b c : ℕ) :
    abelianizationEquiv a b c (Group.Abelianization.of (z a b c)) =
      (1, Multiplicative.ofAdd (-1)) :=
  abelianizationHom_of_z a b c

/-- Evaluation of `(abelianizationEquiv a b c).symm` on the left generator
`(Multiplicative.ofAdd 1, 1)`. -/
@[simp, grind =] theorem abelianizationEquiv_symm_ofAdd_one_left (a b c : ℕ) :
    (abelianizationEquiv a b c).symm (Multiplicative.ofAdd 1, 1) =
      Group.Abelianization.of (x a b c) ^
        (if Nat.gcd a b = 0 then (1 : ℤ)
          else Nat.gcdA (a / Nat.gcd a b) (b / Nat.gcd a b) * ↑(a / Nat.gcd a b)) *
      Group.Abelianization.of (y a b c) ^
        (-(if Nat.gcd a b = 0 then (0 : ℤ)
          else Nat.gcdB (a / Nat.gcd a b) (b / Nat.gcd a b) * ↑(b / Nat.gcd a b))) :=
  abelianizationInvHom_ofAdd_one_left a b c

/-- Evaluation of `(abelianizationEquiv a b c).symm` on the right generator
`(1, Multiplicative.ofAdd 1)`. -/
@[simp, grind =] theorem abelianizationEquiv_symm_ofAdd_one_right (a b c : ℕ) :
    (abelianizationEquiv a b c).symm (1, Multiplicative.ofAdd 1) =
      Group.Abelianization.of (x a b c) * Group.Abelianization.of (y a b c) :=
  abelianizationInvHom_ofAdd_one_right a b c

/-- **Invariant-factor product identity.** For all `a b c : ℕ` (including zeros),
`Nat.gcd a b * Nat.gcd (Nat.lcm a b) c = Nat.gcd (a * b) (Nat.gcd (b * c) (c * a))`. -/
theorem gcd_mul_gcd_lcm_eq (a b c : ℕ) :
    Nat.gcd a b * Nat.gcd (Nat.lcm a b) c = Nat.gcd (a * b) (Nat.gcd (b * c) (c * a)) := by
  rw [← Nat.gcd_mul_left, Nat.gcd_mul_lcm, ← Nat.gcd_mul_right, Nat.gcd_comm (a * c) (b * c),
    mul_comm a c]

/-- The `Nat.card` of `Abelianization (TriangleGroup a b c)` equals
`Nat.gcd (a * b) (Nat.gcd (b * c) (c * a))` unconditionally across all `(a, b, c) ∈ ℕ³`. -/
@[simp] theorem natCard_abelianization (a b c : ℕ) :
    Nat.card (Group.Abelianization (TriangleGroup a b c)) =
      Nat.gcd (a * b) (Nat.gcd (b * c) (c * a)) := by
  rw [Nat.card_congr (abelianizationEquiv a b c).toEquiv, Nat.card_prod,
    Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod, Nat.card_zmod, gcd_mul_gcd_lcm_eq]

/-- The commutator subgroup of `TriangleGroup a b c` has index
`Nat.gcd (a * b) (Nat.gcd (b * c) (c * a))` unconditionally across all `(a, b, c) ∈ ℕ³`. -/
@[simp] theorem index_commutator (a b c : ℕ) :
    (commutator (TriangleGroup a b c)).index =
      Nat.gcd (a * b) (Nat.gcd (b * c) (c * a)) :=
  (Subgroup.index_eq_card (commutator (TriangleGroup a b c))).trans (natCard_abelianization a b c)

/-- `Abelianization (TriangleGroup a b c)` is finite if and only if at most one of `a, b, c`
equals `0`. -/
theorem finite_abelianization_iff (a b c : ℕ) :
    Finite (Group.Abelianization (TriangleGroup a b c)) ↔
      (a ≠ 0 ∧ b ≠ 0) ∨ (b ≠ 0 ∧ c ≠ 0) ∨ (c ≠ 0 ∧ a ≠ 0) := by
  have hcard : Finite (Group.Abelianization (TriangleGroup a b c)) ↔
      Nat.card (Group.Abelianization (TriangleGroup a b c)) ≠ 0 :=
    ⟨fun _ ↦ (Nat.card_pos (α := Group.Abelianization (TriangleGroup a b c))).ne',
      Nat.finite_of_card_ne_zero⟩
  rw [hcard, natCard_abelianization, ne_eq, Nat.gcd_eq_zero_iff, Nat.gcd_eq_zero_iff,
    mul_eq_zero, mul_eq_zero, mul_eq_zero]
  tauto

/-- Whenever `Nat.gcd (Nat.gcd a b) c = 1`, the invariant factors `Nat.gcd a b` and
`Nat.gcd (Nat.lcm a b) c` are coprime. -/
theorem coprime_gcd_gcd_lcm_of_gcd_eq_one {a b c : ℕ} (h : Nat.gcd (Nat.gcd a b) c = 1) :
    Nat.Coprime (Nat.gcd a b) (Nat.gcd (Nat.lcm a b) c) := by
  rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_assoc,
    Nat.gcd_eq_left (dvd_trans (Nat.gcd_dvd_left a b) (Nat.dvd_lcm_left a b)), h]

/-- **Cyclic abelianization isomorphism when `Nat.gcd (Nat.gcd a b) c = 1`.** Under three-way
coprimality, `Abelianization (TriangleGroup a b c)` is isomorphic via the Chinese remainder
theorem to `Multiplicative (ZMod (Nat.gcd (a * b) (Nat.gcd (b * c) (c * a))))` across all of `ℕ³`
(including zero parameters). -/
def abelianizationEquivCyclicOfGcdEqOne {a b c : ℕ} (h : Nat.gcd (Nat.gcd a b) c = 1) :
    Group.Abelianization (TriangleGroup a b c) ≃*
      Multiplicative (ZMod (Nat.gcd (a * b) (Nat.gcd (b * c) (c * a)))) :=
  (abelianizationEquiv a b c).trans <|
    (MulEquiv.prodMultiplicative _ _).symm.trans <|
      ((ZMod.chineseRemainder (coprime_gcd_gcd_lcm_of_gcd_eq_one h)).symm.toAddEquiv
        |>.toMultiplicative).trans <|
          (ZMod.ringEquivCongr (gcd_mul_gcd_lcm_eq a b c)).toAddEquiv.toMultiplicative

/-- Inverse evaluation of `abelianizationEquivCyclicOfGcdEqOne` on integer casts. -/
theorem abelianizationEquivCyclicOfGcdEqOne_symm_ofAdd_intCast {a b c : ℕ}
    (h : Nat.gcd (Nat.gcd a b) c = 1) (z : ℤ) :
    (abelianizationEquivCyclicOfGcdEqOne h).symm (Multiplicative.ofAdd (z : ZMod _)) =
      (abelianizationEquiv a b c).symm
        (Multiplicative.ofAdd (z : ZMod (Nat.gcd a b)),
          Multiplicative.ofAdd (z : ZMod (Nat.gcd (Nat.lcm a b) c))) := by
  simp [abelianizationEquivCyclicOfGcdEqOne]

/-- Inverse evaluation of `abelianizationEquivCyclicOfGcdEqOne` on the canonical generator. -/
theorem abelianizationEquivCyclicOfGcdEqOne_symm_ofAdd_one {a b c : ℕ}
    (h : Nat.gcd (Nat.gcd a b) c = 1) :
    (abelianizationEquivCyclicOfGcdEqOne h).symm (Multiplicative.ofAdd 1) =
      (abelianizationEquiv a b c).symm (Multiplicative.ofAdd 1, 1) *
        (abelianizationEquiv a b c).symm (1, Multiplicative.ofAdd 1) := by
  have h1 := abelianizationEquivCyclicOfGcdEqOne_symm_ofAdd_intCast h 1
  simp only [Int.cast_one] at h1
  rw [h1, ← map_mul]; simp

/-- Whenever `Nat.gcd (Nat.gcd a b) c = 1`, `Abelianization (TriangleGroup a b c)` is cyclic. -/
theorem isCyclic_abelianization_of_gcd_eq_one {a b c : ℕ} (h : Nat.gcd (Nat.gcd a b) c = 1) :
    IsCyclic (Group.Abelianization (TriangleGroup a b c)) :=
  (abelianizationEquivCyclicOfGcdEqOne h).isCyclic.mpr inferInstance

private theorem subsingleton_prod_iff {α β : Type*} [One α] [One β] :
    Subsingleton (α × β) ↔ Subsingleton α ∧ Subsingleton β :=
  ⟨fun _ ↦ ⟨⟨fun a₁ a₂ ↦ congrArg Prod.fst (Subsingleton.elim (a₁, (1 : β)) (a₂, (1 : β)))⟩,
    ⟨fun b₁ b₂ ↦ congrArg Prod.snd (Subsingleton.elim ((1 : α), b₁) ((1 : α), b₂))⟩⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

/-- `TriangleGroup a b c` is perfect if and only if `Nat.gcd (a * b) (Nat.gcd (b * c) (c * a)) = 1`.
-/
theorem isPerfect_iff_gcd_eq_one (a b c : ℕ) :
    Group.IsPerfect (TriangleGroup a b c) ↔
      Nat.gcd (a * b) (Nat.gcd (b * c) (c * a)) = 1 := by
  rw [Group.isPerfect_def,
    (QuotientGroup.subsingleton_iff (N := commutator (TriangleGroup a b c))).symm]
  change Subsingleton (Group.Abelianization (TriangleGroup a b c)) ↔ _
  rw [(abelianizationEquiv a b c).toEquiv.subsingleton_congr, subsingleton_prod_iff,
    Multiplicative.toAdd.subsingleton_congr, Multiplicative.toAdd.subsingleton_congr,
    ZMod.subsingleton_iff, ZMod.subsingleton_iff, ← mul_eq_one, gcd_mul_gcd_lcm_eq]

/-- **Pairwise-coprime perfectness criterion.** `TriangleGroup a b c` is perfect if and only if
`a`, `b`, and `c` are pairwise coprime. -/
@[simp] theorem isPerfect_iff (a b c : ℕ) :
    Group.IsPerfect (TriangleGroup a b c) ↔
      Nat.Coprime a b ∧ Nat.Coprime b c ∧ Nat.Coprime c a := by
  rw [isPerfect_iff_gcd_eq_one]
  refine ⟨fun hD ↦ ?_, fun ⟨hab, hbc, hca⟩ ↦ ?_⟩
  · have hab : Nat.gcd a b ∣ Nat.gcd (a * b) (Nat.gcd (b * c) (c * a)) :=
      Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) b)
        (Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_right a b) c)
          (dvd_mul_of_dvd_right (Nat.gcd_dvd_left a b) c))
    have hbc : Nat.gcd b c ∣ Nat.gcd (a * b) (Nat.gcd (b * c) (c * a)) :=
      Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left b c) a)
        (Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left b c) c)
          (dvd_mul_of_dvd_left (Nat.gcd_dvd_right b c) a))
    have hca : Nat.gcd c a ∣ Nat.gcd (a * b) (Nat.gcd (b * c) (c * a)) :=
      Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_right c a) b)
        (Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left c a) b)
          (dvd_mul_of_dvd_left (Nat.gcd_dvd_left c a) a))
    rw [hD] at hab hbc hca
    exact ⟨Nat.dvd_one.mp hab, Nat.dvd_one.mp hbc, Nat.dvd_one.mp hca⟩
  · rw [← gcd_mul_gcd_lcm_eq, hab.gcd_eq_one, one_mul, hab.lcm_eq_mul]
    exact (Nat.Coprime.mul_left hca.symm hbc).gcd_eq_one

/-- The `(2, 3, 7)` triangle group is perfect. -/
instance instIsPerfectTwoThreeSeven : Group.IsPerfect (TriangleGroup 2 3 7) :=
  (isPerfect_iff 2 3 7).mpr (by decide)

end Abelianization

end TauCeti.TriangleGroup

end
