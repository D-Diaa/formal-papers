/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoOddWeyl

/-!
# Denominator-Free Quantum Integers, Type-$B_r$ Roots, and Quantum Serre Algebra

This file provides denominator-free Laurent quantum integers `qInt`, type-$B_r$ simple roots,
coroots, Cartan pairings, and ring-level addition lemmas showing that the $B_r$ quantum Serre
relations are preserved under the Lusztig coproduct.
-/

@[expose] public section

namespace CategoryTheory

/-! ### 1. Denominator-Free Quantum Integers -/

section QInt

variable {R : Type*} [CommRing R]

/-- Nonnegative quantum integer $[n]_u = \sum_{j=0}^{n-1} u^{n - 1 - 2j}$ for a unit
$u \in R^\times$. -/
def qNat (u : Rˣ) : ℕ → R
  | 0 => 0
  | n + 1 => (u : R) * qNat u n + ((u⁻¹ : Rˣ) : R) ^ n

@[simp]
lemma qNat_zero (u : Rˣ) : qNat u 0 = 0 := rfl

@[simp]
lemma qNat_succ (u : Rˣ) (n : ℕ) :
    qNat u (n + 1) = (u : R) * qNat u n + ((u⁻¹ : Rˣ) : R) ^ n := rfl

lemma qNat_one (u : Rˣ) : qNat u 1 = 1 := by simp

lemma qNat_mul_sub (u : Rˣ) (n : ℕ) :
    ((u : R) - (u⁻¹ : Rˣ)) * qNat u n = (u : R) ^ n - ((u⁻¹ : Rˣ) : R) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [qNat_succ, mul_add]
    have hcomm : ((u : R) - (u⁻¹ : Rˣ)) * ((u : R) * qNat u n) =
        (u : R) * (((u : R) - (u⁻¹ : Rˣ)) * qNat u n) := by ring
    rw [hcomm, ih]
    have hinv : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := by exact_mod_cast u.mul_inv
    calc (u : R) * ((u : R) ^ n - ((u⁻¹ : Rˣ) : R) ^ n) +
          ((u : R) - (u⁻¹ : Rˣ)) * ((u⁻¹ : Rˣ) : R) ^ n
        = (u : R) ^ (n + 1) - ((u⁻¹ : Rˣ) : R) ^ (n + 1) := by
          rw [pow_succ', pow_succ']; ring

lemma qNat_one_unit (n : ℕ) : qNat (1 : Rˣ) n = (n : R) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

lemma qNat_map {R' : Type*} [CommRing R'] (φ : R →+* R') (u : Rˣ) (n : ℕ) :
    φ (qNat u n) = qNat (Units.map φ.toMonoidHom u) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [qNat_succ, map_add, map_mul, map_pow, ih]
    rfl

lemma qNat_inv (u : Rˣ) (n : ℕ) : qNat u⁻¹ n = qNat u n := by
  have h1 : ∀ m : ℕ, qNat u (m + 1) = ((u⁻¹ : Rˣ) : R) * qNat u m + (u : R) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k hk =>
      have hu : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := by exact_mod_cast u.mul_inv
      have hu' : ((u⁻¹ : Rˣ) : R) * (u : R) = 1 := by exact_mod_cast u.inv_mul
      calc qNat u (k + 2)
          = (u : R) * (((u⁻¹ : Rˣ) : R) * qNat u k + (u : R) ^ k) + ((u⁻¹ : Rˣ) : R) ^ (k + 1) := by
            rw [qNat_succ, hk]
        _ = ((u : R) * ((u⁻¹ : Rˣ) : R)) * qNat u k + (u : R) ^ (k + 1) +
              ((u⁻¹ : Rˣ) : R) * ((u⁻¹ : Rˣ) : R) ^ k := by
            rw [pow_succ', pow_succ']; ring
        _ = (((u⁻¹ : Rˣ) : R) * (u : R)) * qNat u k + (u : R) ^ (k + 1) +
              ((u⁻¹ : Rˣ) : R) * ((u⁻¹ : Rˣ) : R) ^ k := by
            rw [hu, hu']
        _ = ((u⁻¹ : Rˣ) : R) * qNat u (k + 1) + (u : R) ^ (k + 1) := by
            rw [qNat_succ]; ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qNat_succ, ih, inv_inv, h1]

lemma qNat_add (u : Rˣ) (a b : ℕ) :
    qNat u (a + b) = qNat u a * (u : R) ^ b + ((u⁻¹ : Rˣ) : R) ^ a * qNat u b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, qNat_succ, ih, qNat_succ]
    calc (u : R) * (qNat u a * (u : R) ^ b + ((u⁻¹ : Rˣ) : R) ^ a * qNat u b) +
          ((u⁻¹ : Rˣ) : R) ^ (a + b)
        = qNat u a * ((u : R) * (u : R) ^ b) +
          ((u⁻¹ : Rˣ) : R) ^ a * ((u : R) * qNat u b + ((u⁻¹ : Rˣ) : R) ^ b) := by
          rw [pow_add]; ring
      _ = qNat u a * (u : R) ^ (b + 1) +
          ((u⁻¹ : Rˣ) : R) ^ a * ((u : R) * qNat u b + ((u⁻¹ : Rˣ) : R) ^ b) := by
          rw [pow_succ']

/-- Integer quantum integer $[n]_u$ for a unit $u \in R^\times$ and $n \in \mathbb{Z}$, completely
denominator-free over any commutative ring. -/
def qInt (u : Rˣ) : ℤ → R
  | Int.ofNat n => qNat u n
  | Int.negSucc n => -qNat u (n + 1)

@[simp]
lemma qInt_zero (u : Rˣ) : qInt u 0 = 0 := rfl

@[simp]
lemma qInt_natCast (u : Rˣ) (n : ℕ) : qInt u (n : ℤ) = qNat u n := rfl

@[simp]
lemma qInt_one (u : Rˣ) : qInt u 1 = 1 := qNat_one u

lemma qInt_neg_one (u : Rˣ) : qInt u (-1) = -1 := by
  change -qNat u 1 = -1; simp

@[simp]
lemma qInt_neg (u : Rˣ) (n : ℤ) : qInt u (-n) = -qInt u n := by
  cases n with
  | ofNat m =>
    cases m with
    | zero => simp
    | succ k => rfl
  | negSucc k =>
    change qNat u (k + 1) = -(-qNat u (k + 1))
    ring

@[simp]
lemma qInt_inv (u : Rˣ) (n : ℤ) : qInt u⁻¹ n = qInt u n := by
  cases n with
  | ofNat m => exact qNat_inv u m
  | negSucc m => change -qNat u⁻¹ (m + 1) = -qNat u (m + 1); rw [qNat_inv]

@[simp]
lemma qInt_one_unit (n : ℤ) : qInt (1 : Rˣ) n = (n : R) := by
  cases n with
  | ofNat m => simpa using qNat_one_unit (R := R) m
  | negSucc m =>
    change -qNat (1 : Rˣ) (m + 1) = Int.cast (Int.negSucc m)
    rw [qNat_one_unit, Int.cast_negSucc]

lemma qInt_map {R' : Type*} [CommRing R'] (φ : R →+* R') (u : Rˣ) (n : ℤ) :
    φ (qInt u n) = qInt (Units.map φ.toMonoidHom u) n := by
  cases n with
  | ofNat m => exact qNat_map φ u m
  | negSucc m =>
    change φ (-qNat u (m + 1)) = -qNat (Units.map φ.toMonoidHom u) (m + 1)
    rw [map_neg, qNat_map]

lemma qInt_mul_sub (u : Rˣ) (n : ℤ) :
    ((u : R) - (u⁻¹ : Rˣ)) * qInt u n = ((u ^ n : Rˣ) : R) - ((u ^ (-n) : Rˣ) : R) := by
  cases n with
  | ofNat m =>
    simpa [zpow_neg, Units.val_zpow_eq_zpow_val] using qNat_mul_sub u m
  | negSucc m =>
    have h := qNat_mul_sub u (m + 1)
    have h1 : ((u ^ Int.negSucc m : Rˣ) : R) = ((u⁻¹ : Rˣ) : R) ^ (m + 1) := by
      rw [← Units.val_pow_eq_pow_val]; congr 1
    have h2 : ((u ^ (-Int.negSucc m) : Rˣ) : R) = (u : R) ^ (m + 1) := by
      rw [← Units.val_pow_eq_pow_val]; congr 1
    change ((u : R) - (u⁻¹ : Rˣ)) * (-qNat u (m + 1)) =
      ((u ^ Int.negSucc m : Rˣ) : R) - ((u ^ (-Int.negSucc m) : Rˣ) : R)
    rw [mul_neg, h, h1, h2]; ring

lemma qInt_add (u : Rˣ) (a b : ℤ) :
    qInt u (a + b) = qInt u a * ((u ^ b : Rˣ) : R) + ((u ^ (-a) : Rˣ) : R) * qInt u b := by
  have haux : ∀ (v : Rˣ) (m k : ℕ),
      qInt v ((m : ℤ) - (k : ℤ)) =
        qNat v m * ((v ^ (-(k : ℤ)) : Rˣ) : R) - ((v ^ (-(m : ℤ)) : Rˣ) : R) * qNat v k := by
    intro v m k
    by_cases hmk : k ≤ m
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
      have h1 : ((k + d : ℕ) : ℤ) - (k : ℤ) = (d : ℤ) := by omega
      rw [h1, qInt_natCast]
      have h2 := qNat_add v d k
      rw [Nat.add_comm] at h2
      have hmul := congrArg (· * ((v ^ (-(k : ℤ)) : Rˣ) : R)) h2
      have huk : (v : R) ^ k * ((v ^ (-(k : ℤ)) : Rˣ) : R) = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul]
        norm_cast; simp
      have hudd : ((v⁻¹ : Rˣ) : R) ^ d * ((v ^ (-(k : ℤ)) : Rˣ) : R) =
          ((v ^ (-((k + d : ℕ) : ℤ)) : Rˣ) : R) := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul]
        congr 1; rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add]; congr 1; omega
      rw [add_mul, mul_assoc, huk, mul_one, mul_comm (((v⁻¹ : Rˣ) : R) ^ d), mul_assoc,
        hudd] at hmul
      linear_combination -hmul
    · push Not at hmk
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk.le
      have h1 : (m : ℤ) - ((m + d : ℕ) : ℤ) = -(d : ℤ) := by omega
      rw [h1, qInt_neg, qInt_natCast]
      have h6 : qNat v (m + d) =
          qNat v m * ((v⁻¹ : Rˣ) : R) ^ d + (v : R) ^ m * qNat v d := by
        have := qNat_add v⁻¹ m d
        rw [qNat_inv, qNat_inv, qNat_inv, inv_inv] at this
        simpa [Units.val_pow_eq_pow_val] using this
      have hmul6 := congrArg (((v ^ (-(m : ℤ)) : Rˣ) : R) * ·) h6
      have ha : ((v ^ (-(m : ℤ)) : Rˣ) : R) * (v : R) ^ m = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul]
        norm_cast; simp
      have hb : ((v ^ (-(m : ℤ)) : Rˣ) : R) * ((v⁻¹ : Rˣ) : R) ^ d =
          ((v ^ (-((m + d : ℕ) : ℤ)) : Rˣ) : R) := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul]
        congr 1; rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add]; congr 1; omega
      rw [mul_add, ← mul_assoc, mul_comm (((v ^ (-(m : ℤ)) : Rˣ) : R)) (qNat v m),
        mul_assoc (qNat v m), hb, ← mul_assoc, ha, one_mul] at hmul6
      linear_combination hmul6
  cases a with
  | ofNat ma =>
    cases b with
    | ofNat mb =>
      have hp1 : ((u ^ (mb : ℤ) : Rˣ) : R) = (u : R) ^ mb := by
        rw [zpow_natCast, Units.val_pow_eq_pow_val]
      have hp2 : ((u ^ (-(ma : ℤ)) : Rˣ) : R) = ((u⁻¹ : Rˣ) : R) ^ ma := by
        rw [← Units.val_pow_eq_pow_val]; congr 1; rw [zpow_neg, ← inv_zpow, zpow_natCast]
      change qNat u (ma + mb) =
        qNat u ma * ((u ^ (mb : ℤ) : Rˣ) : R) + ((u ^ (-(ma : ℤ)) : Rˣ) : R) * qNat u mb
      rw [hp1, hp2]; exact qNat_add u ma mb
    | negSucc kb =>
      change qInt u ((ma : ℤ) + Int.negSucc kb) =
        qNat u ma * ((u ^ Int.negSucc kb : Rˣ) : R) +
          ((u ^ (-(ma : ℤ)) : Rˣ) : R) * (-qNat u (kb + 1))
      have heq : (ma : ℤ) + Int.negSucc kb = (ma : ℤ) - ((kb + 1 : ℕ) : ℤ) := by omega
      have hp : ((u ^ Int.negSucc kb : Rˣ) : R) = ((u ^ (-((kb + 1 : ℕ) : ℤ)) : Rˣ) : R) := by
        congr 2
      rw [heq, hp, haux u ma (kb + 1)]; ring
  | negSucc ka =>
    cases b with
    | ofNat mb =>
      change qInt u (Int.negSucc ka + (mb : ℤ)) =
        (-qNat u (ka + 1)) * ((u ^ (mb : ℤ) : Rˣ) : R) +
          ((u ^ (-Int.negSucc ka) : Rˣ) : R) * qNat u mb
      have hneg : Int.negSucc ka + (mb : ℤ) = -(((ka + 1 : ℕ) : ℤ) - (mb : ℤ)) := by omega
      rw [hneg, qInt_neg, ← qInt_inv u, haux u⁻¹ (ka + 1) mb, qNat_inv, qNat_inv]
      have hp1 : (((u⁻¹) ^ (-(mb : ℤ)) : Rˣ) : R) = ((u ^ (mb : ℤ) : Rˣ) : R) := by
        congr 1; simp
      have hp2 : (((u⁻¹) ^ (-((ka + 1 : ℕ) : ℤ)) : Rˣ) : R) =
          ((u ^ (-Int.negSucc ka) : Rˣ) : R) := rfl
      rw [hp1, hp2]; ring
    | negSucc kb =>
      change qInt u (Int.negSucc ka + Int.negSucc kb) =
        (-qNat u (ka + 1)) * ((u ^ Int.negSucc kb : Rˣ) : R) +
          ((u ^ (-Int.negSucc ka) : Rˣ) : R) * (-qNat u (kb + 1))
      have heq : Int.negSucc ka + Int.negSucc kb = -(((ka + 1) + (kb + 1) : ℕ) : ℤ) := by omega
      rw [heq, qInt_neg, qInt_natCast]
      have h := qNat_add u⁻¹ (ka + 1) (kb + 1)
      rw [qNat_inv, qNat_inv, qNat_inv, inv_inv] at h
      have hp1 : (((u⁻¹ : Rˣ) : R) ^ (kb + 1)) = ((u ^ Int.negSucc kb : Rˣ) : R) := by
        rw [← Units.val_pow_eq_pow_val]; congr 1
      have hp2 : ((u : R) ^ (ka + 1)) = ((u ^ (-Int.negSucc ka) : Rˣ) : R) := by
        rw [← Units.val_pow_eq_pow_val]; congr 1
      rw [h, hp1, hp2]; ring

end QInt

/-! ### 2. Type-$B_r$ Weights, Coroots, and Quantum Serre Addition Lemmas -/

section RootHelpers

/-- Doubled simple root $2\alpha_i$ of $\mathfrak{so}_{2r+1}$: $2(\epsilon_i - \epsilon_{i+1})$
for $i < r - 1$ and $2\epsilon_{r-1}$ for $i = r - 1$. -/
def soOddSimpleRoot (r : ℕ) (i : Fin r) : Fin r → ℤ :=
  if i.1 + 1 < r then
    fun a ↦ if a.1 = i.1 then 2 else if a.1 = i.1 + 1 then -2 else 0
  else
    fun a ↦ if a.1 = i.1 then 2 else 0

/-- Exponent of $q = s^2$ in $K_i$ acting on a doubled weight $w = 2\gamma$:
$w_i - w_{i+1}$ for $i < r - 1$, and $w_{r-1}$ for $i = r - 1$. -/
def soOddKExp (r : ℕ) (i : Fin r) (w : Fin r → ℤ) : ℤ :=
  if h : i.1 + 1 < r then w i - w ⟨i.1 + 1, h⟩ else w i

/-- Coroot pairing $\langle \alpha_i^\vee, \gamma \rangle$ on a doubled weight $w = 2\gamma$:
$(w_i - w_{i+1}) / 2$ for $i < r - 1$, and $w_{r-1}$ for $i = r - 1$. -/
def soOddCoroot (r : ℕ) (i : Fin r) (w : Fin r → ℤ) : ℤ :=
  if h : i.1 + 1 < r then (w i - w ⟨i.1 + 1, h⟩) / 2 else w i

/-- Dot product $\langle u, v \rangle = \sum_{a=0}^{r-1} u_a v_a$ on doubled weights. -/
def soOddWeightDot (r : ℕ) (u v : Fin r → ℤ) : ℤ :=
  ∑ a : Fin r, u a * v a

/-- Symmetrized Cartan pairing $c_{ij} = \text{soOddKExp}(i, 2\alpha_j)$. -/
def soOddCartan (r : ℕ) (i j : Fin r) : ℤ :=
  soOddKExp r i (soOddSimpleRoot r j)

/-- Simple-root quantum parameter $q_i$: $q^2 = s^4$ for long roots $i < r - 1$, and $q = s^2$
for the short root $i = r - 1$. -/
def soOddQi (r : ℕ) {R : Type*} [CommRing R] (s : Rˣ) (i : Fin r) : Rˣ :=
  if i.1 + 1 < r then s ^ 4 else s ^ 2

@[simp]
lemma soOddKExp_zero (r : ℕ) (i : Fin r) : soOddKExp r i 0 = 0 := by
  unfold soOddKExp; split_ifs <;> simp

@[simp]
lemma soOddKExp_add (r : ℕ) (i : Fin r) (u v : Fin r → ℤ) :
    soOddKExp r i (u + v) = soOddKExp r i u + soOddKExp r i v := by
  unfold soOddKExp; split_ifs <;> simp; ring

@[simp]
lemma soOddKExp_neg (r : ℕ) (i : Fin r) (u : Fin r → ℤ) :
    soOddKExp r i (-u) = -soOddKExp r i u := by
  unfold soOddKExp; split_ifs <;> simp; ring

@[simp]
lemma soOddCoroot_zero (r : ℕ) (i : Fin r) : soOddCoroot r i 0 = 0 := by
  unfold soOddCoroot; split_ifs <;> simp

lemma soOddCoroot_add_of_even (r : ℕ) (i : Fin r) (u v : Fin r → ℤ)
    (hu : ∀ h : i.1 + 1 < r, Even (u i - u ⟨i.1 + 1, h⟩))
    (hv : ∀ h : i.1 + 1 < r, Even (v i - v ⟨i.1 + 1, h⟩)) :
    soOddCoroot r i (u + v) = soOddCoroot r i u + soOddCoroot r i v := by
  unfold soOddCoroot
  split_ifs with h
  · obtain ⟨a, ha⟩ := hu h
    obtain ⟨b, hb⟩ := hv h
    have hsum : (u + v) i - (u + v) ⟨i.1 + 1, h⟩ = (a + b) + (a + b) := by
      simp only [Pi.add_apply]; omega
    rw [hsum, ha, hb]; omega
  · simp

lemma soOddQi_zpow_coroot {R : Type*} [CommRing R] (r : ℕ) (s : Rˣ) (i : Fin r)
    (w : Fin r → ℤ) (hw : ∀ h : i.1 + 1 < r, Even (w i - w ⟨i.1 + 1, h⟩)) :
    soOddQi r s i ^ soOddCoroot r i w = (s ^ 2) ^ soOddKExp r i w := by
  unfold soOddQi soOddCoroot soOddKExp
  split_ifs with h
  · obtain ⟨a, ha⟩ := hw h
    have hdiv : (w i - w ⟨i.1 + 1, h⟩) / 2 = a := by omega
    rw [hdiv, ha]
    have h4 : (s ^ (4 : ℕ) : Rˣ) = (s ^ (2 : ℕ)) ^ (2 : ℕ) := by rw [← pow_mul]
    rw [h4, ← zpow_natCast (s ^ 2) 2, ← zpow_mul]
    congr 1; omega
  · rfl

lemma soOddCartan_self (r : ℕ) (i : Fin r) :
    soOddCartan r i i = if i.1 + 1 < r then 4 else 2 := by
  unfold soOddCartan soOddKExp soOddSimpleRoot
  split_ifs <;> simp

lemma soOddCartan_adj (r : ℕ) (i j : Fin r) (h : Int.natAbs ((i.1 : ℤ) - j.1) = 1) :
    soOddCartan r i j = -2 := by
  unfold soOddCartan soOddKExp soOddSimpleRoot
  split_ifs <;> simp <;> omega

lemma soOddCartan_far (r : ℕ) (i j : Fin r) (h : 2 ≤ Int.natAbs ((i.1 : ℤ) - j.1)) :
    soOddCartan r i j = 0 := by
  unfold soOddCartan soOddKExp soOddSimpleRoot
  split_ifs <;> simp <;> omega

lemma soOddWeightDot_symm (r : ℕ) (u v : Fin r → ℤ) :
    soOddWeightDot r u v = soOddWeightDot r v u :=
  Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

@[simp]
lemma soOddWeightDot_add_left (r : ℕ) (u₁ u₂ v : Fin r → ℤ) :
    soOddWeightDot r (u₁ + u₂) v = soOddWeightDot r u₁ v + soOddWeightDot r u₂ v := by
  simp [soOddWeightDot, add_mul, Finset.sum_add_distrib]

@[simp]
lemma soOddWeightDot_add_right (r : ℕ) (u v₁ v₂ : Fin r → ℤ) :
    soOddWeightDot r u (v₁ + v₂) = soOddWeightDot r u v₁ + soOddWeightDot r u v₂ := by
  simp [soOddWeightDot, mul_add, Finset.sum_add_distrib]

@[simp]
lemma soOddWeightDot_neg_left (r : ℕ) (u v : Fin r → ℤ) :
    soOddWeightDot r (-u) v = -soOddWeightDot r u v := by
  simp [soOddWeightDot, Finset.sum_neg_distrib]

@[simp]
lemma soOddWeightDot_neg_right (r : ℕ) (u v : Fin r → ℤ) :
    soOddWeightDot r u (-v) = -soOddWeightDot r u v := by
  simp [soOddWeightDot, Finset.sum_neg_distrib]

@[simp]
lemma soOddWeightDot_zero_left (r : ℕ) (v : Fin r → ℤ) : soOddWeightDot r 0 v = 0 := by
  simp [soOddWeightDot]

@[simp]
lemma soOddWeightDot_zero_right (r : ℕ) (u : Fin r → ℤ) : soOddWeightDot r u 0 = 0 := by
  simp [soOddWeightDot]

lemma soOddWeightDot_simpleRoot (r : ℕ) (i : Fin r) (w : Fin r → ℤ) :
    soOddWeightDot r (soOddSimpleRoot r i) w = 2 * soOddKExp r i w := by
  unfold soOddWeightDot soOddSimpleRoot soOddKExp
  split_ifs with h
  · have hsum : ∀ a : Fin r,
        (if a.1 = i.1 then (2 : ℤ) else if a.1 = i.1 + 1 then -2 else 0) * w a =
        (if a = i then 2 * w a else 0) + (if a = ⟨i.1 + 1, h⟩ then (-2) * w a else 0) := by
      intro a
      by_cases h1 : a = i
      · subst h1; simp [Fin.ext_iff]
      · by_cases h2 : a = ⟨i.1 + 1, h⟩
        · subst h2; simp [Fin.ext_iff]
        · have h1' : a.1 ≠ i.1 := fun he ↦ h1 (Fin.ext he)
          have h2' : a.1 ≠ i.1 + 1 := fun he ↦ h2 (Fin.ext he)
          simp [h1, h2, h1', h2']
    simp only [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  · have hsum : ∀ a : Fin r, (if a.1 = i.1 then (2 : ℤ) else 0) * w a =
        if a = i then 2 * w a else 0 := by
      intro a
      by_cases h1 : a = i
      · subst h1; simp
      · have h1' : a.1 ≠ i.1 := fun he ↦ h1 (Fin.ext he)
        simp [h1, h1']
    simp only [hsum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma soOddWeightDot_twoRho_simpleRoot (r : ℕ) (i : Fin r) :
    soOddWeightDot r (soOddTwoRho r) (soOddSimpleRoot r i) =
      if i.1 + 1 < r then 4 else 2 := by
  have hi := i.isLt
  rw [soOddWeightDot_symm, soOddWeightDot_simpleRoot]
  unfold soOddKExp
  split_ifs with h
  · change 2 * ((2 * (r : ℤ) - 2 * (i.1 : ℤ) - 1) -
      (2 * (r : ℤ) - 2 * ((i.1 + 1 : ℕ) : ℤ) - 1)) = 4
    push_cast; ring
  · change 2 * (2 * (r : ℤ) - 2 * (i.1 : ℤ) - 1) = 2
    omega

lemma soOddCartan_def (r : ℕ) (i j : Fin r) :
    soOddCartan r i j = soOddKExp r i (soOddSimpleRoot r j) := rfl

lemma soOddSimpleRoot_apply (r : ℕ) (i a : Fin r) :
    soOddSimpleRoot r i a =
      if i.1 + 1 < r then
        if a.1 = i.1 then 2 else if a.1 = i.1 + 1 then -2 else 0
      else
        if a.1 = i.1 then 2 else 0 := by
  by_cases h : i.1 + 1 < r <;> simp [soOddSimpleRoot, h]

lemma soOddSimpleRoot_self_ne_zero (r : ℕ) (i : Fin r) :
    soOddSimpleRoot r i i ≠ 0 := by
  unfold soOddSimpleRoot; split_ifs <;> simp

lemma soOddSimpleRoot_even (r : ℕ) (i : Fin r) (hlt : i.1 + 1 < r) :
    Even (soOddSimpleRoot r i i - soOddSimpleRoot r i ⟨i.1 + 1, hlt⟩) := by
  unfold soOddSimpleRoot
  simp only [hlt, ↓reduceIte, Nat.add_eq_left, one_ne_zero, Int.reduceNeg, sub_neg_eq_add,
    Int.reduceAdd]
  exact ⟨2, by ring⟩

lemma soOddCoroot_apply (r : ℕ) (i : Fin r) (w : Fin r → ℤ) :
    soOddCoroot r i w =
      if h : i.1 + 1 < r then (w i - w ⟨i.1 + 1, h⟩) / 2 else w i := rfl

lemma soOddCoroot_self (r : ℕ) (i : Fin r) :
    soOddCoroot r i (soOddSimpleRoot r i) = 2 := by
  unfold soOddCoroot soOddSimpleRoot
  split_ifs <;> simp

lemma soOddQi_map {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    (r : ℕ) (s : Rˣ) (i : Fin r) :
    soOddQi r (Units.map φ.toMonoidHom s) i = Units.map φ.toMonoidHom (soOddQi r s i) := by
  unfold soOddQi; split_ifs <;> simp [map_pow]

lemma soOddQi_apply {R : Type*} [CommRing R] (r : ℕ) (s : Rˣ) (i : Fin r) :
    soOddQi r s i = if i.1 + 1 < r then s ^ 4 else s ^ 2 := rfl

lemma soOddKExp_apply (r : ℕ) (i : Fin r) (w : Fin r → ℤ) :
    soOddKExp r i w = if h : i.1 + 1 < r then w i - w ⟨i.1 + 1, h⟩ else w i := rfl

lemma soOddWeightDot_apply (r : ℕ) (u v : Fin r → ℤ) :
    soOddWeightDot r u v = ∑ a : Fin r, u a * v a := rfl

end RootHelpers

/-! ### 3. Ring-Level $q$-Serre Addition Lemmas -/

section SerreAlgebra

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A]

lemma qSerre0_add {x₁ x₂ y₁ y₂ : A}
    (h1 : x₁ * y₁ = y₁ * x₁) (h2 : x₂ * y₂ = y₂ * x₂)
    (h12 : x₁ * y₂ = y₂ * x₁) (h21 : y₁ * x₂ = x₂ * y₁) :
    (x₁ + x₂) * (y₁ + y₂) = (y₁ + y₂) * (x₁ + x₂) := by
  simp only [mul_add, add_mul, h1, h2, h12, h21]
  abel

lemma qSerre1_add (u : Rˣ) {x₁ x₂ y₁ y₂ : A}
    (hxx : x₁ * x₂ = ((u ^ 2 : Rˣ) : R) • (x₂ * x₁))
    (hxy : x₁ * y₂ = ((u⁻¹ : Rˣ) : R) • (y₂ * x₁))
    (hyx : y₁ * x₂ = ((u⁻¹ : Rˣ) : R) • (x₂ * y₁))
    (hs1 : x₁ * x₁ * y₁ - ((u : R) + (u⁻¹ : Rˣ)) • (x₁ * y₁ * x₁) + y₁ * x₁ * x₁ = 0)
    (hs2 : x₂ * x₂ * y₂ - ((u : R) + (u⁻¹ : Rˣ)) • (x₂ * y₂ * x₂) + y₂ * x₂ * x₂ = 0) :
    (x₁ + x₂) * (x₁ + x₂) * (y₁ + y₂) -
      ((u : R) + (u⁻¹ : Rˣ)) • ((x₁ + x₂) * (y₁ + y₂) * (x₁ + x₂)) +
      (y₁ + y₂) * (x₁ + x₂) * (x₁ + x₂) = 0 := by
  set a : R := (u : R)
  set b : R := ((u⁻¹ : Rˣ) : R)
  have hab : a * b = 1 := by exact_mod_cast u.mul_inv
  have hba : b * a = 1 := mul_comm a b ▸ hab
  have hxx' : x₁ * x₂ = (a ^ 2) • (x₂ * x₁) := by simpa [a, Units.val_pow_eq_pow_val] using hxx
  have hxy' : x₁ * y₂ = b • (y₂ * x₁) := hxy
  have hyx' : y₁ * x₂ = b • (x₂ * y₁) := hyx
  have h12 : x₁ * x₂ * y₁ = (a ^ 2) • (x₂ * (x₁ * y₁)) := by
    rw [hxx', smul_mul_assoc, mul_assoc]
  have h21 : x₂ * x₁ * y₁ = x₂ * (x₁ * y₁) := mul_assoc _ _ _
  have hx1y1x2 : x₁ * y₁ * x₂ = a • (x₂ * (x₁ * y₁)) := by
    rw [mul_assoc, hyx', mul_smul_comm, ← mul_assoc, hxx', smul_mul_assoc, mul_assoc, smul_smul]
    congr 1; rw [sq, ← mul_assoc, hba, one_mul]
  have hy1x1x2 : y₁ * x₁ * x₂ = a • (x₂ * (y₁ * x₁)) := by
    rw [mul_assoc, hxx', mul_smul_comm, ← mul_assoc, hyx', smul_mul_assoc, mul_assoc, smul_smul]
    congr 1; rw [sq, mul_assoc, hab, mul_one]
  have hy1x2x1 : y₁ * x₂ * x₁ = b • (x₂ * (y₁ * x₁)) := by rw [hyx', smul_mul_assoc, mul_assoc]
  have hx2y1x1 : x₂ * y₁ * x₁ = x₂ * (y₁ * x₁) := mul_assoc _ _ _
  have hx2x2y1 : x₂ * x₂ * y₁ = x₂ * (x₂ * y₁) := mul_assoc _ _ _
  have hx2y1x2 : x₂ * y₁ * x₂ = b • (x₂ * (x₂ * y₁)) := by rw [mul_assoc, hyx', mul_smul_comm]
  have hy1x2x2 : y₁ * x₂ * x₂ = (b ^ 2) • (x₂ * (x₂ * y₁)) := by
    rw [hyx', smul_mul_assoc, mul_assoc, hyx', mul_smul_comm, smul_smul, sq]
  have hx1x1y2 : x₁ * x₁ * y₂ = (b ^ 2) • (y₂ * (x₁ * x₁)) := by
    rw [mul_assoc, hxy', mul_smul_comm, ← mul_assoc, hxy', smul_mul_assoc, smul_smul, mul_assoc, sq]
  have hx1y2x1 : x₁ * y₂ * x₁ = b • (y₂ * (x₁ * x₁)) := by rw [hxy', smul_mul_assoc, mul_assoc]
  have hy2x1x1 : y₂ * x₁ * x₁ = y₂ * (x₁ * x₁) := mul_assoc _ _ _
  have hx1x2y2 : x₁ * x₂ * y₂ = a • (x₂ * (y₂ * x₁)) := by
    rw [hxx', smul_mul_assoc, mul_assoc, hxy', mul_smul_comm, smul_smul]
    congr 1; rw [sq, mul_assoc, hab, mul_one]
  have hx2x1y2 : x₂ * x₁ * y₂ = b • (x₂ * (y₂ * x₁)) := by rw [mul_assoc, hxy', mul_smul_comm]
  have hx1y2x2 : x₁ * y₂ * x₂ = a • (y₂ * (x₂ * x₁)) := by
    rw [hxy', smul_mul_assoc, mul_assoc, hxx', mul_smul_comm, smul_smul]
    congr 1; rw [sq, ← mul_assoc, hba, one_mul]
  have hx2y2x1 : x₂ * y₂ * x₁ = x₂ * (y₂ * x₁) := mul_assoc _ _ _
  have hy2x1x2 : y₂ * x₁ * x₂ = (a ^ 2) • (y₂ * (x₂ * x₁)) := by rw [mul_assoc, hxx', mul_smul_comm]
  have hy2x2x1 : y₂ * x₂ * x₁ = y₂ * (x₂ * x₁) := mul_assoc _ _ _
  have c1 : a ^ 2 + 1 - (a + b) * a = 0 := by linear_combination -hba
  have c2 : (1 : R) - (a + b) * b + b ^ 2 = 0 := by linear_combination -hab
  have c3 : b ^ 2 - (a + b) * b + 1 = 0 := by linear_combination -hab
  have c4 : -((a + b) * a) + a ^ 2 + 1 = 0 := by linear_combination -hba
  have hexp :
      (x₁ + x₂) * (x₁ + x₂) * (y₁ + y₂) -
        (a + b) • ((x₁ + x₂) * (y₁ + y₂) * (x₁ + x₂)) +
        (y₁ + y₂) * (x₁ + x₂) * (x₁ + x₂) =
      (x₁ * x₁ * y₁ - (a + b) • (x₁ * y₁ * x₁) + y₁ * x₁ * x₁) +
      (x₂ * x₂ * y₂ - (a + b) • (x₂ * y₂ * x₂) + y₂ * x₂ * x₂) +
      (a ^ 2 + 1 - (a + b) * a) • (x₂ * (x₁ * y₁)) +
      (1 - (a + b) * b + b ^ 2) • (x₂ * (x₂ * y₁)) +
      (b ^ 2 - (a + b) * b + 1) • (y₂ * (x₁ * x₁)) +
      (-((a + b) * a) + a ^ 2 + 1) • (y₂ * (x₂ * x₁)) := by
    simp only [add_mul, mul_add, h12, h21, hx1y1x2, hy1x1x2, hy1x2x1, hx2y1x1, hx2x2y1,
      hx2y1x2, hy1x2x2, hx1x1y2, hx1y2x1, hy2x1x1, hx1x2y2, hx2x1y2, hx1y2x2, hx2y2x1, hy2x1x2,
      hy2x2x1]
    module
  rw [hexp, hs1, hs2, c1, c2, c3, c4]
  simp

lemma qSerre2_add (q : Rˣ) {x₁ x₂ y₁ y₂ : A}
    (hxx : x₁ * x₂ = ((q ^ 2 : Rˣ) : R) • (x₂ * x₁))
    (hxy : x₁ * y₂ = ((q⁻¹ ^ 2 : Rˣ) : R) • (y₂ * x₁))
    (hyx : y₁ * x₂ = ((q⁻¹ ^ 2 : Rˣ) : R) • (x₂ * y₁))
    (hs1 : x₁ * x₁ * x₁ * y₁ - (((q ^ 2 : Rˣ) : R) + 1 + ((q⁻¹ ^ 2 : Rˣ) : R)) •
        (x₁ * x₁ * y₁ * x₁) + (((q ^ 2 : Rˣ) : R) + 1 + ((q⁻¹ ^ 2 : Rˣ) : R)) •
        (x₁ * y₁ * x₁ * x₁) - y₁ * x₁ * x₁ * x₁ = 0)
    (hs2 : x₂ * x₂ * x₂ * y₂ - (((q ^ 2 : Rˣ) : R) + 1 + ((q⁻¹ ^ 2 : Rˣ) : R)) •
        (x₂ * x₂ * y₂ * x₂) + (((q ^ 2 : Rˣ) : R) + 1 + ((q⁻¹ ^ 2 : Rˣ) : R)) •
        (x₂ * y₂ * x₂ * x₂) - y₂ * x₂ * x₂ * x₂ = 0) :
    (x₁ + x₂) * (x₁ + x₂) * (x₁ + x₂) * (y₁ + y₂) -
      (((q ^ 2 : Rˣ) : R) + 1 + ((q⁻¹ ^ 2 : Rˣ) : R)) •
        ((x₁ + x₂) * (x₁ + x₂) * (y₁ + y₂) * (x₁ + x₂)) +
      (((q ^ 2 : Rˣ) : R) + 1 + ((q⁻¹ ^ 2 : Rˣ) : R)) •
        ((x₁ + x₂) * (y₁ + y₂) * (x₁ + x₂) * (x₁ + x₂)) -
      (y₁ + y₂) * (x₁ + x₂) * (x₁ + x₂) * (x₁ + x₂) = 0 := by
  set a : R := ((q ^ 2 : Rˣ) : R)
  set b : R := ((q⁻¹ ^ 2 : Rˣ) : R)
  have hab : a * b = 1 := by
    change ((q ^ 2 : Rˣ) : R) * ((q⁻¹ ^ 2 : Rˣ) : R) = 1
    rw [← Units.val_mul]; norm_cast; simp
  set c : R := a + 1 + b
  have hxx' : ∀ z : A, x₁ * (x₂ * z) = a • (x₂ * (x₁ * z)) := fun z ↦ by
    rw [← mul_assoc, hxx, smul_mul_assoc, mul_assoc]
  have hxy' : ∀ z : A, x₁ * (y₂ * z) = b • (y₂ * (x₁ * z)) := fun z ↦ by
    rw [← mul_assoc, hxy, smul_mul_assoc, mul_assoc]
  have hyx' : ∀ z : A, y₁ * (x₂ * z) = b • (x₂ * (y₁ * z)) := fun z ↦ by
    rw [← mul_assoc, hyx, smul_mul_assoc, mul_assoc]
  have hs1' : x₁ * (x₁ * (x₁ * y₁)) - c • (x₁ * (x₁ * (y₁ * x₁))) +
      c • (x₁ * (y₁ * (x₁ * x₁))) - y₁ * (x₁ * (x₁ * x₁)) = 0 := by
    simpa only [mul_assoc] using hs1
  have hs2' : x₂ * (x₂ * (x₂ * y₂)) - c • (x₂ * (x₂ * (y₂ * x₂))) +
      c • (x₂ * (y₂ * (x₂ * x₂))) - y₂ * (x₂ * (x₂ * x₂)) = 0 := by
    simpa only [mul_assoc] using hs2
  have hL :
      (x₁ + x₂) * (x₁ + x₂) * (x₁ + x₂) * (y₁ + y₂) -
        c • ((x₁ + x₂) * (x₁ + x₂) * (y₁ + y₂) * (x₁ + x₂)) +
        c • ((x₁ + x₂) * (y₁ + y₂) * (x₁ + x₂) * (x₁ + x₂)) -
        (y₁ + y₂) * (x₁ + x₂) * (x₁ + x₂) * (x₁ + x₂) =
      ((x₁ + x₂) * (x₁ + x₂) * (x₁ + x₂) * y₁ -
        c • ((x₁ + x₂) * (x₁ + x₂) * y₁ * (x₁ + x₂)) +
        c • ((x₁ + x₂) * y₁ * (x₁ + x₂) * (x₁ + x₂)) -
        y₁ * (x₁ + x₂) * (x₁ + x₂) * (x₁ + x₂)) +
      ((x₁ + x₂) * (x₁ + x₂) * (x₁ + x₂) * y₂ -
        c • ((x₁ + x₂) * (x₁ + x₂) * y₂ * (x₁ + x₂)) +
        c • ((x₁ + x₂) * y₂ * (x₁ + x₂) * (x₁ + x₂)) -
        y₂ * (x₁ + x₂) * (x₁ + x₂) * (x₁ + x₂)) := by
    simp only [mul_add, add_mul, mul_assoc]; module
  rw [hL]
  have k1 : 1 + a + a ^ 2 - c * (b * a * a) = 0 := by
    simp only [c]; linear_combination -(a ^ 2 + a + a * b + 1) * hab
  have k2 : -c * (1 + a) + c * (b * a + a * b * a) = 0 := by
    linear_combination c * (1 + a) * hab
  have k3 : c - (b + a * b + a * a * b) = 0 := by
    simp only [c]; linear_combination -(a + 1) * hab
  have k4 : 1 + a + a ^ 2 - c * (b * a + a * b * a) + c * (b * a * b * a) = 0 := by
    simp only [c]; linear_combination (a ^ 2 * b + a * b + a * b ^ 2 - a ^ 2 - a - a * b - 1) * hab
  have k5 : -c + c * (b + a * b) - (b * b + b * a * b + a * b * a * b) = 0 := by
    simp only [c]; linear_combination -(a * b - a - 1) * hab
  have k6 : 1 - c * b + c * b * b - b * b * b = 0 := by
    simp only [c]; linear_combination (b - 1) * hab
  have hpart1 :
      (x₁ + x₂) * (x₁ + x₂) * (x₁ + x₂) * y₁ -
        c • ((x₁ + x₂) * (x₁ + x₂) * y₁ * (x₁ + x₂)) +
        c • ((x₁ + x₂) * y₁ * (x₁ + x₂) * (x₁ + x₂)) -
        y₁ * (x₁ + x₂) * (x₁ + x₂) * (x₁ + x₂) = 0 := by
    have hexp1 :
        (x₁ + x₂) * (x₁ + x₂) * (x₁ + x₂) * y₁ -
          c • ((x₁ + x₂) * (x₁ + x₂) * y₁ * (x₁ + x₂)) +
          c • ((x₁ + x₂) * y₁ * (x₁ + x₂) * (x₁ + x₂)) -
          y₁ * (x₁ + x₂) * (x₁ + x₂) * (x₁ + x₂) =
        (x₁ * (x₁ * (x₁ * y₁)) - c • (x₁ * (x₁ * (y₁ * x₁))) +
          c • (x₁ * (y₁ * (x₁ * x₁))) - y₁ * (x₁ * (x₁ * x₁))) +
        (1 + a + a ^ 2 - c * (b * a * a)) • (x₂ * (x₁ * (x₁ * y₁))) +
        (-c * (1 + a) + c * (b * a + a * b * a)) • (x₂ * (x₁ * (y₁ * x₁))) +
        (c - (b + a * b + a * a * b)) • (x₂ * (y₁ * (x₁ * x₁))) +
        (1 + a + a ^ 2 - c * (b * a + a * b * a) + c * (b * a * b * a)) •
          (x₂ * (x₂ * (x₁ * y₁))) +
        (-c + c * (b + a * b) - (b * b + b * a * b + a * b * a * b)) •
          (x₂ * (x₂ * (y₁ * x₁))) +
        (1 - c * b + c * b * b - b * b * b) • (x₂ * (x₂ * (x₂ * y₁))) := by
      simp only [add_mul, mul_add, mul_assoc, hxx, hxx', hyx, hyx',
        smul_mul_assoc, mul_smul_comm, smul_smul]
      module
    rw [hexp1, hs1', k1, k2, k3, k4, k5, k6]
    simp
  have hpart2 :
      (x₁ + x₂) * (x₁ + x₂) * (x₁ + x₂) * y₂ -
        c • ((x₁ + x₂) * (x₁ + x₂) * y₂ * (x₁ + x₂)) +
        c • ((x₁ + x₂) * y₂ * (x₁ + x₂) * (x₁ + x₂)) -
        y₂ * (x₁ + x₂) * (x₁ + x₂) * (x₁ + x₂) = 0 := by
    have hexp2 :
        (x₁ + x₂) * (x₁ + x₂) * (x₁ + x₂) * y₂ -
          c • ((x₁ + x₂) * (x₁ + x₂) * y₂ * (x₁ + x₂)) +
          c • ((x₁ + x₂) * y₂ * (x₁ + x₂) * (x₁ + x₂)) -
          y₂ * (x₁ + x₂) * (x₁ + x₂) * (x₁ + x₂) =
        (x₂ * (x₂ * (x₂ * y₂)) - c • (x₂ * (x₂ * (y₂ * x₂))) +
          c • (x₂ * (y₂ * (x₂ * x₂))) - y₂ * (x₂ * (x₂ * x₂))) -
        (1 - c * b + c * b * b - b * b * b) • (y₂ * (x₁ * (x₁ * x₁))) -
        (-c + c * (b + a * b) - (b * b + b * a * b + a * b * a * b)) •
          (x₂ * (y₂ * (x₁ * x₁))) -
        (1 + a + a ^ 2 - c * (b * a + a * b * a) + c * (b * a * b * a)) •
          (y₂ * (x₂ * (x₁ * x₁))) -
        (c - (b + a * b + a * a * b)) • (x₂ * (x₂ * (y₂ * x₁))) -
        (-c * (1 + a) + c * (b * a + a * b * a)) • (x₂ * (y₂ * (x₂ * x₁))) -
        (1 + a + a ^ 2 - c * (b * a * a)) • (y₂ * (x₂ * (x₂ * x₁))) := by
      simp only [add_mul, mul_add, mul_assoc, hxx, hxx', hxy, hxy',
        smul_mul_assoc, mul_smul_comm, smul_smul]
      module
    rw [hexp2, hs2', k1, k2, k3, k4, k5, k6]
    simp
  rw [hpart1, hpart2, add_zero]

end SerreAlgebra

end CategoryTheory

