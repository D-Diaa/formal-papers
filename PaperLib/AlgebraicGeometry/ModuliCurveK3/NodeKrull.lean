/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.KrullDivisibility
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.SmoothDivision

/-!
# Krull-Intersection Divisibility at `A_{e-1}` Nodes

This module instantiates `AlgebraicGeometry.krull_div_of_local_div` for formal `A_{e-1}` node
completions `nodeSubring K e` (`e ≥ 1`), proving that formal divisibility descends to the local
ring of a Noetherian domain at a node.

## Main declarations

* `AlgebraicGeometry.nodeGenV`: the right-branch formal generator `Y^e ∈ nodeSubring K e`.
* `AlgebraicGeometry.nodeDeg` and `AlgebraicGeometry.nodeIdeal`: the `A_{e-1}` degree filtration
  on `nodeSubring K e`.
* `AlgebraicGeometry.node_krull_div_abstract`: Krull-intersection divisibility in `nodeSubring K e`
  for every `e ≥ 1`.
-/

@[expose] public section

namespace AlgebraicGeometry

universe u

section NodeKrull

/-- The right-branch generator `Y^e ∈ nodeSubring K e`. -/
noncomputable def nodeGenV (K : Type u) [Field K] {e : ℕ} (_he : 1 ≤ e) : nodeSubring K e :=
  ⟨(PowerSeries.X : PowerSeries (PowerSeries K)) ^ e, by
    intro i j hne
    rw [PowerSeries.coeff_X_pow] at hne
    by_cases hj : j = e
    · subst hj
      simp only [↓reduceIte] at hne
      have hi : i = 0 := by
        by_contra h0
        have : PowerSeries.coeff i (1 : PowerSeries K) = 0 := by
          rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
        exact hne this
      subst hi; exact ⟨-1, by omega⟩
    · simp [hj] at hne⟩

/-- The `A_{e-1}` degree of a monomial `X^a Y^b` in `nodeSubring K e`: `a + b` if `e = 1`, and
`min a b + (max a b - min a b) / e` if `e ≥ 2`. -/
def nodeDeg (e a b : ℕ) : ℕ :=
  if e = 1 then a + b else min a b + (max a b - min a b) / e

/-- If `(e : ℤ) ∣ a - b` and `b ≤ a` (`1 ≤ e`), then `e ∣ a - b` in `ℕ`. -/
private theorem nat_dvd_sub_of_int_dvd {e a b : ℕ} (he : 1 ≤ e)
    (hdvd : (e : ℤ) ∣ (a : ℤ) - (b : ℤ)) (hba : b ≤ a) : e ∣ a - b := by
  rcases hdvd with ⟨k, hk⟩
  have hcast : ((a - b : ℕ) : ℤ) = (e : ℤ) * k := by omega
  have hk0 : 0 ≤ k := by
    by_contra hlt
    have hk_neg : k ≤ -1 := by omega
    have h1 : (e : ℤ) * k ≤ -(e : ℤ) := by nlinarith
    omega
  refine ⟨k.toNat, ?_⟩
  have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
  have h2 : ((a - b : ℕ) : ℤ) = ((e * k.toNat : ℕ) : ℤ) := by
    push_cast; rw [hk_eq]; exact hcast
  exact_mod_cast h2

/-- If `(e : ℤ) ∣ a - b` and `a ≠ 0 ∨ b ≠ 0` (`1 ≤ e`), then `1 ≤ nodeDeg e a b`. -/
private theorem one_le_nodeDeg_of_dvd {e a b : ℕ} (he : 1 ≤ e)
    (hdvd : (e : ℤ) ∣ (a : ℤ) - (b : ℤ)) (hne : a ≠ 0 ∨ b ≠ 0) : 1 ≤ nodeDeg e a b := by
  unfold nodeDeg
  split_ifs with he1
  · omega
  · by_cases hmin0 : min a b = 0
    · by_cases ha0 : a = 0
      · subst ha0
        have hb0 : 0 < b := Nat.pos_of_ne_zero (hne.resolve_left (not_not.mpr rfl))
        have hdvd' : (e : ℤ) ∣ (b : ℤ) - (0 : ℕ) := by
          have : (b : ℤ) - ((0 : ℕ) : ℤ) = -(((0 : ℕ) : ℤ) - (b : ℤ)) := by ring
          rw [this]; exact dvd_neg.mpr hdvd
        have hnat : e ∣ b - 0 := nat_dvd_sub_of_int_dvd he hdvd' (Nat.zero_le b)
        rw [Nat.sub_zero] at hnat
        have hle : e ≤ b := Nat.le_of_dvd hb0 hnat
        have hdiv : 1 ≤ b / e := Nat.div_pos hle (by omega)
        rw [min_eq_left (Nat.zero_le _), max_eq_right (Nat.zero_le _), Nat.sub_zero]; omega
      · have hb0 : b = 0 := by omega
        subst hb0
        have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
        have hnat : e ∣ a - 0 := nat_dvd_sub_of_int_dvd he hdvd (Nat.zero_le a)
        rw [Nat.sub_zero] at hnat
        have hle : e ≤ a := Nat.le_of_dvd ha_pos hnat
        have hdiv : 1 ≤ a / e := Nat.div_pos hle (by omega)
        rw [min_eq_right (Nat.zero_le _), max_eq_left (Nat.zero_le _), Nat.sub_zero]; omega
    · have h1 : 1 ≤ min a b := Nat.pos_of_ne_zero hmin0
      have h2 : 0 ≤ (max a b - min a b) / e := Nat.zero_le _
      omega

/-- Superadditivity of `nodeDeg e` on pairs satisfying `(e : ℤ) ∣ a - b`. -/
theorem nodeDeg_add_le {e : ℕ} (he : 1 ≤ e) {a₁ b₁ a₂ b₂ : ℕ}
    (h1 : (e : ℤ) ∣ (a₁ : ℤ) - (b₁ : ℤ)) (h2 : (e : ℤ) ∣ (a₂ : ℤ) - (b₂ : ℤ)) :
    nodeDeg e a₁ b₁ + nodeDeg e a₂ b₂ ≤ nodeDeg e (a₁ + a₂) (b₁ + b₂) := by
  unfold nodeDeg
  split_ifs with he1
  · omega
  · have hmul : ∀ a b : ℕ, (e : ℤ) ∣ (a : ℤ) - (b : ℤ) →
        e * (min a b + (max a b - min a b) / e) = (e - 2) * min a b + (a + b) := fun a b hab ↦ by
      have hdvd : e ∣ max a b - min a b := by
        by_cases hle : b ≤ a
        · rw [max_eq_left hle, min_eq_right hle]
          exact nat_dvd_sub_of_int_dvd he hab hle
        · have hab' : (e : ℤ) ∣ (b : ℤ) - (a : ℤ) := by
            have : (b : ℤ) - (a : ℤ) = -((a : ℤ) - (b : ℤ)) := by ring
            rw [this]; exact dvd_neg.mpr hab
          rw [max_eq_right (by omega), min_eq_left (by omega)]
          exact nat_dvd_sub_of_int_dvd he hab' (by omega)
      have hdiv := Nat.mul_div_cancel' hdvd
      have hsum : min a b + max a b = a + b := min_add_max a b
      rw [mul_add, hdiv]
      have hge2 : 2 ≤ e := by omega
      have h1 : (e - 2) * min a b + 2 * min a b = e * min a b := by
        rw [← add_mul, Nat.sub_add_cancel hge2]
      omega
    have h12 : (e : ℤ) ∣ ((a₁ + a₂ : ℕ) : ℤ) - ((b₁ + b₂ : ℕ) : ℤ) := by
      have heq : ((a₁ + a₂ : ℕ) : ℤ) - ((b₁ + b₂ : ℕ) : ℤ) =
          ((a₁ : ℤ) - (b₁ : ℤ)) + ((a₂ : ℤ) - (b₂ : ℤ)) := by push_cast; ring
      rw [heq]; exact dvd_add h1 h2
    have hL1 := hmul a₁ b₁ h1
    have hL2 := hmul a₂ b₂ h2
    have hR := hmul (a₁ + a₂) (b₁ + b₂) h12
    have hmin : min a₁ b₁ + min a₂ b₂ ≤ min (a₁ + a₂) (b₁ + b₂) := by omega
    have hmul_le : e * (min a₁ b₁ + (max a₁ b₁ - min a₁ b₁) / e +
        (min a₂ b₂ + (max a₂ b₂ - min a₂ b₂) / e)) ≤
        e * (min (a₁ + a₂) (b₁ + b₂) +
          (max (a₁ + a₂) (b₁ + b₂) - min (a₁ + a₂) (b₁ + b₂)) / e) := by
      rw [mul_add, hL1, hL2, hR]
      have : (e - 2) * min a₁ b₁ + (e - 2) * min a₂ b₂ ≤ (e - 2) * min (a₁ + a₂) (b₁ + b₂) := by
        rw [← mul_add]; exact Nat.mul_le_mul_left _ hmin
      omega
    exact Nat.le_of_mul_le_mul_left hmul_le (by omega)

/-- The filtration ideal `nodeIdeal K e n ⊆ nodeSubring K e` of elements all of whose coefficients
`coeff a (coeff b h.1)` with `nodeDeg e a b < n` vanish. -/
noncomputable def nodeIdeal (K : Type u) [Field K] {e : ℕ} (he : 1 ≤ e) (n : ℕ) :
    Ideal (nodeSubring K e) where
  carrier := { h | ∀ a b : ℕ, nodeDeg e a b < n →
    PowerSeries.coeff a (PowerSeries.coeff b h.1) = 0 }
  add_mem' := fun {f g} hf hg a b hab ↦ by
    change PowerSeries.coeff a (PowerSeries.coeff b (f.1 + g.1)) = 0
    rw [map_add, map_add, hf a b hab, hg a b hab, add_zero]
  zero_mem' a b _ := by
    change PowerSeries.coeff a (PowerSeries.coeff b (0 : PowerSeries (PowerSeries K))) = 0
    simp
  smul_mem' := fun c {h} hh a b hab ↦ by
    change PowerSeries.coeff a (PowerSeries.coeff b (c.1 * h.1)) = 0
    rw [PowerSeries.coeff_mul, map_sum]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun rs hrs ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hrs
    by_cases hc0 : PowerSeries.coeff rs.1 (PowerSeries.coeff pq.1 c.1) = 0
    · rw [hc0, zero_mul]
    · by_cases hh0 : PowerSeries.coeff rs.2 (PowerSeries.coeff pq.2 h.1) = 0
      · rw [hh0, mul_zero]
      · exfalso
        have hd1 := c.2 rs.1 pq.1 hc0
        have hd2 := h.2 rs.2 pq.2 hh0
        have hle := nodeDeg_add_le he hd1 hd2
        rw [hrs, hpq] at hle
        exact hh0 (hh rs.2 pq.2 (by omega))

variable {K : Type u} [Field K]

@[simp]
theorem mem_nodeIdeal_iff {e : ℕ} (he : 1 ≤ e) {n : ℕ} {h : nodeSubring K e} :
    h ∈ nodeIdeal K he n ↔
      ∀ a b : ℕ, nodeDeg e a b < n → PowerSeries.coeff a (PowerSeries.coeff b h.1) = 0 :=
  Iff.rfl

/-- Multiplication adds `nodeIdeal` degrees. -/
theorem mul_mem_nodeIdeal {e : ℕ} (he : 1 ≤ e) {m n : ℕ} {f g : nodeSubring K e}
    (hf : f ∈ nodeIdeal K he m) (hg : g ∈ nodeIdeal K he n) :
    f * g ∈ nodeIdeal K he (m + n) := by
  intro a b hab
  change PowerSeries.coeff a (PowerSeries.coeff b (f.1 * g.1)) = 0
  rw [PowerSeries.coeff_mul, map_sum]
  refine Finset.sum_eq_zero fun pq hpq ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun rs hrs ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hrs
  by_cases hf0 : PowerSeries.coeff rs.1 (PowerSeries.coeff pq.1 f.1) = 0
  · rw [hf0, zero_mul]
  · by_cases hg0 : PowerSeries.coeff rs.2 (PowerSeries.coeff pq.2 g.1) = 0
    · rw [hg0, mul_zero]
    · exfalso
      have hd1 := f.2 rs.1 pq.1 hf0
      have hd2 := g.2 rs.2 pq.2 hg0
      have hle := nodeDeg_add_le he hd1 hd2
      rw [hrs, hpq] at hle
      by_cases h1 : nodeDeg e rs.1 pq.1 < m
      · exact hf0 (hf rs.1 pq.1 h1)
      · exact hg0 (hg rs.2 pq.2 (by omega))

/-- Cancellation of a unit factor in `nodeIdeal K he n`. -/
theorem mem_nodeIdeal_of_mul_unit {e : ℕ} (he : 1 ≤ e) {n : ℕ} {d f : nodeSubring K e}
    (hd : PowerSeries.constantCoeff (PowerSeries.constantCoeff d.1) ≠ 0)
    (hdf : d * f ∈ nodeIdeal K he n) : f ∈ nodeIdeal K he n := by
  intro a b hab
  have hstrong : ∀ k : ℕ, k < n → ∀ a b : ℕ, nodeDeg e a b = k →
      PowerSeries.coeff a (PowerSeries.coeff b f.1) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkn a b hab'
      have h0 := hdf a b (by omega)
      change PowerSeries.coeff a (PowerSeries.coeff b (d.1 * f.1)) = 0 at h0
      rw [PowerSeries.coeff_mul, map_sum] at h0
      have hterm : ∀ pq ∈ Finset.HasAntidiagonal.antidiagonal b,
          PowerSeries.coeff a (PowerSeries.coeff pq.1 d.1 * PowerSeries.coeff pq.2 f.1) =
            if pq = (0, b) then
              PowerSeries.constantCoeff (PowerSeries.constantCoeff d.1) *
                PowerSeries.coeff a (PowerSeries.coeff b f.1)
            else 0 := fun pq hpq ↦ by
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
        rw [PowerSeries.coeff_mul]
        split_ifs with h0b
        · rcases pq with ⟨p, q⟩
          simp only [Prod.mk.injEq] at h0b
          rcases h0b with ⟨rfl, hqb⟩
          rw [Finset.sum_eq_single ((0 : ℕ), a)]
          · simp [PowerSeries.constantCoeff, hqb]
          · intro rs hrs hne
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hrs
            by_cases hd0 : PowerSeries.coeff rs.1 (PowerSeries.coeff 0 d.1) = 0
            · rw [hd0, zero_mul]
            · by_cases hf0 : PowerSeries.coeff rs.2 (PowerSeries.coeff b f.1) = 0
              · rw [show (0, q).2 = b from hqb, hf0, mul_zero]
              · have hd_div := d.2 rs.1 0 hd0
                have hf_div := f.2 rs.2 b hf0
                have hle := nodeDeg_add_le he hd_div hf_div
                rw [hrs, zero_add] at hle
                have hrs1 : rs.1 ≠ 0 := fun h ↦ hne (Prod.ext h (by omega))
                have hpos := one_le_nodeDeg_of_dvd he hd_div (Or.inl hrs1)
                rw [show (0, q).2 = b from hqb,
                  ih (nodeDeg e rs.2 b) (by omega) (by omega) rs.2 b rfl, mul_zero]
          · intro hnot; exfalso
            exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add a))
        · refine Finset.sum_eq_zero fun rs hrs ↦ ?_
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hrs
          by_cases hd0 : PowerSeries.coeff rs.1 (PowerSeries.coeff pq.1 d.1) = 0
          · rw [hd0, zero_mul]
          · by_cases hf0 : PowerSeries.coeff rs.2 (PowerSeries.coeff pq.2 f.1) = 0
            · rw [hf0, mul_zero]
            · have hd_div := d.2 rs.1 pq.1 hd0
              have hf_div := f.2 rs.2 pq.2 hf0
              have hle := nodeDeg_add_le he hd_div hf_div
              rw [hrs, hpq] at hle
              have hpq1 : pq.1 ≠ 0 := fun h ↦ h0b (Prod.ext h (by omega))
              have hpos := one_le_nodeDeg_of_dvd he hd_div (Or.inr hpq1)
              rw [ih (nodeDeg e rs.2 pq.2) (by omega) (by omega) rs.2 pq.2 rfl, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at h0
      simp only [Finset.HasAntidiagonal.mem_antidiagonal, zero_add, ↓reduceIte] at h0
      exact (mul_eq_zero.mp h0).resolve_left hd
  exact hstrong (nodeDeg e a b) hab a b rfl

/-- Monomial coefficient of `nodeGenT^r * nodeGenU^s * nodeGenV^t`: pure single monomial
`X^(r + e*s) Y^(r + e*t)`. -/
private theorem coeff_nodeGen_monomial {e : ℕ} (he : 1 ≤ e) (r s t a b : ℕ) :
    PowerSeries.coeff a (PowerSeries.coeff b
      ((nodeGenT K e ^ r * nodeGenU K he ^ s * nodeGenV K he ^ t).1)) =
      if a = r + e * s ∧ b = r + e * t then 1 else 0 := by
  have h1 : (nodeGenT K e ^ r * nodeGenU K he ^ s * nodeGenV K he ^ t).1 =
      PowerSeries.C ((PowerSeries.X : PowerSeries K) ^ (r + e * s)) *
        (PowerSeries.X : PowerSeries (PowerSeries K)) ^ (r + e * t) := by
    have ht : (nodeGenT K e).1 = PowerSeries.C (PowerSeries.X : PowerSeries K) * PowerSeries.X :=
      rfl
    have hu : (nodeGenU K he).1 = PowerSeries.C ((PowerSeries.X : PowerSeries K) ^ e) := rfl
    have hv : (nodeGenV K he).1 = (PowerSeries.X : PowerSeries (PowerSeries K)) ^ e := rfl
    change (nodeGenT K e).1 ^ r * (nodeGenU K he).1 ^ s * (nodeGenV K he).1 ^ t = _
    rw [ht, hu, hv, mul_pow, ← map_pow, ← map_pow, ← pow_mul, ← pow_mul, pow_add, pow_add,
      map_mul]
    ring
  rw [h1, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  by_cases hb : b = r + e * t
  · subst hb
    simp only [↓reduceIte, mul_one, PowerSeries.coeff_X_pow]
    by_cases ha : a = r + e * s
    · simp [ha]
    · simp [ha]
  · simp [hb]

/-- Leading monomial approximation of `Φ(tA^r * uA^s * vA^t)` in `nodeIdeal K he`. -/
private theorem node_monomial_approx {A : Type u} [CommRing A]
    {e : ℕ} (he : 1 ≤ e) (Φ : A →+* nodeSubring K e)
    (liftC : K → A) (hliftC : ∀ c : K, (Φ (liftC c)).1 = PowerSeries.C (PowerSeries.C c))
    {tA uA vA : A} (htA : Φ tA = nodeGenT K e)
    {α β : nodeSubring K e}
    (huA : Φ uA = nodeGenU K he * α) (hvA : Φ vA = nodeGenV K he * β) (r s t : ℕ) :
    let α0 : K := PowerSeries.constantCoeff (PowerSeries.constantCoeff α.1)
    let β0 : K := PowerSeries.constantCoeff (PowerSeries.constantCoeff β.1)
    (Φ (tA ^ r * uA ^ s * vA ^ t) ∈ nodeIdeal K he (r + s + t)) ∧
    (∀ a b : ℕ, nodeDeg e a b = r + s + t →
      PowerSeries.coeff a (PowerSeries.coeff b (Φ (tA ^ r * uA ^ s * vA ^ t)).1) =
        if a = r + e * s ∧ b = r + e * t then α0 ^ s * β0 ^ t else 0) := by
  dsimp only
  set α0 : K := PowerSeries.constantCoeff (PowerSeries.constantCoeff α.1)
  set β0 : K := PowerSeries.constantCoeff (PowerSeries.constantCoeff β.1)
  have hsub_ideal1 : ∀ z : nodeSubring K e,
      z - Φ (liftC (PowerSeries.constantCoeff (PowerSeries.constantCoeff z.1))) ∈
        nodeIdeal K he 1 := fun z a b hab ↦ by
    change PowerSeries.coeff a (PowerSeries.coeff b
      (z.1 - (Φ (liftC (PowerSeries.constantCoeff (PowerSeries.constantCoeff z.1)))).1)) = 0
    rw [hliftC, map_sub, map_sub]
    by_cases h00 : a = 0 ∧ b = 0
    · rcases h00 with ⟨rfl, rfl⟩; simp [PowerSeries.constantCoeff]
    · have hne : a ≠ 0 ∨ b ≠ 0 := by tauto
      have hC0 : PowerSeries.coeff a (PowerSeries.coeff b
          (PowerSeries.C (PowerSeries.C
            (PowerSeries.constantCoeff (PowerSeries.constantCoeff z.1))))) = 0 := by
        rw [PowerSeries.coeff_C]
        split_ifs with hb
        · subst hb
          have ha : a ≠ 0 := hne.resolve_right (not_not.mpr rfl)
          rw [PowerSeries.coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h ha)]
        · rw [map_zero]
      have hz0 : PowerSeries.coeff a (PowerSeries.coeff b z.1) = 0 := by
        by_contra hnz
        have h1 := one_le_nodeDeg_of_dvd he (z.2 a b hnz) hne
        omega
      rw [hz0, hC0, sub_zero]
  have hgenT_mem : nodeGenT K e ∈ nodeIdeal K he 1 := fun a b hab ↦ by
    have h := coeff_nodeGen_monomial (K := K) he 1 0 0 a b
    simp only [pow_one, pow_zero, mul_one, mul_zero, add_zero] at h
    rw [h]; split_ifs with h11
    · rcases h11 with ⟨rfl, rfl⟩
      exfalso; unfold nodeDeg at hab; split_ifs at hab
      · omega
      · simp only [min_self, max_self, Nat.sub_self, Nat.zero_div, add_zero] at hab; omega
    · rfl
  have hgenU_mem : nodeGenU K he ∈ nodeIdeal K he 1 := fun a b hab ↦ by
    have h := coeff_nodeGen_monomial (K := K) he 0 1 0 a b
    simp only [pow_zero, pow_one, one_mul, mul_one, zero_add, mul_zero] at h
    rw [h]; split_ifs with he0
    · rcases he0 with ⟨rfl, rfl⟩
      exfalso; unfold nodeDeg at hab; split_ifs at hab
      · omega
      · rw [min_eq_right (Nat.zero_le _), max_eq_left (Nat.zero_le _), Nat.sub_zero,
          Nat.div_self (by omega)] at hab; omega
    · rfl
  have hgenV_mem : nodeGenV K he ∈ nodeIdeal K he 1 := fun a b hab ↦ by
    have h := coeff_nodeGen_monomial (K := K) he 0 0 1 a b
    simp only [pow_zero, pow_one, one_mul, mul_one, zero_add, mul_zero] at h
    rw [h]; split_ifs with h0e
    · rcases h0e with ⟨rfl, rfl⟩
      exfalso; unfold nodeDeg at hab; split_ifs at hab
      · omega
      · rw [min_eq_left (Nat.zero_le _), max_eq_right (Nat.zero_le _), Nat.sub_zero,
          Nat.div_self (by omega)] at hab; omega
    · rfl
  have hpow_nodeIdeal : ∀ {n : ℕ} {z : nodeSubring K e},
      z ∈ nodeIdeal K he 1 → z ^ n ∈ nodeIdeal K he n := by
    intro n z hz
    induction n with
    | zero => intro a b hab; omega
    | succ n ih => rw [pow_succ]; exact mul_mem_nodeIdeal he ih hz
  have hgen_mem : nodeGenT K e ^ r * nodeGenU K he ^ s * nodeGenV K he ^ t ∈
      nodeIdeal K he (r + s + t) :=
    mul_mem_nodeIdeal he (mul_mem_nodeIdeal he (hpow_nodeIdeal hgenT_mem)
      (hpow_nodeIdeal hgenU_mem)) (hpow_nodeIdeal hgenV_mem)
  have hΦmon : Φ (tA ^ r * uA ^ s * vA ^ t) =
      (α ^ s * β ^ t) * (nodeGenT K e ^ r * nodeGenU K he ^ s * nodeGenV K he ^ t) := by
    rw [map_mul, map_mul, map_pow, map_pow, map_pow, htA, huA, hvA, mul_pow, mul_pow]; ring
  have hconst_prod : PowerSeries.constantCoeff (PowerSeries.constantCoeff (α ^ s * β ^ t).1) =
      α0 ^ s * β0 ^ t := by
    change PowerSeries.constantCoeff (PowerSeries.constantCoeff (α.1 ^ s * β.1 ^ t)) = _
    simp [α0, β0, map_mul, map_pow]
  have hdiff_unit : α ^ s * β ^ t - Φ (liftC (α0 ^ s * β0 ^ t)) ∈ nodeIdeal K he 1 := by
    rw [← hconst_prod]; exact hsub_ideal1 (α ^ s * β ^ t)
  have happrox : Φ (tA ^ r * uA ^ s * vA ^ t) -
      Φ (liftC (α0 ^ s * β0 ^ t)) *
        (nodeGenT K e ^ r * nodeGenU K he ^ s * nodeGenV K he ^ t) ∈
      nodeIdeal K he (r + s + t + 1) := by
    have heq : Φ (tA ^ r * uA ^ s * vA ^ t) -
        Φ (liftC (α0 ^ s * β0 ^ t)) *
          (nodeGenT K e ^ r * nodeGenU K he ^ s * nodeGenV K he ^ t) =
        (α ^ s * β ^ t - Φ (liftC (α0 ^ s * β0 ^ t))) *
          (nodeGenT K e ^ r * nodeGenU K he ^ s * nodeGenV K he ^ t) := by
      rw [hΦmon]; ring
    rw [heq, add_comm (r + s + t) 1]
    exact mul_mem_nodeIdeal he hdiff_unit hgen_mem
  refine ⟨hΦmon ▸ (nodeIdeal K he (r + s + t)).mul_mem_left _ hgen_mem, fun a b hdeg ↦ ?_⟩
  have hdiff := happrox a b (by omega)
  change PowerSeries.coeff a (PowerSeries.coeff b
    ((Φ (tA ^ r * uA ^ s * vA ^ t)).1 -
      (Φ (liftC (α0 ^ s * β0 ^ t))).1 *
        (nodeGenT K e ^ r * nodeGenU K he ^ s * nodeGenV K he ^ t).1)) = 0 at hdiff
  rw [map_sub, map_sub, sub_eq_zero, hliftC, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    coeff_nodeGen_monomial he r s t a b] at hdiff
  rw [hdiff]; split_ifs <;> simp

/-- In the `e ≥ 2` local ring `Loc`, `𝔪L^n` is spanned over `Loc` by `tL^j uL^(n-j)` (`0 ≤ j ≤ n`)
and `tL^j vL^(n-j)` (`0 ≤ j < n`). -/
private theorem node_pow_span_ge_two {A : Type u} [CommRing A]
    {e : ℕ} (he2 : 2 ≤ e) (𝔪 : Ideal A) [𝔪.IsPrime]
    {tA uA vA wA : A} (hrel : uA * vA = wA * tA ^ e)
    (h𝔪L_span : Ideal.map (algebraMap A (Localization.AtPrime 𝔪)) 𝔪 =
      Ideal.span {algebraMap A (Localization.AtPrime 𝔪) tA,
        algebraMap A (Localization.AtPrime 𝔪) uA,
        algebraMap A (Localization.AtPrime 𝔪) vA})
    (n : ℕ) {z : Localization.AtPrime 𝔪}
    (hz : z ∈ (Ideal.map (algebraMap A (Localization.AtPrime 𝔪)) 𝔪) ^ n) :
    ∃ (rU : Fin (n + 1) → Localization.AtPrime 𝔪) (rV : Fin n → Localization.AtPrime 𝔪),
      z = (∑ j : Fin (n + 1), rU j *
            (algebraMap A (Localization.AtPrime 𝔪) tA ^ j.1 *
              algebraMap A (Localization.AtPrime 𝔪) uA ^ (n - j.1))) +
          (∑ j : Fin n, rV j *
            (algebraMap A (Localization.AtPrime 𝔪) tA ^ j.1 *
              algebraMap A (Localization.AtPrime 𝔪) vA ^ (n - j.1))) := by
  let Loc := Localization.AtPrime 𝔪
  let 𝔪L : Ideal Loc := Ideal.map (algebraMap A Loc) 𝔪
  let tL : Loc := algebraMap A Loc tA
  let uL : Loc := algebraMap A Loc uA
  let vL : Loc := algebraMap A Loc vA
  let wL : Loc := algebraMap A Loc wA
  have huvL : uL * vL = (wL * tL ^ (e - 2)) * tL ^ 2 := by
    change algebraMap A Loc uA * algebraMap A Loc vA =
      (algebraMap A Loc wA * algebraMap A Loc tA ^ (e - 2)) * algebraMap A Loc tA ^ 2
    rw [← map_mul, hrel, map_mul, map_pow, mul_assoc, ← pow_add, Nat.sub_add_cancel he2]
  induction n generalizing z with
  | zero => refine ⟨fun _ ↦ z, Fin.elim0, by simp⟩
  | succ n ih =>
    rw [pow_succ] at hz
    let Sp (x : Loc) : Prop :=
      ∃ (rU : Fin (n + 2) → Loc) (rV : Fin (n + 1) → Loc),
        x = (∑ j : Fin (n + 2), rU j * (tL ^ j.1 * uL ^ (n + 1 - j.1))) +
            (∑ j : Fin (n + 1), rV j * (tL ^ j.1 * vL ^ (n + 1 - j.1)))
    have hsingleU : ∀ (idx : Fin (n + 2)) (coeff : Loc),
        Sp (coeff * (tL ^ idx.1 * uL ^ (n + 1 - idx.1))) := fun idx coeff ↦
      ⟨fun j ↦ if j = idx then coeff else 0, fun _ ↦ 0, by simp⟩
    have hsingleV : ∀ (idx : Fin (n + 1)) (coeff : Loc),
        Sp (coeff * (tL ^ idx.1 * vL ^ (n + 1 - idx.1))) := fun idx coeff ↦
      ⟨fun _ ↦ 0, fun j ↦ if j = idx then coeff else 0, by simp⟩
    have hadd : ∀ {x1 x2 : Loc}, Sp x1 → Sp x2 → Sp (x1 + x2) := by
      rintro x1 x2 ⟨u1, v1, h1⟩ ⟨u2, v2, h2⟩
      refine ⟨fun j ↦ u1 j + u2 j, fun j ↦ v1 j + v2 j, ?_⟩
      rw [h1, h2]; simp only [add_mul, Finset.sum_add_distrib]; ring
    have hbasis_mul : ∀ (s : ℕ) (hs : s ≤ n) (y : Loc), y ∈ 𝔪L →
        Sp ((tL ^ s * uL ^ (n - s)) * y) ∧ (s < n → Sp ((tL ^ s * vL ^ (n - s)) * y)) := by
      intro s hs y hy
      have hy' : y ∈ Ideal.map (algebraMap A (Localization.AtPrime 𝔪)) 𝔪 := hy
      rw [h𝔪L_span, Ideal.mem_span_insert] at hy'
      obtain ⟨a0, y', hy'', rfl⟩ := hy'
      rw [Ideal.mem_span_pair] at hy''
      obtain ⟨a1, a2, rfl⟩ := hy''
      constructor
      · have h_t : Sp ((tL ^ s * uL ^ (n - s)) * (a0 * tL)) := by
          have heq : (tL ^ s * uL ^ (n - s)) * (a0 * tL) =
              a0 * (tL ^ (s + 1) * uL ^ (n + 1 - (s + 1))) := by
            have hsub : n + 1 - (s + 1) = n - s := by omega
            rw [hsub, pow_succ]; ring
          rw [heq]; exact hsingleU ⟨s + 1, by omega⟩ a0
        have h_u : Sp ((tL ^ s * uL ^ (n - s)) * (a1 * uL)) := by
          have heq : (tL ^ s * uL ^ (n - s)) * (a1 * uL) =
              a1 * (tL ^ s * uL ^ (n + 1 - s)) := by
            have hsub : n + 1 - s = (n - s) + 1 := by omega
            rw [hsub, pow_succ]; ring
          rw [heq]; exact hsingleU ⟨s, by omega⟩ a1
        have h_v : Sp ((tL ^ s * uL ^ (n - s)) * (a2 * vL)) := by
          by_cases hsn : s = n
          · subst hsn
            have heq : (tL ^ s * uL ^ (s - s)) * (a2 * vL) =
                a2 * (tL ^ s * vL ^ (s + 1 - s)) := by
              simp only [Nat.sub_self, pow_zero, mul_one, Nat.add_sub_cancel_left, pow_one]; ring
            rw [heq]; exact hsingleV ⟨s, by omega⟩ a2
          · have heq : (tL ^ s * uL ^ (n - s)) * (a2 * vL) =
                (a2 * (wL * tL ^ (e - 2))) * (tL ^ (s + 2) * uL ^ (n + 1 - (s + 2))) := by
              have hns : n - s = (n + 1 - (s + 2)) + 1 := by omega
              calc (tL ^ s * uL ^ (n - s)) * (a2 * vL)
                  = a2 * (tL ^ s * (uL ^ (n + 1 - (s + 2)) * (uL * vL))) := by
                    rw [hns, pow_succ]; ring
                _ = a2 * (tL ^ s * (uL ^ (n + 1 - (s + 2)) *
                    ((wL * tL ^ (e - 2)) * tL ^ 2))) := by rw [huvL]
                _ = _ := by rw [pow_add]; ring
            rw [heq]; exact hsingleU ⟨s + 2, by omega⟩ (a2 * (wL * tL ^ (e - 2)))
        have heq : (tL ^ s * uL ^ (n - s)) * (a0 * tL + (a1 * uL + a2 * vL)) =
            (tL ^ s * uL ^ (n - s)) * (a0 * tL) +
              ((tL ^ s * uL ^ (n - s)) * (a1 * uL) + (tL ^ s * uL ^ (n - s)) * (a2 * vL)) := by
          ring
        rw [heq]; exact hadd h_t (hadd h_u h_v)
      · intro hsn
        have h_t : Sp ((tL ^ s * vL ^ (n - s)) * (a0 * tL)) := by
          have heq : (tL ^ s * vL ^ (n - s)) * (a0 * tL) =
              a0 * (tL ^ (s + 1) * vL ^ (n + 1 - (s + 1))) := by
            have hsub : n + 1 - (s + 1) = n - s := by omega
            rw [hsub, pow_succ]; ring
          rw [heq]; exact hsingleV ⟨s + 1, by omega⟩ a0
        have h_v : Sp ((tL ^ s * vL ^ (n - s)) * (a2 * vL)) := by
          have heq : (tL ^ s * vL ^ (n - s)) * (a2 * vL) =
              a2 * (tL ^ s * vL ^ (n + 1 - s)) := by
            have hsub : n + 1 - s = (n - s) + 1 := by omega
            rw [hsub, pow_succ]; ring
          rw [heq]; exact hsingleV ⟨s, by omega⟩ a2
        have h_u : Sp ((tL ^ s * vL ^ (n - s)) * (a1 * uL)) := by
          by_cases hsn1 : s + 1 = n
          · have heq : (tL ^ s * vL ^ (n - s)) * (a1 * uL) =
                (a1 * (wL * tL ^ (e - 2))) * (tL ^ (n + 1) * uL ^ (n + 1 - (n + 1))) := by
              have hns : n - s = 1 := by omega
              have hs2 : s + 2 = n + 1 := by omega
              simp only [hns, pow_one, Nat.sub_self, pow_zero, mul_one]
              calc (tL ^ s * vL) * (a1 * uL) = a1 * (tL ^ s * (uL * vL)) := by ring
                _ = a1 * (tL ^ s * ((wL * tL ^ (e - 2)) * tL ^ 2)) := by rw [huvL]
                _ = (a1 * (wL * tL ^ (e - 2))) * (tL ^ s * tL ^ 2) := by ring
                _ = _ := by rw [← pow_add, hs2]
            rw [heq]; exact hsingleU ⟨n + 1, by omega⟩ (a1 * (wL * tL ^ (e - 2)))
          · have heq : (tL ^ s * vL ^ (n - s)) * (a1 * uL) =
                (a1 * (wL * tL ^ (e - 2))) * (tL ^ (s + 2) * vL ^ (n + 1 - (s + 2))) := by
              have hns : n - s = (n + 1 - (s + 2)) + 1 := by omega
              calc (tL ^ s * vL ^ (n - s)) * (a1 * uL)
                  = a1 * (tL ^ s * (vL ^ (n + 1 - (s + 2)) * (uL * vL))) := by
                    rw [hns, pow_succ]; ring
                _ = a1 * (tL ^ s * (vL ^ (n + 1 - (s + 2)) *
                    ((wL * tL ^ (e - 2)) * tL ^ 2))) := by rw [huvL]
                _ = _ := by rw [pow_add]; ring
            rw [heq]; exact hsingleV ⟨s + 2, by omega⟩ (a1 * (wL * tL ^ (e - 2)))
        have heq : (tL ^ s * vL ^ (n - s)) * (a0 * tL + (a1 * uL + a2 * vL)) =
            (tL ^ s * vL ^ (n - s)) * (a0 * tL) +
              ((tL ^ s * vL ^ (n - s)) * (a1 * uL) + (tL ^ s * vL ^ (n - s)) * (a2 * vL)) := by
          ring
        rw [heq]; exact hadd h_t (hadd h_u h_v)
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro x hx y hy
      obtain ⟨rU, rV, rfl⟩ := ih hx
      choose uU vU hU using fun j : Fin (n + 1) ↦ (hbasis_mul j.1 (by omega) y hy).1
      choose uV vV hV using fun j : Fin n ↦ (hbasis_mul j.1 (by omega) y hy).2 (by omega)
      refine ⟨fun k ↦ (∑ j : Fin (n + 1), rU j * uU j k) + (∑ j : Fin n, rV j * uV j k),
        fun k ↦ (∑ j : Fin (n + 1), rU j * vU j k) + (∑ j : Fin n, rV j * vV j k), ?_⟩
      rw [add_mul, Finset.sum_mul, Finset.sum_mul]
      have h1 : ∑ j : Fin (n + 1), rU j * (tL ^ j.1 * uL ^ (n - j.1)) * y =
          (∑ k : Fin (n + 2), (∑ j : Fin (n + 1), rU j * uU j k) *
            (tL ^ k.1 * uL ^ (n + 1 - k.1))) +
          (∑ k : Fin (n + 1), (∑ j : Fin (n + 1), rU j * vU j k) *
            (tL ^ k.1 * vL ^ (n + 1 - k.1))) := by
        have hstep : ∀ j : Fin (n + 1), rU j * (tL ^ j.1 * uL ^ (n - j.1)) * y =
            (∑ k : Fin (n + 2), rU j * uU j k * (tL ^ k.1 * uL ^ (n + 1 - k.1))) +
            (∑ k : Fin (n + 1), rU j * vU j k * (tL ^ k.1 * vL ^ (n + 1 - k.1))) := fun j ↦ by
          rw [mul_assoc, hU j, mul_add, Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by ring
        simp only [hstep, Finset.sum_add_distrib, Finset.sum_mul]
        congr 1 <;> rw [Finset.sum_comm]
      have h2 : ∑ j : Fin n, rV j * (tL ^ j.1 * vL ^ (n - j.1)) * y =
          (∑ k : Fin (n + 2), (∑ j : Fin n, rV j * uV j k) *
            (tL ^ k.1 * uL ^ (n + 1 - k.1))) +
          (∑ k : Fin (n + 1), (∑ j : Fin n, rV j * vV j k) *
            (tL ^ k.1 * vL ^ (n + 1 - k.1))) := by
        have hstep : ∀ j : Fin n, rV j * (tL ^ j.1 * vL ^ (n - j.1)) * y =
            (∑ k : Fin (n + 2), rV j * uV j k * (tL ^ k.1 * uL ^ (n + 1 - k.1))) +
            (∑ k : Fin (n + 1), rV j * vV j k * (tL ^ k.1 * vL ^ (n + 1 - k.1))) := fun j ↦ by
          rw [mul_assoc, hV j, mul_add, Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by ring
        simp only [hstep, Finset.sum_add_distrib, Finset.sum_mul]
        congr 1 <;> rw [Finset.sum_comm]
      rw [h1, h2]; simp only [add_mul, Finset.sum_add_distrib]; ring
    · intro x y hx hy; exact hadd hx hy

/-- Density of `Φ` in `nodeIdeal K he n` for `e ≥ 2`. -/
private theorem node_dense_ge_two {A : Type u} [CommRing A]
    {e : ℕ} (he : 1 ≤ e) (he2 : 2 ≤ e) (Φ : A →+* nodeSubring K e)
    (liftC : K → A) (hliftC : ∀ c : K, (Φ (liftC c)).1 = PowerSeries.C (PowerSeries.C c))
    {tA uA vA : A} (htA : Φ tA = nodeGenT K e)
    {α β : nodeSubring K e}
    (hα0 : PowerSeries.constantCoeff (PowerSeries.constantCoeff α.1) ≠ 0)
    (hβ0 : PowerSeries.constantCoeff (PowerSeries.constantCoeff β.1) ≠ 0)
    (huA : Φ uA = nodeGenU K he * α) (hvA : Φ vA = nodeGenV K he * β)
    (n : ℕ) (r : nodeSubring K e) : ∃ q : A, r - Φ q ∈ nodeIdeal K he n := by
  have he1 : e ≠ 1 := by omega
  set α0 : K := PowerSeries.constantCoeff (PowerSeries.constantCoeff α.1)
  set β0 : K := PowerSeries.constantCoeff (PowerSeries.constantCoeff β.1)
  have hmon := fun a b c ↦ node_monomial_approx he Φ liftC hliftC htA huA hvA a b c
  induction n with
  | zero => exact ⟨0, fun a b hab ↦ by omega⟩
  | succ n ih =>
    obtain ⟨q0, hq0⟩ := ih
    let rem := r - Φ q0
    let corrU : A := ∑ j : Fin (n + 1),
      liftC (PowerSeries.coeff (j.1 + e * (n - j.1)) (PowerSeries.coeff j.1 rem.1) *
        (α0 ^ (n - j.1))⁻¹) * (tA ^ j.1 * uA ^ (n - j.1))
    let corrV : A := ∑ j : Fin n,
      liftC (PowerSeries.coeff j.1 (PowerSeries.coeff (j.1 + e * (n - j.1)) rem.1) *
        (β0 ^ (n - j.1))⁻¹) * (tA ^ j.1 * vA ^ (n - j.1))
    refine ⟨q0 + (corrU + corrV), fun a b hab ↦ ?_⟩
    have hsub : r - Φ (q0 + (corrU + corrV)) = rem - (Φ corrU + Φ corrV) := by
      simp only [rem, map_add]; ring
    have hcorrU_mem : Φ corrU ∈ nodeIdeal K he n := by
      simp only [corrU, map_sum]
      refine Ideal.sum_mem _ fun j _ ↦ ?_
      rw [map_mul]
      have h1 := (hmon j.1 (n - j.1) 0).1
      simp only [pow_zero, mul_one, add_zero, Nat.add_sub_of_le (by omega : j.1 ≤ n)] at h1
      exact (nodeIdeal K he n).mul_mem_left _ h1
    have hcorrV_mem : Φ corrV ∈ nodeIdeal K he n := by
      simp only [corrV, map_sum]
      refine Ideal.sum_mem _ fun j _ ↦ ?_
      rw [map_mul]
      have h1 := (hmon j.1 0 (n - j.1)).1
      simp only [pow_zero, mul_one, add_zero, Nat.add_sub_of_le (by omega : j.1 ≤ n)] at h1
      exact (nodeIdeal K he n).mul_mem_left _ h1
    by_cases hlt : nodeDeg e a b < n
    · rw [hsub]
      exact ((nodeIdeal K he n).sub_mem hq0
        ((nodeIdeal K he n).add_mem hcorrU_mem hcorrV_mem)) a b hlt
    · have hdeg_eq : nodeDeg e a b = n := by omega
      by_cases hdvd : (e : ℤ) ∣ (a : ℤ) - (b : ℤ)
      · rw [hsub]
        change PowerSeries.coeff a
          (PowerSeries.coeff b (rem.1 - ((Φ corrU).1 + (Φ corrV).1))) = 0
        rw [map_sub, map_sub, map_add, map_add, sub_eq_zero]
        have hU_sum : PowerSeries.coeff a (PowerSeries.coeff b (Φ corrU).1) =
            ∑ j : Fin (n + 1),
              PowerSeries.coeff a (PowerSeries.coeff b
                (Φ (liftC (PowerSeries.coeff (j.1 + e * (n - j.1))
                  (PowerSeries.coeff j.1 rem.1) *
                  (α0 ^ (n - j.1))⁻¹) * (tA ^ j.1 * uA ^ (n - j.1)))).1) := by
          simp only [corrU, map_sum]
          change PowerSeries.coeff a (PowerSeries.coeff b
            ((nodeSubring K e).subtype (∑ j : Fin (n + 1), _))) = _
          rw [map_sum, map_sum, map_sum]; rfl
        have hV_sum : PowerSeries.coeff a (PowerSeries.coeff b (Φ corrV).1) =
            ∑ j : Fin n,
              PowerSeries.coeff a (PowerSeries.coeff b
                (Φ (liftC (PowerSeries.coeff j.1
                  (PowerSeries.coeff (j.1 + e * (n - j.1)) rem.1) *
                  (β0 ^ (n - j.1))⁻¹) * (tA ^ j.1 * vA ^ (n - j.1)))).1) := by
          simp only [corrV, map_sum]
          change PowerSeries.coeff a (PowerSeries.coeff b
            ((nodeSubring K e).subtype (∑ j : Fin n, _))) = _
          rw [map_sum, map_sum, map_sum]; rfl
        by_cases hba : b ≤ a
        · have hb_le : b ≤ n := by
            unfold nodeDeg at hdeg_eq
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h he1), min_eq_right hba,
              max_eq_left hba] at hdeg_eq
            have := Nat.zero_le ((a - b) / e); omega
          have ha_eq : a = b + e * (n - b) := by
            have hnat := nat_dvd_sub_of_int_dvd he hdvd hba
            have hmul := Nat.mul_div_cancel' hnat
            unfold nodeDeg at hdeg_eq
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h he1), min_eq_right hba,
              max_eq_left hba] at hdeg_eq
            have hdiv : (a - b) / e = n - b := by omega
            rw [hdiv] at hmul; omega
          have hV0 : PowerSeries.coeff a (PowerSeries.coeff b (Φ corrV).1) = 0 := by
            rw [hV_sum]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            rw [map_mul]
            change PowerSeries.coeff a (PowerSeries.coeff b
              ((Φ (liftC _)).1 * (Φ (tA ^ j.1 * vA ^ (n - j.1))).1)) = 0
            rw [hliftC, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
            have hm := (hmon j.1 0 (n - j.1)).2 a b (by omega)
            simp only [pow_zero, mul_one, mul_zero, add_zero, one_mul] at hm
            have hneg : ¬ (a = j.1 ∧ b = j.1 + e * (n - j.1)) := by
              rintro ⟨h1, h2⟩
              have hpos : 1 ≤ e * (n - j.1) := Nat.mul_pos (by omega) (by omega)
              omega
            rw [hm, ite_eq_right_iff.mpr (fun h ↦ absurd h hneg), mul_zero]
          rw [hV0, add_zero, hU_sum, Finset.sum_eq_single (⟨b, by omega⟩ : Fin (n + 1))]
          · rw [map_mul]
            change PowerSeries.coeff a (PowerSeries.coeff b rem.1) =
              PowerSeries.coeff a (PowerSeries.coeff b
                ((Φ (liftC _)).1 * (Φ (tA ^ b * uA ^ (n - b))).1))
            rw [hliftC, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
            have hm := (hmon b (n - b) 0).2 a b (by omega)
            simp only [pow_zero, mul_one, mul_zero, add_zero] at hm
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨ha_eq, trivial⟩ h)] at hm
            rw [hm]
            change PowerSeries.coeff a (PowerSeries.coeff b rem.1) =
              PowerSeries.coeff (b + e * (n - b)) (PowerSeries.coeff b rem.1) *
                (α0 ^ (n - b))⁻¹ * α0 ^ (n - b)
            rw [← ha_eq, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hα0), mul_one]
          · intro j _ hjb
            rw [map_mul]
            change PowerSeries.coeff a (PowerSeries.coeff b
              ((Φ (liftC _)).1 * (Φ (tA ^ j.1 * uA ^ (n - j.1))).1)) = 0
            rw [hliftC, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
            have hm := (hmon j.1 (n - j.1) 0).2 a b (by omega)
            simp only [pow_zero, mul_one, mul_zero, add_zero] at hm
            rw [hm, ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.ext h.2.symm) hjb), mul_zero]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · have hab_lt : a < b := by omega
          have hdvd' : (e : ℤ) ∣ (b : ℤ) - (a : ℤ) := by
            have : (b : ℤ) - (a : ℤ) = -((a : ℤ) - (b : ℤ)) := by ring
            rw [this]; exact dvd_neg.mpr hdvd
          have hnat := nat_dvd_sub_of_int_dvd he hdvd' (by omega)
          have hmul := Nat.mul_div_cancel' hnat
          have hdiv_pos : 1 ≤ (b - a) / e := Nat.div_pos (Nat.le_of_dvd (by omega) hnat) (by omega)
          have hdeg' : a + (b - a) / e = n := by
            unfold nodeDeg at hdeg_eq
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h he1), min_eq_left (by omega),
              max_eq_right (by omega)] at hdeg_eq
            exact hdeg_eq
          have ha_lt : a < n := by omega
          have hb_eq : b = a + e * (n - a) := by
            have hdiv : (b - a) / e = n - a := by omega
            rw [hdiv] at hmul; omega
          have hU0 : PowerSeries.coeff a (PowerSeries.coeff b (Φ corrU).1) = 0 := by
            rw [hU_sum]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            rw [map_mul]
            change PowerSeries.coeff a (PowerSeries.coeff b
              ((Φ (liftC _)).1 * (Φ (tA ^ j.1 * uA ^ (n - j.1))).1)) = 0
            rw [hliftC, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
            have hm := (hmon j.1 (n - j.1) 0).2 a b (by omega)
            simp only [pow_zero, mul_one, mul_zero, add_zero] at hm
            rw [hm, ite_eq_right_iff.mpr (by rintro ⟨h1, h2⟩; omega), mul_zero]
          rw [hU0, zero_add, hV_sum, Finset.sum_eq_single (⟨a, ha_lt⟩ : Fin n)]
          · rw [map_mul]
            change PowerSeries.coeff a (PowerSeries.coeff b rem.1) =
              PowerSeries.coeff a (PowerSeries.coeff b
                ((Φ (liftC _)).1 * (Φ (tA ^ a * vA ^ (n - a))).1))
            rw [hliftC, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
            have hm := (hmon a 0 (n - a)).2 a b (by omega)
            simp only [pow_zero, mul_one, mul_zero, add_zero, one_mul] at hm
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨trivial, hb_eq⟩ h)] at hm
            rw [hm]
            change PowerSeries.coeff a (PowerSeries.coeff b rem.1) =
              PowerSeries.coeff a (PowerSeries.coeff (a + e * (n - a)) rem.1) *
                (β0 ^ (n - a))⁻¹ * β0 ^ (n - a)
            rw [← hb_eq, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hβ0), mul_one]
          · intro j _ hja
            rw [map_mul]
            change PowerSeries.coeff a (PowerSeries.coeff b
              ((Φ (liftC _)).1 * (Φ (tA ^ j.1 * vA ^ (n - j.1))).1)) = 0
            rw [hliftC, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
            have hm := (hmon j.1 0 (n - j.1)).2 a b (by omega)
            simp only [pow_zero, mul_one, mul_zero, add_zero, one_mul] at hm
            rw [hm, ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.ext h.1.symm) hja), mul_zero]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · by_contra hnz; exact hdvd ((r - Φ (q0 + (corrU + corrV))).2 a b hnz)

/-- Injectivity of `Φ` modulo `nodeIdeal K he n` into `𝔪L^n` for `e ≥ 2`. -/
private theorem node_inj_ge_two {A : Type u} [CommRing A] [IsDomain A]
    {e : ℕ} (he : 1 ≤ e) (he2 : 2 ≤ e) (ev : A →+* K) (𝔪 : Ideal A) [𝔪.IsPrime]
    (h𝔪 : 𝔪 = RingHom.ker ev) (Φ : A →+* nodeSubring K e)
    (hev : ∀ x : A, PowerSeries.constantCoeff (PowerSeries.constantCoeff (Φ x).1) = ev x)
    (liftC : K → A) (hliftC : ∀ c : K, (Φ (liftC c)).1 = PowerSeries.C (PowerSeries.C c))
    (hliftC0 : liftC 0 = 0)
    {tA uA vA wA : A} (hrel : uA * vA = wA * tA ^ e)
    (htA : Φ tA = nodeGenT K e)
    {α β : nodeSubring K e}
    (hα0 : PowerSeries.constantCoeff (PowerSeries.constantCoeff α.1) ≠ 0)
    (hβ0 : PowerSeries.constantCoeff (PowerSeries.constantCoeff β.1) ≠ 0)
    (huA : Φ uA = nodeGenU K he * α) (hvA : Φ vA = nodeGenV K he * β)
    (htA_mem : tA ∈ 𝔪) (huA_mem : uA ∈ 𝔪) (hvA_mem : vA ∈ 𝔪)
    (h𝔪L_span : Ideal.map (algebraMap A (Localization.AtPrime 𝔪)) 𝔪 =
      Ideal.span {algebraMap A (Localization.AtPrime 𝔪) tA,
        algebraMap A (Localization.AtPrime 𝔪) uA,
        algebraMap A (Localization.AtPrime 𝔪) vA})
    (hLoc_decomp : ∀ r : Localization.AtPrime 𝔪,
      ∃ (c : K) (m : Localization.AtPrime 𝔪),
        m ∈ Ideal.map (algebraMap A (Localization.AtPrime 𝔪)) 𝔪 ∧
          r = algebraMap A (Localization.AtPrime 𝔪) (liftC c) + m)
    (n : ℕ) (x : A) (hx : Φ x ∈ nodeIdeal K he n) :
    algebraMap A (Localization.AtPrime 𝔪) x ∈
      (Ideal.map (algebraMap A (Localization.AtPrime 𝔪)) 𝔪) ^ n := by
  have he1 : e ≠ 1 := by omega
  let Loc := Localization.AtPrime 𝔪
  let 𝔪L : Ideal Loc := Ideal.map (algebraMap A Loc) 𝔪
  set α0 : K := PowerSeries.constantCoeff (PowerSeries.constantCoeff α.1)
  set β0 : K := PowerSeries.constantCoeff (PowerSeries.constantCoeff β.1)
  have hmon := fun a b c ↦ node_monomial_approx he Φ liftC hliftC htA huA hvA a b c
  induction n with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ n ih =>
    have hxn := ih (fun a b hab ↦ hx a b (by omega))
    obtain ⟨rU, rV, hr⟩ := node_pow_span_ge_two he2 𝔪 hrel h𝔪L_span n hxn
    choose cU mU hmU hrU using fun j : Fin (n + 1) ↦ hLoc_decomp (rU j)
    choose cV mV hmV hrV using fun j : Fin n ↦ hLoc_decomp (rV j)
    let polyU : A := ∑ j : Fin (n + 1), liftC (cU j) * (tA ^ j.1 * uA ^ (n - j.1))
    let polyV : A := ∑ j : Fin n, liftC (cV j) * (tA ^ j.1 * vA ^ (n - j.1))
    let polyA : A := polyU + polyV
    have hdiff_L : algebraMap A Loc (x - polyA) ∈ 𝔪L ^ (n + 1) := by
      rw [map_sub, hr]
      have hpolyL : algebraMap A Loc polyA =
          (∑ j : Fin (n + 1), algebraMap A Loc (liftC (cU j)) *
            (algebraMap A Loc tA ^ j.1 * algebraMap A Loc uA ^ (n - j.1))) +
          (∑ j : Fin n, algebraMap A Loc (liftC (cV j)) *
            (algebraMap A Loc tA ^ j.1 * algebraMap A Loc vA ^ (n - j.1))) := by
        simp [polyA, polyU, polyV, map_add, map_sum, map_mul, map_pow]
      rw [hpolyL]
      have h1 : (∑ j : Fin (n + 1), rU j *
            (algebraMap A Loc tA ^ j.1 * algebraMap A Loc uA ^ (n - j.1))) -
          (∑ j : Fin (n + 1), algebraMap A Loc (liftC (cU j)) *
            (algebraMap A Loc tA ^ j.1 * algebraMap A Loc uA ^ (n - j.1))) =
          ∑ j : Fin (n + 1), mU j *
            (algebraMap A Loc tA ^ j.1 * algebraMap A Loc uA ^ (n - j.1)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [hrU j]; ring
      have h2 : (∑ j : Fin n, rV j *
            (algebraMap A Loc tA ^ j.1 * algebraMap A Loc vA ^ (n - j.1))) -
          (∑ j : Fin n, algebraMap A Loc (liftC (cV j)) *
            (algebraMap A Loc tA ^ j.1 * algebraMap A Loc vA ^ (n - j.1))) =
          ∑ j : Fin n, mV j *
            (algebraMap A Loc tA ^ j.1 * algebraMap A Loc vA ^ (n - j.1)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [hrV j]; ring
      have hsplit : ((∑ j : Fin (n + 1), rU j *
            (algebraMap A Loc tA ^ j.1 * algebraMap A Loc uA ^ (n - j.1))) +
            (∑ j : Fin n, rV j *
              (algebraMap A Loc tA ^ j.1 * algebraMap A Loc vA ^ (n - j.1)))) -
          ((∑ j : Fin (n + 1), algebraMap A Loc (liftC (cU j)) *
            (algebraMap A Loc tA ^ j.1 * algebraMap A Loc uA ^ (n - j.1))) +
            (∑ j : Fin n, algebraMap A Loc (liftC (cV j)) *
              (algebraMap A Loc tA ^ j.1 * algebraMap A Loc vA ^ (n - j.1)))) =
          (∑ j : Fin (n + 1), mU j *
            (algebraMap A Loc tA ^ j.1 * algebraMap A Loc uA ^ (n - j.1))) +
          (∑ j : Fin n, mV j *
            (algebraMap A Loc tA ^ j.1 * algebraMap A Loc vA ^ (n - j.1))) := by
        rw [← h1, ← h2]; ring
      rw [hsplit]
      refine Ideal.add_mem _ (Ideal.sum_mem _ fun j _ ↦ ?_) (Ideal.sum_mem _ fun j _ ↦ ?_)
      · rw [pow_succ']
        have hmonL : algebraMap A Loc tA ^ j.1 * algebraMap A Loc uA ^ (n - j.1) ∈ 𝔪L ^ n := by
          have h1' := Ideal.mul_mem_mul
            (Ideal.pow_mem_pow (Ideal.mem_map_of_mem (algebraMap A Loc) htA_mem) j.1)
            (Ideal.pow_mem_pow (Ideal.mem_map_of_mem (algebraMap A Loc) huA_mem) (n - j.1))
          rwa [← pow_add, Nat.add_sub_of_le (by omega : j.1 ≤ n)] at h1'
        exact Ideal.mul_mem_mul (hmU j) hmonL
      · rw [pow_succ']
        have hmonL : algebraMap A Loc tA ^ j.1 * algebraMap A Loc vA ^ (n - j.1) ∈ 𝔪L ^ n := by
          have h1' := Ideal.mul_mem_mul
            (Ideal.pow_mem_pow (Ideal.mem_map_of_mem (algebraMap A Loc) htA_mem) j.1)
            (Ideal.pow_mem_pow (Ideal.mem_map_of_mem (algebraMap A Loc) hvA_mem) (n - j.1))
          rwa [← pow_add, Nat.add_sub_of_le (by omega : j.1 ≤ n)] at h1'
        exact Ideal.mul_mem_mul (hmV j) hmonL
    obtain ⟨rU', rV', hr'⟩ := node_pow_span_ge_two he2 𝔪 hrel h𝔪L_span (n + 1) hdiff_L
    choose fU hfU using fun j : Fin (n + 2) ↦ IsLocalization.surj 𝔪.primeCompl (rU' j)
    choose fV hfV using fun j : Fin (n + 1) ↦ IsLocalization.surj 𝔪.primeCompl (rV' j)
    let nU : Fin (n + 2) → A := fun j ↦ (fU j).1
    let dU : Fin (n + 2) → 𝔪.primeCompl := fun j ↦ (fU j).2
    let nV : Fin (n + 1) → A := fun j ↦ (fV j).1
    let dV : Fin (n + 1) → 𝔪.primeCompl := fun j ↦ (fV j).2
    let DU : A := ∏ j : Fin (n + 2), (dU j).1
    let DV : A := ∏ j : Fin (n + 1), (dV j).1
    let D : A := DU * DV
    have hD_ev : ev D ≠ 0 := by
      rw [map_mul]
      refine mul_ne_zero ?_ ?_
      · rw [map_prod, Finset.prod_ne_zero_iff]
        intro j _; change (dU j).1 ∉ RingHom.ker ev; rw [← h𝔪]; exact (dU j).2
      · rw [map_prod, Finset.prod_ne_zero_iff]
        intro j _; change (dV j).1 ∉ RingHom.ker ev; rw [← h𝔪]; exact (dV j).2
    have hDx : D * (x - polyA) =
        (∑ j : Fin (n + 2),
          (nU j * (∏ k ∈ Finset.univ.erase j, (dU k).1) * DV) *
            (tA ^ j.1 * uA ^ (n + 1 - j.1))) +
        (∑ j : Fin (n + 1),
          (nV j * (∏ k ∈ Finset.univ.erase j, (dV k).1) * DU) *
            (tA ^ j.1 * vA ^ (n + 1 - j.1))) := by
      apply IsLocalization.injective Loc 𝔪.primeCompl_le_nonZeroDivisors
      rw [map_mul, hr', mul_add, Finset.mul_sum, Finset.mul_sum, map_add, map_sum, map_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hDU_eq : DU = (dU j).1 * ∏ k ∈ Finset.univ.erase j, (dU k).1 :=
          (Finset.mul_prod_erase Finset.univ (fun k ↦ (dU k).1) (Finset.mem_univ j)).symm
        simp only [D, map_mul, map_pow]
        have hj : rU' j * algebraMap A Loc (dU j).1 = algebraMap A Loc (nU j) := hfU j
        calc algebraMap A Loc DU * algebraMap A Loc DV *
              (rU' j * (algebraMap A Loc tA ^ j.1 * algebraMap A Loc uA ^ (n + 1 - j.1)))
            = (rU' j * algebraMap A Loc (dU j).1) *
                algebraMap A Loc (∏ k ∈ Finset.univ.erase j, (dU k).1) *
                algebraMap A Loc DV *
                (algebraMap A Loc tA ^ j.1 * algebraMap A Loc uA ^ (n + 1 - j.1)) := by
              rw [hDU_eq, map_mul]; ring
          _ = _ := by rw [hj]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hDV_eq : DV = (dV j).1 * ∏ k ∈ Finset.univ.erase j, (dV k).1 :=
          (Finset.mul_prod_erase Finset.univ (fun k ↦ (dV k).1) (Finset.mem_univ j)).symm
        simp only [D, map_mul, map_pow]
        have hj : rV' j * algebraMap A Loc (dV j).1 = algebraMap A Loc (nV j) := hfV j
        calc algebraMap A Loc DU * algebraMap A Loc DV *
              (rV' j * (algebraMap A Loc tA ^ j.1 * algebraMap A Loc vA ^ (n + 1 - j.1)))
            = (rV' j * algebraMap A Loc (dV j).1) *
                algebraMap A Loc (∏ k ∈ Finset.univ.erase j, (dV k).1) *
                algebraMap A Loc DU *
                (algebraMap A Loc tA ^ j.1 * algebraMap A Loc vA ^ (n + 1 - j.1)) := by
              rw [hDV_eq, map_mul]; ring
          _ = _ := by rw [hj]
    have hD_diff_mem : Φ (D * (x - polyA)) ∈ nodeIdeal K he (n + 1) := by
      rw [hDx, map_add, map_sum, map_sum]
      refine Ideal.add_mem _ (Ideal.sum_mem _ fun j _ ↦ ?_) (Ideal.sum_mem _ fun j _ ↦ ?_)
      · rw [map_mul]
        have h1 := (hmon j.1 (n + 1 - j.1) 0).1
        simp only [pow_zero, mul_one, add_zero,
          Nat.add_sub_of_le (by omega : j.1 ≤ n + 1)] at h1
        exact (nodeIdeal K he (n + 1)).mul_mem_left _ h1
      · rw [map_mul]
        have h1 := (hmon j.1 0 (n + 1 - j.1)).1
        simp only [pow_zero, mul_one, add_zero,
          Nat.add_sub_of_le (by omega : j.1 ≤ n + 1)] at h1
        exact (nodeIdeal K he (n + 1)).mul_mem_left _ h1
    have hdiff_mem : Φ (x - polyA) ∈ nodeIdeal K he (n + 1) := by
      rw [map_mul] at hD_diff_mem
      exact mem_nodeIdeal_of_mul_unit he (by rw [hev]; exact hD_ev) hD_diff_mem
    have hpoly_mem : Φ polyA ∈ nodeIdeal K he (n + 1) := by
      have heq : Φ polyA = Φ x - Φ (x - polyA) := by rw [map_sub]; ring
      rw [heq]; exact (nodeIdeal K he (n + 1)).sub_mem hx hdiff_mem
    have hcU0 : ∀ k : Fin (n + 1), cU k = 0 := fun k ↦ by
      have hdeg : nodeDeg e (k.1 + e * (n - k.1)) k.1 = n := by
        unfold nodeDeg
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h he1), min_eq_right (by omega),
          max_eq_left (by omega), Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by omega)]
        omega
      have h0 := hpoly_mem (k.1 + e * (n - k.1)) k.1 (by omega)
      have hsplit : PowerSeries.coeff (k.1 + e * (n - k.1))
          (PowerSeries.coeff k.1 (Φ polyA).1) =
          (∑ j : Fin (n + 1), PowerSeries.coeff (k.1 + e * (n - k.1)) (PowerSeries.coeff k.1
            (Φ (liftC (cU j) * (tA ^ j.1 * uA ^ (n - j.1)))).1)) +
          (∑ j : Fin n, PowerSeries.coeff (k.1 + e * (n - k.1)) (PowerSeries.coeff k.1
            (Φ (liftC (cV j) * (tA ^ j.1 * vA ^ (n - j.1)))).1)) := by
        simp only [polyA, polyU, polyV, map_add, map_sum]
        change PowerSeries.coeff _ (PowerSeries.coeff _
          ((nodeSubring K e).subtype (∑ j : Fin (n + 1), _) +
           (nodeSubring K e).subtype (∑ j : Fin n, _))) = _
        rw [map_add, map_add, map_sum, map_sum, map_sum, map_sum, map_sum, map_sum]; rfl
      rw [hsplit] at h0
      have hV0 : ∑ j : Fin n, PowerSeries.coeff (k.1 + e * (n - k.1)) (PowerSeries.coeff k.1
          (Φ (liftC (cV j) * (tA ^ j.1 * vA ^ (n - j.1)))).1) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [map_mul]
          change PowerSeries.coeff _ (PowerSeries.coeff _
            ((Φ (liftC _)).1 * (Φ (tA ^ j.1 * vA ^ (n - j.1))).1)) = 0
          rw [hliftC, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
          have hm := (hmon j.1 0 (n - j.1)).2 (k.1 + e * (n - k.1)) k.1 (by omega)
          simp only [pow_zero, mul_one, mul_zero, add_zero, one_mul] at hm
          have hneg : ¬ (k.1 + e * (n - k.1) = j.1 ∧ k.1 = j.1 + e * (n - j.1)) := by
            rintro ⟨h1, h2⟩
            have hpos : 1 ≤ e * (n - j.1) := Nat.mul_pos (by omega) (by omega)
            omega
          rw [hm, ite_eq_right_iff.mpr (fun h ↦ absurd h hneg), mul_zero]
      rw [hV0, add_zero, Finset.sum_eq_single k] at h0
      · rw [map_mul] at h0
        change PowerSeries.coeff _ (PowerSeries.coeff _
          ((Φ (liftC (cU k))).1 * (Φ (tA ^ k.1 * uA ^ (n - k.1))).1)) = 0 at h0
        rw [hliftC, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at h0
        have hm := (hmon k.1 (n - k.1) 0).2 (k.1 + e * (n - k.1)) k.1 (by omega)
        simp only [pow_zero, mul_one, mul_zero, add_zero, and_self, ↓reduceIte] at hm
        rw [hm] at h0
        exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero _ hα0)
      · intro j _ hjk
        rw [map_mul]
        change PowerSeries.coeff _ (PowerSeries.coeff _
          ((Φ (liftC _)).1 * (Φ (tA ^ j.1 * uA ^ (n - j.1))).1)) = 0
        rw [hliftC, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
        have hm := (hmon j.1 (n - j.1) 0).2 (k.1 + e * (n - k.1)) k.1 (by omega)
        simp only [pow_zero, mul_one, mul_zero, add_zero] at hm
        rw [hm, ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.ext h.2.symm) hjk), mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ k) hnot
    have hcV0 : ∀ k : Fin n, cV k = 0 := fun k ↦ by
      have hdeg : nodeDeg e k.1 (k.1 + e * (n - k.1)) = n := by
        unfold nodeDeg
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h he1), min_eq_left (by omega),
          max_eq_right (by omega), Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by omega)]
        omega
      have h0 := hpoly_mem k.1 (k.1 + e * (n - k.1)) (by omega)
      have hsplit : PowerSeries.coeff k.1
          (PowerSeries.coeff (k.1 + e * (n - k.1)) (Φ polyA).1) =
          (∑ j : Fin (n + 1), PowerSeries.coeff k.1 (PowerSeries.coeff (k.1 + e * (n - k.1))
            (Φ (liftC (cU j) * (tA ^ j.1 * uA ^ (n - j.1)))).1)) +
          (∑ j : Fin n, PowerSeries.coeff k.1 (PowerSeries.coeff (k.1 + e * (n - k.1))
            (Φ (liftC (cV j) * (tA ^ j.1 * vA ^ (n - j.1)))).1)) := by
        simp only [polyA, polyU, polyV, map_add, map_sum]
        change PowerSeries.coeff _ (PowerSeries.coeff _
          ((nodeSubring K e).subtype (∑ j : Fin (n + 1), _) +
           (nodeSubring K e).subtype (∑ j : Fin n, _))) = _
        rw [map_add, map_add, map_sum, map_sum, map_sum, map_sum, map_sum, map_sum]; rfl
      rw [hsplit] at h0
      have hU0 : ∑ j : Fin (n + 1),
          PowerSeries.coeff k.1 (PowerSeries.coeff (k.1 + e * (n - k.1))
            (Φ (liftC (cU j) * (tA ^ j.1 * uA ^ (n - j.1)))).1) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [map_mul]
          change PowerSeries.coeff _ (PowerSeries.coeff _
            ((Φ (liftC _)).1 * (Φ (tA ^ j.1 * uA ^ (n - j.1))).1)) = 0
          rw [hliftC, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
          have hm := (hmon j.1 (n - j.1) 0).2 k.1 (k.1 + e * (n - k.1)) (by omega)
          simp only [pow_zero, mul_one, mul_zero, add_zero] at hm
          have hneg : ¬ (k.1 = j.1 + e * (n - j.1) ∧ k.1 + e * (n - k.1) = j.1) := by
            rintro ⟨h1, h2⟩
            have hpos : 1 ≤ e * (n - k.1) := Nat.mul_pos (by omega) (by omega)
            omega
          rw [hm, ite_eq_right_iff.mpr (fun h ↦ absurd h hneg), mul_zero]
      rw [hU0, zero_add, Finset.sum_eq_single k] at h0
      · rw [map_mul] at h0
        change PowerSeries.coeff _ (PowerSeries.coeff _
          ((Φ (liftC (cV k))).1 * (Φ (tA ^ k.1 * vA ^ (n - k.1))).1)) = 0 at h0
        rw [hliftC, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at h0
        have hm := (hmon k.1 0 (n - k.1)).2 k.1 (k.1 + e * (n - k.1)) (by omega)
        simp only [pow_zero, mul_one, mul_zero, add_zero, one_mul, and_self, ↓reduceIte] at hm
        rw [hm] at h0
        exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero _ hβ0)
      · intro j _ hjk
        rw [map_mul]
        change PowerSeries.coeff _ (PowerSeries.coeff _
          ((Φ (liftC _)).1 * (Φ (tA ^ j.1 * vA ^ (n - j.1))).1)) = 0
        rw [hliftC, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
        have hm := (hmon j.1 0 (n - j.1)).2 k.1 (k.1 + e * (n - k.1)) (by omega)
        simp only [pow_zero, mul_one, mul_zero, add_zero, one_mul] at hm
        rw [hm, ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.ext h.1.symm) hjk), mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ k) hnot
    have hpoly0 : polyA = 0 := by
      have hU0 : polyU = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [hcU0 j, hliftC0, zero_mul]
      have hV0 : polyV = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [hcV0 j, hliftC0, zero_mul]
      simp [polyA, hU0, hV0]
    rw [hpoly0, sub_zero] at hdiff_L
    exact hdiff_L

/-- The `e = 1` case of `node_krull_div_abstract`. -/
private theorem node_krull_div_eq_one {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (ev : A →+* K) (𝔪 : Ideal A) [𝔪.IsPrime] (h𝔪 : 𝔪 = RingHom.ker ev)
    (Φ : A →+* nodeSubring K 1)
    (hev : ∀ x : A, PowerSeries.constantCoeff (PowerSeries.constantCoeff (Φ x).1) = ev x)
    (liftC : K → A) (hliftC : ∀ c : K, (Φ (liftC c)).1 = PowerSeries.C (PowerSeries.C c))
    (hliftC0 : liftC 0 = 0)
    {tA uA vA wA : A} (hwA : ev wA ≠ 0) (hrel : uA * vA = wA * tA ^ 1)
    (htA : Φ tA = nodeGenT K 1)
    {α β : nodeSubring K 1}
    (hα0 : PowerSeries.constantCoeff (PowerSeries.constantCoeff α.1) ≠ 0)
    (hβ0 : PowerSeries.constantCoeff (PowerSeries.constantCoeff β.1) ≠ 0)
    (huA : Φ uA = nodeGenU K le_rfl * α) (hvA : Φ vA = nodeGenV K le_rfl * β)
    (huA_mem : uA ∈ 𝔪) (hvA_mem : vA ∈ 𝔪)
    (h𝔪L_span : Ideal.map (algebraMap A (Localization.AtPrime 𝔪)) 𝔪 =
      Ideal.span {algebraMap A (Localization.AtPrime 𝔪) tA,
        algebraMap A (Localization.AtPrime 𝔪) uA,
        algebraMap A (Localization.AtPrime 𝔪) vA})
    (hLoc_decomp : ∀ r : Localization.AtPrime 𝔪,
      ∃ (c : K) (m : Localization.AtPrime 𝔪),
        m ∈ Ideal.map (algebraMap A (Localization.AtPrime 𝔪)) 𝔪 ∧
          r = algebraMap A (Localization.AtPrime 𝔪) (liftC c) + m)
    {a s : A} {qhat : nodeSubring K 1} (hdiv : Φ a = qhat * Φ s) :
    ∃ b c : A, ev c ≠ 0 ∧ c * a = b * s := by
  let Loc := Localization.AtPrime 𝔪
  let 𝔪L : Ideal Loc := Ideal.map (algebraMap A Loc) 𝔪
  set α0 : K := PowerSeries.constantCoeff (PowerSeries.constantCoeff α.1)
  set β0 : K := PowerSeries.constantCoeff (PowerSeries.constantCoeff β.1)
  have hmon := fun a b c ↦ node_monomial_approx le_rfl Φ liftC hliftC htA huA hvA a b c
  have hΦ_dense : ∀ (n : ℕ) (r : nodeSubring K 1), ∃ q : A, r - Φ q ∈ nodeIdeal K le_rfl n := by
    intro n
    induction n with
    | zero => intro r; exact ⟨0, fun a b hab ↦ by omega⟩
    | succ n ih =>
      intro r
      obtain ⟨q0, hq0⟩ := ih r
      let corr : A := ∑ k : Fin (n + 1),
        liftC (PowerSeries.coeff k.1 (PowerSeries.coeff (n - k.1) (r - Φ q0).1) *
          (α0 ^ k.1 * β0 ^ (n - k.1))⁻¹) * (uA ^ k.1 * vA ^ (n - k.1))
      refine ⟨q0 + corr, fun a b hab ↦ ?_⟩
      have hsub : r - Φ (q0 + corr) = (r - Φ q0) - Φ corr := by rw [map_add]; ring
      have hcorr_mem : Φ corr ∈ nodeIdeal K le_rfl n := by
        rw [show corr = ∑ k : Fin (n + 1), _ from rfl, map_sum]
        refine Ideal.sum_mem _ fun k _ ↦ ?_
        rw [map_mul]
        have h1 := (hmon 0 k.1 (n - k.1)).1
        simp only [pow_zero, one_mul, zero_add, Nat.add_sub_of_le (by omega : k.1 ≤ n)] at h1
        exact (nodeIdeal K le_rfl n).mul_mem_left _ h1
      by_cases hlt : nodeDeg 1 a b < n
      · rw [hsub]; exact ((nodeIdeal K le_rfl n).sub_mem hq0 hcorr_mem) a b hlt
      · have hab_eq : a + b = n := by unfold nodeDeg at hab hlt; simp at hab hlt; omega
        rw [hsub]
        change PowerSeries.coeff a (PowerSeries.coeff b ((r - Φ q0).1 - (Φ corr).1)) = 0
        rw [map_sub, map_sub, sub_eq_zero]
        have hΦcorr : PowerSeries.coeff a (PowerSeries.coeff b (Φ corr).1) =
            ∑ k : Fin (n + 1),
              PowerSeries.coeff a (PowerSeries.coeff b
                (Φ (liftC (PowerSeries.coeff k.1 (PowerSeries.coeff (n - k.1) (r - Φ q0).1) *
                  (α0 ^ k.1 * β0 ^ (n - k.1))⁻¹) * (uA ^ k.1 * vA ^ (n - k.1)))).1) := by
          simp only [corr, map_sum]
          change PowerSeries.coeff a (PowerSeries.coeff b
            ((nodeSubring K 1).subtype (∑ k : Fin (n + 1), _))) = _
          rw [map_sum, map_sum, map_sum]; rfl
        rw [hΦcorr, Finset.sum_eq_single (⟨a, by omega⟩ : Fin (n + 1))]
        · rw [map_mul]
          change PowerSeries.coeff a (PowerSeries.coeff b (r - Φ q0).1) =
            PowerSeries.coeff a (PowerSeries.coeff b
              ((Φ (liftC _)).1 * (Φ (uA ^ a * vA ^ (n - a))).1))
          rw [hliftC, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
          have hnb : n - a = b := by omega
          have hm := (hmon 0 a (n - a)).2 a b (by unfold nodeDeg; simp; omega)
          simp only [pow_zero, one_mul, zero_add, hnb, and_self, ↓reduceIte] at hm
          have hne : α0 ^ a * β0 ^ b ≠ 0 :=
            mul_ne_zero (pow_ne_zero _ hα0) (pow_ne_zero _ hβ0)
          change PowerSeries.coeff a (PowerSeries.coeff b (r - Φ q0).1) =
            PowerSeries.coeff a (PowerSeries.coeff (n - a) (r - Φ q0).1) *
              (α0 ^ a * β0 ^ (n - a))⁻¹ *
              PowerSeries.coeff a (PowerSeries.coeff b (Φ (uA ^ a * vA ^ (n - a))).1)
          rw [hnb, hm]
          change PowerSeries.coeff a (PowerSeries.coeff b (r - Φ q0).1) =
            PowerSeries.coeff a (PowerSeries.coeff b (r - Φ q0).1) *
              (α0 ^ a * β0 ^ b)⁻¹ * (α0 ^ a * β0 ^ b)
          rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
        · intro k _ hkne
          rw [map_mul]
          change PowerSeries.coeff a (PowerSeries.coeff b
            ((Φ (liftC _)).1 * (Φ (uA ^ k.1 * vA ^ (n - k.1))).1)) = 0
          rw [hliftC, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
          have hm := (hmon 0 k.1 (n - k.1)).2 a b (by unfold nodeDeg; simp; omega)
          simp only [pow_zero, one_mul, zero_add] at hm
          rw [hm, ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.ext h.1.symm) hkne), mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have h𝔪L_pair : 𝔪L = Ideal.span {algebraMap A Loc uA, algebraMap A Loc vA} := by
    change Ideal.map (algebraMap A (Localization.AtPrime 𝔪)) 𝔪 = _
    rw [h𝔪L_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro y (rfl | rfl | rfl)
      · have hw_mem : wA ∈ 𝔪.primeCompl := by
          change wA ∉ 𝔪; rw [h𝔪]; exact hwA
        let winv : Loc := IsLocalization.mk' Loc 1 ⟨wA, hw_mem⟩
        have hwinv : winv * algebraMap A Loc wA = 1 := by
          rw [mul_comm]
          exact (IsLocalization.mk'_spec' Loc (1 : A) ⟨wA, hw_mem⟩).trans (map_one _)
        have ht_eq : algebraMap A Loc tA =
            (winv * algebraMap A Loc vA) * algebraMap A Loc uA := by
          have h1 : algebraMap A Loc wA * algebraMap A Loc tA =
              algebraMap A Loc uA * algebraMap A Loc vA := by
            rw [← map_mul, ← pow_one tA, ← hrel, map_mul]
          calc algebraMap A Loc tA = (winv * algebraMap A Loc wA) * algebraMap A Loc tA := by
                rw [hwinv, one_mul]
            _ = winv * (algebraMap A Loc wA * algebraMap A Loc tA) := by ring
            _ = _ := by rw [h1]; ring
        rw [ht_eq]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl))
      · exact Ideal.subset_span (Or.inl rfl)
      · exact Ideal.subset_span (Or.inr rfl)
    · refine Ideal.span_mono fun y hy ↦ ?_
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢; tauto
  have hpow_span : ∀ n : ℕ, ∀ z ∈ 𝔪L ^ n,
      ∃ r : Fin (n + 1) → Loc,
        z = ∑ k : Fin (n + 1),
          r k * (algebraMap A Loc uA ^ k.1 * algebraMap A Loc vA ^ (n - k.1)) := by
    intro n
    induction n with
    | zero => intro z _; exact ⟨fun _ ↦ z, by simp⟩
    | succ n ih =>
      intro z hz; rw [pow_succ] at hz
      refine Submodule.mul_induction_on hz ?_ ?_
      · intro x hx y hy
        obtain ⟨r, rfl⟩ := ih x hx
        rw [h𝔪L_pair, Ideal.mem_span_pair] at hy
        obtain ⟨a1, a2, rfl⟩ := hy
        let r' : Fin (n + 2) → Loc := fun j ↦
          (if hj : j.1 = 0 then 0 else a1 * r ⟨j.1 - 1, by omega⟩) +
          (if hj : j.1 ≤ n then a2 * r ⟨j.1, by omega⟩ else 0)
        refine ⟨r', ?_⟩
        rw [mul_add, Finset.sum_mul, Finset.sum_mul]
        simp only [r', add_mul, Finset.sum_add_distrib]
        congr 1
        · have hsplit : ∑ j : Fin (n + 2),
              (if hj : j.1 = 0 then (0 : Loc) else a1 * r ⟨j.1 - 1, by omega⟩) *
                (algebraMap A Loc uA ^ j.1 * algebraMap A Loc vA ^ (n + 1 - j.1)) =
              ∑ i : Fin (n + 1), a1 * r i *
                (algebraMap A Loc uA ^ (i.1 + 1) * algebraMap A Loc vA ^ (n - i.1)) := by
            rw [Fin.sum_univ_succ]; simp
          rw [hsplit]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [pow_succ]; ring
        · have hsplit : ∑ j : Fin (n + 2),
              (if hj : j.1 ≤ n then a2 * r ⟨j.1, by omega⟩ else (0 : Loc)) *
                (algebraMap A Loc uA ^ j.1 * algebraMap A Loc vA ^ (n + 1 - j.1)) =
              ∑ i : Fin (n + 1), a2 * r i *
                (algebraMap A Loc uA ^ i.1 * algebraMap A Loc vA ^ (n + 1 - i.1)) := by
            rw [Fin.sum_univ_castSucc]
            have hlast : ¬ ((Fin.last (n + 1)).1 ≤ n) := by simp
            simp only [Fin.val_castSucc, hlast, ↓reduceDIte, zero_mul, add_zero]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [dite_eq_left_of_eq_true (eq_true (by omega : i.1 ≤ n))]
          rw [hsplit]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hsub : n + 1 - i.1 = (n - i.1) + 1 := by omega
          rw [hsub, pow_succ]; ring
      · intro x y ⟨rx, hx⟩ ⟨ry, hy⟩
        refine ⟨fun i ↦ rx i + ry i, ?_⟩
        rw [hx, hy, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hΦ_inj : ∀ (n : ℕ) (x : A), Φ x ∈ nodeIdeal K le_rfl n → algebraMap A Loc x ∈ 𝔪L ^ n := by
    intro n
    induction n with
    | zero => intro _ _; rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ n ih =>
      intro x hx
      have hxn := ih x (fun a b hab ↦ hx a b (by omega))
      obtain ⟨r, hr⟩ := hpow_span n _ hxn
      choose c m hm hrm using fun k : Fin (n + 1) ↦ hLoc_decomp (r k)
      let polyA : A := ∑ k : Fin (n + 1), liftC (c k) * (uA ^ k.1 * vA ^ (n - k.1))
      have hdiff_L : algebraMap A Loc (x - polyA) ∈ 𝔪L ^ (n + 1) := by
        rw [map_sub, hr]
        have hpolyL : algebraMap A Loc polyA =
            ∑ k : Fin (n + 1), algebraMap A Loc (liftC (c k)) *
              (algebraMap A Loc uA ^ k.1 * algebraMap A Loc vA ^ (n - k.1)) := by
          simp [polyA, map_sum, map_mul, map_pow]
        rw [hpolyL, ← Finset.sum_sub_distrib]
        refine Ideal.sum_mem _ fun k _ ↦ ?_
        have hterm : r k * (algebraMap A Loc uA ^ k.1 * algebraMap A Loc vA ^ (n - k.1)) -
            algebraMap A Loc (liftC (c k)) *
              (algebraMap A Loc uA ^ k.1 * algebraMap A Loc vA ^ (n - k.1)) =
            m k * (algebraMap A Loc uA ^ k.1 * algebraMap A Loc vA ^ (n - k.1)) := by
          rw [hrm k]; ring
        rw [hterm, pow_succ']
        have hmonL : algebraMap A Loc uA ^ k.1 * algebraMap A Loc vA ^ (n - k.1) ∈ 𝔪L ^ n := by
          have h1 := Ideal.mul_mem_mul
            (Ideal.pow_mem_pow (Ideal.mem_map_of_mem (algebraMap A Loc) huA_mem) k.1)
            (Ideal.pow_mem_pow (Ideal.mem_map_of_mem (algebraMap A Loc) hvA_mem) (n - k.1))
          rwa [← pow_add, Nat.add_sub_of_le (by omega : k.1 ≤ n)] at h1
        exact Ideal.mul_mem_mul (hm k) hmonL
      obtain ⟨r', hr'⟩ := hpow_span (n + 1) _ hdiff_L
      choose frac hfrac using fun j : Fin (n + 2) ↦
        IsLocalization.surj 𝔪.primeCompl (r' j)
      let num : Fin (n + 2) → A := fun j ↦ (frac j).1
      let den : Fin (n + 2) → 𝔪.primeCompl := fun j ↦ (frac j).2
      let D : A := ∏ j : Fin (n + 2), (den j).1
      have hD_ev : ev D ≠ 0 := by
        rw [map_prod, Finset.prod_ne_zero_iff]
        intro j _; change (den j).1 ∉ RingHom.ker ev; rw [← h𝔪]; exact (den j).2
      have hDx : D * (x - polyA) =
          ∑ j : Fin (n + 2),
            (num j * ∏ k ∈ Finset.univ.erase j, (den k).1) * (uA ^ j.1 * vA ^ (n + 1 - j.1)) := by
        apply IsLocalization.injective Loc 𝔪.primeCompl_le_nonZeroDivisors
        rw [map_mul, hr', Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hD_eq : D = (den j).1 * ∏ k ∈ Finset.univ.erase j, (den k).1 :=
          (Finset.mul_prod_erase Finset.univ (fun k ↦ (den k).1) (Finset.mem_univ j)).symm
        rw [map_mul, map_mul, map_mul, map_pow, map_pow]
        have hj : r' j * algebraMap A Loc (den j).1 = algebraMap A Loc (num j) := hfrac j
        calc algebraMap A Loc D * (r' j * (algebraMap A Loc uA ^ j.1 *
                algebraMap A Loc vA ^ (n + 1 - j.1)))
            = (r' j * algebraMap A Loc (den j).1) *
                algebraMap A Loc (∏ k ∈ Finset.univ.erase j, (den k).1) *
                (algebraMap A Loc uA ^ j.1 * algebraMap A Loc vA ^ (n + 1 - j.1)) := by
              rw [hD_eq, map_mul]; ring
          _ = _ := by rw [hj]
      have hD_diff_mem : Φ (D * (x - polyA)) ∈ nodeIdeal K le_rfl (n + 1) := by
        rw [hDx, map_sum]
        refine Ideal.sum_mem _ fun j _ ↦ ?_
        rw [map_mul]
        have h1 := (hmon 0 j.1 (n + 1 - j.1)).1
        simp only [pow_zero, one_mul, zero_add,
          Nat.add_sub_of_le (by omega : j.1 ≤ n + 1)] at h1
        exact (nodeIdeal K le_rfl (n + 1)).mul_mem_left _ h1
      have hdiff_mem : Φ (x - polyA) ∈ nodeIdeal K le_rfl (n + 1) := by
        rw [map_mul] at hD_diff_mem
        exact mem_nodeIdeal_of_mul_unit le_rfl (by rw [hev]; exact hD_ev) hD_diff_mem
      have hpoly_mem : Φ polyA ∈ nodeIdeal K le_rfl (n + 1) := by
        have heq : Φ polyA = Φ x - Φ (x - polyA) := by rw [map_sub]; ring
        rw [heq]; exact (nodeIdeal K le_rfl (n + 1)).sub_mem hx hdiff_mem
      have hc0 : ∀ k : Fin (n + 1), c k = 0 := fun k ↦ by
        have h0 := hpoly_mem k.1 (n - k.1) (by unfold nodeDeg; simp; omega)
        have hsum : PowerSeries.coeff k.1 (PowerSeries.coeff (n - k.1) (Φ polyA).1) =
            ∑ j : Fin (n + 1), PowerSeries.coeff k.1 (PowerSeries.coeff (n - k.1)
              (Φ (liftC (c j) * (uA ^ j.1 * vA ^ (n - j.1)))).1) := by
          simp only [polyA, map_sum]
          change PowerSeries.coeff k.1 (PowerSeries.coeff (n - k.1)
            ((nodeSubring K 1).subtype (∑ j : Fin (n + 1), _))) = _
          rw [map_sum, map_sum, map_sum]; rfl
        rw [hsum, Finset.sum_eq_single k] at h0
        · rw [map_mul] at h0
          change PowerSeries.coeff k.1 (PowerSeries.coeff (n - k.1)
            ((Φ (liftC (c k))).1 * (Φ (uA ^ k.1 * vA ^ (n - k.1))).1)) = 0 at h0
          rw [hliftC, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at h0
          have hm := (hmon 0 k.1 (n - k.1)).2 k.1 (n - k.1)
            (by unfold nodeDeg; simp [Nat.add_sub_of_le (by omega : k.1 ≤ n)])
          simp only [pow_zero, one_mul, zero_add, and_self, ↓reduceIte] at hm
          rw [hm] at h0
          exact (mul_eq_zero.mp h0).resolve_right
            (mul_ne_zero (pow_ne_zero _ hα0) (pow_ne_zero _ hβ0))
        · intro j _ hjk
          rw [map_mul]
          change PowerSeries.coeff k.1 (PowerSeries.coeff (n - k.1)
            ((Φ (liftC (c j))).1 * (Φ (uA ^ j.1 * vA ^ (n - j.1))).1)) = 0
          rw [hliftC, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
          have hm := (hmon 0 j.1 (n - j.1)).2 k.1 (n - k.1) (by unfold nodeDeg; simp; omega)
          simp only [pow_zero, one_mul, zero_add] at hm
          rw [hm, ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.ext h.1.symm) hjk), mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ k) hnot
      have hpoly0 : polyA = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [hc0 k, hliftC0, zero_mul]
      rw [hpoly0, sub_zero] at hdiff_L
      exact hdiff_L
  exact krull_div_of_local_div ev 𝔪 h𝔪 Φ (nodeIdeal K le_rfl) hΦ_inj hΦ_dense hdiv

/-- **Node Krull divisibility** (`A_{e-1}` singularity for every `e ≥ 1`): given a Noetherian
domain `A`, residue map `ev : A →+* K`, local homomorphism `Φ : A →+* nodeSubring K e`, constant
lifts `K → A`, and local coordinates `tA, uA, vA, wA : A` satisfying `uA * vA = wA * tA ^ e`
(`ev wA ≠ 0`), `Φ tA = nodeGenT K e`, `Φ uA = nodeGenU K he * α`, `Φ vA = nodeGenV K he * β`
with units `α, β ∈ (nodeSubring K e)ˣ`, and `ker ev = (tA, uA, vA)` in `Loc`, divisibility in
`nodeSubring K e` descends to `Localization.AtPrime (RingHom.ker ev)`. -/
theorem node_krull_div_abstract {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    {e : ℕ} (he : 1 ≤ e)
    (ev : A →+* K) (Φ : A →+* nodeSubring K e)
    (hev : ∀ x : A, PowerSeries.constantCoeff (PowerSeries.constantCoeff (Φ x).1) = ev x)
    (hconst : ∀ c : K, ∃ a : A, (Φ a).1 = PowerSeries.C (PowerSeries.C c))
    {tA uA vA wA : A} (hwA : ev wA ≠ 0) (hrel : uA * vA = wA * tA ^ e)
    (htA : Φ tA = nodeGenT K e)
    {α β : nodeSubring K e} (hα : IsUnit α) (hβ : IsUnit β)
    (huA : Φ uA = nodeGenU K he * α) (hvA : Φ vA = nodeGenV K he * β)
    (hgen : ∀ x : A, ev x = 0 →
      ∃ c b0 b1 b2 : A, ev c ≠ 0 ∧ c * x = b0 * tA + b1 * uA + b2 * vA)
    {a s : A} {qhat : nodeSubring K e} (hdiv : Φ a = qhat * Φ s) :
    ∃ b c : A, ev c ≠ 0 ∧ c * a = b * s := by
  classical
  let liftC : K → A := fun c ↦ if c = 0 then 0 else Classical.choose (hconst c)
  have hliftC : ∀ c : K, (Φ (liftC c)).1 = PowerSeries.C (PowerSeries.C c) := fun c ↦ by
    dsimp only [liftC]
    split_ifs with hc
    · subst hc; simp
    · exact Classical.choose_spec (hconst c)
  have hliftC0 : liftC 0 = 0 := by simp [liftC]
  have hev_liftC : ∀ c : K, ev (liftC c) = c := fun c ↦ by
    rw [← hev, hliftC]; simp
  have hunit_const : ∀ {u : nodeSubring K e}, IsUnit u →
      PowerSeries.constantCoeff (PowerSeries.constantCoeff u.1) ≠ 0 := fun {u} hu ↦ by
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
    have h1 := congrArg (fun z : nodeSubring K e ↦
      PowerSeries.constantCoeff (PowerSeries.constantCoeff z.1)) hv
    change PowerSeries.constantCoeff (PowerSeries.constantCoeff (u.1 * v.1)) = 1 at h1
    rw [map_mul, map_mul] at h1
    intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
  have hα0 := hunit_const hα
  have hβ0 := hunit_const hβ
  let 𝔪 : Ideal A := RingHom.ker ev
  have : 𝔪.IsPrime := RingHom.ker_isPrime ev
  let Loc := Localization.AtPrime 𝔪
  let 𝔪L : Ideal Loc := Ideal.map (algebraMap A Loc) 𝔪
  have htA_mem : tA ∈ 𝔪 := by
    rw [RingHom.mem_ker, ← hev, htA]
    change PowerSeries.constantCoeff (PowerSeries.constantCoeff
      (PowerSeries.C (PowerSeries.X : PowerSeries K) * PowerSeries.X)) = 0
    simp
  have huA_mem : uA ∈ 𝔪 := by
    rw [RingHom.mem_ker, ← hev, huA]
    change PowerSeries.constantCoeff (PowerSeries.constantCoeff ((nodeGenU K he).1 * α.1)) = 0
    rw [map_mul, map_mul]
    have : PowerSeries.constantCoeff (PowerSeries.constantCoeff (nodeGenU K he).1) = 0 := by
      change PowerSeries.constantCoeff (PowerSeries.constantCoeff (PowerSeries.C
        ((PowerSeries.X : PowerSeries K) ^ e))) = 0
      rw [PowerSeries.constantCoeff_C, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]
    rw [this, zero_mul]
  have hvA_mem : vA ∈ 𝔪 := by
    rw [RingHom.mem_ker, ← hev, hvA]
    change PowerSeries.constantCoeff (PowerSeries.constantCoeff ((nodeGenV K he).1 * β.1)) = 0
    rw [map_mul, map_mul]
    have : PowerSeries.constantCoeff (PowerSeries.constantCoeff (nodeGenV K he).1) = 0 := by
      change PowerSeries.constantCoeff (PowerSeries.constantCoeff
        ((PowerSeries.X : PowerSeries (PowerSeries K)) ^ e)) = 0
      rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), map_zero]
    rw [this, zero_mul]
  have h𝔪L_span : 𝔪L =
      Ideal.span {algebraMap A Loc tA, algebraMap A Loc uA, algebraMap A Loc vA} := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      obtain ⟨c, b0, b1, b2, hc, hceq⟩ := hgen x hx
      have hc_mem : c ∈ 𝔪.primeCompl := hc
      let cinv : Loc := IsLocalization.mk' Loc 1 ⟨c, hc_mem⟩
      have hcinv : cinv * algebraMap A Loc c = 1 := by
        rw [mul_comm]
        exact (IsLocalization.mk'_spec' Loc (1 : A) ⟨c, hc_mem⟩).trans (map_one _)
      have h1 : algebraMap A Loc c * algebraMap A Loc x =
          algebraMap A Loc b0 * algebraMap A Loc tA +
          algebraMap A Loc b1 * algebraMap A Loc uA +
          algebraMap A Loc b2 * algebraMap A Loc vA := by
        rw [← map_mul, hceq, map_add, map_add, map_mul, map_mul, map_mul]
      have hcx : algebraMap A Loc x =
          (cinv * algebraMap A Loc b0) * algebraMap A Loc tA +
          (cinv * algebraMap A Loc b1) * algebraMap A Loc uA +
          (cinv * algebraMap A Loc b2) * algebraMap A Loc vA := by
        calc algebraMap A Loc x = (cinv * algebraMap A Loc c) * algebraMap A Loc x := by
              rw [hcinv, one_mul]
          _ = cinv * (algebraMap A Loc c * algebraMap A Loc x) := by ring
          _ = _ := by rw [h1]; ring
      change algebraMap A Loc x ∈
        Ideal.span {algebraMap A Loc tA, algebraMap A Loc uA, algebraMap A Loc vA}
      rw [hcx]
      refine Ideal.add_mem _ (Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    · rw [Ideal.span_le]
      rintro y (rfl | rfl | rfl)
      · exact Ideal.mem_map_of_mem _ htA_mem
      · exact Ideal.mem_map_of_mem _ huA_mem
      · exact Ideal.mem_map_of_mem _ hvA_mem
  have hLoc_decomp : ∀ r : Loc,
      ∃ (c : K) (m : Loc), m ∈ 𝔪L ∧ r = algebraMap A Loc (liftC c) + m := by
    intro r
    obtain ⟨⟨x, ⟨d, hd⟩⟩, hrd⟩ := IsLocalization.surj 𝔪.primeCompl r
    have hd_ne : ev d ≠ 0 := hd
    let c : K := ev x * (ev d)⁻¹
    refine ⟨c, r - algebraMap A Loc (liftC c), ?_, by ring⟩
    have hdiff_ker : x - d * liftC c ∈ 𝔪 := by
      rw [RingHom.mem_ker, map_sub, map_mul, hev_liftC]
      change ev x - ev d * (ev x * (ev d)⁻¹) = 0
      rw [mul_comm (ev x), ← mul_assoc, mul_inv_cancel₀ hd_ne, one_mul, sub_self]
    have hmul : algebraMap A Loc d * (r - algebraMap A Loc (liftC c)) =
        algebraMap A Loc (x - d * liftC c) := by
      rw [mul_sub, mul_comm (algebraMap A Loc d) r, hrd, map_sub, map_mul]
    let dinv : Loc := IsLocalization.mk' Loc 1 ⟨d, hd⟩
    have hdinv : dinv * algebraMap A Loc d = 1 := by
      rw [mul_comm]
      exact (IsLocalization.mk'_spec' Loc (1 : A) ⟨d, hd⟩).trans (map_one _)
    have hsol : r - algebraMap A Loc (liftC c) = dinv * algebraMap A Loc (x - d * liftC c) := by
      rw [← hmul, ← mul_assoc, hdinv, one_mul]
    rw [hsol]
    exact 𝔪L.mul_mem_left dinv (Ideal.mem_map_of_mem _ hdiff_ker)
  by_cases he1 : e = 1
  · subst he1
    exact node_krull_div_eq_one ev 𝔪 rfl Φ hev liftC hliftC hliftC0 hwA hrel htA hα0 hβ0
      huA hvA huA_mem hvA_mem h𝔪L_span hLoc_decomp hdiv
  · have he2 : 2 ≤ e := by omega
    exact krull_div_of_local_div ev 𝔪 rfl Φ (nodeIdeal K he)
      (node_inj_ge_two he he2 ev 𝔪 rfl Φ hev liftC hliftC hliftC0 hrel htA hα0 hβ0 huA hvA
        htA_mem huA_mem hvA_mem h𝔪L_span hLoc_decomp)
      (node_dense_ge_two he he2 Φ liftC hliftC htA hα0 hβ0 huA hvA) hdiv

end NodeKrull

end AlgebraicGeometry
