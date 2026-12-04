module

public import PaperLib.Algebra.ContinuedFractions.Cylinders
public import PaperLib.NumberTheory.Farey.Discrepancy
public import PaperLib.NumberTheory.Farey.TotientAsymptotics

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Continued-Fraction Cylinder Counts and Total-Variation Discrepancy on Farey Sequences

This module develops reverse-Möbius parameterization of continued-fraction cylinders inside the
order-$Q$ Farey sequence $\mathcal{F}_Q = \mathrm{Rat.fareyFinset}\,Q$, Möbius-inversion
asymptotics for coprime linear triangles $C(A, B, Q)$, and quantitative single-cylinder and
disjoint-family total-variation cylinder discrepancy bounds.

## Main declarations

- `Rat.latticeTriangle`, `Rat.coprimeTriangle`, `Rat.cylinderMobiusRat`, `Rat.fareyCylinderCard`
- `Rat.cylinderMobiusRat_num_den`, `Rat.cylinderMobiusRat_den`,
  `Rat.gaussMap_iterate_cylinderMobiusRat`, `Rat.cfDigit_add_cylinderMobiusRat`,
  `Rat.mem_fareyFinset_inter_openCylinder_iff`, `Rat.fareyCylinderCard_eq_card_coprimeTriangle`
- `Rat.abs_card_coprimeTriangle_sub_le`, `Rat.abs_fareyCylinderCard_div_sub_volume_le`,
  `Rat.sum_abs_fareyCylinderCard_div_sub_volume_le`, `Rat.tendsto_fareyCylinderCard_div`
-/

@[expose] public section

open scoped Finset ArithmeticFunction.Moebius

namespace Rat

/-! ### Lattice Triangles and Coprime Triangles -/

section LatticeDefs

/-- The positive integer lattice triangle `{(x, y) ∈ ℕ² : 0 < x < y ∧ y * A + x * B ≤ Q}`. -/
def latticeTriangle (A B Q : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 Q ×ˢ Finset.Icc 1 Q).filter fun p ↦ p.1 < p.2 ∧ p.2 * A + p.1 * B ≤ Q

/-- Definitional unfolding of `Rat.latticeTriangle`. -/
lemma latticeTriangle_def (A B Q : ℕ) :
    latticeTriangle A B Q =
      (Finset.Icc 1 Q ×ˢ Finset.Icc 1 Q).filter fun p ↦ p.1 < p.2 ∧ p.2 * A + p.1 * B ≤ Q := rfl

/-- Membership characterization for `Rat.latticeTriangle`. -/
@[simp, grind =]
theorem mem_latticeTriangle {A B Q : ℕ} {p : ℕ × ℕ} :
    p ∈ latticeTriangle A B Q ↔ 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ Q ∧ p.2 * A + p.1 * B ≤ Q := by
  simp only [latticeTriangle, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  exact ⟨fun ⟨⟨⟨h1, _⟩, ⟨_, hQ⟩⟩, hlt, hs⟩ ↦ ⟨h1, hlt, hQ, hs⟩,
    fun ⟨h1, hlt, hQ, hs⟩ ↦ ⟨⟨⟨h1, le_trans hlt.le hQ⟩, ⟨le_trans h1 hlt.le, hQ⟩⟩, hlt, hs⟩⟩

/-- When `1 ≤ A`, `p.2 ≤ Q` is automatic from `p.2 * A + p.1 * B ≤ Q`. -/
lemma mem_latticeTriangle_iff_of_pos {A B Q : ℕ} (hA : 1 ≤ A) {p : ℕ × ℕ} :
    p ∈ latticeTriangle A B Q ↔ 0 < p.1 ∧ p.1 < p.2 ∧ p.2 * A + p.1 * B ≤ Q := by
  rw [mem_latticeTriangle]
  exact ⟨fun ⟨h1, h2, _, h4⟩ ↦ ⟨h1, h2, h4⟩, fun ⟨h1, h2, h4⟩ ↦
    ⟨h1, h2, by have := Nat.le_mul_of_pos_right p.2 hA; omega, h4⟩⟩

/-- The coprime lattice triangle
`{(p', q') ∈ ℕ² : 0 < p' < q' ∧ Nat.Coprime p' q' ∧ q' * A + p' * B ≤ Q}`. -/
def coprimeTriangle (A B Q : ℕ) : Finset (ℕ × ℕ) :=
  (latticeTriangle A B Q).filter fun p ↦ Nat.Coprime p.1 p.2

/-- Definitional unfolding of `Rat.coprimeTriangle`. -/
lemma coprimeTriangle_def (A B Q : ℕ) :
    coprimeTriangle A B Q = (latticeTriangle A B Q).filter fun p ↦ Nat.Coprime p.1 p.2 := rfl

/-- Membership characterization for `Rat.coprimeTriangle`. -/
@[simp, grind =]
theorem mem_coprimeTriangle {A B Q : ℕ} {p : ℕ × ℕ} :
    p ∈ coprimeTriangle A B Q ↔
      (1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ Q ∧ p.2 * A + p.1 * B ≤ Q) ∧ Nat.Coprime p.1 p.2 := by
  simp [coprimeTriangle]

/-- Membership characterization for `Rat.coprimeTriangle` when `1 ≤ A`. -/
lemma mem_coprimeTriangle_iff_of_pos {A B Q : ℕ} (hA : 1 ≤ A) {p : ℕ × ℕ} :
    p ∈ coprimeTriangle A B Q ↔
      (0 < p.1 ∧ p.1 < p.2 ∧ p.2 * A + p.1 * B ≤ Q) ∧ Nat.Coprime p.1 p.2 := by
  rw [coprimeTriangle_def, Finset.mem_filter, mem_latticeTriangle_iff_of_pos hA]

/-- At `Q = 0`, `Rat.latticeTriangle A B 0 = ∅`. -/
@[simp, grind =]
lemma latticeTriangle_zero (A B : ℕ) : latticeTriangle A B 0 = ∅ := by
  ext p; simp only [mem_latticeTriangle, Finset.notMem_empty, iff_false, not_and]; omega

/-- At `Q = 0`, `Rat.coprimeTriangle A B 0 = ∅`. -/
@[simp, grind =]
lemma coprimeTriangle_zero (A B : ℕ) : coprimeTriangle A B 0 = ∅ := by
  ext p; simp only [mem_coprimeTriangle, Finset.notMem_empty, iff_false, not_and]; omega

/-- When `1 ≤ A` and `Q < 2 * A + B`, `Rat.latticeTriangle A B Q = ∅`. -/
lemma latticeTriangle_eq_empty_of_lt {A B Q : ℕ} (hA : 1 ≤ A) (hQ : Q < 2 * A + B) :
    latticeTriangle A B Q = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro ⟨x, y⟩ hp
  rw [mem_latticeTriangle_iff_of_pos hA] at hp
  have := Nat.mul_le_mul_right A (by omega : 2 ≤ y)
  have := Nat.mul_le_mul_right B hp.1
  dsimp only at *; omega

/-- Positive witness: `(1, 2) ∈ coprimeTriangle 1 0 3`. -/
theorem one_two_mem_coprimeTriangle : (1, 2) ∈ coprimeTriangle 1 0 3 := by
  rw [mem_coprimeTriangle]; refine ⟨⟨by omega, by omega, by omega, by omega⟩, by decide⟩

/-- Negative witness: `(2, 4) ∈ latticeTriangle 1 0 5` yet `(2, 4) ∉ coprimeTriangle 1 0 5`. -/
theorem two_four_notMem_coprimeTriangle :
    (2, 4) ∈ latticeTriangle 1 0 5 ∧ (2, 4) ∉ coprimeTriangle 1 0 5 := by
  refine ⟨by rw [mem_latticeTriangle]; omega, ?_⟩
  rw [mem_coprimeTriangle]; rintro ⟨_, hcop⟩; exact absurd hcop (by decide)

end LatticeDefs

/-! ### Reverse-Möbius Cylinder Parameterization and Exact Tail Digits -/

section CylinderParam

/-- Reverse-Möbius rational `(q' * p_k + p' * p_{k-1}) / (q' * q_k + p' * q_{k-1})`. -/
def cylinderMobiusRat (a : ℕ → ℕ) (k : ℕ) (p' q' : ℕ) : ℚ :=
  ((q' : ℤ) * GenContFract.cfNumSeqInt 0 a k +
      (p' : ℤ) * GenContFract.cfNumZeroPrev a k : ℤ) /
    ((q' : ℕ) * GenContFract.cfDenSeq a k + p' * GenContFract.cfDenPrev a k : ℕ)

/-- Definitional unfolding of `Rat.cylinderMobiusRat`. -/
lemma cylinderMobiusRat_def (a : ℕ → ℕ) (k p' q' : ℕ) :
    cylinderMobiusRat a k p' q' =
      ((q' : ℤ) * GenContFract.cfNumSeqInt 0 a k +
          (p' : ℤ) * GenContFract.cfNumZeroPrev a k : ℤ) /
        ((q' : ℕ) * GenContFract.cfDenSeq a k + p' * GenContFract.cfDenPrev a k : ℕ) := rfl

/-- Real cast of `Rat.cylinderMobiusRat` agrees with
`GenContFract.cylinderParamEval a k (p' / q')`. -/
theorem cast_cylinderMobiusRat_eq_cylinderParamEval {a : ℕ → ℕ} {k p' q' : ℕ} (hq : 0 < q') :
    (cylinderMobiusRat a k p' q' : ℝ) =
      GenContFract.cylinderParamEval a k ((p' : ℝ) / (q' : ℝ)) := by
  have hqR : (0 : ℝ) < (q' : ℝ) := Nat.cast_pos.mpr hq
  rw [cylinderMobiusRat_def, GenContFract.cylinderParamEval_def]; push_cast
  have hnum : (q' : ℝ) * (GenContFract.cfNumSeqInt 0 a k : ℝ) +
      (p' : ℝ) * (GenContFract.cfNumZeroPrev a k : ℝ) =
      (q' : ℝ) * ((GenContFract.cfNumSeqInt 0 a k : ℝ) +
        ((p' : ℝ) / (q' : ℝ)) * (GenContFract.cfNumZeroPrev a k : ℝ)) := by field_simp [hqR.ne']
  have hden : (q' : ℝ) * (GenContFract.cfDenSeq a k : ℝ) +
      (p' : ℝ) * (GenContFract.cfDenPrev a k : ℝ) =
      (q' : ℝ) * ((GenContFract.cfDenSeq a k : ℝ) +
        ((p' : ℝ) / (q' : ℝ)) * (GenContFract.cfDenPrev a k : ℝ)) := by field_simp [hqR.ne']
  rw [hnum, hden, mul_div_mul_left _ _ hqR.ne']

/-- Exact reduced numerator and denominator of `Rat.cylinderMobiusRat a k p' q'`. -/
theorem cylinderMobiusRat_num_den {a : ℕ → ℕ} {k p' q' : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j) (hq : 0 < q') (hcop : Nat.Coprime p' q') :
    (cylinderMobiusRat a k p' q').num =
        (q' : ℤ) * GenContFract.cfNumSeqInt 0 a k + (p' : ℤ) * GenContFract.cfNumZeroPrev a k ∧
      (cylinderMobiusRat a k p' q').den =
        q' * GenContFract.cfDenSeq a k + p' * GenContFract.cfDenPrev a k := by
  set P : ℤ := (q' : ℤ) * GenContFract.cfNumSeqInt 0 a k + (p' : ℤ) * GenContFract.cfNumZeroPrev a k
  set D : ℕ := q' * GenContFract.cfDenSeq a k + p' * GenContFract.cfDenPrev a k
  have hD_pos : 0 < D := Nat.add_pos_left (Nat.mul_pos hq (GenContFract.cfDenSeq_pos ha)) _
  have hcas := GenContFract.cfNumZeroPrev_mul_cfDenSeq_sub a k
  set pk : ℤ := GenContFract.cfNumSeqInt 0 a k; set pk1 : ℤ := GenContFract.cfNumZeroPrev a k
  set qk : ℤ := (GenContFract.cfDenSeq a k : ℤ); set qk1 : ℤ := (GenContFract.cfDenPrev a k : ℤ)
  have hD_cast : (D : ℤ) = (q' : ℤ) * qk + (p' : ℤ) * qk1 := by push_cast [D]; rfl
  have hq'_comb : (-1 : ℤ) ^ k * (qk * P - pk * (D : ℤ)) = (p' : ℤ) := by
    rw [show qk * P - pk * (D : ℤ) = (p' : ℤ) * (pk1 * qk - pk * qk1) by
        rw [hD_cast]; dsimp [P]; ring,
      hcas, mul_comm (p' : ℤ), ← mul_assoc, ← mul_pow]; simp
  have hp'_comb : (-1 : ℤ) ^ k * (pk1 * (D : ℤ) - qk1 * P) = (q' : ℤ) := by
    rw [show pk1 * (D : ℤ) - qk1 * P = (q' : ℤ) * (pk1 * qk - pk * qk1) by
        rw [hD_cast]; dsimp [P]; ring,
      hcas, mul_comm (q' : ℤ), ← mul_assoc, ← mul_pow]; simp
  have hcopZ : IsCoprime P (D : ℤ) := by
    have hcop_int : IsCoprime (p' : ℤ) (q' : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]; exact hcop
    obtain ⟨u, v, huv⟩ := hcop_int
    refine ⟨u * ((-1 : ℤ) ^ k * qk) + v * (-((-1 : ℤ) ^ k * qk1)),
      u * (-((-1 : ℤ) ^ k * pk)) + v * ((-1 : ℤ) ^ k * pk1), ?_⟩
    linear_combination u * hq'_comb + v * hp'_comb + huv
  refine ⟨by simpa [cylinderMobiusRat_def, P, D] using
      Rat.num_div_eq_of_isCoprime (Int.natCast_pos.mpr hD_pos) hcopZ, ?_⟩
  have hden := Rat.den_div_eq_of_coprime (Int.natCast_pos.mpr hD_pos)
    (Int.isCoprime_iff_gcd_eq_one.mp hcopZ)
  exact Int.ofNat_inj.mp (by simpa [cylinderMobiusRat_def, P, D] using hden)

/-- Reduced denominator formula for `Rat.cylinderMobiusRat`. -/
theorem cylinderMobiusRat_den {a : ℕ → ℕ} {k p' q' : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j) (hq : 0 < q') (hcop : Nat.Coprime p' q') :
    (cylinderMobiusRat a k p' q').den =
      q' * GenContFract.cfDenSeq a k + p' * GenContFract.cfDenPrev a k :=
  (cylinderMobiusRat_num_den ha hq hcop).2

/-- Exact reduced numerator and denominator of `(p : ℚ) / (q : ℚ)` for coprime `p, q` with `q > 0`.
-/
lemma nat_div_rat_num_den {p q : ℕ} (hq : 0 < q) (hc : Nat.Coprime p q) :
    ((p : ℚ) / (q : ℚ)).num = (p : ℤ) ∧ ((p : ℚ) / (q : ℚ)).den = q := by
  have hci : IsCoprime (p : ℤ) (q : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]; exact hc
  have hcp : Nat.Coprime (Int.natAbs (p : ℤ)) q := by simpa [Int.natAbs_natCast] using hc
  have hnum := Rat.num_div_eq_of_isCoprime (Int.natCast_pos.mpr hq) hci
  have hden := Rat.den_div_eq_of_coprime (Int.natCast_pos.mpr hq) hcp
  exact ⟨by simpa using hnum, Int.ofNat_inj.mp (by simpa using hden)⟩

private lemma nat_div_rat_eq_of_coprime_inj {p₁ q₁ p₂ q₂ : ℕ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hc₁ : Nat.Coprime p₁ q₁) (hc₂ : Nat.Coprime p₂ q₂)
    (heq : (p₁ : ℝ) / (q₁ : ℝ) = (p₂ : ℝ) / (q₂ : ℝ)) : (p₁, q₁) = (p₂, q₂) := by
  have hrat : (p₁ : ℚ) / (q₁ : ℚ) = (p₂ : ℚ) / (q₂ : ℚ) := by
    apply Rat.cast_injective (α := ℝ)
    push_cast; exact heq
  have h1 := nat_div_rat_num_den hq₁ hc₁
  have h2 := nat_div_rat_num_den hq₂ hc₂
  exact Prod.ext (Int.ofNat.inj (by have h := congrArg Rat.num hrat; rwa [h1.1, h2.1] at h))
    (by have h := congrArg Rat.den hrat; rwa [h1.2, h2.2] at h)

/-- `Rat.cylinderMobiusRat a k p' q'` lies in `GenContFract.openCylinder a k`. -/
theorem cylinderMobiusRat_mem_openCylinder {a : ℕ → ℕ} {k p' q' : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j) (hp' : 0 < p') (hpq : p' < q') :
    (cylinderMobiusRat a k p' q' : ℝ) ∈ GenContFract.openCylinder a k := by
  have hq : 0 < q' := hp'.trans hpq
  rw [cast_cylinderMobiusRat_eq_cylinderParamEval hq, GenContFract.openCylinder_eq_image ha]
  exact ⟨(p' : ℝ) / (q' : ℝ), ⟨div_pos (Nat.cast_pos.mpr hp') (Nat.cast_pos.mpr hq),
    (div_lt_one (Nat.cast_pos.mpr hq)).mpr (by exact_mod_cast hpq)⟩, rfl⟩

/-- `Rat.cylinderMobiusRat a k p' q'` lies in `(0, 1)`. -/
theorem cylinderMobiusRat_mem_unit {a : ℕ → ℕ} {k p' q' : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j) (hp' : 0 < p') (hpq : p' < q') :
    0 < cylinderMobiusRat a k p' q' ∧ cylinderMobiusRat a k p' q' < 1 := by
  have hmem := GenContFract.openCylinder_subset_Ioo_zero_one ha
    (cylinderMobiusRat_mem_openCylinder ha hp' hpq)
  exact ⟨Rat.cast_pos.mp hmem.1, Rat.cast_lt.mp (by simpa using hmem.2)⟩

/-- Exact Gauss-map iterate: `gaussMap^[k] (cylinderMobiusRat a k p' q' : ℝ) = p' / q'`. -/
theorem gaussMap_iterate_cylinderMobiusRat {a : ℕ → ℕ} {k p' q' : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j) (hp' : 0 < p') (hpq : p' < q') :
    GenContFract.gaussMap^[k] (cylinderMobiusRat a k p' q' : ℝ) = (p' : ℝ) / (q' : ℝ) := by
  have hq : 0 < q' := hp'.trans hpq
  have ht0 : (0 : ℝ) < (p' : ℝ) / (q' : ℝ) := div_pos (Nat.cast_pos.mpr hp') (Nat.cast_pos.mpr hq)
  have ht1 : (p' : ℝ) / (q' : ℝ) < 1 :=
    (div_lt_one (Nat.cast_pos.mpr hq)).mpr (by exact_mod_cast hpq)
  rw [cast_cylinderMobiusRat_eq_cylinderParamEval hq]
  exact (GenContFract.cfDigit_eq_of_cylinderParamEval ha ht0.le ht1 (Or.inr (Or.inl ht0))).1

/-- Exact tail continued-fraction digit shift identity for `Rat.cylinderMobiusRat`. -/
theorem cfDigit_add_cylinderMobiusRat {a : ℕ → ℕ} {k p' q' : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j) (hp' : 0 < p') (hpq : p' < q') {j : ℕ} (hj : 1 ≤ j) :
    GenContFract.cfDigit (cylinderMobiusRat a k p' q' : ℝ) (k + j) =
      GenContFract.cfDigit ((p' : ℝ) / (q' : ℝ)) j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [show k + (m + 1) = (m + k) + 1 by omega, GenContFract.cfDigit_succ,
    GenContFract.cfDigit_succ, Function.iterate_add_apply,
    gaussMap_iterate_cylinderMobiusRat ha hp' hpq]

/-- Prefix digits of `Rat.cylinderMobiusRat a k p' q'` match `a 1, …, a k`. -/
theorem cfDigit_cylinderMobiusRat_le {a : ℕ → ℕ} {k p' q' : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j) (hp' : 0 < p') (hpq : p' < q')
    {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    GenContFract.cfDigit (cylinderMobiusRat a k p' q' : ℝ) j = a j :=
  (GenContFract.cfDigit_eq_of_mem_openCylinder ha
    (cylinderMobiusRat_mem_openCylinder ha hp' hpq)).2 j hj1 hjk

private lemma injOn_cylinderMobiusRat_coprimeTriangle {a : ℕ → ℕ} {k Q : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j) :
    Set.InjOn (fun p : ℕ × ℕ ↦ cylinderMobiusRat a k p.1 p.2)
      (coprimeTriangle (GenContFract.cfDenSeq a k) (GenContFract.cfDenPrev a k) Q) := by
  have hqk_pos : 1 ≤ GenContFract.cfDenSeq a k := GenContFract.one_le_cfDenSeq ha
  rintro ⟨p₁, q₁⟩ hp₁ ⟨p₂, q₂⟩ hp₂ heq
  rw [Finset.mem_coe, mem_coprimeTriangle_iff_of_pos hqk_pos] at hp₁ hp₂
  have hq₁ : 0 < q₁ := hp₁.1.1.trans hp₁.1.2.1
  have hq₂ : 0 < q₂ := hp₂.1.1.trans hp₂.1.2.1
  have hcast : (cylinderMobiusRat a k p₁ q₁ : ℝ) = (cylinderMobiusRat a k p₂ q₂ : ℝ) := by
    exact_mod_cast heq
  rw [cast_cylinderMobiusRat_eq_cylinderParamEval hq₁,
    cast_cylinderMobiusRat_eq_cylinderParamEval hq₂] at hcast
  exact nat_div_rat_eq_of_coprime_inj hq₁ hq₂ hp₁.2 hp₂.2
    (GenContFract.injOn_cylinderParamEval ha
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hcast)

/-- **Reverse-Möbius parameterization bijection**: `r ∈ fareyFinset Q` and
`(r : ℝ) ∈ openCylinder a k` iff there is a unique
`(p', q') ∈ coprimeTriangle (cfDenSeq a k) (cfDenPrev a k) Q` with
`r = cylinderMobiusRat a k p' q'`. -/
theorem mem_fareyFinset_inter_openCylinder_iff {a : ℕ → ℕ} {k Q : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j) {r : ℚ} :
    (r ∈ fareyFinset Q ∧ (r : ℝ) ∈ GenContFract.openCylinder a k) ↔
      ∃! pq : ℕ × ℕ,
        pq ∈ coprimeTriangle (GenContFract.cfDenSeq a k) (GenContFract.cfDenPrev a k) Q ∧
          r = cylinderMobiusRat a k pq.1 pq.2 := by
  have hqk_pos : 1 ≤ GenContFract.cfDenSeq a k := GenContFract.one_le_cfDenSeq ha
  constructor
  · rintro ⟨hrF, hrCyl⟩
    have hmem := hrCyl; rw [GenContFract.openCylinder_eq_image ha] at hmem
    obtain ⟨t, ⟨ht0, ht1⟩, hteq⟩ := hmem
    set pk : ℤ := GenContFract.cfNumSeqInt 0 a k; set pk1 : ℤ := GenContFract.cfNumZeroPrev a k
    set qk : ℤ := (GenContFract.cfDenSeq a k : ℤ)
    set qk1 : ℤ := (GenContFract.cfDenPrev a k : ℤ)
    have hcas : pk1 * qk - pk * qk1 = (-1 : ℤ) ^ k :=
      GenContFract.cfNumZeroPrev_mul_cfDenSeq_sub a k
    have hden_pos : 0 < r.den := r.den_pos
    have hr_cast : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by exact_mod_cast (Rat.num_div_den r).symm
    have hdp : 0 < (qk : ℝ) + t * (qk1 : ℝ) := by
      exact_mod_cast GenContFract.cylinderParamEval_den_pos ha ht0.le
    rw [GenContFract.cylinderParamEval_def] at hteq
    have hcrossR : (r.num : ℝ) * ((qk : ℝ) + t * (qk1 : ℝ)) =
        (r.den : ℝ) * ((pk : ℝ) + t * (pk1 : ℝ)) := by
      have h1 : (r.num : ℝ) / (r.den : ℝ) =
          ((GenContFract.cfNumSeqInt 0 a k : ℝ) + t * (GenContFract.cfNumZeroPrev a k : ℝ)) /
            ((GenContFract.cfDenSeq a k : ℝ) + t * (GenContFract.cfDenPrev a k : ℝ)) := by
        rw [← hr_cast, ← hteq]
      field_simp [(Nat.cast_pos.mpr hden_pos).ne', hdp.ne'] at h1; exact h1
    have hden_sub : (r.den : ℝ) * (pk1 : ℝ) - (r.num : ℝ) * (qk1 : ℝ) ≠ 0 := fun h0 ↦ by
      have hmul : (r.num : ℝ) * (qk1 : ℝ) = (r.den : ℝ) * (pk1 : ℝ) := by linarith
      have hz2 : (r.num : ℝ) * (qk : ℝ) - (r.den : ℝ) * (pk : ℝ) = 0 := by nlinarith
      have hcasR : (pk1 : ℝ) * (qk : ℝ) - (pk : ℝ) * (qk1 : ℝ) = (-1 : ℝ) ^ k := by
        exact_mod_cast hcas
      have hdet0 : (r.den : ℝ) * (-1 : ℝ) ^ k = 0 := by
        calc (r.den : ℝ) * (-1 : ℝ) ^ k
            = (r.den : ℝ) * ((pk1 : ℝ) * (qk : ℝ) - (pk : ℝ) * (qk1 : ℝ)) := by rw [hcasR]
          _ = (qk : ℝ) * ((r.den : ℝ) * (pk1 : ℝ) - (r.num : ℝ) * (qk1 : ℝ)) +
              (qk1 : ℝ) * ((r.num : ℝ) * (qk : ℝ) - (r.den : ℝ) * (pk : ℝ)) := by ring
          _ = 0 := by rw [h0, hz2, mul_zero, mul_zero, add_zero]
      exact (mul_ne_zero (Nat.cast_pos.mpr hden_pos).ne' (pow_ne_zero k (by norm_num))) hdet0
    set uZ : ℤ := (-1) ^ k * (r.num * qk - (r.den : ℤ) * pk)
    set vZ : ℤ := (-1) ^ k * ((r.den : ℤ) * pk1 - r.num * qk1)
    have ht_eq : t = (uZ : ℝ) / (vZ : ℝ) := by
      have h1 : t = ((r.num : ℝ) * (qk : ℝ) - (r.den : ℝ) * (pk : ℝ)) /
          ((r.den : ℝ) * (pk1 : ℝ) - (r.num : ℝ) * (qk1 : ℝ)) := by
        rw [eq_div_iff hden_sub]; linarith
      have hpn : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      rw [h1]; push_cast [uZ, vZ]; field_simp [hpn]
    have hvZ_ne : vZ ≠ 0 := fun h0 ↦ by
      have hvR : (vZ : ℝ) = 0 := by exact_mod_cast h0
      rw [hvR, div_zero] at ht_eq; linarith
    have hcas1 : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by rw [← mul_pow]; simp
    have hrec_num : vZ * pk + uZ * pk1 = r.num := by
      calc vZ * pk + uZ * pk1
          = (-1 : ℤ) ^ k * (r.num * (pk1 * qk - pk * qk1)) := by dsimp [uZ, vZ]; ring
        _ = ((-1 : ℤ) ^ k * (-1 : ℤ) ^ k) * r.num := by rw [hcas]; ring
        _ = r.num := by rw [hcas1, one_mul]
    have hrec_den : vZ * qk + uZ * qk1 = (r.den : ℤ) := by
      calc vZ * qk + uZ * qk1
          = (-1 : ℤ) ^ k * ((r.den : ℤ) * (pk1 * qk - pk * qk1)) := by dsimp [uZ, vZ]; ring
        _ = ((-1 : ℤ) ^ k * (-1 : ℤ) ^ k) * (r.den : ℤ) := by rw [hcas]; ring
        _ = (r.den : ℤ) := by rw [hcas1, one_mul]
    have hcop_uv : IsCoprime uZ vZ := by
      have hcr : IsCoprime r.num (r.den : ℤ) := by
        rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]; exact r.reduced
      obtain ⟨a1, b1, hab⟩ := hcr
      refine ⟨a1 * pk1 + b1 * qk1, a1 * pk + b1 * qk, ?_⟩
      linear_combination a1 * hrec_num + b1 * hrec_den + hab
    have hv_pos : 0 < vZ := by
      by_contra hv_le
      have hv_neg : vZ < 0 := lt_of_le_of_ne (not_lt.mp hv_le) hvZ_ne
      have hvR : (vZ : ℝ) < 0 := by exact_mod_cast hv_neg
      have hu_neg : uZ < 0 := by
        have h1 : (uZ : ℝ) = t * (vZ : ℝ) := by rw [ht_eq]; field_simp [hvR.ne]
        exact_mod_cast h1.symm ▸ mul_neg_of_pos_of_neg ht0 hvR
      have hqkZ : (0 : ℤ) < qk := by
        change (0 : ℤ) < (GenContFract.cfDenSeq a k : ℤ)
        exact_mod_cast (show 0 < GenContFract.cfDenSeq a k by omega)
      have : (0 : ℤ) < (r.den : ℤ) := Int.natCast_pos.mpr hden_pos
      nlinarith [show 0 ≤ qk1 by positivity]
    have hvR : (0 : ℝ) < (vZ : ℝ) := by exact_mod_cast hv_pos
    have huR_eq : (uZ : ℝ) = t * (vZ : ℝ) := by rw [ht_eq]; field_simp [hvR.ne']
    have hu_pos : 0 < uZ := by exact_mod_cast huR_eq.symm ▸ mul_pos ht0 hvR
    have huv_lt : uZ < vZ := by exact_mod_cast huR_eq.symm ▸ (mul_lt_iff_lt_one_left hvR).mpr ht1
    set p' : ℕ := uZ.toNat; set q' : ℕ := vZ.toNat
    have hp'_eq : (p' : ℤ) = uZ := Int.toNat_of_nonneg hu_pos.le
    have hq'_eq : (q' : ℤ) = vZ := Int.toNat_of_nonneg hv_pos.le
    have hcop_nat : Nat.Coprime p' q' := by
      have hgcd : Int.gcd uZ vZ = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop_uv
      rwa [← hp'_eq, ← hq'_eq, Int.gcd_natCast_natCast] at hgcd
    have hp'_pos : 0 < p' := by omega
    have hpq' : p' < q' := by omega
    have hden_eq : r.den = q' * GenContFract.cfDenSeq a k + p' * GenContFract.cfDenPrev a k := by
      apply Int.ofNat.inj
      change (r.den : ℤ) =
        ((q' * GenContFract.cfDenSeq a k + p' * GenContFract.cfDenPrev a k : ℕ) : ℤ)
      rw [← hrec_den]; push_cast [hp'_eq, hq'_eq, qk, qk1]; rfl
    have hr_eq : r = cylinderMobiusRat a k p' q' := Rat.ext
      (by rw [(cylinderMobiusRat_num_den ha (hp'_pos.trans hpq') hcop_nat).1, ← hrec_num]
          push_cast [hp'_eq, hq'_eq, pk, pk1]; rfl)
      (by rw [(cylinderMobiusRat_num_den ha (hp'_pos.trans hpq') hcop_nat).2, hden_eq])
    have hmem_tri : (p', q') ∈
        coprimeTriangle (GenContFract.cfDenSeq a k) (GenContFract.cfDenPrev a k) Q := by
      rw [mem_coprimeTriangle_iff_of_pos hqk_pos]
      exact ⟨⟨hp'_pos, hpq', hden_eq ▸ (mem_fareyFinset.mp hrF).2⟩, hcop_nat⟩
    exact ⟨(p', q'), ⟨hmem_tri, hr_eq⟩, fun ⟨p₂, q₂⟩ ⟨hmem₂, hr_eq₂⟩ ↦
      injOn_cylinderMobiusRat_coprimeTriangle ha hmem₂ hmem_tri (hr_eq₂.symm.trans hr_eq)⟩
  · rintro ⟨⟨p', q'⟩, ⟨hmem, rfl⟩, -⟩
    rw [mem_coprimeTriangle_iff_of_pos hqk_pos] at hmem
    rcases hmem with ⟨⟨hp', hpq', hsum⟩, hcop⟩
    have hunit := cylinderMobiusRat_mem_unit ha hp' hpq'
    have hden : (cylinderMobiusRat a k p' q').den ≤ Q := by
      rw [cylinderMobiusRat_den ha (hp'.trans hpq') hcop]; exact hsum
    exact ⟨mem_fareyFinset.mpr ⟨⟨hunit.1.le, hunit.2.le⟩, hden⟩,
      cylinderMobiusRat_mem_openCylinder ha hp' hpq'⟩

/-- Empirical Farey count inside the open continued-fraction cylinder `openCylinder a k`. -/
noncomputable def fareyCylinderCard (Q : ℕ) (a : ℕ → ℕ) (k : ℕ) : ℕ := by
  classical
  exact ((fareyFinset Q).filter fun (r : ℚ) ↦ (r : ℝ) ∈ GenContFract.openCylinder a k).card

/-- Definitional unfolding of `Rat.fareyCylinderCard`. -/
lemma fareyCylinderCard_def (Q : ℕ) (a : ℕ → ℕ) (k : ℕ) :
    fareyCylinderCard Q a k = (by classical exact ((fareyFinset Q).filter
      fun (r : ℚ) ↦ (r : ℝ) ∈ GenContFract.openCylinder a k).card) := rfl

/-- Exact bijection identifying `Rat.fareyCylinderCard Q a k` with
`#(coprimeTriangle q_k q_{k-1} Q)`. -/
theorem fareyCylinderCard_eq_card_coprimeTriangle {Q : ℕ} {a : ℕ → ℕ} {k : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j) :
    fareyCylinderCard Q a k =
      (coprimeTriangle (GenContFract.cfDenSeq a k) (GenContFract.cfDenPrev a k) Q).card := by
  classical
  rw [fareyCylinderCard_def]
  refine (Finset.card_bij (fun (p : ℕ × ℕ) _ ↦ cylinderMobiusRat a k p.1 p.2)
    (fun p hp ↦ Finset.mem_filter.mpr ((mem_fareyFinset_inter_openCylinder_iff ha).mpr
      ⟨p, ⟨hp, rfl⟩, fun q ⟨hq, heq⟩ ↦
        injOn_cylinderMobiusRat_coprimeTriangle ha hq hp heq.symm⟩))
    (fun p₁ hp₁ p₂ hp₂ heq ↦ injOn_cylinderMobiusRat_coprimeTriangle ha hp₁ hp₂ heq)
    (fun r hr ↦ by
      obtain ⟨pq, ⟨hpq, hreq⟩, -⟩ :=
        (mem_fareyFinset_inter_openCylinder_iff ha).mp (Finset.mem_filter.mp hr)
      exact ⟨pq, hpq, hreq.symm⟩)).symm

end CylinderParam

/-! ### Coprime Linear Triangle Asymptotic via Möbius Inversion -/

section TriangleAsymptotic

private lemma sum_latticeTriangle_eq_sum_coprimeTriangle (A B Q : ℕ) (hA : 1 ≤ A) :
    (latticeTriangle A B Q).card =
      ∑ d ∈ Finset.Icc 1 (Q / A), (coprimeTriangle A B (Q / d)).card := by
  have hinj : ∀ d : ℕ, 1 ≤ d → Function.Injective (fun p : ℕ × ℕ ↦ (d * p.1, d * p.2)) := by
    rintro d hd ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hd (Prod.mk.inj h).1)
      (Nat.eq_of_mul_eq_mul_left hd (Prod.mk.inj h).2)
  have hbij : latticeTriangle A B Q = (Finset.Icc 1 (Q / A)).biUnion fun d ↦
      (coprimeTriangle A B (Q / d)).image (fun p ↦ (d * p.1, d * p.2)) := by
    ext ⟨x, y⟩
    simp only [mem_latticeTriangle_iff_of_pos hA, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_image, mem_coprimeTriangle_iff_of_pos hA]
    constructor
    · rintro ⟨hx, hxy, hsum⟩
      set d := Nat.gcd x y; have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left y hx
      have hdx : d ∣ x := Nat.gcd_dvd_left x y; have hdy : d ∣ y := Nat.gcd_dvd_right x y
      have hdA : d * A ≤ Q :=
        (Nat.mul_le_mul_right A (Nat.le_of_dvd (hx.trans hxy) hdy)).trans (by omega)
      have hmul_le : d * ((y / d) * A + (x / d) * B) ≤ Q := by
        calc d * ((y / d) * A + (x / d) * B) = (d * (y / d)) * A + (d * (x / d)) * B := by ring
          _ = y * A + x * B := by rw [Nat.mul_div_cancel' hdy, Nat.mul_div_cancel' hdx]
          _ ≤ Q := hsum
      have hx'_lt : x / d < y / d := by
        rw [← Nat.mul_lt_mul_left hd_pos, Nat.mul_div_cancel' hdx, Nat.mul_div_cancel' hdy]
        exact hxy
      exact ⟨d, ⟨hd_pos, (Nat.le_div_iff_mul_le hA).mpr hdA⟩, (x / d, y / d),
        ⟨⟨⟨Nat.div_pos (Nat.le_of_dvd hx hdx) hd_pos, hx'_lt,
          (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact hmul_le)⟩,
          Nat.coprime_div_gcd_div_gcd hd_pos⟩,
          Prod.ext (Nat.mul_div_cancel' hdx) (Nat.mul_div_cancel' hdy)⟩⟩
    · rintro ⟨d, ⟨hd1, _⟩, ⟨x', y'⟩, ⟨⟨⟨hx', hxy', hsum'⟩, _⟩, hmk⟩⟩
      rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
      have h1 := (Nat.le_div_iff_mul_le hd1).mp hsum'
      exact ⟨Nat.mul_pos hd1 hx', Nat.mul_lt_mul_of_pos_left hxy' hd1,
        by calc (d * y') * A + (d * x') * B = (y' * A + x' * B) * d := by ring
          _ ≤ Q := h1⟩
  rw [hbij, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun d hd ↦
      Finset.card_image_of_injective _ (hinj d (Finset.mem_Icc.mp hd).1)
  · intro d₁ _ d₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; rintro ⟨x, y⟩ h₁ h₂
    simp only [Finset.mem_image, mem_coprimeTriangle_iff_of_pos hA] at h₁ h₂
    rcases h₁ with ⟨⟨x₁, y₁⟩, ⟨_, hc₁⟩, hmk₁⟩; rcases h₂ with ⟨⟨x₂, y₂⟩, ⟨_, hc₂⟩, hmk₂⟩
    have hg₁ : Nat.gcd x y = d₁ := by
      have h := Prod.mk.inj hmk₁.symm; rw [h.1, h.2, Nat.gcd_mul_left, hc₁.gcd_eq_one, mul_one]
    have hg₂ : Nat.gcd x y = d₂ := by
      have h := Prod.mk.inj hmk₂.symm; rw [h.1, h.2, Nat.gcd_mul_left, hc₂.gcd_eq_one, mul_one]
    exact hne (hg₁.symm.trans hg₂)

private lemma card_coprimeTriangle_eq_sum_moebius (A B Q : ℕ) (hA : 1 ≤ A) :
    ((coprimeTriangle A B Q).card : ℤ) =
      ∑ d ∈ Finset.Icc 1 (Q / A),
        ArithmeticFunction.moebius d * ((latticeTriangle A B (Q / d)).card : ℤ) := by
  let F : ℕ → ℤ := fun n ↦ ((coprimeTriangle A B n).card : ℤ)
  let G : ℕ → ℤ := fun n ↦ ((latticeTriangle A B n).card : ℤ)
  have hG : ∀ n : ℕ, 1 ≤ n → G n = ∑ d ∈ Finset.Icc 1 n, F (n / d) := by
    intro n _; have hsumZ : G n = ∑ d ∈ Finset.Icc 1 (n / A), F (n / d) := by
      simpa [G, F] using congrArg (Nat.cast : ℕ → ℤ)
        (sum_latticeTriangle_eq_sum_coprimeTriangle A B n hA)
    rw [hsumZ]
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.div_le_self n A))
      fun d hd hnot ↦ ?_
    have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_gt : n / A < d := by
      simp only [Finset.mem_Icc, not_and, not_le] at hd hnot; exact hnot hd.1
    have hlt : n / d < A := by
      by_contra! hle
      have h1 : A * d ≤ n := (Nat.le_div_iff_mul_le hd_pos).mp hle
      have h2 : d ≤ n / A := (Nat.le_div_iff_mul_le hA).mpr (by rw [mul_comm]; exact h1)
      omega
    have hempty : coprimeTriangle A B (n / d) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro ⟨x, y⟩ hp
      rw [mem_coprimeTriangle_iff_of_pos hA] at hp
      have := Nat.mul_le_mul_right A (hp.1.1.trans hp.1.2.1); dsimp only at *; omega
    simp [F, hempty]
  rcases eq_or_ne Q 0 with rfl | hQ0
  · simp
  · have hinv : ((coprimeTriangle A B Q).card : ℤ) =
        ∑ d ∈ Finset.Icc 1 Q,
          ArithmeticFunction.moebius d * ((latticeTriangle A B (Q / d)).card : ℤ) := by
      simpa [F, G, zsmul_eq_mul] using
        ArithmeticFunction.eq_sum_Icc_moebius_smul_div hG (Nat.one_le_iff_ne_zero.mpr hQ0)
    rw [hinv]; symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.div_le_self Q A))
      fun d hd hnot ↦ ?_
    have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_gt : Q / A < d := by
      simp only [Finset.mem_Icc, not_and, not_le] at hd hnot; exact hnot hd.1
    have hlt : Q / d < A := by
      by_contra! hle
      have h1 : A * d ≤ Q := (Nat.le_div_iff_mul_le hd_pos).mp hle
      have h2 : d ≤ Q / A := (Nat.le_div_iff_mul_le hA).mpr (by rw [mul_comm]; exact h1)
      omega
    have hempty : latticeTriangle A B (Q / d) = ∅ := latticeTriangle_eq_empty_of_lt hA (by omega)
    simp [hempty]

private lemma card_latticeTriangle_eq_sum (A B Q : ℕ) (hA : 1 ≤ A) :
    (latticeTriangle A B Q).card = ∑ x ∈ Finset.Icc 1 (Q / (A + B)), ((Q - x * B) / A - x) := by
  have hbij : latticeTriangle A B Q = (Finset.Icc 1 (Q / (A + B))).biUnion fun x ↦
      (Finset.Icc (x + 1) ((Q - x * B) / A)).image fun y ↦ (x, y) := by
    ext ⟨x, y⟩
    simp only [mem_latticeTriangle_iff_of_pos hA, Finset.mem_biUnion,
      Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨hx, hxy, hsum⟩
      have hxAB : x * (A + B) ≤ Q := by
        have := Nat.add_le_add_right (Nat.mul_le_mul_right A hxy.le) (x * B); linarith
      exact ⟨x, ⟨hx, (Nat.le_div_iff_mul_le (by omega)).mpr hxAB⟩,
        y, ⟨by omega, (Nat.le_div_iff_mul_le hA).mpr (by omega)⟩, rfl⟩
    · rintro ⟨x', ⟨hx1, hxQ⟩, y', ⟨hxy, hyQ⟩, hmk⟩; rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
      have hyA : y' * A ≤ Q - x' * B := (Nat.le_div_iff_mul_le hA).mp hyQ
      have hxB_le_Q : x' * B ≤ Q := by
        have := (Nat.le_div_iff_mul_le (by omega : 0 < A + B)).mp hxQ; nlinarith
      exact ⟨hx1, by omega, by omega⟩
  rw [hbij, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Nat.card_Icc]; omega
  · intro x₁ _ x₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; rintro ⟨x, y⟩ h₁ h₂
    simp only [Finset.mem_image] at h₁ h₂
    rcases h₁ with ⟨y₁, _, hmk₁⟩; rcases h₂ with ⟨y₂, _, hmk₂⟩
    exact hne ((Prod.mk.inj hmk₁).1.trans (Prod.mk.inj hmk₂).1.symm)

private lemma abs_card_latticeTriangle_sub_le {A B Q : ℕ} (hA : 1 ≤ A) (hBA : B ≤ A) :
    |((latticeTriangle A B Q).card : ℝ) - (Q : ℝ) ^ 2 / (2 * (A : ℝ) * ((A : ℝ) + (B : ℝ)))| ≤
      (3 / 2 : ℝ) * ((Q : ℝ) / (A : ℝ)) + 1 / 4 := by
  have hApos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA
  have hABpos : (0 : ℝ) < (A : ℝ) + (B : ℝ) := by positivity
  set X₀ : ℕ := Q / (A + B)
  have hsum_cast : ((latticeTriangle A B Q).card : ℝ) =
      ∑ x ∈ Finset.Icc 1 X₀, ((((Q - x * B) / A : ℕ) : ℝ) - (x : ℝ)) := by
    have hc : ((latticeTriangle A B Q).card : ℝ) =
        ∑ x ∈ Finset.Icc 1 X₀, (((Q - x * B) / A - x : ℕ) : ℝ) := by
      exact_mod_cast card_latticeTriangle_eq_sum A B Q hA
    rw [hc]; refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxAB := (Nat.le_div_iff_mul_le (by omega : 0 < A + B)).mp (Finset.mem_Icc.mp hx).2
    have hmul : x * A ≤ Q - x * B := by
      have : x * A + x * B ≤ Q := by linarith
      omega
    exact Nat.cast_sub ((Nat.le_div_iff_mul_le hA).mpr hmul)
  set S_cont : ℝ := ∑ x ∈ Finset.Icc 1 X₀, (((Q : ℝ) - (x : ℝ) * (B : ℝ)) / (A : ℝ) - (x : ℝ))
  have hfloor_err : |((latticeTriangle A B Q).card : ℝ) - S_cont| ≤ (X₀ : ℝ) := by
    rw [hsum_cast, show S_cont =
        ∑ x ∈ Finset.Icc 1 X₀, (((Q : ℝ) - (x : ℝ) * (B : ℝ)) / (A : ℝ) - (x : ℝ)) from rfl,
      ← Finset.sum_sub_distrib]
    have hsum_le : ∑ x ∈ Finset.Icc 1 X₀,
          |((((Q - x * B) / A : ℕ) : ℝ) - (x : ℝ)) -
            (((Q : ℝ) - (x : ℝ) * (B : ℝ)) / (A : ℝ) - (x : ℝ))| ≤
        ∑ _x ∈ Finset.Icc 1 X₀, (1 : ℝ) := by
      refine Finset.sum_le_sum fun x hx ↦ ?_
      have hxAB := (Nat.le_div_iff_mul_le (by omega : 0 < A + B)).mp (Finset.mem_Icc.mp hx).2
      rw [show ((((Q - x * B) / A : ℕ) : ℝ) - (x : ℝ)) -
            (((Q : ℝ) - (x : ℝ) * (B : ℝ)) / (A : ℝ) - (x : ℝ)) =
          (((Q - x * B) / A : ℕ) : ℝ) - ((Q - x * B : ℕ) : ℝ) / (A : ℝ) by
        rw [Nat.cast_sub (by nlinarith), Nat.cast_mul]; ring, abs_sub_comm]
      have hfl : (((Q - x * B) / A : ℕ) : ℝ) ≤ ((Q - x * B : ℕ) : ℝ) / (A : ℝ) := by
        rw [le_div_iff₀ hApos]; exact_mod_cast Nat.div_mul_le_self (Q - x * B) A
      have hlt : ((Q - x * B : ℕ) : ℝ) / (A : ℝ) < (((Q - x * B) / A : ℕ) : ℝ) + 1 := by
        rw [div_lt_iff₀ hApos]
        exact_mod_cast (by have := Nat.lt_div_mul_add hA (a := Q - x * B); linarith)
      rw [abs_of_nonneg (sub_nonneg.mpr hfl)]; linarith
    exact (Finset.abs_sum_le_sum_abs _ _).trans (hsum_le.trans (by simp))
  have hX₀_le : (X₀ : ℝ) ≤ (Q : ℝ) / (A : ℝ) :=
    ((le_div_iff₀ hABpos).mpr (by exact_mod_cast Nat.div_mul_le_self Q (A + B))).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg Q) hApos (by linarith))
  have hS_cont_eq : S_cont = (X₀ : ℝ) * (Q : ℝ) / (A : ℝ) -
      ((A : ℝ) + (B : ℝ)) * (X₀ : ℝ) * ((X₀ : ℝ) + 1) / (2 * (A : ℝ)) := by
    have hsum_id : ∑ x ∈ Finset.Icc 1 X₀, (x : ℝ) = (X₀ : ℝ) * ((X₀ : ℝ) + 1) / 2 := by
      have hIcc : ∑ x ∈ Finset.Icc 1 X₀, x = ∑ x ∈ Finset.range (X₀ + 1), x := by
        rw [Nat.range_succ_eq_Icc_zero,
          ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le X₀), Finset.sum_insert (by simp)]
        simp
      have hn2 : (∑ x ∈ Finset.Icc 1 X₀, x) * 2 = X₀ * (X₀ + 1) := by
        rw [hIcc, Finset.sum_range_id_mul_two]; simp [mul_comm]
      have hR : ((∑ x ∈ Finset.Icc 1 X₀, x) * 2 : ℝ) = ((X₀ * (X₀ + 1) : ℕ) : ℝ) := by
        exact_mod_cast hn2
      linarith [show (∑ x ∈ Finset.Icc 1 X₀, (x : ℝ)) * 2 = (X₀ : ℝ) * ((X₀ : ℝ) + 1) by
        simpa [Nat.cast_sum] using hR]
    have hd : S_cont = ∑ x ∈ Finset.Icc 1 X₀,
        ((Q : ℝ) / (A : ℝ) - (((A : ℝ) + (B : ℝ)) / (A : ℝ)) * (x : ℝ)) :=
      Finset.sum_congr rfl fun x _ ↦ by field_simp [hApos.ne']; ring
    rw [hd, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul, ← Finset.mul_sum, hsum_id]
    field_simp [hApos.ne']
  set t : ℝ := (Q : ℝ) / ((A : ℝ) + (B : ℝ)) - (X₀ : ℝ)
  have ht0 : 0 ≤ t := by
    dsimp [t]; rw [sub_nonneg, le_div_iff₀ hABpos]; exact_mod_cast Nat.div_mul_le_self Q (A + B)
  have ht1 : t < 1 := by
    dsimp [t]; rw [sub_lt_iff_lt_add, div_lt_iff₀ hABpos]
    exact_mod_cast (by
      have := Nat.lt_div_mul_add (by omega : 0 < A + B) (a := Q)
      change Q < X₀ * (A + B) + (A + B) at this; linarith)
  have hS_diff : S_cont - (Q : ℝ) ^ 2 / (2 * (A : ℝ) * ((A : ℝ) + (B : ℝ))) =
      -((Q : ℝ) / (2 * (A : ℝ))) + ((A : ℝ) + (B : ℝ)) / (2 * (A : ℝ)) * (t * (1 - t)) := by
    rw [hS_cont_eq, show (X₀ : ℝ) = (Q : ℝ) / ((A : ℝ) + (B : ℝ)) - t by simp [t]]
    field_simp [hApos.ne', hABpos.ne']; ring
  have hS_abs : |S_cont - (Q : ℝ) ^ 2 / (2 * (A : ℝ) * ((A : ℝ) + (B : ℝ)))| ≤
      (Q : ℝ) / (2 * (A : ℝ)) + 1 / 4 := by
    have hc : ((A : ℝ) + (B : ℝ)) / (2 * (A : ℝ)) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [Nat.cast_le (α := ℝ).mpr hBA])
    have ht_le : t * (1 - t) ≤ 1 / 4 := by linarith [sq_nonneg (t - 1 / 2)]
    have htn : 0 ≤ ((A : ℝ) + (B : ℝ)) / (2 * (A : ℝ)) * (t * (1 - t)) :=
      mul_nonneg (by positivity) (mul_nonneg ht0 (by linarith))
    have htl : ((A : ℝ) + (B : ℝ)) / (2 * (A : ℝ)) * (t * (1 - t)) ≤ 1 / 4 :=
      (mul_le_mul hc ht_le (mul_nonneg ht0 (by linarith)) zero_le_one).trans_eq (one_mul _)
    rw [hS_diff, abs_le]
    exact ⟨by linarith [show 0 ≤ (Q : ℝ) / (2 * (A : ℝ)) by positivity],
      by linarith [show 0 ≤ (Q : ℝ) / (2 * (A : ℝ)) by positivity]⟩
  calc |((latticeTriangle A B Q).card : ℝ) -
        (Q : ℝ) ^ 2 / (2 * (A : ℝ) * ((A : ℝ) + (B : ℝ)))|
      ≤ |((latticeTriangle A B Q).card : ℝ) - S_cont| +
          |S_cont - (Q : ℝ) ^ 2 / (2 * (A : ℝ) * ((A : ℝ) + (B : ℝ)))| := abs_sub_le _ _ _
    _ ≤ (X₀ : ℝ) + ((Q : ℝ) / (2 * (A : ℝ)) + 1 / 4) := add_le_add hfloor_err hS_abs
    _ ≤ (Q : ℝ) / (A : ℝ) + ((Q : ℝ) / (2 * (A : ℝ)) + 1 / 4) := by linarith
    _ = (3 / 2 : ℝ) * ((Q : ℝ) / (A : ℝ)) + 1 / 4 := by ring

/-- **Coprime linear triangle asymptotic**:
`|#(coprimeTriangle A B Q) - (3 / π²) * Q² / (A * (A + B))| ≤
  5 * (Q / A) * (log (Q / A + 2) + 1)`. -/
theorem abs_card_coprimeTriangle_sub_le {A B Q : ℕ} (hA : 1 ≤ A) (hBA : B ≤ A) :
    |((coprimeTriangle A B Q).card : ℝ) -
        3 / Real.pi ^ 2 * (Q : ℝ) ^ 2 / ((A : ℝ) * ((A : ℝ) + (B : ℝ)))| ≤
      5 * ((Q : ℝ) / (A : ℝ)) * (Real.log ((Q : ℝ) / (A : ℝ) + 2) + 1) := by
  have hApos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA
  have hABpos : (0 : ℝ) < (A : ℝ) + (B : ℝ) := by positivity
  have hlog_ge_one : 1 ≤ Real.log ((Q : ℝ) / (A : ℝ) + 2) + 1 := by
    have h2 : (1 : ℝ) ≤ (Q : ℝ) / (A : ℝ) + 2 := by
      linarith [show (0 : ℝ) ≤ (Q : ℝ) / (A : ℝ) by positivity]
    linarith [Real.log_nonneg h2]
  rcases Nat.lt_or_ge Q A with hQA | hAQ
  · have hempty : coprimeTriangle A B Q = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro ⟨x, y⟩ hp
      rw [mem_coprimeTriangle_iff_of_pos hA] at hp
      have := Nat.mul_le_mul_right A (by omega : 2 ≤ y); dsimp only at hp; omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    have h3pi : 3 / Real.pi ^ 2 ≤ 1 := by
      refine (div_le_one (by positivity)).mpr ?_
      linarith [show (9 : ℝ) < Real.pi ^ 2 by nlinarith [Real.pi_gt_three]]
    have hQAB_le : (Q : ℝ) / ((A : ℝ) + (B : ℝ)) ≤ 1 :=
      (div_le_one hABpos).mpr (by exact_mod_cast (show Q ≤ A + B by omega))
    have hmain_le : 3 / Real.pi ^ 2 * (Q : ℝ) ^ 2 / ((A : ℝ) * ((A : ℝ) + (B : ℝ))) ≤
        (Q : ℝ) / (A : ℝ) := by
      rw [show 3 / Real.pi ^ 2 * (Q : ℝ) ^ 2 / ((A : ℝ) * ((A : ℝ) + (B : ℝ))) =
          (3 / Real.pi ^ 2) * ((Q : ℝ) / (A : ℝ)) * ((Q : ℝ) / ((A : ℝ) + (B : ℝ))) by
        field_simp [hApos.ne', hABpos.ne']]
      calc (3 / Real.pi ^ 2) * ((Q : ℝ) / (A : ℝ)) * ((Q : ℝ) / ((A : ℝ) + (B : ℝ)))
          ≤ (1 * ((Q : ℝ) / (A : ℝ))) * 1 := mul_le_mul
              (mul_le_mul_of_nonneg_right h3pi (by positivity)) hQAB_le (by positivity)
              (by positivity)
        _ = (Q : ℝ) / (A : ℝ) := by ring
    calc 3 / Real.pi ^ 2 * (Q : ℝ) ^ 2 / ((A : ℝ) * ((A : ℝ) + (B : ℝ)))
        ≤ (Q : ℝ) / (A : ℝ) := hmain_le
      _ ≤ 5 * ((Q : ℝ) / (A : ℝ)) * 1 := by
            nlinarith [show (0 : ℝ) ≤ (Q : ℝ) / (A : ℝ) by positivity]
      _ ≤ 5 * ((Q : ℝ) / (A : ℝ)) * (Real.log ((Q : ℝ) / (A : ℝ) + 2) + 1) := by gcongr
  · set M : ℕ := Q / A; have hM1 : 1 ≤ M := Nat.div_pos hAQ hA
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
    have hcard_mob : ((coprimeTriangle A B Q).card : ℝ) =
        ∑ d ∈ Finset.Icc 1 M,
          (ArithmeticFunction.moebius d : ℝ) * ((latticeTriangle A B (Q / d)).card : ℝ) := by
      exact_mod_cast card_coprimeTriangle_eq_sum_moebius A B Q hA
    set Smu : ℝ := ∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2
    have hSmu_eq : Smu * ((Q : ℝ) ^ 2 / (2 * (A : ℝ) * ((A : ℝ) + (B : ℝ)))) =
        ∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) *
          (((Q : ℝ) / (d : ℝ)) ^ 2 / (2 * (A : ℝ) * ((A : ℝ) + (B : ℝ)))) := by
      rw [show Smu =
          ∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 from rfl,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun d _ ↦ by ring
    set E₁ : ℝ := ∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) *
        (((latticeTriangle A B (Q / d)).card : ℝ) -
          ((Q / d : ℕ) : ℝ) ^ 2 / (2 * (A : ℝ) * ((A : ℝ) + (B : ℝ))))
    set E₂ : ℝ := ∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) *
        ((((Q / d : ℕ) : ℝ) ^ 2 - ((Q : ℝ) / (d : ℝ)) ^ 2) /
          (2 * (A : ℝ) * ((A : ℝ) + (B : ℝ))))
    set E₃ : ℝ := (Smu - 6 / Real.pi ^ 2) * ((Q : ℝ) ^ 2 / (2 * (A : ℝ) * ((A : ℝ) + (B : ℝ))))
    have hsplit : ((coprimeTriangle A B Q).card : ℝ) -
        3 / Real.pi ^ 2 * (Q : ℝ) ^ 2 / ((A : ℝ) * ((A : ℝ) + (B : ℝ))) = E₁ + E₂ + E₃ := by
      have hm : 3 / Real.pi ^ 2 * (Q : ℝ) ^ 2 / ((A : ℝ) * ((A : ℝ) + (B : ℝ))) =
          (6 / Real.pi ^ 2) * ((Q : ℝ) ^ 2 / (2 * (A : ℝ) * ((A : ℝ) + (B : ℝ)))) := by
        field_simp [hApos.ne', hABpos.ne']; ring
      rw [hcard_mob, hm]; dsimp only [E₁, E₂, E₃]; rw [sub_mul, hSmu_eq]
      have hs : ∑ d ∈ Finset.Icc 1 M,
            (ArithmeticFunction.moebius d : ℝ) * ((latticeTriangle A B (Q / d)).card : ℝ) =
          (∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) *
              (((latticeTriangle A B (Q / d)).card : ℝ) -
                ((Q / d : ℕ) : ℝ) ^ 2 / (2 * (A : ℝ) * ((A : ℝ) + (B : ℝ))))) +
            (∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) *
              ((((Q / d : ℕ) : ℝ) ^ 2 - ((Q : ℝ) / (d : ℝ)) ^ 2) /
                (2 * (A : ℝ) * ((A : ℝ) + (B : ℝ))))) +
            (∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) *
              (((Q : ℝ) / (d : ℝ)) ^ 2 / (2 * (A : ℝ) * ((A : ℝ) + (B : ℝ))))) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun d _ ↦ by ring
      rw [hs]; ring
    have hM_le : (M : ℝ) ≤ (Q : ℝ) / (A : ℝ) := by
      rw [le_div_iff₀ hApos]; exact_mod_cast Nat.div_mul_le_self Q A
    have hharm : (harmonic M : ℝ) ≤ Real.log ((Q : ℝ) / (A : ℝ) + 2) + 1 := by
      linarith [harmonic_le_one_add_log M,
        Real.log_le_log hMpos (by linarith : (M : ℝ) ≤ (Q : ℝ) / (A : ℝ) + 2)]
    have hH_eq : (harmonic M : ℝ) = ∑ d ∈ Finset.Icc 1 M, 1 / (d : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
    have hE₁ : |E₁| ≤ 2 * ((Q : ℝ) / (A : ℝ)) * (Real.log ((Q : ℝ) / (A : ℝ) + 2) + 1) := by
      have ht1 : |E₁| ≤
          ∑ d ∈ Finset.Icc 1 M, ((3 / 2 : ℝ) * (((Q : ℝ) / (A : ℝ)) / (d : ℝ)) + 1 / 4) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
        have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
        have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
        have hQd : ((Q / d : ℕ) : ℝ) ≤ (Q : ℝ) / (d : ℝ) := by
          rw [le_div_iff₀ hdpos]; exact_mod_cast Nat.div_mul_le_self Q d
        have hdv : ((Q / d : ℕ) : ℝ) / (A : ℝ) ≤ ((Q : ℝ) / (A : ℝ)) / (d : ℝ) := by
          rw [div_div]
          calc ((Q / d : ℕ) : ℝ) / (A : ℝ) ≤ ((Q : ℝ) / (d : ℝ)) / (A : ℝ) :=
                div_le_div_of_nonneg_right hQd hApos.le
            _ = (Q : ℝ) / ((A : ℝ) * (d : ℝ)) := by rw [div_div, mul_comm (d : ℝ) (A : ℝ)]
        have hlat := abs_card_latticeTriangle_sub_le (Q := Q / d) hA hBA
        rw [abs_mul]
        calc |(ArithmeticFunction.moebius d : ℝ)| *
              |((latticeTriangle A B (Q / d)).card : ℝ) -
                ((Q / d : ℕ) : ℝ) ^ 2 / (2 * (A : ℝ) * ((A : ℝ) + (B : ℝ)))|
            ≤ 1 * ((3 / 2 : ℝ) * (((Q / d : ℕ) : ℝ) / (A : ℝ)) + 1 / 4) :=
              mul_le_mul hmu hlat (abs_nonneg _) zero_le_one
          _ ≤ (3 / 2 : ℝ) * (((Q : ℝ) / (A : ℝ)) / (d : ℝ)) + 1 / 4 := by linarith
      calc |E₁| ≤
            ∑ d ∈ Finset.Icc 1 M, ((3 / 2 : ℝ) * (((Q : ℝ) / (A : ℝ)) / (d : ℝ)) + 1 / 4) := ht1
        _ = (3 / 2 : ℝ) * ((Q : ℝ) / (A : ℝ)) * (harmonic M : ℝ) + (1 / 4 : ℝ) * (M : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
            Nat.add_sub_cancel, nsmul_eq_mul, hH_eq, Finset.mul_sum]
          congr 1; · exact Finset.sum_congr rfl fun d _ ↦ by ring
          · ring
        _ ≤ 2 * ((Q : ℝ) / (A : ℝ)) * (Real.log ((Q : ℝ) / (A : ℝ) + 2) + 1) := by
          have h1 : (3 / 2 : ℝ) * ((Q : ℝ) / (A : ℝ)) * (harmonic M : ℝ) ≤
              (3 / 2 : ℝ) * ((Q : ℝ) / (A : ℝ)) * (Real.log ((Q : ℝ) / (A : ℝ) + 2) + 1) := by
            gcongr
          have h2 : (1 / 4 : ℝ) * (M : ℝ) ≤
              (1 / 4 : ℝ) * ((Q : ℝ) / (A : ℝ)) * (Real.log ((Q : ℝ) / (A : ℝ) + 2) + 1) := by
            calc (1 / 4 : ℝ) * (M : ℝ) ≤ (1 / 4 : ℝ) * ((Q : ℝ) / (A : ℝ)) := by linarith
              _ ≤ _ := by nlinarith [show (0 : ℝ) ≤ (Q : ℝ) / (A : ℝ) by positivity]
          have h0 : 0 ≤ ((Q : ℝ) / (A : ℝ)) * (Real.log ((Q : ℝ) / (A : ℝ) + 2) + 1) := by
            positivity
          nlinarith
    have hE₂ : |E₂| ≤ ((Q : ℝ) / (A : ℝ)) * (Real.log ((Q : ℝ) / (A : ℝ) + 2) + 1) := by
      have ht2 : |E₂| ≤ ∑ d ∈ Finset.Icc 1 M, ((Q : ℝ) / (A : ℝ)) * (1 / (d : ℝ)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
        have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
        have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
        have hQd : ((Q / d : ℕ) : ℝ) ≤ (Q : ℝ) / (d : ℝ) := by
          rw [le_div_iff₀ hdpos]; exact_mod_cast Nat.div_mul_le_self Q d
        have hQd_lt : (Q : ℝ) / (d : ℝ) < ((Q / d : ℕ) : ℝ) + 1 := by
          rw [div_lt_iff₀ hdpos]
          exact_mod_cast (by
            have := Nat.lt_div_mul_add (Finset.mem_Icc.mp hd).1 (a := Q); linarith)
        have hsq : |((Q / d : ℕ) : ℝ) ^ 2 - ((Q : ℝ) / (d : ℝ)) ^ 2| ≤
            2 * ((Q : ℝ) / (d : ℝ)) := by
          have hle : ((Q / d : ℕ) : ℝ) ^ 2 ≤ ((Q : ℝ) / (d : ℝ)) ^ 2 := by
            nlinarith [Nat.cast_nonneg (α := ℝ) (Q / d)]
          rw [abs_of_nonpos (sub_nonpos.mpr hle),
            show -(((Q / d : ℕ) : ℝ) ^ 2 - ((Q : ℝ) / (d : ℝ)) ^ 2) =
              ((Q : ℝ) / (d : ℝ) - ((Q / d : ℕ) : ℝ)) *
                ((Q : ℝ) / (d : ℝ) + ((Q / d : ℕ) : ℝ)) by ring]
          nlinarith [div_nonneg (Nat.cast_nonneg Q) hdpos.le]
        have hdb : |(((Q / d : ℕ) : ℝ) ^ 2 - ((Q : ℝ) / (d : ℝ)) ^ 2) /
              (2 * (A : ℝ) * ((A : ℝ) + (B : ℝ)))| ≤ ((Q : ℝ) / (A : ℝ)) * (1 / (d : ℝ)) := by
          rw [abs_div, abs_of_pos (by positivity : 0 < 2 * (A : ℝ) * ((A : ℝ) + (B : ℝ)))]
          calc |((Q / d : ℕ) : ℝ) ^ 2 - ((Q : ℝ) / (d : ℝ)) ^ 2| /
                (2 * (A : ℝ) * ((A : ℝ) + (B : ℝ)))
              ≤ (2 * ((Q : ℝ) / (d : ℝ))) / (2 * (A : ℝ) ^ 2) :=
                div_le_div₀ (by positivity) hsq (by positivity) (by nlinarith)
            _ = ((Q : ℝ) / (A : ℝ)) * (1 / (d : ℝ)) * (1 / (A : ℝ)) := by
                field_simp [hApos.ne', hdpos.ne']
            _ ≤ ((Q : ℝ) / (A : ℝ)) * (1 / (d : ℝ)) * 1 := by
                have : 1 / (A : ℝ) ≤ 1 := (div_le_one hApos).mpr (Nat.one_le_cast.mpr hA); gcongr
            _ = ((Q : ℝ) / (A : ℝ)) * (1 / (d : ℝ)) := mul_one _
        rw [abs_mul]; exact (mul_le_mul hmu hdb (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      calc |E₂| ≤ ∑ d ∈ Finset.Icc 1 M, ((Q : ℝ) / (A : ℝ)) * (1 / (d : ℝ)) := ht2
        _ = ((Q : ℝ) / (A : ℝ)) * (harmonic M : ℝ) := by rw [← Finset.mul_sum, hH_eq]
        _ ≤ ((Q : ℝ) / (A : ℝ)) * (Real.log ((Q : ℝ) / (A : ℝ) + 2) + 1) := by gcongr
    have hE₃ : |E₃| ≤ ((Q : ℝ) / (A : ℝ)) * (Real.log ((Q : ℝ) / (A : ℝ) + 2) + 1) := by
      have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (hA.trans hAQ)
      have h2M : (Q : ℝ) / (A : ℝ) < 2 * (M : ℝ) := by
        have hlt : (Q : ℝ) / (A : ℝ) < (M : ℝ) + 1 := by
          rw [div_lt_iff₀ hApos]
          exact_mod_cast (by
            have := Nat.lt_div_mul_add hA (a := Q); change Q < M * A + A at this; linarith)
        linarith [Nat.one_le_cast (α := ℝ).mpr hM1]
      have hinvM : 1 / (M : ℝ) ≤ 2 * (A : ℝ) / (Q : ℝ) := by
        rw [div_le_div_iff₀ hMpos hQpos]; linarith [(div_lt_iff₀ hApos).mp h2M]
      have hbox_nn : 0 ≤ (Q : ℝ) ^ 2 / (2 * (A : ℝ) * ((A : ℝ) + (B : ℝ))) := by positivity
      have hbox_le : (Q : ℝ) ^ 2 / (2 * (A : ℝ) * ((A : ℝ) + (B : ℝ))) ≤
          (Q : ℝ) ^ 2 / (2 * (A : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
      dsimp only [E₃]; rw [abs_mul, abs_of_nonneg hbox_nn]
      calc |Smu - 6 / Real.pi ^ 2| * ((Q : ℝ) ^ 2 / (2 * (A : ℝ) * ((A : ℝ) + (B : ℝ))))
          ≤ (1 / (M : ℝ)) * ((Q : ℝ) ^ 2 / (2 * (A : ℝ) ^ 2)) :=
            mul_le_mul (ArithmeticFunction.abs_sum_Icc_moebius_div_sq_sub_le hM1)
              hbox_le hbox_nn (by positivity)
        _ ≤ (2 * (A : ℝ) / (Q : ℝ)) * ((Q : ℝ) ^ 2 / (2 * (A : ℝ) ^ 2)) := by gcongr
        _ = (Q : ℝ) / (A : ℝ) := by field_simp [hApos.ne', hQpos.ne']
        _ ≤ ((Q : ℝ) / (A : ℝ)) * (Real.log ((Q : ℝ) / (A : ℝ) + 2) + 1) := by
            nlinarith [show (0 : ℝ) ≤ (Q : ℝ) / (A : ℝ) by positivity]
    rw [hsplit]
    calc |E₁ + E₂ + E₃| ≤ |E₁| + |E₂| + |E₃| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ 5 * ((Q : ℝ) / (A : ℝ)) * (Real.log ((Q : ℝ) / (A : ℝ) + 2) + 1) := by
          linarith [show (0 : ℝ) ≤ ((Q : ℝ) / (A : ℝ)) *
            (Real.log ((Q : ℝ) / (A : ℝ) + 2) + 1) by positivity]

end TriangleAsymptotic

/-! ### Farey Cylinder Discrepancy and Disjoint-Family Total Variation -/

section CylinderTotalVariation

/-- Exact cardinality of `Rat.fareyFinset Q` as `1 + ∑ q ∈ Icc 1 Q, φ(q)`. -/
lemma card_fareyFinset_eq_one_add_sum_totient {Q : ℕ} (hQ : 1 ≤ Q) :
    ((fareyFinset Q).card : ℝ) = 1 + ∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ) := by
  have h : (fareyFinset Q).card = 1 + ∑ q ∈ Finset.Icc 1 Q, q.totient := by
    rw [card_fareyFinset hQ, add_comm]
  exact_mod_cast h

private lemma abs_card_fareyFinset_sub_le {Q : ℕ} (hQ : 1 ≤ Q) :
    |((fareyFinset Q).card : ℝ) - 3 / Real.pi ^ 2 * (Q : ℝ) ^ 2| ≤
      3 * (Q : ℝ) * (Real.log (Q : ℝ) + 2) := by
  have hcard := card_fareyFinset_eq_one_add_sum_totient hQ
  have htot := Nat.abs_sum_totient_Ioc_sub_le hQ le_rfl zero_le_one le_rfl
  simp only [zero_mul, one_mul, Nat.floor_zero, Nat.floor_natCast, sq, sub_zero] at htot
  rw [show Finset.Ioc 0 Q = Finset.Icc 1 Q by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega] at htot
  have htot' : |∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ) - 3 / Real.pi ^ 2 * (Q : ℝ) ^ 2| ≤
      (Q : ℝ) * (2 * (Real.log (Q : ℝ) + 1) + 2) := by simpa [sq, mul_one] using htot
  have hlog0 : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hQ)
  rw [hcard, show 1 + (∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ)) - 3 / Real.pi ^ 2 * (Q : ℝ) ^ 2 =
    ((∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ)) - 3 / Real.pi ^ 2 * (Q : ℝ) ^ 2) + 1 by ring]
  calc |((∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ)) - 3 / Real.pi ^ 2 * (Q : ℝ) ^ 2) + 1|
      ≤ |∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ) - 3 / Real.pi ^ 2 * (Q : ℝ) ^ 2| + 1 :=
        (abs_add_le _ _).trans (by norm_num)
    _ ≤ (Q : ℝ) * (2 * (Real.log (Q : ℝ) + 1) + 2) + 1 := by linarith
    _ ≤ 3 * (Q : ℝ) * (Real.log (Q : ℝ) + 2) := by nlinarith [Nat.one_le_cast (α := ℝ).mpr hQ]

/-- Quadratic lower bound `Q² / 4 ≤ #(fareyFinset Q)` for `Q ≥ 1`. -/
lemma quarter_sq_le_card_fareyFinset {Q : ℕ} (hQ : 1 ≤ Q) :
    (Q : ℝ) ^ 2 / 4 ≤ ((fareyFinset Q).card : ℝ) := by
  rw [card_fareyFinset_eq_one_add_sum_totient hQ]; linarith [Nat.quarter_mul_sq_le_sum_totient Q]

/-- Quadratic upper bound `#(fareyFinset Q) ≤ 2 * Q²` for `Q ≥ 1`. -/
lemma card_fareyFinset_le_two_sq {Q : ℕ} (hQ : 1 ≤ Q) :
    ((fareyFinset Q).card : ℝ) ≤ 2 * (Q : ℝ) ^ 2 := by
  rw [card_fareyFinset_eq_one_add_sum_totient hQ]
  have h1 : (1 : ℝ) ≤ (Q : ℝ) ^ 2 := by nlinarith [Nat.one_le_cast (α := ℝ).mpr hQ]
  linarith [Nat.sum_totient_le_sq_real Q]

/-- **Single-cylinder Farey discrepancy bound**:
`|fareyCylinderCard Q a k / #(fareyFinset Q) - volume.real (openCylinder a k)| ≤
  50 * (log Q + 2) / (Q * q_k)`. -/
theorem abs_fareyCylinderCard_div_sub_volume_le {Q : ℕ} (hQ : 1 ≤ Q) {a : ℕ → ℕ} {k : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j) :
    |(fareyCylinderCard Q a k : ℝ) / ((fareyFinset Q).card : ℝ) -
        MeasureTheory.volume.real (GenContFract.openCylinder a k)| ≤
      50 * (Real.log (Q : ℝ) + 2) / ((Q : ℝ) * (GenContFract.cfDenSeq a k : ℝ)) := by
  set qk : ℕ := GenContFract.cfDenSeq a k; set qk1 : ℕ := GenContFract.cfDenPrev a k
  have hqk1 : 1 ≤ qk := GenContFract.one_le_cfDenSeq ha
  have hqk_pos : (0 : ℝ) < (qk : ℝ) := Nat.cast_pos.mpr hqk1
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hBA : qk1 ≤ qk := GenContFract.cfDenPrev_le_cfDenSeq ha
  have hvol_eq : MeasureTheory.volume.real (GenContFract.openCylinder a k) =
      1 / ((qk : ℝ) * ((qk : ℝ) + (qk1 : ℝ))) := by
    rw [MeasureTheory.measureReal_def, GenContFract.volume_openCylinder ha,
      ENNReal.toReal_ofReal (by positivity)]
  set V : ℝ := MeasureTheory.volume.real (GenContFract.openCylinder a k)
  have hV_nn : 0 ≤ V := MeasureTheory.measureReal_nonneg
  have hV_le : V ≤ 1 / (qk : ℝ) ^ 2 := by
    rw [hvol_eq]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by nlinarith [Nat.cast_nonneg (α := ℝ) qk1])
  have hlog0 : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hQ)
  have hF_lb : (Q : ℝ) ^ 2 / 4 ≤ ((fareyFinset Q).card : ℝ) := quarter_sq_le_card_fareyFinset hQ
  have hF_pos : (0 : ℝ) < ((fareyFinset Q).card : ℝ) := lt_of_lt_of_le (by positivity) hF_lb
  rw [fareyCylinderCard_eq_card_coprimeTriangle ha]
  rcases lt_or_ge Q qk with hQqk | hqkQ
  · have hempty : coprimeTriangle qk qk1 Q = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro ⟨x, y⟩ hp
      rw [mem_coprimeTriangle_iff_of_pos hqk1] at hp
      have := Nat.mul_le_mul_right qk (by omega : 2 ≤ y); dsimp only at hp; omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_nonneg hV_nn]
    have hle1 : 1 / (qk : ℝ) ^ 2 ≤ 1 / ((Q : ℝ) * (qk : ℝ)) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity)
        (by nlinarith [Nat.cast_le (α := ℝ).mpr hQqk.le])
    exact hV_le.trans (hle1.trans (div_le_div_of_nonneg_right (by linarith) (by positivity)))
  · have htri := abs_card_coprimeTriangle_sub_le (Q := Q) hqk1 hBA
    have hfarey := abs_card_fareyFinset_sub_le hQ
    have hdiff_eq : ((coprimeTriangle qk qk1 Q).card : ℝ) / ((fareyFinset Q).card : ℝ) - V =
        ((((coprimeTriangle qk qk1 Q).card : ℝ) -
            3 / Real.pi ^ 2 * (Q : ℝ) ^ 2 / ((qk : ℝ) * ((qk : ℝ) + (qk1 : ℝ)))) -
          V * (((fareyFinset Q).card : ℝ) - 3 / Real.pi ^ 2 * (Q : ℝ) ^ 2)) /
        ((fareyFinset Q).card : ℝ) := by
      rw [hvol_eq]
      field_simp [hF_pos.ne', hqk_pos.ne', (by positivity : (qk : ℝ) + (qk1 : ℝ) ≠ 0)]; ring
    have hlog_cmp : Real.log ((Q : ℝ) / (qk : ℝ) + 2) + 1 ≤ 3 / 2 * (Real.log (Q : ℝ) + 2) := by
      have h1 : (Q : ℝ) / (qk : ℝ) + 2 ≤ 3 * (Q : ℝ) := by
        linarith [div_le_self hQpos.le (Nat.one_le_cast (α := ℝ).mpr hqk1),
          Nat.one_le_cast (α := ℝ).mpr hQ]
      have hlog_le := Real.log_le_log (by positivity) h1
      have hlog3 : Real.log 3 < 2 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num), show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith [Real.exp_one_gt_d9]
      rw [Real.log_mul (by norm_num) hQpos.ne'] at hlog_le; linarith
    have hnum_bnd : |(((coprimeTriangle qk qk1 Q).card : ℝ) -
            3 / Real.pi ^ 2 * (Q : ℝ) ^ 2 / ((qk : ℝ) * ((qk : ℝ) + (qk1 : ℝ)))) -
          V * (((fareyFinset Q).card : ℝ) - 3 / Real.pi ^ 2 * (Q : ℝ) ^ 2)| ≤
        11 * ((Q : ℝ) / (qk : ℝ)) * (Real.log (Q : ℝ) + 2) := by
      have hterm1 : 5 * ((Q : ℝ) / (qk : ℝ)) * (Real.log ((Q : ℝ) / (qk : ℝ) + 2) + 1) ≤
          (15 / 2 : ℝ) * ((Q : ℝ) / (qk : ℝ)) * (Real.log (Q : ℝ) + 2) := by
        have := mul_le_mul_of_nonneg_left hlog_cmp (by positivity : 0 ≤ 5 * ((Q : ℝ) / (qk : ℝ)))
        linarith
      have hterm2 : V * (3 * (Q : ℝ) * (Real.log (Q : ℝ) + 2)) ≤
          3 * ((Q : ℝ) / (qk : ℝ)) * (Real.log (Q : ℝ) + 2) := by
        calc V * (3 * (Q : ℝ) * (Real.log (Q : ℝ) + 2))
            ≤ (1 / (qk : ℝ) ^ 2) * (3 * (Q : ℝ) * (Real.log (Q : ℝ) + 2)) :=
              mul_le_mul_of_nonneg_right hV_le (by positivity)
          _ = (3 * ((Q : ℝ) / (qk : ℝ)) * (Real.log (Q : ℝ) + 2)) * (1 / (qk : ℝ)) := by
              field_simp [hqk_pos.ne']
          _ ≤ (3 * ((Q : ℝ) / (qk : ℝ)) * (Real.log (Q : ℝ) + 2)) * 1 :=
              mul_le_mul_of_nonneg_left ((div_le_one hqk_pos).mpr (Nat.one_le_cast.mpr hqk1))
                (by positivity)
          _ = 3 * ((Q : ℝ) / (qk : ℝ)) * (Real.log (Q : ℝ) + 2) := mul_one _
      calc |(_ - _) - V * (_ - _)|
          ≤ |((coprimeTriangle qk qk1 Q).card : ℝ) -
              3 / Real.pi ^ 2 * (Q : ℝ) ^ 2 / ((qk : ℝ) * ((qk : ℝ) + (qk1 : ℝ)))| +
            |V * (((fareyFinset Q).card : ℝ) - 3 / Real.pi ^ 2 * (Q : ℝ) ^ 2)| := abs_sub _ _
        _ ≤ 5 * ((Q : ℝ) / (qk : ℝ)) * (Real.log ((Q : ℝ) / (qk : ℝ) + 2) + 1) +
            V * (3 * (Q : ℝ) * (Real.log (Q : ℝ) + 2)) := by
            rw [abs_mul, abs_of_nonneg hV_nn]
            exact add_le_add htri (mul_le_mul_of_nonneg_left hfarey hV_nn)
        _ ≤ 11 * ((Q : ℝ) / (qk : ℝ)) * (Real.log (Q : ℝ) + 2) := by
            linarith [show 0 ≤ ((Q : ℝ) / (qk : ℝ)) * (Real.log (Q : ℝ) + 2) by positivity]
    rw [hdiff_eq, abs_div, abs_of_pos hF_pos]
    calc |(_ - _) - V * (_ - _)| / ((fareyFinset Q).card : ℝ)
        ≤ (11 * ((Q : ℝ) / (qk : ℝ)) * (Real.log (Q : ℝ) + 2)) / ((Q : ℝ) ^ 2 / 4) :=
          div_le_div₀ (by positivity) hnum_bnd (by positivity) hF_lb
      _ = 44 * (Real.log (Q : ℝ) + 2) / ((Q : ℝ) * (qk : ℝ)) := by
          field_simp [hQpos.ne', hqk_pos.ne']; ring
      _ ≤ 50 * (Real.log (Q : ℝ) + 2) / ((Q : ℝ) * (qk : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Total Lebesgue measure of a finite pairwise-disjoint family of open cylinders is at most `1`.
-/
lemma sum_volume_real_openCylinder_le_one {ι : Type*} (s : Finset ι) {a : ι → ℕ → ℕ}
    {k : ι → ℕ} (ha : ∀ i ∈ s, ∀ j, 1 ≤ j → j ≤ k i → 1 ≤ a i j)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i ↦ GenContFract.openCylinder (a i) (k i)) :
    ∑ i ∈ s, MeasureTheory.volume.real (GenContFract.openCylinder (a i) (k i)) ≤ 1 := by
  have hsum_enn : ∑ i ∈ s, MeasureTheory.volume (GenContFract.openCylinder (a i) (k i)) =
      MeasureTheory.volume (⋃ i ∈ s, GenContFract.openCylinder (a i) (k i)) :=
    (MeasureTheory.measure_biUnion_finset hdisj fun i _ ↦
      GenContFract.measurableSet_openCylinder (a i) (k i)).symm
  have hfin : ∀ i ∈ s, MeasureTheory.volume (GenContFract.openCylinder (a i) (k i)) ≠ ⊤ :=
    fun i hi ↦ by rw [GenContFract.volume_openCylinder (ha i hi)]; exact ENNReal.ofReal_ne_top
  calc ∑ i ∈ s, MeasureTheory.volume.real (GenContFract.openCylinder (a i) (k i))
      = (∑ i ∈ s, MeasureTheory.volume (GenContFract.openCylinder (a i) (k i))).toReal := by
        simp only [MeasureTheory.measureReal_def]; exact (ENNReal.toReal_sum hfin).symm
    _ = (MeasureTheory.volume (⋃ i ∈ s, GenContFract.openCylinder (a i) (k i))).toReal := by
        rw [hsum_enn]
    _ ≤ (MeasureTheory.volume (Set.Ioo (0 : ℝ) 1)).toReal := ENNReal.toReal_mono (by simp)
        (MeasureTheory.measure_mono (Set.iUnion₂_subset fun i hi ↦
          GenContFract.openCylinder_subset_Ioo_zero_one (ha i hi)))
    _ = 1 := by simp

/-- **Disjoint-family total-variation cylinder bound**: for any `Q ≥ 1`, `Z > 0`, and finite
pairwise-disjoint family of open cylinders `{I(a_i, k_i) : i ∈ s}` with `q_{k_i} ≤ Q / Z`,
`∑ i ∈ s, |fareyCylinderCard Q (a i) (k i) / #(fareyFinset Q) - volume.real (I(a_i, k_i))| ≤
  100 * (log Q + 2) / Z`. -/
theorem sum_abs_fareyCylinderCard_div_sub_volume_le {ι : Type*} (s : Finset ι) {Q : ℕ}
    (hQ : 1 ≤ Q) {Z : ℝ} (hZ : 0 < Z) {a : ι → ℕ → ℕ} {k : ι → ℕ}
    (ha : ∀ i ∈ s, ∀ j, 1 ≤ j → j ≤ k i → 1 ≤ a i j)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i ↦ GenContFract.openCylinder (a i) (k i))
    (hqk : ∀ i ∈ s, (GenContFract.cfDenSeq (a i) (k i) : ℝ) ≤ (Q : ℝ) / Z) :
    ∑ i ∈ s, |(fareyCylinderCard Q (a i) (k i) : ℝ) / ((fareyFinset Q).card : ℝ) -
        MeasureTheory.volume.real (GenContFract.openCylinder (a i) (k i))| ≤
      100 * (Real.log (Q : ℝ) + 2) / Z := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hlog0 : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hQ)
  have hvol_sum_le := sum_volume_real_openCylinder_le_one s ha hdisj
  calc ∑ i ∈ s, |(fareyCylinderCard Q (a i) (k i) : ℝ) / ((fareyFinset Q).card : ℝ) -
        MeasureTheory.volume.real (GenContFract.openCylinder (a i) (k i))|
      ≤ ∑ i ∈ s, 50 * (Real.log (Q : ℝ) + 2) /
          ((Q : ℝ) * (GenContFract.cfDenSeq (a i) (k i) : ℝ)) :=
        Finset.sum_le_sum fun i hi ↦ abs_fareyCylinderCard_div_sub_volume_le hQ (ha i hi)
    _ ≤ ∑ i ∈ s, (100 * (Real.log (Q : ℝ) + 2) / Z) *
          MeasureTheory.volume.real (GenContFract.openCylinder (a i) (k i)) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        set qk : ℕ := GenContFract.cfDenSeq (a i) (k i)
        set qk1 : ℕ := GenContFract.cfDenPrev (a i) (k i)
        have hqk_pos : (0 : ℝ) < (qk : ℝ) :=
          Nat.cast_pos.mpr (GenContFract.one_le_cfDenSeq (ha i hi))
        have hvol_eq : MeasureTheory.volume.real (GenContFract.openCylinder (a i) (k i)) =
            1 / ((qk : ℝ) * ((qk : ℝ) + (qk1 : ℝ))) := by
          rw [MeasureTheory.measureReal_def, GenContFract.volume_openCylinder (ha i hi),
            ENNReal.toReal_ofReal (by positivity)]
        have hBA : (qk1 : ℝ) ≤ (qk : ℝ) :=
          Nat.cast_le.mpr (GenContFract.cfDenPrev_le_cfDenSeq (ha i hi))
        have hinv_le : 1 / ((Q : ℝ) * (qk : ℝ)) ≤
            (2 / Z) * MeasureTheory.volume.real (GenContFract.openCylinder (a i) (k i)) := by
          rw [hvol_eq]
          have h1 : (qk : ℝ) * ((qk : ℝ) + (qk1 : ℝ)) ≤ 2 * (qk : ℝ) ^ 2 := by nlinarith
          have h2 : (qk : ℝ) * Z ≤ (Q : ℝ) := (le_div_iff₀ hZ).mp (hqk i hi)
          have h3 : (qk : ℝ) * ((qk : ℝ) + (qk1 : ℝ)) * Z ≤ 2 * ((Q : ℝ) * (qk : ℝ)) := by
            nlinarith
          rw [show (2 / Z) * (1 / ((qk : ℝ) * ((qk : ℝ) + (qk1 : ℝ)))) =
                2 / (Z * ((qk : ℝ) * ((qk : ℝ) + (qk1 : ℝ)))) by
              field_simp [hZ.ne', hqk_pos.ne', (by positivity : (qk : ℝ) + (qk1 : ℝ) ≠ 0)],
            div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        calc 50 * (Real.log (Q : ℝ) + 2) / ((Q : ℝ) * (qk : ℝ))
            = (50 * (Real.log (Q : ℝ) + 2)) * (1 / ((Q : ℝ) * (qk : ℝ))) := by ring
          _ ≤ (50 * (Real.log (Q : ℝ) + 2)) *
              ((2 / Z) * MeasureTheory.volume.real (GenContFract.openCylinder (a i) (k i))) :=
              mul_le_mul_of_nonneg_left hinv_le (by positivity)
          _ = (100 * (Real.log (Q : ℝ) + 2) / Z) *
              MeasureTheory.volume.real (GenContFract.openCylinder (a i) (k i)) := by ring
    _ = (100 * (Real.log (Q : ℝ) + 2) / Z) *
          ∑ i ∈ s, MeasureTheory.volume.real (GenContFract.openCylinder (a i) (k i)) := by
        rw [← Finset.mul_sum]
    _ ≤ 100 * (Real.log (Q : ℝ) + 2) / Z := by
        nlinarith [show 0 ≤ 100 * (Real.log (Q : ℝ) + 2) / Z by positivity]

/-- Fixed-cylinder asymptotic equidistribution:
`fareyCylinderCard Q a k / #(fareyFinset Q) → volume.real (openCylinder a k)` as `Q → ∞`. -/
theorem tendsto_fareyCylinderCard_div {a : ℕ → ℕ} {k : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j) :
    Filter.Tendsto (fun Q : ℕ ↦ (fareyCylinderCard Q a k : ℝ) / ((fareyFinset Q).card : ℝ))
      Filter.atTop (nhds (MeasureTheory.volume.real (GenContFract.openCylinder a k))) := by
  have hlog_div : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun y : ℝ ↦ y * Real.exp (-y)) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    refine (h1.comp Real.tendsto_log_atTop).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    simp [Real.exp_neg, Real.exp_log hx, div_eq_mul_inv]
  have hlim : Filter.Tendsto (fun Q : ℕ ↦ 50 * (Real.log (Q : ℝ) + 2) /
      ((Q : ℝ) * (GenContFract.cfDenSeq a k : ℝ))) Filter.atTop (nhds 0) := by
    have hcomb : Filter.Tendsto (fun Q : ℕ ↦ (50 / (GenContFract.cfDenSeq a k : ℝ)) *
        (Real.log (Q : ℝ) / (Q : ℝ) + 2 * (Q : ℝ)⁻¹)) Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul ((hlog_div.comp tendsto_natCast_atTop_atTop).add
        (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)))
    refine hcomb.congr' ?_; filter_upwards [Filter.eventually_ge_atTop 1] with Q hQ
    have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ; field_simp [hQpos.ne']
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop 1] with Q hQ
  simpa [Real.norm_eq_abs] using abs_fareyCylinderCard_div_sub_volume_le hQ ha

end CylinderTotalVariation

end Rat
