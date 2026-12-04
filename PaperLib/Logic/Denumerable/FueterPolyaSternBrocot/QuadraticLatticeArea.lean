module

public import Mathlib.Logic.Function.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-Quadrant Lattice Counting and Area Asymptotics for Binary Quadratic Forms

This module establishes first-quadrant lattice-point bounds, Riemann-sum elliptic area asymptotics,
and discriminant trichotomy constraints for scaled integer-valued binary quadratic forms
`binaryQuadVal A B C D E f₀ x y = A * x^2 + 2 * B * x * y + C * y^2 + D * x + E * y + 2 * f₀`
that double an injective or bijective map `ℕ × ℕ → ℕ`. All proofs use standard Lean axioms.

## Main definitions

- `PaperLib.BinaryQuadraticLattice.binaryQuadVal`: scaled integer binary quadratic polynomial,
  with expansion lemma `PaperLib.BinaryQuadraticLattice.binaryQuadVal_def`.

## Main results

- `PaperLib.BinaryQuadraticLattice.binaryQuadForm_nonneg`: nonnegativity of the homogeneous
  quadratic part on `ℕ × ℕ`.
- `PaperLib.BinaryQuadraticLattice.binaryQuadVal_ne_zero_left`: injectivity forces `A ≠ 0`.
- `PaperLib.BinaryQuadraticLattice.binaryQuadVal_not_parabolic_neg`: injectivity excludes
  `B^2 = A * C` when `A > 0` and `B < 0`.
- `PaperLib.BinaryQuadraticLattice.binaryQuadVal_parabolic_unit`: bijectivity in the parabolic case
  `B > 0`, `B^2 = A * C` forces `A = B = C = 1`.
- `PaperLib.BinaryQuadraticLattice.binaryQuadVal_not_hyperbolic`: bijectivity excludes
  `A * C < B^2` with `B > 0`.
- `PaperLib.BinaryQuadraticLattice.binaryQuadVal_not_elliptic`: bijectivity excludes `B^2 < A * C`.

## References

- R. Fueter and G. Pólya, *Rationale Abzählung der Gitterpunkte*, Vierteljschr. Naturforsch. Ges.
  Zürich **68** (1923), 380–386.
- D. A. Buell, *Binary Quadratic Forms: Classical Theory and Modern Computations*, Springer, 1989,
  DOI 10.1007/978-1-4612-4542-1.
- H. B. Enderton, *Elements of Set Theory*, Academic Press, 1977, ISBN 978-0-12-238440-0.
-/

public section

namespace PaperLib.BinaryQuadraticLattice

/-- Scaled integer binary quadratic polynomial `A x² + 2 B x y + C y² + D x + E y + 2 f₀`. -/
@[expose] def binaryQuadVal (A B C D E : ℤ) (f₀ : ℕ) (x y : ℕ) : ℤ :=
  A * (x : ℤ) ^ 2 + 2 * B * x * y + C * (y : ℤ) ^ 2 + D * x + E * y + 2 * f₀

/-- Definitional expansion of `binaryQuadVal`. -/
theorem binaryQuadVal_def (A B C D E : ℤ) (f₀ : ℕ) (x y : ℕ) :
    binaryQuadVal A B C D E f₀ x y =
      A * (x : ℤ) ^ 2 + 2 * B * x * y + C * (y : ℤ) ^ 2 + D * x + E * y + 2 * f₀ := rfl

private theorem binaryQuadVal_cantor_witness :
    binaryQuadVal 1 1 1 1 3 0 0 0 = 0 ∧ binaryQuadVal 1 1 1 1 3 0 1 0 = 2 ∧
    binaryQuadVal 1 1 1 1 3 0 0 1 = 4 ∧ binaryQuadVal 1 1 1 1 3 0 1 1 = 8 := by decide

private theorem card_le_of_binaryQuadVal_lt {A B C D E : ℤ} {f₀ : ℕ} {g : ℕ × ℕ → ℕ}
    (hinj : Function.Injective g)
    (hg : ∀ x y : ℕ, binaryQuadVal A B C D E f₀ x y = 2 * (g (x, y) : ℤ))
    (T : ℕ) (F : Finset (ℕ × ℕ))
    (hF : ∀ p ∈ F, binaryQuadVal A B C D E f₀ p.1 p.2 < 2 * (T : ℤ)) : F.card ≤ T := by
  have hsub : F.image g ⊆ Finset.range T := fun z hz => by
    rcases Finset.mem_image.mp hz with ⟨⟨x, y⟩, hp, rfl⟩
    have := hF (x, y) hp; rw [hg x y] at this; exact Finset.mem_range.mpr (by omega)
  rw [← Finset.card_image_of_injective F hinj]
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_range T)

private theorem card_filter_binaryQuadVal_lt_eq {A B C D E : ℤ} {f₀ : ℕ} {g : ℕ × ℕ → ℕ}
    (hbij : Function.Bijective g)
    (hg : ∀ x y : ℕ, binaryQuadVal A B C D E f₀ x y = 2 * (g (x, y) : ℤ))
    (T : ℕ) (F : Finset (ℕ × ℕ))
    (hcover : ∀ p : ℕ × ℕ, binaryQuadVal A B C D E f₀ p.1 p.2 < 2 * (T : ℤ) → p ∈ F) :
    (F.filter (fun p => binaryQuadVal A B C D E f₀ p.1 p.2 < 2 * (T : ℤ))).card = T := by
  have himg : (F.filter (fun p => binaryQuadVal A B C D E f₀ p.1 p.2 < 2 * (T : ℤ))).image g =
      Finset.range T := by
    ext z; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    refine ⟨fun ⟨⟨x, y⟩, ⟨_, hlt⟩, h⟩ => by rw [hg x y] at hlt; omega, fun hz => ?_⟩
    obtain ⟨⟨x, y⟩, rfl⟩ := hbij.2 z
    have hlt : binaryQuadVal A B C D E f₀ x y < 2 * (T : ℤ) := by rw [hg x y]; omega
    exact ⟨(x, y), ⟨hcover (x, y) hlt, hlt⟩, rfl⟩
  rw [← Finset.card_image_of_injective _ hbij.1, himg, Finset.card_range]

/-- The homogeneous quadratic part is nonnegative on `ℕ × ℕ` when `binaryQuadVal` doubles a map
into `ℕ`. -/
theorem binaryQuadForm_nonneg {A B C D E : ℤ} {f₀ : ℕ} {g : ℕ × ℕ → ℕ}
    (hg : ∀ x y : ℕ, binaryQuadVal A B C D E f₀ x y = 2 * (g (x, y) : ℤ)) (p q : ℕ) :
    0 ≤ A * (p : ℤ) ^ 2 + 2 * B * p * q + C * (q : ℤ) ^ 2 := by
  by_contra hneg; push Not at hneg
  set Q : ℤ := A * (p : ℤ) ^ 2 + 2 * B * p * q + C * (q : ℤ) ^ 2
  set L : ℤ := D * p + E * q; set t : ℕ := L.natAbs + 2 * f₀ + 1
  have hnn : (0 : ℤ) ≤ binaryQuadVal A B C D E f₀ (t * p) (t * q) := by rw [hg]; omega
  rw [show binaryQuadVal A B C D E f₀ (t * p) (t * q) = Q * (t : ℤ) ^ 2 + L * t + 2 * f₀ by
    simp only [binaryQuadVal, Q, L]; push_cast; ring] at hnn
  have hL : L ≤ (L.natAbs : ℤ) := Int.le_natAbs
  have ht_eq : (t : ℤ) = (L.natAbs : ℤ) + 2 * f₀ + 1 := by simp only [t]; push_cast; ring
  nlinarith only [hneg, hnn, hL, ht_eq, Nat.cast_nonneg (α := ℤ) f₀]

private theorem not_linear_growth_slice {A B C D E : ℤ} {f₀ : ℕ} {g : ℕ × ℕ → ℕ}
    (hinj : Function.Injective g)
    (hg : ∀ x y : ℕ, binaryQuadVal A B C D E f₀ x y = 2 * (g (x, y) : ℤ))
    (φ : ℕ × ℕ → ℕ × ℕ) (hφ : Function.Injective φ) (K c2 c1 c0 : ℤ)
    (hc2 : 0 ≤ c2) (hc1 : 0 ≤ c1) (hc0 : 0 ≤ c0)
    (hlin : ∀ t r : ℕ, binaryQuadVal A B C D E f₀ (φ (t, r)).1 (φ (t, r)).2 ≤
      c2 * (r : ℤ) ^ 2 + K * t + c1 * r + c0) : False := by
  have hK0 : 0 ≤ K := by
    by_contra hK; have hK1 : K ≤ -1 := by omega
    set t := c0.toNat + 1; have h1 := hlin t 0; have h2 := hg (φ (t, 0)).1 (φ (t, 0)).2
    simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, add_zero] at h1
    have ht : (t : ℤ) = c0 + 1 := by simp only [t]; omega
    nlinarith only [h1, h2, hK1, ht, hc0, Nat.cast_nonneg (α := ℤ) (g (φ (t, 0)))]
  set R : ℕ := 2 * K.toNat + 4; set M : ℕ := c2.toNat * R ^ 2 + c1.toNat * R + c0.toNat + 1
  set T : ℕ := (K.toNat + 1) * M
  have hbound : ∀ p ∈ (Finset.range M ×ˢ Finset.range R).image φ,
      binaryQuadVal A B C D E f₀ p.1 p.2 < 2 * (T : ℤ) := by
    intro p hp; rcases Finset.mem_image.mp hp with ⟨⟨t, r⟩, htr, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range] at htr
    have ht : (t : ℤ) ≤ M := by exact_mod_cast le_of_lt htr.1
    have hr : (r : ℤ) ≤ R := by exact_mod_cast le_of_lt htr.2
    have hr2 : (r : ℤ) ^ 2 ≤ (R : ℤ) ^ 2 := by nlinarith only [hr, Nat.cast_nonneg (α := ℤ) r]
    have hM : (M : ℤ) = c2 * (R : ℤ) ^ 2 + c1 * R + c0 + 1 := by
      simp only [M]; push_cast; rw [show (c2.toNat : ℤ) = c2 by omega,
        show (c1.toNat : ℤ) = c1 by omega, show (c0.toNat : ℤ) = c0 by omega]
    have hT : (T : ℤ) = (K + 1) * M := by
      simp only [T]; push_cast; rw [show (K.toNat : ℤ) = K by omega]
    have h1 := mul_le_mul_of_nonneg_left hr2 hc2; have h2 := mul_le_mul_of_nonneg_left ht hK0
    have h3 := mul_le_mul_of_nonneg_left hr hc1; have hM1 : (0 : ℤ) < M := by omega
    nlinarith only [hlin t r, h1, h2, h3, hM, hT, hK0, hM1]
  have hle := card_le_of_binaryQuadVal_lt hinj hg T _ hbound
  rw [Finset.card_image_of_injective _ hφ, Finset.card_product,
    Finset.card_range, Finset.card_range] at hle
  have hlt : T < M * R := by
    rw [mul_comm M]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  omega

private theorem not_A_zero_B_pos {B C D E : ℤ} {f₀ : ℕ} {g : ℕ × ℕ → ℕ}
    (hinj : Function.Injective g)
    (hg : ∀ x y : ℕ, binaryQuadVal 0 B C D E f₀ x y = 2 * (g (x, y) : ℤ))
    (hC0 : 0 ≤ C) (hBpos : 0 < B) : False := by
  set R : ℕ := D.natAbs + 1; set m : ℕ := 4 * B.toNat + 8
  set L : ℕ := C.toNat * (2 ^ m * R) + E.natAbs + 2 * f₀ + 1
  set T : ℕ := (2 * B.toNat + 1) * (2 ^ m * R * L)
  set blk : ℕ → Finset (ℕ × ℕ) :=
    fun j => Finset.range (2 ^ (m - j) * L) ×ˢ Finset.Ico (2 ^ j * R) (2 ^ (j + 1) * R)
  set F : Finset (ℕ × ℕ) := (Finset.range m).biUnion blk
  have hdisj : (Finset.range m : Set ℕ).PairwiseDisjoint blk := fun i _ j _ hij => by
    change Disjoint (blk i) (blk j); rw [Finset.disjoint_left]
    intro p hpi hpj; simp only [blk, Finset.mem_product, Finset.mem_Ico] at hpi hpj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have := Nat.mul_le_mul_right R
        (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : i + 1 ≤ j))
      omega
    · have := Nat.mul_le_mul_right R
        (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : j + 1 ≤ i))
      omega
  have hcard : F.card = m * (2 ^ m * R * L) := by
    rw [Finset.card_biUnion hdisj]
    have heach : ∀ j ∈ Finset.range m, (blk j).card = 2 ^ m * R * L := fun j hj => by
      have hjm : j < m := Finset.mem_range.mp hj
      simp only [blk, Finset.card_product, Finset.card_range, Nat.card_Ico]
      rw [show 2 ^ (j + 1) * R - 2 ^ j * R = 2 ^ j * R by
        have : 2 ^ (j + 1) * R = 2 ^ j * R + 2 ^ j * R := by rw [pow_succ]; ring
        omega]
      have hpow : 2 ^ (m - j) * 2 ^ j = 2 ^ m := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hjm)]
      calc 2 ^ (m - j) * L * (2 ^ j * R) = (2 ^ (m - j) * 2 ^ j) * R * L := by ring
        _ = 2 ^ m * R * L := by rw [hpow]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hbound : ∀ p ∈ F, binaryQuadVal 0 B C D E f₀ p.1 p.2 < 2 * (T : ℤ) := by
    intro p hp; rcases Finset.mem_biUnion.mp hp with ⟨j, hj, hpj⟩
    have hjm : j < m := Finset.mem_range.mp hj
    simp only [blk, Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hpj
    have hpow : 2 ^ (m - j) * 2 ^ (j + 1) = 2 * 2 ^ m := by
      rw [← pow_add, show m - j + (j + 1) = m + 1 by omega, pow_succ']
    have hxyN : p.1 * p.2 < 2 * (2 ^ m * R * L) :=
      calc p.1 * p.2 < (2 ^ (m - j) * L) * (2 ^ (j + 1) * R) := Nat.mul_lt_mul'' hpj.1 hpj.2.2
        _ = (2 ^ (m - j) * 2 ^ (j + 1)) * R * L := by ring
        _ = 2 * (2 ^ m * R * L) := by rw [hpow]; ring
    have hxyZ : (p.1 : ℤ) * p.2 < 2 * ((2 ^ m * R * L : ℕ) : ℤ) := by exact_mod_cast hxyN
    have hy_le : (p.2 : ℤ) ≤ (2 ^ m * R : ℕ) := by
      have := Nat.mul_le_mul_right R
        (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : j + 1 ≤ m))
      exact_mod_cast (show p.2 ≤ 2 ^ m * R by omega)
    have hx_le : (p.1 : ℤ) ≤ (2 ^ m * L : ℕ) := by
      have := Nat.mul_le_mul_right L (Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.sub_le m j))
      exact_mod_cast (show p.1 ≤ 2 ^ m * L by omega)
    have hD_le : D * (p.1 : ℤ) ≤ (R : ℤ) * (2 ^ m * L : ℕ) := by
      have h1 : D ≤ (R : ℤ) := by have := Int.le_natAbs (a := D); omega
      nlinarith only [h1, hx_le, Nat.cast_nonneg (α := ℤ) p.1]
    have hE_le : E * (p.2 : ℤ) ≤ (E.natAbs : ℤ) * (2 ^ m * R : ℕ) :=
      (mul_le_mul_of_nonneg_right Int.le_natAbs (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hy_le (Nat.cast_nonneg _))
    have hCy2 : C * (p.2 : ℤ) ^ 2 ≤ C * (2 ^ m * R : ℕ) * (2 ^ m * R : ℕ) := by
      have hsq : (p.2 : ℤ) ^ 2 ≤ ((2 ^ m * R : ℕ) : ℤ) * ((2 ^ m * R : ℕ) : ℤ) := by
        nlinarith only [hy_le, Nat.cast_nonneg (α := ℤ) p.2]
      nlinarith only [hC0, hsq]
    have h2mR_pos : (1 : ℤ) ≤ (2 ^ m * R : ℕ) := by
      exact_mod_cast Nat.mul_pos (Nat.two_pow_pos m) (by omega : 0 < R)
    have hL_ge : C * (2 ^ m * R : ℕ) + (E.natAbs : ℤ) + 2 * f₀ < (L : ℤ) := by
      simp only [L]; push_cast; rw [show (C.toNat : ℤ) = C by omega]; omega
    have htail : C * (p.2 : ℤ) ^ 2 + E * p.2 + 2 * f₀ < ((2 ^ m * R * L : ℕ) : ℤ) := by
      rw [show ((2 ^ m * R * L : ℕ) : ℤ) = ((2 ^ m * R : ℕ) : ℤ) * L by push_cast; ring]
      nlinarith only [hCy2, hE_le, h2mR_pos, hL_ge, Nat.cast_nonneg (α := ℤ) f₀]
    have hT_eq : 2 * (T : ℤ) = (4 * B + 2) * ((2 ^ m * R * L : ℕ) : ℤ) := by
      simp only [T]; push_cast; rw [show (B.toNat : ℤ) = B by omega]; ring
    have hRL_eq : (R : ℤ) * (2 ^ m * L : ℕ) = ((2 ^ m * R * L : ℕ) : ℤ) := by push_cast; ring
    simp only [binaryQuadVal, zero_mul, zero_add]; rw [hT_eq]
    nlinarith only [hBpos, hxyZ, hD_le, hRL_eq, htail]
  have hle := card_le_of_binaryQuadVal_lt hinj hg T F hbound; rw [hcard] at hle
  have hpos : 0 < 2 ^ m * R * L :=
    Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos m) (by omega)) (by omega)
  have hlt : T < m * (2 ^ m * R * L) := Nat.mul_lt_mul_of_pos_right (by omega) hpos; omega

/-- An injective `ℕ × ℕ → ℕ` doubled by `binaryQuadVal` cannot have vanishing `x²` coefficient. -/
theorem binaryQuadVal_ne_zero_left {B C D E : ℤ} {f₀ : ℕ} {g : ℕ × ℕ → ℕ}
    (hinj : Function.Injective g)
    (hg : ∀ x y : ℕ, binaryQuadVal 0 B C D E f₀ x y = 2 * (g (x, y) : ℤ)) : False := by
  have hC0 : 0 ≤ C := by simpa using binaryQuadForm_nonneg hg 0 1
  have hB0 : 0 ≤ B := by
    by_contra hB; push Not at hB
    have hq := binaryQuadForm_nonneg hg (C.toNat + 1) 1
    simp only [zero_mul, zero_add, Nat.cast_one, mul_one, one_pow] at hq
    rw [show ((C.toNat + 1 : ℕ) : ℤ) = C + 1 by push_cast; omega] at hq
    nlinarith only [hB, hC0, hq]
  by_cases hBpos : 0 < B
  · exact not_A_zero_B_pos hinj hg hC0 hBpos
  · have hB : B = 0 := by omega
    subst hB
    refine not_linear_growth_slice hinj hg id Function.injective_id D C E.natAbs (2 * f₀) hC0
      (Nat.cast_nonneg _) (by positivity) fun t r => ?_
    have hE : E * (r : ℤ) ≤ (E.natAbs : ℤ) * r :=
      mul_le_mul_of_nonneg_right Int.le_natAbs (Nat.cast_nonneg _)
    simp only [binaryQuadVal, id, zero_mul, zero_add, mul_zero]; linarith

/-- An injective `ℕ × ℕ → ℕ` doubled by `binaryQuadVal` with `A > 0` and `B < 0` cannot satisfy
`B² = AC`. -/
theorem binaryQuadVal_not_parabolic_neg {A B C D E : ℤ} {f₀ : ℕ} {g : ℕ × ℕ → ℕ}
    (hinj : Function.Injective g)
    (hg : ∀ x y : ℕ, binaryQuadVal A B C D E f₀ x y = 2 * (g (x, y) : ℤ))
    (hA : 0 < A) (hB : B < 0) (hdisc : B ^ 2 = A * C) : False := by
  set p0 : ℕ := (-B).toNat; set q0 : ℕ := A.toNat; have hp0 : (p0 : ℤ) = -B := by omega
  have hq0 : (q0 : ℤ) = A := by omega
  refine not_linear_growth_slice hinj hg (fun tr => (p0 * tr.1 + tr.2, q0 * tr.1))
    (fun ⟨t₁, r₁⟩ ⟨t₂, r₂⟩ h => by
      simp only [Prod.mk.injEq] at h
      have ht : t₁ = t₂ := Nat.eq_of_mul_eq_mul_left (by omega : 0 < q0) h.2
      subst ht; exact Prod.ext rfl (by omega))
    (D * p0 + E * q0) A D.natAbs (2 * f₀) (le_of_lt hA) (Nat.cast_nonneg _) (by positivity)
    fun t r => ?_
  have hD : D * (r : ℤ) ≤ (D.natAbs : ℤ) * r :=
    mul_le_mul_of_nonneg_right Int.le_natAbs (Nat.cast_nonneg _)
  have hid : binaryQuadVal A B C D E f₀ (p0 * t + r) (q0 * t) =
      A * (r : ℤ) ^ 2 + (D * p0 + E * q0) * t + D * r + 2 * f₀ := by
    simp only [binaryQuadVal]; push_cast; rw [hp0, hq0]
    linear_combination -((t : ℤ) ^ 2 * A) * hdisc
  linarith

private theorem two_mul_sum_range_int (n : ℕ) :
    2 * ∑ k ∈ Finset.range n, (k : ℤ) = (n : ℤ) * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private theorem card_range_lt_approx {X : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (huX : u ≤ (X : ℝ)) :
    u ≤ (((Finset.range X).filter (fun x : ℕ => (x : ℝ) < u)).card : ℝ) ∧
    (((Finset.range X).filter (fun x : ℕ => (x : ℝ) < u)).card : ℝ) ≤ u + 1 := by
  have hfilt : (Finset.range X).filter (fun x : ℕ => (x : ℝ) < u) = Finset.range ⌈u⌉₊ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_ceil]
    exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le (Nat.lt_ceil.mpr h) (Nat.ceil_le.mpr huX), h⟩⟩
  rw [hfilt, Finset.card_range]
  exact ⟨Nat.le_ceil u, le_of_lt (Nat.ceil_lt_add_one hu0)⟩

private theorem card_range_Ioo_approx {X : ℕ} {u₁ u₂ : ℝ}
    (hu0 : 0 ≤ u₁) (hu12 : u₁ ≤ u₂) (huX : u₂ ≤ (X : ℝ)) :
    u₂ - u₁ - 1 ≤
      (((Finset.range X).filter (fun x : ℕ => u₁ < (x : ℝ) ∧ (x : ℝ) < u₂)).card : ℝ) ∧
    (((Finset.range X).filter (fun x : ℕ => u₁ < (x : ℝ) ∧ (x : ℝ) < u₂)).card : ℝ) ≤
      u₂ - u₁ + 1 := by
  have hfilt : (Finset.range X).filter (fun x : ℕ => u₁ < (x : ℝ) ∧ (x : ℝ) < u₂) =
      Finset.Ico (⌊u₁⌋₊ + 1) ⌈u₂⌉₊ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Nat.lt_ceil]
    exact ⟨fun ⟨_, h1, h2⟩ => ⟨Nat.succ_le_of_lt ((Nat.floor_lt hu0).mpr h1), h2⟩,
      fun ⟨h1, h2⟩ => ⟨lt_of_lt_of_le (Nat.lt_ceil.mpr h2) (Nat.ceil_le.mpr huX),
        (Nat.floor_lt hu0).mp (Nat.lt_of_succ_le h1), h2⟩⟩
  rw [hfilt, Nat.card_Ico]; have := Nat.floor_le hu0; have := Nat.lt_floor_add_one u₁
  have := Nat.le_ceil u₂; have := Nat.ceil_lt_add_one (hu0.trans hu12)
  by_cases hle : ⌊u₁⌋₊ + 1 ≤ ⌈u₂⌉₊
  · rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]; exact ⟨by linarith, by linarith⟩
  · rw [Nat.sub_eq_zero_of_le (le_of_lt (not_le.mp hle)), Nat.cast_zero]
    have : (⌈u₂⌉₊ : ℝ) < (⌊u₁⌋₊ : ℝ) + 1 := by exact_mod_cast not_le.mp hle
    exact ⟨by linarith, by linarith⟩

private noncomputable def arcAntideriv (r v : ℝ) : ℝ :=
  (v * √(r ^ 2 - v ^ 2) + r ^ 2 * Real.arcsin (v / r)) / 2

private theorem hasDerivAt_arcAntideriv {r v : ℝ} (hr : 0 < r) (hv0 : 0 < v) (hvr : v < r) :
    HasDerivAt (arcAntideriv r) (√(r ^ 2 - v ^ 2)) v := by
  have hpos : 0 < r ^ 2 - v ^ 2 := by nlinarith
  have hsub : HasDerivAt (fun x : ℝ => r ^ 2 - x ^ 2) (-(2 * v)) v := by
    simpa using (hasDerivAt_const v (r ^ 2)).fun_sub (hasDerivAt_pow 2 v)
  have hterm1 := (hasDerivAt_id v).fun_mul (hsub.sqrt (ne_of_gt hpos))
  have harc := (Real.hasDerivAt_arcsin (ne_of_gt (lt_trans (by norm_num) (div_pos hv0 hr)))
    (ne_of_lt ((div_lt_one hr).mpr hvr))).comp v
    (by simpa using (hasDerivAt_id v).div_const r)
  have h1m : √(1 - (v / r) ^ 2) = √(r ^ 2 - v ^ 2) / r := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by rw [div_pow, sub_nonneg, div_le_one (sq_pos_of_pos hr)]; nlinarith),
      div_pow, div_pow, Real.sq_sqrt (le_of_lt hpos)]; field_simp
  refine ((hterm1.fun_add (harc.const_mul (r ^ 2))).div_const 2).congr_deriv ?_
  have hsq2 := Real.mul_self_sqrt (le_of_lt hpos)
  have hsq_pos : 0 < √(r ^ 2 - v ^ 2) := Real.sqrt_pos.mpr hpos
  dsimp only [id]; rw [h1m]; field_simp; nlinarith

private theorem sum_range_ceil_sqrt_approx {r u s : ℝ} (hr : 0 < r) (hu0 : 0 ≤ u) (hur : u ≤ r)
    (hs : 0 < s) :
    |(∑ k ∈ Finset.range ⌈s * u⌉₊, √(r ^ 2 - ((k : ℝ) / s) ^ 2)) / s - arcAntideriv r u| ≤
      4 * r / s := by
  set g : ℝ → ℝ := fun x => √(r ^ 2 - x ^ 2)
  have hF : ContinuousOn (arcAntideriv r) (Set.Icc 0 u) :=
    (((continuous_id.mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))).add
      (continuous_const.mul (Real.continuous_arcsin.comp (continuous_id.div_const r)))).div_const
      2).continuousOn
  have hbd : ∀ x : ℝ, 0 ≤ g x ∧ g x ≤ r := fun x =>
    ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x] : r ^ 2 - x ^ 2 ≤
      r ^ 2)).trans (by rw [Real.sqrt_sq (le_of_lt hr)])⟩
  have hmvt : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ u →
      g y * (y - x) ≤ arcAntideriv r y - arcAntideriv r x ∧
      arcAntideriv r y - arcAntideriv r x ≤ g x * (y - x) := fun {x y} hx hxy hyu => by
    rcases eq_or_lt_of_le hxy with rfl | hlt; · simp
    obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope (arcAntideriv r) g hlt
      (hF.mono fun t ht => ⟨hx.trans ht.1, ht.2.trans hyu⟩)
      (fun t ht => hasDerivAt_arcAntideriv hr (lt_of_le_of_lt hx ht.1)
        (lt_of_lt_of_le ht.2 (hyu.trans hur)))
    rw [((eq_div_iff (ne_of_gt (sub_pos.mpr hlt))).mp hsl).symm]
    exact ⟨mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by nlinarith [hc.1, hc.2, hx]))
        (by linarith),
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by nlinarith [hc.1, hx])) (by linarith)⟩
  set n := ⌊s * u⌋₊
  have hn_le : (n : ℝ) / s ≤ u :=
    (div_le_iff₀ hs).mpr (by rw [mul_comm]; exact Nat.floor_le (mul_nonneg (le_of_lt hs) hu0))
  have hstep : ∀ k ∈ Finset.range n,
      g (((k + 1 : ℕ) : ℝ) / s) / s ≤ arcAntideriv r (((k + 1 : ℕ) : ℝ) / s) -
        arcAntideriv r ((k : ℝ) / s) ∧
      arcAntideriv r (((k + 1 : ℕ) : ℝ) / s) - arcAntideriv r ((k : ℝ) / s) ≤
        g ((k : ℝ) / s) / s := fun k hk => by
    have h1 : (k : ℝ) / s ≤ ((k + 1 : ℕ) : ℝ) / s :=
      div_le_div_of_nonneg_right (by push_cast; linarith) (le_of_lt hs)
    have h2 : ((k + 1 : ℕ) : ℝ) / s ≤ u :=
      (div_le_div_of_nonneg_right (by exact_mod_cast Finset.mem_range.mp hk) (le_of_lt hs)).trans
        hn_le
    obtain ⟨hl, hr'⟩ := hmvt (by positivity) h1 h2
    rw [show ((k + 1 : ℕ) : ℝ) / s - (k : ℝ) / s = 1 / s by push_cast; field_simp; ring,
      mul_one_div] at hl hr'; exact ⟨hl, hr'⟩
  have htele : ∑ k ∈ Finset.range n,
      (arcAntideriv r (((k + 1 : ℕ) : ℝ) / s) - arcAntideriv r ((k : ℝ) / s)) =
      arcAntideriv r ((n : ℝ) / s) := by
    simpa [arcAntideriv] using Finset.sum_range_sub (fun k : ℕ => arcAntideriv r ((k : ℝ) / s)) n
  have hlo : (∑ k ∈ Finset.range n, g (((k + 1 : ℕ) : ℝ) / s)) / s ≤
    arcAntideriv r ((n : ℝ) / s) := by
    rw [Finset.sum_div, ← htele]; exact Finset.sum_le_sum fun k hk => (hstep k hk).1
  have hhi : arcAntideriv r ((n : ℝ) / s) ≤ (∑ k ∈ Finset.range n, g ((k : ℝ) / s)) / s := by
    rw [Finset.sum_div, ← htele]; exact Finset.sum_le_sum fun k hk => (hstep k hk).2
  have hgap : (∑ k ∈ Finset.range n, g ((k : ℝ) / s)) / s -
      (∑ k ∈ Finset.range n, g (((k + 1 : ℕ) : ℝ) / s)) / s ≤ r / s := by
    rw [← sub_div, ← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun k : ℕ => g ((k : ℝ) / s)) n]
    simp only [Nat.cast_zero, zero_div]
    exact div_le_div_of_nonneg_right (by linarith [(hbd 0).2, (hbd ((n : ℝ) / s)).1]) (le_of_lt hs)
  have htail := hmvt (by positivity) hn_le le_rfl
  have htail_hi : arcAntideriv r u - arcAntideriv r ((n : ℝ) / s) ≤ r / s := by
    have hlen : u - (n : ℝ) / s ≤ 1 / s := by
      have := Nat.lt_floor_add_one (s * u)
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hs]; field_simp; linarith
    exact htail.2.trans ((mul_le_mul (hbd _).2 hlen (sub_nonneg.mpr hn_le) (le_of_lt hr)).trans
      (by rw [mul_one_div]))
  have htail_lo : 0 ≤ arcAntideriv r u - arcAntideriv r ((n : ℝ) / s) :=
    (mul_nonneg (hbd u).1 (sub_nonneg.mpr hn_le)).trans htail.1
  have hfl : |(∑ k ∈ Finset.range n, g ((k : ℝ) / s)) / s - arcAntideriv r u| ≤ 2 * r / s := by
    rw [abs_le, show 2 * r / s = r / s + r / s by ring]; constructor <;> linarith
  have hcl_le : ⌈s * u⌉₊ ≤ n + 1 := by
    have hlt : ⌈s * u⌉₊ < n + 2 := by
      exact_mod_cast (show (⌈s * u⌉₊ : ℝ) < ((n + 2 : ℕ) : ℝ) by
        push_cast; linarith [Nat.ceil_lt_add_one (mul_nonneg (le_of_lt hs) hu0),
          Nat.lt_floor_add_one (s * u)])
    omega
  rcases Nat.eq_or_lt_of_le (Nat.floor_le_ceil (s * u)) with heq | hlt
  · rw [← heq]; exact hfl.trans (div_le_div_of_nonneg_right (by linarith) (le_of_lt hs))
  · rw [show ⌈s * u⌉₊ = n + 1 by omega, Finset.sum_range_succ, add_div]
    have hdiv : 0 ≤ g ((n : ℝ) / s) / s ∧ g ((n : ℝ) / s) / s ≤ r / s :=
      ⟨div_nonneg (hbd _).1 (le_of_lt hs), div_le_div_of_nonneg_right (hbd _).2 (le_of_lt hs)⟩
    rw [abs_le] at hfl ⊢
    rw [show 4 * r / s = 2 * r / s + r / s + r / s by ring]; have hr0 : 0 ≤ r / s := by positivity
    constructor <;> linarith

private def quadCount (A B C : ℤ) (R : ℕ) : ℕ :=
  ((Finset.range (((max A C).toNat + 1) * (R + 1)) ×ˢ
      Finset.range (((max A C).toNat + 1) * (R + 1))).filter
    (fun p : ℕ × ℕ => A * (p.1 : ℤ) ^ 2 + 2 * B * p.1 * p.2 + C * (p.2 : ℤ) ^ 2 < R)).card

private theorem quadForm_ge_sq {A B C : ℤ} (hA : 0 < A) (hC : 0 < C)
    (hB : 0 ≤ B ∨ B ^ 2 < A * C) (x y : ℕ) :
    (x : ℤ) ^ 2 ≤ max A C * (A * (x : ℤ) ^ 2 + 2 * B * x * y + C * (y : ℤ) ^ 2) ∧
    (y : ℤ) ^ 2 ≤ max A C * (A * (x : ℤ) ^ 2 + 2 * B * x * y + C * (y : ℤ) ^ 2) := by
  have hAmax := le_max_left A C; have hCmax := le_max_right A C; have hmax1 : 1 ≤ max A C := by
    omega
  rcases hB with hB0 | hB2
  · have hxy : (0 : ℤ) ≤ (x : ℤ) * y := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hq : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 ≤ A * (x : ℤ) ^ 2 + 2 * B * x * y + C * (y : ℤ) ^ 2 := by
      nlinarith only [hA, hC, hB0, hxy, sq_nonneg (x : ℤ), sq_nonneg (y : ℤ)]
    exact ⟨by nlinarith only [hq, hmax1, sq_nonneg (x : ℤ), sq_nonneg (y : ℤ)],
      by nlinarith only [hq, hmax1, sq_nonneg (x : ℤ), sq_nonneg (y : ℤ)]⟩
  · have hD1 : 1 ≤ A * C - B ^ 2 := by omega
    have hAy : A * (A * (x : ℤ) ^ 2 + 2 * B * x * y + C * (y : ℤ) ^ 2) =
        (A * x + B * y) ^ 2 + (A * C - B ^ 2) * (y : ℤ) ^ 2 := by ring
    have hCx : C * (A * (x : ℤ) ^ 2 + 2 * B * x * y + C * (y : ℤ) ^ 2) =
        (C * y + B * x) ^ 2 + (A * C - B ^ 2) * (x : ℤ) ^ 2 := by ring
    have hq0 : 0 ≤ A * (x : ℤ) ^ 2 + 2 * B * x * y + C * (y : ℤ) ^ 2 := by
      nlinarith only [hA, hD1, hAy, sq_nonneg (A * x + B * y), sq_nonneg (y : ℤ)]
    exact ⟨(by nlinarith only [hD1, hCx, sq_nonneg (C * y + B * x), sq_nonneg (x : ℤ)] :
        (x : ℤ) ^ 2 ≤ C * _).trans (mul_le_mul_of_nonneg_right hCmax hq0),
      (by nlinarith only [hD1, hAy, sq_nonneg (A * x + B * y), sq_nonneg (y : ℤ)] :
        (y : ℤ) ^ 2 ≤ A * _).trans (mul_le_mul_of_nonneg_right hAmax hq0)⟩

private theorem quadCount_eq_filter {A B C : ℤ} (hA : 0 < A) (hC : 0 < C)
    (hB : 0 ≤ B ∨ B ^ 2 < A * C) (R X Y : ℕ)
    (hX : ∀ x y : ℕ, A * (x : ℤ) ^ 2 + 2 * B * x * y + C * (y : ℤ) ^ 2 < R → x < X)
    (hY : ∀ x y : ℕ, A * (x : ℤ) ^ 2 + 2 * B * x * y + C * (y : ℤ) ^ 2 < R → y < Y) :
    quadCount A B C R =
      ((Finset.range X ×ˢ Finset.range Y).filter
        (fun p : ℕ × ℕ => A * (p.1 : ℤ) ^ 2 + 2 * B * p.1 * p.2 + C * (p.2 : ℤ) ^ 2 < R)).card := by
  dsimp only [quadCount]; congr 1; ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨fun ⟨_, hlt⟩ => ⟨⟨hX x y hlt, hY x y hlt⟩, hlt⟩, fun ⟨_, hlt⟩ => ?_⟩
  obtain ⟨hx2, hy2⟩ := quadForm_ge_sq hA hC hB x y
  have hmax_pos : 0 < max A C := by omega
  have hBnd_eq : ((((max A C).toNat + 1) * (R + 1) : ℕ) : ℤ) = (max A C + 1) * ((R : ℤ) + 1) := by
    push_cast; rw [show ((max A C).toNat : ℤ) = max A C by omega]
  have hlt_of_sq : ∀ z : ℕ, (z : ℤ) ^ 2 ≤ max A C * (R : ℤ) →
    z < ((max A C).toNat + 1) * (R + 1) := by
    intro z hz; by_contra hge; push Not at hge
    have hgeZ : (max A C + 1) * ((R : ℤ) + 1) ≤ (z : ℤ) := by rw [← hBnd_eq]; exact_mod_cast hge
    nlinarith only [hz, hgeZ, hmax_pos, Nat.cast_nonneg (α := ℤ) R]
  exact ⟨⟨hlt_of_sq x (by nlinarith only [hx2, hlt, hmax_pos]),
    hlt_of_sq y (by nlinarith only [hy2, hlt, hmax_pos])⟩, hlt⟩

private theorem quadCount_sandwich {A B C D E : ℤ} {f₀ : ℕ} {g : ℕ × ℕ → ℕ}
    (hbij : Function.Bijective g)
    (hg : ∀ x y : ℕ, binaryQuadVal A B C D E f₀ x y = 2 * (g (x, y) : ℤ))
    (hA : 0 < A) (hC : 0 < C) (hB : 0 ≤ B ∨ B ^ 2 < A * C) :
    ∃ K : ℕ, ∀ s : ℕ, K + 1 ≤ s →
      quadCount A B C (2 * (s - K) ^ 2) ≤ s ^ 2 ∧ s ^ 2 ≤ quadCount A B C (2 * (s + K) ^ 2) := by
  set Mq : ℕ := (max A C).toNat; have hMq : (Mq : ℤ) = max A C := by omega
  have hMq1 : (1 : ℤ) ≤ Mq := by omega
  set K : ℕ := (D.natAbs + E.natAbs + 2 * f₀ + 1) * (4 * Mq + 2) + 2
  refine ⟨K, fun s hsK => ?_⟩
  set Bnd := (Mq + 1) * (2 * (s + K) ^ 2 + 1)
  have hxy_of_q : ∀ x y R : ℕ,
      A * (x : ℤ) ^ 2 + 2 * B * x * y + C * (y : ℤ) ^ 2 < 2 * (R : ℤ) ^ 2 →
      (x : ℤ) ≤ 2 * Mq * R ∧ (y : ℤ) ≤ 2 * Mq * R := fun x y R hq => by
    obtain ⟨hx2, hy2⟩ := quadForm_ge_sq hA hC hB x y; rw [← hMq] at hx2 hy2
    have hsq : 2 * (Mq : ℤ) * (R : ℤ) ^ 2 ≤ (2 * (Mq : ℤ) * R) ^ 2 := by
      nlinarith only [hMq1, sq_nonneg (R : ℤ)]
    have hMqR : (0 : ℤ) ≤ 2 * (Mq : ℤ) * R := by positivity
    exact ⟨by nlinarith only [hx2, hq, hMq1, hsq, hMqR, Nat.cast_nonneg (α := ℤ) x],
      by nlinarith only [hy2, hq, hMq1, hsq, hMqR, Nat.cast_nonneg (α := ℤ) y]⟩
  have hKeq : (K : ℤ) = ((D.natAbs : ℤ) + E.natAbs + 2 * f₀ + 1) * (4 * Mq + 2) + 2 := by
    simp only [K]; push_cast; ring
  have hsZ : (K : ℤ) + 1 ≤ (s : ℤ) := by exact_mod_cast hsK
  set M : ℤ := (D.natAbs : ℤ) + E.natAbs; have hM0 : 0 ≤ M := by positivity
  have hK0 : (0 : ℤ) ≤ K := Nat.cast_nonneg K
  have hsub1 : ∀ x y : ℕ,
      A * (x : ℤ) ^ 2 + 2 * B * x * y + C * (y : ℤ) ^ 2 < 2 * ((s - K : ℕ) : ℤ) ^ 2 →
      binaryQuadVal A B C D E f₀ x y < 2 * (s : ℤ) ^ 2 := fun x y hq => by
    obtain ⟨hx, hy⟩ := hxy_of_q x y (s - K) hq
    have hsmK : ((s - K : ℕ) : ℤ) = (s : ℤ) - K := Nat.cast_sub (by omega)
    have hx_le : (x : ℤ) ≤ 2 * Mq * s := by nlinarith only [hx, hsmK, hMq1, hsZ, hK0]
    have hy_le : (y : ℤ) ≤ 2 * Mq * s := by nlinarith only [hy, hsmK, hMq1, hsZ, hK0]
    have hD : D * (x : ℤ) ≤ (D.natAbs : ℤ) * (2 * Mq * s) :=
      (mul_le_mul_of_nonneg_right Int.le_natAbs (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hx_le (Nat.cast_nonneg _))
    have hE : E * (y : ℤ) ≤ (E.natAbs : ℤ) * (2 * Mq * s) :=
      (mul_le_mul_of_nonneg_right Int.le_natAbs (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hy_le (Nat.cast_nonneg _))
    have hK_ge : M * (2 * Mq) + 2 * f₀ ≤ 2 * (K : ℤ) := by
      nlinarith only [hKeq, hMq1, hM0, Nat.cast_nonneg (α := ℤ) f₀]
    have hK2 : 2 * (K : ℤ) ^ 2 ≤ 2 * (K : ℤ) * s := by nlinarith only [hsZ, hK0]
    have h2sK : 2 * ((s - K : ℕ) : ℤ) ^ 2 = 2 * (s : ℤ) ^ 2 - 4 * K * s + 2 * K ^ 2 := by
      rw [hsmK]; ring
    have hf2 : 2 * (f₀ : ℤ) ≤ 2 * (f₀ : ℤ) * s := le_mul_of_one_le_right (by positivity) (by omega)
    simp only [binaryQuadVal]; nlinarith only [hq, hD, hE, hK_ge, hK2, h2sK, hf2, hsZ]
  have hcover : ∀ x y : ℕ, binaryQuadVal A B C D E f₀ x y < 2 * (s : ℤ) ^ 2 →
      A * (x : ℤ) ^ 2 + 2 * B * x * y + C * (y : ℤ) ^ 2 < 2 * ((s + K : ℕ) : ℤ) ^ 2 :=
        fun x y hlt => by
    obtain ⟨hx2, hy2⟩ := quadForm_ge_sq hA hC hB x y; rw [← hMq] at hx2 hy2
    have hlin : -M * ((x : ℤ) + y) ≤ D * x + E * y := by
      have h1 := mul_le_mul_of_nonneg_right (by omega : -(D.natAbs : ℤ) ≤ D) (Nat.cast_nonneg x)
      have h2 := mul_le_mul_of_nonneg_right (by omega : -(E.natAbs : ℤ) ≤ E) (Nat.cast_nonneg y)
      have h3 : (0 : ℤ) ≤ (E.natAbs : ℤ) * x + (D.natAbs : ℤ) * y := by positivity
      simp only [M]; linarith
    have hq_le : A * (x : ℤ) ^ 2 + 2 * B * x * y + C * (y : ℤ) ^ 2 <
        2 * (s : ℤ) ^ 2 + M * ((x : ℤ) + y) := by
      simp only [binaryQuadVal] at hlt; linarith only [hlt, hlin, Nat.cast_nonneg (α := ℤ) f₀]
    have hxy_sq : ((x : ℤ) + y) ^ 2 ≤ 4 * Mq * (2 * (s : ℤ) ^ 2 + M * ((x : ℤ) + y)) := by
      nlinarith only [hx2, hy2, hq_le, hMq1, sq_nonneg ((x : ℤ) - y)]
    have hxy_le : (x : ℤ) + y ≤ 4 * Mq * s + 4 * Mq * M := by
      by_contra hgt; push Not at hgt
      have hpos : 0 < 4 * (Mq : ℤ) * s := by nlinarith only [hMq1, hsZ, hK0]
      have hm : 0 ≤ 4 * (Mq : ℤ) * M := by positivity
      have h1 : (4 * (Mq : ℤ) * s) ^ 2 < ((x : ℤ) + y) * ((x : ℤ) + y - 4 * Mq * M) := by
        nlinarith only [hgt, hpos, hm]
      have h2 : 8 * (Mq : ℤ) * (s : ℤ) ^ 2 ≤ (4 * (Mq : ℤ) * s) ^ 2 := by
        nlinarith only [hMq1, sq_nonneg (s : ℤ)]
      linarith only [hxy_sq, h1, h2]
    have hM_le : M ≤ s ∧ M * (4 * Mq) ≤ (K : ℤ) := by
      constructor <;> nlinarith only [hKeq, hsZ, hMq1, hM0, Nat.cast_nonneg (α := ℤ) f₀]
    have hMxy : M * ((x : ℤ) + y) ≤ 4 * (K : ℤ) * s := by
      have h1 : (x : ℤ) + y ≤ 8 * Mq * s := by nlinarith only [hxy_le, hM_le.1, hMq1]
      nlinarith only [h1, hM_le.2, hM0, hsZ, Nat.cast_nonneg (α := ℤ) K]
    have hspK : 2 * ((s + K : ℕ) : ℤ) ^ 2 = 2 * (s : ℤ) ^ 2 + 4 * K * s + 2 * K ^ 2 := by
      push_cast; ring
    nlinarith only [hq_le, hMxy, hspK, sq_nonneg (K : ℤ)]
  have hBnd_ge : 2 * Mq * (s + K) < Bnd := by
    have hle : s + K ≤ (s + K) ^ 2 := Nat.le_self_pow (by decide) _
    simp only [Bnd]; nlinarith only [hle]
  have hcard_eq : ((Finset.range Bnd ×ˢ Finset.range Bnd).filter
      (fun p => binaryQuadVal A B C D E f₀ p.1 p.2 < 2 * ((s ^ 2 : ℕ) : ℤ))).card = s ^ 2 :=
    card_filter_binaryQuadVal_lt_eq hbij hg (s ^ 2) _ fun p hp => by
      obtain ⟨hx, hy⟩ := hxy_of_q p.1 p.2 (s + K) (hcover p.1 p.2 (by simpa using hp))
      have hxN : p.1 ≤ 2 * Mq * (s + K) := by exact_mod_cast hx
      have hyN : p.2 ≤ 2 * Mq * (s + K) := by exact_mod_cast hy
      simp only [Finset.mem_product, Finset.mem_range]; exact ⟨by omega, by omega⟩
  have hq1 : quadCount A B C (2 * (s - K) ^ 2) =
      ((Finset.range Bnd ×ˢ Finset.range Bnd).filter
        (fun p : ℕ × ℕ => A * (p.1 : ℤ) ^ 2 + 2 * B * p.1 * p.2 + C * (p.2 : ℤ) ^ 2 <
          2 * ((s - K : ℕ) : ℤ) ^ 2)).card := by
    have hlt_Bnd : ∀ x y : ℕ, A * (x : ℤ) ^ 2 + 2 * B * x * y + C * (y : ℤ) ^ 2 <
        ((2 * (s - K) ^ 2 : ℕ) : ℤ) → x < Bnd ∧ y < Bnd := fun x y hq => by
      obtain ⟨hx, hy⟩ := hxy_of_q x y (s - K) (by push_cast at hq; exact hq)
      have hxN : x ≤ 2 * Mq * (s - K) := by exact_mod_cast hx
      have hyN : y ≤ 2 * Mq * (s - K) := by exact_mod_cast hy
      have : 2 * Mq * (s - K) ≤ 2 * Mq * (s + K) := Nat.mul_le_mul_left _ (by omega)
      exact ⟨by omega, by omega⟩
    simpa [Nat.cast_mul, Nat.cast_pow] using
      quadCount_eq_filter hA hC hB (2 * (s - K) ^ 2) Bnd Bnd
        (fun x y h => (hlt_Bnd x y h).1) (fun x y h => (hlt_Bnd x y h).2)
  refine ⟨?_, ?_⟩
  · rw [hq1, ← hcard_eq]; refine Finset.card_le_card fun p hp => ?_
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, by simpa [Nat.cast_pow] using hsub1 p.1 p.2 hp.2⟩
  · rw [← hcard_eq]; simp only [quadCount, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    refine Finset.card_le_card fun p hp => ?_
    simp only [Finset.mem_filter, Bnd] at hp ⊢
    exact ⟨hp.1, hcover p.1 p.2 (by simpa [Nat.cast_pow] using hp.2)⟩

private theorem area_eq_one_of_quadCount_approx {A B C D E : ℤ} {f₀ : ℕ} {g : ℕ × ℕ → ℕ}
    (hbij : Function.Bijective g)
    (hg : ∀ x y : ℕ, binaryQuadVal A B C D E f₀ x y = 2 * (g (x, y) : ℤ))
    (hA : 0 < A) (hC : 0 < C) (hB : 0 ≤ B ∨ B ^ 2 < A * C) {I : ℝ}
    (happrox : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ s : ℕ, 1 ≤ s →
      |(quadCount A B C (2 * s ^ 2) : ℝ) / (s : ℝ) ^ 2 - I| ≤ C₀ / (s : ℝ)) : I = 1 := by
  obtain ⟨C₀, hC₀, hlim⟩ := happrox; obtain ⟨K, hsandwich⟩ := quadCount_sandwich hbij hg hA hC hB
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨N, hN⟩ := exists_nat_gt ((2 * C₀ + 4 * K + 4) / (1 - I) + 2 * K + 4)
    set s : ℕ := max N (2 * K + 4); set ε : ℝ := 1 - I; have hs_pos : (0 : ℝ) < s := by positivity
    have hsK_pos : (0 : ℝ) < ((s + K : ℕ) : ℝ) := by positivity
    have hupR : (s : ℝ) ^ 2 ≤ (quadCount A B C (2 * (s + K) ^ 2) : ℝ) := by
      exact_mod_cast (hsandwich s (by omega)).2
    have hq_le : (quadCount A B C (2 * (s + K) ^ 2) : ℝ) ≤
        I * ((s : ℝ) + K) ^ 2 + C₀ * ((s : ℝ) + K) := by
      have h1 := (div_le_iff₀ (sq_pos_of_pos hsK_pos)).mp
        (by linarith [(abs_le.mp (hlim (s + K) (by omega))).2] :
          (quadCount A B C (2 * (s + K) ^ 2) : ℝ) / ((s + K : ℕ) : ℝ) ^ 2 ≤
            I + C₀ / ((s + K : ℕ) : ℝ))
      rwa [show (I + C₀ / ((s + K : ℕ) : ℝ)) * ((s + K : ℕ) : ℝ) ^ 2 =
          I * ((s : ℝ) + K) ^ 2 + C₀ * ((s : ℝ) + K) by
        have := ne_of_gt hsK_pos; field_simp; push_cast; ring] at h1
    have hN_le : (2 * C₀ + 4 * K + 4) / ε + 2 * K + 4 < (s : ℝ) :=
      lt_of_lt_of_le hN (by exact_mod_cast le_max_left N (2 * K + 4))
    have hεs : 2 * C₀ + 4 * K + 4 < (s : ℝ) * ε := (div_lt_iff₀ (by linarith)).mp (by linarith)
    have hK_le : (K : ℝ) ≤ (s : ℝ) / 2 := by
      linarith [show (2 * K + 4 : ℝ) ≤ s by exact_mod_cast le_max_right N (2 * K + 4)]
    rw [show I = 1 - ε by simp only [ε]; ring] at hq_le
    have h1 : (1 - ε) * ((s : ℝ) + K) ^ 2 + C₀ * ((s : ℝ) + K) ≤
        (s : ℝ) ^ 2 - ε * (s : ℝ) ^ 2 + (3 * K + 2 * C₀) * s := by
      have hεp : 0 ≤ ε * (2 * (s : ℝ) * K + K ^ 2) := mul_nonneg (by linarith) (by positivity)
      nlinarith only [hεp, hK_le, hC₀, hs_pos, Nat.cast_nonneg (α := ℝ) K]
    nlinarith only [hupR, hq_le, h1, hεs, hs_pos]
  · obtain ⟨N, hN⟩ := exists_nat_gt ((2 * C₀ + 4 * K * I + 4 * K + 4) / (I - 1) + 2 * K + 4)
    set s : ℕ := max N (2 * K + 4); set ε : ℝ := I - 1; have hs_pos : (0 : ℝ) < s := by positivity
    have hsmK_pos : (0 : ℝ) < ((s - K : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ s - K by omega)
    have hloR : (quadCount A B C (2 * (s - K) ^ 2) : ℝ) ≤ (s : ℝ) ^ 2 := by
      exact_mod_cast (hsandwich s (by omega)).1
    have hq_ge : I * ((s : ℝ) - K) ^ 2 - C₀ * ((s : ℝ) - K) ≤
        (quadCount A B C (2 * (s - K) ^ 2) : ℝ) := by
      have h1 := (le_div_iff₀ (sq_pos_of_pos hsmK_pos)).mp
        (by linarith [(abs_le.mp (hlim (s - K) (by omega))).1] :
          I - C₀ / ((s - K : ℕ) : ℝ) ≤
            (quadCount A B C (2 * (s - K) ^ 2) : ℝ) / ((s - K : ℕ) : ℝ) ^ 2)
      rwa [show (I - C₀ / ((s - K : ℕ) : ℝ)) * ((s - K : ℕ) : ℝ) ^ 2 =
          I * ((s : ℝ) - K) ^ 2 - C₀ * ((s : ℝ) - K) by
        have := ne_of_gt hsmK_pos; field_simp; rw [Nat.cast_sub (by omega)]] at h1
    have hN_le : (2 * C₀ + 4 * K * I + 4 * K + 4) / ε + 2 * K + 4 < (s : ℝ) :=
      lt_of_lt_of_le hN (by exact_mod_cast le_max_left N (2 * K + 4))
    have hεs : 2 * C₀ + 4 * K * I + 4 * K + 4 < (s : ℝ) * ε :=
      (div_lt_iff₀ (by linarith)).mp (by linarith)
    have hK_le : (K : ℝ) ≤ (s : ℝ) / 2 := by
      linarith [show (2 * K + 4 : ℝ) ≤ s by exact_mod_cast le_max_right N (2 * K + 4)]
    rw [show I = 1 + ε by simp only [ε]; ring] at hq_ge hεs; have hε0 : 0 < ε := by linarith
    have h1 : (s : ℝ) ^ 2 + ε * (s : ℝ) ^ 2 - (2 * (1 + ε) * K + C₀) * s ≤
        (1 + ε) * ((s : ℝ) - K) ^ 2 - C₀ * ((s : ℝ) - K) := by
      nlinarith only [(show 0 ≤ (1 + ε) * (K : ℝ) ^ 2 by positivity),
        hK_le, hC₀, hs_pos, Nat.cast_nonneg (α := ℝ) K]
    nlinarith only [hloR, hq_ge, h1, hεs, hs_pos, hC₀, hε0, Nat.cast_nonneg (α := ℝ) K]

private theorem quadCount_eq_sum_y {A B C : ℤ} (hA : 0 < A) (hC : 0 < C)
    (hB : 0 ≤ B ∨ B ^ 2 < A * C) (s X Y : ℕ)
    (hX : ∀ x y : ℕ, A * (x : ℤ) ^ 2 + 2 * B * x * y + C * (y : ℤ) ^ 2 < 2 * (s : ℤ) ^ 2 → x < X)
    (hY : ∀ x y : ℕ, A * (x : ℤ) ^ 2 + 2 * B * x * y + C * (y : ℤ) ^ 2 < 2 * (s : ℤ) ^ 2 → y < Y) :
    quadCount A B C (2 * s ^ 2) =
      ∑ y ∈ Finset.range Y,
        ((Finset.range X).filter (fun x : ℕ =>
          A * (x : ℤ) ^ 2 + 2 * B * x * y + C * (y : ℤ) ^ 2 < 2 * (s : ℤ) ^ 2)).card := by
  rw [quadCount_eq_filter hA hC hB (2 * s ^ 2) X Y
    (fun x y h => hX x y (by push_cast at h; exact h))
    (fun x y h => hY x y (by push_cast at h; exact h))]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Finset.card_filter,
    Finset.sum_product_right]

private theorem sum_range_ceil_linear_approx {b s : ℝ} (hb : 0 ≤ b) (hs : 1 ≤ s) :
    |(∑ y ∈ Finset.range ⌈s * b⌉₊, (y : ℝ)) / s ^ 2 - b ^ 2 / 2| ≤ (b + 1) / s := by
  rcases eq_or_lt_of_le hb with rfl | hbpos
  · simp only [mul_zero, Nat.ceil_zero, Finset.range_zero, Finset.sum_empty, zero_div, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_self, abs_zero, zero_add, one_div,
      inv_nonneg]; linarith
  set x := s * b; set n := ⌈x⌉₊; have hs0 : 0 < s := by linarith
  have hx0 : 0 < x := mul_pos hs0 hbpos
  have hn_pos : (1 : ℝ) ≤ n := by exact_mod_cast Nat.ceil_pos.mpr hx0
  have hsum : (∑ y ∈ Finset.range n, (y : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have hZ := congrArg (Int.cast (R := ℝ)) (two_mul_sum_range_int n)
    push_cast at hZ; linarith
  have hn1 : x ≤ (n : ℝ) := Nat.le_ceil _
  have hn2 : (n : ℝ) < x + 1 := Nat.ceil_lt_add_one (le_of_lt hx0)
  have h1 : x * (x - 1) ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith only [hn1, hn_pos, hx0]
  have h2 : (n : ℝ) * ((n : ℝ) - 1) ≤ (x + 1) * x := by nlinarith only [hn2, hn_pos, hx0]
  rw [hsum, abs_le]; constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ (sq_pos_of_pos hs0)]; field_simp
    simp only [x] at h1; nlinarith only [h1, hs, hb]
  · rw [sub_le_iff_le_add, div_le_iff₀ (sq_pos_of_pos hs0)]; field_simp
    simp only [x] at h2; nlinarith only [h2, hs, hb]

private theorem quadForm_y_lt_ceil {A B C : ℤ} (hA : 0 < A) (hC : 0 < C) (hB : 0 ≤ B)
    {s : ℕ} (hs : 0 < s) (x y : ℕ)
    (h : A * (x : ℤ) ^ 2 + 2 * B * x * y + C * (y : ℤ) ^ 2 < 2 * (s : ℤ) ^ 2) :
    y < ⌈(s : ℝ) * √(2 / (C : ℝ))⌉₊ := by
  have hAR : (0 : ℝ) < A := Int.cast_pos.mpr hA; have hBR : (0 : ℝ) ≤ B := (by exact_mod_cast hB)
  have hCR : (0 : ℝ) < C := Int.cast_pos.mpr hC; have hs0 : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hR : (A : ℝ) * (x : ℝ) ^ 2 + 2 * B * x * y + C * (y : ℝ) ^ 2 < 2 * (s : ℝ) ^ 2 := by
    exact_mod_cast h
  have hCy : (C : ℝ) * (y : ℝ) ^ 2 < 2 * (s : ℝ) ^ 2 := by
    nlinarith only [hR, hAR, (show 0 ≤ (B : ℝ) * x * y by positivity), sq_nonneg (x : ℝ)]
  have hsq : (y : ℝ) ^ 2 < ((s : ℝ) * √(2 / (C : ℝ))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp; linarith
  have hrhs : 0 ≤ (s : ℝ) * √(2 / (C : ℝ)) := by positivity
  exact Nat.lt_ceil.mpr (by nlinarith only [hsq, hrhs, Nat.cast_nonneg (α := ℝ) y])

private theorem lt_succ_sqrt_sq (m : ℕ) : m < (Nat.sqrt m + 1) ^ 2 :=
  sq (Nat.sqrt m + 1) ▸ Nat.lt_succ_sqrt m

private theorem sqrt_sq_le (m : ℕ) : (Nat.sqrt m) ^ 2 ≤ m := sq (Nat.sqrt m) ▸ Nat.sqrt_le m

/-- In the parabolic regime `B > 0` and `B² = AC`, bijectivity forces `A = B = C = 1`. -/
theorem binaryQuadVal_parabolic_unit {A B C D E : ℤ} {f₀ : ℕ} {g : ℕ × ℕ → ℕ}
    (hbij : Function.Bijective g)
    (hg : ∀ x y : ℕ, binaryQuadVal A B C D E f₀ x y = 2 * (g (x, y) : ℤ))
    (hA : 0 < A) (hC : 0 < C) (hB : 0 < B) (hdisc : B ^ 2 = A * C) :
    A = 1 ∧ B = 1 ∧ C = 1 := by
  have hB1 : B = 1 := by
    by_contra hne; have hB2 : 2 ≤ B := by omega
    obtain ⟨K, hsand⟩ := quadCount_sandwich hbij hg hA hC (Or.inl (le_of_lt hB))
    set aN := A.toNat; set bN := B.toNat; have haZ : (aN : ℤ) = A := by omega
    have hbZ : (bN : ℤ) = B := by omega
    set R := 8 * K + 16 * aN + 16 * bN + 16; set s := R - K
    have hlo : s ^ 2 ≤ quadCount A B C (2 * R ^ 2) := by
      rw [show R = s + K by omega]; exact (hsand s (by omega)).2
    set N := Nat.sqrt (2 * aN * R ^ 2) + 1; set Y := N / bN + 1
    have hN_gt : 2 * aN * R ^ 2 < N ^ 2 := lt_succ_sqrt_sq (2 * aN * R ^ 2)
    have hN_le : (N - 1) ^ 2 ≤ 2 * aN * R ^ 2 := sqrt_sq_le (2 * aN * R ^ 2)
    set F := (Finset.range N ×ˢ Finset.range Y).filter (fun p => aN * p.1 + bN * p.2 < N)
    have hcov : ∀ x y : ℕ, A * (x : ℤ) ^ 2 + 2 * B * x * y + C * (y : ℤ) ^ 2 <
        ((2 * R ^ 2 : ℕ) : ℤ) → (x, y) ∈ F := fun x y hq => by
      have hid : (A * (x : ℤ) + B * y) ^ 2 =
          A * (A * (x : ℤ) ^ 2 + 2 * B * x * y + C * (y : ℤ) ^ 2) := by
        linear_combination ((y : ℤ) ^ 2) * hdisc
      have hsq : (A * x + B * y) ^ 2 < 2 * A * (R : ℤ) ^ 2 := by
        push_cast at hq; nlinarith only [hid, hA, hq]
      have hN_gtZ : 2 * A * (R : ℤ) ^ 2 < (N : ℤ) ^ 2 := by rw [← haZ]; exact_mod_cast hN_gt
      have hlinN : aN * x + bN * y < N := by
        have : (aN * x + bN * y) ^ 2 < N ^ 2 := by
          exact_mod_cast (show ((aN * x + bN * y : ℕ) : ℤ) ^ 2 < (N : ℤ) ^ 2 by
            push_cast; rw [haZ, hbZ]; exact hsq.trans hN_gtZ)
        nlinarith
      simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by nlinarith [show 1 ≤ aN by omega],
        Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega))⟩,
        hlinN⟩
    have hqc_le : quadCount A B C (2 * R ^ 2) ≤ F.card := by
      rw [quadCount_eq_filter hA hC (Or.inl (le_of_lt hB)) (2 * R ^ 2) N Y
        (fun x y h =>
          Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp (hcov x y h)).1).1)
        (fun x y h =>
          Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp (hcov x y h)).1).2)]
      exact Finset.card_le_card fun ⟨x, y⟩ hp => hcov x y (Finset.mem_filter.mp hp).2
    have hBY : B * (Y : ℤ) ≤ (N : ℤ) + B := by
      have : bN * (N / bN) ≤ N := Nat.mul_div_le N bN
      have : (bN : ℤ) * Y ≤ (N : ℤ) + bN := by
        exact_mod_cast (show bN * Y ≤ N + bN by simp only [Y]; nlinarith)
      rwa [hbZ] at this
    have hF_card : 2 * A * B * (F.card : ℤ) ≤ (N : ℤ) ^ 2 + (N + B) * (2 * A + B) := by
      have h1 : A * (F.card : ℤ) ≤ ∑ y ∈ Finset.range Y, ((N : ℤ) - B * y + A) := by
        rw [show F.card = ∑ y ∈ Finset.range Y,
            ((Finset.range N).filter (fun x => aN * x + bN * y < N)).card by
          simp only [F, Finset.card_filter, Finset.sum_product_right], Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun y hy => ?_
        by_cases hby : bN * y < N
        · have hsub : (Finset.range N).filter (fun x => aN * x + bN * y < N) ⊆
              Finset.range ((N - bN * y + aN - 1) / aN) := fun x hx => by
            simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
            refine Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le (by omega)).mpr ?_)
            have hmul_x : x.succ * aN = aN * x + aN := by rw [Nat.succ_eq_add_one]; ring
            omega
          have hleN := (Nat.mul_le_mul_left aN ((Finset.card_le_card hsub).trans_eq
            (Finset.card_range _))).trans
            ((Nat.mul_div_le (N - bN * y + aN - 1) aN).trans (Nat.sub_le _ 1))
          have hleZ : (aN : ℤ) * (((Finset.range N).filter (fun x => aN * x + bN * y < N)).card : ℤ)
              ≤ (N : ℤ) - (bN : ℤ) * y + aN := by omega
          rw [haZ, hbZ] at hleZ; exact hleZ
        · rw [Finset.filter_eq_empty_iff.mpr (fun x _ => by omega), Finset.card_empty,
            Nat.cast_zero, mul_zero]
          have hyY : (y : ℤ) + 1 ≤ Y := by exact_mod_cast Finset.mem_range.mp hy
          nlinarith only [hBY, hyY, hB, hA]
      have h2 : 2 * ∑ y ∈ Finset.range Y, ((N : ℤ) - B * y + A) =
          2 * (Y : ℤ) * (N + A) - B * (Y : ℤ) * (Y - 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum]
        linear_combination -B * two_mul_sum_range_int Y
      have hid : B * (2 * (Y : ℤ) * (N + A) - B * Y * (Y - 1)) =
          (N : ℤ) ^ 2 - (B * Y - N) ^ 2 + B * Y * (2 * A + B) := by ring
      nlinarith only [h1, h2, hBY, hid, hA, hB, sq_nonneg (B * (Y : ℤ) - N)]
    have hN_leZ : ((N : ℤ) - 1) ^ 2 ≤ 2 * A * (R : ℤ) ^ 2 := by
      have : ((N - 1 : ℕ) : ℤ) ^ 2 ≤ ((2 * aN * R ^ 2 : ℕ) : ℤ) := by exact_mod_cast hN_le
      push_cast at this; rw [Nat.cast_sub (by omega), haZ] at this; exact this
    have hN_lin : (N : ℤ) ≤ 2 * A * R + 1 := by
      have h2A : 2 * A * (R : ℤ) ^ 2 ≤ (2 * A * R) ^ 2 := by nlinarith only [hA, sq_nonneg (R : ℤ)]
      have h0 : (0 : ℤ) ≤ 2 * A * R := by nlinarith only [hA, Nat.cast_nonneg (α := ℤ) R]
      have h1 : (0 : ℤ) ≤ (N : ℤ) - 1 := by omega
      nlinarith only [hN_leZ, h2A, h0, h1]
    have hloZ : (s : ℤ) ^ 2 ≤ (F.card : ℤ) := by exact_mod_cast hlo.trans hqc_le
    have hsZ : (s : ℤ) = (R : ℤ) - K := by omega
    have hRZ : (R : ℤ) = 8 * K + 16 * A + 16 * B + 16 := by
      simp only [R]; push_cast; rw [haZ, hbZ]
    have hLHS : 4 * A * (s : ℤ) ^ 2 ≤ 2 * A * B * F.card := by
      have : 2 * (s : ℤ) ^ 2 ≤ B * F.card := by nlinarith only [hloZ, hB2, sq_nonneg (s : ℤ)]
      have := mul_le_mul_of_nonneg_left this (show (0 : ℤ) ≤ 2 * A by omega); linarith
    have h2s : (R : ℤ) ^ 2 ≤ 2 * (2 * (s : ℤ) ^ 2 - (R : ℤ) ^ 2) := by
      nlinarith only [hsZ, hRZ, hA, hB2, Nat.cast_nonneg (α := ℤ) K]
    have hAR2 : A * (R : ℤ) ^ 2 ≤ 2 * A * (2 * (s : ℤ) ^ 2 - (R : ℤ) ^ 2) := by
      have := mul_le_mul_of_nonneg_left h2s (le_of_lt hA); linarith
    have htail1 : (N : ℤ) ^ 2 ≤ 2 * A * (R : ℤ) ^ 2 + 4 * A * R + 1 := by
      nlinarith only [hN_leZ, hN_lin]
    have htail2 : 8 * (((N : ℤ) + B) * (2 * A + B)) ≤ 3 * A * (R : ℤ) ^ 2 := by
      have h1 : (N : ℤ) + B ≤ 3 * A * R := by
        nlinarith only [hN_lin, hRZ, hA, hB2, Nat.cast_nonneg (α := ℤ) K]
      have h2 : 8 * (2 * A + B) ≤ (R : ℤ) := by
        nlinarith only [hRZ, hA, hB2, Nat.cast_nonneg (α := ℤ) K]
      have h3 := mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ 8 * (2 * A + B) by omega)
      have h4 := mul_le_mul_of_nonneg_left h2 (show (0 : ℤ) ≤ 3 * A * R by
        nlinarith only [hRZ, hA, hB2, Nat.cast_nonneg (α := ℤ) K])
      linarith
    have htail3 : 4 * (4 * A * (R : ℤ) + 1) ≤ A * (R : ℤ) ^ 2 := by
      have h1 : 17 ≤ (R : ℤ) := by nlinarith only [hRZ, hA, hB2, Nat.cast_nonneg (α := ℤ) K]
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℤ) ≤ A * R by
        nlinarith only [hRZ, hA, hB2, Nat.cast_nonneg (α := ℤ) K])
      nlinarith only [h2, hA, h1]
    have hAR2_pos : 0 < A * (R : ℤ) ^ 2 :=
      mul_pos hA (sq_pos_of_pos (by nlinarith only [hRZ, hA, hB2, Nat.cast_nonneg (α := ℤ) K]))
    linarith
  subst hB1; exact ⟨by nlinarith, rfl, by nlinarith⟩

/-- In the hyperbolic regime `B > 0` and `AC < B²`, `binaryQuadVal` cannot double a bijection. -/
theorem binaryQuadVal_not_hyperbolic {A B C D E : ℤ} {f₀ : ℕ} {g : ℕ × ℕ → ℕ}
    (hbij : Function.Bijective g)
    (hg : ∀ x y : ℕ, binaryQuadVal A B C D E f₀ x y = 2 * (g (x, y) : ℤ))
    (hA : 0 < A) (hC : 0 < C) (hB : 0 < B) (hdisc : A * C < B ^ 2) : False := by
  have hB2 : 2 ≤ B := by nlinarith
  obtain ⟨K, hsand⟩ := quadCount_sandwich hbij hg hA hC (Or.inl (le_of_lt hB))
  set t := 2 * K + 4; set s := 10 * t - K
  have hlo : s ^ 2 ≤ quadCount A B C (2 * (10 * t) ^ 2) := by
    rw [show 10 * t = s + K by omega]; exact (hsand s (by omega)).2
  set S1 := (Finset.range (6 * t) ×ˢ Finset.range (15 * t)).filter
    (fun p => p.1 ≤ p.2 ∧ 3 * p.1 + 2 * p.2 < 30 * t)
  set S2 := S1.image Prod.swap
  have hlin32 : ∀ a b : ℕ, a ≤ b →
      (a : ℤ) ^ 2 + 4 * a * b + (b : ℤ) ^ 2 < 200 * (t : ℤ) ^ 2 → 3 * a + 2 * b < 30 * t :=
        fun a b hab hlt => by
    have habZ : (a : ℤ) ≤ b := by exact_mod_cast hab
    have h1 : 2 * (3 * (a : ℤ) + 2 * b) ^ 2 ≤ 9 * ((a : ℤ) ^ 2 + 4 * a * b + (b : ℤ) ^ 2) := by
      nlinarith only [habZ, Nat.cast_nonneg (α := ℤ) a, Nat.cast_nonneg (α := ℤ) b]
    exact_mod_cast (show 3 * (a : ℤ) + 2 * b < 30 * t by
      nlinarith only [h1, hlt, Nat.cast_nonneg (α := ℤ) a, Nat.cast_nonneg (α :=
        ℤ) b, Nat.cast_nonneg (α := ℤ) t])
  have hcov : ∀ x y : ℕ, A * (x : ℤ) ^ 2 + 2 * B * x * y + C * (y : ℤ) ^ 2 <
      ((2 * (10 * t) ^ 2 : ℕ) : ℤ) → (x, y) ∈ S1 ∪ S2 := fun x y hq => by
    have hbase : (x : ℤ) ^ 2 + 4 * x * y + (y : ℤ) ^ 2 < 200 * (t : ℤ) ^ 2 := by
      push_cast at hq
      nlinarith only [hA, hC, hB2, hq, show 0 ≤
        (x : ℤ) * y by positivity, sq_nonneg (x : ℤ), sq_nonneg (y : ℤ)]
    by_cases hxy : x ≤ y
    · have := hlin32 x y hxy hbase
      refine Finset.mem_union_left _ ?_
      simp only [S1, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    · have := hlin32 y x (by omega) (by linarith)
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(y, x), ?_, rfl⟩)
      simp only [S1, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  have hmem_bd : ∀ p ∈ S1 ∪ S2, p.1 < 15 * t ∧ p.2 < 15 * t := fun p hp => by
    rcases Finset.mem_union.mp hp with h1 | h2
    · simp only [S1, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1; omega
    · rcases Finset.mem_image.mp h2 with ⟨q, hq, rfl⟩
      simp only [S1, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
      dsimp only [Prod.swap]; omega
  have hqc_le : quadCount A B C (2 * (10 * t) ^ 2) ≤ (S1 ∪ S2).card := by
    rw [quadCount_eq_filter hA hC (Or.inl (le_of_lt hB)) (2 * (10 * t) ^ 2) (15 * t) (15 * t)
      (fun x y h => (hmem_bd (x, y) (hcov x y h)).1) (fun x y h => (hmem_bd (x, y) (hcov x y h)).2)]
    exact Finset.card_le_card fun ⟨x, y⟩ hp => hcov x y (Finset.mem_filter.mp hp).2
  have hS1_card : 2 * S1.card ≤ 90 * t ^ 2 + 27 * t := by
    have h1 : 2 * S1.card ≤ ∑ x ∈ Finset.range (6 * t), (30 * t + 2 - 5 * x) := by
      rw [show S1.card = ∑ x ∈ Finset.range (6 * t),
          ((Finset.range (15 * t)).filter (fun y => x ≤ y ∧ 3 * x + 2 * y < 30 * t)).card by
        simp only [S1, Finset.card_filter, Finset.sum_product], Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      have hx' := Finset.mem_range.mp hx
      have hle := (Finset.card_le_card (show (Finset.range (15 * t)).filter
          (fun y => x ≤ y ∧ 3 * x + 2 * y < 30 * t) ⊆ Finset.Ico x ((30 * t - 3 * x + 1) / 2) from
        fun y hy => by simp only [Finset.mem_filter, Finset.mem_range,
          Finset.mem_Ico] at hy ⊢; omega)).trans_eq
        (Nat.card_Ico _ _)
      omega
    have h2 : (∑ x ∈ Finset.range (6 * t), ((30 * t + 2 - 5 * x : ℕ) : ℤ)) =
      90 * (t : ℤ) ^ 2 + 27 * t := by
      rw [Finset.sum_congr rfl (fun x hx => by have := Finset.mem_range.mp hx; omega :
            ∀ x ∈ Finset.range (6 * t), ((30 * t + 2 - 5 * x : ℕ) : ℤ) =
              (30 * (t : ℤ) + 2) - 5 * x),
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
      have hsn := two_mul_sum_range_int (6 * t); push_cast at hsn ⊢; linarith
    have h1Z : (2 * S1.card : ℤ) ≤ ∑ x ∈ Finset.range (6 * t), ((30 * t + 2 - 5 * x : ℕ) : ℤ) := by
      exact_mod_cast h1
    exact_mod_cast (h1Z.trans (le_of_eq h2))
  have hunion : (S1 ∪ S2).card ≤ 2 * S1.card := by
    have hS2 : S2.card = S1.card := Finset.card_image_of_injective S1 Prod.swap_injective
    have := Finset.card_union_le S1 S2; omega
  have hfinalZ : (s : ℤ) ^ 2 ≤ 90 * (t : ℤ) ^ 2 + 27 * t := by
    exact_mod_cast hlo.trans (hqc_le.trans (hunion.trans hS1_card))
  have hsZ : (s : ℤ) = 10 * (t : ℤ) - K := by omega
  have htZ : (t : ℤ) = 2 * K + 4 := by simp only [t]; push_cast; ring
  nlinarith only [hsZ, hfinalZ, htZ, Nat.cast_nonneg (α := ℤ) K]

private theorem sin_cos_bounds_unit {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (x - x ^ 3 / 6 - x ^ 5 / 100 ≤ Real.sin x ∧ Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 100) ∧
    (1 - x ^ 2 / 2 - x ^ 4 * (5 / 96) ≤ Real.cos x ∧
      Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 * (5 / 96)) := by
  have habs : |x| ≤ 1 := by rwa [abs_of_nonneg hx0]
  have hs := abs_le.mp (Real.sin_bound habs); have hc := abs_le.mp (Real.cos_bound habs)
  rw [abs_of_nonneg hx0] at hs hc
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem no_elliptic_small_cot {D b : ℕ} (hb : 1 ≤ b) {sh zh : ℝ}
    (hD : √(D : ℝ) ≤ sh) (hzh : |√(D : ℝ) - Real.pi / 2| ≤ zh) (hzh1 : zh ≤ 1)
    (hineq : sh * (zh - zh ^ 3 / 6 + zh ^ 5 / 100) < 1 - zh ^ 2 / 2 - zh ^ 4 * (5 / 96))
    (heq : (b : ℝ) * Real.sin √(D : ℝ) = √(D : ℝ) * |Real.cos √(D : ℝ)|) : False := by
  set z := |√(D : ℝ) - Real.pi / 2|; have hz0 : 0 ≤ z := abs_nonneg _
  have hzh_pi : zh ≤ Real.pi / 2 := hzh1.trans (by linarith [Real.pi_gt_three])
  have hsin_nn : 0 ≤ Real.sin z :=
    Real.sin_nonneg_of_nonneg_of_le_pi hz0 (by linarith [Real.pi_pos])
  have hsin_eq : Real.sin √(D : ℝ) = Real.cos z := by
    by_cases h : √(D : ℝ) ≥ Real.pi / 2
    · rw [show z = √(D : ℝ) - Real.pi / 2 from abs_of_nonneg (by linarith), Real.cos_sub_pi_div_two]
    · have hz' : z = Real.pi / 2 - √(D : ℝ) := by
        simp only [z]; rw [abs_of_neg (by linarith)]; ring
      rw [hz', Real.cos_pi_div_two_sub]
  have hcos_eq : |Real.cos √(D : ℝ)| = Real.sin z := by
    by_cases h : √(D : ℝ) ≥ Real.pi / 2
    · have hz' : z = √(D : ℝ) - Real.pi / 2 := abs_of_nonneg (by linarith)
      rw [show Real.cos √(D : ℝ) = -Real.sin z by rw [hz', Real.sin_sub_pi_div_two]; ring,
        abs_neg, abs_of_nonneg hsin_nn]
    · have hz' : z = Real.pi / 2 - √(D : ℝ) := by
        simp only [z]; rw [abs_of_neg (by linarith)]; ring
      rw [show Real.cos √(D : ℝ) = Real.sin z by rw [hz', Real.sin_pi_div_two_sub],
        abs_of_nonneg hsin_nn]
  have hbd := sin_cos_bounds_unit (hz0.trans hzh) hzh1
  have hsin_le : Real.sin z ≤ Real.sin zh :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hzh_pi hzh
  have hcos_ge : Real.cos zh ≤ Real.cos z :=
    Real.cos_le_cos_of_nonneg_of_le_pi hz0 (by linarith [Real.pi_pos]) hzh
  have hcos_pos : 0 < Real.cos z := by
    have h1 : 0 ≤ zh - zh ^ 3 / 6 + zh ^ 5 / 100 := by
      linarith [hbd.1.2,
        Real.sin_nonneg_of_nonneg_of_le_pi (hz0.trans hzh) (by linarith [Real.pi_pos])]
    nlinarith only [hineq, hbd.2.1, hcos_ge, (Real.sqrt_nonneg _).trans hD, h1]
  have h1 : √(D : ℝ) * Real.sin z < Real.cos z :=
    calc √(D : ℝ) * Real.sin z ≤ sh * Real.sin zh :=
          mul_le_mul hD hsin_le hsin_nn ((Real.sqrt_nonneg _).trans hD)
      _ ≤ sh * (zh - zh ^ 3 / 6 + zh ^ 5 / 100) :=
          mul_le_mul_of_nonneg_left hbd.1.2 ((Real.sqrt_nonneg _).trans hD)
      _ < 1 - zh ^ 2 / 2 - zh ^ 4 * (5 / 96) := hineq
      _ ≤ Real.cos zh := hbd.2.1
      _ ≤ Real.cos z := hcos_ge
  rw [hsin_eq, hcos_eq] at heq
  nlinarith only [heq, h1, (by exact_mod_cast hb : (1 : ℝ) ≤ b), hcos_pos]

private theorem no_elliptic_large_cot {D b k : ℕ} {sl sh yl yh : ℝ}
    (hDl : sl ≤ √(D : ℝ)) (hDh : √(D : ℝ) ≤ sh)
    (hyl0 : 0 < yl) (hyl : yl ≤ Real.pi - √(D : ℝ)) (hyh : Real.pi - √(D : ℝ) ≤ yh) (hyh1 : yh ≤ 1)
    (hlo : (k : ℝ) * (yh - yh ^ 3 / 6 + yh ^ 5 / 100) < sl * (1 - yh ^ 2 / 2 - yh ^ 4 * (5 / 96)))
    (hhi : sh * (1 - yl ^ 2 / 2 + yl ^ 4 * (5 / 96)) <
      ((k + 1 : ℕ) : ℝ) * (yl - yl ^ 3 / 6 - yl ^ 5 / 100))
    (heq : (b : ℝ) * Real.sin √(D : ℝ) = √(D : ℝ) * (-Real.cos √(D : ℝ))) : False := by
  set y := Real.pi - √(D : ℝ); have hy0 : 0 < y := lt_of_lt_of_le hyl0 hyl
  have hyh_pi : yh ≤ Real.pi / 2 := hyh1.trans (by linarith [Real.pi_gt_three])
  have hs_pos : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy0 (by linarith [Real.pi_gt_three])
  have hbdl := sin_cos_bounds_unit (le_of_lt hyl0) (hyl.trans (hyh.trans hyh1))
  have hbdh := sin_cos_bounds_unit (le_of_lt (hyl0.trans_le (hyl.trans hyh))) hyh1
  have hsin_le_h := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hyh_pi hyh
  have hcos_ge_h :=
    Real.cos_le_cos_of_nonneg_of_le_pi (le_of_lt hy0) (by linarith [Real.pi_gt_three]) hyh
  have hsin_ge_l :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (hyh.trans hyh_pi) hyl
  have hcos_le_l :=
    Real.cos_le_cos_of_nonneg_of_le_pi (le_of_lt hyl0) (by linarith [Real.pi_gt_three]) hyl
  have hsl_pos : 0 ≤ sl := by
    have hsyh : 0 < Real.sin yh :=
      Real.sin_pos_of_pos_of_lt_pi (hyl0.trans_le (hyl.trans hyh)) (by linarith [Real.pi_gt_three])
    have h1 : 0 ≤ (k : ℝ) * (yh - yh ^ 3 / 6 + yh ^ 5 / 100) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith [hbdh.1.2, hsyh])
    have hyh2 : yh ^ 2 ≤ 1 := by nlinarith only [hyh1, hyl0, hyl, hyh]
    have hyh4 : yh ^ 4 ≤ 1 := by nlinarith only [hyh2, sq_nonneg yh]
    have h2 : 0 < 1 - yh ^ 2 / 2 - yh ^ 4 * (5 / 96) := by linarith
    nlinarith only [hlo, h1, h2]
  have hk_lt : (k : ℝ) * Real.sin y < √(D : ℝ) * Real.cos y :=
    calc (k : ℝ) * Real.sin y ≤ (k : ℝ) * Real.sin yh :=
      mul_le_mul_of_nonneg_left hsin_le_h (Nat.cast_nonneg _)
      _ ≤ (k : ℝ) * (yh - yh ^ 3 / 6 + yh ^ 5 / 100) :=
        mul_le_mul_of_nonneg_left hbdh.1.2 (Nat.cast_nonneg _)
      _ < sl * (1 - yh ^ 2 / 2 - yh ^ 4 * (5 / 96)) := hlo
      _ ≤ sl * Real.cos yh := mul_le_mul_of_nonneg_left hbdh.2.1 hsl_pos
      _ ≤ √(D : ℝ) * Real.cos y := mul_le_mul hDl hcos_ge_h
          (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hyh_pi⟩) (Real.sqrt_nonneg _)
  have hlt_k1 : √(D : ℝ) * Real.cos y < ((k + 1 : ℕ) : ℝ) * Real.sin y :=
    calc √(D : ℝ) * Real.cos y ≤ sh * Real.cos yl := mul_le_mul hDh hcos_le_l
          (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],
            hyh.trans hyh_pi⟩) ((Real.sqrt_nonneg _).trans hDh)
      _ ≤ sh * (1 - yl ^ 2 / 2 + yl ^ 4 * (5 / 96)) :=
        mul_le_mul_of_nonneg_left hbdl.2.2 ((Real.sqrt_nonneg _).trans hDh)
      _ < ((k + 1 : ℕ) : ℝ) * (yl - yl ^ 3 / 6 - yl ^ 5 / 100) := hhi
      _ ≤ ((k + 1 : ℕ) : ℝ) * Real.sin yl := mul_le_mul_of_nonneg_left hbdl.1.1 (Nat.cast_nonneg _)
      _ ≤ ((k + 1 : ℕ) : ℝ) * Real.sin y := mul_le_mul_of_nonneg_left hsin_ge_l (Nat.cast_nonneg _)
  rw [show Real.sin √(D : ℝ) = Real.sin y by rw [show √(D : ℝ) =
    Real.pi - y by ring, Real.sin_pi_sub],
    show -Real.cos √(D : ℝ) = Real.cos y by rw [show √(D : ℝ) =
      Real.pi - y by ring, Real.cos_pi_sub, neg_neg]] at heq
  have h1N : k < b := by exact_mod_cast (by nlinarith only [heq, hk_lt, hs_pos] : (k : ℝ) < b)
  have h2N : b < k + 1 := by
    exact_mod_cast (by nlinarith only [heq, hlt_k1, hs_pos] : (b : ℝ) < ((k + 1 : ℕ) : ℝ))
  omega

private theorem no_elliptic_trig_solution (D b : ℕ) (hD1 : 1 ≤ D) (hD9 : D ≤ 9) (hb : 1 ≤ b)
    (heq : (b : ℝ) * Real.sin √(D : ℝ) = √(D : ℝ) * |Real.cos √(D : ℝ)|) : False := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hle : ∀ (n : ℕ) (u : ℝ), 0 ≤ u → (n : ℝ) ≤ u ^ 2 → √(n : ℝ) ≤ u := fun n u hu h => by
    rw [← Real.sqrt_sq hu]; exact Real.sqrt_le_sqrt h
  have hge : ∀ (n : ℕ) (l : ℝ), 0 ≤ l → l ^ 2 ≤ (n : ℝ) → l ≤ √(n : ℝ) := fun n l hl h => by
    rw [← Real.sqrt_sq hl]; exact Real.sqrt_le_sqrt h
  have hneg : ∀ (n : ℕ), 5 ≤ n → n ≤ 9 →
      |Real.cos √(n : ℝ)| = -Real.cos √(n : ℝ) := fun n h5 h9 => by
    have h1 : (2 : ℝ) ≤ √(n : ℝ) :=
      hge n 2 (by norm_num) (by norm_num; exact_mod_cast (show 4 ≤ n by omega))
    have h2 : √(n : ℝ) ≤ 3 := hle n 3 (by norm_num) (by norm_num; exact_mod_cast h9)
    exact abs_of_neg (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith))
  interval_cases D
  · have h1 : √((1 : ℕ) : ℝ) = 1 := by simp
    exact no_elliptic_small_cot hb (sh := 1) (by rw [h1])
      (by rw [h1, abs_le]; constructor <;> linarith) (by norm_num : (0.5708 : ℝ) ≤ 1)
      (by norm_num) heq
  · have := hge 2 1.414 (by norm_num) (by norm_num)
    have h2 := hle 2 1.415 (by norm_num) (by norm_num)
    exact no_elliptic_small_cot hb h2 (by rw [abs_le]; constructor <;> linarith)
      (by norm_num : (0.1568 : ℝ) ≤ 1) (by norm_num) heq
  · have := hge 3 1.732 (by norm_num) (by norm_num)
    have h2 := hle 3 1.733 (by norm_num) (by norm_num)
    exact no_elliptic_small_cot hb h2 (by rw [abs_le]; constructor <;> linarith)
      (by norm_num : (0.1623 : ℝ) ≤ 1) (by norm_num) heq
  · have h4 : √((4 : ℕ) : ℝ) = 2 := by
      rw [Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact no_elliptic_small_cot hb (sh := 2) (by rw [h4])
      (by rw [h4, abs_le]; constructor <;> linarith) (by norm_num : (0.4293 : ℝ) ≤ 1)
      (by norm_num) heq
  · rw [hneg 5 (by omega) (by omega)] at heq
    have h1 := hge 5 2.236 (by norm_num) (by norm_num)
    have h2 := hle 5 2.237 (by norm_num) (by norm_num)
    exact no_elliptic_large_cot (k := 1) (yl := 0.9045) (yh := 0.9056) h1 h2 (by norm_num)
      (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) heq
  · rw [hneg 6 (by omega) (by omega)] at heq
    have h1 := hge 6 2.4494 (by norm_num) (by norm_num)
    have h2 := hle 6 2.4495 (by norm_num) (by norm_num)
    exact no_elliptic_large_cot (k := 2) (yl := 0.6920) (yh := 0.6922) h1 h2 (by norm_num)
      (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) heq
  · rw [hneg 7 (by omega) (by omega)] at heq
    have h1 := hge 7 2.6457 (by norm_num) (by norm_num)
    have h2 := hle 7 2.6458 (by norm_num) (by norm_num)
    exact no_elliptic_large_cot (k := 4) (yl := 0.4957) (yh := 0.4959) h1 h2 (by norm_num)
      (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) heq
  · rw [hneg 8 (by omega) (by omega)] at heq
    have h1 := hge 8 2.8284 (by norm_num) (by norm_num)
    have h2 := hle 8 2.8285 (by norm_num) (by norm_num)
    exact no_elliptic_large_cot (k := 8) (yl := 0.3130) (yh := 0.3132) h1 h2 (by norm_num)
      (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) heq
  · rw [hneg 9 (by omega) (by omega)] at heq
    have h9 : √((9 : ℕ) : ℝ) = 3 := by
      rw [Nat.cast_ofNat, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact no_elliptic_large_cot (k := 21) (sl := 3) (sh := 3) (yl := 0.1415) (yh := 0.1416)
      (by rw [h9]) (by rw [h9]) (by norm_num) (by rw [h9]; linarith) (by rw [h9]; linarith)
      (by norm_num) (by norm_num) (by norm_num) heq

private theorem elliptic_arc_eval {A B C : ℤ} (hA : 0 < A) (hC : 0 < C) (hdisc : B ^ 2 < A * C) :
    let D0 : ℝ := (A : ℝ) * C - B ^ 2
    let r : ℝ := √(2 * (A : ℝ) / D0)
    let v0 : ℝ := √(2 / (C : ℝ))
    (√D0 / A) * arcAntideriv r v0 =
      |(B : ℝ)| / (A * C) + (1 / √D0) * Real.arcsin (√(D0 / ((A : ℝ) * C))) ∧
    (√D0 / A) * arcAntideriv r r = Real.pi / (2 * √D0) := by
  intro D0 r v0
  have hAR : (0 : ℝ) < A := Int.cast_pos.mpr hA; have hCR : (0 : ℝ) < C := Int.cast_pos.mpr hC
  have hD0 : 0 < D0 := by simp only [D0]; exact_mod_cast (show 0 < A * C - B ^ 2 by omega)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr2 : r ^ 2 = 2 * (A : ℝ) / D0 := Real.sq_sqrt (by positivity)
  have hv02 : v0 ^ 2 = 2 / (C : ℝ) := Real.sq_sqrt (by positivity)
  have hvr_eq : v0 / r = √(D0 / ((A : ℝ) * C)) := by
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [div_pow, hv02, hr2, Real.sq_sqrt (by positivity)]; field_simp
  have hrv_nn : 0 ≤ r ^ 2 - v0 ^ 2 := by
    rw [hr2, hv02, sub_nonneg,
      div_le_div_iff₀ hCR hD0]; simp only [D0]; nlinarith [sq_nonneg (B : ℝ)]
  have hsq_diff : √(r ^ 2 - v0 ^ 2) = |(B : ℝ)| * √2 / √((C : ℝ) * D0) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hrv_nn, div_pow, mul_pow, sq_abs, hr2, hv02,
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sq_sqrt (by positivity)]
    field_simp; simp only [D0]; ring
  have hCsq := Real.sq_sqrt (le_of_lt hCR); have hDsq := Real.sq_sqrt (le_of_lt hD0)
  have h2sq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hneC : √(C : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hCR)
  have hneD : √D0 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD0)
  refine ⟨?_, ?_⟩
  · simp only [arcAntideriv]
    rw [hvr_eq, hsq_diff, hr2, show v0 = √2 / √(C : ℝ) from Real.sqrt_div (by norm_num) _,
      Real.sqrt_mul (le_of_lt hCR)]
    field_simp; ring_nf; rw [h2sq, hCsq, hDsq]; ring
  · have hrr : arcAntideriv r r = r ^ 2 * Real.pi / 4 := by
      simp only [arcAntideriv, sub_self, Real.sqrt_zero, mul_zero, zero_add,
        div_self (ne_of_gt hr_pos), Real.arcsin_one]; ring
    rw [hrr, hr2]; field_simp; ring_nf; rw [hDsq]

private theorem elliptic_area_eq_one {A B C D E : ℤ} {f₀ : ℕ} {g : ℕ × ℕ → ℕ}
    (hbij : Function.Bijective g)
    (hg : ∀ x y : ℕ, binaryQuadVal A B C D E f₀ x y = 2 * (g (x, y) : ℤ))
    (hA : 0 < A) (hC : 0 < C) (hdisc : B ^ 2 < A * C) :
    let D0 : ℝ := (A : ℝ) * C - B ^ 2
    (if 0 ≤ B then (1 / √D0) * Real.arcsin (√(D0 / ((A : ℝ) * C)))
     else (1 / √D0) * (Real.pi - Real.arcsin (√(D0 / ((A : ℝ) * C))))) = 1 := by
  intro D0
  have hAR : (0 : ℝ) < A := Int.cast_pos.mpr hA; have hCR : (0 : ℝ) < C := Int.cast_pos.mpr hC
  have hD0R : 0 < D0 := by simp only [D0]; exact_mod_cast (show 0 < A * C - B ^ 2 by omega)
  set r := √(2 * (A : ℝ) / D0); set v0 := √(2 / (C : ℝ))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hv0_pos : 0 < v0 := Real.sqrt_pos.mpr (by positivity)
  have hr2 : r ^ 2 = 2 * (A : ℝ) / D0 := Real.sq_sqrt (by positivity)
  have hv02 : v0 ^ 2 = 2 / (C : ℝ) := Real.sq_sqrt (by positivity)
  have hv0_le_r : v0 ≤ r := (sq_le_sq₀ (le_of_lt hv0_pos) (le_of_lt hr_pos)).mp <| by
    rw [hv02, hr2, div_le_div_iff₀ hCR hD0R]; simp only [D0]; nlinarith [sq_nonneg (B : ℝ)]
  obtain ⟨harc1, harc2⟩ := elliptic_arc_eval hA hC hdisc
  have hd_sq : ∀ (s y : ℕ), 1 ≤ s → (y : ℝ) < (s : ℝ) * r →
      ((s : ℝ) * (√D0 / A * √(r ^ 2 - ((y : ℝ) / s) ^ 2))) ^ 2 =
        (2 * (A : ℝ) * (s : ℝ) ^ 2 - D0 * (y : ℝ) ^ 2) / (A : ℝ) ^ 2 := fun s y hs hy => by
    have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
    have hsub : 0 ≤ r ^ 2 - ((y : ℝ) / s) ^ 2 := by
      have : (y : ℝ) / s ≤ r := (div_le_iff₀ hs0).mpr (by linarith)
      nlinarith only [this, div_nonneg (Nat.cast_nonneg (α := ℝ) y) (le_of_lt hs0), hr_pos]
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (le_of_lt hD0R), Real.sq_sqrt hsub, hr2]; field_simp
  have hquad_iff : ∀ (s y : ℕ) (hs : 1 ≤ s) (hy : (y : ℝ) < (s : ℝ) * r) (x : ℕ),
      (A * (x : ℤ) ^ 2 + 2 * B * x * y + C * (y : ℤ) ^ 2 < 2 * (s : ℤ) ^ 2) ↔
        (-(B : ℝ) / A * y - (s : ℝ) * (√D0 / A * √(r ^ 2 - ((y : ℝ) / s) ^ 2)) < (x : ℝ) ∧
        (x : ℝ) < -(B : ℝ) / A * y + (s : ℝ) * (√D0 / A * √(r ^ 2 - ((y : ℝ) / s) ^ 2))) :=
    fun s y hs hy x => by
      have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
      have hsub : 0 < r ^ 2 - ((y : ℝ) / s) ^ 2 := by
        have : (y : ℝ) / s < r := (div_lt_iff₀ hs0).mpr (by linarith)
        nlinarith only [this, div_nonneg (Nat.cast_nonneg (α := ℝ) y) (le_of_lt hs0), hr_pos]
      set d := (s : ℝ) * (√D0 / A * √(r ^ 2 - ((y : ℝ) / s) ^ 2))
      have hd_pos : 0 < d := by positivity
      have hAd : ((A : ℝ) * d) ^ 2 = 2 * A * (s : ℝ) ^ 2 - D0 * (y : ℝ) ^ 2 := by
        rw [mul_pow, hd_sq s y hs hy]; field_simp
      have h1 : (A * (x : ℤ) ^ 2 + 2 * B * x * y + C * (y : ℤ) ^ 2 < 2 * (s : ℤ) ^ 2) ↔
          ((A : ℝ) * x + B * y) ^ 2 < ((A : ℝ) * d) ^ 2 := by
        rw [hAd]; simp only [D0]; constructor <;> intro h
        · have hR : (A : ℝ) * (x : ℝ) ^ 2 + 2 * B * x * y + C * (y : ℝ) ^ 2 < 2 * (s : ℝ) ^ 2 := by
            exact_mod_cast h
          nlinarith only [hAR, hR]
        · exact_mod_cast (show (A : ℝ) * (x : ℝ) ^ 2 + 2 * B * x * y + C * (y : ℝ) ^ 2 <
            2 * (s : ℝ) ^ 2 by nlinarith only [hAR, h])
      rw [h1, sq_lt_sq, abs_of_pos (mul_pos hAR hd_pos), abs_lt]
      have hl : (A : ℝ) * (-(B : ℝ) / A * y - d) = -(B : ℝ) * y - A * d := by field_simp
      have hr' : (A : ℝ) * (-(B : ℝ) / A * y + d) = -(B : ℝ) * y + A * d := by field_simp
      constructor <;> (rintro ⟨ha, hb⟩; constructor <;> nlinarith only [ha, hb, hl, hr', hAR])
  have hsqrt_sc : ∀ (u : ℝ) (hu0 : 0 ≤ u) (hur : u ≤ r) (s : ℕ) (hs : 1 ≤ s),
      |((s : ℝ) * (√D0 / A * ∑ y ∈ Finset.range ⌈(s : ℝ) * u⌉₊, √(r ^ 2 - ((y : ℝ) / s) ^ 2))) /
          (s : ℝ) ^ 2 - (√D0 / A) * arcAntideriv r u| ≤ 4 * (√D0 / A) * r / s :=
            fun u hu0 hur s hs => by
    have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
    rw [show ((s : ℝ) * (√D0 / A * ∑ y ∈ Finset.range ⌈(s : ℝ) * u⌉₊, √(r ^ 2 -
      ((y : ℝ) / s) ^ 2))) /
        (s : ℝ) ^ 2 = √D0 / A * ((∑ y ∈ Finset.range ⌈(s : ℝ) * u⌉₊, √(r ^ 2 -
          ((y : ℝ) / s) ^ 2)) / s) by
      field_simp, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_left (sum_range_ceil_sqrt_approx hr_pos hu0 hur hs0)
      (by positivity)).trans (le_of_eq (by ring))
  refine area_eq_one_of_quadCount_approx hbij hg hA hC (Or.inr hdisc)
    ⟨12 * (√D0 / A) * r + |(B : ℝ)| / A * (v0 + 1) + (r + 1), by positivity, fun s hs => ?_⟩
  have hsR : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs; have hs0 : (0 : ℝ) < s := by linarith
  set Y0 := ⌈(s : ℝ) * v0⌉₊; set Y1 := ⌈(s : ℝ) * r⌉₊
  set X := ⌈(s : ℝ) * (|(B : ℝ)| / A * r + √D0 / A * r)⌉₊ + 1
  have hY0_le_Y1 : Y0 ≤ Y1 := Nat.ceil_mono (mul_le_mul_of_nonneg_left hv0_le_r (le_of_lt hs0))
  have hY_cov : ∀ x y : ℕ, A * (x : ℤ) ^ 2 + 2 * B * x * y + C * (y : ℤ) ^ 2 < 2 * (s : ℤ) ^ 2 →
      y < Y1 := fun x y h => by
    have hR : (A : ℝ) * (x : ℝ) ^ 2 + 2 * B * x * y + C * (y : ℝ) ^ 2 < 2 * (s : ℝ) ^ 2 := by
      exact_mod_cast h
    have hDy : D0 * (y : ℝ) ^ 2 < 2 * (A : ℝ) * (s : ℝ) ^ 2 := by
      simp only [D0]; nlinarith only [hAR, hR, sq_nonneg ((A : ℝ) * x + B * y)]
    have hsq : (y : ℝ) ^ 2 < ((s : ℝ) * r) ^ 2 := by rw [mul_pow, hr2]; field_simp; linarith
    exact Nat.lt_ceil.mpr (by
      nlinarith only [hsq, Nat.cast_nonneg (α := ℝ) y, mul_nonneg (le_of_lt hs0) (le_of_lt hr_pos)])
  have hu_X : ∀ y < Y1, -(B : ℝ) / A * y + (s : ℝ) * (√D0 / A * √(r ^ 2 - ((y : ℝ) / s) ^ 2)) ≤
      (X : ℝ) := fun y hy => by
    have hy1 := Nat.lt_ceil.mp hy
    have h1 : -(B : ℝ) / A * y ≤ (s : ℝ) * (|(B : ℝ)| / A * r) := by
      have h1a : -(B : ℝ) / A * y ≤ |(B : ℝ)| / A * y :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (neg_le_abs _) (le_of_lt hAR))
          (Nat.cast_nonneg _)
      exact h1a.trans (by
        rw [show (s : ℝ) * (|(B : ℝ)| / A * r) = |(B : ℝ)| / A * ((s : ℝ) * r) by ring]
        exact mul_le_mul_of_nonneg_left (le_of_lt hy1) (by positivity))
    have h2 : (s : ℝ) * (√D0 / A * √(r ^ 2 - ((y : ℝ) / s) ^ 2)) ≤ (s : ℝ) * (√D0 / A * r) := by
      have hsr : √(r ^ 2 - ((y : ℝ) / s) ^ 2) ≤ r :=
        (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((y : ℝ) / s)] :
          r ^ 2 - ((y : ℝ) / s) ^ 2 ≤ r ^ 2)).trans (by rw [Real.sqrt_sq (le_of_lt hr_pos)])
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsr (by positivity)) (le_of_lt hs0)
    have h3 : (s : ℝ) * (|(B : ℝ)| / A * r + √D0 / A * r) ≤ (X : ℝ) :=
      (Nat.le_ceil _).trans (by simp only [X]; push_cast; linarith)
    linarith
  have hX_cov : ∀ x y : ℕ, A * (x : ℤ) ^ 2 + 2 * B * x * y + C * (y : ℤ) ^ 2 < 2 * (s : ℤ) ^ 2 →
      x < X := fun x y h => by
    have hy1N := hY_cov x y h
    exact_mod_cast lt_of_lt_of_le ((hquad_iff s y hs (Nat.lt_ceil.mp hy1N) x).mp h).2 (hu_X y hy1N)
  have hY0_slice : ∀ y ∈ Finset.range Y0,
      (-(B : ℝ) / A * y + (s : ℝ) * (√D0 / A * √(r ^ 2 - ((y : ℝ) / s) ^ 2))) - 1 ≤
        (((Finset.range X).filter (fun x : ℕ =>
          A * (x : ℤ) ^ 2 + 2 * B * x * y + C * (y : ℤ) ^ 2 < 2 * (s : ℤ) ^ 2)).card : ℝ) ∧
      (((Finset.range X).filter (fun x : ℕ =>
          A * (x : ℤ) ^ 2 + 2 * B * x * y + C * (y : ℤ) ^ 2 < 2 * (s : ℤ) ^ 2)).card : ℝ) ≤
        (-(B : ℝ) / A * y + (s : ℝ) * (√D0 / A * √(r ^ 2 - ((y : ℝ) / s) ^ 2))) + 1 :=
          fun y hy => by
    have hy0 := Nat.lt_ceil.mp (Finset.mem_range.mp hy)
    have hy1N : y < Y1 := lt_of_lt_of_le (Finset.mem_range.mp hy) hY0_le_Y1
    have hy1 := Nat.lt_ceil.mp hy1N; set d := (s : ℝ) * (√D0 / A * √(r ^ 2 - ((y : ℝ) / s) ^ 2))
    have hCy2 : (C : ℝ) * (y : ℝ) ^ 2 < 2 * (s : ℝ) ^ 2 := by
      have hsq := pow_lt_pow_left₀ hy0 (Nat.cast_nonneg _) (by decide : 2 ≠ 0)
      rw [mul_pow, hv02] at hsq; have :=
        mul_lt_mul_of_pos_left hsq hCR; field_simp at this; linarith
    have habs : |-(B : ℝ) / A * y| < d := by
      have hsq : (-(B : ℝ) / A * y) ^ 2 < d ^ 2 := by
        rw [hd_sq s y hs hy1, mul_pow, div_pow, neg_sq, lt_div_iff₀ (sq_pos_of_pos hAR),
          show (B : ℝ) ^ 2 / (A : ℝ) ^ 2 * (y : ℝ) ^ 2 * (A : ℝ) ^ 2 =
            (B : ℝ) ^ 2 * (y : ℝ) ^ 2 by field_simp]
        simp only [D0]; nlinarith only [hAR, hCy2]
      have hd0 : 0 ≤ d := by positivity
      rw [← sq_abs] at hsq; nlinarith only [hsq, hd0, abs_nonneg (-(B : ℝ) / A * y)]
    have hfilt : (Finset.range X).filter (fun x : ℕ =>
        A * (x : ℤ) ^ 2 + 2 * B * x * y + C * (y : ℤ) ^ 2 < 2 * (s : ℤ) ^ 2) =
        (Finset.range X).filter (fun x : ℕ => (x : ℝ) < -(B : ℝ) / A * y + d) := by
      ext x; simp only [Finset.mem_filter, hquad_iff s y hs hy1 x, d]
      exact ⟨fun ⟨hx, h⟩ => ⟨hx, h.2⟩,
        fun ⟨hx, h2⟩ => ⟨hx, lt_of_lt_of_le (by linarith [(abs_lt.mp habs).2]) (Nat.cast_nonneg _),
          h2⟩⟩
    rw [hfilt]; have hc := card_range_lt_approx (by linarith [(abs_lt.mp habs).1]) (hu_X y hy1N)
    exact ⟨by linarith [hc.1], hc.2⟩
  have hY1div : (Y1 : ℝ) / (s : ℝ) ^ 2 ≤ (r + 1) / s := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (s : ℝ) * r by positivity)
    rw [div_le_div_iff₀ (sq_pos_of_pos hs0) hs0]; nlinarith only [this, hsR]
  have hlin : |((-(B : ℝ) / A) * ∑ y ∈ Finset.range Y0, (y : ℝ)) / (s : ℝ) ^ 2 -
      (-(B : ℝ) / A) * (v0 ^ 2 / 2)| ≤ |(B : ℝ)| / A * (v0 + 1) / s := by
    rw [mul_div_assoc, ← mul_sub, abs_mul, abs_div, abs_neg, abs_of_pos hAR]
    exact (mul_le_mul_of_nonneg_left (sum_range_ceil_linear_approx (le_of_lt hv0_pos) hsR)
      (by positivity)).trans (le_of_eq (by ring))
  have hr0 := hsqrt_sc v0 (le_of_lt hv0_pos) hv0_le_r s hs
  have hCeq : (12 * (√D0 / A) * r + |(B : ℝ)| / A * (v0 + 1) + (r + 1)) / s =
      3 * (4 * (√D0 / A) * r / s) + |(B : ℝ)| / A * (v0 + 1) / s + (r + 1) / s := by ring
  split_ifs with hB0
  · rw [quadCount_eq_sum_y hA hC (Or.inr hdisc) s X Y0 hX_cov
      (fun x y h => quadForm_y_lt_ceil hA hC hB0 (by omega) x y h), Nat.cast_sum]
    have hlo := div_le_div_of_nonneg_right (Finset.sum_le_sum fun y hy => (hY0_slice y hy).1)
      (sq_nonneg (s : ℝ))
    have hhi := div_le_div_of_nonneg_right (Finset.sum_le_sum fun y hy => (hY0_slice y hy).2)
      (sq_nonneg (s : ℝ))
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum] at hlo hhi
    have hY0div : (Y0 : ℝ) / (s : ℝ) ^ 2 ≤ (r + 1) / s :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hY0_le_Y1) (sq_nonneg _)).trans hY1div
    have hlim : -(B : ℝ) / A * (v0 ^ 2 / 2) + √D0 / A * arcAntideriv r v0 =
        1 / √D0 * Real.arcsin (√(D0 / ((A : ℝ) * C))) := by
      rw [harc1, hv02, abs_of_nonneg (by exact_mod_cast hB0 : (0 : ℝ) ≤ B)]
      simp only [D0]; field_simp; ring
    rw [sub_div, add_div] at hlo; rw [add_div, add_div] at hhi
    rw [abs_le] at hr0 hlin ⊢; rw [← hlim, hCeq]
    have h4 : 0 ≤ 4 * (√D0 / A) * r / s := by positivity
    constructor <;> linarith
  · push Not at hB0
    rw [quadCount_eq_sum_y hA hC (Or.inr hdisc) s X Y1 hX_cov hY_cov, Nat.cast_sum,
      ← Finset.sum_range_add_sum_Ico _ hY0_le_Y1]
    have hslice1 : ∀ y ∈ Finset.Ico Y0 Y1,
        (2 * ((s : ℝ) * (√D0 / A * √(r ^ 2 - ((y : ℝ) / s) ^ 2))) - 1) ≤
          (((Finset.range X).filter (fun x : ℕ =>
            A * (x : ℤ) ^ 2 + 2 * B * x * y + C * (y : ℤ) ^ 2 < 2 * (s : ℤ) ^ 2)).card : ℝ) ∧
        (((Finset.range X).filter (fun x : ℕ =>
            A * (x : ℤ) ^ 2 + 2 * B * x * y + C * (y : ℤ) ^ 2 < 2 * (s : ℤ) ^ 2)).card : ℝ) ≤
          (2 * ((s : ℝ) * (√D0 / A * √(r ^ 2 - ((y : ℝ) / s) ^ 2))) + 1) := fun y hy => by
      simp only [Finset.mem_Ico] at hy
      have hy0 : (s : ℝ) * v0 ≤ (y : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hy.1)
      have hy1 := Nat.lt_ceil.mp hy.2; set d := (s : ℝ) * (√D0 / A * √(r ^ 2 - ((y : ℝ) / s) ^ 2))
      have hu1_nn : 0 ≤ -(B : ℝ) / A * y - d := by
        have hCy2 : 2 * (s : ℝ) ^ 2 ≤ (C : ℝ) * (y : ℝ) ^ 2 := by
          have hsq : ((s : ℝ) * v0) ^ 2 ≤ (y : ℝ) ^ 2 := by
            nlinarith only [hy0, mul_nonneg (le_of_lt hs0) (le_of_lt hv0_pos)]
          rw [mul_pow, hv02] at hsq; have := mul_le_mul_of_nonneg_left hsq (le_of_lt hCR)
          field_simp at this; linarith
        have hsq : d ^ 2 ≤ (-(B : ℝ) / A * y) ^ 2 := by
          rw [hd_sq s y hs hy1, mul_pow, div_pow, neg_sq, div_le_iff₀ (sq_pos_of_pos hAR),
            show (B : ℝ) ^ 2 / (A : ℝ) ^ 2 * (y : ℝ) ^ 2 * (A : ℝ) ^ 2 =
              (B : ℝ) ^ 2 * (y : ℝ) ^ 2 by field_simp]
          simp only [D0]; nlinarith only [hAR, hCy2]
        have hBn : 0 ≤ -(B : ℝ) / A * y := by
          have : (0 : ℝ) < -(B : ℝ) := by exact_mod_cast (show 0 < -B by omega)
          positivity
        nlinarith only [hsq, hBn, show 0 ≤ d by positivity]
      have hfilt : (Finset.range X).filter (fun x : ℕ =>
          A * (x : ℤ) ^ 2 + 2 * B * x * y + C * (y : ℤ) ^ 2 < 2 * (s : ℤ) ^ 2) =
          (Finset.range X).filter (fun x : ℕ =>
            -(B : ℝ) / A * y - d < (x : ℝ) ∧ (x : ℝ) < -(B : ℝ) / A * y + d) := by
        ext x; simp only [Finset.mem_filter, hquad_iff s y hs hy1 x, d]
      rw [hfilt]; have hd0 : 0 ≤ d := by positivity
      have hcap := card_range_Ioo_approx hu1_nn (by linarith) (hu_X y hy.2)
      rwa [show (-(B : ℝ) / A * y + d) - (-(B : ℝ) / A * y - d) = 2 * d by ring] at hcap
    have hlo := div_le_div_of_nonneg_right
      (add_le_add (Finset.sum_le_sum fun y hy => (hY0_slice y hy).1)
        (Finset.sum_le_sum fun y hy => (hslice1 y hy).1)) (sq_nonneg (s : ℝ))
    have hhi := div_le_div_of_nonneg_right
      (add_le_add (Finset.sum_le_sum fun y hy => (hY0_slice y hy).2)
        (Finset.sum_le_sum fun y hy => (hslice1 y hy).2)) (sq_nonneg (s : ℝ))
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      Nat.card_Ico, nsmul_eq_mul, mul_one, ← Finset.mul_sum] at hlo hhi
    set S0 := ∑ y ∈ Finset.range Y0, √(r ^ 2 - ((y : ℝ) / s) ^ 2)
    set S1 := ∑ y ∈ Finset.range Y1, √(r ^ 2 - ((y : ℝ) / s) ^ 2)
    have hIco : ∑ y ∈ Finset.Ico Y0 Y1, √(r ^ 2 - ((y : ℝ) / s) ^ 2) = S1 - S0 := by
      linarith [Finset.sum_range_add_sum_Ico (fun y => √(r ^ 2 - ((y : ℝ) / s) ^ 2)) hY0_le_Y1]
    have hYsum : (Y0 : ℝ) + ((Y1 - Y0 : ℕ) : ℝ) = (Y1 : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le hY0_le_Y1
    have hr1 := hsqrt_sc r (le_of_lt hr_pos) le_rfl s hs
    have hlim : -(B : ℝ) / A * (v0 ^ 2 / 2) + 2 * (√D0 / A * arcAntideriv r r) -
        √D0 / A * arcAntideriv r v0 =
          1 / √D0 * (Real.pi - Real.arcsin (√(D0 / ((A : ℝ) * C)))) := by
      rw [harc1, harc2, hv02, abs_of_neg (by exact_mod_cast hB0 : (B : ℝ) < 0)]
      simp only [D0]; field_simp; ring
    rw [hIco] at hlo hhi
    set LHS := (∑ y ∈ Finset.range Y0, (((Finset.range X).filter (fun x : ℕ =>
          A * (x : ℤ) ^ 2 + 2 * B * x * y + C * (y : ℤ) ^ 2 < 2 * (s : ℤ) ^ 2)).card : ℝ) +
        ∑ y ∈ Finset.Ico Y0 Y1, (((Finset.range X).filter (fun x : ℕ =>
          A * (x : ℤ) ^ 2 + 2 * B * x * y + C * (y : ℤ) ^ 2 < 2 * (s : ℤ) ^ 2)).card : ℝ)) /
        (s : ℝ) ^ 2
    have hlo' : (-(B : ℝ) / A * ∑ y ∈ Finset.range Y0, (y : ℝ)) / (s : ℝ) ^ 2 +
        2 * (((s : ℝ) * (√D0 / A * S1)) / (s : ℝ) ^ 2) -
        ((s : ℝ) * (√D0 / A * S0)) / (s : ℝ) ^ 2 - (Y1 : ℝ) / (s : ℝ) ^ 2 ≤ LHS := by
      have heq : (-(B : ℝ) / A * ∑ y ∈ Finset.range Y0, (y : ℝ) + (s : ℝ) * (√D0 / A * S0) - Y0 +
          (2 * ((s : ℝ) * (√D0 / A * (S1 - S0))) - ((Y1 - Y0 : ℕ) : ℝ))) / (s : ℝ) ^ 2 =
          (-(B : ℝ) / A * ∑ y ∈ Finset.range Y0, (y : ℝ)) / (s : ℝ) ^ 2 +
          2 * (((s : ℝ) * (√D0 / A * S1)) / (s : ℝ) ^ 2) -
          ((s : ℝ) * (√D0 / A * S0)) / (s : ℝ) ^ 2 - (Y1 : ℝ) / (s : ℝ) ^ 2 := by
        rw [← hYsum]; ring
      rw [← heq]; exact hlo
    have hhi' : LHS ≤ (-(B : ℝ) / A * ∑ y ∈ Finset.range Y0, (y : ℝ)) / (s : ℝ) ^ 2 +
        2 * (((s : ℝ) * (√D0 / A * S1)) / (s : ℝ) ^ 2) -
        ((s : ℝ) * (√D0 / A * S0)) / (s : ℝ) ^ 2 + (Y1 : ℝ) / (s : ℝ) ^ 2 := by
      have heq : (-(B : ℝ) / A * ∑ y ∈ Finset.range Y0, (y : ℝ) + (s : ℝ) * (√D0 / A * S0) + Y0 +
          (2 * ((s : ℝ) * (√D0 / A * (S1 - S0))) + ((Y1 - Y0 : ℕ) : ℝ))) / (s : ℝ) ^ 2 =
          (-(B : ℝ) / A * ∑ y ∈ Finset.range Y0, (y : ℝ)) / (s : ℝ) ^ 2 +
          2 * (((s : ℝ) * (√D0 / A * S1)) / (s : ℝ) ^ 2) -
          ((s : ℝ) * (√D0 / A * S0)) / (s : ℝ) ^ 2 + (Y1 : ℝ) / (s : ℝ) ^ 2 := by
        rw [← hYsum]; ring
      rw [← heq]; exact hhi
    change |((s : ℝ) * (√D0 / A * S1)) / (s : ℝ) ^ 2 -
      (√D0 / A) * arcAntideriv r r| ≤ 4 * (√D0 / A) * r / s at hr1
    change |LHS - _| ≤ _
    rw [abs_le] at hr0 hr1 hlin ⊢; rw [← hlim, hCeq]; constructor <;> linarith

/-- In the elliptic regime `B² < AC` with `A, C > 0`, `binaryQuadVal` cannot double a bijection. -/
theorem binaryQuadVal_not_elliptic {A B C D E : ℤ} {f₀ : ℕ} {g : ℕ × ℕ → ℕ}
    (hbij : Function.Bijective g)
    (hg : ∀ x y : ℕ, binaryQuadVal A B C D E f₀ x y = 2 * (g (x, y) : ℤ))
    (hA : 0 < A) (hC : 0 < C) (hdisc : B ^ 2 < A * C) : False := by
  set D0 : ℕ := (A * C - B ^ 2).toNat
  have hD0_eq : (D0 : ℝ) = (A : ℝ) * C - B ^ 2 := by
    exact_mod_cast (show (D0 : ℤ) = A * C - B ^ 2 by omega)
  have hAR : (0 : ℝ) < A := Int.cast_pos.mpr hA; have hCR : (0 : ℝ) < C := Int.cast_pos.mpr hC
  have hD0R : (0 : ℝ) < D0 := Nat.cast_pos.mpr (by omega)
  have htheta_eq := elliptic_area_eq_one hbij hg hA hC hdisc
  dsimp only at htheta_eq; rw [← hD0_eq] at htheta_eq
  set θ := Real.arcsin (√((D0 : ℝ) / ((A : ℝ) * C)))
  have hD_le_AC : (D0 : ℝ) / ((A : ℝ) * C) ≤ 1 := by
    rw [div_le_one (by positivity), hD0_eq]; nlinarith [sq_nonneg (B : ℝ)]
  have hsin_θ : Real.sin θ = √((D0 : ℝ) / ((A : ℝ) * C)) :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg ((D0 : ℝ) / ((A : ℝ) * C))])
      (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hD_le_AC)
  have hcos_θ : Real.cos θ = |(B : ℝ)| / √((A : ℝ) * C) := by
    rw [Real.cos_arcsin]; apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by rw [Real.sq_sqrt (by positivity)]; linarith),
      Real.sq_sqrt (by positivity), div_pow, sq_abs, Real.sq_sqrt (by positivity), hD0_eq]
    field_simp; ring
  have hθ_pos : 0 < θ := Real.arcsin_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hθ_le : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hsqrt_val : √(D0 : ℝ) = if 0 ≤ B then θ else Real.pi - θ := by
    split_ifs with hB0 <;> simp only [hB0, ↓reduceIte] at htheta_eq <;>
      rwa [one_div, inv_mul_eq_one₀ (ne_of_gt (Real.sqrt_pos.mpr hD0R))] at htheta_eq
  have hB_ne : B ≠ 0 := by
    intro hB0; subst hB0; simp only [le_refl, ↓reduceIte] at hsqrt_val
    have hD_eq : (D0 : ℝ) / ((A : ℝ) * C) = 1 := by rw [hD0_eq]; field_simp; ring
    have hD0_sq : (D0 : ℝ) = (Real.pi / 2) ^ 2 := by
      rw [← Real.sq_sqrt (le_of_lt hD0R), hsqrt_val,
        show θ = Real.pi / 2 by simp only [θ, hD_eq, Real.sqrt_one, Real.arcsin_one]]
    have h1 : 2 < D0 := by exact_mod_cast (show (2 : ℝ) < D0 by nlinarith [hD0_sq, Real.pi_gt_d4])
    have h2 : D0 < 3 := by
      exact_mod_cast (show (D0 : ℝ) < 3 by nlinarith [hD0_sq, Real.pi_lt_d4, Real.pi_pos])
    omega
  have hD_le_9 : D0 ≤ 9 := by
    have hlt_pi : √(D0 : ℝ) < Real.pi := by rw [hsqrt_val]; split_ifs <;> linarith [Real.pi_pos]
    have hlt10 : D0 < 10 := by
      exact_mod_cast (show (D0 : ℝ) < 10 by
        rw [← Real.sq_sqrt (le_of_lt hD0R)]
        nlinarith [hlt_pi, Real.pi_lt_d4, Real.sqrt_nonneg (D0 : ℝ)])
    omega
  have hcot : (B.natAbs : ℝ) * Real.sin √(D0 : ℝ) = √(D0 : ℝ) * |Real.cos √(D0 : ℝ)| := by
    have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθ_le⟩
    have hsc : Real.sin √(D0 : ℝ) = Real.sin θ ∧ |Real.cos √(D0 : ℝ)| = Real.cos θ := by
      rw [hsqrt_val]; split_ifs
      · exact ⟨rfl, abs_of_nonneg hcos_nn⟩
      · rw [Real.sin_pi_sub, Real.cos_pi_sub, abs_neg]; exact ⟨rfl, abs_of_nonneg hcos_nn⟩
    rw [hsc.1, hsc.2, hsin_θ, hcos_θ, Real.sqrt_div (le_of_lt hD0R),
      show (B.natAbs : ℝ) = |(B : ℝ)| by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]]
    ring
  exact no_elliptic_trig_solution D0 B.natAbs (by omega) hD_le_9 (by omega) hcot

end PaperLib.BinaryQuadraticLattice
