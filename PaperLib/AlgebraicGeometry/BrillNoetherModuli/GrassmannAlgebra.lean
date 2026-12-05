module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.OfMap
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Rat.Cast.Order

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Formal Curve-Power Cohomology Algebra $H_g^{\otimes n}$

This module develops the formal graded-commutative rational cohomology algebra $H_g^{\otimes n}$
of the $n$-fold power $C^n$ of a genus-$g$ curve, used in the pure Euler-characteristic proof of
the Kempf–Kleiman–Laksov Brill–Noether existence theorem.

## Main declarations

* `AlgebraicGeometry.BrillNoetherModuli.BasisH`, `BasisH.deg`, `BasisH.mulCoeff`: $(2g + 2)$-element
  cohomology basis $\{1, e_a, f_a, X\}$ of $H_g$, cohomological degree, and structure constants.
* `AlgebraicGeometry.BrillNoetherModuli.CurvePowerCohom`, `CurvePowerCohom.EvenCohom`:
  graded-commutative algebra $H_g^{\otimes n}$ (`Ring`, `Module ℚ`) and its central even
  subalgebra (`CommRing`, `Algebra ℚ`), with Koszul structure constants `wordMulCoeff`.
* `CurvePowerCohom.xClass`, `CurvePowerCohom.gammaClass`, `CurvePowerCohom.diagClass`,
  `CurvePowerCohom.sClass`, `CurvePowerCohom.thetaClass`: point, Künneth cross, diagonal, sum,
  and theta classes in `EvenCohom g n`.
* `CurvePowerCohom.xClass_sq`, `CurvePowerCohom.xClass_mul_gammaClass_left`,
  `CurvePowerCohom.gammaClass_sq`, `CurvePowerCohom.gammaClass_mul_gammaClass_shared`:
  intersection-theoretic multiplication identities on $H_g^{\otimes n}$.
-/

@[expose] public section

namespace AlgebraicGeometry.BrillNoetherModuli

open scoped BigOperators

/-! ### Part 1: Basis and Graded-Commutative Algebra $H_g^{\otimes n}$ -/

/-- Basis of the formal rational cohomology algebra $H_g$ of a genus-$g$ curve. -/
inductive BasisH (g : ℕ) : Type
  /-- Unit basis class $1 \in H^0_g$. -/
  | one : BasisH g
  /-- First-half symplectic $1$-form basis class $e_a \in H^1_g$. -/
  | e : Fin g → BasisH g
  /-- Second-half symplectic $1$-form basis class $f_a \in H^1_g$. -/
  | f : Fin g → BasisH g
  /-- Fundamental top-degree class $X \in H^2_g$. -/
  | top : BasisH g
  deriving DecidableEq

namespace BasisH

variable {g : ℕ}

/-- Equivalence of `BasisH g` with `Option (Option (Fin g ⊕ Fin g))` for `Fintype`. -/
def equivOption (g : ℕ) : BasisH g ≃ Option (Option (Fin g ⊕ Fin g)) where
  toFun
    | one => none
    | top => some none
    | e a => some (some (Sum.inl a))
    | f a => some (some (Sum.inr a))
  invFun
    | none => one
    | some none => top
    | some (some (Sum.inl a)) => e a
    | some (some (Sum.inr a)) => f a
  left_inv b := by cases b <;> rfl
  right_inv x := by rcases x with _ | _ | (a | a) <;> rfl

/-- Canonical `Fintype` instance on the $(2g + 2)$-element basis `BasisH g`. -/
instance instFintype (g : ℕ) : Fintype (BasisH g) :=
  Fintype.ofEquiv _ (equivOption g).symm

/-- Cohomological degree in $H_g$: $0$ for `one`, $1$ for `e a` and `f a`, $2$ for `top`. -/
def deg : BasisH g → ℕ
  | one => 0
  | e _ => 1
  | f _ => 1
  | top => 2

/-- The unit class `BasisH.one` has cohomological degree $0$. -/
@[simp] lemma deg_one : (one : BasisH g).deg = 0 := rfl

/-- Each symplectic basis element `BasisH.e a` has cohomological degree $1$. -/
@[simp] lemma deg_e (a : Fin g) : (e a).deg = 1 := rfl

/-- Each dual symplectic basis element `BasisH.f a` has cohomological degree $1$. -/
@[simp] lemma deg_f (a : Fin g) : (f a).deg = 1 := rfl

/-- The top class `BasisH.top` has cohomological degree $2$. -/
@[simp] lemma deg_top : (top : BasisH g).deg = 2 := rfl

/-- Every basis element of $H_g$ has cohomological degree at most $2$. -/
lemma deg_le_two (x : BasisH g) : x.deg ≤ 2 := by
  cases x <;> simp [deg]

/-- Structure constants of $H_g$: `mulCoeff x y z` is the coefficient of `z` in `x * y`. -/
def mulCoeff : BasisH g → BasisH g → BasisH g → ℚ
  | one, y, z => if y = z then 1 else 0
  | x, one, z => if x = z then 1 else 0
  | e a, f b, top => if a = b then 1 else 0
  | f a, e b, top => if a = b then -1 else 0
  | _, _, _ => 0

/-- Left-unit structure constant in $H_g$. -/
@[simp] lemma mulCoeff_one_left (y z : BasisH g) :
    mulCoeff one y z = if y = z then 1 else 0 := rfl

/-- Right-unit structure constant in $H_g$. -/
@[simp] lemma mulCoeff_one_right (x z : BasisH g) :
    mulCoeff x one z = if x = z then 1 else 0 := by
  cases x <;> rfl

/-- Nonzero structure constants of $H_g$ preserve total cohomological degree. -/
lemma mulCoeff_ne_zero_deg {x y z : BasisH g} (h : mulCoeff x y z ≠ 0) :
    x.deg + y.deg = z.deg := by
  cases x <;> cases y <;> cases z <;> simp [mulCoeff, deg] at h ⊢

/-- Graded commutativity of the $H_g$ structure constants. -/
lemma mulCoeff_comm (x y z : BasisH g) :
    mulCoeff x y z = (-1 : ℚ) ^ (x.deg * y.deg) * mulCoeff y x z := by
  cases x <;> cases y <;> cases z <;> simp [mulCoeff, deg, eq_comm]

/-- Associativity of the $H_g$ multiplication structure constants. -/
lemma sum_mulCoeff_assoc (x y z w : BasisH g) :
    ∑ t : BasisH g, mulCoeff x y t * mulCoeff t z w =
      ∑ s : BasisH g, mulCoeff x s w * mulCoeff y z s := by
  by_cases hx : x = one
  · subst hx; simp [mulCoeff]
  by_cases hy : y = one
  · subst hy; simp [mulCoeff_one_right, mulCoeff_one_left]
  by_cases hz : z = one
  · subst hz; simp [mulCoeff_one_right]
  have hpos : ∀ a : BasisH g, a ≠ one → 1 ≤ a.deg := fun a ha ↦ by cases a <;> simp_all [deg]
  have hdeg : 3 ≤ x.deg + y.deg + z.deg := by
    have := hpos x hx; have := hpos y hy; have := hpos z hz; omega
  have hL : ∑ t : BasisH g, mulCoeff x y t * mulCoeff t z w = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by
      by_cases h1 : mulCoeff x y t = 0
      · simp [h1]
      · by_cases h2 : mulCoeff t z w = 0
        · simp [h2]
        · have := mulCoeff_ne_zero_deg h1; have := mulCoeff_ne_zero_deg h2; have := deg_le_two w
          omega
  have hR : ∑ s : BasisH g, mulCoeff x s w * mulCoeff y z s = 0 :=
    Finset.sum_eq_zero fun s _ ↦ by
      by_cases h1 : mulCoeff x s w = 0
      · simp [h1]
      · by_cases h2 : mulCoeff y z s = 0
        · simp [h2]
        · have := mulCoeff_ne_zero_deg h1; have := mulCoeff_ne_zero_deg h2; have := deg_le_two w
          omega
  rw [hL, hR]

end BasisH

/-- Total cohomological degree of a basis word `w : Fin n → BasisH g`. -/
def wordDeg {g n : ℕ} (w : Fin n → BasisH g) : ℕ :=
  ∑ i : Fin n, (w i).deg

/-- Every basis word of length `n` has total degree at most `2 * n`. -/
lemma wordDeg_le {g n : ℕ} (w : Fin n → BasisH g) : wordDeg w ≤ 2 * n := by
  calc wordDeg w = ∑ i : Fin n, (w i).deg := rfl
    _ ≤ ∑ _i : Fin n, 2 := Finset.sum_le_sum fun i _ ↦ (w i).deg_le_two
    _ = 2 * n := by simp [mul_comm]

/-- Koszul sign exponent for graded tensor product multiplication of two words. -/
def koszulExp {g n : ℕ} (u v : Fin n → BasisH g) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, if j < i then (u i).deg * (v j).deg else 0

/-- Koszul sign $(-1)^{\sum_{j < i} \deg(u_i)\deg(v_j)}$ for multiplying basis words `u` and `v`. -/
def koszulSign {g n : ℕ} (u v : Fin n → BasisH g) : ℚ :=
  (-1 : ℚ) ^ koszulExp u v

/-- Structure constant of the graded tensor product $H_g^{\otimes n}$. -/
def wordMulCoeff {g n : ℕ} (u v w : Fin n → BasisH g) : ℚ :=
  koszulSign u v * ∏ i : Fin n, BasisH.mulCoeff (u i) (v i) (w i)

/-- Nonzero word structure constants preserve factorwise cohomological degree. -/
lemma wordMulCoeff_ne_zero_deg {g n : ℕ} {u v w : Fin n → BasisH g}
    (h : wordMulCoeff u v w ≠ 0) (i : Fin n) :
    (u i).deg + (v i).deg = (w i).deg := by
  have hprod : ∏ j : Fin n, BasisH.mulCoeff (u j) (v j) (w j) ≠ 0 := right_ne_zero_of_mul h
  have hi : BasisH.mulCoeff (u i) (v i) (w i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)
  exact BasisH.mulCoeff_ne_zero_deg hi

/-- Nonzero word structure constants preserve total cohomological degree. -/
lemma wordMulCoeff_ne_zero_wordDeg {g n : ℕ} {u v w : Fin n → BasisH g}
    (h : wordMulCoeff u v w ≠ 0) :
    wordDeg u + wordDeg v = wordDeg w := by
  simp only [wordDeg, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ wordMulCoeff_ne_zero_deg h i

/-- Left additivity of the Koszul sign exponent under factorwise degree addition. -/
lemma koszulExp_add_left {g n : ℕ} {u v t w : Fin n → BasisH g}
    (ht : ∀ i, (u i).deg + (v i).deg = (t i).deg) :
    koszulExp t w = koszulExp u w + koszulExp v w := by
  simp only [koszulExp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · rw [← ht i, add_mul]
  · simp

/-- Right additivity of the Koszul sign exponent under factorwise degree addition. -/
lemma koszulExp_add_right {g n : ℕ} {u v w s : Fin n → BasisH g}
    (hs : ∀ i, (v i).deg + (w i).deg = (s i).deg) :
    koszulExp u s = koszulExp u v + koszulExp u w := by
  simp only [koszulExp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · rw [← hs j, mul_add]
  · simp

/-- Decomposition of `wordDeg u * wordDeg v` into off-diagonal Koszul exponents and diagonal sum. -/
lemma koszulExp_comm {g n : ℕ} (u v : Fin n → BasisH g) :
    koszulExp u v + koszulExp v u + ∑ i : Fin n, (u i).deg * (v i).deg =
      wordDeg u * wordDeg v := by
  have hswap : koszulExp v u =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then (u i).deg * (v j).deg else 0 := by
    rw [koszulExp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  have hdiag : ∑ i : Fin n, (u i).deg * (v i).deg =
      ∑ i : Fin n, ∑ j : Fin n, if i = j then (u i).deg * (v j).deg else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  rw [hswap, hdiag, koszulExp, wordDeg, wordDeg, Finset.sum_mul]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy j i with hlt | rfl | hgt
  · simp [hlt, hlt.not_gt, hlt.ne']
  · simp
  · simp [hgt, hgt.not_gt, hgt.ne]

private lemma neg_one_pow_eq_of_mod_two {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℚ) ^ a = (-1 : ℚ) ^ b := by
  rcases Nat.even_or_odd a with ha | ha
  · have hb : Even b := Nat.even_iff.mpr (by rw [← h]; exact Nat.even_iff.mp ha)
    rw [ha.neg_one_pow, hb.neg_one_pow]
  · have hb : Odd b := Nat.odd_iff.mpr (by rw [← h]; exact Nat.odd_iff.mp ha)
    rw [ha.neg_one_pow, hb.neg_one_pow]

/-- Graded commutativity of the word structure constants of $H_g^{\otimes n}$. -/
lemma wordMulCoeff_comm {g n : ℕ} (u v w : Fin n → BasisH g) :
    wordMulCoeff u v w = (-1 : ℚ) ^ (wordDeg u * wordDeg v) * wordMulCoeff v u w := by
  dsimp only [wordMulCoeff, koszulSign]
  have hprod : ∏ i : Fin n, BasisH.mulCoeff (u i) (v i) (w i) =
      (-1 : ℚ) ^ (∑ i : Fin n, (u i).deg * (v i).deg) *
        ∏ i : Fin n, BasisH.mulCoeff (v i) (u i) (w i) := by
    calc ∏ i : Fin n, BasisH.mulCoeff (u i) (v i) (w i)
        = ∏ i : Fin n, ((-1 : ℚ) ^ ((u i).deg * (v i).deg) *
            BasisH.mulCoeff (v i) (u i) (w i)) :=
          Finset.prod_congr rfl fun i _ ↦ BasisH.mulCoeff_comm (u i) (v i) (w i)
      _ = (∏ i : Fin n, (-1 : ℚ) ^ ((u i).deg * (v i).deg)) *
            ∏ i : Fin n, BasisH.mulCoeff (v i) (u i) (w i) := Finset.prod_mul_distrib
      _ = (-1 : ℚ) ^ (∑ i : Fin n, (u i).deg * (v i).deg) *
            ∏ i : Fin n, BasisH.mulCoeff (v i) (u i) (w i) := by rw [Finset.prod_pow_eq_pow_sum]
  rw [hprod, ← mul_assoc, ← pow_add, ← mul_assoc, ← pow_add]
  congr 1
  apply neg_one_pow_eq_of_mod_two
  have hc := koszulExp_comm u v
  omega

/-- Associativity of the word structure constants of $H_g^{\otimes n}$. -/
lemma sum_wordMulCoeff_assoc {g n : ℕ} (u v w z : Fin n → BasisH g) :
    ∑ t : Fin n → BasisH g, wordMulCoeff u v t * wordMulCoeff t w z =
      ∑ s : Fin n → BasisH g, wordMulCoeff u s z * wordMulCoeff v w s := by
  have hL : ∑ t : Fin n → BasisH g, wordMulCoeff u v t * wordMulCoeff t w z =
      (-1 : ℚ) ^ (koszulExp u v + koszulExp u w + koszulExp v w) *
        ∑ t : Fin n → BasisH g,
          ∏ i : Fin n, (BasisH.mulCoeff (u i) (v i) (t i) *
            BasisH.mulCoeff (t i) (w i) (z i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases ht : ∀ i, BasisH.mulCoeff (u i) (v i) (t i) ≠ 0
    · have hdeg : ∀ i, (u i).deg + (v i).deg = (t i).deg :=
        fun i ↦ BasisH.mulCoeff_ne_zero_deg (ht i)
      dsimp only [wordMulCoeff, koszulSign]
      rw [koszulExp_add_left hdeg, Finset.prod_mul_distrib]
      ring_nf
    · push Not at ht
      obtain ⟨i, hi⟩ := ht
      have h0 : ∏ j : Fin n, BasisH.mulCoeff (u j) (v j) (t j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hi
      have h0' : ∏ j : Fin n, (BasisH.mulCoeff (u j) (v j) (t j) *
          BasisH.mulCoeff (t j) (w j) (z j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      simp [wordMulCoeff, h0, h0']
  have hR : ∑ s : Fin n → BasisH g, wordMulCoeff u s z * wordMulCoeff v w s =
      (-1 : ℚ) ^ (koszulExp u v + koszulExp u w + koszulExp v w) *
        ∑ s : Fin n → BasisH g,
          ∏ i : Fin n, (BasisH.mulCoeff (u i) (s i) (z i) *
            BasisH.mulCoeff (v i) (w i) (s i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : ∀ i, BasisH.mulCoeff (v i) (w i) (s i) ≠ 0
    · have hdeg : ∀ i, (v i).deg + (w i).deg = (s i).deg :=
        fun i ↦ BasisH.mulCoeff_ne_zero_deg (hs i)
      dsimp only [wordMulCoeff, koszulSign]
      rw [koszulExp_add_right hdeg, Finset.prod_mul_distrib]
      ring_nf
    · push Not at hs
      obtain ⟨i, hi⟩ := hs
      have h0 : ∏ j : Fin n, BasisH.mulCoeff (v j) (w j) (s j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hi
      have h0' : ∏ j : Fin n, (BasisH.mulCoeff (u j) (s j) (z j) *
          BasisH.mulCoeff (v j) (w j) (s j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      simp [wordMulCoeff, h0, h0']
  rw [hL, hR]
  congr 1
  rw [← Fintype.prod_sum (fun i t ↦
      BasisH.mulCoeff (u i) (v i) t * BasisH.mulCoeff t (w i) (z i)),
    ← Fintype.prod_sum (fun i s ↦
      BasisH.mulCoeff (u i) s (z i) * BasisH.mulCoeff (v i) (w i) s)]
  exact Finset.prod_congr rfl fun i _ ↦ BasisH.sum_mulCoeff_assoc (u i) (v i) (w i) (z i)

/-- The formal graded-commutative rational cohomology algebra $H_g^{\otimes n}$ of $C^n$. -/
@[ext]
structure CurvePowerCohom (g n : ℕ) : Type where
  /-- Coefficient of each basis word `w : Fin n → BasisH g`. -/
  coeff : (Fin n → BasisH g) → ℚ

namespace CurvePowerCohom

variable {g n : ℕ}

/-- Canonical zero element of `CurvePowerCohom g n`. -/
instance : Zero (CurvePowerCohom g n) := ⟨⟨0⟩⟩

/-- Canonical coordinatewise addition on `CurvePowerCohom g n`. -/
instance : Add (CurvePowerCohom g n) := ⟨fun α β ↦ ⟨α.coeff + β.coeff⟩⟩

/-- Canonical coordinatewise negation on `CurvePowerCohom g n`. -/
instance : Neg (CurvePowerCohom g n) := ⟨fun α ↦ ⟨-α.coeff⟩⟩

/-- Canonical coordinatewise subtraction on `CurvePowerCohom g n`. -/
instance : Sub (CurvePowerCohom g n) := ⟨fun α β ↦ ⟨α.coeff - β.coeff⟩⟩

/-- Canonical rational scalar multiplication on `CurvePowerCohom g n`. -/
instance : SMul ℚ (CurvePowerCohom g n) := ⟨fun c α ↦ ⟨c • α.coeff⟩⟩

/-- Canonical integer scalar multiplication on `CurvePowerCohom g n`. -/
instance : SMul ℤ (CurvePowerCohom g n) := ⟨fun m α ↦ ⟨m • α.coeff⟩⟩

/-- Canonical natural-number scalar multiplication on `CurvePowerCohom g n`. -/
instance : SMul ℕ (CurvePowerCohom g n) := ⟨fun m α ↦ ⟨m • α.coeff⟩⟩

/-- Every basis coefficient of `0 : CurvePowerCohom g n` vanishes. -/
@[simp] lemma zero_coeff (w : Fin n → BasisH g) : (0 : CurvePowerCohom g n).coeff w = 0 := rfl

/-- Basis coefficient of a sum in `CurvePowerCohom g n`. -/
@[simp] lemma add_coeff (α β : CurvePowerCohom g n) (w : Fin n → BasisH g) :
    (α + β).coeff w = α.coeff w + β.coeff w := rfl

/-- Basis coefficient of a negation in `CurvePowerCohom g n`. -/
@[simp] lemma neg_coeff (α : CurvePowerCohom g n) (w : Fin n → BasisH g) :
    (-α).coeff w = -α.coeff w := rfl

/-- Basis coefficient of a difference in `CurvePowerCohom g n`. -/
@[simp] lemma sub_coeff (α β : CurvePowerCohom g n) (w : Fin n → BasisH g) :
    (α - β).coeff w = α.coeff w - β.coeff w := rfl

/-- Basis coefficient of a rational scalar multiple in `CurvePowerCohom g n`. -/
@[simp] lemma smul_coeff (c : ℚ) (α : CurvePowerCohom g n) (w : Fin n → BasisH g) :
    (c • α).coeff w = c * α.coeff w := rfl

/-- Canonical `AddCommGroup` structure on `CurvePowerCohom g n`. -/
instance : AddCommGroup (CurvePowerCohom g n) where
  add_assoc a b c := by ext w; simp [add_assoc]
  zero_add a := by ext w; simp
  add_zero a := by ext w; simp
  add_comm a b := by ext w; simp [add_comm]
  neg_add_cancel a := by ext w; simp
  sub_eq_add_neg a b := by ext w; simp [sub_eq_add_neg]
  nsmul := (· • ·)
  nsmul_zero a := by ext w; change (0 : ℕ) • a.coeff w = 0; simp
  nsmul_succ k a := by
    ext w; change (k + 1) • a.coeff w = k • a.coeff w + a.coeff w; simp [add_smul]
  zsmul := (· • ·)
  zsmul_zero' a := by ext w; change (0 : ℤ) • a.coeff w = 0; simp
  zsmul_succ' k a := by
    ext w; change ((k.succ : ℤ) • a.coeff w) = (k : ℤ) • a.coeff w + a.coeff w
    simp [add_smul]
  zsmul_neg' k a := by
    ext w
    change (Int.negSucc k • a.coeff w) = -((k + 1 : ℕ) • a.coeff w)
    rw [zsmul_eq_mul, nsmul_eq_mul]
    push_cast
    ring

/-- Canonical `ℚ`-module structure on `CurvePowerCohom g n`. -/
instance : Module ℚ (CurvePowerCohom g n) where
  one_smul a := by ext w; simp
  mul_smul r s a := by ext w; simp [mul_assoc]
  smul_zero r := by ext w; simp
  smul_add r a b := by ext w; simp [mul_add]
  add_smul r s a := by ext w; simp [add_mul]
  zero_smul a := by ext w; simp

/-- Basis coefficient of a finite sum in `CurvePowerCohom g n`. -/
lemma sum_coeff {ι : Type*} (s : Finset ι) (f : ι → CurvePowerCohom g n)
    (w : Fin n → BasisH g) :
    (∑ i ∈ s, f i).coeff w = ∑ i ∈ s, (f i).coeff w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Basis element indexed by a word `w : Fin n → BasisH g`. -/
def basis (w : Fin n → BasisH g) : CurvePowerCohom g n :=
  ⟨fun v ↦ if v = w then 1 else 0⟩

/-- Kronecker-delta coefficient formula for `basis w`. -/
@[simp] lemma basis_coeff (w v : Fin n → BasisH g) :
    (basis w).coeff v = if v = w then 1 else 0 := rfl

/-- The all-`one` basis word of length `n`. -/
def oneWord (g n : ℕ) : Fin n → BasisH g := fun _ ↦ BasisH.one

/-- The all-`top` basis word of length `n`. -/
def topWord (g n : ℕ) : Fin n → BasisH g := fun _ ↦ BasisH.top

/-- Canonical multiplicative unit `basis (oneWord g n)` of `CurvePowerCohom g n`. -/
instance : One (CurvePowerCohom g n) := ⟨basis (oneWord g n)⟩

/-- Canonical Koszul-signed multiplication on `CurvePowerCohom g n`. -/
instance : Mul (CurvePowerCohom g n) :=
  ⟨fun α β ↦ ⟨fun w ↦ ∑ u : Fin n → BasisH g, ∑ v : Fin n → BasisH g,
    α.coeff u * β.coeff v * wordMulCoeff u v w⟩⟩

/-- Coefficient expansion of a product in `CurvePowerCohom g n`. -/
lemma mul_coeff (α β : CurvePowerCohom g n) (w : Fin n → BasisH g) :
    (α * β).coeff w = ∑ u : Fin n → BasisH g, ∑ v : Fin n → BasisH g,
      α.coeff u * β.coeff v * wordMulCoeff u v w := rfl

/-- Coefficient formula for the unit element `1 : CurvePowerCohom g n`. -/
lemma one_coeff (w : Fin n → BasisH g) :
    (1 : CurvePowerCohom g n).coeff w = if w = oneWord g n then 1 else 0 := rfl

/-- Left-unit identity for the word structure constants `wordMulCoeff`. -/
lemma wordMulCoeff_one_left (v w : Fin n → BasisH g) :
    wordMulCoeff (oneWord g n) v w = if v = w then 1 else 0 := by
  dsimp only [wordMulCoeff, koszulSign, koszulExp, oneWord]
  simp only [BasisH.deg_one, zero_mul, ite_self, Finset.sum_const_zero, pow_zero, one_mul,
    BasisH.mulCoeff_one_left]
  by_cases h : v = w
  · subst h; simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ w i := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Right-unit identity for the word structure constants `wordMulCoeff`. -/
lemma wordMulCoeff_one_right (u w : Fin n → BasisH g) :
    wordMulCoeff u (oneWord g n) w = if u = w then 1 else 0 := by
  dsimp only [wordMulCoeff, koszulSign, koszulExp, oneWord]
  simp only [BasisH.deg_one, mul_zero, ite_self, Finset.sum_const_zero, pow_zero, one_mul,
    BasisH.mulCoeff_one_right]
  by_cases h : u = w
  · subst h; simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ w i := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Canonical associative unital `Ring` structure on `CurvePowerCohom g n`. -/
instance : Ring (CurvePowerCohom g n) where
  mul_assoc a b c := by
    ext z
    simp only [mul_coeff, Finset.sum_mul, Finset.mul_sum]
    have hL :
        ∑ t : Fin n → BasisH g, ∑ w : Fin n → BasisH g,
          ∑ u : Fin n → BasisH g, ∑ v : Fin n → BasisH g,
            a.coeff u * b.coeff v * wordMulCoeff u v t * c.coeff w * wordMulCoeff t w z =
        ∑ u : Fin n → BasisH g, ∑ v : Fin n → BasisH g, ∑ w : Fin n → BasisH g,
          a.coeff u * b.coeff v * c.coeff w *
            ∑ t : Fin n → BasisH g, wordMulCoeff u v t * wordMulCoeff t w z := by
      rw [Finset.sum_comm]
      calc ∑ w, ∑ t, ∑ u, ∑ v,
              a.coeff u * b.coeff v * wordMulCoeff u v t * c.coeff w * wordMulCoeff t w z
          = ∑ w, ∑ u, ∑ v, ∑ t,
              a.coeff u * b.coeff v * wordMulCoeff u v t * c.coeff w * wordMulCoeff t w z := by
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
        _ = ∑ u, ∑ v, ∑ w, ∑ t,
              a.coeff u * b.coeff v * wordMulCoeff u v t * c.coeff w * wordMulCoeff t w z := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
              Finset.sum_congr rfl fun w _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun t _ ↦ by ring
    have hR :
        ∑ u : Fin n → BasisH g, ∑ s : Fin n → BasisH g,
          ∑ v : Fin n → BasisH g, ∑ w : Fin n → BasisH g,
            a.coeff u * (b.coeff v * c.coeff w * wordMulCoeff v w s) * wordMulCoeff u s z =
        ∑ u : Fin n → BasisH g, ∑ v : Fin n → BasisH g, ∑ w : Fin n → BasisH g,
          a.coeff u * b.coeff v * c.coeff w *
            ∑ s : Fin n → BasisH g, wordMulCoeff u s z * wordMulCoeff v w s := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_comm]
      calc ∑ v, ∑ s, ∑ w,
              a.coeff u * (b.coeff v * c.coeff w * wordMulCoeff v w s) * wordMulCoeff u s z
          = ∑ v, ∑ w, ∑ s,
              a.coeff u * (b.coeff v * c.coeff w * wordMulCoeff v w s) * wordMulCoeff u s z :=
            Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hL, hR]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
      Finset.sum_congr rfl fun w _ ↦ congrArg _ (sum_wordMulCoeff_assoc u v w z)
  one_mul a := by ext w; simp [mul_coeff, one_coeff, wordMulCoeff_one_left]
  mul_one a := by ext w; simp [mul_coeff, one_coeff, wordMulCoeff_one_right]
  left_distrib a b c := by
    ext w
    simp only [mul_coeff, add_coeff, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
  right_distrib a b c := by
    ext w
    simp only [mul_coeff, add_coeff, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
  zero_mul a := by ext w; simp [mul_coeff]
  mul_zero a := by ext w; simp [mul_coeff]

/-- Left scalar-multiplication associativity in `CurvePowerCohom g n`. -/
lemma smul_mul_assoc (c : ℚ) (α β : CurvePowerCohom g n) :
    (c • α) * β = c • (α * β) := by
  ext w
  simp only [mul_coeff, smul_coeff, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring

/-- Right scalar-multiplication commutativity in `CurvePowerCohom g n`. -/
lemma mul_smul_comm (c : ℚ) (α β : CurvePowerCohom g n) :
    α * (c • β) = c • (α * β) := by
  ext w
  simp only [mul_coeff, smul_coeff, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring

/-- Product of two basis elements evaluates to the word structure constant `wordMulCoeff`. -/
lemma basis_mul_coeff (u v w : Fin n → BasisH g) :
    (basis u * basis v).coeff w = wordMulCoeff u v w := by
  simp [mul_coeff, basis_coeff]

/-- Nontriviality witness: `1 ≠ 0` in `CurvePowerCohom g n` for all `g` and `n`. -/
theorem curvePowerCohom_one_ne_zero (g n : ℕ) : (1 : CurvePowerCohom g n) ≠ 0 := by
  intro h
  have h1 : ((1 : CurvePowerCohom g n).coeff (oneWord g n)) = 0 := by rw [h]; rfl
  simp [one_coeff] at h1

/-- Predicate that an element is supported exclusively on words of even total degree. -/
def IsEven (α : CurvePowerCohom g n) : Prop :=
  ∀ w : Fin n → BasisH g, wordDeg w % 2 = 1 → α.coeff w = 0

/-- Definitional unfolding of `CurvePowerCohom.IsEven`. -/
lemma isEven_def (α : CurvePowerCohom g n) :
    α.IsEven = ∀ w : Fin n → BasisH g, wordDeg w % 2 = 1 → α.coeff w = 0 := rfl

/-- Characterization of `CurvePowerCohom.IsEven` in terms of vanishing on odd-degree words. -/
lemma isEven_iff (α : CurvePowerCohom g n) :
    α.IsEven ↔ ∀ w : Fin n → BasisH g, wordDeg w % 2 = 1 → α.coeff w = 0 := Iff.rfl

/-- Predicate that an element is homogeneous of total degree `d`. -/
def IsHomog (d : ℕ) (α : CurvePowerCohom g n) : Prop :=
  ∀ w : Fin n → BasisH g, wordDeg w ≠ d → α.coeff w = 0

/-- Definitional unfolding of `CurvePowerCohom.IsHomog`. -/
lemma isHomog_def (d : ℕ) (α : CurvePowerCohom g n) :
    α.IsHomog d = ∀ w : Fin n → BasisH g, wordDeg w ≠ d → α.coeff w = 0 := rfl

/-- Characterization of `CurvePowerCohom.IsHomog` in terms of support in degree `d`. -/
lemma isHomog_iff (d : ℕ) (α : CurvePowerCohom g n) :
    α.IsHomog d ↔ ∀ w : Fin n → BasisH g, wordDeg w ≠ d → α.coeff w = 0 := Iff.rfl

/-- Negative witness: `1 : CurvePowerCohom g n` is not homogeneous of degree `1`. -/
lemma not_isHomog_one_one : ¬ (1 : CurvePowerCohom g n).IsHomog 1 := fun h ↦ by
  have h0 := h (oneWord g n) (by simp [wordDeg, oneWord])
  simp [one_coeff] at h0

/-- Every homogeneous element of even degree is even. -/
lemma isEven_of_isHomog_even {d : ℕ} (hd : d % 2 = 0) {α : CurvePowerCohom g n}
    (hα : α.IsHomog d) : α.IsEven := fun w hw ↦ hα w (by omega)

/-- Zero is even in `CurvePowerCohom g n`. -/
lemma isEven_zero : (0 : CurvePowerCohom g n).IsEven := fun _ _ ↦ rfl

/-- The unit `1 : CurvePowerCohom g n` is even. -/
lemma isEven_one : (1 : CurvePowerCohom g n).IsEven := by
  intro w hw
  rw [one_coeff, ite_eq_right]
  rintro rfl
  simp [wordDeg, oneWord] at hw

/-- The sum of two even elements is even. -/
lemma isEven_add {α β : CurvePowerCohom g n} (hα : α.IsEven) (hβ : β.IsEven) :
    (α + β).IsEven := fun w hw ↦ by simp [hα w hw, hβ w hw]

/-- The negation of an even element is even. -/
lemma isEven_neg {α : CurvePowerCohom g n} (hα : α.IsEven) : (-α).IsEven :=
  fun w hw ↦ by simp [hα w hw]

/-- Every rational scalar multiple of an even element is even. -/
lemma isEven_smul (c : ℚ) {α : CurvePowerCohom g n} (hα : α.IsEven) : (c • α).IsEven :=
  fun w hw ↦ by simp [hα w hw]

/-- The product of two even elements is even. -/
lemma isEven_mul {α β : CurvePowerCohom g n} (hα : α.IsEven) (hβ : β.IsEven) :
    (α * β).IsEven := by
  intro w hw
  rw [mul_coeff]
  refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
  by_cases hmul : wordMulCoeff u v w = 0
  · simp [hmul]
  · have hdeg := wordMulCoeff_ne_zero_wordDeg hmul
    rcases Nat.mod_two_eq_zero_or_one (wordDeg u) with hu | hu
    · have hv : wordDeg v % 2 = 1 := by omega
      simp [hβ v hv]
    · simp [hα u hu]

/-- Zero is homogeneous of every degree `d`. -/
lemma isHomog_zero (d : ℕ) : (0 : CurvePowerCohom g n).IsHomog d := fun _ _ ↦ rfl

/-- The sum of two degree-`d` homogeneous elements is homogeneous of degree `d`. -/
lemma isHomog_add {d : ℕ} {α β : CurvePowerCohom g n}
    (hα : α.IsHomog d) (hβ : β.IsHomog d) : (α + β).IsHomog d :=
  fun w hw ↦ by simp [hα w hw, hβ w hw]

/-- The negation of a degree-`d` homogeneous element is homogeneous of degree `d`. -/
lemma isHomog_neg {d : ℕ} {α : CurvePowerCohom g n} (hα : α.IsHomog d) : (-α).IsHomog d :=
  fun w hw ↦ by simp [hα w hw]

/-- The difference of two degree-`d` homogeneous elements is homogeneous of degree `d`. -/
lemma isHomog_sub {d : ℕ} {α β : CurvePowerCohom g n}
    (hα : α.IsHomog d) (hβ : β.IsHomog d) : (α - β).IsHomog d :=
  fun w hw ↦ by simp [hα w hw, hβ w hw]

/-- Every rational scalar multiple of a degree-`d` homogeneous element has degree `d`. -/
lemma isHomog_smul {d : ℕ} (c : ℚ) {α : CurvePowerCohom g n} (hα : α.IsHomog d) :
    (c • α).IsHomog d := fun w hw ↦ by simp [hα w hw]

/-- A finite sum of degree-`d` homogeneous elements is homogeneous of degree `d`. -/
lemma isHomog_sum {ι : Type*} {d : ℕ} (s : Finset ι) (f : ι → CurvePowerCohom g n)
    (hf : ∀ i ∈ s, (f i).IsHomog d) : (∑ i ∈ s, f i).IsHomog d := by
  intro w hw
  rw [sum_coeff]
  exact Finset.sum_eq_zero fun i hi ↦ hf i hi w hw

/-- Multiplication adds degrees of homogeneous elements. -/
lemma isHomog_mul {d₁ d₂ : ℕ} {α β : CurvePowerCohom g n}
    (hα : α.IsHomog d₁) (hβ : β.IsHomog d₂) : (α * β).IsHomog (d₁ + d₂) := by
  intro w hw
  rw [mul_coeff]
  refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
  by_cases hmul : wordMulCoeff u v w = 0
  · simp [hmul]
  · have hdeg := wordMulCoeff_ne_zero_wordDeg hmul
    by_cases hu : wordDeg u = d₁
    · have hv : wordDeg v ≠ d₂ := by omega
      simp [hβ v hv]
    · simp [hα u hu]

/-- Any homogeneous element of degree strictly greater than `2 * n` vanishes. -/
lemma isHomog_eq_zero_of_gt {d : ℕ} (hd : 2 * n < d) {α : CurvePowerCohom g n}
    (hα : α.IsHomog d) : α = 0 := by
  ext w
  exact hα w (ne_of_lt (lt_of_le_of_lt (wordDeg_le w) hd))

/-- Even elements lie in the center of `CurvePowerCohom g n`. -/
lemma mul_comm_of_isEven {α : CurvePowerCohom g n} (hα : α.IsEven) (β : CurvePowerCohom g n) :
    α * β = β * α := by
  ext w
  rw [mul_coeff, mul_coeff, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rcases Nat.mod_two_eq_zero_or_one (wordDeg u) with hu | hu
  · rw [wordMulCoeff_comm u v w]
    have heven : Even (wordDeg u * wordDeg v) := Even.mul_right (Nat.even_iff.mpr hu) _
    rw [heven.neg_one_pow, one_mul]
    ring
  · simp [hα u hu]

/-- Any two homogeneous elements of degree $1$ anticommute in `CurvePowerCohom g n`. -/
lemma mul_anticomm_of_isHomog_one {α β : CurvePowerCohom g n}
    (hα : α.IsHomog 1) (hβ : β.IsHomog 1) : α * β = -(β * α) := by
  ext w
  rw [neg_coeff, mul_coeff, mul_coeff, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : wordDeg u = 1
  · by_cases hv : wordDeg v = 1
    · rw [wordMulCoeff_comm u v w, hu, hv]
      ring
    · simp [hβ v hv]
  · simp [hα u hu]

/-- The central commutative subalgebra of even-degree elements in $H_g^{\otimes n}$. -/
@[ext]
structure EvenCohom (g n : ℕ) : Type where
  /-- Underlying element of `CurvePowerCohom g n`. -/
  val : CurvePowerCohom g n
  /-- Even-degree support condition. -/
  even : val.IsEven

namespace EvenCohom

/-- Canonical zero element of `EvenCohom g n`. -/
instance : Zero (EvenCohom g n) := ⟨⟨0, isEven_zero⟩⟩

/-- Canonical unit element of `EvenCohom g n`. -/
instance : One (EvenCohom g n) := ⟨⟨1, isEven_one⟩⟩

/-- Canonical addition on `EvenCohom g n`. -/
instance : Add (EvenCohom g n) := ⟨fun a b ↦ ⟨a.val + b.val, isEven_add a.even b.even⟩⟩

/-- Canonical negation on `EvenCohom g n`. -/
instance : Neg (EvenCohom g n) := ⟨fun a ↦ ⟨-a.val, isEven_neg a.even⟩⟩

/-- Canonical subtraction on `EvenCohom g n`. -/
instance : Sub (EvenCohom g n) :=
  ⟨fun a b ↦ ⟨a.val - b.val, sub_eq_add_neg a.val b.val ▸ isEven_add a.even (isEven_neg b.even)⟩⟩

/-- Canonical multiplication on `EvenCohom g n`. -/
instance : Mul (EvenCohom g n) := ⟨fun a b ↦ ⟨a.val * b.val, isEven_mul a.even b.even⟩⟩

/-- Canonical rational scalar multiplication on `EvenCohom g n`. -/
instance : SMul ℚ (EvenCohom g n) := ⟨fun c a ↦ ⟨c • a.val, isEven_smul c a.even⟩⟩

/-- Canonical integer scalar multiplication on `EvenCohom g n`. -/
instance : SMul ℤ (EvenCohom g n) := ⟨fun m a ↦ ⟨(m : ℚ) • a.val, isEven_smul _ a.even⟩⟩

/-- Canonical natural-number scalar multiplication on `EvenCohom g n`. -/
instance : SMul ℕ (EvenCohom g n) := ⟨fun m a ↦ ⟨(m : ℚ) • a.val, isEven_smul _ a.even⟩⟩

/-- Underlying value of `0 : EvenCohom g n`. -/
@[simp] lemma zero_val : (0 : EvenCohom g n).val = 0 := rfl

/-- Underlying value of `1 : EvenCohom g n`. -/
@[simp] lemma one_val : (1 : EvenCohom g n).val = 1 := rfl

/-- Underlying value of a sum in `EvenCohom g n`. -/
@[simp] lemma add_val (a b : EvenCohom g n) : (a + b).val = a.val + b.val := rfl

/-- Underlying value of a negation in `EvenCohom g n`. -/
@[simp] lemma neg_val (a : EvenCohom g n) : (-a).val = -a.val := rfl

/-- Underlying value of a difference in `EvenCohom g n`. -/
@[simp] lemma sub_val (a b : EvenCohom g n) : (a - b).val = a.val - b.val := rfl

/-- Underlying value of a product in `EvenCohom g n`. -/
@[simp] lemma mul_val (a b : EvenCohom g n) : (a * b).val = a.val * b.val := rfl

/-- Underlying value of a rational scalar multiple in `EvenCohom g n`. -/
@[simp] lemma smul_val (c : ℚ) (a : EvenCohom g n) : (c • a).val = c • a.val := rfl

/-- Every rational multiple of `1 : CurvePowerCohom g n` is even. -/
lemma ratCast_even (q : ℚ) : (q • (1 : CurvePowerCohom g n)).IsEven := isEven_smul q isEven_one

/-- Canonical `CommRing` structure on the even subalgebra `EvenCohom g n`. -/
instance : CommRing (EvenCohom g n) where
  add_assoc a b c := EvenCohom.ext (add_assoc a.val b.val c.val)
  zero_add a := EvenCohom.ext (zero_add a.val)
  add_zero a := EvenCohom.ext (add_zero a.val)
  add_comm a b := EvenCohom.ext (add_comm a.val b.val)
  neg_add_cancel a := EvenCohom.ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := EvenCohom.ext (sub_eq_add_neg a.val b.val)
  nsmul := (· • ·)
  nsmul_zero a := EvenCohom.ext (by change (0 : ℚ) • a.val = 0; simp)
  nsmul_succ k a := EvenCohom.ext (by
    change ((k + 1 : ℕ) : ℚ) • a.val = (k : ℚ) • a.val + a.val
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul])
  zsmul := (· • ·)
  zsmul_zero' a := EvenCohom.ext (by change (0 : ℚ) • a.val = 0; simp)
  zsmul_succ' k a := EvenCohom.ext (by
    change ((k.succ : ℤ) : ℚ) • a.val = ((k : ℤ) : ℚ) • a.val + a.val
    push_cast
    rw [add_smul, one_smul])
  zsmul_neg' k a := EvenCohom.ext (by
    change ((Int.negSucc k : ℤ) : ℚ) • a.val = -(((k + 1 : ℕ) : ℚ) • a.val)
    push_cast
    rw [neg_smul])
  mul_assoc a b c := EvenCohom.ext (mul_assoc a.val b.val c.val)
  one_mul a := EvenCohom.ext (one_mul a.val)
  mul_one a := EvenCohom.ext (mul_one a.val)
  left_distrib a b c := EvenCohom.ext (left_distrib a.val b.val c.val)
  right_distrib a b c := EvenCohom.ext (right_distrib a.val b.val c.val)
  zero_mul a := EvenCohom.ext (zero_mul a.val)
  mul_zero a := EvenCohom.ext (mul_zero a.val)
  mul_comm a b := EvenCohom.ext (mul_comm_of_isEven a.even b.val)

/-- Canonical `ℚ`-algebra structure on `EvenCohom g n`. -/
instance : Algebra ℚ (EvenCohom g n) where
  algebraMap :=
    { toFun := fun q ↦ ⟨q • (1 : CurvePowerCohom g n), ratCast_even q⟩
      map_one' := EvenCohom.ext (one_smul ℚ _)
      map_mul' := fun q r ↦ EvenCohom.ext (by
        change (q * r) • (1 : CurvePowerCohom g n) = (q • (1 : CurvePowerCohom g n)) * (r • 1)
        rw [smul_mul_assoc, mul_smul_comm, mul_one, smul_smul])
      map_zero' := EvenCohom.ext (zero_smul ℚ _)
      map_add' := fun q r ↦ EvenCohom.ext (add_smul q r _) }
  commutes' _ _ := mul_comm _ _
  smul_def' q a := EvenCohom.ext (by
    change q • a.val = (q • (1 : CurvePowerCohom g n)) * a.val
    rw [smul_mul_assoc, one_mul])

/-- Underlying value of a natural power in `EvenCohom g n`. -/
lemma val_pow (a : EvenCohom g n) (k : ℕ) : (a ^ k).val = a.val ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, mul_val, ih]

/-- Underlying value of a finite sum in `EvenCohom g n`. -/
lemma val_sum {ι : Type*} (s : Finset ι) (f : ι → EvenCohom g n) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Underlying value of a natural-number cast into `EvenCohom g n`. -/
lemma val_natCast (m : ℕ) : ((m : EvenCohom g n)).val = (m : ℚ) • (1 : CurvePowerCohom g n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, add_val, ih, one_val, Nat.cast_succ, add_smul, one_smul]

/-- The `k`-th power of a degree-`d` homogeneous element is homogeneous of degree `k * d`. -/
lemma isHomog_pow {d : ℕ} {a : EvenCohom g n} (ha : a.val.IsHomog d) (k : ℕ) :
    (a ^ k).val.IsHomog (k * d) := by
  induction k with
  | zero =>
    intro w hw
    rw [pow_zero, one_val, one_coeff, ite_eq_right]
    rintro rfl
    exact hw (by simp [wordDeg, oneWord])
  | succ k ih =>
    rw [pow_succ, mul_val, Nat.succ_mul]
    exact isHomog_mul ih ha

/-- Any product of strictly more than `n` homogeneous degree-$2$ classes vanishes. -/
lemma prod_eq_zero_of_isHomog_two {ι : Type*} (s : Finset ι) (f : ι → EvenCohom g n)
    (hf : ∀ i ∈ s, (f i).val.IsHomog 2) (hs : n < s.card) :
    ∏ i ∈ s, f i = 0 := by
  have hhom : ∀ s : Finset ι, (∀ i ∈ s, (f i).val.IsHomog 2) →
      (∏ i ∈ s, f i).val.IsHomog (2 * s.card) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ w hw
      rw [Finset.prod_empty, one_val, one_coeff, ite_eq_right]
      rintro rfl
      exact hw (by simp [wordDeg, oneWord])
    | insert a s ha ih =>
      intro hfs
      rw [Finset.prod_insert ha, mul_val, Finset.card_insert_of_notMem ha, mul_add, mul_one,
        add_comm]
      exact isHomog_mul (hfs a (Finset.mem_insert_self a s))
        (ih (fun i hi ↦ hfs i (Finset.mem_insert_of_mem hi)))
  exact EvenCohom.ext (isHomog_eq_zero_of_gt (by omega) (hhom s hf))

/-- Nontriviality witness: `1 ≠ 0` in `EvenCohom g n` for all `g` and `n`. -/
theorem evenCohom_one_ne_zero (g n : ℕ) : (1 : EvenCohom g n) ≠ 0 := fun h ↦
  curvePowerCohom_one_ne_zero g n (congrArg EvenCohom.val h)

end EvenCohom

/-! ### Part 2: Canonical Classes $x_i$, $\gamma_{i,j}$, $\Delta_{i,j}$, and $\theta_n$ -/

/-- Word with a single non-`one` entry `b` at position `i`. -/
def singleWord (i : Fin n) (b : BasisH g) : Fin n → BasisH g :=
  Function.update (oneWord g n) i b

/-- Word with `b₁` at `i` and `b₂` at `j` (for `i ≠ j`), `one` elsewhere. -/
def pairWord (i j : Fin n) (b₁ b₂ : BasisH g) : Fin n → BasisH g :=
  Function.update (Function.update (oneWord g n) i b₁) j b₂

/-- Total degree of `singleWord i b` equals `b.deg`. -/
lemma wordDeg_singleWord (i : Fin n) (b : BasisH g) :
    wordDeg (singleWord i b) = b.deg := by
  dsimp only [wordDeg, singleWord]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Function.update_of_ne hji, oneWord]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Single-factor element with `b` at position `i`. -/
def singleElem (i : Fin n) (b : BasisH g) : CurvePowerCohom g n :=
  basis (singleWord i b)

/-- A single-factor element `singleElem i b` is homogeneous of degree `b.deg`. -/
lemma isHomog_singleElem (i : Fin n) (b : BasisH g) :
    (singleElem i b).IsHomog b.deg := by
  intro w hw
  rw [singleElem, basis_coeff, ite_eq_right]
  rintro rfl
  exact hw (wordDeg_singleWord i b)

/-- Non-tautology witness: a degree-$1$ generator `singleElem i (BasisH.e a)` is not even. -/
theorem not_isEven_singleElem_e (i : Fin n) (a : Fin g) :
    ¬ (singleElem i (BasisH.e a)).IsEven := by
  intro h
  have h1 := h (singleWord i (BasisH.e a)) (by rw [wordDeg_singleWord]; rfl)
  simp [singleElem] at h1

/-- Point class $x_i \in \mathrm{EvenCohom}(g, n)$. -/
def xClass (i : Fin n) : EvenCohom g n :=
  ⟨singleElem i BasisH.top, isEven_of_isHomog_even (d := 2) rfl (isHomog_singleElem i BasisH.top)⟩

/-- Each point class `xClass i` is homogeneous of degree $2$. -/
lemma isHomog_xClass (i : Fin n) : (xClass (g := g) i).val.IsHomog 2 :=
  isHomog_singleElem i BasisH.top

/-- Raw cross element $\gamma_{i,j} = \sum_a (-e_{i,a} f_{j,a} + f_{i,a} e_{j,a})$ for $i \ne j$. -/
def gammaVal (i j : Fin n) : CurvePowerCohom g n :=
  if i = j then 0
  else ∑ a : Fin g,
    (-(singleElem i (BasisH.e a) * singleElem j (BasisH.f a)) +
      singleElem i (BasisH.f a) * singleElem j (BasisH.e a))

/-- The raw Künneth cross element `gammaVal i j` is homogeneous of degree $2$. -/
lemma isHomog_gammaVal (i j : Fin n) : (gammaVal (g := g) i j).IsHomog 2 := by
  dsimp only [gammaVal]
  split_ifs
  · exact isHomog_zero 2
  · refine isHomog_sum _ _ fun a _ ↦ isHomog_add (isHomog_neg ?_) ?_
    · exact isHomog_mul (isHomog_singleElem i (BasisH.e a)) (isHomog_singleElem j (BasisH.f a))
    · exact isHomog_mul (isHomog_singleElem i (BasisH.f a)) (isHomog_singleElem j (BasisH.e a))

/-- Künneth cross class $\gamma_{i,j} \in \mathrm{EvenCohom}(g, n)$ for $i \ne j$. -/
def gammaClass (i j : Fin n) : EvenCohom g n :=
  ⟨gammaVal i j, isEven_of_isHomog_even (d := 2) rfl (isHomog_gammaVal i j)⟩

/-- Each Künneth cross class `gammaClass i j` is homogeneous of degree $2$. -/
lemma isHomog_gammaClass (i j : Fin n) : (gammaClass (g := g) i j).val.IsHomog 2 :=
  isHomog_gammaVal i j

/-- The diagonal Künneth cross class `gammaClass i i` vanishes. -/
lemma gammaClass_self (i : Fin n) : gammaClass (g := g) i i = 0 := by
  ext; simp [gammaClass, gammaVal]

/-- Symmetry of the Künneth cross class: $\gamma_{j,i} = \gamma_{i,j}$. -/
lemma gammaClass_symm (i j : Fin n) : gammaClass (g := g) j i = gammaClass i j := by
  by_cases h : i = j
  · subst h; rfl
  · apply EvenCohom.ext
    change gammaVal j i = gammaVal i j
    dsimp only [gammaVal]
    rw [ite_eq_right (Ne.symm h), ite_eq_right h]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h1 := mul_anticomm_of_isHomog_one
      (isHomog_singleElem j (BasisH.e a)) (isHomog_singleElem i (BasisH.f a))
    have h2 := mul_anticomm_of_isHomog_one
      (isHomog_singleElem j (BasisH.f a)) (isHomog_singleElem i (BasisH.e a))
    rw [h1, h2, neg_neg, add_comm]

/-- Diagonal class $\mathrm{cl}(\Delta_{i,j}) = x_i + x_j + \gamma_{i,j}$ (for $i \ne j$). -/
def diagClass (i j : Fin n) : EvenCohom g n :=
  xClass i + xClass j + gammaClass i j

/-- Symmetry of the diagonal class: $\Delta_{j,i} = \Delta_{i,j}$. -/
lemma diagClass_symm (i j : Fin n) : diagClass (g := g) j i = diagClass i j := by
  dsimp only [diagClass]
  rw [gammaClass_symm, add_comm (xClass j)]

/-- Each diagonal class `diagClass i j` is homogeneous of degree $2$. -/
lemma isHomog_diagClass (i j : Fin n) : (diagClass (g := g) i j).val.IsHomog 2 :=
  isHomog_add (isHomog_add (isHomog_xClass i) (isHomog_xClass j)) (isHomog_gammaClass i j)

/-- Sum of point classes $s_n = \sum_{i=0}^{n-1} x_i$. -/
def sClass (g n : ℕ) : EvenCohom g n :=
  ∑ i : Fin n, xClass i

/-- The point-class sum `sClass g n` is homogeneous of degree $2$. -/
lemma isHomog_sClass (g n : ℕ) : (sClass g n).val.IsHomog 2 := by
  rw [sClass, EvenCohom.val_sum]
  exact isHomog_sum _ _ fun i _ ↦ isHomog_xClass i

/-- Theta class $\theta_n = g \cdot s_n - \sum_{i < j} \gamma_{i,j}$ in `EvenCohom g n`. -/
def thetaClass (g n : ℕ) : EvenCohom g n :=
  (g : ℚ) • sClass g n -
    ∑ i : Fin n, ∑ j : Fin n, if i < j then gammaClass i j else 0

/-- The theta class `thetaClass g n` is homogeneous of degree $2$. -/
lemma isHomog_thetaClass (g n : ℕ) : (thetaClass g n).val.IsHomog 2 := by
  rw [thetaClass, EvenCohom.sub_val, EvenCohom.smul_val, EvenCohom.val_sum]
  refine isHomog_sub (isHomog_smul _ (isHomog_sClass g n)) (isHomog_sum _ _ fun i _ ↦ ?_)
  rw [EvenCohom.val_sum]
  refine isHomog_sum _ _ fun j _ ↦ ?_
  split_ifs
  · exact isHomog_gammaClass i j
  · exact isHomog_zero 2

/-! ### Part 3: Multiplication Identities for `singleElem`, `xClass`, and `gammaClass` -/

/-- Coefficient formula for multiplying two single-factor elements on the same factor `i`. -/
lemma singleElem_mul_singleElem_same (i : Fin n) (a b : BasisH g) (w : Fin n → BasisH g) :
    (singleElem i a * singleElem i b).coeff w =
      if (∀ k, k ≠ i → w k = BasisH.one) then BasisH.mulCoeff a b (w i) else 0 := by
  rw [singleElem, singleElem, basis_mul_coeff]
  dsimp only [wordMulCoeff, koszulSign, koszulExp]
  have hks : (∑ r : Fin n, ∑ s : Fin n, if s < r then
      (singleWord i a r).deg * (singleWord i b s).deg else 0) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    split_ifs with hsr
    · by_cases hri : r = i
      · subst hri
        simp [singleWord, oneWord, Function.update_of_ne (ne_of_lt hsr)]
      · simp [singleWord, oneWord, Function.update_of_ne hri]
    · rfl
  rw [hks, pow_zero, one_mul]
  by_cases hw : ∀ k, k ≠ i → w k = BasisH.one
  · rw [ite_eq_left hw, Finset.prod_eq_single i]
    · simp [singleWord]
    · intro k _ hki
      simp [singleWord, oneWord, Function.update_of_ne hki, hw k hki]
    · intro h; exact absurd (Finset.mem_univ i) h
  · rw [ite_eq_right hw]
    push Not at hw
    obtain ⟨k, hki, hwk⟩ := hw
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    simp [singleWord, oneWord, Function.update_of_ne hki, eq_comm, hwk]

/-- Same-factor symplectic pairing $e_{i,a} f_{i,b} = \delta_{a,b} x_i$. -/
lemma singleElem_e_mul_f_same (i : Fin n) (a b : Fin g) :
    singleElem i (BasisH.e a) * singleElem i (BasisH.f b) =
      if a = b then (xClass i).val else 0 := by
  ext w
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl, singleElem_mul_singleElem_same]
    by_cases hw : ∀ k, k ≠ i → w k = BasisH.one
    · rw [ite_eq_left hw]
      by_cases hwi : w i = BasisH.top
      · have hweq : w = singleWord i BasisH.top := by
          ext k
          by_cases hki : k = i
          · subst hki; simp [singleWord, hwi]
          · simp [singleWord, oneWord, Function.update_of_ne hki, hw k hki]
        subst hweq
        simp [xClass, singleElem, BasisH.mulCoeff, hwi]
      · have hwne : w ≠ singleWord i BasisH.top := by
          intro h; apply hwi; rw [h]; simp [singleWord]
        cases h : w i <;> simp [xClass, singleElem, BasisH.mulCoeff, h, hwne] at hwi ⊢
    · rw [ite_eq_right hw]
      have hwne : w ≠ singleWord i BasisH.top := by
        intro h; apply hw; intro k hki; rw [h]
        simp [singleWord, oneWord, Function.update_of_ne hki]
      simp [xClass, singleElem, hwne]
  · rw [ite_eq_right hab, zero_coeff, singleElem_mul_singleElem_same]
    split_ifs
    · cases w i <;> simp [BasisH.mulCoeff, hab]
    · rfl

/-- Same-factor dual symplectic pairing $f_{i,a} e_{i,b} = -\delta_{a,b} x_i$. -/
lemma singleElem_f_mul_e_same (i : Fin n) (a b : Fin g) :
    singleElem i (BasisH.f a) * singleElem i (BasisH.e b) =
      if a = b then -(xClass i).val else 0 := by
  rw [mul_anticomm_of_isHomog_one (isHomog_singleElem i (BasisH.f a))
    (isHomog_singleElem i (BasisH.e b)), singleElem_e_mul_f_same]
  by_cases hab : a = b <;> simp [hab, eq_comm]

/-- Same-factor vanishing $e_{i,a} e_{i,b} = 0$. -/
lemma singleElem_e_mul_e_same (i : Fin n) (a b : Fin g) :
    singleElem i (BasisH.e a) * singleElem i (BasisH.e b) = 0 := by
  ext w
  rw [singleElem_mul_singleElem_same]
  split_ifs
  · cases w i <;> simp [BasisH.mulCoeff]
  · rfl

/-- Same-factor vanishing $f_{i,a} f_{i,b} = 0$. -/
lemma singleElem_f_mul_f_same (i : Fin n) (a b : Fin g) :
    singleElem i (BasisH.f a) * singleElem i (BasisH.f b) = 0 := by
  ext w
  rw [singleElem_mul_singleElem_same]
  split_ifs
  · cases w i <;> simp [BasisH.mulCoeff]
  · rfl

/-- Multiplying the top class on factor `i` by any non-unit basis class on factor `i` gives $0$. -/
lemma singleElem_top_mul_singleElem_same (i : Fin n) (b : BasisH g) (hb : b ≠ BasisH.one) :
    singleElem i BasisH.top * singleElem i b = 0 := by
  ext w
  rw [singleElem_mul_singleElem_same]
  split_ifs
  · cases b <;> cases w i <;> simp [BasisH.mulCoeff] at hb ⊢
  · rfl

/-- Point-class nilpotency $x_i^2 = 0$. -/
lemma xClass_sq (i : Fin n) : (xClass (g := g) i) ^ 2 = 0 := by
  apply EvenCohom.ext
  rw [pow_two, EvenCohom.mul_val]
  exact singleElem_top_mul_singleElem_same i BasisH.top (by simp)

/-- Left annihilation $x_i \gamma_{i,j} = 0$. -/
lemma xClass_mul_gammaClass_left (i j : Fin n) :
    xClass (g := g) i * gammaClass i j = 0 := by
  by_cases h : i = j
  · subst h; simp [gammaClass_self]
  · apply EvenCohom.ext
    rw [EvenCohom.mul_val, EvenCohom.zero_val]
    change singleElem i BasisH.top * gammaVal i j = 0
    rw [gammaVal, ite_eq_right h, Finset.mul_sum]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [mul_add, mul_neg, ← mul_assoc, ← mul_assoc,
      singleElem_top_mul_singleElem_same i (BasisH.e a) (by simp),
      singleElem_top_mul_singleElem_same i (BasisH.f a) (by simp)]
    simp

/-- Right annihilation $x_j \gamma_{i,j} = 0$. -/
lemma xClass_mul_gammaClass_right (i j : Fin n) :
    xClass (g := g) j * gammaClass i j = 0 := by
  rw [gammaClass_symm]
  exact xClass_mul_gammaClass_left j i

/-- Key identity $\gamma_{i,j}^2 = -2g \, x_i x_j$ for $i \ne j$. -/
lemma gammaClass_sq {i j : Fin n} (hij : i ≠ j) :
    (gammaClass (g := g) i j) ^ 2 = (-2 * (g : ℚ)) • (xClass i * xClass j) := by
  apply EvenCohom.ext
  rw [pow_two, EvenCohom.mul_val, EvenCohom.smul_val, EvenCohom.mul_val]
  change gammaVal i j * gammaVal i j = (-2 * (g : ℚ)) • ((xClass i).val * (xClass j).val)
  rw [gammaVal, ite_eq_right hij, Finset.sum_mul]
  have hexp (u₁ u₂ v₁ v₂ : CurvePowerCohom g n) :
      (-u₁ + u₂) * (-v₁ + v₂) = u₁ * v₁ - u₁ * v₂ - u₂ * v₁ + u₂ * v₂ := by noncomm_ring
  have hpair (a b : Fin g) :
      (-(singleElem i (BasisH.e a) * singleElem j (BasisH.f a)) +
          singleElem i (BasisH.f a) * singleElem j (BasisH.e a)) *
        (-(singleElem i (BasisH.e b) * singleElem j (BasisH.f b)) +
          singleElem i (BasisH.f b) * singleElem j (BasisH.e b)) =
      if a = b then (-2 : ℚ) • ((xClass i).val * (xClass j).val) else 0 := by
    have h_fe := mul_anticomm_of_isHomog_one
      (isHomog_singleElem j (BasisH.f a)) (isHomog_singleElem i (BasisH.f b))
    have h_ef := mul_anticomm_of_isHomog_one
      (isHomog_singleElem j (BasisH.e a)) (isHomog_singleElem i (BasisH.e b))
    have h_fe2 := mul_anticomm_of_isHomog_one
      (isHomog_singleElem j (BasisH.f a)) (isHomog_singleElem i (BasisH.e b))
    have h_ef2 := mul_anticomm_of_isHomog_one
      (isHomog_singleElem j (BasisH.e a)) (isHomog_singleElem i (BasisH.f b))
    have t1 : (singleElem i (BasisH.e a) * singleElem j (BasisH.f a)) *
        (singleElem i (BasisH.e b) * singleElem j (BasisH.f b)) = 0 := by
      rw [mul_assoc, ← mul_assoc (singleElem j _), h_fe2, neg_mul, mul_neg, neg_eq_zero,
        ← mul_assoc, ← mul_assoc, singleElem_e_mul_e_same, zero_mul, zero_mul]
    have t4 : (singleElem i (BasisH.f a) * singleElem j (BasisH.e a)) *
        (singleElem i (BasisH.f b) * singleElem j (BasisH.e b)) = 0 := by
      rw [mul_assoc, ← mul_assoc (singleElem j _), h_ef2, neg_mul, mul_neg, neg_eq_zero,
        ← mul_assoc, ← mul_assoc, singleElem_f_mul_f_same, zero_mul, zero_mul]
    have t2 : (singleElem i (BasisH.e a) * singleElem j (BasisH.f a)) *
        (singleElem i (BasisH.f b) * singleElem j (BasisH.e b)) =
        if a = b then (xClass i).val * (xClass j).val else 0 := by
      rw [mul_assoc, ← mul_assoc (singleElem j _), h_fe, neg_mul, mul_neg,
        ← mul_assoc (singleElem i _), ← mul_assoc (singleElem i _), singleElem_e_mul_f_same]
      split_ifs with hab
      · subst hab; rw [mul_assoc, singleElem_f_mul_e_same, ite_eq_left rfl, mul_neg, neg_neg]
      · simp
    have t3 : (singleElem i (BasisH.f a) * singleElem j (BasisH.e a)) *
        (singleElem i (BasisH.e b) * singleElem j (BasisH.f b)) =
        if a = b then (xClass i).val * (xClass j).val else 0 := by
      rw [mul_assoc, ← mul_assoc (singleElem j _), h_ef, neg_mul, mul_neg,
        ← mul_assoc (singleElem i _), ← mul_assoc (singleElem i _), singleElem_f_mul_e_same]
      split_ifs with hab
      · subst hab
        rw [neg_mul, neg_mul, mul_assoc, singleElem_e_mul_f_same, ite_eq_left rfl, neg_neg]
      · simp
    rw [hexp, t1, t2, t3, t4]
    split_ifs
    · ext w; simp; ring
    · simp
  have hterm (a : Fin g) :
      (-(singleElem i (BasisH.e a) * singleElem j (BasisH.f a)) +
          singleElem i (BasisH.f a) * singleElem j (BasisH.e a)) *
        (∑ b : Fin g,
          (-(singleElem i (BasisH.e b) * singleElem j (BasisH.f b)) +
            singleElem i (BasisH.f b) * singleElem j (BasisH.e b))) =
      (-2 : ℚ) • ((xClass i).val * (xClass j).val) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun b _ ↦ hpair a b]
    simp
  rw [Finset.sum_congr rfl fun a _ ↦ hterm a, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  ext w
  change (g : ℕ) • ((-2 : ℚ) * ((xClass i).val * (xClass j).val).coeff w) =
    (-2 * (g : ℚ)) * ((xClass i).val * (xClass j).val).coeff w
  rw [nsmul_eq_mul]
  ring

/-- Key identity $\gamma_{i,m} \gamma_{j,m} = \gamma_{i,j} x_m$ for pairwise distinct $i, j, m$. -/
lemma gammaClass_mul_gammaClass_shared {i j m : Fin n} (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) :
    gammaClass (g := g) i m * gammaClass j m = gammaClass i j * xClass m := by
  apply EvenCohom.ext
  rw [EvenCohom.mul_val, EvenCohom.mul_val]
  change gammaVal i m * gammaVal j m = gammaVal i j * (xClass m).val
  rw [gammaVal, ite_eq_right him, gammaVal, ite_eq_right hjm, gammaVal, ite_eq_right hij,
    Finset.sum_mul, Finset.sum_mul]
  have hexp (u₁ u₂ v₁ v₂ : CurvePowerCohom g n) :
      (-u₁ + u₂) * (-v₁ + v₂) = u₁ * v₁ - u₁ * v₂ - u₂ * v₁ + u₂ * v₂ := by noncomm_ring
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hpair (b : Fin g) :
      (-(singleElem i (BasisH.e a) * singleElem m (BasisH.f a)) +
          singleElem i (BasisH.f a) * singleElem m (BasisH.e a)) *
        (-(singleElem j (BasisH.e b) * singleElem m (BasisH.f b)) +
          singleElem j (BasisH.f b) * singleElem m (BasisH.e b)) =
      if a = b then
        (-(singleElem i (BasisH.e a) * singleElem j (BasisH.f a)) +
          singleElem i (BasisH.f a) * singleElem j (BasisH.e a)) * (xClass m).val
      else 0 := by
    have h_ff := mul_anticomm_of_isHomog_one
      (isHomog_singleElem m (BasisH.f a)) (isHomog_singleElem j (BasisH.f b))
    have h_ee := mul_anticomm_of_isHomog_one
      (isHomog_singleElem m (BasisH.e a)) (isHomog_singleElem j (BasisH.e b))
    have h_fe := mul_anticomm_of_isHomog_one
      (isHomog_singleElem m (BasisH.f a)) (isHomog_singleElem j (BasisH.e b))
    have h_ef := mul_anticomm_of_isHomog_one
      (isHomog_singleElem m (BasisH.e a)) (isHomog_singleElem j (BasisH.f b))
    have t1 : (singleElem i (BasisH.e a) * singleElem m (BasisH.f a)) *
        (singleElem j (BasisH.e b) * singleElem m (BasisH.f b)) = 0 := by
      rw [mul_assoc, ← mul_assoc (singleElem m _), h_fe, neg_mul, mul_neg, neg_eq_zero,
        mul_assoc (singleElem j _), singleElem_f_mul_f_same, mul_zero, mul_zero]
    have t4 : (singleElem i (BasisH.f a) * singleElem m (BasisH.e a)) *
        (singleElem j (BasisH.f b) * singleElem m (BasisH.e b)) = 0 := by
      rw [mul_assoc, ← mul_assoc (singleElem m _), h_ef, neg_mul, mul_neg, neg_eq_zero,
        mul_assoc (singleElem j _), singleElem_e_mul_e_same, mul_zero, mul_zero]
    have t2 : (singleElem i (BasisH.e a) * singleElem m (BasisH.f a)) *
        (singleElem j (BasisH.f b) * singleElem m (BasisH.e b)) =
        if a = b then (singleElem i (BasisH.e a) * singleElem j (BasisH.f a)) * (xClass m).val
        else 0 := by
      rw [mul_assoc, ← mul_assoc (singleElem m _), h_ff, neg_mul, mul_neg,
        mul_assoc (singleElem j _), singleElem_f_mul_e_same]
      split_ifs with hab
      · subst hab; rw [mul_neg, mul_neg, neg_neg, ← mul_assoc]
      · simp
    have t3 : (singleElem i (BasisH.f a) * singleElem m (BasisH.e a)) *
        (singleElem j (BasisH.e b) * singleElem m (BasisH.f b)) =
        if a = b then -(singleElem i (BasisH.f a) * singleElem j (BasisH.e a)) * (xClass m).val
        else 0 := by
      rw [mul_assoc, ← mul_assoc (singleElem m _), h_ee, neg_mul, mul_neg,
        mul_assoc (singleElem j _), singleElem_e_mul_f_same]
      split_ifs with hab
      · subst hab; rw [← mul_assoc, neg_mul]
      · simp
    rw [hexp, t1, t2, t3, t4]
    split_ifs <;> noncomm_ring
  rw [Finset.mul_sum, Finset.sum_congr rfl fun b _ ↦ hpair b]
  simp

/-! ### Public `@[simp]` and `_def` API lemmas -/

/-- Every entry of `oneWord g n` is `BasisH.one`. -/
@[simp] lemma oneWord_apply (k : Fin n) : oneWord g n k = BasisH.one := rfl

/-- Every entry of `topWord g n` is `BasisH.top`. -/
@[simp] lemma topWord_apply (k : Fin n) : topWord g n k = BasisH.top := rfl

/-- Definitional unfolding lemma for `singleWord`. -/
lemma singleWord_def (i : Fin n) (b : BasisH g) :
    singleWord i b = Function.update (oneWord g n) i b := rfl

/-- Evaluation of `singleWord i b` at its distinguished index `i`. -/
@[simp] lemma singleWord_apply_self (i : Fin n) (b : BasisH g) :
    singleWord i b i = b := by
  simp [singleWord]

/-- Evaluation of `singleWord i b` at any index `k ≠ i`. -/
@[simp] lemma singleWord_apply_ne {i k : Fin n} (b : BasisH g) (h : k ≠ i) :
    singleWord i b k = BasisH.one := by
  simp [singleWord, oneWord, Function.update_of_ne h]

/-- Definitional unfolding lemma for `pairWord`. -/
lemma pairWord_def (i j : Fin n) (b₁ b₂ : BasisH g) :
    pairWord i j b₁ b₂ = Function.update (Function.update (oneWord g n) i b₁) j b₂ := rfl

/-- Definitional unfolding lemma for `singleElem`. -/
lemma singleElem_def (i : Fin n) (b : BasisH g) :
    singleElem i b = basis (singleWord i b) := rfl

/-- Basis coefficient formula for `singleElem i b`. -/
@[simp] lemma singleElem_coeff (i : Fin n) (b : BasisH g) (w : Fin n → BasisH g) :
    (singleElem i b).coeff w = if w = singleWord i b then 1 else 0 :=
  basis_coeff (singleWord i b) w

/-- Definitional unfolding lemma for `wordDeg`. -/
lemma wordDeg_def (w : Fin n → BasisH g) :
    wordDeg w = ∑ i : Fin n, (w i).deg := rfl

/-- Definitional unfolding lemma for `koszulExp`. -/
lemma koszulExp_def (u v : Fin n → BasisH g) :
    koszulExp u v = ∑ i : Fin n, ∑ j : Fin n, if j < i then (u i).deg * (v j).deg else 0 := rfl

/-- Definitional unfolding lemma for `koszulSign`. -/
lemma koszulSign_def (u v : Fin n → BasisH g) :
    koszulSign u v = (-1 : ℚ) ^ koszulExp u v := rfl

/-- Definitional unfolding lemma for `wordMulCoeff`. -/
lemma wordMulCoeff_def (u v w : Fin n → BasisH g) :
    wordMulCoeff u v w = koszulSign u v * ∏ i : Fin n, BasisH.mulCoeff (u i) (v i) (w i) := rfl

/-- Underlying element of the point class `xClass i`. -/
lemma xClass_val_def (i : Fin n) : (xClass (g := g) i).val = singleElem i BasisH.top := rfl

/-- Definitional unfolding lemma for `gammaVal`. -/
lemma gammaVal_def (i j : Fin n) :
    gammaVal (g := g) i j =
      if i = j then 0
      else ∑ a : Fin g,
        (-(singleElem i (BasisH.e a) * singleElem j (BasisH.f a)) +
          singleElem i (BasisH.f a) * singleElem j (BasisH.e a)) := rfl

/-- Definitional unfolding lemma for `diagClass`. -/
lemma diagClass_def (i j : Fin n) :
    diagClass (g := g) i j = xClass i + xClass j + gammaClass i j := rfl

/-- Definitional unfolding lemma for `sClass`. -/
lemma sClass_def (g n : ℕ) : sClass g n = ∑ i : Fin n, xClass i := rfl

/-- Definitional unfolding lemma for `thetaClass`. -/
lemma thetaClass_def (g n : ℕ) :
    thetaClass g n =
      (g : ℚ) • sClass g n -
        ∑ i : Fin n, ∑ j : Fin n, if i < j then gammaClass i j else 0 := rfl

end CurvePowerCohom

namespace BasisH

variable {g : ℕ}

/-- Structure constant vanishing for `top * top`. -/
@[simp] lemma mulCoeff_top_top (z : BasisH g) : mulCoeff BasisH.top BasisH.top z = 0 := rfl

/-- Structure constant vanishing for `top * e a`. -/
@[simp] lemma mulCoeff_top_e (a : Fin g) (z : BasisH g) :
    mulCoeff BasisH.top (BasisH.e a) z = 0 := rfl

/-- Structure constant vanishing for `top * f a`. -/
@[simp] lemma mulCoeff_top_f (a : Fin g) (z : BasisH g) :
    mulCoeff BasisH.top (BasisH.f a) z = 0 := rfl

/-- Structure constant vanishing for `e a * top`. -/
@[simp] lemma mulCoeff_e_top (a : Fin g) (z : BasisH g) :
    mulCoeff (BasisH.e a) BasisH.top z = 0 := rfl

/-- Structure constant vanishing for `f a * top`. -/
@[simp] lemma mulCoeff_f_top (a : Fin g) (z : BasisH g) :
    mulCoeff (BasisH.f a) BasisH.top z = 0 := rfl

/-- Structure constant vanishing for `e a * e b`. -/
@[simp] lemma mulCoeff_e_e (a b : Fin g) (z : BasisH g) :
    mulCoeff (BasisH.e a) (BasisH.e b) z = 0 := rfl

/-- Structure constant vanishing for `f a * f b`. -/
@[simp] lemma mulCoeff_f_f (a b : Fin g) (z : BasisH g) :
    mulCoeff (BasisH.f a) (BasisH.f b) z = 0 := rfl

/-- Symplectic top-class pairing structure constant for `e a * f b`. -/
@[simp] lemma mulCoeff_e_f_top (a b : Fin g) :
    mulCoeff (BasisH.e a) (BasisH.f b) BasisH.top = if a = b then 1 else 0 := rfl

/-- Skew-symplectic top-class pairing structure constant for `f a * e b`. -/
@[simp] lemma mulCoeff_f_e_top (a b : Fin g) :
    mulCoeff (BasisH.f a) (BasisH.e b) BasisH.top = if a = b then -1 else 0 := rfl

/-- Unit coefficient of `e a * f b` vanishes. -/
@[simp] lemma mulCoeff_e_f_one (a b : Fin g) :
    mulCoeff (BasisH.e a) (BasisH.f b) BasisH.one = 0 := rfl

/-- Degree-$1$ `e c` coefficient of `e a * f b` vanishes. -/
@[simp] lemma mulCoeff_e_f_e (a b c : Fin g) :
    mulCoeff (BasisH.e a) (BasisH.f b) (BasisH.e c) = 0 := rfl

/-- Degree-$1$ `f c` coefficient of `e a * f b` vanishes. -/
@[simp] lemma mulCoeff_e_f_f (a b c : Fin g) :
    mulCoeff (BasisH.e a) (BasisH.f b) (BasisH.f c) = 0 := rfl

/-- Unit coefficient of `f a * e b` vanishes. -/
@[simp] lemma mulCoeff_f_e_one (a b : Fin g) :
    mulCoeff (BasisH.f a) (BasisH.e b) BasisH.one = 0 := rfl

/-- Degree-$1$ `e c` coefficient of `f a * e b` vanishes. -/
@[simp] lemma mulCoeff_f_e_e (a b c : Fin g) :
    mulCoeff (BasisH.f a) (BasisH.e b) (BasisH.e c) = 0 := rfl

/-- Degree-$1$ `f c` coefficient of `f a * e b` vanishes. -/
@[simp] lemma mulCoeff_f_e_f (a b c : Fin g) :
    mulCoeff (BasisH.f a) (BasisH.e b) (BasisH.f c) = 0 := rfl

end BasisH

end AlgebraicGeometry.BrillNoetherModuli
