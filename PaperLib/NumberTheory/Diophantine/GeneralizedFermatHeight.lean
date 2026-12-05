module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.NumberTheory.FLT.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.FLT.Four
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Generalized Fermat Equations, Solution Sets, and Logarithmic Heights

This module defines solution predicates, primitivity, positivity, logarithmic heights, supremum
logarithmic heights, and orbifold Euler characteristics for the generalized Fermat equation
$x^r + y^s = z^t$ over $\mathbb{Z}$, together with their basic algebraic, order-theoretic,
symmetry, sign-normalization, and Euler-characteristic classification properties.
-/

public section

namespace GeneralizedFermat

/-- Predicate asserting that $(x, y, z) \in \mathbb{Z}^3$ satisfies $x^r + y^s = z^t$. -/
def IsSolution (r s t : ℕ) (x y z : ℤ) : Prop :=
  x ^ r + y ^ s = z ^ t

/-- Predicate asserting that none of $x, y, z \in \mathbb{Z}$ vanishes. -/
def IsNonTrivial (x y z : ℤ) : Prop :=
  x * y * z ≠ 0

/-- Predicate asserting that $(x, y, z) \in \mathbb{Z}^3$ is globally primitive, i.e.,
$\gcd(\gcd(x, y), z) = 1$. -/
def IsPrimitive (x y z : ℤ) : Prop :=
  Int.gcd (Int.gcd x y : ℤ) z = 1

/-- Predicate asserting that $x, y, z \in \mathbb{Z}$ are all strictly positive. -/
def IsPositive (x y z : ℤ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z

/-- The set of positive primitive integer solutions $(x, y, z)$ to $x^r + y^s = z^t$. -/
def posPrimitiveSolutions (r s t : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {p | IsPositive p.1 p.2.1 p.2.2 ∧ IsSolution r s t p.1 p.2.1 p.2.2 ∧
    IsPrimitive p.1 p.2.1 p.2.2}

/-- The logarithmic height $\log(|x|^r |y|^s |z|^t)$ of a triple $(x, y, z) \in \mathbb{Z}^3$
with respect to exponents $(r, s, t)$. -/
noncomputable def logHeight (r s t : ℕ) (p : ℤ × ℤ × ℤ) : ℝ :=
  Real.log (((p.1.natAbs ^ r * p.2.1.natAbs ^ s * p.2.2.natAbs ^ t : ℕ) : ℝ))

/-- The supremum of the logarithmic height over all positive primitive solutions to
$x^r + y^s = z^t$ (equal to $0$ when the solution set is empty or unbounded). -/
noncomputable def supLogHeight (r s t : ℕ) : ℝ :=
  sSup (logHeight r s t '' posPrimitiveSolutions r s t)

/-- The orbifold Euler characteristic $\chi(r, s, t) = \frac{1}{r} + \frac{1}{s} + \frac{1}{t} - 1$
associated with the generalized Fermat signature $(r, s, t)$. -/
def eulerChar (r s t : ℕ) : ℚ :=
  (1 : ℚ) / r + 1 / s + 1 / t - 1

/-! ### Unfolding API -/

theorem isSolution_def : IsSolution = fun r s t x y z ↦ x ^ r + y ^ s = z ^ t := by rfl

@[simp]
theorem isSolution_iff (r s t : ℕ) (x y z : ℤ) :
    IsSolution r s t x y z ↔ x ^ r + y ^ s = z ^ t := by rfl

theorem isNonTrivial_def : IsNonTrivial = fun x y z ↦ x * y * z ≠ 0 := by rfl

@[simp]
theorem isNonTrivial_iff (x y z : ℤ) : IsNonTrivial x y z ↔ x * y * z ≠ 0 := by rfl

theorem isPrimitive_def :
    IsPrimitive = fun x y z ↦ Int.gcd (Int.gcd x y : ℤ) z = 1 := by rfl

@[simp]
theorem isPrimitive_iff (x y z : ℤ) :
    IsPrimitive x y z ↔ Int.gcd (Int.gcd x y : ℤ) z = 1 := by rfl

theorem isPositive_def : IsPositive = fun x y z ↦ 0 < x ∧ 0 < y ∧ 0 < z := by rfl

@[simp]
theorem isPositive_iff (x y z : ℤ) : IsPositive x y z ↔ 0 < x ∧ 0 < y ∧ 0 < z := by rfl

theorem posPrimitiveSolutions_def (r s t : ℕ) :
    posPrimitiveSolutions r s t =
      {p | IsPositive p.1 p.2.1 p.2.2 ∧ IsSolution r s t p.1 p.2.1 p.2.2 ∧
        IsPrimitive p.1 p.2.1 p.2.2} := by rfl

theorem mem_posPrimitiveSolutions (r s t : ℕ) (p : ℤ × ℤ × ℤ) :
    p ∈ posPrimitiveSolutions r s t ↔
      IsPositive p.1 p.2.1 p.2.2 ∧ IsSolution r s t p.1 p.2.1 p.2.2 ∧
        IsPrimitive p.1 p.2.1 p.2.2 := by rfl

@[simp]
theorem mem_posPrimitiveSolutions_iff (r s t : ℕ) (p : ℤ × ℤ × ℤ) :
    p ∈ posPrimitiveSolutions r s t ↔
      (0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2) ∧ p.1 ^ r + p.2.1 ^ s = p.2.2 ^ t ∧
        Int.gcd (Int.gcd p.1 p.2.1 : ℤ) p.2.2 = 1 := by rfl

theorem logHeight_def :
    logHeight = fun r s t (p : ℤ × ℤ × ℤ) ↦
      Real.log (((p.1.natAbs ^ r * p.2.1.natAbs ^ s * p.2.2.natAbs ^ t : ℕ) : ℝ)) := by rfl

@[simp]
theorem logHeight_apply (r s t : ℕ) (p : ℤ × ℤ × ℤ) :
    logHeight r s t p =
      Real.log (((p.1.natAbs ^ r * p.2.1.natAbs ^ s * p.2.2.natAbs ^ t : ℕ) : ℝ)) := by rfl

theorem supLogHeight_def :
    supLogHeight = fun r s t ↦ sSup (logHeight r s t '' posPrimitiveSolutions r s t) := by rfl

@[simp]
theorem supLogHeight_apply (r s t : ℕ) :
    supLogHeight r s t = sSup (logHeight r s t '' posPrimitiveSolutions r s t) := by rfl

theorem eulerChar_def :
    eulerChar = fun r s t : ℕ ↦ (1 : ℚ) / r + 1 / s + 1 / t - 1 := by rfl

theorem eulerChar_apply (r s t : ℕ) :
    eulerChar r s t = (1 : ℚ) / r + 1 / s + 1 / t - 1 := by rfl

@[simp]
theorem eulerChar_eq (r s t : ℕ) :
    eulerChar r s t = (r : ℚ)⁻¹ + (s : ℚ)⁻¹ + (t : ℚ)⁻¹ - 1 := by
  rw [eulerChar_apply]
  simp only [one_div]

/-! ### Primitivity and Coprimality -/

theorem isPrimitive_swap {x y z : ℤ} (h : IsPrimitive x y z) : IsPrimitive y x z := by
  rw [isPrimitive_iff] at h ⊢
  rw [Int.gcd_comm y x]
  exact h

theorem isPrimitive_cyclic {x y z : ℤ} (h : IsPrimitive x y z) : IsPrimitive y z x := by
  rw [isPrimitive_iff] at h ⊢
  rw [Int.gcd_assoc, Int.gcd_comm x (Int.gcd y z : ℤ)] at h
  exact h

theorem isPrimitive_of_isCoprime_xz {x y z : ℤ} (h : IsCoprime x z) : IsPrimitive x y z := by
  rw [isPrimitive_iff]
  rw [Int.isCoprime_iff_gcd_eq_one] at h
  set d := Int.gcd (Int.gcd x y : ℤ) z
  have hdx : (d : ℤ) ∣ x := dvd_trans (Int.gcd_dvd_left (Int.gcd x y : ℤ) z) (Int.gcd_dvd_left x y)
  have hdz : (d : ℤ) ∣ z := Int.gcd_dvd_right (Int.gcd x y : ℤ) z
  have hd1 : d ∣ Int.gcd x z :=
    Nat.dvd_gcd ((@Int.natCast_dvd x d).mp hdx) ((@Int.natCast_dvd z d).mp hdz)
  rw [h] at hd1
  exact Nat.dvd_one.mp hd1

theorem isPrimitive_of_isCoprime_yz {x y z : ℤ} (h : IsCoprime y z) : IsPrimitive x y z :=
  isPrimitive_swap (isPrimitive_of_isCoprime_xz h)

private lemma not_coprime_exists_prime_dvd {a b : ℤ} (h : ¬ IsCoprime a b) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  rw [Int.isCoprime_iff_gcd_eq_one] at h
  set d := Int.gcd a b
  by_cases hd0 : d = 0
  · obtain ⟨ha0, hb0⟩ := Int.gcd_eq_zero_iff.mp hd0
    exact ⟨2, Nat.prime_two, ha0 ▸ dvd_zero 2, hb0 ▸ dvd_zero 2⟩
  · have hd2 : 2 ≤ d := by omega
    refine ⟨d.minFac, Nat.minFac_prime (by omega), ?_, ?_⟩
    · exact dvd_trans (Int.ofNat_dvd.mpr (Nat.minFac_dvd d)) (Int.gcd_dvd_left a b)
    · exact dvd_trans (Int.ofNat_dvd.mpr (Nat.minFac_dvd d)) (Int.gcd_dvd_right a b)

private lemma isCoprime_of_isPrimitive_aux {r s t : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    {x y z : ℤ} (hsol : IsSolution r s t x y z) (hprim : IsPrimitive x y z) :
    IsCoprime x y := by
  by_contra hnot
  obtain ⟨p, hp, hpx, hpy⟩ := not_coprime_exists_prime_dvd hnot
  rw [isSolution_iff] at hsol
  rw [isPrimitive_iff] at hprim
  have hpz_pow : (p : ℤ) ∣ z ^ t := by
    rw [← hsol]
    exact dvd_add (dvd_pow hpx (by omega)) (dvd_pow hpy (by omega))
  have hpz : (p : ℤ) ∣ z := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hpz_pow
  have hpxy : p ∣ Int.gcd x y :=
    Nat.dvd_gcd ((@Int.natCast_dvd x p).mp hpx) ((@Int.natCast_dvd y p).mp hpy)
  have hpgcd : p ∣ Int.gcd (Int.gcd x y : ℤ) z :=
    Nat.dvd_gcd ((@Int.natCast_dvd (Int.gcd x y : ℤ) p).mp (Int.ofNat_dvd.mpr hpxy))
      ((@Int.natCast_dvd z p).mp hpz)
  rw [hprim] at hpgcd
  exact hp.not_dvd_one hpgcd

theorem isCoprime_xz_of_isPrimitive_of_isSolution {r s t : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (ht : 1 ≤ t) {x y z : ℤ} (hsol : IsSolution r s t x y z) (hprim : IsPrimitive x y z) :
    IsCoprime x z := by
  have hxy : IsCoprime x y := isCoprime_of_isPrimitive_aux hr hs hsol hprim
  by_contra hnot
  obtain ⟨p, hp, hpx, hpz⟩ := not_coprime_exists_prime_dvd hnot
  rw [isSolution_iff] at hsol
  have hpy_pow : (p : ℤ) ∣ y ^ s := by
    have hy_eq : y ^ s = z ^ t - x ^ r := by linarith
    rw [hy_eq]
    exact dvd_sub (dvd_pow hpz (by omega)) (dvd_pow hpx (by omega))
  have hpy : (p : ℤ) ∣ y := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hpy_pow
  have hpgcd : p ∣ Int.gcd x y :=
    Nat.dvd_gcd ((@Int.natCast_dvd x p).mp hpx) ((@Int.natCast_dvd y p).mp hpy)
  rw [Int.isCoprime_iff_gcd_eq_one.mp hxy] at hpgcd
  exact hp.not_dvd_one hpgcd

theorem isCoprime_yz_of_isPrimitive_of_isSolution {r s t : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (ht : 1 ≤ t) {x y z : ℤ} (hsol : IsSolution r s t x y z) (hprim : IsPrimitive x y z) :
    IsCoprime y z := by
  have hsol' : IsSolution s r t y x z := by rw [isSolution_iff] at hsol ⊢; linarith
  exact isCoprime_xz_of_isPrimitive_of_isSolution hs hr ht hsol' (isPrimitive_swap hprim)

theorem isPrimitive_iff_isCoprime_of_isSolution {r s t : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    {x y z : ℤ} (hsol : IsSolution r s t x y z) :
    IsPrimitive x y z ↔ IsCoprime x y := by
  refine ⟨isCoprime_of_isPrimitive_aux hr hs hsol, fun hxy ↦ ?_⟩
  rw [isPrimitive_iff]
  rw [Int.isCoprime_iff_gcd_eq_one] at hxy
  set d := Int.gcd (Int.gcd x y : ℤ) z
  have hd : d ∣ Int.gcd x y :=
    (@Int.natCast_dvd (Int.gcd x y : ℤ) d).mp (Int.gcd_dvd_left (Int.gcd x y : ℤ) z)
  rw [hxy] at hd
  exact Nat.dvd_one.mp hd

theorem isPrimitive_iff_isCoprime_xz_of_isSolution {r s t : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (ht : 1 ≤ t) {x y z : ℤ} (hsol : IsSolution r s t x y z) :
    IsPrimitive x y z ↔ IsCoprime x z :=
  ⟨isCoprime_xz_of_isPrimitive_of_isSolution hr hs ht hsol, isPrimitive_of_isCoprime_xz⟩

theorem isPrimitive_iff_isCoprime_yz_of_isSolution {r s t : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (ht : 1 ≤ t) {x y z : ℤ} (hsol : IsSolution r s t x y z) :
    IsPrimitive x y z ↔ IsCoprime y z :=
  ⟨isCoprime_yz_of_isPrimitive_of_isSolution hr hs ht hsol, isPrimitive_of_isCoprime_yz⟩

theorem isCoprime_pairwise_of_isPrimitive_of_isSolution {r s t : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (ht : 1 ≤ t) {x y z : ℤ} (hsol : IsSolution r s t x y z) (hprim : IsPrimitive x y z) :
    IsCoprime x y ∧ IsCoprime x z ∧ IsCoprime y z :=
  ⟨isCoprime_of_isPrimitive_aux hr hs hsol hprim,
    isCoprime_xz_of_isPrimitive_of_isSolution hr hs ht hsol hprim,
    isCoprime_yz_of_isPrimitive_of_isSolution hr hs ht hsol hprim⟩

theorem isCoprime_pow_of_isPrimitive_of_isSolution {r s t : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    {x y z : ℤ} (hsol : IsSolution r s t x y z) (hprim : IsPrimitive x y z) :
    IsCoprime (x ^ r) (y ^ s) :=
  (isCoprime_of_isPrimitive_aux hr hs hsol hprim).pow

theorem isCoprime_pow_xz_of_isPrimitive_of_isSolution {r s t : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (ht : 1 ≤ t) {x y z : ℤ} (hsol : IsSolution r s t x y z) (hprim : IsPrimitive x y z) :
    IsCoprime (x ^ r) (z ^ t) :=
  (isCoprime_xz_of_isPrimitive_of_isSolution hr hs ht hsol hprim).pow

theorem isCoprime_pow_yz_of_isPrimitive_of_isSolution {r s t : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (ht : 1 ≤ t) {x y z : ℤ} (hsol : IsSolution r s t x y z) (hprim : IsPrimitive x y z) :
    IsCoprime (y ^ s) (z ^ t) :=
  (isCoprime_yz_of_isPrimitive_of_isSolution hr hs ht hsol hprim).pow

/-! ### Positivity, Non-Triviality, and Logarithmic Height Bounds -/

theorem isNonTrivial_of_isPositive {x y z : ℤ} (h : IsPositive x y z) : IsNonTrivial x y z := by
  rcases h with ⟨hx, hy, hz⟩
  rw [isNonTrivial_iff]
  positivity

theorem logHeight_nonneg_of_isPositive (r s t : ℕ) {x y z : ℤ} (h : IsPositive x y z) :
    0 ≤ logHeight r s t (x, y, z) := by
  rcases h with ⟨hx, hy, hz⟩
  rw [logHeight_apply]
  apply Real.log_nonneg
  have hx1 : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hx.ne'
  have hy1 : 1 ≤ y.natAbs := Int.natAbs_pos.mpr hy.ne'
  have hz1 : 1 ≤ z.natAbs := Int.natAbs_pos.mpr hz.ne'
  have hprod : 1 ≤ x.natAbs ^ r * y.natAbs ^ s * z.natAbs ^ t := by
    calc 1 = 1 * 1 * 1 := by norm_num
      _ ≤ x.natAbs ^ r * y.natAbs ^ s * z.natAbs ^ t :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.one_le_pow r x.natAbs hx1)
          (Nat.one_le_pow s y.natAbs hy1)) (Nat.one_le_pow t z.natAbs hz1)
  exact Nat.one_le_cast.mpr hprod

theorem logHeight_pos_of_mem_posPrimitiveSolutions {r s t : ℕ} (ht : 1 ≤ t)
    {p : ℤ × ℤ × ℤ} (hp : p ∈ posPrimitiveSolutions r s t) :
    0 < logHeight r s t p := by
  rcases hp with ⟨⟨hx, hy, hz⟩, hsol, _⟩
  rw [isSolution_iff] at hsol
  rw [logHeight_apply]
  apply Real.log_pos
  have hxr : 1 ≤ p.1 ^ r := one_le_pow₀ (by omega)
  have hys : 1 ≤ p.2.1 ^ s := one_le_pow₀ (by omega)
  have hzt : 2 ≤ p.2.2 ^ t := by linarith
  have hz2 : 2 ≤ p.2.2.natAbs := by
    by_contra! hzlt
    have hz1 : p.2.2 = 1 := by omega
    rw [hz1, one_pow] at hzt
    omega
  have hx1 : 1 ≤ p.1.natAbs := Int.natAbs_pos.mpr hx.ne'
  have hy1 : 1 ≤ p.2.1.natAbs := Int.natAbs_pos.mpr hy.ne'
  have hzt_nat : 2 ≤ p.2.2.natAbs ^ t := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ p.2.2.natAbs ^ 1 := Nat.pow_le_pow_left hz2 1
      _ ≤ p.2.2.natAbs ^ t := Nat.pow_le_pow_right (by omega) ht
  have hprod : 2 ≤ p.1.natAbs ^ r * p.2.1.natAbs ^ s * p.2.2.natAbs ^ t := by
    calc 2 = 1 * 1 * 2 := by norm_num
      _ ≤ p.1.natAbs ^ r * p.2.1.natAbs ^ s * p.2.2.natAbs ^ t :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.one_le_pow r p.1.natAbs hx1)
          (Nat.one_le_pow s p.2.1.natAbs hy1)) hzt_nat
  have hcast : (2 : ℝ) ≤ ((p.1.natAbs ^ r * p.2.1.natAbs ^ s * p.2.2.natAbs ^ t : ℕ) : ℝ) :=
    Nat.ofNat_le_cast.mpr hprod
  linarith

theorem supLogHeight_eq_zero_of_empty {r s t : ℕ}
    (h : posPrimitiveSolutions r s t = ∅) :
    supLogHeight r s t = 0 := by
  rw [supLogHeight_apply, h, Set.image_empty, Real.sSup_empty]

theorem supLogHeight_nonneg (r s t : ℕ) :
    0 ≤ supLogHeight r s t := by
  rw [supLogHeight_apply]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨p, hp, rfl⟩
  exact logHeight_nonneg_of_isPositive r s t hp.1

theorem logHeight_le_supLogHeight {r s t : ℕ}
    (hbdd : BddAbove (logHeight r s t '' posPrimitiveSolutions r s t))
    {p : ℤ × ℤ × ℤ} (hp : p ∈ posPrimitiveSolutions r s t) :
    logHeight r s t p ≤ supLogHeight r s t := by
  rw [supLogHeight_apply]
  exact le_csSup hbdd (Set.mem_image_of_mem _ hp)

theorem supLogHeight_le_of_forall {r s t : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ p ∈ posPrimitiveSolutions r s t, logHeight r s t p ≤ B) :
    supLogHeight r s t ≤ B := by
  rw [supLogHeight_apply]
  refine Real.sSup_le ?_ hB
  rintro _ ⟨p, hp, rfl⟩
  exact h p hp

/-! ### Symmetries and Fermat's Last Theorem Connection -/

theorem posPrimitiveSolutions_swap (r s t : ℕ) (x y z : ℤ) :
    (x, y, z) ∈ posPrimitiveSolutions r s t ↔ (y, x, z) ∈ posPrimitiveSolutions s r t := by
  simp only [mem_posPrimitiveSolutions_iff]
  rw [@and_left_comm (0 < x) (0 < y) (0 < z), add_comm (x ^ r) (y ^ s), Int.gcd_comm x y]

theorem supLogHeight_swap (r s t : ℕ) :
    supLogHeight r s t = supLogHeight s r t := by
  rw [supLogHeight_apply, supLogHeight_apply]
  congr 1
  ext v
  constructor
  · rintro ⟨⟨x, y, z⟩, hmem, rfl⟩
    refine ⟨(y, x, z), (posPrimitiveSolutions_swap r s t x y z).mp hmem, ?_⟩
    simp only [logHeight_apply]
    rw [mul_comm (x.natAbs ^ r) (y.natAbs ^ s)]
  · rintro ⟨⟨y, x, z⟩, hmem, rfl⟩
    refine ⟨(x, y, z), (posPrimitiveSolutions_swap r s t x y z).mpr hmem, ?_⟩
    simp only [logHeight_apply]
    rw [mul_comm (y.natAbs ^ s) (x.natAbs ^ r)]

theorem posPrimitiveSolutions_empty_of_fermatLastTheoremFor {n : ℕ}
    (hflt : FermatLastTheoremFor n) :
    posPrimitiveSolutions n n n = ∅ := by
  rw [fermatLastTheoremFor_iff_int] at hflt
  ext ⟨x, y, z⟩
  simp only [mem_posPrimitiveSolutions_iff, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨hx, hy, hz⟩ hsol _
  exact hflt x y z hx.ne' hy.ne' hz.ne' hsol

theorem supLogHeight_eq_zero_of_fermatLastTheoremFor {n : ℕ}
    (hflt : FermatLastTheoremFor n) :
    supLogHeight n n n = 0 :=
  supLogHeight_eq_zero_of_empty (posPrimitiveSolutions_empty_of_fermatLastTheoremFor hflt)

/-! ### Reduction from Non-Trivial Primitive Solutions to Positive Primitive Solutions -/

private lemma isPrimitive_natAbs {x y z : ℤ} (h : IsPrimitive x y z) :
    IsPrimitive (x.natAbs : ℤ) (y.natAbs : ℤ) (z.natAbs : ℤ) := by
  rw [isPrimitive_iff, Int.gcd_def, Int.gcd_def, Int.natAbs_natCast, Int.natAbs_natCast,
    Int.natAbs_natCast]
  rw [isPrimitive_iff, Int.gcd_def, Int.gcd_def] at h
  exact h

private lemma pow_eq_natAbs_pow_or_neg (u : ℤ) (k : ℕ) :
    u ^ k = (u.natAbs : ℤ) ^ k ∨ u ^ k = -((u.natAbs : ℤ) ^ k) := by
  rcases Int.natAbs_eq u with hu | hu
  · left; exact congrArg (· ^ k) hu
  · rcases Nat.even_or_odd k with hk | hk
    · left; conv_lhs => rw [hu, hk.neg_pow]
    · right; conv_lhs => rw [hu, hk.neg_pow]

theorem isNonTrivial_primitive_to_positive {r s t : ℕ} {x y z : ℤ}
    (hsol : IsSolution r s t x y z) (hnt : IsNonTrivial x y z) (hprim : IsPrimitive x y z) :
    (posPrimitiveSolutions r s t).Nonempty ∨
      (posPrimitiveSolutions s t r).Nonempty ∨
      (posPrimitiveSolutions t r s).Nonempty := by
  rw [isSolution_iff] at hsol
  rw [isNonTrivial_iff] at hnt
  have hx0 : x ≠ 0 := fun h ↦ hnt (by simp [h])
  have hy0 : y ≠ 0 := fun h ↦ hnt (by simp [h])
  have hz0 : z ≠ 0 := fun h ↦ hnt (by simp [h])
  set a : ℤ := (x.natAbs : ℤ)
  set b : ℤ := (y.natAbs : ℤ)
  set c : ℤ := (z.natAbs : ℤ)
  have ha : 0 < a := Int.natCast_pos.mpr (Int.natAbs_pos.mpr hx0)
  have hb : 0 < b := Int.natCast_pos.mpr (Int.natAbs_pos.mpr hy0)
  have hc : 0 < c := Int.natCast_pos.mpr (Int.natAbs_pos.mpr hz0)
  have hprim_abc : IsPrimitive a b c := isPrimitive_natAbs hprim
  have hprim_bca : IsPrimitive b c a := isPrimitive_cyclic hprim_abc
  have hprim_cab : IsPrimitive c a b := isPrimitive_cyclic hprim_bca
  have hA : 0 < a ^ r := pow_pos ha r
  have hB : 0 < b ^ s := pow_pos hb s
  have hC : 0 < c ^ t := pow_pos hc t
  rcases pow_eq_natAbs_pow_or_neg x r with hxr | hxr <;>
    rcases pow_eq_natAbs_pow_or_neg y s with hys | hys <;>
    rcases pow_eq_natAbs_pow_or_neg z t with hzt | hzt
  · exact Or.inl ⟨(a, b, c), ⟨⟨ha, hb, hc⟩, by rw [isSolution_iff]; linarith, hprim_abc⟩⟩
  · exfalso; linarith
  · exact Or.inr (Or.inl ⟨(b, c, a), ⟨⟨hb, hc, ha⟩, by rw [isSolution_iff]; linarith, hprim_bca⟩⟩)
  · exact Or.inr (Or.inr ⟨(c, a, b), ⟨⟨hc, ha, hb⟩, by rw [isSolution_iff]; linarith, hprim_cab⟩⟩)
  · exact Or.inr (Or.inr ⟨(c, a, b), ⟨⟨hc, ha, hb⟩, by rw [isSolution_iff]; linarith, hprim_cab⟩⟩)
  · exact Or.inr (Or.inl ⟨(b, c, a), ⟨⟨hb, hc, ha⟩, by rw [isSolution_iff]; linarith, hprim_bca⟩⟩)
  · exfalso; linarith
  · exact Or.inl ⟨(a, b, c), ⟨⟨ha, hb, hc⟩, by rw [isSolution_iff]; linarith, hprim_abc⟩⟩

private lemma natAbs_pow_of_even {u : ℤ} {k : ℕ} (hk : Even k) :
    (u.natAbs : ℤ) ^ k = u ^ k := by
  rcases Int.natAbs_eq u with hu | hu
  · exact (congrArg (· ^ k) hu).symm
  · conv_rhs => rw [hu, hk.neg_pow]

theorem posPrimitiveSolutions_nonempty_of_even {r s t : ℕ}
    (hr : Even r) (hs : Even s) (ht : Even t) {x y z : ℤ}
    (hsol : IsSolution r s t x y z) (hnt : IsNonTrivial x y z) (hprim : IsPrimitive x y z) :
    (posPrimitiveSolutions r s t).Nonempty := by
  rw [isSolution_iff] at hsol
  rw [isNonTrivial_iff] at hnt
  have hx0 : x ≠ 0 := fun h ↦ hnt (by simp [h])
  have hy0 : y ≠ 0 := fun h ↦ hnt (by simp [h])
  have hz0 : z ≠ 0 := fun h ↦ hnt (by simp [h])
  refine ⟨(x.natAbs, y.natAbs, z.natAbs), ⟨⟨Int.natCast_pos.mpr (Int.natAbs_pos.mpr hx0),
    Int.natCast_pos.mpr (Int.natAbs_pos.mpr hy0),
    Int.natCast_pos.mpr (Int.natAbs_pos.mpr hz0)⟩, ?_, isPrimitive_natAbs hprim⟩⟩
  rw [isSolution_iff, natAbs_pow_of_even hr, natAbs_pow_of_even hs, natAbs_pow_of_even ht, hsol]

theorem posPrimitiveSolutions_nonempty_of_odd_all_neg {r s t : ℕ}
    (hr : Odd r) (hs : Odd s) (ht : Odd t) {x y z : ℤ}
    (hsol : IsSolution r s t x y z) (hx : x < 0) (hy : y < 0) (hz : z < 0)
    (hprim : IsPrimitive x y z) :
    (posPrimitiveSolutions r s t).Nonempty := by
  rw [isSolution_iff] at hsol
  refine ⟨(-x, -y, -z), ⟨⟨Int.neg_pos.mpr hx, Int.neg_pos.mpr hy, Int.neg_pos.mpr hz⟩, ?_, ?_⟩⟩
  · rw [isSolution_iff, hr.neg_pow, hs.neg_pow, ht.neg_pow]
    linarith
  · rw [isPrimitive_iff, Int.gcd_def, Int.gcd_def, Int.natAbs_neg, Int.natAbs_neg, Int.natAbs_neg]
    rw [isPrimitive_iff, Int.gcd_def, Int.gcd_def] at hprim
    exact hprim

theorem posPrimitiveSolutions_nonempty_of_odd_neg_left_right {r s t : ℕ}
    (hr : Odd r) (hs : Odd s) (ht : Odd t) {x y z : ℤ}
    (hsol : IsSolution r s t x y z) (hx : x < 0) (hy : y < 0) (hprim : IsPrimitive x y z) :
    (posPrimitiveSolutions r s t).Nonempty := by
  have hz : z < 0 := by
    by_contra! hz0
    have hzt : 0 ≤ z ^ t := pow_nonneg hz0 t
    have hxr : x ^ r < 0 := hr.pow_neg hx
    have hys : y ^ s < 0 := hs.pow_neg hy
    rw [isSolution_iff] at hsol
    linarith
  exact posPrimitiveSolutions_nonempty_of_odd_all_neg hr hs ht hsol hx hy hz hprim

theorem posPrimitiveSolutions_nonempty_of_diag {n : ℕ} {x y z : ℤ}
    (hsol : IsSolution n n n x y z) (hnt : IsNonTrivial x y z) (hprim : IsPrimitive x y z) :
    (posPrimitiveSolutions n n n).Nonempty := by
  rcases isNonTrivial_primitive_to_positive hsol hnt hprim with h | h | h <;> exact h

theorem posPrimitiveSolutions_nonempty_of_pos_left_right {r s t : ℕ} {x y z : ℤ}
    (hsol : IsSolution r s t x y z) (hx : 0 < x) (hy : 0 < y) (hprim : IsPrimitive x y z) :
    (posPrimitiveSolutions r s t).Nonempty := by
  rw [isSolution_iff] at hsol
  have hzt : 2 ≤ z ^ t := by
    have hxr : 1 ≤ x ^ r := one_le_pow₀ (by omega)
    have hys : 1 ≤ y ^ s := one_le_pow₀ (by omega)
    linarith
  rcases lt_trichotomy 0 z with hz | rfl | hz
  · exact ⟨(x, y, z), ⟨⟨hx, hy, hz⟩, hsol, hprim⟩⟩
  · have : (0 : ℤ) ^ t ≤ 1 := by
      rcases eq_or_ne t 0 with rfl | ht0 <;> simp [*]
    omega
  · rcases Nat.even_or_odd t with ht | ht
    · refine ⟨(x, y, -z), ⟨⟨hx, hy, Int.neg_pos.mpr hz⟩, ?_, ?_⟩⟩
      · rw [isSolution_iff, ht.neg_pow, hsol]
      · rw [isPrimitive_iff, Int.gcd_def, Int.gcd_def, Int.natAbs_neg]
        rw [isPrimitive_iff, Int.gcd_def, Int.gcd_def] at hprim
        exact hprim
    · exact absurd (ht.pow_neg hz) (by omega)

/-! ### Orbifold Euler Characteristic Classification -/

theorem eulerChar_pos_of_two_two {t : ℕ} (ht : 2 ≤ t) : 0 < eulerChar 2 2 t := by
  rw [eulerChar_apply]
  have htpos : (0 : ℚ) < t := Nat.cast_pos.mpr (by omega)
  have heq : (1 : ℚ) / (2 : ℕ) + 1 / (2 : ℕ) + 1 / t - 1 = 1 / t := by ring
  rw [heq]
  exact one_div_pos.mpr htpos

theorem eulerChar_pos_two_three_three : 0 < eulerChar 2 3 3 := by norm_num [eulerChar_apply]

theorem eulerChar_pos_two_three_four : 0 < eulerChar 2 3 4 := by norm_num [eulerChar_apply]

theorem eulerChar_pos_two_three_five : 0 < eulerChar 2 3 5 := by norm_num [eulerChar_apply]

theorem eulerChar_eq_zero_three_three_three : eulerChar 3 3 3 = 0 := by norm_num [eulerChar_apply]

theorem eulerChar_eq_zero_two_four_four : eulerChar 2 4 4 = 0 := by norm_num [eulerChar_apply]

theorem eulerChar_eq_zero_two_three_six : eulerChar 2 3 6 = 0 := by norm_num [eulerChar_apply]

theorem eulerChar_neg_of_ge_three_not_all_three {r s t : ℕ}
    (hr : 3 ≤ r) (hs : 3 ≤ s) (ht : 3 ≤ t) (hne : ¬ (r = 3 ∧ s = 3 ∧ t = 3)) :
    eulerChar r s t < 0 := by
  rw [eulerChar_apply]
  have hle : ∀ {n m : ℕ}, 1 ≤ m → m ≤ n → (1 : ℚ) / n ≤ 1 / m := fun hm hmn ↦
    one_div_le_one_div_of_le (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hmn)
  have hr3 := hle (by decide) hr
  have hs3 := hle (by decide) hs
  have ht3 := hle (by decide) ht
  rcases (by omega : 4 ≤ r ∨ 4 ≤ s ∨ 4 ≤ t) with hr4 | hs4 | ht4
  · have := hle (by decide) hr4; linarith
  · have := hle (by decide) hs4; linarith
  · have := hle (by decide) ht4; linarith

/-! ### Concrete Witnesses -/

theorem mem_posPrimitiveSolutions_two_two_two :
    (3, 4, 5) ∈ posPrimitiveSolutions 2 2 2 := by rw [mem_posPrimitiveSolutions_iff]; decide

theorem mem_posPrimitiveSolutions_seven_three_two :
    (1, 2, 3) ∈ posPrimitiveSolutions 7 3 2 := by rw [mem_posPrimitiveSolutions_iff]; decide

theorem mem_posPrimitiveSolutions_five_two_four :
    (2, 7, 3) ∈ posPrimitiveSolutions 5 2 4 := by rw [mem_posPrimitiveSolutions_iff]; decide

theorem not_mem_posPrimitiveSolutions_two_two_two :
    (6, 8, 10) ∉ posPrimitiveSolutions 2 2 2 := by rw [mem_posPrimitiveSolutions_iff]; decide

theorem not_mem_posPrimitiveSolutions_three_three_three :
    (0, 1, 1) ∉ posPrimitiveSolutions 3 3 3 := by rw [mem_posPrimitiveSolutions_iff]; decide

theorem supLogHeight_four_four_four : supLogHeight 4 4 4 = 0 :=
  supLogHeight_eq_zero_of_fermatLastTheoremFor fermatLastTheoremFour

end GeneralizedFermat

end
