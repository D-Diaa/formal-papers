module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Dedekind Zeta Value of `ℚ(√5)` and Golden Norm Series

Evaluates `L(2, χ₅) = 4π² / (25√5)`, proves `(goldenNormCount m : ℤ) = ∑ d ∈ m.divisors, χ₅(d)`
via the norm-Euclidean ring `ℤ[φ]`, and deduces
`∑_{a≥1, b≥0} (a² + 3ab + b²)⁻² = 2π⁴ / (75√5)`.

## Main declarations
- `NumberTheory.Discrepancy.chi5`, `NumberTheory.Discrepancy.hasSum_chi5_div_sq`
- `NumberTheory.Discrepancy.goldenNormCount`,
  `NumberTheory.Discrepancy.goldenNormCount_eq_sum_divisors`
- `NumberTheory.Discrepancy.hasSum_goldenNorm_inv_sq`,
  `NumberTheory.Discrepancy.summable_goldenNorm_inv_sq`,
  `NumberTheory.Discrepancy.tsum_goldenNorm_inv_sq`
-/

@[expose] public section

namespace NumberTheory.Discrepancy

open Filter Finset
open scoped Topology goldenRatio

/-! ### Section 1: Legendre character modulo 5 and `L(2, χ₅)` -/

/-- The real primitive Dirichlet character modulo `5`, equal to the Legendre symbol `(· / 5)`. -/
def chi5 (n : ℕ) : ℤ :=
  match n % 5 with | 1 | 4 => 1 | 2 | 3 => -1 | _ => 0

theorem chi5_def (n : ℕ) :
    chi5 n = match n % 5 with | 1 | 4 => 1 | 2 | 3 => -1 | _ => 0 := rfl

@[simp] theorem chi5_zero : chi5 0 = 0 := rfl

@[simp] theorem chi5_one : chi5 1 = 1 := rfl

@[simp] theorem chi5_mod (n : ℕ) : chi5 (n % 5) = chi5 n := by simp only [chi5_def, Nat.mod_mod]

theorem chi5_add_five (n : ℕ) : chi5 (n + 5) = chi5 n := by simp only [chi5_def, Nat.add_mod_right]

/-- `chi5` is completely multiplicative on `ℕ`. -/
theorem chi5_mul (a b : ℕ) : chi5 (a * b) = chi5 a * chi5 b := by
  rw [← chi5_mod (a * b), Nat.mul_mod, ← chi5_mod a, ← chi5_mod b]
  have := Nat.mod_lt a (by decide : 0 < 5); have := Nat.mod_lt b (by decide : 0 < 5)
  interval_cases (a % 5) <;> interval_cases (b % 5) <;> rfl

private lemma chi5_pow (a k : ℕ) : chi5 (a ^ k) = chi5 a ^ k := by
  induction k with | zero => simp | succ k ih => rw [pow_succ, chi5_mul, ih, pow_succ]

private lemma cos_diff_eq_chi5 (n : ℕ) :
    Real.cos (2 * Real.pi * n * (1 / 5)) - Real.cos (2 * Real.pi * n * (2 / 5)) =
      (Real.sqrt 5 / 2) * (chi5 n : ℝ) := by
  have hdiv : (n : ℝ) = 5 * (n / 5 : ℕ) + (n % 5 : ℕ) := by
    exact_mod_cast (Nat.div_add_mod n 5).symm
  have hper (c : ℕ) : Real.cos (2 * Real.pi * n * ((c : ℝ) / 5)) =
      Real.cos (2 * Real.pi * (n % 5 : ℕ) * ((c : ℝ) / 5)) := by
    rw [show 2 * Real.pi * n * ((c : ℝ) / 5) =
      2 * Real.pi * (n % 5 : ℕ) * ((c : ℝ) / 5) + (c * (n / 5) : ℕ) * (2 * Real.pi) by
        rw [hdiv]; push_cast; ring, Real.cos_add_nat_mul_two_pi]
  have h1 := hper 1; have h2 := hper 2; push_cast at h1 h2; rw [h1, h2, ← chi5_mod n]
  have hlt : n % 5 < 5 := Nat.mod_lt n (by decide); let θ := 2 * Real.pi / 5
  have c1 : Real.cos θ = (Real.sqrt 5 - 1) / 4 := by
    rw [show θ = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have c2 : Real.cos (2 * θ) = -(1 + Real.sqrt 5) / 4 := by
    rw [show 2 * θ = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub, Real.cos_pi_div_five]; ring
  interval_cases (n % 5) <;> simp only [chi5_def, Nat.cast_one, Nat.cast_ofNat]
  · simp
  · rw [show 2 * Real.pi * 1 * (1 / 5) = θ by ring, show 2 * Real.pi * 1 * (2 / 5) = 2 * θ by ring,
      c1, c2]; norm_num; ring
  · rw [show 2 * Real.pi * 2 * (1 / 5) = 2 * θ by ring,
      show 2 * Real.pi * 2 * (2 / 5) = 2 * Real.pi - θ by ring, Real.cos_two_pi_sub, c1, c2]
    norm_num; ring
  · rw [show 2 * Real.pi * 3 * (1 / 5) = 2 * Real.pi - 2 * θ by ring,
      show 2 * Real.pi * 3 * (2 / 5) = θ + 2 * Real.pi by ring,
      Real.cos_two_pi_sub, Real.cos_add_two_pi, c1, c2]; norm_num; ring
  · rw [show 2 * Real.pi * 4 * (1 / 5) = 2 * Real.pi - θ by ring,
      show 2 * Real.pi * 4 * (2 / 5) = (2 * Real.pi - 2 * θ) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_two_pi_sub, Real.cos_two_pi_sub, c1, c2]; norm_num; ring

private lemma bernoulli_two_eval_real (x : ℝ) :
    (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)).eval x = x ^ 2 - x + 1 / 6 := by
  rw [Polynomial.eval_map, Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_monomial, Nat.choose_self,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, Nat.cast_ofNat, eq_ratCast,
    bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1), bernoulli'_two]
  norm_num; ring

/-- Exact evaluation of the Dirichlet `L`-value `L(2, χ₅) = 4π² / (25√5)`. -/
theorem hasSum_chi5_div_sq :
    HasSum (fun n : ℕ ↦ (chi5 n : ℝ) / (n : ℝ) ^ 2) (4 * Real.pi ^ 2 / (25 * Real.sqrt 5)) := by
  have h1 := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero (x := (1 / 5 : ℝ)) (by norm_num)
  have h2 := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero (x := (2 / 5 : ℝ)) (by norm_num)
  have hsqrt : Real.sqrt 5 ≠ 0 := by positivity
  convert (h1.sub h2).mul_left (2 / Real.sqrt 5) using 1
  · ext n; simp only [mul_one, ← mul_sub, cos_diff_eq_chi5]; field_simp
  · simp only [mul_one, bernoulli_two_eval_real, Nat.factorial]; field_simp; ring

/-! ### Section 2: Representations by `a² + 3ab + b²` via `ℤ[φ]` -/

/-- Number of integer pairs `(a, b)` with `a ≥ 1`, `b ≥ 0`, and `a² + 3ab + b² = m`. -/
def goldenNormCount (m : ℕ) : ℕ :=
  ((Finset.Icc 1 m ×ˢ Finset.Icc 0 m).filter fun p ↦ p.1 ^ 2 + 3 * p.1 * p.2 + p.2 ^ 2 = m).card

theorem goldenNormCount_def (m : ℕ) :
    goldenNormCount m = ((Finset.Icc 1 m ×ˢ Finset.Icc 0 m).filter
      fun p ↦ p.1 ^ 2 + 3 * p.1 * p.2 + p.2 ^ 2 = m).card := rfl

@[simp] theorem goldenNormCount_zero : goldenNormCount 0 = 0 := by decide

@[simp] theorem goldenNormCount_one : goldenNormCount 1 = 1 := by decide

theorem goldenNormCount_two : goldenNormCount 2 = 0 := by decide

private abbrev GoldenInt : Type := QuadraticAlgebra ℤ 1 1

namespace GoldenInt
open scoped QuadraticAlgebra

private abbrev norm (x : GoldenInt) : ℤ := QuadraticAlgebra.norm x

private def absNorm (x : GoldenInt) : ℕ := (norm x).natAbs

private def canon (p : ℕ × ℕ) : GoldenInt := ⟨(p.1 + 1 : ℕ) + (p.2 : ℕ), (p.2 : ℕ)⟩

private lemma norm_eq (x : GoldenInt) : norm x = x.re ^ 2 + x.re * x.im - x.im ^ 2 := by
  simp [norm, QuadraticAlgebra.norm_def]; ring

private lemma norm_star (x : GoldenInt) : norm (star x) = norm x := by
  simp only [norm_eq, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, one_mul]; ring

private lemma mul_star_eq (x : GoldenInt) : x * star x = (norm x : GoldenInt) := by
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star]; rfl

private lemma absNorm_natCast (n : ℕ) : absNorm (n : GoldenInt) = n ^ 2 := by simp [absNorm, norm]

private lemma absNorm_mul (x y : GoldenInt) : absNorm (x * y) = absNorm x * absNorm y := by
  simp [absNorm, norm, map_mul, Int.natAbs_mul]

private lemma absNorm_pow (x : GoldenInt) (k : ℕ) : absNorm (x ^ k) = absNorm x ^ k := by
  induction k with
  | zero => simp [absNorm, norm]
  | succ k ih => rw [pow_succ, absNorm_mul, ih, pow_succ]

private lemma absNorm_star (x : GoldenInt) : absNorm (star x) = absNorm x := by simp [absNorm]

private lemma absNorm_canon (p : ℕ × ℕ) :
    absNorm (canon p) = (p.1 + 1) ^ 2 + 3 * (p.1 + 1) * p.2 + p.2 ^ 2 := by
  rw [absNorm, show norm (canon p) = ((p.1 + 1) ^ 2 + 3 * (p.1 + 1) * p.2 + p.2 ^ 2 : ℕ) by
    simp only [canon, norm_eq]; push_cast; ring, Int.natAbs_natCast]

private noncomputable def emb (r : ℝ) (hr : r ^ 2 = r + 1) : GoldenInt →+* ℝ :=
  { toFun := fun x ↦ (x.re : ℝ) + (x.im : ℝ) * r
    map_one' := by simp, map_zero' := by simp, map_add' := fun _ _ ↦ by simp; ring
    map_mul' := fun x y ↦ by simp; linear_combination -(x.im : ℝ) * (y.im : ℝ) * hr }

private noncomputable abbrev emb1 : GoldenInt →+* ℝ := emb φ Real.goldenRatio_sq

private noncomputable abbrev emb2 : GoldenInt →+* ℝ := emb ψ Real.goldenConj_sq

private lemma emb1_mul_emb2 (x : GoldenInt) : emb1 x * emb2 x = (norm x : ℝ) := by
  simp only [emb1, emb2, emb, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, norm_eq]; push_cast
  linear_combination (x.re : ℝ) * (x.im : ℝ) * Real.goldenRatio_add_goldenConj +
    (x.im : ℝ) ^ 2 * Real.goldenRatio_mul_goldenConj

private lemma emb1_eq_zero_iff (x : GoldenInt) : emb1 x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  simp only [emb1, emb, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at h
  have hb : x.im = 0 := by
    by_contra hne; refine Real.goldenRatio_irrational ⟨(-x.re : ℚ) / (x.im : ℚ), ?_⟩
    push_cast; rw [div_eq_iff (Int.cast_ne_zero.mpr hne)]; linarith
  have ha : x.re = 0 := by simpa [hb] using h
  ext <;> simp [ha, hb]

private lemma norm_eq_zero_iff (x : GoldenInt) : norm x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [norm, h]⟩
  rcases mul_eq_zero.mp (by rw [emb1_mul_emb2, h, Int.cast_zero]) with h1 | h2
  · exact (emb1_eq_zero_iff x).mp h1
  · have h1 : emb1 (star x) = 0 := by
      simp only [emb1, emb2, emb, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, one_mul, Int.cast_add, Int.cast_neg]
        at h2 ⊢
      linear_combination h2 + (x.im : ℝ) * Real.goldenRatio_add_goldenConj
    simpa [star_star] using congrArg star ((emb1_eq_zero_iff (star x)).mp h1)

private lemma absNorm_eq_zero_iff (x : GoldenInt) : absNorm x = 0 ↔ x = 0 := by
  rw [absNorm, Int.natAbs_eq_zero, norm_eq_zero_iff]

private lemma absNorm_ne_zero_iff (x : GoldenInt) : absNorm x ≠ 0 ↔ x ≠ 0 :=
  (absNorm_eq_zero_iff x).not

private lemma canon_ne_zero (p : ℕ × ℕ) : canon p ≠ 0 := by
  rw [← absNorm_ne_zero_iff, absNorm_canon]; positivity

private def divRound (u n : ℤ) : ℤ :=
  let rpos (m : ℤ) := if 2 * (u % m) ≤ m then u / m else u / m + 1
  if 0 < n then rpos n else if n < 0 then -rpos (-n) else 0

private lemma two_mul_abs_sub_divRound_le {u n : ℤ} (hn : n ≠ 0) :
    2 * |u - divRound u n * n| ≤ |n| := by
  have hpos {m : ℤ} (hm : 0 < m) :
      2 * |u - (if 2 * (u % m) ≤ m then u / m else u / m + 1) * m| ≤ m := by
    have := Int.emod_nonneg u hm.ne'; have := Int.emod_lt_of_pos u hm
    have := Int.emod_add_mul_ediv u m; split_ifs
    · rw [show u - u / m * m = u % m by linarith, abs_of_nonneg (by omega)]; omega
    · rw [show u - (u / m + 1) * m = -(m - u % m) by linarith, abs_neg, abs_of_pos (by omega)]
      omega
  by_cases hp : 0 < n
  · simpa [divRound, hp, abs_of_pos hp] using hpos hp
  · have hneg : n < 0 := lt_of_le_of_ne (not_lt.mp hp) hn
    simpa [divRound, hp, hneg, abs_of_neg hneg, sub_eq_add_neg, mul_neg] using
      hpos (neg_pos.mpr hneg)

private def quot (x y : GoldenInt) : GoldenInt :=
  if y = 0 then 0 else ⟨divRound (x * star y).re (norm y), divRound (x * star y).im (norm y)⟩

private lemma absNorm_sub_mul_quot_lt (x : GoldenInt) {y : GoldenInt} (hy : y ≠ 0) :
    absNorm (x - y * quot x y) < absNorm y := by
  set n := norm y; have hn : n ≠ 0 := by rwa [ne_eq, norm_eq_zero_iff]
  set r := x - y * quot x y; set z := x * star y
  have hrc : r * star y = ⟨z.re - divRound z.re n * n, z.im - divRound z.im n * n⟩ := by
    rw [show r * star y = z - quot x y * (n : GoldenInt) by
        dsimp only [r, z]; rw [sub_mul, mul_assoc, mul_comm (quot x y), ← mul_assoc, mul_star_eq]
        ring,
      show quot x y = ⟨divRound z.re n, divRound z.im n⟩ by simp [quot, hy, z, n]]; ext <;> simp
  set r₁ := z.re - divRound z.re n * n; set r₂ := z.im - divRound z.im n * n
  have hr1 := two_mul_abs_sub_divRound_le (u := z.re) hn
  have hr2 := two_mul_abs_sub_divRound_le (u := z.im) hn
  have h42 (c d : ℤ) (hc : 2 * |c| ≤ |n|) (hd : 2 * |d| ≤ |n|) :
      (4 * c + 2 * d) ^ 2 ≤ 9 * n ^ 2 := by
    have hle : |4 * c + 2 * d| ≤ 3 * |n| := by
      have := abs_add_le (4 * c) (2 * d); simp only [abs_mul] at this
      rw [show |(4 : ℤ)| = 4 by decide, show |(2 : ℤ)| = 2 by decide] at this; linarith
    have := mul_self_le_mul_self (abs_nonneg _) hle; nlinarith [sq_abs (4 * c + 2 * d), sq_abs n]
  have hsq1 := h42 r₁ r₂ hr1 hr2
  have hsq2 : (4 * r₂ - 2 * r₁) ^ 2 ≤ 9 * n ^ 2 := by
    simpa [sub_eq_add_neg, mul_neg] using h42 r₂ (-r₁) hr2 (by simpa using hr1)
  have hnorm_ry : norm (r * star y) = r₁ ^ 2 + r₁ * r₂ - r₂ ^ 2 := by rw [hrc, norm_eq]
  have hbound : 16 * |norm (r * star y)| ≤ 9 * n ^ 2 := by
    have h1 : 16 * norm (r * star y) ≤ 9 * n ^ 2 := by nlinarith [hnorm_ry, hsq1, sq_nonneg r₂]
    have h2 : -16 * norm (r * star y) ≤ 9 * n ^ 2 := by nlinarith [hnorm_ry, hsq2, sq_nonneg r₁]
    rcases le_or_gt 0 (norm (r * star y)) with hnn | hneg
    · rw [abs_of_nonneg hnn]; exact h1
    · rw [abs_of_neg hneg]; linarith
  have hmul : |norm (r * star y)| = |norm r| * |n| := by
    rw [norm, map_mul, ← norm, ← norm, norm_star, abs_mul]
  have hlt : |norm r| < |n| := by nlinarith [hbound, hmul, sq_abs n, abs_pos.mpr hn]
  exact Int.ofNat_lt.mp (by simpa [absNorm, Int.natCast_natAbs, n] using hlt)

private instance : Nontrivial GoldenInt :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg QuadraticAlgebra.re h)⟩⟩

private instance : EuclideanDomain GoldenInt where
  quotient := quot
  quotient_zero x := by simp [quot]
  remainder x y := x - y * quot x y
  quotient_mul_add_remainder_eq x y := by ring
  r x y := absNorm x < absNorm y
  r_wellFounded := InvImage.wf absNorm wellFounded_lt
  remainder_lt x y hy := absNorm_sub_mul_quot_lt x hy
  mul_left_not_lt x y hy := by
    rw [not_lt, absNorm_mul]
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero ((absNorm_ne_zero_iff y).mpr hy))

private lemma isUnit_iff_absNorm_eq_one (x : GoldenInt) : IsUnit x ↔ absNorm x = 1 := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun h ↦ ?_⟩
  · have h1 : absNorm x * absNorm (u⁻¹ : GoldenIntˣ) = 1 := by
      rw [← absNorm_mul, ← hu, Units.mul_inv]; simp [absNorm, norm]
    exact Nat.eq_one_of_mul_eq_one_right h1
  · rcases Int.natAbs_eq_iff.mp h with hpos | hneg
    · exact isUnit_iff_exists_inv.mpr ⟨star x, by rw [mul_star_eq, hpos]; rfl⟩
    · exact isUnit_iff_exists_inv.mpr ⟨-star x, by rw [mul_neg, mul_star_eq, hneg]; simp⟩

private lemma absNorm_eq_of_associated {x y : GoldenInt} (h : Associated x y) :
    absNorm x = absNorm y := by
  rcases h with ⟨u, rfl⟩
  rw [absNorm_mul, (isUnit_iff_absNorm_eq_one u).mp u.isUnit, mul_one]

private lemma associated_of_dvd_of_absNorm_eq {x y : GoldenInt} (hdvd : x ∣ y)
    (hN : absNorm x = absNorm y) (hy : y ≠ 0) : Associated x y := by
  rcases hdvd with ⟨k, rfl⟩
  have hkN : absNorm k = 1 := Nat.eq_of_mul_eq_mul_left
    (Nat.pos_of_ne_zero (hN ▸ (absNorm_ne_zero_iff _).mpr hy)) (by rw [← absNorm_mul, mul_one, hN])
  exact ⟨((isUnit_iff_absNorm_eq_one k).mpr hkN).unit, by simp⟩

private lemma associated_of_mul_left {c a b : GoldenInt} (hc : c ≠ 0)
    (h : Associated (c * a) (c * b)) : Associated a b := by
  rcases h with ⟨u, hu⟩; exact ⟨u, mul_left_cancel₀ hc (by simpa [mul_assoc] using hu)⟩

private lemma associated_of_mul_right {c a b : GoldenInt} (hc : c ≠ 0)
    (h : Associated (a * c) (b * c)) : Associated a b :=
  associated_of_mul_left hc (by simpa [mul_comm] using h)

private lemma dvd_absNorm_of_dvd {x y : GoldenInt} (h : x ∣ y) : absNorm x ∣ absNorm y := by
  rcases h with ⟨k, rfl⟩; exact ⟨absNorm k, absNorm_mul x k⟩

private lemma isCoprime_of_isUnit_gcd {x y : GoldenInt}
    (h : IsUnit (EuclideanDomain.gcd x y)) : IsCoprime x y := by
  obtain ⟨u, hu⟩ := h
  refine ⟨(u⁻¹ : GoldenIntˣ) * EuclideanDomain.gcdA x y,
    (u⁻¹ : GoldenIntˣ) * EuclideanDomain.gcdB x y, ?_⟩
  have hgb := EuclideanDomain.gcd_eq_gcd_ab x y; rw [← hu] at hgb
  calc ((u⁻¹ : GoldenIntˣ) * EuclideanDomain.gcdA x y) * x +
        ((u⁻¹ : GoldenIntˣ) * EuclideanDomain.gcdB x y) * y
      = (u⁻¹ : GoldenIntˣ) * (x * EuclideanDomain.gcdA x y + y * EuclideanDomain.gcdB x y) := by
          ring
    _ = (u⁻¹ : GoldenIntˣ) * (u : GoldenInt) := by rw [← hgb]
    _ = 1 := Units.inv_mul u

private lemma isCoprime_of_coprime_absNorm {x y : GoldenInt}
    (h : Nat.Coprime (absNorm x) (absNorm y)) : IsCoprime x y :=
  isCoprime_of_isUnit_gcd <| (isUnit_iff_absNorm_eq_one _).mpr <|
    Nat.eq_one_of_dvd_coprimes h (dvd_absNorm_of_dvd (EuclideanDomain.gcd_dvd_left x y))
      (dvd_absNorm_of_dvd (EuclideanDomain.gcd_dvd_right x y))

private def uφ : GoldenIntˣ := ⟨⟨0, 1⟩, ⟨-1, 1⟩, by ext <;> decide, by ext <;> decide⟩

private lemma emb_uφ_zpow (r : ℝ) (hr : r ^ 2 = r + 1) (hr0 : r ≠ 0) (k : ℤ) :
    emb r hr ((uφ ^ k : GoldenIntˣ) : GoldenInt) = r ^ k := by
  have h1 : emb r hr (uφ : GoldenInt) = r := by simp [emb, uφ]
  have hinv : emb r hr ((uφ⁻¹ : GoldenIntˣ) : GoldenInt) = r⁻¹ := by
    apply mul_left_cancel₀ hr0
    calc r * emb r hr ((uφ⁻¹ : GoldenIntˣ) : GoldenInt)
        = emb r hr (uφ : GoldenInt) * emb r hr ((uφ⁻¹ : GoldenIntˣ) : GoldenInt) := by rw [h1]
      _ = emb r hr ((uφ : GoldenInt) * ((uφ⁻¹ : GoldenIntˣ) : GoldenInt)) := (map_mul _ _ _).symm
      _ = 1 := by rw [Units.mul_inv, map_one]
      _ = r * r⁻¹ := (mul_inv_cancel₀ hr0).symm
  cases k with
  | ofNat n => simp [Units.val_pow_eq_pow_val, h1]
  | negSucc n => simp [zpow_negSucc, hinv]

private lemma mem_sector_iff (y : GoldenInt) :
    (∃ p : ℕ × ℕ, y = canon p) ↔
      0 < emb2 y ∧ emb2 y ≤ emb1 y ∧ emb1 y < φ ^ 4 * emb2 y := by
  have hsqrt : 0 < √5 := Real.sqrt_pos.mpr (by norm_num)
  have hdiff : emb1 y - emb2 y = (y.im : ℝ) * √5 := by
    simp only [emb1, emb2, emb, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    linear_combination (y.im : ℝ) * Real.goldenRatio_sub_goldenConj
  have hhi_id : φ ^ 2 * emb2 y - ψ ^ 2 * emb1 y = ((y.re - y.im : ℤ) : ℝ) * √5 := by
    simp only [emb1, emb2, emb, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Int.cast_sub]
    linear_combination (y.re : ℝ) * (Real.goldenRatio_sq - Real.goldenConj_sq +
      Real.goldenRatio_sub_goldenConj) + (y.im : ℝ) * ((φ - ψ) * Real.goldenRatio_mul_goldenConj -
      Real.goldenRatio_sub_goldenConj)
  have hφψ2 : φ ^ 2 * ψ ^ 2 = 1 := by
    rw [← mul_pow, Real.goldenRatio_mul_goldenConj]; norm_num
  have h4 : φ ^ 4 * emb2 y - emb1 y = φ ^ 2 * (φ ^ 2 * emb2 y - ψ ^ 2 * emb1 y) := by
    linear_combination emb1 y * hφψ2
  constructor
  · rintro ⟨p, rfl⟩
    have h2pos : 0 < emb2 (canon p) := by
      have : emb2 (canon p) = ((p.1 + 1 : ℕ) : ℝ) + (p.2 : ℝ) * ψ ^ 2 := by
        simp only [canon, emb2, emb, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Int.cast_add,
          Int.cast_natCast]
        linear_combination -(p.2 : ℝ) * Real.goldenConj_sq
      rw [this]; positivity
    refine ⟨h2pos, ?_, ?_⟩
    · have : 0 ≤ emb1 (canon p) - emb2 (canon p) := by rw [hdiff]; simp only [canon]; positivity
      linarith
    · have hsub : ((canon p).re - (canon p).im : ℤ) = (p.1 + 1 : ℕ) := by simp [canon]
      have hpos : 0 < φ ^ 2 * emb2 (canon p) - ψ ^ 2 * emb1 (canon p) := by
        rw [hhi_id, hsub]; positivity
      have : 0 < φ ^ 4 * emb2 (canon p) - emb1 (canon p) := by rw [h4]; positivity
      linarith
  · rintro ⟨_, hle, hlt⟩
    have him_nn : 0 ≤ y.im := by
      exact_mod_cast nonneg_of_mul_nonneg_left (by linarith : 0 ≤ (y.im : ℝ) * √5) hsqrt
    have hsub_pos : 0 < y.re - y.im := by
      have hpos : 0 < φ ^ 2 * emb2 y - ψ ^ 2 * emb1 y :=
        pos_of_mul_pos_right (by linarith : 0 < φ ^ 2 * (φ ^ 2 * emb2 y - ψ ^ 2 * emb1 y))
          (sq_nonneg φ)
      rw [hhi_id] at hpos
      exact_mod_cast pos_of_mul_pos_left hpos hsqrt.le
    refine ⟨((y.re - y.im - 1).toNat, y.im.toNat), ?_⟩
    ext <;> simp [canon] <;> omega

private lemma canon_injective : Function.Injective canon := by
  intro p q h
  have h1 := congrArg QuadraticAlgebra.re h; have h2 := congrArg QuadraticAlgebra.im h
  simp only [canon] at h1 h2; ext <;> omega

private lemma exists_canon_associated {x : GoldenInt} (hx : x ≠ 0) :
    ∃ p : ℕ × ℕ, Associated x (canon p) := by
  have hφψ2 : φ ^ 2 * ψ ^ 2 = 1 := by
    rw [← mul_pow, Real.goldenRatio_mul_goldenConj]; norm_num
  have hrat_zpow (m : ℤ) :
      emb1 ((uφ ^ (2 * m) : GoldenIntˣ) : GoldenInt) = φ ^ (2 * m) ∧
      emb2 ((uφ ^ (2 * m) : GoldenIntˣ) : GoldenInt) = (φ ^ (2 * m))⁻¹ := by
    refine ⟨emb_uφ_zpow φ Real.goldenRatio_sq Real.goldenRatio_ne_zero (2 * m), ?_⟩
    rw [emb_uφ_zpow ψ Real.goldenConj_sq Real.goldenConj_ne_zero (2 * m), zpow_mul,
      show (ψ : ℝ) ^ (2 : ℤ) = ψ ^ 2 by norm_cast, eq_inv_of_mul_eq_one_right hφψ2, inv_zpow,
      show (φ ^ 2) ^ m = φ ^ (2 * m) by rw [← zpow_natCast φ 2, ← zpow_mul]; rfl]
  have hnx : norm x ≠ 0 := by rwa [ne_eq, norm_eq_zero_iff]
  let x₁ : GoldenInt := if 0 < norm x then x else x * (uφ : GoldenInt)
  have hx₁_ass : Associated x x₁ := by
    dsimp only [x₁]; split_ifs
    · exact Associated.refl x
    · exact ⟨uφ, rfl⟩
  have hx₁_pos : 0 < norm x₁ := by
    dsimp only [x₁]; split_ifs with h
    · exact h
    · have huφN : norm (uφ : GoldenInt) = -1 := by decide
      rw [norm, map_mul, ← norm, ← norm, huφN]
      linarith [lt_of_le_of_ne (not_lt.mp h) hnx]
  have hx₁_e1 : emb1 x₁ ≠ 0 := fun h0 ↦ hx₁_pos.ne' (by
    have := emb1_mul_emb2 x₁; rw [h0, zero_mul] at this; exact_mod_cast this.symm)
  let x₂ : GoldenInt := if 0 < emb1 x₁ then x₁ else -x₁
  have hx₂_ass : Associated x₁ x₂ := by
    dsimp only [x₂]; split_ifs
    · exact Associated.refl x₁
    · exact ⟨-1, by simp⟩
  have hx₂_e1 : 0 < emb1 x₂ := by
    dsimp only [x₂]; split_ifs with h
    · exact h
    · rw [map_neg]; linarith [lt_of_le_of_ne (not_lt.mp h) hx₁_e1]
  have hx₂_e2 : 0 < emb2 x₂ := by
    have hN2 : norm x₂ = norm x₁ := by
      dsimp only [x₂]; split_ifs
      · rfl
      · rw [norm_eq, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, norm_eq]; ring
    have hmul : emb1 x₂ * emb2 x₂ = (norm x₁ : ℝ) := by rw [emb1_mul_emb2, hN2]
    have hNp : (0 : ℝ) < (norm x₁ : ℝ) := by exact_mod_cast hx₁_pos
    nlinarith
  obtain ⟨m, hmlo, hmhi⟩ := exists_mem_Ico_zpow (div_pos hx₂_e1 hx₂_e2)
    (one_lt_pow₀ Real.one_lt_goldenRatio (by decide : 4 ≠ 0))
  let y : GoldenInt := x₂ * ((uφ ^ (2 * (-m)) : GoldenIntˣ) : GoldenInt)
  have hφm_pos : 0 < φ ^ (2 * m) := zpow_pos Real.goldenRatio_pos _
  have hφ4_eq : (φ ^ 4) ^ m = (φ ^ (2 * m)) ^ 2 := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast (φ ^ (2 * m)), ← zpow_mul]; congr 1; ring
  have hy1 : emb1 y = emb1 x₂ * (φ ^ (2 * m))⁻¹ := by
    dsimp only [y]; rw [map_mul, (hrat_zpow (-m)).1, mul_neg, zpow_neg]
  have hy2 : emb2 y = emb2 x₂ * φ ^ (2 * m) := by
    dsimp only [y]; rw [map_mul, (hrat_zpow (-m)).2, mul_neg, zpow_neg, inv_inv]
  have hy_sec : 0 < emb2 y ∧ emb2 y ≤ emb1 y ∧ emb1 y < φ ^ 4 * emb2 y := by
    refine ⟨by rw [hy2]; positivity, ?_, ?_⟩
    · rw [hy1, hy2, ← div_eq_mul_inv, le_div_iff₀ hφm_pos]
      rw [hφ4_eq, le_div_iff₀ hx₂_e2] at hmlo; nlinarith
    · rw [hy1, hy2, ← div_eq_mul_inv, div_lt_iff₀ hφm_pos]
      rw [zpow_add_one₀ (by positivity), hφ4_eq, div_lt_iff₀ hx₂_e2] at hmhi; nlinarith
  obtain ⟨p, hp⟩ := (mem_sector_iff y).mpr hy_sec
  exact ⟨p, hp ▸ (hx₁_ass.trans hx₂_ass).trans ⟨uφ ^ (2 * (-m)), rfl⟩⟩

private lemma canon_associated_unique {p q : ℕ × ℕ} (h : Associated (canon p) (canon q)) :
    p = q := by
  rcases h with ⟨u, hu⟩
  have hφψ2 : φ ^ 2 * ψ ^ 2 = 1 := by
    rw [← mul_pow, Real.goldenRatio_mul_goldenConj]; norm_num
  have hφ4 : φ ^ 4 = (φ ^ 2) ^ 2 := by ring
  have hp_sec := (mem_sector_iff (canon p)).mp ⟨p, rfl⟩
  have hq_sec := (mem_sector_iff (canon q)).mp ⟨q, rfl⟩
  have hp1 : 0 < emb1 (canon p) := lt_of_lt_of_le hp_sec.1 hp_sec.2.1
  have hq1 : 0 < emb1 (canon q) := lt_of_lt_of_le hq_sec.1 hq_sec.2.1
  have he1 : emb1 (canon p) * emb1 (u : GoldenInt) = emb1 (canon q) := by rw [← map_mul, hu]
  have he2 : emb2 (canon p) * emb2 (u : GoldenInt) = emb2 (canon q) := by rw [← map_mul, hu]
  have hu1 : 0 < emb1 (u : GoldenInt) := by nlinarith
  have hu2 : 0 < emb2 (u : GoldenInt) := by nlinarith
  have hnu : norm (u : GoldenInt) = 1 := by
    rcases Int.natAbs_eq_iff.mp ((isUnit_iff_absNorm_eq_one _).mp u.isUnit) with h1 | hm1
    · exact h1
    · exfalso
      have : (0 : ℝ) < (norm (u : GoldenInt) : ℝ) := by
        rw [← emb1_mul_emb2]; exact mul_pos hu1 hu2
      rw [hm1] at this; norm_num at this
  have hu12 : emb1 (u : GoldenInt) * emb2 (u : GoldenInt) = 1 := by
    rw [emb1_mul_emb2, hnu, Int.cast_one]
  have hu1_lt : emb1 (u : GoldenInt) < φ ^ 2 := by
    have hlt : emb1 (canon q) * emb2 (canon p) < φ ^ 4 * emb2 (canon q) * emb1 (canon p) :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right hq_sec.2.2 hp_sec.1)
        (mul_le_mul_of_nonneg_left hp_sec.2.1 (mul_nonneg (by positivity) hq_sec.1.le))
    rw [← he1, ← he2] at hlt
    have hrat : emb1 (u : GoldenInt) < φ ^ 4 * emb2 (u : GoldenInt) := by
      nlinarith [mul_pos hp1 hp_sec.1]
    have hsq : emb1 (u : GoldenInt) ^ 2 < (φ ^ 2) ^ 2 := by
      have := mul_lt_mul_of_pos_left hrat hu1; nlinarith [hu12, hφ4]
    nlinarith [sq_pos_of_pos Real.goldenRatio_pos]
  have hu2_lt : emb2 (u : GoldenInt) < φ ^ 2 := by
    have hlt : emb2 (canon q) * emb1 (canon p) < φ ^ 4 * emb1 (canon q) * emb2 (canon p) := by
      have h1 := mul_le_mul_of_nonneg_right hq_sec.2.1 hp1.le
      have h2 := mul_lt_mul_of_pos_left hp_sec.2.2 hq1
      linarith
    rw [← he1, ← he2] at hlt
    have hrat : emb2 (u : GoldenInt) < φ ^ 4 * emb1 (u : GoldenInt) := by
      nlinarith [mul_pos hp1 hp_sec.1]
    have hsq : emb2 (u : GoldenInt) ^ 2 < (φ ^ 2) ^ 2 := by
      have := mul_lt_mul_of_pos_left hrat hu2; nlinarith [hu12, hφ4]
    nlinarith [sq_pos_of_pos Real.goldenRatio_pos]
  have hu1_gt : ψ ^ 2 < emb1 (u : GoldenInt) := by nlinarith [hφψ2, hu12, hu2_lt]
  have hu2_gt : ψ ^ 2 < emb2 (u : GoldenInt) := by nlinarith [hφψ2, hu12, hu1_lt]
  have hdiff_u : emb1 (u : GoldenInt) - emb2 (u : GoldenInt) = ((u : GoldenInt).im : ℝ) * √5 := by
    simp only [emb1, emb2, emb, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    linear_combination ((u : GoldenInt).im : ℝ) * Real.goldenRatio_sub_goldenConj
  have hwidth : φ ^ 2 - ψ ^ 2 = √5 := by
    linear_combination Real.goldenRatio_sq - Real.goldenConj_sq + Real.goldenRatio_sub_goldenConj
  have hsqrt5 : 0 < √5 := Real.sqrt_pos.mpr (by norm_num)
  have him0 : (u : GoldenInt).im = 0 := by
    have : -1 < (u : GoldenInt).im := by
      exact_mod_cast (by nlinarith : -1 < ((u : GoldenInt).im : ℝ))
    have : (u : GoldenInt).im < 1 := by
      exact_mod_cast (by nlinarith : ((u : GoldenInt).im : ℝ) < 1)
    omega
  have hre1 : (u : GoldenInt).re = 1 := by
    have hsq : (u : GoldenInt).re ^ 2 = 1 := by simpa [norm_eq, him0] using hnu
    have hpos : 0 < (u : GoldenInt).re := by
      exact_mod_cast (by simpa [emb1, emb, him0] using hu1 : 0 < ((u : GoldenInt).re : ℝ))
    nlinarith
  have hu_eq : (u : GoldenInt) = 1 := by ext <;> simp [hre1, him0]
  rw [hu_eq, mul_one] at hu; exact canon_injective hu

private lemma existsUnique_canon_associated {x : GoldenInt} (hx : x ≠ 0) :
    ∃! p : ℕ × ℕ, Associated x (canon p) := by
  obtain ⟨p, hp⟩ := exists_canon_associated hx
  exact ⟨p, hp, fun q hq ↦ (canon_associated_unique (hp.symm.trans hq)).symm⟩

private noncomputable def canonOf (x : GoldenInt) : ℕ × ℕ :=
  if h : x ≠ 0 then (existsUnique_canon_associated h).choose else (0, 0)

private lemma associated_canon_canonOf {x : GoldenInt} (hx : x ≠ 0) :
    Associated x (canon (canonOf x)) := by
  rw [canonOf, dite_eq_left_of_eq_true (eq_true hx)]
  exact (existsUnique_canon_associated hx).choose_spec.1

private lemma canonOf_eq_iff {x : GoldenInt} (hx : x ≠ 0) (p : ℕ × ℕ) :
    canonOf x = p ↔ Associated x (canon p) := by
  refine ⟨fun h ↦ h ▸ associated_canon_canonOf hx, fun h ↦ ?_⟩
  rw [canonOf, dite_eq_left_of_eq_true (eq_true hx)]
  exact ((existsUnique_canon_associated hx).choose_spec.2 p h).symm

private lemma canonOf_eq_canonOf_iff {x y : GoldenInt} (hx : x ≠ 0) (hy : y ≠ 0) :
    canonOf x = canonOf y ↔ Associated x y := by
  rw [canonOf_eq_iff hx]
  exact ⟨fun h ↦ h.trans (associated_canon_canonOf hy).symm,
    fun h ↦ h.trans (associated_canon_canonOf hy)⟩

private def canonSet (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range m ×ˢ Finset.range (m + 1)).filter fun p ↦ absNorm (canon p) = m

private lemma mem_canonSet_iff (m : ℕ) (p : ℕ × ℕ) : p ∈ canonSet m ↔ absNorm (canon p) = m := by
  simp only [canonSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h; rw [absNorm_canon] at h
  refine ⟨by nlinarith, ?_⟩
  by_cases hp2 : p.2 = 0 <;> [omega; nlinarith]

private lemma card_canonSet_eq_goldenNormCount (m : ℕ) : (canonSet m).card = goldenNormCount m := by
  rw [goldenNormCount_def]
  refine Finset.card_bij (fun p _ ↦ (p.1 + 1, p.2)) ?_ ?_ ?_
  · intro p hp; rw [mem_canonSet_iff, absNorm_canon] at hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨by omega, by nlinarith⟩, ⟨by omega, ?_⟩⟩, hp⟩
    by_cases hp2 : p.2 = 0 <;> [omega; nlinarith]
  · intro _ _ _ _ h; simp only [Prod.mk.injEq] at h; ext <;> omega
  · intro q hq; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
    refine ⟨(q.1 - 1, q.2), ?_, by ext <;> simp [Nat.sub_add_cancel hq.1.1.1]⟩
    rw [mem_canonSet_iff, absNorm_canon, Nat.sub_add_cancel hq.1.1.1]; exact hq.2

private lemma canonOf_mem_canonSet {x : GoldenInt} (hx : x ≠ 0) :
    canonOf x ∈ canonSet (absNorm x) := by
  rw [mem_canonSet_iff, ← absNorm_eq_of_associated (associated_canon_canonOf hx)]

private lemma exists_coprime_split {z : GoldenInt} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmn : Nat.Coprime m n) (hz : absNorm z = m * n) :
    ∃ a b : GoldenInt, absNorm a = m ∧ absNorm b = n ∧ Associated z (a * b) := by
  have hz0 : z ≠ 0 := by rw [← absNorm_ne_zero_iff, hz]; positivity
  set M : GoldenInt := (m : GoldenInt); set N : GoldenInt := (n : GoldenInt)
  have hMN : IsCoprime M N := by
    rcases Nat.isCoprime_iff_coprime.mpr hmn with ⟨u, v, huv⟩
    refine ⟨(u : GoldenInt), (v : GoldenInt), ?_⟩
    simpa [M, N] using congrArg (Int.cast (R := GoldenInt)) huv
  set a := EuclideanDomain.gcd z M; set b := EuclideanDomain.gcd z N
  have ha_z : a ∣ z := EuclideanDomain.gcd_dvd_left z M
  have ha_M : a ∣ M := EuclideanDomain.gcd_dvd_right z M
  have hb_z : b ∣ z := EuclideanDomain.gcd_dvd_left z N
  have hb_N : b ∣ N := EuclideanDomain.gcd_dvd_right z N
  have hab_cop : IsCoprime a b := by
    rcases hMN with ⟨u, v, huv⟩; have ⟨k, hk⟩ := ha_M; have ⟨l, hl⟩ := hb_N
    exact ⟨u * k, v * l, by linear_combination huv - u * hk - v * hl⟩
  have hz_dvd_MN : z ∣ M * N := by
    rcases Int.natAbs_eq_iff.mp hz with hpos | hneg
    · exact ⟨star z, by rw [mul_star_eq, hpos]; simp [M, N]⟩
    · exact ⟨-star z, by rw [mul_neg, mul_star_eq, hneg]; simp [M, N]⟩
  have ha0 : a ≠ 0 := fun h0 ↦ hz0 (zero_dvd_iff.mp (h0 ▸ ha_z))
  have ⟨z', hz'⟩ := ha_z; have ⟨M', hM'⟩ := ha_M
  have hz'M'_cop : IsCoprime z' M' := by
    refine ⟨EuclideanDomain.gcdA z M, EuclideanDomain.gcdB z M, ?_⟩
    apply mul_left_cancel₀ ha0
    calc a * (EuclideanDomain.gcdA z M * z' + EuclideanDomain.gcdB z M * M')
        = (a * z') * EuclideanDomain.gcdA z M + (a * M') * EuclideanDomain.gcdB z M := by ring
      _ = z * EuclideanDomain.gcdA z M + M * EuclideanDomain.gcdB z M := by rw [← hz', ← hM']
      _ = a * 1 := by rw [← EuclideanDomain.gcd_eq_gcd_ab z M, mul_one]
  have hz'_N : z' ∣ N := by
    rcases hz_dvd_MN with ⟨k, hk⟩
    refine hz'M'_cop.dvd_of_dvd_mul_left ⟨k, mul_left_cancel₀ ha0 ?_⟩
    calc a * (M' * N) = M * N := by rw [← mul_assoc, ← hM']
      _ = a * (z' * k) := by rw [hk, hz', mul_assoc]
  have hz_ass : Associated z (a * b) := associated_of_dvd_dvd
    (hz' ▸ mul_dvd_mul_left a (EuclideanDomain.dvd_gcd ⟨a, by rw [hz', mul_comm]⟩ hz'_N))
    (hab_cop.mul_dvd ha_z hb_z)
  have hNab : absNorm a * absNorm b = m * n := by
    rw [← absNorm_mul, ← absNorm_eq_of_associated hz_ass, hz]
  have ha_m : absNorm a ∣ m :=
    (Nat.Coprime.coprime_dvd_left (by simpa [M, absNorm_natCast] using dvd_absNorm_of_dvd ha_M)
      (hmn.pow_left 2)).dvd_of_dvd_mul_right ⟨absNorm b, hNab.symm⟩
  have hb_n : absNorm b ∣ n :=
    (Nat.Coprime.coprime_dvd_left (by simpa [N, absNorm_natCast] using dvd_absNorm_of_dvd hb_N)
      (hmn.symm.pow_left 2)).dvd_of_dvd_mul_left ⟨absNorm a, by linarith⟩
  have ha_le : absNorm a ≤ m := Nat.le_of_dvd hm ha_m
  have hb_le : absNorm b ≤ n := Nat.le_of_dvd hn hb_n
  exact ⟨a, b, by nlinarith, by nlinarith, hz_ass⟩

private lemma card_canonSet_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n) :
    (canonSet (m * n)).card = (canonSet m).card * (canonSet n).card := by
  rw [← Finset.card_product]; symm
  refine Finset.card_bij (fun pq _ ↦ canonOf (canon pq.1 * canon pq.2)) ?_ ?_ ?_
  · intro pq hpq; simp only [Finset.mem_product, mem_canonSet_iff] at hpq
    have hne : canon pq.1 * canon pq.2 ≠ 0 := mul_ne_zero (canon_ne_zero _) (canon_ne_zero _)
    have hmem := canonOf_mem_canonSet hne; rwa [absNorm_mul, hpq.1, hpq.2] at hmem
  · intro pq₁ hpq₁ pq₂ hpq₂ h; simp only [Finset.mem_product, mem_canonSet_iff] at hpq₁ hpq₂
    have hass : Associated (canon pq₁.1 * canon pq₁.2) (canon pq₂.1 * canon pq₂.2) :=
      (canonOf_eq_canonOf_iff (mul_ne_zero (canon_ne_zero _) (canon_ne_zero _))
        (mul_ne_zero (canon_ne_zero _) (canon_ne_zero _))).mp h
    have hcop : IsCoprime (canon pq₁.1) (canon pq₂.2) :=
      isCoprime_of_coprime_absNorm (by rw [hpq₁.1, hpq₂.2]; exact hmn)
    have hp1 : pq₁.1 = pq₂.1 := canon_associated_unique <|
      associated_of_dvd_of_absNorm_eq
        (hcop.dvd_of_dvd_mul_right (dvd_trans (dvd_mul_right _ _) hass.dvd))
        (by rw [hpq₁.1, hpq₂.1]) (canon_ne_zero _)
    have hp2 : pq₁.2 = pq₂.2 := canon_associated_unique <|
      associated_of_mul_left (canon_ne_zero pq₂.1) (hp1 ▸ hass)
    exact Prod.ext hp1 hp2
  · intro r hr; rw [mem_canonSet_iff] at hr
    obtain ⟨a, b, haN, hbN, hz_ass⟩ := exists_coprime_split hm hn hmn hr
    have ha0 : a ≠ 0 := by rw [← absNorm_ne_zero_iff, haN]; omega
    have hb0 : b ≠ 0 := by rw [← absNorm_ne_zero_iff, hbN]; omega
    refine ⟨(canonOf a, canonOf b), Finset.mem_product.mpr
      ⟨haN ▸ canonOf_mem_canonSet ha0, hbN ▸ canonOf_mem_canonSet hb0⟩, ?_⟩
    exact (canonOf_eq_iff (mul_ne_zero (canon_ne_zero _) (canon_ne_zero _)) r).mpr
      (((associated_canon_canonOf ha0).symm.mul_mul (associated_canon_canonOf hb0).symm).trans
        hz_ass.symm)

/-! #### Prime-power counting in `ℤ[φ]` -/

private def pi5 : GoldenInt := ⟨-1, 2⟩

private lemma absNorm_pi5 : absNorm pi5 = 5 := by decide

private lemma pi5_dvd_of_five_dvd_absNorm {x : GoldenInt} (h : 5 ∣ absNorm x) : pi5 ∣ x := by
  have h5 : (5 : ℤ) ∣ norm x := by simpa [absNorm] using (Int.natCast_dvd_natCast.mpr h)
  have hsq : (5 : ℤ) ∣ (2 * x.re + x.im) ^ 2 := by
    rw [show (2 * x.re + x.im) ^ 2 = 4 * norm x + 5 * x.im ^ 2 by rw [norm_eq]; ring]
    exact dvd_add (dvd_mul_of_dvd_right h5 4) (dvd_mul_right 5 _)
  rcases (Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (5 : ℤ).natAbs)).dvd_of_dvd_pow hsq
    with ⟨t, ht⟩
  refine ⟨⟨2 * t - x.re, t⟩, ?_⟩
  ext
  · simp [pi5]
  · simp [pi5]; omega

private lemma card_canonSet_five_pow (e : ℕ) : (canonSet (5 ^ e)).card = 1 := by
  have hpi0 : pi5 ^ e ≠ 0 := by rw [← absNorm_ne_zero_iff, absNorm_pow, absNorm_pi5]; positivity
  have hchar : ∀ k (x : GoldenInt), absNorm x = 5 ^ k → Associated x (pi5 ^ k) := by
    intro k; induction k with
    | zero => intro x hx; exact associated_one_iff_isUnit.mpr ((isUnit_iff_absNorm_eq_one x).mpr hx)
    | succ k ih =>
      intro x hx
      rcases pi5_dvd_of_five_dvd_absNorm (hx ▸ dvd_pow_self 5 (Nat.succ_ne_zero k)) with ⟨y, rfl⟩
      have hy : absNorm y = 5 ^ k :=
        Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5)
          (by rwa [absNorm_mul, absNorm_pi5, pow_succ'] at hx)
      rw [pow_succ']; exact (Associated.refl pi5).mul_mul (ih y hy)
  have hset : canonSet (5 ^ e) = {canonOf (pi5 ^ e)} := by
    ext p; simp only [mem_canonSet_iff, Finset.mem_singleton]
    refine ⟨fun hp ↦ ((canonOf_eq_iff hpi0 p).mpr (hchar e (canon p) hp).symm).symm, fun hp ↦ ?_⟩
    rw [hp, ← absNorm_eq_of_associated (associated_canon_canonOf hpi0), absNorm_pow, absNorm_pi5]
  rw [hset, Finset.card_singleton]

private lemma dvd_of_dvd_absNorm_inert {p : ℕ} (hp : p.Prime) (hmod : p % 5 = 2 ∨ p % 5 = 3)
    {x : GoldenInt} (h : p ∣ absNorm x) : (p : GoldenInt) ∣ x := by
  have hpZ : (p : ℤ) ∣ norm x := by simpa [absNorm] using (Int.natCast_dvd_natCast.mpr h)
  have hdiv : (p : ℤ) ∣ x.re ∧ (p : ℤ) ∣ x.im := by
    by_cases hp2 : p = 2
    · subst hp2
      have hz : ((x.re ^ 2 + x.re * x.im - x.im ^ 2 : ℤ) : ZMod 2) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by rwa [← norm_eq])
      push_cast at hz
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      generalize (x.re : ZMod 2) = a at hz ⊢; generalize (x.im : ZMod 2) = b at hz ⊢
      have h2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
      rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;> simp at hz ⊢
    · have : Fact p.Prime := ⟨hp⟩; have : Fact (Nat.Prime 5) := ⟨by decide⟩
      have h4 : (p : ℤ) ∣ (2 * x.re + x.im) ^ 2 - 5 * x.im ^ 2 := by
        rw [show (2 * x.re + x.im) ^ 2 - 5 * x.im ^ 2 = 4 * norm x by rw [norm_eq]; ring]
        exact dvd_mul_of_dvd_right hpZ 4
      have hnsq5 : ¬ IsSquare ((5 : ℕ) : ZMod p) := by
        rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by decide : 5 % 4 = 1) hp2,
          ← ZMod.natCast_mod]
        rcases hmod with h | h <;> rw [h] <;> rintro ⟨y, hy⟩ <;> fin_cases y <;> cases hy
      have him_dvd : (p : ℤ) ∣ x.im := by
        by_contra hndvd
        have hv0 : (x.im : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hz0 : (((2 * x.re + x.im) ^ 2 - 5 * x.im ^ 2 : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h4
        push_cast at hz0
        refine hnsq5 ⟨((2 * (x.re : ZMod p) + (x.im : ZMod p)) / (x.im : ZMod p)), ?_⟩
        push_cast; field_simp [hv0]; linear_combination -hz0
      have hsq : (p : ℤ) ∣ (2 * x.re + x.im) ^ 2 := by
        simpa using dvd_add h4 (dvd_mul_of_dvd_right (dvd_pow him_dvd (by decide : 2 ≠ 0)) 5)
      have hlin : (p : ℤ) ∣ 2 * x.re + x.im :=
        (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_of_dvd_pow hsq
      have hre_dvd : (p : ℤ) ∣ x.re :=
        (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)
          ).dvd_of_dvd_mul_left (by simpa using dvd_sub hlin him_dvd)
      exact ⟨hre_dvd, him_dvd⟩
  rcases hdiv with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; exact ⟨⟨a, b⟩, by ext <;> simp [ha, hb]⟩

private lemma card_canonSet_inert_pow {p : ℕ} (hp : p.Prime) (hmod : p % 5 = 2 ∨ p % 5 = 3)
    (e : ℕ) : ((canonSet (p ^ e)).card : ℤ) = ∑ j ∈ Finset.range (e + 1), (-1 : ℤ) ^ j := by
  have hchar : ∀ e : ℕ, (canonSet (p ^ e)).card = if Even e then 1 else 0 := by
    intro e; induction e using Nat.strong_induction_on with
    | ind e ih =>
      match e with
      | 0 => simp [card_canonSet_eq_goldenNormCount]
      | 1 =>
        simp only [pow_one, Nat.not_even_one, ↓reduceIte, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro q hq; rw [mem_canonSet_iff] at hq
        have hsq : p ^ 2 ∣ p := by
          have := dvd_absNorm_of_dvd (dvd_of_dvd_absNorm_inert hp hmod (by rw [hq]))
          rwa [absNorm_natCast, hq] at this
        nlinarith [Nat.le_of_dvd hp.pos hsq, hp.two_le]
      | k + 2 =>
        have hp0 : (p : GoldenInt) ≠ 0 := by
          rw [← absNorm_ne_zero_iff, absNorm_natCast]; exact pow_ne_zero 2 hp.ne_zero
        rw [if_congr (by simp [Nat.even_add] : Even (k + 2) ↔ Even k) rfl rfl, ← ih k (by omega)]
        refine (Finset.card_bij (fun q _ ↦ canonOf (canon q * (p : GoldenInt))) ?_ ?_ ?_).symm
        · intro q hq; rw [mem_canonSet_iff] at hq
          have hmem := canonOf_mem_canonSet (mul_ne_zero (canon_ne_zero q) hp0)
          rwa [absNorm_mul, hq, absNorm_natCast, ← pow_add] at hmem
        · intro q₁ _ q₂ _ h
          exact canon_associated_unique <| associated_of_mul_right hp0 <|
            (canonOf_eq_canonOf_iff (mul_ne_zero (canon_ne_zero _) hp0)
              (mul_ne_zero (canon_ne_zero _) hp0)).mp h
        · intro q hq; rw [mem_canonSet_iff] at hq
          rcases dvd_of_dvd_absNorm_inert hp hmod (hq ▸ dvd_pow_self p (by omega)) with ⟨y, hy⟩
          have hyN : absNorm y = p ^ k := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
            (by rw [← absNorm_natCast p, ← absNorm_mul, ← hy, hq, pow_add, mul_comm,
              absNorm_natCast])
          have hy0 : y ≠ 0 := by rw [← absNorm_ne_zero_iff, hyN]; exact pow_ne_zero k hp.ne_zero
          refine ⟨canonOf y, hyN ▸ canonOf_mem_canonSet hy0, ?_⟩
          refine (canonOf_eq_iff (mul_ne_zero (canon_ne_zero _) hp0) q).mpr ?_
          rw [hy, mul_comm (p : GoldenInt)]
          exact (associated_canon_canonOf hy0).symm.mul_right (p : GoldenInt)
  rw [hchar e]; induction e with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    rcases Nat.even_or_odd k with hk | hk
    · have hk1 : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
      have hpow : (-1 : ℤ) ^ (k + 1) = -1 := by
        obtain ⟨m, rfl⟩ := hk; rw [pow_succ, ← two_mul, pow_mul]; norm_num
      simp [hk, hk1, hpow]
    · have hk0 : ¬ Even k := Nat.not_even_iff_odd.mpr hk
      have hk1 : Even (k + 1) := by simpa [Nat.even_add_one] using hk0
      have hpow : (-1 : ℤ) ^ (k + 1) = 1 := by
        obtain ⟨m, hm⟩ := hk1; rw [hm, ← two_mul, pow_mul]; norm_num
      simp [hk0, hk1, hpow]

private lemma prime_of_absNorm_prime {q : GoldenInt} {p : ℕ} (hp : p.Prime) (hq : absNorm q = p) :
    Prime q := by
  have hq0 : q ≠ 0 := by rw [← absNorm_ne_zero_iff, hq]; exact hp.ne_zero
  refine ⟨hq0, by rw [isUnit_iff_absNorm_eq_one, hq]; exact hp.ne_one, fun a b hab ↦ ?_⟩
  by_cases ha : q ∣ a
  · exact Or.inl ha
  · right
    set d := EuclideanDomain.gcd q a
    rcases hp.eq_one_or_self_of_dvd _ (hq ▸ dvd_absNorm_of_dvd (EuclideanDomain.gcd_dvd_left q a))
      with h1 | hp'
    · exact (isCoprime_of_isUnit_gcd ((isUnit_iff_absNorm_eq_one d).mpr h1)).dvd_of_dvd_mul_left hab
    · exact False.elim <| ha <| (associated_of_dvd_of_absNorm_eq (EuclideanDomain.gcd_dvd_left q a)
        (hp'.trans hq.symm) hq0).symm.dvd.trans (EuclideanDomain.gcd_dvd_right q a)

private lemma exists_split_prime {p : ℕ} (hp : p.Prime) (hmod : p % 5 = 1 ∨ p % 5 = 4) :
    ∃ π : GoldenInt, absNorm π = p ∧ IsCoprime π (star π) := by
  have hp2 : p ≠ 2 := by omega
  have hp5 : p ≠ 5 := by omega
  have : Fact p.Prime := ⟨hp⟩; have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hsq5 : IsSquare ((5 : ℕ) : ZMod p) := by
    rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by decide : 5 % 4 = 1) hp2,
      ← ZMod.natCast_mod]
    rcases hmod with h | h
    · rw [h]; exact ⟨1, rfl⟩
    · rw [h]; exact ⟨2, rfl⟩
  rcases hsq5 with ⟨t0, ht0⟩
  let t : ℤ := (t0.val : ℤ)
  have ht : (p : ℤ) ∣ t ^ 2 - 5 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have ht0' : (5 : ZMod p) = t0 * t0 := by simpa using ht0
    simp only [t, Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat,
      ZMod.natCast_zmod_val]
    rw [sq, ← ht0', sub_self]
  let t' : ℤ := if t % 2 = 0 then t + p else t
  have ht'_odd : t' % 2 = 1 := by
    have : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2); dsimp only [t']; split_ifs <;> omega
  have ht'_dvd : (p : ℤ) ∣ t' ^ 2 - 5 := by
    dsimp only [t']; split_ifs
    · rw [show (t + p) ^ 2 - 5 = (t ^ 2 - 5) + p * (2 * t + p) by ring]
      exact dvd_add ht (dvd_mul_right _ _)
    · exact ht
  let α : GoldenInt := ⟨(t' - 1) / 2, 1⟩
  have hp_dvd_αN : (p : ℤ) ∣ norm α := by
    have h4 : (p : ℤ) ∣ 4 * norm α := by
      rw [show 4 * norm α = t' ^ 2 - 5 by
        have h2 : 2 * ((t' - 1) / 2) + 1 = t' := by omega
        rw [← h2]; simp only [α, norm_eq]; ring]
      exact ht'_dvd
    exact (Nat.isCoprime_iff_coprime.mpr
      (((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_right 2)).dvd_of_dvd_mul_left h4
  set π := EuclideanDomain.gcd (p : GoldenInt) α
  have hπ_dvd_p : π ∣ (p : GoldenInt) := EuclideanDomain.gcd_dvd_left _ _
  have hπ_dvd_α : π ∣ α := EuclideanDomain.gcd_dvd_right _ _
  have hπN_ne_p2 : absNorm π ≠ p ^ 2 := by
    intro h
    have hp0 : (p : GoldenInt) ≠ 0 := by
      rw [← absNorm_ne_zero_iff, absNorm_natCast]; exact pow_ne_zero 2 hp.ne_zero
    rcases (associated_of_dvd_of_absNorm_eq hπ_dvd_p (by rw [h, absNorm_natCast]) hp0
      ).symm.dvd.trans hπ_dvd_α with ⟨k, hk⟩
    have him := congrArg QuadraticAlgebra.im hk
    simp only [α, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast,
      QuadraticAlgebra.im_natCast, zero_mul, mul_zero, add_zero] at him
    exact hp.not_dvd_one (Int.ofNat_dvd.mp ⟨k.im, him⟩)
  have hπN_ne_1 : absNorm π ≠ 1 := by
    intro h
    rcases hp_dvd_αN with ⟨c, hc⟩
    have hp_mul : (p : GoldenInt) ∣ α * star α := ⟨(c : GoldenInt), by
      rw [mul_star_eq, hc]; push_cast; rfl⟩
    rcases (isCoprime_of_isUnit_gcd ((isUnit_iff_absNorm_eq_one π).mpr h)
      ).dvd_of_dvd_mul_left hp_mul with ⟨k, hk⟩
    have him := congrArg QuadraticAlgebra.im hk
    simp only [α, QuadraticAlgebra.im_star, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast,
      QuadraticAlgebra.im_natCast, zero_mul, mul_zero, add_zero] at him
    exact hp.not_dvd_one (by simpa using Int.natAbs_dvd_natAbs.mpr ⟨k.im, him⟩)
  have hπN : absNorm π = p := by
    rcases (Nat.dvd_prime_pow hp).mp (by simpa [absNorm_natCast] using dvd_absNorm_of_dvd hπ_dvd_p)
      with ⟨j, hj, hj_eq⟩
    interval_cases j <;> simp_all
  refine ⟨π, hπN, isCoprime_of_isUnit_gcd <| (isUnit_iff_absNorm_eq_one _).mpr ?_⟩
  set d := EuclideanDomain.gcd π (star π)
  rcases hp.eq_one_or_self_of_dvd _
      (hπN ▸ dvd_absNorm_of_dvd (EuclideanDomain.gcd_dvd_left π (star π))) with h1 | hp'
  · exact h1
  · exfalso
    have hπ0 : π ≠ 0 := by rw [← absNorm_ne_zero_iff, hπN]; exact hp.ne_zero
    have hπ_star : π ∣ star π :=
      (associated_of_dvd_of_absNorm_eq (EuclideanDomain.gcd_dvd_left π (star π))
        (hp'.trans hπN.symm) hπ0).symm.dvd.trans (EuclideanDomain.gcd_dvd_right π (star π))
    have hsum : π ∣ ((2 * π.re + π.im : ℤ) : GoldenInt) := by
      rw [show ((2 * π.re + π.im : ℤ) : GoldenInt) = π + star π by
        ext <;> simp [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]; ring]
      exact dvd_add (dvd_refl π) hπ_star
    have hdiff : π ∣ (π.im : GoldenInt) * pi5 := by
      rw [show (π.im : GoldenInt) * pi5 = π - star π by
        ext <;> simp [pi5, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]; ring]
      exact dvd_sub (dvd_refl π) hπ_star
    have h1 : p ∣ (2 * π.re + π.im).natAbs := hp.dvd_of_dvd_pow <| by
      have := dvd_absNorm_of_dvd hsum
      rwa [hπN, absNorm, norm, QuadraticAlgebra.norm_intCast, Int.natAbs_pow] at this
    have h2 : p ∣ π.im.natAbs := hp.dvd_of_dvd_pow <|
      ((Nat.coprime_primes hp (by decide : Nat.Prime 5)).mpr hp5).dvd_of_dvd_mul_right <| by
        have := dvd_absNorm_of_dvd hdiff
        rwa [hπN, absNorm_mul, absNorm_pi5, absNorm, norm, QuadraticAlgebra.norm_intCast,
          Int.natAbs_pow] at this
    have himZ : (p : ℤ) ∣ π.im := Int.natCast_dvd.mpr h2
    have hreZ : (p : ℤ) ∣ π.re :=
      (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)
        ).dvd_of_dvd_mul_left (by simpa using dvd_sub (Int.natCast_dvd.mpr h1) himZ)
    rcases hreZ with ⟨a, ha⟩; rcases himZ with ⟨b, hb⟩
    have hsq : p ^ 2 ∣ p := by
      simpa [absNorm_natCast, hπN] using
        dvd_absNorm_of_dvd (⟨⟨a, b⟩, by ext <;> simp [ha, hb]⟩ : (p : GoldenInt) ∣ π)
    nlinarith [Nat.le_of_dvd hp.pos hsq, hp.two_le]

private lemma card_canonSet_split_pow {p : ℕ} (hp : p.Prime) (hmod : p % 5 = 1 ∨ p % 5 = 4)
    (e : ℕ) : (canonSet (p ^ e)).card = e + 1 := by
  obtain ⟨π, hπN, hcop⟩ := exists_split_prime hp hmod
  let π' : GoldenInt := star π
  have hπ'N : absNorm π' = p := by simp [π', absNorm_star, hπN]
  have hπ_prime : Prime π := prime_of_absNorm_prime hp hπN
  have hchar : ∀ k (x : GoldenInt), absNorm x = p ^ k →
      ∃ j ≤ k, Associated x (π ^ j * π' ^ (k - j)) := by
    intro k; induction k with
    | zero =>
      intro x hx
      refine ⟨0, le_rfl, ?_⟩
      simpa using associated_one_iff_isUnit.mpr ((isUnit_iff_absNorm_eq_one x).mpr hx)
    | succ k ih =>
      intro x hx
      have hπ_dvd_p : π ∣ (p : GoldenInt) := by
        rcases Int.natAbs_eq_iff.mp hπN with hpos | hneg
        · exact ⟨π', by rw [mul_star_eq, hpos]; simp⟩
        · exact ⟨-π', by rw [mul_neg, mul_star_eq, hneg]; simp⟩
      have hpd : p ∣ absNorm x := hx ▸ dvd_pow_self p (Nat.succ_ne_zero k)
      have hp_dvd_xN : (p : ℤ) ∣ norm x := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpd)
      have hπ_mul : π ∣ x * star x := by
        rcases hp_dvd_xN with ⟨c, hc⟩
        exact hπ_dvd_p.trans ⟨(c : GoldenInt), by rw [mul_star_eq, hc]; push_cast; rfl⟩
      rcases hπ_prime.dvd_or_dvd hπ_mul with ⟨y, rfl⟩ | ⟨y, hy⟩
      · have hyN : absNorm y = p ^ k :=
          Nat.eq_of_mul_eq_mul_left hp.pos (by rwa [absNorm_mul, hπN, pow_succ'] at hx)
        rcases ih y hyN with ⟨j, hjk, hjass⟩
        refine ⟨j + 1, Nat.succ_le_succ hjk, ?_⟩
        rw [Nat.succ_sub_succ, pow_succ', mul_assoc]; exact (Associated.refl π).mul_mul hjass
      · have hx_eq : x = π' * star y := by simpa [π', star_mul, mul_comm] using congrArg star hy
        have hyN : absNorm (star y) = p ^ k :=
          Nat.eq_of_mul_eq_mul_left hp.pos (by rwa [hx_eq, absNorm_mul, hπ'N, pow_succ'] at hx)
        rcases ih (star y) hyN with ⟨j, hjk, hjass⟩
        refine ⟨j, Nat.le_succ_of_le hjk, ?_⟩
        rw [hx_eq, Nat.succ_sub hjk, pow_succ',
          show π ^ j * (π' * π' ^ (k - j)) = π' * (π ^ j * π' ^ (k - j)) by ring]
        exact (Associated.refl π').mul_mul hjass
  have hne_gen (j : ℕ) : π ^ j * π' ^ (e - j) ≠ 0 := by
    rw [← absNorm_ne_zero_iff, absNorm_mul, absNorm_pow, absNorm_pow, hπN, hπ'N]
    exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hp.ne_zero)
  have hset : canonSet (p ^ e) =
      (Finset.range (e + 1)).image (fun j ↦ canonOf (π ^ j * π' ^ (e - j))) := by
    ext q; simp only [mem_canonSet_iff, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]
    refine ⟨fun hq ↦ ?_, ?_⟩
    · rcases hchar e (canon q) hq with ⟨j, hje, hass⟩
      exact ⟨j, hje, (canonOf_eq_iff (hne_gen j) q).mpr hass.symm⟩
    · rintro ⟨j, hje, rfl⟩
      rw [← absNorm_eq_of_associated (associated_canon_canonOf (hne_gen j)),
        absNorm_mul, absNorm_pow, absNorm_pow, hπN, hπ'N, ← pow_add, Nat.add_sub_of_le hje]
  rw [hset, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio, Nat.lt_succ_iff] at hi hj
  have hass := (canonOf_eq_canonOf_iff (hne_gen i) (hne_gen j)).mp hij
  have hle_eq : ∀ {a b : ℕ}, a ≤ e → b ≤ e → a ≤ b →
      Associated (π ^ a * π' ^ (e - a)) (π ^ b * π' ^ (e - b)) → a = b := by
    intro a b ha hb hab h; by_contra hne
    have h1 : π ^ b = π ^ a * π ^ (b - a) := by rw [← pow_add, Nat.add_sub_of_le hab]
    have h2 : π' ^ (e - a) = π' ^ (e - b) * π' ^ (b - a) := by rw [← pow_add]; congr 1; omega
    have hfac : π ^ a * π' ^ (e - b) ≠ 0 := by
      rw [← absNorm_ne_zero_iff, absNorm_mul, absNorm_pow, absNorm_pow, hπN, hπ'N]
      exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hp.ne_zero)
    have hcancel : Associated (π' ^ (b - a)) (π ^ (b - a)) := by
      refine associated_of_mul_left hfac ?_
      have hL : (π ^ a * π' ^ (e - b)) * π' ^ (b - a) = π ^ a * π' ^ (e - a) := by
        rw [mul_assoc, ← h2]
      have hR : (π ^ a * π' ^ (e - b)) * π ^ (b - a) = π ^ b * π' ^ (e - b) := by
        rw [mul_comm (π ^ a), mul_assoc, mul_comm (π' ^ (e - b)), ← h1]
      rwa [hL, hR]
    have hπ_dvd_π' : π ∣ π' := hπ_prime.dvd_of_dvd_pow
      ((dvd_pow_self π (by omega : b - a ≠ 0)).trans hcancel.symm.dvd)
    exact hπ_prime.not_isUnit (hcop.isUnit_of_dvd' (dvd_refl π) hπ_dvd_π')
  rcases le_total i j with hij' | hji'
  · exact hle_eq hi hj hij' hass
  · exact (hle_eq hj hi hji' hass.symm).symm

private lemma card_canonSet_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((canonSet (p ^ e)).card : ℤ) = ∑ d ∈ (p ^ e).divisors, chi5 d := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, chi5_pow]
  have hlt : p % 5 < 5 := Nat.mod_lt p (by decide)
  interval_cases hmod : p % 5
  · have hp5 : p = 5 := by
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h1 | h5
      · omega
      · exact h5.symm
    subst hp5; rw [card_canonSet_five_pow]
    have hchi : chi5 5 = 0 := rfl; simp [hchi, Finset.sum_range_succ']
  · rw [card_canonSet_split_pow hp (Or.inl hmod)]
    have hchi : chi5 p = 1 := by rw [← chi5_mod, hmod]; rfl
    simp [hchi]
  · rw [card_canonSet_inert_pow hp (Or.inl hmod)]
    have hchi : chi5 p = -1 := by rw [← chi5_mod, hmod]; rfl
    simp [hchi]
  · rw [card_canonSet_inert_pow hp (Or.inr hmod)]
    have hchi : chi5 p = -1 := by rw [← chi5_mod, hmod]; rfl
    simp [hchi]
  · rw [card_canonSet_split_pow hp (Or.inr hmod)]
    have hchi : chi5 p = 1 := by rw [← chi5_mod, hmod]; rfl
    simp [hchi]

end GoldenInt

/-- The number of pairs `(a, b)` with `a ≥ 1`, `b ≥ 0`, and `a² + 3ab + b² = m` equals the
character divisor sum `∑ d ∈ m.divisors, χ₅(d)`. -/
theorem goldenNormCount_eq_sum_divisors (m : ℕ) :
    (goldenNormCount m : ℤ) = ∑ d ∈ m.divisors, chi5 d := by
  rw [← GoldenInt.card_canonSet_eq_goldenNormCount]
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp _ => exact GoldenInt.card_canonSet_prime_pow hp e
  | zero => rw [GoldenInt.card_canonSet_eq_goldenNormCount, goldenNormCount_zero]; simp
  | one => rw [GoldenInt.card_canonSet_eq_goldenNormCount, goldenNormCount_one]; simp
  | coprime a b ha hb hcop iha ihb =>
    rw [GoldenInt.card_canonSet_mul (by omega) (by omega) hcop, Nat.cast_mul, iha, ihb,
      Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij (fun p _ ↦ p.1 * p.2) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_product, Nat.mem_divisors] at hp ⊢
      exact ⟨mul_dvd_mul hp.1.1 hp.2.1, mul_ne_zero hp.1.2 hp.2.2⟩
    · intro p₁ hp₁ p₂ hp₂ h; simp only [Finset.mem_product, Nat.mem_divisors] at hp₁ hp₂
      have hfst : p₁.1 = p₂.1 := Nat.dvd_antisymm
        ((hcop.coprime_dvd_left hp₁.1.1 |>.coprime_dvd_right hp₂.2.1).dvd_of_dvd_mul_right
          ⟨p₁.2, h.symm⟩)
        ((hcop.coprime_dvd_left hp₂.1.1 |>.coprime_dvd_right hp₁.2.1).dvd_of_dvd_mul_right
          ⟨p₂.2, h⟩)
      exact Prod.ext hfst (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos hp₁.1.1 (by omega))
        (by simpa [hfst] using h))
    · intro d hd; rw [Nat.mem_divisors] at hd
      set x := d.gcd a; set y := d / x
      have hx_d : x ∣ d := Nat.gcd_dvd_left d a
      have hx_a : x ∣ a := Nat.gcd_dvd_right d a
      have hxy : x * y = d := Nat.mul_div_cancel' hx_d
      have hx_pos : 0 < x := Nat.gcd_pos_of_pos_right d (by omega)
      have hy_ab : y ∣ (a / x) * b := by
        refine Nat.dvd_of_mul_dvd_mul_left hx_pos ?_
        rw [hxy, ← mul_assoc, Nat.mul_div_cancel' hx_a]; exact hd.1
      have hy_b : y ∣ b := (Nat.coprime_div_gcd_div_gcd hx_pos).dvd_of_dvd_mul_left hy_ab
      exact ⟨(x, y), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hx_a, by omega⟩,
        Nat.mem_divisors.mpr ⟨hy_b, by omega⟩⟩, hxy⟩
    · intro p _; exact (chi5_mul p.1 p.2).symm

/-! ### Section 3: The Golden Norm Series `∑_{a≥1, b≥0} (a² + 3ab + b²)⁻² = 2π⁴ / (75√5)` -/

private lemma hasSum_goldenNormCount_div_sq :
    HasSum (fun m : ℕ ↦ (goldenNormCount m : ℝ) / (m : ℝ) ^ 2)
      (2 * Real.pi ^ 4 / (75 * Real.sqrt 5)) := by
  have hζ : HasSum (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have hL := hasSum_chi5_div_sq
  have hζ_norm : Summable (fun k : ℕ ↦ ‖(1 : ℝ) / (k : ℝ) ^ 2‖) := by
    convert hζ.summable using 1; ext k; exact Real.norm_of_nonneg (by positivity)
  have hL_norm : Summable (fun d : ℕ ↦ ‖(chi5 d : ℝ) / (d : ℝ) ^ 2‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun d ↦ ?_) hζ.summable
    rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg d)]
    have hle : |(chi5 d : ℝ)| ≤ 1 := by
      rw [← chi5_mod d]; have := Nat.mod_lt d (by decide : 0 < 5)
      interval_cases (d % 5) <;> simp [chi5_def]
    exact div_le_div_of_nonneg_right hle (sq_nonneg _)
  have hprod : HasSum (fun p : ℕ × ℕ ↦ ((chi5 p.1 : ℝ) / (p.1 : ℝ) ^ 2) * (1 / (p.2 : ℝ) ^ 2))
      (2 * Real.pi ^ 4 / (75 * Real.sqrt 5)) := by
    convert hL.mul hζ (summable_mul_of_summable_norm hL_norm hζ_norm) using 1; ring
  convert hprod.tsum_fiberwise (fun p : ℕ × ℕ ↦ p.1 * p.2) using 1
  ext m; by_cases hm : m = 0
  · subst hm; simp only [goldenNormCount_zero, Nat.cast_zero, zero_div]
    symm
    have h0 : ∀ b : (fun p : ℕ × ℕ ↦ p.1 * p.2) ⁻¹' {0},
        ((chi5 b.1.1 : ℝ) / (b.1.1 : ℝ) ^ 2) * (1 / (b.1.2 : ℝ) ^ 2) = 0 := fun b ↦ by
      have hmul : b.1.1 * b.1.2 = 0 := b.2
      rcases mul_eq_zero.mp hmul with h | h <;> simp [h]
    rw [tsum_congr h0, tsum_zero]
  · let e : m.divisors ≃ (fun p : ℕ × ℕ ↦ p.1 * p.2) ⁻¹' {m} :=
      { toFun := fun d ↦ ⟨(d.1, m / d.1), Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors d.2)⟩
        invFun := fun p ↦ ⟨p.1.1, Nat.mem_divisors.mpr ⟨⟨p.1.2, p.2.symm⟩, hm⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun p ↦ by
          have hp2 : p.1.1 * p.1.2 = m := p.2
          ext
          · rfl
          · exact Nat.div_eq_of_eq_mul_right
              (Nat.pos_of_ne_zero fun h0 ↦ hm (by
                dsimp only at h0; rw [h0, zero_mul] at hp2; exact hp2.symm))
              hp2.symm }
    rw [← e.tsum_eq, tsum_fintype]
    simp only [e, Equiv.coe_fn_mk]
    rw [Finset.sum_coe_sort m.divisors (fun d ↦ ((chi5 d : ℝ) / (d : ℝ) ^ 2) *
      (1 / ((m / d : ℕ) : ℝ) ^ 2))]
    have hterm : ∀ d ∈ m.divisors,
        ((chi5 d : ℝ) / (d : ℝ) ^ 2) * (1 / ((m / d : ℕ) : ℝ) ^ 2) =
          (chi5 d : ℝ) / (m : ℝ) ^ 2 := by
      intro d hd
      have hmul : (d : ℝ) * ((m / d : ℕ) : ℝ) = (m : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
      rw [div_mul_div_comm, mul_one, ← mul_pow, hmul]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    have hcast : (goldenNormCount m : ℝ) = ∑ d ∈ m.divisors, (chi5 d : ℝ) := by
      simpa using congrArg (Int.cast (R := ℝ)) (goldenNormCount_eq_sum_divisors m)
    rw [hcast]

/-- Exact evaluation of the golden norm double series
`∑_{a ≥ 1, b ≥ 0} (a² + 3ab + b²)⁻² = 2π⁴ / (75√5)`. -/
theorem hasSum_goldenNorm_inv_sq :
    HasSum (fun p : ℕ × ℕ ↦
      1 / (((p.1 + 1 : ℕ) ^ 2 + 3 * (p.1 + 1) * p.2 + p.2 ^ 2 : ℕ) : ℝ) ^ 2)
      (2 * Real.pi ^ 4 / (75 * Real.sqrt 5)) := by
  let q : ℕ × ℕ → ℕ := fun p ↦ (p.1 + 1) ^ 2 + 3 * (p.1 + 1) * p.2 + p.2 ^ 2
  let f : ℕ × ℕ → ℝ := fun p ↦ 1 / (q p : ℝ) ^ 2
  have hfib_sum (m : ℕ) : ∑' p : q ⁻¹' {m}, f p = (goldenNormCount m : ℝ) / (m : ℝ) ^ 2 := by
    let e : GoldenInt.canonSet m ≃ q ⁻¹' {m} :=
      { toFun := fun p ↦ ⟨p.1, by
          have := (GoldenInt.mem_canonSet_iff m p.1).mp p.2
          rwa [GoldenInt.absNorm_canon] at this⟩
        invFun := fun p ↦ ⟨p.1, by
          rw [GoldenInt.mem_canonSet_iff, GoldenInt.absNorm_canon]; exact p.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← e.tsum_eq, tsum_fintype]
    simp only [e, Equiv.coe_fn_mk]
    rw [Finset.sum_coe_sort (GoldenInt.canonSet m) f]
    have hconst : ∀ p ∈ GoldenInt.canonSet m, f p = 1 / (m : ℝ) ^ 2 := by
      intro p hp
      have hm := (GoldenInt.mem_canonSet_iff m p).mp hp
      rw [GoldenInt.absNorm_canon] at hm; dsimp only [f, q]; rw [hm]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      GoldenInt.card_canonSet_eq_goldenNormCount, mul_one_div]
  have hf_summable : Summable f := by
    refine summable_of_sum_le (fun _ ↦ by positivity) (c := 2 * Real.pi ^ 4 / (75 * Real.sqrt 5))
      fun s ↦ ?_
    calc ∑ p ∈ s, f p
        = ∑ m ∈ s.image q, ∑ p ∈ s with q p = m, f p := by
            rw [Finset.sum_fiberwise_of_maps_to (fun _ hp ↦ Finset.mem_image_of_mem q hp)]
      _ ≤ ∑ m ∈ s.image q, (goldenNormCount m : ℝ) / (m : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            have hsub : s.filter (fun p ↦ q p = m) ⊆ GoldenInt.canonSet m := fun p hp ↦ by
              rw [Finset.mem_filter] at hp
              rw [GoldenInt.mem_canonSet_iff, GoldenInt.absNorm_canon]; exact hp.2
            have hconst : ∀ p ∈ s.filter (fun p ↦ q p = m), f p = 1 / (m : ℝ) ^ 2 := fun p hp ↦ by
              rw [Finset.mem_filter] at hp; simp [f, hp.2]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one_div]
            have hcard : ((s.filter (fun p ↦ q p = m)).card : ℝ) ≤ (goldenNormCount m : ℝ) := by
              rw [← GoldenInt.card_canonSet_eq_goldenNormCount]
              exact_mod_cast Finset.card_le_card hsub
            exact div_le_div_of_nonneg_right hcard (sq_nonneg _)
      _ ≤ 2 * Real.pi ^ 4 / (75 * Real.sqrt 5) :=
            sum_le_hasSum (s.image q) (fun _ _ ↦ by positivity) hasSum_goldenNormCount_div_sq
  have htsum : ∑' p, f p = 2 * Real.pi ^ 4 / (75 * Real.sqrt 5) := by
    have h1 := hf_summable.hasSum.tsum_fiberwise q
    simp_rw [hfib_sum] at h1
    exact h1.unique hasSum_goldenNormCount_div_sq
  exact htsum ▸ hf_summable.hasSum

/-- Summability of the golden norm inverse-square series. -/
theorem summable_goldenNorm_inv_sq :
    Summable (fun p : ℕ × ℕ ↦
      1 / (((p.1 + 1 : ℕ) ^ 2 + 3 * (p.1 + 1) * p.2 + p.2 ^ 2 : ℕ) : ℝ) ^ 2) :=
  hasSum_goldenNorm_inv_sq.summable

/-- `tsum` form of the golden norm inverse-square series evaluation. -/
theorem tsum_goldenNorm_inv_sq :
    ∑' p : ℕ × ℕ, 1 / (((p.1 + 1 : ℕ) ^ 2 + 3 * (p.1 + 1) * p.2 + p.2 ^ 2 : ℕ) : ℝ) ^ 2 =
      2 * Real.pi ^ 4 / (75 * Real.sqrt 5) :=
  hasSum_goldenNorm_inv_sq.tsum_eq

end NumberTheory.Discrepancy

