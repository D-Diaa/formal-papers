/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Burkholder–Choi Biconcave Majorants and Strict Midpoint Improvement

Standard Lean axioms development of the Burkholder–Choi biconcave majorant functional and its sharp
constant `choiBellmanConstant`, together with elementary proofs of conjugate-exponent symmetry, the
global biconcavity of scaled Burkholder kernels, and the strict Burkholder midpoint improvement
`choiBellmanConstant r < max r (r / (r - 1)) / 2` for all $r > 1$, $r \neq 2$.

## Main definitions

Under `namespace PaperLib.Analysis.Normed.MonotoneBasisSuppression`:
- `IsChoiBiconcaveMajorant`: existence of a separately concave majorant $U \colon \mathbb{R}^2 \to
  \mathbb{R}$ with $U(0, 0) \le 0$ and $|u|^r - c^r |u + w|^r \le U(u, w)$ for all $u, w$.
- `choiBellmanConstant`: the infimum of all $c \ge 0$ admitting a biconcave majorant at the
  conjugate-symmetrized exponent $r^* = \max(r, r / (r - 1))$ for $r > 1$, and $0$ for $r \le 1$.
- `burkholderKernel`: Burkholder's symmetric base function
  $B_p(u, w) = (|u - w| - (p - 1)|u + w|) \max(|u|, |w|)^{p - 1}$.

## Main results

Under `namespace PaperLib.Analysis.Normed.MonotoneBasisSuppression`:
- `choiBellmanConstant_of_le_one`, `choiBellmanConstant_nonneg`, `one_le_choiBellmanConstant`,
  `choiBellmanConstant_two`, `choiBellmanConstant_conj`: baseline properties and conjugate symmetry.
- `concaveOn_burkholderKernel_left`, `concaveOn_burkholderKernel_right`,
  `isChoiBiconcaveMajorant_of_scaledBurkholder`: global biconcavity of scaled Burkholder kernels.
- `scaledBurkholder_mid_ge`, `scaledBurkholder_right_ge`, `burkholderKernel_left_eq`,
  `abs_rpow_ge_tangent`: region-by-region estimates for scaled Burkholder majorants.
- `exists_isChoiBiconcaveMajorant_lt_half`, `choiBellmanConstant_lt_half_max`,
  `choiBellmanConstant_le_half_max`: strict improvement below $r^* / 2$ for every
  $r > 1$, $r \neq 2$.

## References

* D. L. Burkholder, *Boundary value problems and sharp inequalities for martingale transforms*,
  Ann. Probab. **12** (1984), no. 3, 647–702, doi:10.1214/aop/1176993220.
* K. P. Choi, *A sharp inequality for martingale transforms and the unconditional basis constant
  of a monotone basis in $L^p(0, 1)$*, Trans. Amer. Math. Soc. **330** (1992), no. 2, 509–529,
  doi:10.1090/S0002-9947-1992-1034661-3, Sections 2–3.
-/

public section

noncomputable section

open Set Topology

namespace PaperLib.Analysis.Normed.MonotoneBasisSuppression

/-! ### Section 1: Burkholder–Choi biconcave majorants and baseline properties -/

section BiconcaveMajorant

private lemma rpow_mul_self_eq {t a : ℝ} (ht : 0 < t) : t ^ a * t = t ^ (a + 1) := by
  rw [Real.rpow_add_one ht.ne']

private lemma self_mul_rpow_eq {t a : ℝ} (ht : 0 < t) : t * t ^ a = t ^ (a + 1) := by
  rw [mul_comm, Real.rpow_add_one ht.ne']

/-- A constant `c` admits a **Burkholder–Choi biconcave majorant** at exponent `r` if there exists
`U : ℝ × ℝ → ℝ` with `U (0, 0) ≤ 0`, separately concave in each coordinate, and satisfying
`|u| ^ r - c ^ r * |u + w| ^ r ≤ U (u, w)` for all `u, w : ℝ`. -/
@[expose] def IsChoiBiconcaveMajorant (r c : ℝ) : Prop :=
  ∃ U : ℝ × ℝ → ℝ,
    U (0, 0) ≤ 0 ∧
    (∀ u w : ℝ, |u| ^ r - c ^ r * |u + w| ^ r ≤ U (u, w)) ∧
    (∀ w : ℝ, ConcaveOn ℝ Set.univ (fun u ↦ U (u, w))) ∧
    (∀ u : ℝ, ConcaveOn ℝ Set.univ (fun w ↦ U (u, w)))

/-- The Burkholder–Choi Bellman constant at exponent `r`: for `1 < r`, the infimum of all `c ≥ 0`
admitting a biconcave majorant at `max r (r / (r - 1))`, and `0` for `r ≤ 1`. -/
@[expose] def choiBellmanConstant (r : ℝ) : ℝ :=
  if 1 < r then
    sInf { c : ℝ | 0 ≤ c ∧ IsChoiBiconcaveMajorant (max r (r / (r - 1))) c }
  else 0

/-- For `r ≤ 1`, `choiBellmanConstant r = 0`. -/
@[simp] theorem choiBellmanConstant_of_le_one {r : ℝ} (hr : r ≤ 1) :
    choiBellmanConstant r = 0 := by
  simp [choiBellmanConstant, not_lt.2 hr]

/-- For all `r : ℝ`, `0 ≤ choiBellmanConstant r`. -/
theorem choiBellmanConstant_nonneg (r : ℝ) : 0 ≤ choiBellmanConstant r := by
  by_cases hr : 1 < r
  · simp only [choiBellmanConstant, hr, ↓reduceIte]
    exact Real.sInf_nonneg fun c hc ↦ hc.1
  · simp [choiBellmanConstant, hr]

private lemma two_le_max_conj {r : ℝ} (hr : 1 < r) : 2 ≤ max r (r / (r - 1)) := by
  have hr1 : 0 < r - 1 := sub_pos.2 hr
  by_cases h2 : 2 ≤ r
  · exact h2.trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    rw [le_div_iff₀ hr1]
    linarith

private lemma max_conj_eq_self {p : ℝ} (hp : 2 ≤ p) : max p (p / (p - 1)) = p := by
  have hp1 : 0 < p - 1 := by linarith
  refine max_eq_left ?_
  rw [div_le_iff₀ hp1]
  nlinarith

/-- Any `c ≥ 0` admitting a Burkholder–Choi biconcave majorant at `p > 0` satisfies `1 ≤ c`. -/
theorem one_le_of_isChoiBiconcaveMajorant {p c : ℝ} (hp : 0 < p) (hc0 : 0 ≤ c)
    (hc : IsChoiBiconcaveMajorant p c) : 1 ≤ c := by
  obtain ⟨U, hU0, hUmaj, hUu, _⟩ := hc
  have h1 : 1 - c ^ p ≤ U (1, 0) := by simpa using hUmaj 1 0
  have h2 : 1 - c ^ p ≤ U (-1, 0) := by simpa using hUmaj (-1) 0
  have hmid := (hUu 0).2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hzero : (1 / 2 : ℝ) • (1 : ℝ) + (1 / 2 : ℝ) • (-1 : ℝ) = 0 := by norm_num
  rw [hzero] at hmid
  have hcp : 1 ≤ c ^ p := by
    simp only [smul_eq_mul] at hmid
    linarith
  by_contra hlt
  have hc1 : c < 1 := not_le.1 hlt
  have hcp_lt : c ^ p < 1 := by
    rw [← Real.one_rpow p]
    exact Real.rpow_lt_rpow hc0 hc1 hp
  linarith

/-- At exponent `p = 2`, the constant `c = 1` admits a Burkholder–Choi biconcave majorant. -/
theorem isChoiBiconcaveMajorant_two_one : IsChoiBiconcaveMajorant 2 1 := by
  refine ⟨fun x ↦ -2 * x.1 * x.2 - x.2 ^ 2, by norm_num, ?_, ?_, ?_⟩
  · intro u w
    have hu : |u| ^ (2 : ℝ) = u ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    have huw : |u + w| ^ (2 : ℝ) = (u + w) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    rw [hu, huw, Real.one_rpow, one_mul]
    linarith [sq_nonneg (u + w)]
  · intro w
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [smul_eq_mul]
    nlinarith
  · intro u
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hsq : 0 ≤ a * b * (x - y) ^ 2 := by positivity
    nlinarith

/-- Upper bound `choiBellmanConstant p ≤ c` from a biconcave majorant at `p ≥ 2`. -/
theorem choiBellmanConstant_le_of_isChoiBiconcaveMajorant {p c : ℝ} (hp : 2 ≤ p) (hc0 : 0 ≤ c)
    (hc : IsChoiBiconcaveMajorant p c) : choiBellmanConstant p ≤ c := by
  have hp1 : 1 < p := by linarith
  simp only [choiBellmanConstant, hp1, ↓reduceIte, max_conj_eq_self hp]
  refine csInf_le ⟨0, fun x hx ↦ hx.1⟩ ⟨hc0, hc⟩

/-- At `r = 2`, `choiBellmanConstant 2 = 1`. -/
@[simp] theorem choiBellmanConstant_two : choiBellmanConstant 2 = 1 := by
  refine le_antisymm
    (choiBellmanConstant_le_of_isChoiBiconcaveMajorant le_rfl zero_le_one
      isChoiBiconcaveMajorant_two_one) ?_
  have h12 : (1 : ℝ) < 2 := by norm_num
  have hne : { c : ℝ | 0 ≤ c ∧ IsChoiBiconcaveMajorant (max 2 (2 / (2 - 1))) c }.Nonempty := by
    refine ⟨1, zero_le_one, ?_⟩
    simpa [max_conj_eq_self le_rfl] using isChoiBiconcaveMajorant_two_one
  simp only [choiBellmanConstant, h12, ↓reduceIte]
  exact le_csInf hne fun c hc ↦
    one_le_of_isChoiBiconcaveMajorant (p := 2) (by norm_num) hc.1
      (by simpa [max_conj_eq_self le_rfl] using hc.2)

/-- Conjugate-exponent symmetry: for every `r > 1`,
`choiBellmanConstant (r / (r - 1)) = choiBellmanConstant r`. -/
theorem choiBellmanConstant_conj {r : ℝ} (hr : 1 < r) :
    choiBellmanConstant (r / (r - 1)) = choiBellmanConstant r := by
  have hr1 : 0 < r - 1 := sub_pos.2 hr
  have hconj_gt : 1 < r / (r - 1) := by
    rw [one_lt_div hr1]
    linarith
  have hinv : (r / (r - 1)) / (r / (r - 1) - 1) = r := by
    have hr1' : r - 1 ≠ 0 := hr1.ne'
    field_simp [hr1']
    ring
  simp only [choiBellmanConstant, hr, hconj_gt, ↓reduceIte, hinv, max_comm]

end BiconcaveMajorant

/-! ### Section 2: Scaled Burkholder kernel and strict midpoint improvement -/

section ScaledBurkholder

/-- Burkholder's symmetric base function for exponent `p ≥ 2`:
`B_p(u, w) = (|u - w| - (p - 1) * |u + w|) * (max |u| |w|) ^ (p - 1)`. -/
@[expose] def burkholderKernel (p u w : ℝ) : ℝ :=
  (|u - w| - (p - 1) * |u + w|) * (max |u| |w|) ^ (p - 1)

private lemma burkholderKernel_symm (p u w : ℝ) :
    burkholderKernel p u w = burkholderKernel p w u := by
  simp only [burkholderKernel, abs_sub_comm u w, add_comm u w, max_comm |u| |w|]

private lemma burkholderKernel_neg (p u w : ℝ) :
    burkholderKernel p (-u) (-w) = burkholderKernel p u w := by
  have h1 : |-u - -w| = |u - w| := by rw [← abs_neg (u - w)]; congr 1; ring
  have h2 : |-u + -w| = |u + w| := by rw [← abs_neg (u + w)]; congr 1; ring
  simp only [burkholderKernel, h1, h2, abs_neg]

private lemma burkholderKernel_hom {p s : ℝ} (hp : 0 < p) (hs : 0 ≤ s) (u w : ℝ) :
    burkholderKernel p (s * u) (s * w) = s ^ p * burkholderKernel p u w := by
  rcases hs.eq_or_lt with rfl | hs'
  · simp only [burkholderKernel, zero_mul, sub_self, add_zero, abs_zero, max_self,
      mul_zero, Real.zero_rpow hp.ne']
  · have h1 : |s * u - s * w| = s * |u - w| := by
      rw [← mul_sub, abs_mul, abs_of_pos hs']
    have h2 : |s * u + s * w| = s * |u + w| := by
      rw [← mul_add, abs_mul, abs_of_pos hs']
    have h3 : max |s * u| |s * w| = s * max |u| |w| := by
      rw [abs_mul, abs_mul, abs_of_pos hs', mul_max_of_nonneg _ _ hs'.le]
    rw [burkholderKernel, burkholderKernel, h1, h2, h3,
      Real.mul_rpow hs'.le (le_trans (abs_nonneg u) (le_max_left _ _))]
    have hpow : s * s ^ (p - 1) = s ^ p := by
      rw [self_mul_rpow_eq hs']; congr 1; ring
    calc (s * |u - w| - (p - 1) * (s * |u + w|)) * (s ^ (p - 1) * (max |u| |w|) ^ (p - 1))
        = (s * s ^ (p - 1)) * ((|u - w| - (p - 1) * |u + w|) * (max |u| |w|) ^ (p - 1)) := by ring
      _ = s ^ p * ((|u - w| - (p - 1) * |u + w|) * (max |u| |w|) ^ (p - 1)) := by rw [hpow]

private lemma burkholderKernel_slice_neg {p u : ℝ} (hu : u ≤ -1) :
    burkholderKernel p u 1 = p * (-u) ^ (p - 1) - (p - 2) * (-u) ^ p := by
  have hu0 : 0 < -u := by linarith
  have h1 : |u - 1| = 1 - u := by rw [abs_of_neg (by linarith)]; ring
  have h2 : |u + 1| = -u - 1 := by rw [abs_of_nonpos (by linarith)]; ring
  have h3 : max |u| |(1 : ℝ)| = -u := by
    rw [abs_of_neg (by linarith), abs_one, max_eq_left (by linarith)]
  rw [burkholderKernel, h1, h2, h3]
  have hpow : (-u) * (-u) ^ (p - 1) = (-u) ^ p := by
    rw [self_mul_rpow_eq hu0]; congr 1; ring
  calc (1 - u - (p - 1) * (-u - 1)) * (-u) ^ (p - 1)
      = p * (-u) ^ (p - 1) - (p - 2) * ((-u) * (-u) ^ (p - 1)) := by ring
    _ = p * (-u) ^ (p - 1) - (p - 2) * (-u) ^ p := by rw [hpow]

private lemma burkholderKernel_slice_mid {p u : ℝ} (h1 : -1 ≤ u) (h2 : u ≤ 1) :
    burkholderKernel p u 1 = -(p - 2) - p * u := by
  have ha : |u - 1| = 1 - u := by rw [abs_of_nonpos (by linarith)]; ring
  have hb : |u + 1| = u + 1 := abs_of_nonneg (by linarith)
  have hc : max |u| |(1 : ℝ)| = 1 := by
    rw [abs_one, max_eq_right (abs_le.2 ⟨h1, h2⟩)]
  rw [burkholderKernel, ha, hb, hc, Real.one_rpow, mul_one]
  ring

private lemma burkholderKernel_slice_pos {p u : ℝ} (hu : 1 ≤ u) :
    burkholderKernel p u 1 = -(p - 2) * u ^ p - p * u ^ (p - 1) := by
  have hu0 : 0 < u := by linarith
  have ha : |u - 1| = u - 1 := abs_of_nonneg (by linarith)
  have hb : |u + 1| = u + 1 := abs_of_nonneg (by linarith)
  have hc : max |u| |(1 : ℝ)| = u := by
    rw [abs_of_pos hu0, abs_one, max_eq_left hu]
  rw [burkholderKernel, ha, hb, hc]
  have hpow : u * u ^ (p - 1) = u ^ p := by
    rw [self_mul_rpow_eq hu0]; congr 1; ring
  calc (u - 1 - (p - 1) * (u + 1)) * u ^ (p - 1)
      = -(p - 2) * (u * u ^ (p - 1)) - p * u ^ (p - 1) := by ring
    _ = -(p - 2) * u ^ p - p * u ^ (p - 1) := by rw [hpow]

private lemma burkholderKernel_slice_hasDerivAt_neg {p u : ℝ} (hu : u < -1) :
    HasDerivAt (fun x ↦ burkholderKernel p x 1)
      (p * (-u) ^ (p - 2) * ((p - 2) * (-u) - (p - 1))) u := by
  have hEq : (fun x ↦ burkholderKernel p x 1) =ᶠ[𝓝 u]
      (fun x ↦ p * (-x) ^ (p - 1) - (p - 2) * (-x) ^ p) := by
    filter_upwards [eventually_lt_nhds hu] with x hx
    exact burkholderKernel_slice_neg hx.le
  refine HasDerivAt.congr_of_eventuallyEq ?_ hEq
  have hu0 : 0 < -u := by linarith
  have h1 : HasDerivAt (fun x ↦ (-x) ^ (p - 1)) ((p - 1) * (-u) ^ (p - 2) * (-1)) u := by
    have hd : HasDerivAt (fun x ↦ (-x) ^ (p - 1)) ((p - 1) * (-u) ^ (p - 1 - 1) * (-1)) u :=
      (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hu0.ne')).comp u (hasDerivAt_neg u)
    rwa [show p - 1 - 1 = p - 2 by ring] at hd
  have h2 : HasDerivAt (fun x ↦ (-x) ^ p) (p * (-u) ^ (p - 1) * (-1)) u :=
    (Real.hasDerivAt_rpow_const (p := p) (Or.inl hu0.ne')).comp u (hasDerivAt_neg u)
  have hcomb := (h1.const_mul p).sub (h2.const_mul (p - 2))
  convert hcomb using 1
  have hpow : (-u) ^ (p - 2) * (-u) = (-u) ^ (p - 1) := by
    rw [rpow_mul_self_eq hu0]; congr 1; ring
  calc p * (-u) ^ (p - 2) * ((p - 2) * (-u) - (p - 1))
      = p * (p - 2) * ((-u) ^ (p - 2) * (-u)) - p * (p - 1) * (-u) ^ (p - 2) := by ring
    _ = p * (p - 2) * (-u) ^ (p - 1) - p * (p - 1) * (-u) ^ (p - 2) := by rw [hpow]
    _ = p * ((p - 1) * (-u) ^ (p - 2) * -1) - (p - 2) * (p * (-u) ^ (p - 1) * -1) := by ring

private lemma burkholderKernel_slice_hasDerivAt_pos {p u : ℝ} (hu : 1 < u) :
    HasDerivAt (fun x ↦ burkholderKernel p x 1)
      (-p * u ^ (p - 2) * ((p - 2) * u + (p - 1))) u := by
  have hEq : (fun x ↦ burkholderKernel p x 1) =ᶠ[𝓝 u]
      (fun x ↦ -(p - 2) * x ^ p - p * x ^ (p - 1)) := by
    filter_upwards [eventually_gt_nhds hu] with x hx
    exact burkholderKernel_slice_pos hx.le
  refine HasDerivAt.congr_of_eventuallyEq ?_ hEq
  have hu0 : 0 < u := by linarith
  have h1 : HasDerivAt (fun x ↦ x ^ p) (p * u ^ (p - 1)) u :=
    Real.hasDerivAt_rpow_const (p := p) (Or.inl hu0.ne')
  have h2 : HasDerivAt (fun x ↦ x ^ (p - 1)) ((p - 1) * u ^ (p - 2)) u := by
    have hd := Real.hasDerivAt_rpow_const (x := u) (p := p - 1) (Or.inl hu0.ne')
    rwa [show p - 1 - 1 = p - 2 by ring] at hd
  have hcomb := (h1.const_mul (-(p - 2))).sub (h2.const_mul p)
  convert hcomb using 1
  have hpow : u ^ (p - 2) * u = u ^ (p - 1) := by
    rw [rpow_mul_self_eq hu0]; congr 1; ring
  calc -p * u ^ (p - 2) * ((p - 2) * u + (p - 1))
      = -(p - 2) * (p * (u ^ (p - 2) * u)) - p * ((p - 1) * u ^ (p - 2)) := by ring
    _ = -(p - 2) * (p * u ^ (p - 1)) - p * ((p - 1) * u ^ (p - 2)) := by rw [hpow]

private lemma burkholderKernel_slice_continuous {p : ℝ} (hp : 2 ≤ p) :
    Continuous (fun u ↦ burkholderKernel p u 1) := by
  unfold burkholderKernel
  refine Continuous.mul ?_ ?_
  · exact (continuous_id.sub continuous_const).abs.sub
      (continuous_const.mul (continuous_id.add continuous_const).abs)
  · exact Continuous.rpow_const (continuous_abs.max continuous_const) fun _ ↦
      Or.inr (by linarith)

private lemma concaveOn_burkholderKernel_slice {p : ℝ} (hp : 2 ≤ p) :
    ConcaveOn ℝ Set.univ (fun u ↦ burkholderKernel p u 1) := by
  have hsup : ∀ u₀ : ℝ, ∃ m : ℝ, ∀ u : ℝ,
      burkholderKernel p u 1 ≤ burkholderKernel p u₀ 1 + m * (u - u₀) := by
    let d : ℝ → ℝ := fun x ↦
      if x < -1 then p * (-x) ^ (p - 2) * ((p - 2) * (-x) - (p - 1))
      else if x ≤ 1 then -p
      else -p * x ^ (p - 2) * ((p - 2) * x + (p - 1))
    have hd_anti : Antitone d := by
      have hneg_anti : AntitoneOn (fun x ↦ p * (-x) ^ (p - 2) * ((p - 2) * (-x) - (p - 1)))
          (Iic (-1)) := by
        intro x hx y hy hxy
        have h1 : 1 ≤ -y := by linarith [mem_Iic.1 hy]
        have h2 : -y ≤ -x := by linarith
        have hmono_t : MonotoneOn (fun t : ℝ ↦ (p - 2) * t ^ (p - 1) - (p - 1) * t ^ (p - 2))
            (Ici 1) := by
          refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
          · refine ContinuousOn.sub ?_ ?_
            · exact continuousOn_const.mul
                (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith))
            · exact continuousOn_const.mul (continuousOn_id.rpow_const fun t ht ↦
                Or.inl (by dsimp only [id]; linarith [mem_Ici.1 ht]))
          · intro t ht
            have ht1 : 1 < t := by simpa [interior_Ici] using ht
            have ht0 : 0 < t := by linarith
            exact (((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl ht0.ne')).const_mul
              (p - 2)).sub ((Real.hasDerivAt_rpow_const (p := p - 2) (Or.inl ht0.ne')).const_mul
              (p - 1))).differentiableAt.differentiableWithinAt
          · intro t ht
            have ht1 : 1 < t := by simpa [interior_Ici] using ht
            have ht0 : 0 < t := by linarith
            have hd1 : HasDerivAt (fun s ↦ (p - 2) * s ^ (p - 1) - (p - 1) * s ^ (p - 2))
                ((p - 2) * ((p - 1) * t ^ (p - 1 - 1)) -
                  (p - 1) * ((p - 2) * t ^ (p - 2 - 1))) t :=
              ((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl ht0.ne')).const_mul (p - 2)).sub
                ((Real.hasDerivAt_rpow_const (p := p - 2) (Or.inl ht0.ne')).const_mul (p - 1))
            rw [hd1.deriv]
            have hpow : t ^ (p - 2 - 1) * t = t ^ (p - 1 - 1) := by
              rw [rpow_mul_self_eq ht0]; congr 1; ring
            have hfac : (p - 2) * ((p - 1) * t ^ (p - 1 - 1)) -
                (p - 1) * ((p - 2) * t ^ (p - 2 - 1)) =
                (p - 1) * (p - 2) * t ^ (p - 2 - 1) * (t - 1) := by
              rw [← hpow]; ring
            rw [hfac]
            have htp : 0 ≤ t ^ (p - 2 - 1) := Real.rpow_nonneg ht0.le _
            have h1' : 0 ≤ (p - 1) * (p - 2) := by nlinarith
            have h2' : 0 ≤ t - 1 := by linarith
            positivity
        have hstep := hmono_t (mem_Ici.2 h1) (mem_Ici.2 (h1.trans h2)) h2
        have hrew : ∀ t : ℝ, 0 < t →
            p * t ^ (p - 2) * ((p - 2) * t - (p - 1)) =
              p * ((p - 2) * t ^ (p - 1) - (p - 1) * t ^ (p - 2)) := by
          intro t ht0
          have hpow : t ^ (p - 2) * t = t ^ (p - 1) := by
            rw [rpow_mul_self_eq ht0]; congr 1; ring
          rw [← hpow]; ring
        dsimp only
        rw [hrew (-y) (by linarith), hrew (-x) (by linarith)]
        exact mul_le_mul_of_nonneg_left hstep (by linarith)
      have hpos_anti : AntitoneOn (fun x ↦ -p * x ^ (p - 2) * ((p - 2) * x + (p - 1)))
          (Ici 1) := by
        intro x hx y hy hxy
        have hx1 : 1 ≤ x := mem_Ici.1 hx
        have hpow : x ^ (p - 2) ≤ y ^ (p - 2) :=
          Real.rpow_le_rpow (by linarith) hxy (by linarith)
        have hlin : (p - 2) * x + (p - 1) ≤ (p - 2) * y + (p - 1) := by nlinarith
        have hprod : x ^ (p - 2) * ((p - 2) * x + (p - 1)) ≤
            y ^ (p - 2) * ((p - 2) * y + (p - 1)) :=
          mul_le_mul hpow hlin (by nlinarith) (Real.rpow_nonneg (by linarith) _)
        dsimp only
        nlinarith
      intro x y hxy
      have hval_neg1 : p * (-(-1 : ℝ)) ^ (p - 2) * ((p - 2) * (-(-1 : ℝ)) - (p - 1)) = -p := by
        simp only [neg_neg, Real.one_rpow, mul_one]; ring
      have hval_pos1 : -p * (1 : ℝ) ^ (p - 2) * ((p - 2) * 1 + (p - 1)) ≤ -p := by
        simp only [Real.one_rpow, mul_one]; nlinarith
      by_cases hx1 : x < -1
      · by_cases hy1 : y < -1
        · simp only [d, hx1, hy1, ↓reduceIte]
          exact hneg_anti hx1.le hy1.le hxy
        · by_cases hy2 : y ≤ 1
          · simp only [d, hx1, hy1, hy2, ↓reduceIte]
            rw [← hval_neg1]
            exact hneg_anti hx1.le le_rfl hx1.le
          · simp only [d, hx1, hy1, hy2, ↓reduceIte]
            calc -p * y ^ (p - 2) * ((p - 2) * y + (p - 1))
                ≤ -p * (1 : ℝ) ^ (p - 2) * ((p - 2) * 1 + (p - 1)) :=
                  hpos_anti le_rfl (le_of_not_ge hy2) (le_of_not_ge hy2)
              _ ≤ -p := hval_pos1
              _ = p * (-(-1 : ℝ)) ^ (p - 2) * ((p - 2) * (-(-1 : ℝ)) - (p - 1)) := hval_neg1.symm
              _ ≤ p * (-x) ^ (p - 2) * ((p - 2) * (-x) - (p - 1)) := hneg_anti hx1.le le_rfl hx1.le
      · by_cases hx2 : x ≤ 1
        · have hy1 : ¬ y < -1 := by linarith
          by_cases hy2 : y ≤ 1
          · simp only [d, hx1, hx2, hy1, hy2, ↓reduceIte]; exact le_rfl
          · simp only [d, hx1, hx2, hy1, hy2, ↓reduceIte]
            exact (hpos_anti le_rfl (le_of_not_ge hy2) (le_of_not_ge hy2)).trans hval_pos1
        · have hy1 : ¬ y < -1 := by linarith
          have hy2 : ¬ y ≤ 1 := by linarith
          simp only [d, hx1, hx2, hy1, hy2, ↓reduceIte]
          exact hpos_anti (le_of_not_ge hx2) (le_of_not_ge hy2) hxy
    -- Now prove that for every `u₀`, `g(u) := burkholderKernel p u 1 - d u₀ * u` is
    -- monotone on `(-∞, u₀]` and antitone on `[u₀, ∞)`!
    -- Even simpler: prove `g` is monotone on each of `Iic (-1)`, `Icc (-1) 1`, `Ici 1` restricted
    -- to `Iic u₀` (and antitone on each restricted to `Ici u₀`)!
    have hpiece_mono : ∀ (a b m : ℝ), a ≤ b →
        (∀ x ∈ Ioo a b, m ≤ d x) →
        (a ≥ 1 ∨ (a ≥ -1 ∧ b ≤ 1) ∨ b ≤ -1) →
        burkholderKernel p a 1 - m * a ≤ burkholderKernel p b 1 - m * b := by
      intro a b m hab hmd hcase
      have hcont : ContinuousOn (fun x ↦ burkholderKernel p x 1 - m * x) (Icc a b) :=
        ((burkholderKernel_slice_continuous hp).sub
          (continuous_const.mul continuous_id)).continuousOn
      have hdiff : ∀ x ∈ Ioo a b,
          HasDerivAt (fun t ↦ burkholderKernel p t 1 - m * t) (d x - m) x := by
        intro x hx
        rcases hcase with ha1 | ⟨ha1, hb1⟩ | hb1
        · have hx1 : 1 < x := lt_of_le_of_lt ha1 hx.1
          have hdx : d x = -p * x ^ (p - 2) * ((p - 2) * x + (p - 1)) := by
            simp [d, show ¬ x < -1 by linarith, show ¬ x ≤ 1 by linarith]
          rw [hdx]
          exact (burkholderKernel_slice_hasDerivAt_pos hx1).sub
            (by simpa using (hasDerivAt_id x).const_mul m)
        · have hx1 : -1 < x := lt_of_le_of_lt ha1 hx.1
          have hx2 : x < 1 := lt_of_lt_of_le hx.2 hb1
          have hdx : d x = -p := by simp [d, show ¬ x < -1 by linarith, hx2.le]
          rw [hdx]
          have hEq : (fun t ↦ burkholderKernel p t 1) =ᶠ[𝓝 x] (fun t ↦ -(p - 2) - p * t) := by
            filter_upwards [Ioo_mem_nhds hx1 hx2] with t ht
            exact burkholderKernel_slice_mid ht.1.le ht.2.le
          have hd0 : HasDerivAt (fun t ↦ burkholderKernel p t 1) (-p) x := by
            refine HasDerivAt.congr_of_eventuallyEq ?_ hEq
            have h1 : HasDerivAt (fun _ : ℝ ↦ -(p - 2)) 0 x := hasDerivAt_const x _
            have h2 : HasDerivAt (fun t : ℝ ↦ p * t) p x := by
              simpa using (hasDerivAt_id x).const_mul p
            simpa using h1.fun_sub h2
          have hm : HasDerivAt (fun t : ℝ ↦ m * t) m x := by
            simpa using (hasDerivAt_id x).const_mul m
          exact hd0.fun_sub hm
        · have hx1 : x < -1 := lt_of_lt_of_le hx.2 hb1
          have hdx : d x = p * (-x) ^ (p - 2) * ((p - 2) * (-x) - (p - 1)) := by
            simp [d, hx1]
          rw [hdx]
          have hm : HasDerivAt (fun t : ℝ ↦ m * t) m x := by
            simpa using (hasDerivAt_id x).const_mul m
          exact (burkholderKernel_slice_hasDerivAt_neg hx1).fun_sub hm
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont
        (fun x hx ↦
          (hdiff x (by simpa [interior_Icc] using hx)).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          have hx' : x ∈ Ioo a b := by simpa [interior_Icc] using hx
          rw [(hdiff x hx').deriv]
          linarith [hmd x hx'])
      exact hmono (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
    have hpiece_anti : ∀ (a b m : ℝ), a ≤ b →
        (∀ x ∈ Ioo a b, d x ≤ m) →
        (a ≥ 1 ∨ (a ≥ -1 ∧ b ≤ 1) ∨ b ≤ -1) →
        burkholderKernel p b 1 - m * b ≤ burkholderKernel p a 1 - m * a := by
      intro a b m hab hmd hcase
      have hcont : ContinuousOn (fun x ↦ m * x - burkholderKernel p x 1) (Icc a b) :=
        ((continuous_const.mul continuous_id).sub
          (burkholderKernel_slice_continuous hp)).continuousOn
      have hdiff : ∀ x ∈ Ioo a b,
          HasDerivAt (fun t ↦ m * t - burkholderKernel p t 1) (m - d x) x := by
        intro x hx
        have hm : HasDerivAt (fun t : ℝ ↦ m * t) m x := by
          simpa using (hasDerivAt_id x).const_mul m
        rcases hcase with ha1 | ⟨ha1, hb1⟩ | hb1
        · have hx1 : 1 < x := lt_of_le_of_lt ha1 hx.1
          have hdx : d x = -p * x ^ (p - 2) * ((p - 2) * x + (p - 1)) := by
            simp [d, show ¬ x < -1 by linarith, show ¬ x ≤ 1 by linarith]
          rw [hdx]
          exact hm.fun_sub (burkholderKernel_slice_hasDerivAt_pos hx1)
        · have hx1 : -1 < x := lt_of_le_of_lt ha1 hx.1
          have hx2 : x < 1 := lt_of_lt_of_le hx.2 hb1
          have hdx : d x = -p := by simp [d, show ¬ x < -1 by linarith, hx2.le]
          rw [hdx]
          have hEq : (fun t ↦ burkholderKernel p t 1) =ᶠ[𝓝 x] (fun t ↦ -(p - 2) - p * t) := by
            filter_upwards [Ioo_mem_nhds hx1 hx2] with t ht
            exact burkholderKernel_slice_mid ht.1.le ht.2.le
          have hd0 : HasDerivAt (fun t ↦ burkholderKernel p t 1) (-p) x := by
            refine HasDerivAt.congr_of_eventuallyEq ?_ hEq
            have h1 : HasDerivAt (fun _ : ℝ ↦ -(p - 2)) 0 x := hasDerivAt_const x _
            have h2 : HasDerivAt (fun t : ℝ ↦ p * t) p x := by
              simpa using (hasDerivAt_id x).const_mul p
            simpa using h1.fun_sub h2
          exact hm.fun_sub hd0
        · have hx1 : x < -1 := lt_of_lt_of_le hx.2 hb1
          have hdx : d x = p * (-x) ^ (p - 2) * ((p - 2) * (-x) - (p - 1)) := by
            simp [d, hx1]
          rw [hdx]
          exact hm.fun_sub (burkholderKernel_slice_hasDerivAt_neg hx1)
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont
        (fun x hx ↦
          (hdiff x (by simpa [interior_Icc] using hx)).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          have hx' : x ∈ Ioo a b := by simpa [interior_Icc] using hx
          rw [(hdiff x hx').deriv]
          linarith [hmd x hx'])
      linarith [hmono (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab]
    -- Stitch any `[a, b]` across breakpoints `-1` and `1`:
    have hmono_all : ∀ a b m : ℝ, a ≤ b → (∀ x ∈ Ioo a b, m ≤ d x) →
        burkholderKernel p a 1 - m * a ≤ burkholderKernel p b 1 - m * b := by
      intro a b m hab hmd
      by_cases hb1 : b ≤ -1
      · exact hpiece_mono a b m hab hmd (Or.inr (Or.inr hb1))
      · by_cases ha1 : a ≤ -1
        · have hleft := hpiece_mono a (-1) m ha1
            (fun x hx ↦ hmd x ⟨hx.1, lt_of_lt_of_le hx.2 (by linarith)⟩) (Or.inr (Or.inr le_rfl))
          by_cases hb2 : b ≤ 1
          · have hmid := hpiece_mono (-1) b m (by linarith)
              (fun x hx ↦ hmd x ⟨lt_of_le_of_lt ha1 hx.1, hx.2⟩) (Or.inr (Or.inl ⟨le_rfl, hb2⟩))
            linarith
          · have hmid := hpiece_mono (-1) 1 m (by norm_num)
              (fun x hx ↦ hmd x ⟨lt_of_le_of_lt ha1 hx.1, lt_of_lt_of_le hx.2 (by linarith)⟩)
              (Or.inr (Or.inl ⟨le_rfl, le_rfl⟩))
            have hright := hpiece_mono 1 b m (by linarith)
              (fun x hx ↦ hmd x ⟨lt_of_le_of_lt (by linarith) hx.1, hx.2⟩) (Or.inl le_rfl)
            linarith
        · by_cases hb2 : b ≤ 1
          · exact hpiece_mono a b m hab hmd (Or.inr (Or.inl ⟨by linarith, hb2⟩))
          · by_cases ha2 : a ≤ 1
            · have hmid := hpiece_mono a 1 m ha2
                (fun x hx ↦ hmd x ⟨hx.1, lt_of_lt_of_le hx.2 (by linarith)⟩)
                (Or.inr (Or.inl ⟨by linarith, le_rfl⟩))
              have hright := hpiece_mono 1 b m (by linarith)
                (fun x hx ↦ hmd x ⟨lt_of_le_of_lt ha2 hx.1, hx.2⟩) (Or.inl le_rfl)
              linarith
            · exact hpiece_mono a b m hab hmd (Or.inl (by linarith))
    have hanti_all : ∀ a b m : ℝ, a ≤ b → (∀ x ∈ Ioo a b, d x ≤ m) →
        burkholderKernel p b 1 - m * b ≤ burkholderKernel p a 1 - m * a := by
      intro a b m hab hmd
      by_cases hb1 : b ≤ -1
      · exact hpiece_anti a b m hab hmd (Or.inr (Or.inr hb1))
      · by_cases ha1 : a ≤ -1
        · have hleft := hpiece_anti a (-1) m ha1
            (fun x hx ↦ hmd x ⟨hx.1, lt_of_lt_of_le hx.2 (by linarith)⟩) (Or.inr (Or.inr le_rfl))
          by_cases hb2 : b ≤ 1
          · have hmid := hpiece_anti (-1) b m (by linarith)
              (fun x hx ↦ hmd x ⟨lt_of_le_of_lt ha1 hx.1, hx.2⟩) (Or.inr (Or.inl ⟨le_rfl, hb2⟩))
            linarith
          · have hmid := hpiece_anti (-1) 1 m (by norm_num)
              (fun x hx ↦ hmd x ⟨lt_of_le_of_lt ha1 hx.1, lt_of_lt_of_le hx.2 (by linarith)⟩)
              (Or.inr (Or.inl ⟨le_rfl, le_rfl⟩))
            have hright := hpiece_anti 1 b m (by linarith)
              (fun x hx ↦ hmd x ⟨lt_of_le_of_lt (by linarith) hx.1, hx.2⟩) (Or.inl le_rfl)
            linarith
        · by_cases hb2 : b ≤ 1
          · exact hpiece_anti a b m hab hmd (Or.inr (Or.inl ⟨by linarith, hb2⟩))
          · by_cases ha2 : a ≤ 1
            · have hmid := hpiece_anti a 1 m ha2
                (fun x hx ↦ hmd x ⟨hx.1, lt_of_lt_of_le hx.2 (by linarith)⟩)
                (Or.inr (Or.inl ⟨by linarith, le_rfl⟩))
              have hright := hpiece_anti 1 b m (by linarith)
                (fun x hx ↦ hmd x ⟨lt_of_le_of_lt ha2 hx.1, hx.2⟩) (Or.inl le_rfl)
              linarith
            · exact hpiece_anti a b m hab hmd (Or.inl (by linarith))
    intro u₀
    refine ⟨d u₀, fun u ↦ ?_⟩
    rcases le_total u u₀ with hle | hge
    · have h := hmono_all u u₀ (d u₀) hle (fun x hx ↦ hd_anti hx.2.le)
      linarith
    · have h := hanti_all u₀ u (d u₀) hge (fun x hx ↦ hd_anti hx.1.le)
      linarith
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  obtain ⟨m, hm⟩ := hsup (a * x + b * y)
  have hx := hm x
  have hy := hm y
  simp only [smul_eq_mul]
  have h1 : a * burkholderKernel p x 1 ≤
      a * (burkholderKernel p (a * x + b * y) 1 + m * (x - (a * x + b * y))) :=
    mul_le_mul_of_nonneg_left hx ha
  have h2 : b * burkholderKernel p y 1 ≤
      b * (burkholderKernel p (a * x + b * y) 1 + m * (y - (a * x + b * y))) :=
    mul_le_mul_of_nonneg_left hy hb
  have hcomb :
      a * (burkholderKernel p (a * x + b * y) 1 + m * (x - (a * x + b * y))) +
      b * (burkholderKernel p (a * x + b * y) 1 + m * (y - (a * x + b * y))) =
      burkholderKernel p (a * x + b * y) 1 := by
    calc _ = (a + b) * burkholderKernel p (a * x + b * y) 1 +
              m * ((a * x + b * y) - (a + b) * (a * x + b * y)) := by ring
      _ = burkholderKernel p (a * x + b * y) 1 := by rw [hab]; ring
  linarith

/-- For every `p ≥ 2` and `w : ℝ`, `u ↦ burkholderKernel p u w` is concave on `ℝ`. -/
theorem concaveOn_burkholderKernel_left {p : ℝ} (hp : 2 ≤ p) (w : ℝ) :
    ConcaveOn ℝ Set.univ (fun u ↦ burkholderKernel p u w) := by
  have hp0 : 0 < p := by linarith
  rcases lt_trichotomy w 0 with hw | rfl | hw
  · have hpos : 0 < -w := neg_pos.2 hw
    have hfun : (fun u ↦ burkholderKernel p u w) =
        fun u ↦ (-w) ^ p * burkholderKernel p (u / (-w)) (-1) := by
      ext u
      have hrew : burkholderKernel p u w =
          burkholderKernel p ((-w) * (u / (-w))) ((-w) * (-1)) := by
        congr 1
        · field_simp [hw.ne]
        · ring
      rw [hrew, burkholderKernel_hom hp0 hpos.le]
    have hfun' : (fun u ↦ burkholderKernel p u w) =
        fun u ↦ (-w) ^ p * burkholderKernel p (-(u / (-w))) 1 := by
      rw [hfun]; ext u; rw [← burkholderKernel_neg p (u / (-w)) (-1)]; simp
    rw [hfun']
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hc := (concaveOn_burkholderKernel_slice hp).2
      (Set.mem_univ (-(x / (-w)))) (Set.mem_univ (-(y / (-w)))) ha hb hab
    have hlin : -((a • x + b • y) / (-w)) = a • (-(x / (-w))) + b • (-(y / (-w))) := by
      simp only [smul_eq_mul]; ring
    dsimp only
    rw [hlin]
    simp only [smul_eq_mul] at hc ⊢
    have hpow : 0 ≤ (-w) ^ p := Real.rpow_nonneg hpos.le p
    nlinarith
  · have hfun : (fun u ↦ burkholderKernel p u 0) = fun u ↦ -(p - 2) * |u| ^ p := by
      ext u
      simp only [burkholderKernel, sub_zero, add_zero, abs_zero, max_eq_left (abs_nonneg u)]
      rcases eq_or_ne u 0 with rfl | hu
      · simp [Real.zero_rpow hp0.ne']
      · have hpos : 0 < |u| := abs_pos.2 hu
        have hpow : |u| * |u| ^ (p - 1) = |u| ^ p := by
          rw [self_mul_rpow_eq hpos]; congr 1; ring
        calc (|u| - (p - 1) * |u|) * |u| ^ (p - 1)
            = -(p - 2) * (|u| * |u| ^ (p - 1)) := by ring
          _ = -(p - 2) * |u| ^ p := by rw [hpow]
    rw [hfun]
    have h1 : ConvexOn ℝ (Ici 0) (fun t : ℝ ↦ t ^ p) :=
      convexOn_rpow (by linarith : 1 ≤ p)
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have habs : |a • x + b • y| ≤ a * |x| + b * |y| := by
      simpa [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
        abs_add_le (a * x) (b * y)
    have hconv : |a • x + b • y| ^ p ≤ a * |x| ^ p + b * |y| ^ p :=
      (Real.rpow_le_rpow (abs_nonneg _) habs hp0.le).trans (by
        simpa [smul_eq_mul] using
          h1.2 (mem_Ici.2 (abs_nonneg x)) (mem_Ici.2 (abs_nonneg y)) ha hb hab)
    simp only [smul_eq_mul] at hconv ⊢
    nlinarith
  · have hfun : (fun u ↦ burkholderKernel p u w) =
        fun u ↦ w ^ p * burkholderKernel p (u / w) 1 := by
      ext u
      have hrew : burkholderKernel p u w = burkholderKernel p (w * (u / w)) (w * 1) := by
        congr 1
        · field_simp [hw.ne']
        · ring
      rw [hrew, burkholderKernel_hom hp0 hw.le]
    rw [hfun]
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hc := (concaveOn_burkholderKernel_slice hp).2
      (Set.mem_univ (x / w)) (Set.mem_univ (y / w)) ha hb hab
    have hlin : (a • x + b • y) / w = a • (x / w) + b • (y / w) := by
      simp only [smul_eq_mul]; ring
    dsimp only
    rw [hlin]
    simp only [smul_eq_mul] at hc ⊢
    have hpow : 0 ≤ w ^ p := Real.rpow_nonneg hw.le p
    nlinarith

/-- For every `p ≥ 2` and `u : ℝ`, `w ↦ burkholderKernel p u w` is concave on `ℝ`. -/
theorem concaveOn_burkholderKernel_right {p : ℝ} (hp : 2 ≤ p) (u : ℝ) :
    ConcaveOn ℝ Set.univ (fun w ↦ burkholderKernel p u w) := by
  have hfun : (fun w ↦ burkholderKernel p u w) = fun w ↦ burkholderKernel p w u := by
    ext w; exact burkholderKernel_symm p u w
  rw [hfun]
  exact concaveOn_burkholderKernel_left hp u

/-- **Scaled Burkholder criterion**: if `p ≥ 2`, `lam : ℝ`, `kap ≥ 0`, `c > 0`,
`kap * (p - 2) ≤ 1`, and `1 ≤ c ^ p * (|1 + t| ^ p + kap * burkholderKernel p lam t)` for all
`t : ℝ`, then `c` admits a Burkholder–Choi biconcave majorant at `p`. -/
theorem isChoiBiconcaveMajorant_of_scaledBurkholder {p lam kap c : ℝ}
    (hp : 2 ≤ p) (hkap : 0 ≤ kap) (hc : 0 < c)
    (h0 : kap * (p - 2) ≤ 1)
    (ht : ∀ t : ℝ, 1 ≤ c ^ p * (|1 + t| ^ p + kap * burkholderKernel p lam t)) :
    IsChoiBiconcaveMajorant p c := by
  have hp0 : 0 < p := by linarith
  let K : ℝ := c ^ p * kap
  have hK : 0 ≤ K := mul_nonneg (Real.rpow_nonneg hc.le p) hkap
  refine ⟨fun x ↦ K * burkholderKernel p (lam * x.1) x.2, ?_, ?_, ?_, ?_⟩
  · simp [burkholderKernel, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  · intro u w
    dsimp only
    by_cases hu : u = 0
    · subst hu
      simp only [abs_zero, Real.zero_rpow hp0.ne', zero_sub, zero_add, mul_zero]
      have hbw : burkholderKernel p 0 w = -(p - 2) * |w| ^ p := by
        rw [burkholderKernel_symm]
        simp only [burkholderKernel, sub_zero, add_zero, abs_zero, max_eq_left (abs_nonneg w)]
        rcases eq_or_ne w 0 with rfl | hw
        · simp [Real.zero_rpow hp0.ne']
        · have hw0 : 0 < |w| := abs_pos.2 hw
          have hpow : |w| * |w| ^ (p - 1) = |w| ^ p := by
            rw [self_mul_rpow_eq hw0]; congr 1; ring
          calc (|w| - (p - 1) * |w|) * |w| ^ (p - 1)
              = -(p - 2) * (|w| * |w| ^ (p - 1)) := by ring
            _ = -(p - 2) * |w| ^ p := by rw [hpow]
      rw [hbw]
      have hcp : 0 ≤ c ^ p := Real.rpow_nonneg hc.le p
      have hwp : 0 ≤ |w| ^ p := Real.rpow_nonneg (abs_nonneg w) p
      have h1 : kap * (p - 2) * (c ^ p * |w| ^ p) ≤ 1 * (c ^ p * |w| ^ p) :=
        mul_le_mul_of_nonneg_right h0 (mul_nonneg hcp hwp)
      dsimp only [K]
      linarith
    · rcases lt_or_gt_of_ne hu with hneg | hpos
      · have hpos' : 0 < -u := neg_pos.2 hneg
        let t : ℝ := (-w) / (-u)
        have ht_ineq := ht t
        have h1 : |u + w| = (-u) * |1 + t| := by
          have hrew : u + w = -((-u) * (1 + t)) := by
            dsimp only [t]; field_simp [hpos'.ne']
          rw [hrew, abs_neg, abs_mul, abs_of_pos hpos']
        have h2 : burkholderKernel p (lam * u) w = (-u) ^ p * burkholderKernel p lam t := by
          have hrew : burkholderKernel p (lam * u) w =
              burkholderKernel p (-(lam * u)) (-w) := (burkholderKernel_neg _ _ _).symm
          rw [hrew]
          have hrew2 : burkholderKernel p (-(lam * u)) (-w) =
              burkholderKernel p ((-u) * lam) ((-u) * t) := by
            congr 1
            · ring
            · dsimp only [t]; field_simp [hpos'.ne']
          rw [hrew2, burkholderKernel_hom hp0 hpos'.le]
        rw [abs_of_neg hneg, h1, Real.mul_rpow hpos'.le (abs_nonneg _), h2]
        have hup : 0 ≤ (-u) ^ p := Real.rpow_nonneg hpos'.le p
        have hmul := mul_le_mul_of_nonneg_left ht_ineq hup
        dsimp only [K]
        linarith
      · let t : ℝ := w / u
        have ht_ineq := ht t
        have h1 : |u + w| = u * |1 + t| := by
          have hrew : u + w = u * (1 + t) := by dsimp only [t]; field_simp [hpos.ne']
          rw [hrew, abs_mul, abs_of_pos hpos]
        have h2 : burkholderKernel p (lam * u) w = u ^ p * burkholderKernel p lam t := by
          have hrew : burkholderKernel p (lam * u) w =
              burkholderKernel p (u * lam) (u * t) := by
            congr 1
            · ring
            · dsimp only [t]; field_simp [hpos.ne']
          rw [hrew, burkholderKernel_hom hp0 hpos.le]
        rw [abs_of_pos hpos, h1, Real.mul_rpow hpos.le (abs_nonneg _), h2]
        have hup : 0 ≤ u ^ p := Real.rpow_nonneg hpos.le p
        have hmul := mul_le_mul_of_nonneg_left ht_ineq hup
        dsimp only [K]
        linarith
  · intro w
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hc' := (concaveOn_burkholderKernel_left hp w).2
      (Set.mem_univ (lam * x)) (Set.mem_univ (lam * y)) ha hb hab
    have hlin : lam * (a • x + b • y) = a • (lam * x) + b • (lam * y) := by
      simp only [smul_eq_mul]; ring
    dsimp only
    rw [hlin]
    simp only [smul_eq_mul] at hc' ⊢
    nlinarith
  · intro u
    have hc' := (concaveOn_burkholderKernel_right hp (lam * u)).smul hK
    simpa [smul_eq_mul] using hc'

/-- Tangent lower bound for `x ↦ |x| ^ p` (`p ≥ 1`) at any base point `a > 0`:
`|x| ^ p ≥ a ^ p + p * a ^ (p - 1) * (x - a)` for all `x : ℝ`. -/
theorem abs_rpow_ge_tangent {p a : ℝ} (hp : 1 ≤ p) (ha : 0 < a) (x : ℝ) :
    a ^ p + p * a ^ (p - 1) * (x - a) ≤ |x| ^ p := by
  have h1 : ∀ y : ℝ, 0 ≤ y → a ^ p + p * a ^ (p - 1) * (y - a) ≤ y ^ p := by
    intro y hy
    rcases le_total a y with hay | hya
    · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p - p * a ^ (p - 1) * t) (Icc a y) :=
        ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)).sub
          (continuousOn_const.mul continuousOn_id))
      have hdiff : ∀ t ∈ Ioo a y,
          HasDerivAt (fun s : ℝ ↦ s ^ p - p * a ^ (p - 1) * s)
            (p * t ^ (p - 1) - p * a ^ (p - 1)) t := by
        intro t ht
        have ht0 : 0 < t := lt_trans ha ht.1
        have h1' := Real.hasDerivAt_rpow_const (x := t) (p := p) (Or.inl ht0.ne')
        have h2' : HasDerivAt (fun s : ℝ ↦ p * a ^ (p - 1) * s) (p * a ^ (p - 1)) t := by
          simpa using (hasDerivAt_id t).const_mul (p * a ^ (p - 1))
        exact h1'.fun_sub h2'
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc a y) hcont
        (fun t ht ↦
          (hdiff t (by simpa [interior_Icc] using ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          have ht' : t ∈ Ioo a y := by simpa [interior_Icc] using ht
          rw [(hdiff t ht').deriv]
          have hpow : a ^ (p - 1) ≤ t ^ (p - 1) :=
            Real.rpow_le_rpow ha.le ht'.1.le (by linarith)
          nlinarith)
      have hle := hmono (left_mem_Icc.2 hay) (right_mem_Icc.2 hay) hay
      linarith
    · have hcont : ContinuousOn (fun t : ℝ ↦ p * a ^ (p - 1) * t - t ^ p) (Icc y a) :=
        ((continuousOn_const.mul continuousOn_id).sub
          (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)))
      have hdiff : ∀ t ∈ Ioo y a,
          HasDerivAt (fun s : ℝ ↦ p * a ^ (p - 1) * s - s ^ p)
            (p * a ^ (p - 1) - p * t ^ (p - 1)) t := by
        intro t ht
        have ht0 : 0 < t := lt_of_le_of_lt hy ht.1
        have h1' : HasDerivAt (fun s : ℝ ↦ p * a ^ (p - 1) * s) (p * a ^ (p - 1)) t := by
          simpa using (hasDerivAt_id t).const_mul (p * a ^ (p - 1))
        have h2' := Real.hasDerivAt_rpow_const (x := t) (p := p) (Or.inl ht0.ne')
        exact h1'.fun_sub h2'
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc y a) hcont
        (fun t ht ↦
          (hdiff t (by simpa [interior_Icc] using ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          have ht' : t ∈ Ioo y a := by simpa [interior_Icc] using ht
          rw [(hdiff t ht').deriv]
          have hpow : t ^ (p - 1) ≤ a ^ (p - 1) :=
            Real.rpow_le_rpow (le_trans hy ht'.1.le) ht'.2.le (by linarith)
          nlinarith)
      have hle := hmono (left_mem_Icc.2 hya) (right_mem_Icc.2 hya) hya
      linarith
  have hstep := h1 |x| (abs_nonneg x)
  have hle_x : x ≤ |x| := le_abs_self x
  have hcoeff : 0 ≤ p * a ^ (p - 1) := mul_nonneg (by linarith) (Real.rpow_nonneg ha.le _)
  nlinarith

/-- Explicit formula for `burkholderKernel p lam t` when `lam > 0` and `|t| ≤ lam`. -/
theorem burkholderKernel_mid_eq {p lam t : ℝ} (hlam : 0 < lam) (h1 : -lam ≤ t) (h2 : t ≤ lam) :
    burkholderKernel p lam t = -(p - 2) * lam ^ p - p * lam ^ (p - 1) * t := by
  have ha : |lam - t| = lam - t := abs_of_nonneg (by linarith)
  have hb : |lam + t| = lam + t := abs_of_nonneg (by linarith)
  have hc : max |lam| |t| = lam := by
    rw [abs_of_pos hlam, max_eq_left (abs_le.2 ⟨h1, h2⟩)]
  rw [burkholderKernel, ha, hb, hc]
  have hpow : lam * lam ^ (p - 1) = lam ^ p := by
    rw [self_mul_rpow_eq hlam]; congr 1; ring
  calc (lam - t - (p - 1) * (lam + t)) * lam ^ (p - 1)
      = -(p - 2) * (lam * lam ^ (p - 1)) - p * lam ^ (p - 1) * t := by ring
    _ = -(p - 2) * lam ^ p - p * lam ^ (p - 1) * t := by rw [hpow]

/-- Middle-region lower bound: for `p > 2`, `0 < lam`, `kap = (2 / (p * lam)) ^ (p - 1)`,
and `t ∈ [-lam, lam]`, we have
`(2 / p) ^ p + (2 / p) ^ (p - 1) * (p - 2) * (1 - lam) ≤`
`|1 + t| ^ p + kap * burkholderKernel p lam t`. -/
theorem scaledBurkholder_mid_ge {p lam t : ℝ} (hp : 2 < p) (hlam : 0 < lam)
    (h1 : -lam ≤ t) (h2 : t ≤ lam) :
    (2 / p) ^ p + (2 / p) ^ (p - 1) * (p - 2) * (1 - lam) ≤
      |1 + t| ^ p + (2 / (p * lam)) ^ (p - 1) * burkholderKernel p lam t := by
  have hp0 : 0 < p := by linarith
  have h2p : 0 < 2 / p := div_pos zero_lt_two hp0
  have htan := abs_rpow_ge_tangent (p := p) (a := 2 / p) (by linarith) h2p (1 + t)
  rw [burkholderKernel_mid_eq hlam h1 h2]
  have hkap_lam : (2 / (p * lam)) ^ (p - 1) * lam ^ (p - 1) = (2 / p) ^ (p - 1) := by
    rw [← Real.mul_rpow (by positivity) hlam.le]
    congr 1; field_simp [hlam.ne', hp0.ne']
  have hkap_lam_p : (2 / (p * lam)) ^ (p - 1) * lam ^ p = (2 / p) ^ (p - 1) * lam := by
    have hpow : lam ^ p = lam * lam ^ (p - 1) := by
      rw [self_mul_rpow_eq hlam]; congr 1; ring
    rw [hpow]
    calc (2 / (p * lam)) ^ (p - 1) * (lam * lam ^ (p - 1))
        = ((2 / (p * lam)) ^ (p - 1) * lam ^ (p - 1)) * lam := by ring
      _ = (2 / p) ^ (p - 1) * lam := by rw [hkap_lam]
  have hpow2p : p * (2 / p) ^ (p - 1) * (2 / p) = 2 * (2 / p) ^ (p - 1) := by
    field_simp [hp0.ne']
  have hsimp : (2 / (p * lam)) ^ (p - 1) * (-(p - 2) * lam ^ p - p * lam ^ (p - 1) * t) =
      -(p - 2) * ((2 / p) ^ (p - 1) * lam) - p * (2 / p) ^ (p - 1) * t := by
    calc (2 / (p * lam)) ^ (p - 1) * (-(p - 2) * lam ^ p - p * lam ^ (p - 1) * t)
        = -(p - 2) * ((2 / (p * lam)) ^ (p - 1) * lam ^ p) -
            p * ((2 / (p * lam)) ^ (p - 1) * lam ^ (p - 1)) * t := by ring
      _ = -(p - 2) * ((2 / p) ^ (p - 1) * lam) - p * (2 / p) ^ (p - 1) * t := by
            rw [hkap_lam_p, hkap_lam]
  rw [hsimp]
  have htan2 : (2 / p) ^ p + p * (2 / p) ^ (p - 1) * (1 + t - 2 / p) =
      (2 / p) ^ p + (p - 2) * (2 / p) ^ (p - 1) + p * (2 / p) ^ (p - 1) * t := by
    calc (2 / p) ^ p + p * (2 / p) ^ (p - 1) * (1 + t - 2 / p)
        = (2 / p) ^ p + p * (2 / p) ^ (p - 1) - p * (2 / p) ^ (p - 1) * (2 / p) +
            p * (2 / p) ^ (p - 1) * t := by ring
      _ = (2 / p) ^ p + p * (2 / p) ^ (p - 1) - 2 * (2 / p) ^ (p - 1) +
            p * (2 / p) ^ (p - 1) * t := by rw [hpow2p]
      _ = (2 / p) ^ p + (p - 2) * (2 / p) ^ (p - 1) + p * (2 / p) ^ (p - 1) * t := by ring
  linarith

/-- Right-region lower bound: if `p > 2`, `0 < lam`, `kap * (p - 2) ≤ 1`,
`kap * lam ≤ 1`, and `lam ≤ t`, then
`|1 + lam| ^ p + kap * burkholderKernel p lam lam ≤`
`|1 + t| ^ p + kap * burkholderKernel p lam t`. -/
theorem scaledBurkholder_right_ge {p lam kap t : ℝ} (hp : 2 < p) (hlam : 0 < lam)
    (h0 : kap * (p - 2) ≤ 1) (h1 : kap * lam ≤ 1) (ht : lam ≤ t) :
    |1 + lam| ^ p + kap * burkholderKernel p lam lam ≤
      |1 + t| ^ p + kap * burkholderKernel p lam t := by
  have hp0 : 0 < p := by linarith
  have hrew : ∀ s : ℝ, lam ≤ s →
      |1 + s| ^ p + kap * burkholderKernel p lam s =
        (1 + s) ^ p - kap * (p - 2) * s ^ p - kap * p * lam * s ^ (p - 1) := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le hlam hs
    have habs1 : |1 + s| = 1 + s := abs_of_pos (by linarith)
    have hbk : burkholderKernel p lam s = -(p - 2) * s ^ p - p * lam * s ^ (p - 1) := by
      have ha : |lam - s| = s - lam := by rw [abs_of_nonpos (by linarith)]; ring
      have hb : |lam + s| = lam + s := abs_of_pos (by linarith)
      have hc : max |lam| |s| = s := by
        rw [abs_of_pos hlam, abs_of_pos hs0, max_eq_right hs]
      rw [burkholderKernel, ha, hb, hc]
      have hpow : s * s ^ (p - 1) = s ^ p := by rw [self_mul_rpow_eq hs0]; congr 1; ring
      calc (s - lam - (p - 1) * (lam + s)) * s ^ (p - 1)
          = -(p - 2) * (s * s ^ (p - 1)) - p * lam * s ^ (p - 1) := by ring
        _ = -(p - 2) * s ^ p - p * lam * s ^ (p - 1) := by rw [hpow]
    rw [habs1, hbk]; ring
  rw [hrew lam le_rfl, hrew t ht]
  let g : ℝ → ℝ := fun s ↦ (1 + s) ^ p - kap * (p - 2) * s ^ p - kap * p * lam * s ^ (p - 1)
  have hcont : ContinuousOn g (Icc lam t) := by
    refine ContinuousOn.sub (ContinuousOn.sub ?_ ?_) ?_
    · exact (continuousOn_const.add continuousOn_id).rpow_const fun _ _ ↦ Or.inr hp0.le
    · exact continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp0.le)
    · exact continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith))
  have hdiff : ∀ s ∈ Ioo lam t,
      HasDerivAt g (p * (1 + s) ^ (p - 1) - kap * (p - 2) * (p * s ^ (p - 1)) -
        kap * p * lam * ((p - 1) * s ^ (p - 2))) s := by
    intro s hs
    have hs0 : 0 < s := lt_trans hlam hs.1
    have hd1 : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ p) (p * (1 + s) ^ (p - 1)) s := by
      have h := (Real.hasDerivAt_rpow_const (x := 1 + s) (p := p) (Or.inl (by linarith))).comp s
        ((hasDerivAt_id s).const_add 1)
      simpa only [Function.comp_def, mul_one] using h
    have hd2 : HasDerivAt (fun x : ℝ ↦ kap * (p - 2) * x ^ p)
        (kap * (p - 2) * (p * s ^ (p - 1))) s :=
      (Real.hasDerivAt_rpow_const (x := s) (p := p) (Or.inl hs0.ne')).const_mul _
    have hd3 : HasDerivAt (fun x : ℝ ↦ kap * p * lam * x ^ (p - 1))
        (kap * p * lam * ((p - 1) * s ^ (p - 2))) s := by
      have h := (Real.hasDerivAt_rpow_const (x := s) (p := p - 1) (Or.inl hs0.ne')).const_mul
        (kap * p * lam)
      rwa [show p - 1 - 1 = p - 2 by ring] at h
    exact (hd1.fun_sub hd2).fun_sub hd3
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc lam t) hcont
    (fun s hs ↦
      (hdiff s (by simpa [interior_Icc] using hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      have hs' : s ∈ Ioo lam t := by simpa [interior_Icc] using hs
      have hs0 : 0 < s := lt_trans hlam hs'.1
      rw [(hdiff s hs').deriv]
      -- Tangent bound for `x ↦ |x| ^ (p - 1)` at `a = s` evaluated at `x = 1 + s`:
      have htan := abs_rpow_ge_tangent (p := p - 1) (a := s) (by linarith) hs0 (1 + s)
      rw [abs_of_pos (by linarith : 0 < 1 + s), show 1 + s - s = 1 by ring, mul_one,
        show p - 1 - 1 = p - 2 by ring] at htan
      have hsp1 : 0 ≤ s ^ (p - 1) := Real.rpow_nonneg hs0.le _
      have hsp2 : 0 ≤ s ^ (p - 2) := Real.rpow_nonneg hs0.le _
      have hA : kap * (p - 2) * s ^ (p - 1) ≤ 1 * s ^ (p - 1) :=
        mul_le_mul_of_nonneg_right h0 hsp1
      have hB : kap * lam * ((p - 1) * s ^ (p - 2)) ≤ 1 * ((p - 1) * s ^ (p - 2)) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg (by linarith) hsp2)
      nlinarith)
  exact hmono (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht

/-- Left-region algebraic reduction (`t ≤ -lam`, `s = -1 / t ∈ (0, 1 / lam]`):
`burkholderKernel p lam t = (-t) ^ p * (p * lam * s - (p - 2))`. -/
theorem burkholderKernel_left_eq {p lam t : ℝ} (hlam : 0 < lam) (ht : t ≤ -lam) :
    burkholderKernel p lam t = (-t) ^ p * (p * lam * (-1 / t) - (p - 2)) := by
  have ht0 : 0 < -t := by linarith
  have ha : |lam - t| = lam - t := abs_of_pos (by linarith)
  have hb : |lam + t| = -t - lam := by rw [abs_of_nonpos (by linarith)]; ring
  have hc : max |lam| |t| = -t := by
    rw [abs_of_pos hlam, abs_of_neg (by linarith), max_eq_right (by linarith)]
  rw [burkholderKernel, ha, hb, hc]
  have hpow : (-t) * (-t) ^ (p - 1) = (-t) ^ p := by rw [self_mul_rpow_eq ht0]; congr 1; ring
  have hdiv : (-t) ^ p * (-1 / t) = (-t) ^ (p - 1) := by
    rw [← hpow]; field_simp [ht0.ne', show t ≠ 0 by linarith]
  calc (lam - t - (p - 1) * (-t - lam)) * (-t) ^ (p - 1)
      = p * lam * (-t) ^ (p - 1) - (p - 2) * ((-t) * (-t) ^ (p - 1)) := by ring
    _ = p * lam * ((-t) ^ p * (-1 / t)) - (p - 2) * (-t) ^ p := by rw [hdiv, hpow]
    _ = (-t) ^ p * (p * lam * (-1 / t) - (p - 2)) := by ring

private lemma lt_half_kap_bounds {p : ℝ} (hp : 2 < p) :
    let eps : ℝ := (p - 2) / (2 * p ^ 3)
    let lam : ℝ := 1 - eps
    let kap : ℝ := (2 / (p * lam)) ^ (p - 1)
    (26 / 27 ≤ lam) ∧ kap * lam ≤ 1 ∧ kap * (p - 2) ≤ 1 := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hp1 : 0 < p - 1 := by linarith
  intro eps lam kap
  have heps_pos : 0 < eps := by positivity
  have heps_le : eps ≤ 1 / 27 := by
    dsimp only [eps]
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 27)]
    have hfac : 2 * p ^ 3 - 27 * (p - 2) = 2 * (p - 3) ^ 2 * (p + 6) + 27 * (p - 2) := by ring
    nlinarith [sq_nonneg (p - 3)]
  have hlam_ge : 26 / 27 ≤ lam := by dsimp only [lam]; linarith
  have hlam_pos : 0 < lam := by linarith
  have hkap_pos : 0 < kap := Real.rpow_pos_of_pos (by positivity) _
  have hkap_lam : kap * lam ≤ 1 := by
    have hlog1 : Real.log (2 / p) ≤ -(p - 2) / p := by
      have h := Real.log_le_sub_one_of_pos (show 0 < 2 / p by positivity)
      have heq : 2 / p - 1 = -(p - 2) / p := by field_simp [hp0.ne']; ring
      linarith
    have hlog2 : -Real.log lam ≤ eps / lam := by
      rw [← Real.log_inv]
      have h := Real.log_le_sub_one_of_pos (inv_pos.2 hlam_pos)
      have heq : lam⁻¹ - 1 = eps / lam := by
        have h1 : 1 - eps ≠ 0 := hlam_pos.ne'
        dsimp only [lam]; field_simp [h1]; ring
      linarith
    have hlog_neg : Real.log (kap * lam) ≤ 0 := by
      have hrew : kap * lam = (2 / p) ^ (p - 1) * lam ^ (-(p - 2)) := by
        dsimp only [kap]
        rw [show 2 / (p * lam) = (2 / p) * lam⁻¹ by field_simp [hp0.ne', hlam_pos.ne'],
          Real.mul_rpow (by positivity) (inv_nonneg.2 hlam_pos.le),
          Real.inv_rpow hlam_pos.le, ← Real.rpow_neg hlam_pos.le]
        rw [mul_assoc, rpow_mul_self_eq hlam_pos]
        congr 2; ring
      rw [hrew, Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne'
        (Real.rpow_pos_of_pos hlam_pos _).ne',
        Real.log_rpow (by positivity), Real.log_rpow hlam_pos]
      have h1' : (p - 1) * Real.log (2 / p) ≤ (p - 1) * (-(p - 2) / p) :=
        mul_le_mul_of_nonneg_left hlog1 hp1.le
      have h2' : -(p - 2) * Real.log lam ≤ (p - 2) * (eps / lam) := by
        have := mul_le_mul_of_nonneg_left hlog2 hp2.le; linarith
      have h3' : eps / lam ≤ 1 / 26 := by
        rw [div_le_div_iff₀ hlam_pos (by norm_num : (0 : ℝ) < 26)]; linarith
      have h4' : (1 : ℝ) / 2 ≤ (p - 1) / p := by
        rw [div_le_div_iff₀ zero_lt_two hp0]; linarith
      have h5' : (p - 2) * (eps / lam) ≤ (p - 2) * ((p - 1) / p) :=
        mul_le_mul_of_nonneg_left (by linarith) hp2.le
      have h6' : (p - 1) * (-(p - 2) / p) = -((p - 2) * ((p - 1) / p)) := by ring
      linarith
    calc kap * lam = Real.exp (Real.log (kap * lam)) :=
          (Real.exp_log (mul_pos hkap_pos hlam_pos)).symm
      _ ≤ Real.exp 0 := Real.exp_le_exp.2 hlog_neg
      _ = 1 := Real.exp_zero
  have hkap_pm2 : kap * (p - 2) ≤ 1 := by
    by_cases hp29 : p ≤ 29 / 10
    · exact (mul_le_mul_of_nonneg_left (by linarith) hkap_pos.le).trans hkap_lam
    · push Not at hp29
      have hplam : (26 / 27 : ℝ) * p ≤ p * lam := by nlinarith
      have h2plam : 2 / (p * lam) ≤ 27 / (13 * p) := by
        rw [div_le_div_iff₀ (mul_pos hp0 hlam_pos) (by positivity)]; linarith
      let t : ℝ := (p - 1) * (1 - 27 / (13 * p))
      have ht_nonneg : 0 ≤ t := by
        dsimp only [t]
        have : 27 / (13 * p) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        exact mul_nonneg hp1.le (by linarith)
      have hlog_kap : Real.log kap ≤ -t := by
        dsimp only [kap, t]
        rw [Real.log_rpow (by positivity)]
        have h := Real.log_le_sub_one_of_pos (show 0 < 2 / (p * lam) by positivity)
        have h' : Real.log (2 / (p * lam)) ≤ -(1 - 27 / (13 * p)) := by linarith
        nlinarith
      have hkap_le_exp : kap ≤ Real.exp (-t) := by
        rw [← Real.exp_log hkap_pos]
        exact Real.exp_le_exp.2 hlog_kap
      have hexp_ge : 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
        have h := Real.sum_le_exp_of_nonneg ht_nonneg 3
        simp [Finset.sum_range_succ, Nat.factorial] at h
        linarith
      have hpoly : p - 2 ≤ 1 + t + t ^ 2 / 2 := by
        by_cases hp35 : p ≤ 7 / 2
        · have ht_ge : (p - 1) / 4 ≤ t := by
            dsimp only [t]
            have : 27 / (13 * p) ≤ 3 / 4 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]; linarith
            nlinarith
          nlinarith [sq_nonneg (t - (p - 1) / 4)]
        · push Not at hp35
          have ht_ge : (2 / 5) * (p - 1) ≤ t := by
            dsimp only [t]
            have : 27 / (13 * p) ≤ 3 / 5 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 5)]; linarith
            nlinarith
          have hq : p - 2 ≤ 1 + (2 / 5) * (p - 1) + ((2 / 5) * (p - 1)) ^ 2 / 2 := by
            nlinarith [sq_nonneg (p - 19 / 4)]
          have hsq : ((2 / 5) * (p - 1)) ^ 2 ≤ t ^ 2 := by nlinarith
          linarith
      calc kap * (p - 2) ≤ Real.exp (-t) * Real.exp t :=
            mul_le_mul hkap_le_exp (hpoly.trans hexp_ge) hp2.le (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  exact ⟨hlam_ge, hkap_lam, hkap_pm2⟩

private lemma lt_half_left_piece1 {p s : ℝ} (hp : 2 < p) (hs_pos : 0 < s) (hs1 : s ≤ 1 - 1 / p) :
    let eps : ℝ := (p - 2) / (2 * p ^ 3)
    let lam : ℝ := 1 - eps
    let kap : ℝ := (2 / (p * lam)) ^ (p - 1)
    let val_mid : ℝ := (2 / p) ^ p + (2 / p) ^ (p - 1) * (p - 2) * eps
    val_mid * s ^ p ≤ |1 - s| ^ p + kap * (p * lam * s - (p - 2)) := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hp1 : 0 < p - 1 := by linarith
  intro eps lam kap val_mid
  have hlam_ge : 26 / 27 ≤ lam := (lt_half_kap_bounds hp).1
  have hlam_pos : 0 < lam := by linarith
  have heps_pos : 0 < eps := by dsimp only [eps]; positivity
  have hlam_lt : lam < 1 := by dsimp only [lam]; linarith
  have h2p_pow : 0 < (2 / p) ^ p := Real.rpow_pos_of_pos (by positivity) _
  have hval_le : val_mid ≤ (5 / 4) * (2 / p) ^ p := by
    dsimp only [val_mid, eps]
    have hpow2 : (2 / p) ^ p = (2 / p) ^ (p - 1) * (2 / p) := by
      rw [rpow_mul_self_eq (by positivity)]; congr 1; ring
    rw [hpow2]
    have h1' : (p - 2) * ((p - 2) / (2 * p ^ 3)) ≤ (1 / 4) * (2 / p) := by
      rw [show (p - 2) * ((p - 2) / (2 * p ^ 3)) = (p - 2) ^ 2 / (2 * p ^ 3) by ring,
        show (1 / 4 : ℝ) * (2 / p) = 1 / (2 * p) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2p_nonneg : 0 ≤ (2 / p) ^ (p - 1) := Real.rpow_nonneg (by positivity) _
    nlinarith
  have hexp_half : (1 - 1 / p) ^ p ≤ 1 / 2 := by
    have h1p : 0 < 1 - 1 / p := by rw [sub_pos, div_lt_one hp0]; linarith
    have hlog : p * Real.log (1 - 1 / p) ≤ -1 := by
      have h := Real.log_le_sub_one_of_pos h1p
      have heq : p * (1 - 1 / p - 1) = -1 := by field_simp [hp0.ne']; ring
      nlinarith
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have heinv : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ zero_lt_two he2
    calc (1 - 1 / p) ^ p = Real.exp (p * Real.log (1 - 1 / p)) := by
          rw [Real.rpow_def_of_pos h1p, mul_comm]
      _ ≤ Real.exp (-1) := Real.exp_le_exp.2 hlog
      _ ≤ 1 / 2 := heinv
  let u_t : ℝ := (2 / p) * lam ^ (-(p - 2) / (p - 1))
  have hu_t_pos : 0 < u_t := mul_pos (by positivity) (Real.rpow_pos_of_pos hlam_pos _)
  have htan := abs_rpow_ge_tangent (p := p) (a := u_t) (by linarith) hu_t_pos (1 - s)
  have hut_pow : u_t ^ (p - 1) = kap * lam := by
    dsimp only [u_t, kap]
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hlam_pos.le _),
      ← Real.rpow_mul hlam_pos.le,
      show -(p - 2) / (p - 1) * (p - 1) = -(p - 2) by field_simp [hp1.ne'],
      show 2 / (p * lam) = (2 / p) * lam⁻¹ by field_simp [hp0.ne', hlam_pos.ne'],
      Real.mul_rpow (by positivity) (inv_nonneg.2 hlam_pos.le),
      Real.inv_rpow hlam_pos.le, ← Real.rpow_neg hlam_pos.le,
      mul_assoc, rpow_mul_self_eq hlam_pos]
    congr 2; ring
  have hut_p : u_t ^ p = (2 / p) ^ p * lam ^ (-(p * (p - 2) / (p - 1))) := by
    dsimp only [u_t]
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hlam_pos.le _),
      ← Real.rpow_mul hlam_pos.le]
    congr 2; ring
  have hkap_eq : kap = (2 / p) ^ (p - 1) * lam ^ (-(p - 1)) := by
    dsimp only [kap]
    rw [show 2 / (p * lam) = (2 / p) * lam⁻¹ by field_simp [hp0.ne', hlam_pos.ne'],
      Real.mul_rpow (by positivity) (inv_nonneg.2 hlam_pos.le),
      Real.inv_rpow hlam_pos.le, ← Real.rpow_neg hlam_pos.le]
  have hpow2 : (2 / p) ^ p = (2 / p) ^ (p - 1) * (2 / p) := by
    rw [rpow_mul_self_eq (by positivity)]; congr 1; ring
  have hcancel : u_t ^ p + p * u_t ^ (p - 1) * (1 - s - u_t) +
      kap * (p * lam * s - (p - 2)) =
      kap * (p * lam - (p - 2)) - (p - 1) * u_t ^ p := by
    have h1' : u_t ^ (p - 1) * u_t = u_t ^ p := by
      rw [rpow_mul_self_eq hu_t_pos]; congr 1; ring
    calc u_t ^ p + p * u_t ^ (p - 1) * (1 - s - u_t) + kap * (p * lam * s - (p - 2))
        = u_t ^ p + p * (kap * lam) * (1 - s) - p * (u_t ^ (p - 1) * u_t) +
            kap * (p * lam * s - (p - 2)) := by rw [← hut_pow]; ring
      _ = u_t ^ p + p * (kap * lam) * (1 - s) - p * u_t ^ p +
            kap * (p * lam * s - (p - 2)) := by rw [h1']
      _ = kap * (p * lam - (p - 2)) - (p - 1) * u_t ^ p := by ring
  have hexp_le : p * (p - 2) / (p - 1) ≤ p - 1 := by rw [div_le_iff₀ hp1]; nlinarith
  have hlam_ge_pow : lam ^ (-(p * (p - 2) / (p - 1))) ≤ lam ^ (-(p - 1)) :=
    Real.rpow_le_rpow_of_exponent_ge hlam_pos hlam_lt.le (by linarith)
  have hlam_ge_one : 1 ≤ lam ^ (-(p * (p - 2) / (p - 1))) := by
    calc (1 : ℝ) = lam ^ (0 : ℝ) := (Real.rpow_zero lam).symm
      _ ≤ lam ^ (-(p * (p - 2) / (p - 1))) :=
        Real.rpow_le_rpow_of_exponent_ge hlam_pos hlam_lt.le
          (neg_nonpos.2 (div_nonneg (mul_nonneg hp0.le hp2.le) hp1.le))
  have hconst : (3 / 4) * (2 / p) ^ p ≤ kap * (p * lam - (p - 2)) - (p - 1) * u_t ^ p := by
    rw [hkap_eq, hut_p]
    have h2p_eq : (2 / p) ^ (p - 1) = (p / 2) * (2 / p) ^ p := by
      rw [hpow2]; field_simp [hp0.ne']
    rw [h2p_eq]
    have hpeps : p * lam - (p - 2) = 2 - p * eps := by dsimp only [lam]; ring
    rw [hpeps]
    have h2peps : 0 ≤ 2 - p * eps := by
      dsimp only [eps]
      have : p * ((p - 2) / (2 * p ^ 3)) ≤ 1 := by
        rw [show p * ((p - 2) / (2 * p ^ 3)) = (p - 2) / (2 * p ^ 2) by
          field_simp [hp0.ne'], div_le_one (by positivity)]
        nlinarith
      linarith
    have hstep1 : (p / 2) * (2 / p) ^ p * lam ^ (-(p * (p - 2) / (p - 1))) * (2 - p * eps) ≤
        (p / 2) * (2 / p) ^ p * lam ^ (-(p - 1)) * (2 - p * eps) := by
      have hfac_nn : 0 ≤ (p / 2) * (2 / p) ^ p * (2 - p * eps) := by positivity
      calc (p / 2) * (2 / p) ^ p * lam ^ (-(p * (p - 2) / (p - 1))) * (2 - p * eps)
          = (p / 2) * (2 / p) ^ p * (2 - p * eps) * lam ^ (-(p * (p - 2) / (p - 1))) := by ring
        _ ≤ (p / 2) * (2 / p) ^ p * (2 - p * eps) * lam ^ (-(p - 1)) :=
            mul_le_mul_of_nonneg_left hlam_ge_pow hfac_nn
        _ = (p / 2) * (2 / p) ^ p * lam ^ (-(p - 1)) * (2 - p * eps) := by ring
    have halg : (p / 2) * (2 - p * eps) - (p - 1) = 1 - (p - 2) / (4 * p) := by
      dsimp only [eps]; field_simp [hp0.ne']; ring
    have h34 : 3 / 4 ≤ 1 - (p - 2) / (4 * p) := by
      have : (p - 2) / (4 * p) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]; linarith
      linarith
    calc (3 / 4) * (2 / p) ^ p
        ≤ (1 - (p - 2) / (4 * p)) * (2 / p) ^ p * 1 := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_right h34 h2p_pow.le
      _ ≤ (1 - (p - 2) / (4 * p)) * (2 / p) ^ p * lam ^ (-(p * (p - 2) / (p - 1))) :=
            mul_le_mul_of_nonneg_left hlam_ge_one (mul_nonneg (by linarith) h2p_pow.le)
      _ = (p / 2) * (2 / p) ^ p * lam ^ (-(p * (p - 2) / (p - 1))) * (2 - p * eps) -
            (p - 1) * ((2 / p) ^ p * lam ^ (-(p * (p - 2) / (p - 1)))) := by
            rw [← halg]; ring
      _ ≤ (p / 2) * (2 / p) ^ p * lam ^ (-(p - 1)) * (2 - p * eps) -
            (p - 1) * ((2 / p) ^ p * lam ^ (-(p * (p - 2) / (p - 1)))) :=
            sub_le_sub_right hstep1 _
  have hrhs : val_mid * s ^ p ≤ (3 / 4) * (2 / p) ^ p := by
    have hsp_le : s ^ p ≤ (1 - 1 / p) ^ p := Real.rpow_le_rpow hs_pos.le hs1 hp0.le
    calc val_mid * s ^ p ≤ ((5 / 4) * (2 / p) ^ p) * (1 / 2) :=
          mul_le_mul hval_le (hsp_le.trans hexp_half) (Real.rpow_nonneg hs_pos.le p) (by positivity)
      _ ≤ (3 / 4) * (2 / p) ^ p := by nlinarith
  calc val_mid * s ^ p ≤ (3 / 4) * (2 / p) ^ p := hrhs
    _ ≤ kap * (p * lam - (p - 2)) - (p - 1) * u_t ^ p := hconst
    _ = u_t ^ p + p * u_t ^ (p - 1) * (1 - s - u_t) + kap * (p * lam * s - (p - 2)) :=
        hcancel.symm
    _ ≤ |1 - s| ^ p + kap * (p * lam * s - (p - 2)) := add_le_add htan le_rfl

private lemma lt_half_left_piece2 {p s : ℝ} (hp : 2 < p)
    (hs1 : 1 - 1 / p ≤ s) (hs_le : s ≤ 1 / (1 - (p - 2) / (2 * p ^ 3))) :
    let eps : ℝ := (p - 2) / (2 * p ^ 3)
    let lam : ℝ := 1 - eps
    let kap : ℝ := (2 / (p * lam)) ^ (p - 1)
    let val_mid : ℝ := (2 / p) ^ p + (2 / p) ^ (p - 1) * (p - 2) * eps
    val_mid * s ^ p ≤ |1 - s| ^ p + kap * (p * lam * s - (p - 2)) := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  intro eps lam kap val_mid
  have hlam_ge : 26 / 27 ≤ lam := (lt_half_kap_bounds hp).1
  have hlam_pos : 0 < lam := by linarith
  have heps_pos : 0 < eps := by dsimp only [eps]; positivity
  have hlam_lt : lam < 1 := by dsimp only [lam]; linarith
  have h2p_pow : 0 < (2 / p) ^ p := Real.rpow_pos_of_pos (by positivity) _
  have hval_pos : 0 < val_mid := by
    dsimp only [val_mid, eps]; positivity
  have hval_le : val_mid ≤ (5 / 4) * (2 / p) ^ p := by
    dsimp only [val_mid, eps]
    have hpow2 : (2 / p) ^ p = (2 / p) ^ (p - 1) * (2 / p) := by
      rw [rpow_mul_self_eq (by positivity)]; congr 1; ring
    rw [hpow2]
    have h1' : (p - 2) * ((p - 2) / (2 * p ^ 3)) ≤ (1 / 4) * (2 / p) := by
      rw [show (p - 2) * ((p - 2) / (2 * p ^ 3)) = (p - 2) ^ 2 / (2 * p ^ 3) by ring,
        show (1 / 4 : ℝ) * (2 / p) = 1 / (2 * p) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2p_nonneg : 0 ≤ (2 / p) ^ (p - 1) := Real.rpow_nonneg (by positivity) _
    nlinarith
  have hexp_half : (1 - 1 / p) ^ p ≤ 1 / 2 := by
    have h1p : 0 < 1 - 1 / p := by rw [sub_pos, div_lt_one hp0]; linarith
    have hlog : p * Real.log (1 - 1 / p) ≤ -1 := by
      have h := Real.log_le_sub_one_of_pos h1p
      have heq : p * (1 - 1 / p - 1) = -1 := by field_simp [hp0.ne']; ring
      nlinarith
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have heinv : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ zero_lt_two he2
    calc (1 - 1 / p) ^ p = Real.exp (p * Real.log (1 - 1 / p)) := by
          rw [Real.rpow_def_of_pos h1p, mul_comm]
      _ ≤ Real.exp (-1) := Real.exp_le_exp.2 hlog
      _ ≤ 1 / 2 := heinv
  let s₁ : ℝ := 1 - 1 / p
  have hs₁_pos : 0 < s₁ := by dsimp only [s₁]; rw [sub_pos, div_lt_one hp0]; linarith
  have hs₁_lt : s₁ < 1 / lam := by
    have : (1 : ℝ) ≤ 1 / lam := one_le_one_div hlam_pos hlam_lt.le
    dsimp only [s₁]; linarith [show 0 < 1 / p by positivity]
  have hdrop : 0 ≤ |1 - s| ^ p := Real.rpow_nonneg (abs_nonneg _) p
  suffices hconc : val_mid * s ^ p ≤ kap * (p * lam * s - (p - 2)) by linarith
  have hconv_sp : ConvexOn ℝ (Ici 0) (fun x : ℝ ↦ x ^ p) := convexOn_rpow (by linarith : 1 ≤ p)
  have hdiff_pos : 0 < 1 / lam - s₁ := by linarith
  let a : ℝ := (1 / lam - s) / (1 / lam - s₁)
  let b : ℝ := (s - s₁) / (1 / lam - s₁)
  have ha : 0 ≤ a := div_nonneg (by linarith) hdiff_pos.le
  have hb : 0 ≤ b := div_nonneg (by linarith) hdiff_pos.le
  have hab : a + b = 1 := by
    dsimp only [a, b]
    rw [← add_div, show 1 / lam - s + (s - s₁) = 1 / lam - s₁ by ring, div_self hdiff_pos.ne']
  have hs_eq : s = a • s₁ + b • (1 / lam) := by
    simp only [smul_eq_mul, a, b]
    rw [show (1 / lam - s) / (1 / lam - s₁) * s₁ + (s - s₁) / (1 / lam - s₁) * (1 / lam) =
      s * (1 / lam - s₁) / (1 / lam - s₁) by ring, mul_div_cancel_right₀ s hdiff_pos.ne']
  have hsp_comb : s ^ p ≤ a * s₁ ^ p + b * (1 / lam) ^ p := by
    rw [hs_eq]
    simpa [smul_eq_mul] using hconv_sp.2 (mem_Ici.2 hs₁_pos.le)
      (mem_Ici.2 (by positivity)) ha hb hab
  have hkap_eq : kap = (p / 2) * (2 / p) ^ p * lam ^ (-(p - 1)) := by
    dsimp only [kap]
    have hpow2 : (2 / p) ^ p = (2 / p) ^ (p - 1) * (2 / p) := by
      rw [rpow_mul_self_eq (by positivity)]; congr 1; ring
    rw [show 2 / (p * lam) = (2 / p) * lam⁻¹ by field_simp [hp0.ne', hlam_pos.ne'],
      Real.mul_rpow (by positivity) (inv_nonneg.2 hlam_pos.le),
      Real.inv_rpow hlam_pos.le, ← Real.rpow_neg hlam_pos.le, hpow2]
    field_simp [hp0.ne']
  have hlam_p1 : 1 ≤ lam ^ (-(p - 1)) := by
    calc (1 : ℝ) = lam ^ (0 : ℝ) := (Real.rpow_zero lam).symm
      _ ≤ lam ^ (-(p - 1)) := Real.rpow_le_rpow_of_exponent_ge hlam_pos hlam_lt.le (by linarith)
  have hep1 : val_mid * s₁ ^ p ≤ kap * (p * lam * s₁ - (p - 2)) := by
    have hrhs1 : val_mid * s₁ ^ p ≤ (5 / 8) * (2 / p) ^ p := by
      calc val_mid * s₁ ^ p ≤ ((5 / 4) * (2 / p) ^ p) * (1 / 2) :=
            mul_le_mul hval_le hexp_half (Real.rpow_nonneg hs₁_pos.le p) (by positivity)
        _ = (5 / 8) * (2 / p) ^ p := by ring
    have hlin1 : p * lam * s₁ - (p - 2) = 1 - (p - 1) * eps := by
      dsimp only [lam, s₁]; field_simp [hp0.ne']; ring
    have hpeps1 : (p - 1) * eps ≤ 1 / 4 := by
      dsimp only [eps]
      rw [show (p - 1) * ((p - 2) / (2 * p ^ 3)) = (p - 1) * (p - 2) / (2 * p ^ 3) by ring,
        div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
      have hfac : 2 * p ^ 3 - 4 * (p - 1) * (p - 2) = 2 * (p - 2) * (p ^ 2 + 2) + 8 * p := by ring
      nlinarith
    have hlhs1 : (3 / 4) * (2 / p) ^ p ≤ kap * (p * lam * s₁ - (p - 2)) := by
      rw [hkap_eq, hlin1]
      have h1' : (1 : ℝ) ≤ (p / 2) * lam ^ (-(p - 1)) := by nlinarith
      have h2' : (3 / 4 : ℝ) ≤ 1 - (p - 1) * eps := by linarith
      have h3' : (3 / 4 : ℝ) ≤ (p / 2) * lam ^ (-(p - 1)) * (1 - (p - 1) * eps) := by nlinarith
      calc (3 / 4) * (2 / p) ^ p
          ≤ ((p / 2) * lam ^ (-(p - 1)) * (1 - (p - 1) * eps)) * (2 / p) ^ p :=
            mul_le_mul_of_nonneg_right h3' h2p_pow.le
        _ = (p / 2) * (2 / p) ^ p * lam ^ (-(p - 1)) * (1 - (p - 1) * eps) := by ring
    linarith
  have hep2 : val_mid * (1 / lam) ^ p ≤ kap * (p * lam * (1 / lam) - (p - 2)) := by
    have hlin2 : p * lam * (1 / lam) - (p - 2) = 2 := by field_simp [hlam_pos.ne']; ring
    rw [hlin2, hkap_eq]
    have hlam_inv_p : (1 / lam) ^ p = lam⁻¹ * lam ^ (-(p - 1)) := by
      rw [one_div, Real.inv_rpow hlam_pos.le, ← Real.rpow_neg hlam_pos.le,
        ← Real.rpow_neg_one lam, ← Real.rpow_add hlam_pos]
      congr 1; ring
    rw [hlam_inv_p]
    have hinv_le : lam⁻¹ ≤ 27 / 26 := by
      rw [inv_le_comm₀ hlam_pos (by norm_num : (0 : ℝ) < 27 / 26)]
      norm_num; exact hlam_ge
    have hcoeff : (5 / 4) * lam⁻¹ ≤ p := by linarith
    calc val_mid * (lam⁻¹ * lam ^ (-(p - 1)))
        ≤ ((5 / 4) * (2 / p) ^ p) * (lam⁻¹ * lam ^ (-(p - 1))) :=
          mul_le_mul_of_nonneg_right hval_le (by positivity)
      _ = ((5 / 4) * lam⁻¹) * ((2 / p) ^ p * lam ^ (-(p - 1))) := by ring
      _ ≤ p * ((2 / p) ^ p * lam ^ (-(p - 1))) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = (p / 2) * (2 / p) ^ p * lam ^ (-(p - 1)) * 2 := by ring
  have hlin_comb : a * (kap * (p * lam * s₁ - (p - 2))) +
      b * (kap * (p * lam * (1 / lam) - (p - 2))) =
      kap * (p * lam * s - (p - 2)) := by
    rw [hs_eq]; simp only [smul_eq_mul]
    calc _ = kap * (p * lam * (a * s₁ + b * (1 / lam)) - (a + b) * (p - 2)) := by ring
      _ = kap * (p * lam * (a * s₁ + b * (1 / lam)) - (p - 2)) := by rw [hab, one_mul]
  calc val_mid * s ^ p
      ≤ val_mid * (a * s₁ ^ p + b * (1 / lam) ^ p) :=
        mul_le_mul_of_nonneg_left hsp_comb hval_pos.le
    _ = a * (val_mid * s₁ ^ p) + b * (val_mid * (1 / lam) ^ p) := by ring
    _ ≤ a * (kap * (p * lam * s₁ - (p - 2))) +
        b * (kap * (p * lam * (1 / lam) - (p - 2))) :=
        add_le_add (mul_le_mul_of_nonneg_left hep1 ha) (mul_le_mul_of_nonneg_left hep2 hb)
    _ = kap * (p * lam * s - (p - 2)) := hlin_comb

/-- Existence of a Burkholder–Choi biconcave majorant strictly below `p / 2` for `p > 2`. -/
theorem exists_isChoiBiconcaveMajorant_lt_half {p : ℝ} (hp : 2 < p) :
    ∃ c : ℝ, 0 < c ∧ c < p / 2 ∧ IsChoiBiconcaveMajorant p c := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  let eps : ℝ := (p - 2) / (2 * p ^ 3)
  let lam : ℝ := 1 - eps
  let kap : ℝ := (2 / (p * lam)) ^ (p - 1)
  obtain ⟨hlam_ge, hkap_lam, hkap_pm2⟩ := lt_half_kap_bounds hp
  have heps_pos : 0 < eps := by positivity
  have hlam_pos : 0 < lam := by linarith
  have hkap_pos : 0 < kap := Real.rpow_pos_of_pos (by positivity) _
  let val_mid : ℝ := (2 / p) ^ p + (2 / p) ^ (p - 1) * (p - 2) * eps
  have h2p_pow : 0 < (2 / p) ^ p := Real.rpow_pos_of_pos (by positivity) _
  have hval_gt : (2 / p) ^ p < val_mid := by
    dsimp only [val_mid]
    have : 0 < (2 / p) ^ (p - 1) * (p - 2) * eps := by positivity
    linarith
  have hval_pos : 0 < val_mid := lt_trans h2p_pow hval_gt
  let c : ℝ := val_mid ^ (-(1 / p))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hval_pos _
  have hcp : c ^ p = val_mid⁻¹ := by
    dsimp only [c]
    rw [← Real.rpow_mul hval_pos.le, show -(1 / p) * p = -1 by field_simp [hp0.ne'],
      Real.rpow_neg_one]
  have hc_lt : c < p / 2 := by
    have h1 : (p / 2) ^ p = ((2 / p) ^ p)⁻¹ := by
      rw [← Real.inv_rpow (by positivity), inv_div]
    have h2 : c ^ p < (p / 2) ^ p := by rw [hcp, h1]; exact inv_strictAnti₀ h2p_pow hval_gt
    by_contra hge
    have : (p / 2) ^ p ≤ c ^ p := Real.rpow_le_rpow (by positivity) (not_lt.1 hge) hp0.le
    linarith
  have hmaj : IsChoiBiconcaveMajorant p c := by
    refine isChoiBiconcaveMajorant_of_scaledBurkholder (lam := lam) hp.le hkap_pos.le hc_pos
      hkap_pm2 fun t ↦ ?_
    rw [hcp, ← div_eq_inv_mul, one_le_div hval_pos]
    by_cases ht1 : -lam ≤ t
    · by_cases ht2 : t ≤ lam
      · simpa [val_mid, lam] using scaledBurkholder_mid_ge hp hlam_pos ht1 ht2
      · push Not at ht2
        have hmid_lam : val_mid ≤ |1 + lam| ^ p + kap * burkholderKernel p lam lam := by
          simpa [val_mid, lam] using scaledBurkholder_mid_ge hp hlam_pos (by linarith) le_rfl
        exact hmid_lam.trans (scaledBurkholder_right_ge hp hlam_pos hkap_pm2 hkap_lam ht2.le)
    · push Not at ht1
      have ht_neg : t < 0 := by linarith
      have hnt_pos : 0 < -t := by linarith
      let s : ℝ := -1 / t
      have hs_pos : 0 < s := by dsimp only [s]; rw [div_pos_iff]; exact Or.inr ⟨by norm_num, ht_neg⟩
      have hs_le : s ≤ 1 / lam := by
        dsimp only [s]
        rw [show -1 / t = 1 / (-t) by ring]
        exact one_div_le_one_div_of_le hlam_pos (by linarith)
      have h1t : |1 + t| = (-t) * |1 - s| := by
        have hrew : 1 + t = (-t) * (s - 1) := by dsimp only [s]; field_simp [ht_neg.ne]; ring
        rw [hrew, abs_mul, abs_of_pos hnt_pos, abs_sub_comm]
      rw [h1t, Real.mul_rpow hnt_pos.le (abs_nonneg _), burkholderKernel_left_eq hlam_pos ht1.le]
      have hsp : (-t) ^ p * s ^ p = 1 := by
        rw [← Real.mul_rpow hnt_pos.le hs_pos.le,
          show (-t) * s = 1 by dsimp only [s]; field_simp [ht_neg.ne], Real.one_rpow]
      have hleft : val_mid * s ^ p ≤ |1 - s| ^ p + kap * (p * lam * s - (p - 2)) := by
        by_cases hs1 : s ≤ 1 - 1 / p
        · exact lt_half_left_piece1 hp hs_pos hs1
        · exact lt_half_left_piece2 hp (not_le.1 hs1).le hs_le
      have hmul := mul_le_mul_of_nonneg_left hleft (Real.rpow_nonneg hnt_pos.le p)
      calc val_mid = ((-t) ^ p * s ^ p) * val_mid := by rw [hsp, one_mul]
        _ = (-t) ^ p * (val_mid * s ^ p) := by ring
        _ ≤ (-t) ^ p * (|1 - s| ^ p + kap * (p * lam * s - (p - 2))) := hmul
        _ = (-t) ^ p * |1 - s| ^ p + kap * ((-t) ^ p * (p * lam * s - (p - 2))) := by ring
  exact ⟨c, hc_pos, hc_lt, hmaj⟩

private lemma choiBellmanConstant_lt_half_of_two_lt {p : ℝ} (hp : 2 < p) :
    choiBellmanConstant p < p / 2 := by
  obtain ⟨c, hc_pos, hc_lt, hmaj⟩ := exists_isChoiBiconcaveMajorant_lt_half hp
  exact (choiBellmanConstant_le_of_isChoiBiconcaveMajorant hp.le hc_pos.le hmaj).trans_lt hc_lt

/-- Strict Burkholder midpoint improvement: for every `r > 1` with `r ≠ 2`,
`choiBellmanConstant r < max r (r / (r - 1)) / 2`. -/
theorem choiBellmanConstant_lt_half_max {r : ℝ} (hr : 1 < r) (hr2 : r ≠ 2) :
    choiBellmanConstant r < max r (r / (r - 1)) / 2 := by
  have hr1 : 0 < r - 1 := sub_pos.2 hr
  rcases lt_or_gt_of_ne hr2 with hlt | hgt
  · have hconj_gt : 2 < r / (r - 1) := by rw [lt_div_iff₀ hr1]; linarith
    have hmax : max r (r / (r - 1)) = r / (r - 1) := max_eq_right (by linarith)
    rw [hmax, ← choiBellmanConstant_conj hr]
    exact choiBellmanConstant_lt_half_of_two_lt hconj_gt
  · rw [max_conj_eq_self hgt.le]
    exact choiBellmanConstant_lt_half_of_two_lt hgt

/-- Non-strict Burkholder midpoint bound for all `r > 1`:
`choiBellmanConstant r ≤ max r (r / (r - 1)) / 2`. -/
theorem choiBellmanConstant_le_half_max {r : ℝ} (hr : 1 < r) :
    choiBellmanConstant r ≤ max r (r / (r - 1)) / 2 := by
  by_cases hr2 : r = 2
  · subst hr2; rw [choiBellmanConstant_two]; norm_num
  · exact (choiBellmanConstant_lt_half_max hr hr2).le

/-- For every `r > 1`, `1 ≤ choiBellmanConstant r`. -/
theorem one_le_choiBellmanConstant {r : ℝ} (hr : 1 < r) : 1 ≤ choiBellmanConstant r := by
  set p := max r (r / (r - 1))
  have hp2 : 2 ≤ p := two_le_max_conj hr
  have hne : { c : ℝ | 0 ≤ c ∧ IsChoiBiconcaveMajorant p c }.Nonempty := by
    by_cases hp : p = 2
    · exact ⟨1, zero_le_one, hp ▸ isChoiBiconcaveMajorant_two_one⟩
    · obtain ⟨c, hc_pos, _, hmaj⟩ :=
        exists_isChoiBiconcaveMajorant_lt_half (lt_of_le_of_ne hp2 (Ne.symm hp))
      exact ⟨c, hc_pos.le, hmaj⟩
  simp only [choiBellmanConstant, hr, ↓reduceIte]
  exact le_csInf hne fun c hc ↦ one_le_of_isChoiBiconcaveMajorant (by linarith) hc.1 hc.2

/-- Lower bound `a ≤ choiBellmanConstant p` for `p > 2` from a uniform lower bound over all
nonnegative Burkholder–Choi biconcave majorant constants at exponent `p`. -/
theorem le_choiBellmanConstant_of_forall_le {p a : ℝ} (hp : 2 < p)
    (h : ∀ c : ℝ, 0 ≤ c → IsChoiBiconcaveMajorant p c → a ≤ c) :
    a ≤ choiBellmanConstant p := by
  have hp1 : 1 < p := by linarith
  have hne : { c : ℝ | 0 ≤ c ∧ IsChoiBiconcaveMajorant p c }.Nonempty := by
    obtain ⟨c, hc_pos, _, hmaj⟩ := exists_isChoiBiconcaveMajorant_lt_half hp
    exact ⟨c, hc_pos.le, hmaj⟩
  simp only [choiBellmanConstant, hp1, ↓reduceIte, max_conj_eq_self hp.le]
  exact le_csInf hne fun c hc ↦ h c hc.1 hc.2

end ScaledBurkholder

end PaperLib.Analysis.Normed.MonotoneBasisSuppression
