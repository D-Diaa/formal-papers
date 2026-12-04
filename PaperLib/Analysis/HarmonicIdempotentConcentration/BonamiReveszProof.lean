module

public import PaperLib.Analysis.HarmonicIdempotentConcentration.DirichletPeaking
public import PaperLib.Analysis.HarmonicIdempotentConcentration.TriadicPeaking

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Complete Proof of the Bonami–Révész Peaking Gap-Idempotent Theorem

This module completes the proof of `AddCircle.bonamiRevesz_peaking_idempotent` across all four
exponent–center regimes by combining the triadic amplification engine
(`PaperLib.Analysis.HarmonicIdempotentConcentration.TriadicPeaking`) with explicit low-degree
building blocks and the Dirichlet-kernel construction for non-even exponents $p > 2$
(`PaperLib.Analysis.HarmonicIdempotentConcentration.DirichletPeaking`):

- **Cases I and III** ($\alpha = 1/2$, $0 < p < 2$; and $\alpha = 0$, $p > 2$): the three-term
  block $S_3 = \{(0, 0, 0), (0, 1, 0), (1, 2, 0)\}$ satisfies
  $\mathrm{avgRpow3}(S_3, p, x) = \Phi_3(p, |\cos(\pi x)|)$, which is strictly increasing in
  $|\cos(\pi x)|$ for $p > 2$ (by strict convexity of $t \mapsto t^{p/2}$) and strictly decreasing
  for $0 < p < 2$ (by strict concavity of $t \mapsto t^{p/2}$).
- **Case II** ($\alpha = 0$, $0 < p < 2$): bootstrapped directly from Case I by multiplying a
  large-gap Case I idempotent $T_{H_0}(y)$ peaking at $y = 1/2$ by $1 + e^{2\pi i (x + 2 y)}$,
  whose `avgRpow3` uniformly approximates $|\cos(\pi x)|^p$.
- **Case IV** ($\alpha = 1/2$, $p > 2$, $p \notin 2\mathbb{N}_{>0}$): imported directly from
  `AddCircle.bonamiRevesz_peaking_half_of_two_lt`.

## Main declarations

- `AddCircle.bonamiRevesz_peaking_zero`: gap-idempotent $L^p$ peaking at $\alpha = 0$ for every
  $p > 0$ with $p \neq 2$.
- `AddCircle.bonamiRevesz_peaking_half`: gap-idempotent $L^p$ peaking at $\alpha = 1/2$ for every
  $p > 0$ with $p \neq 2 m$ ($m \ge 1$).
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace AddCircle

section BonamiReveszProof

/-! ### Part 1: Elementary Power Hölder / Lipschitz Bounds -/

private lemma abs_rpow_sub_rpow_le_of_le_one {p a b : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : |a ^ p - b ^ p| ≤ |a - b| ^ p := by
  have aux : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ^ p - x ^ p ≤ (y - x) ^ p := by
    intro x y hx hxy
    rcases eq_or_lt_of_le (le_trans hx hxy) with hy0 | hy_pos
    · have hx0 : x = 0 := le_antisymm (hxy.trans hy0.symm.le) hx
      simp [hx0, ← hy0, Real.zero_rpow hp0.ne']
    · have hd : 0 ≤ y - x := sub_nonneg.mpr hxy
      have h1 : x / y ≤ (x / y) ^ p := by
        rcases eq_or_lt_of_le (div_nonneg hx hy_pos.le) with h0 | hpos
        · rw [← h0, Real.zero_rpow hp0.ne']
        · simpa using Real.rpow_le_rpow_of_exponent_ge hpos
            ((div_le_one hy_pos).mpr hxy) hp1
      have h2 : (y - x) / y ≤ ((y - x) / y) ^ p := by
        rcases eq_or_lt_of_le (div_nonneg hd hy_pos.le) with h0 | hpos
        · rw [← h0, Real.zero_rpow hp0.ne']
        · simpa using Real.rpow_le_rpow_of_exponent_ge hpos
            ((div_le_one hy_pos).mpr (by linarith)) hp1
      have hsum : (1 : ℝ) ≤ (x / y) ^ p + ((y - x) / y) ^ p := by
        have hadd : x / y + (y - x) / y = 1 := by field_simp [hy_pos.ne']; ring
        linarith
      rw [Real.div_rpow hx hy_pos.le, Real.div_rpow hd hy_pos.le, ← add_div,
        le_div_iff₀ (Real.rpow_pos_of_pos hy_pos p), one_mul] at hsum
      linarith
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ha hab hp0.le)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact aux a b ha hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb hba hp0.le)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact aux b a hb hba

private lemma abs_rpow_sub_rpow_le_of_one_lt {p M a b : ℝ} (hp1 : 1 < p)
    (ha0 : 0 ≤ a) (haM : a ≤ M) (hb0 : 0 ≤ b) (hbM : b ≤ M) :
    |a ^ p - b ^ p| ≤ p * M ^ (p - 1) * |a - b| := by
  have hp0 : 0 < p := by linarith
  have aux : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ M → y ^ p - x ^ p ≤ p * M ^ (p - 1) * (y - x) := by
    intro x y hx hxy hyM
    have hc : Continuous (fun t : ℝ ↦ p * t ^ (p - 1)) :=
      continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))
    have hftc : ∫ t in x..y, p * t ^ (p - 1) = y ^ p - x ^ p := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ Real.hasDerivAt_rpow_const (Or.inr hp1.le)) (hc.intervalIntegrable x y)
    rw [← hftc]
    have hmono : ∫ t in x..y, p * t ^ (p - 1) ≤ ∫ _t in x..y, p * M ^ (p - 1) :=
      intervalIntegral.integral_mono_on hxy (hc.intervalIntegrable x y)
        (continuous_const.intervalIntegrable x y) fun t ht ↦
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (le_trans hx ht.1) (le_trans ht.2 hyM) (by linarith)) hp0.le
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ha0 hab hp0.le)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact aux a b ha0 hab hbM
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb0 hba hp0.le)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact aux b a hb0 hba haM

private lemma exists_rpow_holder_const {p M : ℝ} (hp0 : 0 < p) (hM : 0 < M) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧
      ∀ a b : ℝ, 0 ≤ a → a ≤ M → 0 ≤ b → b ≤ M → |a ^ p - b ^ p| ≤ C * |a - b| ^ β := by
  by_cases hp1 : p ≤ 1
  · exact ⟨1, p, zero_lt_one, hp0, fun a b ha _ hb _ ↦ by
      rw [one_mul]; exact abs_rpow_sub_rpow_le_of_le_one hp0 hp1 ha hb⟩
  · push Not at hp1
    exact ⟨p * M ^ (p - 1), 1, by positivity, zero_lt_one, fun a b ha0 haM hb0 hbM ↦ by
      rw [Real.rpow_one]
      exact abs_rpow_sub_rpow_le_of_one_lt hp1 ha0 haM hb0 hbM⟩

/-! ### Part 2: Three-Term Block $S_3$ (Cases I and III) -/

private def threeTermBlock : Finset (ℕ × ℕ × ℕ) :=
  {(0, 0, 0), (0, 1, 0), (1, 2, 0)}

private lemma threeTermBlock_nonempty : threeTermBlock.Nonempty :=
  ⟨(0, 0, 0), by simp [threeTermBlock]⟩

private lemma threeTermBlock_injOn_snd :
    Set.InjOn Prod.snd (threeTermBlock : Set (ℕ × ℕ × ℕ)) := by
  intro a ha b hb heq
  simp only [threeTermBlock, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    simp only [Prod.mk.injEq] at heq <;> first | rfl | omega

private lemma trigPoly3_threeTermBlock (x y w : ℝ) :
    trigPoly3 threeTermBlock x y w =
      1 + fourier (1 : ℤ) (y : UnitAddCircle) +
        fourier (1 : ℤ) (x : UnitAddCircle) * fourier (2 : ℤ) (y : UnitAddCircle) := by
  rw [trigPoly3_apply, threeTermBlock]
  have h1 : ((0, 0, 0) : ℕ × ℕ × ℕ) ∉ ({(0, 1, 0), (1, 2, 0)} : Finset (ℕ × ℕ × ℕ)) := by decide
  have h2 : ((0, 1, 0) : ℕ × ℕ × ℕ) ∉ ({(1, 2, 0)} : Finset (ℕ × ℕ × ℕ)) := by decide
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, fourier_zero, mul_one, one_mul]
  ring

private lemma norm_sq_trigPoly3_threeTermBlock (x y w : ℝ) :
    ‖trigPoly3 threeTermBlock x y w‖ ^ 2 =
      (1 + 4 * Real.cos (2 * Real.pi * (y + x / 2)) ^ 2) +
        4 * Real.cos (2 * Real.pi * (y + x / 2)) * Real.cos (Real.pi * x) := by
  let θ : ℝ := 2 * Real.pi * (y + x / 2)
  let φ : ℝ := Real.pi * x
  let phase : ℂ := Complex.exp (-(θ : ℂ) * Complex.I)
  have hphase_norm : ‖phase‖ = 1 := by
    dsimp only [phase]
    rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have hmul : phase * trigPoly3 threeTermBlock x y w =
      ((2 * Real.cos θ + Real.cos φ : ℝ) : ℂ) + ((-Real.sin φ : ℝ) : ℂ) * Complex.I := by
    rw [trigPoly3_threeTermBlock, mul_add, mul_add, mul_one, fourier_coe_apply, fourier_coe_apply,
      fourier_coe_apply]
    dsimp only [phase]
    have h1 : Complex.exp (-(θ : ℂ) * Complex.I) *
        Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (y : ℂ) / (1 : ℝ)) =
        Complex.exp (-(φ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1
      dsimp only [θ, φ]; push_cast; ring
    have h2 : Complex.exp (-(θ : ℂ) * Complex.I) *
        (Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (x : ℂ) / (1 : ℝ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) * (y : ℂ) / (1 : ℝ))) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
      dsimp only [θ]; push_cast; ring
    rw [h1, h2]
    have hcos_θ : Complex.exp (-(θ : ℂ) * Complex.I) + Complex.exp ((θ : ℂ) * Complex.I) =
        ((2 * Real.cos θ : ℝ) : ℂ) := by
      rw [add_comm]; exact exp_mul_I_add_exp_neg_mul_I θ
    have hexp_φ : Complex.exp (-(φ : ℂ) * Complex.I) =
        ((Real.cos φ : ℝ) : ℂ) + ((-Real.sin φ : ℝ) : ℂ) * Complex.I := by
      rw [← Complex.ofReal_neg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
    calc Complex.exp (-(θ : ℂ) * Complex.I) + Complex.exp (-(φ : ℂ) * Complex.I) +
          Complex.exp ((θ : ℂ) * Complex.I)
      _ = (Complex.exp (-(θ : ℂ) * Complex.I) + Complex.exp ((θ : ℂ) * Complex.I)) +
            Complex.exp (-(φ : ℂ) * Complex.I) := by ring
      _ = ((2 * Real.cos θ : ℝ) : ℂ) +
            (((Real.cos φ : ℝ) : ℂ) + ((-Real.sin φ : ℝ) : ℂ) * Complex.I) := by
          rw [hcos_θ, hexp_φ]
      _ = _ := by push_cast; ring
  have hnorm_sq : ‖phase * trigPoly3 threeTermBlock x y w‖ ^ 2 =
      (2 * Real.cos θ + Real.cos φ) ^ 2 + (-Real.sin φ) ^ 2 := by
    rw [hmul, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, add_zero]
    ring
  rw [norm_mul, hphase_norm, one_mul] at hnorm_sq
  rw [hnorm_sq]
  have hcs := Real.cos_sq_add_sin_sq φ
  dsimp only [θ, φ] at hcs ⊢
  nlinarith

private noncomputable def phiThree (p c : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..(1 / 2),
    (((1 + 4 * Real.cos (2 * Real.pi * u) ^ 2) + 4 * Real.cos (2 * Real.pi * u) * c) ^ (p / 2) +
     ((1 + 4 * Real.cos (2 * Real.pi * u) ^ 2) - 4 * Real.cos (2 * Real.pi * u) * c) ^ (p / 2))

private lemma phiThree_neg (p c : ℝ) : phiThree p (-c) = phiThree p c := by
  unfold phiThree
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [mul_neg, ← sub_eq_add_neg, sub_neg_eq_add, add_comm]

private lemma phiThree_abs (p c : ℝ) : phiThree p |c| = phiThree p c := by
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc]
  · rw [abs_of_nonpos hc, phiThree_neg]

private lemma continuous_phiThree_integrand {p : ℝ} (hp : 0 < p) (c : ℝ) :
    Continuous (fun u : ℝ ↦
      ((1 + 4 * Real.cos (2 * Real.pi * u) ^ 2) + 4 * Real.cos (2 * Real.pi * u) * c) ^ (p / 2) +
      ((1 + 4 * Real.cos (2 * Real.pi * u) ^ 2) - 4 * Real.cos (2 * Real.pi * u) * c) ^ (p / 2)) :=
  (((continuous_const.add (continuous_const.mul ((Real.continuous_cos.comp
    (continuous_const.mul continuous_id)).pow 2))).add
    ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
      continuous_const)).rpow_const fun _ ↦ Or.inr (by linarith)).add
  (((continuous_const.add (continuous_const.mul ((Real.continuous_cos.comp
    (continuous_const.mul continuous_id)).pow 2))).sub
    ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
      continuous_const)).rpow_const fun _ ↦ Or.inr (by linarith))

private lemma phiThree_pos {p c : ℝ} (hp : 0 < p) (hc : |c| ≤ 1) : 0 < phiThree p c := by
  unfold phiThree
  have hterm_nn : ∀ u : ℝ,
      0 ≤ (1 + 4 * Real.cos (2 * Real.pi * u) ^ 2) + 4 * Real.cos (2 * Real.pi * u) * c ∧
      0 ≤ (1 + 4 * Real.cos (2 * Real.pi * u) ^ 2) - 4 * Real.cos (2 * Real.pi * u) * c := by
    intro u
    have hc2 : c ^ 2 ≤ 1 := by nlinarith [(abs_le.mp hc).1, (abs_le.mp hc).2]
    constructor <;> nlinarith [sq_nonneg (2 * Real.cos (2 * Real.pi * u) + c),
      sq_nonneg (2 * Real.cos (2 * Real.pi * u) - c)]
  refine intervalIntegral.integral_pos (by norm_num)
    (continuous_phiThree_integrand hp c).continuousOn
    (fun u _ ↦ add_nonneg (Real.rpow_nonneg (hterm_nn u).1 _) (Real.rpow_nonneg (hterm_nn u).2 _))
    ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
  simp only [mul_zero, Real.cos_zero, one_pow, mul_one]
  have h1 : 0 < (1 + 4 + 4 * c) ^ (p / 2) := Real.rpow_pos_of_pos (by linarith [(abs_le.mp hc).1]) _
  have h2 : 0 ≤ (1 + 4 - 4 * c) ^ (p / 2) := Real.rpow_nonneg (by linarith [(abs_le.mp hc).2]) _
  linarith

private lemma avgRpow3_threeTermBlock_eq {p : ℝ} (hp : 0 < p) (x : ℝ) :
    avgRpow3 threeTermBlock p x = phiThree p (Real.cos (Real.pi * x)) := by
  rw [avgRpow3_apply]
  let g : ℝ → ℝ := fun u ↦
    ((1 + 4 * Real.cos (2 * Real.pi * u) ^ 2) +
      4 * Real.cos (2 * Real.pi * u) * Real.cos (Real.pi * x)) ^ (p / 2)
  have hpt : ∀ y w : ℝ, ‖trigPoly3 threeTermBlock x y w‖ ^ p = g (y + x / 2) := fun y w ↦ by
    dsimp only [g]
    rw [← norm_sq_trigPoly3_threeTermBlock x y w,
      ← Real.rpow_natCast ‖trigPoly3 threeTermBlock x y w‖ 2,
      ← Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  have hinner : ∀ y : ℝ, (∫ w in (0 : ℝ)..1, ‖trigPoly3 threeTermBlock x y w‖ ^ p) =
      g (y + x / 2) := fun y ↦ by
    simp_rw [hpt y, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
  simp_rw [hinner]
  have hg_per : Function.Periodic g 1 := fun u ↦ by
    dsimp only [g]
    rw [show 2 * Real.pi * (u + 1) = 2 * Real.pi * u + 2 * Real.pi by ring, Real.cos_add_two_pi]
  have hshift : ∫ y in (0 : ℝ)..1, g (y + x / 2) = ∫ u in (0 : ℝ)..1, g u := by
    have hcomp := intervalIntegral.integral_comp_add_right (f := g) (x / 2) (a := (0 : ℝ)) (b := 1)
    rw [zero_add] at hcomp
    have hper := hg_per.intervalIntegral_add_eq (x / 2) 0
    rw [zero_add, add_comm (x / 2) 1] at hper
    rw [hcomp, hper]
  rw [hshift]
  have hg_cont : Continuous g :=
    (((continuous_const.add (continuous_const.mul ((Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).pow 2))).add
      ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
        continuous_const)).rpow_const fun _ ↦ Or.inr (by linarith))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable 0 (1 / 2))
    (hg_cont.intervalIntegrable (1 / 2) 1)]
  have hsecond : ∫ u in (1 / 2 : ℝ)..1, g u =
      ∫ u in (0 : ℝ)..(1 / 2),
        ((1 + 4 * Real.cos (2 * Real.pi * u) ^ 2) -
          4 * Real.cos (2 * Real.pi * u) * Real.cos (Real.pi * x)) ^ (p / 2) := by
    have hcomp := intervalIntegral.integral_comp_add_right (f := g) (1 / 2 : ℝ)
      (a := (0 : ℝ)) (b := 1 / 2)
    have h1 : (0 : ℝ) + 1 / 2 = 1 / 2 := zero_add _
    have h2 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    rw [h1, h2] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp only [g]
    rw [show 2 * Real.pi * (u + 1 / 2) = 2 * Real.pi * u + Real.pi by ring, Real.cos_add_pi]
    ring_nf
  rw [hsecond]
  have hg2_cont : Continuous (fun u : ℝ ↦
      ((1 + 4 * Real.cos (2 * Real.pi * u) ^ 2) -
        4 * Real.cos (2 * Real.pi * u) * Real.cos (Real.pi * x)) ^ (p / 2)) :=
    (((continuous_const.add (continuous_const.mul ((Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).pow 2))).sub
      ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
        continuous_const)).rpow_const fun _ ↦ Or.inr (by linarith))
  rw [← intervalIntegral.integral_add (hg_cont.intervalIntegrable 0 (1 / 2))
    (hg2_cont.intervalIntegrable 0 (1 / 2))]
  rfl

private lemma phiThree_strictMono_of_two_lt {p : ℝ} (hp : 2 < p) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) : phiThree p s < phiThree p t := by
  have ht_pos : 0 < t := lt_of_le_of_lt hs hst
  let lam : ℝ := (t + s) / (2 * t)
  have hlam0 : 0 < lam := div_pos (by linarith) (by linarith)
  have hlam1 : 0 < 1 - lam := by
    have : 1 - lam = (t - s) / (2 * t) := by dsimp only [lam]; field_simp [ht_pos.ne']; ring
    rw [this]; positivity
  have hconv := strictConvexOn_rpow (show 1 < p / 2 by linarith)
  have hpt : ∀ u : ℝ,
      let A : ℝ := 1 + 4 * Real.cos (2 * Real.pi * u) ^ 2
      let B : ℝ := 4 * Real.cos (2 * Real.pi * u)
      (A + B * s) ^ (p / 2) + (A - B * s) ^ (p / 2) ≤
        (A + B * t) ^ (p / 2) + (A - B * t) ^ (p / 2) ∧
      (B ≠ 0 → (A + B * s) ^ (p / 2) + (A - B * s) ^ (p / 2) <
        (A + B * t) ^ (p / 2) + (A - B * t) ^ (p / 2)) := by
    intro u A B
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have hnn1 : 0 ≤ A + B * t := by
      dsimp only [A, B]; nlinarith [sq_nonneg (2 * Real.cos (2 * Real.pi * u) + t)]
    have hnn2 : 0 ≤ A - B * t := by
      dsimp only [A, B]; nlinarith [sq_nonneg (2 * Real.cos (2 * Real.pi * u) - t)]
    by_cases hB : B = 0
    · simp [hB]
    · have hne : A + B * t ≠ A - B * t := fun heq ↦ hB (by nlinarith)
      have hcomb1 : lam • (A + B * t) + (1 - lam) • (A - B * t) = A + B * s := by
        simp only [smul_eq_mul]; dsimp only [lam]; field_simp [ht_pos.ne']; ring
      have hcomb2 : (1 - lam) • (A + B * t) + lam • (A - B * t) = A - B * s := by
        simp only [smul_eq_mul]; dsimp only [lam]; field_simp [ht_pos.ne']; ring
      have h1 := hconv.2 hnn1 hnn2 hne hlam0 hlam1 (add_sub_cancel lam 1)
      have h2 := hconv.2 hnn1 hnn2 hne hlam1 hlam0 (sub_add_cancel 1 lam)
      rw [hcomb1] at h1
      rw [hcomb2] at h2
      simp only [smul_eq_mul] at h1 h2
      have hstrict : (A + B * s) ^ (p / 2) + (A - B * s) ^ (p / 2) <
          (A + B * t) ^ (p / 2) + (A - B * t) ^ (p / 2) := by linarith
      exact ⟨hstrict.le, fun _ ↦ hstrict⟩
  have hp0 : 0 < p := by linarith
  unfold phiThree
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num)
    (continuous_phiThree_integrand hp0 s).continuousOn
    (continuous_phiThree_integrand hp0 t).continuousOn (fun u _ ↦ (hpt u).1)
    ⟨0, ⟨le_rfl, by norm_num⟩, (hpt 0).2 (by simp)⟩

private lemma phiThree_strictAnti_of_lt_two {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) : phiThree p t < phiThree p s := by
  have ht_pos : 0 < t := lt_of_le_of_lt hs hst
  let lam : ℝ := (t + s) / (2 * t)
  have hlam0 : 0 < lam := div_pos (by linarith) (by linarith)
  have hlam1 : 0 < 1 - lam := by
    have : 1 - lam = (t - s) / (2 * t) := by dsimp only [lam]; field_simp [ht_pos.ne']; ring
    rw [this]; positivity
  have hconc := Real.strictConcaveOn_rpow (show 0 < p / 2 by linarith) (show p / 2 < 1 by linarith)
  have hpt : ∀ u : ℝ,
      let A : ℝ := 1 + 4 * Real.cos (2 * Real.pi * u) ^ 2
      let B : ℝ := 4 * Real.cos (2 * Real.pi * u)
      (A + B * t) ^ (p / 2) + (A - B * t) ^ (p / 2) ≤
        (A + B * s) ^ (p / 2) + (A - B * s) ^ (p / 2) ∧
      (B ≠ 0 → (A + B * t) ^ (p / 2) + (A - B * t) ^ (p / 2) <
        (A + B * s) ^ (p / 2) + (A - B * s) ^ (p / 2)) := by
    intro u A B
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have hnn1 : 0 ≤ A + B * t := by
      dsimp only [A, B]; nlinarith [sq_nonneg (2 * Real.cos (2 * Real.pi * u) + t)]
    have hnn2 : 0 ≤ A - B * t := by
      dsimp only [A, B]; nlinarith [sq_nonneg (2 * Real.cos (2 * Real.pi * u) - t)]
    by_cases hB : B = 0
    · simp [hB]
    · have hne : A + B * t ≠ A - B * t := fun heq ↦ hB (by nlinarith)
      have hcomb1 : lam • (A + B * t) + (1 - lam) • (A - B * t) = A + B * s := by
        simp only [smul_eq_mul]; dsimp only [lam]; field_simp [ht_pos.ne']; ring
      have hcomb2 : (1 - lam) • (A + B * t) + lam • (A - B * t) = A - B * s := by
        simp only [smul_eq_mul]; dsimp only [lam]; field_simp [ht_pos.ne']; ring
      have h1 := hconc.2 hnn1 hnn2 hne hlam0 hlam1 (add_sub_cancel lam 1)
      have h2 := hconc.2 hnn1 hnn2 hne hlam1 hlam0 (sub_add_cancel 1 lam)
      rw [hcomb1] at h1
      rw [hcomb2] at h2
      simp only [smul_eq_mul] at h1 h2
      have hstrict : (A + B * t) ^ (p / 2) + (A - B * t) ^ (p / 2) <
          (A + B * s) ^ (p / 2) + (A - B * s) ^ (p / 2) := by linarith
      exact ⟨hstrict.le, fun _ ↦ hstrict⟩
  unfold phiThree
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num)
    (continuous_phiThree_integrand hp0 t).continuousOn
    (continuous_phiThree_integrand hp0 s).continuousOn (fun u _ ↦ (hpt u).1)
    ⟨0, ⟨le_rfl, by norm_num⟩, (hpt 0).2 (by simp)⟩

private lemma norm_fourier_one_sub_le (x₁ x₂ : ℝ) :
    ‖fourier (1 : ℤ) (x₁ : UnitAddCircle) - fourier (1 : ℤ) (x₂ : UnitAddCircle)‖ ≤
      2 * Real.pi * |x₁ - x₂| := by
  rw [fourier_coe_apply, fourier_coe_apply]
  have h1 : 2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (x₁ : ℂ) / (1 : ℝ) =
      ((2 * Real.pi * x₁ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h2 : 2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (x₂ : ℂ) / (1 : ℝ) =
      ((2 * Real.pi * x₂ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, h2]
  have hfactor : Complex.exp (((2 * Real.pi * x₁ : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((2 * Real.pi * x₂ : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((Real.pi * (x₁ + x₂) : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((Real.pi * (x₁ - x₂) : ℝ) : ℂ) * Complex.I) -
          Complex.exp (-((Real.pi * (x₁ - x₂) : ℝ) : ℂ) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 2 <;> (push_cast; ring)
  have hsin : Complex.exp (((Real.pi * (x₁ - x₂) : ℝ) : ℂ) * Complex.I) -
      Complex.exp (-((Real.pi * (x₁ - x₂) : ℝ) : ℂ) * Complex.I) =
      ((2 * Real.sin (Real.pi * (x₁ - x₂)) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · rw [Complex.sub_re, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg, sub_self, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    · rw [Complex.sub_im, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_im,
        Complex.exp_ofReal_mul_I_im, Real.sin_neg, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
  rw [hfactor, hsin, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_I,
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc 2 * |Real.sin (Real.pi * (x₁ - x₂))|
    _ ≤ 2 * |Real.pi * (x₁ - x₂)| :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs) (by norm_num)
    _ = 2 * Real.pi * |x₁ - x₂| := by rw [abs_mul, abs_of_pos Real.pi_pos]; ring

private lemma exists_avgRpow3_threeTermBlock_holder {p : ℝ} (hp : 0 < p) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧
      ∀ x₁ x₂ : ℝ, |avgRpow3 threeTermBlock p x₁ - avgRpow3 threeTermBlock p x₂| ≤
        C * |x₁ - x₂| ^ β := by
  obtain ⟨C₀, β, hC₀, hβ, hpow⟩ := exists_rpow_holder_const hp (by norm_num : (0 : ℝ) < 3)
  refine ⟨C₀ * (2 * Real.pi) ^ β, β, by positivity, hβ, fun x₁ x₂ ↦ ?_⟩
  have hnorm_le3 : ∀ x y w : ℝ, ‖trigPoly3 threeTermBlock x y w‖ ≤ 3 := fun x y w ↦ by
    rw [trigPoly3_threeTermBlock]
    have hnf : ∀ (k : ℤ) (z : ℝ), ‖fourier k (z : UnitAddCircle)‖ = 1 := fun k z ↦ by
      rw [fourier_coe_apply]
      have harg : 2 * Real.pi * Complex.I * (k : ℂ) * (z : ℂ) / (1 : ℝ) =
          ((2 * Real.pi * (k : ℝ) * z : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    calc ‖(1 : ℂ) + fourier (1 : ℤ) (y : UnitAddCircle) +
            fourier (1 : ℤ) (x : UnitAddCircle) * fourier (2 : ℤ) (y : UnitAddCircle)‖
      _ ≤ ‖(1 : ℂ) + fourier (1 : ℤ) (y : UnitAddCircle)‖ +
            ‖fourier (1 : ℤ) (x : UnitAddCircle) * fourier (2 : ℤ) (y : UnitAddCircle)‖ :=
          norm_add_le _ _
      _ ≤ ‖(1 : ℂ)‖ + ‖fourier (1 : ℤ) (y : UnitAddCircle)‖ +
            ‖fourier (1 : ℤ) (x : UnitAddCircle)‖ * ‖fourier (2 : ℤ) (y : UnitAddCircle)‖ := by
          gcongr
          · exact norm_add_le _ _
          · exact (norm_mul _ _).le
      _ = 3 := by rw [norm_one, hnf, hnf, hnf]; norm_num
  have hpt : ∀ y w : ℝ,
      |‖trigPoly3 threeTermBlock x₁ y w‖ ^ p - ‖trigPoly3 threeTermBlock x₂ y w‖ ^ p| ≤
        C₀ * (2 * Real.pi) ^ β * |x₁ - x₂| ^ β := fun y w ↦ by
    have hdiff : ‖trigPoly3 threeTermBlock x₁ y w - trigPoly3 threeTermBlock x₂ y w‖ ≤
        2 * Real.pi * |x₁ - x₂| := by
      have heq : trigPoly3 threeTermBlock x₁ y w - trigPoly3 threeTermBlock x₂ y w =
          (fourier (1 : ℤ) (x₁ : UnitAddCircle) - fourier (1 : ℤ) (x₂ : UnitAddCircle)) *
            fourier (2 : ℤ) (y : UnitAddCircle) := by
        rw [trigPoly3_threeTermBlock, trigPoly3_threeTermBlock]; ring
      rw [heq, norm_mul]
      have hf2 : ‖fourier (2 : ℤ) (y : UnitAddCircle)‖ = 1 := by
        rw [fourier_coe_apply]
        have harg : 2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) * (y : ℂ) / (1 : ℝ) =
            ((2 * Real.pi * (2 : ℝ) * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      rw [hf2, mul_one]
      exact norm_fourier_one_sub_le x₁ x₂
    have hndiff : |‖trigPoly3 threeTermBlock x₁ y w‖ - ‖trigPoly3 threeTermBlock x₂ y w‖| ≤
        2 * Real.pi * |x₁ - x₂| :=
      le_trans (abs_norm_sub_norm_le _ _) hdiff
    calc |‖trigPoly3 threeTermBlock x₁ y w‖ ^ p - ‖trigPoly3 threeTermBlock x₂ y w‖ ^ p|
      _ ≤ C₀ * |‖trigPoly3 threeTermBlock x₁ y w‖ - ‖trigPoly3 threeTermBlock x₂ y w‖| ^ β :=
          hpow _ _ (norm_nonneg _) (hnorm_le3 x₁ y w) (norm_nonneg _) (hnorm_le3 x₂ y w)
      _ ≤ C₀ * (2 * Real.pi * |x₁ - x₂|) ^ β :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hndiff hβ.le) hC₀.le
      _ = C₀ * (2 * Real.pi) ^ β * |x₁ - x₂| ^ β := by
          rw [Real.mul_rpow (by positivity) (abs_nonneg _), mul_assoc]
  rw [avgRpow3_apply, avgRpow3_apply]
  have hc_w : ∀ x y : ℝ, Continuous (fun w ↦ ‖trigPoly3 threeTermBlock x y w‖ ^ p) := fun x y ↦
    (((continuous_trigPoly3 threeTermBlock).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))).norm).rpow_const
      fun _ ↦ Or.inr hp.le
  have hc_y : ∀ x : ℝ,
      Continuous (fun y ↦ ∫ w in (0 : ℝ)..1, ‖trigPoly3 threeTermBlock x y w‖ ^ p) :=
    fun x ↦ intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((((continuous_trigPoly3 threeTermBlock).comp
        (continuous_const.prodMk continuous_id)).norm).rpow_const fun _ ↦ Or.inr hp.le) 0 1
  rw [← intervalIntegral.integral_sub ((hc_y x₁).intervalIntegrable 0 1)
    ((hc_y x₂).intervalIntegrable 0 1)]
  have hbnd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := C₀ * (2 * Real.pi) ^ β * |x₁ - x₂| ^ β)
    (f := fun y ↦ (∫ w in (0 : ℝ)..1, ‖trigPoly3 threeTermBlock x₁ y w‖ ^ p) -
      ∫ w in (0 : ℝ)..1, ‖trigPoly3 threeTermBlock x₂ y w‖ ^ p) fun y _ ↦ by
      rw [Real.norm_eq_abs, ← intervalIntegral.integral_sub ((hc_w x₁ y).intervalIntegrable 0 1)
        ((hc_w x₂ y).intervalIntegrable 0 1)]
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := C₀ * (2 * Real.pi) ^ β * |x₁ - x₂| ^ β)
        (f := fun w ↦ ‖trigPoly3 threeTermBlock x₁ y w‖ ^ p - ‖trigPoly3 threeTermBlock x₂ y w‖ ^ p)
        fun w _ ↦ by rw [Real.norm_eq_abs]; exact hpt y w
      simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hi
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hbnd

/-- **Case III peaking** ($\alpha = 0$, $p > 2$): full gap-idempotent $L^p$ peaking at $0$. -/
private theorem bonamiRevesz_peaking_zero_of_two_lt {p : ℝ} (hp : 2 < p) :
    0 < p ∧
      ∀ ⦃ε : ℝ⦄, 0 < ε →
        ∃ δ₀ > 0, ∃ η > 0,
          ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ₀ →
            ∀ (N : ℕ) ⦃E : Set ℝ⦄, MeasurableSet E →
              ENNReal.ofReal (2 * (1 - η) * δ) <
                volume (E ∩ Set.Icc ((0 : ℝ) - δ) ((0 : ℝ) + δ)) →
              ∃ H : Finset ℕ, H.Nonempty ∧ HasFreqGapsGt N H ∧
                (1 - ε) * (∫ x in (0 : ℝ)..1, ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p) <
                  ∫ x in E ∩ Set.Icc ((0 : ℝ) - δ) ((0 : ℝ) + δ),
                    ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p := by
  have hp0 : 0 < p := by linarith
  let A : ℝ := phiThree p 1
  have hA_pos : 0 < A := phiThree_pos hp0 (by norm_num)
  let ψ₀ : ℝ → ℝ := fun x ↦ A⁻¹ * avgRpow3 threeTermBlock p x
  have hψ_cont : Continuous ψ₀ := continuous_const.mul (continuous_avgRpow3 threeTermBlock hp0.le)
  have hψ_per : Function.Periodic ψ₀ 1 := fun x ↦ by
    dsimp only [ψ₀]; rw [avgRpow3_add_one]
  have hψ0 : ∀ x, 0 ≤ ψ₀ x := fun x ↦ mul_nonneg (inv_nonneg.mpr hA_pos.le) (avgRpow3_nonneg _ _ _)
  have hψ1 : ∀ x, ψ₀ x ≤ 1 := fun x ↦ by
    dsimp only [ψ₀]
    rw [avgRpow3_threeTermBlock_eq hp0, ← phiThree_abs]
    have hle : phiThree p |Real.cos (Real.pi * x)| ≤ phiThree p 1 := by
      rcases eq_or_lt_of_le (Real.abs_cos_le_one (Real.pi * x)) with heq | hlt
      · rw [heq]
      · exact (phiThree_strictMono_of_two_lt hp (abs_nonneg _) hlt le_rfl).le
    rw [← div_eq_inv_mul, div_le_one hA_pos]
    exact hle
  let θ : ℝ := A⁻¹ * phiThree p (Real.sqrt 3 / 2)
  have hsq3_lt : Real.sqrt 3 / 2 < 1 := by
    have h3 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hθ0 : 0 < θ := mul_pos (inv_pos.mpr hA_pos)
    (phiThree_pos hp0 (by rw [abs_of_nonneg (by positivity)]; exact hsq3_lt.le))
  have hθ1 : θ < 1 := by
    dsimp only [θ, A]
    rw [← div_eq_inv_mul, div_lt_one hA_pos]
    exact phiThree_strictMono_of_two_lt hp (by positivity) hsq3_lt le_rfl
  have hψ_off : ∀ t : ℝ, 1 / 6 ≤ |t| → |t| ≤ 1 / 2 → ψ₀ (0 + t) ≤ θ := fun t ht1 ht2 ↦ by
    dsimp only [ψ₀, θ]
    rw [zero_add, avgRpow3_threeTermBlock_eq hp0, ← phiThree_abs]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hA_pos.le)
    have hcos_le : |Real.cos (Real.pi * t)| ≤ Real.sqrt 3 / 2 := by
      have hnn : 0 ≤ Real.cos (Real.pi * |t|) :=
        Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, abs_nonneg t],
          by nlinarith [Real.pi_pos, ht2]⟩
      have heq : Real.cos (Real.pi * t) = Real.cos (Real.pi * |t|) := by
        rw [← Real.cos_abs (Real.pi * t), abs_mul, abs_of_pos Real.pi_pos]
      rw [heq, abs_of_nonneg hnn, ← Real.cos_pi_div_six]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [Real.pi_pos, ht2]) (by nlinarith [Real.pi_pos, ht1])
    rcases eq_or_lt_of_le hcos_le with heq | hlt
    · rw [heq]
    · exact (phiThree_strictMono_of_two_lt hp (abs_nonneg _) hlt hsq3_lt.le).le
  obtain ⟨C₀, β, hC₀, hβ, hhold⟩ := exists_avgRpow3_threeTermBlock_holder hp0
  have hψ_near : ∀ t : ℝ, |t| ≤ 1 / 2 → 1 - (A⁻¹ * C₀) * |t| ^ β ≤ ψ₀ (0 + t) := fun t _ ↦ by
    dsimp only [ψ₀]
    rw [zero_add]
    have h0 : avgRpow3 threeTermBlock p 0 = A := by
      rw [avgRpow3_threeTermBlock_eq hp0, mul_zero, Real.cos_zero]
    have hdiff := hhold t 0
    rw [sub_zero, h0] at hdiff
    have hge : A - C₀ * |t| ^ β ≤ avgRpow3 threeTermBlock p t := by linarith [(abs_le.mp hdiff).1]
    have hmul := mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr hA_pos.le)
    rw [mul_sub, inv_mul_cancel₀ hA_pos.ne', ← mul_assoc] at hmul
    exact hmul
  refine gapPeaking_of_uniform_approx_profile hp0 ⟨0, by norm_num⟩
    hψ_cont hψ_per hψ0 hψ1 hθ0 hθ1 hψ_off (by positivity) hβ hψ_near ?_
  intro κ hκ
  refine ⟨threeTermBlock, threeTermBlock_nonempty, threeTermBlock_injOn_snd, 1, le_rfl,
    A, hA_pos, fun x ↦ ?_⟩
  simp only [pow_one, ψ₀, sub_self, abs_zero]
  exact hκ

/-- **Case I peaking** ($\alpha = 1 / 2$, $0 < p < 2$): full gap-idempotent $L^p$ peaking at
$1 / 2$. -/
private theorem bonamiRevesz_peaking_half_of_lt_two {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) :
    0 < p ∧
      ∀ ⦃ε : ℝ⦄, 0 < ε →
        ∃ δ₀ > 0, ∃ η > 0,
          ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ₀ →
            ∀ (N : ℕ) ⦃E : Set ℝ⦄, MeasurableSet E →
              ENNReal.ofReal (2 * (1 - η) * δ) <
                volume (E ∩ Set.Icc ((1 / 2 : ℝ) - δ) ((1 / 2 : ℝ) + δ)) →
              ∃ H : Finset ℕ, H.Nonempty ∧ HasFreqGapsGt N H ∧
                (1 - ε) * (∫ x in (0 : ℝ)..1, ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p) <
                  ∫ x in E ∩ Set.Icc ((1 / 2 : ℝ) - δ) ((1 / 2 : ℝ) + δ),
                    ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p := by
  let A : ℝ := phiThree p 0
  have hA_pos : 0 < A := phiThree_pos hp0 (by norm_num)
  let ψ₀ : ℝ → ℝ := fun x ↦ A⁻¹ * avgRpow3 threeTermBlock p x
  have hψ_cont : Continuous ψ₀ := continuous_const.mul (continuous_avgRpow3 threeTermBlock hp0.le)
  have hψ_per : Function.Periodic ψ₀ 1 := fun x ↦ by
    dsimp only [ψ₀]; rw [avgRpow3_add_one]
  have hψ0 : ∀ x, 0 ≤ ψ₀ x := fun x ↦ mul_nonneg (inv_nonneg.mpr hA_pos.le) (avgRpow3_nonneg _ _ _)
  have hψ1 : ∀ x, ψ₀ x ≤ 1 := fun x ↦ by
    dsimp only [ψ₀]
    rw [avgRpow3_threeTermBlock_eq hp0, ← phiThree_abs]
    have hle : phiThree p |Real.cos (Real.pi * x)| ≤ phiThree p 0 := by
      rcases eq_or_lt_of_le (abs_nonneg (Real.cos (Real.pi * x))) with heq | hlt
      · rw [← heq]
      · exact (phiThree_strictAnti_of_lt_two hp0 hp2 le_rfl hlt (Real.abs_cos_le_one _)).le
    rw [← div_eq_inv_mul, div_le_one hA_pos]
    exact hle
  let θ : ℝ := A⁻¹ * phiThree p (1 / 2)
  have hθ0 : 0 < θ := mul_pos (inv_pos.mpr hA_pos) (phiThree_pos hp0 (by norm_num))
  have hθ1 : θ < 1 := by
    dsimp only [θ, A]
    rw [← div_eq_inv_mul, div_lt_one hA_pos]
    exact phiThree_strictAnti_of_lt_two hp0 hp2 le_rfl (by norm_num) (by norm_num)
  have hψ_off : ∀ t : ℝ, 1 / 6 ≤ |t| → |t| ≤ 1 / 2 → ψ₀ (1 / 2 + t) ≤ θ := fun t ht1 ht2 ↦ by
    dsimp only [ψ₀, θ]
    rw [avgRpow3_threeTermBlock_eq hp0, ← phiThree_abs]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hA_pos.le)
    have hcos_ge : (1 / 2 : ℝ) ≤ |Real.cos (Real.pi * (1 / 2 + t))| := by
      rw [show Real.pi * (1 / 2 + t) = Real.pi * t + Real.pi / 2 by ring,
        Real.cos_add_pi_div_two, abs_neg]
      have hsin_abs : |Real.sin (Real.pi * t)| = Real.sin (Real.pi * |t|) := by
        rcases le_total 0 t with ht | ht
        · rw [abs_of_nonneg ht, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
            (by positivity) (by nlinarith [Real.pi_pos, ht2, abs_of_nonneg ht]))]
        · have hneg : Real.sin (Real.pi * t) = -Real.sin (Real.pi * (-t)) := by
            rw [mul_neg, Real.sin_neg, neg_neg]
          rw [abs_of_nonpos ht, hneg, abs_neg,
            abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
              (by nlinarith [Real.pi_pos, ht])
              (by nlinarith [Real.pi_pos, ht2, abs_of_nonpos ht]))]
      rw [hsin_abs, ← Real.sin_pi_div_six]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos, ht2]) (by nlinarith [Real.pi_pos, ht1])
    rcases eq_or_lt_of_le hcos_ge with heq | hlt
    · rw [← heq]
    · exact (phiThree_strictAnti_of_lt_two hp0 hp2 (by norm_num) hlt (Real.abs_cos_le_one _)).le
  obtain ⟨C₀, β, hC₀, hβ, hhold⟩ := exists_avgRpow3_threeTermBlock_holder hp0
  have hψ_near : ∀ t : ℝ, |t| ≤ 1 / 2 → 1 - (A⁻¹ * C₀) * |t| ^ β ≤ ψ₀ (1 / 2 + t) := fun t _ ↦ by
    dsimp only [ψ₀]
    have h0 : avgRpow3 threeTermBlock p (1 / 2) = A := by
      rw [avgRpow3_threeTermBlock_eq hp0, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring,
        Real.cos_pi_div_two]
    have hdiff := hhold (1 / 2 + t) (1 / 2)
    rw [add_sub_cancel_left, h0] at hdiff
    have hge : A - C₀ * |t| ^ β ≤ avgRpow3 threeTermBlock p (1 / 2 + t) := by
      linarith [(abs_le.mp hdiff).1]
    have hmul := mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr hA_pos.le)
    rw [mul_sub, inv_mul_cancel₀ hA_pos.ne', ← mul_assoc] at hmul
    exact hmul
  refine gapPeaking_of_uniform_approx_profile hp0 ⟨1, by norm_num⟩
    hψ_cont hψ_per hψ0 hψ1 hθ0 hθ1 hψ_off (by positivity) hβ hψ_near ?_
  intro κ hκ
  refine ⟨threeTermBlock, threeTermBlock_nonempty, threeTermBlock_injOn_snd, 1, le_rfl,
    A, hA_pos, fun x ↦ ?_⟩
  simp only [pow_one, ψ₀, sub_self, abs_zero]
  exact hκ

/-! ### Part 3: Case II Peaking via Bootstrap from Case I -/

/-- **Case II peaking** ($\alpha = 0$, $0 < p < 2$): bootstrapped from Case I by lifting a
large-gap idempotent peaking at $y = 1 / 2$ to the block
$S = \{(0, h, 0) : h \in H_0\} \cup \{(1, h + 2, 0) : h \in H_0\}$. -/
private theorem bonamiRevesz_peaking_zero_of_lt_two {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) :
    0 < p ∧
      ∀ ⦃ε : ℝ⦄, 0 < ε →
        ∃ δ₀ > 0, ∃ η > 0,
          ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ₀ →
            ∀ (N : ℕ) ⦃E : Set ℝ⦄, MeasurableSet E →
              ENNReal.ofReal (2 * (1 - η) * δ) <
                volume (E ∩ Set.Icc ((0 : ℝ) - δ) ((0 : ℝ) + δ)) →
              ∃ H : Finset ℕ, H.Nonempty ∧ HasFreqGapsGt N H ∧
                (1 - ε) * (∫ x in (0 : ℝ)..1, ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p) <
                  ∫ x in E ∩ Set.Icc ((0 : ℝ) - δ) ((0 : ℝ) + δ),
                    ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p := by
  let ψ₀ : ℝ → ℝ := fun x ↦ |Real.cos (Real.pi * x)| ^ p
  have hψ_cont : Continuous ψ₀ :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).abs.rpow_const
      fun _ ↦ Or.inr hp0.le
  have hψ_per : Function.Periodic ψ₀ 1 := fun x ↦ by
    dsimp only [ψ₀]
    rw [show Real.pi * (x + 1) = Real.pi * x + Real.pi by ring, Real.cos_add_pi, abs_neg]
  have hψ0 : ∀ x, 0 ≤ ψ₀ x := fun x ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hψ1 : ∀ x, ψ₀ x ≤ 1 := fun x ↦
    Real.rpow_le_one (abs_nonneg _) (Real.abs_cos_le_one _) hp0.le
  let θ : ℝ := (Real.sqrt 3 / 2) ^ p
  have hsq3_lt : Real.sqrt 3 / 2 < 1 := by
    have h3 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos (by positivity) p
  have hθ1 : θ < 1 := Real.rpow_lt_one (by positivity) hsq3_lt hp0
  have hψ_off : ∀ t : ℝ, 1 / 6 ≤ |t| → |t| ≤ 1 / 2 → ψ₀ (0 + t) ≤ θ := fun t ht1 ht2 ↦ by
    dsimp only [ψ₀, θ]
    rw [zero_add]
    have hcos_le : |Real.cos (Real.pi * t)| ≤ Real.sqrt 3 / 2 := by
      have hnn : 0 ≤ Real.cos (Real.pi * |t|) :=
        Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, abs_nonneg t],
          by nlinarith [Real.pi_pos, ht2]⟩
      have heq : Real.cos (Real.pi * t) = Real.cos (Real.pi * |t|) := by
        rw [← Real.cos_abs (Real.pi * t), abs_mul, abs_of_pos Real.pi_pos]
      rw [heq, abs_of_nonneg hnn, ← Real.cos_pi_div_six]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [Real.pi_pos, ht2]) (by nlinarith [Real.pi_pos, ht1])
    exact Real.rpow_le_rpow (abs_nonneg _) hcos_le hp0.le
  obtain ⟨C₀, β, hC₀, hβ, hpow⟩ := exists_rpow_holder_const hp0 zero_lt_one
  have hψ_near : ∀ t : ℝ, |t| ≤ 1 / 2 → 1 - (C₀ * Real.pi ^ β) * |t| ^ β ≤ ψ₀ (0 + t) := by
    intro t _
    dsimp only [ψ₀]
    rw [zero_add]
    have hcos_diff : abs (|Real.cos (Real.pi * t)| - 1) ≤ Real.pi * |t| := by
      rw [show (1 : ℝ) = |Real.cos 0| by norm_num]
      calc abs (|Real.cos (Real.pi * t)| - |Real.cos 0|)
        _ ≤ |Real.cos (Real.pi * t) - Real.cos 0| := abs_abs_sub_abs_le _ _
        _ ≤ |Real.pi * t - 0| := Real.abs_cos_sub_cos_le _ _
        _ = Real.pi * |t| := by rw [sub_zero, abs_mul, abs_of_pos Real.pi_pos]
    have hdiff : abs (|Real.cos (Real.pi * t)| ^ p - (1 : ℝ) ^ p) ≤ C₀ * (Real.pi * |t|) ^ β := by
      calc abs (|Real.cos (Real.pi * t)| ^ p - (1 : ℝ) ^ p)
        _ ≤ C₀ * abs (|Real.cos (Real.pi * t)| - 1) ^ β :=
            hpow _ _ (abs_nonneg _) (Real.abs_cos_le_one _) zero_le_one le_rfl
        _ ≤ C₀ * (Real.pi * |t|) ^ β :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hcos_diff hβ.le) hC₀.le
    rw [Real.one_rpow, Real.mul_rpow Real.pi_pos.le (abs_nonneg _), ← mul_assoc] at hdiff
    linarith [(abs_le.mp hdiff).1]
  refine gapPeaking_of_uniform_approx_profile hp0 ⟨0, by norm_num⟩
    hψ_cont hψ_per hψ0 hψ1 hθ0 hθ1 hψ_off (by positivity) hβ hψ_near ?_
  intro κ hκ
  let ε₁ : ℝ := min (κ / 4) (1 / 2)
  have hε₁_pos : 0 < ε₁ := lt_min (by linarith) (by norm_num)
  obtain ⟨δ₀, hδ₀, η, hη, hpeak⟩ := (bonamiRevesz_peaking_half_of_lt_two hp0 hp2).2 hε₁_pos
  let δ_lip : ℝ := (κ / (2 * C₀)) ^ β⁻¹ / (2 * Real.pi)
  have hδ_lip_pos : 0 < δ_lip := by positivity
  let δ' : ℝ := min (δ₀ / 2) (min (1 / 4) δ_lip)
  have hδ'_pos : 0 < δ' := lt_min (by linarith) (lt_min (by norm_num) hδ_lip_pos)
  have hδ'_lt : δ' < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ'_quarter : δ' ≤ 1 / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ'_lip : δ' ≤ δ_lip := le_trans (min_le_right _ _) (min_le_right _ _)
  have hvol : ENNReal.ofReal (2 * (1 - η) * δ') <
      volume (Set.univ ∩ Set.Icc ((1 / 2 : ℝ) - δ') ((1 / 2 : ℝ) + δ')) := by
    rw [Set.univ_inter, Real.volume_Icc,
      show (1 / 2 : ℝ) + δ' - ((1 / 2 : ℝ) - δ') = 2 * δ' by ring]
    exact ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by nlinarith)
  obtain ⟨H₀, hH₀_ne, hH₀_gap, hconc⟩ :=
    hpeak hδ'_pos hδ'_lt 2 MeasurableSet.univ hvol
  rw [Set.univ_inter] at hconc
  let Iδ' : Set ℝ := Set.Icc ((1 / 2 : ℝ) - δ') ((1 / 2 : ℝ) + δ')
  let I₀ : ℝ := ∫ y in (0 : ℝ)..1, ‖taylorIdempotent H₀ (y : UnitAddCircle)‖ ^ p
  have hT_cont : Continuous (fun y : ℝ ↦ ‖taylorIdempotent H₀ (y : UnitAddCircle)‖ ^ p) :=
    ((continuous_taylorIdempotent H₀).comp QuotientAddGroup.continuous_mk).norm.rpow_const
      fun _ ↦ Or.inr hp0.le
  have hIδ'_sub : Iδ' ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  have hI₀_eq : I₀ = ∫ y in Set.Icc (0 : ℝ) 1, ‖taylorIdempotent H₀ (y : UnitAddCircle)‖ ^ p := by
    dsimp only [I₀]
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hIδ'_le_I₀ : ∫ y in Iδ', ‖taylorIdempotent H₀ (y : UnitAddCircle)‖ ^ p ≤ I₀ := by
    rw [hI₀_eq]
    exact setIntegral_mono_set hT_cont.integrableOn_Icc
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (Eventually.of_forall hIδ'_sub)
  have hI₀_pos : 0 < I₀ := by
    have hI₀_nn : 0 ≤ I₀ :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    rcases eq_or_lt_of_le hI₀_nn with h0 | hpos
    · exfalso
      have hconc' : (1 - ε₁) * I₀ < ∫ y in Iδ', ‖taylorIdempotent H₀ (y : UnitAddCircle)‖ ^ p :=
        hconc
      rw [← h0, mul_zero] at hconc'
      linarith
    · exact hpos
  let S : Finset (ℕ × ℕ × ℕ) :=
    H₀.image (fun h ↦ (0, h, 0)) ∪ H₀.image (fun h ↦ (1, h + 2, 0))
  have hS_ne : S.Nonempty := by
    obtain ⟨h, hh⟩ := hH₀_ne
    exact ⟨(0, h, 0), Finset.mem_union_left _ (Finset.mem_image_of_mem _ hh)⟩
  have hS_inj : Set.InjOn Prod.snd (S : Set (ℕ × ℕ × ℕ)) := by
    intro a ha b hb heq
    simp only [S, Finset.mem_coe, Finset.mem_union, Finset.mem_image] at ha hb
    rcases ha with ⟨h₁, hh₁, rfl⟩ | ⟨h₁, hh₁, rfl⟩ <;>
      rcases hb with ⟨h₂, hh₂, rfl⟩ | ⟨h₂, hh₂, rfl⟩
    · simp only [Prod.mk.injEq] at heq; rw [heq.1]
    · simp only [Prod.mk.injEq] at heq
      have hgap := hH₀_gap h₂ hh₂ h₁ hh₁ (by omega)
      omega
    · simp only [Prod.mk.injEq] at heq
      have hgap := hH₀_gap h₁ hh₁ h₂ hh₂ (by omega)
      omega
    · simp only [Prod.mk.injEq] at heq
      have : h₁ = h₂ := by omega
      rw [this]
  have hdisj : Disjoint (H₀.image (fun h ↦ (0, h, 0))) (H₀.image (fun h ↦ (1, h + 2, 0))) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [Finset.mem_image] at ha1 ha2
    rcases ha1 with ⟨h₁, _, rfl⟩; rcases ha2 with ⟨h₂, _, h⟩
    simp only [Prod.mk.injEq] at h; omega
  have hnorm_S : ∀ x y w : ℝ,
      ‖trigPoly3 S x y w‖ =
        2 * |Real.cos (Real.pi * (x + 2 * y))| * ‖taylorIdempotent H₀ (y : UnitAddCircle)‖ := by
    intro x y w
    have hpoly : trigPoly3 S x y w =
        (1 + fourier (1 : ℤ) (x : UnitAddCircle) * fourier (2 : ℤ) (y : UnitAddCircle)) *
          taylorIdempotent H₀ (y : UnitAddCircle) := by
      rw [trigPoly3_apply, Finset.sum_union hdisj, taylorIdempotent_apply, add_mul, one_mul,
        Finset.mul_sum]
      congr 1
      · rw [Finset.sum_image (fun a _ b _ h ↦ by simpa using h)]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        simp
      · rw [Finset.sum_image (fun a _ b _ h ↦ by simp only [Prod.mk.injEq] at h; omega)]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        simp only [Nat.cast_one, Nat.cast_zero, fourier_zero, mul_one, mul_assoc]
        congr 1
        rw [← fourier_add]
        have hidx : (2 : ℤ) + (h : ℤ) = ((h + 2 : ℕ) : ℤ) := by
          push_cast; ring
        rw [hidx]
    have hfac : ‖(1 : ℂ) +
          fourier (1 : ℤ) (x : UnitAddCircle) * fourier (2 : ℤ) (y : UnitAddCircle)‖ =
        2 * |Real.cos (Real.pi * (x + 2 * y))| := by
      have hphase : ‖Complex.exp (-((Real.pi * (x + 2 * y) : ℝ) : ℂ) * Complex.I)‖ = 1 := by
        rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
      have hprod : Complex.exp (-((Real.pi * (x + 2 * y) : ℝ) : ℂ) * Complex.I) *
            ((1 : ℂ) + fourier (1 : ℤ) (x : UnitAddCircle) * fourier (2 : ℤ) (y : UnitAddCircle)) =
          ((2 * Real.cos (Real.pi * (x + 2 * y)) : ℝ) : ℂ) := by
        rw [mul_add, mul_one, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add,
          ← Complex.exp_add]
        have harg : -((Real.pi * (x + 2 * y) : ℝ) : ℂ) * Complex.I +
            (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (x : ℂ) / (1 : ℝ) +
              2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) * (y : ℂ) / (1 : ℝ)) =
            ((Real.pi * (x + 2 * y) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, add_comm]
        exact exp_mul_I_add_exp_neg_mul_I (Real.pi * (x + 2 * y))
      calc ‖(1 : ℂ) + fourier (1 : ℤ) (x : UnitAddCircle) * fourier (2 : ℤ) (y : UnitAddCircle)‖
        _ = ‖Complex.exp (-((Real.pi * (x + 2 * y) : ℝ) : ℂ) * Complex.I)‖ *
              ‖(1 : ℂ) + fourier (1 : ℤ) (x : UnitAddCircle) *
                fourier (2 : ℤ) (y : UnitAddCircle)‖ := by rw [hphase, one_mul]
        _ = ‖((2 * Real.cos (Real.pi * (x + 2 * y)) : ℝ) : ℂ)‖ := by
            rw [← norm_mul, hprod]
        _ = 2 * |Real.cos (Real.pi * (x + 2 * y))| := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hpoly, norm_mul, hfac]
  let A : ℝ := (2 : ℝ) ^ p * I₀
  have hA_pos : 0 < A := by positivity
  refine ⟨S, hS_ne, hS_inj, 1, le_rfl, A, hA_pos, fun x ↦ ?_⟩
  rw [pow_one]
  have havg_eq : A⁻¹ * avgRpow3 S p x =
      I₀⁻¹ * ∫ y in Set.Icc (0 : ℝ) 1,
        |Real.cos (Real.pi * (x + 2 * y))| ^ p * ‖taylorIdempotent H₀ (y : UnitAddCircle)‖ ^ p := by
    rw [avgRpow3_apply]
    have hinner : ∀ y : ℝ, (∫ w in (0 : ℝ)..1, ‖trigPoly3 S x y w‖ ^ p) =
        (2 : ℝ) ^ p * (|Real.cos (Real.pi * (x + 2 * y))| ^ p *
          ‖taylorIdempotent H₀ (y : UnitAddCircle)‖ ^ p) := fun y ↦ by
      have hpt : ∀ w : ℝ, ‖trigPoly3 S x y w‖ ^ p =
          (2 : ℝ) ^ p * (|Real.cos (Real.pi * (x + 2 * y))| ^ p *
            ‖taylorIdempotent H₀ (y : UnitAddCircle)‖ ^ p) := fun w ↦ by
        rw [hnorm_S x y w, Real.mul_rpow (by positivity) (norm_nonneg _),
          Real.mul_rpow (by norm_num) (abs_nonneg _), mul_assoc]
      simp_rw [hpt, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
    simp_rw [hinner, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Icc_eq_integral_Ioc]
    dsimp only [A]
    rw [mul_inv, mul_comm ((2 : ℝ) ^ p)⁻¹, mul_assoc, ← mul_assoc ((2 : ℝ) ^ p)⁻¹,
      inv_mul_cancel₀ (by positivity), one_mul]
  have hdiff_eq : A⁻¹ * avgRpow3 S p x - ψ₀ x =
      I₀⁻¹ * ∫ y in Set.Icc (0 : ℝ) 1,
        (|Real.cos (Real.pi * (x + 2 * y))| ^ p - ψ₀ x) *
          ‖taylorIdempotent H₀ (y : UnitAddCircle)‖ ^ p := by
    have hc_prod : Continuous (fun y : ℝ ↦
        |Real.cos (Real.pi * (x + 2 * y))| ^ p * ‖taylorIdempotent H₀ (y : UnitAddCircle)‖ ^ p) :=
      ((Real.continuous_cos.comp (continuous_const.mul
        (continuous_const.add (continuous_const.mul continuous_id)))).abs.rpow_const
        fun _ ↦ Or.inr hp0.le).mul hT_cont
    have hsub_pt : ∀ y : ℝ,
        (|Real.cos (Real.pi * (x + 2 * y))| ^ p - ψ₀ x) *
          ‖taylorIdempotent H₀ (y : UnitAddCircle)‖ ^ p =
        |Real.cos (Real.pi * (x + 2 * y))| ^ p * ‖taylorIdempotent H₀ (y : UnitAddCircle)‖ ^ p -
          ψ₀ x * ‖taylorIdempotent H₀ (y : UnitAddCircle)‖ ^ p := fun y ↦ by ring
    simp_rw [hsub_pt]
    rw [integral_sub hc_prod.integrableOn_Icc (hT_cont.const_mul (ψ₀ x)).integrableOn_Icc,
      integral_const_mul, ← hI₀_eq, mul_sub, ← havg_eq,
      mul_left_comm, inv_mul_cancel₀ hI₀_pos.ne', mul_one]
  rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hI₀_pos)]
  let g : ℝ → ℝ := fun y ↦
    (|Real.cos (Real.pi * (x + 2 * y))| ^ p - ψ₀ x) * ‖taylorIdempotent H₀ (y : UnitAddCircle)‖ ^ p
  have hg_cont : Continuous g :=
    (((Real.continuous_cos.comp (continuous_const.mul
      (continuous_const.add (continuous_const.mul continuous_id)))).abs.rpow_const
      fun _ ↦ Or.inr hp0.le).sub continuous_const).mul hT_cont
  have hnorm_le : |∫ y in Set.Icc (0 : ℝ) 1, g y| ≤ ∫ y in Set.Icc (0 : ℝ) 1, |g y| := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := g)
  have hunion : Iδ' ∪ (Set.Icc (0 : ℝ) 1 \ Iδ') = Set.Icc (0 : ℝ) 1 :=
    Set.union_sdiff_cancel hIδ'_sub
  have hdisj_set : Disjoint Iδ' (Set.Icc (0 : ℝ) 1 \ Iδ') :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1
  have hsplit_int : ∫ y in Set.Icc (0 : ℝ) 1, |g y| =
      (∫ y in Iδ', |g y|) + ∫ y in Set.Icc (0 : ℝ) 1 \ Iδ', |g y| := by
    conv_lhs => rw [← hunion]
    exact setIntegral_union hdisj_set (measurableSet_Icc.diff measurableSet_Icc)
      (hg_cont.abs.integrableOn_Icc.mono_set hIδ'_sub)
      (hg_cont.abs.integrableOn_Icc.mono_set Set.sdiff_subset)
  have hin_bound : ∫ y in Iδ', |g y| ≤ (κ / 2) * I₀ := by
    have hpt_in : ∀ y ∈ Iδ', |g y| ≤ (κ / 2) * ‖taylorIdempotent H₀ (y : UnitAddCircle)‖ ^ p := by
      intro y hy
      dsimp only [g]
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
      have hdist : abs (|Real.cos (Real.pi * (x + 2 * y))| - |Real.cos (Real.pi * x)|) ≤
          2 * Real.pi * δ' := by
        have hshift : |Real.cos (Real.pi * (x + 2 * y))| =
            |Real.cos (Real.pi * x + 2 * Real.pi * (y - 1 / 2))| := by
          rw [show Real.pi * (x + 2 * y) =
            (Real.pi * x + 2 * Real.pi * (y - 1 / 2)) + Real.pi by ring,
            Real.cos_add_pi, abs_neg]
        rw [hshift]
        calc abs (|Real.cos (Real.pi * x + 2 * Real.pi * (y - 1 / 2))| - |Real.cos (Real.pi * x)|)
          _ ≤ |Real.cos (Real.pi * x + 2 * Real.pi * (y - 1 / 2)) - Real.cos (Real.pi * x)| :=
              abs_abs_sub_abs_le _ _
          _ ≤ |(Real.pi * x + 2 * Real.pi * (y - 1 / 2)) - Real.pi * x| :=
              Real.abs_cos_sub_cos_le _ _
          _ = 2 * Real.pi * |y - 1 / 2| := by
              rw [add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
          _ ≤ 2 * Real.pi * δ' := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
      have hκ2 : C₀ * (2 * Real.pi * δ') ^ β ≤ κ / 2 := by
        have h1 : 2 * Real.pi * δ' ≤ (κ / (2 * C₀)) ^ β⁻¹ := by
          have := mul_le_mul_of_nonneg_left hδ'_lip (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
          have heq : 2 * Real.pi * δ_lip = (κ / (2 * C₀)) ^ β⁻¹ := by
            dsimp only [δ_lip]; field_simp [Real.pi_pos.ne']
          rwa [heq] at this
        have h2 := Real.rpow_le_rpow (by positivity) h1 hβ.le
        rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hβ.ne', Real.rpow_one] at h2
        have h3 := mul_le_mul_of_nonneg_left h2 hC₀.le
        have heq : C₀ * (κ / (2 * C₀)) = κ / 2 := by field_simp [hC₀.ne']
        rwa [heq] at h3
      dsimp only [ψ₀]
      calc abs (|Real.cos (Real.pi * (x + 2 * y))| ^ p - |Real.cos (Real.pi * x)| ^ p)
        _ ≤ C₀ * abs (|Real.cos (Real.pi * (x + 2 * y))| - |Real.cos (Real.pi * x)|) ^ β :=
            hpow _ _ (abs_nonneg _) (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
        _ ≤ C₀ * (2 * Real.pi * δ') ^ β :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hdist hβ.le) hC₀.le
        _ ≤ κ / 2 := hκ2
    have hmono := setIntegral_mono_on (μ := volume)
      (hg_cont.abs.integrableOn_Icc.mono_set hIδ'_sub)
      ((hT_cont.const_mul (κ / 2)).integrableOn_Icc.mono_set hIδ'_sub) measurableSet_Icc hpt_in
    rw [integral_const_mul] at hmono
    exact le_trans hmono (mul_le_mul_of_nonneg_left hIδ'_le_I₀ (by positivity))
  have hout_bound : ∫ y in Set.Icc (0 : ℝ) 1 \ Iδ', |g y| ≤ (κ / 4) * I₀ := by
    have hpt_out : ∀ y ∈ Set.Icc (0 : ℝ) 1 \ Iδ',
        |g y| ≤ ‖taylorIdempotent H₀ (y : UnitAddCircle)‖ ^ p := by
      intro y _
      dsimp only [g]
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      have h1 : abs (|Real.cos (Real.pi * (x + 2 * y))| ^ p - ψ₀ x) ≤ 1 := by
        have ha0 : 0 ≤ |Real.cos (Real.pi * (x + 2 * y))| ^ p := Real.rpow_nonneg (abs_nonneg _) _
        have ha1 : |Real.cos (Real.pi * (x + 2 * y))| ^ p ≤ 1 :=
          Real.rpow_le_one (abs_nonneg _) (Real.abs_cos_le_one _) hp0.le
        rw [abs_le]; constructor <;> linarith [hψ0 x, hψ1 x]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _) h1
    have hmono := setIntegral_mono_on (μ := volume)
      (hg_cont.abs.integrableOn_Icc.mono_set Set.sdiff_subset)
      (hT_cont.integrableOn_Icc.mono_set Set.sdiff_subset)
      (measurableSet_Icc.diff measurableSet_Icc) hpt_out
    have hsplit_T : I₀ = (∫ y in Iδ', ‖taylorIdempotent H₀ (y : UnitAddCircle)‖ ^ p) +
        ∫ y in Set.Icc (0 : ℝ) 1 \ Iδ', ‖taylorIdempotent H₀ (y : UnitAddCircle)‖ ^ p := by
      rw [hI₀_eq]
      conv_lhs => rw [← hunion]
      exact setIntegral_union hdisj_set (measurableSet_Icc.diff measurableSet_Icc)
        (hT_cont.integrableOn_Icc.mono_set hIδ'_sub)
        (hT_cont.integrableOn_Icc.mono_set Set.sdiff_subset)
    have hε₁_le : ε₁ ≤ κ / 4 := min_le_left _ _
    have htail : ∫ y in Set.Icc (0 : ℝ) 1 \ Iδ', ‖taylorIdempotent H₀ (y : UnitAddCircle)‖ ^ p ≤
        ε₁ * I₀ := by linarith
    have hεI : ε₁ * I₀ ≤ (κ / 4) * I₀ := mul_le_mul_of_nonneg_right hε₁_le hI₀_pos.le
    linarith
  calc I₀⁻¹ * |∫ y in Set.Icc (0 : ℝ) 1, g y|
    _ ≤ I₀⁻¹ * ((κ / 2) * I₀ + (κ / 4) * I₀) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hI₀_pos.le)
    _ = 3 * κ / 4 := by field_simp [hI₀_pos.ne']; ring
    _ < κ := by linarith

/-! ### Part 4: Main Bonami–Révész Peaking Theorems -/

/-- **Bonami–Révész peaking at $\alpha = 0$**: for every $p > 0$ with $p \neq 2$, full
gap-idempotent $L^p$ peaking holds at $\alpha = 0$. -/
theorem bonamiRevesz_peaking_zero {p : ℝ} (hp0 : 0 < p) (hp2 : p ≠ 2) :
    0 < p ∧
      ∀ ⦃ε : ℝ⦄, 0 < ε →
        ∃ δ₀ > 0, ∃ η > 0,
          ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ₀ →
            ∀ (N : ℕ) ⦃E : Set ℝ⦄, MeasurableSet E →
              ENNReal.ofReal (2 * (1 - η) * δ) <
                volume (E ∩ Set.Icc ((0 : ℝ) - δ) ((0 : ℝ) + δ)) →
              ∃ H : Finset ℕ, H.Nonempty ∧ HasFreqGapsGt N H ∧
                (1 - ε) * (∫ x in (0 : ℝ)..1, ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p) <
                  ∫ x in E ∩ Set.Icc ((0 : ℝ) - δ) ((0 : ℝ) + δ),
                    ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p := by
  rcases lt_or_gt_of_ne hp2 with hlt | hgt
  · exact bonamiRevesz_peaking_zero_of_lt_two hp0 hlt
  · exact bonamiRevesz_peaking_zero_of_two_lt hgt

/-- **Bonami–Révész peaking at $\alpha = 1 / 2$**: for every $p > 0$ not equal to a positive even
integer ($p \neq 2 m$ for all $m \ge 1$), full gap-idempotent $L^p$ peaking holds at
$\alpha = 1 / 2$. -/
theorem bonamiRevesz_peaking_half {p : ℝ} (hp0 : 0 < p)
    (hnot_even : ∀ m : ℕ, 1 ≤ m → p ≠ 2 * (m : ℝ)) :
    0 < p ∧
      ∀ ⦃ε : ℝ⦄, 0 < ε →
        ∃ δ₀ > 0, ∃ η > 0,
          ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ₀ →
            ∀ (N : ℕ) ⦃E : Set ℝ⦄, MeasurableSet E →
              ENNReal.ofReal (2 * (1 - η) * δ) <
                volume (E ∩ Set.Icc ((1 / 2 : ℝ) - δ) ((1 / 2 : ℝ) + δ)) →
              ∃ H : Finset ℕ, H.Nonempty ∧ HasFreqGapsGt N H ∧
                (1 - ε) * (∫ x in (0 : ℝ)..1, ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p) <
                  ∫ x in E ∩ Set.Icc ((1 / 2 : ℝ) - δ) ((1 / 2 : ℝ) + δ),
                    ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p := by
  have hp2 : p ≠ 2 := by simpa using hnot_even 1 le_rfl
  rcases lt_or_gt_of_ne hp2 with hlt | hgt
  · exact bonamiRevesz_peaking_half_of_lt_two hp0 hlt
  · exact bonamiRevesz_peaking_half_of_two_lt hgt hnot_even

end BonamiReveszProof

end AddCircle
