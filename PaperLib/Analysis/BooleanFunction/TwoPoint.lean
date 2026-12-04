module

public import PaperLib.Analysis.BooleanFunction.SpectralCalculus

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Two-Point Hypercontractivity and Sharpness on the Boolean Hypercube

This module develops the two-point $L^p$ functional
$\Psi_p(u, v) := \bigl((|u|^p + |v|^p) / 2\bigr)^{1/p}$,
its affine singleton-character bridge to `BooleanFunction.cubeLpNorm` on $\iota \to \mathrm{Bool}$,
the complete elementary proof of the sharp two-point Bonami–Beckner inequality across all exponent
pairs $1 < p \le 2 \le q$ and correlations $|\rho| \le \sqrt{(p - 1)/(q - 1)}$, and the second-order
asymptotic sharpness engine showing that the inequality fails above the critical correlation
threshold $\sqrt{(p - 1)/(q - 1)}$.

## Main declarations

- `BooleanFunction.twoPointLpNorm`: normalized two-point $L^p$ functional
  $((|u|^p + |v|^p) / 2)^{1/p}$, together with symmetry, scaling, power, monotonicity, triangle,
  Cauchy–Schwarz, and Hölder inequalities (`BooleanFunction.twoPointLpNorm_mono`,
  `BooleanFunction.twoPointLpNorm_add_le`, `BooleanFunction.abs_mean_mul_le_twoPointLpNorm_two`,
  `BooleanFunction.abs_mean_mul_le_twoPointLpNorm_mul`).
- `BooleanFunction.cubeLpNorm_affine_singleton`,
  `BooleanFunction.cubeLpNorm_affine_singleton_unconditional`: exact affine hypercube bridge
  identifying $\|a + b\chi_{\{i_0\}}\|_p$ on $\iota \to \mathrm{Bool}$ with
  `BooleanFunction.twoPointLpNorm p (a + b) (a - b)`.
- `BooleanFunction.one_add_sub_one_mul_sq_rpow_le_mean_rpow`: auxiliary scalar convexity inequality
  $(1 + (p - 1)t^2)^{p/2} \le ((1 + t)^p + (1 - t)^p) / 2$ for $1 < p \le 2$ and $t \in [0, 1]$.
- `BooleanFunction.twoPointLpNorm_two_le_twoPointLpNorm`,
  `BooleanFunction.twoPoint_bonami_beckner_le_two`: $(p, 2)$ two-point Bonami–Beckner inequality
  for $1 < p \le 2$ and $|\rho| \le \sqrt{p - 1}$.
- `BooleanFunction.twoPointLpNorm_le_twoPointLpNorm_two`,
  `BooleanFunction.twoPoint_bonami_beckner_two_le`: $(2, q)$ two-point Bonami–Beckner inequality
  for $2 \le q$ and $|\rho| \le 1 / \sqrt{q - 1}$.
- `BooleanFunction.twoPointLpNorm_bonami_beckner`,
  `BooleanFunction.twoPoint_bonami_beckner`,
  `BooleanFunction.twoPoint_bonami_beckner_rpow`: general $(p, q)$ two-point Bonami–Beckner
  inequality for $1 < p \le 2 \le q$ and $|\rho| \le \sqrt{(p - 1)/(q - 1)}$, in both norm and
  $q$-th-moment forms.
- `BooleanFunction.tendsto_twoPointLpNorm_add_sub_sub_one_div_sq`,
  `BooleanFunction.tendsto_twoPointLpNorm_add_sub_sub_one_div_sq_nhdsGT`,
  `BooleanFunction.exists_pos_twoPointLpNorm_lt_of_gt_sqrt`,
  `BooleanFunction.exists_pos_twoPointLpNorm_lt_of_sq_gt`,
  `BooleanFunction.exists_affine_singleton_cubeLpNorm_lt_of_gt_sqrt`: second-order asymptotic
  expansion $\lim_{\delta \to 0} (\Psi_s(1 + \delta, 1 - \delta) - 1) / \delta^2 = (s - 1) / 2$
  for $s > 1$ and strict failure of two-point and affine-singleton hypercontractivity whenever
  $|\rho| > \sqrt{(p - 1)/(q - 1)}$.
-/

@[expose] public section
noncomputable section

namespace BooleanFunction

open Filter Set
open scoped Topology BooleanFunction
open CommunicationComplexity (boolSign_false boolSign_true)

/-! ### Two-Point $L^p$ Functional and Affine Hypercube Bridge -/

section TwoPointBasic

/-- Normalized two-point $L^p$ functional
$\Psi_p(u, v) := \bigl((|u|^p + |v|^p) / 2\bigr)^{1/p}$. -/
def twoPointLpNorm (p u v : ℝ) : ℝ := ((|u| ^ p + |v| ^ p) / 2) ^ (1 / p)

lemma twoPointLpNorm_def (p u v : ℝ) :
    twoPointLpNorm p u v = ((|u| ^ p + |v| ^ p) / 2) ^ (1 / p) := rfl

lemma twoPointLpNorm_nonneg (p u v : ℝ) : 0 ≤ twoPointLpNorm p u v :=
  Real.rpow_nonneg (div_nonneg (add_nonneg (Real.rpow_nonneg (abs_nonneg u) p)
    (Real.rpow_nonneg (abs_nonneg v) p)) zero_le_two) (1 / p)

lemma twoPointLpNorm_comm (p u v : ℝ) : twoPointLpNorm p u v = twoPointLpNorm p v u := by
  simp only [twoPointLpNorm_def, add_comm]

@[simp, grind =] lemma twoPointLpNorm_same {p : ℝ} (hp : 0 < p) (u : ℝ) :
    twoPointLpNorm p u u = |u| := by
  rw [twoPointLpNorm_def, show (|u| ^ p + |u| ^ p) / 2 = |u| ^ p by ring,
    ← Real.rpow_mul (abs_nonneg u), mul_one_div_cancel hp.ne', Real.rpow_one]

lemma twoPointLpNorm_zero {p : ℝ} (hp : 0 < p) :
    twoPointLpNorm p 0 0 = 0 := by
  simpa using twoPointLpNorm_same hp 0

@[simp, grind =] lemma twoPointLpNorm_neg_left (p u v : ℝ) :
    twoPointLpNorm p (-u) v = twoPointLpNorm p u v := by
  simp only [twoPointLpNorm_def, abs_neg]

@[simp, grind =] lemma twoPointLpNorm_neg_right (p u v : ℝ) :
    twoPointLpNorm p u (-v) = twoPointLpNorm p u v := by
  simp only [twoPointLpNorm_def, abs_neg]

@[simp, grind =] lemma twoPointLpNorm_abs_left (p u v : ℝ) :
    twoPointLpNorm p |u| v = twoPointLpNorm p u v := by
  simp only [twoPointLpNorm_def, abs_abs]

@[simp, grind =] lemma twoPointLpNorm_abs_right (p u v : ℝ) :
    twoPointLpNorm p u |v| = twoPointLpNorm p u v := by
  simp only [twoPointLpNorm_def, abs_abs]

lemma twoPointLpNorm_smul {p : ℝ} (hp : 0 < p) (c u v : ℝ) :
    twoPointLpNorm p (c * u) (c * v) = |c| * twoPointLpNorm p u v := by
  rw [twoPointLpNorm_def, twoPointLpNorm_def, abs_mul, abs_mul,
    Real.mul_rpow (abs_nonneg c) (abs_nonneg u), Real.mul_rpow (abs_nonneg c) (abs_nonneg v),
    ← mul_add, mul_div_assoc,
    Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p)
      (div_nonneg (add_nonneg (Real.rpow_nonneg (abs_nonneg u) p)
        (Real.rpow_nonneg (abs_nonneg v) p)) zero_le_two),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

lemma twoPointLpNorm_rpow {p : ℝ} (hp : 0 < p) (u v : ℝ) :
    twoPointLpNorm p u v ^ p = (|u| ^ p + |v| ^ p) / 2 := by
  rw [twoPointLpNorm_def,
    ← Real.rpow_mul (div_nonneg (add_nonneg (Real.rpow_nonneg (abs_nonneg u) p)
      (Real.rpow_nonneg (abs_nonneg v) p)) zero_le_two),
    one_div_mul_cancel hp.ne', Real.rpow_one]

@[simp, grind =] lemma twoPointLpNorm_one (u v : ℝ) :
    twoPointLpNorm 1 u v = (|u| + |v|) / 2 := by
  simp [twoPointLpNorm_def]

lemma twoPointLpNorm_two_sq (u v : ℝ) :
    twoPointLpNorm 2 u v ^ 2 = (u ^ 2 + v ^ 2) / 2 := by
  simpa only [Real.rpow_two, sq_abs] using twoPointLpNorm_rpow (p := 2) zero_lt_two u v

lemma twoPointLpNorm_two (u v : ℝ) :
    twoPointLpNorm 2 u v = Real.sqrt ((u ^ 2 + v ^ 2) / 2) := by
  rw [← Real.sqrt_sq (twoPointLpNorm_nonneg 2 u v), twoPointLpNorm_two_sq]

lemma twoPointLpNorm_two_add_sub_sq (a b : ℝ) :
    twoPointLpNorm 2 (a + b) (a - b) ^ 2 = a ^ 2 + b ^ 2 := by
  rw [twoPointLpNorm_two_sq]; ring

lemma twoPointLpNorm_two_add_sub (a b : ℝ) :
    twoPointLpNorm 2 (a + b) (a - b) = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_sq (twoPointLpNorm_nonneg 2 (a + b) (a - b)), twoPointLpNorm_two_add_sub_sq]

lemma twoPointLpNorm_eq_zero_iff {p : ℝ} (hp : 0 < p) {u v : ℝ} :
    twoPointLpNorm p u v = 0 ↔ u = 0 ∧ v = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hu, hv⟩ ↦ by rw [hu, hv, twoPointLpNorm_zero hp]⟩
  have hr : twoPointLpNorm p u v ^ p = (0 : ℝ) ^ p := congr_arg (fun x : ℝ ↦ x ^ p) h
  rw [twoPointLpNorm_rpow hp, Real.zero_rpow hp.ne'] at hr
  have hu_nn : 0 ≤ |u| ^ p := Real.rpow_nonneg (abs_nonneg u) p
  have hv_nn : 0 ≤ |v| ^ p := Real.rpow_nonneg (abs_nonneg v) p
  have hsum : |u| ^ p + |v| ^ p = 0 := by linarith
  have hu0 : |u| ^ p = 0 := le_antisymm (by linarith) hu_nn
  have hv0 : |v| ^ p = 0 := le_antisymm (by linarith) hv_nn
  exact ⟨abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg u) hp.ne').mp hu0),
    abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg v) hp.ne').mp hv0)⟩

/-- Sign-normalization invariance of `BooleanFunction.twoPointLpNorm` on $(a + b, a - b)$. -/
lemma twoPointLpNorm_add_sub_abs (p a b : ℝ) :
    twoPointLpNorm p (|a| + |b|) (|a| - |b|) = twoPointLpNorm p (a + b) (a - b) := by
  rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]
  · rw [abs_of_nonneg ha, abs_of_neg hb,
      show a + -b = a - b by ring, show a - -b = a + b by ring, twoPointLpNorm_comm]
  · rw [abs_of_neg ha, abs_of_nonneg hb,
      show -a + b = -(a - b) by ring, show -a - b = -(a + b) by ring,
      twoPointLpNorm_neg_left, twoPointLpNorm_neg_right, twoPointLpNorm_comm]
  · rw [abs_of_neg ha, abs_of_neg hb,
      show -a + -b = -(a + b) by ring, show -a - -b = -(a - b) by ring,
      twoPointLpNorm_neg_left, twoPointLpNorm_neg_right]

private lemma cubeExpect_fin_one_ite (u v : ℝ) :
    cubeExpect (fun x : Fin 1 → Bool ↦ if x 0 then v else u) = (u + v) / 2 := by
  rw [cubeExpect_split_coord 0]
  refine (congr_arg cubeExpect (funext fun x : Fin 1 → Bool ↦ ?_)).trans (cubeExpect_const _)
  classical
  simp

/-- Exact bridge identifying `BooleanFunction.twoPointLpNorm` with `BooleanFunction.cubeLpNorm` on
the one-bit hypercube `Fin 1 → Bool`. -/
theorem twoPointLpNorm_eq_cubeLpNorm_fin_one (p u v : ℝ) :
    twoPointLpNorm p u v = cubeLpNorm p (fun x : Fin 1 → Bool ↦ if x 0 then v else u) := by
  rw [cubeLpNorm_def,
    show (fun x : Fin 1 → Bool ↦ |if x 0 then v else u| ^ p) =
      fun x ↦ if x 0 then |v| ^ p else |u| ^ p by funext x; split_ifs <;> rfl,
    cubeExpect_fin_one_ite, twoPointLpNorm_def]

/-- Monotonicity of `BooleanFunction.twoPointLpNorm` in the exponent $0 < p \le q$. -/
theorem twoPointLpNorm_mono {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (u v : ℝ) :
    twoPointLpNorm p u v ≤ twoPointLpNorm q u v := by
  rw [twoPointLpNorm_eq_cubeLpNorm_fin_one p u v, twoPointLpNorm_eq_cubeLpNorm_fin_one q u v]
  exact cubeLpNorm_mono hp hpq _

/-- Minkowski triangle inequality for `BooleanFunction.twoPointLpNorm` when $1 \le p$. -/
theorem twoPointLpNorm_add_le {p : ℝ} (hp : 1 ≤ p) (u₁ v₁ u₂ v₂ : ℝ) :
    twoPointLpNorm p (u₁ + u₂) (v₁ + v₂) ≤
      twoPointLpNorm p u₁ v₁ + twoPointLpNorm p u₂ v₂ := by
  rw [twoPointLpNorm_eq_cubeLpNorm_fin_one p (u₁ + u₂) (v₁ + v₂),
    twoPointLpNorm_eq_cubeLpNorm_fin_one p u₁ v₁,
    twoPointLpNorm_eq_cubeLpNorm_fin_one p u₂ v₂]
  have hsum : (fun x : Fin 1 → Bool ↦ if x 0 then v₁ + v₂ else u₁ + u₂) =
      (fun x : Fin 1 → Bool ↦ if x 0 then v₁ else u₁) +
        (fun x : Fin 1 → Bool ↦ if x 0 then v₂ else u₂) := by
    funext x; dsimp; split_ifs <;> rfl
  rw [hsum]
  exact cubeLpNorm_add_le hp _ _

/-- Two-point Hölder inequality $|(u_1 u_2 + v_1 v_2)/2| \le \|(u_1, v_1)\|_p \|(u_2, v_2)\|_q$
for conjugate exponents $1/p + 1/q = 1$ with $p, q > 1$. -/
theorem abs_mean_mul_le_twoPointLpNorm_mul {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hpq : 1 / p + 1 / q = 1) (u₁ v₁ u₂ v₂ : ℝ) :
    |(u₁ * u₂ + v₁ * v₂) / 2| ≤ twoPointLpNorm p u₁ v₁ * twoPointLpNorm q u₂ v₂ := by
  rw [twoPointLpNorm_eq_cubeLpNorm_fin_one p u₁ v₁, twoPointLpNorm_eq_cubeLpNorm_fin_one q u₂ v₂]
  let f : (Fin 1 → Bool) → ℝ := fun x ↦ if x 0 then v₁ else u₁
  let g : (Fin 1 → Bool) → ℝ := fun x ↦ if x 0 then v₂ else u₂
  have hinner : cubeInner f g = (u₁ * u₂ + v₁ * v₂) / 2 := by
    rw [cubeInner_def,
      show (fun x : Fin 1 → Bool ↦ f x * g x) =
        fun x ↦ if x 0 then v₁ * v₂ else u₁ * u₂ by funext x; dsimp [f, g]; split_ifs <;> rfl,
      cubeExpect_fin_one_ite]
  rw [← hinner]
  exact abs_cubeInner_le_cubeLpNorm_mul hp hq hpq f g

/-- Two-point Cauchy–Schwarz inequality
$|(u_1 u_2 + v_1 v_2)/2| \le \|(u_1, v_1)\|_2 \|(u_2, v_2)\|_2$. -/
theorem abs_mean_mul_le_twoPointLpNorm_two (u₁ v₁ u₂ v₂ : ℝ) :
    |(u₁ * u₂ + v₁ * v₂) / 2| ≤ twoPointLpNorm 2 u₁ v₁ * twoPointLpNorm 2 u₂ v₂ :=
  abs_mean_mul_le_twoPointLpNorm_mul one_lt_two one_lt_two (by norm_num) u₁ v₁ u₂ v₂

/-- Unconditional affine singleton-character hypercube bridge: for any finite index type $\iota$,
coordinate $i_0 \in \iota$, real exponent $p$, and $a, b \in \mathbb{R}$, the hypercube $L^p$
functional of $x \mapsto a + b\chi_{\{i_0\}}(x)$ equals
`BooleanFunction.twoPointLpNorm p (a + b) (a - b)`. -/
theorem cubeLpNorm_affine_singleton_unconditional {ι : Type*} [Fintype ι] (p : ℝ) (i₀ : ι)
    (a b : ℝ) :
    cubeLpNorm p (fun x : ι → Bool ↦ a + b * walshChar {i₀} x) =
      twoPointLpNorm p (a + b) (a - b) := by
  rw [cubeLpNorm_def, cubeExpect_split_coord i₀, twoPointLpNorm_def]
  congr 1
  refine (congr_arg cubeExpect (funext fun x : ι → Bool ↦ ?_)).trans (cubeExpect_const _)
  classical
  simp only [walshChar_singleton, Function.update_self, boolSign_false, boolSign_true,
    mul_one, mul_neg_one, sub_eq_add_neg]

/-- Affine singleton-character hypercube bridge: for any finite index type $\iota$, coordinate
$i_0 \in \iota$, real exponent $p > 0$, and $a, b \in \mathbb{R}$, the hypercube $L^p$ norm of
$x \mapsto a + b\chi_{\{i_0\}}(x)$ equals `BooleanFunction.twoPointLpNorm p (a + b) (a - b)`. -/
theorem cubeLpNorm_affine_singleton {ι : Type*} [Fintype ι] {p : ℝ} (hp : 0 < p) (i₀ : ι)
    (a b : ℝ) :
    cubeLpNorm p (fun x : ι → Bool ↦ a + b * walshChar {i₀} x) =
      twoPointLpNorm p (a + b) (a - b) := by
  let f : (ι → Bool) → ℝ := fun x ↦ a + b * walshChar {i₀} x
  have hpow : cubeLpNorm p f ^ p = twoPointLpNorm p (a + b) (a - b) ^ p := by
    rw [cubeLpNorm_rpow hp, twoPointLpNorm_rpow hp, cubeExpect_split_coord i₀]
    refine (congr_arg cubeExpect (funext fun x : ι → Bool ↦ ?_)).trans (cubeExpect_const _)
    classical
    simp only [f, walshChar_singleton, Function.update_self, boolSign_false, boolSign_true,
      mul_one, mul_neg_one, sub_eq_add_neg]
  have hroot := congr_arg (fun z : ℝ ↦ z ^ (1 / p)) hpow
  simpa only [← Real.rpow_mul (cubeLpNorm_nonneg p f),
    ← Real.rpow_mul (twoPointLpNorm_nonneg p (a + b) (a - b)),
    mul_one_div_cancel hp.ne', Real.rpow_one] using hroot

end TwoPointBasic

/-! ### Two-Point Bonami–Beckner Inequality -/

section TwoPointBonamiBeckner

private lemma hasDerivAt_const_add_rpow {c u r : ℝ} (hcu : c + u ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ (c + x) ^ r) (r * (c + u) ^ (r - 1)) u := by
  simpa only [one_mul] using ((hasDerivAt_id' u).const_add c).rpow_const (Or.inl hcu)

private lemma hasDerivAt_const_sub_rpow {c u r : ℝ} (hcu : c - u ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ (c - x) ^ r) (-r * (c - u) ^ (r - 1)) u := by
  have hsub : HasDerivAt (fun x : ℝ ↦ c - x) (-1) u := by
    simpa only [zero_sub] using (hasDerivAt_const u c).fun_sub (hasDerivAt_id' u)
  convert hsub.rpow_const (p := r) (Or.inl hcu) using 1
  ring

/-- Scalar convexity inequality $(1 + (p - 1)t^2)^{p/2} \le \bigl((1 + t)^p + (1 - t)^p\bigr) / 2$
for all $1 < p \le 2$ and $t \in [0, 1]$, established by two-derivative monotonicity on $[0, 1)$. -/
theorem one_add_sub_one_mul_sq_rpow_le_mean_rpow {p t : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 + (p - 1) * t ^ 2) ^ (p / 2) ≤ ((1 + t) ^ p + (1 - t) ^ p) / 2 := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  let φ : ℝ → ℝ := fun u ↦ ((1 + u) ^ p + (1 - u) ^ p) / 2 - (1 + (p - 1) * u ^ 2) ^ (p / 2)
  let φ' : ℝ → ℝ := fun u ↦
    p / 2 * ((1 + u) ^ (p - 1) - (1 - u) ^ (p - 1)) -
      p * (p - 1) * u * (1 + (p - 1) * u ^ 2) ^ ((p - 2) / 2)
  let φ'' : ℝ → ℝ := fun u ↦
    p * (p - 1) * (((1 + u) ^ (p - 2) + (1 - u) ^ (p - 2)) / 2 -
      (1 + (p - 1) * u ^ 2) ^ ((p - 4) / 2) * (1 + (p - 1) ^ 2 * u ^ 2))
  have hquad_pos : ∀ u : ℝ, 0 < 1 + (p - 1) * u ^ 2 := fun u ↦ by positivity
  have hdq : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ 1 + (p - 1) * x ^ 2) ((p - 1) * (2 * u)) u :=
    fun u ↦ by
      convert (((hasDerivAt_pow 2 u).const_mul (p - 1)).const_add 1) using 1
      norm_num
  have hderiv1 : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (φ' u) u := fun u hu ↦ by
    have h1u : 0 < 1 + u := by linarith [hu.1]
    have h1mu : 0 < 1 - u := by linarith [hu.2]
    have hd1 := hasDerivAt_const_add_rpow (r := p) h1u.ne'
    have hd2 := hasDerivAt_const_sub_rpow (r := p) h1mu.ne'
    have hdr := (hdq u).rpow_const (p := p / 2) (Or.inl (hquad_pos u).ne')
    convert ((hd1.fun_add hd2).div_const 2).fun_sub hdr using 1
    dsimp [φ']
    rw [show p / 2 - 1 = (p - 2) / 2 by ring]
    ring
  have hderiv2 : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt φ' (φ'' u) u := fun u hu ↦ by
    have h1u : 0 < 1 + u := by linarith [hu.1]
    have h1mu : 0 < 1 - u := by linarith [hu.2]
    have hd1 := hasDerivAt_const_add_rpow (r := p - 1) h1u.ne'
    have hd2 := hasDerivAt_const_sub_rpow (r := p - 1) h1mu.ne'
    have hdr := (hdq u).rpow_const (p := (p - 2) / 2) (Or.inl (hquad_pos u).ne')
    have hd_prod := ((hasDerivAt_id' u).const_mul (p * (p - 1))).mul hdr
    have hsplit : (1 + (p - 1) * u ^ 2) ^ ((p - 2) / 2) =
        (1 + (p - 1) * u ^ 2) ^ ((p - 4) / 2) * (1 + (p - 1) * u ^ 2) := by
      rw [show (p - 2) / 2 = (p - 4) / 2 + 1 by ring, Real.rpow_add_one (hquad_pos u).ne']
    convert ((hd1.fun_sub hd2).const_mul (p / 2)).fun_sub hd_prod using 1
    dsimp [φ'']
    rw [show p - 1 - 1 = p - 2 by ring, show (p - 2) / 2 - 1 = (p - 4) / 2 by ring, hsplit]
    ring
  have hφ''_nonneg : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ φ'' u := fun u hu ↦ by
    have h1u : 0 < 1 + u := by linarith [hu.1]
    have h1mu : 0 < 1 - u := by linarith [hu.2]
    have hu_sq : u ^ 2 < 1 := by nlinarith [hu.1, hu.2]
    have h1mu2_pos : 0 < 1 - u ^ 2 := by linarith
    have h1mu2_le : 1 - u ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
    have h_amgm : 1 ≤ ((1 + u) ^ (p - 2) + (1 - u) ^ (p - 2)) / 2 := by
      have hsq : 0 ≤ ((1 + u) ^ ((p - 2) / 2) - (1 - u) ^ ((p - 2) / 2)) ^ 2 := sq_nonneg _
      have ha2 : ((1 + u) ^ ((p - 2) / 2)) ^ 2 = (1 + u) ^ (p - 2) := by
        rw [← Real.rpow_two, ← Real.rpow_mul h1u.le, div_mul_cancel₀ _ two_ne_zero]
      have hb2 : ((1 - u) ^ ((p - 2) / 2)) ^ 2 = (1 - u) ^ (p - 2) := by
        rw [← Real.rpow_two, ← Real.rpow_mul h1mu.le, div_mul_cancel₀ _ two_ne_zero]
      have hab_prod : 1 ≤ (1 + u) ^ ((p - 2) / 2) * (1 - u) ^ ((p - 2) / 2) := by
        rw [← Real.mul_rpow h1u.le h1mu.le, show (1 + u) * (1 - u) = 1 - u ^ 2 by ring]
        exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1mu2_pos h1mu2_le (by linarith)
      nlinarith
    have h_rhs_le : (1 + (p - 1) * u ^ 2) ^ ((p - 4) / 2) * (1 + (p - 1) ^ 2 * u ^ 2) ≤ 1 := by
      have h_quad_le : 1 + (p - 1) ^ 2 * u ^ 2 ≤ 1 + (p - 1) * u ^ 2 := by
        have hp_sq : (p - 1) ^ 2 ≤ p - 1 := by nlinarith
        nlinarith [sq_nonneg u]
      calc (1 + (p - 1) * u ^ 2) ^ ((p - 4) / 2) * (1 + (p - 1) ^ 2 * u ^ 2)
          ≤ (1 + (p - 1) * u ^ 2) ^ ((p - 4) / 2) * (1 + (p - 1) * u ^ 2) :=
            mul_le_mul_of_nonneg_left h_quad_le (Real.rpow_nonneg (hquad_pos u).le _)
        _ = (1 + (p - 1) * u ^ 2) ^ ((p - 2) / 2) := by
            rw [← Real.rpow_add_one (hquad_pos u).ne', show (p - 4) / 2 + 1 = (p - 2) / 2 by ring]
        _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg u]) (by linarith)
    dsimp [φ'']
    exact mul_nonneg (by positivity) (by linarith)
  have hcont_φ' : ContinuousOn φ' (Ico 0 1) := by
    refine ContinuousOn.sub ?_ ?_
    · refine continuousOn_const.mul (ContinuousOn.sub ?_ ?_)
      · exact (continuousOn_const.add continuousOn_id).rpow_const fun _ _ ↦ Or.inr (by linarith)
      · exact (continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr (by linarith)
    · refine (continuousOn_const.mul continuousOn_id).mul ?_
      exact (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.pow 2))).rpow_const
        fun x _ ↦ Or.inl (hquad_pos x).ne'
  have hmono_φ' : MonotoneOn φ' (Ico 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := φ'') (convex_Ico 0 1) hcont_φ'
      (fun u hu ↦ (hderiv2 u (by rwa [interior_Ico] at hu)).hasDerivWithinAt)
      (fun u hu ↦ hφ''_nonneg u (by rwa [interior_Ico] at hu))
  have hφ'0 : φ' 0 = 0 := by simp [φ']
  have hφ'_nonneg : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ φ' u := fun u hu ↦ by
    rw [← hφ'0]
    exact hmono_φ' (left_mem_Ico.mpr zero_lt_one) (Ioo_subset_Ico_self hu) hu.1.le
  have hcont_φ : ContinuousOn φ (Icc 0 1) := by
    refine ContinuousOn.sub ?_ ?_
    · refine (ContinuousOn.add ?_ ?_).div_const 2
      · exact (continuousOn_const.add continuousOn_id).rpow_const fun _ _ ↦ Or.inr (by linarith)
      · exact (continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr (by linarith)
    · exact (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.pow 2))).rpow_const
        fun _ _ ↦ Or.inr (by linarith)
  have hmono_φ : MonotoneOn φ (Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := φ') (convex_Icc 0 1) hcont_φ
      (fun u hu ↦ (hderiv1 u (by rwa [interior_Icc] at hu)).hasDerivWithinAt)
      (fun u hu ↦ hφ'_nonneg u (by rwa [interior_Icc] at hu))
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφt : 0 ≤ φ t := by
    rw [← hφ0]
    exact hmono_φ (left_mem_Icc.mpr zero_le_one) ⟨ht0, ht1⟩ ht0
  dsimp [φ] at hφt
  linarith

private lemma sqrt_one_add_sub_one_mul_sq_le_twoPointLpNorm {p t : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.sqrt (1 + (p - 1) * t ^ 2) ≤ twoPointLpNorm p (1 + t) (1 - t) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have h1t : 0 ≤ 1 + t := by linarith
  have h1mt : 0 ≤ 1 - t := by linarith
  have hquad : 0 ≤ 1 + (p - 1) * t ^ 2 := by nlinarith [sq_nonneg t]
  have haux := one_add_sub_one_mul_sq_rpow_le_mean_rpow hp1 hp2 ht0 ht1
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hquad _) haux (by positivity : 0 ≤ 1 / p)
  rw [← Real.rpow_mul hquad, show p / 2 * (1 / p) = 1 / 2 by field_simp [hp0.ne'],
    ← Real.sqrt_eq_rpow] at hrpow
  simpa only [twoPointLpNorm_def, abs_of_nonneg h1t, abs_of_nonneg h1mt] using hrpow

/-- **Two-Point Bonami–Beckner Inequality, $(p, 2)$ Case**: for $1 < p \le 2$ and
$|\rho| \le \sqrt{p - 1}$,
$\Psi_2(a + \rho b, a - \rho b) \le \Psi_p(a + b, a - b)$. -/
theorem twoPointLpNorm_two_le_twoPointLpNorm {p ρ : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hρ : |ρ| ≤ Real.sqrt (p - 1)) (a b : ℝ) :
    twoPointLpNorm 2 (a + ρ * b) (a - ρ * b) ≤ twoPointLpNorm p (a + b) (a - b) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_sub : 0 ≤ p - 1 := by linarith
  have hρ2 : ρ ^ 2 ≤ p - 1 := by
    have hsq : ρ ^ 2 ≤ (Real.sqrt (p - 1)) ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg (Real.sqrt_nonneg _)])
    rwa [Real.sq_sqrt hp_sub] at hsq
  rw [← twoPointLpNorm_add_sub_abs p a b, twoPointLpNorm_two_add_sub,
    show (ρ * b) ^ 2 = ρ ^ 2 * |b| ^ 2 by rw [mul_pow, sq_abs], ← sq_abs a]
  set A := |a|
  set B := |b|
  have hA : 0 ≤ A := abs_nonneg a
  have hB : 0 ≤ B := abs_nonneg b
  rcases le_or_gt B A with hBA | hAB
  · rcases eq_or_lt_of_le hA with hA0 | hA_pos
    · have hB0 : B = 0 := le_antisymm (hBA.trans hA0.symm.le) hB
      have hzero : Real.sqrt (A ^ 2 + ρ ^ 2 * B ^ 2) = 0 := by simp [← hA0, hB0]
      exact hzero.trans_le (twoPointLpNorm_nonneg _ _ _)
    · let t := B / A
      have ht0 : 0 ≤ t := div_nonneg hB hA_pos.le
      have ht1 : t ≤ 1 := (div_le_one hA_pos).mpr hBA
      have hAt : A * t = B := mul_div_cancel₀ B hA_pos.ne'
      calc Real.sqrt (A ^ 2 + ρ ^ 2 * B ^ 2)
          = A * Real.sqrt (1 + ρ ^ 2 * t ^ 2) := by
            have hrad : A ^ 2 + ρ ^ 2 * B ^ 2 = A ^ 2 * (1 + ρ ^ 2 * t ^ 2) := by
              rw [← hAt]; ring
            rw [hrad, Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA_pos.le]
        _ ≤ A * Real.sqrt (1 + (p - 1) * t ^ 2) :=
            mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])) hA_pos.le
        _ ≤ A * twoPointLpNorm p (1 + t) (1 - t) :=
            mul_le_mul_of_nonneg_left
              (sqrt_one_add_sub_one_mul_sq_le_twoPointLpNorm hp1 hp2 ht0 ht1) hA_pos.le
        _ = twoPointLpNorm p (A + B) (A - B) := by
            have hsmul := (twoPointLpNorm_smul hp0 A (1 + t) (1 - t)).symm
            rw [abs_of_pos hA_pos, mul_add, mul_sub, mul_one, hAt] at hsmul
            exact hsmul
  · have hB_pos : 0 < B := hA.trans_lt hAB
    let u := A / B
    have hu0 : 0 ≤ u := div_nonneg hA hB_pos.le
    have hu1 : u < 1 := (div_lt_one hB_pos).mpr hAB
    have hBu : B * u = A := mul_div_cancel₀ A hB_pos.ne'
    have hu_sq : u ^ 2 ≤ 1 := by nlinarith
    calc Real.sqrt (A ^ 2 + ρ ^ 2 * B ^ 2)
        = B * Real.sqrt (u ^ 2 + ρ ^ 2) := by
          have hrad : A ^ 2 + ρ ^ 2 * B ^ 2 = B ^ 2 * (u ^ 2 + ρ ^ 2) := by
            rw [← hBu]; ring
          rw [hrad, Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB_pos.le]
      _ ≤ B * Real.sqrt (u ^ 2 + (p - 1)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hB_pos.le
      _ ≤ B * Real.sqrt (1 + (p - 1) * u ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) hB_pos.le
      _ ≤ B * twoPointLpNorm p (1 + u) (1 - u) :=
          mul_le_mul_of_nonneg_left
            (sqrt_one_add_sub_one_mul_sq_le_twoPointLpNorm hp1 hp2 hu0 hu1.le) hB_pos.le
      _ = twoPointLpNorm p (B + A) (B - A) := by
          have hsmul := (twoPointLpNorm_smul hp0 B (1 + u) (1 - u)).symm
          rw [abs_of_pos hB_pos, mul_add, mul_sub, mul_one, hBu] at hsmul
          exact hsmul
      _ = twoPointLpNorm p (A + B) (A - B) := by
          rw [add_comm B A, show B - A = -(A - B) by ring, twoPointLpNorm_neg_right]

/-- Explicit radical formula for the $(p, 2)$ two-point Bonami–Beckner inequality. -/
theorem twoPoint_bonami_beckner_le_two {p ρ : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hρ : |ρ| ≤ Real.sqrt (p - 1)) (a b : ℝ) :
    (((|a + ρ * b| ^ (2 : ℝ) + |a - ρ * b| ^ (2 : ℝ)) / 2) ^ (1 / (2 : ℝ))) ≤
      ((|a + b| ^ p + |a - b| ^ p) / 2) ^ (1 / p) :=
  twoPointLpNorm_two_le_twoPointLpNorm hp1 hp2 hρ a b

/-- **Two-Point Bonami–Beckner Inequality, $(2, q)$ Case**: for $2 \le q$ and
$|\rho| \le 1 / \sqrt{q - 1}$,
$\Psi_q(a + \rho b, a - \rho b) \le \Psi_2(a + b, a - b)$. -/
theorem twoPointLpNorm_le_twoPointLpNorm_two {q ρ : ℝ} (hq : 2 ≤ q)
    (hρ : |ρ| ≤ 1 / Real.sqrt (q - 1)) (a b : ℝ) :
    twoPointLpNorm q (a + ρ * b) (a - ρ * b) ≤ twoPointLpNorm 2 (a + b) (a - b) := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · rw [twoPointLpNorm_two_add_sub, twoPointLpNorm_two_add_sub]
    have hρ1 : |ρ| ≤ 1 := by
      have h1 : (1 : ℝ) / Real.sqrt (2 - 1) = 1 := by norm_num
      rwa [h1] at hρ
    have hρ_sq : ρ ^ 2 ≤ 1 := by
      have hsq : ρ ^ 2 ≤ (1 : ℝ) ^ 2 := sq_le_sq.mpr (by rwa [abs_one])
      rwa [one_pow] at hsq
    exact Real.sqrt_le_sqrt (by rw [mul_pow]; nlinarith [sq_nonneg b])
  · have hq0 : 0 < q := by linarith
    have hq_sub : 0 < q - 1 := by linarith
    let p' := q / (q - 1)
    have hp'1 : 1 < p' := (one_lt_div hq_sub).mpr (by linarith)
    have hp'2 : p' ≤ 2 := (div_le_iff₀ hq_sub).mpr (by linarith)
    have hp'_sub : p' - 1 = 1 / (q - 1) := by
      dsimp [p']; rw [div_sub_one hq_sub.ne']; congr 1; ring
    have hρ_p' : |ρ| ≤ Real.sqrt (p' - 1) := by
      rwa [hp'_sub, Real.sqrt_div zero_le_one, Real.sqrt_one]
    let x₁ := a + ρ * b
    let x₂ := a - ρ * b
    let u₁ := (if 0 ≤ x₁ then (1 : ℝ) else -1) * |x₁| ^ (q - 1)
    let u₂ := (if 0 ≤ x₂ then (1 : ℝ) else -1) * |x₂| ^ (q - 1)
    let c := (u₁ + u₂) / 2
    let d := (u₁ - u₂) / 2
    have hcd1 : c + d = u₁ := by dsimp [c, d]; ring
    have hcd2 : c - d = u₂ := by dsimp [c, d]; ring
    have hsgn_mul : ∀ x : ℝ, x * ((if 0 ≤ x then (1 : ℝ) else -1) * |x| ^ (q - 1)) = |x| ^ q :=
      fun x ↦ by
        have hs : x * (if 0 ≤ x then (1 : ℝ) else -1) = |x| := by
          split_ifs with hx
          · rw [mul_one, abs_of_nonneg hx]
          · rw [mul_neg_one, abs_of_neg (lt_of_not_ge hx)]
        rw [← mul_assoc, hs]
        rcases eq_or_lt_of_le (abs_nonneg x) with h0 | hpos
        · rw [← h0, zero_mul, Real.zero_rpow hq0.ne']
        · simpa [add_sub_cancel] using (Real.rpow_add hpos 1 (q - 1)).symm
    have habs_p' : ∀ x : ℝ, |(if 0 ≤ x then (1 : ℝ) else -1) * |x| ^ (q - 1)| ^ p' = |x| ^ q :=
      fun x ↦ by
        have hs : |(if 0 ≤ x then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
        rw [abs_mul, hs, one_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _),
          ← Real.rpow_mul (abs_nonneg x),
          show (q - 1) * p' = q by dsimp [p']; field_simp [hq_sub.ne']]
    have hpair : (x₁ * (c + d) + x₂ * (c - d)) / 2 =
        ((a + b) * (c + ρ * d) + (a - b) * (c - ρ * d)) / 2 := by
      dsimp [x₁, x₂]; ring
    have hcs : ((a + b) * (c + ρ * d) + (a - b) * (c - ρ * d)) / 2 ≤
        twoPointLpNorm 2 (a + b) (a - b) * twoPointLpNorm 2 (c + ρ * d) (c - ρ * d) :=
      (le_abs_self _).trans (abs_mean_mul_le_twoPointLpNorm_two (a + b) (a - b)
        (c + ρ * d) (c - ρ * d))
    have hpart_a := twoPointLpNorm_two_le_twoPointLpNorm hp'1 hp'2 hρ_p' c d
    let M := (|x₁| ^ q + |x₂| ^ q) / 2
    have hM_lhs : (x₁ * (c + d) + x₂ * (c - d)) / 2 = M := by
      rw [hcd1, hcd2]; dsimp [u₁, u₂, M]; rw [hsgn_mul x₁, hsgn_mul x₂]
    have hM_p' : twoPointLpNorm p' (c + d) (c - d) = M ^ (1 / p') := by
      rw [hcd1, hcd2, twoPointLpNorm_def]; dsimp [u₁, u₂, M]
      rw [habs_p' x₁, habs_p' x₂]
    have hbound : M ≤ twoPointLpNorm 2 (a + b) (a - b) * M ^ (1 / p') := by
      calc M = ((a + b) * (c + ρ * d) + (a - b) * (c - ρ * d)) / 2 := by rw [← hM_lhs, hpair]
        _ ≤ twoPointLpNorm 2 (a + b) (a - b) * twoPointLpNorm 2 (c + ρ * d) (c - ρ * d) := hcs
        _ ≤ twoPointLpNorm 2 (a + b) (a - b) * twoPointLpNorm p' (c + d) (c - d) :=
            mul_le_mul_of_nonneg_left hpart_a (twoPointLpNorm_nonneg _ _ _)
        _ = twoPointLpNorm 2 (a + b) (a - b) * M ^ (1 / p') := by rw [hM_p']
    have hM_nn : 0 ≤ M := div_nonneg (add_nonneg (Real.rpow_nonneg (abs_nonneg x₁) q)
      (Real.rpow_nonneg (abs_nonneg x₂) q)) zero_le_two
    rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
    · have h0 : twoPointLpNorm q x₁ x₂ = 0 := by
        rw [twoPointLpNorm_def]; change M ^ (1 / q) = 0
        rw [← hM0, Real.zero_rpow (one_div_ne_zero hq0.ne')]
      exact h0.trans_le (twoPointLpNorm_nonneg _ _ _)
    · have hdiv := (div_le_iff₀ (Real.rpow_pos_of_pos hM_pos (1 / p'))).mpr hbound
      rw [twoPointLpNorm_def]; change M ^ (1 / q) ≤ _
      refine (le_of_eq ?_).trans hdiv
      conv_rhs => enter [1]; rw [← Real.rpow_one M]
      rw [← Real.rpow_sub hM_pos]; congr 1
      dsimp [p']; field_simp [hq0.ne', hq_sub.ne']; ring

/-- Explicit radical formula for the $(2, q)$ two-point Bonami–Beckner inequality. -/
theorem twoPoint_bonami_beckner_two_le {q ρ : ℝ} (hq : 2 ≤ q)
    (hρ : |ρ| ≤ 1 / Real.sqrt (q - 1)) (a b : ℝ) :
    ((|a + ρ * b| ^ q + |a - ρ * b| ^ q) / 2) ^ (1 / q) ≤
      (((|a + b| ^ (2 : ℝ) + |a - b| ^ (2 : ℝ)) / 2) ^ (1 / (2 : ℝ))) :=
  twoPointLpNorm_le_twoPointLpNorm_two hq hρ a b

/-- **Two-Point Bonami–Beckner Inequality**: for all $1 < p \le 2 \le q$ and
$|\rho| \le \sqrt{(p - 1) / (q - 1)}$,
$\Psi_q(a + \rho b, a - \rho b) \le \Psi_p(a + b, a - b)$. -/
theorem twoPointLpNorm_bonami_beckner {p q ρ : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hq : 2 ≤ q)
    (hρ : |ρ| ≤ Real.sqrt ((p - 1) / (q - 1))) (a b : ℝ) :
    twoPointLpNorm q (a + ρ * b) (a - ρ * b) ≤ twoPointLpNorm p (a + b) (a - b) := by
  have hp_sub : 0 ≤ p - 1 := by linarith
  have hq_sub : 0 < q - 1 := by linarith
  have hsq_pos : 0 < Real.sqrt (q - 1) := Real.sqrt_pos.mpr hq_sub
  let ρ₂ := 1 / Real.sqrt (q - 1)
  let ρ₁ := ρ * Real.sqrt (q - 1)
  have hρ₂ : |ρ₂| ≤ 1 / Real.sqrt (q - 1) := by
    dsimp [ρ₂]; rw [abs_of_pos (one_div_pos.mpr hsq_pos)]
  have hρ₁ : |ρ₁| ≤ Real.sqrt (p - 1) := by
    dsimp [ρ₁]
    rw [abs_mul, abs_of_pos hsq_pos]
    calc |ρ| * Real.sqrt (q - 1)
        ≤ Real.sqrt ((p - 1) / (q - 1)) * Real.sqrt (q - 1) :=
          mul_le_mul_of_nonneg_right hρ hsq_pos.le
      _ = Real.sqrt (p - 1) := by
          rw [Real.sqrt_div hp_sub, div_mul_cancel₀ _ hsq_pos.ne']
  have hprod : ρ = ρ₂ * ρ₁ := by dsimp [ρ₁, ρ₂]; field_simp [hsq_pos.ne']
  calc twoPointLpNorm q (a + ρ * b) (a - ρ * b)
      = twoPointLpNorm q (a + ρ₂ * (ρ₁ * b)) (a - ρ₂ * (ρ₁ * b)) := by
          rw [← mul_assoc, ← hprod]
    _ ≤ twoPointLpNorm 2 (a + ρ₁ * b) (a - ρ₁ * b) :=
          twoPointLpNorm_le_twoPointLpNorm_two hq hρ₂ a (ρ₁ * b)
    _ ≤ twoPointLpNorm p (a + b) (a - b) :=
          twoPointLpNorm_two_le_twoPointLpNorm hp1 hp2 hρ₁ a b

/-- Explicit radical formula for the general $(p, q)$ two-point Bonami–Beckner inequality. -/
theorem twoPoint_bonami_beckner {p q ρ : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hq : 2 ≤ q)
    (hρ : |ρ| ≤ Real.sqrt ((p - 1) / (q - 1))) (a b : ℝ) :
    ((|a + ρ * b| ^ q + |a - ρ * b| ^ q) / 2) ^ (1 / q) ≤
      ((|a + b| ^ p + |a - b| ^ p) / 2) ^ (1 / p) :=
  twoPointLpNorm_bonami_beckner hp1 hp2 hq hρ a b

/-- Moment ($q$-th power) form of the two-point Bonami–Beckner inequality, ready for Minkowski
integral tensorization in $L^{q / p}$ across product hypercubes. -/
theorem twoPoint_bonami_beckner_rpow {p q ρ : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hq : 2 ≤ q)
    (hρ : |ρ| ≤ Real.sqrt ((p - 1) / (q - 1))) (a b : ℝ) :
    (|a + ρ * b| ^ q + |a - ρ * b| ^ q) / 2 ≤
      (((|a + b| ^ p + |a - b| ^ p) / 2) ^ (q / p)) := by
  have hq0 : 0 < q := by linarith
  have hbb := twoPointLpNorm_bonami_beckner hp1 hp2 hq hρ a b
  have hr := Real.rpow_le_rpow (twoPointLpNorm_nonneg q _ _) hbb hq0.le
  rw [twoPointLpNorm_rpow hq0] at hr
  refine hr.trans_eq ?_
  rw [twoPointLpNorm_def,
    ← Real.rpow_mul (div_nonneg (add_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
      (Real.rpow_nonneg (abs_nonneg _) p)) zero_le_two),
    one_div_mul_eq_div]

/-- Contractivity of two-point noise averaging for $1 \le p$ and $|\rho| \le 1$. -/
theorem twoPointLpNorm_contractivity {p ρ : ℝ} (hp : 1 ≤ p) (hρ : |ρ| ≤ 1) (a b : ℝ) :
    twoPointLpNorm p (a + ρ * b) (a - ρ * b) ≤ twoPointLpNorm p (a + b) (a - b) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hρ_le : -1 ≤ ρ ∧ ρ ≤ 1 := abs_le.mp hρ
  have hc1 : 0 ≤ (1 + ρ) / 2 := by linarith
  have hc2 : 0 ≤ (1 - ρ) / 2 := by linarith
  have hdecomp1 : a + ρ * b = ((1 + ρ) / 2) * (a + b) + ((1 - ρ) / 2) * (a - b) := by ring
  have hdecomp2 : a - ρ * b = ((1 + ρ) / 2) * (a - b) + ((1 - ρ) / 2) * (a + b) := by ring
  rw [hdecomp1, hdecomp2]
  calc twoPointLpNorm p (((1 + ρ) / 2) * (a + b) + ((1 - ρ) / 2) * (a - b))
          (((1 + ρ) / 2) * (a - b) + ((1 - ρ) / 2) * (a + b))
      ≤ twoPointLpNorm p (((1 + ρ) / 2) * (a + b)) (((1 + ρ) / 2) * (a - b)) +
          twoPointLpNorm p (((1 - ρ) / 2) * (a - b)) (((1 - ρ) / 2) * (a + b)) :=
        twoPointLpNorm_add_le hp _ _ _ _
    _ = ((1 + ρ) / 2) * twoPointLpNorm p (a + b) (a - b) +
          ((1 - ρ) / 2) * twoPointLpNorm p (a + b) (a - b) := by
        rw [twoPointLpNorm_smul hp0, twoPointLpNorm_smul hp0, abs_of_nonneg hc1, abs_of_nonneg hc2,
          twoPointLpNorm_comm p (a - b) (a + b)]
    _ = twoPointLpNorm p (a + b) (a - b) := by ring

end TwoPointBonamiBeckner

/-! ### Asymptotic Sharpness Above the Critical Correlation Threshold -/

section TwoPointSharpness

/-- Second-order asymptotic expansion of `BooleanFunction.twoPointLpNorm` around constant $1$:
for every $s > 1$, the ratio
$(\Psi_s(1 + \delta, 1 - \delta) - 1) / \delta^2$ tends to
$(s - 1) / 2$ as $\delta \to 0$ ($\delta \ne 0$). -/
theorem tendsto_twoPointLpNorm_add_sub_sub_one_div_sq {s : ℝ} (hs : 1 < s) :
    Tendsto (fun δ : ℝ ↦ (twoPointLpNorm s (1 + δ) (1 - δ) - 1) / δ ^ 2)
      (𝓝[≠] 0) (𝓝 ((s - 1) / 2)) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  let F : ℝ → ℝ := fun u ↦ ((1 + u) ^ s + (1 - u) ^ s) / 2 - 1
  let F' : ℝ → ℝ := fun u ↦ (s / 2) * ((1 + u) ^ (s - 1) - (1 - u) ^ (s - 1))
  let F'' : ℝ → ℝ := fun u ↦
    (s / 2) * ((s - 1) * (1 + u) ^ (s - 2) + (s - 1) * (1 - u) ^ (s - 2))
  have hF_deriv : ∀ᶠ u in 𝓝 (0 : ℝ), HasDerivAt F (F' u) u := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with u hu
    have h1u : 1 + u ≠ 0 := by linarith [hu.1]
    have h1mu : 1 - u ≠ 0 := by linarith [hu.2]
    convert (((hasDerivAt_const_add_rpow (r := s) h1u).fun_add
      (hasDerivAt_const_sub_rpow (r := s) h1mu)).div_const 2).sub_const 1 using 1
    dsimp [F']; ring
  have hF'_deriv : ∀ᶠ u in 𝓝 (0 : ℝ), HasDerivAt F' (F'' u) u := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with u hu
    have h1u : 1 + u ≠ 0 := by linarith [hu.1]
    have h1mu : 1 - u ≠ 0 := by linarith [hu.2]
    convert ((hasDerivAt_const_add_rpow (r := s - 1) h1u).fun_sub
      (hasDerivAt_const_sub_rpow (r := s - 1) h1mu)).const_mul (s / 2) using 1
    dsimp [F'']; rw [show s - 1 - 1 = s - 2 by ring]; ring
  have hF''_cont : ContinuousAt F'' 0 := by
    have h1 : ContinuousAt (fun u : ℝ ↦ (1 + u) ^ (s - 2)) 0 :=
      (continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by norm_num))
    have h2 : ContinuousAt (fun u : ℝ ↦ (1 - u) ^ (s - 2)) 0 :=
      (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num))
    exact continuousAt_const.mul ((continuousAt_const.mul h1).add (continuousAt_const.mul h2))
  have h_lhop1 : Tendsto (fun u : ℝ ↦ F' u / (2 * u)) (𝓝[≠] 0) (𝓝 (s * (s - 1) / 2)) := by
    have hg_deriv : ∀ᶠ u in 𝓝 (0 : ℝ), HasDerivAt (fun x : ℝ ↦ 2 * x) 2 u :=
      Eventually.of_forall fun u ↦ by simpa using (hasDerivAt_id' u).const_mul 2
    have hg'_ne : ∀ᶠ u in 𝓝 (0 : ℝ), (fun _ : ℝ ↦ (2 : ℝ)) u ≠ 0 :=
      Eventually.of_forall fun _ ↦ two_ne_zero
    have hF'0 : Tendsto F' (𝓝 0) (𝓝 0) := by
      have hhd : HasDerivAt F' (F'' 0) 0 := hF'_deriv.self_of_nhds
      simpa [F'] using hhd.continuousAt.tendsto
    have hg0 : Tendsto (fun x : ℝ ↦ 2 * x) (𝓝 0) (𝓝 0) := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul 2).continuousAt.tendsto
    have hlim_ratio : Tendsto (fun u : ℝ ↦ F'' u / 2) (𝓝 0) (𝓝 (s * (s - 1) / 2)) := by
      convert (hF''_cont.tendsto.div_const 2) using 2
      simp [F'']; ring
    exact HasDerivAt.lhopital_zero_nhds hF'_deriv hg_deriv hg'_ne hF'0 hg0 hlim_ratio
  have hF0_nhds : Tendsto F (𝓝 0) (𝓝 0) := by
    have hhd : HasDerivAt F (F' 0) 0 := hF_deriv.self_of_nhds
    simpa [F] using hhd.continuousAt.tendsto
  have h_lhop2 : Tendsto (fun u : ℝ ↦ F u / u ^ 2) (𝓝[≠] 0) (𝓝 (s * (s - 1) / 2)) := by
    have h_ne : ∀ᶠ u in 𝓝[≠] (0 : ℝ), u ∈ ({0}ᶜ : Set ℝ) := self_mem_nhdsWithin
    have hg_deriv : ∀ᶠ u in 𝓝[≠] (0 : ℝ), HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u :=
      Eventually.of_forall fun u ↦ by simpa using hasDerivAt_pow 2 u
    have hg'_ne : ∀ᶠ u in 𝓝[≠] (0 : ℝ), 2 * u ≠ 0 :=
      h_ne.mono fun u hu ↦ mul_ne_zero two_ne_zero hu
    have hF0 : Tendsto F (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds hF0_nhds
    have hg0 : Tendsto (fun x : ℝ ↦ x ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      simpa using tendsto_nhdsWithin_of_tendsto_nhds
        ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto
    exact HasDerivAt.lhopital_zero_nhdsNE
      (eventually_nhdsWithin_of_eventually_nhds hF_deriv) hg_deriv hg'_ne hF0 hg0 h_lhop1
  let H : ℝ → ℝ := fun y ↦ (1 + y) ^ (1 / s)
  have hH_deriv0 : HasDerivAt H (1 / s) 0 := by
    have h10 : (1 : ℝ) + 0 ≠ 0 := by norm_num
    simpa [H] using hasDerivAt_const_add_rpow (c := 1) (u := 0) (r := 1 / s) h10
  have hdslope_cont : ContinuousAt (dslope H 0) 0 :=
    continuousAt_dslope_same.mpr hH_deriv0.differentiableAt
  have hdslope_comp : Tendsto (fun u : ℝ ↦ dslope H 0 (F u)) (𝓝[≠] 0) (𝓝 (1 / s)) := by
    have h1 : Tendsto (dslope H 0) (𝓝 0) (𝓝 (1 / s)) := by
      simpa [dslope_same, hH_deriv0.deriv] using hdslope_cont.tendsto
    exact h1.comp (tendsto_nhdsWithin_of_tendsto_nhds hF0_nhds)
  have hprod : Tendsto (fun u : ℝ ↦ dslope H 0 (F u) * (F u / u ^ 2))
      (𝓝[≠] 0) (𝓝 ((1 / s) * (s * (s - 1) / 2))) :=
    hdslope_comp.mul h_lhop2
  rw [show (1 / s) * (s * (s - 1) / 2) = (s - 1) / 2 by field_simp [hs0.ne']] at hprod
  refine hprod.congr' ?_
  filter_upwards [nhdsWithin_le_nhds
    (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))] with δ hδ
  have h1d : 0 < 1 + δ := by linarith [hδ.1]
  have h1md : 0 < 1 - δ := by linarith [hδ.2]
  have hstep := sub_smul_dslope H 0 (F δ)
  rw [sub_zero, smul_eq_mul, show H 0 = 1 by simp [H]] at hstep
  have hnorm : twoPointLpNorm s (1 + δ) (1 - δ) = H (F δ) := by
    simp only [twoPointLpNorm_def, abs_of_pos h1d, abs_of_pos h1md, H, F]
    congr 1; ring
  rw [hnorm, ← hstep]
  ring

/-- Right-hand limit version ($\delta \to 0^+$) of
`BooleanFunction.tendsto_twoPointLpNorm_add_sub_sub_one_div_sq`. -/
theorem tendsto_twoPointLpNorm_add_sub_sub_one_div_sq_nhdsGT {s : ℝ} (hs : 1 < s) :
    Tendsto (fun δ : ℝ ↦ (twoPointLpNorm s (1 + δ) (1 - δ) - 1) / δ ^ 2)
      (𝓝[>] 0) (𝓝 ((s - 1) / 2)) :=
  (tendsto_twoPointLpNorm_add_sub_sub_one_div_sq hs).mono_left (nhdsGT_le_nhdsNE 0)

/-- General two-point sharpness criterion for any $1 < p$, $1 < q$, and correlation $\rho$ with
$(q - 1)\rho^2 > p - 1$. -/
theorem exists_pos_twoPointLpNorm_lt_of_sq_gt {p q ρ : ℝ}
    (hp1 : 1 < p) (hq1 : 1 < q) (hρ : p - 1 < (q - 1) * ρ ^ 2) :
    ∃ δ > 0, twoPointLpNorm p (1 + δ) (1 - δ) < twoPointLpNorm q (1 + ρ * δ) (1 - ρ * δ) := by
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hq_sub : 0 < q - 1 := sub_pos.mpr hq1
  have hρ_ne : ρ ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, mul_zero] at hρ
    linarith
  have hgap : 0 < ((q - 1) / 2) * ρ ^ 2 - (p - 1) / 2 := by linarith
  have hlim_p := tendsto_twoPointLpNorm_add_sub_sub_one_div_sq_nhdsGT hp1
  have hscale : Tendsto (fun δ : ℝ ↦ ρ * δ) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun δ : ℝ ↦ ρ * δ) (𝓝 0) (𝓝 0) := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul ρ).continuousAt.tendsto
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      exact mul_ne_zero hρ_ne hδ.ne'
  have hlim_q_raw := (tendsto_twoPointLpNorm_add_sub_sub_one_div_sq hq1).comp hscale
  have hlim_q : Tendsto (fun δ : ℝ ↦ (twoPointLpNorm q (1 + ρ * δ) (1 - ρ * δ) - 1) / δ ^ 2)
      (𝓝[>] 0) (𝓝 (((q - 1) / 2) * ρ ^ 2)) := by
    refine (hlim_q_raw.mul_const (ρ ^ 2)).congr' (Eventually.of_forall fun δ ↦ ?_)
    simp only [Function.comp_apply]
    have hρ2_ne : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ_ne
    field_simp [hρ2_ne]
  have hlim_diff := hlim_q.sub hlim_p
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      0 < (twoPointLpNorm q (1 + ρ * δ) (1 - ρ * δ) - 1) / δ ^ 2 -
        (twoPointLpNorm p (1 + δ) (1 - δ) - 1) / δ ^ 2 :=
    hlim_diff.eventually (Ioi_mem_nhds hgap)
  obtain ⟨δ, hδ_gt, hδ_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ_pos, ?_⟩
  rw [← sub_div] at hδ_gt
  have hnum_pos : 0 < (twoPointLpNorm q (1 + ρ * δ) (1 - ρ * δ) - 1) -
      (twoPointLpNorm p (1 + δ) (1 - δ) - 1) :=
    (div_pos_iff_of_pos_right (sq_pos_of_pos hδ_pos)).mp hδ_gt
  linarith

/-- **Two-Point Sharpness Above Critical Correlation**: for any $1 < p \le 2 \le q$ and any
$\rho \in \mathbb{R}$ with $|\rho| > \sqrt{(p - 1) / (q - 1)}$, there exists $\delta > 0$ such that
$\Psi_p(1 + \delta, 1 - \delta) < \Psi_q(1 + \rho\delta, 1 - \rho\delta)$. -/
theorem exists_pos_twoPointLpNorm_lt_of_gt_sqrt {p q ρ : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hq : 2 ≤ q) (hρ : Real.sqrt ((p - 1) / (q - 1)) < |ρ|) :
    ∃ δ > 0, twoPointLpNorm p (1 + δ) (1 - δ) < twoPointLpNorm q (1 + ρ * δ) (1 - ρ * δ) := by
  have hpq : p ≤ q := hp2.trans hq
  have hq1 : 1 < q := hp1.trans_le hpq
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hq_sub : 0 < q - 1 := sub_pos.mpr hq1
  have hρ_sq : (p - 1) / (q - 1) < ρ ^ 2 := by
    have hsq : (Real.sqrt ((p - 1) / (q - 1))) ^ 2 < ρ ^ 2 :=
      sq_lt_sq.mpr (by rwa [abs_of_nonneg (Real.sqrt_nonneg _)])
    rwa [Real.sq_sqrt (div_nonneg hp_sub.le hq_sub.le)] at hsq
  exact exists_pos_twoPointLpNorm_lt_of_sq_gt hp1 hq1 (by linarith [(div_lt_iff₀ hq_sub).mp hρ_sq])

/-- Hypercube affine-singleton sharpness corollary: on a finite hypercube $\iota \to \mathrm{Bool}$
with a chosen coordinate $i_0 \in \iota$, whenever $1 < p \le 2 \le q$ and
$|\rho| > \sqrt{(p - 1)/(q - 1)}$, there exists $\delta > 0$ such that the affine function
$f_\delta(x) = 1 + \delta\chi_{\{i_0\}}(x)$ and its noisy counterpart
$g_\delta(x) = 1 + \rho\delta\chi_{\{i_0\}}(x)$ satisfy $\|f_\delta\|_p < \|g_\delta\|_q$. -/
theorem exists_affine_singleton_cubeLpNorm_lt_of_gt_sqrt {ι : Type*} [Fintype ι] (i₀ : ι)
    {p q ρ : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hq : 2 ≤ q)
    (hρ : Real.sqrt ((p - 1) / (q - 1)) < |ρ|) :
    ∃ δ > 0,
      cubeLpNorm p (fun x : ι → Bool ↦ 1 + δ * walshChar {i₀} x) <
        cubeLpNorm q (fun x : ι → Bool ↦ 1 + (ρ * δ) * walshChar {i₀} x) := by
  obtain ⟨δ, hδ_pos, hlt⟩ := exists_pos_twoPointLpNorm_lt_of_gt_sqrt hp1 hp2 hq hρ
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < q := by linarith
  refine ⟨δ, hδ_pos, ?_⟩
  rwa [cubeLpNorm_affine_singleton hp0 i₀ 1 δ, cubeLpNorm_affine_singleton hq0 i₀ 1 (ρ * δ)]

end TwoPointSharpness

/-! ### Non-Vacuity Witnesses on `Fin 2 → Bool` -/

section Witnesses

lemma exists_twoPointLpNorm_bonami_beckner_witness :
    ∃ a b ρ : ℝ, |ρ| ≤ Real.sqrt (((3 / 2 : ℝ) - 1) / ((3 : ℝ) - 1)) ∧ b ≠ 0 ∧ ρ ≠ 0 ∧
      twoPointLpNorm 3 (a + ρ * b) (a - ρ * b) ≤
        twoPointLpNorm (3 / 2) (a + b) (a - b) := by
  refine ⟨1, 1 / 2, 1 / 2, ?_, by norm_num, by norm_num,
    twoPointLpNorm_bonami_beckner (by norm_num) (by norm_num) (by norm_num) ?_ 1 (1 / 2)⟩
  all_goals
    rw [show ((3 / 2 : ℝ) - 1) / ((3 : ℝ) - 1) = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), abs_of_nonneg (by norm_num)]

lemma exists_affine_singleton_sharpness_witness_fin_two :
    ∃ δ > 0,
      cubeLpNorm (3 / 2) (fun x : Fin 2 → Bool ↦ 1 + δ * walshChar {0} x) <
        cubeLpNorm 3 (fun x : Fin 2 → Bool ↦ 1 + δ * walshChar {0} x) := by
  have hρ : Real.sqrt (((3 / 2 : ℝ) - 1) / ((3 : ℝ) - 1)) < |(1 : ℝ)| := by
    rw [show ((3 / 2 : ℝ) - 1) / ((3 : ℝ) - 1) = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), abs_one]
    norm_num
  obtain ⟨δ, hδ, hlt⟩ := exists_affine_singleton_cubeLpNorm_lt_of_gt_sqrt
    (ι := Fin 2) 0 (p := 3 / 2) (q := 3) (ρ := 1) (by norm_num) (by norm_num) (by norm_num) hρ
  exact ⟨δ, hδ, by simpa only [one_mul] using hlt⟩

end Witnesses

end BooleanFunction
