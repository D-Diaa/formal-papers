module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Binomial

import PaperLib.Analysis.SpecialFunctions.Polygamma
import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Contour.Curve.Concat
import TauCeti.Analysis.Contour.LogDerivFTC
import TauCeti.Analysis.Contour.StarConvex

/-!
# Flajolet–Sedgewick Singularity Analysis and Δ-Domain Transfer

Flajolet–Sedgewick singularity analysis on $\Delta$-domains (*Analytic Combinatorics*, Ch. VI):
1. $\Delta$-domain geometry (`Complex.deltaDomain`, openness, disc inclusion, star-convexity
   about $0$, slit-ray confinement).
2. Standard algebraic binomial scale: exact Taylor coefficients of $(1 - z / R)^\alpha$,
   Gamma-ratio identity, and asymptotic equivalence via Wendel's inequalities.
3. Big-Oh transfer theorem (`Complex.singularityTransfer_bigO`) via a four-piece Hankel contour
   and `TauCeti.Contour.cauchyIntegralFormula_iteratedDeriv_starConvex`.
4. Combined dominant-singularity transfer (`Complex.singularityTransfer_isEquivalent`,
   `Complex.singularityTransfer_real_isEquivalent`).
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory Metric Set
open scoped Interval Real Topology

namespace Complex

/-! ### 1. Δ-Domain Geometry -/

/-- A Flajolet–Sedgewick $\Delta$-domain of radius `R`, excess `η`, and half-opening angle `φ`
around the dominant singularity `R`:
`Δ(R, η, φ) = {z ∈ ℂ | ‖z‖ < R + η ∧ z ≠ R ∧ φ < |arg (z - R)|}`. -/
def deltaDomain (R η φ : ℝ) : Set ℂ :=
  {z : ℂ | ‖z‖ < R + η ∧ z ≠ (R : ℂ) ∧ φ < |(z - (R : ℂ)).arg|}

/-- Definitional unfolding of `Complex.deltaDomain`. -/
theorem deltaDomain_def (R η φ : ℝ) :
    deltaDomain R η φ = {z : ℂ | ‖z‖ < R + η ∧ z ≠ (R : ℂ) ∧ φ < |(z - (R : ℂ)).arg|} :=
  rfl

/-- Membership characterization for `Complex.deltaDomain`. -/
@[simp]
theorem mem_deltaDomain_iff {R η φ : ℝ} {z : ℂ} :
    z ∈ deltaDomain R η φ ↔ ‖z‖ < R + η ∧ z ≠ (R : ℂ) ∧ φ < |(z - (R : ℂ)).arg| :=
  Iff.rfl

private lemma ne_zero_and_lt_abs_arg_iff {φ : ℝ} (hφ0 : 0 ≤ φ) (hφpi : φ ≤ Real.pi) {w : ℂ} :
    (w ≠ 0 ∧ φ < |w.arg|) ↔ w.re < Real.cos φ * ‖w‖ := by
  constructor
  · rintro ⟨hw0, hlt⟩
    have hcos_lt : Real.cos |w.arg| < Real.cos φ :=
      Real.strictAntiOn_cos ⟨hφ0, hφpi⟩ ⟨abs_nonneg _, abs_arg_le_pi w⟩ hlt
    rwa [Real.cos_abs, cos_arg hw0, div_lt_iff₀ (norm_pos_iff.mpr hw0)] at hcos_lt
  · intro hre
    have hw0 : w ≠ 0 := by rintro rfl; simp at hre
    have hcos_lt : Real.cos |w.arg| < Real.cos φ := by
      rwa [Real.cos_abs, cos_arg hw0, div_lt_iff₀ (norm_pos_iff.mpr hw0)]
    exact ⟨hw0, (Real.strictAntiOn_cos.lt_iff_gt ⟨abs_nonneg _, abs_arg_le_pi w⟩
      ⟨hφ0, hφpi⟩).mp hcos_lt⟩

private lemma mem_deltaDomain_iff_re_lt {R η φ : ℝ} (hφ0 : 0 ≤ φ) (hφpi : φ ≤ Real.pi) {z : ℂ} :
    z ∈ deltaDomain R η φ ↔
      ‖z‖ < R + η ∧ (z - (R : ℂ)).re < Real.cos φ * ‖z - (R : ℂ)‖ := by
  rw [mem_deltaDomain_iff, ← sub_ne_zero (b := (R : ℂ)), ne_zero_and_lt_abs_arg_iff hφ0 hφpi]

/-- Every $\Delta$-domain `deltaDomain R η φ` is an open subset of `ℂ`. -/
theorem isOpen_deltaDomain {R η φ : ℝ} : IsOpen (deltaDomain R η φ) := by
  by_cases hφ0 : φ < 0
  · have heq : deltaDomain R η φ = {z : ℂ | ‖z‖ < R + η} ∩ {z : ℂ | z ≠ (R : ℂ)} := by
      ext z; simp only [mem_deltaDomain_iff, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, hφ0.trans_le (abs_nonneg _)⟩⟩
    exact heq ▸ (isOpen_lt continuous_norm continuous_const).inter isOpen_ne
  · push Not at hφ0
    by_cases hφpi : φ ≤ Real.pi
    · have heq : deltaDomain R η φ = {z : ℂ | ‖z‖ < R + η} ∩
          {z : ℂ | (z - (R : ℂ)).re < Real.cos φ * ‖z - (R : ℂ)‖} := by
        ext z; simp only [mem_deltaDomain_iff_re_lt hφ0 hφpi, mem_inter_iff, mem_ofPred_eq]
      exact heq ▸ (isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt (continuous_re.comp (continuous_id.sub continuous_const))
          (continuous_const.mul (continuous_norm.comp (continuous_id.sub continuous_const))))
    · push Not at hφpi
      have heq : deltaDomain R η φ = ∅ := by
        ext z; simp only [mem_deltaDomain_iff, mem_empty_iff_false, iff_false, not_and]
        exact fun _ _ hlt ↦ by linarith [abs_arg_le_pi (z - (R : ℂ))]
      exact heq ▸ isOpen_empty

/-- Any point inside the ball of radius `R + η` with real part strictly less than `R` belongs to
`deltaDomain R η φ` whenever `φ ≤ π / 2`. -/
theorem mem_deltaDomain_of_mem_ball_of_re_lt {R η φ : ℝ} {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (R + η)) (hzre : z.re < R) (hφ : φ ≤ Real.pi / 2) :
    z ∈ deltaDomain R η φ := by
  rw [mem_ball_zero_iff] at hz
  have hre : (z - (R : ℂ)).re < 0 := by simpa using sub_neg.mpr hzre
  have harg : Real.pi / 2 < |(z - (R : ℂ)).arg| := by
    rw [← not_le, abs_arg_le_pi_div_two_iff]; exact hre.not_ge
  exact ⟨hz, fun h ↦ by simp [h] at hre, hφ.trans_lt harg⟩

/-- For `0 ≤ η` and `φ < π / 2`, the open disc of radius `R` around `0` is contained in
`deltaDomain R η φ`. -/
theorem ball_subset_deltaDomain {R η φ : ℝ} (hη : 0 ≤ η) (hφ : φ < Real.pi / 2) :
    Metric.ball (0 : ℂ) R ⊆ deltaDomain R η φ := fun z hz ↦ by
  rw [mem_ball_zero_iff] at hz
  exact mem_deltaDomain_of_mem_ball_of_re_lt (mem_ball_zero_iff.mpr (by linarith))
    ((re_le_norm z).trans_lt hz) hφ.le

/-- For `0 < R` and `0 ≤ φ < π / 2`, `deltaDomain R η φ` is star-convex about `0`. -/
theorem starConvex_zero_deltaDomain {R η φ : ℝ} (hR : 0 < R) (hφ : 0 ≤ φ)
    (hφpi : φ < Real.pi / 2) : StarConvex ℝ (0 : ℂ) (deltaDomain R η φ) := by
  have hcos_pos : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφpi⟩
  have hφ_le_pi : φ ≤ Real.pi := by linarith [Real.pi_pos]
  intro z hz a b ha hb hab
  rw [smul_zero, zero_add]
  have hz' := (mem_deltaDomain_iff_re_lt hφ hφ_le_pi).mp hz
  rcases hb.eq_or_lt with rfl | hb_pos
  · rw [zero_smul]
    exact mem_deltaDomain_of_mem_ball_of_re_lt
      (mem_ball_zero_iff.mpr (by simpa using (norm_nonneg z).trans_lt hz'.1))
      (by simpa using hR) hφpi.le
  · rw [mem_deltaDomain_iff_re_lt hφ hφ_le_pi]
    have hb_le : b ≤ 1 := by linarith
    refine ⟨?_, ?_⟩
    · calc
        ‖b • z‖ = b * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hb]
        _ ≤ 1 * ‖z‖ := by gcongr
        _ < R + η := by simpa using hz'.1
    · have hdecomp : b • z - (R : ℂ) = (b : ℂ) * (z - (R : ℂ)) - ((a * R : ℝ) : ℂ) := by
        rw [real_smul]; push_cast
        rw [show (a : ℂ) = 1 - (b : ℂ) by exact_mod_cast (show a = 1 - b by linarith)]; ring
      have htri : b * ‖z - (R : ℂ)‖ - a * R ≤ ‖b • z - (R : ℂ)‖ := by
        rw [hdecomp]
        have h1 := norm_sub_norm_le ((b : ℂ) * (z - (R : ℂ))) ((a * R : ℝ) : ℂ)
        rwa [norm_mul, Complex.norm_of_nonneg hb,
          Complex.norm_of_nonneg (mul_nonneg ha hR.le)] at h1
      have hre_eq : (b • z - (R : ℂ)).re = b * (z - (R : ℂ)).re - a * R := by rw [hdecomp]; simp
      have hcos_le_one : Real.cos φ ≤ 1 := Real.cos_le_one φ
      have haR_nn : 0 ≤ a * R := mul_nonneg ha hR.le
      calc
        (b • z - (R : ℂ)).re = b * (z - (R : ℂ)).re - a * R := hre_eq
        _ < b * (Real.cos φ * ‖z - (R : ℂ)‖) - a * R := by nlinarith [hz'.2]
        _ ≤ b * (Real.cos φ * ‖z - (R : ℂ)‖) - Real.cos φ * (a * R) := by nlinarith
        _ = Real.cos φ * (b * ‖z - (R : ℂ)‖ - a * R) := by ring
        _ ≤ Real.cos φ * ‖b • z - (R : ℂ)‖ := by gcongr

/-- For `0 ≤ φ`, every point of `deltaDomain R η φ` avoids the closed half-line `[R, ∞)`. -/
theorem slitRay_subset_of_deltaDomain {R η φ : ℝ} (hφ : 0 ≤ φ) :
    deltaDomain R η φ ⊆ {z : ℂ | z.im ≠ 0 ∨ z.re < R} := fun z hz ↦ by
  rw [mem_deltaDomain_iff] at hz; rw [mem_ofPred_eq]
  by_contra h; push Not at h
  have harg0 : (z - (R : ℂ)).arg = 0 :=
    arg_eq_zero_iff.mpr ⟨by simpa using sub_nonneg.mpr h.2, by simpa using h.1⟩
  rw [harg0, abs_zero] at hz; linarith [hz.2.2]

private lemma one_sub_div_mem_slitPlane_of_mem_deltaDomain {R η φ : ℝ} (hR : 0 < R) (hφ : 0 ≤ φ)
    {z : ℂ} (hz : z ∈ deltaDomain R η φ) : 1 - z / (R : ℂ) ∈ slitPlane := by
  have hray := slitRay_subset_of_deltaDomain hφ hz
  rw [mem_ofPred_eq] at hray; rw [mem_slitPlane_iff]
  rcases hray with him0 | hre0
  · right; simp only [sub_im, one_im, div_ofReal_im, zero_sub]
    exact neg_ne_zero.mpr (div_ne_zero him0 hR.ne')
  · left; simp only [sub_re, one_re, div_ofReal_re]
    rwa [sub_pos, div_lt_one hR]

/-! ### 2. Standard Binomial Scale (Theorem VI.1) -/

private lemma descPochhammer_smeval_eq_prod {R : Type*} [CommRing R] (a : R) (r : ℕ) :
    (descPochhammer ℤ r).smeval a = ∏ i ∈ Finset.range r, (a - (i : R)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero, ih,
      Finset.prod_range_succ]
    simp

private lemma ring_choose_succ_real (α : ℝ) (r : ℕ) :
    ((r + 1 : ℕ) : ℝ) * Ring.choose α (r + 1) = (α - (r : ℝ)) * Ring.choose α r := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, smul_eq_mul, smul_eq_mul,
    descPochhammer_smeval_eq_prod, descPochhammer_smeval_eq_prod, Finset.prod_range_succ,
    Nat.factorial_succ]
  push_cast
  have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
  have hrf : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  field_simp [hr1, hrf]

/-- Exact Taylor coefficients of `(1 - z / R)^α` at `0`:
`d^r/dz^r (1 - z / R)^α |_{z = 0} / r! = (-1)^r * choose α r * R^(-r)`. -/
theorem iteratedDeriv_one_sub_div_cpow_zero {R : ℝ} (hR : 0 < R) (α : ℝ) (r : ℕ) :
    iteratedDeriv r (fun z : ℂ ↦ (1 - z / (R : ℂ)) ^ (α : ℂ)) 0 / (r.factorial : ℂ) =
      ((-1 : ℂ) ^ r * (Ring.choose α r : ℂ)) * (R : ℂ) ^ (-(r : ℤ)) := by
  have hR' : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
  have hslit : ∀ z ∈ Metric.ball (0 : ℂ) R, 1 - z / (R : ℂ) ∈ slitPlane := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz; rw [mem_slitPlane_iff]; left
    simp only [sub_re, one_re, div_ofReal_re, sub_pos, div_lt_one hR]
    exact (re_le_norm z).trans_lt hz
  have hiter : ∀ k : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) R,
      iteratedDeriv k (fun w : ℂ ↦ (1 - w / (R : ℂ)) ^ (α : ℂ)) z =
        ((-1 : ℂ) ^ k * (∏ i ∈ Finset.range k, ((α : ℂ) - (i : ℂ))) * (R : ℂ) ^ (-(k : ℤ))) *
          (1 - z / (R : ℂ)) ^ (((α - (k : ℝ) : ℝ) : ℂ)) := by
    intro k
    induction k with
    | zero => intro z _; simp
    | succ k ih =>
      intro z hz
      rw [iteratedDeriv_succ, (Filter.eventuallyEq_of_mem
        (Metric.isOpen_ball.mem_nhds hz) ih).deriv_eq]
      have hd1 : HasDerivAt (fun w : ℂ ↦ 1 - w / (R : ℂ)) (-(1 / (R : ℂ))) z := by
        simpa [zero_sub] using (hasDerivAt_const z (1 : ℂ)).fun_sub
          ((hasDerivAt_id' z).div_const (R : ℂ))
      have hd2 := (hd1.cpow_const (c := (((α - (k : ℝ) : ℝ) : ℂ))) (hslit z hz)).const_mul
        ((-1 : ℂ) ^ k * (∏ i ∈ Finset.range k, ((α : ℂ) - (i : ℂ))) * (R : ℂ) ^ (-(k : ℤ)))
      have hzpow : (R : ℂ) ^ (-((k + 1 : ℕ) : ℤ)) = (R : ℂ) ^ (-(k : ℤ)) * (R : ℂ)⁻¹ := by
        push_cast; rw [neg_add, zpow_add₀ hR', zpow_neg_one]
      rw [hd2.deriv, show (((α - (k : ℝ) : ℝ) : ℂ) - 1) = (((α - ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ)) by
        push_cast; ring, Finset.prod_range_succ, pow_succ, hzpow]
      push_cast; ring
  have h0 := hiter r 0 (Metric.mem_ball_self hR)
  simp only [zero_div, sub_zero, one_cpow, mul_one] at h0
  rw [h0, Ring.choose_eq_smul, smul_eq_mul, descPochhammer_smeval_eq_prod]
  have hrf : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  field_simp [hrf]

/-- Exact Gamma-function representation of generalized binomial coefficients: for every `α : ℝ`
with `∀ m : ℕ, α ≠ m` and every `r : ℕ`,
`(-1)^r * choose α r = Γ(r - α) / (Γ(-α) * r!)`. -/
theorem neg_one_pow_mul_choose_eq_gamma_div {α : ℝ} (hα : ∀ m : ℕ, α ≠ m) (r : ℕ) :
    (-1 : ℝ) ^ r * Ring.choose α r =
      Real.Gamma ((r : ℝ) - α) / (Real.Gamma (-α) * (r.factorial : ℝ)) := by
  have hΓ_ne : Real.Gamma (-α) ≠ 0 := Real.Gamma_ne_zero fun m hm ↦ hα m (by linarith)
  induction r with
  | zero => simp [div_self hΓ_ne]
  | succ r ih =>
    have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hrf : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hch : Ring.choose α (r + 1) =
        (α - (r : ℝ)) / ((r + 1 : ℕ) : ℝ) * Ring.choose α r := by
      rw [div_mul_eq_mul_div, eq_div_iff hr1, mul_comm, ring_choose_succ_real]
    have hΓ_succ : Real.Gamma (((r + 1 : ℕ) : ℝ) - α) =
        ((r : ℝ) - α) * Real.Gamma ((r : ℝ) - α) := by
      rw [show ((r + 1 : ℕ) : ℝ) - α = ((r : ℝ) - α) + 1 by push_cast; ring,
        Real.Gamma_add_one (sub_ne_zero.mpr (hα r).symm)]
    rw [pow_succ, hch, hΓ_succ, Nat.factorial_succ]
    push_cast at hr1 ⊢
    calc
      (-1 : ℝ) ^ r * -1 * ((α - (r : ℝ)) / ((r : ℝ) + 1) * Ring.choose α r)
        = (((r : ℝ) - α) / ((r : ℝ) + 1)) * ((-1 : ℝ) ^ r * Ring.choose α r) := by ring
      _ = (((r : ℝ) - α) / ((r : ℝ) + 1)) *
            (Real.Gamma ((r : ℝ) - α) / (Real.Gamma (-α) * (r.factorial : ℝ))) := by rw [ih]
      _ = ((r : ℝ) - α) * Real.Gamma ((r : ℝ) - α) /
            (Real.Gamma (-α) * (((r : ℝ) + 1) * (r.factorial : ℝ))) := by
          field_simp [hΓ_ne, hrf, hr1]

private lemma gamma_add_nat_div_gamma {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.Gamma (x + (n : ℝ)) / Real.Gamma x = ∏ j ∈ Finset.range n, (x + (j : ℝ)) := by
  induction n with
  | zero => simp [div_self (Real.Gamma_pos_of_pos hx).ne']
  | succ n ih =>
    have hxn : 0 < x + (n : ℝ) := by positivity
    rw [show x + ((n + 1 : ℕ) : ℝ) = (x + (n : ℝ)) + 1 by push_cast; ring,
      Real.Gamma_add_one hxn.ne', mul_div_assoc, ih, Finset.prod_range_succ, mul_comm]

private lemma tendsto_add_const_div_id (a : ℝ) :
    Tendsto (fun x : ℝ ↦ (x + a) / x) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ ↦ 1 + a / x) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_nhds.div_atTop tendsto_id)
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  field_simp [hx.ne']

private lemma tendsto_gamma_add_int_div_gamma_mul_zpow (k : ℤ) :
    Tendsto (fun x : ℝ ↦ (Real.Gamma (x + (k : ℝ)) / Real.Gamma x) / x ^ k) atTop (𝓝 1) := by
  have hnat : ∀ n : ℕ,
      Tendsto (fun x : ℝ ↦ (Real.Gamma (x + (n : ℝ)) / Real.Gamma x) / x ^ n) atTop (𝓝 1) := by
    intro n
    have hprod : Tendsto (fun x : ℝ ↦ ∏ j ∈ Finset.range n, (1 + (j : ℝ) / x)) atTop (𝓝 1) := by
      induction n with
      | zero => simp
      | succ n ih =>
        have hterm : Tendsto (fun x : ℝ ↦ 1 + (n : ℝ) / x) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
            (tendsto_const_nhds.div_atTop tendsto_id)
        simpa [Finset.prod_range_succ] using ih.mul hterm
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hxpow : x ^ n = ∏ _j ∈ Finset.range n, x := by simp
    rw [gamma_add_nat_div_gamma hx n, hxpow, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by field_simp [hx.ne']
  cases k with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, Int.cast_natCast, zpow_natCast] using hnat n
  | negSucc n =>
    set m : ℕ := n + 1
    have h1 := (hnat m).comp (tendsto_id.atTop_add (tendsto_const_nhds (x := -(m : ℝ))))
    have h2 : Tendsto (fun x : ℝ ↦ ((x - (m : ℝ)) / x) ^ m) atTop (𝓝 1) := by
      simpa [sub_eq_add_neg] using (tendsto_add_const_div_id (-(m : ℝ))).pow m
    have hinv : Tendsto (fun x : ℝ ↦
        (((Real.Gamma ((x - (m : ℝ)) + (m : ℝ)) / Real.Gamma (x - (m : ℝ))) /
          (x - (m : ℝ)) ^ m) * ((x - (m : ℝ)) / x) ^ m)⁻¹) atTop (𝓝 1) := by
      simpa [Function.comp_def, sub_eq_add_neg] using (h1.mul h2).inv₀ (by norm_num)
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (m : ℝ)] with x hxm
    have hx : 0 < x := lt_of_le_of_lt (Nat.cast_nonneg m) hxm
    have hxu : 0 < x - (m : ℝ) := sub_pos.mpr hxm
    rw [show (Int.negSucc n : ℝ) = -(m : ℝ) by simp [m, Int.cast_negSucc],
      show x ^ (Int.negSucc n) = (x ^ m)⁻¹ by rw [zpow_negSucc],
      ← sub_eq_add_neg, sub_add_cancel, div_pow]
    have hΓx : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
    have hΓu : Real.Gamma (x - (m : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hxu).ne'
    have hxm' : (x - (m : ℝ)) ^ m ≠ 0 := pow_ne_zero m hxu.ne'
    have hxp' : x ^ m ≠ 0 := pow_ne_zero m hx.ne'
    field_simp [hΓx, hΓu, hxm', hxp']

private lemma tendsto_gamma_add_fract_div_gamma_rpow {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun y : ℝ ↦ (Real.Gamma (y + s) / Real.Gamma y) / y ^ s) atTop (𝓝 1) := by
  have hlo : Tendsto (fun y : ℝ ↦ (1 + s / y) ^ (s - 1)) atTop (𝓝 1) := by
    have hbase : Tendsto (fun y : ℝ ↦ 1 + s / y) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_nhds.div_atTop tendsto_id)
    simpa using hbase.rpow_const (Or.inl one_ne_zero)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hys : 0 < y + s := by linarith [hs.1]
    have hdiv := div_le_div_of_nonneg_right (Real.mul_rpow_le_Gamma_add_div_Gamma hy hs)
      (Real.rpow_pos_of_pos hy s).le
    refine le_trans ?_ hdiv
    have heq : (1 + s / y) ^ (s - 1) = (y * (y + s) ^ (s - 1)) / y ^ s := by
      rw [show 1 + s / y = (y + s) / y by field_simp [hy.ne'], Real.div_rpow hys.le hy.le,
        div_eq_mul_inv, div_eq_mul_inv, mul_comm (y : ℝ), mul_assoc]
      congr 1
      rw [← Real.rpow_neg hy.le, ← Real.rpow_neg hy.le]
      calc
        y ^ (-(s - 1)) = y ^ ((1 : ℝ) + -s) := by congr 1; ring
        _ = y ^ (1 : ℝ) * y ^ (-s) := Real.rpow_add hy 1 (-s)
        _ = y * y ^ (-s) := by rw [Real.rpow_one]
    exact heq.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact (div_le_one (Real.rpow_pos_of_pos hy s)).mpr (Real.Gamma_add_div_Gamma_le_rpow hy hs)

/-- **Standard algebraic binomial scale (Flajolet–Sedgewick Theorem VI.1)**: for every real `α`
not in `ℕ`,
`(-1)^r * choose α r ~ r^(-α - 1) / Γ(-α)` as `r → ∞`. -/
theorem binomialCoeff_isEquivalent_rpow_div_gamma {α : ℝ} (hα : ∀ m : ℕ, α ≠ m) :
    (fun r : ℕ ↦ (-1 : ℝ) ^ r * Ring.choose α r) ~[Filter.atTop]
      (fun r : ℕ ↦ (r : ℝ) ^ (-α - 1) / Real.Gamma (-α)) := by
  have hΓ_ne : Real.Gamma (-α) ≠ 0 := Real.Gamma_ne_zero fun m hm ↦ hα m (by linarith)
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  set k : ℤ := ⌊-α - 1⌋
  set s : ℝ := Int.fract (-α - 1)
  have hks : (k : ℝ) + s = -α - 1 := Int.floor_add_fract (-α - 1)
  have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hshift1 : Tendsto (fun r : ℕ ↦ (r : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hshiftk : Tendsto (fun r : ℕ ↦ (r : ℝ) + 1 + (k : ℝ)) atTop atTop :=
    hshift1.atTop_add tendsto_const_nhds
  have hf1 := (tendsto_gamma_add_fract_div_gamma_rpow hs).comp hshiftk
  have hf2 := (tendsto_gamma_add_int_div_gamma_mul_zpow k).comp hshift1
  have hrat_s : Tendsto (fun r : ℕ ↦ (((r : ℝ) + 1 + (k : ℝ)) / (r : ℝ)) ^ s) atTop (𝓝 1) := by
    have hbase : Tendsto (fun r : ℕ ↦ ((r : ℝ) + 1 + (k : ℝ)) / (r : ℝ)) atTop (𝓝 1) := by
      simpa [Function.comp_def, add_assoc] using
        (tendsto_add_const_div_id (1 + (k : ℝ))).comp tendsto_natCast_atTop_atTop
    simpa using hbase.rpow_const (Or.inl one_ne_zero)
  have hrat_k : Tendsto (fun r : ℕ ↦ (((r : ℝ) + 1) / (r : ℝ)) ^ k) atTop (𝓝 1) := by
    have hbase : Tendsto (fun r : ℕ ↦ ((r : ℝ) + 1) / (r : ℝ)) atTop (𝓝 1) :=
      (tendsto_add_const_div_id 1).comp tendsto_natCast_atTop_atTop
    simpa using hbase.zpow₀ k (Or.inl one_ne_zero)
  have hprod : Tendsto (fun r : ℕ ↦
      ((Real.Gamma (((r : ℝ) + 1 + (k : ℝ)) + s) / Real.Gamma ((r : ℝ) + 1 + (k : ℝ))) /
          ((r : ℝ) + 1 + (k : ℝ)) ^ s) *
      ((Real.Gamma (((r : ℝ) + 1) + (k : ℝ)) / Real.Gamma ((r : ℝ) + 1)) / ((r : ℝ) + 1) ^ k) *
      (((r : ℝ) + 1 + (k : ℝ)) / (r : ℝ)) ^ s *
      (((r : ℝ) + 1) / (r : ℝ)) ^ k) atTop (𝓝 1) := by
    simpa [Function.comp_def] using ((hf1.mul hf2).mul hrat_s).mul hrat_k
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hshiftk.eventually (eventually_gt_atTop 0)] with r hr hy
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  simp only [Pi.div_apply]
  rw [neg_one_pow_mul_choose_eq_gamma_div hα r, ← Real.Gamma_nat_eq_factorial r,
    show ((r : ℝ) + 1 + (k : ℝ)) + s = (r : ℝ) - α by linarith, ← hks, Real.rpow_add hr_pos,
    Real.rpow_intCast, Real.div_rpow hy.le hr_pos.le, div_zpow]
  have hΓy : Real.Gamma ((r : ℝ) + 1 + (k : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hy).ne'
  have hΓr1 : Real.Gamma ((r : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos hr1_pos).ne'
  have hys : ((r : ℝ) + 1 + (k : ℝ)) ^ s ≠ 0 := (Real.rpow_pos_of_pos hy s).ne'
  have hrs : (r : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos hr_pos s).ne'
  have hrk : (r : ℝ) ^ k ≠ 0 := zpow_ne_zero k hr_pos.ne'
  have hr1k : ((r : ℝ) + 1) ^ k ≠ 0 := zpow_ne_zero k hr1_pos.ne'
  field_simp [hΓ_ne, hΓy, hΓr1, hys, hrs, hrk, hr1k]

/-! ### 3. Big-Oh Transfer Theorem (Theorem VI.3) -/

private lemma cos_le_cos_of_mem_Icc_two_pi_sub {α θ : ℝ} (hα0 : 0 ≤ α) (hαpi : α ≤ Real.pi)
    (hθ : θ ∈ Set.Icc α (2 * Real.pi - α)) : Real.cos θ ≤ Real.cos α := by
  rcases le_total θ Real.pi with hle | hge
  · exact Real.strictAntiOn_cos.antitoneOn ⟨hα0, hαpi⟩ ⟨hα0.trans hθ.1, hle⟩ hθ.1
  · have hmem : 2 * Real.pi - θ ∈ Set.Icc 0 Real.pi := ⟨by linarith [hθ.2, hα0], by linarith⟩
    simpa [Real.cos_two_pi_sub] using
      Real.strictAntiOn_cos.antitoneOn ⟨hα0, hαpi⟩ hmem (by linarith [hθ.2])

private lemma rpow_le_max_endpoints {L M β x : ℝ} (hL : 0 < L) (hxL : L ≤ x) (hxM : x ≤ M) :
    x ^ β ≤ max (L ^ β) (M ^ β) := by
  rcases le_total 0 β with hβ | hβ
  · exact (Real.rpow_le_rpow (hL.le.trans hxL) hxM hβ).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos hL hxL hβ).trans (le_max_left _ _)

private lemma exp_kappa_mul_le_one_add {c L s : ℝ} (hc : 0 < c) (hL : 0 < L)
    (hs : s ∈ Set.Icc 0 L) : Real.exp (Real.log (1 + c * L) / L * s) ≤ 1 + c * s := by
  have h1cL : 0 < 1 + c * L := by positivity
  rcases hs.1.eq_or_lt with rfl | hs0
  · simp
  rcases hs.2.eq_or_lt with rfl | hsL
  · rw [div_mul_cancel₀ _ hL.ne', Real.exp_log h1cL]
  have h1cs : 0 < 1 + c * s := by nlinarith
  rw [← Real.log_le_log_iff (Real.exp_pos _) h1cs, Real.log_exp]
  have hconv := (strictConcaveOn_log_Ioi.2 (mem_Ioi.mpr zero_lt_one) (mem_Ioi.mpr h1cL)
    (ne_of_lt (by nlinarith)) (sub_pos.mpr ((div_lt_one hL).mpr hsL))
    (div_pos hs0 hL) (by ring : 1 - s / L + s / L = 1)).le
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hconv
  rw [show (1 - s / L) * 1 + s / L * (1 + c * L) = 1 + c * s by field_simp [hL.ne']; ring] at hconv
  linarith [show Real.log (1 + c * L) / L * s = s / L * Real.log (1 + c * L) by ring]

private lemma inv_one_sub_inv_pow_le_exp_three {r : ℕ} (hr : 2 ≤ r) :
    ((1 - (r : ℝ)⁻¹) ^ (r + 1))⁻¹ ≤ Real.exp 3 := by
  have hr2 : (2 : ℝ) ≤ r := Nat.cast_le.mpr hr
  have hr_pos : (0 : ℝ) < r := by positivity
  have hsub_pos : 0 < 1 - (r : ℝ)⁻¹ := by
    have : (r : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  have hbase : (1 - (r : ℝ)⁻¹)⁻¹ ≤ Real.exp (((r : ℝ) - 1)⁻¹) := by
    rw [show (1 - (r : ℝ)⁻¹)⁻¹ = ((r : ℝ) - 1)⁻¹ + 1 by
      field_simp [hr_pos.ne', (by linarith : (r : ℝ) - 1 ≠ 0)]; ring]
    exact Real.add_one_le_exp _
  calc
    ((1 - (r : ℝ)⁻¹) ^ (r + 1))⁻¹ = ((1 - (r : ℝ)⁻¹)⁻¹) ^ (r + 1) := by rw [inv_pow]
    _ ≤ (Real.exp (((r : ℝ) - 1)⁻¹)) ^ (r + 1) := by gcongr
    _ = Real.exp (((r + 1 : ℕ) : ℝ) * ((r : ℝ) - 1)⁻¹) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp 3 := Real.exp_le_exp.mpr <| by
      rw [mul_inv_le_iff₀ (by linarith : (0 : ℝ) < (r : ℝ) - 1)]; push_cast; linarith

private lemma ray_integral_bound {c L β : ℝ} (hc : 0 < c) (hL : 0 < L) {r : ℕ}
    (hr : 1 ≤ r) (hrL : (r : ℝ)⁻¹ < L) :
    ∫ s in (r : ℝ)⁻¹..L, s ^ β / (1 + c * s) ^ (r + 1) ≤
      (r : ℝ) ^ (-β - 1) *
        ∫ u in Set.Ioi (1 : ℝ), u ^ β * Real.exp (-(Real.log (1 + c * L) / L * u)) := by
  set κ : ℝ := Real.log (1 + c * L) / L
  have hκ_pos : 0 < κ := div_pos (Real.log_pos (by nlinarith)) hL
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have h1rL : (1 : ℝ) ≤ (r : ℝ) * L := by
    have := mul_lt_mul_of_pos_left hrL hr_pos
    rw [mul_inv_cancel₀ hr_pos.ne'] at this; exact this.le
  have hint_Ioi : IntegrableOn (fun u : ℝ ↦ u ^ β * Real.exp (-(κ * u))) (Set.Ioi 1) := by
    simpa [add_sub_cancel_right] using
      Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := β + 1) hκ_pos zero_lt_one
  have hstep1 : ∫ s in (r : ℝ)⁻¹..L, s ^ β / (1 + c * s) ^ (r + 1) ≤
      ∫ s in (r : ℝ)⁻¹..L, s ^ β * Real.exp (-(κ * (r : ℝ) * s)) := by
    refine intervalIntegral.integral_mono_on hrL.le ?_ ?_ fun s hs ↦ ?_
    · refine ContinuousOn.intervalIntegrable_of_Icc hrL.le ?_
      exact (ContinuousOn.rpow_const (continuousOn_id (s := Icc (r : ℝ)⁻¹ L)) fun _ hs ↦
        Or.inl ((inv_pos.mpr hr_pos).trans_le hs.1).ne').div
        ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow _) fun _ hs ↦
          pow_ne_zero _ (by nlinarith [hs.1, inv_pos.mpr hr_pos])
    · refine ContinuousOn.intervalIntegrable_of_Icc hrL.le ?_
      exact (ContinuousOn.rpow_const (continuousOn_id (s := Icc (r : ℝ)⁻¹ L)) fun _ hs ↦
        Or.inl ((inv_pos.mpr hr_pos).trans_le hs.1).ne').mul
        (Real.continuous_exp.comp_continuousOn (by fun_prop))
    · have hs_pos : 0 < s := (inv_pos.mpr hr_pos).trans_le hs.1
      have hexp_le : Real.exp (κ * (r : ℝ) * s) ≤ (1 + c * s) ^ (r + 1) := by
        have h1 := exp_kappa_mul_le_one_add hc hL ⟨hs_pos.le, hs.2⟩
        calc
          Real.exp (κ * (r : ℝ) * s) ≤ Real.exp (((r + 1 : ℕ) : ℝ) * (κ * s)) :=
            Real.exp_le_exp.mpr (by push_cast; nlinarith [hκ_pos, hs_pos])
          _ = (Real.exp (κ * s)) ^ (r + 1) := by rw [Real.exp_nat_mul]
          _ ≤ (1 + c * s) ^ (r + 1) := by gcongr
      rw [div_eq_mul_inv, Real.exp_neg]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.exp_pos _) hexp_le)
        (Real.rpow_nonneg hs_pos.le β)
  have hsub : ∫ s in (r : ℝ)⁻¹..L, s ^ β * Real.exp (-(κ * (r : ℝ) * s)) =
      (r : ℝ) ^ (-β - 1) * ∫ u in (1 : ℝ)..((r : ℝ) * L), u ^ β * Real.exp (-(κ * u)) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun u : ℝ ↦ (u / (r : ℝ)) ^ β * Real.exp (-(κ * u))) (a := (r : ℝ)⁻¹) (b := L)
      (c := (r : ℝ)) hr_pos.ne'
    have hlhs : (fun s : ℝ ↦ ((r : ℝ) * s / (r : ℝ)) ^ β * Real.exp (-(κ * ((r : ℝ) * s)))) =
        fun s : ℝ ↦ s ^ β * Real.exp (-(κ * (r : ℝ) * s)) := by
      ext s; rw [mul_div_cancel_left₀ s hr_pos.ne', mul_assoc]
    rw [hlhs, mul_inv_cancel₀ hr_pos.ne', smul_eq_mul] at hcomp
    rw [hcomp]
    have hcongr : ∫ u in (1 : ℝ)..((r : ℝ) * L), (u / (r : ℝ)) ^ β * Real.exp (-(κ * u)) =
        (r : ℝ) ^ (-β) * ∫ u in (1 : ℝ)..((r : ℝ) * L), u ^ β * Real.exp (-(κ * u)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le h1rL] at hu
      rw [Real.div_rpow (by linarith [hu.1]) hr_pos.le, div_eq_mul_inv, ← Real.rpow_neg hr_pos.le]
      ring
    rw [hcongr, ← mul_assoc]
    congr 1
    rw [← Real.rpow_neg_one (r : ℝ), ← Real.rpow_add hr_pos]
    ring_nf
  have htail : ∫ u in (1 : ℝ)..((r : ℝ) * L), u ^ β * Real.exp (-(κ * u)) ≤
      ∫ u in Set.Ioi (1 : ℝ), u ^ β * Real.exp (-(κ * u)) := by
    rw [intervalIntegral.integral_of_le h1rL]
    refine setIntegral_mono_set hint_Ioi ?_ (Ioc_subset_Ioi_self.eventuallySubset)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
    exact mul_nonneg (Real.rpow_nonneg (by linarith) β) (Real.exp_pos _).le
  exact hstep1.trans (hsub ▸ mul_le_mul_of_nonneg_left htail (Real.rpow_nonneg hr_pos.le _))

private lemma contDiffOn_ofReal_comp {f : ℝ → ℝ} {s : Set ℝ} (hf : ContDiffOn ℝ 1 f s) :
    ContDiffOn ℝ 1 (fun t : ℝ ↦ (f t : ℂ)) s :=
  (Complex.ofRealCLM.contDiff.of_le le_top).comp_contDiffOn hf

private def concat2 (γ δ : ℝ → ℂ) (b t : ℝ) : ℂ := if t ≤ b then γ t else δ t

private lemma concat2_mapsTo {γ δ : ℝ → ℂ} {S : Set ℂ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hm₁ : MapsTo γ (uIcc a b) S) (hm₂ : MapsTo δ (uIcc b c) S) :
    MapsTo (concat2 γ δ b) (uIcc a c) S := fun t ht ↦ by
  rw [uIcc_of_le (hab.trans hbc)] at ht
  by_cases h : t ≤ b
  · simpa [concat2, h] using hm₁ (uIcc_of_le hab ▸ ⟨ht.1, h⟩)
  · push Not at h; simpa [concat2, h.not_ge] using hm₂ (uIcc_of_le hbc ▸ ⟨h.le, ht.2⟩)

private def concat4 (γ₁ γ₂ γ₃ γ₄ : ℝ → ℂ) (t : ℝ) : ℂ :=
  concat2 γ₁ (concat2 γ₂ (concat2 γ₃ γ₄ 3) 2) 1 t

private lemma concat4_mapsTo {γ₁ γ₂ γ₃ γ₄ : ℝ → ℂ} {S : Set ℂ}
    (hm₁ : MapsTo γ₁ (uIcc 0 1) S) (hm₂ : MapsTo γ₂ (uIcc 1 2) S)
    (hm₃ : MapsTo γ₃ (uIcc 2 3) S) (hm₄ : MapsTo γ₄ (uIcc 3 4) S) :
    MapsTo (concat4 γ₁ γ₂ γ₃ γ₄) (uIcc 0 4) S :=
  concat2_mapsTo (by norm_num) (by norm_num) hm₁ <|
    concat2_mapsTo (by norm_num) (by norm_num) hm₂ <|
      concat2_mapsTo (by norm_num) (by norm_num) hm₃ hm₄

private lemma concat4_isPiecewiseC1On {γ₁ γ₂ γ₃ γ₄ : ℝ → ℂ}
    (hpc₁ : TauCeti.IsPiecewiseC1On γ₁ 0 1) (hpc₂ : TauCeti.IsPiecewiseC1On γ₂ 1 2)
    (hpc₃ : TauCeti.IsPiecewiseC1On γ₃ 2 3) (hpc₄ : TauCeti.IsPiecewiseC1On γ₄ 3 4)
    (hγ₁₂ : γ₁ 1 = γ₂ 1) (hγ₂₃ : γ₂ 2 = γ₃ 2) (hγ₃₄ : γ₃ 3 = γ₄ 3) :
    TauCeti.IsPiecewiseC1On (concat4 γ₁ γ₂ γ₃ γ₄) 0 4 := by
  have hpc₃₄ := hpc₃.if_le hpc₄ (by norm_num) (by norm_num) hγ₃₄
  have hpc₂₃₄ := hpc₂.if_le hpc₃₄ (by norm_num) (by norm_num) (by norm_num [concat2]; exact hγ₂₃)
  exact hpc₁.if_le hpc₂₃₄ (by norm_num) (by norm_num) (by norm_num [concat2]; exact hγ₁₂)

private lemma integral_four_piece_split {γ₁ γ₂ γ₃ γ₄ : ℝ → ℂ} {S : Set ℂ} {F : ℂ → ℂ}
    (hpc₁ : TauCeti.IsPiecewiseC1On γ₁ 0 1) (hpc₂ : TauCeti.IsPiecewiseC1On γ₂ 1 2)
    (hpc₃ : TauCeti.IsPiecewiseC1On γ₃ 2 3) (hpc₄ : TauCeti.IsPiecewiseC1On γ₄ 3 4)
    (hγ₂₃ : γ₂ 2 = γ₃ 2) (hγ₃₄ : γ₃ 3 = γ₄ 3) (hF : ContinuousOn F S)
    (hm₁ : MapsTo γ₁ (uIcc 0 1) S) (hm₂ : MapsTo γ₂ (uIcc 1 2) S)
    (hm₃ : MapsTo γ₃ (uIcc 2 3) S) (hm₄ : MapsTo γ₄ (uIcc 3 4) S) :
    ∫ t in (0 : ℝ)..4, deriv (concat4 γ₁ γ₂ γ₃ γ₄) t • F (concat4 γ₁ γ₂ γ₃ γ₄ t) =
      (∫ t in (0 : ℝ)..1, deriv γ₁ t • F (γ₁ t)) +
      ((∫ t in (1 : ℝ)..2, deriv γ₂ t • F (γ₂ t)) +
        ((∫ t in (2 : ℝ)..3, deriv γ₃ t • F (γ₃ t)) +
          ∫ t in (3 : ℝ)..4, deriv γ₄ t • F (γ₄ t))) := by
  have hpc₃₄ := hpc₃.if_le hpc₄ (by norm_num) (by norm_num) hγ₃₄
  have hpc₂₃₄ := hpc₂.if_le hpc₃₄ (by norm_num) (by norm_num) (by norm_num [concat2]; exact hγ₂₃)
  have hm₃₄ := concat2_mapsTo (by norm_num) (by norm_num) hm₃ hm₄
  have hm₂₃₄ := concat2_mapsTo (by norm_num) (by norm_num) hm₂ hm₃₄
  have h1 := TauCeti.Contour.intervalIntegral_deriv_smul_eq_add_of_eqOn
    (f := F) (b := 1) (γ := γ₁) (δ := concat2 γ₂ (concat2 γ₃ γ₄ 3) 2) (η := concat4 γ₁ γ₂ γ₃ γ₄)
    (fun t ht ↦ by rw [uIoo_of_le (by norm_num)] at ht; simp [concat4, concat2, ht.2.le])
    (fun t ht ↦ by rw [uIoo_of_le (by norm_num)] at ht; simp [concat4, concat2, ht.1.not_ge])
    (hpc₁.intervalIntegrable_deriv_smul_comp_of_mapsTo hF hm₁)
    (hpc₂₃₄.intervalIntegrable_deriv_smul_comp_of_mapsTo hF hm₂₃₄)
  have h2 := TauCeti.Contour.intervalIntegral_deriv_smul_eq_add_of_eqOn
    (f := F) (b := 2) (γ := γ₂) (δ := concat2 γ₃ γ₄ 3) (η := concat2 γ₂ (concat2 γ₃ γ₄ 3) 2)
    (fun t ht ↦ by rw [uIoo_of_le (by norm_num)] at ht; simp [concat2, ht.2.le])
    (fun t ht ↦ by rw [uIoo_of_le (by norm_num)] at ht; simp [concat2, ht.1.not_ge])
    (hpc₂.intervalIntegrable_deriv_smul_comp_of_mapsTo hF hm₂)
    (hpc₃₄.intervalIntegrable_deriv_smul_comp_of_mapsTo hF hm₃₄)
  have h3 := TauCeti.Contour.intervalIntegral_deriv_smul_eq_add_of_eqOn
    (f := F) (b := 3) (γ := γ₃) (δ := γ₄) (η := concat2 γ₃ γ₄ 3)
    (fun t ht ↦ by rw [uIoo_of_le (by norm_num)] at ht; simp [concat2, ht.2.le])
    (fun t ht ↦ by rw [uIoo_of_le (by norm_num)] at ht; simp [concat2, ht.1.not_ge])
    (hpc₃.intervalIntegrable_deriv_smul_comp_of_mapsTo hF hm₃)
    (hpc₄.intervalIntegrable_deriv_smul_comp_of_mapsTo hF hm₄)
  rw [h1, h2, h3]

private lemma integral_inv_eq_log_sub_log_of_re_pos {a b : ℝ} {γ : ℝ → ℂ} (hab : a ≤ b)
    (hcont : ContinuousOn γ (uIcc a b)) (hdiff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ γ t)
    (hdcont : ContinuousOn (deriv γ) (Icc a b)) (hre : ∀ t ∈ Icc a b, 0 < (γ t).re) :
    ∫ t in a..b, deriv γ t • (γ t)⁻¹ = Complex.log (γ b) - Complex.log (γ a) := by
  have hftc := TauCeti.Contour.integral_index_eq_log_sub_log (γ := γ) (h := γ)
    (a := a) (b := b) (s := 0) hab (uIcc_of_le hab ▸ hcont) hdiff hdcont
    (fun t ht ↦ by rw [sub_zero, mem_slitPlane_iff]; exact Or.inl (hre t ht))
    (eqOn_refl _ _) rfl rfl
  simpa only [sub_zero, smul_eq_mul, mul_comm] using hftc

private lemma outer_arc_point_geom {η φ φ' L ρ θ₀ θ : ℝ} (hφ : 0 < φ) (hφpi : φ < Real.pi / 2)
    (hcos_lt : Real.cos φ' < Real.cos φ) (hL_pos : 0 < L) (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1 + η)
    (hθ₀_pos : 0 < θ₀) (hθ₀_le_pi : θ₀ ≤ Real.pi)
    (hpolar : (ρ : ℂ) * exp ((θ₀ : ℂ) * I) = 1 + (L : ℂ) * exp ((φ' : ℂ) * I))
    (hre_z₀ : ρ * Real.cos θ₀ - 1 = L * Real.cos φ')
    (hθ_mem : θ ∈ Icc θ₀ (2 * Real.pi - θ₀)) :
    let w : ℂ := (ρ : ℂ) * exp ((θ : ℂ) * I)
    w ∈ deltaDomain 1 η φ ∧ L ≤ ‖1 - w‖ ∧ ‖1 - w‖ ≤ 1 + ρ ∧ ‖w‖ = ρ := by
  intro w
  have hcos_le : Real.cos θ ≤ Real.cos θ₀ :=
    cos_le_cos_of_mem_Icc_two_pi_sub hθ₀_pos.le hθ₀_le_pi hθ_mem
  have hnorm_eq : ‖w‖ = ρ := by
    simp only [w, norm_mul, Complex.norm_of_nonneg hρ_pos.le, norm_exp_ofReal_mul_I, mul_one]
  have hsq_eq : ∀ α : ℝ,
      ‖(ρ : ℂ) * exp ((α : ℂ) * I) - 1‖ ^ 2 = ρ ^ 2 - 2 * ρ * Real.cos α + 1 := fun α ↦ by
    have hre : ((ρ : ℂ) * exp ((α : ℂ) * I) - 1).re = ρ * Real.cos α - 1 := by
      simp [exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    have him : ((ρ : ℂ) * exp ((α : ℂ) * I) - 1).im = ρ * Real.sin α := by
      simp [exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    rw [Complex.sq_norm, normSq_apply, hre, him]
    linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq α
  have hL_sq : L ^ 2 = ρ ^ 2 - 2 * ρ * Real.cos θ₀ + 1 := by
    rw [← hsq_eq θ₀, hpolar, add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hL_pos.le,
      norm_exp_ofReal_mul_I, mul_one]
  have hge_L : L ≤ ‖w - 1‖ := by
    have hsq : L ^ 2 ≤ ‖w - 1‖ ^ 2 := by
      dsimp only [w]; rw [hL_sq, hsq_eq θ]; nlinarith [hcos_le, hρ_pos]
    nlinarith [norm_nonneg (w - 1), hL_pos]
  have hle_sum : ‖1 - w‖ ≤ 1 + ρ :=
    (norm_sub_le 1 w).trans (by rw [norm_one, hnorm_eq])
  have hmem : w ∈ deltaDomain 1 η φ := by
    rw [mem_deltaDomain_iff_re_lt hφ.le (by linarith [Real.pi_pos])]
    refine ⟨hnorm_eq.symm ▸ hρ_lt, ?_⟩
    have hre_w : (w - (1 : ℂ)).re = ρ * Real.cos θ - 1 := by
      simp [w, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    have hcos_φ_pos : 0 < Real.cos φ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφpi⟩
    calc
      (w - (1 : ℂ)).re = ρ * Real.cos θ - 1 := hre_w
      _ ≤ ρ * Real.cos θ₀ - 1 := by nlinarith [hcos_le, hρ_pos]
      _ = L * Real.cos φ' := hre_z₀
      _ < L * Real.cos φ := by nlinarith [hcos_lt, hL_pos]
      _ ≤ ‖w - 1‖ * Real.cos φ := by gcongr
      _ = Real.cos φ * ‖w - 1‖ := mul_comm _ _
  exact ⟨hmem, (norm_sub_rev 1 w).symm ▸ hge_L, hle_sum, hnorm_eq⟩

private lemma inner_arc_point_geom {η φ φ' L ε ψ : ℝ} (hφ : 0 ≤ φ) (hφ_le_pi : φ ≤ Real.pi)
    (hφ'_pos : 0 < φ') (hφ'_le_pi : φ' ≤ Real.pi) (hcos_lt : Real.cos φ' < Real.cos φ)
    (hL_lt_η : L < η) (hε_pos : 0 < ε) (hε_lt_L : ε < L) (hε_lt_half : ε < 1 / 2)
    (hneg_ψ : -ψ ∈ Icc φ' (2 * Real.pi - φ')) :
    let w : ℂ := 1 + (ε : ℂ) * exp ((ψ : ℂ) * I)
    w ∈ deltaDomain 1 η φ ∧ 1 - ε ≤ ‖w‖ ∧ 0 < w.re ∧ ‖1 - w‖ = ε := by
  intro w
  have hcos_le : Real.cos ψ ≤ Real.cos φ' := by
    rw [← Real.cos_neg]
    exact cos_le_cos_of_mem_Icc_two_pi_sub hφ'_pos.le hφ'_le_pi hneg_ψ
  have hre_eq : w.re = 1 + ε * Real.cos ψ := by
    simp [w, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  have hsub_norm : ‖w - 1‖ = ε := by
    rw [show w - 1 = (ε : ℂ) * exp ((ψ : ℂ) * I) by simp [w], norm_mul,
      Complex.norm_of_nonneg hε_pos.le, norm_exp_ofReal_mul_I, mul_one]
  have hre_ge : 1 - ε ≤ w.re := by rw [hre_eq]; nlinarith [Real.neg_one_le_cos ψ, hε_pos]
  have hmem : w ∈ deltaDomain 1 η φ := by
    rw [mem_deltaDomain_iff_re_lt hφ hφ_le_pi]
    refine ⟨?_, ?_⟩
    · calc
        ‖w‖ ≤ ‖(1 : ℂ)‖ + ‖w - 1‖ := by
          simpa [add_sub_cancel] using norm_add_le (1 : ℂ) (w - 1)
        _ = 1 + ε := by rw [norm_one, hsub_norm]
        _ < 1 + η := by linarith
    · simp only [ofReal_one, sub_re, one_re, hre_eq, add_sub_cancel_left, hsub_norm]
      nlinarith
  exact ⟨hmem, hre_ge.trans (re_le_norm w), by linarith, (norm_sub_rev 1 w).trans hsub_norm⟩

private lemma ray_point_geom {η φ φ' α L s : ℝ} (hφ : 0 ≤ φ) (hφ_le_pi : φ ≤ Real.pi)
    (hcos_pos : 0 < Real.cos φ') (hcos_lt : Real.cos φ' < Real.cos φ)
    (hcos_eq : Real.cos α = Real.cos φ') (hL_lt_η : L < η) (hs_pos : 0 < s) (hs_le : s ≤ L) :
    let w : ℂ := 1 + (s : ℂ) * exp ((α : ℂ) * I)
    w ∈ deltaDomain 1 η φ ∧ 1 + s * Real.cos φ' ≤ ‖w‖ ∧ 0 < w.re ∧ ‖1 - w‖ = s := by
  intro w
  have hre_eq : w.re = 1 + s * Real.cos φ' := by
    simp [w, exp_mul_I, ← ofReal_cos, ← ofReal_sin, hcos_eq]
  have hsub_norm : ‖w - 1‖ = s := by
    rw [show w - 1 = (s : ℂ) * exp ((α : ℂ) * I) by simp [w], norm_mul,
      Complex.norm_of_nonneg hs_pos.le, norm_exp_ofReal_mul_I, mul_one]
  have hmem : w ∈ deltaDomain 1 η φ := by
    rw [mem_deltaDomain_iff_re_lt hφ hφ_le_pi]
    refine ⟨?_, ?_⟩
    · calc
        ‖w‖ ≤ ‖(1 : ℂ)‖ + ‖w - 1‖ := by
          simpa [add_sub_cancel] using norm_add_le (1 : ℂ) (w - 1)
        _ = 1 + s := by rw [norm_one, hsub_norm]
        _ < 1 + η := by linarith
    · simp only [ofReal_one, sub_re, one_re, hre_eq, add_sub_cancel_left, hsub_norm]
      nlinarith
  exact ⟨hmem, hre_eq ▸ re_le_norm w, by rw [hre_eq]; positivity,
    (norm_sub_rev 1 w).trans hsub_norm⟩

private lemma ray_piece_bound {η φ φ' β C L : ℝ} {g : ℂ → ℂ} {r : ℕ}
    {a b : ℝ} {γ : ℝ → ℂ} {s : ℝ → ℝ}
    (hC : 0 ≤ C) (hcos_pos : 0 < Real.cos φ') (hL_pos : 0 < L) (hr1 : 1 ≤ r)
    (hrL : (r : ℝ)⁻¹ < L) (hab : a ≤ b)
    (hbound : ∀ z ∈ deltaDomain 1 η φ, ‖g z‖ ≤ C * ‖1 - z‖ ^ β)
    (hint : IntervalIntegrable (fun t ↦ deriv γ t • (g (γ t) / (γ t) ^ (r + 1))) volume a b)
    (hs_cont : ContinuousOn s (Icc a b)) (hs_mem : ∀ t ∈ Icc a b, s t ∈ Icc (r : ℝ)⁻¹ L)
    (hgeom : ∀ t ∈ Icc a b, γ t ∈ deltaDomain 1 η φ ∧
      1 + s t * Real.cos φ' ≤ ‖γ t‖ ∧ ‖1 - γ t‖ = s t)
    (hd_norm : ∀ t ∈ Icc a b, ‖deriv γ t‖ = L - (r : ℝ)⁻¹)
    (hchange : (L - (r : ℝ)⁻¹) * ∫ t in a..b, (s t) ^ β / (1 + Real.cos φ' * s t) ^ (r + 1) =
      ∫ u in (r : ℝ)⁻¹..L, u ^ β / (1 + Real.cos φ' * u) ^ (r + 1)) :
    ‖∫ t in a..b, deriv γ t • (g (γ t) / (γ t) ^ (r + 1))‖ ≤
      C * (∫ u in Set.Ioi (1 : ℝ),
        u ^ β * Real.exp (-(Real.log (1 + Real.cos φ' * L) / L * u))) *
        (r : ℝ) ^ (-β - 1) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hε_pos : (0 : ℝ) < (r : ℝ)⁻¹ := inv_pos.mpr hr_pos
  have hnorm_le := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun t ↦ deriv γ t • (g (γ t) / (γ t) ^ (r + 1))) hab
  have hmono : ∫ t in a..b, ‖deriv γ t • (g (γ t) / (γ t) ^ (r + 1))‖ ≤
      ∫ t in a..b, (L - (r : ℝ)⁻¹) *
        (C * (s t) ^ β / (1 + Real.cos φ' * s t) ^ (r + 1)) := by
    refine intervalIntegral.integral_mono_on hab hint.norm ?_ fun t ht ↦ ?_
    · refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
      exact continuousOn_const.mul ((continuousOn_const.mul
        (hs_cont.rpow_const fun t ht ↦ Or.inl (hε_pos.trans_le (hs_mem t ht).1).ne')).div
        ((continuousOn_const.add (continuousOn_const.mul hs_cont)).pow _) fun t ht ↦
          pow_ne_zero _ (by nlinarith [(hs_mem t ht).1, hε_pos, hcos_pos]))
    · obtain ⟨hmem, hge, h1sub⟩ := hgeom t ht
      have hs_pos : 0 < s t := hε_pos.trans_le (hs_mem t ht).1
      have hden_pos : 0 < 1 + s t * Real.cos φ' := by positivity
      rw [norm_smul, norm_div, norm_pow, hd_norm t ht, mul_comm (Real.cos φ')]
      have hg_le := hbound _ hmem
      rw [h1sub] at hg_le
      gcongr
  have hfactor : ∫ t in a..b, (L - (r : ℝ)⁻¹) *
        (C * (s t) ^ β / (1 + Real.cos φ' * s t) ^ (r + 1)) =
      C * ((L - (r : ℝ)⁻¹) *
        ∫ t in a..b, (s t) ^ β / (1 + Real.cos φ' * s t) ^ (r + 1)) := by
    rw [← mul_assoc, mul_comm C, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  calc
    ‖∫ t in a..b, deriv γ t • (g (γ t) / (γ t) ^ (r + 1))‖
      ≤ C * ∫ u in (r : ℝ)⁻¹..L, u ^ β / (1 + Real.cos φ' * u) ^ (r + 1) := by
        rw [← hchange, ← hfactor]; exact hnorm_le.trans hmono
    _ ≤ C * ((r : ℝ) ^ (-β - 1) *
          ∫ u in Set.Ioi (1 : ℝ),
            u ^ β * Real.exp (-(Real.log (1 + Real.cos φ' * L) / L * u))) :=
        mul_le_mul_of_nonneg_left (ray_integral_bound hcos_pos hL_pos hr1 hrL) hC
    _ = C * (∫ u in Set.Ioi (1 : ℝ),
          u ^ β * Real.exp (-(Real.log (1 + Real.cos φ' * L) / L * u))) *
          (r : ℝ) ^ (-β - 1) := by ring

private lemma hankel_outer_bound {η φ β C L ρ θ₀ : ℝ} {g : ℂ → ℂ} {r : ℕ} {γ₁ : ℝ → ℂ}
    (hC : 0 ≤ C) (hL_pos : 0 < L) (hρ_pos : 0 < ρ) (hθ₀_pos : 0 < θ₀)
    (hθ₀_lt_half : θ₀ < Real.pi / 2)
    (hbound : ∀ z ∈ deltaDomain 1 η φ, ‖g z‖ ≤ C * ‖1 - z‖ ^ β)
    (houter : (ρ ^ r)⁻¹ ≤ (r : ℝ) ^ (-β - 1))
    (h₁_geom : ∀ t ∈ Icc (0 : ℝ) 1,
      γ₁ t ∈ deltaDomain 1 η φ ∧ L ≤ ‖1 - γ₁ t‖ ∧ ‖1 - γ₁ t‖ ≤ 1 + ρ ∧ ‖γ₁ t‖ = ρ)
    (hdγ₁ : ∀ t : ℝ, deriv γ₁ t = ((2 * Real.pi - 2 * θ₀ : ℝ) : ℂ) * I * γ₁ t) :
    ‖∫ t in (0 : ℝ)..1, deriv γ₁ t • (g (γ₁ t) / (γ₁ t) ^ (r + 1))‖ ≤
      2 * Real.pi * C * max (L ^ β) ((1 + ρ) ^ β) * (r : ℝ) ^ (-β - 1) := by
  set K₁ : ℝ := max (L ^ β) ((1 + ρ) ^ β)
  have hK₁_nn : 0 ≤ K₁ := (Real.rpow_nonneg hL_pos.le β).trans (le_max_left _ _)
  have hpt : ∀ t ∈ Ioc (0 : ℝ) 1,
      ‖deriv γ₁ t • (g (γ₁ t) / (γ₁ t) ^ (r + 1))‖ ≤ 2 * Real.pi * C * K₁ * (ρ ^ r)⁻¹ := by
    intro t ht
    obtain ⟨hmem, hgeL, hleSum, hnorm⟩ := h₁_geom t ⟨ht.1.le, ht.2⟩
    have hd_norm : ‖deriv γ₁ t‖ ≤ 2 * Real.pi * ρ := by
      rw [hdγ₁ t, norm_mul, norm_mul, norm_I, mul_one,
        Complex.norm_of_nonneg (by linarith [hθ₀_lt_half, Real.pi_pos]), hnorm]
      nlinarith [hθ₀_pos, hρ_pos]
    have hg_le : ‖g (γ₁ t)‖ ≤ C * K₁ := (hbound _ hmem).trans
      (mul_le_mul_of_nonneg_left (rpow_le_max_endpoints hL_pos hgeL hleSum) hC)
    rw [norm_smul, norm_div, norm_pow, hnorm]
    calc
      ‖deriv γ₁ t‖ * (‖g (γ₁ t)‖ / ρ ^ (r + 1))
        ≤ (2 * Real.pi * ρ) * ((C * K₁) / ρ ^ (r + 1)) := by gcongr
      _ = 2 * Real.pi * C * K₁ * (ρ ^ r)⁻¹ := by rw [pow_succ']; field_simp [hρ_pos.ne']
  calc
    ‖∫ t in (0 : ℝ)..1, deriv γ₁ t • (g (γ₁ t) / (γ₁ t) ^ (r + 1))‖
      ≤ (2 * Real.pi * C * K₁ * (ρ ^ r)⁻¹) * |1 - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
          rw [uIoc_of_le zero_le_one] at ht; exact hpt t ht
    _ = 2 * Real.pi * C * K₁ * (ρ ^ r)⁻¹ := by norm_num
    _ ≤ 2 * Real.pi * C * K₁ * (r : ℝ) ^ (-β - 1) := by
      exact mul_le_mul_of_nonneg_left houter (mul_nonneg (mul_nonneg (by positivity) hC) hK₁_nn)

private lemma hankel_inner_bound {η φ φ' β C : ℝ} {g : ℂ → ℂ} {r : ℕ} {γ₃ : ℝ → ℂ}
    (hC : 0 ≤ C) (hφ'_pos : 0 < φ') (hφ'_lt_half : φ' < Real.pi / 2) (hr2 : 2 ≤ r)
    (hbound : ∀ z ∈ deltaDomain 1 η φ, ‖g z‖ ≤ C * ‖1 - z‖ ^ β)
    (h₃_geom : ∀ t ∈ Icc (2 : ℝ) 3,
      γ₃ t ∈ deltaDomain 1 η φ ∧ 1 - (r : ℝ)⁻¹ ≤ ‖γ₃ t‖ ∧ 0 < (γ₃ t).re ∧
        ‖1 - γ₃ t‖ = (r : ℝ)⁻¹)
    (hdγ₃ : ∀ t : ℝ, deriv γ₃ t =
      (((r : ℝ)⁻¹ : ℝ) : ℂ) * (-(((2 * Real.pi - 2 * φ' : ℝ) : ℂ) * I)) *
        exp (((-φ' - (t - 2) * (2 * Real.pi - 2 * φ') : ℝ) : ℂ) * I)) :
    ‖∫ t in (2 : ℝ)..3, deriv γ₃ t • (g (γ₃ t) / (γ₃ t) ^ (r + 1))‖ ≤
      2 * Real.pi * C * Real.exp 3 * (r : ℝ) ^ (-β - 1) := by
  have hr_pos : (0 : ℝ) < r := by positivity
  have hε_pos : (0 : ℝ) < (r : ℝ)⁻¹ := inv_pos.mpr hr_pos
  have h1ε_pos : (0 : ℝ) < 1 - (r : ℝ)⁻¹ := by
    have h2r : (2 : ℝ) ≤ r := Nat.cast_le.mpr hr2
    have : (r : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) h2r
    linarith
  have hpt : ∀ t ∈ Ioc (2 : ℝ) 3,
      ‖deriv γ₃ t • (g (γ₃ t) / (γ₃ t) ^ (r + 1))‖ ≤
        2 * Real.pi * C * Real.exp 3 * (r : ℝ) ^ (-β - 1) := by
    intro t ht
    obtain ⟨hmem, hnorm_ge, _, h1sub⟩ := h₃_geom t ⟨ht.1.le, ht.2⟩
    have hd_norm : ‖deriv γ₃ t‖ ≤ 2 * Real.pi * (r : ℝ)⁻¹ := by
      rw [hdγ₃ t, norm_mul, norm_mul, norm_neg, norm_mul, norm_I, mul_one,
        Complex.norm_of_nonneg hε_pos.le,
        Complex.norm_of_nonneg (by linarith [hφ'_lt_half, Real.pi_pos]),
        norm_exp_ofReal_mul_I, mul_one]
      nlinarith [hφ'_pos, hε_pos]
    have hg_le : ‖g (γ₃ t)‖ ≤ C * (r : ℝ) ^ (-β) := by
      have := hbound _ hmem
      rwa [h1sub, Real.inv_rpow hr_pos.le, ← Real.rpow_neg hr_pos.le] at this
    have hden_le : (‖γ₃ t‖ ^ (r + 1))⁻¹ ≤ Real.exp 3 :=
      (inv_anti₀ (pow_pos h1ε_pos _) (pow_le_pow_left₀ h1ε_pos.le hnorm_ge _)).trans
        (inv_one_sub_inv_pow_le_exp_three hr2)
    rw [norm_smul, norm_div, norm_pow, div_eq_mul_inv]
    calc
      ‖deriv γ₃ t‖ * (‖g (γ₃ t)‖ * (‖γ₃ t‖ ^ (r + 1))⁻¹)
        ≤ (2 * Real.pi * (r : ℝ)⁻¹) * ((C * (r : ℝ) ^ (-β)) * Real.exp 3) := by gcongr
      _ = 2 * Real.pi * C * Real.exp 3 * ((r : ℝ) ^ (-β) * (r : ℝ)⁻¹) := by ring
      _ = 2 * Real.pi * C * Real.exp 3 * (r : ℝ) ^ (-β - 1) := by
        congr 1; rw [← Real.rpow_neg_one (r : ℝ), ← Real.rpow_add hr_pos, sub_eq_add_neg]
  calc
    ‖∫ t in (2 : ℝ)..3, deriv γ₃ t • (g (γ₃ t) / (γ₃ t) ^ (r + 1))‖
      ≤ (2 * Real.pi * C * Real.exp 3 * (r : ℝ) ^ (-β - 1)) * |3 - 2| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
          rw [uIoc_of_le (by norm_num)] at ht; exact hpt t ht
    _ = 2 * Real.pi * C * Real.exp 3 * (r : ℝ) ^ (-β - 1) := by norm_num

private lemma hankel_winding_eq_one {η φ ρ θ₀ : ℝ} {γ₁ γ₂ γ₃ γ₄ : ℝ → ℂ}
    (hpc₁ : TauCeti.IsPiecewiseC1On γ₁ 0 1) (hpc₂ : TauCeti.IsPiecewiseC1On γ₂ 1 2)
    (hpc₃ : TauCeti.IsPiecewiseC1On γ₃ 2 3) (hpc₄ : TauCeti.IsPiecewiseC1On γ₄ 3 4)
    (hγ₁₂ : γ₁ 1 = γ₂ 1) (hγ₂₃ : γ₂ 2 = γ₃ 2) (hγ₃₄ : γ₃ 3 = γ₄ 3)
    (hm₁ : MapsTo γ₁ (uIcc 0 1) (deltaDomain 1 η φ \ {0}))
    (hm₂ : MapsTo γ₂ (uIcc 1 2) (deltaDomain 1 η φ \ {0}))
    (hm₃ : MapsTo γ₃ (uIcc 2 3) (deltaDomain 1 η φ \ {0}))
    (hm₄ : MapsTo γ₄ (uIcc 3 4) (deltaDomain 1 η φ \ {0}))
    (hdγ₁ : ∀ t : ℝ, deriv γ₁ t = ((2 * Real.pi - 2 * θ₀ : ℝ) : ℂ) * I * γ₁ t)
    (hI₂ : ∫ t in (1 : ℝ)..2, deriv γ₂ t • (γ₂ t)⁻¹ = Complex.log (γ₂ 2) - Complex.log (γ₂ 1))
    (hI₃ : ∫ t in (2 : ℝ)..3, deriv γ₃ t • (γ₃ t)⁻¹ = Complex.log (γ₃ 3) - Complex.log (γ₃ 2))
    (hI₄ : ∫ t in (3 : ℝ)..4, deriv γ₄ t • (γ₄ t)⁻¹ = Complex.log (γ₄ 4) - Complex.log (γ₄ 3))
    (hlog_end : Complex.log (γ₄ 4) = (Real.log ρ : ℂ) + (θ₀ : ℂ) * I)
    (hlog_join : Complex.log (γ₁ 1) = (Real.log ρ : ℂ) + (-(θ₀ : ℂ)) * I) :
    TauCeti.Contour.windingNumber (concat4 γ₁ γ₂ γ₃ γ₄) 0 4 0 = 1 := by
  have hpc := concat4_isPiecewiseC1On hpc₁ hpc₂ hpc₃ hpc₄ hγ₁₂ hγ₂₃ hγ₃₄
  have hγ_ne : ∀ t ∈ uIcc (0 : ℝ) 4, concat4 γ₁ γ₂ γ₃ γ₄ t ≠ 0 := fun t ht ↦
    (concat4_mapsTo hm₁ hm₂ hm₃ hm₄ ht).2
  have hint_inv := TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hpc.continuousOn hγ_ne
    hpc.intervalIntegrable_deriv
  have hrew : (∫ t in (0 : ℝ)..4, (concat4 γ₁ γ₂ γ₃ γ₄ t - 0)⁻¹ * deriv (concat4 γ₁ γ₂ γ₃ γ₄) t) =
      ∫ t in (0 : ℝ)..4, deriv (concat4 γ₁ γ₂ γ₃ γ₄) t • (concat4 γ₁ γ₂ γ₃ γ₄ t)⁻¹ :=
    intervalIntegral.integral_congr fun _ _ ↦ by simp [smul_eq_mul, mul_comm]
  rw [TauCeti.Contour.windingNumber_eq_integral_of_avoidance hpc.continuousOn hγ_ne hint_inv, hrew]
  have hsplit_inv := integral_four_piece_split hpc₁ hpc₂ hpc₃ hpc₄ hγ₂₃ hγ₃₄
    (S := deltaDomain 1 η φ \ {0}) (F := fun z : ℂ ↦ z⁻¹)
    (continuousOn_id.inv₀ fun _ hz ↦ hz.2) hm₁ hm₂ hm₃ hm₄
  have hI₁ : ∫ t in (0 : ℝ)..1, deriv γ₁ t • (γ₁ t)⁻¹ = ((2 * Real.pi - 2 * θ₀ : ℝ) : ℂ) * I := by
    rw [intervalIntegral.integral_congr fun t ht ↦ by
      rw [hdγ₁ t, smul_eq_mul, mul_assoc, mul_inv_cancel₀ (hm₁ ht).2, mul_one],
      intervalIntegral.integral_const]
    simp
  rw [hsplit_inv, hI₁, hI₂, hI₃, hI₄, hγ₂₃, hγ₃₄, ← hγ₁₂, hlog_end, hlog_join,
    show ((2 * Real.pi - 2 * θ₀ : ℝ) : ℂ) * I +
      ((Complex.log (γ₃ 2) - ((Real.log ρ : ℂ) + -(θ₀ : ℂ) * I)) +
        ((Complex.log (γ₄ 3) - Complex.log (γ₃ 2)) +
          (((Real.log ρ : ℂ) + (θ₀ : ℂ) * I) - Complex.log (γ₄ 3)))) =
      2 * (Real.pi : ℂ) * I by push_cast; ring, inv_mul_cancel₀]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

private lemma hankel_four_piece_norm_bound {η φ φ' β C L ρ : ℝ} {g : ℂ → ℂ} {r : ℕ}
    {γ₁ γ₂ γ₃ γ₄ : ℝ → ℂ}
    (hpc₁ : TauCeti.IsPiecewiseC1On γ₁ 0 1) (hpc₂ : TauCeti.IsPiecewiseC1On γ₂ 1 2)
    (hpc₃ : TauCeti.IsPiecewiseC1On γ₃ 2 3) (hpc₄ : TauCeti.IsPiecewiseC1On γ₄ 3 4)
    (hγ₂₃ : γ₂ 2 = γ₃ 2) (hγ₃₄ : γ₃ 3 = γ₄ 3)
    (hg : DifferentiableOn ℂ g (deltaDomain 1 η φ))
    (hm₁ : MapsTo γ₁ (uIcc 0 1) (deltaDomain 1 η φ \ {0}))
    (hm₂ : MapsTo γ₂ (uIcc 1 2) (deltaDomain 1 η φ \ {0}))
    (hm₃ : MapsTo γ₃ (uIcc 2 3) (deltaDomain 1 η φ \ {0}))
    (hm₄ : MapsTo γ₄ (uIcc 3 4) (deltaDomain 1 η φ \ {0}))
    (hB₁ : ‖∫ t in (0 : ℝ)..1, deriv γ₁ t • (g (γ₁ t) / (γ₁ t) ^ (r + 1))‖ ≤
      2 * Real.pi * C * max (L ^ β) ((1 + ρ) ^ β) * (r : ℝ) ^ (-β - 1))
    (hB₂ : ‖∫ t in (1 : ℝ)..2, deriv γ₂ t • (g (γ₂ t) / (γ₂ t) ^ (r + 1))‖ ≤
      C * (∫ u in Set.Ioi (1 : ℝ),
        u ^ β * Real.exp (-(Real.log (1 + Real.cos φ' * L) / L * u))) * (r : ℝ) ^ (-β - 1))
    (hB₃ : ‖∫ t in (2 : ℝ)..3, deriv γ₃ t • (g (γ₃ t) / (γ₃ t) ^ (r + 1))‖ ≤
      2 * Real.pi * C * Real.exp 3 * (r : ℝ) ^ (-β - 1))
    (hB₄ : ‖∫ t in (3 : ℝ)..4, deriv γ₄ t • (g (γ₄ t) / (γ₄ t) ^ (r + 1))‖ ≤
      C * (∫ u in Set.Ioi (1 : ℝ),
        u ^ β * Real.exp (-(Real.log (1 + Real.cos φ' * L) / L * u))) * (r : ℝ) ^ (-β - 1)) :
    ‖∫ t in (0 : ℝ)..4, deriv (concat4 γ₁ γ₂ γ₃ γ₄) t •
        (g (concat4 γ₁ γ₂ γ₃ γ₄ t) / (concat4 γ₁ γ₂ γ₃ γ₄ t) ^ (r + 1))‖ ≤
      (2 * Real.pi * C * max (L ^ β) ((1 + ρ) ^ β) +
        2 * C * (∫ u in Set.Ioi (1 : ℝ),
          u ^ β * Real.exp (-(Real.log (1 + Real.cos φ' * L) / L * u))) +
        2 * Real.pi * C * Real.exp 3) * (r : ℝ) ^ (-β - 1) := by
  have hF_cont : ContinuousOn (fun z : ℂ ↦ g z / z ^ (r + 1)) (deltaDomain 1 η φ \ {0}) :=
    (hg.continuousOn.mono sdiff_subset).div (continuousOn_id.pow _) fun _ hz ↦ pow_ne_zero _ hz.2
  rw [integral_four_piece_split hpc₁ hpc₂ hpc₃ hpc₄ hγ₂₃ hγ₃₄ hF_cont hm₁ hm₂ hm₃ hm₄]
  set I₁ := ∫ t in (0 : ℝ)..1, deriv γ₁ t • (g (γ₁ t) / (γ₁ t) ^ (r + 1))
  set I₂ := ∫ t in (1 : ℝ)..2, deriv γ₂ t • (g (γ₂ t) / (γ₂ t) ^ (r + 1))
  set I₃ := ∫ t in (2 : ℝ)..3, deriv γ₃ t • (g (γ₃ t) / (γ₃ t) ^ (r + 1))
  set I₄ := ∫ t in (3 : ℝ)..4, deriv γ₄ t • (g (γ₄ t) / (γ₄ t) ^ (r + 1))
  have htri : ‖I₁ + (I₂ + (I₃ + I₄))‖ ≤ ‖I₁‖ + (‖I₂‖ + (‖I₃‖ + ‖I₄‖)) :=
    (norm_add_le I₁ _).trans
      (by gcongr; exact (norm_add_le I₂ _).trans (by gcongr; exact norm_add_le I₃ I₄))
  linarith [htri, hB₁, hB₂, hB₃, hB₄]

private lemma mapsTo_of_re_pos {a b η φ : ℝ} {γ : ℝ → ℂ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, γ t ∈ deltaDomain 1 η φ ∧ 0 < (γ t).re) :
    MapsTo γ (uIcc a b) (deltaDomain 1 η φ \ {0}) := fun t ht ↦ by
  rw [uIcc_of_le hab] at ht
  exact ⟨(h t ht).1, fun h0 ↦ by
    rw [mem_singleton_iff] at h0; have := (h t ht).2; simp [h0] at this⟩

private lemma hankel_ray_bounds {η φ φ' β C L : ℝ} {g : ℂ → ℂ} {r : ℕ}
    (hφ : 0 < φ) (hφ_le_pi : φ ≤ Real.pi) (hφ'_pos : 0 < φ') (hφ'_lt_half : φ' < Real.pi / 2)
    (hcos_φ'_lt : Real.cos φ' < Real.cos φ) (hC : 0 ≤ C) (hL_pos : 0 < L) (hL_lt_η : L < η)
    (hg : DifferentiableOn ℂ g (deltaDomain 1 η φ))
    (hbound : ∀ z ∈ deltaDomain 1 η φ, ‖g z‖ ≤ C * ‖1 - z‖ ^ β)
    (hr2 : 2 ≤ r) (hrL : (r : ℝ)⁻¹ < L) :
    let ε : ℝ := (r : ℝ)⁻¹
    let γ₂ : ℝ → ℂ := fun t ↦ 1 + ((L - (t - 1) * (L - ε) : ℝ) : ℂ) * exp (((-φ' : ℝ) : ℂ) * I)
    let γ₄ : ℝ → ℂ := fun t ↦ 1 + ((ε + (t - 3) * (L - ε) : ℝ) : ℂ) * exp ((φ' : ℂ) * I)
    TauCeti.IsPiecewiseC1On γ₂ 1 2 ∧ TauCeti.IsPiecewiseC1On γ₄ 3 4 ∧
    MapsTo γ₂ (uIcc 1 2) (deltaDomain 1 η φ \ {0}) ∧
    MapsTo γ₄ (uIcc 3 4) (deltaDomain 1 η φ \ {0}) ∧
    (∫ t in (1 : ℝ)..2, deriv γ₂ t • (γ₂ t)⁻¹ = Complex.log (γ₂ 2) - Complex.log (γ₂ 1)) ∧
    (∫ t in (3 : ℝ)..4, deriv γ₄ t • (γ₄ t)⁻¹ = Complex.log (γ₄ 4) - Complex.log (γ₄ 3)) ∧
    ‖∫ t in (1 : ℝ)..2, deriv γ₂ t • (g (γ₂ t) / (γ₂ t) ^ (r + 1))‖ ≤
      C * (∫ u in Set.Ioi (1 : ℝ),
        u ^ β * Real.exp (-(Real.log (1 + Real.cos φ' * L) / L * u))) * (r : ℝ) ^ (-β - 1) ∧
    ‖∫ t in (3 : ℝ)..4, deriv γ₄ t • (g (γ₄ t) / (γ₄ t) ^ (r + 1))‖ ≤
      C * (∫ u in Set.Ioi (1 : ℝ),
        u ^ β * Real.exp (-(Real.log (1 + Real.cos φ' * L) / L * u))) * (r : ℝ) ^ (-β - 1) := by
  intro ε γ₂ γ₄
  have hε_pos : 0 < ε := inv_pos.mpr (by positivity)
  have hcos_φ'_pos : 0 < Real.cos φ' :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ'_lt_half⟩
  have hpc₂ : TauCeti.IsPiecewiseC1On γ₂ 1 2 := .of_contDiffOn <|
    contDiffOn_const.add ((contDiffOn_ofReal_comp (by fun_prop)).mul contDiffOn_const)
  have hpc₄ : TauCeti.IsPiecewiseC1On γ₄ 3 4 := .of_contDiffOn <|
    contDiffOn_const.add ((contDiffOn_ofReal_comp (by fun_prop)).mul contDiffOn_const)
  have h₂_geom : ∀ t ∈ Icc (1 : ℝ) 2,
      γ₂ t ∈ deltaDomain 1 η φ ∧ 1 + (L - (t - 1) * (L - ε)) * Real.cos φ' ≤ ‖γ₂ t‖ ∧
      0 < (γ₂ t).re ∧ ‖1 - γ₂ t‖ = L - (t - 1) * (L - ε) := fun t ht ↦
    ray_point_geom hφ.le hφ_le_pi hcos_φ'_pos hcos_φ'_lt (Real.cos_neg φ') hL_lt_η
      (by nlinarith [ht.2, hrL, hε_pos]) (by nlinarith [ht.1, hrL])
  have h₄_geom : ∀ t ∈ Icc (3 : ℝ) 4,
      γ₄ t ∈ deltaDomain 1 η φ ∧ 1 + (ε + (t - 3) * (L - ε)) * Real.cos φ' ≤ ‖γ₄ t‖ ∧
      0 < (γ₄ t).re ∧ ‖1 - γ₄ t‖ = ε + (t - 3) * (L - ε) := fun t ht ↦
    ray_point_geom hφ.le hφ_le_pi hcos_φ'_pos hcos_φ'_lt rfl hL_lt_η
      (by nlinarith [ht.1, hrL, hε_pos]) (by nlinarith [ht.2, hrL])
  have hγ₂_m := mapsTo_of_re_pos (by norm_num) fun t ht ↦ ⟨(h₂_geom t ht).1, (h₂_geom t ht).2.2.1⟩
  have hγ₄_m := mapsTo_of_re_pos (by norm_num) fun t ht ↦ ⟨(h₄_geom t ht).1, (h₄_geom t ht).2.2.1⟩
  have hdiff₂ : ∀ t : ℝ, HasDerivAt γ₂ (-(((L - ε : ℝ) : ℂ) * exp (((-φ' : ℝ) : ℂ) * I))) t :=
    fun t ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ L - (x - 1) * (L - ε)) (-(L - ε)) t := by
        simpa using (hasDerivAt_const t L).fun_sub
          (((hasDerivAt_id' t).sub_const 1).mul_const (L - ε))
      convert (hasDerivAt_const t (1 : ℂ)).fun_add
        (h1.ofReal_comp.mul_const (exp (((-φ' : ℝ) : ℂ) * I))) using 1
      push_cast; ring
  have hdiff₄ : ∀ t : ℝ, HasDerivAt γ₄ (((L - ε : ℝ) : ℂ) * exp ((φ' : ℂ) * I)) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ ε + (x - 3) * (L - ε)) (L - ε) t := by
      simpa using (hasDerivAt_const t ε).fun_add
        (((hasDerivAt_id' t).sub_const 3).mul_const (L - ε))
    convert (hasDerivAt_const t (1 : ℂ)).fun_add
      (h1.ofReal_comp.mul_const (exp ((φ' : ℂ) * I))) using 1
    ring
  have hdγ₂ : ∀ t : ℝ, deriv γ₂ t = -(((L - ε : ℝ) : ℂ) * exp (((-φ' : ℝ) : ℂ) * I)) :=
    fun t ↦ (hdiff₂ t).deriv
  have hdγ₄ : ∀ t : ℝ, deriv γ₄ t = ((L - ε : ℝ) : ℂ) * exp ((φ' : ℂ) * I) :=
    fun t ↦ (hdiff₄ t).deriv
  have hF_cont : ContinuousOn (fun z : ℂ ↦ g z / z ^ (r + 1)) (deltaDomain 1 η φ \ {0}) :=
    (hg.continuousOn.mono sdiff_subset).div (continuousOn_id.pow _) fun _ hz ↦ pow_ne_zero _ hz.2
  refine ⟨hpc₂, hpc₄, hγ₂_m, hγ₄_m, ?_, ?_, ?_, ?_⟩
  · exact integral_inv_eq_log_sub_log_of_re_pos (by norm_num) hpc₂.continuousOn
      (fun t _ ↦ (hdiff₂ t).differentiableAt)
      (by rw [funext hdγ₂]; exact continuousOn_const) fun t ht ↦ (h₂_geom t ht).2.2.1
  · exact integral_inv_eq_log_sub_log_of_re_pos (by norm_num) hpc₄.continuousOn
      (fun t _ ↦ (hdiff₄ t).differentiableAt)
      (by rw [funext hdγ₄]; exact continuousOn_const) fun t ht ↦ (h₄_geom t ht).2.2.1
  · exact ray_piece_bound hC hcos_φ'_pos hL_pos (by omega) hrL (by norm_num) hbound
      (hpc₂.intervalIntegrable_deriv_smul_comp_of_mapsTo hF_cont hγ₂_m)
      (s := fun t ↦ L - (t - 1) * (L - ε)) (by fun_prop)
      (fun t ht ↦ ⟨by nlinarith [ht.2, hrL], by nlinarith [ht.1, hrL]⟩)
      (fun t ht ↦ ⟨(h₂_geom t ht).1, (h₂_geom t ht).2.1, (h₂_geom t ht).2.2.2⟩)
      (fun t _ ↦ by
        rw [hdγ₂ t, norm_neg, norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr hrL.le),
          norm_exp_ofReal_mul_I, mul_one])
      (by
        have hsub := intervalIntegral.integral_comp_mul_add
          (f := fun s : ℝ ↦ s ^ β / (1 + Real.cos φ' * s) ^ (r + 1))
          (a := (1 : ℝ)) (b := 2) (c := -(L - ε)) (d := L + (L - ε))
          (neg_ne_zero.mpr (sub_pos.mpr hrL).ne')
        simp_rw [show ∀ t : ℝ, -(L - ε) * t + (L + (L - ε)) = L - (t - 1) * (L - ε) from
          fun _ ↦ by ring] at hsub
        rw [show L - (1 - 1) * (L - ε) = L by ring, show L - (2 - 1) * (L - ε) = ε by ring,
          intervalIntegral.integral_symm ε L, smul_eq_mul, inv_neg, neg_mul, mul_neg,
          neg_neg] at hsub
        rw [hsub, ← mul_assoc, mul_inv_cancel₀ (sub_pos.mpr hrL).ne', one_mul])
  · exact ray_piece_bound hC hcos_φ'_pos hL_pos (by omega) hrL (by norm_num) hbound
      (hpc₄.intervalIntegrable_deriv_smul_comp_of_mapsTo hF_cont hγ₄_m)
      (s := fun t ↦ ε + (t - 3) * (L - ε)) (by fun_prop)
      (fun t ht ↦ ⟨by nlinarith [ht.1, hrL], by nlinarith [ht.2, hrL]⟩)
      (fun t ht ↦ ⟨(h₄_geom t ht).1, (h₄_geom t ht).2.1, (h₄_geom t ht).2.2.2⟩)
      (fun t _ ↦ by
        rw [hdγ₄ t, norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr hrL.le),
          norm_exp_ofReal_mul_I, mul_one])
      (by
        have hsub := intervalIntegral.integral_comp_mul_add
          (f := fun s : ℝ ↦ s ^ β / (1 + Real.cos φ' * s) ^ (r + 1))
          (a := (3 : ℝ)) (b := 4) (c := L - ε) (d := ε - 3 * (L - ε)) (sub_pos.mpr hrL).ne'
        simp_rw [show ∀ t : ℝ, (L - ε) * t + (ε - 3 * (L - ε)) = ε + (t - 3) * (L - ε) from
          fun _ ↦ by ring] at hsub
        rw [show ε + (3 - 3) * (L - ε) = ε by ring, show ε + (4 - 3) * (L - ε) = L by ring,
          smul_eq_mul] at hsub
        rw [hsub, ← mul_assoc, mul_inv_cancel₀ (sub_pos.mpr hrL).ne', one_mul])

private lemma hankel_coeff_bound {η φ φ' β C L ρ θ₀ : ℝ} {g : ℂ → ℂ} {r : ℕ}
    (hφ : 0 < φ) (hφpi : φ < Real.pi / 2) (hφ_lt_φ' : φ < φ') (hφ'_lt_half : φ' < Real.pi / 2)
    (hC : 0 ≤ C) (hL_pos : 0 < L) (hL_le_half : L ≤ 1 / 2) (hL_lt_η : L < η)
    (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1 + η) (hθ₀_pos : 0 < θ₀) (hθ₀_lt_half : θ₀ < Real.pi / 2)
    (hpolar : (ρ : ℂ) * exp ((θ₀ : ℂ) * I) = 1 + (L : ℂ) * exp ((φ' : ℂ) * I))
    (hre_z₀ : ρ * Real.cos θ₀ - 1 = L * Real.cos φ')
    (hconj : (ρ : ℂ) * exp (((2 * Real.pi - θ₀ : ℝ) : ℂ) * I) =
      1 + (L : ℂ) * exp (((-φ' : ℝ) : ℂ) * I))
    (hlog_z₀ : Complex.log (1 + (L : ℂ) * exp ((φ' : ℂ) * I)) =
      (Real.log ρ : ℂ) + (θ₀ : ℂ) * I)
    (hlog_conj : Complex.log (1 + (L : ℂ) * exp (((-φ' : ℝ) : ℂ) * I)) =
      (Real.log ρ : ℂ) + (-(θ₀ : ℂ)) * I)
    (hg : DifferentiableOn ℂ g (deltaDomain 1 η φ))
    (hbound : ∀ z ∈ deltaDomain 1 η φ, ‖g z‖ ≤ C * ‖1 - z‖ ^ β)
    (hr2 : 2 ≤ r) (hrL : (r : ℝ)⁻¹ < L) (houter : (ρ ^ r)⁻¹ ≤ (r : ℝ) ^ (-β - 1)) :
    ‖iteratedDeriv r g 0 / (r.factorial : ℂ)‖ ≤
      ((2 * Real.pi)⁻¹ *
        (2 * Real.pi * C * max (L ^ β) ((1 + ρ) ^ β) +
          2 * C * (∫ u in Set.Ioi (1 : ℝ),
            u ^ β * Real.exp (-(Real.log (1 + Real.cos φ' * L) / L * u))) +
          2 * Real.pi * C * Real.exp 3)) * (r : ℝ) ^ (-β - 1) := by
  have hφ'_pos : 0 < φ' := hφ.trans hφ_lt_φ'
  have hφ_le_pi : φ ≤ Real.pi := by linarith [Real.pi_pos]
  have hφ'_le_pi : φ' ≤ Real.pi := by linarith [Real.pi_pos]
  have hθ₀_le_pi : θ₀ ≤ Real.pi := by linarith [Real.pi_pos]
  have hcos_φ'_lt : Real.cos φ' < Real.cos φ :=
    Real.strictAntiOn_cos ⟨hφ.le, hφ_le_pi⟩ ⟨hφ'_pos.le, hφ'_le_pi⟩ hφ_lt_φ'
  set ε : ℝ := (r : ℝ)⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr (by positivity)
  have hε_lt_half : ε < 1 / 2 := hrL.trans_le hL_le_half
  let γ₁ : ℝ → ℂ := fun t ↦ (ρ : ℂ) * exp (((θ₀ + t * (2 * Real.pi - 2 * θ₀) : ℝ) : ℂ) * I)
  let γ₂ : ℝ → ℂ := fun t ↦ 1 + ((L - (t - 1) * (L - ε) : ℝ) : ℂ) * exp (((-φ' : ℝ) : ℂ) * I)
  let γ₃ : ℝ → ℂ := fun t ↦
    1 + (ε : ℂ) * exp (((-φ' - (t - 2) * (2 * Real.pi - 2 * φ') : ℝ) : ℂ) * I)
  let γ₄ : ℝ → ℂ := fun t ↦ 1 + ((ε + (t - 3) * (L - ε) : ℝ) : ℂ) * exp ((φ' : ℂ) * I)
  obtain ⟨hpc₂, hpc₄, hγ₂_m, hγ₄_m, hI₂, hI₄, hB₂, hB₄⟩ := hankel_ray_bounds hφ hφ_le_pi
    hφ'_pos hφ'_lt_half hcos_φ'_lt hC hL_pos hL_lt_η hg hbound hr2 hrL
  have hγ₁_1 : γ₁ 1 = γ₂ 1 := by
    simp only [γ₁, γ₂, one_mul, sub_self, zero_mul, sub_zero]
    rw [show θ₀ + (2 * Real.pi - 2 * θ₀) = 2 * Real.pi - θ₀ by ring, hconj]
  have hγ₂_2 : γ₂ 2 = γ₃ 2 := by
    simp only [γ₂, γ₃, sub_self, zero_mul, sub_zero]; congr 2; push_cast; ring
  have hγ₃_3 : γ₃ 3 = γ₄ 3 := by
    simp only [γ₃, γ₄, show (3 : ℝ) - 2 = 1 by norm_num, one_mul, sub_self, zero_mul, add_zero]
    congr 2
    rw [show ((-φ' - (2 * Real.pi - 2 * φ') : ℝ) : ℂ) * I = (φ' : ℂ) * I - 2 * Real.pi * I by
      push_cast; ring, exp_sub, exp_two_pi_mul_I, div_one]
  have hγ₄_4 : γ₄ 4 = 1 + (L : ℂ) * exp ((φ' : ℂ) * I) := by
    simp only [γ₄]; congr 2; push_cast; ring
  have hclosed : concat4 γ₁ γ₂ γ₃ γ₄ 0 = concat4 γ₁ γ₂ γ₃ γ₄ 4 := by
    rw [show concat4 γ₁ γ₂ γ₃ γ₄ 0 = γ₁ 0 by simp [concat4, concat2],
      show concat4 γ₁ γ₂ γ₃ γ₄ 4 = γ₄ 4 by norm_num [concat4, concat2],
      show γ₁ 0 = _ by simpa [γ₁] using hpolar, hγ₄_4]
  have hpc₁ : TauCeti.IsPiecewiseC1On γ₁ 0 1 := .of_contDiffOn <|
    contDiffOn_const.mul ((contDiffOn_ofReal_comp (by fun_prop)).mul contDiffOn_const).cexp
  have hpc₃ : TauCeti.IsPiecewiseC1On γ₃ 2 3 := .of_contDiffOn <|
    contDiffOn_const.add
      (contDiffOn_const.mul ((contDiffOn_ofReal_comp (by fun_prop)).mul contDiffOn_const).cexp)
  have hpc := concat4_isPiecewiseC1On hpc₁ hpc₂ hpc₃ hpc₄ hγ₁_1 hγ₂_2 hγ₃_3
  have h₁_geom : ∀ t ∈ Icc (0 : ℝ) 1,
      γ₁ t ∈ deltaDomain 1 η φ ∧ L ≤ ‖1 - γ₁ t‖ ∧ ‖1 - γ₁ t‖ ≤ 1 + ρ ∧ ‖γ₁ t‖ = ρ := fun t ht ↦
    outer_arc_point_geom hφ hφpi hcos_φ'_lt hL_pos hρ_pos hρ_lt hθ₀_pos hθ₀_le_pi hpolar
      hre_z₀ ⟨by nlinarith [ht.1, hθ₀_lt_half, Real.pi_pos],
              by nlinarith [ht.2, hθ₀_lt_half, Real.pi_pos]⟩
  have h₃_geom : ∀ t ∈ Icc (2 : ℝ) 3,
      γ₃ t ∈ deltaDomain 1 η φ ∧ 1 - ε ≤ ‖γ₃ t‖ ∧ 0 < (γ₃ t).re ∧ ‖1 - γ₃ t‖ = ε := fun t ht ↦
    inner_arc_point_geom hφ.le hφ_le_pi hφ'_pos hφ'_le_pi hcos_φ'_lt hL_lt_η hε_pos hrL hε_lt_half
      ⟨by nlinarith [ht.1, hφ'_lt_half, Real.pi_pos],
       by nlinarith [ht.2, hφ'_lt_half, Real.pi_pos]⟩
  have hγ₁_m : MapsTo γ₁ (uIcc 0 1) (deltaDomain 1 η φ \ {0}) := fun t ht ↦ by
    rw [uIcc_of_le (by norm_num)] at ht
    exact ⟨(h₁_geom t ht).1, norm_pos_iff.mp ((h₁_geom t ht).2.2.2.symm ▸ hρ_pos)⟩
  have hγ₃_m := mapsTo_of_re_pos (by norm_num) fun t ht ↦ ⟨(h₃_geom t ht).1, (h₃_geom t ht).2.2.1⟩
  have hγ_m := concat4_mapsTo hγ₁_m hγ₂_m hγ₃_m hγ₄_m
  have hdγ₁ : ∀ t : ℝ, deriv γ₁ t = ((2 * Real.pi - 2 * θ₀ : ℝ) : ℂ) * I * γ₁ t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ θ₀ + x * (2 * Real.pi - 2 * θ₀))
        (2 * Real.pi - 2 * θ₀) t := by
      simpa using (hasDerivAt_const t θ₀).fun_add
        ((hasDerivAt_id' t).mul_const (2 * Real.pi - 2 * θ₀))
    rw [((h1.ofReal_comp.mul_const I).cexp.const_mul (ρ : ℂ)).deriv]; dsimp only [γ₁]; ring
  have hdiff₃ : ∀ t : ℝ, HasDerivAt γ₃
      ((ε : ℂ) * (-(((2 * Real.pi - 2 * φ' : ℝ) : ℂ) * I)) *
        exp (((-φ' - (t - 2) * (2 * Real.pi - 2 * φ') : ℝ) : ℂ) * I)) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -φ' - (x - 2) * (2 * Real.pi - 2 * φ'))
        (-(2 * Real.pi - 2 * φ')) t := by
      simpa using (hasDerivAt_const t (-φ')).fun_sub
        (((hasDerivAt_id' t).sub_const 2).mul_const (2 * Real.pi - 2 * φ'))
    convert (hasDerivAt_const t (1 : ℂ)).fun_add
      ((h1.ofReal_comp.mul_const I).cexp.const_mul (ε : ℂ)) using 1
    push_cast; ring
  have hdγ₃ : ∀ t : ℝ, deriv γ₃ t =
      (ε : ℂ) * (-(((2 * Real.pi - 2 * φ' : ℝ) : ℂ) * I)) *
        exp (((-φ' - (t - 2) * (2 * Real.pi - 2 * φ') : ℝ) : ℂ) * I) := fun t ↦ (hdiff₃ t).deriv
  have hwind : TauCeti.Contour.windingNumber (concat4 γ₁ γ₂ γ₃ γ₄) 0 4 0 = 1 :=
    hankel_winding_eq_one hpc₁ hpc₂ hpc₃ hpc₄ hγ₁_1 hγ₂_2 hγ₃_3 hγ₁_m hγ₂_m hγ₃_m hγ₄_m hdγ₁
      hI₂ (integral_inv_eq_log_sub_log_of_re_pos (by norm_num) hpc₃.continuousOn
        (fun t _ ↦ (hdiff₃ t).differentiableAt)
        (by rw [funext hdγ₃]; fun_prop) fun t ht ↦ (h₃_geom t ht).2.2.1) hI₄
      (hγ₄_4.symm ▸ hlog_z₀) (by rw [hγ₁_1]; simpa [γ₂] using hlog_conj)
  have hcif := TauCeti.Contour.cauchyIntegralFormula_iteratedDeriv_starConvex
    (starConvex_zero_deltaDomain zero_lt_one hφ.le hφpi) isOpen_deltaDomain hg hpc
    (fun t ht ↦ (hγ_m ht).1) hclosed (fun t ht ↦ (hγ_m ht).2) r
  rw [hwind, mul_one] at hcif; simp only [sub_zero] at hcif
  have hB₁ := hankel_outer_bound hC hL_pos hρ_pos hθ₀_pos hθ₀_lt_half hbound houter h₁_geom hdγ₁
  have hB₃ := hankel_inner_bound hC hφ'_pos hφ'_lt_half hr2 hbound h₃_geom hdγ₃
  have hsum_bound := hankel_four_piece_norm_bound hpc₁ hpc₂ hpc₃ hpc₄ hγ₂_2 hγ₃_3 hg
    hγ₁_m hγ₂_m hγ₃_m hγ₄_m hB₁ hB₂ hB₃ hB₄
  have hnorm_cif : 2 * Real.pi * ‖iteratedDeriv r g 0 / (r.factorial : ℂ)‖ =
      ‖∫ t in (0 : ℝ)..4, deriv (concat4 γ₁ γ₂ γ₃ γ₄) t •
        (g (concat4 γ₁ γ₂ γ₃ γ₄ t) / (concat4 γ₁ γ₂ γ₃ γ₄ t) ^ (r + 1))‖ := by
    rw [hcif, norm_mul, norm_mul, norm_mul, norm_ofNat, Complex.norm_of_nonneg Real.pi_pos.le,
      norm_I, mul_one]
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [← inv_mul_cancel_left₀ h2pi.ne' ‖iteratedDeriv r g 0 / (r.factorial : ℂ)‖, hnorm_cif,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum_bound (inv_pos.mpr h2pi).le

private lemma singularityTransfer_bigO_one {η φ β C : ℝ} {g : ℂ → ℂ}
    (hη : 0 < η) (hφ : 0 < φ) (hφpi : φ < Real.pi / 2)
    (hC : 0 ≤ C) (hg : DifferentiableOn ℂ g (deltaDomain 1 η φ))
    (hbound : ∀ z ∈ deltaDomain 1 η φ, ‖g z‖ ≤ C * ‖1 - z‖ ^ β) :
    ∃ M > 0, ∀ᶠ r : ℕ in Filter.atTop,
      ‖iteratedDeriv r g 0 / (r.factorial : ℂ)‖ ≤ M * (r : ℝ) ^ (-β - 1) := by
  set φ' : ℝ := (φ + Real.pi / 2) / 2
  have hφ_lt_φ' : φ < φ' := by dsimp [φ']; linarith
  have hφ'_lt_half : φ' < Real.pi / 2 := by dsimp [φ']; linarith
  have hφ'_pos : 0 < φ' := hφ.trans hφ_lt_φ'
  have hcos_φ'_pos : 0 < Real.cos φ' :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ'_lt_half⟩
  have hsin_φ'_pos : 0 < Real.sin φ' :=
    Real.sin_pos_of_pos_of_lt_pi hφ'_pos (by linarith [Real.pi_pos])
  set L : ℝ := min (η / 2) (1 / 2)
  have hL_pos : 0 < L := lt_min (half_pos hη) (by norm_num)
  have hL_le_half : L ≤ 1 / 2 := min_le_right _ _
  have hL_lt_η : L < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  set z₀ : ℂ := 1 + (L : ℂ) * exp ((φ' : ℂ) * I)
  set ρ : ℝ := ‖z₀‖
  set θ₀ : ℝ := z₀.arg
  have hz₀_re : z₀.re = 1 + L * Real.cos φ' := by simp [z₀, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  have hz₀_im : z₀.im = L * Real.sin φ' := by simp [z₀, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  have hz₀_re_gt_one : 1 < z₀.re := by rw [hz₀_re]; nlinarith
  have hz₀_im_pos : 0 < z₀.im := by rw [hz₀_im]; positivity
  have hρ_gt_one : 1 < ρ := hz₀_re_gt_one.trans_le (re_le_norm z₀)
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ_gt_one
  have hρ_lt : ρ < 1 + η := by
    have htri := norm_add_le (1 : ℂ) ((L : ℂ) * exp ((φ' : ℂ) * I))
    rw [norm_one, norm_mul, Complex.norm_of_nonneg hL_pos.le,
      norm_exp_ofReal_mul_I, mul_one] at htri
    linarith
  have hθ₀_pos : 0 < θ₀ := lt_of_le_of_ne (arg_nonneg_iff.mpr hz₀_im_pos.le) fun h ↦
    hz₀_im_pos.ne' (arg_eq_zero_iff.mp h.symm).2
  have hθ₀_lt_half : θ₀ < Real.pi / 2 :=
    arg_lt_pi_div_two_iff.mpr (.inl (zero_lt_one.trans hz₀_re_gt_one))
  have hz₀_polar : (ρ : ℂ) * exp ((θ₀ : ℂ) * I) = z₀ := norm_mul_exp_arg_mul_I z₀
  have hre_z₀ : ρ * Real.cos θ₀ - 1 = L * Real.cos φ' := by
    have h1 := norm_mul_cos_arg z₀; dsimp [ρ, θ₀]; rw [h1, hz₀_re]; ring
  have hconj_z₀ : starRingEnd ℂ z₀ = 1 + (L : ℂ) * exp (((-φ' : ℝ) : ℂ) * I) := by
    simp only [z₀, map_add, map_one, map_mul, conj_ofReal, ← exp_conj, conj_I, mul_neg,
      ofReal_neg, neg_mul]
  have hz₀_conj : (ρ : ℂ) * exp (((2 * Real.pi - θ₀ : ℝ) : ℂ) * I) =
      1 + (L : ℂ) * exp (((-φ' : ℝ) : ℂ) * I) := by
    rw [show ((2 * Real.pi - θ₀ : ℝ) : ℂ) * I = (-(θ₀ : ℂ) * I) + 2 * Real.pi * I by
      push_cast; ring, exp_add, exp_two_pi_mul_I, mul_one, ← hconj_z₀, ← hz₀_polar]
    simp only [map_mul, conj_ofReal, ← exp_conj, conj_I, mul_neg, neg_mul]
  have hlog_z₀_conj : Complex.log (1 + (L : ℂ) * exp (((-φ' : ℝ) : ℂ) * I)) =
      (Real.log ρ : ℂ) + (-(θ₀ : ℂ)) * I := by
    rw [← hconj_z₀]
    have hne : z₀.arg ≠ Real.pi := by dsimp [θ₀] at hθ₀_lt_half; linarith [Real.pi_pos]
    exact Complex.ext (by simp [Complex.log_re, ρ]) (by simp [Complex.log_im, arg_conj, hne, θ₀])
  have hlog_z₀ : Complex.log z₀ = (Real.log ρ : ℂ) + (θ₀ : ℂ) * I :=
    Complex.ext (by simp [Complex.log_re, ρ]) (by simp [Complex.log_im, θ₀])
  set M : ℝ := max 1 ((2 * Real.pi)⁻¹ *
    (2 * Real.pi * C * max (L ^ β) ((1 + ρ) ^ β) +
      2 * C * (∫ u in Set.Ioi (1 : ℝ),
        u ^ β * Real.exp (-(Real.log (1 + Real.cos φ' * L) / L * u))) +
      2 * Real.pi * C * Real.exp 3))
  have houter_ev : ∀ᶠ r : ℕ in atTop, (ρ ^ r)⁻¹ ≤ (r : ℝ) ^ (-β - 1) := by
    have hlim : Tendsto (fun r : ℕ ↦ (r : ℝ) ^ (β + 1) * Real.exp (-(Real.log ρ) * (r : ℝ)))
        atTop (𝓝 0) :=
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (β + 1) (Real.log ρ)
        (Real.log_pos hρ_gt_one)).comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_gt_atTop 0, hlim.eventually (ge_mem_nhds zero_lt_one)] with r hr hle
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    rw [neg_mul, Real.exp_neg, mul_comm (Real.log ρ), Real.exp_nat_mul, Real.exp_log hρ_pos] at hle
    have hpow_pos : 0 < (r : ℝ) ^ (β + 1) := Real.rpow_pos_of_pos hr_pos _
    rw [show -β - 1 = -(β + 1) by ring, Real.rpow_neg hr_pos.le, ← one_div ((r : ℝ) ^ (β + 1))]
    exact (le_div_iff₀' hpow_pos).mpr hle
  refine ⟨M, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hL_pos),
    houter_ev] with r hr2 hrL houter
  exact (hankel_coeff_bound hφ hφpi hφ_lt_φ' hφ'_lt_half hC hL_pos hL_le_half hL_lt_η
    hρ_pos hρ_lt hθ₀_pos hθ₀_lt_half hz₀_polar hre_z₀ hz₀_conj hlog_z₀ hlog_z₀_conj hg hbound
    hr2 hrL houter).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg r) _))

private lemma differentiableAt_iteratedDeriv_of_analyticAt {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (k : ℕ) : DifferentiableAt ℂ (iteratedDeriv k f) z := by
  simpa only [iteratedDerivWithin_univ, differentiableWithinAt_univ] using
    hf.contDiffAt.differentiableWithinAt_iteratedDerivWithin (n := ⊤) (m := k) (by simp)
      (by simp [uniqueDiffOn_univ])

private lemma iteratedDeriv_comp_const_mul_zero {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) (r : ℕ) :
    iteratedDeriv r (fun w : ℂ ↦ f ((R : ℂ) * w)) 0 = (R : ℂ) ^ r * iteratedDeriv r f 0 := by
  have han : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R) :=
    hf.analyticOnNhd Metric.isOpen_ball
  have hgen : ∀ k : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) 1,
      iteratedDeriv k (fun u : ℂ ↦ f ((R : ℂ) * u)) w =
        (R : ℂ) ^ k * iteratedDeriv k f ((R : ℂ) * w) := by
    intro k
    induction k with
    | zero => intro w _; simp
    | succ k ih =>
      intro w hw
      rw [iteratedDeriv_succ, iteratedDeriv_succ,
        (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hw) ih).deriv_eq]
      have hRw : (R : ℂ) * w ∈ Metric.ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff] at hw ⊢
        rw [norm_mul, Complex.norm_of_nonneg hR.le]; nlinarith
      have hdk := differentiableAt_iteratedDeriv_of_analyticAt (han ((R : ℂ) * w) hRw) k
      have hlin : HasDerivAt (fun u : ℂ ↦ (R : ℂ) * u) (R : ℂ) w := by
        simpa using (hasDerivAt_id w).const_mul (R : ℂ)
      have hcomp : HasDerivAt (fun x : ℂ ↦ iteratedDeriv k f ((R : ℂ) * x))
          (deriv (iteratedDeriv k f) ((R : ℂ) * w) * (R : ℂ)) w := hdk.hasDerivAt.comp w hlin
      rw [(hcomp.const_mul ((R : ℂ) ^ k)).deriv, pow_succ]; ring
  simpa using hgen r 0 (Metric.mem_ball_self zero_lt_one)

/-- **Big-Oh Singularity Transfer Theorem (Flajolet–Sedgewick Theorem VI.3)**: if `f` is
holomorphic on `deltaDomain R η φ` with `R > 0`, `η > 0`, `0 < φ < π / 2` and satisfies
`‖f z‖ ≤ C * ‖1 - z / R‖ ^ β` on `deltaDomain R η φ`, then its Taylor coefficients satisfy
`‖f⁽ʳ⁾(0) / r!‖ ≤ M * R ^ (-r) * r ^ (-β - 1)` for some `M > 0` and all sufficiently large `r`. -/
theorem singularityTransfer_bigO {R η φ β C : ℝ} {f : ℂ → ℂ}
    (hR : 0 < R) (hη : 0 < η) (hφ : 0 < φ) (hφpi : φ < Real.pi / 2)
    (hC : 0 ≤ C) (hf : DifferentiableOn ℂ f (deltaDomain R η φ))
    (hbound : ∀ z ∈ deltaDomain R η φ, ‖f z‖ ≤ C * ‖1 - z / (R : ℂ)‖ ^ β) :
    ∃ M > 0, ∀ᶠ r : ℕ in Filter.atTop,
      ‖iteratedDeriv r f 0 / (r.factorial : ℂ)‖ ≤
        M * R ^ (-(r : ℤ)) * (r : ℝ) ^ (-β - 1) := by
  let g : ℂ → ℂ := fun w ↦ f ((R : ℂ) * w)
  have hR' : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
  have hmaps : MapsTo (fun w : ℂ ↦ (R : ℂ) * w) (deltaDomain 1 (η / R) φ) (deltaDomain R η φ) := by
    intro w hw; rw [mem_deltaDomain_iff] at hw ⊢
    refine ⟨?_, fun heq ↦ hw.2.1 (mul_left_cancel₀ hR' (by simpa [mul_one] using heq)), ?_⟩
    · rw [norm_mul, Complex.norm_of_nonneg hR.le]
      have := mul_lt_mul_of_pos_left hw.1 hR
      rwa [mul_add, mul_one, mul_div_cancel₀ _ hR.ne'] at this
    · rw [show (R : ℂ) * w - (R : ℂ) = (R : ℂ) * (w - (1 : ℂ)) by ring, arg_real_mul (w - 1) hR]
      simpa using hw.2.2
  have hg_diff : DifferentiableOn ℂ g (deltaDomain 1 (η / R) φ) :=
    hf.comp ((differentiable_id.const_mul (R : ℂ)).differentiableOn) hmaps
  have hg_bound : ∀ w ∈ deltaDomain 1 (η / R) φ, ‖g w‖ ≤ C * ‖1 - w‖ ^ β := fun w hw ↦ by
    have h := hbound ((R : ℂ) * w) (hmaps hw)
    rwa [mul_div_cancel_left₀ w hR'] at h
  obtain ⟨M, hM_pos, hev⟩ :=
    singularityTransfer_bigO_one (div_pos hη hR) hφ hφpi hC hg_diff hg_bound
  refine ⟨M, hM_pos, ?_⟩
  have hf_ball := hf.mono (ball_subset_deltaDomain hη.le hφpi)
  filter_upwards [hev] with r hr
  have hnorm_eq : ‖iteratedDeriv r f 0 / (r.factorial : ℂ)‖ =
      R ^ (-(r : ℤ)) * ‖iteratedDeriv r g 0 / (r.factorial : ℂ)‖ := by
    rw [iteratedDeriv_comp_const_mul_zero hR hf_ball r, mul_div_assoc, norm_mul, norm_pow,
      Complex.norm_of_nonneg hR.le, zpow_neg, zpow_natCast,
      inv_mul_cancel_left₀ (pow_ne_zero r hR.ne')]
  rw [hnorm_eq]
  exact (mul_le_mul_of_nonneg_left hr (zpow_nonneg hR.le _)).trans_eq (by ring)

/-! ### 4. Combined Dominant-Singularity Transfer Corollaries -/

/-- **Combined dominant-singularity transfer (complex form)**: if `A` is holomorphic on
`deltaDomain R η φ` and admits a singular expansion
`A z = P(z) - B * (1 - z / R)^α + O(‖1 - z / R‖^β)` on `deltaDomain R η φ` with `α < β`,
`α ∉ ℕ`, and `B ≠ 0`, then
`(A⁽ʳ⁾(0) / r!) / (-B * R^(-r) * (r^(-α - 1) / Γ(-α))) → 1` as `r → ∞`. -/
theorem singularityTransfer_isEquivalent {R η φ α β : ℝ} {B : ℂ} {P : Polynomial ℂ} {A : ℂ → ℂ}
    (hR : 0 < R) (hη : 0 < η) (hφ : 0 < φ) (hφpi : φ < Real.pi / 2)
    (hαβ : α < β) (hα : ∀ m : ℕ, α ≠ m) (hB : B ≠ 0)
    (hA : DifferentiableOn ℂ A (deltaDomain R η φ))
    (hrem : ∃ C ≥ 0, ∀ z ∈ deltaDomain R η φ,
      ‖A z - (P.eval z - B * (1 - z / (R : ℂ)) ^ (α : ℂ))‖ ≤
        C * ‖1 - z / (R : ℂ)‖ ^ β) :
    Filter.Tendsto
      (fun r : ℕ ↦ (iteratedDeriv r A 0 / (r.factorial : ℂ)) /
        (-B * (R : ℂ) ^ (-(r : ℤ)) *
          (((r : ℝ) ^ (-α - 1) / Real.Gamma (-α) : ℝ) : ℂ)))
      Filter.atTop (nhds 1) := by
  obtain ⟨C, hC, hbound⟩ := hrem
  let E : ℂ → ℂ := fun z ↦ A z - (P.eval z - B * (1 - z / (R : ℂ)) ^ (α : ℂ))
  have hcpow_diff : DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z / (R : ℂ)) ^ (α : ℂ))
      (deltaDomain R η φ) :=
    ((differentiableOn_const 1).sub (differentiableOn_id.div_const (R : ℂ))).cpow_const
      fun _ hz ↦ one_sub_div_mem_slitPlane_of_mem_deltaDomain hR hφ.le hz
  have hE_diff : DifferentiableOn ℂ E (deltaDomain R η φ) :=
    hA.sub (P.differentiable.differentiableOn.sub (hcpow_diff.const_mul B))
  obtain ⟨M, _, hE_bigO⟩ := singularityTransfer_bigO hR hη hφ hφpi hC hE_diff hbound
  have hball_sub := ball_subset_deltaDomain (R := R) hη.le hφpi
  have hE_cd : ContDiffAt ℂ ⊤ E 0 :=
    ((hE_diff.mono hball_sub).analyticOnNhd Metric.isOpen_ball 0
      (Metric.mem_ball_self hR)).contDiffAt
  have hP_cd : ContDiffAt ℂ ⊤ (fun z : ℂ ↦ P.eval z) 0 :=
    ((P.differentiable.differentiableOn (s := Set.univ)).analyticOnNhd isOpen_univ 0
      (Set.mem_univ 0)).contDiffAt
  have hS_cd : ContDiffAt ℂ ⊤ (fun z : ℂ ↦ (1 - z / (R : ℂ)) ^ (α : ℂ)) 0 :=
    ((hcpow_diff.mono hball_sub).analyticOnNhd Metric.isOpen_ball 0
      (Metric.mem_ball_self hR)).contDiffAt
  have hΓ_ne : Real.Gamma (-α) ≠ 0 := Real.Gamma_ne_zero fun m hm ↦ hα m (by linarith)
  have hrem_zero : Tendsto (fun r : ℕ ↦
      (iteratedDeriv r E 0 / (r.factorial : ℂ)) /
        (-B * (R : ℂ) ^ (-(r : ℤ)) *
          (((r : ℝ) ^ (-α - 1) / Real.Gamma (-α) : ℝ) : ℂ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hpow_zero : Tendsto (fun r : ℕ ↦
        (M * |Real.Gamma (-α)| / ‖B‖) * (r : ℝ) ^ (α - β)) atTop (𝓝 0) := by
      have h1 := (tendsto_rpow_neg_atTop (sub_pos.mpr hαβ)).comp tendsto_natCast_atTop_atTop
      simpa [Function.comp_def, neg_sub] using h1.const_mul (M * |Real.Gamma (-α)| / ‖B‖)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hpow_zero
    filter_upwards [eventually_gt_atTop 0, hE_bigO] with r hr hEr
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    rw [norm_div, norm_mul, norm_mul, norm_neg, norm_zpow, Complex.norm_of_nonneg hR.le,
      Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hr_pos _)]
    have hden_pos : 0 < ‖B‖ * R ^ (-(r : ℤ)) * ((r : ℝ) ^ (-α - 1) / |Real.Gamma (-α)|) :=
      mul_pos (mul_pos (norm_pos_iff.mpr hB) (zpow_pos hR _))
        (div_pos (Real.rpow_pos_of_pos hr_pos _) (abs_pos.mpr hΓ_ne))
    calc
      ‖iteratedDeriv r E 0 / (r.factorial : ℂ)‖ /
          (‖B‖ * R ^ (-(r : ℤ)) * ((r : ℝ) ^ (-α - 1) / |Real.Gamma (-α)|))
        ≤ (M * R ^ (-(r : ℤ)) * (r : ℝ) ^ (-β - 1)) /
            (‖B‖ * R ^ (-(r : ℤ)) * ((r : ℝ) ^ (-α - 1) / |Real.Gamma (-α)|)) :=
          div_le_div_of_nonneg_right hEr hden_pos.le
      _ = (M * |Real.Gamma (-α)| / ‖B‖) * ((r : ℝ) ^ (-β - 1) / (r : ℝ) ^ (-α - 1)) := by
          have hRz : R ^ (-(r : ℤ)) ≠ 0 := (zpow_pos hR _).ne'
          have hB' : ‖B‖ ≠ 0 := (norm_pos_iff.mpr hB).ne'
          have hΓ' : |Real.Gamma (-α)| ≠ 0 := (abs_pos.mpr hΓ_ne).ne'
          have hr1 : (r : ℝ) ^ (-α - 1) ≠ 0 := (Real.rpow_pos_of_pos hr_pos _).ne'
          field_simp [hRz, hB', hΓ', hr1]
      _ = (M * |Real.Gamma (-α)| / ‖B‖) * (r : ℝ) ^ (α - β) := by
          congr 1; rw [← Real.rpow_sub hr_pos]; congr 1; ring
  have hmain_one : Tendsto (fun r : ℕ ↦
      (((-1 : ℝ) ^ r * Ring.choose α r / ((r : ℝ) ^ (-α - 1) / Real.Gamma (-α)) : ℝ) : ℂ))
      atTop (𝓝 1) := by
    have hnz : ∀ᶠ r : ℕ in atTop, (r : ℝ) ^ (-α - 1) / Real.Gamma (-α) ≠ 0 := by
      filter_upwards [eventually_gt_atTop 0] with r hr
      exact div_ne_zero (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hr) _).ne' hΓ_ne
    have hreal := (Asymptotics.isEquivalent_iff_tendsto_one hnz).mp
      (binomialCoeff_isEquivalent_rpow_div_gamma hα)
    simpa only [Function.comp_def, Pi.div_apply, ofReal_one] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  have hsum : Tendsto (fun r : ℕ ↦
      (iteratedDeriv r E 0 / (r.factorial : ℂ)) /
        (-B * (R : ℂ) ^ (-(r : ℤ)) *
          (((r : ℝ) ^ (-α - 1) / Real.Gamma (-α) : ℝ) : ℂ)) +
      (((-1 : ℝ) ^ r * Ring.choose α r / ((r : ℝ) ^ (-α - 1) / Real.Gamma (-α)) : ℝ) : ℂ))
      atTop (𝓝 1) := by simpa using hrem_zero.add hmain_one
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (max P.natDegree 0)] with r hr
  have hr_deg : P.natDegree < r := (le_max_left _ _).trans_lt hr
  have hr_pos : 0 < r := (le_max_right _ _).trans_lt hr
  have hA_eq : A = fun z ↦ (E z + P.eval z) + (-B) * (1 - z / (R : ℂ)) ^ (α : ℂ) := by
    ext z; simp [E]; ring
  have hiter_A : iteratedDeriv r A 0 =
      iteratedDeriv r E 0 +
        (-B) * iteratedDeriv r (fun z : ℂ ↦ (1 - z / (R : ℂ)) ^ (α : ℂ)) 0 := by
    rw [hA_eq,
      iteratedDeriv_fun_add ((hE_cd.add hP_cd).of_le le_top)
        ((contDiffAt_const.mul hS_cd).of_le le_top),
      iteratedDeriv_fun_add (hE_cd.of_le le_top) (hP_cd.of_le le_top),
      Polynomial.iteratedDeriv_eval_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hr_deg,
      mul_zero, add_zero, iteratedDeriv_const_mul_field]
  rw [hiter_A, add_div, add_div]
  congr 1
  rw [mul_div_assoc (-B), iteratedDeriv_one_sub_div_cpow_zero hR α r]
  have hB' : -B ≠ 0 := neg_ne_zero.mpr hB
  have hRz : (R : ℂ) ^ (-(r : ℤ)) ≠ 0 := zpow_ne_zero _ (ofReal_ne_zero.mpr hR.ne')
  have hrat_ne : (((r : ℝ) ^ (-α - 1) / Real.Gamma (-α) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (div_ne_zero (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hr_pos) _).ne' hΓ_ne)
  have hch_cast : ((Ring.choose α r : ℝ) : ℂ) = Ring.choose (α : ℂ) r := by
    rw [Ring.choose_eq_smul, Ring.choose_eq_smul, smul_eq_mul, smul_eq_mul,
      descPochhammer_smeval_eq_prod, descPochhammer_smeval_eq_prod]
    push_cast; rfl
  simp only [ofReal_div, ofReal_mul, ofReal_pow, ofReal_neg, ofReal_one, hch_cast]
  field_simp [hB', hRz, hrat_ne]

private lemma ofReal_iteratedDeriv_eq_of_eqOn_Ioo {R : ℝ} {A : ℂ → ℂ} {f : ℝ → ℝ}
    (hA : AnalyticOnNhd ℂ A (Metric.ball (0 : ℂ) R))
    (hfA : ∀ x ∈ Set.Ioo (-R) R, (f x : ℂ) = A (x : ℂ)) (r : ℕ) :
    ∀ x ∈ Set.Ioo (-R) R, ((iteratedDeriv r f x : ℝ) : ℂ) = iteratedDeriv r A (x : ℂ) := by
  induction r with
  | zero => intro x hx; simpa using hfA x hx
  | succ r ih =>
    intro x hx
    have hx_ball : (x : ℂ) ∈ Metric.ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hx
    have hdA : HasDerivAt (iteratedDeriv r A) (iteratedDeriv (r + 1) A (x : ℂ)) (x : ℂ) := by
      rw [iteratedDeriv_succ]
      exact (differentiableAt_iteratedDeriv_of_analyticAt (hA (x : ℂ) hx_ball) r).hasDerivAt
    have hdf_c := hdA.comp_ofReal.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) ih)
    have hdf_re : HasDerivAt (iteratedDeriv r f) (iteratedDeriv (r + 1) A (x : ℂ)).re x := by
      simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hdf_c
    have hdf_im : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (iteratedDeriv (r + 1) A (x : ℂ)).im x := by
      simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hdf_c
    rw [iteratedDeriv_succ]
    exact Complex.ext (by simpa using hdf_re.deriv)
      (by simpa using (hdf_im.unique (hasDerivAt_const x (0 : ℝ))).symm)

/-- **Combined dominant-singularity transfer (real specialization)**: if a real function `f` agrees
with a holomorphic function `A` on `(-R, R)` satisfying the hypotheses of
`Complex.singularityTransfer_isEquivalent` with real nonzero `B`, then
`f⁽ʳ⁾(0) / r! ~ -B * R^(-r) * (r^(-α - 1) / Γ(-α))` as `r → ∞`. -/
theorem singularityTransfer_real_isEquivalent {R η φ α β B : ℝ} {P : Polynomial ℂ} {A : ℂ → ℂ}
    {f : ℝ → ℝ} (hR : 0 < R) (hη : 0 < η) (hφ : 0 < φ) (hφpi : φ < Real.pi / 2)
    (hαβ : α < β) (hα : ∀ m : ℕ, α ≠ m) (hB : B ≠ 0)
    (hA : DifferentiableOn ℂ A (deltaDomain R η φ))
    (hfA : ∀ x ∈ Set.Ioo (-R) R, (f x : ℂ) = A (x : ℂ))
    (hrem : ∃ C ≥ 0, ∀ z ∈ deltaDomain R η φ,
      ‖A z - (P.eval z - (B : ℂ) * (1 - z / (R : ℂ)) ^ (α : ℂ))‖ ≤
        C * ‖1 - z / (R : ℂ)‖ ^ β) :
    (fun r : ℕ ↦ iteratedDeriv r f 0 / (r.factorial : ℝ)) ~[Filter.atTop]
      (fun r : ℕ ↦ -B * R ^ (-(r : ℤ)) * ((r : ℝ) ^ (-α - 1) / Real.Gamma (-α))) := by
  have hA_an : AnalyticOnNhd ℂ A (Metric.ball (0 : ℂ) R) :=
    (hA.mono (ball_subset_deltaDomain hη.le hφpi)).analyticOnNhd Metric.isOpen_ball
  have hct := singularityTransfer_isEquivalent hR hη hφ hφpi hαβ hα (ofReal_ne_zero.mpr hB) hA hrem
  have hre_lim : Tendsto (fun r : ℕ ↦
      ((iteratedDeriv r A 0 / (r.factorial : ℂ)) /
        (-(B : ℂ) * (R : ℂ) ^ (-(r : ℤ)) *
          (((r : ℝ) ^ (-α - 1) / Real.Gamma (-α) : ℝ) : ℂ))).re) atTop (𝓝 1) := by
    simpa only [Function.comp_def, one_re] using Complex.continuous_re.continuousAt.tendsto.comp hct
  refine Asymptotics.isEquivalent_of_tendsto_one (hre_lim.congr fun r ↦ ?_)
  have h0 := ofReal_iteratedDeriv_eq_of_eqOn_Ioo hA_an hfA r 0 ⟨neg_lt_zero.mpr hR, hR⟩
  simp only [Pi.div_apply, ofReal_zero] at h0 ⊢; rw [← h0]
  have hcast :
      (((iteratedDeriv r f 0 / (r.factorial : ℝ)) /
        (-B * R ^ (-(r : ℤ)) * ((r : ℝ) ^ (-α - 1) / Real.Gamma (-α))) : ℝ) : ℂ) =
      (((iteratedDeriv r f 0 : ℝ) : ℂ) / (r.factorial : ℂ)) /
        (-(B : ℂ) * (R : ℂ) ^ (-(r : ℤ)) *
          (((r : ℝ) ^ (-α - 1) / Real.Gamma (-α) : ℝ) : ℂ)) := by push_cast; rfl
  rw [← hcast, ofReal_re]

end Complex

end
