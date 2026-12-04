module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPullback.Quasiconformal

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Circle Power Functional Equation Rigidity and Radial Quasiregular Extensions

This module establishes two analytic rigidity and extension results for circle maps on the unit
circle `S¹ = Metric.sphere (0 : ℂ) 1` and the unit disk `𝔻 = Metric.ball (0 : ℂ) 1`, proved under
standard Lean axioms:

1. **Circle power functional equation rigidity**: an orientation-preserving branched covering of
   the unit circle (`PaperLib.Dynamics.IsCircleBranchedCovering`) satisfying the power functional
   equation `(φ z) ^ l = (φ (z ^ k)) ^ n` on `‖z‖ = 1` with `2 ≤ k`, `0 < l`, `0 < n` must
   satisfy `l = n * k` and be a rotated monomial `φ z = b * z ^ m` with `‖b‖ = 1`. A sharpness
   counterexample shows that `k ≥ 2` cannot be weakened to `k = 1`.
2. **Radial quasiregular extension**: given a Lipschitz circle self-map `f : S¹ → S¹` that is
   complex-differentiable off a finite subset `F ⊆ ℂ` with angular derivative
   `α(u) = Re(u * f'(u) / f(u))` bounded between `0 < c` and `C`, its homogeneous radial
   extension `PaperLib.Dynamics.radialCircleExt f z = ‖z‖ * f (z / ‖z‖)` (`0 ↦ 0`) is globally
   `(2 * L + 1)`-Lipschitz (hence continuous and ACL on lines), satisfies exact pointwise
   Wirtinger derivative and complex Jacobian formulas off `{0}` and the finitely many rays
   `PaperLib.Dynamics.radialRay u` (`u ∈ F`), and is `K`-quasiregular on `Metric.ball 0 1` with
   `K = max (max C c⁻¹) 1`.

## Main definitions

* `PaperLib.Dynamics.IsCircleBranchedCovering`: lifted orientation-preserving branched coverings
  of the unit circle of positive degree `m`.
* `PaperLib.Dynamics.radialCircleExt`: homogeneous radial extension of a circle map to `ℂ`.
* `PaperLib.Dynamics.radialRay`: closed radial ray `{r * u | r ≥ 0}` in `ℂ`.

## Main results

* `PaperLib.Dynamics.circle_power_functional_eq_rigid`,
  `PaperLib.Dynamics.exists_circleBranchedCovering_not_monomial_of_k_eq_one`: power functional
  equation rigidity (`φ(z) = b z^m`) and a `k = 1` sharpness counterexample.
* `PaperLib.Dynamics.volume_radialRay_eq_zero`, `PaperLib.Dynamics.im_mul_deriv_div_eq_zero`:
  measure-zero radial rays and reality of the angular logarithmic derivative on `S¹`.
* `PaperLib.Dynamics.planarWirtingerDeriv_radialCircleExt`,
  `PaperLib.Dynamics.planarWirtingerDerivBar_radialCircleExt`,
  `PaperLib.Dynamics.complexJacobian_radialCircleExt`,
  `PaperLib.Dynamics.norm_planarWirtingerDerivBar_radialCircleExt_le`: exact pointwise Wirtinger
  calculus, complex Jacobian, and Beltrami dilatation inequality.
* `PaperLib.Dynamics.lipschitzWith_radialCircleExt`, `PaperLib.Dynamics.isACLOn_radialCircleExt`,
  `PaperLib.Dynamics.isKQuasiregularOn_radialCircleExt`,
  `PaperLib.Dynamics.isKQuasiregularOn_radialCircleExt_sq`,
  `PaperLib.Dynamics.not_isKQuasiregularOn_radialCircleExt_conj`: global Lipschitz and ACL
  regularity, `K`-quasiregularity on `Metric.ball 0 1`, and positive and negative witnesses.

## References

* John Milnor, *Dynamics in One Complex Variable*, Vieweg, Braunschweig, 2000,
  DOI `10.1007/978-3-663-08092-3`, ISBN `978-3-663-08092-3`.
* Alan F. Beardon, *Iteration of Rational Functions*, Springer-Verlag, New York, 1991,
  DOI `10.1007/978-1-4612-4422-6`, ISBN `978-0-387-95151-5`.
* Yu. G. Reshetnyak, *Space Mappings with Bounded Distortion*, American Mathematical Society,
  Providence, RI, 1989, DOI `10.1090/mmono/073`, ISBN `978-0-8218-4526-4`.
* Mario Bonk, Mikhail Lyubich, and Sergei Merenkov, *Quasisymmetries of Sierpiński carpet Julia
  sets*, Advances in Mathematics (2016), DOI `10.1016/j.aim.2016.06.007`.
* Kari Astala, Tadeusz Iwaniec, Pekka Koskela, and Gaven Martin, *Mappings of BMO–bounded
  distortion*, Mathematische Annalen (2000), DOI `10.1007/pl00004420`.
-/

public section

namespace PaperLib.Dynamics

open Set Filter Metric MeasureTheory
open scoped ComplexConjugate Topology NNReal

section CirclePowerRigidity

/-- A map `φ : ℂ → ℂ` is an *orientation-preserving branched covering of the unit circle of
degree `m`* if `0 < m` and there exists a continuous angular lift `α : ℝ → ℝ` satisfying
`α (t + 2π) = α t + 2π m` and `φ (exp (i t)) = exp (i α(t))` for all `t ∈ ℝ`. -/
@[expose]
def IsCircleBranchedCovering (φ : ℂ → ℂ) (m : ℕ) : Prop :=
  0 < m ∧ ∃ α : ℝ → ℝ, Continuous α ∧
    (∀ t : ℝ, α (t + 2 * Real.pi) = α t + 2 * Real.pi * m) ∧
    ∀ t : ℝ, φ (Complex.exp (t * Complex.I)) = Complex.exp (α t * Complex.I)

/-- Explicit propositional formula for `PaperLib.Dynamics.IsCircleBranchedCovering`. -/
lemma isCircleBranchedCovering_def (φ : ℂ → ℂ) (m : ℕ) :
    IsCircleBranchedCovering φ m =
      (0 < m ∧ ∃ α : ℝ → ℝ, Continuous α ∧
        (∀ t : ℝ, α (t + 2 * Real.pi) = α t + 2 * Real.pi * m) ∧
        ∀ t : ℝ, φ (Complex.exp (t * Complex.I)) = Complex.exp (α t * Complex.I)) := rfl

/-- Definitional characterization of `PaperLib.Dynamics.IsCircleBranchedCovering`. -/
@[grind =]
lemma isCircleBranchedCovering_iff {φ : ℂ → ℂ} {m : ℕ} :
    IsCircleBranchedCovering φ m ↔
      0 < m ∧ ∃ α : ℝ → ℝ, Continuous α ∧
        (∀ t : ℝ, α (t + 2 * Real.pi) = α t + 2 * Real.pi * m) ∧
        ∀ t : ℝ, φ (Complex.exp (t * Complex.I)) = Complex.exp (α t * Complex.I) := Iff.rfl

/-- Degree positivity projection for `PaperLib.Dynamics.IsCircleBranchedCovering`. -/
lemma IsCircleBranchedCovering.pos {φ : ℂ → ℂ} {m : ℕ} (hφ : IsCircleBranchedCovering φ m) :
    0 < m := hφ.1

private lemma exp_arg_mul_I_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  rwa [hz, Complex.ofReal_one, one_mul] at h

/-- A circle branched covering preserves the unit circle `‖z‖ = 1`. -/
theorem IsCircleBranchedCovering.norm_eq_one {φ : ℂ → ℂ} {m : ℕ}
    (hφ : IsCircleBranchedCovering φ m) {z : ℂ} (hz : ‖z‖ = 1) : ‖φ z‖ = 1 := by
  rcases hφ with ⟨_, α, _, _, hα_eq⟩
  rw [← exp_arg_mul_I_of_norm_eq_one hz, hα_eq]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma sub_div_two_pi_eq_int_of_exp_eq {a b : ℝ}
    (h : Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I)) :
    ∃ j : ℤ, (a - b) / (2 * Real.pi) = j := by
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  rcases h with ⟨j, hj⟩
  refine ⟨j, ?_⟩
  have him : a = b + (j : ℝ) * (2 * Real.pi) := by
    simpa [Complex.mul_im, Complex.mul_re] using congrArg Complex.im hj
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [hpi]
  linarith

private lemma continuous_eq_const_of_range_int {g : ℝ → ℝ} (hg : Continuous g)
    (hint : ∀ t : ℝ, ∃ j : ℤ, g t = j) (t : ℝ) : g t = g 0 := by
  by_contra hne
  rcases hint 0 with ⟨j₀, hj₀⟩; rcases hint t with ⟨jt, hjt⟩
  have hcontra : ∀ (p q : ℝ) (a b : ℤ), g p = a → g q = b → a < b → False := by
    intro p q a b hp hq hab
    have hab1 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hab
    have hmid : (a : ℝ) + 1 / 2 ∈ uIcc (g p) (g q) := by
      rw [hp, hq, uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩
    obtain ⟨s, _, hs⟩ := intermediate_value_uIcc hg.continuousOn hmid
    rcases hint s with ⟨js, hjs⟩
    have h1 : a < js := by exact_mod_cast (by linarith : (a : ℝ) < (js : ℝ))
    have h2 : (a : ℝ) + 1 ≤ (js : ℝ) := by exact_mod_cast Int.add_one_le_of_lt h1
    linarith
  rcases lt_trichotomy j₀ jt with hlt | heq | hgt
  · exact hcontra 0 t j₀ jt hj₀ hjt hlt
  · exact hne (by rw [hjt, hj₀, heq])
  · exact hcontra t 0 jt j₀ hjt hj₀ hgt

/-- Positive `[Nontrivial]` witness: the power map `z ↦ z ^ m` (`0 < m`) is an
orientation-preserving branched covering of the unit circle of degree `m`. -/
theorem isCircleBranchedCovering_pow {m : ℕ} (hm : 0 < m) :
    IsCircleBranchedCovering (fun z : ℂ ↦ z ^ m) m :=
  ⟨hm, fun t ↦ (m : ℝ) * t, continuous_const.mul continuous_id, fun _ ↦ by ring, fun t ↦ by
    dsimp only; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring⟩

/-- Negative `[Nontrivial]` witness: no constant map `fun _ ↦ c` is an orientation-preserving
branched covering of the unit circle of any degree `m`. -/
theorem not_isCircleBranchedCovering_const (c : ℂ) (m : ℕ) :
    ¬ IsCircleBranchedCovering (fun _ : ℂ ↦ c) m := by
  rintro ⟨hm, α, hα_cont, hα_per, hα_eq⟩
  have hint : ∀ t : ℝ, ∃ j : ℤ, (α t - α 0) / (2 * Real.pi) = j := fun t ↦
    sub_div_two_pi_eq_int_of_exp_eq (by rw [← hα_eq t, ← hα_eq 0])
  have hg : Continuous (fun t : ℝ ↦ (α t - α 0) / (2 * Real.pi)) :=
    (hα_cont.sub continuous_const).div_const (2 * Real.pi)
  have hconst := continuous_eq_const_of_range_int hg hint (2 * Real.pi)
  have h2pi : α (2 * Real.pi) = α 0 + 2 * Real.pi * m := by simpa [zero_add] using hα_per 0
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [h2pi, add_sub_cancel_left, sub_self, zero_div, mul_div_cancel_left₀ _ hpi] at hconst
  linarith [(Nat.cast_pos (α := ℝ)).mpr hm]

private lemma lift_add_nat_mul_two_pi {α : ℝ → ℝ} {m : ℕ}
    (hα_per : ∀ t : ℝ, α (t + 2 * Real.pi) = α t + 2 * Real.pi * m) (q : ℕ) (t : ℝ) :
    α (t + 2 * Real.pi * q) = α t + 2 * Real.pi * m * q := by
  induction q generalizing t with
  | zero => simp
  | succ q ih =>
    push_cast
    rw [show t + 2 * Real.pi * ((q : ℝ) + 1) = (t + 2 * Real.pi * q) + 2 * Real.pi by ring,
      hα_per, ih]; ring

private lemma periodic_int_mul {β : ℝ → ℝ} {p : ℝ} (hp : ∀ t : ℝ, β (t + p) = β t)
    (j : ℤ) (t : ℝ) : β (t + (j : ℝ) * p) = β t := by
  induction j using Int.induction_on generalizing t with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [show t + ((n : ℝ) + 1) * p = (t + (n : ℝ) * p) + p by ring, hp]; simpa using ih t
  | pred n ih =>
    push_cast
    rw [← hp (t + (-(n : ℝ) - 1) * p),
      show t + (-(n : ℝ) - 1) * p + p = t + (-(n : ℝ)) * p by ring]; simpa using ih t

private lemma continuous_eq_const_of_dyadic_period {β : ℝ → ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hβ_cont : Continuous β)
    (hβ_per : ∀ (s : ℕ) (t : ℝ), β (t + 2 * Real.pi / (k : ℝ) ^ s) = β t) (t : ℝ) :
    β t = β 0 := by
  let δ : ℕ → ℝ := fun s ↦ 2 * Real.pi / (k : ℝ) ^ s
  let x : ℕ → ℝ := fun s ↦ (⌊t / δ s⌋ : ℝ) * δ s
  have hβx : ∀ s : ℕ, β (x s) = β 0 := fun s ↦ by
    simpa [x, δ, zero_add] using periodic_int_mul (hβ_per s) ⌊t / δ s⌋ 0
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) := by
    have hk_inv_lt : (k : ℝ)⁻¹ < 1 := by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      exact inv_lt_one_iff₀.mpr (Or.inr (by linarith))
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ (k : ℝ)⁻¹)
      hk_inv_lt
    simpa [δ, div_eq_mul_inv, inv_pow] using hpow.const_mul (2 * Real.pi)
  have hsub_tendsto : Tendsto (fun s ↦ x s - t) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun s ↦ ?_) hδ_tendsto
    have hδ_pos : 0 < δ s := by positivity
    have h1 : x s ≤ t := by simpa [x] using (le_div_iff₀ hδ_pos).mp (Int.floor_le (t / δ s))
    have h2 : t < x s + δ s := by
      have := (div_lt_iff₀ hδ_pos).mp (Int.lt_floor_add_one (t / δ s)); simp only [x]; linarith
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩
  have hlim : Tendsto (fun s ↦ β (x s)) atTop (𝓝 (β t)) :=
    (hβ_cont.tendsto t).comp (by simpa using hsub_tendsto.add_const t)
  have hlim0 : Tendsto (fun s ↦ β (x s)) atTop (𝓝 (β 0)) := by
    simp_rw [hβx]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim hlim0

/-- **Circle power functional equation rigidity**: if `φ : ℂ → ℂ` is an orientation-preserving
branched covering of the unit circle of degree `m` satisfying `(φ z) ^ l = (φ (z ^ k)) ^ n` on
`‖z‖ = 1` with `2 ≤ k`, `0 < l`, and `0 < n`, then `l = n * k` and there exists `b : ℂ` with
`‖b‖ = 1` such that `φ z = b * z ^ m` for all `z` with `‖z‖ = 1`. -/
theorem circle_power_functional_eq_rigid {φ : ℂ → ℂ} {m k l n : ℕ}
    (hφ : IsCircleBranchedCovering φ m) (hk : 2 ≤ k) (hl : 0 < l) (hn : 0 < n)
    (heq : ∀ z : ℂ, ‖z‖ = 1 → (φ z) ^ l = (φ (z ^ k)) ^ n) :
    l = n * k ∧ ∃ b : ℂ, ‖b‖ = 1 ∧ ∀ z : ℂ, ‖z‖ = 1 → φ z = b * z ^ m := by
  rcases hφ with ⟨hm, α, hα_cont, hα_per, hα_eq⟩
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hint : ∀ t : ℝ, ∃ j : ℤ,
      ((l : ℝ) * α t - (n : ℝ) * α ((k : ℝ) * t)) / (2 * Real.pi) = j := fun t ↦ by
    have hpow : (Complex.exp ((t : ℂ) * Complex.I)) ^ k =
        Complex.exp ((((k : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hz := heq _ (Complex.norm_exp_ofReal_mul_I t)
    rw [hpow, hα_eq t, hα_eq ((k : ℝ) * t), ← Complex.exp_nat_mul, ← Complex.exp_nat_mul] at hz
    exact sub_div_two_pi_eq_int_of_exp_eq (by convert hz using 2 <;> (push_cast; ring))
  have hg_cont : Continuous (fun t : ℝ ↦
      ((l : ℝ) * α t - (n : ℝ) * α ((k : ℝ) * t)) / (2 * Real.pi)) :=
    ((continuous_const.mul hα_cont).sub
      (continuous_const.mul (hα_cont.comp (continuous_const.mul continuous_id)))).div_const _
  set C : ℝ := (l : ℝ) * α 0 - (n : ℝ) * α ((k : ℝ) * 0)
  have hlin : ∀ t : ℝ, (l : ℝ) * α t = (n : ℝ) * α ((k : ℝ) * t) + C := fun t ↦ by
    have hmul := congrArg (· * (2 * Real.pi)) (continuous_eq_const_of_range_int hg_cont hint t)
    simp only [div_mul_cancel₀ _ hpi_ne] at hmul; linarith
  have hl_eq : l = n * k := by
    have h0 := hlin 0; have h1 := hlin (2 * Real.pi)
    have hα1 : α (2 * Real.pi) = α 0 + 2 * Real.pi * m := by simpa [zero_add] using hα_per 0
    have hαk : α ((k : ℝ) * (2 * Real.pi)) = α 0 + 2 * Real.pi * m * k := by
      rw [show (k : ℝ) * (2 * Real.pi) = 0 + 2 * Real.pi * (k : ℝ) by ring]
      exact lift_add_nat_mul_two_pi hα_per k 0
    rw [mul_zero] at h0; rw [hα1, hαk] at h1
    have hm_ne : (2 * Real.pi * (m : ℝ)) ≠ 0 := by positivity
    exact Nat.cast_injective (mul_right_cancel₀ hm_ne (by push_cast; linarith))
  set c : ℝ := C / (l : ℝ)
  have hnorm_lin : ∀ t : ℝ, α t = α ((k : ℝ) * t) / (k : ℝ) + c := fun t ↦ by
    have hdiv : α t = ((n : ℝ) / (l : ℝ)) * α ((k : ℝ) * t) + c := by
      simp only [c]; field_simp [hl_ne]; linarith [hlin t]
    have hratio : (n : ℝ) / (l : ℝ) = 1 / (k : ℝ) := by
      rw [hl_eq]; push_cast; field_simp [hn_ne, hk_ne]
    rw [hdiv, hratio]; ring
  have hstep : ∀ (s : ℕ) (t : ℝ),
      α (t + 2 * Real.pi / (k : ℝ) ^ s) = α t + 2 * Real.pi * m / (k : ℝ) ^ s := by
    intro s; induction s with
    | zero => intro t; simpa using hα_per t
    | succ s ih =>
      intro t
      rw [hnorm_lin (t + 2 * Real.pi / (k : ℝ) ^ (s + 1)), hnorm_lin t]
      have harg : (k : ℝ) * (t + 2 * Real.pi / (k : ℝ) ^ (s + 1)) =
          (k : ℝ) * t + 2 * Real.pi / (k : ℝ) ^ s := by rw [pow_succ']; field_simp [hk_ne]
      rw [harg, ih ((k : ℝ) * t), pow_succ']; field_simp [hk_ne]; ring
  let β : ℝ → ℝ := fun t ↦ α t - (m : ℝ) * t
  have hβ_const : ∀ t : ℝ, β t = β 0 :=
    continuous_eq_const_of_dyadic_period hk (hα_cont.sub (continuous_const.mul continuous_id))
      fun s t ↦ by simp only [β, hstep s t]; ring
  refine ⟨hl_eq, Complex.exp ((α 0 : ℂ) * Complex.I), Complex.norm_exp_ofReal_mul_I (α 0), ?_⟩
  intro z hz
  have hα_lin : ∀ t : ℝ, α t = α 0 + (m : ℝ) * t := fun t ↦ by
    have h := hβ_const t; simp only [β, mul_zero, sub_zero] at h; linarith
  rw [← exp_arg_mul_I_of_norm_eq_one hz, hα_eq, hα_lin, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Sharpness counterexample for `k = 1`: there exists a degree-`1` orientation-preserving
branched covering `φ` of the unit circle satisfying `(φ z) ^ n = (φ (z ^ 1)) ^ n` on `‖z‖ = 1`
(with angular lift `α t = t + (1 / 2) * sin t`) which is not of the form `b * z ^ 1`. -/
theorem exists_circleBranchedCovering_not_monomial_of_k_eq_one (n : ℕ) :
    ∃ φ : ℂ → ℂ, IsCircleBranchedCovering φ 1 ∧
      (∀ z : ℂ, ‖z‖ = 1 → (φ z) ^ n = (φ (z ^ 1)) ^ n) ∧
      ¬ ∃ b : ℂ, ∀ z : ℂ, ‖z‖ = 1 → φ z = b * z ^ 1 := by
  let φ : ℂ → ℂ := fun z ↦ z * Complex.exp ((((1 / 2 : ℝ) * z.im : ℝ) : ℂ) * Complex.I)
  refine ⟨φ, ⟨one_pos, fun t ↦ t + (1 / 2 : ℝ) * Real.sin t,
      continuous_id.add (continuous_const.mul Real.continuous_sin),
      fun t ↦ by dsimp only; rw [Real.sin_add_two_pi]; push_cast; ring,
      fun t ↦ by
        simp only [φ]; rw [Complex.exp_ofReal_mul_I_im, ← Complex.exp_add]
        congr 1; push_cast; ring⟩,
    fun z _ ↦ by rw [pow_one], ?_⟩
  rintro ⟨b, hb⟩
  have hb1 : b = 1 := by
    have h1 := hb 1 (by simp)
    simp only [φ, Complex.one_im, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      mul_one, pow_one, one_mul] at h1
    exact h1.symm
  have hI : φ Complex.I = Complex.I := by simpa [hb1] using hb Complex.I (by simp)
  simp only [φ, Complex.I_im, mul_one] at hI
  have hexp : Complex.exp (((1 / 2 : ℝ) : ℂ) * Complex.I) = 1 :=
    mul_left_cancel₀ Complex.I_ne_zero (hI.trans (mul_one Complex.I).symm)
  have him := congrArg Complex.im hexp
  rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
  linarith [Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0 : ℝ) < 1 / 2)
    (by linarith [Real.pi_gt_three])]

end CirclePowerRigidity

section RadialCircleExtension

/-- The homogeneous radial extension of a circle map `f : ℂ → ℂ` to `ℂ`, defined by
`radialCircleExt f 0 = 0` and `radialCircleExt f z = ‖z‖ * f (z / ‖z‖)` for `z ≠ 0`. -/
@[expose]
noncomputable def radialCircleExt (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else (‖z‖ : ℂ) * f (z / (‖z‖ : ℂ))

/-- Function-level unfolding of `PaperLib.Dynamics.radialCircleExt`. -/
lemma radialCircleExt_def (f : ℂ → ℂ) :
    radialCircleExt f = fun z ↦ if z = 0 then 0 else (‖z‖ : ℂ) * f (z / (‖z‖ : ℂ)) := rfl

/-- Evaluation of `PaperLib.Dynamics.radialCircleExt` at the origin `0`. -/
@[simp, grind =]
lemma radialCircleExt_zero (f : ℂ → ℂ) : radialCircleExt f 0 = 0 := by
  simp [radialCircleExt]

/-- Evaluation of `PaperLib.Dynamics.radialCircleExt` at a nonzero point `z ≠ 0`. -/
@[grind =]
lemma radialCircleExt_of_ne_zero {f : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0) :
    radialCircleExt f z = (‖z‖ : ℂ) * f (z / (‖z‖ : ℂ)) := by
  simp [radialCircleExt, hz]

/-- On the unit circle `‖z‖ = 1`, `radialCircleExt f z = f z`. -/
@[simp, grind =]
lemma radialCircleExt_of_norm_eq_one {f : ℂ → ℂ} {z : ℂ} (hz : ‖z‖ = 1) :
    radialCircleExt f z = f z := by
  have hne : z ≠ 0 := by intro h; simp [h] at hz
  rw [radialCircleExt_of_ne_zero hne, hz, Complex.ofReal_one, one_mul, div_one]

/-- Positive witness: the radial extension of the identity map is the identity on `ℂ`. -/
@[simp]
theorem radialCircleExt_id (z : ℂ) : radialCircleExt id z = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [radialCircleExt_of_ne_zero hz, id_eq, mul_div_cancel₀]
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)

/-- The radial extension of complex conjugation `conj` equals `conj` everywhere on `ℂ`. -/
@[simp]
theorem radialCircleExt_conj (z : ℂ) : radialCircleExt conj z = conj z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [radialCircleExt_of_ne_zero hz, map_div₀, Complex.conj_ofReal, mul_div_cancel₀]
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)

/-- A radial extension of a circle self-map preserves Euclidean norms everywhere on `ℂ`. -/
theorem norm_radialCircleExt_eq {f : ℂ → ℂ}
    (hmaps : MapsTo f (Metric.sphere 0 1) (Metric.sphere 0 1)) (z : ℂ) :
    ‖radialCircleExt f z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  · have hu : z / (‖z‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by
      simp [norm_ne_zero_iff.mpr hz]
    have hfu : ‖f (z / (‖z‖ : ℂ))‖ = 1 := by simpa [Metric.mem_sphere] using hmaps hu
    rw [radialCircleExt_of_ne_zero hz, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg z), hfu, mul_one]

/-- `radialCircleExt f` agrees with `f` on the unit circle `Metric.sphere 0 1`. -/
theorem eqOn_radialCircleExt_sphere (f : ℂ → ℂ) :
    EqOn (radialCircleExt f) f (Metric.sphere 0 1) := fun _ hz ↦
  radialCircleExt_of_norm_eq_one (by simpa [Metric.mem_sphere] using hz)

/-- If `f` maps the unit circle into itself, then `radialCircleExt f` maps the closed unit disk
into itself. -/
theorem mapsTo_radialCircleExt_closedBall {f : ℂ → ℂ}
    (hmaps : MapsTo f (Metric.sphere 0 1) (Metric.sphere 0 1)) :
    MapsTo (radialCircleExt f) (Metric.closedBall 0 1) (Metric.closedBall 0 1) := by
  intro z hz
  simp only [Metric.mem_closedBall, dist_zero_right] at hz ⊢
  rwa [norm_radialCircleExt_eq hmaps]

/-- The closed radial ray `{r * u | r ≥ 0}` in `ℂ` generated by a point `u ∈ ℂ`. -/
@[expose]
def radialRay (u : ℂ) : Set ℂ :=
  {z : ℂ | ∃ r : ℝ, 0 ≤ r ∧ z = (r : ℂ) * u}

/-- Explicit set-builder formula for `PaperLib.Dynamics.radialRay`. -/
lemma radialRay_def (u : ℂ) :
    radialRay u = {z : ℂ | ∃ r : ℝ, 0 ≤ r ∧ z = (r : ℂ) * u} := rfl

/-- Membership characterization for `PaperLib.Dynamics.radialRay`. -/
@[grind =]
lemma mem_radialRay_iff {u z : ℂ} :
    z ∈ radialRay u ↔ ∃ r : ℝ, 0 ≤ r ∧ z = (r : ℂ) * u := Iff.rfl

/-- The origin `0` lies on every radial ray `radialRay u`. -/
lemma zero_mem_radialRay (u : ℂ) : (0 : ℂ) ∈ radialRay u :=
  ⟨0, le_rfl, by simp⟩

/-- Positive witness: `u` lies on its own radial ray `radialRay u`. -/
lemma self_mem_radialRay (u : ℂ) : u ∈ radialRay u :=
  ⟨1, zero_le_one, by simp⟩

/-- Negative witness: `Complex.I` does not lie on the positive real ray `radialRay 1`. -/
theorem I_notMem_radialRay_one : Complex.I ∉ radialRay 1 := by
  rintro ⟨r, _, hr⟩
  simpa using congrArg Complex.im hr

/-- Every radial ray in `ℂ` has two-dimensional Lebesgue measure zero. -/
theorem volume_radialRay_eq_zero (u : ℂ) : volume (radialRay u) = 0 := by
  let S : Submodule ℝ ℂ := Submodule.span ℝ ({u} : Set ℂ)
  have hsub : radialRay u ⊆ (S : Set ℂ) := by
    rintro z ⟨r, _, rfl⟩
    simpa [Complex.real_smul] using S.smul_mem r (Submodule.subset_span (Set.mem_singleton u))
  have hne : S ≠ ⊤ := fun htop ↦ by
    by_cases hu : u = 0
    · have h1 : (1 : ℂ) ∈ S := by rw [htop]; trivial
      simp only [S, hu, Submodule.span_zero_singleton, Submodule.mem_bot] at h1
      exact one_ne_zero h1
    · have hIu : Complex.I * u ∈ S := by rw [htop]; trivial
      rcases Submodule.mem_span_singleton.mp hIu with ⟨r, hr⟩
      have heq : (r : ℂ) = Complex.I := mul_right_cancel₀ hu (by simpa [Complex.real_smul] using hr)
      simpa using congrArg Complex.im heq
  exact measure_mono_null hsub (Measure.addHaar_submodule volume S hne)

/-- If `f` is complex-differentiable at a unit point `u` (`‖u‖ = 1`) with derivative `f'` and maps
a neighborhood of `u` in the unit circle into the unit circle, then the angular logarithmic
derivative `u * f' / f u` is purely real. -/
theorem im_mul_deriv_div_eq_zero {f : ℂ → ℂ} {u f' : ℂ} (hu : ‖u‖ = 1)
    (hf : HasDerivAt f f' u) (hmaps : ∀ᶠ w in 𝓝[Metric.sphere 0 1] u, ‖f w‖ = 1) :
    (u * f' / f u).im = 0 := by
  have hu_mem : u ∈ Metric.sphere (0 : ℂ) 1 := by simpa [Metric.mem_sphere] using hu
  have hfu : ‖f u‖ = 1 := hmaps.self_of_nhdsWithin hu_mem
  have hfu_ne : f u ≠ 0 := by intro h; simp [h] at hfu
  let γ : ℝ → ℂ := fun t ↦ u * Complex.exp ((t : ℂ) * Complex.I)
  have hγ0 : γ 0 = u := by simp [γ]
  have hγ_cont : Continuous γ :=
    continuous_const.mul (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const))
  have hγ_tendsto : Tendsto γ (𝓝 (0 : ℝ)) (𝓝[Metric.sphere 0 1] u) :=
    tendsto_nhdsWithin_iff.mpr ⟨hγ0 ▸ hγ_cont.continuousAt,
      Eventually.of_forall fun t ↦ by simp [γ, hu]⟩
  have hev_norm : (fun t : ℝ ↦ ‖f (γ t)‖ ^ 2) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hγ_tendsto.eventually hmaps] with t ht
    rw [ht, one_pow]
  have hγ_deriv : HasDerivAt γ (u * Complex.I) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I
    have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) Complex.I 0 := by
      have hexp := ((Complex.hasDerivAt_exp (((0 : ℝ) : ℂ) * Complex.I)).hasFDerivAt.restrictScalars
        ℝ).comp_hasDerivAt (0 : ℝ) h1
      simpa [Function.comp_def, smul_eq_mul] using hexp
    simpa [γ] using h2.const_mul u
  have hfγ_deriv : HasDerivAt (fun t : ℝ ↦ f (γ t)) (u * Complex.I * f') 0 := by
    have hf0 : HasDerivAt f f' (γ 0) := hγ0.symm ▸ hf
    have h := (hf0.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) hγ_deriv
    simpa [Function.comp_def, smul_eq_mul] using h
  have hnorm_deriv : HasDerivAt (fun t : ℝ ↦ ‖f (γ t)‖ ^ 2)
      (2 * inner ℝ (f u) (u * Complex.I * f')) 0 := by
    simpa [hγ0] using hfγ_deriv.norm_sq
  have hzero_deriv : HasDerivAt (fun t : ℝ ↦ ‖f (γ t)‖ ^ 2) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hev_norm
  have hinner : inner ℝ (f u) (u * Complex.I * f') = 0 := by
    linarith [hnorm_deriv.unique hzero_deriv]
  have hconj_eq : conj (f u) = (f u)⁻¹ := by
    apply mul_left_cancel₀ hfu_ne
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hfu, one_pow, Complex.ofReal_one,
      mul_inv_cancel₀ hfu_ne]
  have hinner_eval : inner ℝ (f u) (u * Complex.I * f') = -((u * f' / f u).im) := by
    rw [Complex.inner, hconj_eq, div_eq_mul_inv,
      show u * Complex.I * f' * (f u)⁻¹ = (u * f' * (f u)⁻¹) * Complex.I by ring,
      Complex.mul_I_re]
  linarith

private lemma hasFDerivAt_ofReal_norm {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun w : ℂ ↦ (‖w‖ : ℂ))
      (Complex.ofRealCLM.comp ((‖z‖⁻¹ : ℝ) • innerSL ℝ z)) z := by
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h1 : HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have h2 := (Real.hasDerivAt_sqrt (sq_pos_of_pos hnorm_pos).ne').comp_hasFDerivAt z h1
  have hfun : ((fun x : ℝ ↦ Real.sqrt x) ∘ fun w : ℂ ↦ ‖w‖ ^ 2) = fun w : ℂ ↦ ‖w‖ :=
    funext fun w ↦ Real.sqrt_sq (norm_nonneg w)
  rw [hfun, Real.sqrt_sq (norm_nonneg z)] at h2
  have hclm : ((1 / (2 * ‖z‖)) • (2 • innerSL ℝ z)) = (‖z‖⁻¹ : ℝ) • innerSL ℝ z := by
    ext v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp [hnorm_pos.ne']
  rw [hclm] at h2
  exact Complex.ofRealCLM.hasFDerivAt.comp z h2

private lemma ofReal_inner_eq (u v : ℂ) :
    ((inner ℝ u v : ℝ) : ℂ) = (conj u * v + u * conj v) / 2 := by
  apply Complex.ext
  · simp [Complex.inner, mul_comm]
  · simp [Complex.inner]; ring

private lemma hasFDerivAt_radialCircleExt_aux {f : ℂ → ℂ} {z f' : ℂ} (hz : z ≠ 0)
    (hf : HasDerivAt f f' (z / (‖z‖ : ℂ))) :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (radialCircleExt f) L z ∧
      ∀ v : ℂ, L v =
        ((f (z / (‖z‖ : ℂ)) / (z / (‖z‖ : ℂ)) + f') / 2) * v +
          (((z / (‖z‖ : ℂ)) * f (z / (‖z‖ : ℂ)) - (z / (‖z‖ : ℂ)) ^ 2 * f') / 2) * conj v := by
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  set r : ℂ := (‖z‖ : ℂ)
  have hr_ne : r ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
  set u : ℂ := z / r
  have hu_norm : ‖u‖ = 1 := by simp [u, r, hnorm_pos.ne']
  have hu_ne : u ≠ 0 := by intro h; simp [h] at hu_norm
  have hconj_u : conj u = u⁻¹ := by
    apply mul_left_cancel₀ hu_ne
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm, one_pow, Complex.ofReal_one,
      mul_inv_cancel₀ hu_ne]
  let dN : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp ((‖z‖⁻¹ : ℝ) • innerSL ℝ z)
  have hN : HasFDerivAt (fun w : ℂ ↦ (‖w‖ : ℂ)) dN z := hasFDerivAt_ofReal_norm hz
  have hdN_apply : ∀ v : ℂ, dN v = (u⁻¹ * v + u * conj v) / 2 := fun v ↦ by
    have h1 : dN v = ((inner ℝ u v : ℝ) : ℂ) := by
      simp only [dN, ContinuousLinearMap.comp_apply, smul_apply, Complex.ofRealCLM_apply,
        innerSL_apply_apply, smul_eq_mul]
      congr 1
      have hu_smul : u = (‖z‖⁻¹ : ℝ) • z := by simp [u, r, Complex.real_smul, div_eq_inv_mul]
      rw [hu_smul, real_inner_smul_left]
    rw [h1, ofReal_inner_eq, hconj_u]
  have hN_inv := ((hasDerivAt_inv hr_ne).hasFDerivAt.restrictScalars ℝ).comp z hN
  have hdiv := ((hasFDerivAt_id (𝕜 := ℝ) z).mul hN_inv).congr_of_eventuallyEq
    (Eventually.of_forall fun w : ℂ ↦ div_eq_mul_inv w (‖w‖ : ℂ))
  have hcomp := (hf.hasFDerivAt.restrictScalars ℝ).comp z hdiv
  have hmul := hN.mul hcomp
  have hev : radialCircleExt f =ᶠ[𝓝 z] fun w : ℂ ↦ (‖w‖ : ℂ) * f (w / (‖w‖ : ℂ)) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw using radialCircleExt_of_ne_zero hw
  refine ⟨_, hmul.congr_of_eventuallyEq hev, fun v ↦ ?_⟩
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, Function.comp_apply]
  rw [hdN_apply v]
  have hz_eq : z = r * u := by simp [u, mul_div_cancel₀ _ hr_ne]
  change r * ((z * ((u⁻¹ * v + u * conj v) / 2 * -(r ^ 2)⁻¹) + r⁻¹ * v) * f') +
      f u * ((u⁻¹ * v + u * conj v) / 2) =
    (f u / u + f') / 2 * v + (u * f u - u ^ 2 * f') / 2 * conj v
  rw [hz_eq]
  field_simp [hr_ne, hu_ne]
  ring

/-- Real differentiability of `radialCircleExt f` at `z ≠ 0` whenever `f` is complex-differentiable
at `z / ‖z‖`. -/
theorem differentiableAt_radialCircleExt {f : ℂ → ℂ} {z f' : ℂ} (hz : z ≠ 0)
    (hf : HasDerivAt f f' (z / (‖z‖ : ℂ))) :
    DifferentiableAt ℝ (radialCircleExt f) z :=
  let ⟨_, hL, _⟩ := hasFDerivAt_radialCircleExt_aux hz hf
  hL.differentiableAt

/-- Exact holomorphic Wirtinger derivative of `radialCircleExt f` at `z ≠ 0` when `f` has complex
derivative `f'` at `u = z / ‖z‖`: `∂_z (radialCircleExt f)(z) = (f u / u + f') / 2`. -/
theorem planarWirtingerDeriv_radialCircleExt_of_hasDerivAt {f : ℂ → ℂ} {z f' : ℂ} (hz : z ≠ 0)
    (hf : HasDerivAt f f' (z / (‖z‖ : ℂ))) :
    Complex.planarWirtingerDeriv (radialCircleExt f) z =
      (f (z / (‖z‖ : ℂ)) / (z / (‖z‖ : ℂ)) + f') / 2 := by
  obtain ⟨L, hL, hL_apply⟩ := hasFDerivAt_radialCircleExt_aux hz hf
  rw [Complex.planarWirtingerDeriv_eq_fderiv, hL.fderiv, hL_apply 1, hL_apply Complex.I]
  simp only [map_one, mul_one, Complex.conj_I, mul_neg]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Exact antiholomorphic Wirtinger derivative of `radialCircleExt f` at `z ≠ 0` when `f` has
complex derivative `f'` at `u = z / ‖z‖`:
`∂_{\bar z} (radialCircleExt f)(z) = (u * f u - u ^ 2 * f') / 2`. -/
theorem planarWirtingerDerivBar_radialCircleExt_of_hasDerivAt {f : ℂ → ℂ} {z f' : ℂ} (hz : z ≠ 0)
    (hf : HasDerivAt f f' (z / (‖z‖ : ℂ))) :
    Complex.planarWirtingerDerivBar (radialCircleExt f) z =
      ((z / (‖z‖ : ℂ)) * f (z / (‖z‖ : ℂ)) - (z / (‖z‖ : ℂ)) ^ 2 * f') / 2 := by
  obtain ⟨L, hL, hL_apply⟩ := hasFDerivAt_radialCircleExt_aux hz hf
  rw [Complex.planarWirtingerDerivBar_eq_fderiv, hL.fderiv, hL_apply 1, hL_apply Complex.I]
  simp only [map_one, mul_one, Complex.conj_I, mul_neg]
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma deriv_eq_ofReal_mul_div {f : ℂ → ℂ} {u f' : ℂ} (hu : ‖u‖ = 1)
    (hf : HasDerivAt f f' u) (hmaps : ∀ᶠ w in 𝓝[Metric.sphere 0 1] u, ‖f w‖ = 1) :
    f' = (((u * f' / f u).re : ℝ) : ℂ) * (f u / u) := by
  have hu_ne : u ≠ 0 := by intro h; simp [h] at hu
  have hfu : ‖f u‖ = 1 := hmaps.self_of_nhdsWithin (by simpa [Metric.mem_sphere] using hu)
  have hfu_ne : f u ≠ 0 := by intro h; simp [h] at hfu
  have hreal : u * f' / f u = (((u * f' / f u).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simpa using im_mul_deriv_div_eq_zero hu hf hmaps)
  rw [← hreal]
  field_simp [hu_ne, hfu_ne]

/-- Simplified holomorphic Wirtinger derivative of `radialCircleExt f` at `z ≠ 0` when `f` maps a
circle neighborhood of `u = z / ‖z‖` into `S¹`:
`∂_z (radialCircleExt f)(z) = (f u / (2 * u)) * (1 + α)` with `α = Re(u * f' / f u)`. -/
theorem planarWirtingerDeriv_radialCircleExt {f : ℂ → ℂ} {z f' : ℂ} (hz : z ≠ 0)
    (hf : HasDerivAt f f' (z / (‖z‖ : ℂ)))
    (hmaps : ∀ᶠ w in 𝓝[Metric.sphere 0 1] (z / (‖z‖ : ℂ)), ‖f w‖ = 1) :
    Complex.planarWirtingerDeriv (radialCircleExt f) z =
      (f (z / (‖z‖ : ℂ)) / (2 * (z / (‖z‖ : ℂ)))) *
        (1 + (((z / (‖z‖ : ℂ)) * f' / f (z / (‖z‖ : ℂ))).re : ℂ)) := by
  set u := z / (‖z‖ : ℂ)
  have hu : ‖u‖ = 1 := by simp [u, norm_ne_zero_iff.mpr hz]
  set α : ℝ := (u * f' / f u).re
  have hf' : f' = (α : ℂ) * (f u / u) := deriv_eq_ofReal_mul_div hu hf hmaps
  rw [planarWirtingerDeriv_radialCircleExt_of_hasDerivAt hz hf, show z / (‖z‖ : ℂ) = u from rfl,
    hf']
  ring

/-- Simplified antiholomorphic Wirtinger derivative of `radialCircleExt f` at `z ≠ 0` when `f` maps
a circle neighborhood of `u = z / ‖z‖` into `S¹`:
`∂_{\bar z} (radialCircleExt f)(z) = (u * f u / 2) * (1 - α)` with `α = Re(u * f' / f u)`. -/
theorem planarWirtingerDerivBar_radialCircleExt {f : ℂ → ℂ} {z f' : ℂ} (hz : z ≠ 0)
    (hf : HasDerivAt f f' (z / (‖z‖ : ℂ)))
    (hmaps : ∀ᶠ w in 𝓝[Metric.sphere 0 1] (z / (‖z‖ : ℂ)), ‖f w‖ = 1) :
    Complex.planarWirtingerDerivBar (radialCircleExt f) z =
      ((z / (‖z‖ : ℂ)) * f (z / (‖z‖ : ℂ)) / 2) *
        (1 - (((z / (‖z‖ : ℂ)) * f' / f (z / (‖z‖ : ℂ))).re : ℂ)) := by
  set u := z / (‖z‖ : ℂ)
  have hu : ‖u‖ = 1 := by simp [u, norm_ne_zero_iff.mpr hz]
  have hu_ne : u ≠ 0 := by intro h; simp [h] at hu
  set α : ℝ := (u * f' / f u).re
  have hf' : f' = (α : ℂ) * (f u / u) := deriv_eq_ofReal_mul_div hu hf hmaps
  rw [planarWirtingerDerivBar_radialCircleExt_of_hasDerivAt hz hf,
    show z / (‖z‖ : ℂ) = u from rfl, hf']
  field_simp [hu_ne]

private lemma norm_planarWirtingerDeriv_radialCircleExt_aux {f : ℂ → ℂ} {z f' : ℂ} (hz : z ≠ 0)
    (hf : HasDerivAt f f' (z / (‖z‖ : ℂ)))
    (hmaps : ∀ᶠ w in 𝓝[Metric.sphere 0 1] (z / (‖z‖ : ℂ)), ‖f w‖ = 1) :
    ‖Complex.planarWirtingerDeriv (radialCircleExt f) z‖ =
        |1 + ((z / (‖z‖ : ℂ)) * f' / f (z / (‖z‖ : ℂ))).re| / 2 ∧
      ‖Complex.planarWirtingerDerivBar (radialCircleExt f) z‖ =
        |1 - ((z / (‖z‖ : ℂ)) * f' / f (z / (‖z‖ : ℂ))).re| / 2 := by
  set u := z / (‖z‖ : ℂ)
  have hu : ‖u‖ = 1 := by simp [u, norm_ne_zero_iff.mpr hz]
  have hfu : ‖f u‖ = 1 := hmaps.self_of_nhdsWithin (by simpa [Metric.mem_sphere] using hu)
  set α : ℝ := (u * f' / f u).re
  rw [planarWirtingerDeriv_radialCircleExt hz hf hmaps,
    planarWirtingerDerivBar_radialCircleExt hz hf hmaps]
  refine ⟨?_, ?_⟩
  · rw [norm_mul, norm_div, norm_mul, hfu, hu, mul_one, Complex.norm_ofNat,
      show (1 : ℂ) + (α : ℂ) = ((1 + α : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
    ring
  · rw [norm_mul, norm_div, norm_mul, hu, hfu, one_mul, Complex.norm_ofNat,
      show (1 : ℂ) - (α : ℂ) = ((1 - α : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
    ring

/-- Exact complex Jacobian of `radialCircleExt f` at `z ≠ 0` when `f` maps a circle neighborhood
of `u = z / ‖z‖` into `S¹`: `J_{radialCircleExt f}(z) = Re(u * f' / f u)`. -/
theorem complexJacobian_radialCircleExt {f : ℂ → ℂ} {z f' : ℂ} (hz : z ≠ 0)
    (hf : HasDerivAt f f' (z / (‖z‖ : ℂ)))
    (hmaps : ∀ᶠ w in 𝓝[Metric.sphere 0 1] (z / (‖z‖ : ℂ)), ‖f w‖ = 1) :
    Complex.complexJacobian (radialCircleExt f) z =
      ((z / (‖z‖ : ℂ)) * f' / f (z / (‖z‖ : ℂ))).re := by
  obtain ⟨h1, h2⟩ := norm_planarWirtingerDeriv_radialCircleExt_aux hz hf hmaps
  rw [Complex.complexJacobian_apply, h1, h2, div_pow, div_pow, sq_abs, sq_abs]
  ring

/-- Pointwise Beltrami dilatation inequality for `radialCircleExt f` at `z ≠ 0`: if
`0 < c ≤ α ≤ C` where `α = Re(u * f' / f u)`, then
`‖∂_{\bar z} (radialCircleExt f)(z)‖ ≤ beltramiEccentricity K * ‖∂_z (radialCircleExt f)(z)‖`
with `K = max (max C c⁻¹) 1`. -/
theorem norm_planarWirtingerDerivBar_radialCircleExt_le {f : ℂ → ℂ} {z f' : ℂ} {c C : ℝ}
    (hz : z ≠ 0) (hc : 0 < c) (hf : HasDerivAt f f' (z / (‖z‖ : ℂ)))
    (hmaps : ∀ᶠ w in 𝓝[Metric.sphere 0 1] (z / (‖z‖ : ℂ)), ‖f w‖ = 1)
    (hlo : c ≤ ((z / (‖z‖ : ℂ)) * f' / f (z / (‖z‖ : ℂ))).re)
    (hhi : ((z / (‖z‖ : ℂ)) * f' / f (z / (‖z‖ : ℂ))).re ≤ C) :
    ‖Complex.planarWirtingerDerivBar (radialCircleExt f) z‖ ≤
      Complex.beltramiEccentricity (max (max C c⁻¹) 1) *
        ‖Complex.planarWirtingerDeriv (radialCircleExt f) z‖ := by
  obtain ⟨h1, h2⟩ := norm_planarWirtingerDeriv_radialCircleExt_aux hz hf hmaps
  set α : ℝ := ((z / (‖z‖ : ℂ)) * f' / f (z / (‖z‖ : ℂ))).re
  set K : ℝ := max (max C c⁻¹) 1
  have hα_pos : 0 < α := lt_of_lt_of_le hc hlo
  have hK1 : 1 ≤ K := le_max_right _ _
  have hKC : C ≤ K := (le_max_left C c⁻¹).trans (le_max_left _ 1)
  have hKc : c⁻¹ ≤ K := (le_max_right C c⁻¹).trans (le_max_left _ 1)
  have _hK_pos : 0 < K + 1 := by linarith
  rw [h1, h2, abs_of_pos (by linarith : 0 < 1 + α), Complex.beltramiEccentricity_def,
    div_mul_div_comm, mul_comm (K + 1) 2, div_le_div_iff₀ two_pos (by positivity)]
  rcases le_or_gt 1 α with hge | hlt
  · rw [abs_of_nonpos (by linarith)]
    have _hαK : α ≤ K := hhi.trans hKC
    nlinarith
  · rw [abs_of_pos (by linarith)]
    have h1_le_Kα : 1 ≤ K * α := by
      have h := mul_le_mul_of_nonneg_right ((inv_anti₀ hc hlo).trans hKc) hα_pos.le
      rwa [inv_mul_cancel₀ hα_pos.ne'] at h
    nlinarith

/-- Global Lipschitz regularity: if `f` maps `S¹` into `S¹` and is `L`-Lipschitz on `S¹`, then
`radialCircleExt f` is globally `(2 * L + 1)`-Lipschitz on `ℂ`. -/
theorem lipschitzWith_radialCircleExt {f : ℂ → ℂ} {L : ℝ≥0}
    (hmaps : MapsTo f (Metric.sphere 0 1) (Metric.sphere 0 1))
    (hlip : LipschitzOnWith L f (Metric.sphere 0 1)) :
    LipschitzWith (2 * L + 1) (radialCircleExt f) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro z w
  rw [dist_eq_norm, dist_eq_norm]
  by_cases hz : z = 0
  · subst hz
    simp only [radialCircleExt_zero, zero_sub, norm_neg, norm_radialCircleExt_eq hmaps]
    have h1 : (1 : ℝ) ≤ ((2 * L + 1 : ℝ≥0) : ℝ) := by push_cast; linarith [L.coe_nonneg]
    nlinarith [norm_nonneg w]
  · by_cases hw : w = 0
    · subst hw
      simp only [radialCircleExt_zero, sub_zero, norm_radialCircleExt_eq hmaps]
      have h1 : (1 : ℝ) ≤ ((2 * L + 1 : ℝ≥0) : ℝ) := by push_cast; linarith [L.coe_nonneg]
      nlinarith [norm_nonneg z]
    · set u := z / (‖z‖ : ℂ)
      set v := w / (‖w‖ : ℂ)
      have hz_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      have hw_ne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
      have hu_mem : u ∈ Metric.sphere (0 : ℂ) 1 := by simp [u, norm_ne_zero_iff.mpr hz]
      have hv_mem : v ∈ Metric.sphere (0 : ℂ) 1 := by simp [v, norm_ne_zero_iff.mpr hw]
      have hfu : ‖f u‖ = 1 := by simpa [Metric.mem_sphere] using hmaps hu_mem
      have hsplit : radialCircleExt f z - radialCircleExt f w =
          (((‖z‖ - ‖w‖ : ℝ) : ℂ) * f u) + (‖w‖ : ℂ) * (f u - f v) := by
        rw [radialCircleExt_of_ne_zero hz, radialCircleExt_of_ne_zero hw]; push_cast; ring
      have hdiff_bound : ‖w‖ * ‖u - v‖ ≤ 2 * ‖z - w‖ := by
        have hid : (‖w‖ : ℂ) * (u - v) = (((‖w‖ - ‖z‖ : ℝ) : ℂ) * u) + (z - w) := by
          simp only [u, v]; push_cast; field_simp [hz_ne, hw_ne]; ring
        rw [show ‖w‖ * ‖u - v‖ = ‖(‖w‖ : ℂ) * (u - v)‖ by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w)], hid]
        calc ‖(((‖w‖ - ‖z‖ : ℝ) : ℂ) * u) + (z - w)‖
            ≤ ‖(((‖w‖ - ‖z‖ : ℝ) : ℂ) * u)‖ + ‖z - w‖ := norm_add_le _ _
          _ = |‖w‖ - ‖z‖| + ‖z - w‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                show ‖u‖ = 1 by simpa [Metric.mem_sphere] using hu_mem, mul_one]
          _ ≤ ‖w - z‖ + ‖z - w‖ := by gcongr; exact abs_norm_sub_norm_le w z
          _ = 2 * ‖z - w‖ := by rw [norm_sub_rev]; ring
      have hlip_uv : ‖f u - f v‖ ≤ (L : ℝ) * ‖u - v‖ := by
        simpa [dist_eq_norm] using hlip.dist_le_mul u hu_mem v hv_mem
      calc ‖radialCircleExt f z - radialCircleExt f w‖
          = ‖(((‖z‖ - ‖w‖ : ℝ) : ℂ) * f u) + (‖w‖ : ℂ) * (f u - f v)‖ := by rw [hsplit]
        _ ≤ ‖(((‖z‖ - ‖w‖ : ℝ) : ℂ) * f u)‖ + ‖(‖w‖ : ℂ) * (f u - f v)‖ := norm_add_le _ _
        _ = |‖z‖ - ‖w‖| + ‖w‖ * ‖f u - f v‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hfu, mul_one,
              norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w)]
        _ ≤ ‖z - w‖ + ‖w‖ * ((L : ℝ) * ‖u - v‖) := by
            gcongr; exact abs_norm_sub_norm_le z w
        _ = ‖z - w‖ + (L : ℝ) * (‖w‖ * ‖u - v‖) := by ring
        _ ≤ ‖z - w‖ + (L : ℝ) * (2 * ‖z - w‖) := by gcongr
        _ = ((2 * L + 1 : ℝ≥0) : ℝ) * ‖z - w‖ := by push_cast; ring

/-- Lipschitz regularity of `radialCircleExt f` on the closed unit disk `Metric.closedBall 0 1`. -/
theorem lipschitzOnWith_radialCircleExt_closedBall {f : ℂ → ℂ} {L : ℝ≥0}
    (hmaps : MapsTo f (Metric.sphere 0 1) (Metric.sphere 0 1))
    (hlip : LipschitzOnWith L f (Metric.sphere 0 1)) :
    LipschitzOnWith (2 * L + 1) (radialCircleExt f) (Metric.closedBall 0 1) :=
  (lipschitzWith_radialCircleExt hmaps hlip).lipschitzOnWith

/-- Absolute continuity on lines (`Complex.IsACLOn`) of `radialCircleExt f` on any planar set `Ω`
whenever `f` is a Lipschitz circle self-map. -/
theorem isACLOn_radialCircleExt {f : ℂ → ℂ} {L : ℝ≥0}
    (hmaps : MapsTo f (Metric.sphere 0 1) (Metric.sphere 0 1))
    (hlip : LipschitzOnWith L f (Metric.sphere 0 1)) (Ω : Set ℂ) :
    Complex.IsACLOn Ω (radialCircleExt f) := by
  have hLip := lipschitzWith_radialCircleExt hmaps hlip
  intro a₁ b₁ a₂ b₂ _ _ _
  refine ⟨Eventually.of_forall fun y ↦ ?_, Eventually.of_forall fun x ↦ ?_⟩
  · have hline : LipschitzWith 1 (fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I) :=
      lipschitzWith_iff_dist_le_mul.mpr fun _ _ ↦ by
        simp only [dist_eq_norm, NNReal.coe_one, one_mul, add_sub_add_right_eq_sub,
          ← Complex.ofReal_sub, Complex.norm_real, le_rfl]
    exact (hLip.comp hline).lipschitzOnWith.absolutelyContinuousOnInterval
  · have hline : LipschitzWith 1 (fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I) :=
      lipschitzWith_iff_dist_le_mul.mpr fun _ _ ↦ by
        simp only [dist_eq_norm, NNReal.coe_one, one_mul, add_sub_add_left_eq_sub, ← sub_mul,
          norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real, le_rfl]
    exact (hLip.comp hline).lipschitzOnWith.absolutelyContinuousOnInterval

/-- **Radial quasiregular extension theorem**: let `f : ℂ → ℂ` be an `L`-Lipschitz self-map of
the unit circle `S¹` that is complex-differentiable on `S¹ \ F` for a finite set `F ⊆ ℂ` with
angular derivative `c ≤ Re(u * f'(u) / f(u)) ≤ C` and `0 < c`. Then for `K = max (max C c⁻¹) 1`,
`radialCircleExt f` is `K`-quasiregular on the open unit disk `Metric.ball 0 1`, continuous on
`Metric.closedBall 0 1`, agrees with `f` on `Metric.sphere 0 1`, and maps `Metric.closedBall 0 1`
into itself. -/
theorem isKQuasiregularOn_radialCircleExt {f : ℂ → ℂ} {L : ℝ≥0} {c C : ℝ} {F : Set ℂ}
    (hc : 0 < c) (hF : F.Finite)
    (hmaps : MapsTo f (Metric.sphere 0 1) (Metric.sphere 0 1))
    (hlip : LipschitzOnWith L f (Metric.sphere 0 1))
    (hdiff : ∀ u ∈ Metric.sphere 0 1 \ F,
      DifferentiableAt ℂ f u ∧
        c ≤ (u * deriv f u / f u).re ∧ (u * deriv f u / f u).re ≤ C) :
    Complex.IsKQuasiregularOn (max (max C c⁻¹) 1) (radialCircleExt f) (Metric.ball 0 1) ∧
      ContinuousOn (radialCircleExt f) (Metric.closedBall 0 1) ∧
      EqOn (radialCircleExt f) f (Metric.sphere 0 1) ∧
      MapsTo (radialCircleExt f) (Metric.closedBall 0 1) (Metric.closedBall 0 1) := by
  have hLip := lipschitzWith_radialCircleExt hmaps hlip
  have hcont : Continuous (radialCircleExt f) := hLip.continuous
  refine ⟨?_, hcont.continuousOn, eqOn_radialCircleExt_sphere f,
    mapsTo_radialCircleExt_closedBall hmaps⟩
  let E : Set ℂ := ({0} : Set ℂ) ∪ ⋃ u ∈ F, radialRay u
  have hE_null : volume E = 0 :=
    measure_union_null (measure_singleton 0)
      ((measure_biUnion_null_iff hF.countable).mpr fun u _ ↦ volume_radialRay_eq_zero u)
  have hae_notE : ∀ᵐ z : ℂ ∂volume.restrict (Metric.ball 0 1), z ∉ E :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (by simpa using hE_null))
  have hmem_good : ∀ z : ℂ, z ∉ E → z ≠ 0 ∧ z / (‖z‖ : ℂ) ∈ Metric.sphere 0 1 \ F := by
    intro z hzE
    have hz0 : z ≠ 0 := fun h ↦ hzE (Or.inl h)
    refine ⟨hz0, by simp [norm_ne_zero_iff.mpr hz0], fun huF ↦ hzE ?_⟩
    exact Or.inr (Set.mem_biUnion huF ⟨‖z‖, norm_nonneg z,
      (mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0))).symm⟩)
  have hmaps_ev : ∀ u : ℂ, ∀ᶠ w in 𝓝[Metric.sphere 0 1] u, ‖f w‖ = 1 := fun _ ↦ by
    filter_upwards [self_mem_nhdsWithin] with w hw using by simpa [Metric.mem_sphere] using hmaps hw
  have hloc : LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ (radialCircleExt f) z‖ ^ 2)
      (Metric.ball 0 1) volume := by
    have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ ‖fderiv ℝ (radialCircleExt f) z‖ ^ 2) volume :=
      ((measurable_fderiv ℝ (radialCircleExt f)).norm.pow_const 2).aestronglyMeasurable
    refine (locallyIntegrableOn_const (((2 * L + 1 : ℝ≥0) : ℝ) ^ 2)).mono hmeas
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hLip) 2
  refine ⟨le_max_right _ _, hcont.continuousOn, isACLOn_radialCircleExt hmaps hlip _, hloc,
    ?_, ?_, ?_⟩
  · filter_upwards [hae_notE] with z hzE
    obtain ⟨hz0, hu⟩ := hmem_good z hzE
    exact differentiableAt_radialCircleExt hz0 (hdiff _ hu).1.hasDerivAt
  · filter_upwards [hae_notE] with z hzE
    obtain ⟨hz0, hu⟩ := hmem_good z hzE; obtain ⟨hdf, hlo, _⟩ := hdiff _ hu
    rw [complexJacobian_radialCircleExt hz0 hdf.hasDerivAt (hmaps_ev _)]
    exact hc.le.trans hlo
  · filter_upwards [hae_notE] with z hzE
    obtain ⟨hz0, hu⟩ := hmem_good z hzE; obtain ⟨hdf, hlo, hhi⟩ := hdiff _ hu
    exact norm_planarWirtingerDerivBar_radialCircleExt_le hz0 hc hdf.hasDerivAt (hmaps_ev _) hlo hhi

/-- Positive `[Nontrivial]` witness: the radial extension of `z ↦ z ^ 2` is `2`-quasiregular on
the open unit disk `Metric.ball 0 1`. -/
theorem isKQuasiregularOn_radialCircleExt_sq :
    Complex.IsKQuasiregularOn 2 (radialCircleExt (fun z : ℂ ↦ z ^ 2)) (Metric.ball 0 1) := by
  have hmaps : MapsTo (fun z : ℂ ↦ z ^ 2) (Metric.sphere 0 1) (Metric.sphere 0 1) := fun z hz ↦ by
    simp only [Metric.mem_sphere, dist_zero_right] at hz ⊢; rw [norm_pow, hz, one_pow]
  have hlip : LipschitzOnWith 2 (fun z : ℂ ↦ z ^ 2) (Metric.sphere 0 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro z hz w hw
    simp only [Metric.mem_sphere, dist_zero_right] at hz hw
    rw [dist_eq_norm, dist_eq_norm, sq_sub_sq, norm_mul]
    have hadd : ‖z + w‖ ≤ 2 := (norm_add_le z w).trans (by rw [hz, hw]; norm_num)
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hadd (norm_nonneg (z - w))
  have hdiff : ∀ u ∈ Metric.sphere (0 : ℂ) 1 \ ∅,
      DifferentiableAt ℂ (fun z : ℂ ↦ z ^ 2) u ∧
        (2 : ℝ) ≤ (u * deriv (fun z : ℂ ↦ z ^ 2) u / u ^ 2).re ∧
        (u * deriv (fun z : ℂ ↦ z ^ 2) u / u ^ 2).re ≤ (2 : ℝ) := fun u hu ↦ by
    have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu.1
    have hu_ne : u ≠ 0 := by intro h; simp [h] at hu_norm
    have hd : HasDerivAt (fun z : ℂ ↦ z ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    have heq : (u * deriv (fun z : ℂ ↦ z ^ 2) u / u ^ 2).re = 2 := by
      rw [hd.deriv, show u * (2 * u) / u ^ 2 = (2 : ℂ) by field_simp [hu_ne]]; simp
    exact ⟨hd.differentiableAt, heq.ge, heq.le⟩
  have hmain := (isKQuasiregularOn_radialCircleExt (L := 2) (c := 2) (C := 2) (F := ∅)
    two_pos Set.finite_empty hmaps hlip hdiff).1
  rwa [show max (max (2 : ℝ) (2 : ℝ)⁻¹) 1 = 2 by norm_num] at hmain

/-- Negative `[Nontrivial]` witness: the radial extension of complex conjugation `conj` fails
`Complex.IsKQuasiregularOn K` on `Metric.ball 0 1` for every `K : ℝ`. -/
theorem not_isKQuasiregularOn_radialCircleExt_conj (K : ℝ) :
    ¬ Complex.IsKQuasiregularOn K (radialCircleExt conj) (Metric.ball 0 1) := by
  rw [show radialCircleExt conj = conj from funext radialCircleExt_conj]
  rintro ⟨_, _, _, _, _, hJ, _⟩
  have hfalse : ∀ᵐ _ : ℂ ∂volume.restrict (Metric.ball (0 : ℂ) 1), False := by
    filter_upwards [hJ] with z hz
    rw [Complex.complexJacobian_conj] at hz; linarith
  have hvol : volume.restrict (Metric.ball (0 : ℂ) 1) Set.univ = 0 :=
    measure_mono_null (Set.subset_univ _) (by simpa using ae_iff.mp hfalse)
  rw [Measure.restrict_apply_univ] at hvol
  exact (Metric.measure_ball_pos volume (0 : ℂ) one_pos).ne' hvol

end RadialCircleExtension

end PaperLib.Dynamics
