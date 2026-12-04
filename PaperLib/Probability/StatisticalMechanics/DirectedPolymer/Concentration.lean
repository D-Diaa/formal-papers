module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exponential Concentration of the Directed Polymer Free Energy (Liu–Watbled Inequality)

This module proves the general exponential concentration inequality of Liu and Watbled (2009) for
log-partition functions `finitePathLogPartition S w β ω` of finite-support path measures `(S, w)`
on `Fin n → V` under the i.i.d. space-time product environment
`Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : V ↦ ν))`:
there is an explicit constant `c = liuWatbledConstant ν β > 0` depending only on `ν` and `β` such
that for every `n ≥ 1`, `(S, w)`, and `ε > 0`,
`ℙ(|F - 𝔼[F]| ≥ n * ε) ≤ 2 * exp(- n * c * min (ε ^ 2) ε)`.

## Main declarations

- `PaperLib.ProbabilityTheory.finitePathLogPartition`,
  `PaperLib.ProbabilityTheory.liuWatbledMeanBound`,
  `PaperLib.ProbabilityTheory.liuWatbledSubgaussianConstAt`,
  `PaperLib.ProbabilityTheory.liuWatbledConstantAt`,
  `PaperLib.ProbabilityTheory.liuWatbledSubgaussianConst`,
  `PaperLib.ProbabilityTheory.liuWatbledConstant`
- `PaperLib.ProbabilityTheory.integrable_finitePathLogPartition_of_abs`,
  `PaperLib.ProbabilityTheory.integrable_finitePathLogPartition`,
  `PaperLib.ProbabilityTheory.integral_exp_mul_sub_finitePathLogPartition_le_at`,
  `PaperLib.ProbabilityTheory.integral_exp_mul_sub_finitePathLogPartition_le`
- `PaperLib.ProbabilityTheory.measureReal_abs_sub_finitePathLogPartition_ge_le_at`,
  `PaperLib.ProbabilityTheory.measureReal_abs_sub_finitePathLogPartition_ge_le`,
  `PaperLib.ProbabilityTheory.exists_liuWatbled_concentration_of_right`,
  `PaperLib.ProbabilityTheory.exists_liuWatbled_concentration`
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### Definitions and explicit Liu–Watbled constants -/

section Definitions

/-- Log-partition function of a finite-support path measure `(S, w)` on `Fin n → V` evaluated in
a space-time environment `ω : ℕ → V → ℝ` at inverse temperature `β : ℝ`:
`log (∑ γ ∈ S, w γ * exp (β * ∑ i : Fin n, ω (i.1 + 1) (γ i)))`. -/
noncomputable def finitePathLogPartition {V : Type*} {n : ℕ}
    (S : Finset (Fin n → V)) (w : (Fin n → V) → ℝ) (β : ℝ) (ω : ℕ → V → ℝ) : ℝ :=
  Real.log (∑ γ ∈ S, w γ * Real.exp (β * ∑ i : Fin n, ω (i.1 + 1) (γ i)))

/-- Definitional expansion of `finitePathLogPartition`. -/
theorem finitePathLogPartition_def {V : Type*} {n : ℕ}
    (S : Finset (Fin n → V)) (w : (Fin n → V) → ℝ) (β : ℝ) (ω : ℕ → V → ℝ) :
    finitePathLogPartition S w β ω =
      Real.log (∑ γ ∈ S, w γ * Real.exp (β * ∑ i : Fin n, ω (i.1 + 1) (γ i))) := by
  rfl

/-- Uniform single-slice mean bound `max (|β| * ∫ |r| dν) |log (∫ exp(β r) dν)|` depending only
on `ν` and `β`. -/
noncomputable def liuWatbledMeanBound (ν : Measure ℝ) (β : ℝ) : ℝ :=
  max (|β| * ∫ r, |r| ∂ν) |Real.log (∫ r, Real.exp (β * r) ∂ν)|

/-- Definitional expansion of `liuWatbledMeanBound`. -/
theorem liuWatbledMeanBound_def (ν : Measure ℝ) (β : ℝ) :
    liuWatbledMeanBound ν β =
      max (|β| * ∫ r, |r| ∂ν) |Real.log (∫ r, Real.exp (β * r) ∂ν)| := by
  rfl

/-- `liuWatbledMeanBound ν β` is nonnegative. -/
theorem liuWatbledMeanBound_nonneg (ν : Measure ℝ) (β : ℝ) :
    0 ≤ liuWatbledMeanBound ν β :=
  le_max_of_le_right (abs_nonneg _)

/-- Subgaussian variance proxy constant `C_δ(ν, β)` in the one-sided Liu–Watbled exponential moment
bound `𝔼[exp(t (F - 𝔼[F]))] ≤ exp(n * C_δ(ν, β) * t^2)` for `|t| ≤ δ / 2` and `0 < δ ≤ 1/2`. -/
noncomputable def liuWatbledSubgaussianConstAt (ν : Measure ℝ) (β δ : ℝ) : ℝ :=
  (8 / δ ^ 2) * Real.exp (δ * liuWatbledMeanBound ν β) *
    (1 + (∫ r, Real.exp (β * r) ∂ν) + ∫ r, Real.exp ((-δ * β) * r) ∂ν)

/-- Definitional expansion of `liuWatbledSubgaussianConstAt`. -/
theorem liuWatbledSubgaussianConstAt_def (ν : Measure ℝ) (β δ : ℝ) :
    liuWatbledSubgaussianConstAt ν β δ =
      (8 / δ ^ 2) * Real.exp (δ * liuWatbledMeanBound ν β) *
        (1 + (∫ r, Real.exp (β * r) ∂ν) + ∫ r, Real.exp ((-δ * β) * r) ∂ν) := by
  rfl

/-- `liuWatbledSubgaussianConstAt ν β δ` is strictly positive whenever `0 < δ`. -/
theorem liuWatbledSubgaussianConstAt_pos (ν : Measure ℝ) (β : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    0 < liuWatbledSubgaussianConstAt ν β δ := by
  rw [liuWatbledSubgaussianConstAt_def]
  have h1 : 0 ≤ ∫ r, Real.exp (β * r) ∂ν := integral_nonneg fun _ ↦ Real.exp_nonneg _
  have h2 : 0 ≤ ∫ r, Real.exp ((-δ * β) * r) ∂ν := integral_nonneg fun _ ↦ Real.exp_nonneg _
  positivity

/-- Explicit exponential decay rate `c_δ(ν, β) = min (1 / (4 * C_δ(ν, β))) (δ / 4)` in the
one-sided Liu–Watbled concentration inequality. -/
noncomputable def liuWatbledConstantAt (ν : Measure ℝ) (β δ : ℝ) : ℝ :=
  min (1 / (4 * liuWatbledSubgaussianConstAt ν β δ)) (δ / 4)

/-- Definitional expansion of `liuWatbledConstantAt`. -/
theorem liuWatbledConstantAt_def (ν : Measure ℝ) (β δ : ℝ) :
    liuWatbledConstantAt ν β δ =
      min (1 / (4 * liuWatbledSubgaussianConstAt ν β δ)) (δ / 4) := by
  rfl

/-- `liuWatbledConstantAt ν β δ` is strictly positive whenever `0 < δ`. -/
theorem liuWatbledConstantAt_pos (ν : Measure ℝ) (β : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    0 < liuWatbledConstantAt ν β δ := by
  rw [liuWatbledConstantAt_def]
  have hC := liuWatbledSubgaussianConstAt_pos ν β hδ
  exact lt_min (by positivity) (by positivity)

/-- Subgaussian variance proxy constant `C(ν, β)` in the Liu–Watbled exponential moment bound
`𝔼[exp(t (F - 𝔼[F]))] ≤ exp(n * C(ν, β) * t^2)` for `|t| ≤ 1/4`. -/
noncomputable def liuWatbledSubgaussianConst (ν : Measure ℝ) (β : ℝ) : ℝ :=
  32 * Real.exp (liuWatbledMeanBound ν β / 2) *
    (2 + (∫ r, Real.exp (β * r) ∂ν) + ∫ r, Real.exp ((-β) * r) ∂ν)

/-- Definitional expansion of `liuWatbledSubgaussianConst`. -/
theorem liuWatbledSubgaussianConst_def (ν : Measure ℝ) (β : ℝ) :
    liuWatbledSubgaussianConst ν β =
      32 * Real.exp (liuWatbledMeanBound ν β / 2) *
        (2 + (∫ r, Real.exp (β * r) ∂ν) + ∫ r, Real.exp ((-β) * r) ∂ν) := by
  rfl

/-- `liuWatbledSubgaussianConst ν β` is strictly positive for every measure `ν` and `β : ℝ`. -/
theorem liuWatbledSubgaussianConst_pos (ν : Measure ℝ) (β : ℝ) :
    0 < liuWatbledSubgaussianConst ν β := by
  rw [liuWatbledSubgaussianConst_def]
  have h1 : 0 ≤ ∫ r, Real.exp (β * r) ∂ν := integral_nonneg fun _ ↦ Real.exp_nonneg _
  have h2 : 0 ≤ ∫ r, Real.exp ((-β) * r) ∂ν := integral_nonneg fun _ ↦ Real.exp_nonneg _
  positivity

/-- Explicit exponential decay rate `c(ν, β) = min (1 / (4 * C(ν, β))) (1 / 8)` in the
Liu–Watbled concentration inequality. -/
noncomputable def liuWatbledConstant (ν : Measure ℝ) (β : ℝ) : ℝ :=
  min (1 / (4 * liuWatbledSubgaussianConst ν β)) (1 / 8)

/-- Definitional expansion of `liuWatbledConstant`. -/
theorem liuWatbledConstant_def (ν : Measure ℝ) (β : ℝ) :
    liuWatbledConstant ν β = min (1 / (4 * liuWatbledSubgaussianConst ν β)) (1 / 8) := by
  rfl

/-- `liuWatbledConstant ν β` is strictly positive for every measure `ν` and `β : ℝ`. -/
theorem liuWatbledConstant_pos (ν : Measure ℝ) (β : ℝ) :
    0 < liuWatbledConstant ν β := by
  rw [liuWatbledConstant_def]
  have hC := liuWatbledSubgaussianConst_pos ν β
  exact lt_min (by positivity) (by norm_num)

/-- At `β = 0`, `finitePathLogPartition S w 0 ω = log (∑ γ ∈ S, w γ)`. -/
@[simp]
theorem finitePathLogPartition_zero {V : Type*} {n : ℕ}
    (S : Finset (Fin n → V)) (w : (Fin n → V) → ℝ) (ω : ℕ → V → ℝ) :
    finitePathLogPartition S w 0 ω = Real.log (∑ γ ∈ S, w γ) := by
  simp [finitePathLogPartition]

/-- At `β = 0`, `liuWatbledMeanBound ν 0 = 0` for any probability measure `ν`. -/
@[simp]
theorem liuWatbledMeanBound_zero (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    liuWatbledMeanBound ν 0 = 0 := by
  simp [liuWatbledMeanBound]

/-- At `β = 0`, `liuWatbledSubgaussianConst ν 0 = 128` for any probability measure `ν`. -/
@[simp]
theorem liuWatbledSubgaussianConst_zero (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    liuWatbledSubgaussianConst ν 0 = 128 := by
  simp [liuWatbledSubgaussianConst]; norm_num

/-- At `β = 0`, `liuWatbledConstant ν 0 = 1 / 512` for any probability measure `ν`. -/
@[simp]
theorem liuWatbledConstant_zero (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    liuWatbledConstant ν 0 = 1 / 512 := by
  simp [liuWatbledConstant]; norm_num

end Definitions

/-! ### Elementary exponential inequalities and single-slice MGF bound -/

section SingleSlice

private noncomputable abbrev sliceLaw (V : Type*) (ν : Measure ℝ) :
    Measure (V → ℝ) :=
  Measure.infinitePi (fun _ : V ↦ ν)

private noncomputable abbrev finEnvLaw (V : Type*) (n : ℕ) (ν : Measure ℝ) :
    Measure (Fin n → V → ℝ) :=
  Measure.pi (fun _ : Fin n ↦ sliceLaw V ν)

private noncomputable abbrev fullEnvLaw (V : Type*) (ν : Measure ℝ) :
    Measure (ℕ → V → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ sliceLaw V ν)

/-- Elementary bound `exp u ≤ 1 + u + (u ^ 2 / 2) * exp |u|` valid for all `u : ℝ`. -/
private lemma exp_le_one_add_add_half_sq_mul_exp_abs (u : ℝ) :
    Real.exp u ≤ 1 + u + (u ^ 2 / 2) * Real.exp |u| := by
  have mono0 : ∀ {f f' : ℝ → ℝ}, (∀ s, HasDerivAt f (f' s) s) →
      (∀ s ≥ 0, 0 ≤ f' s) → f 0 = 0 → ∀ x ≥ 0, 0 ≤ f x := fun hd hnn h0 x hx ↦ by
    have hm := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      (fun s _ ↦ (hd s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hd s).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [(hd s).deriv]; exact hnn s (interior_subset hs))
    exact h0 ▸ hm (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx hx
  have hsq : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) s s := fun s ↦ by
    simpa [pow_one] using (hasDerivAt_pow 2 s).div_const (2 : ℝ)
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    let g : ℝ → ℝ := fun s ↦ 1 + (s + s ^ 2 / 2 - 1) * Real.exp s
    have hg : ∀ s ≥ 0, 0 ≤ g s := mono0 (f' := fun s ↦ (s ^ 2 / 2 + 2 * s) * Real.exp s)
      (fun s ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ x + x ^ 2 / 2 - 1) (1 + s) s := by
          simpa using ((hasDerivAt_id s).add (hsq s)).sub_const (1 : ℝ)
        have h2 := (h1.mul (Real.hasDerivAt_exp s)).const_add (1 : ℝ)
        rwa [show (1 + s) * Real.exp s + (s + s ^ 2 / 2 - 1) * Real.exp s =
          (s ^ 2 / 2 + 2 * s) * Real.exp s by ring] at h2)
      (fun s hs ↦ by positivity) (by simp [g])
    have hf := mono0 (f := fun s ↦ 1 + s + (s ^ 2 / 2) * Real.exp s - Real.exp s) (f' := g)
      (fun s ↦ by
        have h1 := (((hasDerivAt_id s).const_add (1 : ℝ)).add
          ((hsq s).mul (Real.hasDerivAt_exp s))).sub (Real.hasDerivAt_exp s)
        rwa [show 1 + (s * Real.exp s + s ^ 2 / 2 * Real.exp s) - Real.exp s = g s by
          dsimp [g]; ring] at h1)
      hg (by simp) u hu
    linarith
  · rw [abs_of_nonpos hu]
    have hv : 0 ≤ -u := neg_nonneg.mpr hu
    have hh := mono0 (f := fun s ↦ 1 - s + s ^ 2 / 2 - Real.exp (-s))
      (f' := fun s ↦ -1 + s + Real.exp (-s))
      (fun s ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2) (-1 + s) s := by
          simpa [zero_sub] using ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)).fun_add
            (hsq s)
        have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-s)) s := by
          simpa [Function.comp_def] using (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
        simpa [sub_neg_eq_add] using h1.fun_sub h2)
      (fun s _ ↦ by linarith [Real.add_one_le_exp (-s)]) (by simp) (-u) hv
    have hexp : 1 ≤ Real.exp (-u) := Real.one_le_exp hv
    have hsq' : u ^ 2 / 2 ≤ (u ^ 2 / 2) * Real.exp (-u) := by nlinarith [sq_nonneg u]
    simp only [neg_neg, neg_sq] at hh
    linarith

private lemma exp_mul_le_linear_add_quad_exp_delta {δ t y : ℝ} (hδ : 0 < δ) (ht : |t| ≤ δ / 2) :
    Real.exp (t * y) ≤
      1 + t * y + (8 / δ ^ 2) * t ^ 2 * (Real.exp (δ * y) + Real.exp (-(δ * y))) := by
  have h1 := exp_le_one_add_add_half_sq_mul_exp_abs (t * y)
  have h_abs : |t * y| ≤ (δ / 2) * |y| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right ht (abs_nonneg y)
  have h_y2 : y ^ 2 ≤ (16 / δ ^ 2) * Real.exp ((δ / 2) * |y|) := by
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (δ / 4) * |y|)
      (by linarith [Real.add_one_le_exp ((δ / 4) * |y|)] :
        (δ / 4) * |y| ≤ Real.exp ((δ / 4) * |y|)) 2
    rw [← Real.exp_nat_mul, show (2 : ℕ) * ((δ / 4) * |y|) = (δ / 2) * |y| by ring, mul_pow,
      div_pow, sq_abs] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 16 / δ ^ 2)
    have hsimp : (16 / δ ^ 2) * (δ ^ 2 / 4 ^ 2 * y ^ 2) = y ^ 2 := by
      field_simp [hδ.ne']; ring
    linarith [hsimp]
  have he_delta : Real.exp (δ * |y|) ≤ Real.exp (δ * y) + Real.exp (-(δ * y)) := by
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]; linarith [Real.exp_nonneg (-(δ * y))]
    · rw [abs_of_nonpos hy, mul_neg]; linarith [Real.exp_nonneg (δ * y)]
  have h_prod : y ^ 2 * Real.exp |t * y| ≤
      (16 / δ ^ 2) * (Real.exp (δ * y) + Real.exp (-(δ * y))) := by
    calc y ^ 2 * Real.exp |t * y|
        ≤ ((16 / δ ^ 2) * Real.exp ((δ / 2) * |y|)) * Real.exp ((δ / 2) * |y|) :=
          mul_le_mul h_y2 (Real.exp_le_exp.mpr h_abs) (Real.exp_nonneg _) (by positivity)
      _ = (16 / δ ^ 2) * Real.exp (δ * |y|) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ (16 / δ ^ 2) * (Real.exp (δ * y) + Real.exp (-(δ * y))) :=
          mul_le_mul_of_nonneg_left he_delta (by positivity)
  have h_bound := mul_le_mul_of_nonneg_left h_prod (by positivity : 0 ≤ t ^ 2 / 2)
  have h_mid : ((t * y) ^ 2 / 2) * Real.exp |t * y| = (t ^ 2 / 2) * (y ^ 2 * Real.exp |t * y|) := by
    ring
  have h_rhs : (t ^ 2 / 2) * ((16 / δ ^ 2) * (Real.exp (δ * y) + Real.exp (-(δ * y)))) =
      (8 / δ ^ 2) * t ^ 2 * (Real.exp (δ * y) + Real.exp (-(δ * y))) := by ring
  linarith

private lemma rpow_le_one_add {x δ : ℝ} (hx : 0 ≤ x) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    x ^ δ ≤ 1 + x := by
  rcases le_total x 1 with hx1 | hx1
  · exact (Real.rpow_le_one hx hx1 hδ0).trans (by linarith)
  · exact (Real.rpow_le_rpow_of_exponent_le hx1 hδ1).trans (by rw [Real.rpow_one]; linarith)

private lemma integrable_abs_of_two_sided_exp {ν : Measure ℝ} {a : ℝ} (ha : 0 < a)
    (hp : Integrable (fun r : ℝ ↦ Real.exp (a * r)) ν)
    (hn : Integrable (fun r : ℝ ↦ Real.exp ((-a) * r)) ν) :
    Integrable (fun r : ℝ ↦ |r|) ν := by
  refine ((hp.add hn).div_const a).mono' (by fun_prop) (Eventually.of_forall fun r ↦ ?_)
  simp only [Real.norm_eq_abs, abs_abs, Pi.add_apply, neg_mul]
  rw [le_div_iff₀ ha]
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr]; linarith [Real.add_one_le_exp (a * r), Real.exp_nonneg (-(a * r))]
  · rw [abs_of_nonpos hr]; linarith [Real.add_one_le_exp (-(a * r)), Real.exp_nonneg (a * r)]

private noncomputable def sliceLogSumExp {V : Type*} (T : Finset V) (p : V → ℝ) (β : ℝ)
    (ξ : V → ℝ) : ℝ :=
  Real.log (∑ v ∈ T, p v * Real.exp (β * ξ v))

private lemma measurable_sliceLogSumExp {V : Type*} (T : Finset V) (p : V → ℝ) (β : ℝ) :
    Measurable (sliceLogSumExp T p β) :=
  Real.measurable_log.comp (Finset.measurable_sum T fun v _ ↦ measurable_const.mul
    (Real.measurable_exp.comp (measurable_const.mul (measurable_pi_apply v))))

private lemma sum_mul_exp_pos {ι : Type*} (T : Finset ι) {p : ι → ℝ}
    (hp_nn : ∀ v ∈ T, 0 ≤ p v) (hp_sum : ∑ v ∈ T, p v = 1) (f : ι → ℝ) :
    0 < ∑ v ∈ T, p v * Real.exp (f v) := by
  have hne : ∃ v ∈ T, 0 < p v := by
    by_contra h; push Not at h
    linarith [Finset.sum_eq_zero fun v hv ↦ le_antisymm (h v hv) (hp_nn v hv)]
  obtain ⟨v₀, hv₀, hpos⟩ := hne
  exact lt_of_lt_of_le (mul_pos hpos (Real.exp_pos (f v₀)))
    (Finset.single_le_sum (fun v hv ↦ mul_nonneg (hp_nn v hv) (Real.exp_nonneg _)) hv₀)

private lemma log_sum_exp_bounds {ι : Type*} (T : Finset ι) {p : ι → ℝ}
    (hp_nn : ∀ v ∈ T, 0 ≤ p v) (hp_sum : ∑ v ∈ T, p v = 1) (f : ι → ℝ) :
    ∑ v ∈ T, p v * f v ≤ Real.log (∑ v ∈ T, p v * Real.exp (f v)) ∧
      Real.log (∑ v ∈ T, p v * Real.exp (f v)) ≤ ∑ v ∈ T, |f v| := by
  have hZpos := sum_mul_exp_pos T hp_nn hp_sum f
  constructor
  · have hj := convexOn_exp.map_sum_le hp_nn hp_sum (fun v _ ↦ Set.mem_univ (f v))
    simp only [smul_eq_mul] at hj
    exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hj)
  · have hup : ∑ v ∈ T, p v * Real.exp (f v) ≤ Real.exp (∑ u ∈ T, |f u|) :=
      (Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr ((le_abs_self (f v)).trans
          (Finset.single_le_sum (fun u _ ↦ abs_nonneg (f u)) hv))) (hp_nn v hv)).trans_eq
        (by rw [← Finset.sum_mul, hp_sum, one_mul])
    exact (Real.log_le_log hZpos hup).trans_eq (Real.log_exp _)

private lemma abs_log_sum_exp_le {ι : Type*} (T : Finset ι) {p : ι → ℝ}
    (hp_nn : ∀ v ∈ T, 0 ≤ p v) (hp_sum : ∑ v ∈ T, p v = 1) (f : ι → ℝ) :
    |Real.log (∑ v ∈ T, p v * Real.exp (f v))| ≤ ∑ v ∈ T, |f v| := by
  obtain ⟨hlow, hup⟩ := log_sum_exp_bounds T hp_nn hp_sum f
  refine abs_le.mpr ⟨?_, hup⟩
  have h1 : -∑ v ∈ T, |f v| ≤ ∑ v ∈ T, p v * f v := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun v hv ↦ (abs_le.mp ?_).1
    rw [abs_mul, abs_of_nonneg (hp_nn v hv)]
    exact mul_le_of_le_one_left (abs_nonneg _) ((Finset.single_le_sum hp_nn hv).trans_eq hp_sum)
  linarith

private lemma integrable_and_integral_eval_sliceLaw {V : Type*} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {f : ℝ → ℝ} (hf : Integrable f ν) (v : V) :
    Integrable (fun ξ : V → ℝ ↦ f (ξ v)) (sliceLaw V ν) ∧
      ∫ ξ, f (ξ v) ∂(sliceLaw V ν) = ∫ r, f r ∂ν := by
  have hmap : (sliceLaw V ν).map (fun ξ : V → ℝ ↦ ξ v) = ν := Measure.infinitePi_map_eval _ v
  have hf' : Integrable f ((sliceLaw V ν).map (fun ξ : V → ℝ ↦ ξ v)) := hmap.symm ▸ hf
  refine ⟨(integrable_map_measure hf'.1 (measurable_pi_apply v).aemeasurable).mp hf', ?_⟩
  have heq := integral_map (μ := sliceLaw V ν) (measurable_pi_apply v).aemeasurable hf'.1
  rw [hmap] at heq; exact heq.symm

private lemma integrable_and_integral_sum_sliceLaw {V : Type*} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {f : ℝ → ℝ} (hf : Integrable f ν) (T : Finset V) {p : V → ℝ}
    (hp_sum : ∑ v ∈ T, p v = 1) :
    Integrable (fun ξ : V → ℝ ↦ ∑ v ∈ T, p v * f (ξ v)) (sliceLaw V ν) ∧
      ∫ ξ, (∑ v ∈ T, p v * f (ξ v)) ∂(sliceLaw V ν) = ∫ r, f r ∂ν := by
  have ht : ∀ v ∈ T, Integrable (fun ξ : V → ℝ ↦ p v * f (ξ v)) (sliceLaw V ν) := fun v _ ↦
    (integrable_and_integral_eval_sliceLaw hf v).1.const_mul (p v)
  refine ⟨integrable_finsetSum T ht, ?_⟩
  rw [integral_finsetSum T ht,
    Finset.sum_congr rfl fun v _ ↦ by
      rw [integral_const_mul, (integrable_and_integral_eval_sliceLaw hf v).2],
    ← Finset.sum_mul, hp_sum, one_mul]

private lemma integrable_and_abs_integral_sliceLogSumExp {V : Type*} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (habs_int : Integrable (fun r : ℝ ↦ |r|) ν)
    {β : ℝ} (hνβ : Integrable (fun r : ℝ ↦ Real.exp (β * r)) ν)
    (T : Finset V) {p : V → ℝ} (hp_nn : ∀ v ∈ T, 0 ≤ p v) (hp_sum : ∑ v ∈ T, p v = 1) :
    Integrable (sliceLogSumExp T p β) (sliceLaw V ν) ∧
      |∫ ξ, sliceLogSumExp T p β ξ ∂(sliceLaw V ν)| ≤ liuWatbledMeanBound ν β := by
  have hid_int : Integrable (fun r : ℝ ↦ r) ν :=
    habs_int.mono' (by fun_prop) (Eventually.of_forall fun _ ↦ by simp)
  have hdom : Integrable (fun ξ : V → ℝ ↦ ∑ v ∈ T, |β * ξ v|) (sliceLaw V ν) :=
    integrable_finsetSum T fun v _ ↦ by
      simpa [abs_mul] using (integrable_and_integral_eval_sliceLaw habs_int v).1.const_mul |β|
  have hint : Integrable (sliceLogSumExp T p β) (sliceLaw V ν) :=
    hdom.mono' (measurable_sliceLogSumExp T p β).aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs]; exact abs_log_sum_exp_le T hp_nn hp_sum fun v ↦ β * ξ v)
  refine ⟨hint, ?_⟩
  obtain ⟨hlow_int, hlow_eq⟩ := integrable_and_integral_sum_sliceLaw (hid_int.const_mul β) T hp_sum
  have hlow : β * ∫ r, r ∂ν ≤ ∫ ξ, sliceLogSumExp T p β ξ ∂(sliceLaw V ν) := by
    have h1 := integral_mono hlow_int hint fun ξ ↦
      (log_sum_exp_bounds T hp_nn hp_sum fun v ↦ β * ξ v).1
    rwa [hlow_eq, integral_const_mul] at h1
  obtain ⟨hZ_int, hZ_mean⟩ := integrable_and_integral_sum_sliceLaw hνβ T hp_sum
  have hup : ∫ ξ, sliceLogSumExp T p β ξ ∂(sliceLaw V ν) ≤ Real.log (∫ r, Real.exp (β * r) ∂ν) := by
    have hjen := ConvexOn.map_integral_le convexOn_exp continuous_exp.continuousOn
      isClosed_univ (Eventually.of_forall fun _ ↦ Set.mem_univ _) hint
      (hZ_int.congr (Eventually.of_forall fun ξ ↦
        (Real.exp_log (sum_mul_exp_pos T hp_nn hp_sum fun v ↦ β * ξ v)).symm))
    have hexp_eq : ∫ ξ, Real.exp (sliceLogSumExp T p β ξ) ∂(sliceLaw V ν) =
        ∫ r, Real.exp (β * r) ∂ν := by
      rw [← hZ_mean]
      exact integral_congr_ae (Eventually.of_forall fun ξ ↦
        Real.exp_log (sum_mul_exp_pos T hp_nn hp_sum fun v ↦ β * ξ v))
    rw [hexp_eq] at hjen
    exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hjen)
  refine abs_le.mpr ⟨?_, hup.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have h_abs : |β * ∫ r, r ∂ν| ≤ |β| * ∫ r, |r| ∂ν := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (abs_nonneg β)
  linarith [(abs_le.mp h_abs).1,
    le_max_left (|β| * ∫ r, |r| ∂ν) |Real.log (∫ r, Real.exp (β * r) ∂ν)|,
    liuWatbledMeanBound_def ν β]

private lemma integral_exp_mul_sub_sliceLogSumExp_le_at {V : Type*} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (habs_int : Integrable (fun r : ℝ ↦ |r|) ν)
    {β δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hνβ : Integrable (fun r : ℝ ↦ Real.exp (β * r)) ν)
    (hνneg : Integrable (fun r : ℝ ↦ Real.exp ((-δ * β) * r)) ν)
    (T : Finset V) {p : V → ℝ} (hp_nn : ∀ v ∈ T, 0 ≤ p v) (hp_sum : ∑ v ∈ T, p v = 1)
    (t : ℝ) (ht : |t| ≤ δ / 2) :
    Integrable (fun ξ : V → ℝ ↦
      Real.exp (t * (sliceLogSumExp T p β ξ - ∫ ξ', sliceLogSumExp T p β ξ' ∂(sliceLaw V ν))))
      (sliceLaw V ν) ∧
    ∫ ξ, Real.exp (t * (sliceLogSumExp T p β ξ -
      ∫ ξ', sliceLogSumExp T p β ξ' ∂(sliceLaw V ν))) ∂(sliceLaw V ν) ≤
      Real.exp (liuWatbledSubgaussianConstAt ν β δ * t ^ 2) := by
  obtain ⟨hV_int, hV_mean_abs⟩ :=
    integrable_and_abs_integral_sliceLogSumExp habs_int hνβ T hp_nn hp_sum
  let m : ℝ := ∫ ξ', sliceLogSumExp T p β ξ' ∂(sliceLaw V ν)
  let B : ℝ := liuWatbledMeanBound ν β
  let Z : (V → ℝ) → ℝ := fun ξ ↦ ∑ v ∈ T, p v * Real.exp (β * ξ v)
  let Zneg : (V → ℝ) → ℝ := fun ξ ↦ ∑ v ∈ T, p v * Real.exp ((-δ * β) * ξ v)
  obtain ⟨hZ_int, hZ_eq⟩ := integrable_and_integral_sum_sliceLaw hνβ T hp_sum
  obtain ⟨hZneg_int, hZneg_eq⟩ := integrable_and_integral_sum_sliceLaw hνneg T hp_sum
  let dom : (V → ℝ) → ℝ := fun ξ ↦
    1 + t * (sliceLogSumExp T p β ξ - m) +
      (8 / δ ^ 2) * t ^ 2 * Real.exp (δ * B) * (1 + Z ξ + Zneg ξ)
  have hsub_int : Integrable (fun ξ ↦ sliceLogSumExp T p β ξ - m) (sliceLaw V ν) :=
    hV_int.sub (integrable_const m)
  have h1Z_int : Integrable (fun ξ ↦ 1 + Z ξ) (sliceLaw V ν) :=
    (integrable_const (1 : ℝ)).add hZ_int
  have hlin_int : Integrable (fun ξ ↦ 1 + t * (sliceLogSumExp T p β ξ - m)) (sliceLaw V ν) :=
    (integrable_const (1 : ℝ)).add (hsub_int.const_mul t)
  have hquad_int : Integrable (fun ξ ↦ 1 + Z ξ + Zneg ξ) (sliceLaw V ν) := h1Z_int.add hZneg_int
  have hdom_int : Integrable dom (sliceLaw V ν) := hlin_int.add (hquad_int.const_mul _)
  have hpt : ∀ ξ : V → ℝ, Real.exp (t * (sliceLogSumExp T p β ξ - m)) ≤ dom ξ := fun ξ ↦ by
    have h1 := exp_mul_le_linear_add_quad_exp_delta (y := sliceLogSumExp T p β ξ - m) hδ0 ht
    have hZpos : 0 < Z ξ := sum_mul_exp_pos T hp_nn hp_sum fun v ↦ β * ξ v
    have he_pos : Real.exp (δ * (sliceLogSumExp T p β ξ - m)) ≤
        Real.exp (δ * B) * (1 + Z ξ) := by
      have hpow : Real.exp (δ * sliceLogSumExp T p β ξ) = (Z ξ) ^ δ := by
        rw [Real.rpow_def_of_pos hZpos, sliceLogSumExp, mul_comm]
      rw [mul_sub, sub_eq_add_neg, Real.exp_add, mul_comm, hpow]
      exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp hV_mean_abs).1]))
        (rpow_le_one_add hZpos.le hδ0.le hδ1) (Real.rpow_nonneg hZpos.le δ) (Real.exp_nonneg _)
    have he_neg : Real.exp (-(δ * (sliceLogSumExp T p β ξ - m))) ≤
        Real.exp (δ * B) * Zneg ξ := by
      have hlow : ∑ v ∈ T, p v * (β * ξ v) ≤ sliceLogSumExp T p β ξ :=
        (log_sum_exp_bounds T hp_nn hp_sum fun v ↦ β * ξ v).1
      have hnegV : -(δ * sliceLogSumExp T p β ξ) ≤ ∑ v ∈ T, p v * ((-δ * β) * ξ v) := by
        have hmul := mul_le_mul_of_nonpos_left hlow (show -δ ≤ 0 by linarith)
        rw [Finset.mul_sum] at hmul
        refine (show -(δ * sliceLogSumExp T p β ξ) = (-δ) * sliceLogSumExp T p β ξ by ring).trans_le
          (hmul.trans_eq (Finset.sum_congr rfl fun v _ ↦ by ring))
      have hjen : Real.exp (-(δ * sliceLogSumExp T p β ξ)) ≤ Zneg ξ :=
        (Real.exp_le_exp.mpr hnegV).trans (by
          simpa [Zneg, smul_eq_mul] using
            convexOn_exp.map_sum_le hp_nn hp_sum (fun v _ ↦ Set.mem_univ ((-δ * β) * ξ v)))
      rw [show -(δ * (sliceLogSumExp T p β ξ - m)) = δ * m + -(δ * sliceLogSumExp T p β ξ) by ring,
        Real.exp_add]
      exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp hV_mean_abs).2]))
        hjen (Real.exp_nonneg _) (Real.exp_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left (show Real.exp (δ * (sliceLogSumExp T p β ξ - m)) +
      Real.exp (-(δ * (sliceLogSumExp T p β ξ - m))) ≤
        Real.exp (δ * B) * (1 + Z ξ + Zneg ξ) by linarith) (by positivity : 0 ≤ (8 / δ ^ 2) * t ^ 2)
    dsimp [dom]; linarith
  have hexp_int : Integrable (fun ξ ↦ Real.exp (t * (sliceLogSumExp T p β ξ - m)))
      (sliceLaw V ν) :=
    hdom_int.mono' (Real.measurable_exp.comp
      (measurable_const.mul ((measurable_sliceLogSumExp T p β).sub
        measurable_const))).aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]; exact hpt ξ)
  refine ⟨hexp_int, ?_⟩
  have hdom_eq : ∫ ξ, dom ξ ∂(sliceLaw V ν) =
      1 + liuWatbledSubgaussianConstAt ν β δ * t ^ 2 := by
    have hlin : ∫ ξ, (1 + t * (sliceLogSumExp T p β ξ - m)) ∂(sliceLaw V ν) = 1 := by
      rw [integral_add (integrable_const (1 : ℝ)) (hsub_int.const_mul t), integral_const,
        probReal_univ, one_smul, integral_const_mul, integral_sub hV_int (integrable_const m),
        integral_const, probReal_univ, one_smul]
      dsimp [m]; ring
    have hquad : ∫ ξ, (1 + Z ξ + Zneg ξ) ∂(sliceLaw V ν) =
        1 + (∫ r, Real.exp (β * r) ∂ν) + ∫ r, Real.exp ((-δ * β) * r) ∂ν := by
      rw [integral_add h1Z_int hZneg_int, integral_add (integrable_const (1 : ℝ)) hZ_int,
        integral_const, probReal_univ, one_smul, hZ_eq, hZneg_eq]
    dsimp [dom]
    rw [integral_add hlin_int (hquad_int.const_mul _), hlin, integral_const_mul, hquad,
      liuWatbledSubgaussianConstAt_def]
    ring
  calc ∫ ξ, Real.exp (t * (sliceLogSumExp T p β ξ - m)) ∂(sliceLaw V ν)
      ≤ 1 + liuWatbledSubgaussianConstAt ν β δ * t ^ 2 :=
        hdom_eq ▸ integral_mono hexp_int hdom_int hpt
    _ ≤ Real.exp (liuWatbledSubgaussianConstAt ν β δ * t ^ 2) := by
        linarith [Real.add_one_le_exp (liuWatbledSubgaussianConstAt ν β δ * t ^ 2)]

end SingleSlice

/-! ### Finite-product martingale difference induction -/

section FiniteProductInduction

private lemma measurePreserving_update_pi {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {n : ℕ} (j : Fin n) :
    MeasurePreserving (fun p : α × (Fin n → α) ↦ Function.update p.2 j p.1)
      (μ.prod (Measure.pi (fun _ : Fin n ↦ μ))) (Measure.pi (fun _ : Fin n ↦ μ)) := by
  have hmeas : Measurable (fun p : α × (Fin n → α) ↦ Function.update p.2 j p.1) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    by_cases hij : i = j
    · subst hij; simpa using measurable_fst
    · simp only [Function.update_of_ne hij]; exact (measurable_pi_apply i).comp measurable_snd
  refine ⟨hmeas, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : α × (Fin n → α) ↦ Function.update p.2 j p.1) ⁻¹' (Set.univ.pi s) =
      s j ×ˢ Set.univ.pi (Function.update s j Set.univ) := by
    ext ⟨a, x⟩; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    exact ⟨fun h ↦ ⟨by simpa using h j, fun i ↦ by
        by_cases hij : i = j
        · subst hij; simp
        · simpa [Function.update_of_ne hij] using h i⟩,
      fun ⟨ha, hx⟩ i ↦ by
        by_cases hij : i = j
        · subst hij; simpa using ha
        · simpa [Function.update_of_ne hij] using hx i⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  have hprod : ∏ i : Fin n, μ (Function.update s j Set.univ i) =
      ∏ i ∈ Finset.univ.erase j, μ (s i) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [Function.update_self, measure_univ, one_mul]
    exact Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hprod]
  exact Finset.mul_prod_erase Finset.univ (fun i ↦ μ (s i)) (Finset.mem_univ j)

private noncomputable def finLogPart {V : Type*} {n : ℕ}
    (S : Finset (Fin n → V)) (w : (Fin n → V) → ℝ) (β : ℝ) (x : Fin n → V → ℝ) : ℝ :=
  Real.log (∑ γ ∈ S, w γ * Real.exp (β * ∑ i : Fin n, x i (γ i)))

private def mergeAt {V : Type*} {n : ℕ} (k : ℕ) (x z : Fin n → V → ℝ) : Fin n → V → ℝ :=
  fun i ↦ if i.1 < k then x i else z i

private lemma measurable_mergeAt {V : Type*} {n : ℕ} (k : ℕ) :
    Measurable (fun p : (Fin n → V → ℝ) × (Fin n → V → ℝ) ↦ mergeAt k p.1 p.2) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  dsimp [mergeAt]; split_ifs
  · exact (measurable_pi_apply i).comp measurable_fst
  · exact (measurable_pi_apply i).comp measurable_snd

private lemma measurable_finLogPart {V : Type*} {n : ℕ}
    (S : Finset (Fin n → V)) (w : (Fin n → V) → ℝ) (β : ℝ) :
    Measurable (finLogPart S w β) :=
  Real.measurable_log.comp (Finset.measurable_sum S fun γ _ ↦ measurable_const.mul
    (Real.measurable_exp.comp (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply (γ i)).comp (measurable_pi_apply i)))))

private lemma integrable_finLogPart {V : Type*} {n : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (habs_int : Integrable (fun r : ℝ ↦ |r|) ν)
    (S : Finset (Fin n → V)) {w : (Fin n → V) → ℝ}
    (hw_nn : ∀ γ ∈ S, 0 ≤ w γ) (hw_sum : ∑ γ ∈ S, w γ = 1) (β : ℝ) :
    Integrable (finLogPart S w β) (finEnvLaw V n ν) := by
  have hcoord : ∀ (i : Fin n) (v : V), Integrable (fun x : Fin n → V → ℝ ↦ |x i v|)
      (finEnvLaw V n ν) := fun i v ↦
    (measurePreserving_eval (fun _ : Fin n ↦ sliceLaw V ν) i).integrable_comp_of_integrable
      (integrable_and_integral_eval_sliceLaw habs_int v).1
  have hdom : Integrable (fun x : Fin n → V → ℝ ↦ ∑ γ ∈ S, ∑ i : Fin n, |β| * |x i (γ i)|)
      (finEnvLaw V n ν) :=
    integrable_finsetSum S fun γ _ ↦ integrable_finsetSum Finset.univ fun i _ ↦
      (hcoord i (γ i)).const_mul |β|
  refine hdom.mono' (measurable_finLogPart S w β).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |finLogPart S w β x|
      ≤ ∑ γ ∈ S, |β * ∑ i : Fin n, x i (γ i)| :=
        abs_log_sum_exp_le S hw_nn hw_sum fun γ ↦ β * ∑ i : Fin n, x i (γ i)
    _ ≤ ∑ γ ∈ S, ∑ i : Fin n, |β| * |x i (γ i)| := Finset.sum_le_sum fun γ _ ↦ by
        rw [abs_mul, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg β)

private noncomputable def condLogPart {V : Type*} {n : ℕ} (ν : Measure ℝ)
    (S : Finset (Fin n → V)) (w : (Fin n → V) → ℝ) (β : ℝ) (k : ℕ) (x : Fin n → V → ℝ) : ℝ :=
  ∫ z, finLogPart S w β (mergeAt k x z) ∂(finEnvLaw V n ν)

private lemma measurePreserving_mergeAt {V : Type*} {n : ℕ} (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (k : ℕ) :
    MeasurePreserving (fun p : (Fin n → V → ℝ) × (Fin n → V → ℝ) ↦ mergeAt k p.1 p.2)
      ((finEnvLaw V n ν).prod (finEnvLaw V n ν)) (finEnvLaw V n ν) := by
  refine ⟨measurable_mergeAt k, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply (measurable_mergeAt k) (MeasurableSet.univ_pi hs)]
  let s1 : Fin n → Set (V → ℝ) := fun i ↦ if i.1 < k then s i else Set.univ
  let s2 : Fin n → Set (V → ℝ) := fun i ↦ if i.1 < k then Set.univ else s i
  have hpre : (fun p : (Fin n → V → ℝ) × (Fin n → V → ℝ) ↦ mergeAt k p.1 p.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi s1) ×ˢ (Set.univ.pi s2) := by
    ext ⟨x, z⟩; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, mergeAt, s1, s2]
    exact ⟨fun h ↦ ⟨fun i ↦ by split_ifs with hi <;> [simpa [hi] using h i; trivial],
        fun i ↦ by split_ifs with hi <;> [trivial; simpa [hi] using h i]⟩,
      fun ⟨hx, hz⟩ i ↦ by split_ifs with hi <;> [simpa [hi] using hx i; simpa [hi] using hz i]⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp [s1, s2]; split_ifs <;> simp

private lemma finLogPart_update_eq_add_sliceLogSumExp {V : Type*} {n : ℕ}
    (S : Finset (Fin n → V)) {w : (Fin n → V) → ℝ}
    (hw_nn : ∀ γ ∈ S, 0 ≤ w γ) (hw_sum : ∑ γ ∈ S, w γ = 1) (β : ℝ)
    (j : Fin n) (y : Fin n → V → ℝ) :
    ∃ (c : ℝ) (T : Finset V) (p : V → ℝ),
      (∀ v ∈ T, 0 ≤ p v) ∧ ∑ v ∈ T, p v = 1 ∧
      ∀ ξ : V → ℝ, finLogPart S w β (Function.update y j ξ) = c + sliceLogSumExp T p β ξ := by
  classical
  let a : (Fin n → V) → ℝ := fun γ ↦ w γ * Real.exp (β * ∑ i ∈ Finset.univ.erase j, y i (γ i))
  have ha_nn : ∀ γ ∈ S, 0 ≤ a γ := fun γ hγ ↦ mul_nonneg (hw_nn γ hγ) (Real.exp_nonneg _)
  let A : ℝ := ∑ γ ∈ S, a γ
  have hA_pos : 0 < A := sum_mul_exp_pos S hw_nn hw_sum fun γ ↦
    β * ∑ i ∈ Finset.univ.erase j, y i (γ i)
  let T : Finset V := S.image (fun γ ↦ γ j)
  let p : V → ℝ := fun v ↦ (∑ γ ∈ S.filter (fun γ ↦ γ j = v), a γ) / A
  have hp_nn : ∀ v ∈ T, 0 ≤ p v := fun v _ ↦
    div_nonneg (Finset.sum_nonneg fun γ hγ ↦ ha_nn γ (Finset.mem_filter.mp hγ).1) hA_pos.le
  have hp_sum : ∑ v ∈ T, p v = 1 := by
    dsimp [p]
    rw [← Finset.sum_div, Finset.sum_fiberwise_of_maps_to (s := S) (t := T) (g := fun γ ↦ γ j)
      (fun γ hγ ↦ Finset.mem_image_of_mem _ hγ) a, div_self hA_pos.ne']
  refine ⟨Real.log A, T, p, hp_nn, hp_sum, fun ξ ↦ ?_⟩
  have hsum_eq : ∑ γ ∈ S, w γ * Real.exp (β * ∑ i : Fin n, Function.update y j ξ i (γ i)) =
      A * ∑ v ∈ T, p v * Real.exp (β * ξ v) := by
    have h1 : ∀ γ ∈ S, w γ * Real.exp (β * ∑ i : Fin n, Function.update y j ξ i (γ i)) =
        a γ * Real.exp (β * ξ (γ j)) := fun γ _ ↦ by
      have hsplit : ∑ i : Fin n, Function.update y j ξ i (γ i) =
          ξ (γ j) + ∑ i ∈ Finset.univ.erase j, y i (γ i) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
        exact congrArg (ξ (γ j) + ·) (Finset.sum_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
      rw [hsplit, mul_add, Real.exp_add]; dsimp [a]; ring
    rw [Finset.sum_congr rfl h1, ← Finset.sum_fiberwise_of_maps_to (s := S) (t := T)
      (g := fun γ ↦ γ j) (fun γ hγ ↦ Finset.mem_image_of_mem _ hγ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hinner : ∑ γ ∈ S.filter (fun γ ↦ γ j = v), a γ * Real.exp (β * ξ (γ j)) =
        (∑ γ ∈ S.filter (fun γ ↦ γ j = v), a γ) * Real.exp (β * ξ v) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun γ hγ ↦ by rw [(Finset.mem_filter.mp hγ).2]
    rw [hinner]; dsimp [p]; field_simp [hA_pos.ne']
  rw [finLogPart, sliceLogSumExp, hsum_eq,
    Real.log_mul hA_pos.ne' (sum_mul_exp_pos T hp_nn hp_sum fun v ↦ β * ξ v).ne']

private lemma lintegral_exp_mul_condLogPart_diff_le {V : Type*} {n : ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (habs_int : Integrable (fun r : ℝ ↦ |r|) ν)
    {β δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hνβ : Integrable (fun r : ℝ ↦ Real.exp (β * r)) ν)
    (hνneg : Integrable (fun r : ℝ ↦ Real.exp ((-δ * β) * r)) ν)
    (S : Finset (Fin n → V)) {w : (Fin n → V) → ℝ}
    (hw_nn : ∀ γ ∈ S, 0 ≤ w γ) (hw_sum : ∑ γ ∈ S, w γ = 1) (t : ℝ) (ht : |t| ≤ δ / 2)
    {k : ℕ} (hk : k < n) (x : Fin n → V → ℝ)
    (h_int_xz : Integrable (fun p : (V → ℝ) × (Fin n → V → ℝ) ↦
      finLogPart S w β (Function.update (mergeAt k x p.2) ⟨k, hk⟩ p.1))
      ((sliceLaw V ν).prod (finEnvLaw V n ν))) :
    ∫⁻ ξ, ENNReal.ofReal (Real.exp (t * (condLogPart ν S w β (k + 1) (Function.update x ⟨k, hk⟩ ξ) -
        condLogPart ν S w β k x))) ∂(sliceLaw V ν) ≤
      ENNReal.ofReal (Real.exp (liuWatbledSubgaussianConstAt ν β δ * t ^ 2)) := by
  let j : Fin n := ⟨k, hk⟩
  let g : (V → ℝ) → (Fin n → V → ℝ) → ℝ := fun ξ z ↦
    finLogPart S w β (Function.update (mergeAt k x z) j ξ)
  have hmp : MeasurePreserving (fun p : (V → ℝ) × (Fin n → V → ℝ) ↦ Function.update p.2 j p.1)
      ((sliceLaw V ν).prod (finEnvLaw V n ν)) (finEnvLaw V n ν) :=
    measurePreserving_update_pi (sliceLaw V ν) j
  have hmerge : ∀ ξ z, mergeAt (k + 1) (Function.update x j ξ) z =
      Function.update (mergeAt k x z) j ξ := fun ξ z ↦ by
    ext i v
    by_cases hij : i = j
    · subst hij; simp [mergeAt, j]
    · have hne : i.1 ≠ k := fun h ↦ hij (Fin.ext h)
      have hiff : i.1 < k + 1 ↔ i.1 < k := by omega
      simp [mergeAt, Function.update_of_ne hij, hiff]
  have hEk1 : ∀ ξ, condLogPart ν S w β (k + 1) (Function.update x j ξ) =
      ∫ z, g ξ z ∂(finEnvLaw V n ν) := fun ξ ↦ by dsimp [condLogPart, g]; simp_rw [hmerge]
  have hEk : condLogPart ν S w β k x = ∫ z, (∫ ξ', g ξ' z ∂(sliceLaw V ν)) ∂(finEnvLaw V n ν) := by
    have hgm : AEStronglyMeasurable (fun z ↦ finLogPart S w β (mergeAt k x z)) (finEnvLaw V n ν) :=
      ((measurable_finLogPart S w β).comp
        ((measurable_mergeAt k).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    have hmap_eq : condLogPart ν S w β k x =
        ∫ p : (V → ℝ) × (Fin n → V → ℝ), finLogPart S w β (mergeAt k x (Function.update p.2 j p.1))
          ∂((sliceLaw V ν).prod (finEnvLaw V n ν)) := by
      dsimp only [condLogPart]
      conv_lhs => rw [← hmp.map_eq]
      exact integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hgm)
    have hcongr : (fun p : (V → ℝ) × (Fin n → V → ℝ) ↦
        finLogPart S w β (mergeAt k x (Function.update p.2 j p.1))) = fun p ↦ g p.1 p.2 := by
      ext ⟨ξ, z⟩; refine congrArg (finLogPart S w β) ?_; ext i v
      by_cases hij : i = j
      · subst hij; simp [mergeAt, j]
      · simp [mergeAt, Function.update_of_ne hij]
    rw [hmap_eq, hcongr, integral_prod_symm _ h_int_xz]
  let h : (V → ℝ) → (Fin n → V → ℝ) → ℝ := fun ξ z ↦ g ξ z - ∫ ξ', g ξ' z ∂(sliceLaw V ν)
  have h_mean_int : Integrable (fun z ↦ ∫ ξ', g ξ' z ∂(sliceLaw V ν)) (finEnvLaw V n ν) :=
    h_int_xz.integral_prod_right
  have h_slice : ∀ z : Fin n → V → ℝ,
      ∫⁻ ξ, ENNReal.ofReal (Real.exp (t * h ξ z)) ∂(sliceLaw V ν) ≤
        ENNReal.ofReal (Real.exp (liuWatbledSubgaussianConstAt ν β δ * t ^ 2)) := fun z ↦ by
    obtain ⟨c, T, p, hp_nn, hp_sum, hdecomp⟩ :=
      finLogPart_update_eq_add_sliceLogSumExp S hw_nn hw_sum β j (mergeAt k x z)
    have hV_int := (integrable_and_abs_integral_sliceLogSumExp habs_int hνβ T hp_nn hp_sum).1
    have hh_eq : ∀ ξ, h ξ z =
        sliceLogSumExp T p β ξ - ∫ ξ', sliceLogSumExp T p β ξ' ∂(sliceLaw V ν) := fun ξ ↦ by
      dsimp [h, g]; rw [hdecomp ξ]
      have h_int_c : ∫ ξ', finLogPart S w β (Function.update (mergeAt k x z) j ξ') ∂(sliceLaw V ν) =
          c + ∫ ξ', sliceLogSumExp T p β ξ' ∂(sliceLaw V ν) := by
        simp_rw [hdecomp]
        rw [integral_add (integrable_const c) hV_int, integral_const, probReal_univ, one_smul]
      rw [h_int_c]; ring
    obtain ⟨hexp_int, hexp_le⟩ :=
      integral_exp_mul_sub_sliceLogSumExp_le_at habs_int hδ0 hδ1 hνβ hνneg T hp_nn hp_sum t ht
    simp_rw [hh_eq]
    rw [← ofReal_integral_eq_lintegral_ofReal hexp_int
      (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hexp_le
  have hmeas_g : Measurable (Function.uncurry g) :=
    (measurable_finLogPart S w β).comp (hmp.measurable.comp
      (measurable_fst.prodMk
        ((measurable_mergeAt k).comp (measurable_const.prodMk measurable_snd))))
  have hmeas_h : Measurable (fun p : (V → ℝ) × (Fin n → V → ℝ) ↦ h p.1 p.2) :=
    hmeas_g.sub ((hmeas_g.stronglyMeasurable.integral_prod_left.measurable).comp measurable_snd)
  have h_ae_le : ∀ᵐ ξ ∂(sliceLaw V ν),
      ENNReal.ofReal (Real.exp (t * (condLogPart ν S w β (k + 1) (Function.update x j ξ) -
        condLogPart ν S w β k x))) ≤
        ∫⁻ z, ENNReal.ofReal (Real.exp (t * h ξ z)) ∂(finEnvLaw V n ν) := by
    filter_upwards [h_int_xz.prod_right_ae] with ξ hξ_int
    rw [hEk1 ξ, hEk, ← integral_sub hξ_int h_mean_int]
    by_cases hint_exp : Integrable (fun z ↦ Real.exp (t * h ξ z)) (finEnvLaw V n ν)
    · rw [← ofReal_integral_eq_lintegral_ofReal hint_exp
        (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hconv : ConvexOn ℝ Set.univ (fun u : ℝ ↦ Real.exp (t * u)) :=
        ⟨convex_univ, fun a _ b _ p q hp hq hpq ↦ by
          simpa [smul_eq_mul, mul_add, mul_left_comm] using
            convexOn_exp.2 (Set.mem_univ (t * a)) (Set.mem_univ (t * b)) hp hq hpq⟩
      exact hconv.map_integral_le
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
        isClosed_univ (Eventually.of_forall fun _ ↦ Set.mem_univ _) (hξ_int.sub h_mean_int) hint_exp
    · suffices ∫⁻ z, ENNReal.ofReal (Real.exp (t * h ξ z)) ∂(finEnvLaw V n ν) = ⊤ by simp [this]
      by_contra hlt
      refine hint_exp ⟨Real.continuous_exp.comp_aestronglyMeasurable
        ((hξ_int.sub h_mean_int).aestronglyMeasurable.const_mul t), ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
      exact lt_top_iff_ne_top.mpr hlt
  calc ∫⁻ ξ, ENNReal.ofReal (Real.exp (t * (condLogPart ν S w β (k + 1) (Function.update x j ξ) -
          condLogPart ν S w β k x))) ∂(sliceLaw V ν)
      ≤ ∫⁻ ξ, ∫⁻ z, ENNReal.ofReal (Real.exp (t * h ξ z)) ∂(finEnvLaw V n ν) ∂(sliceLaw V ν) :=
        lintegral_mono_ae h_ae_le
    _ = ∫⁻ z, ∫⁻ ξ, ENNReal.ofReal (Real.exp (t * h ξ z)) ∂(sliceLaw V ν) ∂(finEnvLaw V n ν) :=
        lintegral_lintegral_swap (ENNReal.measurable_ofReal.comp
          (Real.measurable_exp.comp (measurable_const.mul hmeas_h))).aemeasurable
    _ ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (liuWatbledSubgaussianConstAt ν β δ * t ^ 2))
          ∂(finEnvLaw V n ν) := lintegral_mono h_slice
    _ = ENNReal.ofReal (Real.exp (liuWatbledSubgaussianConstAt ν β δ * t ^ 2)) := by
        rw [lintegral_const, measure_univ, mul_one]

private lemma integral_exp_mul_sub_condLogPart_le {V : Type*} {n : ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (habs_int : Integrable (fun r : ℝ ↦ |r|) ν)
    {β δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hνβ : Integrable (fun r : ℝ ↦ Real.exp (β * r)) ν)
    (hνneg : Integrable (fun r : ℝ ↦ Real.exp ((-δ * β) * r)) ν)
    (S : Finset (Fin n → V)) {w : (Fin n → V) → ℝ}
    (hw_nn : ∀ γ ∈ S, 0 ≤ w γ) (hw_sum : ∑ γ ∈ S, w γ = 1) (t : ℝ) (ht : |t| ≤ δ / 2) :
    ∀ k : ℕ, k ≤ n →
      Integrable (fun x : Fin n → V → ℝ ↦
        Real.exp (t * (condLogPart ν S w β k x - ∫ z, finLogPart S w β z ∂(finEnvLaw V n ν))))
        (finEnvLaw V n ν) ∧
      ∫ x, Real.exp (t * (condLogPart ν S w β k x -
        ∫ z, finLogPart S w β z ∂(finEnvLaw V n ν))) ∂(finEnvLaw V n ν) ≤
        Real.exp ((k : ℝ) * liuWatbledSubgaussianConstAt ν β δ * t ^ 2) := by
  let m₀ : ℝ := ∫ z, finLogPart S w β z ∂(finEnvLaw V n ν)
  let C : ℝ := liuWatbledSubgaussianConstAt ν β δ
  have hF_int := integrable_finLogPart habs_int S hw_nn hw_sum β
  have hmeas_E : ∀ k : ℕ, Measurable (condLogPart ν S w β k) := fun k ↦ by
    have hm : StronglyMeasurable (Function.uncurry fun x z ↦ finLogPart S w β (mergeAt k x z)) :=
      ((measurable_finLogPart S w β).comp (measurable_mergeAt k)).stronglyMeasurable
    exact hm.integral_prod_right.measurable
  intro k
  induction k with
  | zero =>
    intro _
    have hE0 : ∀ x, condLogPart ν S w β 0 x = m₀ := fun x ↦ by
      have hm0 : ∀ z, mergeAt 0 x z = z := fun z ↦ by ext i v; simp [mergeAt]
      dsimp [condLogPart, m₀]; simp_rw [hm0]
    change Integrable (fun x ↦ Real.exp (t * (condLogPart ν S w β 0 x - m₀))) (finEnvLaw V n ν) ∧
      ∫ x, Real.exp (t * (condLogPart ν S w β 0 x - m₀)) ∂(finEnvLaw V n ν) ≤
        Real.exp (((0 : ℕ) : ℝ) * C * t ^ 2)
    simp_rw [hE0, sub_self, mul_zero, Real.exp_zero, Nat.cast_zero, zero_mul, Real.exp_zero]
    exact ⟨integrable_const 1, by rw [integral_const, probReal_univ, one_smul]⟩
  | succ k ih =>
    intro hk_le
    have hk : k < n := Nat.lt_of_succ_le hk_le
    obtain ⟨hih_int, hih_le⟩ := ih (Nat.le_of_lt hk)
    let j : Fin n := ⟨k, hk⟩
    have hmp_upd : MeasurePreserving
        (fun p : (V → ℝ) × (Fin n → V → ℝ) ↦ Function.update p.2 j p.1)
        ((sliceLaw V ν).prod (finEnvLaw V n ν)) (finEnvLaw V n ν) :=
      measurePreserving_update_pi (sliceLaw V ν) j
    have h_triple : Integrable (fun q : (Fin n → V → ℝ) × ((V → ℝ) × (Fin n → V → ℝ)) ↦
        finLogPart S w β (Function.update (mergeAt k q.1 q.2.2) j q.2.1))
        ((finEnvLaw V n ν).prod ((sliceLaw V ν).prod (finEnvLaw V n ν))) := by
      have hmp := (measurePreserving_mergeAt (V := V) (n := n) ν k).comp
        ((MeasurePreserving.id (finEnvLaw V n ν)).prod hmp_upd)
      refine (hmp.integrable_comp_of_integrable hF_int).congr (Eventually.of_forall fun ⟨x, ξ, z⟩ ↦
        congrArg (finLogPart S w β) ?_)
      ext i v; by_cases hij : i = j
      · subst hij; simp [mergeAt, j]
      · simp [mergeAt, Function.update_of_ne hij]
    let Φ : (Fin n → V → ℝ) → ℝ := fun x ↦ Real.exp (t * (condLogPart ν S w β (k + 1) x - m₀))
    have hmeas_Φ : Measurable Φ :=
      Real.measurable_exp.comp (measurable_const.mul ((hmeas_E (k + 1)).sub measurable_const))
    have h_lin : ∫⁻ x, ENNReal.ofReal (Φ x) ∂(finEnvLaw V n ν) ≤
        ENNReal.ofReal (Real.exp (((k + 1 : ℕ) : ℝ) * C * t ^ 2)) := by
      have h1 : ∫⁻ x, ENNReal.ofReal (Φ x) ∂(finEnvLaw V n ν) =
          ∫⁻ p : (V → ℝ) × (Fin n → V → ℝ), ENNReal.ofReal (Φ (Function.update p.2 j p.1))
            ∂((sliceLaw V ν).prod (finEnvLaw V n ν)) := by
        simpa [Function.comp_apply] using
          (hmp_upd.lintegral_comp (ENNReal.measurable_ofReal.comp hmeas_Φ)).symm
      rw [h1, lintegral_prod_symm (fun p ↦ ENNReal.ofReal (Φ (Function.update p.2 j p.1)))
          ((ENNReal.measurable_ofReal.comp hmeas_Φ).comp hmp_upd.measurable).aemeasurable]
      have h_inner : ∀ᵐ x ∂(finEnvLaw V n ν),
          ∫⁻ ξ, ENNReal.ofReal (Φ (Function.update x j ξ)) ∂(sliceLaw V ν) ≤
            ENNReal.ofReal (Real.exp (t * (condLogPart ν S w β k x - m₀))) *
              ENNReal.ofReal (Real.exp (C * t ^ 2)) := by
        filter_upwards [h_triple.prod_right_ae] with x hx_xz
        have hsplit : ∀ ξ, ENNReal.ofReal (Φ (Function.update x j ξ)) =
            ENNReal.ofReal (Real.exp (t * (condLogPart ν S w β k x - m₀))) *
            ENNReal.ofReal (Real.exp (t * (condLogPart ν S w β (k + 1) (Function.update x j ξ) -
              condLogPart ν S w β k x))) := fun ξ ↦ by
          dsimp [Φ]; rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]; congr 2; ring
        simp_rw [hsplit]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact lintegral_exp_mul_condLogPart_diff_le habs_int hδ0 hδ1 hνβ hνneg S hw_nn hw_sum
          t ht hk x hx_xz
      calc ∫⁻ x, ∫⁻ ξ, ENNReal.ofReal (Φ (Function.update x j ξ)) ∂(sliceLaw V ν)
            ∂(finEnvLaw V n ν)
          ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (t * (condLogPart ν S w β k x - m₀))) *
              ENNReal.ofReal (Real.exp (C * t ^ 2)) ∂(finEnvLaw V n ν) := lintegral_mono_ae h_inner
        _ = (∫⁻ x, ENNReal.ofReal (Real.exp (t * (condLogPart ν S w β k x - m₀)))
              ∂(finEnvLaw V n ν)) * ENNReal.ofReal (Real.exp (C * t ^ 2)) :=
            lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (∫ x, Real.exp (t * (condLogPart ν S w β k x - m₀)) ∂(finEnvLaw V n ν)) *
              ENNReal.ofReal (Real.exp (C * t ^ 2)) := by
            rw [ofReal_integral_eq_lintegral_ofReal hih_int
              (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
        _ ≤ ENNReal.ofReal (Real.exp ((k : ℝ) * C * t ^ 2)) *
              ENNReal.ofReal (Real.exp (C * t ^ 2)) := by gcongr
        _ = ENNReal.ofReal (Real.exp (((k + 1 : ℕ) : ℝ) * C * t ^ 2)) := by
            rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]; congr 2; push_cast; ring
    have hfin : Integrable Φ (finEnvLaw V n ν) := ⟨hmeas_Φ.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
      exact h_lin.trans_lt ENNReal.ofReal_lt_top⟩
    refine ⟨hfin, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hfin
      (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)] at h_lin
    exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).mp h_lin

end FiniteProductInduction

/-! ### Main Liu–Watbled exponential moment and concentration theorems -/

section MainTheorems

private lemma measurePreserving_restrictTimeFin {V : Type*} (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (n : ℕ) :
    MeasurePreserving (fun (ω : ℕ → V → ℝ) (i : Fin n) ↦ ω (i.1 + 1))
      (fullEnvLaw V ν) (finEnvLaw V n ν) := by
  refine ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i.1 + 1), ?_⟩
  have hinj : Function.Injective (fun i : Fin n ↦ i.1 + 1) := fun _ _ h ↦ Fin.ext (Nat.succ.inj h)
  rw [Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ sliceLaw V ν) hinj,
    Measure.infinitePi_eq_pi]

private lemma liuWatbledSubgaussianConstAt_half_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {β : ℝ} (hνneg : Integrable (fun r : ℝ ↦ Real.exp ((-β) * r)) ν) :
    liuWatbledSubgaussianConstAt ν β (1 / 2) ≤ liuWatbledSubgaussianConst ν β := by
  rw [liuWatbledSubgaussianConstAt_def, liuWatbledSubgaussianConst_def]
  have h8 : (8 : ℝ) / (1 / 2 : ℝ) ^ 2 = 32 := by norm_num
  have hB : (1 / 2 : ℝ) * liuWatbledMeanBound ν β = liuWatbledMeanBound ν β / 2 := by ring
  rw [h8, hB]
  have hdom : Integrable (fun r : ℝ ↦ 1 + Real.exp ((-β) * r)) ν :=
    (integrable_const (1 : ℝ)).add hνneg
  have hpt : ∀ r : ℝ, Real.exp ((-(1 / 2 : ℝ) * β) * r) ≤ 1 + Real.exp ((-β) * r) := fun r ↦ by
    have hpow : Real.exp ((-(1 / 2 : ℝ) * β) * r) = (Real.exp ((-β) * r)) ^ (1 / 2 : ℝ) := by
      rw [← Real.exp_mul]; congr 1; ring
    rw [hpow]
    exact rpow_le_one_add (Real.exp_nonneg _) (by norm_num) (by norm_num)
  have hhalf_int : Integrable (fun r : ℝ ↦ Real.exp ((-(1 / 2 : ℝ) * β) * r)) ν :=
    hdom.mono' (by fun_prop) (Eventually.of_forall fun r ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]; exact hpt r)
  have hint : ∫ r, Real.exp ((-(1 / 2 : ℝ) * β) * r) ∂ν ≤ 1 + ∫ r, Real.exp ((-β) * r) ∂ν := by
    have h1 := integral_mono hhalf_int hdom hpt
    rwa [integral_add (integrable_const (1 : ℝ)) hνneg, integral_const, probReal_univ,
      one_smul] at h1
  have hfac : 0 ≤ 32 * Real.exp (liuWatbledMeanBound ν β / 2) := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) hfac

/-- Integrability of `finitePathLogPartition S w β` under `Integrable (fun r ↦ |r|) ν`. -/
theorem integrable_finitePathLogPartition_of_abs {V : Type*} {n : ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (habs_int : Integrable (fun r : ℝ ↦ |r|) ν)
    (S : Finset (Fin n → V)) {w : (Fin n → V) → ℝ}
    (hw_nn : ∀ γ ∈ S, 0 ≤ w γ) (hw_sum : ∑ γ ∈ S, w γ = 1) (β : ℝ) :
    Integrable (finitePathLogPartition S w β)
      (Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : V ↦ ν))) :=
  (measurePreserving_restrictTimeFin (V := V) ν n).integrable_comp_of_integrable
    (integrable_finLogPart habs_int S hw_nn hw_sum β)

/-- Integrability of `finitePathLogPartition S w β` under the i.i.d. space-time product measure. -/
theorem integrable_finitePathLogPartition {V : Type*} {n : ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : ∀ α : ℝ, Integrable (fun r : ℝ ↦ Real.exp (α * r)) ν)
    (S : Finset (Fin n → V)) {w : (Fin n → V) → ℝ}
    (hw_nn : ∀ γ ∈ S, 0 ≤ w γ) (hw_sum : ∑ γ ∈ S, w γ = 1) (β : ℝ) :
    Integrable (finitePathLogPartition S w β)
      (Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : V ↦ ν))) :=
  integrable_finitePathLogPartition_of_abs
    (integrable_abs_of_two_sided_exp zero_lt_one (hν 1) (hν (-1))) S hw_nn hw_sum β

/-- **One-sided Liu–Watbled exponential moment bound**: for any `0 < δ ≤ 1` such that `ν` has
finite `|·|`-moment and finite exponential moments at `β` and `-δ * β`, and any `|t| ≤ δ / 2`,
`𝔼[exp (t * (F - 𝔼[F]))] ≤ exp (n * liuWatbledSubgaussianConstAt ν β δ * t ^ 2)`. -/
theorem integral_exp_mul_sub_finitePathLogPartition_le_at {V : Type*} {n : ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (habs_int : Integrable (fun r : ℝ ↦ |r|) ν)
    {β δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hνβ : Integrable (fun r : ℝ ↦ Real.exp (β * r)) ν)
    (hνneg : Integrable (fun r : ℝ ↦ Real.exp ((-δ * β) * r)) ν)
    (S : Finset (Fin n → V)) {w : (Fin n → V) → ℝ}
    (hw_nn : ∀ γ ∈ S, 0 ≤ w γ) (hw_sum : ∑ γ ∈ S, w γ = 1) (t : ℝ) (ht : |t| ≤ δ / 2) :
    Integrable (fun ω : ℕ → V → ℝ ↦
      Real.exp (t * (finitePathLogPartition S w β ω -
        ∫ ω', finitePathLogPartition S w β ω'
          ∂(Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : V ↦ ν))))))
      (Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : V ↦ ν))) ∧
    ∫ ω, Real.exp (t * (finitePathLogPartition S w β ω -
      ∫ ω', finitePathLogPartition S w β ω'
        ∂(Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : V ↦ ν)))))
      ∂(Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : V ↦ ν))) ≤
      Real.exp ((n : ℝ) * liuWatbledSubgaussianConstAt ν β δ * t ^ 2) := by
  have hmp := measurePreserving_restrictTimeFin (V := V) ν n
  have hmean : ∫ ω', finitePathLogPartition S w β ω' ∂(fullEnvLaw V ν) =
      ∫ z, finLogPart S w β z ∂(finEnvLaw V n ν) := by
    have hm : AEStronglyMeasurable (finLogPart S w β) (finEnvLaw V n ν) :=
      (measurable_finLogPart S w β).aestronglyMeasurable
    have heq := integral_map (μ := fullEnvLaw V ν) hmp.measurable.aemeasurable
      (hmp.map_eq.symm ▸ hm)
    rw [hmp.map_eq] at heq; exact heq.symm
  obtain ⟨hint_n, hle_n⟩ :=
    integral_exp_mul_sub_condLogPart_le habs_int hδ0 hδ1 hνβ hνneg S hw_nn hw_sum t ht n le_rfl
  have hEn : ∀ x : Fin n → V → ℝ, condLogPart ν S w β n x = finLogPart S w β x := fun x ↦ by
    have hmn : ∀ z, mergeAt n x z = x := fun z ↦ by ext i v; simp [mergeAt, i.2]
    dsimp [condLogPart]; simp_rw [hmn]; rw [integral_const, probReal_univ, one_smul]
  simp_rw [hEn] at hint_n hle_n
  change Integrable (fun ω ↦ Real.exp (t * (finitePathLogPartition S w β ω -
    ∫ ω', finitePathLogPartition S w β ω' ∂(fullEnvLaw V ν)))) (fullEnvLaw V ν) ∧
    ∫ ω, Real.exp (t * (finitePathLogPartition S w β ω -
      ∫ ω', finitePathLogPartition S w β ω' ∂(fullEnvLaw V ν))) ∂(fullEnvLaw V ν) ≤ _
  rw [hmean]
  refine ⟨hmp.integrable_comp_of_integrable hint_n, ?_⟩
  have heq := integral_map (μ := fullEnvLaw V ν) hmp.measurable.aemeasurable
    (hmp.map_eq.symm ▸ hint_n.1)
  rw [hmp.map_eq] at heq; exact heq.symm.trans_le hle_n

/-- **Liu–Watbled exponential moment bound**: for any finite-support path measure `(S, w)` on
`Fin n → V` and any `|t| ≤ 1 / 4`,
`𝔼[exp (t * (F - 𝔼[F]))] ≤ exp (n * liuWatbledSubgaussianConst ν β * t ^ 2)`. -/
theorem integral_exp_mul_sub_finitePathLogPartition_le {V : Type*} {n : ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : ∀ α : ℝ, Integrable (fun r : ℝ ↦ Real.exp (α * r)) ν)
    (S : Finset (Fin n → V)) {w : (Fin n → V) → ℝ}
    (hw_nn : ∀ γ ∈ S, 0 ≤ w γ) (hw_sum : ∑ γ ∈ S, w γ = 1) (β t : ℝ) (ht : |t| ≤ 1 / 4) :
    Integrable (fun ω : ℕ → V → ℝ ↦
      Real.exp (t * (finitePathLogPartition S w β ω -
        ∫ ω', finitePathLogPartition S w β ω'
          ∂(Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : V ↦ ν))))))
      (Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : V ↦ ν))) ∧
    ∫ ω, Real.exp (t * (finitePathLogPartition S w β ω -
      ∫ ω', finitePathLogPartition S w β ω'
        ∂(Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : V ↦ ν)))))
      ∂(Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : V ↦ ν))) ≤
      Real.exp ((n : ℝ) * liuWatbledSubgaussianConst ν β * t ^ 2) := by
  obtain ⟨hint, hle⟩ := integral_exp_mul_sub_finitePathLogPartition_le_at
    (integrable_abs_of_two_sided_exp zero_lt_one (hν 1) (hν (-1)))
    (δ := 1 / 2) (by norm_num) (by norm_num) (hν β) (hν (-(1 / 2) * β))
    S hw_nn hw_sum t (by linarith)
  refine ⟨hint, hle.trans (Real.exp_le_exp.mpr ?_)⟩
  have hC := liuWatbledSubgaussianConstAt_half_le (ν := ν) (β := β) (hν (-β))
  have hnn : 0 ≤ (n : ℝ) * t ^ 2 := by positivity
  nlinarith

/-- **One-sided Liu–Watbled exponential concentration inequality**: for any `0 < δ ≤ 1` with
`Integrable (fun r ↦ |r|) ν`, `Integrable (fun r ↦ exp (β * r)) ν`, and
`Integrable (fun r ↦ exp ((-δ * β) * r)) ν`, every `n ≥ 1`, every finite-support path measure
`(S, w)` on `Fin n → V`, and every `ε > 0`,
`ℙ(|F - 𝔼[F]| ≥ n * ε) ≤ 2 * exp (- n * liuWatbledConstantAt ν β δ * min (ε ^ 2) ε)`. -/
theorem measureReal_abs_sub_finitePathLogPartition_ge_le_at {V : Type*} {n : ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (habs_int : Integrable (fun r : ℝ ↦ |r|) ν)
    {β δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hνβ : Integrable (fun r : ℝ ↦ Real.exp (β * r)) ν)
    (hνneg : Integrable (fun r : ℝ ↦ Real.exp ((-δ * β) * r)) ν)
    (hn : 1 ≤ n) (S : Finset (Fin n → V)) {w : (Fin n → V) → ℝ}
    (hw_nn : ∀ γ ∈ S, 0 ≤ w γ) (hw_sum : ∑ γ ∈ S, w γ = 1) {ε : ℝ} (hε : 0 < ε) :
    (Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : V ↦ ν))).real
      {ω | (n : ℝ) * ε ≤ |finitePathLogPartition S w β ω -
        ∫ ω', finitePathLogPartition S w β ω'
          ∂(Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : V ↦ ν)))|} ≤
      2 * Real.exp (-(n : ℝ) * liuWatbledConstantAt ν β δ * min (ε ^ 2) ε) := by
  let m : ℝ := ∫ ω', finitePathLogPartition S w β ω' ∂(fullEnvLaw V ν)
  let C : ℝ := liuWatbledSubgaussianConstAt ν β δ
  let c : ℝ := liuWatbledConstantAt ν β δ
  have hC_pos : 0 < C := liuWatbledSubgaussianConstAt_pos ν β hδ0
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  let t : ℝ := min (δ / 2) (ε / (2 * C))
  have ht_pos : 0 < t := lt_min (by positivity) (div_pos hε (by positivity))
  have ht_abs : |t| ≤ δ / 2 := by rw [abs_of_pos ht_pos]; exact min_le_left _ _
  have hrate : c * min (ε ^ 2) ε ≤ t * ε - C * t ^ 2 := by
    by_cases hcase : ε / (2 * C) ≤ δ / 2
    · have hquad : t * ε - C * t ^ 2 = ε ^ 2 / (4 * C) := by
        rw [show t = ε / (2 * C) from min_eq_right hcase]; field_simp [hC_pos.ne']; ring
      rw [hquad]
      calc c * min (ε ^ 2) ε ≤ (1 / (4 * C)) * ε ^ 2 :=
            mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min (sq_nonneg ε) hε.le)
              (by positivity)
        _ = ε ^ 2 / (4 * C) := by ring
    · push Not at hcase
      have hC_lt : δ * C < ε := by
        have h1 := (lt_div_iff₀ (show 0 < 2 * C by positivity)).mp hcase
        linarith
      calc c * min (ε ^ 2) ε ≤ (δ / 4) * ε :=
            mul_le_mul (min_le_right _ _) (min_le_right _ _) (le_min (sq_nonneg ε) hε.le)
              (by positivity)
        _ ≤ t * ε - C * t ^ 2 := by
            rw [show t = δ / 2 from min_eq_left hcase.le]
            nlinarith
  have hone_side : ∀ s : ℝ, |s| ≤ δ / 2 → s ^ 2 = t ^ 2 →
      (fullEnvLaw V ν).real {ω | (n : ℝ) * (t * ε) ≤ s * (finitePathLogPartition S w β ω - m)} ≤
        Real.exp (-(n : ℝ) * c * min (ε ^ 2) ε) := fun s hs hs_sq ↦ by
    obtain ⟨hint_s, hle_s⟩ :=
      integral_exp_mul_sub_finitePathLogPartition_le_at habs_int hδ0 hδ1 hνβ hνneg S hw_nn hw_sum
        s hs
    have hmono : Real.exp ((n : ℝ) * (t * ε)) *
        (fullEnvLaw V ν).real {ω | (n : ℝ) * (t * ε) ≤ s * (finitePathLogPartition S w β ω - m)} ≤
        Real.exp ((n : ℝ) * C * s ^ 2) :=
      (mul_le_mul_of_nonneg_left
        (measureReal_mono (fun _ hω ↦ Real.exp_le_exp.mpr hω) (measure_ne_top _ _))
        (Real.exp_nonneg _)).trans
        ((mul_meas_ge_le_integral_of_nonneg (μ := fullEnvLaw V ν)
          (Eventually.of_forall fun _ ↦ Real.exp_nonneg _) hint_s _).trans hle_s)
    have hdiv : (fullEnvLaw V ν).real
        {ω | (n : ℝ) * (t * ε) ≤ s * (finitePathLogPartition S w β ω - m)} ≤
        Real.exp ((n : ℝ) * C * s ^ 2 - (n : ℝ) * (t * ε)) := by
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]; exact hmono
    refine hdiv.trans (Real.exp_le_exp.mpr ?_)
    rw [hs_sq]; linarith [mul_le_mul_of_nonneg_left hrate hn_pos.le]
  have hunion : {ω | (n : ℝ) * ε ≤ |finitePathLogPartition S w β ω - m|} ⊆
      {ω | (n : ℝ) * (t * ε) ≤ t * (finitePathLogPartition S w β ω - m)} ∪
      {ω | (n : ℝ) * (t * ε) ≤ (-t) * (finitePathLogPartition S w β ω - m)} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_abs.mp hω with h1 | h2
    · exact Or.inl (by linarith [mul_le_mul_of_nonneg_left h1 ht_pos.le])
    · exact Or.inr (by linarith [mul_le_mul_of_nonneg_left h2 ht_pos.le])
  calc (fullEnvLaw V ν).real {ω | (n : ℝ) * ε ≤ |finitePathLogPartition S w β ω - m|}
      ≤ (fullEnvLaw V ν).real ({ω | (n : ℝ) * (t * ε) ≤ t * (finitePathLogPartition S w β ω - m)} ∪
          {ω | (n : ℝ) * (t * ε) ≤ (-t) * (finitePathLogPartition S w β ω - m)}) :=
        measureReal_mono hunion (measure_ne_top _ _)
    _ ≤ (fullEnvLaw V ν).real {ω | (n : ℝ) * (t * ε) ≤ t * (finitePathLogPartition S w β ω - m)} +
        (fullEnvLaw V ν).real
          {ω | (n : ℝ) * (t * ε) ≤ (-t) * (finitePathLogPartition S w β ω - m)} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-(n : ℝ) * c * min (ε ^ 2) ε) + Real.exp (-(n : ℝ) * c * min (ε ^ 2) ε) :=
        add_le_add (hone_side t ht_abs rfl) (hone_side (-t) (by rwa [abs_neg]) (neg_sq t))
    _ = 2 * Real.exp (-(n : ℝ) * c * min (ε ^ 2) ε) := by ring

/-- **Liu–Watbled exponential concentration inequality** (explicit constant form):
for every `n ≥ 1`, every finite-support path measure `(S, w)` on `Fin n → V`, and every `ε > 0`,
`ℙ(|F - 𝔼[F]| ≥ n * ε) ≤ 2 * exp (- n * liuWatbledConstant ν β * min (ε ^ 2) ε)`. -/
theorem measureReal_abs_sub_finitePathLogPartition_ge_le {V : Type*} {n : ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : ∀ α : ℝ, Integrable (fun r : ℝ ↦ Real.exp (α * r)) ν)
    (hn : 1 ≤ n) (S : Finset (Fin n → V)) {w : (Fin n → V) → ℝ}
    (hw_nn : ∀ γ ∈ S, 0 ≤ w γ) (hw_sum : ∑ γ ∈ S, w γ = 1) (β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : V ↦ ν))).real
      {ω | (n : ℝ) * ε ≤ |finitePathLogPartition S w β ω -
        ∫ ω', finitePathLogPartition S w β ω'
          ∂(Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : V ↦ ν)))|} ≤
      2 * Real.exp (-(n : ℝ) * liuWatbledConstant ν β * min (ε ^ 2) ε) := by
  have h1 := measureReal_abs_sub_finitePathLogPartition_ge_le_at
    (integrable_abs_of_two_sided_exp zero_lt_one (hν 1) (hν (-1)))
    (δ := 1 / 2) (by norm_num) (by norm_num) (hν β) (hν (-(1 / 2) * β))
    hn S hw_nn hw_sum hε
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  have hC := liuWatbledSubgaussianConstAt_half_le (ν := ν) (β := β) (hν (-β))
  have hc_le : liuWatbledConstant ν β ≤ liuWatbledConstantAt ν β (1 / 2) := by
    rw [liuWatbledConstant_def, liuWatbledConstantAt_def]
    refine min_le_min ?_ (by norm_num)
    have hpos := liuWatbledSubgaussianConstAt_pos ν β (by norm_num : (0 : ℝ) < 1 / 2)
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hnn : 0 ≤ (n : ℝ) * min (ε ^ 2) ε :=
    mul_nonneg (Nat.cast_nonneg n) (le_min (sq_nonneg ε) hε.le)
  nlinarith

/-- **One-sided Liu–Watbled exponential concentration inequality** (existential uniform-constant
form): whenever `ν` has finite exponential moments on `[-a, ∞)` for some `a > 0`, for every `β ≥ 0`
there exists `c > 0` depending only on `ν` and `β` such that for every `V`, `n ≥ 1`, finite-support
path measure `(S, w)` on `Fin n → V`, and `ε > 0`,
`ℙ(|F - 𝔼[F]| ≥ n * ε) ≤ 2 * exp (- n * c * min (ε ^ 2) ε)`. -/
theorem exists_liuWatbled_concentration_of_right {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {a : ℝ} (ha : 0 < a) (hν : ∀ α : ℝ, -a ≤ α → Integrable (fun r : ℝ ↦ Real.exp (α * r)) ν)
    {β : ℝ} (hβ : 0 ≤ β) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type*} (n : ℕ), 1 ≤ n →
        ∀ (S : Finset (Fin n → V)) (w : (Fin n → V) → ℝ),
          (∀ γ ∈ S, 0 ≤ w γ) → ∑ γ ∈ S, w γ = 1 → ∀ ε : ℝ, 0 < ε →
          (Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : V ↦ ν))).real
            {ω | (n : ℝ) * ε ≤ |finitePathLogPartition S w β ω -
              ∫ ω', finitePathLogPartition S w β ω'
                ∂(Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : V ↦ ν)))|} ≤
            2 * Real.exp (-(n : ℝ) * c * min (ε ^ 2) ε) := by
  let δ : ℝ := min 1 (a / (β + 1))
  have hδ0 : 0 < δ := lt_min zero_lt_one (div_pos ha (by linarith))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have habs_int : Integrable (fun r : ℝ ↦ |r|) ν :=
    integrable_abs_of_two_sided_exp ha (hν a (by linarith)) (hν (-a) le_rfl)
  have hνβ : Integrable (fun r : ℝ ↦ Real.exp (β * r)) ν := hν β (by linarith)
  have hneg_ge : -a ≤ -δ * β := by
    have hδ_le : δ ≤ a / (β + 1) := min_le_right _ _
    have hmul : δ * (β + 1) ≤ a := (le_div_iff₀ (show 0 < β + 1 by linarith)).mp hδ_le
    nlinarith
  have hνneg : Integrable (fun r : ℝ ↦ Real.exp ((-δ * β) * r)) ν := hν (-δ * β) hneg_ge
  exact ⟨liuWatbledConstantAt ν β δ, liuWatbledConstantAt_pos ν β hδ0,
    fun _ hn S _ hw_nn hw_sum _ hε ↦
      measureReal_abs_sub_finitePathLogPartition_ge_le_at habs_int hδ0 hδ1 hνβ hνneg
        hn S hw_nn hw_sum hε⟩

/-- **Liu–Watbled exponential concentration inequality** (existential uniform-constant form):
there exists `c > 0` depending **only** on `ν` and `β` such that for every type `V`, every
horizon `n ≥ 1`, every finite-support path measure `(S, w)` on `Fin n → V`, and every `ε > 0`,
`ℙ(|F - 𝔼[F]| ≥ n * ε) ≤ 2 * exp (- n * c * min (ε ^ 2) ε)`. -/
theorem exists_liuWatbled_concentration {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ α : ℝ, Integrable (fun r : ℝ ↦ Real.exp (α * r)) ν) (β : ℝ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type*} (n : ℕ), 1 ≤ n →
        ∀ (S : Finset (Fin n → V)) (w : (Fin n → V) → ℝ),
          (∀ γ ∈ S, 0 ≤ w γ) → ∑ γ ∈ S, w γ = 1 → ∀ ε : ℝ, 0 < ε →
          (Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : V ↦ ν))).real
            {ω | (n : ℝ) * ε ≤ |finitePathLogPartition S w β ω -
              ∫ ω', finitePathLogPartition S w β ω'
                ∂(Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : V ↦ ν)))|} ≤
            2 * Real.exp (-(n : ℝ) * c * min (ε ^ 2) ε) :=
  ⟨liuWatbledConstant ν β, liuWatbledConstant_pos ν β, fun _ hn S _ hw_nn hw_sum _ hε ↦
    measureReal_abs_sub_finitePathLogPartition_ge_le hν hn S hw_nn hw_sum β hε⟩

/-- Non-vacuity witness: the symmetric two-point Rademacher law `(1/2) δ_1 + (1/2) δ_{-1}` is a
nontrivial probability measure with all exponential moments and strictly positive Liu–Watbled
constant. -/
private theorem exists_nontrivial_liuWatbled_witness :
    ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν),
      (∀ α : ℝ, Integrable (fun r : ℝ ↦ Real.exp (α * r)) ν) ∧
      (ν {(1 : ℝ)} ≠ 0 ∧ ν {(-1 : ℝ)} ≠ 0) ∧
      0 < liuWatbledConstant ν 1 := by
  let ν : Measure ℝ := ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) +
    ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ))
  have hprob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.add_halves 1⟩
  refine ⟨ν, hprob, fun α ↦ Integrable.add_measure
      ((integrable_dirac (a := (1 : ℝ)) (by simp)).smul_measure (by norm_num))
      ((integrable_dirac (a := (-1 : ℝ)) (by simp)).smul_measure (by norm_num)),
    ⟨?_, ?_⟩, liuWatbledConstant_pos ν 1⟩
  · simp [ν, Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ))]
  · simp [ν, Measure.dirac_apply' _ (measurableSet_singleton (-1 : ℝ))]

end MainTheorems

end PaperLib.ProbabilityTheory
