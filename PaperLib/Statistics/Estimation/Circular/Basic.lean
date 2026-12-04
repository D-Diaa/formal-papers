module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity

/-!
# Circular Statistics: Modular Arithmetic, Metrics, and Distributional Functionals

This module develops foundational arithmetic, metric geometry, and distributional functionals for
angular observations parameterized on `[0, 2π)`:

1. **Circular domain and modular operations**: the fundamental domain
   `PaperLib.Statistics.circleDomain` (`Set.Ico 0 (2 * Real.pi)`), principal modular wrapping
   `PaperLib.Statistics.circleWrap` onto `[0, 2π)`, modular addition
   `PaperLib.Statistics.circleAdd` (`⊕`) and subtraction `PaperLib.Statistics.circleSub` (`⊖`),
   and the signed shortest angular discrepancy `PaperLib.Statistics.signedAngularDist` wrapped
   into `[-π, π)`.
2. **Circular embedding and metrics**: the unit-circle embedding
   `PaperLib.Statistics.circleEmbed` into `EuclideanSpace ℝ (Fin 2)`, the chordal metric
   `PaperLib.Statistics.circularChordalDist` with its half-angle identity
   `2 * |sin ((θ₁ - θ₂) / 2)|`, and the geodesic arc-length metric
   `PaperLib.Statistics.circularGeodesicDist`
   (`π - |π - (θ₁ ⊖ θ₂)| = |signedAngularDist θ₁ θ₂|`), together with pseudometric axioms, point
   separation on `[0, 2π)`, and rotational invariance.
3. **Distributional functionals and rotational equivariance**: trigonometric moments
   `PaperLib.Statistics.circTrigMoment`, wrapped circular mean direction
   `PaperLib.Statistics.circWrappedMeanDir`, generalized Fréchet median objective
   `PaperLib.Statistics.circMedianObj` and minimizer set `PaperLib.Statistics.circMedianSet`,
   circular dispersion `PaperLib.Statistics.circDispersion`, truncated Fourier circular density
   `PaperLib.Statistics.truncCircDensity`, modal and antimodal sets
   `PaperLib.Statistics.circModeSet` and `PaperLib.Statistics.circAntimodeSet`, circular CDF
   `PaperLib.Statistics.circCDF`, and circular quantile check loss
   `PaperLib.Statistics.circCheckLoss` and quantile set `PaperLib.Statistics.circQuantileSet`,
   together with rotational equivariance and invariance under the pushforward
   `μ.map (fun θ ↦ circleAdd θ α)`.

## Main declarations

- `PaperLib.Statistics.circleDomain`, `PaperLib.Statistics.measurableSet_circleDomain`,
  `PaperLib.Statistics.mem_circleDomain_iff`: `[0, 2π)` circular parameter domain.
- `PaperLib.Statistics.circleWrap`, `PaperLib.Statistics.circleAdd`,
  `PaperLib.Statistics.circleSub`, `PaperLib.Statistics.signedAngularDist`: modular arithmetic and
  signed shortest angular distance.
- `PaperLib.Statistics.circleEmbed`, `PaperLib.Statistics.circularChordalDist`,
  `PaperLib.Statistics.circularGeodesicDist`: unit-circle embedding, chordal distance, and
  geodesic arc-length distance.
- `PaperLib.Statistics.circularChordalDist_eq_two_mul_abs_sin_half`,
  `PaperLib.Statistics.circularGeodesicDist_eq_abs_signedAngularDist`,
  `PaperLib.Statistics.circularChordalDist_eq_zero_iff`,
  `PaperLib.Statistics.circularGeodesicDist_eq_zero_iff`: trigonometric, signed-angle, and
  point-separation characterizations for circular metrics.
- `PaperLib.Statistics.circTrigMoment`, `PaperLib.Statistics.circMeanDir`,
  `PaperLib.Statistics.circWrappedMeanDir`, `PaperLib.Statistics.circMedianObj`,
  `PaperLib.Statistics.circMedianSet`, `PaperLib.Statistics.circDispersion`,
  `PaperLib.Statistics.truncCircDensity`, `PaperLib.Statistics.circModeSet`,
  `PaperLib.Statistics.circAntimodeSet`, `PaperLib.Statistics.circCDF`,
  `PaperLib.Statistics.circCheckLoss`, `PaperLib.Statistics.circQuantileSet`: population circular
  distributional functionals.
- `PaperLib.Statistics.circTrigMoment_map_circleAdd`,
  `PaperLib.Statistics.circWrappedMeanDir_map_circleAdd`,
  `PaperLib.Statistics.circMedianObj_map_circleAdd`,
  `PaperLib.Statistics.circleAdd_mem_circMedianSet_map_iff`,
  `PaperLib.Statistics.circDispersion_map_circleAdd`,
  `PaperLib.Statistics.truncCircDensity_map_circleAdd`,
  `PaperLib.Statistics.circleAdd_mem_circModeSet_map_iff`,
  `PaperLib.Statistics.circleAdd_mem_circAntimodeSet_map_iff`,
  `PaperLib.Statistics.circleAdd_mem_circQuantileSet_map_iff`: rotational equivariance and
  invariance theorems under angular rotation.

## References

- K. V. Mardia and P. E. Jupp, *Directional Statistics*, Wiley Series in Probability and
  Statistics, 1999. doi:10.1002/9780470316979
- S. R. Jammalamadaka and A. SenGupta, *Topics in Circular Statistics*, Series on Multivariate
  Analysis, World Scientific, 2001. doi:10.1142/4031
- N. I. Fisher, *Statistical Analysis of Circular Data*, Cambridge University Press, 1993.
  doi:10.1017/cbo9780511564345
-/

public section

noncomputable section

open MeasureTheory Set

namespace PaperLib.Statistics

/-! ### Circular Domain and Modular Arithmetic -/

/-- Fundamental angular parameter domain `[0, 2π)`. -/
def circleDomain : Set ℝ := Set.Ico 0 (2 * Real.pi)

/-- Measurability of `PaperLib.Statistics.circleDomain`. -/
@[measurability]
theorem measurableSet_circleDomain : MeasurableSet circleDomain :=
  measurableSet_Ico

/-- Membership characterization of `PaperLib.Statistics.circleDomain`. -/
theorem mem_circleDomain_iff (θ : ℝ) : θ ∈ circleDomain ↔ 0 ≤ θ ∧ θ < 2 * Real.pi :=
  Set.mem_Ico

/-- `0` lies in `PaperLib.Statistics.circleDomain`. -/
theorem zero_mem_circleDomain : (0 : ℝ) ∈ circleDomain :=
  ⟨le_rfl, Real.two_pi_pos⟩

/-- Principal modular wrapping of a real angle onto `[0, 2π)`. -/
def circleWrap (θ : ℝ) : ℝ := toIcoMod Real.two_pi_pos 0 θ

/-- Unfolding lemma for `PaperLib.Statistics.circleWrap`. -/
theorem circleWrap_def (θ : ℝ) : circleWrap θ = toIcoMod Real.two_pi_pos 0 θ := by rfl

/-- Wrapped angles always lie in `PaperLib.Statistics.circleDomain`. -/
@[simp]
theorem circleWrap_mem_circleDomain (θ : ℝ) : circleWrap θ ∈ circleDomain := by
  simpa [circleWrap_def, circleDomain] using toIcoMod_mem_Ico Real.two_pi_pos 0 θ

/-- `circleWrap θ = θ` if and only if `θ` already lies in `[0, 2π)`. -/
theorem circleWrap_eq_self_iff (θ : ℝ) : circleWrap θ = θ ↔ θ ∈ circleDomain := by
  simpa [circleWrap_def, circleDomain] using
    (toIcoMod_eq_self Real.two_pi_pos (a := (0 : ℝ)) (b := θ))

/-- Wrapping an angle already in `PaperLib.Statistics.circleDomain` leaves it unchanged. -/
theorem circleWrap_of_mem {θ : ℝ} (hθ : θ ∈ circleDomain) : circleWrap θ = θ :=
  (circleWrap_eq_self_iff θ).mpr hθ

/-- Wrapping `0` yields `0`. -/
@[simp]
theorem circleWrap_zero : circleWrap 0 = 0 :=
  circleWrap_of_mem zero_mem_circleDomain

/-- Wrapping `2π` yields `0`. -/
@[simp]
theorem circleWrap_two_pi : circleWrap (2 * Real.pi) = 0 := by
  rw [circleWrap_def]
  simpa using toIcoMod_add_right Real.two_pi_pos (0 : ℝ) 0

/-- Modular wrapping is idempotent. -/
@[simp]
theorem circleWrap_circleWrap (θ : ℝ) : circleWrap (circleWrap θ) = circleWrap θ :=
  toIcoMod_toIcoMod Real.two_pi_pos 0 0 θ

/-- Adding an integer multiple of `2π` is invariant under `PaperLib.Statistics.circleWrap`. -/
@[simp]
theorem circleWrap_add_int_mul_two_pi (θ : ℝ) (k : ℤ) :
    circleWrap (θ + k * (2 * Real.pi)) = circleWrap θ :=
  toIcoMod_add_intCast_mul Real.two_pi_pos 0 θ k

/-- Subtracting an integer multiple of `2π` is invariant under `PaperLib.Statistics.circleWrap`. -/
@[simp]
theorem circleWrap_sub_int_mul_two_pi (θ : ℝ) (k : ℤ) :
    circleWrap (θ - k * (2 * Real.pi)) = circleWrap θ :=
  toIcoMod_sub_intCast_mul Real.two_pi_pos 0 θ k

private theorem circleWrap_add_left (a b : ℝ) :
    circleWrap (circleWrap a + b) = circleWrap (a + b) := by
  have ha : a = circleWrap a + (toIcoDiv Real.two_pi_pos 0 a : ℤ) * (2 * Real.pi) :=
    (toIcoMod_add_toIcoDiv_mul Real.two_pi_pos 0 a).symm
  conv_rhs =>
    rw [ha, add_assoc, add_comm ((toIcoDiv Real.two_pi_pos 0 a : ℤ) * (2 * Real.pi)) b,
      ← add_assoc, circleWrap_add_int_mul_two_pi]

private theorem circleWrap_add_right (a b : ℝ) :
    circleWrap (a + circleWrap b) = circleWrap (a + b) := by
  rw [add_comm a (circleWrap b), add_comm a b, circleWrap_add_left]

private theorem circleWrap_sub_left (a b : ℝ) :
    circleWrap (circleWrap a - b) = circleWrap (a - b) := by
  simpa only [sub_eq_add_neg] using circleWrap_add_left a (-b)

private theorem circleWrap_sub_right (a b : ℝ) :
    circleWrap (a - circleWrap b) = circleWrap (a - b) := by
  have hb : b = circleWrap b + (toIcoDiv Real.two_pi_pos 0 b : ℤ) * (2 * Real.pi) :=
    (toIcoMod_add_toIcoDiv_mul Real.two_pi_pos 0 b).symm
  conv_rhs => rw [hb, ← sub_sub, circleWrap_sub_int_mul_two_pi]

/-- `Real.sin` is invariant under `PaperLib.Statistics.circleWrap`. -/
@[simp]
theorem sin_circleWrap (θ : ℝ) : Real.sin (circleWrap θ) = Real.sin θ := by
  have h : θ = circleWrap θ + (toIcoDiv Real.two_pi_pos 0 θ : ℤ) * (2 * Real.pi) :=
    (toIcoMod_add_toIcoDiv_mul Real.two_pi_pos 0 θ).symm
  conv_rhs => rw [h, Real.sin_add_int_mul_two_pi]

/-- `Real.cos` is invariant under `PaperLib.Statistics.circleWrap`. -/
@[simp]
theorem cos_circleWrap (θ : ℝ) : Real.cos (circleWrap θ) = Real.cos θ := by
  have h : θ = circleWrap θ + (toIcoDiv Real.two_pi_pos 0 θ : ℤ) * (2 * Real.pi) :=
    (toIcoMod_add_toIcoDiv_mul Real.two_pi_pos 0 θ).symm
  conv_rhs => rw [h, Real.cos_add_int_mul_two_pi]

/-- Integer-frequency complex exponentials are invariant under `PaperLib.Statistics.circleWrap`. -/
theorem cexp_int_mul_circleWrap (k : ℤ) (θ : ℝ) :
    Complex.exp (Complex.I * k * circleWrap θ) = Complex.exp (Complex.I * k * θ) := by
  have h : θ = circleWrap θ + (toIcoDiv Real.two_pi_pos 0 θ : ℤ) * (2 * Real.pi) :=
    (toIcoMod_add_toIcoDiv_mul Real.two_pi_pos 0 θ).symm
  conv_rhs => rw [h]
  push_cast
  rw [mul_add, Complex.exp_add]
  have hper : Complex.exp (Complex.I * k * ((toIcoDiv Real.two_pi_pos 0 θ : ℤ) *
      (2 * Real.pi))) = 1 := by
    have hmul : Complex.I * (k : ℂ) * ((toIcoDiv Real.two_pi_pos 0 θ : ℤ) * (2 * Real.pi)) =
        ((k * toIcoDiv Real.two_pi_pos 0 θ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
  rw [hper, mul_one]

/-- Measurability of `PaperLib.Statistics.circleWrap`. -/
@[fun_prop]
theorem measurable_circleWrap : Measurable circleWrap := by
  have h : circleWrap = fun θ ↦ Int.fract (θ / (2 * Real.pi)) * (2 * Real.pi) := by
    ext θ
    exact toIcoMod_eq_fract_mul Real.two_pi_pos θ
  rw [h]
  fun_prop

/-- Circular addition `a ⊕ b = (a + b) mod 2π` on `[0, 2π)`. -/
def circleAdd (a b : ℝ) : ℝ := circleWrap (a + b)

/-- Circular subtraction `a ⊖ b = (a - b) mod 2π` on `[0, 2π)`. -/
def circleSub (a b : ℝ) : ℝ := circleWrap (a - b)

/-- Unfolding lemma for `PaperLib.Statistics.circleAdd`. -/
theorem circleAdd_def (a b : ℝ) : circleAdd a b = circleWrap (a + b) := by rfl

/-- Unfolding lemma for `PaperLib.Statistics.circleSub`. -/
theorem circleSub_def (a b : ℝ) : circleSub a b = circleWrap (a - b) := by rfl

/-- Sums under `PaperLib.Statistics.circleAdd` lie in `PaperLib.Statistics.circleDomain`. -/
@[simp]
theorem circleAdd_mem (a b : ℝ) : circleAdd a b ∈ circleDomain :=
  circleWrap_mem_circleDomain _

/-- Differences under `PaperLib.Statistics.circleSub` lie in `PaperLib.Statistics.circleDomain`. -/
@[simp]
theorem circleSub_mem (a b : ℝ) : circleSub a b ∈ circleDomain :=
  circleWrap_mem_circleDomain _

/-- Commutativity of `PaperLib.Statistics.circleAdd`. -/
theorem circleAdd_comm (a b : ℝ) : circleAdd a b = circleAdd b a := by
  rw [circleAdd_def, circleAdd_def, add_comm]

/-- Associativity of `PaperLib.Statistics.circleAdd`. -/
theorem circleAdd_assoc (a b c : ℝ) :
    circleAdd (circleAdd a b) c = circleAdd a (circleAdd b c) := by
  rw [circleAdd_def, circleAdd_def, circleAdd_def, circleAdd_def,
    circleWrap_add_left, circleWrap_add_right, add_assoc]

/-- Adding `b` after subtracting `b` recovers `circleWrap a`. -/
@[simp]
theorem circleAdd_circleSub_cancel (a b : ℝ) : circleAdd (circleSub a b) b = circleWrap a := by
  rw [circleAdd_def, circleSub_def, circleWrap_add_left, sub_add_cancel]

/-- Subtracting `b` after adding `b` recovers `circleWrap a`. -/
@[simp]
theorem circleSub_circleAdd_cancel (a b : ℝ) : circleSub (circleAdd a b) b = circleWrap a := by
  rw [circleSub_def, circleAdd_def, circleWrap_sub_left, add_sub_cancel_right]

/-- Adding `b` after subtracting `b` recovers `a` when `a ∈ circleDomain`. -/
theorem circleAdd_circleSub_cancel_of_mem {a : ℝ} (ha : a ∈ circleDomain) (b : ℝ) :
    circleAdd (circleSub a b) b = a := by
  rw [circleAdd_circleSub_cancel, circleWrap_of_mem ha]

/-- Subtracting `b` after adding `b` recovers `a` when `a ∈ circleDomain`. -/
theorem circleSub_circleAdd_cancel_of_mem {a : ℝ} (ha : a ∈ circleDomain) (b : ℝ) :
    circleSub (circleAdd a b) b = a := by
  rw [circleSub_circleAdd_cancel, circleWrap_of_mem ha]

/-- Common angular shifts cancel under circular subtraction: `(a ⊕ c) ⊖ (b ⊕ c) = a ⊖ b`. -/
@[simp]
theorem circleAdd_sub_circleAdd (a b c : ℝ) :
    circleSub (circleAdd a c) (circleAdd b c) = circleSub a b := by
  rw [circleSub_def, circleAdd_def, circleAdd_def, circleWrap_sub_left, circleWrap_sub_right,
    add_sub_add_right_eq_sub, circleSub_def]

/-- Subtracting an angle from itself modulo `2π` yields `0`. -/
@[simp]
theorem circleSub_self (a : ℝ) : circleSub a a = 0 := by
  rw [circleSub_def, sub_self, circleWrap_zero]

/-- Joint measurability of `PaperLib.Statistics.circleAdd`. -/
@[fun_prop]
theorem measurable_circleAdd : Measurable (fun p : ℝ × ℝ ↦ circleAdd p.1 p.2) := by
  simp only [circleAdd_def]
  fun_prop

/-- Compositional measurability of `PaperLib.Statistics.circleAdd`. -/
@[fun_prop]
theorem Measurable.circleAdd {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ circleAdd (f x) (g x)) :=
  measurable_circleAdd.comp (hf.prodMk hg)

/-- Joint measurability of `PaperLib.Statistics.circleSub`. -/
@[fun_prop]
theorem measurable_circleSub : Measurable (fun p : ℝ × ℝ ↦ circleSub p.1 p.2) := by
  simp only [circleSub_def]
  fun_prop

/-- Compositional measurability of `PaperLib.Statistics.circleSub`. -/
@[fun_prop]
theorem Measurable.circleSub {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ circleSub (f x) (g x)) :=
  measurable_circleSub.comp (hf.prodMk hg)

/-- Signed shortest angular discrepancy from `θ₂` to `θ₁`, wrapped into `[-π, π)`. -/
def signedAngularDist (θ₁ θ₂ : ℝ) : ℝ :=
  toIcoMod Real.two_pi_pos (-Real.pi) (θ₁ - θ₂)

/-- Unfolding lemma for `PaperLib.Statistics.signedAngularDist`. -/
theorem signedAngularDist_def (θ₁ θ₂ : ℝ) :
    signedAngularDist θ₁ θ₂ = toIcoMod Real.two_pi_pos (-Real.pi) (θ₁ - θ₂) := by rfl

/-- `signedAngularDist θ₁ θ₂` always lies in `Set.Ico (-Real.pi) Real.pi`. -/
theorem signedAngularDist_mem_Ico (θ₁ θ₂ : ℝ) :
    signedAngularDist θ₁ θ₂ ∈ Set.Ico (-Real.pi) Real.pi := by
  have h := toIcoMod_mem_Ico Real.two_pi_pos (-Real.pi) (θ₁ - θ₂)
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
  exact h

/-- The absolute value of `signedAngularDist θ₁ θ₂` is at most `π`. -/
theorem abs_signedAngularDist_le_pi (θ₁ θ₂ : ℝ) : |signedAngularDist θ₁ θ₂| ≤ Real.pi := by
  rcases signedAngularDist_mem_Ico θ₁ θ₂ with ⟨h1, h2⟩
  exact abs_le.mpr ⟨h1, h2.le⟩

/-- The signed angular distance from an angle to itself is `0`. -/
@[simp]
theorem signedAngularDist_self (θ : ℝ) : signedAngularDist θ θ = 0 := by
  rw [signedAngularDist_def, sub_self, toIcoMod_eq_self Real.two_pi_pos]
  exact ⟨(neg_lt_zero.mpr Real.pi_pos).le, by linarith [Real.pi_pos]⟩

/-- On `[0, 2π)`, `signedAngularDist θ₁ θ₂ = 0` if and only if `θ₁ = θ₂`. -/
theorem signedAngularDist_eq_zero_iff {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ circleDomain) (h₂ : θ₂ ∈ circleDomain) :
    signedAngularDist θ₁ θ₂ = 0 ↔ θ₁ = θ₂ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ signedAngularDist_self θ₁⟩
  rw [mem_circleDomain_iff] at h₁ h₂
  set k : ℤ := toIcoDiv Real.two_pi_pos (-Real.pi) (θ₁ - θ₂)
  have hdiv : θ₁ - θ₂ = signedAngularDist θ₁ θ₂ + (k : ℝ) * (2 * Real.pi) :=
    (toIcoMod_add_toIcoDiv_mul Real.two_pi_pos (-Real.pi) (θ₁ - θ₂)).symm
  rw [h0, zero_add] at hdiv
  have hpi := Real.pi_pos
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith [h₁.1, h₂.2]
  have hk_lt : (k : ℝ) < (1 : ℝ) := by nlinarith [h₁.2, h₂.1]
  have hk_gt' : (-1 : ℤ) < k := by exact_mod_cast hk_gt
  have hk_lt' : k < (1 : ℤ) := by exact_mod_cast hk_lt
  have hk0 : k = 0 := by omega
  rw [hk0, Int.cast_zero, zero_mul] at hdiv
  linarith

/-- `signedAngularDist` is invariant under common circular shifts `θ ↦ circleAdd θ α`. -/
@[simp]
theorem signedAngularDist_add_right (θ₁ θ₂ α : ℝ) :
    signedAngularDist (circleAdd θ₁ α) (circleAdd θ₂ α) = signedAngularDist θ₁ θ₂ := by
  rw [signedAngularDist_def, signedAngularDist_def, circleAdd_def, circleAdd_def,
    circleWrap_def, circleWrap_def]
  have h1 : toIcoMod Real.two_pi_pos 0 (θ₁ + α) =
      (θ₁ + α) - (toIcoDiv Real.two_pi_pos 0 (θ₁ + α) : ℤ) * (2 * Real.pi) :=
    eq_sub_of_add_eq (toIcoMod_add_toIcoDiv_mul Real.two_pi_pos 0 (θ₁ + α))
  have h2 : toIcoMod Real.two_pi_pos 0 (θ₂ + α) =
      (θ₂ + α) - (toIcoDiv Real.two_pi_pos 0 (θ₂ + α) : ℤ) * (2 * Real.pi) :=
    eq_sub_of_add_eq (toIcoMod_add_toIcoDiv_mul Real.two_pi_pos 0 (θ₂ + α))
  have hdiff : toIcoMod Real.two_pi_pos 0 (θ₁ + α) - toIcoMod Real.two_pi_pos 0 (θ₂ + α) =
      (θ₁ - θ₂) - ((toIcoDiv Real.two_pi_pos 0 (θ₁ + α) -
        toIcoDiv Real.two_pi_pos 0 (θ₂ + α) : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [h1, h2]
    push_cast
    ring
  rw [hdiff, toIcoMod_sub_intCast_mul]

/-- Joint measurability of `PaperLib.Statistics.signedAngularDist`. -/
@[fun_prop]
theorem measurable_signedAngularDist :
    Measurable (fun p : ℝ × ℝ ↦ signedAngularDist p.1 p.2) := by
  have h : (fun p : ℝ × ℝ ↦ signedAngularDist p.1 p.2) =
      fun p : ℝ × ℝ ↦ -Real.pi + circleWrap (p.1 - p.2 + Real.pi) := by
    ext p
    rw [signedAngularDist_def, circleWrap_def]
    have hdiv : p.1 - p.2 + Real.pi =
        toIcoMod Real.two_pi_pos 0 (p.1 - p.2 + Real.pi) +
          (toIcoDiv Real.two_pi_pos 0 (p.1 - p.2 + Real.pi) : ℤ) * (2 * Real.pi) :=
      (toIcoMod_add_toIcoDiv_mul Real.two_pi_pos 0 (p.1 - p.2 + Real.pi)).symm
    have hrew : p.1 - p.2 =
        (-Real.pi + toIcoMod Real.two_pi_pos 0 (p.1 - p.2 + Real.pi)) +
          (toIcoDiv Real.two_pi_pos 0 (p.1 - p.2 + Real.pi) : ℤ) * (2 * Real.pi) := by
      linarith
    have hmem := toIcoMod_mem_Ico Real.two_pi_pos 0 (p.1 - p.2 + Real.pi)
    conv_lhs => rw [hrew, toIcoMod_add_intCast_mul]
    exact (toIcoMod_eq_self Real.two_pi_pos).mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  rw [h]
  fun_prop

/-- Compositional measurability of `PaperLib.Statistics.signedAngularDist`. -/
@[fun_prop]
theorem Measurable.signedAngularDist {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ signedAngularDist (f x) (g x)) :=
  measurable_signedAngularDist.comp (hf.prodMk hg)

/-! ### Unit-Circle Embedding, Chordal Distance, and Geodesic Distance -/

/-- Canonical embedding `θ ↦ (cos θ, sin θ)` of real angles into `EuclideanSpace ℝ (Fin 2)`. -/
def circleEmbed (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.cos θ, Real.sin θ]

/-- Unfolding lemma for `PaperLib.Statistics.circleEmbed`. -/
theorem circleEmbed_def (θ : ℝ) :
    circleEmbed θ = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.cos θ, Real.sin θ] := by rfl

/-- `circleEmbed` is invariant under modular wrapping. -/
@[simp]
theorem circleEmbed_circleWrap (θ : ℝ) : circleEmbed (circleWrap θ) = circleEmbed θ := by
  simp [circleEmbed_def]

/-- Continuity of `PaperLib.Statistics.circleEmbed`. -/
theorem continuous_circleEmbed : Continuous circleEmbed := by
  refine (PiLp.homeomorph 2 (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp ?_
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · simpa using Real.continuous_cos
  · simpa using Real.continuous_sin

/-- Measurability of `PaperLib.Statistics.circleEmbed`. -/
@[fun_prop]
theorem measurable_circleEmbed : Measurable circleEmbed :=
  continuous_circleEmbed.measurable

/-- Every embedded point lies on the unit circle in `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_circleEmbed (θ : ℝ) : ‖circleEmbed θ‖ = 1 := by
  rw [PiLp.norm_eq_of_L2]
  simp [circleEmbed_def, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

/-- Euclidean chordal distance `‖(cos θ₁, sin θ₁) - (cos θ₂, sin θ₂)‖₂` on the unit circle. -/
def circularChordalDist (θ₁ θ₂ : ℝ) : ℝ := dist (circleEmbed θ₁) (circleEmbed θ₂)

/-- Unfolding lemma for `PaperLib.Statistics.circularChordalDist`. -/
theorem circularChordalDist_def (θ₁ θ₂ : ℝ) :
    circularChordalDist θ₁ θ₂ = dist (circleEmbed θ₁) (circleEmbed θ₂) := by rfl

/-- Closed-form half-angle identity `circularChordalDist θ₁ θ₂ = 2 * |sin ((θ₁ - θ₂) / 2)|`. -/
theorem circularChordalDist_eq_two_mul_abs_sin_half (θ₁ θ₂ : ℝ) :
    circularChordalDist θ₁ θ₂ = 2 * |Real.sin ((θ₁ - θ₂) / 2)| := by
  rw [circularChordalDist_def, PiLp.dist_eq_of_L2]
  simp only [circleEmbed_def, Fin.sum_univ_two, Fin.isValue, WithLp.equiv_symm_apply,
    PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.dist_eq, sq_abs]
  have h1 : (Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2 =
      2 - 2 * Real.cos (θ₁ - θ₂) := by
    rw [Real.cos_sub]
    have hcs1 := Real.cos_sq_add_sin_sq θ₁
    have hcs2 := Real.cos_sq_add_sin_sq θ₂
    linarith [sq (Real.cos θ₁ - Real.cos θ₂), sq (Real.sin θ₁ - Real.sin θ₂)]
  have h2 : Real.cos (θ₁ - θ₂) = 1 - 2 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
    have hmul : θ₁ - θ₂ = 2 * ((θ₁ - θ₂) / 2) := by ring
    conv_lhs => rw [hmul, Real.cos_two_mul]
    linarith [Real.cos_sq_add_sin_sq ((θ₁ - θ₂) / 2)]
  rw [h1, h2]
  have hsq : 2 - 2 * (1 - 2 * Real.sin ((θ₁ - θ₂) / 2) ^ 2) =
      (2 * |Real.sin ((θ₁ - θ₂) / 2)|) ^ 2 := by
    rw [mul_pow, sq_abs]
    ring
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- Nonnegativity of `PaperLib.Statistics.circularChordalDist`. -/
theorem circularChordalDist_nonneg (θ₁ θ₂ : ℝ) : 0 ≤ circularChordalDist θ₁ θ₂ :=
  dist_nonneg

/-- Reflexivity of `PaperLib.Statistics.circularChordalDist`. -/
@[simp]
theorem circularChordalDist_self (θ : ℝ) : circularChordalDist θ θ = 0 :=
  dist_self _

/-- On `[0, 2π)`, `circularChordalDist θ₁ θ₂ = 0` if and only if `θ₁ = θ₂`. -/
theorem circularChordalDist_eq_zero_iff {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ circleDomain) (h₂ : θ₂ ∈ circleDomain) :
    circularChordalDist θ₁ θ₂ = 0 ↔ θ₁ = θ₂ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ circularChordalDist_self θ₁⟩
  rw [circularChordalDist_eq_two_mul_abs_sin_half, mul_eq_zero, abs_eq_zero] at h0
  have hsin : Real.sin ((θ₁ - θ₂) / 2) = 0 := h0.resolve_left (by norm_num)
  rcases Real.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩
  rw [mem_circleDomain_iff] at h₁ h₂
  have hpi := Real.pi_pos
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith [h₁.1, h₂.2, hk]
  have hk_lt : (k : ℝ) < (1 : ℝ) := by nlinarith [h₁.2, h₂.1, hk]
  have hk_gt' : (-1 : ℤ) < k := by exact_mod_cast hk_gt
  have hk_lt' : k < (1 : ℤ) := by exact_mod_cast hk_lt
  have hk0 : k = 0 := by omega
  rw [hk0] at hk
  linarith

/-- Symmetry of `PaperLib.Statistics.circularChordalDist`. -/
theorem circularChordalDist_comm (θ₁ θ₂ : ℝ) :
    circularChordalDist θ₁ θ₂ = circularChordalDist θ₂ θ₁ :=
  dist_comm _ _

/-- Triangle inequality for `PaperLib.Statistics.circularChordalDist`. -/
theorem circularChordalDist_triangle (θ₁ θ₂ θ₃ : ℝ) :
    circularChordalDist θ₁ θ₃ ≤ circularChordalDist θ₁ θ₂ + circularChordalDist θ₂ θ₃ :=
  dist_triangle _ _ _

/-- Chordal distance on the unit circle is bounded above by `2`. -/
theorem circularChordalDist_le_two (θ₁ θ₂ : ℝ) : circularChordalDist θ₁ θ₂ ≤ 2 := by
  rw [circularChordalDist_eq_two_mul_abs_sin_half]
  linarith [Real.abs_sin_le_one ((θ₁ - θ₂) / 2)]

/-- `circularChordalDist` is invariant under common circular shifts `θ ↦ circleAdd θ α`. -/
@[simp]
theorem circularChordalDist_circleAdd_right (θ₁ θ₂ α : ℝ) :
    circularChordalDist (circleAdd θ₁ α) (circleAdd θ₂ α) = circularChordalDist θ₁ θ₂ := by
  rw [circularChordalDist_eq_two_mul_abs_sin_half, circularChordalDist_eq_two_mul_abs_sin_half]
  have h1 : circleAdd θ₁ α =
      (θ₁ + α) - (toIcoDiv Real.two_pi_pos 0 (θ₁ + α) : ℤ) * (2 * Real.pi) :=
    eq_sub_of_add_eq (toIcoMod_add_toIcoDiv_mul Real.two_pi_pos 0 (θ₁ + α))
  have h2 : circleAdd θ₂ α =
      (θ₂ + α) - (toIcoDiv Real.two_pi_pos 0 (θ₂ + α) : ℤ) * (2 * Real.pi) :=
    eq_sub_of_add_eq (toIcoMod_add_toIcoDiv_mul Real.two_pi_pos 0 (θ₂ + α))
  have hhalf : (circleAdd θ₁ α - circleAdd θ₂ α) / 2 =
      (θ₁ - θ₂) / 2 + ((toIcoDiv Real.two_pi_pos 0 (θ₂ + α) -
        toIcoDiv Real.two_pi_pos 0 (θ₁ + α) : ℤ) : ℝ) * Real.pi := by
    rw [h1, h2]
    push_cast
    ring
  rw [hhalf, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

/-- Joint measurability of `PaperLib.Statistics.circularChordalDist`. -/
theorem measurable_circularChordalDist :
    Measurable (fun p : ℝ × ℝ ↦ circularChordalDist p.1 p.2) := by
  have h : (fun p : ℝ × ℝ ↦ circularChordalDist p.1 p.2) =
      fun p : ℝ × ℝ ↦ 2 * |Real.sin ((p.1 - p.2) / 2)| := by
    ext p
    exact circularChordalDist_eq_two_mul_abs_sin_half p.1 p.2
  rw [h]
  exact measurable_const.mul
    (continuous_abs.measurable.comp (Real.measurable_sin.comp
      ((measurable_fst.sub measurable_snd).div_const 2)))

/-- Compositional measurability of `PaperLib.Statistics.circularChordalDist`. -/
theorem Measurable.circularChordalDist {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ circularChordalDist (f x) (g x)) := by
  simp_rw [circularChordalDist_eq_two_mul_abs_sin_half]
  exact measurable_const.mul
    (continuous_abs.measurable.comp (Real.measurable_sin.comp ((hf.sub hg).div_const 2)))

/-- Geodesic arc-length distance `π - |π - (θ₁ ⊖ θ₂)|` on the unit circle. -/
def circularGeodesicDist (θ₁ θ₂ : ℝ) : ℝ :=
  Real.pi - |Real.pi - circleSub θ₁ θ₂|

/-- Unfolding lemma for `PaperLib.Statistics.circularGeodesicDist`. -/
theorem circularGeodesicDist_def (θ₁ θ₂ : ℝ) :
    circularGeodesicDist θ₁ θ₂ = Real.pi - |Real.pi - circleSub θ₁ θ₂| := by rfl

/-- Geodesic arc-length distance equals `|signedAngularDist θ₁ θ₂|`. -/
theorem circularGeodesicDist_eq_abs_signedAngularDist (θ₁ θ₂ : ℝ) :
    circularGeodesicDist θ₁ θ₂ = |signedAngularDist θ₁ θ₂| := by
  rw [circularGeodesicDist_def, signedAngularDist_def]
  set u := circleSub θ₁ θ₂
  have hu : u ∈ circleDomain := circleSub_mem θ₁ θ₂
  rw [mem_circleDomain_iff] at hu
  have hsub : θ₁ - θ₂ = u + (toIcoDiv Real.two_pi_pos 0 (θ₁ - θ₂) : ℤ) * (2 * Real.pi) :=
    (toIcoMod_add_toIcoDiv_mul Real.two_pi_pos 0 (θ₁ - θ₂)).symm
  have hmod : toIcoMod Real.two_pi_pos (-Real.pi) (θ₁ - θ₂) =
      toIcoMod Real.two_pi_pos (-Real.pi) u := by
    conv_lhs => rw [hsub, toIcoMod_add_intCast_mul]
  rw [hmod]
  by_cases hlt : u < Real.pi
  · have huIco : u ∈ Set.Ico (-Real.pi) (-Real.pi + 2 * Real.pi) :=
      ⟨(lt_of_lt_of_le (neg_lt_zero.mpr Real.pi_pos) hu.1).le, by linarith⟩
    rw [(toIcoMod_eq_self Real.two_pi_pos).mpr huIco, abs_of_nonneg hu.1,
      abs_of_pos (sub_pos.mpr hlt)]
    ring
  · push Not at hlt
    have hu' : u - 2 * Real.pi ∈ Set.Ico (-Real.pi) (-Real.pi + 2 * Real.pi) :=
      ⟨by linarith, by linarith⟩
    have hmod' : toIcoMod Real.two_pi_pos (-Real.pi) u = u - 2 * Real.pi := by
      have h1 : u = (u - 2 * Real.pi) + (1 : ℤ) * (2 * Real.pi) := by
        push_cast
        ring
      conv_lhs => rw [h1, toIcoMod_add_intCast_mul]
      exact (toIcoMod_eq_self Real.two_pi_pos).mpr hu'
    rw [hmod', abs_of_neg (sub_neg.mpr hu.2), abs_of_nonpos (sub_nonpos.mpr hlt)]
    ring

/-- Nonnegativity of `PaperLib.Statistics.circularGeodesicDist`. -/
theorem circularGeodesicDist_nonneg (θ₁ θ₂ : ℝ) : 0 ≤ circularGeodesicDist θ₁ θ₂ := by
  rw [circularGeodesicDist_eq_abs_signedAngularDist]
  exact abs_nonneg _

/-- Reflexivity of `PaperLib.Statistics.circularGeodesicDist`. -/
@[simp]
theorem circularGeodesicDist_self (θ : ℝ) : circularGeodesicDist θ θ = 0 := by
  rw [circularGeodesicDist_eq_abs_signedAngularDist, signedAngularDist_self, abs_zero]

/-- On `[0, 2π)`, `circularGeodesicDist θ₁ θ₂ = 0` if and only if `θ₁ = θ₂`. -/
theorem circularGeodesicDist_eq_zero_iff {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ circleDomain) (h₂ : θ₂ ∈ circleDomain) :
    circularGeodesicDist θ₁ θ₂ = 0 ↔ θ₁ = θ₂ := by
  rw [circularGeodesicDist_eq_abs_signedAngularDist, abs_eq_zero,
    signedAngularDist_eq_zero_iff h₁ h₂]

/-- Symmetry of `PaperLib.Statistics.circularGeodesicDist`. -/
theorem circularGeodesicDist_comm (θ₁ θ₂ : ℝ) :
    circularGeodesicDist θ₁ θ₂ = circularGeodesicDist θ₂ θ₁ := by
  rw [circularGeodesicDist_def, circularGeodesicDist_def]
  set u := circleSub θ₁ θ₂
  have hu : u ∈ circleDomain := circleSub_mem θ₁ θ₂
  rw [mem_circleDomain_iff] at hu
  have hsub : θ₁ - θ₂ = u + (toIcoDiv Real.two_pi_pos 0 (θ₁ - θ₂) : ℤ) * (2 * Real.pi) :=
    (toIcoMod_add_toIcoDiv_mul Real.two_pi_pos 0 (θ₁ - θ₂)).symm
  have hneg : circleSub θ₂ θ₁ = circleWrap (-u) := by
    rw [circleSub_def]
    have h2 : θ₂ - θ₁ = -u - (toIcoDiv Real.two_pi_pos 0 (θ₁ - θ₂) : ℤ) * (2 * Real.pi) := by
      linarith
    rw [h2, circleWrap_sub_int_mul_two_pi]
  rw [hneg]
  rcases eq_or_lt_of_le hu.1 with hu0 | hupos
  · simp [← hu0]
  · have hwrap : circleWrap (-u) = 2 * Real.pi - u := by
      have h1 : -u = (2 * Real.pi - u) - (1 : ℤ) * (2 * Real.pi) := by
        push_cast
        ring
      rw [h1, circleWrap_sub_int_mul_two_pi, circleWrap_of_mem]
      exact ⟨by linarith, by linarith⟩
    rw [hwrap]
    have habs : Real.pi - (2 * Real.pi - u) = -(Real.pi - u) := by ring
    rw [habs, abs_neg]

/-- Triangle inequality for `PaperLib.Statistics.circularGeodesicDist`. -/
theorem circularGeodesicDist_triangle (θ₁ θ₂ θ₃ : ℝ) :
    circularGeodesicDist θ₁ θ₃ ≤ circularGeodesicDist θ₁ θ₂ + circularGeodesicDist θ₂ θ₃ := by
  rw [circularGeodesicDist_eq_abs_signedAngularDist, circularGeodesicDist_eq_abs_signedAngularDist,
    circularGeodesicDist_eq_abs_signedAngularDist]
  set d12 := signedAngularDist θ₁ θ₂
  set d23 := signedAngularDist θ₂ θ₃
  have hd12 := signedAngularDist_mem_Ico θ₁ θ₂
  have hd23 := signedAngularDist_mem_Ico θ₂ θ₃
  have h1 : θ₁ - θ₂ = d12 + (toIcoDiv Real.two_pi_pos (-Real.pi) (θ₁ - θ₂) : ℤ) * (2 * Real.pi) :=
    (toIcoMod_add_toIcoDiv_mul Real.two_pi_pos (-Real.pi) (θ₁ - θ₂)).symm
  have h2 : θ₂ - θ₃ = d23 + (toIcoDiv Real.two_pi_pos (-Real.pi) (θ₂ - θ₃) : ℤ) * (2 * Real.pi) :=
    (toIcoMod_add_toIcoDiv_mul Real.two_pi_pos (-Real.pi) (θ₂ - θ₃)).symm
  have h13 : θ₁ - θ₃ = (d12 + d23) + ((toIcoDiv Real.two_pi_pos (-Real.pi) (θ₁ - θ₂) +
      toIcoDiv Real.two_pi_pos (-Real.pi) (θ₂ - θ₃) : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    linarith
  have hd13 : signedAngularDist θ₁ θ₃ = toIcoMod Real.two_pi_pos (-Real.pi) (d12 + d23) := by
    rw [signedAngularDist_def, h13, toIcoMod_add_intCast_mul]
  rw [hd13]
  by_cases hge : Real.pi ≤ d12 + d23
  · have hmem : d12 + d23 - 2 * Real.pi ∈ Set.Ico (-Real.pi) (-Real.pi + 2 * Real.pi) :=
      ⟨by linarith [hd12.2, hd23.2], by linarith [hd12.2, hd23.2]⟩
    have hmod : toIcoMod Real.two_pi_pos (-Real.pi) (d12 + d23) = d12 + d23 - 2 * Real.pi := by
      have ha : d12 + d23 = (d12 + d23 - 2 * Real.pi) + (1 : ℤ) * (2 * Real.pi) := by
        push_cast
        ring
      conv_lhs => rw [ha, toIcoMod_add_intCast_mul]
      exact (toIcoMod_eq_self Real.two_pi_pos).mpr hmem
    rw [hmod, abs_of_neg (by linarith [hd12.2, hd23.2])]
    have hle : -(d12 + d23 - 2 * Real.pi) ≤ |d12 + d23| := by
      rw [abs_of_pos (lt_of_lt_of_le Real.pi_pos hge)]
      linarith
    exact hle.trans (abs_add_le d12 d23)
  · push Not at hge
    by_cases hlt : d12 + d23 < -Real.pi
    · have hmem : d12 + d23 + 2 * Real.pi ∈ Set.Ico (-Real.pi) (-Real.pi + 2 * Real.pi) :=
        ⟨by linarith [hd12.1, hd23.1], by linarith⟩
      have hmod : toIcoMod Real.two_pi_pos (-Real.pi) (d12 + d23) =
          d12 + d23 + 2 * Real.pi := by
        have ha : d12 + d23 = (d12 + d23 + 2 * Real.pi) - (1 : ℤ) * (2 * Real.pi) := by
          push_cast
          ring
        conv_lhs => rw [ha, toIcoMod_sub_intCast_mul]
        exact (toIcoMod_eq_self Real.two_pi_pos).mpr hmem
      rw [hmod, abs_of_nonneg (by linarith [hd12.1, hd23.1])]
      have hle' : d12 + d23 + 2 * Real.pi ≤ |d12 + d23| := by
        rw [abs_of_neg (hlt.trans (neg_lt_zero.mpr Real.pi_pos))]
        linarith
      exact hle'.trans (abs_add_le d12 d23)
    · push Not at hlt
      have hmem : d12 + d23 ∈ Set.Ico (-Real.pi) (-Real.pi + 2 * Real.pi) :=
        ⟨hlt, by linarith⟩
      rw [(toIcoMod_eq_self Real.two_pi_pos).mpr hmem]
      exact abs_add_le d12 d23

/-- Geodesic arc-length distance on the unit circle is bounded above by `π`. -/
theorem circularGeodesicDist_le_pi (θ₁ θ₂ : ℝ) : circularGeodesicDist θ₁ θ₂ ≤ Real.pi := by
  rw [circularGeodesicDist_eq_abs_signedAngularDist]
  exact abs_signedAngularDist_le_pi θ₁ θ₂

/-- `circularGeodesicDist` is invariant under common circular shifts `θ ↦ circleAdd θ α`. -/
@[simp]
theorem circularGeodesicDist_circleAdd_right (θ₁ θ₂ α : ℝ) :
    circularGeodesicDist (circleAdd θ₁ α) (circleAdd θ₂ α) = circularGeodesicDist θ₁ θ₂ := by
  rw [circularGeodesicDist_def, circleAdd_sub_circleAdd, ← circularGeodesicDist_def]

/-- Joint measurability of `PaperLib.Statistics.circularGeodesicDist`. -/
@[fun_prop]
theorem measurable_circularGeodesicDist :
    Measurable (fun p : ℝ × ℝ ↦ circularGeodesicDist p.1 p.2) := by
  simp only [circularGeodesicDist_def]
  fun_prop

/-- Compositional measurability of `PaperLib.Statistics.circularGeodesicDist`. -/
@[fun_prop]
theorem Measurable.circularGeodesicDist {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ circularGeodesicDist (f x) (g x)) :=
  measurable_circularGeodesicDist.comp (hf.prodMk hg)

/-! ### Circular Distributional Functionals -/

/-- The `r`-th circular trigonometric moment `∫ exp(i r θ) dμ(θ)` of a real measure `μ`. -/
def circTrigMoment (μ : Measure ℝ) (r : ℤ) : ℂ :=
  ∫ θ, Complex.exp (Complex.I * r * θ) ∂μ

/-- Unfolding lemma for `PaperLib.Statistics.circTrigMoment`. -/
theorem circTrigMoment_def (μ : Measure ℝ) (r : ℤ) :
    circTrigMoment μ r = ∫ θ, Complex.exp (Complex.I * r * θ) ∂μ := by rfl

/-- The zeroth circular trigonometric moment equals the total mass of `μ`. -/
@[simp]
theorem circTrigMoment_zero (μ : Measure ℝ) :
    circTrigMoment μ 0 = (μ.real Set.univ : ℂ) := by
  simp [circTrigMoment_def, measureReal_def]

/-- The norm of every circular trigonometric moment is bounded by `μ.real Set.univ`. -/
theorem norm_circTrigMoment_le (μ : Measure ℝ) [IsFiniteMeasure μ] (r : ℤ) :
    ‖circTrigMoment μ r‖ ≤ μ.real Set.univ := by
  rw [circTrigMoment_def]
  have hnorm : ∀ θ : ℝ, ‖Complex.exp (Complex.I * r * θ)‖ ≤ (1 : ℝ) := by
    intro θ
    have hmul : Complex.I * (r : ℂ) * (θ : ℂ) = (((r : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hmul, Complex.norm_exp_ofReal_mul_I]
  calc
    ‖∫ θ, Complex.exp (Complex.I * r * θ) ∂μ‖
      ≤ ∫ θ, ‖Complex.exp (Complex.I * r * θ)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : ℝ, (1 : ℝ) ∂μ := integral_mono_of_nonneg (ae_of_all μ fun _ ↦ norm_nonneg _)
        (integrable_const 1) (ae_of_all μ hnorm)
    _ = μ.real Set.univ := by simp [measureReal_def]

/-- Principal circular mean direction `arg(∫ exp(i θ) dμ(θ))` in `(-π, π]`. -/
def circMeanDir (μ : Measure ℝ) : ℝ :=
  Complex.arg (∫ θ, Complex.exp (Complex.I * θ) ∂μ)

/-- Unfolding lemma for `PaperLib.Statistics.circMeanDir`. -/
theorem circMeanDir_def (μ : Measure ℝ) :
    circMeanDir μ = Complex.arg (∫ θ, Complex.exp (Complex.I * θ) ∂μ) := by rfl

/-- `circMeanDir μ` is the principal argument of `circTrigMoment μ 1`. -/
theorem circMeanDir_eq_arg_circTrigMoment (μ : Measure ℝ) :
    circMeanDir μ = Complex.arg (circTrigMoment μ 1) := by
  simp [circMeanDir_def, circTrigMoment_def]

/-- `circMeanDir μ` always lies in `Set.Ioc (-Real.pi) Real.pi`. -/
theorem circMeanDir_mem_Ioc (μ : Measure ℝ) : circMeanDir μ ∈ Set.Ioc (-Real.pi) Real.pi :=
  Complex.arg_mem_Ioc _

/-- Wrapped circular mean direction in `[0, 2π)`. -/
def circWrappedMeanDir (μ : Measure ℝ) : ℝ :=
  circleWrap (circMeanDir μ)

/-- Unfolding lemma for `PaperLib.Statistics.circWrappedMeanDir`. -/
theorem circWrappedMeanDir_def (μ : Measure ℝ) :
    circWrappedMeanDir μ = circleWrap (circMeanDir μ) := by rfl

/-- `circWrappedMeanDir μ` always lies in `PaperLib.Statistics.circleDomain`. -/
@[simp]
theorem circWrappedMeanDir_mem_circleDomain (μ : Measure ℝ) :
    circWrappedMeanDir μ ∈ circleDomain :=
  circleWrap_mem_circleDomain _

/-- Generalized circular Fréchet median objective `ψ ↦ ∫ d(θ, ψ) dμ(θ)`. -/
def circMedianObj (d : ℝ → ℝ → ℝ) (μ : Measure ℝ) (ψ : ℝ) : ℝ :=
  ∫ θ, d θ ψ ∂μ

/-- Unfolding lemma for `PaperLib.Statistics.circMedianObj`. -/
theorem circMedianObj_def (d : ℝ → ℝ → ℝ) (μ : Measure ℝ) (ψ : ℝ) :
    circMedianObj d μ ψ = ∫ θ, d θ ψ ∂μ := by rfl

/-- Set of circular Fréchet medians in `[0, 2π)` minimizing `circMedianObj d μ`. -/
def circMedianSet (d : ℝ → ℝ → ℝ) (μ : Measure ℝ) : Set ℝ :=
  {ψ ∈ circleDomain | ∀ θ ∈ circleDomain, circMedianObj d μ ψ ≤ circMedianObj d μ θ}

/-- Membership characterization of `PaperLib.Statistics.circMedianSet`. -/
theorem mem_circMedianSet_iff (d : ℝ → ℝ → ℝ) (μ : Measure ℝ) (ψ : ℝ) :
    ψ ∈ circMedianSet d μ ↔
      ψ ∈ circleDomain ∧ ∀ θ ∈ circleDomain, circMedianObj d μ ψ ≤ circMedianObj d μ θ :=
  Iff.rfl

/-- Circular dispersion around `m`, defined as the lower median of `θ ↦ d θ m` under `μ`. -/
def circDispersion (d : ℝ → ℝ → ℝ) (μ : Measure ℝ) (m : ℝ) : ℝ :=
  sInf {t : ℝ | (1 / 2 : ℝ) * μ.real Set.univ ≤ (μ.map (fun θ ↦ d θ m)).real (Set.Iic t)}

/-- Unfolding lemma for `PaperLib.Statistics.circDispersion`. -/
theorem circDispersion_def (d : ℝ → ℝ → ℝ) (μ : Measure ℝ) (m : ℝ) :
    circDispersion d μ m =
      sInf {t : ℝ | (1 / 2 : ℝ) * μ.real Set.univ ≤
        (μ.map (fun θ ↦ d θ m)).real (Set.Iic t)} := by rfl

/-- Order-`R` truncated Fourier circular density representation. -/
def truncCircDensity (μ : Measure ℝ) (R : ℕ) (θ : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∑ r ∈ Finset.Icc (-(R : ℤ)) R,
    (circTrigMoment μ r * Complex.exp (-Complex.I * r * θ)).re

/-- Unfolding lemma for `PaperLib.Statistics.truncCircDensity`. -/
theorem truncCircDensity_def (μ : Measure ℝ) (R : ℕ) (θ : ℝ) :
    truncCircDensity μ R θ = (2 * Real.pi)⁻¹ * ∑ r ∈ Finset.Icc (-(R : ℤ)) R,
      (circTrigMoment μ r * Complex.exp (-Complex.I * r * θ)).re := by rfl

/-- Continuity of `θ ↦ truncCircDensity μ R θ`. -/
theorem continuous_truncCircDensity (μ : Measure ℝ) (R : ℕ) :
    Continuous (truncCircDensity μ R) := by
  classical
  unfold truncCircDensity
  have hsum : Continuous fun θ : ℝ ↦ ∑ r ∈ Finset.Icc (-(R : ℤ)) R,
      (circTrigMoment μ r * Complex.exp (-Complex.I * r * θ)).re := by
    induction Finset.Icc (-(R : ℤ)) R using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert r s hr ih =>
      simp_rw [Finset.sum_insert hr]
      exact Continuous.add (by fun_prop) ih
  exact continuous_const.mul hsum

/-- Measurability of `θ ↦ truncCircDensity μ R θ`. -/
@[fun_prop]
theorem measurable_truncCircDensity (μ : Measure ℝ) (R : ℕ) :
    Measurable (truncCircDensity μ R) :=
  (continuous_truncCircDensity μ R).measurable

/-- `truncCircDensity μ R` is invariant under modular wrapping. -/
@[simp]
theorem truncCircDensity_circleWrap (μ : Measure ℝ) (R : ℕ) (θ : ℝ) :
    truncCircDensity μ R (circleWrap θ) = truncCircDensity μ R θ := by
  rw [truncCircDensity_def, truncCircDensity_def]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hneg : ∀ x : ℝ, -Complex.I * (r : ℂ) * (x : ℂ) = Complex.I * ((-r : ℤ) : ℂ) * (x : ℂ) := by
    intro x
    push_cast
    ring
  rw [hneg (circleWrap θ), hneg θ, cexp_int_mul_circleWrap]

/-- Set of circular modes in `[0, 2π)` maximizing `truncCircDensity μ R`. -/
def circModeSet (μ : Measure ℝ) (R : ℕ) : Set ℝ :=
  {θ ∈ circleDomain | ∀ ψ ∈ circleDomain, truncCircDensity μ R ψ ≤ truncCircDensity μ R θ}

/-- Membership characterization of `PaperLib.Statistics.circModeSet`. -/
theorem mem_circModeSet_iff (μ : Measure ℝ) (R : ℕ) (θ : ℝ) :
    θ ∈ circModeSet μ R ↔
      θ ∈ circleDomain ∧ ∀ ψ ∈ circleDomain, truncCircDensity μ R ψ ≤ truncCircDensity μ R θ :=
  Iff.rfl

/-- Set of circular antimodes in `[0, 2π)` minimizing `truncCircDensity μ R`. -/
def circAntimodeSet (μ : Measure ℝ) (R : ℕ) : Set ℝ :=
  {θ ∈ circleDomain | ∀ ψ ∈ circleDomain, truncCircDensity μ R θ ≤ truncCircDensity μ R ψ}

/-- Membership characterization of `PaperLib.Statistics.circAntimodeSet`. -/
theorem mem_circAntimodeSet_iff (μ : Measure ℝ) (R : ℕ) (θ : ℝ) :
    θ ∈ circAntimodeSet μ R ↔
      θ ∈ circleDomain ∧ ∀ ψ ∈ circleDomain, truncCircDensity μ R θ ≤ truncCircDensity μ R ψ :=
  Iff.rfl

/-- Circular cumulative distribution function `∫_{0}^{θ} truncCircDensity μ R u du`. -/
def circCDF (μ : Measure ℝ) (R : ℕ) (θ : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..θ, truncCircDensity μ R u

/-- Unfolding lemma for `PaperLib.Statistics.circCDF`. -/
theorem circCDF_def (μ : Measure ℝ) (R : ℕ) (θ : ℝ) :
    circCDF μ R θ = ∫ u in (0 : ℝ)..θ, truncCircDensity μ R u := by rfl

/-- `circCDF μ R 0 = 0`. -/
@[simp]
theorem circCDF_zero (μ : Measure ℝ) (R : ℕ) : circCDF μ R 0 = 0 :=
  intervalIntegral.integral_same

/-- `circCDF μ R` is differentiable everywhere with derivative `truncCircDensity μ R`. -/
theorem hasDerivAt_circCDF (μ : Measure ℝ) (R : ℕ) (θ : ℝ) :
    HasDerivAt (circCDF μ R) (truncCircDensity μ R θ) θ :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_truncCircDensity μ R).intervalIntegrable 0 θ)
    ((continuous_truncCircDensity μ R).stronglyMeasurableAtFilter _ _)
    (continuous_truncCircDensity μ R).continuousAt

private lemma intervalIntegral_finset_sum_re {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ u in a..b, ∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u in a..b, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hi_int := hf i (Finset.mem_insert_self i s)
    have hs_int : IntervalIntegrable (fun u ↦ ∑ j ∈ s, f j u) volume a b := by
      have heq : (∑ j ∈ s, f j) = fun u ↦ ∑ j ∈ s, f j u := by
        ext u
        simp
      rw [← heq]
      exact IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add hi_int hs_int,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Integrating `truncCircDensity μ R` over `[0, 2π)` recovers `μ.real Set.univ`. -/
theorem circCDF_two_pi (μ : Measure ℝ) (R : ℕ) :
    circCDF μ R (2 * Real.pi) = μ.real Set.univ := by
  rw [circCDF_def]
  simp_rw [truncCircDensity_def]
  rw [intervalIntegral.integral_const_mul]
  have hint : ∀ r ∈ Finset.Icc (-(R : ℤ)) R, IntervalIntegrable
      (fun u : ℝ ↦ (circTrigMoment μ r * Complex.exp (-Complex.I * r * u)).re)
      volume 0 (2 * Real.pi) := fun r _ ↦ (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral_finset_sum_re (Finset.Icc (-(R : ℤ)) R) _ 0 (2 * Real.pi) hint]
  have hterm : ∀ r : ℤ,
      (∫ u in (0 : ℝ)..(2 * Real.pi),
        (circTrigMoment μ r * Complex.exp (-Complex.I * r * u)).re) =
      if r = 0 then (circTrigMoment μ 0).re * (2 * Real.pi) else 0 := by
    intro r
    have hcont : Continuous fun u : ℝ ↦ circTrigMoment μ r * Complex.exp (-Complex.I * r * u) := by
      fun_prop
    have hre : (∫ u in (0 : ℝ)..(2 * Real.pi),
        (circTrigMoment μ r * Complex.exp (-Complex.I * r * u)).re) =
        (∫ u in (0 : ℝ)..(2 * Real.pi),
          circTrigMoment μ r * Complex.exp (-Complex.I * r * u)).re := by
      simpa only [Complex.reCLM_apply] using
        Complex.reCLM.intervalIntegral_comp_comm
          (hcont.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    rw [hre, intervalIntegral.integral_const_mul]
    split_ifs with hr
    · subst hr
      simp
    · set c : ℂ := -Complex.I * (r : ℂ)
      have hc : c ≠ 0 := by
        simp [c, hr]
      have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Complex.exp (c * t) / c)
          (Complex.exp (c * x)) x := by
        intro x
        have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) (c * 1) x :=
          (hasDerivAt_id x).ofReal_comp.const_mul c
        simpa [mul_one, mul_div_cancel_right₀ _ hc] using h1.cexp.div_const c
      have hcont_c : Continuous fun u : ℝ ↦ Complex.exp (c * u) := by fun_prop
      have hint_exp : (∫ u in (0 : ℝ)..(2 * Real.pi), Complex.exp (c * u)) =
          (Complex.exp (c * (2 * Real.pi)) - Complex.exp (c * (0 : ℝ))) / c := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
          (hcont_c.intervalIntegrable (μ := volume) 0 (2 * Real.pi)), div_sub_div_same]
        push_cast
        rfl
      have hexp1 : Complex.exp (c * (2 * Real.pi)) = 1 := by
        have hmul : c * (2 * Real.pi : ℂ) = ((-r : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          simp only [c]
          push_cast
          ring
        rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
      have hexp0 : Complex.exp (c * (0 : ℝ)) = 1 := by simp
      have hzero : (∫ u in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * r * u)) = 0 := by
        change (∫ u in (0 : ℝ)..(2 * Real.pi), Complex.exp (c * u)) = 0
        rw [hint_exp, hexp1, hexp0, sub_self, zero_div]
      rw [hzero, mul_zero, Complex.zero_re]
  rw [Finset.sum_congr rfl fun r _ ↦ hterm r]
  have h0mem : (0 : ℤ) ∈ Finset.Icc (-(R : ℤ)) R :=
    Finset.mem_Icc.mpr ⟨neg_nonpos.mpr (Int.natCast_nonneg R), Int.natCast_nonneg R⟩
  rw [Finset.sum_ite_eq' _ (0 : ℤ)]
  split_ifs
  rw [circTrigMoment_zero, Complex.ofReal_re, mul_comm (μ.real Set.univ) (2 * Real.pi),
    ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]

/-- Circular quantile check loss at level `α` using `PaperLib.Statistics.signedAngularDist`. -/
def circCheckLoss (α θ₁ θ₂ : ℝ) : ℝ :=
  if 0 ≤ signedAngularDist θ₁ θ₂ then
    α * signedAngularDist θ₁ θ₂
  else
    -(1 - α) * signedAngularDist θ₁ θ₂

/-- Unfolding lemma for `PaperLib.Statistics.circCheckLoss`. -/
theorem circCheckLoss_def (α θ₁ θ₂ : ℝ) :
    circCheckLoss α θ₁ θ₂ =
      if 0 ≤ signedAngularDist θ₁ θ₂ then α * signedAngularDist θ₁ θ₂
      else -(1 - α) * signedAngularDist θ₁ θ₂ := by rfl

/-- `circCheckLoss α θ θ = 0`. -/
@[simp]
theorem circCheckLoss_self (α θ : ℝ) : circCheckLoss α θ θ = 0 := by
  simp [circCheckLoss_def]

/-- Nonnegativity of `circCheckLoss α` for `α ∈ [0, 1]`. -/
theorem circCheckLoss_nonneg {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (θ₁ θ₂ : ℝ) :
    0 ≤ circCheckLoss α θ₁ θ₂ := by
  rw [circCheckLoss_def]
  split_ifs with h
  · exact mul_nonneg h0 h
  · push Not at h
    nlinarith

/-- `circCheckLoss α` is invariant under common circular shifts `θ ↦ circleAdd θ β`. -/
@[simp]
theorem circCheckLoss_circleAdd_right (α θ₁ θ₂ β : ℝ) :
    circCheckLoss α (circleAdd θ₁ β) (circleAdd θ₂ β) = circCheckLoss α θ₁ θ₂ := by
  simp [circCheckLoss_def]

/-- Joint measurability of `PaperLib.Statistics.circCheckLoss α`. -/
@[fun_prop]
theorem measurable_circCheckLoss (α : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ circCheckLoss α p.1 p.2) := by
  simp only [circCheckLoss_def]
  exact Measurable.ite (measurableSet_le measurable_const measurable_signedAngularDist)
    (measurable_const.mul measurable_signedAngularDist)
    (measurable_const.mul measurable_signedAngularDist)

/-- Compositional measurability of `PaperLib.Statistics.circCheckLoss α`. -/
@[fun_prop]
theorem Measurable.circCheckLoss {β : Type*} [MeasurableSpace β] (α : ℝ) {f g : β → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ circCheckLoss α (f x) (g x)) :=
  (measurable_circCheckLoss α).comp (hf.prodMk hg)

/-- Set of circular `α`-quantiles in `[0, 2π)` minimizing expected `circCheckLoss α`. -/
def circQuantileSet (μ : Measure ℝ) (α : ℝ) : Set ℝ :=
  {q ∈ circleDomain | ∀ ψ ∈ circleDomain,
    (∫ θ, circCheckLoss α θ q ∂μ) ≤ ∫ θ, circCheckLoss α θ ψ ∂μ}

/-- Membership characterization of `PaperLib.Statistics.circQuantileSet`. -/
theorem mem_circQuantileSet_iff (μ : Measure ℝ) (α : ℝ) (q : ℝ) :
    q ∈ circQuantileSet μ α ↔
      q ∈ circleDomain ∧ ∀ ψ ∈ circleDomain,
        (∫ θ, circCheckLoss α θ q ∂μ) ≤ ∫ θ, circCheckLoss α θ ψ ∂μ :=
  Iff.rfl

/-! ### Rotational Equivariance and Invariance Under Angular Shifts -/

private theorem aemeasurable_of_aemeasurable_comp_circleAdd (μ : Measure ℝ) (α : ℝ)
    {f g : ℝ → ℝ} (hper : ∀ y, f (circleWrap y) = f y)
    (hshift : ∀ θ, f (circleAdd θ α) = g θ) (hg : AEMeasurable g μ) :
    AEMeasurable f (μ.map (fun θ ↦ circleAdd θ α)) := by
  let h := hg.mk g
  have hm : Measurable h := hg.measurable_mk
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hg.ae_eq_mk)
  let e : ℕ ≃ ℤ := (Denumerable.eqv ℤ).symm
  let A : ℕ → Set ℝ := fun n ↦
    {y ∈ circleDomain | y - α + (e n : ℝ) * (2 * Real.pi) ∉ N}
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦
    measurableSet_circleDomain.inter
      (hN_meas.compl.preimage (measurable_id.sub_const α |>.add_const _))
  let B : ℕ → Set ℝ := fun n ↦ A n \ ⋃ i < n, A i
  have hB_meas : ∀ n, MeasurableSet (B n) := fun n ↦
    (hA_meas n).diff (MeasurableSet.biUnion (Set.to_countable _) fun i _ ↦ hA_meas i)
  let term : ℕ → ℝ → ℝ := fun n y ↦
    (B n).indicator (fun z ↦ h (z - α + (e n : ℝ) * (2 * Real.pi))) y
  have hterm_meas : ∀ n, Measurable (term n) := fun n ↦
    (hm.comp (measurable_id.sub_const α |>.add_const _)).indicator (hB_meas n)
  let htilde : ℝ → ℝ := fun y ↦ ∑' n : ℕ, term n y
  have hB_disj : ∀ y i j, y ∈ B i → y ∈ B j → i = j := by
    intro y i j hi hj
    by_contra hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact hj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hi.1⟩)
    · exact hi.2 (Set.mem_iUnion₂.mpr ⟨j, hlt, hj.1⟩)
  have hhtilde_meas : Measurable htilde := by
    refine measurable_of_tendsto_metrizable
      (f := fun K y ↦ ∑ n ∈ Finset.range K, term n y)
      (fun K ↦ Finset.measurable_sum (Finset.range K) fun n _ ↦ hterm_meas n) ?_
    rw [tendsto_pi_nhds]
    intro y
    by_cases hex : ∃ n₀ : ℕ, y ∈ B n₀
    · obtain ⟨n₀, hn₀⟩ := hex
      have hterm_zero : ∀ n, n ≠ n₀ → term n y = 0 := fun n hne ↦
        Set.indicator_of_notMem (fun hnB ↦ hne (hB_disj y n n₀ hnB hn₀)) _
      have htsum : ∑' n : ℕ, term n y = term n₀ y := tsum_eq_single n₀ hterm_zero
      dsimp only [htilde]
      rw [htsum]
      refine tendsto_atTop_of_eventually_const (i₀ := n₀ + 1) fun K hK ↦ ?_
      exact Finset.sum_eq_single n₀ (fun n _ hne ↦ hterm_zero n hne)
        (fun hmem ↦ False.elim (hmem (Finset.mem_range.mpr (by omega))))
    · push Not at hex
      have hterm_zero : ∀ n : ℕ, term n y = 0 := fun n ↦
        Set.indicator_of_notMem (hex n) _
      dsimp only [htilde]
      simp [hterm_zero]
  refine ⟨htilde, hhtilde_meas, ?_⟩
  let M : Set ℝ := circleDomain \ ⋃ n : ℕ, A n
  have hM_meas : MeasurableSet M :=
    measurableSet_circleDomain.diff (MeasurableSet.iUnion hA_meas)
  have hsub : {y : ℝ | f y ≠ htilde y} ⊆ M ∪ circleDomainᶜ := by
    intro y hy
    change f y ≠ htilde y at hy
    by_cases hyc : y ∈ circleDomain
    · left
      refine ⟨hyc, ?_⟩
      intro hn
      rw [Set.mem_iUnion] at hn
      have hex : ∃ m : ℕ, y ∈ A m := hn
      classical
      let n₀ := Nat.find hex
      have hn₀ : y ∈ B n₀ := ⟨Nat.find_spec hex, by
        simp only [mem_iUnion, exists_prop, not_exists, not_and]
        intro i hi
        exact Nat.find_min hex hi⟩
      have hsum : htilde y = term n₀ y := by
        refine tsum_eq_single n₀ fun m hm ↦ ?_
        have hmB : y ∉ B m := fun hmem ↦ hm (hB_disj y m n₀ hmem hn₀)
        exact Set.indicator_of_notMem hmB _
      rw [hsum] at hy
      dsimp only [term] at hy
      rw [Set.indicator_of_mem hn₀] at hy
      have hnotN : y - α + (e n₀ : ℝ) * (2 * Real.pi) ∉ N := hn₀.1.2
      have heq1 : g (y - α + (e n₀ : ℝ) * (2 * Real.pi)) =
          h (y - α + (e n₀ : ℝ) * (2 * Real.pi)) := by
        by_contra hne
        exact hnotN (hN_sub hne)
      have heq2 : f y = g (y - α + (e n₀ : ℝ) * (2 * Real.pi)) := by
        rw [← hshift (y - α + (e n₀ : ℝ) * (2 * Real.pi)), circleAdd_def]
        have hring : y - α + (e n₀ : ℝ) * (2 * Real.pi) + α =
            y + (e n₀ : ℝ) * (2 * Real.pi) := by ring
        rw [hring, circleWrap_add_int_mul_two_pi, hper]
      exact hy (heq2.trans heq1)
    · right
      exact hyc
  have hmeasT : Measurable (fun θ ↦ circleAdd θ α) :=
    measurable_circleAdd.comp (measurable_id.prodMk measurable_const)
  have hnull_compl : (μ.map (fun θ ↦ circleAdd θ α)) circleDomainᶜ = 0 := by
    rw [Measure.map_apply hmeasT measurableSet_circleDomain.compl]
    have hempty : (fun θ ↦ circleAdd θ α) ⁻¹' circleDomainᶜ = ∅ := by
      ext θ
      simp [circleAdd_mem]
    rw [hempty, measure_empty]
  have hnull_M : (μ.map (fun θ ↦ circleAdd θ α)) M = 0 := by
    rw [Measure.map_apply hmeasT hM_meas]
    have hpre : (fun θ ↦ circleAdd θ α) ⁻¹' M ⊆ N := by
      intro θ hθ
      rcases hθ with ⟨hdom, hnot⟩
      let k := toIcoDiv Real.two_pi_pos 0 (θ + α)
      let n := e.symm k
      have hn : ¬ (circleAdd θ α ∈ circleDomain ∧
          circleAdd θ α - α + (e n : ℝ) * (2 * Real.pi) ∉ N) := by
        intro hA
        exact hnot (mem_iUnion.mpr ⟨n, hA⟩)
      have heq : circleAdd θ α - α + (e n : ℝ) * (2 * Real.pi) = θ := by
        simp only [n, Equiv.apply_symm_apply, k, circleAdd_def, circleWrap_def]
        linarith [toIcoMod_add_toIcoDiv_mul Real.two_pi_pos 0 (θ + α)]
      by_contra hnotN
      exact hn ⟨hdom, by rwa [heq]⟩
    exact measure_mono_null hpre hN_null
  rw [Filter.EventuallyEq, ae_iff]
  exact measure_mono_null hsub (measure_union_null hnull_M hnull_compl)

private theorem aemeasurable_comp_circleAdd_iff (μ : Measure ℝ) (α : ℝ)
    {f g : ℝ → ℝ} (hper : ∀ y, f (circleWrap y) = f y)
    (hshift : ∀ θ, f (circleAdd θ α) = g θ) :
    AEMeasurable f (μ.map (fun θ ↦ circleAdd θ α)) ↔ AEMeasurable g μ := by
  refine ⟨fun hf ↦ ?_, aemeasurable_of_aemeasurable_comp_circleAdd μ α hper hshift⟩
  have hmeasT : Measurable (fun θ ↦ circleAdd θ α) :=
    measurable_circleAdd.comp (measurable_id.prodMk measurable_const)
  have hcomp : AEMeasurable (fun θ ↦ f (circleAdd θ α)) μ :=
    hf.comp_aemeasurable hmeasT.aemeasurable
  simpa only [hshift] using hcomp

private theorem forall_circleDomain_circleSub_iff (P : ℝ → Prop) (α : ℝ) :
    (∀ φ ∈ circleDomain, P (circleSub φ α)) ↔ (∀ ψ ∈ circleDomain, P ψ) := by
  refine ⟨fun h ψ hψ ↦ ?_, fun h φ _ ↦ h (circleSub φ α) (circleSub_mem φ α)⟩
  simpa only [circleSub_circleAdd_cancel_of_mem hψ] using h (circleAdd ψ α) (circleAdd_mem ψ α)

/-- Rotational equivariance of circular trigonometric moments under angular shifts. -/
theorem circTrigMoment_map_circleAdd (μ : Measure ℝ) (r : ℤ) (α : ℝ) :
    circTrigMoment (μ.map (fun θ ↦ circleAdd θ α)) r =
      Complex.exp (Complex.I * r * α) * circTrigMoment μ r := by
  rw [circTrigMoment_def, circTrigMoment_def]
  have hmeasT : AEMeasurable (fun θ ↦ circleAdd θ α) μ :=
    (measurable_circleAdd.comp (measurable_id.prodMk measurable_const)).aemeasurable
  have hmeasF : AEStronglyMeasurable (fun θ : ℝ ↦ Complex.exp (Complex.I * r * θ))
      (μ.map (fun θ ↦ circleAdd θ α)) :=
    (by fun_prop : Continuous _).aestronglyMeasurable
  rw [integral_map hmeasT hmeasF]
  have hint : (fun θ : ℝ ↦ Complex.exp (Complex.I * r * circleAdd θ α)) =
      fun θ : ℝ ↦ Complex.exp (Complex.I * r * α) * Complex.exp (Complex.I * r * θ) := by
    ext θ
    rw [circleAdd_def, cexp_int_mul_circleWrap]
    push_cast
    have hadd : Complex.I * (r : ℂ) * ((θ : ℂ) + (α : ℂ)) =
        Complex.I * (r : ℂ) * (α : ℂ) + Complex.I * (r : ℂ) * (θ : ℂ) := by ring
    rw [hadd, Complex.exp_add]
  rw [hint, integral_const_mul]

/-- Rotational equivariance of the wrapped circular mean direction when `circTrigMoment μ 1 ≠ 0`
(equivalently, positive mean resultant length `0 < ‖circTrigMoment μ 1‖`). -/
theorem circWrappedMeanDir_map_circleAdd (μ : Measure ℝ) (α : ℝ)
    (h : circTrigMoment μ 1 ≠ 0) :
    circWrappedMeanDir (μ.map (fun θ ↦ circleAdd θ α)) =
      circleAdd (circWrappedMeanDir μ) α := by
  rw [circWrappedMeanDir_def, circWrappedMeanDir_def, circMeanDir_eq_arg_circTrigMoment,
    circMeanDir_eq_arg_circTrigMoment, circTrigMoment_map_circleAdd]
  set z := circTrigMoment μ 1
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr h
  have hdecomp : Complex.exp (Complex.I * (1 : ℤ) * α) * z =
      ((‖z‖ : ℝ) : ℂ) * Complex.exp (((Complex.arg z + α : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    push_cast
    have hring : Complex.I * (1 : ℂ) * (α : ℂ) + (Complex.arg z : ℂ) * Complex.I =
        ((Complex.arg z : ℂ) + (α : ℂ)) * Complex.I := by ring
    rw [mul_left_comm, ← Complex.exp_add, hring]
  rw [hdecomp, Complex.arg_real_mul _ hnorm, Complex.arg_exp_mul_I, circleWrap_def,
    toIcoMod_toIocMod, ← circleWrap_def, circleAdd_def, circleWrap_add_left]

/-- Rotational invariance of the generalized circular Fréchet median objective. -/
theorem circMedianObj_map_circleAdd (d : ℝ → ℝ → ℝ)
    (hd : ∀ x y a, d (circleAdd x a) (circleAdd y a) = d x y)
    (μ : Measure ℝ) (ψ α : ℝ) :
    circMedianObj d (μ.map (fun θ ↦ circleAdd θ α)) (circleAdd ψ α) =
      circMedianObj d μ ψ := by
  rw [circMedianObj_def, circMedianObj_def]
  set T : ℝ → ℝ := fun θ ↦ circleAdd θ α
  set f : ℝ → ℝ := fun y ↦ d y (circleAdd ψ α)
  set g : ℝ → ℝ := fun θ ↦ d θ ψ
  have hper : ∀ y, f (circleWrap y) = f y := by
    intro y
    change d (circleWrap y) (circleAdd ψ α) = d y (circleAdd ψ α)
    have h1 := hd (circleWrap y) (circleAdd ψ α) 0
    have h2 := hd y (circleAdd ψ α) 0
    have hw1 : circleAdd (circleWrap y) 0 = circleAdd y 0 := by
      rw [circleAdd_def, circleWrap_add_left, ← circleAdd_def]
    rw [← h1, hw1, h2]
  have hshift : ∀ θ, f (T θ) = g θ := fun θ ↦ hd θ ψ α
  have hae : AEStronglyMeasurable f (μ.map T) ↔ AEStronglyMeasurable g μ := by
    rw [aestronglyMeasurable_iff_aemeasurable, aestronglyMeasurable_iff_aemeasurable]
    exact aemeasurable_comp_circleAdd_iff μ α hper hshift
  by_cases hf : AEStronglyMeasurable f (μ.map T)
  · have hmeasT : AEMeasurable T μ :=
      (measurable_circleAdd.comp (measurable_id.prodMk measurable_const)).aemeasurable
    rw [integral_map hmeasT hf]
    simp only [T, f, g, hshift]
  · have hg : ¬ AEStronglyMeasurable g μ := fun h ↦ hf (hae.mpr h)
    rw [integral_non_aestronglyMeasurable hf, integral_non_aestronglyMeasurable hg]

/-- Rotational equivariance of the circular Fréchet median set on `[0, 2π)`. -/
theorem circleAdd_mem_circMedianSet_map_iff (d : ℝ → ℝ → ℝ)
    (hd : ∀ x y a, d (circleAdd x a) (circleAdd y a) = d x y)
    (μ : Measure ℝ) {ψ : ℝ} (hψ : ψ ∈ circleDomain) (α : ℝ) :
    circleAdd ψ α ∈ circMedianSet d (μ.map (fun θ ↦ circleAdd θ α)) ↔
      ψ ∈ circMedianSet d μ := by
  rw [mem_circMedianSet_iff, mem_circMedianSet_iff,
    and_iff_right (circleAdd_mem ψ α), and_iff_right hψ,
    circMedianObj_map_circleAdd d hd μ ψ α]
  have hsub : ∀ φ : ℝ,
      circMedianObj d (μ.map (fun θ ↦ circleAdd θ α)) φ =
      circMedianObj d μ (circleSub φ α) := by
    intro φ
    rw [← circMedianObj_map_circleAdd d hd μ (circleSub φ α) α]
    have h1 : ∀ y, d y (circleAdd (circleSub φ α) α) = d y φ := by
      intro y
      have ha := hd y (circleAdd (circleSub φ α) α) 0
      have hb := hd y φ 0
      have hc : circleAdd (circleAdd (circleSub φ α) α) 0 = circleAdd φ 0 := by
        rw [circleAdd_circleSub_cancel, circleAdd_def, circleWrap_add_left, ← circleAdd_def]
      rw [← ha, hc, hb]
    simp only [circMedianObj_def, h1]
  simp_rw [hsub]
  exact forall_circleDomain_circleSub_iff
    (fun θ ↦ circMedianObj d μ ψ ≤ circMedianObj d μ θ) α

/-- Rotational invariance of circular dispersion around a rotated center `circleAdd m α`. -/
theorem circDispersion_map_circleAdd (d : ℝ → ℝ → ℝ)
    (hd : ∀ x y a, d (circleAdd x a) (circleAdd y a) = d x y)
    (μ : Measure ℝ) (m α : ℝ) :
    circDispersion d (μ.map (fun θ ↦ circleAdd θ α)) (circleAdd m α) =
      circDispersion d μ m := by
  rw [circDispersion_def, circDispersion_def]
  set T : ℝ → ℝ := fun θ ↦ circleAdd θ α
  have hmeasT : Measurable T := measurable_circleAdd.comp (measurable_id.prodMk measurable_const)
  have huniv : (μ.map T).real Set.univ = μ.real Set.univ := by
    simp [measureReal_def, Measure.map_apply hmeasT MeasurableSet.univ]
  rw [huniv]
  congr 1
  ext t
  suffices hmap :
      (μ.map T).map (fun y ↦ d y (circleAdd m α)) =
      μ.map (fun θ ↦ d θ m) by
    rw [hmap]
  set f : ℝ → ℝ := fun y ↦ d y (circleAdd m α)
  set g : ℝ → ℝ := fun θ ↦ d θ m
  have hper : ∀ y, f (circleWrap y) = f y := by
    intro y
    change d (circleWrap y) (circleAdd m α) = d y (circleAdd m α)
    have h1 := hd (circleWrap y) (circleAdd m α) 0
    have h2 := hd y (circleAdd m α) 0
    have hw1 : circleAdd (circleWrap y) 0 = circleAdd y 0 := by
      rw [circleAdd_def, circleWrap_add_left, ← circleAdd_def]
    rw [← h1, hw1, h2]
  have hshift : ∀ θ, f (T θ) = g θ := fun θ ↦ hd θ m α
  have hae : AEMeasurable f (μ.map T) ↔ AEMeasurable g μ :=
    aemeasurable_comp_circleAdd_iff μ α hper hshift
  by_cases hf : AEMeasurable f (μ.map T)
  · let f' := hf.mk f
    have h1 : (μ.map T).map f = (μ.map T).map f' := Measure.map_congr hf.ae_eq_mk
    have h2 : (μ.map T).map f' = μ.map (f' ∘ T) :=
      Measure.map_map hf.measurable_mk hmeasT
    have h3 : f' ∘ T =ᵐ[μ] g := by
      filter_upwards [ae_of_ae_map hmeasT.aemeasurable hf.ae_eq_mk] with θ hθ
      exact hθ.symm.trans (hshift θ)
    rw [h1, h2, Measure.map_congr h3]
  · have hg : ¬ AEMeasurable g μ := fun h ↦ hf (hae.mpr h)
    rcases eq_or_ne μ 0 with rfl | hμ
    · simp
    · have hμT : μ.map T ≠ 0 := by
        intro hzero
        apply hμ
        have h0 : (μ.map T) Set.univ = 0 := by rw [hzero]; rfl
        rw [Measure.map_apply hmeasT MeasurableSet.univ, Set.preimage_univ,
          Measure.measure_univ_eq_zero] at h0
        exact h0
      rw [Measure.map_of_not_aemeasurable_of_ne_zero hf hμT,
        Measure.map_of_not_aemeasurable_of_ne_zero hg hμ]

/-- Rotational equivariance of the truncated Fourier circular density representation. -/
theorem truncCircDensity_map_circleAdd (μ : Measure ℝ) (R : ℕ) (θ α : ℝ) :
    truncCircDensity (μ.map (fun u ↦ circleAdd u α)) R θ =
      truncCircDensity μ R (circleSub θ α) := by
  rw [truncCircDensity_def, truncCircDensity_def]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [circTrigMoment_map_circleAdd]
  have hneg : ∀ x : ℝ, -Complex.I * (r : ℂ) * (x : ℂ) = Complex.I * ((-r : ℤ) : ℂ) * (x : ℂ) := by
    intro x
    push_cast
    ring
  rw [circleSub_def, hneg (circleWrap (θ - α)), cexp_int_mul_circleWrap]
  have hexp : Complex.exp (Complex.I * (r : ℂ) * (α : ℂ)) * circTrigMoment μ r *
      Complex.exp (-Complex.I * (r : ℂ) * (θ : ℂ)) =
      circTrigMoment μ r * Complex.exp (Complex.I * ((-r : ℤ) : ℂ) * ((θ - α : ℝ) : ℂ)) := by
    calc
      Complex.exp (Complex.I * (r : ℂ) * (α : ℂ)) * circTrigMoment μ r *
          Complex.exp (-Complex.I * (r : ℂ) * (θ : ℂ))
        = circTrigMoment μ r * (Complex.exp (Complex.I * (r : ℂ) * (α : ℂ)) *
            Complex.exp (-Complex.I * (r : ℂ) * (θ : ℂ))) := by ring
      _ = circTrigMoment μ r *
            Complex.exp (Complex.I * (r : ℂ) * (α : ℂ) + -Complex.I * (r : ℂ) * (θ : ℂ)) := by
          rw [← Complex.exp_add]
      _ = circTrigMoment μ r * Complex.exp (Complex.I * ((-r : ℤ) : ℂ) * ((θ - α : ℝ) : ℂ)) := by
          congr 2
          push_cast
          ring
  rw [hexp]

/-- Rotational equivariance of the circular mode set on `[0, 2π)`. -/
theorem circleAdd_mem_circModeSet_map_iff (μ : Measure ℝ) (R : ℕ)
    {θ : ℝ} (hθ : θ ∈ circleDomain) (α : ℝ) :
    circleAdd θ α ∈ circModeSet (μ.map (fun u ↦ circleAdd u α)) R ↔
      θ ∈ circModeSet μ R := by
  rw [mem_circModeSet_iff, mem_circModeSet_iff,
    and_iff_right (circleAdd_mem θ α), and_iff_right hθ]
  simp_rw [truncCircDensity_map_circleAdd, circleSub_circleAdd_cancel_of_mem hθ]
  exact forall_circleDomain_circleSub_iff
    (fun ψ ↦ truncCircDensity μ R ψ ≤ truncCircDensity μ R θ) α

/-- Rotational equivariance of the circular antimode set on `[0, 2π)`. -/
theorem circleAdd_mem_circAntimodeSet_map_iff (μ : Measure ℝ) (R : ℕ)
    {θ : ℝ} (hθ : θ ∈ circleDomain) (α : ℝ) :
    circleAdd θ α ∈ circAntimodeSet (μ.map (fun u ↦ circleAdd u α)) R ↔
      θ ∈ circAntimodeSet μ R := by
  rw [mem_circAntimodeSet_iff, mem_circAntimodeSet_iff,
    and_iff_right (circleAdd_mem θ α), and_iff_right hθ]
  simp_rw [truncCircDensity_map_circleAdd, circleSub_circleAdd_cancel_of_mem hθ]
  exact forall_circleDomain_circleSub_iff
    (fun ψ ↦ truncCircDensity μ R θ ≤ truncCircDensity μ R ψ) α

/-- Rotational equivariance of the circular quantile set on `[0, 2π)`. -/
theorem circleAdd_mem_circQuantileSet_map_iff (μ : Measure ℝ) (α : ℝ)
    {q : ℝ} (hq : q ∈ circleDomain) (β : ℝ) :
    circleAdd q β ∈ circQuantileSet (μ.map (fun θ ↦ circleAdd θ β)) α ↔
      q ∈ circQuantileSet μ α :=
  circleAdd_mem_circMedianSet_map_iff (circCheckLoss α)
    (circCheckLoss_circleAdd_right α) μ hq β

/-! ### Benchmark Witnesses on Point-Mass Circular Distributions -/

/-- For a Dirac point mass at `θ₀ ∈ [0, 2π)`, `circWrappedMeanDir (Measure.dirac θ₀) = θ₀`. -/
theorem circWrappedMeanDir_dirac {θ₀ : ℝ} (hθ₀ : θ₀ ∈ circleDomain) :
    circWrappedMeanDir (Measure.dirac θ₀) = θ₀ := by
  rw [circWrappedMeanDir_def, circMeanDir_def, integral_dirac]
  have hmul : Complex.I * (θ₀ : ℂ) = (θ₀ : ℂ) * Complex.I := mul_comm _ _
  rw [hmul, Complex.arg_exp_mul_I, circleWrap_def, toIcoMod_toIocMod, ← circleWrap_def]
  exact circleWrap_of_mem hθ₀

/-- For a Dirac point mass at `θ₀ ∈ ℝ` around center `m`, the geodesic circular dispersion equals
`circularGeodesicDist θ₀ m`. -/
theorem circDispersion_dirac_geodesic (θ₀ m : ℝ) :
    circDispersion circularGeodesicDist (Measure.dirac θ₀) m = circularGeodesicDist θ₀ m := by
  rw [circDispersion_def]
  have hmeas : Measurable (fun θ ↦ circularGeodesicDist θ m) :=
    measurable_circularGeodesicDist.comp (measurable_id.prodMk measurable_const)
  have huniv : (Measure.dirac θ₀).real Set.univ = 1 := by
    simp [measureReal_def]
  rw [huniv, mul_one, Measure.map_dirac' hmeas]
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt
    (s := {t : ℝ | (1 / 2 : ℝ) ≤ (Measure.dirac (circularGeodesicDist θ₀ m)).real (Set.Iic t)})
    ⟨circularGeodesicDist θ₀ m, by
      simp only [Set.mem_ofPred_eq, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic,
        Set.indicator_of_mem (Set.self_mem_Iic), Pi.one_apply, ENNReal.toReal_one]
      norm_num⟩ ?_ ?_
  · intro b hb
    by_contra hlt
    push Not at hlt
    have h0 : (Measure.dirac (circularGeodesicDist θ₀ m)).real (Set.Iic b) = 0 := by
      simp [measureReal_def, Set.indicator_of_notMem (Set.notMem_Iic.mpr hlt)]
    linarith [hb.out]
  · intro w hw
    refine ⟨circularGeodesicDist θ₀ m, ?_, hw⟩
    simp only [Set.mem_ofPred_eq, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic,
      Set.indicator_of_mem (Set.self_mem_Iic), Pi.one_apply, ENNReal.toReal_one]
    norm_num

end PaperLib.Statistics
