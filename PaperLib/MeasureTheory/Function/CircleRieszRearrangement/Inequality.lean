module

public import PaperLib.MeasureTheory.Function.SymmetricRearrangement
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.MeasureTheory.Integral.LayerCake

/-!
# Circle Riesz Rearrangement Inequality

Defines the `2 * π`-periodic symmetric decreasing rearrangement on `ℝ` and proves the circle
Riesz rearrangement inequality (Baernstein–Taylor / Friedberg–Luttinger) for both `ℝ≥0∞`-valued
lower integrals and real-valued Bochner integrals:

1. **Periodic symmetric decreasing rearrangement (`MeasureTheory.periodicSymmDecreasingRearr`,
   `MeasureTheory.periodicSymmDecreasingRearrReal`)**: Defined from
   `MeasureTheory.symmDecreasingRearr volume (Set.Ioo (-Real.pi) Real.pi)` via `toIocMod`;
   `2 * Real.pi`-periodic, even, antitone on `(0, π)`, Borel measurable, and equimeasurable on
   `(-π, π)`.
2. **Half-circle polarization & circle Riesz inequality (`MeasureTheory.lintegral_circle_riesz_le`,
   `MeasureTheory.integral_circle_riesz_le`)**: Discrete polarization on `2M` equal arcs of
   `(-π, π)`, cosine-moment alignment, dyadic approximation, and three-function layer cake.

## Main declarations

* `MeasureTheory.periodicSymmDecreasingRearr`, `MeasureTheory.periodicSymmDecreasingRearrReal`,
  `MeasureTheory.periodicSymmDecreasingRearr_periodic`,
  `MeasureTheory.periodicSymmDecreasingRearr_even`,
  `MeasureTheory.periodicSymmDecreasingRearr_antitoneOn_Ioo_zero_pi`,
  `MeasureTheory.periodicSymmDecreasingRearr_equimeasurable_Ioo`,
  `MeasureTheory.periodicSymmDecreasingRearr_indicator_Ioo`,
  `MeasureTheory.lintegral_circle_riesz_le`, `MeasureTheory.integral_circle_riesz_le`.
-/

@[expose] public section

noncomputable section

open Filter Metric Real Set Topology
open scoped ENNReal symmDiff

namespace MeasureTheory

/-! ### Periodic Symmetric Decreasing Rearrangement on `ℝ` -/

section PeriodicSymmDecreasingRearr

private lemma measurable_toIocMod_two_pi :
    Measurable (toIocMod (by positivity : (0 : ℝ) < 2 * π) (-π)) := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  have hdiv_mono : Monotone (toIocDiv hp (-π)) := fun x y hxy ↦ by
    by_contra hlt; push Not at hlt
    have h1 := (sub_toIocDiv_zsmul_mem_Ioc hp (-π) x).1
    have h2 := (sub_toIocDiv_zsmul_mem_Ioc hp (-π) y).2
    have h4 : (toIocDiv hp (-π) y + 1 : ℤ) • (2 * π) ≤ (toIocDiv hp (-π) x) • (2 * π) :=
      zsmul_left_mono hp.le (by omega)
    rw [add_one_zsmul] at h4; linarith
  exact measurable_id.sub
    ((measurable_of_countable (fun n : ℤ ↦ n • (2 * π))).comp hdiv_mono.measurable)

private lemma abs_toIocMod_neg (x : ℝ) :
    |toIocMod (by positivity : (0 : ℝ) < 2 * π) (-π) (-x)| =
      |toIocMod (by positivity : (0 : ℝ) < 2 * π) (-π) x| := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  let y := toIocMod hp (-π) x
  have hy_mem : y ∈ Ioc (-π) π := by
    simpa [show -π + 2 * π = π by ring] using toIocMod_mem_Ioc hp (-π) x
  have hmod_neg : toIocMod hp (-π) (-x) = toIocMod hp (-π) (-y) :=
    (toIocMod_eq_toIocMod hp).2 ⟨toIocDiv hp (-π) x, by
      rw [show -y - -x = x - y by ring]; dsimp only [y]; rw [self_sub_toIocMod]⟩
  rw [hmod_neg]; change |toIocMod hp (-π) (-y)| = |y|
  rcases eq_or_lt_of_le hy_mem.2 with hy_eq | hy_lt
  · rw [hy_eq]; simp [show -π + 2 * π = π by ring, abs_of_pos Real.pi_pos]
  · rw [(toIocMod_eq_self hp).2 (by rw [show -π + 2 * π = π by ring]; exact
      ⟨by linarith [hy_mem.2], by linarith [hy_mem.1]⟩), abs_neg]

/-- The `2 * π`-periodic symmetric decreasing rearrangement of `f : ℝ → ℝ≥0∞` on `ℝ`,
obtained by taking `symmDecreasingRearr volume (Set.Ioo (-π) π) f` and extending
`2 * π`-periodically via `toIocMod`. -/
def periodicSymmDecreasingRearr (f : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  symmDecreasingRearr volume (Ioo (-π) π) f (toIocMod (by positivity : (0 : ℝ) < 2 * π) (-π) x)

/-- The `2 * π`-periodic symmetric decreasing rearrangement of a real-valued function
`f : ℝ → ℝ`, defined as
`(periodicSymmDecreasingRearr (fun y ↦ ENNReal.ofReal (f y)) x).toReal`. -/
def periodicSymmDecreasingRearrReal (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (periodicSymmDecreasingRearr (fun y ↦ ENNReal.ofReal (f y)) x).toReal

/-- Definitional unfolding of `MeasureTheory.periodicSymmDecreasingRearr`. -/
theorem periodicSymmDecreasingRearr_def (f : ℝ → ℝ≥0∞) : periodicSymmDecreasingRearr f = fun x ↦
    symmDecreasingRearr volume (Ioo (-π) π) f
      (toIocMod (by positivity : (0 : ℝ) < 2 * π) (-π) x) := rfl

/-- Pointwise evaluation of `MeasureTheory.periodicSymmDecreasingRearr`. -/
@[simp, grind =]
theorem periodicSymmDecreasingRearr_apply (f : ℝ → ℝ≥0∞) (x : ℝ) :
    periodicSymmDecreasingRearr f x = symmDecreasingRearr volume (Ioo (-π) π) f
      (toIocMod (by positivity : (0 : ℝ) < 2 * π) (-π) x) := rfl

/-- Definitional unfolding of `MeasureTheory.periodicSymmDecreasingRearrReal`. -/
theorem periodicSymmDecreasingRearrReal_def (f : ℝ → ℝ) : periodicSymmDecreasingRearrReal f =
    fun x ↦ (periodicSymmDecreasingRearr (fun y ↦ ENNReal.ofReal (f y)) x).toReal := rfl

/-- Pointwise evaluation of `MeasureTheory.periodicSymmDecreasingRearrReal`. -/
theorem periodicSymmDecreasingRearrReal_apply (f : ℝ → ℝ) (x : ℝ) :
    periodicSymmDecreasingRearrReal f x =
      (periodicSymmDecreasingRearr (fun y ↦ ENNReal.ofReal (f y)) x).toReal := rfl

/-- `periodicSymmDecreasingRearr f` is `2 * π`-periodic. -/
theorem periodicSymmDecreasingRearr_periodic (f : ℝ → ℝ≥0∞) :
    Function.Periodic (periodicSymmDecreasingRearr f) (2 * π) := fun x ↦ by
  simp only [periodicSymmDecreasingRearr_apply, toIocMod_add_right]

/-- `periodicSymmDecreasingRearrReal f` is `2 * π`-periodic. -/
theorem periodicSymmDecreasingRearrReal_periodic (f : ℝ → ℝ) :
    Function.Periodic (periodicSymmDecreasingRearrReal f) (2 * π) := fun x ↦ by
  simp only [periodicSymmDecreasingRearrReal_apply, periodicSymmDecreasingRearr_periodic _ x]

/-- On `Set.Ioc (-π) π`, `periodicSymmDecreasingRearr f` coincides with
`symmDecreasingRearr volume (Set.Ioo (-π) π) f`. -/
theorem periodicSymmDecreasingRearr_eq_of_mem_Ioc (f : ℝ → ℝ≥0∞) {x : ℝ} (hx : x ∈ Ioc (-π) π) :
    periodicSymmDecreasingRearr f x = symmDecreasingRearr volume (Ioo (-π) π) f x := by
  rw [periodicSymmDecreasingRearr_apply, (toIocMod_eq_self (by positivity : (0 : ℝ) < 2 * π)).2
    (by rwa [show -π + 2 * π = π by ring])]

/-- `periodicSymmDecreasingRearr f` is even everywhere on `ℝ`. -/
theorem periodicSymmDecreasingRearr_even (f : ℝ → ℝ≥0∞) (x : ℝ) :
    periodicSymmDecreasingRearr f (-x) = periodicSymmDecreasingRearr f x :=
  symmDecreasingRearr_eq_of_norm_eq volume (Ioo (-π) π) f (by simp [abs_toIocMod_neg x])

/-- `periodicSymmDecreasingRearrReal f` is even everywhere on `ℝ`. -/
theorem periodicSymmDecreasingRearrReal_even (f : ℝ → ℝ) (x : ℝ) :
    periodicSymmDecreasingRearrReal f (-x) = periodicSymmDecreasingRearrReal f x := by
  simp only [periodicSymmDecreasingRearrReal_apply, periodicSymmDecreasingRearr_even]

/-- `periodicSymmDecreasingRearr f` is antitone on `Set.Ioo 0 π`. -/
theorem periodicSymmDecreasingRearr_antitoneOn_Ioo_zero_pi (f : ℝ → ℝ≥0∞) :
    AntitoneOn (periodicSymmDecreasingRearr f) (Ioo 0 π) := fun x hx y hy hxy ↦ by
  rw [periodicSymmDecreasingRearr_eq_of_mem_Ioc f ⟨by linarith [hx.1, Real.pi_pos], hx.2.le⟩,
    periodicSymmDecreasingRearr_eq_of_mem_Ioc f ⟨by linarith [hy.1, Real.pi_pos], hy.2.le⟩]
  exact symmDecreasingRearr_le_of_norm_le volume (Ioo (-π) π) f
    (by simpa only [Real.norm_eq_abs, abs_of_pos hx.1, abs_of_pos hy.1] using hxy)

/-- `periodicSymmDecreasingRearrReal f` is antitone on `Set.Ioo 0 π` whenever
`periodicSymmDecreasingRearr (fun y ↦ ENNReal.ofReal (f y))` takes finite values on `(0, π)`. -/
theorem periodicSymmDecreasingRearrReal_antitoneOn_Ioo_zero_pi {f : ℝ → ℝ}
    (hfin : ∀ x ∈ Ioo 0 π, periodicSymmDecreasingRearr (fun y ↦ ENNReal.ofReal (f y)) x ≠ ∞) :
    AntitoneOn (periodicSymmDecreasingRearrReal f) (Ioo 0 π) := fun x hx _ hy hxy ↦
  ENNReal.toReal_mono (hfin x hx) (periodicSymmDecreasingRearr_antitoneOn_Ioo_zero_pi _ hx hy hxy)

/-- The symmetrized ball of `Set.Ioo (-π) π` with respect to Lebesgue measure is
`Set.Ioo (-π) π`. -/
theorem symmetrizedBall_Ioo_neg_pi_pi : symmetrizedBall volume (Ioo (-π) π) = Ioo (-π) π := by
  have hball : volume (ball (0 : ℝ) π) = volume (Ioo (-π) π) := by
    rw [Real.volume_ball, Real.volume_Ioo]; ring_nf
  rw [symmetrizedBall_eq_ball_of_measure_ball_eq volume hball, Real.ball_eq_Ioo, zero_sub, zero_add]

/-- Strict superlevel characterization of `periodicSymmDecreasingRearr f` on `Set.Ioo (-π) π`. -/
theorem lt_periodicSymmDecreasingRearr_iff_of_mem_Ioo {f : ℝ → ℝ≥0∞} {x : ℝ} (hx : x ∈ Ioo (-π) π)
    {t : ℝ≥0∞} : t < periodicSymmDecreasingRearr f x ↔
      ENNReal.ofReal (2 * |x|) < volume ({y | t < f y} ∩ Ioo (-π) π) := by
  rw [periodicSymmDecreasingRearr_eq_of_mem_Ioc f (Ioo_subset_Ioc_self hx),
    lt_symmDecreasingRearr_iff, Real.volume_ball, Real.norm_eq_abs]

/-- `periodicSymmDecreasingRearr f` is measurable on `ℝ`. -/
@[fun_prop] theorem measurable_periodicSymmDecreasingRearr (f : ℝ → ℝ≥0∞) :
    Measurable (periodicSymmDecreasingRearr f) :=
  (measurable_symmDecreasingRearr volume (Ioo (-π) π) f).comp measurable_toIocMod_two_pi

/-- `periodicSymmDecreasingRearrReal f` is measurable on `ℝ`. -/
@[fun_prop] theorem measurable_periodicSymmDecreasingRearrReal (f : ℝ → ℝ) :
    Measurable (periodicSymmDecreasingRearrReal f) :=
  ENNReal.measurable_toReal.comp (measurable_periodicSymmDecreasingRearr _)

/-- `periodicSymmDecreasingRearr f` is equimeasurable with `f` on `Set.Ioo (-π) π`. -/
theorem periodicSymmDecreasingRearr_equimeasurable_Ioo (f : ℝ → ℝ≥0∞) :
    Equimeasurable (periodicSymmDecreasingRearr f) (volume.restrict (Ioo (-π) π))
      f (volume.restrict (Ioo (-π) π)) := by
  have hae : symmDecreasingRearr volume (Ioo (-π) π) f =ᵐ[volume.restrict (Ioo (-π) π)]
      periodicSymmDecreasingRearr f := (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun _ hx ↦
    (periodicSymmDecreasingRearr_eq_of_mem_Ioc f (Ioo_subset_Ioc_self hx)).symm)
  have hbase := equimeasurable_symmDecreasingRearr (Ω := Ioo (-π) π) volume
    measurableSet_Ioo.nullMeasurableSet f
  rw [symmetrizedBall_Ioo_neg_pi_pi] at hbase; exact hbase.congr_ae hae .rfl

/-- Indicator formula for `periodicSymmDecreasingRearr` on `Set.Ioo (-π) π`:
for any set `A`, `periodicSymmDecreasingRearr (A.indicator (fun _ ↦ c))` coincides on
`Set.Ioo (-π) π` with `(Set.Ioo (-r) r).indicator (fun _ ↦ c)` where
`2 * r = (volume (A ∩ Set.Ioo (-π) π)).toReal`. -/
theorem periodicSymmDecreasingRearr_indicator_Ioo (A : Set ℝ) (c : ℝ≥0∞) {x : ℝ}
    (hx : x ∈ Ioo (-π) π) : periodicSymmDecreasingRearr (A.indicator fun _ ↦ c) x =
      (Ioo (-(volume (A ∩ Ioo (-π) π)).toReal / 2)
        ((volume (A ∩ Ioo (-π) π)).toReal / 2)).indicator (fun _ ↦ c) x := by
  rw [periodicSymmDecreasingRearr_eq_of_mem_Ioc _ (Ioo_subset_Ioc_self hx), symmDecreasingRearr_def]
  have hind : (Ioo (-π) π).indicator (A.indicator fun _ ↦ c) =
      (A ∩ Ioo (-π) π).indicator fun _ ↦ c := by
    ext y; by_cases hy1 : y ∈ A <;> by_cases hy2 : y ∈ Ioo (-π) π <;> simp [hy1, hy2]
  rw [hind, TauCeti.schwarzRearrangement_indicator, ← symmetrizedBall_def]
  have hfin : volume (A ∩ Ioo (-π) π) ≠ ∞ := ne_top_of_le_ne_top
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono inter_subset_right)
  have hball : volume (ball (0 : ℝ) ((volume (A ∩ Ioo (-π) π)).toReal / 2)) =
      volume (A ∩ Ioo (-π) π) := by
    rw [Real.volume_ball, mul_div_cancel₀ _ two_ne_zero, ENNReal.ofReal_toReal hfin]
  rw [symmetrizedBall_eq_ball_of_measure_ball_eq volume hball, Real.ball_eq_Ioo, zero_sub, zero_add,
    neg_div]

/-- `periodicSymmDecreasingRearr` depends only on the `volume.restrict (Ioo (-π) π)`-a.e. class
of `f`. -/
theorem periodicSymmDecreasingRearr_congr_ae_Ioo {f g : ℝ → ℝ≥0∞}
    (h : f =ᵐ[volume.restrict (Ioo (-π) π)] g) :
    periodicSymmDecreasingRearr f = periodicSymmDecreasingRearr g := by
  ext x; exact congrFun (symmDecreasingRearr_congr_ae_restrict volume
    measurableSet_Ioo.nullMeasurableSet h) _

/-- Order preservation of `periodicSymmDecreasingRearr` under `volume.restrict (Ioo (-π) π)`-a.e.
inequality. -/
theorem periodicSymmDecreasingRearr_mono_ae_Ioo {f g : ℝ → ℝ≥0∞}
    (h : f ≤ᵐ[volume.restrict (Ioo (-π) π)] g) :
    periodicSymmDecreasingRearr f ≤ periodicSymmDecreasingRearr g := fun _ ↦
  symmDecreasingRearr_mono_ae_restrict volume measurableSet_Ioo.nullMeasurableSet h _

end PeriodicSymmDecreasingRearr

/-! ### Periodic Shift Invariance and Circle Arc Kernel -/

section CircleKernel

private lemma Ioo_neg_pi_pi_ae_eq_Ioc : (Ioo (-π) π : Set ℝ) =ᵐ[volume] Ioc (-π) π :=
  ae_eq_set.2 ⟨measure_mono_null (fun _ hx ↦ hx.2 (Ioo_subset_Ioc_self hx.1)) measure_empty,
    measure_mono_null (t := {π}) (fun _ ⟨h1, h2⟩ ↦ le_antisymm h1.2 (by
      simp only [mem_Ioo, not_and_or, not_lt] at h2; exact h2.resolve_left (not_le.2 h1.1)))
      (measure_singleton π)⟩

/-- Translation invariance of `∫⁻` over `Set.Ioo (-π) π` for `2 * π`-periodic functions. -/
theorem lintegral_Ioo_add_of_periodic {F : ℝ → ℝ≥0∞} (hF : Function.Periodic F (2 * π))
    (a : ℝ) : ∫⁻ x in Ioo (-π) π, F (x + a) = ∫⁻ x in Ioo (-π) π, F x := by
  have h1 : ∀ c : ℝ, ∫⁻ x in Ioc c (c + 2 * π), F x =
      ∫⁻ x in Ioc (-π) (-π + 2 * π), F x := fun c ↦ by
    have : Fact ((0 : ℝ) < 2 * π) := ⟨by positivity⟩
    let Fbar : AddCircle (2 * π) → ℝ≥0∞ := hF.lift
    have hcomp : (fun x : ℝ ↦ Fbar x) = F := funext fun x ↦ hF.lift_coe x
    rw [← hcomp, AddCircle.lintegral_preimage (2 * π) c Fbar,
      AddCircle.lintegral_preimage (2 * π) (-π) Fbar]
  have hshift : ∫⁻ x in Ioc (-π) π, F (x + a) = ∫⁻ y in Ioc (-π + a) (-π + a + 2 * π), F y := by
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
      ← lintegral_add_right_eq_self (fun y ↦ (Ioc (-π + a) (-π + a + 2 * π)).indicator F y) a]
    refine lintegral_congr fun x ↦ ?_
    have hm : x + a ∈ Ioc (-π + a) (-π + a + 2 * π) ↔ x ∈ Ioc (-π) π := by
      simp only [mem_Ioc]; constructor <;> intro ⟨u, v⟩ <;> constructor <;> linarith
    simp only [Set.indicator, hm]
  rw [setLIntegral_congr Ioo_neg_pi_pi_ae_eq_Ioc, setLIntegral_congr Ioo_neg_pi_pi_ae_eq_Ioc,
    hshift, h1 (-π + a), show -π + 2 * π = π by ring]

/-- Reflection invariance of `∫⁻` over `Set.Ioo (-π) π`. -/
theorem lintegral_Ioo_neg {F : ℝ → ℝ≥0∞} :
    ∫⁻ x in Ioo (-π) π, F (-x) = ∫⁻ x in Ioo (-π) π, F x := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
    ← lintegral_neg_eq_self (μ := volume)]
  refine lintegral_congr fun x ↦ ?_
  have hm : -x ∈ Ioo (-π) π ↔ x ∈ Ioo (-π) π := by
    simp only [mem_Ioo]; constructor <;> intro ⟨u, v⟩ <;> constructor <;> linarith
  by_cases hx : x ∈ Ioo (-π) π <;> simp [hm, hx]

/-- The `2 * π`-periodic open arc of half-width `r` centered at `0` on `ℝ`:
`{z : ℝ | |toIocMod (2 * π) (-π) z| < r}`. -/
def circleArc (r : ℝ) : Set ℝ :=
  {z : ℝ | |toIocMod (by positivity : (0 : ℝ) < 2 * π) (-π) z| < r}

/-- Definitional unfolding of `MeasureTheory.circleArc`. -/
theorem circleArc_def (r : ℝ) :
    circleArc r = {z : ℝ | |toIocMod (by positivity : (0 : ℝ) < 2 * π) (-π) z| < r} := rfl

/-- Membership characterization for `MeasureTheory.circleArc`. -/
@[simp, grind =] theorem mem_circleArc_iff {r z : ℝ} :
    z ∈ circleArc r ↔ |toIocMod (by positivity : (0 : ℝ) < 2 * π) (-π) z| < r := Iff.rfl

/-- `circleArc r` is measurable. -/
@[measurability] theorem measurableSet_circleArc (r : ℝ) : MeasurableSet (circleArc r) :=
  measurableSet_lt (continuous_abs.measurable.comp measurable_toIocMod_two_pi) measurable_const

/-- `circleArc r` is `2 * π`-periodic. -/
theorem circleArc_add_two_pi (r z : ℝ) : z + 2 * π ∈ circleArc r ↔ z ∈ circleArc r := by
  simp [toIocMod_add_right]

/-- `circleArc r` is symmetric under negation. -/
theorem mem_circleArc_neg_iff {r z : ℝ} : -z ∈ circleArc r ↔ z ∈ circleArc r := by
  simp only [mem_circleArc_iff, abs_toIocMod_neg]

/-- On `Set.Ioo (-π) π`, for `r ≤ π`, `circleArc r ∩ Set.Ioo (-π) π = Set.Ioo (-r) r`. -/
theorem circleArc_inter_Ioo {r : ℝ} (hr : r ≤ π) : circleArc r ∩ Ioo (-π) π = Ioo (-r) r := by
  ext z; simp only [mem_inter_iff, mem_circleArc_iff, mem_Ioo]
  have hmod : ∀ w ∈ Ioo (-π) π, toIocMod (by positivity : (0 : ℝ) < 2 * π) (-π) w = w :=
    fun _ hw ↦ (toIocMod_eq_self (by positivity : (0 : ℝ) < 2 * π)).2
      (by rw [show -π + 2 * π = π by ring]; exact Ioo_subset_Ioc_self hw)
  refine ⟨fun ⟨hz, hzI⟩ ↦ by rwa [hmod z hzI, abs_lt] at hz, fun hz ↦ ?_⟩
  have hzI : z ∈ Ioo (-π) π := ⟨by linarith [hz.1, hr], by linarith [hz.2, hr]⟩
  exact ⟨by rw [hmod z hzI, abs_lt]; exact hz, hzI⟩

/-- The circle Riesz indicator pairing of two sets `A, B ⊆ ℝ` with arc kernel `circleArc r` on
`Set.Ioo (-π) π`. -/
def circleRieszSet (r : ℝ) (A B : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
    A.indicator 1 x * (circleArc r).indicator 1 (x - y) * B.indicator 1 y

/-- Definitional unfolding of `MeasureTheory.circleRieszSet`. -/
theorem circleRieszSet_def (r : ℝ) (A B : Set ℝ) : circleRieszSet r A B =
    ∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
      A.indicator 1 x * (circleArc r).indicator 1 (x - y) * B.indicator 1 y := rfl

/-- `circleRieszSet` depends only on the `volume.restrict (Ioo (-π) π)`-a.e. classes of `A, B`. -/
theorem circleRieszSet_congr_ae {r : ℝ} {A₁ A₂ B₁ B₂ : Set ℝ}
    (hA : A₁ ∩ Ioo (-π) π =ᵐ[volume] A₂ ∩ Ioo (-π) π)
    (hB : B₁ ∩ Ioo (-π) π =ᵐ[volume] B₂ ∩ Ioo (-π) π) :
    circleRieszSet r A₁ B₁ = circleRieszSet r A₂ B₂ := by
  have hind : ∀ {S₁ S₂ : Set ℝ}, S₁ ∩ Ioo (-π) π =ᵐ[volume] S₂ ∩ Ioo (-π) π →
      S₁.indicator (1 : ℝ → ℝ≥0∞) =ᵐ[volume.restrict (Ioo (-π) π)]
        S₂.indicator 1 := fun {S₁ S₂} hS ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hS] with z hzI hz
    have hiff : z ∈ S₁ ↔ z ∈ S₂ := by simpa [hzI, eq_iff_iff] using hz
    by_cases h : z ∈ S₁ <;> simp [h, hiff.1, mt hiff.2]
  simp only [circleRieszSet_def]
  refine lintegral_congr_ae ?_; filter_upwards [hind hA] with x hAx
  refine lintegral_congr_ae ?_; filter_upwards [hind hB] with y hBy; rw [hAx, hBy]

/-- `circleRieszSet` is monotone in `r`, `A`, and `B`. -/
theorem circleRieszSet_mono {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) {A₁ A₂ B₁ B₂ : Set ℝ}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) : circleRieszSet r₁ A₁ B₁ ≤ circleRieszSet r₂ A₂ B₂ :=
  lintegral_mono fun x ↦ lintegral_mono fun y ↦ mul_le_mul' (mul_le_mul'
    (Set.indicator_le_indicator_of_subset hA (fun _ ↦ zero_le) x)
    (Set.indicator_le_indicator_of_subset (fun _ hz ↦ lt_of_lt_of_le hz hr)
      (fun _ ↦ zero_le) (x - y)))
    (Set.indicator_le_indicator_of_subset hB (fun _ ↦ zero_le) y)

private lemma circleRieszSet_le_add_symmDiff {r : ℝ} {A₁ A₂ B₁ B₂ : Set ℝ}
    (hA₁m : MeasurableSet A₁) (hA₂m : MeasurableSet A₂)
    (hB₁m : MeasurableSet B₁) (hB₂m : MeasurableSet B₂) :
    circleRieszSet r A₁ B₁ ≤ circleRieszSet r A₂ B₂ +
      volume (A₁ ∆ A₂) * volume (Ioo (-π) π) + volume (B₁ ∆ B₂) * volume (Ioo (-π) π) := by
  have hm_A : Measurable ((A₁ \ A₂).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_const.indicator (hA₁m.diff hA₂m)
  have hm_B : Measurable ((B₁ \ B₂).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_const.indicator (hB₁m.diff hB₂m)
  have h1 : circleRieszSet r A₁ B₁ ≤ (∫⁻ x in Ioo (-π) π,
      (∫⁻ y in Ioo (-π) π, A₂.indicator (1 : ℝ → ℝ≥0∞) x *
        (circleArc r).indicator 1 (x - y) * B₂.indicator 1 y) +
        (A₁ \ A₂).indicator (1 : ℝ → ℝ≥0∞) x * volume (Ioo (-π) π)) +
      ∫⁻ _ in Ioo (-π) π, ∫⁻ y in Ioo (-π) π, (B₁ \ B₂).indicator (1 : ℝ → ℝ≥0∞) y := by
    rw [← lintegral_add_right _ measurable_const]
    refine setLIntegral_mono' measurableSet_Ioo fun x _ ↦ ?_
    calc (∫⁻ y in Ioo (-π) π, A₁.indicator (1 : ℝ → ℝ≥0∞) x *
          (circleArc r).indicator 1 (x - y) * B₁.indicator 1 y)
        ≤ ∫⁻ y in Ioo (-π) π, (A₂.indicator (1 : ℝ → ℝ≥0∞) x *
            (circleArc r).indicator 1 (x - y) * B₂.indicator 1 y +
            (A₁ \ A₂).indicator 1 x + (B₁ \ B₂).indicator 1 y) :=
          setLIntegral_mono' measurableSet_Ioo fun y _ ↦ by
            by_cases hx1 : x ∈ A₁ <;> by_cases hx2 : x ∈ A₂ <;> by_cases hy1 : y ∈ B₁
              <;> by_cases hy2 : y ∈ B₂ <;> by_cases hxy : x - y ∈ circleArc r
              <;> simp [hx1, hx2, hy1, hy2, hxy]
      _ = _ := by
        rw [lintegral_add_right _ hm_B, lintegral_add_right _ measurable_const, setLIntegral_const]
  rw [lintegral_add_right _ (hm_A.mul_const _)] at h1
  have hdiff : ∀ {S₁ S₂ : Set ℝ}, MeasurableSet S₁ → MeasurableSet S₂ →
      ∫⁻ z in Ioo (-π) π, (S₁ \ S₂).indicator (1 : ℝ → ℝ≥0∞) z ≤ volume (S₁ ∆ S₂) := by
    intro S₁ S₂ h1m h2m
    rw [lintegral_indicator_one (h1m.diff h2m), Measure.restrict_apply' measurableSet_Ioo]
    exact measure_mono (inter_subset_left.trans subset_union_left)
  exact h1.trans (add_le_add (add_le_add_right (by
    rw [lintegral_mul_const _ hm_A]; exact mul_le_mul_of_nonneg_right (hdiff hA₁m hA₂m) zero_le) _)
    (by rw [setLIntegral_const]; exact mul_le_mul_of_nonneg_right (hdiff hB₁m hB₂m) zero_le))

end CircleKernel

/-! ### Half-Circle Polarization on `2M` Equal Arcs of `(-π, π)` -/

section DiscretePolarization

private lemma lintegral_const_sub_eq_self (f : ℝ → ℝ≥0∞) (a : ℝ) :
    ∫⁻ u, f (a - u) = ∫⁻ u, f u := by
  calc ∫⁻ u, f (a - u) = ∫⁻ u, f (-(u - a)) := lintegral_congr fun _ ↦ by ring_nf
    _ = ∫⁻ v, f (-v) := lintegral_sub_right_eq_self (μ := volume) (fun v ↦ f (-v)) a
    _ = ∫⁻ v, f v := lintegral_neg_eq_self (μ := volume) _

private def arcDelta (M : ℕ) : ℝ := π / M

private lemma arcDelta_pos {M : ℕ} (hM : 0 < M) : 0 < arcDelta M :=
  div_pos Real.pi_pos (Nat.cast_pos.2 hM)

private lemma two_mul_nat_mul_arcDelta {M : ℕ} (hM : 0 < M) : (2 * M : ℝ) * arcDelta M = 2 * π := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'; rw [arcDelta]; field_simp

private def arcIoo (M : ℕ) (k : Fin (2 * M)) : Set ℝ :=
  Ioo (-π + (k : ℝ) * arcDelta M) (-π + ((k : ℝ) + 1) * arcDelta M)

private def arcMid (M : ℕ) (k : Fin (2 * M)) : ℝ := -π + ((k : ℝ) + 1 / 2) * arcDelta M

private def arcUnion (M : ℕ) (S : Finset (Fin (2 * M))) : Set ℝ := ⋃ k ∈ S, arcIoo M k

private lemma measurableSet_arcUnion (M : ℕ) (S : Finset (Fin (2 * M))) :
    MeasurableSet (arcUnion M S) := Finset.measurableSet_biUnion S fun _ _ ↦ measurableSet_Ioo

private lemma arcIoo_subset_Ioo {M : ℕ} (hM : 0 < M) (k : Fin (2 * M)) :
    arcIoo M k ⊆ Ioo (-π) π := fun _ hx ↦ by
  have hδ := arcDelta_pos hM; have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk1 : (k : ℝ) + 1 ≤ (2 * M : ℕ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
  have h2π : (2 * M : ℕ) * arcDelta M = 2 * π := by push_cast; exact two_mul_nat_mul_arcDelta hM
  exact ⟨by nlinarith [hx.1], by nlinarith [hx.2, h2π]⟩

private lemma arcIoo_disjoint {M : ℕ} (hM : 0 < M) :
    Pairwise fun i j : Fin (2 * M) ↦ Disjoint (arcIoo M i) (arcIoo M j) := fun i j hij ↦ by
  dsimp only; have hδ := arcDelta_pos hM; rw [Set.disjoint_left]; intro _ hxi hxj
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    nlinarith [hxi.2, hxj.1]
  · have : ((j : ℝ) + 1) ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    nlinarith [hxj.2, hxi.1]

private lemma volume_arcIoo (M : ℕ) (k : Fin (2 * M)) :
    volume (arcIoo M k) = ENNReal.ofReal (arcDelta M) := by
  rw [arcIoo, Real.volume_Ioo]; congr 1; ring

private lemma volume_arcUnion {M : ℕ} (hM : 0 < M) (S : Finset (Fin (2 * M))) :
    volume (arcUnion M S) = ENNReal.ofReal ((S.card : ℝ) * arcDelta M) := by
  rw [arcUnion, measure_biUnion_finset (fun _ _ _ _ hij ↦ arcIoo_disjoint hM hij)
    (fun _ _ ↦ measurableSet_Ioo)]
  simp_rw [volume_arcIoo M]
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

private def arcWeight (M : ℕ) (r : ℝ) (i j : Fin (2 * M)) : ℝ :=
  (∫⁻ x in arcIoo M i, ∫⁻ y in arcIoo M j, (circleArc r).indicator 1 (x - y)).toReal

private def arcPair (M : ℕ) (r : ℝ) (S T : Finset (Fin (2 * M))) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ T, arcWeight M r i j

private lemma lintegral_arcIoo_ne_top (M : ℕ) (r : ℝ) (i j : Fin (2 * M)) :
    (∫⁻ x in arcIoo M i, ∫⁻ y in arcIoo M j, (circleArc r).indicator 1 (x - y)) ≠ ∞ := by
  have hle : (∫⁻ x in arcIoo M i, ∫⁻ y in arcIoo M j, (circleArc r).indicator 1 (x - y)) ≤
      volume (arcIoo M i) * volume (arcIoo M j) :=
    (setLIntegral_mono' measurableSet_Ioo fun _ _ ↦ setLIntegral_mono' measurableSet_Ioo
      fun _ _ ↦ Set.indicator_le_self _ _ _).trans_eq (by
        simp only [Pi.one_apply, setLIntegral_const, one_mul, mul_comm]; rfl)
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by rw [volume_arcIoo]; exact ENNReal.ofReal_ne_top)
    (by rw [volume_arcIoo]; exact ENNReal.ofReal_ne_top)) hle

private lemma circleRieszSet_arcUnion {M : ℕ} (hM : 0 < M) (r : ℝ) (S T : Finset (Fin (2 * M))) :
    circleRieszSet r (arcUnion M S) (arcUnion M T) = ENNReal.ofReal (arcPair M r S T) := by
  have hsubS : arcUnion M S ⊆ Ioo (-π) π := Set.iUnion₂_subset fun k _ ↦ arcIoo_subset_Ioo hM k
  have hsubT : arcUnion M T ⊆ Ioo (-π) π := Set.iUnion₂_subset fun k _ ↦ arcIoo_subset_Ioo hM k
  have h1 : circleRieszSet r (arcUnion M S) (arcUnion M T) =
      ∫⁻ x in arcUnion M S, ∫⁻ y in arcUnion M T, (circleArc r).indicator 1 (x - y) := by
    rw [circleRieszSet_def]; simp_rw [show ∀ x : ℝ, (∫⁻ y in Ioo (-π) π,
        (arcUnion M S).indicator (1 : ℝ → ℝ≥0∞) x * (circleArc r).indicator 1 (x - y) *
          (arcUnion M T).indicator 1 y) = (arcUnion M S).indicator (fun z ↦
            ∫⁻ y in arcUnion M T, (circleArc r).indicator 1 (z - y)) x from fun x ↦ by
      rw [show (fun y ↦ (arcUnion M S).indicator (1 : ℝ → ℝ≥0∞) x *
          (circleArc r).indicator 1 (x - y) * (arcUnion M T).indicator 1 y) =
          (arcUnion M T).indicator (fun y ↦ (arcUnion M S).indicator 1 x *
            (circleArc r).indicator 1 (x - y)) by ext y; by_cases hy : y ∈ arcUnion M T <;>
          simp [hy], setLIntegral_indicator (measurableSet_arcUnion M T), inter_eq_left.2 hsubT]
      by_cases hx : x ∈ arcUnion M S <;> simp [hx]]
    rw [setLIntegral_indicator (measurableSet_arcUnion M S), inter_eq_left.2 hsubS]
  rw [h1, arcUnion, lintegral_biUnion_finset (fun _ _ _ _ hij ↦ arcIoo_disjoint hM hij)
    (fun _ _ ↦ measurableSet_Ioo), arcPair, ENNReal.ofReal_sum_of_nonneg
      (f := fun i ↦ ∑ j ∈ T, arcWeight M r i j) fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [show ∀ x : ℝ, (∫⁻ y in arcUnion M T, (circleArc r).indicator 1 (x - y)) =
      ∑ j ∈ T, ∫⁻ y in arcIoo M j, (circleArc r).indicator 1 (x - y) from fun x ↦ by
    rw [arcUnion, lintegral_biUnion_finset (fun _ _ _ _ hab ↦ arcIoo_disjoint hM hab)
      (fun _ _ ↦ measurableSet_Ioo)]]
  rw [lintegral_finsetSum' (f := fun j x ↦ ∫⁻ y in arcIoo M j, (circleArc r).indicator 1 (x - y))
    T (fun j _ ↦ (((measurable_const.indicator (measurableSet_circleArc r)).comp
      (measurable_fst.sub measurable_snd)).lintegral_prod_right').aemeasurable),
    ENNReal.ofReal_sum_of_nonneg (f := fun j ↦ arcWeight M r i j)
      fun _ _ ↦ ENNReal.toReal_nonneg]
  exact Finset.sum_congr rfl fun j _ ↦
    (ENNReal.ofReal_toReal (lintegral_arcIoo_ne_top M r i j)).symm

private def reflAxis (M : ℕ) (s : ℤ) : ℝ := -π + (s : ℝ) * (arcDelta M / 2)

private def reflectFin (M : ℕ) (hM : 0 < M) (s : ℤ) (k : Fin (2 * M)) : Fin (2 * M) :=
  ⟨((s - 1 - (k : ℤ)) % (2 * M : ℤ)).toNat, by
    have := Int.emod_lt_of_pos (s - 1 - (k : ℤ)) (by omega : (0 : ℤ) < 2 * M); omega⟩

private lemma reflectFin_involutive (M : ℕ) (hM : 0 < M) (s : ℤ) :
    Function.Involutive (reflectFin M hM s) := fun k ↦ by
  ext; simp only [reflectFin]
  rw [show (s - 1 - ((s - 1 - (k : ℤ)) % (2 * M : ℤ)).toNat) % (2 * M : ℤ) =
      (k : ℤ) % (2 * M : ℤ) by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.sub_emod, Int.emod_emod,
      ← Int.sub_emod]; ring_nf,
    Int.emod_eq_of_lt (Nat.cast_nonneg k) (by exact_mod_cast k.isLt), Int.toNat_natCast]

private lemma arcMid_sub_reflAxis_eq (M : ℕ) (s : ℤ) (k : Fin (2 * M)) :
    arcMid M k - reflAxis M s = ((2 * (k : ℤ) + 1 - s : ℤ) : ℝ) * (arcDelta M / 2) := by
  rw [arcMid, reflAxis]; push_cast; ring

private lemma reflectFin_cast_real {M : ℕ} (hM : 0 < M) (s : ℤ) (k : Fin (2 * M)) :
    (reflectFin M hM s k : ℝ) = (s : ℝ) - 1 - (k : ℝ) -
      (((s - 1 - (k : ℤ)) / (2 * M : ℤ) : ℤ) : ℝ) * (2 * (M : ℝ)) := by
  have hrefZ : ((reflectFin M hM s k : Fin (2 * M)) : ℤ) = (s - 1 - (k : ℤ)) % (2 * M : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hdiv := congrArg (Int.cast (R := ℝ)) (Int.mul_ediv_add_emod (s - 1 - (k : ℤ)) (2 * M : ℤ))
  have href := congrArg (Int.cast (R := ℝ)) hrefZ; push_cast at hdiv href; linarith

private lemma arcMid_reflectFin_sub_reflAxis {M : ℕ} (hM : 0 < M) (s : ℤ) (k : Fin (2 * M)) :
    arcMid M (reflectFin M hM s k) - reflAxis M s = -(arcMid M k - reflAxis M s) +
      ((-((s - 1 - (k : ℤ)) / (2 * M : ℤ)) : ℤ) : ℝ) * (2 * π) := by
  rw [arcMid_sub_reflAxis_eq, arcMid_sub_reflAxis_eq]; push_cast; rw [reflectFin_cast_real hM s k]
  linear_combination -(((s - 1 - (k : ℤ)) / (2 * M : ℤ) : ℤ) : ℝ) * two_mul_nat_mul_arcDelta hM

private lemma lintegral_arcIoo_reflectFin {M : ℕ} (hM : 0 < M) (s : ℤ) (j : Fin (2 * M))
    (g : ℝ → ℝ≥0∞) : ∫⁻ y in arcIoo M (reflectFin M hM s j), g y = ∫⁻ y in arcIoo M j,
      g (2 * reflAxis M s + (-((s - 1 - (j : ℤ)) / (2 * M : ℤ))) • (2 * π) - y) := by
  have hm_iff : ∀ x : ℝ, 2 * reflAxis M s + (-((s - 1 - (j : ℤ)) / (2 * M : ℤ))) • (2 * π) - x ∈
      arcIoo M (reflectFin M hM s j) ↔ x ∈ arcIoo M j := fun x ↦ by
    have hshift : 2 * reflAxis M s + (-((s - 1 - (j : ℤ)) / (2 * M : ℤ))) • (2 * π) - x =
        -2 * π + ((s : ℝ) - (((s - 1 - (j : ℤ)) / (2 * M : ℤ) : ℤ) : ℝ) *
          (2 * (M : ℝ))) * arcDelta M - x := by
      rw [reflAxis, zsmul_eq_mul, (two_mul_nat_mul_arcDelta hM).symm]; push_cast; ring
    simp only [arcIoo, mem_Ioo, hshift, reflectFin_cast_real hM s j]
    constructor <;> intro ⟨hlo, hhi⟩ <;> (ring_nf at hlo hhi ⊢; constructor <;> linarith)
  rw [← lintegral_indicator (by dsimp only [arcIoo]; exact measurableSet_Ioo),
    ← lintegral_indicator (by dsimp only [arcIoo]; exact measurableSet_Ioo),
    ← lintegral_const_sub_eq_self _
      (2 * reflAxis M s + (-((s - 1 - (j : ℤ)) / (2 * M : ℤ))) • (2 * π))]
  refine lintegral_congr fun y ↦ ?_; by_cases hy : y ∈ arcIoo M j
  · rw [Set.indicator_of_mem ((hm_iff y).2 hy), Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem (mt (hm_iff y).1 hy), Set.indicator_of_notMem hy]

private lemma arcWeight_reflectFin {M : ℕ} (hM : 0 < M) (r : ℝ) (s : ℤ) (i j : Fin (2 * M)) :
    arcWeight M r (reflectFin M hM s i) (reflectFin M hM s j) = arcWeight M r i j := by
  simp only [arcWeight]; congr 1; rw [lintegral_arcIoo_reflectFin hM s i]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
  rw [lintegral_arcIoo_reflectFin hM s j]
  refine setLIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
  have harc : (2 * reflAxis M s + (-((s - 1 - (i : ℤ)) / (2 * M : ℤ))) • (2 * π) - x) -
      (2 * reflAxis M s + (-((s - 1 - (j : ℤ)) / (2 * M : ℤ))) • (2 * π) - y) ∈
        circleArc r ↔ x - y ∈ circleArc r := by
    rw [show (2 * reflAxis M s + (-((s - 1 - (i : ℤ)) / (2 * M : ℤ))) • (2 * π) - x) -
        (2 * reflAxis M s + (-((s - 1 - (j : ℤ)) / (2 * M : ℤ))) • (2 * π) - y) = -(x - y) +
        (-((s - 1 - (i : ℤ)) / (2 * M : ℤ)) - (-((s - 1 - (j : ℤ)) / (2 * M : ℤ)))) • (2 * π)
        by rw [sub_smul]; ring, mem_circleArc_iff, toIocMod_add_zsmul, ← mem_circleArc_iff,
      mem_circleArc_neg_iff]
  by_cases hxy : x - y ∈ circleArc r
  · rw [Set.indicator_of_mem (harc.2 hxy), Set.indicator_of_mem hxy]; rfl
  · rw [Set.indicator_of_notMem (mt harc.1 hxy), Set.indicator_of_notMem hxy]

private def halfCircleFin (M : ℕ) (s : ℤ) : Finset (Fin (2 * M)) :=
  Finset.univ.filter fun k ↦ Real.sin (arcMid M k - reflAxis M s) < 0

private lemma reflectFin_eq_self_iff {M : ℕ} (hM : 0 < M) (s : ℤ) (k : Fin (2 * M)) :
    reflectFin M hM s k = k ↔ ((2 * (k : ℤ) + 1 - s) % (2 * M : ℤ) = 0) := by
  have hk_lt : (k : ℤ) < 2 * M := by exact_mod_cast k.isLt
  have hk_nn : (0 : ℤ) ≤ k := Nat.cast_nonneg k
  rw [Fin.ext_iff]; simp only [reflectFin]
  rw [← Int.ofNat_inj, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]; constructor
  · intro h; obtain ⟨t, ht⟩ := Int.dvd_iff_emod_eq_zero.2 (by
      rw [Int.sub_emod, h, Int.emod_eq_of_lt hk_nn hk_lt, sub_self, Int.zero_emod] :
      ((s - 1 - (k : ℤ)) - (k : ℤ)) % (2 * M : ℤ) = 0)
    exact Int.dvd_iff_emod_eq_zero.1 ⟨-t, by linarith⟩
  · intro h; obtain ⟨t, ht⟩ := Int.dvd_iff_emod_eq_zero.2 h
    have heq := Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.dvd_iff_emod_eq_zero.1
      ⟨-t, by linarith⟩ : ((s - 1 - (k : ℤ)) - (k : ℤ)) % (2 * M : ℤ) = 0)
    rwa [Int.emod_eq_of_lt hk_nn hk_lt] at heq

private lemma sin_arcMid_sub_reflAxis_ne_zero {M : ℕ} (hM : 0 < M) (s : ℤ)
    {k : Fin (2 * M)} (hk : reflectFin M hM s k ≠ k) :
    Real.sin (arcMid M k - reflAxis M s) ≠ 0 := by
  rw [arcMid_sub_reflAxis_eq, arcDelta, Real.sin_ne_zero_iff]; intro m hm
  have hpi := Real.pi_ne_zero; have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have h1 : ((2 * (k : ℤ) + 1 - s : ℤ) : ℝ) * (π / ((M : ℝ) * 2)) = (m : ℝ) * π := by
    rw [← div_div]; exact hm.symm
  have heqZ : (2 * (k : ℤ) + 1 - s) = m * (2 * M) := by
    exact_mod_cast (show ((2 * (k : ℤ) + 1 - s : ℤ) : ℝ) = ((m * (2 * (M : ℤ)) : ℤ) : ℝ) by
      push_cast at h1 ⊢; field_simp at h1; linarith)
  exact hk ((reflectFin_eq_self_iff hM s k).2 (Int.dvd_iff_emod_eq_zero.1 ⟨m, by linarith⟩))

private lemma sin_arcMid_reflectFin {M : ℕ} (hM : 0 < M) (s : ℤ) (k : Fin (2 * M)) :
    Real.sin (arcMid M (reflectFin M hM s k) - reflAxis M s) =
      -Real.sin (arcMid M k - reflAxis M s) := by
  rw [arcMid_reflectFin_sub_reflAxis hM s k, Real.sin_add_int_mul_two_pi, Real.sin_neg]

private lemma sin_neg_on_arcIoo_of_mem_halfCircleFin {M : ℕ} (hM : 0 < M) (s : ℤ)
    {k : Fin (2 * M)} (hk : k ∈ halfCircleFin M s) {x : ℝ} (hx : x ∈ arcIoo M k) :
    Real.sin (x - reflAxis M s) < 0 := by
  simp only [halfCircleFin, Finset.mem_filter, Finset.mem_univ, true_and] at hk
  have hne : reflectFin M hM s k ≠ k := fun heq ↦ by
    have hs := sin_arcMid_reflectFin hM s k; rw [heq] at hs; linarith
  have hcont : ContinuousOn (fun t ↦ Real.sin (t - reflAxis M s))
      (Icc (arcMid M k) x ∪ Icc x (arcMid M k)) :=
    (Real.continuous_sin.comp (continuous_id.sub continuous_const)).continuousOn
  have hnz : ∀ t ∈ arcIoo M k, Real.sin (t - reflAxis M s) ≠ 0 := fun t ht ↦ by
    rw [Real.sin_ne_zero_iff]; intro m hm; have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    have ht1 := ht.1; have ht2 := ht.2
    simp only [arcDelta] at ht1 ht2; simp only [reflAxis, arcDelta] at hm
    have hlo : 2 * (k : ℤ) - s < 2 * (M : ℤ) * m := by
      exact_mod_cast lt_of_mul_lt_mul_right (show ((2 * (k : ℤ) - s : ℤ) : ℝ) * π <
        ((2 * (M : ℤ) * m : ℤ) : ℝ) * π by push_cast; field_simp at ht1 hm; nlinarith [Real.pi_pos])
        Real.pi_pos.le
    have hhi : 2 * (M : ℤ) * m < 2 * (k : ℤ) + 2 - s := by
      exact_mod_cast lt_of_mul_lt_mul_right (show ((2 * (M : ℤ) * m : ℤ) : ℝ) * π <
        ((2 * (k : ℤ) + 2 - s : ℤ) : ℝ) * π by
        push_cast; field_simp at ht2 hm; nlinarith [Real.pi_pos]) Real.pi_pos.le
    exact hne ((reflectFin_eq_self_iff hM s k).2 (Int.dvd_iff_emod_eq_zero.1 ⟨m, by omega⟩))
  have hmid_mem : arcMid M k ∈ arcIoo M k :=
    have hδ := arcDelta_pos hM; ⟨by dsimp [arcMid]; linarith, by dsimp [arcMid]; linarith⟩
  by_contra hge; push Not at hge
  rcases le_total (arcMid M k) x with hmx | hxm
  · obtain ⟨t, hm, hz⟩ := intermediate_value_Icc hmx (hcont.mono subset_union_left) ⟨hk.le, hge⟩
    exact hnz t ⟨lt_of_lt_of_le hmid_mem.1 hm.1, lt_of_le_of_lt hm.2 hx.2⟩ hz
  · obtain ⟨t, hm, hz⟩ := intermediate_value_Icc' hxm (hcont.mono subset_union_right) ⟨hk.le, hge⟩
    exact hnz t ⟨lt_of_lt_of_le hx.1 hm.1, lt_of_le_of_lt hm.2 hmid_mem.2⟩ hz

private lemma arcWeight_reflect_le {M : ℕ} (hM : 0 < M) (r : ℝ) (s : ℤ)
    {i j : Fin (2 * M)} (hi : i ∈ halfCircleFin M s) (hj : j ∈ halfCircleFin M s) :
    arcWeight M r i (reflectFin M hM s j) ≤ arcWeight M r i j := by
  refine ENNReal.toReal_mono (lintegral_arcIoo_ne_top M r i j) ?_
  let qj : ℤ := -((s - 1 - (j : ℤ)) / (2 * M : ℤ)); let θ₀ := reflAxis M s
  refine setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ?_
  rw [lintegral_arcIoo_reflectFin hM s j]; refine setLIntegral_mono' measurableSet_Ioo fun y hy ↦ ?_
  by_cases harc : x - (2 * θ₀ + qj • (2 * π) - y) ∈ circleArc r
  · rw [Set.indicator_of_mem harc]
    have hcos_lt : Real.cos (x - (2 * θ₀ + qj • (2 * π) - y)) < Real.cos (x - y) := by
      rw [show x - (2 * θ₀ + qj • (2 * π) - y) = (x - θ₀) + (y - θ₀) - (qj : ℝ) * (2 * π) by
          rw [zsmul_eq_mul]; ring, Real.cos_sub_int_mul_two_pi,
        show x - y = (x - θ₀) - (y - θ₀) by ring, Real.cos_sub, Real.cos_add]
      nlinarith [mul_pos_of_neg_of_neg (sin_neg_on_arcIoo_of_mem_halfCircleFin hM s hi hx)
        (sin_neg_on_arcIoo_of_mem_halfCircleFin hM s hj hy)]
    have hp : (0 : ℝ) < 2 * π := by positivity
    have hmem_Icc : ∀ z : ℝ, |toIocMod hp (-π) z| ∈ Icc 0 π := fun z ↦ by
      have h := toIocMod_mem_Ioc hp (-π) z; rw [show -π + 2 * π = π by ring] at h
      exact ⟨abs_nonneg _, abs_le.2 ⟨h.1.le, h.2⟩⟩
    have hcos_eq : ∀ z : ℝ, Real.cos |toIocMod hp (-π) z| = Real.cos z := fun z ↦ by
      rw [Real.cos_abs]; conv_rhs => rw [← toIocMod_add_toIocDiv_zsmul hp (-π) z]
      simp_rw [zsmul_eq_mul, Real.cos_add_int_mul_two_pi]
    have hlt_abs : |toIocMod hp (-π) (x - y)| <
        |toIocMod hp (-π) (x - (2 * θ₀ + qj • (2 * π) - y))| := by
      by_contra hle; push Not at hle
      have hltc : Real.cos |toIocMod hp (-π) (x - (2 * θ₀ + qj • (2 * π) - y))| <
          Real.cos |toIocMod hp (-π) (x - y)| := by rwa [hcos_eq, hcos_eq]
      exact hltc.not_ge (Real.strictAntiOn_cos.antitoneOn (hmem_Icc _) (hmem_Icc _) hle)
    rw [Set.indicator_of_mem (lt_trans hlt_abs (mem_circleArc_iff.1 harc))]; exact le_rfl
  · rw [Set.indicator_of_notMem harc]; exact zero_le

private def indFin (M : ℕ) (U : Finset (Fin (2 * M))) (k : Fin (2 * M)) : ℝ :=
  if k ∈ U then 1 else 0

private def polarizeFin (M : ℕ) (hM : 0 < M) (s : ℤ) (U : Finset (Fin (2 * M))) :
    Finset (Fin (2 * M)) := Finset.univ.filter fun k ↦ if reflectFin M hM s k = k then k ∈ U
  else if k ∈ halfCircleFin M s then (k ∈ U ∨ reflectFin M hM s k ∈ U)
  else (k ∈ U ∧ reflectFin M hM s k ∈ U)

private lemma mem_halfCircleFin_reflectFin_iff {M : ℕ} (hM : 0 < M) (s : ℤ)
    {k : Fin (2 * M)} (hk : reflectFin M hM s k ≠ k) :
    reflectFin M hM s k ∈ halfCircleFin M s ↔ k ∉ halfCircleFin M s := by
  simp only [halfCircleFin, Finset.mem_filter, Finset.mem_univ, true_and,
    sin_arcMid_reflectFin hM s k, not_lt]
  have hnz := sin_arcMid_sub_reflAxis_ne_zero hM s hk
  exact ⟨fun h ↦ by linarith, fun h ↦ neg_lt_zero.2 (lt_of_le_of_ne h hnz.symm)⟩

private lemma indFin_polarizeFin_half {M : ℕ} (hM : 0 < M) (s : ℤ)
    (U : Finset (Fin (2 * M))) {k : Fin (2 * M)} (hne : reflectFin M hM s k ≠ k) :
    (k ∈ halfCircleFin M s → indFin M (polarizeFin M hM s U) k =
      max (indFin M U k) (indFin M U (reflectFin M hM s k))) ∧
    (k ∉ halfCircleFin M s → indFin M (polarizeFin M hM s U) k =
      min (indFin M U k) (indFin M U (reflectFin M hM s k))) := by
  constructor <;> intro hk <;> simp only [indFin, polarizeFin, Finset.mem_filter, Finset.mem_univ,
    true_and, hne, hk, ↓reduceIte] <;> by_cases a : k ∈ U <;>
    by_cases b : reflectFin M hM s k ∈ U <;> simp [a, b]

private lemma indFin_polarizeFin_eq {M : ℕ} (hM : 0 < M) (s : ℤ) (U : Finset (Fin (2 * M)))
    (k : Fin (2 * M)) : indFin M (polarizeFin M hM s U) k +
      indFin M (polarizeFin M hM s U) (reflectFin M hM s k) =
      indFin M U k + indFin M U (reflectFin M hM s k) := by
  by_cases hfix : reflectFin M hM s k = k
  · simp [indFin, polarizeFin, hfix]
  · have hinv := reflectFin_involutive M hM s k
    have hne' : reflectFin M hM s (reflectFin M hM s k) ≠ reflectFin M hM s k := by
      rw [hinv]; exact Ne.symm hfix
    by_cases hkH : k ∈ halfCircleFin M s
    · rw [(indFin_polarizeFin_half hM s U hfix).1 hkH, (indFin_polarizeFin_half hM s U hne').2
        (mt (mem_halfCircleFin_reflectFin_iff hM s hfix).1 (not_not.2 hkH)), hinv, min_comm,
        max_add_min]
    · rw [(indFin_polarizeFin_half hM s U hfix).2 hkH, (indFin_polarizeFin_half hM s U hne').1
        ((mem_halfCircleFin_reflectFin_iff hM s hfix).2 hkH), hinv, max_comm, min_add_max]

private lemma sum_reflectFin_eq {M : ℕ} (hM : 0 < M) (s : ℤ) (f : Fin (2 * M) → ℝ) :
    ∑ k : Fin (2 * M), f (reflectFin M hM s k) = ∑ k : Fin (2 * M), f k :=
  Finset.sum_bij (fun k _ ↦ reflectFin M hM s k) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ by
      have h' := congrArg (reflectFin M hM s) h
      rwa [reflectFin_involutive, reflectFin_involutive] at h')
    (fun b _ ↦ ⟨reflectFin M hM s b, Finset.mem_univ _, reflectFin_involutive M hM s b⟩)
    fun _ _ ↦ rfl

private lemma card_polarizeFin {M : ℕ} (hM : 0 < M) (s : ℤ) (U : Finset (Fin (2 * M))) :
    (polarizeFin M hM s U).card = U.card := by
  have hsum : ∀ V : Finset (Fin (2 * M)), (2 : ℝ) * (V.card : ℝ) =
      ∑ k, (indFin M V k + indFin M V (reflectFin M hM s k)) := fun V ↦ by
    have hV : (V.card : ℝ) = ∑ k, indFin M V k := by simp [indFin, Finset.sum_ite_mem]
    rw [Finset.sum_add_distrib, sum_reflectFin_eq hM s (indFin M V), ← hV]; ring
  have h_eq : (∑ k, (indFin M (polarizeFin M hM s U) k +
      indFin M (polarizeFin M hM s U) (reflectFin M hM s k))) =
      ∑ k, (indFin M U k + indFin M U (reflectFin M hM s k)) :=
    Finset.sum_congr rfl fun k _ ↦ indFin_polarizeFin_eq hM s U k
  exact_mod_cast (by linarith [hsum (polarizeFin M hM s U), hsum U, h_eq] :
    ((polarizeFin M hM s U).card : ℝ) = (U.card : ℝ))

private lemma arcPair_le_polarizeFin {M : ℕ} (hM : 0 < M) (r : ℝ) (s : ℤ)
    (S T : Finset (Fin (2 * M))) :
    arcPair M r S T ≤ arcPair M r (polarizeFin M hM s S) (polarizeFin M hM s T) := by
  let S' := polarizeFin M hM s S; let T' := polarizeFin M hM s T
  let σ := reflectFin M hM s; let w := arcWeight M r
  have hw_symm : ∀ a b, w (σ a) b = w a (σ b) := fun a b ↦ by
    simpa [σ, w, reflectFin_involutive M hM s a] using (arcWeight_reflectFin hM r s (σ a) b).symm
  have hpair : ∀ A B : Finset (Fin (2 * M)), 4 * arcPair M r A B = ∑ i, ∑ j,
      ((indFin M A i * indFin M B j + indFin M A (σ i) * indFin M B (σ j)) * w i j +
        (indFin M A (σ i) * indFin M B j + indFin M A i * indFin M B (σ j)) * w i (σ j)) :=
    fun A B ↦ by
      rw [show arcPair M r A B = ∑ i, ∑ j, indFin M A i * indFin M B j * w i j from by
        simp [indFin, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_mem, arcPair, w]]
      have hsum4 : ∀ F : Fin (2 * M) → Fin (2 * M) → ℝ, 4 * ∑ i, ∑ j, F i j =
          ∑ i, ∑ j, (F i j + F (σ i) j + F i (σ j) + F (σ i) (σ j)) := fun F ↦ by
        have h1 : (∑ i, ∑ j, F (σ i) j) = ∑ i, ∑ j, F i j :=
          sum_reflectFin_eq hM s fun i ↦ ∑ j, F i j
        have h2 : (∑ i, ∑ j, F i (σ j)) = ∑ i, ∑ j, F i j :=
          Finset.sum_congr rfl fun i _ ↦ sum_reflectFin_eq hM s (F i)
        have h3 : (∑ i, ∑ j, F (σ i) (σ j)) = ∑ i, ∑ j, F i j := by
          rw [show (∑ i, ∑ j, F (σ i) (σ j)) = ∑ i, ∑ j, F i (σ j) from
            sum_reflectFin_eq hM s fun i ↦ ∑ j, F i (σ j), h2]
        simp only [Finset.sum_add_distrib, h1, h2, h3]; ring
      rw [hsum4]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show w (σ i) (σ j) = w i j from arcWeight_reflectFin hM r s i j, hw_symm i j]; ring
  suffices h : 4 * arcPair M r S T ≤ 4 * arcPair M r S' T' by linarith
  rw [hpair S T, hpair S' T']; refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hS_sum := indFin_polarizeFin_eq hM s S i; have hT_sum := indFin_polarizeFin_eq hM s T j
  have hdiff_eq : ((indFin M S' i * indFin M T' j + indFin M S' (σ i) * indFin M T' (σ j)) *
        w i j + (indFin M S' (σ i) * indFin M T' j + indFin M S' i * indFin M T' (σ j)) *
        w i (σ j)) - ((indFin M S i * indFin M T j + indFin M S (σ i) * indFin M T (σ j)) *
        w i j + (indFin M S (σ i) * indFin M T j + indFin M S i * indFin M T (σ j)) *
        w i (σ j)) = ((indFin M S' i * indFin M T' j + indFin M S' (σ i) * indFin M T' (σ j)) -
        (indFin M S i * indFin M T j + indFin M S (σ i) * indFin M T (σ j))) *
        (w i j - w i (σ j)) := by
    linear_combination (w i (σ j)) * (congrArg₂ (· * ·) hS_sum hT_sum :
      (indFin M S' i + indFin M S' (σ i)) * (indFin M T' j + indFin M T' (σ j)) =
      (indFin M S i + indFin M S (σ i)) * (indFin M T j + indFin M T (σ j)))
  rw [← sub_nonneg, hdiff_eq]
  have hinv_i : σ (σ i) = i := reflectFin_involutive M hM s i
  have hinv_j : σ (σ j) = j := reflectFin_involutive M hM s j
  by_cases hfi : σ i = i
  · have h1 : indFin M S' i = indFin M S i := by simp [S', indFin, polarizeFin, σ, hfi]
    rw [show indFin M S' i * indFin M T' j + indFin M S' (σ i) * indFin M T' (σ j) -
      (indFin M S i * indFin M T j + indFin M S (σ i) * indFin M T (σ j)) = 0 by
      rw [hfi, h1]; linear_combination indFin M S i * hT_sum, zero_mul]
  by_cases hfj : σ j = j
  · have h1 : indFin M T' j = indFin M T j := by simp [T', indFin, polarizeFin, σ, hfj]
    rw [show indFin M S' i * indFin M T' j + indFin M S' (σ i) * indFin M T' (σ j) -
      (indFin M S i * indFin M T j + indFin M S (σ i) * indFin M T (σ j)) = 0 by
      rw [hfj, h1]; linear_combination indFin M T j * hS_sum, zero_mul]
  have hrearr : ∀ a b c d : ℝ, a * c + b * d ≤ max a b * max c d + min a b * min c d ∧
      max a b * min c d + min a b * max c d ≤ a * c + b * d := fun a b c d ↦
    ⟨by rcases le_total a b with _ | _ <;> rcases le_total c d with _ | _ <;>
        simp_all <;> nlinarith,
     by rcases le_total a b with _ | _ <;> rcases le_total c d with _ | _ <;>
        simp_all <;> nlinarith⟩
  have hpin : ∀ (U : Finset (Fin (2 * M))) {k : Fin (2 * M)}, σ k ≠ k → σ (σ k) = k →
      (k ∈ halfCircleFin M s → indFin M (polarizeFin M hM s U) k =
        max (indFin M U k) (indFin M U (σ k)) ∧ indFin M (polarizeFin M hM s U) (σ k) =
        min (indFin M U k) (indFin M U (σ k))) ∧ (k ∉ halfCircleFin M s →
        indFin M (polarizeFin M hM s U) k = min (indFin M U k) (indFin M U (σ k)) ∧
        indFin M (polarizeFin M hM s U) (σ k) = max (indFin M U k) (indFin M U (σ k))) :=
    fun U {k} hk hkk ↦ have hk' : σ (σ k) ≠ σ k := by rw [hkk]; exact Ne.symm hk
    ⟨fun hkH ↦ ⟨(indFin_polarizeFin_half hM s U hk).1 hkH, by
      rw [(indFin_polarizeFin_half hM s U hk').2
        (mt (mem_halfCircleFin_reflectFin_iff hM s hk).1 (not_not.2 hkH))]
      change min (indFin M U (σ k)) (indFin M U (σ (σ k))) = _; rw [hkk, min_comm]⟩,
     fun hkH ↦ ⟨(indFin_polarizeFin_half hM s U hk).2 hkH, by
      rw [(indFin_polarizeFin_half hM s U hk').1 ((mem_halfCircleFin_reflectFin_iff hM s hk).2 hkH)]
      change max (indFin M U (σ k)) (indFin M U (σ (σ k))) = _; rw [hkk, max_comm]⟩⟩
  have hS_pair := hpin S hfi hinv_i; have hT_pair := hpin T hfj hinv_j
  have hw2 : w (σ i) (σ j) = w i j := arcWeight_reflectFin hM r s i j
  by_cases hiH : i ∈ halfCircleFin M s <;> by_cases hjH : j ∈ halfCircleFin M s
  · rw [(hS_pair.1 hiH).1, (hS_pair.1 hiH).2, (hT_pair.1 hjH).1, (hT_pair.1 hjH).2]
    exact mul_nonneg (sub_nonneg.2 (hrearr _ _ _ _).1)
      (sub_nonneg.2 (arcWeight_reflect_le hM r s hiH hjH))
  · rw [(hS_pair.1 hiH).1, (hS_pair.1 hiH).2, (hT_pair.2 hjH).1, (hT_pair.2 hjH).2]
    have h1 := arcWeight_reflect_le hM r s hiH ((mem_halfCircleFin_reflectFin_iff hM s hfj).2 hjH)
    rw [show reflectFin M hM s (reflectFin M hM s j) = j from hinv_j] at h1
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hrearr _ _ _ _).2) (sub_nonpos.2 h1)
  · rw [(hS_pair.2 hiH).1, (hS_pair.2 hiH).2, (hT_pair.1 hjH).1, (hT_pair.1 hjH).2]
    have h1 := arcWeight_reflect_le hM r s ((mem_halfCircleFin_reflectFin_iff hM s hfi).2 hiH) hjH
    change w (σ i) (σ j) ≤ w (σ i) j at h1; rw [hw2, hw_symm i j] at h1
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (by linarith [(hrearr (indFin M S i)
      (indFin M S (σ i)) (indFin M T j) (indFin M T (σ j))).2])) (sub_nonpos.2 h1)
  · rw [(hS_pair.2 hiH).1, (hS_pair.2 hiH).2, (hT_pair.2 hjH).1, (hT_pair.2 hjH).2]
    have h1 := arcWeight_reflect_le hM r s ((mem_halfCircleFin_reflectFin_iff hM s hfi).2 hiH)
      ((mem_halfCircleFin_reflectFin_iff hM s hfj).2 hjH)
    change w (σ i) (σ (σ j)) ≤ w (σ i) (σ j) at h1; rw [hinv_j, hw_symm i j, hw2] at h1
    exact mul_nonneg (sub_nonneg.2 (by linarith [(hrearr (indFin M S i) (indFin M S (σ i))
      (indFin M T j) (indFin M T (σ j))).1])) (sub_nonneg.2 h1)

private def cosMoment (M : ℕ) (U : Finset (Fin (2 * M))) : ℝ := ∑ k ∈ U, Real.cos (arcMid M k)

private lemma cos_arcMid_sub_cos_reflectFin {M : ℕ} (hM : 0 < M) (s : ℤ) (k : Fin (2 * M)) :
    Real.cos (arcMid M k) - Real.cos (arcMid M (reflectFin M hM s k)) =
      -2 * Real.sin (reflAxis M s) * Real.sin (arcMid M k - reflAxis M s) := by
  have hdiff : arcMid M (reflectFin M hM s k) = (reflAxis M s - (arcMid M k - reflAxis M s)) +
      ((-((s - 1 - (k : ℤ)) / (2 * M : ℤ)) : ℤ) : ℝ) * (2 * π) := by
    linarith [arcMid_reflectFin_sub_reflAxis hM s k]
  rw [hdiff, Real.cos_add_int_mul_two_pi, Real.cos_sub]
  conv_lhs => rw [show arcMid M k = reflAxis M s + (arcMid M k - reflAxis M s) by ring,
    Real.cos_add]
  ring_nf

private lemma sin_reflAxis_pos {M : ℕ} (hM : 0 < M) {s : ℤ}
    (hs1 : 2 * (M : ℤ) < s) (hs2 : s < 4 * (M : ℤ)) : 0 < Real.sin (reflAxis M s) := by
  have h2π := two_mul_nat_mul_arcDelta hM; have hs1R : (2 * (M : ℝ)) < s := by exact_mod_cast hs1
  have hs2R : (s : ℝ) < 4 * (M : ℝ) := by exact_mod_cast hs2
  exact Real.sin_pos_of_pos_of_lt_pi
    (by rw [reflAxis, show (-π : ℝ) = -(2 * M : ℝ) * (arcDelta M / 2) by linarith]
        nlinarith [arcDelta_pos hM])
    (by rw [reflAxis, show (π : ℝ) = -(2 * M : ℝ) * (arcDelta M / 2) +
          (4 * M : ℝ) * (arcDelta M / 2) by linarith]; nlinarith [arcDelta_pos hM])

private lemma cosMoment_le_polarizeFin {M : ℕ} (hM : 0 < M) {s : ℤ}
    (hs1 : 2 * (M : ℤ) < s) (hs2 : s < 4 * (M : ℤ)) (U : Finset (Fin (2 * M))) :
    cosMoment M U ≤ cosMoment M (polarizeFin M hM s U) ∧
      (polarizeFin M hM s U ≠ U → cosMoment M U < cosMoment M (polarizeFin M hM s U)) := by
  let U' := polarizeFin M hM s U; let σ := reflectFin M hM s
  have hsin_pos := sin_reflAxis_pos hM hs1 hs2
  have hcos_eq : ∀ V : Finset (Fin (2 * M)), cosMoment M V = ∑ k, indFin M V k *
      Real.cos (arcMid M k) := fun V ↦ by simp [cosMoment, indFin, Finset.sum_ite_mem]
  have h2diff : 2 * (cosMoment M U' - cosMoment M U) = ∑ k, (indFin M U' k - indFin M U k) *
      (Real.cos (arcMid M k) - Real.cos (arcMid M (σ k))) := by
    rw [hcos_eq U', hcos_eq U, ← Finset.sum_sub_distrib, show (∑ i, (indFin M U' i *
        Real.cos (arcMid M i) - indFin M U i * Real.cos (arcMid M i))) =
        ∑ k, (indFin M U' k - indFin M U k) * Real.cos (arcMid M k) from
      Finset.sum_congr rfl fun _ _ ↦ by ring, two_mul]
    nth_rw 2 [← sum_reflectFin_eq hM s fun k ↦
      (indFin M U' k - indFin M U k) * Real.cos (arcMid M k)]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show indFin M U' (σ k) - indFin M U (σ k) = -(indFin M U' k - indFin M U k) by
      linarith [indFin_polarizeFin_eq hM s U k]]; ring
  have hpt : ∀ k, 0 ≤ (indFin M U' k - indFin M U k) *
      (Real.cos (arcMid M k) - Real.cos (arcMid M (σ k))) ∧
      (indFin M U' k ≠ indFin M U k → 0 < (indFin M U' k - indFin M U k) *
        (Real.cos (arcMid M k) - Real.cos (arcMid M (σ k)))) := fun k ↦ by
    rw [cos_arcMid_sub_cos_reflectFin hM s k]
    by_cases hfix : σ k = k
    · rw [show indFin M U' k = indFin M U k by simp [U', indFin, polarizeFin, σ, hfix]]
      exact ⟨by ring_nf; exact le_rfl, fun hne ↦ absurd rfl hne⟩
    · by_cases hkH : k ∈ halfCircleFin M s
      · have hsin : Real.sin (arcMid M k - reflAxis M s) < 0 := by simpa [halfCircleFin] using hkH
        have hd : 0 ≤ indFin M U' k - indFin M U k := by
          rw [(indFin_polarizeFin_half hM s U hfix).1 hkH]; exact sub_nonneg.2 (le_max_left _ _)
        exact ⟨mul_nonneg hd (by nlinarith [mul_neg_of_pos_of_neg hsin_pos hsin]), fun hne ↦
          mul_pos (lt_of_le_of_ne hd (sub_ne_zero.2 hne).symm)
            (by nlinarith [mul_neg_of_pos_of_neg hsin_pos hsin])⟩
      · have hsin : 0 < Real.sin (arcMid M k - reflAxis M s) := lt_of_le_of_ne
          (by simpa [halfCircleFin] using hkH) (sin_arcMid_sub_reflAxis_ne_zero hM s hfix).symm
        have hd : indFin M U' k - indFin M U k ≤ 0 := by
          rw [(indFin_polarizeFin_half hM s U hfix).2 hkH]; exact sub_nonpos.2 (min_le_left _ _)
        exact ⟨mul_nonneg_of_nonpos_of_nonpos hd (by nlinarith [mul_pos hsin_pos hsin]), fun hne ↦
          mul_pos_of_neg_of_neg (lt_of_le_of_ne hd (sub_ne_zero.2 hne))
            (by nlinarith [mul_pos hsin_pos hsin])⟩
  refine ⟨by have : 0 ≤ 2 * (cosMoment M U' - cosMoment M U) :=
      h2diff.symm ▸ Finset.sum_nonneg fun k _ ↦ (hpt k).1; linarith, fun hne ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k, ¬ (k ∈ U' ↔ k ∈ U) := by
    by_contra hall; push Not at hall; exact hne (Finset.ext hall)
  have hne0 : indFin M U' k₀ ≠ indFin M U k₀ := by
    dsimp only [indFin]; by_cases h1 : k₀ ∈ U' <;> by_cases h2 : k₀ ∈ U <;> simp_all
  have hsum_pos : 0 < 2 * (cosMoment M U' - cosMoment M U) := h2diff.symm ▸
    Finset.sum_pos' (fun k _ ↦ (hpt k).1) ⟨k₀, Finset.mem_univ _, (hpt k₀).2 hne0⟩
  change cosMoment M U < cosMoment M U'; linarith

private lemma cos_le_of_polarizeFin_eq {M : ℕ} (hM : 0 < M) (U : Finset (Fin (2 * M)))
    (hpol : ∀ s : ℤ, 2 * (M : ℤ) < s → s < 4 * (M : ℤ) → polarizeFin M hM s U = U)
    {i j : Fin (2 * M)} (hi : i ∈ U) (hj : j ∉ U) :
    Real.cos (arcMid M j) ≤ Real.cos (arcMid M i) := by
  by_contra hlt; push Not at hlt; let s' : ℤ := (i : ℤ) + (j : ℤ) + 1
  have hs'_ne : s' ≠ 2 * (M : ℤ) := fun heq ↦ by
    have hs'R : (i : ℝ) + (j : ℝ) + 1 = 2 * (M : ℝ) := by
      have h := congrArg (Int.cast (R := ℝ)) heq; dsimp only [s'] at h; push_cast at h; exact h
    have hsum : arcMid M i + arcMid M j = 0 := by
      rw [arcMid, arcMid]; linear_combination arcDelta M * hs'R + two_mul_nat_mul_arcDelta hM
    rw [show arcMid M i = -arcMid M j by linarith, Real.cos_neg] at hlt; linarith
  let s : ℤ := if 2 * (M : ℤ) < s' then s' else s' + 2 * (M : ℤ)
  have hi_lt : (i : ℤ) < 2 * M := by exact_mod_cast i.isLt
  have hj_lt : (j : ℤ) < 2 * M := by exact_mod_cast j.isLt
  have hs1 : 2 * (M : ℤ) < s := by dsimp only [s]; split_ifs <;> omega
  have hs2 : s < 4 * (M : ℤ) := by dsimp only [s, s'] at hs'_ne ⊢; split_ifs <;> omega
  have href : reflectFin M hM s j = i := by
    ext; simp only [reflectFin]
    have hmod : (s - 1 - (j : ℤ)) % (2 * M : ℤ) = (i : ℤ) := by
      dsimp only [s, s']; split_ifs
      · rw [show (i : ℤ) + (j : ℤ) + 1 - 1 - (j : ℤ) = (i : ℤ) by ring,
          Int.emod_eq_of_lt (Nat.cast_nonneg i) hi_lt]
      · rw [show (i : ℤ) + (j : ℤ) + 1 + 2 * (M : ℤ) - 1 - (j : ℤ) = (i : ℤ) + 1 * (2 * M)
          by ring, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Nat.cast_nonneg i) hi_lt]
    rw [hmod, Int.toNat_natCast]
  have hne : reflectFin M hM s j ≠ j := by rw [href]; exact fun h ↦ hj (h ▸ hi)
  have hsin_pos := sin_reflAxis_pos hM hs1 hs2
  have hjH : j ∈ halfCircleFin M s := by
    simp only [halfCircleFin, Finset.mem_filter, Finset.mem_univ, true_and]
    have hcos := cos_arcMid_sub_cos_reflectFin hM s j; rw [href] at hcos; nlinarith
  have hj_mem : j ∈ polarizeFin M hM s U := by
    simp only [polarizeFin, Finset.mem_filter, Finset.mem_univ, true_and, hne, hjH, ↓reduceIte]
    exact Or.inr (href ▸ hi)
  rw [hpol s hs1 hs2] at hj_mem; exact hj hj_mem

private lemma exists_aligned_maximizer {M : ℕ} (hM : 0 < M) (r : ℝ)
    (S T : Finset (Fin (2 * M))) : ∃ S₀ T₀ : Finset (Fin (2 * M)),
      S₀.card = S.card ∧ T₀.card = T.card ∧ arcPair M r S T ≤ arcPair M r S₀ T₀ ∧
      (∀ i ∈ S₀, ∀ j ∉ S₀, Real.cos (arcMid M j) ≤ Real.cos (arcMid M i)) ∧
      (∀ i ∈ T₀, ∀ j ∉ T₀, Real.cos (arcMid M j) ≤ Real.cos (arcMid M i)) := by
  let P := (Finset.univ.product Finset.univ).filter
    fun p : Finset (Fin (2 * M)) × Finset (Fin (2 * M)) ↦ p.1.card = S.card ∧ p.2.card = T.card
  obtain ⟨p₁, hp₁_mem, hp₁_max⟩ :=
    P.exists_max_image (fun p ↦ arcPair M r p.1 p.2) ⟨(S, T), by simp [P]⟩
  let Pmax := P.filter fun p ↦ arcPair M r p.1 p.2 = arcPair M r p₁.1 p₁.2
  obtain ⟨⟨S₀, T₀⟩, hST₀_Pmax, hST₀_max⟩ := Pmax.exists_max_image
    (fun p ↦ cosMoment M p.1 + cosMoment M p.2) ⟨p₁, by simp [Pmax, hp₁_mem]⟩
  simp only [Pmax, P, Finset.mem_filter] at hST₀_Pmax; rcases hST₀_Pmax with ⟨⟨_, hSc, hTc⟩, hm₀⟩
  have hpol_eq : ∀ s : ℤ, 2 * (M : ℤ) < s → s < 4 * (M : ℤ) →
      polarizeFin M hM s S₀ = S₀ ∧ polarizeFin M hM s T₀ = T₀ := fun s hs1 hs2 ↦ by
    have hP : (polarizeFin M hM s S₀, polarizeFin M hM s T₀) ∈ P := by
      simp [P, card_polarizeFin, hSc, hTc]
    have hcos_le := hST₀_max _ (Finset.mem_filter.2 ⟨hP, le_antisymm (hp₁_max _ hP)
      (hm₀ ▸ arcPair_le_polarizeFin hM r s S₀ T₀)⟩)
    obtain ⟨hS1, hS2⟩ := cosMoment_le_polarizeFin hM hs1 hs2 S₀
    obtain ⟨hT1, hT2⟩ := cosMoment_le_polarizeFin hM hs1 hs2 T₀
    exact ⟨by by_contra hne; exact (add_lt_add_of_lt_of_le (hS2 hne) hT1).not_ge hcos_le,
      by by_contra hne; exact (add_lt_add_of_le_of_lt hS1 (hT2 hne)).not_ge hcos_le⟩
  exact ⟨S₀, T₀, hSc, hTc, (hm₀ ▸ hp₁_max (S, T) (by simp [P])),
    fun i hi j hj ↦ cos_le_of_polarizeFin_eq hM S₀ (fun s h1 h2 ↦ (hpol_eq s h1 h2).1) hi hj,
    fun i hi j hj ↦ cos_le_of_polarizeFin_eq hM T₀ (fun s h1 h2 ↦ (hpol_eq s h1 h2).2) hi hj⟩

private lemma volume_symmDiff_arcUnion_Ioo {M : ℕ} (hM : 0 < M) (U : Finset (Fin (2 * M)))
    (hU : ∀ i ∈ U, ∀ j ∉ U, Real.cos (arcMid M j) ≤ Real.cos (arcMid M i)) :
    volume (arcUnion M U ∆ Ioo (-(U.card * arcDelta M / 2)) (U.card * arcDelta M / 2)) ≤
      ENNReal.ofReal (2 * arcDelta M) := by
  let p : ℕ := U.card / 2
  have hU_le : U.card ≤ 2 * M := (Finset.card_le_univ U).trans_eq (Fintype.card_fin _)
  have hp_le : p ≤ M := by omega
  let I₀ : Finset (Fin (2 * M)) := Finset.univ.filter fun k ↦ M - p ≤ k.val ∧ k.val < M + p
  have hI₀_card : I₀.card = 2 * p := by
    have hbij : I₀.card = (Finset.Ico (M - p) (M + p)).card := Finset.card_bij (fun k _ ↦ k.val)
      (fun k hk ↦ Finset.mem_Ico.2 (by simp only [I₀, Finset.mem_filter] at hk; exact hk.2))
      (fun _ _ _ _ h ↦ Fin.ext h) (fun n hn ↦ let ⟨_, h2⟩ := Finset.mem_Ico.1 hn
        ⟨⟨n, by omega⟩, by simp [I₀, h2]; omega, rfl⟩)
    rw [hbij, Nat.card_Ico]; omega
  have hδ := arcDelta_pos hM
  have hM_eq : -π + (M : ℝ) * arcDelta M = 0 := by linarith [two_mul_nat_mul_arcDelta hM]
  have hI₀_sub : I₀ ⊆ U := by
    by_contra hnot; obtain ⟨j, hjI, hjU⟩ := Finset.not_subset.1 hnot
    obtain ⟨i, hiU, hiI⟩ : ∃ i ∈ U, i ∉ I₀ := by
      by_contra hall; push Not at hall
      exact hjU ((Finset.eq_of_subset_of_card_le hall (by omega)) ▸ hjI)
    have hle := hU i hiU j hjU
    simp only [I₀, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hjI hiI
    have hj_abs : |arcMid M j| ≤ ((p : ℝ) - 1 / 2) * arcDelta M := by
      have hj1 : (M : ℝ) - (p : ℝ) ≤ j := by rw [← Nat.cast_sub hp_le]; exact_mod_cast hjI.1
      have hj2 : (j : ℝ) ≤ (M : ℝ) + (p : ℝ) - 1 := by exact_mod_cast (by omega :
        (j.val : ℤ) ≤ (M : ℤ) + (p : ℤ) - 1)
      rw [arcMid, abs_le]; constructor <;> nlinarith
    have hi_abs : ((p : ℝ) + 1 / 2) * arcDelta M ≤ |arcMid M i| := by
      rcases lt_or_ge i.val (M - p) with hlt | hge
      · have hi1 : (i : ℝ) ≤ (M : ℝ) - (p : ℝ) - 1 := by exact_mod_cast (by omega :
          (i.val : ℤ) ≤ (M : ℤ) - (p : ℤ) - 1)
        rw [arcMid, abs_of_neg (by nlinarith)]; nlinarith
      · have hi2 : (M : ℝ) + (p : ℝ) ≤ (i : ℝ) := by exact_mod_cast hiI hge
        rw [arcMid, abs_of_nonneg (by nlinarith)]; nlinarith
    have hi_le_pi : |arcMid M i| ≤ π := by
      have hi_lt : (i : ℝ) ≤ 2 * (M : ℝ) - 1 := by exact_mod_cast (by omega :
        (i.val : ℤ) ≤ 2 * (M : ℤ) - 1)
      have hi_nn : (0 : ℝ) ≤ i := Nat.cast_nonneg i; rw [arcMid, abs_le]; constructor <;> nlinarith
    have hlt_abs : |arcMid M j| < |arcMid M i| := by nlinarith
    have hcos_lt : Real.cos (arcMid M i) < Real.cos (arcMid M j) := by
      rw [← Real.cos_abs (arcMid M i), ← Real.cos_abs (arcMid M j)]
      exact Real.strictAntiOn_cos ⟨abs_nonneg _, hlt_abs.le.trans hi_le_pi⟩
        ⟨abs_nonneg _, hi_le_pi⟩ hlt_abs
    linarith
  have hC_sub_U : arcUnion M I₀ ⊆ arcUnion M U :=
    Set.iUnion₂_mono' fun k hk ↦ ⟨k, hI₀_sub hk, le_rfl⟩
  let R := Ioo (-(U.card * arcDelta M / 2)) (U.card * arcDelta M / 2)
  have hC_sub_R : arcUnion M I₀ ⊆ R := fun x hx ↦ by
    obtain ⟨k, hkI, hxk⟩ := by simpa only [arcUnion, mem_iUnion, exists_prop] using hx
    simp only [I₀, Finset.mem_filter, Finset.mem_univ, true_and] at hkI
    have hk1 : (M : ℝ) - (p : ℝ) ≤ k := by rw [← Nat.cast_sub hp_le]; exact_mod_cast hkI.1
    have hk2 : (k : ℝ) + 1 ≤ (M : ℝ) + (p : ℝ) := by exact_mod_cast (by omega : k.val + 1 ≤ M + p)
    have hp2 : 2 * (p : ℝ) ≤ U.card := by exact_mod_cast (by omega : 2 * p ≤ U.card)
    simp only [arcIoo, mem_Ioo] at hxk; exact ⟨by nlinarith [hxk.1], by nlinarith [hxk.2]⟩
  have hdiff_le : ∀ {X : Set ℝ}, arcUnion M I₀ ⊆ X →
      volume X = ENNReal.ofReal ((U.card : ℝ) * arcDelta M) →
      volume (X \ arcUnion M I₀) ≤ ENNReal.ofReal (arcDelta M) := fun hsub hvol ↦ by
    rw [measure_sdiff hsub (measurableSet_arcUnion M I₀).nullMeasurableSet
      (by rw [volume_arcUnion hM I₀]; exact ENNReal.ofReal_ne_top), hvol, volume_arcUnion hM I₀,
      hI₀_card, ← ENNReal.ofReal_sub _ (mul_nonneg (Nat.cast_nonneg _) hδ.le)]
    exact ENNReal.ofReal_le_ofReal (by
      have hsubR : (U.card : ℝ) - ((2 * p : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega :
        (U.card : ℤ) - (2 * p : ℤ) ≤ 1)
      nlinarith)
  have hvolR : volume R = ENNReal.ofReal ((U.card : ℝ) * arcDelta M) := by
    dsimp only [R]; rw [Real.volume_Ioo]; congr 1; ring
  calc volume (arcUnion M U ∆ R)
      ≤ volume ((arcUnion M U \ arcUnion M I₀) ∪ (R \ arcUnion M I₀)) := measure_mono fun _ hx ↦
        hx.elim (fun h ↦ Or.inl ⟨h.1, fun hc ↦ h.2 (hC_sub_R hc)⟩)
          (fun h ↦ Or.inr ⟨h.1, fun hc ↦ h.2 (hC_sub_U hc)⟩)
    _ ≤ volume (arcUnion M U \ arcUnion M I₀) + volume (R \ arcUnion M I₀) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (arcDelta M) + ENNReal.ofReal (arcDelta M) :=
        add_le_add (hdiff_le hC_sub_U (volume_arcUnion hM U)) (hdiff_le hC_sub_R hvolR)
    _ = ENNReal.ofReal (2 * arcDelta M) := by rw [← ENNReal.ofReal_add hδ.le hδ.le]; ring_nf

end DiscretePolarization

/-! ### Dyadic Approximation and Set Circle Riesz Inequality -/

section SetApproximation

private lemma eventually_arcUnion_symmDiff_lt {A : Set ℝ} (hAm : MeasurableSet A)
    (hAsub : A ⊆ Ioo (-π) π) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ S : Finset (Fin (2 * 2 ^ n)), volume (arcUnion (2 ^ n) S ∆ A) < ε := by
  classical
  have hV_top : volume (Ioo (-π) π) ≠ ∞ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  obtain ⟨U₀, hU₀_open, _, hsd_U₀⟩ := hAm.exists_isOpen_symmDiff_lt
    (ne_top_of_le_ne_top hV_top (measure_mono hAsub)) (ENNReal.half_pos hε.ne').ne'
  let U := U₀ ∩ Ioo (-π) π
  have hU_fin : volume U ≠ ∞ := ne_top_of_le_ne_top hV_top (measure_mono inter_subset_right)
  have hsd_UA : volume (U ∆ A) < ε / 2 := (measure_mono (s := U ∆ A) (t := U₀ ∆ A) fun _ h ↦
    h.elim (fun x ↦ Or.inl ⟨x.1.1, x.2⟩)
      (fun x ↦ Or.inr ⟨x.1, fun h0 ↦ x.2 ⟨h0, hAsub x.1⟩⟩)).trans_lt hsd_U₀
  let S (n : ℕ) : Finset (Fin (2 * 2 ^ n)) := Finset.univ.filter fun k ↦ arcIoo (2 ^ n) k ⊆ U
  let gridPts : Set ℝ := ⋃ n : ℕ, ⋃ k : Fin (2 * 2 ^ n), {-π + (k : ℝ) * arcDelta (2 ^ n)}
  have hgrid_null : volume gridPts = 0 := Set.Countable.measure_zero
    (Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦ Set.countable_singleton _) volume
  let F (n : ℕ) : Set ℝ := arcUnion (2 ^ n) (S n) ∪ (U ∩ gridPts)
  have hF_mono : Monotone F := monotone_nat_of_le_succ fun n x hx ↦ by
    rcases hx with hxA | hxG
    · obtain ⟨k, hkS, hxk⟩ := by simpa only [arcUnion, mem_iUnion, exists_prop] using hxA
      have hk_sub : arcIoo (2 ^ n) k ⊆ U := (Finset.mem_filter.1 hkS).2
      have hhalf : arcDelta (2 ^ (n + 1)) = arcDelta (2 ^ n) / 2 := by
        rw [arcDelta, arcDelta, pow_succ']; push_cast; ring
      let kL : Fin (2 * 2 ^ (n + 1)) := ⟨2 * k.val, by omega⟩
      let kR : Fin (2 * 2 ^ (n + 1)) := ⟨2 * k.val + 1, by omega⟩
      let mid : ℝ := -π + (2 * (k.val : ℝ) + 1) * (arcDelta (2 ^ n) / 2)
      have hsub : ∀ {k' : Fin (2 * 2 ^ (n + 1))}, arcIoo (2 ^ (n + 1)) k' ⊆ arcIoo (2 ^ n) k →
          x ∈ arcIoo (2 ^ (n + 1)) k' → x ∈ F (n + 1) := fun {k'} hsub' hx' ↦
        Or.inl (mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_univ _, hsub'.trans hk_sub⟩) hx')
      rcases lt_trichotomy x mid with hlt | rfl | hgt
      · refine hsub (k' := kL) (fun _ hy ↦ ?_) ?_ <;>
          simp only [arcIoo, mem_Ioo, kL, Nat.cast_mul, Nat.cast_ofNat, hhalf] at *
        · exact ⟨by linarith, by linarith⟩
        · exact ⟨by linarith [hxk.1], by dsimp only [mid] at hlt; linarith⟩
      · exact Or.inr ⟨hk_sub hxk, mem_iUnion.2 ⟨n + 1, mem_iUnion.2 ⟨kR, by simp [kR, hhalf, mid]⟩⟩⟩
      · refine hsub (k' := kR) (fun _ hy ↦ ?_) ?_ <;>
          simp only [arcIoo, mem_Ioo, kR, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
            Nat.cast_one, hhalf] at *
        · exact ⟨by linarith, by linarith⟩
        · exact ⟨by dsimp only [mid] at hgt; linarith, by linarith [hxk.2]⟩
    · exact Or.inr hxG
  have hF_union : ⋃ n, F n = U := by
    refine Subset.antisymm (iUnion_subset fun _ ↦ union_subset
      (iUnion₂_subset fun _ hk ↦ (Finset.mem_filter.1 hk).2) inter_subset_left) fun x hx ↦ ?_
    by_cases hxg : x ∈ gridPts; · exact mem_iUnion.2 ⟨0, Or.inr ⟨hx, hxg⟩⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hU₀_open.inter isOpen_Ioo) x hx
    obtain ⟨N, hN⟩ := exists_nat_gt (π / δ)
    have hM : 0 < 2 ^ N := Nat.pos_of_ne_zero (by positivity)
    have hΔ := arcDelta_pos hM
    have hδn : arcDelta (2 ^ N) < δ := by
      rw [arcDelta, div_lt_iff₀ (Nat.cast_pos.2 hM), mul_comm]
      exact (div_lt_iff₀ hδ).1 (hN.trans (by exact_mod_cast (Nat.lt_two_pow_self : N < 2 ^ N)))
    let k_nat : ℕ := Nat.floor ((x + π) / arcDelta (2 ^ N))
    have hk_le : (k_nat : ℝ) ≤ (x + π) / arcDelta (2 ^ N) :=
      Nat.floor_le (div_nonneg (by linarith [hx.2.1]) hΔ.le)
    have h2π : ((2 * 2 ^ N : ℕ) : ℝ) * arcDelta (2 ^ N) = 2 * π := by
      rw [Nat.cast_mul, Nat.cast_ofNat]; exact two_mul_nat_mul_arcDelta hM
    let k : Fin (2 * 2 ^ N) := ⟨k_nat, by exact_mod_cast (hk_le.trans_lt
      (by rw [div_lt_iff₀ hΔ]; linarith [hx.2.2, h2π]) : (k_nat : ℝ) < ((2 * 2 ^ N : ℕ) : ℝ))⟩
    have hxk : x ∈ arcIoo (2 ^ N) k :=
      ⟨lt_of_le_of_ne (by linarith [(le_div_iff₀ hΔ).1 hk_le]) (ne_comm.1 fun heq ↦ hxg
        (mem_iUnion.2 ⟨N, mem_iUnion.2 ⟨k, mem_singleton_iff.2 heq⟩⟩)),
       by linarith [(div_lt_iff₀ hΔ).1 (Nat.lt_floor_add_one ((x + π) / arcDelta (2 ^ N)))]⟩
    have hk_sub : arcIoo (2 ^ N) k ⊆ U := fun _ hy ↦ hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      simp only [arcIoo, mem_Ioo] at hy hxk; exact ⟨by linarith, by linarith⟩)
    exact mem_iUnion.2 ⟨N, Or.inl (mem_biUnion (Finset.mem_filter.2
      ⟨Finset.mem_univ _, hk_sub⟩) hxk)⟩
  have htend := tendsto_measure_iUnion_atTop (μ := volume) hF_mono
  rw [Function.comp_def, hF_union] at htend
  simp_rw [show ∀ n, volume (F n) = volume (arcUnion (2 ^ n) (S n)) from fun n ↦ le_antisymm
    ((measure_union_le _ _).trans (by rw [measure_mono_null inter_subset_right hgrid_null,
      add_zero])) (measure_mono subset_union_left)] at htend
  have hsd_tend : Tendsto (fun n ↦ volume (arcUnion (2 ^ n) (S n) ∆ U)) atTop (𝓝 0) := by
    have hsub : ∀ n, arcUnion (2 ^ n) (S n) ⊆ U :=
      fun n ↦ iUnion₂_subset fun _ hk ↦ (Finset.mem_filter.1 hk).2
    simp_rw [fun n ↦ symmDiff_of_le (hsub n), fun n ↦ measure_sdiff (hsub n)
      (measurableSet_arcUnion _ _).nullMeasurableSet
      (ne_top_of_le_ne_top hU_fin (measure_mono (hsub n)))]
    simpa [tsub_self] using ENNReal.Tendsto.sub tendsto_const_nhds htend (Or.inl hU_fin)
  filter_upwards [hsd_tend (Iio_mem_nhds (ENNReal.half_pos hε.ne'))] with n hn
  exact ⟨S n, (measure_symmDiff_le (arcUnion (2 ^ n) (S n)) U A).trans_lt
    (by simpa [ENNReal.add_halves] using ENNReal.add_lt_add hn hsd_UA)⟩

private lemma volume_Ioo_symmDiff_Ioo_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    volume (Ioo (-(u / 2)) (u / 2) ∆ Ioo (-(v / 2)) (v / 2)) ≤ ENNReal.ofReal |u - v| := by
  have hle : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      volume (Ioo (-(a / 2)) (a / 2) ∆ Ioo (-(b / 2)) (b / 2)) ≤ ENNReal.ofReal (b - a) :=
    fun {a b} ha hab ↦ by
      have hsub := Ioo_subset_Ioo (by linarith : -(b / 2) ≤ -(a / 2)) (by linarith : a / 2 ≤ b / 2)
      rw [symmDiff_of_le hsub, measure_sdiff hsub measurableSet_Ioo.nullMeasurableSet
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top), Real.volume_Ioo, Real.volume_Ioo,
        show b / 2 - -(b / 2) = b by ring, show a / 2 - -(a / 2) = a by ring,
        ← ENNReal.ofReal_sub b ha]
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonpos (sub_nonpos.2 huv), neg_sub]; exact hle hu huv
  · rw [symmDiff_comm, abs_of_nonneg (sub_nonneg.2 hvu)]; exact hle hv hvu

/-- **Set Circle Riesz Rearrangement Inequality**: for measurable sets `A, B ⊆ ℝ` and
radius `r`, `circleRieszSet r A B` is bounded above by the `circleRieszSet r` of the centered
open intervals in `(-π, π)` of the same Lebesgue measures as `A ∩ (-π, π)` and
`B ∩ (-π, π)`. -/
theorem circleRieszSet_le_rearr (r : ℝ) {A B : Set ℝ}
    (hAm : MeasurableSet A) (hBm : MeasurableSet B) :
    circleRieszSet r A B ≤ circleRieszSet r
      (Ioo (-(volume (A ∩ Ioo (-π) π)).toReal / 2) ((volume (A ∩ Ioo (-π) π)).toReal / 2))
      (Ioo (-(volume (B ∩ Ioo (-π) π)).toReal / 2)
        ((volume (B ∩ Ioo (-π) π)).toReal / 2)) := by
  classical
  let A₀ := A ∩ Ioo (-π) π; let B₀ := B ∩ Ioo (-π) π
  let Astar := Ioo (-(volume A₀).toReal / 2) ((volume A₀).toReal / 2)
  let Bstar := Ioo (-(volume B₀).toReal / 2) ((volume B₀).toReal / 2)
  rw [circleRieszSet_congr_ae (A₂ := A₀) (B₂ := B₀)
    (EventuallyEqSet.of_eq (by ext; simp [A₀])) (EventuallyEqSet.of_eq (by ext; simp [B₀]))]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let V := volume (Ioo (-π) π); let η : ℝ≥0∞ := (ε : ℝ≥0∞) / (6 * V)
  have hV_ne_top : V ≠ ∞ := by dsimp [V]; rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hη_pos : 0 < η := ENNReal.div_pos (ENNReal.coe_ne_zero.2 hε.ne')
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hV_ne_top)
  have hη_mul : 6 * (η * V) ≤ ε := by
    dsimp only [η]; rw [mul_comm _ V, ← mul_assoc]; exact ENNReal.mul_div_le
  have hΔ_tend : ∀ᶠ n in atTop, ENNReal.ofReal (2 * arcDelta (2 ^ n)) < η := by
    rcases eq_or_ne η ∞ with htop | hne; · exact .of_forall fun _ ↦ htop ▸ ENNReal.ofReal_lt_top
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * π / η.toReal); refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
    have hη_posR : 0 < η.toReal := ENNReal.toReal_pos hη_pos.ne' hne
    have hpow : (N : ℝ) < ((2 ^ n : ℕ) : ℝ) := (by exact_mod_cast (Nat.lt_two_pow_self :
      N < 2 ^ N) : (N : ℝ) < ((2 ^ N : ℕ) : ℝ)).trans_le (by
        exact_mod_cast Nat.pow_le_pow_right zero_lt_two hn)
    have hltR : 2 * arcDelta (2 ^ n) < η.toReal := by
      rw [arcDelta, mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ))]
      linarith [(div_lt_iff₀ hη_posR).1 (hN.trans hpow)]
    exact (ENNReal.ofReal_lt_ofReal_iff hη_posR).2 hltR |>.trans_eq (ENNReal.ofReal_toReal hne)
  obtain ⟨n, ⟨S, hSA⟩, ⟨T, hTB⟩, hΔ⟩ := ((eventually_arcUnion_symmDiff_lt
    (hAm.inter measurableSet_Ioo) inter_subset_right hη_pos).and ((eventually_arcUnion_symmDiff_lt
      (hBm.inter measurableSet_Ioo) inter_subset_right hη_pos).and hΔ_tend)).exists
  let M := 2 ^ n; have hM : 0 < M := by positivity
  obtain ⟨S₀, T₀, hSc, hTc, hpair, hS₀, hT₀⟩ := exists_aligned_maximizer hM r S T
  let R_S := Ioo (-(S₀.card * arcDelta M / 2)) (S₀.card * arcDelta M / 2)
  let R_T := Ioo (-(T₀.card * arcDelta M / 2)) (T₀.card * arcDelta M / 2)
  have hsd_of : ∀ {X : Set ℝ} {U U₀ : Finset (Fin (2 * M))}, X ⊆ Ioo (-π) π →
      U₀.card = U.card → volume (arcUnion M U ∆ X) < η →
      volume (Ioo (-(U₀.card * arcDelta M / 2)) (U₀.card * arcDelta M / 2) ∆
        Ioo (-(volume X).toReal / 2) ((volume X).toReal / 2)) ≤ η := fun {X U U₀} hX hc hsd ↦ by
    have hX_fin : volume X ≠ ∞ := ne_top_of_le_ne_top hV_ne_top (measure_mono hX)
    have hvolU : volume (arcUnion M U) = ENNReal.ofReal (U₀.card * arcDelta M) := by
      rw [volume_arcUnion hM U, hc]
    have hU_fin : volume (arcUnion M U) ≠ ∞ := by rw [hvolU]; exact ENNReal.ofReal_ne_top
    have hle_sd : ∀ {P Q : Set ℝ}, volume Q ≠ ∞ → volume (P ∆ Q) < η →
        (volume P).toReal ≤ (volume Q).toReal + (volume (P ∆ Q)).toReal := fun {P Q} hQ hpq ↦ by
      have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hQ, hpq.ne_top⟩) ((measure_mono
        (s := P) (t := Q ∪ (P ∆ Q)) fun z hz ↦
          if h : z ∈ Q then Or.inl h else Or.inr (Or.inl ⟨hz, h⟩)).trans (measure_union_le _ _))
      rwa [ENNReal.toReal_add hQ hpq.ne_top] at h
    have h1 := hle_sd hX_fin hsd
    have h2 := hle_sd hU_fin (symmDiff_comm (arcUnion M U) X ▸ hsd); rw [symmDiff_comm] at h2
    rw [hvolU, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (arcDelta_pos hM).le)] at h1 h2
    simpa only [← neg_div] using (volume_Ioo_symmDiff_Ioo_le
      (mul_nonneg (Nat.cast_nonneg _) (arcDelta_pos hM).le) ENNReal.toReal_nonneg).trans
      ((ENNReal.ofReal_le_ofReal (abs_le.2 ⟨by linarith, by linarith⟩)).trans
        (by rw [ENNReal.ofReal_toReal hsd.ne_top]; exact hsd.le))
  have hstep : ∀ {A₁ A₂ B₁ B₂ : Set ℝ}, MeasurableSet A₁ → MeasurableSet A₂ →
      MeasurableSet B₁ → MeasurableSet B₂ → volume (A₁ ∆ A₂) ≤ η → volume (B₁ ∆ B₂) ≤ η →
      circleRieszSet r A₁ B₁ ≤ circleRieszSet r A₂ B₂ + 2 * (η * V) :=
    fun hA1 hA2 hB1 hB2 dA dB ↦ (circleRieszSet_le_add_symmDiff hA1 hA2 hB1 hB2).trans (by
      rw [add_assoc, ← add_mul, two_mul, ← add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (add_le_add dA dB) zero_le))
  have h1 := hstep (hAm.inter measurableSet_Ioo) (measurableSet_arcUnion M S)
    (hBm.inter measurableSet_Ioo) (measurableSet_arcUnion M T)
    (symmDiff_comm (arcUnion M S) A₀ ▸ hSA.le) (symmDiff_comm (arcUnion M T) B₀ ▸ hTB.le)
  have h2 : circleRieszSet r (arcUnion M S) (arcUnion M T) ≤
      circleRieszSet r (arcUnion M S₀) (arcUnion M T₀) := by
    rw [circleRieszSet_arcUnion hM r S T, circleRieszSet_arcUnion hM r S₀ T₀]
    exact ENNReal.ofReal_le_ofReal hpair
  have h3 := hstep (A₂ := R_S) (B₂ := R_T) (measurableSet_arcUnion M S₀) measurableSet_Ioo
    (measurableSet_arcUnion M T₀) measurableSet_Ioo
    ((volume_symmDiff_arcUnion_Ioo hM S₀ hS₀).trans hΔ.le)
    ((volume_symmDiff_arcUnion_Ioo hM T₀ hT₀).trans hΔ.le)
  have h4 := hstep (A₁ := R_S) (A₂ := Astar) (B₁ := R_T) (B₂ := Bstar) measurableSet_Ioo
    measurableSet_Ioo measurableSet_Ioo measurableSet_Ioo
    (hsd_of inter_subset_right hSc hSA) (hsd_of inter_subset_right hTc hTB)
  exact (h1.trans (add_le_add h2 le_rfl)).trans ((add_le_add h3 le_rfl).trans
    (((add_le_add (add_le_add h4 le_rfl) le_rfl).trans_eq (by ring)).trans
      (add_le_add le_rfl hη_mul)))

end SetApproximation

/-! ### Functional Circle Riesz Rearrangement Inequality -/

section CircleRieszInequality

/-- The canonical arc radius `r(s) ∈ [0, π]` associated to the level `s : ℝ` of a symmetric
decreasing `2 * π`-periodic kernel `g`. -/
def circleLevelRadius (g : ℝ → ℝ≥0∞) (s : ℝ) : ℝ := sSup (Ioo 0 π ∩ {t | ENNReal.ofReal s < g t})

/-- `circleLevelRadius g s` always lies in `Set.Icc 0 π`. -/
theorem circleLevelRadius_mem_Icc (g : ℝ → ℝ≥0∞) (s : ℝ) : circleLevelRadius g s ∈ Icc 0 π := by
  let S := Ioo 0 π ∩ {t | ENNReal.ofReal s < g t}
  rcases S.eq_empty_or_nonempty with hE | hne
  · simp [circleLevelRadius, S, hE, Real.pi_pos.le]
  · exact ⟨Real.sSup_nonneg fun _ ht ↦ ht.1.1.le, csSup_le hne fun _ ht ↦ ht.1.2.le⟩

/-- For a `2 * π`-periodic even kernel `g` that is antitone on `(0, π)`, each superlevel set
`{z | ENNReal.ofReal s < g z}` agrees a.e. with `circleArc (circleLevelRadius g s)`. -/
theorem superlevel_ae_eq_circleArc {g : ℝ → ℝ≥0∞}
    (hg_per : Function.Periodic g (2 * π)) (hg_even : ∀ x, g (-x) = g x)
    (hg_anti : AntitoneOn g (Ioo 0 π)) (s : ℝ) :
    {z : ℝ | ENNReal.ofReal s < g z} =ᵐ[volume] circleArc (circleLevelRadius g s) := by
  let r := circleLevelRadius g s; let S := Ioo 0 π ∩ {t | ENNReal.ofReal s < g t}
  have hr_mem := circleLevelRadius_mem_Icc g s; have hS_bdd : BddAbove S := ⟨π, fun _ h ↦ h.1.2.le⟩
  have hIoo : ∀ z ∈ Ioo (-π) π \ {-r, 0, r}, (ENNReal.ofReal s < g z ↔ z ∈ circleArc r) :=
    fun z ⟨hzI, hz_ne⟩ ↦ by
      have hz0 : z ≠ 0 := fun h ↦ hz_ne (Or.inr (Or.inl h))
      have hzr : |z| ≠ r := fun h ↦ by
        rcases abs_choice z with h1 | h1
        · exact hz_ne (Or.inr (Or.inr (h1.symm.trans h)))
        · exact hz_ne (Or.inl (by linarith))
      have habs_Ioo : |z| ∈ Ioo 0 π := ⟨abs_pos.2 hz0, abs_lt.2 hzI⟩
      have hg_eq : g z = g |z| := by rcases abs_choice z with h | h <;> simp [h, hg_even]
      have harc_eq : z ∈ circleArc r ↔ |z| < r := by
        rw [show z ∈ circleArc r ↔ z ∈ circleArc r ∩ Ioo (-π) π by simp [hzI],
          circleArc_inter_Ioo hr_mem.2, mem_Ioo, abs_lt]
      rw [hg_eq, harc_eq]
      refine ⟨fun hlt ↦ lt_of_le_of_ne (le_csSup hS_bdd ⟨habs_Ioo, hlt⟩) hzr, fun hlt ↦ ?_⟩
      have hne : S.Nonempty := by
        by_contra hE; rw [Set.not_nonempty_iff_eq_empty] at hE
        have hr0 : r = 0 := by simp [r, circleLevelRadius, S, hE]
        linarith [abs_nonneg z]
      obtain ⟨t, htS, hzt⟩ := (lt_csSup_iff hS_bdd hne).1 hlt
      exact htS.2.trans_le (hg_anti habs_Ioo htS.1 hzt.le)
  have hN_null : volume (⋃ k : ℤ, (fun x ↦ x + k • (2 * π)) '' ({-r, 0, r, π} : Set ℝ)) = 0 :=
    Set.Countable.measure_zero (Set.countable_iUnion fun _ ↦ (Set.to_countable _).image _) volume
  have hp : (0 : ℝ) < 2 * π := by positivity
  refine ae_eq_set.2 ⟨measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) hN_null,
    measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) hN_null⟩ <;>
  · by_contra hxN; let y := toIocMod hp (-π) x
    have hy_mem : y ∈ Ioc (-π) π := by
      simpa [show -π + 2 * π = π by ring] using toIocMod_mem_Ioc hp (-π) x
    have hy_Ioo : y ∈ Ioo (-π) π \ {-r, 0, r} := by
      have hnot : y ∉ ({-r, 0, r, π} : Set ℝ) := fun hy ↦ hxN (mem_iUnion.2
        ⟨toIocDiv hp (-π) x, y, hy, by dsimp [y]; linarith [self_sub_toIocMod hp (-π) x]⟩)
      refine ⟨⟨hy_mem.1, lt_of_le_of_ne hy_mem.2 fun h ↦ hnot (by simp [h])⟩, fun h ↦ hnot ?_⟩
      simp only [mem_insert_iff, mem_singleton_iff] at h ⊢; tauto
    have hper_g : g x = g y := by
      conv_lhs => rw [← toIocMod_add_toIocDiv_zsmul hp (-π) x]
      exact hg_per.zsmul (toIocDiv hp (-π) x) y
    have hper_arc : x ∈ circleArc r ↔ y ∈ circleArc r := by
      simp only [mem_circleArc_iff]
      conv_lhs => rw [← toIocMod_add_toIocDiv_zsmul hp (-π) x, toIocMod_add_zsmul]
    simp only [mem_ofPred_eq] at hx1 hx2
    first | (rw [hper_g] at hx1; rw [hper_arc] at hx2; exact hx2 ((hIoo y hy_Ioo).1 hx1))
          | (rw [hper_arc] at hx1; rw [hper_g] at hx2; exact hx2 ((hIoo y hy_Ioo).2 hx1))

/-- **Three-function layer-cake identity on the circle `(-π, π)`**. -/
theorem lintegral_circle_triple_eq_layerCake {f g h : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π, f x * g (x - y) * h y) =
      ∫⁻ u in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
        ∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
          {x | ENNReal.ofReal u < f x}.indicator (1 : ℝ → ℝ≥0∞) x *
          {z | ENNReal.ofReal s < g z}.indicator 1 (x - y) *
          {y | ENNReal.ofReal t < h y}.indicator 1 y := by
  let μI : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let μC : Measure ℝ := volume.restrict (Ioo (-π) π)
  let ind (a : ℝ≥0∞) (u : ℝ) : ℝ≥0∞ := ({v : ℝ | ENNReal.ofReal v < a}).indicator 1 u
  have hm_ic : ∀ {α : Type} [MeasurableSpace α] {u : α → ℝ} {v : α → ℝ≥0∞},
      Measurable u → Measurable v → Measurable fun a ↦ ind (v a) (u a) := fun {_ _ u v} hu hv ↦ by
    rw [show (fun a ↦ ind (v a) (u a)) = {a | ENNReal.ofReal (u a) < v a}.indicator 1 from
      funext fun a ↦ by simp only [ind, Set.indicator, Pi.one_apply, mem_ofPred_eq]]
    exact measurable_const.indicator (measurableSet_lt (ENNReal.measurable_ofReal.comp hu) hv)
  have hmi : ∀ a : ℝ≥0∞, Measurable (ind a) := fun _ ↦ hm_ic measurable_id measurable_const
  have hlayer : ∀ a : ℝ≥0∞, a = ∫⁻ r, ind a r ∂μI := fun a ↦ by
    have hm := measurableSet_lt ENNReal.measurable_ofReal (measurable_const (a := a))
    rw [lintegral_indicator_one hm, Measure.restrict_apply hm]
    rcases eq_or_ne a ∞ with rfl | ha
    · rw [show {u : ℝ | ENNReal.ofReal u < ∞} ∩ Ioi (0 : ℝ) = Ioi 0 by ext; simp, Real.volume_Ioi]
    · rw [show {u : ℝ | ENNReal.ofReal u < a} ∩ Ioi (0 : ℝ) = Ioo 0 a.toReal by
        ext u; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, (ENNReal.ofReal_lt_iff_lt_toReal h2.le ha).1 h1⟩,
          fun ⟨h1, h2⟩ ↦ ⟨(ENNReal.ofReal_lt_iff_lt_toReal h1.le ha).2 h2, h1⟩⟩,
        Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal ha]
  let F : (ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ≥0∞ := fun q ↦
    ind (f q.1.1) q.2.1 * ind (g (q.1.1 - q.1.2)) q.2.2.1 * ind (h q.1.2) q.2.2.2
  have hFm : Measurable F := ((hm_ic (measurable_fst.comp measurable_snd)
      (hf.comp (measurable_fst.comp measurable_fst))).mul (hm_ic (measurable_fst.comp
        (measurable_snd.comp measurable_snd)) (hg.comp ((measurable_fst.comp measurable_fst).sub
          (measurable_snd.comp measurable_fst))))).mul (hm_ic (measurable_snd.comp
      (measurable_snd.comp measurable_snd)) (hh.comp (measurable_snd.comp measurable_fst)))
  let νxy : Measure (ℝ × ℝ) := μC.prod μC
  have hpoint : ∀ xy : ℝ × ℝ, f xy.1 * g (xy.1 - xy.2) * h xy.2 =
      ∫⁻ rst : ℝ × ℝ × ℝ, F (xy, rst) ∂(μI.prod (μI.prod μI)) := fun ⟨x, y⟩ ↦ by
    have hmr : Measurable fun rst ↦ F ((x, y), rst) :=
      hFm.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ hmr.aemeasurable]
    simp_rw [show ∀ r : ℝ, (∫⁻ st : ℝ × ℝ, F ((x, y), (r, st)) ∂(μI.prod μI)) =
      ∫⁻ s, ∫⁻ t, F ((x, y), (r, s, t)) ∂μI ∂μI from fun _ ↦
        lintegral_prod _ (hmr.comp (measurable_const.prodMk measurable_id)).aemeasurable]
    rw [mul_assoc, hlayer (f x), hlayer (g (x - y)), hlayer (h y), ← lintegral_mul_const _ (hmi _)]
    refine lintegral_congr fun _ ↦ ?_
    rw [← lintegral_mul_const _ (hmi _), ← lintegral_const_mul _ ((hmi _).mul_const _)]
    exact lintegral_congr fun _ ↦ by rw [← mul_assoc, ← lintegral_const_mul _ (hmi _)]
  have hLHS : (∫⁻ x, ∫⁻ y, f x * g (x - y) * h y ∂μC ∂μC) =
      ∫⁻ xy : ℝ × ℝ, f xy.1 * g (xy.1 - xy.2) * h xy.2 ∂νxy := (lintegral_prod _ (((hf.comp
        measurable_fst).mul (hg.comp (measurable_fst.sub measurable_snd))).mul
          (hh.comp measurable_snd)).aemeasurable).symm
  have hInt : Measurable fun rst ↦ ∫⁻ xy : ℝ × ℝ, F (xy, rst) ∂νxy :=
    Measurable.lintegral_prod_right' (hFm.comp measurable_swap)
  rw [hLHS, lintegral_congr hpoint, lintegral_lintegral_swap hFm.aemeasurable,
    lintegral_prod _ hInt.aemeasurable]
  refine lintegral_congr fun r ↦ ?_
  have hmr : Measurable fun st : ℝ × ℝ ↦ ∫⁻ xy : ℝ × ℝ, F (xy, (r, st)) ∂νxy :=
    hInt.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ hmr.aemeasurable]; refine lintegral_congr fun s ↦ lintegral_congr fun t ↦ ?_
  rw [lintegral_prod (fun xy ↦ F (xy, (r, s, t)))
    (hFm.comp (measurable_id.prodMk measurable_const)).aemeasurable]
  exact lintegral_congr fun _ ↦ lintegral_congr fun _ ↦ by
    simp only [F, ind, Set.indicator, Pi.one_apply, mem_ofPred_eq]

/-- **Circle Riesz Rearrangement Inequality (`ℝ≥0∞` form)**: for measurable
`f, g, h : ℝ → ℝ≥0∞` where `g` is `2 * π`-periodic, even, and antitone on `(0, π)`,
$$\int_{-\pi}^{\pi} \int_{-\pi}^{\pi} f(x)\,g(x - y)\,h(y)\,dy\,dx
  \le \int_{-\pi}^{\pi} \int_{-\pi}^{\pi} f^*(x)\,g(x - y)\,h^*(y)\,dy\,dx.$$ -/
theorem lintegral_circle_riesz_le {f g h : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hg_per : Function.Periodic g (2 * π)) (hg_even : ∀ x, g (-x) = g x)
    (hg_anti : AntitoneOn g (Ioo 0 π)) :
    (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π, f x * g (x - y) * h y) ≤
      ∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
        periodicSymmDecreasingRearr f x * g (x - y) * periodicSymmDecreasingRearr h y := by
  rw [lintegral_circle_triple_eq_layerCake hf hg hh, lintegral_circle_triple_eq_layerCake
    (measurable_periodicSymmDecreasingRearr f) hg (measurable_periodicSymmDecreasingRearr h)]
  refine setLIntegral_mono' measurableSet_Ioi fun u _ ↦ setLIntegral_mono' measurableSet_Ioi
    fun s _ ↦ setLIntegral_mono' measurableSet_Ioi fun t _ ↦ ?_
  have hV_top : volume (Ioo (-π) π) ≠ ∞ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hEq_of : ∀ (q : ℝ → ℝ≥0∞) (v : ℝ),
      {x | ENNReal.ofReal v < periodicSymmDecreasingRearr q x} ∩ Ioo (-π) π =ᵐ[volume]
        Ioo (-(volume ({y | ENNReal.ofReal v < q y} ∩ Ioo (-π) π)).toReal / 2)
          ((volume ({y | ENNReal.ofReal v < q y} ∩ Ioo (-π) π)).toReal / 2) ∩ Ioo (-π) π :=
    fun q v ↦ EventuallyEqSet.of_eq <| by
      let S := {y | ENNReal.ofReal v < q y} ∩ Ioo (-π) π
      have hfin : volume S ≠ ∞ := ne_top_of_le_ne_top hV_top (measure_mono inter_subset_right)
      have hle2π : (volume S).toReal ≤ 2 * π := by
        have hm := ENNReal.toReal_mono hV_top (measure_mono (inter_subset_right : S ⊆ Ioo (-π) π))
        rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])] at hm; linarith
      rw [inter_eq_left.2 (Ioo_subset_Ioo (by linarith) (by linarith))]
      ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]
      refine ⟨fun ⟨hx1, hx2⟩ ↦ ?_, fun hx ↦ ?_⟩
      · have hlt := (lt_periodicSymmDecreasingRearr_iff_of_mem_Ioo hx2).1 hx1
        have hpos : 0 < (volume S).toReal := ENNReal.toReal_pos (pos_of_gt hlt).ne' hfin
        rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_lt_ofReal_iff hpos] at hlt
        simpa only [neg_div] using abs_lt.1 (by linarith : |x| < (volume S).toReal / 2)
      · have hxI : x ∈ Ioo (-π) π := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        refine ⟨(lt_periodicSymmDecreasingRearr_iff_of_mem_Ioo hxI).2 ?_, hxI⟩
        rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_lt_ofReal_iff (by linarith [hx.1, hx.2])]
        linarith [show |x| < (volume S).toReal / 2 from abs_lt.2
          ⟨by linarith [hx.1], by linarith [hx.2]⟩]
  have hind : {z | ENNReal.ofReal s < g z}.indicator (1 : ℝ → ℝ≥0∞) =ᵐ[volume]
      (circleArc (circleLevelRadius g s)).indicator 1 :=
    (eventuallyEqSet_iff.mp (superlevel_ae_eq_circleArc hg_per hg_even hg_anti s)).mono fun z hz ↦
      by by_cases hzm : z ∈ circleArc (circleLevelRadius g s)
         · rw [Set.indicator_of_mem (hz.2 hzm), Set.indicator_of_mem hzm]
         · rw [Set.indicator_of_notMem (mt hz.1 hzm), Set.indicator_of_notMem hzm]
  have hcongr : ∀ {A B : Set ℝ}, (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
        A.indicator (1 : ℝ → ℝ≥0∞) x * {z | ENNReal.ofReal s < g z}.indicator 1 (x - y) *
          B.indicator 1 y) = circleRieszSet (circleLevelRadius g s) A B := fun {A B} ↦
    setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ lintegral_congr_ae <| by
      filter_upwards [ae_restrict_of_ae ((Measure.measurePreserving_sub_left (volume : Measure ℝ)
        x).quasiMeasurePreserving.ae_eq_comp hind)] with y hy
      dsimp only [Function.comp_def] at hy; rw [hy]
  rw [hcongr, hcongr, circleRieszSet_congr_ae (hEq_of f u) (hEq_of h t)]
  exact circleRieszSet_le_rearr (circleLevelRadius g s)
    (measurableSet_lt measurable_const hf) (measurableSet_lt measurable_const hh)

/-- **Circle Riesz Rearrangement Inequality (real Bochner integral form)**: for nonnegative
measurable `f, g, h : ℝ → ℝ` where `g` is `2 * π`-periodic, even, and antitone on `(0, π)`,
assuming joint integrability on `(-π, π) × (-π, π)`,
$$\int_{-\pi}^{\pi} \int_{-\pi}^{\pi} f(x)\,g(x - y)\,h(y)\,dy\,dx
  \le \int_{-\pi}^{\pi} \int_{-\pi}^{\pi} f^*(x)\,g(x - y)\,h^*(y)\,dy\,dx.$$ -/
theorem integral_circle_riesz_le {f g h : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x) (hh_nn : ∀ x, 0 ≤ h x)
    (hg_per : Function.Periodic g (2 * π)) (hg_even : ∀ x, g (-x) = g x)
    (hg_anti : AntitoneOn g (Ioo 0 π))
    (h_int : Integrable (fun p : ℝ × ℝ ↦ f p.1 * g (p.1 - p.2) * h p.2)
      ((volume.restrict (Ioo (-π) π)).prod (volume.restrict (Ioo (-π) π))))
    (h_int_rearr : Integrable (fun p : ℝ × ℝ ↦
      periodicSymmDecreasingRearrReal f p.1 * g (p.1 - p.2) *
        periodicSymmDecreasingRearrReal h p.2)
      ((volume.restrict (Ioo (-π) π)).prod (volume.restrict (Ioo (-π) π)))) :
    (∫ x in Ioo (-π) π, ∫ y in Ioo (-π) π, f x * g (x - y) * h y) ≤
      ∫ x in Ioo (-π) π, ∫ y in Ioo (-π) π,
        periodicSymmDecreasingRearrReal f x * g (x - y) *
          periodicSymmDecreasingRearrReal h y := by
  set μC : Measure ℝ := volume.restrict (Ioo (-π) π)
  have : IsFiniteMeasure μC := ⟨by simp [μC, Real.volume_Ioo]⟩
  let fE := fun z ↦ ENNReal.ofReal (f z); let gE := fun z ↦ ENNReal.ofReal (g z)
  let hE := fun z ↦ ENNReal.ofReal (h z)
  have hae_fin : ∀ {q : ℝ → ℝ}, Measurable q → (∀ᵐ x ∂μC,
      periodicSymmDecreasingRearr (fun z ↦ ENNReal.ofReal (q z)) x ≠ ∞) := fun {q} hq ↦ by
    let qE := fun z ↦ ENNReal.ofReal (q z)
    have h_tend : ∀ {u : ℝ → ℝ≥0∞}, Measurable u → Tendsto (fun n : ℕ ↦ μC {y | (n : ℝ≥0∞) < u y})
        atTop (𝓝 (μC {x | u x = ∞})) := fun {u} hu ↦ by
      rw [show {x | u x = ∞} = ⋂ n : ℕ, {x | (n : ℝ≥0∞) < u x} by
        ext x; simp only [mem_ofPred_eq, mem_iInter]; exact ⟨fun h n ↦ h ▸ ENNReal.natCast_lt_top n,
          fun h ↦ by_contra fun hne ↦ let ⟨n, hn⟩ := ENNReal.exists_nat_gt hne; (h n).not_ge hn.le⟩]
      exact tendsto_measure_iInter_atTop (fun n ↦ (hu measurableSet_Ioi).nullMeasurableSet)
        (fun _ _ hmn _ hx ↦ lt_of_le_of_lt (Nat.cast_le.2 hmn) (show (_ : ℝ≥0∞) < _ from hx))
        ⟨0, measure_ne_top μC _⟩
    have ht1 : Tendsto (fun n : ℕ ↦ μC {y | (n : ℝ≥0∞) < qE y}) atTop
        (𝓝 (μC {x | periodicSymmDecreasingRearr qE x = ∞})) := by
      simp_rw [show ∀ n : ℕ, μC {y | (n : ℝ≥0∞) < qE y} =
          μC {y | (n : ℝ≥0∞) < periodicSymmDecreasingRearr qE y} from fun n ↦
        ((periodicSymmDecreasingRearr_equimeasurable_Ioo qE).measure_setOf_lt_eq n).symm]
      exact h_tend (measurable_periodicSymmDecreasingRearr qE)
    have ht0 : Tendsto (fun n : ℕ ↦ μC {y | (n : ℝ≥0∞) < qE y}) atTop (𝓝 0) := by
      have h0 : {x | qE x = ∞} = ∅ := by ext y; simp [qE, ENNReal.ofReal_ne_top]
      have ht := h_tend (u := qE) (ENNReal.measurable_ofReal.comp hq); rwa [h0, measure_empty] at ht
    rw [ae_iff]; simp only [ne_eq, not_not]; exact tendsto_nhds_unique ht1 ht0
  have htoReal_eq : ∀ (u v : ℝ → ℝ), (∀ x, 0 ≤ u x) → (∀ x, 0 ≤ v x) →
      Integrable (fun p : ℝ × ℝ ↦ u p.1 * g (p.1 - p.2) * v p.2) (μC.prod μC) →
      ((∫ x in Ioo (-π) π, ∫ y in Ioo (-π) π, u x * g (x - y) * v y) =
        (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
          ENNReal.ofReal (u x) * gE (x - y) * ENNReal.ofReal (v y)).toReal) ∧
      (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
        ENNReal.ofReal (u x) * gE (x - y) * ENNReal.ofReal (v y)) ≠ ∞ := fun u v hu hv hi ↦ by
    have hnn : ∀ p : ℝ × ℝ, 0 ≤ u p.1 * g (p.1 - p.2) * v p.2 := fun p ↦
      mul_nonneg (mul_nonneg (hu p.1) (hg_nn (p.1 - p.2))) (hv p.2)
    have hl : (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
          ENNReal.ofReal (u x) * gE (x - y) * ENNReal.ofReal (v y)) =
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (u p.1 * g (p.1 - p.2) * v p.2) ∂(μC.prod μC) := by
      simp_rw [show ∀ x y : ℝ, ENNReal.ofReal (u x) * gE (x - y) * ENNReal.ofReal (v y) =
        ENNReal.ofReal (u x * g (x - y) * v y) from fun x y ↦ by
          rw [ENNReal.ofReal_mul (mul_nonneg (hu x) (hg_nn (x - y))), ENNReal.ofReal_mul (hu x)]]
      exact (lintegral_prod _ (ENNReal.measurable_ofReal.comp_aemeasurable
        hi.aestronglyMeasurable.aemeasurable)).symm
    refine ⟨?_, (hl.trans_lt ((hasFiniteIntegral_iff_ofReal (.of_forall hnn)).mp
      hi.hasFiniteIntegral)).ne⟩
    rw [← integral_prod _ hi, integral_eq_lintegral_of_nonneg_ae (.of_forall hnn)
      hi.aestronglyMeasurable, hl]
  obtain ⟨hL_eq, _⟩ := htoReal_eq f h hf_nn hh_nn h_int
  obtain ⟨hR_eq, hR_fin⟩ := htoReal_eq (periodicSymmDecreasingRearrReal f)
    (periodicSymmDecreasingRearrReal h) (fun _ ↦ ENNReal.toReal_nonneg)
    (fun _ ↦ ENNReal.toReal_nonneg) h_int_rearr
  have hrearr_eq : (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
      ENNReal.ofReal (periodicSymmDecreasingRearrReal f x) * gE (x - y) *
        ENNReal.ofReal (periodicSymmDecreasingRearrReal h y)) =
      ∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
        periodicSymmDecreasingRearr fE x * gE (x - y) * periodicSymmDecreasingRearr hE y :=
    lintegral_congr_ae <| (hae_fin hf).mono fun x hx ↦ lintegral_congr_ae <|
      (hae_fin hh).mono fun y hy ↦ by
        simp only [periodicSymmDecreasingRearrReal_apply, ENNReal.ofReal_toReal hx,
          ENNReal.ofReal_toReal hy, fE, hE]
  rw [hL_eq, hR_eq, hrearr_eq]
  exact ENNReal.toReal_mono (hrearr_eq ▸ hR_fin) (lintegral_circle_riesz_le
    (ENNReal.measurable_ofReal.comp hf) (ENNReal.measurable_ofReal.comp hg)
    (ENNReal.measurable_ofReal.comp hh) (fun x ↦ by simp [gE, hg_per x])
    (fun x ↦ by simp [gE, hg_even x]) fun x hx y hy hxy ↦ ENNReal.ofReal_le_ofReal
      (hg_anti hx hy hxy))

end CircleRieszInequality

end MeasureTheory
