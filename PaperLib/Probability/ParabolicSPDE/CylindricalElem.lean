module

public import PaperLib.Probability.ParabolicSPDE.BesselKernel
public import PaperLib.Probability.ParabolicSPDE.MartingaleBDG
public import PaperLib.Probability.VariationalSPDE.CylindricalNoise

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.BrownianMotion.Integral.Elementary

/-!
# Elementary Cylindrical Stochastic Integrals and Stopped $L^2$ Comparisons

Provides continuous-time elementary cylindrical stochastic integrals `cylElemIntegral` against a
cylindrical pre-Brownian family `β : ℕ → ℝ≥0 → Ω → ℝ`, their quadratic variation
`cylElemQuadVar`, martingale and BDG $L^p$ upper bounds via `MartingaleBDG`, exact stopped $L^2$
comparison with `IsCylindricalWienerIntegral`, mode-integral $\mathcal{F}_t$-measurability, and
an $L^2$ bound for time-averaged elementary increments used in stochastic Fubini arguments.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Finset TauCeti
open scoped NNReal ENNReal

namespace ProbabilityTheory

section ElementaryDefs

variable {Ω : Type*}

/-- Piecewise-constant finite-mode cylindrical elementary integrand on grid `u` through step `n`
and modes `k < K`. -/
@[expose] noncomputable def cylElemIntegrand (u : ℕ → ℝ≥0) (n K : ℕ) (c : ℕ → Ω → ℕ → ℝ)
    (r : ℝ≥0) (ω : Ω) (k : ℕ) : ℝ :=
  if k < K then ∑ j ∈ range n, (Set.Ioc (u j) (u (j + 1))).indicator (fun _ => c j ω k) r else 0

/-- Continuous-time elementary cylindrical stochastic integral against `β`. -/
@[expose] noncomputable def cylElemIntegral (β : ℕ → ℝ≥0 → Ω → ℝ) (u : ℕ → ℝ≥0) (n K : ℕ)
    (c : ℕ → Ω → ℕ → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ j ∈ range n, ∑ k ∈ range K,
    c j ω k * (β k (min t (u (j + 1))) ω - β k (min t (u j)) ω)

/-- Quadratic variation process of `cylElemIntegral`. -/
@[expose] noncomputable def cylElemQuadVar (u : ℕ → ℝ≥0) (n K : ℕ) (c : ℕ → Ω → ℕ → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ j ∈ range n, (∑ k ∈ range K, (c j ω k) ^ 2) *
    ((min t (u (j + 1)) : ℝ) - (min t (u j) : ℝ))

/-- Definitional formula for `cylElemIntegrand`. -/
theorem cylElemIntegrand_def (u : ℕ → ℝ≥0) (n K : ℕ) (c : ℕ → Ω → ℕ → ℝ)
    (r : ℝ≥0) (ω : Ω) (k : ℕ) :
    cylElemIntegrand u n K c r ω k =
      if k < K then ∑ j ∈ range n, (Set.Ioc (u j) (u (j + 1))).indicator (fun _ => c j ω k) r
      else 0 := rfl

/-- Pointwise evaluation of `cylElemIntegrand` for modes `k ≥ K`. -/
@[simp] theorem cylElemIntegrand_of_ge (u : ℕ → ℝ≥0) (n K : ℕ) (c : ℕ → Ω → ℕ → ℝ)
    (r : ℝ≥0) (ω : Ω) {k : ℕ} (hk : K ≤ k) :
    cylElemIntegrand u n K c r ω k = 0 := ite_eq_right (not_lt.mpr hk)

/-- Pointwise evaluation of `cylElemIntegrand` when `K = 0`. -/
theorem cylElemIntegrand_zero_modes (u : ℕ → ℝ≥0) (n : ℕ) (c : ℕ → Ω → ℕ → ℝ)
    (r : ℝ≥0) (ω : Ω) (k : ℕ) :
    cylElemIntegrand u n 0 c r ω k = 0 := ite_eq_right (Nat.not_lt_zero k)

/-- Definitional formula for `cylElemIntegral`. -/
theorem cylElemIntegral_def (β : ℕ → ℝ≥0 → Ω → ℝ) (u : ℕ → ℝ≥0) (n K : ℕ)
    (c : ℕ → Ω → ℕ → ℝ) (t : ℝ≥0) (ω : Ω) :
    cylElemIntegral β u n K c t ω =
      ∑ j ∈ range n, ∑ k ∈ range K,
        c j ω k * (β k (min t (u (j + 1))) ω - β k (min t (u j)) ω) := rfl

/-- At `t = 0`, `cylElemIntegral` vanishes. -/
@[simp] theorem cylElemIntegral_zero_time (β : ℕ → ℝ≥0 → Ω → ℝ) (u : ℕ → ℝ≥0) (n K : ℕ)
    (c : ℕ → Ω → ℕ → ℝ) (ω : Ω) :
    cylElemIntegral β u n K c 0 ω = 0 := by
  simp [cylElemIntegral]

/-- With `K = 0` modes, `cylElemIntegral` vanishes. -/
@[simp] theorem cylElemIntegral_zero_modes (β : ℕ → ℝ≥0 → Ω → ℝ) (u : ℕ → ℝ≥0) (n : ℕ)
    (c : ℕ → Ω → ℕ → ℝ) (t : ℝ≥0) (ω : Ω) :
    cylElemIntegral β u n 0 c t ω = 0 := by
  simp [cylElemIntegral]

/-- Subtraction linearity of `cylElemIntegral` in the coefficient array `c`. -/
theorem cylElemIntegral_sub (β : ℕ → ℝ≥0 → Ω → ℝ) (u : ℕ → ℝ≥0) (n K : ℕ)
    (c₁ c₂ : ℕ → Ω → ℕ → ℝ) (t : ℝ≥0) (ω : Ω) :
    cylElemIntegral β u n K (fun j ω k => c₁ j ω k - c₂ j ω k) t ω =
      cylElemIntegral β u n K c₁ t ω - cylElemIntegral β u n K c₂ t ω := by
  simp [cylElemIntegral, sub_mul, sum_sub_distrib]

/-- Definitional formula for `cylElemQuadVar`. -/
theorem cylElemQuadVar_def (u : ℕ → ℝ≥0) (n K : ℕ) (c : ℕ → Ω → ℕ → ℝ) (t : ℝ≥0) (ω : Ω) :
    cylElemQuadVar u n K c t ω =
      ∑ j ∈ range n, (∑ k ∈ range K, (c j ω k) ^ 2) *
        ((min t (u (j + 1)) : ℝ) - (min t (u j) : ℝ)) := rfl

/-- At `t = 0`, `cylElemQuadVar` vanishes. -/
@[simp] theorem cylElemQuadVar_zero_time (u : ℕ → ℝ≥0) (n K : ℕ) (c : ℕ → Ω → ℕ → ℝ) (ω : Ω) :
    cylElemQuadVar u n K c 0 ω = 0 := by
  simp [cylElemQuadVar]

/-- With `K = 0` modes, `cylElemQuadVar` vanishes. -/
@[simp] theorem cylElemQuadVar_zero_modes (u : ℕ → ℝ≥0) (n : ℕ) (c : ℕ → Ω → ℕ → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    cylElemQuadVar u n 0 c t ω = 0 := by
  simp [cylElemQuadVar]

private theorem grid_step_le {u : ℕ → ℝ≥0} {n : ℕ} (hu : MonotoneOn u (Set.Iic n))
    {j : ℕ} (hj : j < n) : u j ≤ u (j + 1) :=
  hu (Set.mem_Iic.mpr hj.le) (Set.mem_Iic.mpr (Nat.succ_le_of_lt hj)) (Nat.le_succ j)

private theorem clamp_sub_eq {a b s t : ℝ≥0} (hab : a ≤ b) (hst : s ≤ t) (f : ℝ≥0 → ℝ) :
    (f (min t b) - f (min t a)) - (f (min s b) - f (min s a)) =
      f (min (max t a) b) - f (min (max s a) b) := by
  rcases le_total t a with hta | hat
  · have hsa : s ≤ a := hst.trans hta
    have htb : t ≤ b := hta.trans hab
    have hsb : s ≤ b := hsa.trans hab
    simp [min_eq_left htb, min_eq_left hta, min_eq_left hsb, min_eq_left hsa,
      max_eq_right hta, max_eq_right hsa]
  · rcases le_total s a with hsa | has
    · have hsb : s ≤ b := hsa.trans hab
      rcases le_total t b with htb | hbt
      · simp [min_eq_left htb, min_eq_right hat, min_eq_left hsb, min_eq_left hsa,
          max_eq_left hat, max_eq_right hsa, min_eq_left hab]
      · simp [min_eq_right hbt, min_eq_right hat, min_eq_left hsb, min_eq_left hsa,
          max_eq_left hat, max_eq_right hsa, min_eq_left hab]
    · rcases le_total t b with htb | hbt
      · have hsb : s ≤ b := hst.trans htb
        simp [min_eq_left htb, min_eq_right hat, min_eq_left hsb, min_eq_right has,
          max_eq_left hat, max_eq_left has]
      · rcases le_total s b with hsb | hbs
        · simp [min_eq_right hbt, min_eq_right hat, min_eq_left hsb, min_eq_right has,
            max_eq_left hat, max_eq_left has]
        · simp [min_eq_right hbt, min_eq_right hat, min_eq_right hbs, min_eq_right has,
            max_eq_left hat, max_eq_left has]

private theorem clamp_bounds {a b s t : ℝ≥0} (hab : a ≤ b) (hst : s ≤ t) :
    a ≤ min (max s a) b ∧ min (max s a) b ≤ min (max t a) b ∧ min (max t a) b ≤ b ∧
      (min (max s a) b = min (max t a) b ∨ s ≤ min (max s a) b) := by
  refine ⟨le_min (le_max_right s a) hab,
    min_le_min_right b (max_le_max_right a hst), min_le_right _ _, ?_⟩
  rcases le_total s b with hsb | hbs
  · right; exact le_min (le_max_left s a) hsb
  · left
    have htb : b ≤ t := hbs.trans hst
    rw [min_eq_right (hbs.trans (le_max_left s a)), min_eq_right (htb.trans (le_max_left t a))]

/-- `cylElemQuadVar` is nonnegative whenever `u` is monotone through `n`. -/
theorem cylElemQuadVar_nonneg {u : ℕ → ℝ≥0} {n K : ℕ} (hu : MonotoneOn u (Set.Iic n))
    (c : ℕ → Ω → ℕ → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 ≤ cylElemQuadVar u n K c t ω := by
  refine sum_nonneg fun j hj => mul_nonneg (sum_nonneg fun _ _ => sq_nonneg _) ?_
  have hle : min t (u j) ≤ min t (u (j + 1)) :=
    min_le_min_left t (grid_step_le hu (mem_range.mp hj))
  exact sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle)

/-- `cylElemQuadVar` is nondecreasing in time `t` whenever `u` is monotone through `n`. -/
theorem cylElemQuadVar_mono {u : ℕ → ℝ≥0} {n K : ℕ} (hu : MonotoneOn u (Set.Iic n))
    (c : ℕ → Ω → ℕ → ℝ) (ω : Ω) :
    Monotone (fun t => cylElemQuadVar u n K c t ω) := by
  intro s t hst
  refine sum_le_sum fun j hj => ?_
  have hab : u j ≤ u (j + 1) := grid_step_le hu (mem_range.mp hj)
  have hsub : ((min t (u (j + 1)) : ℝ) - (min t (u j) : ℝ)) -
      ((min s (u (j + 1)) : ℝ) - (min s (u j) : ℝ)) =
      (min (max t (u j)) (u (j + 1)) : ℝ) - (min (max s (u j)) (u (j + 1)) : ℝ) :=
    clamp_sub_eq hab hst (fun r : ℝ≥0 => (r : ℝ))
  have hle : (min s (u (j + 1)) : ℝ) - (min s (u j) : ℝ) ≤
      (min t (u (j + 1)) : ℝ) - (min t (u j) : ℝ) := by
    have hnn : (0 : ℝ) ≤ (min (max t (u j)) (u (j + 1)) : ℝ) -
        (min (max s (u j)) (u (j + 1)) : ℝ) :=
      sub_nonneg.mpr (NNReal.coe_le_coe.mpr (clamp_bounds hab hst).2.1)
    linarith
  exact mul_le_mul_of_nonneg_left hle (sum_nonneg fun _ _ => sq_nonneg _)

/-- Path continuity of `cylElemIntegral` when every coordinate `β k · ω` is continuous. -/
theorem continuous_cylElemIntegral {β : ℕ → ℝ≥0 → Ω → ℝ} {u : ℕ → ℝ≥0} {n K : ℕ}
    {c : ℕ → Ω → ℕ → ℝ} {ω : Ω} (hβ_cont : ∀ k, Continuous (fun t => β k t ω)) :
    Continuous (fun t => cylElemIntegral β u n K c t ω) := by
  refine continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ => ?_
  exact continuous_const.mul
    (((hβ_cont k).comp (continuous_id.min continuous_const)).sub
      ((hβ_cont k).comp (continuous_id.min continuous_const)))

/-- Path continuity of `cylElemQuadVar`. -/
theorem continuous_cylElemQuadVar (u : ℕ → ℝ≥0) (n K : ℕ) (c : ℕ → Ω → ℕ → ℝ) (ω : Ω) :
    Continuous (fun t => cylElemQuadVar u n K c t ω) := by
  refine continuous_finsetSum _ fun j _ => continuous_const.mul ?_
  exact (NNReal.continuous_coe.comp (continuous_id.min continuous_const)).sub
    (NNReal.continuous_coe.comp (continuous_id.min continuous_const))

/-- Adaptedness of `cylElemIntegral` to `ℱ`. -/
theorem stronglyAdapted_cylElemIntegral {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ} {u : ℕ → ℝ≥0} {n K : ℕ} {c : ℕ → Ω → ℕ → ℝ}
    (hβ : IsCylindricalPreBrownian ℱ β P) (hu : MonotoneOn u (Set.Iic n))
    (hc_sm : ∀ j < n, ∀ k < K, StronglyMeasurable[ℱ (u j)] (fun ω => c j ω k)) :
    StronglyAdapted ℱ (cylElemIntegral β u n K c) := by
  intro t
  refine Finset.stronglyMeasurable_fun_sum (range n) fun j hj =>
    Finset.stronglyMeasurable_fun_sum (range K) fun k hk => ?_
  have hj' := mem_range.mp hj
  have hk' := mem_range.mp hk
  rcases le_total t (u j) with htu | hut
  · have htu' : t ≤ u (j + 1) := htu.trans (grid_step_le hu hj')
    have hzero : (fun ω => c j ω k * (β k (min t (u (j + 1))) ω - β k (min t (u j)) ω)) =
        fun _ => (0 : ℝ) := by
      ext ω; simp [min_eq_left htu, min_eq_left htu']
    rw [hzero]
    exact stronglyMeasurable_const
  · exact ((hc_sm j hj' k hk').mono (ℱ.mono hut)).mul
      (((hβ.stronglyAdapted k).stronglyMeasurable_le (min_le_left t (u (j + 1)))).sub
        ((hβ.stronglyAdapted k).stronglyMeasurable_le (min_le_left t (u j))))

/-- Adaptedness of `cylElemQuadVar` to `ℱ`. -/
theorem stronglyAdapted_cylElemQuadVar {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {u : ℕ → ℝ≥0} {n K : ℕ} {c : ℕ → Ω → ℕ → ℝ}
    (hu : MonotoneOn u (Set.Iic n))
    (hc_sm : ∀ j < n, ∀ k < K, StronglyMeasurable[ℱ (u j)] (fun ω => c j ω k)) :
    StronglyAdapted ℱ (cylElemQuadVar u n K c) := by
  intro t
  refine Finset.stronglyMeasurable_fun_sum (range n) fun j hj => ?_
  have hj' := mem_range.mp hj
  rcases le_total t (u j) with htu | hut
  · have htu' : t ≤ u (j + 1) := htu.trans (grid_step_le hu hj')
    have hzero : (fun ω => (∑ k ∈ range K, (c j ω k) ^ 2) *
        ((min t (u (j + 1)) : ℝ) - (min t (u j) : ℝ))) = fun _ => (0 : ℝ) := by
      ext ω
      rw [min_eq_left (NNReal.coe_le_coe.mpr htu), min_eq_left (NNReal.coe_le_coe.mpr htu'),
        sub_self, mul_zero]
    rw [hzero]
    exact stronglyMeasurable_const
  · refine (Finset.stronglyMeasurable_fun_sum (range K) fun k hk =>
      ((hc_sm j hj' k (mem_range.mp hk)).mono (ℱ.mono hut)).pow 2).mul stronglyMeasurable_const

end ElementaryDefs

/-! ### `nnvolume` integral continuity and quadratic variation integral identity -/

section NNVolumeIntegral

variable {Ω : Type*}

/-- The indefinite `nnvolume`-integral `t ↦ ∫ r in Set.Ioc 0 t, f r ∂nnvolume` is continuous on
`[0, T]` whenever `f` is `nnvolume`-integrable on `(0, T]`. -/
theorem continuousOn_setIntegral_Ioc_nnvolume₁ {T : ℝ≥0} {f : ℝ≥0 → ℝ}
    (hf : IntegrableOn f (Set.Ioc (0 : ℝ≥0) T) nnvolume) :
    ContinuousOn (fun t : ℝ≥0 => ∫ r in Set.Ioc (0 : ℝ≥0) t, f r ∂nnvolume)
      (Set.Icc (0 : ℝ≥0) T) := by
  intro t₀ ht₀
  let g : ℝ≥0 → ℝ := (Set.Ioc (0 : ℝ≥0) T).indicator f
  have hg_int : Integrable g nnvolume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr hf
  have heq : ∀ t ∈ Set.Icc (0 : ℝ≥0) T,
      (∫ r in Set.Ioc (0 : ℝ≥0) t, f r ∂nnvolume) =
        ∫ r, (Set.Ioc (0 : ℝ≥0) t).indicator g r ∂nnvolume := by
    intro t ht
    rw [integral_indicator measurableSet_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    have hrT : r ∈ Set.Ioc (0 : ℝ≥0) T := ⟨hr.1, hr.2.trans ht.2⟩
    simp [g, hrT]
  rw [ContinuousWithinAt, heq t₀ ht₀]
  have hev : (fun t : ℝ≥0 => ∫ r in Set.Ioc (0 : ℝ≥0) t, f r ∂nnvolume) =ᶠ[𝓝[Set.Icc 0 T] t₀]
      fun t : ℝ≥0 => ∫ r, (Set.Ioc (0 : ℝ≥0) t).indicator g r ∂nnvolume :=
    Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun t ht => heq t ht
  rw [tendsto_congr' hev]
  refine tendsto_integral_filter_of_dominated_convergence (fun r => ‖g r‖)
    (.of_forall fun t => hg_int.aestronglyMeasurable.indicator measurableSet_Ioc)
    (.of_forall fun t => .of_forall fun r => norm_indicator_le_norm_self g r)
    hg_int.norm ?_
  have hne : ∀ᵐ r ∂nnvolume, r ≠ t₀ := by
    rw [ae_iff]
    have hsub : {r : ℝ≥0 | ¬r ≠ t₀} = {t₀} := by ext r; simp
    rw [hsub, measure_singleton]
  filter_upwards [hne] with r hr
  rcases lt_or_gt_of_ne hr with hlt | hgt
  · have hmem : {t : ℝ≥0 | r < t} ∈ 𝓝[Set.Icc 0 T] t₀ :=
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hlt)
    refine tendsto_const_nhds.congr' (Filter.mem_of_superset hmem fun t ht => ?_)
    have hiff : r ∈ Set.Ioc (0 : ℝ≥0) t ↔ r ∈ Set.Ioc (0 : ℝ≥0) t₀ := by
      have ht' : r < t := ht
      simp [Set.mem_Ioc, hlt.le, ht'.le]
    by_cases hr0 : r ∈ Set.Ioc (0 : ℝ≥0) t₀
    · simp [hr0, hiff.mpr hr0]
    · simp [hr0, mt hiff.mp hr0]
  · have hmem : {t : ℝ≥0 | t < r} ∈ 𝓝[Set.Icc 0 T] t₀ :=
      nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hgt)
    refine tendsto_const_nhds.congr' (Filter.mem_of_superset hmem fun t ht => ?_)
    have h1 : r ∉ Set.Ioc (0 : ℝ≥0) t := fun h => not_lt_of_ge h.2 ht
    have h2 : r ∉ Set.Ioc (0 : ℝ≥0) t₀ := fun h => not_lt_of_ge h.2 hgt
    simp [h1, h2]

private theorem Ioc_zero_inter_Ioc {t a b : ℝ≥0} (hab : a ≤ b) :
    Set.Ioc (0 : ℝ≥0) t ∩ Set.Ioc a b = Set.Ioc (min t a) (min t b) := by
  ext r
  simp only [Set.mem_inter_iff, Set.mem_Ioc]
  constructor
  · rintro ⟨⟨_, hrt⟩, ⟨har, hrb⟩⟩
    exact ⟨min_lt_iff.mpr (Or.inr har), le_min hrt hrb⟩
  · rintro ⟨hl, hr⟩
    have hrt : r ≤ t := hr.trans (min_le_left _ _)
    have hrb : r ≤ b := hr.trans (min_le_right _ _)
    have har : a < r := by
      rcases le_total t a with hta | hat
      · exfalso
        have htb : t ≤ b := hta.trans hab
        rw [min_eq_left hta] at hl
        rw [min_eq_left htb] at hr
        exact not_lt_of_ge hr hl
      · rwa [min_eq_right hat] at hl
    exact ⟨⟨lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ a) har, hrt⟩, ⟨har, hrb⟩⟩

/-- Disjointness of grid intervals `(u j₁, u (j₁ + 1)]` and `(u j₂, u (j₂ + 1)]`. -/
private theorem pairwiseDisjoint_grid_Ioc {u : ℕ → ℝ≥0} {n : ℕ} (hu : MonotoneOn u (Set.Iic n)) :
    (range n : Set ℕ).PairwiseDisjoint (fun j => Set.Ioc (u j) (u (j + 1))) := by
  intro j₁ hj₁ j₂ hj₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro r hr₁ hr₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : u (j₁ + 1) ≤ u j₂ :=
      hu (Set.mem_Iic.mpr (Nat.succ_le_of_lt (mem_range.mp hj₁)))
        (Set.mem_Iic.mpr (mem_range.mp hj₂).le) (Nat.succ_le_of_lt hlt)
    exact not_lt_of_ge (hr₁.2.trans hle) hr₂.1
  · have hle : u (j₂ + 1) ≤ u j₁ :=
      hu (Set.mem_Iic.mpr (Nat.succ_le_of_lt (mem_range.mp hj₂)))
        (Set.mem_Iic.mpr (mem_range.mp hj₁).le) (Nat.succ_le_of_lt hgt)
    exact not_lt_of_ge (hr₂.2.trans hle) hr₁.1

/-- Pointwise square expansion for `cylElemIntegrand` on a monotone grid. -/
theorem cylElemIntegrand_sq_eq {u : ℕ → ℝ≥0} {n K : ℕ} (hu : MonotoneOn u (Set.Iic n))
    (c : ℕ → Ω → ℕ → ℝ) (r : ℝ≥0) (ω : Ω) {k : ℕ} (hk : k < K) :
    (cylElemIntegrand u n K c r ω k) ^ 2 =
      ∑ j ∈ range n, (Set.Ioc (u j) (u (j + 1))).indicator (fun _ => (c j ω k) ^ 2) r := by
  rw [cylElemIntegrand, ite_eq_left hk]
  have hdisj := pairwiseDisjoint_grid_Ioc hu
  by_cases hex : ∃ j ∈ range n, r ∈ Set.Ioc (u j) (u (j + 1))
  · obtain ⟨j₀, hj₀, hr₀⟩ := hex
    have hsum1 : (∑ j ∈ range n, (Set.Ioc (u j) (u (j + 1))).indicator (fun _ => c j ω k) r) =
        c j₀ ω k := by
      rw [Finset.sum_eq_single j₀]
      · simp [hr₀]
      · intro j hj hne
        have hnot : r ∉ Set.Ioc (u j) (u (j + 1)) :=
          Set.disjoint_left.mp (hdisj hj₀ hj hne.symm) hr₀
        simp [hnot]
      · intro h; exact absurd hj₀ h
    have hsum2 : (∑ j ∈ range n, (Set.Ioc (u j) (u (j + 1))).indicator (fun _ => (c j ω k) ^ 2) r) =
        (c j₀ ω k) ^ 2 := by
      rw [Finset.sum_eq_single j₀]
      · simp [hr₀]
      · intro j hj hne
        have hnot : r ∉ Set.Ioc (u j) (u (j + 1)) :=
          Set.disjoint_left.mp (hdisj hj₀ hj hne.symm) hr₀
        simp [hnot]
      · intro h; exact absurd hj₀ h
    rw [hsum1, hsum2]
  · push Not at hex
    have h1 : (∑ j ∈ range n, (Set.Ioc (u j) (u (j + 1))).indicator (fun _ => c j ω k) r) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [hex j hj]
    have h2 :
        (∑ j ∈ range n, (Set.Ioc (u j) (u (j + 1))).indicator (fun _ => (c j ω k) ^ 2) r) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [hex j hj]
    rw [h1, h2, zero_pow two_ne_zero]

/-- `cylElemQuadVar` equals the `nnvolume` set integral of the squared elementary integrand. -/
theorem cylElemQuadVar_eq_setIntegral_nnvolume {u : ℕ → ℝ≥0} {n K : ℕ}
    (hu : MonotoneOn u (Set.Iic n)) (c : ℕ → Ω → ℕ → ℝ) (t : ℝ≥0) (ω : Ω) :
    cylElemQuadVar u n K c t ω =
      ∫ r in Set.Ioc (0 : ℝ≥0) t,
        ∑ k ∈ range K, (cylElemIntegrand u n K c r ω k) ^ 2 ∂nnvolume := by
  have hint (j : ℕ) (hj : j ∈ range n) (k : ℕ) :
      IntegrableOn ((Set.Ioc (u j) (u (j + 1))).indicator (fun _ => (c j ω k) ^ 2))
        (Set.Ioc (0 : ℝ≥0) t) nnvolume := by
    refine (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)).indicator
      measurableSet_Ioc
  have hpt (r : ℝ≥0) :
      (∑ k ∈ range K, (cylElemIntegrand u n K c r ω k) ^ 2) =
        ∑ j ∈ range n, ∑ k ∈ range K,
          (Set.Ioc (u j) (u (j + 1))).indicator (fun _ => (c j ω k) ^ 2) r := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk =>
      cylElemIntegrand_sq_eq hu c r ω (mem_range.mp hk)
  simp_rw [hpt]
  rw [integral_finsetSum _ fun j hj => integrable_finsetSum _ fun k _ => hint j hj k]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_finsetSum _ fun k _ => hint j hj k]
  have hab : u j ≤ u (j + 1) := grid_step_le hu (mem_range.mp hj)
  have hmin_le : min t (u j) ≤ min t (u (j + 1)) := min_le_min_left t hab
  have hinter : Set.Ioc (0 : ℝ≥0) t ∩ Set.Ioc (u j) (u (j + 1)) =
      Set.Ioc (min t (u j)) (min t (u (j + 1))) := Ioc_zero_inter_Ioc hab
  have hterm (k : ℕ) :
      (∫ r in Set.Ioc (0 : ℝ≥0) t,
          (Set.Ioc (u j) (u (j + 1))).indicator (fun _ => (c j ω k) ^ 2) r ∂nnvolume) =
        (c j ω k) ^ 2 * ((min t (u (j + 1)) : ℝ) - (min t (u j) : ℝ)) := by
    rw [setIntegral_indicator measurableSet_Ioc, hinter, setIntegral_const, smul_eq_mul,
      Measure.real, nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub hmin_le,
      NNReal.coe_min, NNReal.coe_min, mul_comm]
  simp_rw [hterm, ← Finset.sum_mul]

/-- `cylElemQuadVar` equals `cylindricalBracket (cylElemIntegrand u n K c)`. -/
theorem cylElemQuadVar_eq_cylindricalBracket {u : ℕ → ℝ≥0} {n K : ℕ}
    (hu : MonotoneOn u (Set.Iic n)) (c : ℕ → Ω → ℕ → ℝ) (t : ℝ≥0) (ω : Ω) :
    cylElemQuadVar u n K c t ω = cylindricalBracket (cylElemIntegrand u n K c) t ω := by
  rw [cylElemQuadVar_eq_setIntegral_nnvolume hu c t ω, cylindricalBracket_apply]
  refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
  symm
  exact tsum_eq_sum fun k hk => by
    rw [cylElemIntegrand_of_ge u n K c r ω (not_lt.mp (by simpa [mem_range] using hk)),
      zero_pow two_ne_zero]

end NNVolumeIntegral

/-! ### Martingale property, quadratic variation martingale, and BDG $L^p$ bound -/

section ElementaryMartingale

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}

private theorem memLp_bdd_of_sm [IsProbabilityMeasure P] {s : ℝ≥0} {ξ : Ω → ℝ}
    (hξ_sm : StronglyMeasurable[ℱ s] ξ) {M : ℝ} (hM : ∀ ω, |ξ ω| ≤ M) :
    MemLp ξ 2 P :=
  MemLp.of_bound (hξ_sm.mono (ℱ.le s)).aestronglyMeasurable M
    (ae_of_all P fun ω => by simpa [Real.norm_eq_abs] using hM ω)

/-- `cylElemIntegral` belongs to `L²(P)` at every time `t`. -/
theorem memLp_cylElemIntegral {β : ℕ → ℝ≥0 → Ω → ℝ} {u : ℕ → ℝ≥0} {n K : ℕ}
    {c : ℕ → Ω → ℕ → ℝ} (hβ : IsCylindricalPreBrownian ℱ β P)
    (hu : MonotoneOn u (Set.Iic n))
    (hc_sm : ∀ j < n, ∀ k < K, StronglyMeasurable[ℱ (u j)] (fun ω => c j ω k))
    (hc_bdd : ∀ j < n, ∀ k < K, ∃ M : ℝ, ∀ ω, |c j ω k| ≤ M) (t : ℝ≥0) :
    MemLp (cylElemIntegral β u n K c t) 2 P := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  refine memLp_finsetSum (range n) fun j hj => memLp_finsetSum (range K) fun k hk => ?_
  have hj' := mem_range.mp hj
  have hk' := mem_range.mp hk
  rcases le_total t (u j) with htu | hut
  · have htu' : t ≤ u (j + 1) := htu.trans (grid_step_le hu hj')
    have hzero : (fun ω => c j ω k * (β k (min t (u (j + 1))) ω - β k (min t (u j)) ω)) = 0 := by
      ext ω; simp [min_eq_left htu, min_eq_left htu']
    rw [hzero]
    exact MemLp.zero
  · obtain ⟨M, hM⟩ := hc_bdd j hj' k hk'
    have hmin_eq : min t (u j) = u j := min_eq_right hut
    have hmin_le : u j ≤ min t (u (j + 1)) := le_min hut (grid_step_le hu hj')
    have hterm := (hβ.isFilteredPreBrownianReal k).memLp_mul_sub hmin_le
      (hc_sm j hj' k hk') (memLp_bdd_of_sm (hc_sm j hj' k hk') hM)
    simpa only [hmin_eq] using hterm

/-- `cylElemQuadVar` is `P`-integrable at every time `t`. -/
theorem integrable_cylElemQuadVar [IsProbabilityMeasure P] {u : ℕ → ℝ≥0} {n K : ℕ}
    {c : ℕ → Ω → ℕ → ℝ}
    (hc_sm : ∀ j < n, ∀ k < K, StronglyMeasurable[ℱ (u j)] (fun ω => c j ω k))
    (hc_bdd : ∀ j < n, ∀ k < K, ∃ M : ℝ, ∀ ω, |c j ω k| ≤ M) (t : ℝ≥0) :
    Integrable (cylElemQuadVar u n K c t) P := by
  refine integrable_finsetSum (range n) fun j hj => ?_
  refine Integrable.mul_const (integrable_finsetSum (range K) fun k hk => ?_) _
  obtain ⟨M, hM⟩ := hc_bdd j (mem_range.mp hj) k (mem_range.mp hk)
  exact (memLp_bdd_of_sm (hc_sm j (mem_range.mp hj) k (mem_range.mp hk)) hM).integrable_sq

/-- `cylElemIntegral` is an `ℱ`-martingale under `P`. -/
theorem martingale_cylElemIntegral {β : ℕ → ℝ≥0 → Ω → ℝ} {u : ℕ → ℝ≥0} {n K : ℕ}
    {c : ℕ → Ω → ℕ → ℝ} (hβ : IsCylindricalPreBrownian ℱ β P)
    (hu : MonotoneOn u (Set.Iic n))
    (hc_sm : ∀ j < n, ∀ k < K, StronglyMeasurable[ℱ (u j)] (fun ω => c j ω k))
    (hc_bdd : ∀ j < n, ∀ k < K, ∃ M : ℝ, ∀ ω, |c j ω k| ≤ M) :
    Martingale (cylElemIntegral β u n K c) ℱ P := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  refine ⟨stronglyAdapted_cylElemIntegral hβ hu hc_sm, fun s t hst => ?_⟩
  have hint_t : Integrable (cylElemIntegral β u n K c t) P :=
    (memLp_cylElemIntegral hβ hu hc_sm hc_bdd t).integrable one_le_two
  have hint_s : Integrable (cylElemIntegral β u n K c s) P :=
    (memLp_cylElemIntegral hβ hu hc_sm hc_bdd s).integrable one_le_two
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) hint_t
    (fun _ _ _ => hint_s.integrableOn) (fun A hA _ => ?_)
    (stronglyAdapted_cylElemIntegral hβ hu hc_sm s).aestronglyMeasurable).symm
  suffices hzero : ∫ ω in A, (cylElemIntegral β u n K c t ω -
      cylElemIntegral β u n K c s ω) ∂P = 0 by
    rw [integral_sub hint_t.integrableOn hint_s.integrableOn] at hzero
    linarith
  have hsub (ω : Ω) :
      cylElemIntegral β u n K c t ω - cylElemIntegral β u n K c s ω =
        ∑ j ∈ range n, ∑ k ∈ range K, c j ω k *
          (β k (min (max t (u j)) (u (j + 1))) ω - β k (min (max s (u j)) (u (j + 1))) ω) := by
    simp only [cylElemIntegral, ← sum_sub_distrib, ← mul_sub]
    refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k _ => ?_
    rw [clamp_sub_eq (grid_step_le hu (mem_range.mp hj)) hst (fun r => β k r ω)]
  simp_rw [hsub]
  rw [integral_finsetSum _ fun j hj => ?_]
  · refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := mem_range.mp hj
    have hab := grid_step_le hu hj'
    obtain ⟨hap, hpq, _, hcases⟩ := clamp_bounds hab hst
    rcases hcases with heq | hsp
    · simp [heq]
    · rw [integral_finsetSum _ fun k hk => ?_]
      · refine Finset.sum_eq_zero fun k hk => ?_
        have hk' := mem_range.mp hk
        obtain ⟨M, hM⟩ := hc_bdd j hj' k hk'
        have hsm_p : StronglyMeasurable[ℱ (min (max s (u j)) (u (j + 1)))]
            (fun ω => c j ω k) := (hc_sm j hj' k hk').mono (ℱ.mono hap)
        have hA_p : MeasurableSet[ℱ (min (max s (u j)) (u (j + 1)))] A := ℱ.mono hsp A hA
        have hz := hβ.setIntegral_smul_sub_eq_zero (H := ℝ) k hpq hsm_p
          (memLp_bdd_of_sm hsm_p hM) hA_p
        simpa only [smul_eq_mul, mul_comm] using hz
      · have hk' := mem_range.mp hk
        obtain ⟨M, hM⟩ := hc_bdd j hj' k hk'
        have hsm_p := (hc_sm j hj' k hk').mono (ℱ.mono hap)
        exact (((hβ.isFilteredPreBrownianReal k).memLp_mul_sub hpq hsm_p
          (memLp_bdd_of_sm hsm_p hM)).integrable one_le_two).integrableOn
  · have hj' := mem_range.mp hj
    have hab := grid_step_le hu hj'
    obtain ⟨hap, hpq, _, _⟩ := clamp_bounds hab hst
    refine integrable_finsetSum _ fun k hk => ?_
    have hk' := mem_range.mp hk
    obtain ⟨M, hM⟩ := hc_bdd j hj' k hk'
    have hsm_p := (hc_sm j hj' k hk').mono (ℱ.mono hap)
    exact (((hβ.isFilteredPreBrownianReal k).memLp_mul_sub hpq hsm_p
      (memLp_bdd_of_sm hsm_p hM)).integrable one_le_two).integrableOn

/-- `(cylElemIntegral)^2 - cylElemQuadVar` is an `ℱ`-martingale under `P`. -/
theorem martingale_cylElemIntegral_sq_sub_quadVar {β : ℕ → ℝ≥0 → Ω → ℝ} {u : ℕ → ℝ≥0} {n K : ℕ}
    {c : ℕ → Ω → ℕ → ℝ} (hβ : IsCylindricalPreBrownian ℱ β P)
    (hu : MonotoneOn u (Set.Iic n))
    (hc_sm : ∀ j < n, ∀ k < K, StronglyMeasurable[ℱ (u j)] (fun ω => c j ω k))
    (hc_bdd : ∀ j < n, ∀ k < K, ∃ M : ℝ, ∀ ω, |c j ω k| ≤ M) :
    Martingale (fun t ω => (cylElemIntegral β u n K c t ω) ^ 2 -
      cylElemQuadVar u n K c t ω) ℱ P := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let M := cylElemIntegral β u n K c
  let Q := cylElemQuadVar u n K c
  have hM_ad : StronglyAdapted ℱ M := stronglyAdapted_cylElemIntegral hβ hu hc_sm
  have hQ_ad : StronglyAdapted ℱ Q := stronglyAdapted_cylElemQuadVar hu hc_sm
  have hX_ad : StronglyAdapted ℱ (fun t ω => (M t ω) ^ 2 - Q t ω) :=
    fun t => ((hM_ad t).pow 2).sub (hQ_ad t)
  refine ⟨hX_ad, fun s t hst => ?_⟩
  have hM2 (r : ℝ≥0) : MemLp (M r) 2 P := memLp_cylElemIntegral hβ hu hc_sm hc_bdd r
  have hint (r : ℝ≥0) : Integrable (fun ω => (M r ω) ^ 2 - Q r ω) P :=
    (hM2 r).integrable_sq.sub (integrable_cylElemQuadVar hc_sm hc_bdd r)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hint t)
    (fun _ _ _ => (hint s).integrableOn) (fun A hA _ => ?_)
    (hX_ad s).aestronglyMeasurable).symm
  have hA_mΩ : MeasurableSet A := ℱ.le s A hA
  let p (j : ℕ) : ℝ≥0 := min (max s (u j)) (u (j + 1))
  let q (j : ℕ) : ℝ≥0 := min (max t (u j)) (u (j + 1))
  let Z (j k : ℕ) (ω : Ω) : ℝ :=
    A.indicator (fun ω => c j ω k) ω * (β k (q j) ω - β k (p j) ω)
  have hZ_memLp (j : ℕ) (hj : j ∈ range n) (k : ℕ) (hk : k ∈ range K) : MemLp (Z j k) 2 P := by
    have hj' := mem_range.mp hj
    have hk' := mem_range.mp hk
    have hab := grid_step_le hu hj'
    obtain ⟨hap, hpq, _, hcases⟩ := clamp_bounds hab hst
    rcases hcases with heq | hsp
    · have hz : Z j k = 0 := by ext ω; simp [Z, p, q, heq]
      rw [hz]; exact MemLp.zero
    · obtain ⟨B, hB⟩ := hc_bdd j hj' k hk'
      have hsm : StronglyMeasurable[ℱ (p j)] (A.indicator (fun ω => c j ω k)) :=
        ((hc_sm j hj' k hk').mono (ℱ.mono hap)).indicator (ℱ.mono hsp A hA)
      exact (hβ.isFilteredPreBrownianReal k).memLp_mul_sub hpq hsm
        (MemLp.indicator hA_mΩ.nullMeasurableSet (memLp_bdd_of_sm (hc_sm j hj' k hk') hB))
  have hcross : ∫ ω in A, M s ω * (M t ω - M s ω) ∂P = 0 := by
    rw [← integral_indicator hA_mΩ]
    have hpt (ω : Ω) :
        A.indicator (fun ω => M s ω * (M t ω - M s ω)) ω =
          ∑ j ∈ range n, ∑ k ∈ range K, M s ω * Z j k ω := by
      by_cases hω : ω ∈ A
      · simp only [Set.indicator_of_mem hω, M, cylElemIntegral, ← sum_sub_distrib, ← mul_sub,
          mul_sum, Z]
        refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k _ => ?_
        rw [clamp_sub_eq (grid_step_le hu (mem_range.mp hj)) hst (fun r => β k r ω)]
      · simp [Set.indicator_of_notMem hω, Z]
    simp_rw [hpt]
    have hint_jk (j : ℕ) (hj : j ∈ range n) (k : ℕ) (hk : k ∈ range K) :
        Integrable (fun ω => M s ω * Z j k ω) P :=
      (hM2 s).integrable_mul (hZ_memLp j hj k hk)
    rw [integral_finsetSum _ fun j hj => integrable_finsetSum _ fun k hk => hint_jk j hj k hk]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [integral_finsetSum _ fun k hk => hint_jk j hj k hk]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hj' := mem_range.mp hj
    have hk' := mem_range.mp hk
    have hab := grid_step_le hu hj'
    obtain ⟨hap, hpq, _, hcases⟩ := clamp_bounds hab hst
    rcases hcases with heq | hsp
    · simp [Z, p, q, heq]
    · have hsm : StronglyMeasurable[ℱ (p j)] (fun ω => M s ω * A.indicator (fun ω => c j ω k) ω) :=
        ((hM_ad s).mono (ℱ.mono hsp)).mul
          (((hc_sm j hj' k hk').mono (ℱ.mono hap)).indicator (ℱ.mono hsp A hA))
      simpa only [Z, mul_assoc] using (hβ.isFilteredPreBrownianReal k).integral_mul_sub_eq_zero
        hpq hsm
  have hsq : ∫ ω in A, (M t ω - M s ω) ^ 2 ∂P = ∫ ω in A, (Q t ω - Q s ω) ∂P := by
    rw [← integral_indicator hA_mΩ]
    have hpt (ω : Ω) :
        A.indicator (fun ω => (M t ω - M s ω) ^ 2) ω =
          ∑ j₁ ∈ range n, ∑ j₂ ∈ range n,
            (∑ k ∈ range K, Z j₁ k ω) * (∑ k ∈ range K, Z j₂ k ω) := by
      rw [← sum_mul_sum, ← sq]
      by_cases hω : ω ∈ A
      · simp only [Set.indicator_of_mem hω, M, cylElemIntegral, ← sum_sub_distrib, ← mul_sub, Z]
        congr 1
        refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k _ => ?_
        rw [clamp_sub_eq (grid_step_le hu (mem_range.mp hj)) hst (fun r => β k r ω)]
      · simp [Set.indicator_of_notMem hω, Z]
    simp_rw [hpt]
    have hint_j12 (j₁ : ℕ) (hj₁ : j₁ ∈ range n) (j₂ : ℕ) (hj₂ : j₂ ∈ range n) :
        Integrable (fun ω => (∑ k ∈ range K, Z j₁ k ω) * (∑ k ∈ range K, Z j₂ k ω)) P :=
      (memLp_finsetSum _ fun k hk => hZ_memLp j₁ hj₁ k hk).integrable_mul
        (memLp_finsetSum _ fun k hk => hZ_memLp j₂ hj₂ k hk)
    rw [integral_finsetSum _ fun j₁ hj₁ => integrable_finsetSum _ fun j₂ hj₂ =>
      hint_j12 j₁ hj₁ j₂ hj₂]
    have hdiag (j₁ : ℕ) (hj₁ : j₁ ∈ range n) :
        (∫ ω, ∑ j₂ ∈ range n, (∑ k ∈ range K, Z j₁ k ω) * (∑ k ∈ range K, Z j₂ k ω) ∂P) =
          ∫ ω in A, ((∑ k ∈ range K, (c j₁ ω k) ^ 2) * ((q j₁ : ℝ) - (p j₁ : ℝ))) ∂P := by
      rw [integral_finsetSum _ fun j₂ hj₂ => hint_j12 j₁ hj₁ j₂ hj₂]
      rw [Finset.sum_eq_single j₁]
      · simp_rw [sum_mul_sum]
        have hint_k12 (k₁ : ℕ) (hk₁ : k₁ ∈ range K) (k₂ : ℕ) (hk₂ : k₂ ∈ range K) :
            Integrable (fun ω => Z j₁ k₁ ω * Z j₁ k₂ ω) P :=
          (hZ_memLp j₁ hj₁ k₁ hk₁).integrable_mul (hZ_memLp j₁ hj₁ k₂ hk₂)
        rw [integral_finsetSum _ fun k₁ hk₁ => integrable_finsetSum _ fun k₂ hk₂ =>
          hint_k12 k₁ hk₁ k₂ hk₂]
        have hj₁' := mem_range.mp hj₁
        have hab := grid_step_le hu hj₁'
        obtain ⟨hap, hpq, _, hcases⟩ := clamp_bounds hab hst
        have hinner (k₁ : ℕ) (hk₁ : k₁ ∈ range K) :
            (∫ ω, ∑ k₂ ∈ range K, Z j₁ k₁ ω * Z j₁ k₂ ω ∂P) =
              (∫ ω in A, (c j₁ ω k₁) ^ 2 ∂P) * ((q j₁ : ℝ) - (p j₁ : ℝ)) := by
          rw [integral_finsetSum _ fun k₂ hk₂ => hint_k12 k₁ hk₁ k₂ hk₂]
          rw [Finset.sum_eq_single k₁]
          · rcases hcases with heq | hsp
            · simp [Z, p, q, heq]
            · have hsm : StronglyMeasurable[ℱ (p j₁)] (A.indicator (fun ω => c j₁ ω k₁)) :=
                ((hc_sm j₁ hj₁' k₁ (mem_range.mp hk₁)).mono (ℱ.mono hap)).indicator
                  (ℱ.mono hsp A hA)
              have hsq_eq := (hβ.isFilteredPreBrownianReal k₁).integral_sq_mul_sub hpq hsm
              have hsq_ind (ω : Ω) : (A.indicator (fun ω => c j₁ ω k₁) ω) ^ 2 =
                  A.indicator (fun ω => (c j₁ ω k₁) ^ 2) ω := by
                by_cases hω : ω ∈ A <;> simp [hω]
              calc ∫ ω, Z j₁ k₁ ω * Z j₁ k₁ ω ∂P
                  = ∫ ω, (A.indicator (fun ω => c j₁ ω k₁) ω *
                      (β k₁ (q j₁) ω - β k₁ (p j₁) ω)) ^ 2 ∂P := by
                    simp_rw [← sq, Z]
                _ = (∫ ω, (A.indicator (fun ω => c j₁ ω k₁) ω) ^ 2 ∂P) *
                      ((q j₁ : ℝ) - (p j₁ : ℝ)) := hsq_eq
                _ = (∫ ω in A, (c j₁ ω k₁) ^ 2 ∂P) * ((q j₁ : ℝ) - (p j₁ : ℝ)) := by
                    simp_rw [hsq_ind, integral_indicator hA_mΩ]
          · intro k₂ hk₂ hne
            rcases hcases with heq | hsp
            · simp [Z, p, q, heq]
            · obtain ⟨B₁, hB₁⟩ := hc_bdd j₁ hj₁' k₁ (mem_range.mp hk₁)
              obtain ⟨B₂, hB₂⟩ := hc_bdd j₁ hj₁' k₂ (mem_range.mp hk₂)
              have hsm₁ : StronglyMeasurable[ℱ (p j₁)] (A.indicator (fun ω => c j₁ ω k₁)) :=
                ((hc_sm j₁ hj₁' k₁ (mem_range.mp hk₁)).mono (ℱ.mono hap)).indicator
                  (ℱ.mono hsp A hA)
              have hsm₂ : StronglyMeasurable[ℱ (p j₁)] (A.indicator (fun ω => c j₁ ω k₂)) :=
                ((hc_sm j₁ hj₁' k₂ (mem_range.mp hk₂)).mono (ℱ.mono hap)).indicator
                  (ℱ.mono hsp A hA)
              have hz := hβ.integral_inner_smul_sub_eq_zero_of_ne (H := ℝ) hne.symm hpq hsm₁ hsm₂
                (MemLp.indicator hA_mΩ.nullMeasurableSet
                  (memLp_bdd_of_sm (hc_sm j₁ hj₁' k₁ (mem_range.mp hk₁)) hB₁))
                (MemLp.indicator hA_mΩ.nullMeasurableSet
                  (memLp_bdd_of_sm (hc_sm j₁ hj₁' k₂ (mem_range.mp hk₂)) hB₂))
              have hptz (ω : Ω) :
                  Z j₁ k₁ ω * Z j₁ k₂ ω =
                    inner ℝ ((β k₁ (q j₁) ω - β k₁ (p j₁) ω) • A.indicator (fun ω => c j₁ ω k₁) ω)
                      ((β k₂ (q j₁) ω - β k₂ (p j₁) ω) • A.indicator (fun ω => c j₁ ω k₂) ω) := by
                simp only [Z, RCLike.inner_apply, conj_trivial, smul_eq_mul]; ring
              simp_rw [hptz]; exact hz
          · intro h; exact absurd hk₁ h
        rw [Finset.sum_congr rfl fun k₁ hk₁ => hinner k₁ hk₁, ← Finset.sum_mul,
          ← integral_finsetSum _ fun k hk => ?_, ← integral_mul_const]
        obtain ⟨B, hB⟩ := hc_bdd j₁ hj₁' k (mem_range.mp hk)
        exact (memLp_bdd_of_sm (hc_sm j₁ hj₁' k (mem_range.mp hk)) hB).integrable_sq.integrableOn
      · intro j₂ hj₂ hne
        simp_rw [sum_mul_sum]
        have hint_k (k₁ : ℕ) (hk₁ : k₁ ∈ range K) (k₂ : ℕ) (hk₂ : k₂ ∈ range K) :
            Integrable (fun ω => Z j₁ k₁ ω * Z j₂ k₂ ω) P :=
          (hZ_memLp j₁ hj₁ k₁ hk₁).integrable_mul (hZ_memLp j₂ hj₂ k₂ hk₂)
        rw [integral_finsetSum _ fun k₁ hk₁ => integrable_finsetSum _ fun k₂ hk₂ =>
          hint_k k₁ hk₁ k₂ hk₂]
        refine Finset.sum_eq_zero fun k₁ hk₁ => ?_
        rw [integral_finsetSum _ fun k₂ hk₂ => hint_k k₁ hk₁ k₂ hk₂]
        refine Finset.sum_eq_zero fun k₂ hk₂ => ?_
        have hj₁' := mem_range.mp hj₁
        have hj₂' := mem_range.mp hj₂
        obtain ⟨hap₁, hpq₁, hqb₁, hcases₁⟩ := clamp_bounds (grid_step_le hu hj₁') hst
        obtain ⟨hap₂, hpq₂, hqb₂, hcases₂⟩ := clamp_bounds (grid_step_le hu hj₂') hst
        rcases hcases₁ with heq₁ | hsp₁
        · simp [Z, p, q, heq₁]
        rcases hcases₂ with heq₂ | hsp₂
        · simp [Z, p, q, heq₂]
        have hsm₁ : StronglyMeasurable[ℱ (p j₁)] (A.indicator (fun ω => c j₁ ω k₁)) :=
          ((hc_sm j₁ hj₁' k₁ (mem_range.mp hk₁)).mono (ℱ.mono hap₁)).indicator
            (ℱ.mono hsp₁ A hA)
        have hsm₂ : StronglyMeasurable[ℱ (p j₂)] (A.indicator (fun ω => c j₂ ω k₂)) :=
          ((hc_sm j₂ hj₂' k₂ (mem_range.mp hk₂)).mono (ℱ.mono hap₂)).indicator
            (ℱ.mono hsp₂ A hA)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hqp : q j₂ ≤ p j₁ := (hqb₂.trans (hu (Set.mem_Iic.mpr (Nat.succ_le_of_lt hj₂'))
            (Set.mem_Iic.mpr hj₁'.le) (Nat.succ_le_of_lt hlt))).trans hap₁
          have hz := hβ.integral_inner_smul_sub_eq_zero_of_le (H := ℝ) k₂ k₁ hpq₂ hqp hpq₁
            hsm₂ hsm₁
          have hptz (ω : Ω) :
              Z j₁ k₁ ω * Z j₂ k₂ ω =
                inner ℝ ((β k₂ (q j₂) ω - β k₂ (p j₂) ω) • A.indicator (fun ω => c j₂ ω k₂) ω)
                  ((β k₁ (q j₁) ω - β k₁ (p j₁) ω) • A.indicator (fun ω => c j₁ ω k₁) ω) := by
            simp only [Z, RCLike.inner_apply, conj_trivial, smul_eq_mul]; ring
          simp_rw [hptz]; exact hz
        · have hqp : q j₁ ≤ p j₂ := (hqb₁.trans (hu (Set.mem_Iic.mpr (Nat.succ_le_of_lt hj₁'))
            (Set.mem_Iic.mpr hj₂'.le) (Nat.succ_le_of_lt hgt))).trans hap₂
          have hz := hβ.integral_inner_smul_sub_eq_zero_of_le (H := ℝ) k₁ k₂ hpq₁ hqp hpq₂
            hsm₁ hsm₂
          have hptz (ω : Ω) :
              Z j₁ k₁ ω * Z j₂ k₂ ω =
                inner ℝ ((β k₁ (q j₁) ω - β k₁ (p j₁) ω) • A.indicator (fun ω => c j₁ ω k₁) ω)
                  ((β k₂ (q j₂) ω - β k₂ (p j₂) ω) • A.indicator (fun ω => c j₂ ω k₂) ω) := by
            simp only [Z, RCLike.inner_apply, conj_trivial, smul_eq_mul]; ring
          simp_rw [hptz]; exact hz
      · intro h; exact absurd hj₁ h
    rw [Finset.sum_congr rfl fun j₁ hj₁ => hdiag j₁ hj₁]
    rw [← integral_finsetSum _ fun j hj => ?_]
    · refine setIntegral_congr_fun hA_mΩ fun ω _ => ?_
      simp only [Q, cylElemQuadVar, ← sum_sub_distrib, ← mul_sub]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [← NNReal.coe_min]
      rw [clamp_sub_eq (grid_step_le hu (mem_range.mp hj)) hst (fun r : ℝ≥0 => (r : ℝ))]
    · refine Integrable.mul_const (integrable_finsetSum _ fun k hk => ?_) _
      obtain ⟨B, hB⟩ := hc_bdd j (mem_range.mp hj) k (mem_range.mp hk)
      exact (memLp_bdd_of_sm (hc_sm j (mem_range.mp hj) k (mem_range.mp hk))
        hB).integrable_sq.integrableOn
  have hMt2 : IntegrableOn (fun ω => (M t ω) ^ 2) A P := (hM2 t).integrable_sq.integrableOn
  have hMs2 : IntegrableOn (fun ω => (M s ω) ^ 2) A P := (hM2 s).integrable_sq.integrableOn
  have hQt : IntegrableOn (Q t) A P := (integrable_cylElemQuadVar hc_sm hc_bdd t).integrableOn
  have hQs : IntegrableOn (Q s) A P := (integrable_cylElemQuadVar hc_sm hc_bdd s).integrableOn
  have hdiff_sq : ∫ ω in A, ((M t ω) ^ 2 - (M s ω) ^ 2) ∂P =
      ∫ ω in A, (Q t ω - Q s ω) ∂P := by
    have hident (ω : Ω) : (M t ω) ^ 2 - (M s ω) ^ 2 =
        (M t ω - M s ω) ^ 2 + 2 * (M s ω * (M t ω - M s ω)) := by ring
    simp_rw [hident]
    have hi1 : IntegrableOn (fun ω => (M t ω - M s ω) ^ 2) A P :=
      ((hM2 t).sub (hM2 s)).integrable_sq.integrableOn
    have hi2 : IntegrableOn (fun ω => 2 * (M s ω * (M t ω - M s ω))) A P :=
      (((hM2 s).integrable_mul ((hM2 t).sub (hM2 s))).const_mul 2).integrableOn
    rw [integral_add hi1 hi2, integral_const_mul, hcross, mul_zero, add_zero, hsq]
  rw [integral_sub hMs2 hQs, integral_sub hMt2 hQt]
  rw [integral_sub hMt2 hMs2, integral_sub hQt hQs] at hdiff_sq
  linarith

/-- **BDG $L^p$ upper inequality for `cylElemIntegral`** at any horizon `T : ℝ≥0` and `p > 0`. -/
theorem lintegral_enorm_cylElemIntegral_rpow_le {β : ℕ → ℝ≥0 → Ω → ℝ} {u : ℕ → ℝ≥0}
    {n K : ℕ} {c : ℕ → Ω → ℕ → ℝ} (hβ : IsCylindricalPreBrownian ℱ β P)
    (hβ_cont : ∀ k ω, Continuous (fun t => β k t ω))
    (hu : MonotoneOn u (Set.Iic n))
    (hc_sm : ∀ j < n, ∀ k < K, StronglyMeasurable[ℱ (u j)] (fun ω => c j ω k))
    (hc_bdd : ∀ j < n, ∀ k < K, ∃ M : ℝ, ∀ ω, |c j ω k| ≤ M)
    {p : ℝ} (hp : 0 < p) (T : ℝ≥0) :
    ∫⁻ ω, ‖cylElemIntegral β u n K c T ω‖ₑ ^ p ∂P ≤
      ENNReal.ofReal (bdgConst p) *
        ∫⁻ ω, (ENNReal.ofReal (cylElemQuadVar u n K c T ω)) ^ (p / 2) ∂P := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  exact lintegral_enorm_rpow_le_of_martingale_quadVar
    (martingale_cylElemIntegral hβ hu hc_sm hc_bdd)
    (fun ω => continuous_cylElemIntegral (fun k => hβ_cont k ω))
    (fun ω => cylElemIntegral_zero_time β u n K c ω)
    (stronglyAdapted_cylElemQuadVar hu hc_sm)
    (fun ω => continuous_cylElemQuadVar u n K c ω)
    (fun ω => cylElemQuadVar_mono hu c ω)
    (fun ω => cylElemQuadVar_zero_time u n K c ω)
    (martingale_cylElemIntegral_sq_sub_quadVar hβ hu hc_sm hc_bdd)
    T hp

end ElementaryMartingale

/-! ### Joint measurability, stopped $L^2$ comparison, and mode measurability -/

section CylindricalComparison

variable {Ω : Type*}

/-- A real process `f : ℝ≥0 → Ω → ℝ` that is strongly measurable at each time and continuous in
time for every `ω` is jointly strongly measurable on `ℝ≥0 × Ω`. -/
theorem stronglyMeasurable_uncurry_of_continuous [MeasurableSpace Ω] {f : ℝ≥0 → Ω → ℝ}
    (hf_sm : ∀ t : ℝ≥0, StronglyMeasurable (f t))
    (hf_cont : ∀ ω : Ω, Continuous (fun t => f t ω)) :
    StronglyMeasurable (fun p : ℝ≥0 × Ω => f p.1 p.2) := by
  let approx (n : ℕ) (p : ℝ≥0 × Ω) : ℝ :=
    f ((Nat.floor ((p.1 : ℝ) * (2 : ℝ) ^ n) : ℝ≥0) / (2 : ℝ≥0) ^ n) p.2
  have happrox_sm (n : ℕ) : StronglyMeasurable (approx n) := by
    have hleft : Measurable (fun q : ℕ × Ω => f ((q.1 : ℝ≥0) / (2 : ℝ≥0) ^ n) q.2) :=
      measurable_from_prod_countable_right fun k =>
        show Measurable (fun y => f ((k : ℝ≥0) / (2 : ℝ≥0) ^ n) y) from (hf_sm _).measurable
    have hright : Measurable (fun p : ℝ≥0 × Ω => (Nat.floor ((p.1 : ℝ) * (2 : ℝ) ^ n), p.2)) :=
      ((Monotone.measurable Nat.floor_mono).comp
        ((NNReal.continuous_coe.measurable.comp measurable_fst).mul measurable_const)).prodMk
        measurable_snd
    exact (hleft.comp hright).stronglyMeasurable
  refine stronglyMeasurable_of_tendsto atTop happrox_sm (tendsto_pi_nhds.mpr fun p => ?_)
  have hgrid : Tendsto (fun n : ℕ => ((Nat.floor ((p.1 : ℝ) * (2 : ℝ) ^ n) : ℝ≥0) / (2 : ℝ≥0) ^ n))
      atTop (𝓝 p.1) := by
    rw [← NNReal.tendsto_coe]
    have hpow0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hlow : Tendsto (fun n : ℕ => (p.1 : ℝ) - (1 / 2 : ℝ) ^ n) atTop (𝓝 (p.1 : ℝ)) := by
      simpa using tendsto_const_nhds.sub hpow0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n => ?_)
      (fun n => ?_)
    · have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hlt : (p.1 : ℝ) * (2 : ℝ) ^ n - 1 < (Nat.floor ((p.1 : ℝ) * (2 : ℝ) ^ n) : ℝ) := by
        linarith [Nat.lt_floor_add_one ((p.1 : ℝ) * (2 : ℝ) ^ n)]
      push_cast
      rw [one_div, inv_pow]
      have h1 : ((p.1 : ℝ) * (2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n ≤
          (Nat.floor ((p.1 : ℝ) * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n :=
        div_le_div_of_nonneg_right hlt.le h2pos.le
      have h2 : ((p.1 : ℝ) * (2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n = (p.1 : ℝ) - ((2 : ℝ) ^ n)⁻¹ := by
        rw [sub_div, mul_div_cancel_right₀ _ h2pos.ne', one_div]
      linarith
    · have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hle : (Nat.floor ((p.1 : ℝ) * (2 : ℝ) ^ n) : ℝ) ≤ (p.1 : ℝ) * (2 : ℝ) ^ n :=
        Nat.floor_le (by positivity)
      push_cast
      exact (div_le_iff₀ h2pos).mpr hle
  exact ((hf_cont p.2).tendsto p.1).comp hgrid

private theorem setIntegral_Ioc_sub_eq {T a b : ℝ≥0} {g : ℝ≥0 → ℝ}
    (hg : IntegrableOn g (Set.Ioc (0 : ℝ≥0) T) nnvolume) (hab : a ≤ b) (hbT : b ≤ T) :
    (∫ y in Set.Ioc a b, g y ∂nnvolume) =
      (∫ y in Set.Ioc (0 : ℝ≥0) b, g y ∂nnvolume) -
        (∫ y in Set.Ioc (0 : ℝ≥0) a, g y ∂nnvolume) := by
  have h1 : IntegrableOn g (Set.Ioc (0 : ℝ≥0) a) nnvolume :=
    hg.mono_set (Set.Ioc_subset_Ioc_right (hab.trans hbT))
  have h2 : IntegrableOn g (Set.Ioc a b) nnvolume :=
    hg.mono_set (Set.Ioc_subset_Ioc zero_le hbT)
  have hun : Set.Ioc (0 : ℝ≥0) a ∪ Set.Ioc a b = Set.Ioc (0 : ℝ≥0) b :=
    Set.Ioc_union_Ioc_eq_Ioc zero_le hab
  have hdisj : Disjoint (Set.Ioc (0 : ℝ≥0) a) (Set.Ioc a b) :=
    Set.Ioc_disjoint_Ioc_of_le le_rfl
  have hadd := setIntegral_union hdisj measurableSet_Ioc h1 h2
  rw [hun] at hadd
  linarith

variable {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}

private theorem condExp_cylWiener_mul_single_sub_cross {T a b : ℝ≥0} {β : ℕ → ℝ≥0 → Ω → ℝ}
    {Φ : ℝ≥0 → Ω → ℕ → ℝ} {I : ℝ≥0 → Ω → ℝ} (hI : IsCylindricalWienerIntegral ℱ P T β Φ I)
    (hβ : IsCylindricalPreBrownian ℱ β P) (k : ℕ) (hab : a ≤ b) (hbT : b ≤ T)
    {ξ : Ω → ℝ} (hξ_sm : StronglyMeasurable[ℱ a] ξ) {M : ℝ} (hM : ∀ ω, |ξ ω| ≤ M) :
    let C : ℝ≥0 → Ω → ℝ := fun r ω =>
      I r ω * (ξ ω * (β k (min r b) ω - β k (min r a) ω)) -
        ξ ω * ∫ y in Set.Ioc (min r a) (min r b), Φ y ω k ∂nnvolume
    (∀ r ≤ T, Integrable (C r) P) ∧
      ∀ ⦃s t : ℝ≥0⦄, s ≤ t → t ≤ T → P[C t | ℱ s] =ᵐ[P] C s := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  intro C
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  have hξ_bd : ∀ ω, ‖ξ ω‖ ≤ max M 0 := fun ω => by
    rw [Real.norm_eq_abs]; exact (hM ω).trans (le_max_left M 0)
  have hξ_smΩ : StronglyMeasurable ξ := hξ_sm.mono (ℱ.le a)
  have hΦk_ae : ∀ᵐ ω ∂P, IntegrableOn (fun y => Φ y ω k) (Set.Ioc (0 : ℝ≥0) T) nnvolume :=
    hI.2.2.2.2.1.2.2 k
  let D (r : ℝ≥0) (ω : Ω) : ℝ := I r ω * β k r ω - ∫ y in Set.Ioc (0 : ℝ≥0) r, Φ y ω k ∂nnvolume
  have hD_int (r : ℝ≥0) (hrT : r ≤ T) : Integrable (D r) P :=
    (hI.2.2.2.2.2.2.1 k r hrT).1.sub (hI.2.2.2.2.2.2.1 k r hrT).2
  have hD_mg : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → t ≤ T → P[D t | ℱ s] =ᵐ[P] D s :=
    hI.2.2.2.2.2.2.2 k
  have hβ_memLp (r : ℝ≥0) : MemLp (β k r) 2 P :=
    ((hβ.isPreBrownianReal k).hasLaw_eval r).memLp (memLp_id_gaussianReal 2)
  have hmul_bdd_memLp {f : Ω → ℝ} (hf : MemLp f 2 P) : MemLp (fun ω => ξ ω * f ω) 2 P :=
    (hf.norm.const_mul (max M 0)).mono' (hξ_smΩ.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (ae_of_all P fun ω => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hξ_bd ω) (norm_nonneg _))
  have hmul_bdd_int {f : Ω → ℝ} (hf : Integrable f P) : Integrable (fun ω => ξ ω * f ω) P :=
    hf.bdd_mul hξ_smΩ.aestronglyMeasurable (ae_of_all P hξ_bd)
  have hC_int (r : ℝ≥0) (hrT : r ≤ T) : Integrable (C r) P := by
    have h1 : Integrable (fun ω => I r ω * (ξ ω * (β k (min r b) ω - β k (min r a) ω))) P :=
      (hI.2.2.1 r hrT).2.integrable_mul
        (hmul_bdd_memLp ((hβ_memLp (min r b)).sub (hβ_memLp (min r a))))
    have hsub_ae : (fun ω => ξ ω * ∫ y in Set.Ioc (min r a) (min r b), Φ y ω k ∂nnvolume) =ᵐ[P]
        fun ω => ξ ω * ((∫ y in Set.Ioc (0 : ℝ≥0) (min r b), Φ y ω k ∂nnvolume) -
          (∫ y in Set.Ioc (0 : ℝ≥0) (min r a), Φ y ω k ∂nnvolume)) := by
      filter_upwards [hΦk_ae] with ω hω
      rw [setIntegral_Ioc_sub_eq hω (min_le_min_left r hab) ((min_le_right r b).trans hbT)]
    have h2 : Integrable (fun ω => ξ ω *
        ((∫ y in Set.Ioc (0 : ℝ≥0) (min r b), Φ y ω k ∂nnvolume) -
          (∫ y in Set.Ioc (0 : ℝ≥0) (min r a), Φ y ω k ∂nnvolume))) P :=
      hmul_bdd_int ((hI.2.2.2.2.2.2.1 k (min r b) ((min_le_right r b).trans hbT)).2.sub
        (hI.2.2.2.2.2.2.1 k (min r a) (((min_le_right r a).trans hab).trans hbT)).2)
    exact h1.sub (h2.congr hsub_ae.symm)
  have hC_zero {r : ℝ≥0} (hra : r ≤ a) : C r = 0 := by
    ext ω
    have hrb : r ≤ b := hra.trans hab
    simp [C, min_eq_left hra, min_eq_left hrb]
  have hIsub_ce {s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) :
      P[(fun ω => I t ω - I s ω) | ℱ s] =ᵐ[P] 0 := by
    have hsT : s ≤ T := hst.trans htT
    have h := (condExp_sub ((hI.2.2.1 t htT).2.integrable one_le_two)
      ((hI.2.2.1 s hsT).2.integrable one_le_two) (ℱ s)).trans
      ((hI.2.2.2.1 hst htT).sub
        (.of_forall (congr_fun (condExp_of_stronglyMeasurable (ℱ.le s) (hI.2.2.1 s hsT).1
          ((hI.2.2.1 s hsT).2.integrable one_le_two)))))
    have hfun : (I t - I s) = fun ω => I t ω - I s ω := by ext ω; simp
    rw [hfun] at h
    filter_upwards [h] with ω hω
    simpa [sub_self] using hω
  have hcond_self_of_Icc {r : ℝ≥0} (har : a ≤ r) (hrb : r ≤ b) : P[C r | ℱ r] =ᵐ[P] C r := by
    have hrT : r ≤ T := hrb.trans hbT
    have haT : a ≤ T := hab.trans hbT
    have hrepr : C r =ᵐ[P] fun ω => ξ ω * (D r ω - D a ω) +
        (ξ ω * (I a ω * β k a ω) - (ξ ω * β k a ω) * I r ω) := by
      filter_upwards [hΦk_ae] with ω hω
      have hsub := setIntegral_Ioc_sub_eq hω har hrT
      dsimp only [C, D]
      rw [min_eq_left hrb, min_eq_right har, hsub]
      ring
    have h1_int : Integrable (fun ω => ξ ω * (D r ω - D a ω)) P :=
      hmul_bdd_int ((hD_int r hrT).sub (hD_int a haT))
    have h2_sm : StronglyMeasurable[ℱ r]
        (fun ω => ξ ω * (I a ω * β k a ω) - (ξ ω * β k a ω) * I r ω) := by
      have hξr : StronglyMeasurable[ℱ r] ξ := hξ_sm.mono (ℱ.mono har)
      have hIa : StronglyMeasurable[ℱ r] (I a) := (hI.2.2.1 a haT).1.mono (ℱ.mono har)
      have hβa : StronglyMeasurable[ℱ r] (β k a) :=
        (hβ.stronglyAdapted k).stronglyMeasurable_le har
      exact (hξr.mul (hIa.mul hβa)).sub ((hξr.mul hβa).mul (hI.2.2.1 r hrT).1)
    have h2_int : Integrable
        (fun ω => ξ ω * (I a ω * β k a ω) - (ξ ω * β k a ω) * I r ω) P :=
      (hmul_bdd_int (hI.2.2.2.2.2.2.1 k a haT).1).sub
        ((hmul_bdd_memLp (hβ_memLp a)).integrable_mul (hI.2.2.1 r hrT).2)
    have hDa_r : P[D a | ℱ r] =ᵐ[P] D a := by
      have hDa_a : P[D a | ℱ a] =ᵐ[P] D a := hD_mg le_rfl haT
      have h1 : P[D a | ℱ r] =ᵐ[P] P[P[D a | ℱ a] | ℱ r] := condExp_congr_ae hDa_a.symm
      have h2 : P[P[D a | ℱ a] | ℱ r] = P[D a | ℱ a] :=
        condExp_of_stronglyMeasurable (ℱ.le r)
          (stronglyMeasurable_condExp.mono (ℱ.mono har)) integrable_condExp
      exact (h1.trans (by rw [h2])).trans hDa_a
    have hDsub : P[(fun ω => D r ω - D a ω) | ℱ r] =ᵐ[P] fun ω => D r ω - D a ω := by
      have h := (condExp_sub (hD_int r hrT) (hD_int a haT) (ℱ r)).trans
        ((hD_mg le_rfl hrT).sub hDa_r)
      have hfun : (D r - D a) = fun ω => D r ω - D a ω := by ext ω; simp
      rw [hfun] at h
      exact h
    have hpull : P[(fun ω => ξ ω * (D r ω - D a ω)) | ℱ r] =ᵐ[P]
        fun ω => ξ ω * (D r ω - D a ω) := by
      have h0 := condExp_stronglyMeasurable_mul_of_bound (ℱ.le r) (hξ_sm.mono (ℱ.mono har))
        ((hD_int r hrT).sub (hD_int a haT)) (max M 0) (ae_of_all P hξ_bd)
      have hfun1 : (ξ * (D r - D a)) = fun ω => ξ ω * (D r ω - D a ω) := by ext ω; simp
      have hfun2 : (D r - D a) = fun ω => D r ω - D a ω := by ext ω; simp
      rw [hfun1, hfun2] at h0
      filter_upwards [h0, hDsub] with ω hω1 hω2
      simpa only [Pi.mul_apply, hω2] using hω1
    have h2_eq : P[(fun ω => ξ ω * (I a ω * β k a ω) - (ξ ω * β k a ω) * I r ω) | ℱ r] =ᵐ[P]
        fun ω => ξ ω * (I a ω * β k a ω) - (ξ ω * β k a ω) * I r ω :=
      .of_forall (congr_fun (condExp_of_stronglyMeasurable (ℱ.le r) h2_sm h2_int))
    calc P[C r | ℱ r]
        =ᵐ[P] P[(fun ω => ξ ω * (D r ω - D a ω) +
            (ξ ω * (I a ω * β k a ω) - (ξ ω * β k a ω) * I r ω)) | ℱ r] :=
          condExp_congr_ae hrepr
      _ =ᵐ[P] P[(fun ω => ξ ω * (D r ω - D a ω)) | ℱ r] +
            P[(fun ω => ξ ω * (I a ω * β k a ω) - (ξ ω * β k a ω) * I r ω) | ℱ r] :=
          condExp_add h1_int h2_int (ℱ r)
      _ =ᵐ[P] fun ω => ξ ω * (D r ω - D a ω) +
            (ξ ω * (I a ω * β k a ω) - (ξ ω * β k a ω) * I r ω) := hpull.add h2_eq
      _ =ᵐ[P] C r := hrepr.symm
  have hcond_self (r : ℝ≥0) (hrT : r ≤ T) : P[C r | ℱ r] =ᵐ[P] C r := by
    rcases le_total r a with hra | har
    · rw [hC_zero hra, condExp_zero]
    · rcases le_total r b with hrb | hbr
      · exact hcond_self_of_Icc har hrb
      · have hdiff : C r = fun ω => C b ω +
            (ξ ω * (β k b ω - β k a ω)) * (I r ω - I b ω) := by
          ext ω; dsimp only [C]
          rw [min_eq_right hbr, min_eq_right (hab.trans hbr), min_eq_left le_rfl,
            min_eq_right hab]; ring
        have hCb_r : P[C b | ℱ r] =ᵐ[P] C b := by
          have hCb_b := hcond_self_of_Icc hab le_rfl
          have h1 : P[C b | ℱ r] =ᵐ[P] P[P[C b | ℱ b] | ℱ r] := condExp_congr_ae hCb_b.symm
          have h2 : P[P[C b | ℱ b] | ℱ r] = P[C b | ℱ b] :=
            condExp_of_stronglyMeasurable (ℱ.le r)
              (stronglyMeasurable_condExp.mono (ℱ.mono hbr)) integrable_condExp
          exact (h1.trans (by rw [h2])).trans hCb_b
        have hinc_sm : StronglyMeasurable[ℱ r]
            (fun ω => (ξ ω * (β k b ω - β k a ω)) * (I r ω - I b ω)) :=
          ((hξ_sm.mono (ℱ.mono (hab.trans hbr))).mul
            (((hβ.stronglyAdapted k).stronglyMeasurable_le hbr).sub
              ((hβ.stronglyAdapted k).stronglyMeasurable_le (hab.trans hbr)))).mul
            ((hI.2.2.1 r hrT).1.sub ((hI.2.2.1 b hbT).1.mono (ℱ.mono hbr)))
        have hinc_int : Integrable
            (fun ω => (ξ ω * (β k b ω - β k a ω)) * (I r ω - I b ω)) P :=
          (hmul_bdd_memLp ((hβ_memLp b).sub (hβ_memLp a))).integrable_mul
            ((hI.2.2.1 r hrT).2.sub (hI.2.2.1 b hbT).2)
        rw [hdiff]
        exact (condExp_add (hC_int b hbT) hinc_int (ℱ r)).trans
          (hCb_r.add (.of_forall (congr_fun
            (condExp_of_stronglyMeasurable (ℱ.le r) hinc_sm hinc_int))))
  have hpure_le_a {s t : ℝ≥0} (hta : t ≤ a) (hst : s ≤ t) : P[C t | ℱ s] =ᵐ[P] C s := by
    rw [hC_zero hta, hC_zero (hst.trans hta), condExp_zero]
  have hpure_ge_b {s t : ℝ≥0} (hbs : b ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
      P[C t | ℱ s] =ᵐ[P] C s := by
    have hsT : s ≤ T := hst.trans htT
    let η : Ω → ℝ := fun ω => ξ ω * (β k b ω - β k a ω)
    have hη_sm : StronglyMeasurable[ℱ s] η :=
      (hξ_sm.mono (ℱ.mono (hab.trans hbs))).mul
        (((hβ.stronglyAdapted k).stronglyMeasurable_le hbs).sub
          ((hβ.stronglyAdapted k).stronglyMeasurable_le (hab.trans hbs)))
    have hη_mem : MemLp η 2 P := hmul_bdd_memLp ((hβ_memLp b).sub (hβ_memLp a))
    have hdiff : C t = fun ω => C s ω + η ω * (I t ω - I s ω) := by
      ext ω; dsimp only [C, η]
      rw [min_eq_right (hbs.trans hst), min_eq_right (hab.trans (hbs.trans hst)),
        min_eq_right hbs, min_eq_right (hab.trans hbs)]; ring
    have hIsub_int : Integrable (fun ω => I t ω - I s ω) P :=
      ((hI.2.2.1 t htT).2.sub (hI.2.2.1 s hsT).2).integrable one_le_two
    have hterm_int : Integrable (fun ω => η ω * (I t ω - I s ω)) P :=
      hη_mem.integrable_mul ((hI.2.2.1 t htT).2.sub (hI.2.2.1 s hsT).2)
    have hterm_ce : P[(fun ω => η ω * (I t ω - I s ω)) | ℱ s] =ᵐ[P] 0 := by
      have h0 := condExp_mul_of_stronglyMeasurable_left hη_sm hterm_int hIsub_int
      have hfun : (η * fun ω => I t ω - I s ω) = fun ω => η ω * (I t ω - I s ω) := by ext ω; simp
      rw [hfun] at h0
      filter_upwards [h0, hIsub_ce hst htT] with ω hω1 hω2
      simpa only [Pi.mul_apply, Pi.zero_apply, hω2, mul_zero] using hω1
    have hadd_eq := condExp_add (hC_int s hsT) hterm_int (ℱ s)
    have hfun : (C s + fun ω => η ω * (I t ω - I s ω)) =
        fun ω => C s ω + η ω * (I t ω - I s ω) := by ext ω; simp
    rw [hfun] at hadd_eq
    rw [hdiff]
    filter_upwards [hadd_eq, hcond_self s hsT, hterm_ce] with ω hadd hs0 ht0
    simpa [Pi.add_apply, Pi.zero_apply, hs0, ht0] using hadd
  have hpure_Icc {s t : ℝ≥0} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
      P[C t | ℱ s] =ᵐ[P] C s := by
    have htT : t ≤ T := htb.trans hbT
    have hsT : s ≤ T := hst.trans htT
    have hdiff_ae : C t =ᵐ[P] fun ω => C s ω +
        (ξ ω * (D t ω - D s ω) - (ξ ω * β k a ω) * (I t ω - I s ω)) := by
      filter_upwards [hΦk_ae] with ω hω
      dsimp only [C, D]
      rw [min_eq_left htb, min_eq_right (has.trans hst), min_eq_left (hst.trans htb),
        min_eq_right has, setIntegral_Ioc_sub_eq hω (has.trans hst) htT,
        setIntegral_Ioc_sub_eq hω has hsT]
      ring
    have h1_int : Integrable (fun ω => ξ ω * (D t ω - D s ω)) P :=
      hmul_bdd_int ((hD_int t htT).sub (hD_int s hsT))
    have h2_int : Integrable (fun ω => (ξ ω * β k a ω) * (I t ω - I s ω)) P :=
      (hmul_bdd_memLp (hβ_memLp a)).integrable_mul ((hI.2.2.1 t htT).2.sub (hI.2.2.1 s hsT).2)
    have h1_ce : P[(fun ω => ξ ω * (D t ω - D s ω)) | ℱ s] =ᵐ[P] 0 := by
      have hDsub : P[(fun ω => D t ω - D s ω) | ℱ s] =ᵐ[P] 0 := by
        have h := (condExp_sub (hD_int t htT) (hD_int s hsT) (ℱ s)).trans
          ((hD_mg hst htT).sub (hD_mg le_rfl hsT))
        have hfun : (D t - D s) = fun ω => D t ω - D s ω := by ext ω; simp
        rw [hfun] at h
        filter_upwards [h] with ω hω
        simpa [sub_self] using hω
      have h0 := condExp_stronglyMeasurable_mul_of_bound (ℱ.le s) (hξ_sm.mono (ℱ.mono has))
        ((hD_int t htT).sub (hD_int s hsT)) (max M 0) (ae_of_all P hξ_bd)
      have hfun1 : (ξ * (D t - D s)) = fun ω => ξ ω * (D t ω - D s ω) := by ext ω; simp
      have hfun2 : (D t - D s) = fun ω => D t ω - D s ω := by ext ω; simp
      rw [hfun1, hfun2] at h0
      filter_upwards [h0, hDsub] with ω hω1 hω2
      simpa only [Pi.mul_apply, Pi.zero_apply, hω2, mul_zero] using hω1
    have h2_ce : P[(fun ω => (ξ ω * β k a ω) * (I t ω - I s ω)) | ℱ s] =ᵐ[P] 0 := by
      have hsm : StronglyMeasurable[ℱ s] (fun ω => ξ ω * β k a ω) :=
        (hξ_sm.mono (ℱ.mono has)).mul ((hβ.stronglyAdapted k).stronglyMeasurable_le has)
      have h0 := condExp_mul_of_stronglyMeasurable_left hsm h2_int
        (((hI.2.2.1 t htT).2.sub (hI.2.2.1 s hsT).2).integrable one_le_two)
      have hfun : ((fun ω => ξ ω * β k a ω) * fun ω => I t ω - I s ω) =
          fun ω => (ξ ω * β k a ω) * (I t ω - I s ω) := by ext ω; simp
      rw [hfun] at h0
      filter_upwards [h0, hIsub_ce hst htT] with ω hω1 hω2
      simpa only [Pi.mul_apply, Pi.zero_apply, hω2, mul_zero] using hω1
    have hsub_ce : P[(fun ω => ξ ω * (D t ω - D s ω) -
        (ξ ω * β k a ω) * (I t ω - I s ω)) | ℱ s] =ᵐ[P] 0 := by
      have h0 := condExp_sub h1_int h2_int (ℱ s)
      have hfun : ((fun ω => ξ ω * (D t ω - D s ω)) -
          fun ω => (ξ ω * β k a ω) * (I t ω - I s ω)) =
          fun ω => ξ ω * (D t ω - D s ω) - (ξ ω * β k a ω) * (I t ω - I s ω) := by ext ω; simp
      rw [hfun] at h0
      filter_upwards [h0, h1_ce, h2_ce] with ω h0 h1 h2
      simpa [Pi.sub_apply, Pi.zero_apply, h1, h2] using h0
    have hstep := (condExp_congr_ae hdiff_ae).trans
      (condExp_add (hC_int s hsT) (h1_int.sub h2_int) (ℱ s))
    have hfun : ((fun ω => ξ ω * (D t ω - D s ω)) -
        fun ω => (ξ ω * β k a ω) * (I t ω - I s ω)) =
        fun ω => ξ ω * (D t ω - D s ω) - (ξ ω * β k a ω) * (I t ω - I s ω) := by ext ω; simp
    rw [hfun] at hstep
    filter_upwards [hstep, hcond_self s hsT, hsub_ce] with ω h0 hs0 hsub0
    simpa [Pi.add_apply, Pi.zero_apply, hs0, hsub0] using h0
  have htrans {s m t : ℝ≥0} (hsm : s ≤ m)
      (hmt : P[C t | ℱ m] =ᵐ[P] C m) (hms : P[C m | ℱ s] =ᵐ[P] C s) :
      P[C t | ℱ s] =ᵐ[P] C s :=
    ((condExp_condExp_of_le (ℱ.mono hsm) (ℱ.le m)).symm.trans (condExp_congr_ae hmt)).trans hms
  refine ⟨hC_int, fun s t hst htT => ?_⟩
  rcases le_total t a with hta | hat
  · exact hpure_le_a hta hst
  · rcases le_total s a with hsa | has
    · rcases le_total t b with htb | hbt
      · exact htrans hsa (hpure_Icc le_rfl hat htb) (hpure_le_a le_rfl hsa)
      · exact htrans hsa
          (htrans hab (hpure_ge_b le_rfl hbt htT) (hpure_Icc le_rfl hab le_rfl))
          (hpure_le_a le_rfl hsa)
    · rcases le_total t b with htb | hbt
      · exact hpure_Icc has hst htb
      · rcases le_total s b with hsb | hbs
        · exact htrans hsb (hpure_ge_b le_rfl hbt htT) (hpure_Icc has hsb le_rfl)
        · exact hpure_ge_b hbs hst htT

/-- **Exact stopped $L^2$ comparison** between a scalar cylindrical Wiener integral `I` of `Φ` and
an elementary cylindrical stochastic integral `J = cylElemIntegral β u n K c` at any bounded
`ℱ`-stopping time `τ ≤ T`. -/
theorem integral_sq_sub_cylElemIntegral_stopped {T : ℝ≥0} {β : ℕ → ℝ≥0 → Ω → ℝ}
    {Φ : ℝ≥0 → Ω → ℕ → ℝ} {I : ℝ≥0 → Ω → ℝ} (hI : IsCylindricalWienerIntegral ℱ P T β Φ I)
    (hβ : IsCylindricalPreBrownian ℱ β P) (hβ_cont : ∀ k ω, Continuous (fun t => β k t ω))
    {u : ℕ → ℝ≥0} {n K : ℕ} (hu : MonotoneOn u (Set.Iic n)) (huT : ∀ j ≤ n, u j ≤ T)
    {c : ℕ → Ω → ℕ → ℝ}
    (hc_sm : ∀ j < n, ∀ k < K, StronglyMeasurable[ℱ (u j)] (fun ω => c j ω k))
    (hc_bdd : ∀ j < n, ∀ k < K, ∃ M : ℝ, ∀ ω, |c j ω k| ≤ M)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0))) (hτT : ∀ ω, τ ω ≤ T) :
    let H := cylElemIntegrand u n K c
    let J := cylElemIntegral β u n K c
    Integrable (fun ω => (I (τ ω) ω - J (τ ω) ω) ^ 2) P ∧
      Integrable (fun ω => cylindricalBracket (fun r ω k => Φ r ω k - H r ω k) (τ ω) ω) P ∧
      ∫ ω, (I (τ ω) ω - J (τ ω) ω) ^ 2 ∂P =
        ∫ ω, cylindricalBracket (fun r ω k => Φ r ω k - H r ω k) (τ ω) ω ∂P := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  intro H J
  let Q := cylElemQuadVar u n K c
  let Φsub : ℝ≥0 → Ω → ℕ → ℝ := fun r ω k => Φ r ω k - H r ω k
  let X (t : ℝ≥0) (ω : Ω) : ℝ := (I t ω - J t ω) ^ 2 - cylindricalBracket Φsub t ω
  let C (j k : ℕ) (r : ℝ≥0) (ω : Ω) : ℝ :=
    I r ω * (c j ω k * (β k (min r (u (j + 1))) ω - β k (min r (u j)) ω)) -
      c j ω k * ∫ y in Set.Ioc (min r (u j)) (min r (u (j + 1))), Φ y ω k ∂nnvolume
  have hΦ_ae : ∀ᵐ ω ∂P,
      (∀ᵐ r ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)), Summable (fun k : ℕ => (Φ r ω k) ^ 2)) ∧
      IntegrableOn (fun r => ∑' k : ℕ, (Φ r ω k) ^ 2) (Set.Ioc (0 : ℝ≥0) T) nnvolume ∧
      ∀ k ∈ range K, IntegrableOn (fun r => Φ r ω k) (Set.Ioc (0 : ℝ≥0) T) nnvolume := by
    have hK_all : ∀ᵐ ω ∂P, ∀ k ∈ range K,
        IntegrableOn (fun r => Φ r ω k) (Set.Ioc (0 : ℝ≥0) T) nnvolume :=
      (ae_all_iff.mpr fun k => hI.2.2.2.2.1.2.2 k).mono fun ω hω k _ => hω k
    filter_upwards [hI.2.2.2.2.1.1, hI.2.2.2.2.1.2.1, hK_all] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hbr_decomp : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ≥0) T,
      cylindricalBracket Φsub t ω =
        cylindricalBracket Φ t ω -
          2 * (∑ j ∈ range n, ∑ k ∈ range K, c j ω k *
            ∫ r in Set.Ioc (min t (u j)) (min t (u (j + 1))), Φ r ω k ∂nnvolume) + Q t ω ∧
      cylindricalBracket Φsub t ω ≤ 2 * cylindricalBracket Φ T ω + 2 * Q T ω := by
    filter_upwards [hΦ_ae] with ω ⟨hsum_ae, hΦ2_int, hΦk_int⟩ t ht
    have hH_int (k : ℕ) (hk : k ∈ range K) :
        IntegrableOn (fun r => Φ r ω k * H r ω k) (Set.Ioc (0 : ℝ≥0) t) nnvolume := by
      have hpt (r : ℝ≥0) : Φ r ω k * H r ω k =
          ∑ j ∈ range n, (Set.Ioc (u j) (u (j + 1))).indicator
            (fun r => Φ r ω k * c j ω k) r := by
        simp only [H, cylElemIntegrand, ite_eq_left (mem_range.mp hk), mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hr : r ∈ Set.Ioc (u j) (u (j + 1)) <;> simp [hr]
      simp_rw [hpt]
      exact integrable_finsetSum _ fun j _ =>
        (((hΦk_int k hk).mono_set (Set.Ioc_subset_Ioc_right ht.2)).mul_const (c j ω k)).indicator
          measurableSet_Ioc
    have hH2_T : IntegrableOn (fun r => ∑ k ∈ range K, (H r ω k) ^ 2)
        (Set.Ioc (0 : ℝ≥0) T) nnvolume := by
      refine integrable_finsetSum _ fun k hk => ?_
      have hsq (r : ℝ≥0) : (H r ω k) ^ 2 =
          ∑ j ∈ range n, (Set.Ioc (u j) (u (j + 1))).indicator (fun _ => (c j ω k) ^ 2) r :=
        cylElemIntegrand_sq_eq hu c r ω (mem_range.mp hk)
      simp_rw [hsq]
      exact integrable_finsetSum _ fun j _ =>
        (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)).indicator
          measurableSet_Ioc
    have hH2_int : IntegrableOn (fun r => ∑ k ∈ range K, (H r ω k) ^ 2)
        (Set.Ioc (0 : ℝ≥0) t) nnvolume :=
      hH2_T.mono_set (Set.Ioc_subset_Ioc_right ht.2)
    have hae_t : ∀ᵐ r ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)),
        (∑' k : ℕ, (Φsub r ω k) ^ 2) =
          (∑' k : ℕ, (Φ r ω k) ^ 2) - 2 * (∑ k ∈ range K, Φ r ω k * H r ω k) +
            ∑ k ∈ range K, (H r ω k) ^ 2 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right ht.2) hsum_ae]
        with r hr
      let g (k : ℕ) : ℝ := -2 * (Φ r ω k * H r ω k) + (H r ω k) ^ 2
      have hg_supp : ∀ k ∉ range K, g k = 0 := fun k hk => by
        have hge : K ≤ k := not_lt.mp (by simpa [mem_range] using hk)
        simp [g, H, cylElemIntegrand_of_ge u n K c r ω hge]
      have hg_sum : Summable g := summable_of_ne_finset_zero hg_supp
      have hptk (k : ℕ) : (Φsub r ω k) ^ 2 = (Φ r ω k) ^ 2 + g k := by
        dsimp only [Φsub, g]; ring
      simp_rw [hptk]
      rw [hr.tsum_add hg_sum, tsum_eq_sum hg_supp]
      simp only [g, sum_add_distrib, ← mul_sum]; ring
    have hΦ2_t := hΦ2_int.mono_set (Set.Ioc_subset_Ioc_right ht.2)
    have hcross_eq : (∫ r in Set.Ioc (0 : ℝ≥0) t, ∑ k ∈ range K, Φ r ω k * H r ω k ∂nnvolume) =
        ∑ j ∈ range n, ∑ k ∈ range K, c j ω k *
          ∫ r in Set.Ioc (min t (u j)) (min t (u (j + 1))), Φ r ω k ∂nnvolume := by
      rw [integral_finsetSum _ fun k hk => hH_int k hk, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hpt (r : ℝ≥0) : Φ r ω k * H r ω k =
          ∑ j ∈ range n, (Set.Ioc (u j) (u (j + 1))).indicator
            (fun r => Φ r ω k * c j ω k) r := by
        simp only [H, cylElemIntegrand, ite_eq_left (mem_range.mp hk), mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hr : r ∈ Set.Ioc (u j) (u (j + 1)) <;> simp [hr]
      simp_rw [hpt]
      rw [integral_finsetSum _ fun j _ =>
        (((hΦk_int k hk).mono_set (Set.Ioc_subset_Ioc_right ht.2)).mul_const (c j ω k)).indicator
          measurableSet_Ioc]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [setIntegral_indicator measurableSet_Ioc,
        Ioc_zero_inter_Ioc (grid_step_le hu (mem_range.mp hj)), integral_mul_const, mul_comm]
    refine ⟨?_, ?_⟩
    · rw [cylindricalBracket_apply, setIntegral_congr_ae measurableSet_Ioc
          ((ae_restrict_iff' measurableSet_Ioc).mp hae_t)]
      have h1 := integral_add
        (hΦ2_t.sub ((integrable_finsetSum _ fun k hk => hH_int k hk).const_mul 2)) hH2_int
      simp only [Pi.sub_apply] at h1
      have h2 := integral_sub hΦ2_t ((integrable_finsetSum _ fun k hk => hH_int k hk).const_mul 2)
      rw [h1, h2, integral_const_mul, hcross_eq, ← cylElemQuadVar_eq_setIntegral_nnvolume hu c t ω,
        cylindricalBracket_apply]
    · have hΦsub_int : IntegrableOn (fun r => ∑' k : ℕ, (Φsub r ω k) ^ 2)
          (Set.Ioc (0 : ℝ≥0) t) nnvolume :=
        ((hΦ2_t.sub ((integrable_finsetSum _ fun k hk => hH_int k hk).const_mul 2)).add
          hH2_int).congr (hae_t.mono fun _ h => h.symm)
      have hpt_le : ∀ᵐ r ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)),
          (∑' k : ℕ, (Φsub r ω k) ^ 2) ≤
            2 * (∑' k : ℕ, (Φ r ω k) ^ 2) + 2 * (∑ k ∈ range K, (H r ω k) ^ 2) := by
        filter_upwards [hae_t, ae_restrict_of_ae_restrict_of_subset
          (Set.Ioc_subset_Ioc_right ht.2) hsum_ae] with r hreq hr
        rw [hreq]
        have h1 : -2 * (∑ k ∈ range K, Φ r ω k * H r ω k) ≤
            ∑ k ∈ range K, ((Φ r ω k) ^ 2 + (H r ω k) ^ 2) := by
          rw [mul_sum]
          exact Finset.sum_le_sum fun k _ => by nlinarith [sq_nonneg (Φ r ω k + H r ω k)]
        rw [sum_add_distrib] at h1
        have h2 : ∑ k ∈ range K, (Φ r ω k) ^ 2 ≤ ∑' k : ℕ, (Φ r ω k) ^ 2 :=
          hr.sum_le_tsum (range K) fun _ _ => sq_nonneg _
        linarith
      calc cylindricalBracket Φsub t ω
          ≤ ∫ r in Set.Ioc (0 : ℝ≥0) t,
              (2 * (∑' k : ℕ, (Φ r ω k) ^ 2) + 2 * (∑ k ∈ range K, (H r ω k) ^ 2)) ∂nnvolume :=
            integral_mono_ae hΦsub_int ((hΦ2_t.const_mul 2).add (hH2_int.const_mul 2)) hpt_le
        _ ≤ ∫ r in Set.Ioc (0 : ℝ≥0) T,
              (2 * (∑' k : ℕ, (Φ r ω k) ^ 2) + 2 * (∑ k ∈ range K, (H r ω k) ^ 2)) ∂nnvolume :=
            setIntegral_mono_set ((hΦ2_int.const_mul 2).add (hH2_T.const_mul 2))
              (.of_forall fun r => add_nonneg
                (mul_nonneg two_pos.le (tsum_nonneg fun _ => sq_nonneg _))
                (mul_nonneg two_pos.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
              (Eventually.of_forall (Set.Ioc_subset_Ioc_right ht.2))
        _ = 2 * cylindricalBracket Φ T ω + 2 * Q T ω := by
            rw [integral_add (hΦ2_int.const_mul 2) (hH2_T.const_mul 2), integral_const_mul,
              integral_const_mul, ← cylElemQuadVar_eq_setIntegral_nnvolume hu c T ω,
              cylindricalBracket_apply]
  have hX_decomp : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ≥0) T,
      X t ω = ((I t ω) ^ 2 - cylindricalBracket Φ t ω) + ((J t ω) ^ 2 - Q t ω) -
        2 * ∑ j ∈ range n, ∑ k ∈ range K, C j k t ω := by
    filter_upwards [hbr_decomp] with ω hbr t ht
    dsimp only [X, J, C]
    rw [(hbr t ht).1]
    have hmul : I t ω * cylElemIntegral β u n K c t ω =
        ∑ j ∈ range n, ∑ k ∈ range K, I t ω *
          (c j ω k * (β k (min t (u (j + 1))) ω - β k (min t (u j)) ω)) := by
      simp only [cylElemIntegral, mul_sum]
    simp only [sum_sub_distrib, ← hmul]
    ring
  have hC_prop (j : ℕ) (hj : j ∈ range n) (k : ℕ) (hk : k ∈ range K) :
      (∀ r ≤ T, Integrable (C j k r) P) ∧
        ∀ ⦃s t : ℝ≥0⦄, s ≤ t → t ≤ T → P[C j k t | ℱ s] =ᵐ[P] C j k s := by
    have hj' := mem_range.mp hj
    have hk' := mem_range.mp hk
    obtain ⟨M, hM⟩ := hc_bdd j hj' k hk'
    exact condExp_cylWiener_mul_single_sub_cross hI hβ k (grid_step_le hu hj')
      (huT (j + 1) (Nat.succ_le_of_lt hj')) (hc_sm j hj' k hk') hM
  have hJmg := martingale_cylElemIntegral_sq_sub_quadVar hβ hu hc_sm hc_bdd
  have hX_mg : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → t ≤ T → P[X t | ℱ s] =ᵐ[P] X s := by
    intro s t hst htT
    have hsT : s ≤ T := hst.trans htT
    have hI2_int (r : ℝ≥0) (hrT : r ≤ T) :
        Integrable (fun ω => (I r ω) ^ 2 - cylindricalBracket Φ r ω) P :=
      (hI.2.2.1 r hrT).2.integrable_sq.sub (hI.2.2.2.2.2.1.1 r hrT)
    have hJ2_int (r : ℝ≥0) : Integrable (fun ω => (J r ω) ^ 2 - Q r ω) P :=
      (memLp_cylElemIntegral hβ hu hc_sm hc_bdd r).integrable_sq.sub
        (integrable_cylElemQuadVar hc_sm hc_bdd r)
    have hCsum_int (r : ℝ≥0) (hrT : r ≤ T) :
        Integrable (fun ω => 2 * ∑ j ∈ range n, ∑ k ∈ range K, C j k r ω) P :=
      (integrable_finsetSum _ fun j hj => integrable_finsetSum _ fun k hk =>
        (hC_prop j hj k hk).1 r hrT).const_mul 2
    have hCsum_mg :
        P[(fun ω => 2 * ∑ j ∈ range n, ∑ k ∈ range K, C j k t ω) | ℱ s] =ᵐ[P]
          fun ω => 2 * ∑ j ∈ range n, ∑ k ∈ range K, C j k s ω := by
      have h1 : P[(fun ω => 2 * ∑ j ∈ range n, ∑ k ∈ range K, C j k t ω) | ℱ s] =ᵐ[P]
          (2 : ℝ) • P[(fun ω => ∑ j ∈ range n, ∑ k ∈ range K, C j k t ω) | ℱ s] :=
        condExp_smul (2 : ℝ) _ (ℱ s)
      have h2_raw := condExp_finsetSum (fun j hj => integrable_finsetSum _ fun k hk =>
        (hC_prop j hj k hk).1 t htT) (ℱ s)
      have h2_eq : (∑ j ∈ range n, fun ω => ∑ k ∈ range K, C j k t ω) =
          fun ω => ∑ j ∈ range n, ∑ k ∈ range K, C j k t ω := by
        ext ω; simp
      rw [h2_eq] at h2_raw
      have h3 (j : ℕ) (hj : j ∈ range n) :
          P[(fun ω => ∑ k ∈ range K, C j k t ω) | ℱ s] =ᵐ[P]
            fun ω => ∑ k ∈ range K, C j k s ω := by
        have ha := condExp_finsetSum (fun k hk => (hC_prop j hj k hk).1 t htT) (ℱ s)
        have ha_eq : (∑ k ∈ range K, C j k t) = fun ω => ∑ k ∈ range K, C j k t ω := by
          ext ω; simp
        rw [ha_eq] at ha
        have hb : ∀ᵐ ω ∂P, ∀ k ∈ range K, P[C j k t | ℱ s] ω = C j k s ω :=
          ae_all_iff.mpr fun k => if hk : k ∈ range K then
            ((hC_prop j hj k hk).2 hst htT).mono fun _ h _ => h
          else .of_forall fun _ h => absurd h hk
        filter_upwards [ha, hb] with ω hω1 hω2
        simp only [Finset.sum_apply] at hω1
        rw [hω1]
        exact Finset.sum_congr rfl fun k hk => hω2 k hk
      have h3_all : ∀ᵐ ω ∂P, ∀ j ∈ range n,
          P[(fun ω => ∑ k ∈ range K, C j k t ω) | ℱ s] ω = ∑ k ∈ range K, C j k s ω :=
        ae_all_iff.mpr fun j => if hj : j ∈ range n then
          (h3 j hj).mono fun _ h _ => h
        else .of_forall fun _ h => absurd h hj
      filter_upwards [h1, h2_raw, h3_all] with ω hω1 hω2 hω3
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hω1 hω2 ⊢
      rw [hω1, hω2]
      congr 1
      exact Finset.sum_congr rfl fun j hj => hω3 j hj
    have ht_ae : X t =ᵐ[P] fun ω =>
        ((I t ω) ^ 2 - cylindricalBracket Φ t ω) + ((J t ω) ^ 2 - Q t ω) -
          2 * ∑ j ∈ range n, ∑ k ∈ range K, C j k t ω :=
      hX_decomp.mono fun ω hω => hω t ⟨zero_le, htT⟩
    have hs_ae : X s =ᵐ[P] fun ω =>
        ((I s ω) ^ 2 - cylindricalBracket Φ s ω) + ((J s ω) ^ 2 - Q s ω) -
          2 * ∑ j ∈ range n, ∑ k ∈ range K, C j k s ω :=
      hX_decomp.mono fun ω hω => hω s ⟨zero_le, hsT⟩
    have hstep := (condExp_congr_ae ht_ae).trans
      (condExp_sub ((hI2_int t htT).add (hJ2_int t)) (hCsum_int t htT) (ℱ s))
    have hadd := condExp_add (hI2_int t htT) (hJ2_int t) (ℱ s)
    filter_upwards [hstep, hadd, hI.2.2.2.2.2.1.2 hst htT, hJmg.condExp_ae_eq hst,
      hCsum_mg, hs_ae] with ω h1 h2 h3 h4 h5 h6
    simp only [Pi.sub_apply, Pi.add_apply] at h1 h2 h3 h4 h5 ⊢
    rw [h1, h2, h3, h4, h5, h6]
  have hX_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t => X t ω) (Set.Icc (0 : ℝ≥0) T) := by
    filter_upwards [hI.2.1, hΦ_ae, hX_decomp] with ω hI_cont ⟨_, hΦ2_int, hΦk_int⟩ hdec
    have hbr_cont : ContinuousOn (fun t => cylindricalBracket Φ t ω) (Set.Icc (0 : ℝ≥0) T) :=
      continuousOn_setIntegral_Ioc_nnvolume₁ hΦ2_int
    have hC_cont (j : ℕ) (hj : j ∈ range n) (k : ℕ) (hk : k ∈ range K) :
        ContinuousOn (fun r => C j k r ω) (Set.Icc (0 : ℝ≥0) T) := by
      have h1 : ContinuousOn (fun r => I r ω * (c j ω k *
          (β k (min r (u (j + 1))) ω - β k (min r (u j)) ω))) (Set.Icc (0 : ℝ≥0) T) :=
        hI_cont.mul (continuousOn_const.mul
          (((hβ_cont k ω).comp (continuous_id.min continuous_const)).continuousOn.sub
            ((hβ_cont k ω).comp (continuous_id.min continuous_const)).continuousOn))
      have hint_cont : ContinuousOn (fun r : ℝ≥0 => ∫ y in Set.Ioc (0 : ℝ≥0) r, Φ y ω k ∂nnvolume)
          (Set.Icc (0 : ℝ≥0) T) := continuousOn_setIntegral_Ioc_nnvolume₁ (hΦk_int k hk)
      have h2_eq : Set.EqOn
          (fun r => ∫ y in Set.Ioc (min r (u j)) (min r (u (j + 1))), Φ y ω k ∂nnvolume)
          (fun r => (∫ y in Set.Ioc (0 : ℝ≥0) (min r (u (j + 1))), Φ y ω k ∂nnvolume) -
            (∫ y in Set.Ioc (0 : ℝ≥0) (min r (u j)), Φ y ω k ∂nnvolume))
          (Set.Icc (0 : ℝ≥0) T) := fun r _ =>
        setIntegral_Ioc_sub_eq (hΦk_int k hk)
          (min_le_min_left r (grid_step_le hu (mem_range.mp hj)))
          ((min_le_right r _).trans (huT (j + 1) (Nat.succ_le_of_lt (mem_range.mp hj))))
      have h2 : ContinuousOn
          (fun r => c j ω k * ∫ y in Set.Ioc (min r (u j)) (min r (u (j + 1))), Φ y ω k ∂nnvolume)
          (Set.Icc (0 : ℝ≥0) T) :=
        continuousOn_const.mul
          (((hint_cont.comp (continuous_id.min continuous_const).continuousOn
              fun r _ => ⟨zero_le, (min_le_right r _).trans
                (huT (j + 1) (Nat.succ_le_of_lt (mem_range.mp hj)))⟩).sub
            (hint_cont.comp (continuous_id.min continuous_const).continuousOn
              fun r _ => ⟨zero_le, (min_le_right r _).trans
                (huT j (mem_range.mp hj).le)⟩)).congr h2_eq)
      exact h1.sub h2
    have hRHS : ContinuousOn (fun t =>
        ((I t ω) ^ 2 - cylindricalBracket Φ t ω) + ((J t ω) ^ 2 - Q t ω) -
          2 * ∑ j ∈ range n, ∑ k ∈ range K, C j k t ω) (Set.Icc (0 : ℝ≥0) T) :=
      (((hI_cont.pow 2).sub hbr_cont).add
        (((continuous_cylElemIntegral (fun k => hβ_cont k ω)).continuousOn.pow 2).sub
          (continuous_cylElemQuadVar u n K c ω).continuousOn)).sub
        (continuousOn_const.mul
          (continuousOn_finsetSum _ fun j hj => continuousOn_finsetSum _ fun k hk =>
            hC_cont j hj k hk))
    exact hRHS.congr hdec
  obtain ⟨hXτ_int, hXτ_eq⟩ := integral_stoppedValue_eq_of_ae_continuous hX_mg hX_cont hτ
    (fun ω => WithTop.coe_le_coe.mpr (hτT ω))
  have hX0 : ∀ ω, X 0 ω = 0 := fun ω => by
    have hI0 : I 0 ω = 0 := congr_fun hI.1 ω
    simp [X, J, hI0]
  have huntop (r : ℝ≥0) : WithTop.untopA (r : WithTop ℝ≥0) = r := rfl
  have hXτ_eval : stoppedValue X (fun ω => (τ ω : WithTop ℝ≥0)) =
      fun ω => (I (τ ω) ω - J (τ ω) ω) ^ 2 - cylindricalBracket Φsub (τ ω) ω := by
    ext ω; dsimp only [stoppedValue, X]; rw [huntop]
  rw [hXτ_eval] at hXτ_int hXτ_eq
  simp_rw [hX0, integral_zero] at hXτ_eq
  obtain ⟨gI, hgI_sm, hgI_ae⟩ := exists_stronglyMeasurable_ae_eq_stoppedValue_of_ae_continuous
    le_rfl (fun u hu => hI.2.2.2.1 le_rfl hu) hI.2.1 hτ (fun ω => WithTop.coe_le_coe.mpr (hτT ω))
  obtain ⟨gJ, hgJ_sm, hgJ_ae⟩ := exists_stronglyMeasurable_ae_eq_stoppedValue_of_ae_continuous
    le_rfl (fun u _ => (martingale_cylElemIntegral hβ hu hc_sm hc_bdd).condExp_ae_eq le_rfl)
    (.of_forall fun ω => (continuous_cylElemIntegral (fun k => hβ_cont k ω)).continuousOn)
    hτ (fun ω => WithTop.coe_le_coe.mpr (hτT ω))
  have hIJ_asm : AEStronglyMeasurable (fun ω => (I (τ ω) ω - J (τ ω) ω) ^ 2) P := by
    refine (((hgI_sm.sub hgJ_sm).pow 2).mono (ℱ.le T)).aestronglyMeasurable.congr ?_
    filter_upwards [hgI_ae, hgJ_ae] with ω h1 h2
    simp only [stoppedValue, huntop] at h1 h2
    simp [h1, h2, J]
  have hbr_asm : AEStronglyMeasurable (fun ω => cylindricalBracket Φsub (τ ω) ω) P :=
    (hIJ_asm.sub hXτ_int.aestronglyMeasurable).congr
      (.of_forall fun ω => by dsimp only [Pi.sub_apply]; ring)
  have hbr_dom : ∀ᵐ ω ∂P, ‖cylindricalBracket Φsub (τ ω) ω‖ ≤
      2 * cylindricalBracket Φ T ω + 2 * Q T ω :=
    hbr_decomp.mono fun ω hω => by
      rw [Real.norm_of_nonneg (cylindricalBracket_nonneg Φsub (τ ω) ω)]
      exact (hω (τ ω) ⟨zero_le, hτT ω⟩).2
  have hbr_int : Integrable (fun ω => cylindricalBracket Φsub (τ ω) ω) P :=
    (((hI.2.2.2.2.2.1.1 T le_rfl).const_mul 2).add
      ((integrable_cylElemQuadVar hc_sm hc_bdd T).const_mul 2)).mono' hbr_asm hbr_dom
  have hIJ_int : Integrable (fun ω => (I (τ ω) ω - J (τ ω) ω) ^ 2) P :=
    (hXτ_int.add hbr_int).congr (.of_forall fun ω => by dsimp only [Pi.add_apply]; ring)
  refine ⟨hIJ_int, hbr_int, ?_⟩
  rw [integral_sub hIJ_int hbr_int] at hXτ_eq
  linarith

/-- **Exact stopped Itô isometry** for `IsCylindricalWienerIntegral` at a bounded stopping time
`τ ≤ T`. -/
theorem integral_sq_stopped_cylindricalWienerIntegral {T : ℝ≥0} {β : ℕ → ℝ≥0 → Ω → ℝ}
    {Φ : ℝ≥0 → Ω → ℕ → ℝ} {I : ℝ≥0 → Ω → ℝ} (hI : IsCylindricalWienerIntegral ℱ P T β Φ I)
    (hβ : IsCylindricalPreBrownian ℱ β P) (hβ_cont : ∀ k ω, Continuous (fun t => β k t ω))
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0))) (hτT : ∀ ω, τ ω ≤ T) :
    Integrable (fun ω => (I (τ ω) ω) ^ 2) P ∧
      Integrable (fun ω => cylindricalBracket Φ (τ ω) ω) P ∧
      ∫ ω, (I (τ ω) ω) ^ 2 ∂P = ∫ ω, cylindricalBracket Φ (τ ω) ω ∂P := by
  have h := integral_sq_sub_cylElemIntegral_stopped hI hβ hβ_cont (u := fun _ => 0)
    (n := 0) (K := 0) (fun _ _ _ _ _ => le_rfl) (fun _ _ => zero_le) (c := fun _ _ _ => 0)
    (fun _ hj => absurd hj (Nat.not_lt_zero _)) (fun _ hj => absurd hj (Nat.not_lt_zero _))
    hτ hτT
  simpa only [cylElemIntegral_zero_modes, cylElemIntegrand_zero_modes, sub_zero] using h

/-- For a scalar cylindrical Wiener integral `I` of `Φ` and a bounded stopping time `τ ≤ T`, the
stopped mode integral over `(s, t]` agrees `P`-a.e. with an `ℱ t`-strongly measurable function. -/
theorem exists_stronglyMeasurable_ae_eq_setIntegral_mode_stopped {T s t : ℝ≥0}
    {β : ℕ → ℝ≥0 → Ω → ℝ} {Φ : ℝ≥0 → Ω → ℕ → ℝ} {I : ℝ≥0 → Ω → ℝ}
    (hI : IsCylindricalWienerIntegral ℱ P T β Φ I)
    (hβ : IsCylindricalPreBrownian ℱ β P) (hβ_cont : ∀ k ω, Continuous (fun r => β k r ω))
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0))) (hτT : ∀ ω, τ ω ≤ T)
    (k : ℕ) (hst : s ≤ t) (htT : t ≤ T) :
    ∃ g : Ω → ℝ, StronglyMeasurable[ℱ t] g ∧
      g =ᵐ[P] fun ω => ∫ r in Set.Ioc s t,
        (Set.Ioc (0 : ℝ≥0) (τ ω)).indicator (fun r => Φ r ω k) r ∂nnvolume := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have huntop (r : ℝ≥0) : WithTop.untopA (r : WithTop ℝ≥0) = r := rfl
  have hsingle (u : ℝ≥0) (huT : u ≤ T) :
      ∃ g : Ω → ℝ, StronglyMeasurable[ℱ u] g ∧
        g =ᵐ[P] fun ω => ∫ r in Set.Ioc (0 : ℝ≥0) (min u (τ ω)), Φ r ω k ∂nnvolume := by
    let σ : Ω → WithTop ℝ≥0 := fun ω => ((min u (τ ω) : ℝ≥0) : WithTop ℝ≥0)
    have hσ : IsStoppingTime ℱ σ := by
      intro r
      have hset : {ω | σ ω ≤ (r : WithTop ℝ≥0)} =
          (if u ≤ r then Set.univ else ∅) ∪ {ω | (τ ω : WithTop ℝ≥0) ≤ r} := by
        ext ω
        simp only [Set.mem_ofPred_eq, σ, WithTop.coe_le_coe, min_le_iff, Set.mem_union]
        by_cases hur : u ≤ r <;> simp [hur]
      rw [hset]
      refine MeasurableSet.union ?_ (hτ r)
      by_cases hur : u ≤ r <;> simp [hur]
    have hσu : ∀ ω, σ ω ≤ (u : WithTop ℝ≥0) := fun ω => WithTop.coe_le_coe.mpr (min_le_left u (τ ω))
    let X₁ (r : ℝ≥0) (ω : Ω) : ℝ :=
      I r ω * β k r ω - ∫ y in Set.Ioc (0 : ℝ≥0) r, Φ y ω k ∂nnvolume
    let X₂ (r : ℝ≥0) (ω : Ω) : ℝ := I r ω * β k r ω
    have hX₁_cont : ∀ᵐ ω ∂P, ContinuousOn (fun r => X₁ r ω) (Set.Icc (0 : ℝ≥0) T) := by
      filter_upwards [hI.2.1, hI.2.2.2.2.1.2.2 k] with ω hIc hΦk
      exact (hIc.mul (hβ_cont k ω).continuousOn).sub (continuousOn_setIntegral_Ioc_nnvolume₁ hΦk)
    have hX₂_cont : ∀ᵐ ω ∂P, ContinuousOn (fun r => X₂ r ω) (Set.Icc (0 : ℝ≥0) T) :=
      hI.2.1.mono fun ω hIc => hIc.mul (hβ_cont k ω).continuousOn
    obtain ⟨g₁, hg₁_sm, hg₁_ae⟩ := exists_stronglyMeasurable_ae_eq_stoppedValue_of_ae_continuous
      huT (fun r hr => hI.2.2.2.2.2.2.2 k le_rfl hr) hX₁_cont hσ hσu
    obtain ⟨g₂, hg₂_sm, hg₂_ae⟩ := exists_stronglyMeasurable_ae_eq_stoppedValue_of_ae_continuous
      huT (fun r hr => .of_forall (congr_fun (condExp_of_stronglyMeasurable (ℱ.le r)
        ((hI.2.2.1 r hr).1.mul (hβ.stronglyAdapted k r)) (hI.2.2.2.2.2.2.1 k r hr).1)))
      hX₂_cont hσ hσu
    refine ⟨fun ω => g₂ ω - g₁ ω, hg₂_sm.sub hg₁_sm, ?_⟩
    filter_upwards [hg₁_ae, hg₂_ae] with ω h1 h2
    simp only [stoppedValue, σ, Pi.mul_apply, huntop] at h1 h2
    rw [h2, h1]; ring
  obtain ⟨gt, hgt_sm, hgt_ae⟩ := hsingle t htT
  obtain ⟨gs, hgs_sm, hgs_ae⟩ := hsingle s (hst.trans htT)
  refine ⟨fun ω => gt ω - gs ω, hgt_sm.sub (hgs_sm.mono (ℱ.mono hst)), ?_⟩
  filter_upwards [hgt_ae, hgs_ae, hI.2.2.2.2.1.2.2 k] with ω ht_eq hs_eq hΦk
  have hinter : Set.Ioc s t ∩ Set.Ioc (0 : ℝ≥0) (τ ω) = Set.Ioc (min s (τ ω)) (min t (τ ω)) := by
    rw [Set.inter_comm]
    have h := Ioc_zero_inter_Ioc (t := τ ω) hst
    simpa [min_comm] using h
  rw [setIntegral_indicator measurableSet_Ioc, hinter,
    setIntegral_Ioc_sub_eq hΦk (min_le_min_right (τ ω) hst) ((min_le_right t (τ ω)).trans (hτT ω)),
    ht_eq, hs_eq]

end CylindricalComparison

end ProbabilityTheory
