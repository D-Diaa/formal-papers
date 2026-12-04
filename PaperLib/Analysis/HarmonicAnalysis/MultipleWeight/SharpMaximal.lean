module

public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.SelfImprovement
public import PaperLib.Analysis.HarmonicAnalysis.MultipleWeight.MaximalFunction
public import TauCeti.MeasureTheory.Integral.SharpMaximalFunction

import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# The $r$-Maximal Function and $r$-Sharp Maximal Function

This module develops the scalar $r$-maximal function $\mathcal{M}_r f = \mathcal{M}(|f|^r)^{1/r}$,
the $r$-sharp maximal function $\mathscr{M}_r^\sharp f(x) = \sup_{B \ni x} \inf_c
(\fint_B \|f(y) - c\|^r \, d\mu(y))^{1/r}$ (along with its axis-aligned cube variant on
$\mathbb{R}^d$), their pointwise inequalities and comparisons with `TauCeti.sharpMaximalFunction`,
Muckenhoupt weighted $L^p(w)$ boundedness of $\mathcal{M}_r$ ($0 < r < p$, $w \in A_{p/r}$), and
sharpness / non-vacuity witnesses.

## Main declarations

* `TauCeti.uncenteredMaximalFunctionR`, `TauCeti.uncenteredMaximalFunctionR_def`,
  `TauCeti.uncenteredMaximalFunctionR_one`, `TauCeti.uncenteredMaximalFunctionR_mono_exp`,
  `TauCeti.lowerSemicontinuous_uncenteredMaximalFunctionR`,
  `TauCeti.measurable_uncenteredMaximalFunctionR`,
  `TauCeti.aemeasurable_uncenteredMaximalFunctionR`,
  `TauCeti.multilinearMaximalFunctionR_fin_one`,
  `TauCeti.multilinearMaximalFunctionR_le_prod_uncenteredMaximalFunctionR`,
  `TauCeti.uncenteredMaximalFunctionR_mono_ae`,
  `TauCeti.lintegral_rpow_uncenteredMaximalFunctionR_withDensity_le`,
  `TauCeti.eLpNorm_uncenteredMaximalFunctionR_withDensity_le`: the $r$-variant of the uncentered
  Hardy–Littlewood maximal function and its weighted $L^p(w)$ bound for $w \in A_{p/r}$.
* `TauCeti.sharpMaximalFunctionR`, `TauCeti.sharpMaximalFunctionR_def`,
  `TauCeti.iInf_setLAverage_le_sharpMaximalFunctionR`, `TauCeti.sharpMaximalFunctionR_le`,
  `TauCeti.lowerSemicontinuous_sharpMaximalFunctionR`,
  `TauCeti.measurable_sharpMaximalFunctionR`, `TauCeti.aemeasurable_sharpMaximalFunctionR`,
  `TauCeti.sharpMaximalFunctionR_congr_ae`, `TauCeti.sharpMaximalFunctionR_const`,
  `TauCeti.sharpMaximalFunctionR_mono_exp`,
  `TauCeti.sharpMaximalFunctionR_le_uncenteredMaximalFunctionR`,
  `TauCeti.rpow_sharpMaximalFunctionR_one_rpow_le`,
  `TauCeti.sharpMaximalFunctionR_one_le_sharpMaximalFunction`,
  `TauCeti.sharpMaximalFunction_le_two_mul_sharpMaximalFunctionR_one`: the $r$-sharp maximal
  function over open balls and its pointwise inequalities.
* `TauCeti.sharpCubeMaximalFunctionR`, `TauCeti.sharpCubeMaximalFunctionR_def`,
  `TauCeti.lowerSemicontinuous_sharpCubeMaximalFunctionR`,
  `TauCeti.measurable_sharpCubeMaximalFunctionR`,
  `TauCeti.sharpMaximalFunctionR_le_mul_cubeSharpMaximal`,
  `TauCeti.sharpCubeMaximalFunctionR_le_mul_sharpMaximal`: axis-aligned cube $r$-sharp maximal
  function on `EuclideanSpace ℝ (Fin d)` and two-sided comparability with the ball operator.
* `TauCeti.exists_sharpMaximalFunctionR_pos_real`,
  `TauCeti.sharpMaximalFunctionR_eq_zero_of_fin_zero`: non-vacuity witness on $\mathbb{R}$ and
  dimension-sharpness witness at $d = 0$.
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set
open scoped BigOperators ENNReal NNReal Topology

namespace TauCeti

/-! ### 1. The Scalar $r$-Maximal Function $\mathcal{M}_r$ -/

section UncenteredMaximalR

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ENorm F]

/-- The **$r$-maximal function** $\mathcal{M}_r f(x) := \mathcal{M}(\|f\|^r)(x)^{1/r}$ associated
with the uncentered Hardy–Littlewood maximal operator. -/
noncomputable def uncenteredMaximalFunctionR (μ : Measure X) (r : ℝ) (f : X → F) (x : X) : ℝ≥0∞ :=
  uncenteredMaximalFunction μ (fun y ↦ ‖f y‖ₑ ^ r) x ^ r⁻¹

/-- Definitional unfolding of `TauCeti.uncenteredMaximalFunctionR`. -/
theorem uncenteredMaximalFunctionR_def (μ : Measure X) (r : ℝ) (f : X → F) (x : X) :
    uncenteredMaximalFunctionR μ r f x =
      uncenteredMaximalFunction μ (fun y ↦ ‖f y‖ₑ ^ r) x ^ r⁻¹ := rfl

@[simp, grind =]
theorem uncenteredMaximalFunctionR_one (μ : Measure X) (f : X → F) (x : X) :
    uncenteredMaximalFunctionR μ 1 f x = uncenteredMaximalFunction μ f x := by
  simp only [uncenteredMaximalFunctionR_def, inv_one, ENNReal.rpow_one,
    uncenteredMaximalFunction_enorm]

/-- For `m = 1`, `multilinearMaximalFunctionR` reduces to `uncenteredMaximalFunctionR`. -/
@[simp, grind =]
theorem multilinearMaximalFunctionR_fin_one (μ : Measure X) (r : ℝ) (f : Fin 1 → X → F) (x : X) :
    multilinearMaximalFunctionR μ r f x = uncenteredMaximalFunctionR μ r (f 0) x := by
  rw [multilinearMaximalFunctionR_def, uncenteredMaximalFunctionR_def,
    multilinearMaximalFunction_one]

/-- Lower semicontinuity of `uncenteredMaximalFunctionR μ r f` for `0 < r`. -/
theorem lowerSemicontinuous_uncenteredMaximalFunctionR (μ : Measure X) {r : ℝ} (hr : 0 < r)
    (f : X → F) : LowerSemicontinuous (uncenteredMaximalFunctionR μ r f) := fun x t ht ↦ by
  change t < uncenteredMaximalFunction μ (fun y ↦ ‖f y‖ₑ ^ r) x ^ r⁻¹ at ht
  filter_upwards [lowerSemicontinuous_uncenteredMaximalFunction μ _ x (t ^ r)
    ((ENNReal.lt_rpow_inv_iff hr).mp ht)] with z hz using (ENNReal.lt_rpow_inv_iff hr).mpr hz

/-- Borel measurability of `uncenteredMaximalFunctionR μ r f`. -/
@[fun_prop]
theorem measurable_uncenteredMaximalFunctionR [OpensMeasurableSpace X] (μ : Measure X) (r : ℝ)
    (f : X → F) : Measurable (uncenteredMaximalFunctionR μ r f) :=
  (measurable_uncenteredMaximalFunction μ _).pow_const _

/-- Almost-everywhere measurability of `uncenteredMaximalFunctionR μ r f`. -/
theorem aemeasurable_uncenteredMaximalFunctionR [OpensMeasurableSpace X] (μ : Measure X) (r : ℝ)
    (f : X → F) : AEMeasurable (uncenteredMaximalFunctionR μ r f) μ :=
  (measurable_uncenteredMaximalFunctionR μ r f).aemeasurable

/-- Monotonicity of `uncenteredMaximalFunctionR` in the exponent (`0 < r ≤ s`). -/
theorem uncenteredMaximalFunctionR_mono_exp (μ : Measure X) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    (f : X → F) (x : X) :
    uncenteredMaximalFunctionR μ r f x ≤ uncenteredMaximalFunctionR μ s f x := by
  simpa only [multilinearMaximalFunctionR_fin_one] using
    multilinearMaximalFunctionR_mono_exp μ hr hrs (fun _ : Fin 1 ↦ f) x

/-- Pointwise bound $\mathbf{M}_r(\vec{f})(x) \le \prod_j \mathcal{M}_r(f_j)(x)$ (`0 < r`). -/
theorem multilinearMaximalFunctionR_le_prod_uncenteredMaximalFunctionR {m : ℕ} (μ : Measure X)
    {r : ℝ} (hr : 0 < r) (f : Fin m → X → F) (x : X) :
    multilinearMaximalFunctionR μ r f x ≤ ∏ j : Fin m, uncenteredMaximalFunctionR μ r (f j) x :=
  multilinearMaximalFunctionR_le_prod μ hr f x

/-- Almost-everywhere monotonicity of `uncenteredMaximalFunctionR` (`0 < r`). -/
theorem uncenteredMaximalFunctionR_mono_ae {μ : Measure X} {r : ℝ} (hr : 0 < r) {f g : X → F}
    (h : ∀ᵐ y ∂μ, ‖f y‖ₑ ≤ ‖g y‖ₑ) (x : X) :
    uncenteredMaximalFunctionR μ r f x ≤ uncenteredMaximalFunctionR μ r g x :=
  ENNReal.rpow_le_rpow
    (uncenteredMaximalFunction_mono_ae
      (h.mono fun _ hy ↦ by simp only [eNorm_eq_self]; exact ENNReal.rpow_le_rpow hy hr.le))
    (inv_nonneg.mpr hr.le)

/-- Weighted strong-type $L^p(\mu.\mathrm{withDensity}\,w)$ bound for $\mathcal{M}_r$ when
$0 < r < p$ and $w \in A_{p / r}(\mu)$. -/
theorem lintegral_rpow_uncenteredMaximalFunctionR_withDensity_le
    [TopologicalSpace.SeparableSpace X] [OpensMeasurableSpace X]
    {D : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith D μ)
    (hball : ∀ (x : X) {ρ : ℝ}, 0 < ρ → 0 < μ (ball x ρ) ∧ μ (ball x ρ) < ∞)
    {r p : ℝ} (hr : 0 < r) (hrp : r < p) {w : X → ℝ≥0∞}
    (hw : IsMuckenhouptWeight μ (p / r) w) {κ : ℝ≥0} (hκ : muckenhouptConst μ (p / r) w ≤ κ)
    {f : X → F} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ) :
    ∫⁻ x, uncenteredMaximalFunctionR μ r f x ^ p ∂(μ.withDensity w) ≤
      (muckenhouptMaximalBound D (p / r) κ : ℝ≥0∞) ^ (p / r) *
        ∫⁻ x, ‖f x‖ₑ ^ p ∂(μ.withDensity w) := by
  have hlhs : ∀ x, uncenteredMaximalFunctionR μ r f x ^ p =
      uncenteredMaximalFunction μ (fun y ↦ ‖f y‖ₑ ^ r) x ^ (p / r) := fun x ↦ by
    rw [uncenteredMaximalFunctionR_def, ← ENNReal.rpow_mul, inv_mul_eq_div]
  have hrhs : ∀ x, (‖f x‖ₑ ^ r) ^ (p / r) = ‖f x‖ₑ ^ p := fun x ↦ by
    rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hr.ne']
  simp_rw [hlhs, ← hrhs]
  exact lintegral_rpow_uncenteredMaximalFunction_withDensity_le hD hball ((one_lt_div hr).mpr hrp)
    hw hκ (by simpa only [eNorm_eq_self] using hf.pow_const r)

/-- Weighted `eLpNorm` bound for $\mathcal{M}_r$ when $0 < r < p$ and $w \in A_{p / r}(\mu)$. -/
theorem eLpNorm_uncenteredMaximalFunctionR_withDensity_le
    [TopologicalSpace.SeparableSpace X] [OpensMeasurableSpace X]
    {D : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith D μ)
    (hball : ∀ (x : X) {ρ : ℝ}, 0 < ρ → 0 < μ (ball x ρ) ∧ μ (ball x ρ) < ∞)
    {r p : ℝ} (hr : 0 < r) (hrp : r < p) {w : X → ℝ≥0∞}
    (hw : IsMuckenhouptWeight μ (p / r) w) {κ : ℝ≥0} (hκ : muckenhouptConst μ (p / r) w ≤ κ)
    {f : X → F} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ) :
    eLpNorm (uncenteredMaximalFunctionR μ r f) (ENNReal.ofReal p) (μ.withDensity w) ≤
      (muckenhouptMaximalBound D (p / r) κ : ℝ≥0∞) ^ r⁻¹ *
        eLpNorm (fun x ↦ ‖f x‖ₑ) (ENNReal.ofReal p) (μ.withDensity w) := by
  have hp_pos : 0 < p := hr.trans hrp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
      (measurable_uncenteredMaximalFunctionR μ r f).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
      (hf.mono_ac (withDensity_absolutelyContinuous μ w)).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp_pos.le]
  simp only [eNorm_eq_self]
  refine (ENNReal.rpow_le_rpow
    (lintegral_rpow_uncenteredMaximalFunctionR_withDensity_le hD hball hr hrp hw hκ hf)
    (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    show p / r * (1 / p) = r⁻¹ by field_simp [hp_pos.ne', hr.ne']]

end UncenteredMaximalR

/-! ### 2. The $r$-Sharp Maximal Function $\mathscr{M}_r^\sharp$ and Pointwise Comparisons -/

section SharpMaximalR

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [SeminormedAddCommGroup F]

/-- The **$r$-sharp maximal function** $\mathscr{M}_r^\sharp f(x)$ over open balls:
$\sup_{B \ni x} \inf_{c \in F} \bigl(\fint_B \|f(z) - c\|^r \, d\mu(z)\bigr)^{1/r}$. -/
noncomputable def sharpMaximalFunctionR (μ : Measure X) (r : ℝ) (f : X → F) (x : X) : ℝ≥0∞ :=
  ⨆ (y : X) (R : ℝ) (_ : x ∈ ball y R), ⨅ c : F, (⨍⁻ z in ball y R, ‖f z - c‖ₑ ^ r ∂μ) ^ r⁻¹

/-- Definitional unfolding of `TauCeti.sharpMaximalFunctionR`. -/
theorem sharpMaximalFunctionR_def (μ : Measure X) (r : ℝ) (f : X → F) (x : X) :
    sharpMaximalFunctionR μ r f x =
      ⨆ (y : X) (R : ℝ) (_ : x ∈ ball y R),
        ⨅ c : F, (⨍⁻ z in ball y R, ‖f z - c‖ₑ ^ r ∂μ) ^ r⁻¹ := rfl

/-- The infimum of $r$-oscillations on any open ball containing `x` is at most
`sharpMaximalFunctionR μ r f x`. -/
theorem iInf_setLAverage_le_sharpMaximalFunctionR (μ : Measure X) (r : ℝ) (f : X → F)
    {x y : X} {R : ℝ} (hx : x ∈ ball y R) :
    (⨅ c : F, (⨍⁻ z in ball y R, ‖f z - c‖ₑ ^ r ∂μ) ^ r⁻¹) ≤ sharpMaximalFunctionR μ r f x :=
  le_iSup₂_of_le y R (le_iSup (fun _ : x ∈ ball y R ↦ _) hx)

/-- Universal ball-bound characterization for `sharpMaximalFunctionR`. -/
theorem sharpMaximalFunctionR_le {μ : Measure X} {r : ℝ} {f : X → F} {x : X} {a : ℝ≥0∞}
    (h : ∀ y R, x ∈ ball y R → (⨅ c : F, (⨍⁻ z in ball y R, ‖f z - c‖ₑ ^ r ∂μ) ^ r⁻¹) ≤ a) :
    sharpMaximalFunctionR μ r f x ≤ a :=
  iSup₂_le fun y R ↦ iSup_le (h y R)

/-- Lower semicontinuity of `sharpMaximalFunctionR μ r f`. -/
theorem lowerSemicontinuous_sharpMaximalFunctionR (μ : Measure X) (r : ℝ) (f : X → F) :
    LowerSemicontinuous (sharpMaximalFunctionR μ r f) := fun x t ht ↦ by
  simp only [sharpMaximalFunctionR_def, lt_iSup_iff, exists_prop] at ht
  obtain ⟨y, R, hx, hlt⟩ := ht
  filter_upwards [isOpen_ball.mem_nhds hx] with z hz
  exact hlt.trans_le (iInf_setLAverage_le_sharpMaximalFunctionR μ r f hz)

/-- Borel measurability of `sharpMaximalFunctionR μ r f`. -/
@[fun_prop]
theorem measurable_sharpMaximalFunctionR [OpensMeasurableSpace X] (μ : Measure X) (r : ℝ)
    (f : X → F) : Measurable (sharpMaximalFunctionR μ r f) :=
  (lowerSemicontinuous_sharpMaximalFunctionR μ r f).measurable

/-- Almost-everywhere measurability of `sharpMaximalFunctionR μ r f`. -/
theorem aemeasurable_sharpMaximalFunctionR [OpensMeasurableSpace X] (μ : Measure X) (r : ℝ)
    (f : X → F) : AEMeasurable (sharpMaximalFunctionR μ r f) μ :=
  (measurable_sharpMaximalFunctionR μ r f).aemeasurable

/-- Almost-everywhere congruence of `sharpMaximalFunctionR`. -/
theorem sharpMaximalFunctionR_congr_ae {μ : Measure X} {r : ℝ} {f g : X → F} (h : f =ᵐ[μ] g) :
    sharpMaximalFunctionR μ r f = sharpMaximalFunctionR μ r g := by
  funext x; simp only [sharpMaximalFunctionR_def]
  exact iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ iInf_congr fun _ ↦
    congrArg (· ^ r⁻¹) (laverage_congr ((ae_restrict_of_ae h).mono fun _ hz ↦ by dsimp; rw [hz]))

/-- For `0 < r`, the $r$-sharp maximal function of a constant function vanishes identically. -/
@[simp]
theorem sharpMaximalFunctionR_const (μ : Measure X) {r : ℝ} (hr : 0 < r) (b : F) :
    sharpMaximalFunctionR μ r (fun _ ↦ b) = 0 := by
  funext x
  refine le_antisymm (sharpMaximalFunctionR_le fun _ _ _ ↦ (iInf_le _ b).trans_eq ?_) zero_le
  simp [ENNReal.zero_rpow_of_pos hr, ENNReal.zero_rpow_of_pos (inv_pos.mpr hr)]

/-- Monotonicity of $\mathscr{M}_r^\sharp f$ in the exponent (`0 < r ≤ s`). -/
theorem sharpMaximalFunctionR_mono_exp (μ : Measure X) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    (f : X → F) (x : X) :
    sharpMaximalFunctionR μ r f x ≤ sharpMaximalFunctionR μ s f x := by
  have hs : 0 < s := hr.trans_le hrs
  refine sharpMaximalFunctionR_le fun y R hx ↦
    le_trans (le_iInf fun c ↦ iInf_le_of_le c ?_)
      (iInf_setLAverage_le_sharpMaximalFunctionR μ s f hx)
  have hj : (⨍⁻ z in ball y R, ‖f z - c‖ₑ ^ r ∂μ) ^ (s / r) ≤
      ⨍⁻ z in ball y R, ‖f z - c‖ₑ ^ s ∂μ :=
    (rpow_laverage_le_laverage_rpow ((one_le_div hr).mpr hrs)).trans_eq <|
      laverage_congr (.of_forall fun _ ↦ by
        dsimp; rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hr.ne'])
  rw [show r⁻¹ = s / r * s⁻¹ by field_simp [hr.ne', hs.ne'], ENNReal.rpow_mul]
  exact ENNReal.rpow_le_rpow hj (inv_nonneg.mpr hs.le)

/-- Pointwise domination $\mathscr{M}_r^\sharp f(x) \le \mathcal{M}_r f(x)$ (`0 < r`). -/
theorem sharpMaximalFunctionR_le_uncenteredMaximalFunctionR (μ : Measure X) {r : ℝ} (hr : 0 < r)
    (f : X → F) (x : X) :
    sharpMaximalFunctionR μ r f x ≤ uncenteredMaximalFunctionR μ r f x :=
  sharpMaximalFunctionR_le fun y R hx ↦ (iInf_le _ (0 : F)).trans <| by
    simp only [sub_zero, uncenteredMaximalFunctionR_def]
    refine ENNReal.rpow_le_rpow ?_ (inv_nonneg.mpr hr.le)
    have havg := setLAverage_le_uncenteredMaximalFunction μ (fun z ↦ ‖f z‖ₑ ^ r) hx
    simpa only [eNorm_eq_self] using havg

private lemma abs_rpow_sub_rpow_le {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr0 : 0 < r)
    (hr1 : r ≤ 1) : |a ^ r - b ^ r| ≤ |a - b| ^ r := by
  have hsub : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → (u + v) ^ r ≤ u ^ r + v ^ r := fun {u v} hu hv ↦ by
    rcases eq_or_lt_of_le (add_nonneg hu hv) with h0 | hpos
    · simp [show u = 0 by linarith, show v = 0 by linarith, Real.zero_rpow hr0.ne']
    · have hsum : 1 ≤ (u / (u + v)) ^ r + (v / (u + v)) ^ r := by
        have h1 : u / (u + v) + v / (u + v) = 1 := by
          rw [← add_div, div_self hpos.ne']
        calc (1 : ℝ) = u / (u + v) + v / (u + v) := h1.symm
          _ ≤ (u / (u + v)) ^ r + (v / (u + v)) ^ r := add_le_add
              (Real.self_le_rpow_of_le_one (div_nonneg hu hpos.le)
                ((div_le_one hpos).mpr (by linarith)) hr1)
              (Real.self_le_rpow_of_le_one (div_nonneg hv hpos.le)
                ((div_le_one hpos).mpr (by linarith)) hr1)
      have hmul := mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hpos.le r)
      rwa [one_mul, add_mul, ← Real.mul_rpow (div_nonneg hu hpos.le) hpos.le,
        ← Real.mul_rpow (div_nonneg hv hpos.le) hpos.le, div_mul_cancel₀ _ hpos.ne',
        div_mul_cancel₀ _ hpos.ne'] at hmul
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h1 : b ^ r ≤ a ^ r + |a - b| ^ r :=
      (Real.rpow_le_rpow hb (by linarith [le_abs_self (b - a), abs_sub_comm a b] :
        b ≤ a + |a - b|) hr0.le).trans (hsub ha (abs_nonneg (a - b)))
    linarith
  · have h2 : a ^ r ≤ b ^ r + |a - b| ^ r :=
      (Real.rpow_le_rpow ha (by linarith [le_abs_self (a - b)] : a ≤ b + |a - b|) hr0.le).trans
        (hsub hb (abs_nonneg (a - b)))
    linarith

/-- For `0 < r ≤ 1`, $(\mathscr{M}_1^\sharp(\|f\|^r)(x))^{1/r} \le \mathscr{M}_r^\sharp f(x)$ with
exact constant `1`, proved from $|\|f(z)\|^r - \|c\|^r| \le \|f(z) - c\|^r$. -/
theorem rpow_sharpMaximalFunctionR_one_rpow_le (μ : Measure X) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) (f : X → F) (x : X) :
    sharpMaximalFunctionR μ 1 (fun y ↦ ‖f y‖ ^ r) x ^ r⁻¹ ≤ sharpMaximalFunctionR μ r f x := by
  rw [sharpMaximalFunctionR_def, ENNReal.iSup_rpow_of_pos (inv_pos.mpr hr0)]
  refine iSup_le fun y ↦ ?_
  rw [ENNReal.iSup_rpow_of_pos (inv_pos.mpr hr0)]; refine iSup_le fun R ↦ ?_
  rw [ENNReal.iSup_rpow_of_pos (inv_pos.mpr hr0)]; refine iSup_le fun hx ↦ ?_
  refine le_trans (le_iInf fun c ↦ ?_) (iInf_setLAverage_le_sharpMaximalFunctionR μ r f hx)
  refine (ENNReal.rpow_le_rpow (iInf_le _ (‖c‖ ^ r)) (inv_nonneg.mpr hr0.le)).trans ?_
  simp only [inv_one, ENNReal.rpow_one]
  refine ENNReal.rpow_le_rpow (laverage_mono_ae (.of_forall fun z ↦ ?_)) (inv_nonneg.mpr hr0.le)
  dsimp only
  rw [Real.eNorm_eq_ofReal_abs, ← ofReal_norm (f z - c),
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le]
  exact ENNReal.ofReal_le_ofReal <| (abs_rpow_sub_rpow_le (norm_nonneg _) (norm_nonneg _) hr0
    hr1).trans (Real.rpow_le_rpow (abs_nonneg _) (abs_norm_sub_norm_le (f z) c) hr0.le)

/-- Comparison $\mathscr{M}_1^\sharp g(x) \le g^\sharp(x)$ with `TauCeti.sharpMaximalFunction`. -/
theorem sharpMaximalFunctionR_one_le_sharpMaximalFunction {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (μ : Measure X) (g : X → G) (x : X) :
    sharpMaximalFunctionR μ 1 g x ≤ sharpMaximalFunction μ g x :=
  sharpMaximalFunctionR_le fun y R hx ↦ (iInf_le _ (⨍ z in ball y R, g z ∂μ)).trans <| by
    simpa only [inv_one, ENNReal.rpow_one] using
      setLAverage_enorm_sub_setAverage_le_sharpMaximalFunction μ g hx

/-- Reverse comparison $g^\sharp(x) \le 2 \, \mathscr{M}_1^\sharp g(x)$ with
`TauCeti.sharpMaximalFunction` for a.e. strongly measurable functions into a Banach space. -/
theorem sharpMaximalFunction_le_two_mul_sharpMaximalFunctionR_one {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {μ : Measure X} {g : X → G}
    (hg : AEStronglyMeasurable g μ) (x : X) :
    sharpMaximalFunction μ g x ≤ 2 * sharpMaximalFunctionR μ 1 g x := by
  refine sharpMaximalFunction_le fun y R hx ↦ ?_
  rcases eq_or_ne (μ (ball y R)) 0 with hB0 | hB0; · simp [Measure.restrict_eq_zero.mpr hB0]
  rcases eq_or_ne (μ (ball y R)) ∞ with hBtop | hBtop; · simp [setLAverage_eq, hBtop]
  refine le_trans ?_ (mul_le_mul_right (iInf_setLAverage_le_sharpMaximalFunctionR μ 1 g hx) 2)
  rw [ENNReal.mul_iInf_of_ne two_ne_zero ENNReal.ofNat_ne_top]
  refine le_iInf fun c ↦ ?_; simp only [inv_one, ENNReal.rpow_one]
  by_cases hint : IntegrableOn g (ball y R) μ
  · exact setLAverage_enorm_sub_setAverage_le hint c
  · rw [setLAverage_enorm_sub_const_eq_top hg.restrict hBtop hint c, ENNReal.mul_top two_ne_zero]
    exact le_top

end SharpMaximalR

/-! ### 3. Cube $r$-Sharp Maximal Function on `EuclideanSpace ℝ (Fin d)` -/

section CubeSharpMaximalR

variable {d : ℕ} {F : Type*} [SeminormedAddCommGroup F]

private lemma isOpen_openEuclidCube (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    IsOpen (openEuclidCube x r) := by
  rw [show openEuclidCube x r = ⋂ i : Fin d, {y | |y i - x i| < r} by
    ext y; simp [mem_openEuclidCube_iff]]
  exact isOpen_iInter_of_finite fun _ ↦ isOpen_lt (by fun_prop) continuous_const

/-- The **cube $r$-sharp maximal function** on `EuclideanSpace ℝ (Fin d)` over open axis-aligned
cubes `openEuclidCube y R`. -/
noncomputable def sharpCubeMaximalFunctionR (μ : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ⨆ (y : EuclideanSpace ℝ (Fin d)) (R : ℝ) (_ : x ∈ openEuclidCube y R),
    ⨅ c : F, (⨍⁻ z in openEuclidCube y R, ‖f z - c‖ₑ ^ r ∂μ) ^ r⁻¹

/-- Definitional unfolding of `TauCeti.sharpCubeMaximalFunctionR`. -/
theorem sharpCubeMaximalFunctionR_def (μ : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    sharpCubeMaximalFunctionR μ r f x =
      ⨆ (y : EuclideanSpace ℝ (Fin d)) (R : ℝ) (_ : x ∈ openEuclidCube y R),
        ⨅ c : F, (⨍⁻ z in openEuclidCube y R, ‖f z - c‖ₑ ^ r ∂μ) ^ r⁻¹ := rfl

/-- Lower semicontinuity of `sharpCubeMaximalFunctionR μ r f`. -/
theorem lowerSemicontinuous_sharpCubeMaximalFunctionR (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) (f : EuclideanSpace ℝ (Fin d) → F) :
    LowerSemicontinuous (sharpCubeMaximalFunctionR μ r f) := fun x t ht ↦ by
  simp only [sharpCubeMaximalFunctionR_def, lt_iSup_iff, exists_prop] at ht
  obtain ⟨y, R, hx, hlt⟩ := ht
  filter_upwards [(isOpen_openEuclidCube y R).mem_nhds hx] with z hz
  exact hlt.trans_le (le_iSup₂_of_le y R (le_iSup (fun _ : z ∈ openEuclidCube y R ↦ _) hz))

/-- Borel measurability of `sharpCubeMaximalFunctionR μ r f`. -/
@[fun_prop]
theorem measurable_sharpCubeMaximalFunctionR (μ : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → F) : Measurable (sharpCubeMaximalFunctionR μ r f) :=
  (lowerSemicontinuous_sharpCubeMaximalFunctionR μ r f).measurable

/-- Pointwise ball-to-cube comparison for $\mathscr{M}_r^\sharp$ (`0 < r`) on
`EuclideanSpace ℝ (Fin d)` with additive Haar measure `μ`. -/
theorem sharpMaximalFunctionR_le_mul_cubeSharpMaximal (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [μ.IsAddHaarMeasure] {r : ℝ} (hr : 0 < r) (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    sharpMaximalFunctionR μ r f x ≤
      ENNReal.ofReal ((Real.sqrt d + 1) ^ d) ^ r⁻¹ * sharpCubeMaximalFunctionR μ r f x := by
  set C : ℝ≥0∞ := ENNReal.ofReal ((Real.sqrt d + 1) ^ d)
  have hCr_pos : C ^ r⁻¹ ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top).ne'
  have hCr_top : C ^ r⁻¹ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hr.le) ENNReal.ofReal_ne_top
  refine sharpMaximalFunctionR_le fun y R hx ↦ ?_
  have hR : 0 < R := pos_of_mem_ball hx
  have hsub := ball_subset_openEuclidCube y R
  have hQsub := openEuclidCube_subset_ball y hR
  have hc_pos : 0 < Real.sqrt d + 1 := by positivity
  have hrat : μ (openEuclidCube y R) / μ (ball y R) ≤ C :=
    (ENNReal.div_le_div_right (measure_mono hQsub) _).trans_eq <| by
      have hvolR : μ (ball y R) = ENNReal.ofReal (R ^ d) * μ (ball 0 1) := by
        simpa only [finrank_euclideanSpace_fin] using μ.addHaar_ball_of_pos y hR
      rw [μ.addHaar_ball_of_pos y (mul_pos hc_pos hR), finrank_euclideanSpace_fin, mul_pow,
        ENNReal.ofReal_mul (pow_nonneg hc_pos.le _), mul_assoc, ← hvolR,
        ENNReal.mul_div_cancel_right (measure_ball_pos μ y hR).ne' measure_ball_lt_top.ne]
  refine le_trans ?_ (mul_le_mul_right
    (le_iSup₂_of_le y R (le_iSup (fun _ : x ∈ openEuclidCube y R ↦ _) (hsub hx))) _)
  rw [ENNReal.mul_iInf_of_ne hCr_pos hCr_top]
  refine le_iInf fun c ↦ iInf_le_of_le c ?_
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hr.le)]
  exact ENNReal.rpow_le_rpow ((setLAverage_le_div_mul_setLAverage_of_subset hsub
    (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hQsub))).trans
    (mul_le_mul_left hrat _)) (inv_nonneg.mpr hr.le)

/-- Pointwise cube-to-ball comparison for $\mathscr{M}_r^\sharp$ (`0 < r`) on
`EuclideanSpace ℝ (Fin d)` with additive Haar measure `μ`. -/
theorem sharpCubeMaximalFunctionR_le_mul_sharpMaximal (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [μ.IsAddHaarMeasure] {r : ℝ} (hr : 0 < r) (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    sharpCubeMaximalFunctionR μ r f x ≤
      ENNReal.ofReal ((Real.sqrt d + 1) ^ d) ^ r⁻¹ * sharpMaximalFunctionR μ r f x := by
  set C : ℝ≥0∞ := ENNReal.ofReal ((Real.sqrt d + 1) ^ d)
  have hCr_pos : C ^ r⁻¹ ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top).ne'
  have hCr_top : C ^ r⁻¹ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hr.le) ENNReal.ofReal_ne_top
  rw [sharpCubeMaximalFunctionR_def]; refine iSup₂_le fun y R ↦ iSup_le fun hx ↦ ?_
  rcases le_or_gt R 0 with hR_le | hR
  · rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · have hxB : x ∈ ball y 1 := by
        rw [mem_ball, dist_eq_norm, Subsingleton.elim (x - y) 0, norm_zero]; exact one_pos
      rw [show C = 1 by simp [C], ENNReal.one_rpow, one_mul,
        show openEuclidCube y R = ball y 1 by
          ext z; simp [mem_openEuclidCube_iff, mem_ball, Subsingleton.elim z y]]
      exact iInf_setLAverage_le_sharpMaximalFunctionR μ r f hxB
    · exact absurd ((mem_openEuclidCube_iff.mp hx) ⟨0, hd_pos⟩)
        (not_lt.mpr (hR_le.trans (abs_nonneg _)))
  · have hc_pos : 0 < Real.sqrt d + 1 := by positivity
    have hsub := openEuclidCube_subset_ball y hR
    have hrat : μ (ball y ((Real.sqrt d + 1) * R)) / μ (openEuclidCube y R) ≤ C :=
      (ENNReal.div_le_div_left (measure_mono (ball_subset_openEuclidCube y R)) _).trans_eq <| by
        have hvolR : μ (ball y R) = ENNReal.ofReal (R ^ d) * μ (ball 0 1) := by
          simpa only [finrank_euclideanSpace_fin] using μ.addHaar_ball_of_pos y hR
        rw [μ.addHaar_ball_of_pos y (mul_pos hc_pos hR), finrank_euclideanSpace_fin, mul_pow,
          ENNReal.ofReal_mul (pow_nonneg hc_pos.le _), mul_assoc, ← hvolR,
          ENNReal.mul_div_cancel_right (measure_ball_pos μ y hR).ne' measure_ball_lt_top.ne]
    refine le_trans ?_ (mul_le_mul_right (iInf_setLAverage_le_sharpMaximalFunctionR μ r f (hsub hx))
      _)
    rw [ENNReal.mul_iInf_of_ne hCr_pos hCr_top]
    refine le_iInf fun c ↦ iInf_le_of_le c ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hr.le)]
    exact ENNReal.rpow_le_rpow ((setLAverage_le_div_mul_setLAverage_of_subset hsub
      measure_ball_lt_top.ne).trans (mul_le_mul_left hrat _)) (inv_nonneg.mpr hr.le)

end CubeSharpMaximalR

/-! ### 4. Non-Vacuity and Dimension-Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness on `ℝ`: for `0 < r`, the indicator function
`(Set.Icc (0 : ℝ) 1).indicator 1` has strictly positive `sharpMaximalFunctionR volume r` at `0`. -/
theorem exists_sharpMaximalFunctionR_pos_real {r : ℝ} (hr : 0 < r) :
    ∃ (f : ℝ → ℝ) (x : ℝ), 0 < sharpMaximalFunctionR volume r f x := by
  let f : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator 1
  refine ⟨f, 0, ?_⟩
  have hmem : (0 : ℝ) ∈ ball (0 : ℝ) 1 := mem_ball_self one_pos
  refine lt_of_lt_of_le ?_ (iInf_setLAverage_le_sharpMaximalFunctionR volume r f hmem)
  have hvol : (volume : Measure ℝ) (ball (0 : ℝ) 1) = 2 := by rw [Real.volume_ball]; norm_num
  have hpos_inf : ∀ c : ℝ,
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ r) * 2⁻¹ ≤ ⨍⁻ z in ball (0 : ℝ) 1, ‖f z - c‖ₑ ^ r ∂volume := by
    intro c
    have hcase : (1 / 2 : ℝ) ≤ |1 - c| ∨ (1 / 2 : ℝ) ≤ |0 - c| := by
      rcases le_or_gt c (1 / 2 : ℝ) with hc | hc
      · exact Or.inl (by rw [abs_of_nonneg (by linarith)]; linarith)
      · exact Or.inr (by rw [abs_of_neg (by linarith)]; linarith)
    rcases hcase with hc1 | hc0
    · have hsub : Ioo (0 : ℝ) 1 ⊆ ball (0 : ℝ) 1 := fun z hz ↦ by
        rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hset : ENNReal.ofReal ((2 : ℝ)⁻¹ ^ r) ≤
          ∫⁻ z in Ioo (0 : ℝ) 1, ‖f z - c‖ₑ ^ r ∂volume := by
        have hvol01 : (volume : Measure ℝ) (Ioo (0 : ℝ) 1) = 1 := by
          rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
        rw [← mul_one (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ r)), ← hvol01, ← setLIntegral_const (Ioo 0 1)]
        refine setLIntegral_mono' measurableSet_Ioo fun z hz ↦ ?_
        have hfz : f z = 1 :=
          Set.indicator_of_mem (show z ∈ Icc (0 : ℝ) 1 from ⟨hz.1.le, hz.2.le⟩) 1
        rw [hfz, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by norm_num) (by linarith) hr.le)
      rw [setLAverage_eq, hvol, ENNReal.div_eq_inv_mul, mul_comm _ (2 : ℝ≥0∞)⁻¹]
      exact mul_le_mul_right (hset.trans (lintegral_mono_set hsub)) _
    · have hsub : Ioo (-1 : ℝ) 0 ⊆ ball (0 : ℝ) 1 := fun z hz ↦ by
        rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hset : ENNReal.ofReal ((2 : ℝ)⁻¹ ^ r) ≤
          ∫⁻ z in Ioo (-1 : ℝ) 0, ‖f z - c‖ₑ ^ r ∂volume := by
        have hvolm10 : (volume : Measure ℝ) (Ioo (-1 : ℝ) 0) = 1 := by
          rw [Real.volume_Ioo, zero_sub, neg_neg, ENNReal.ofReal_one]
        rw [← mul_one (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ r)), ← hvolm10,
          ← setLIntegral_const (Ioo (-1) 0)]
        refine setLIntegral_mono' measurableSet_Ioo fun z hz ↦ ?_
        have hfz : f z = 0 :=
          Set.indicator_of_notMem (fun (h : z ∈ Icc (0 : ℝ) 1) ↦ not_lt.mpr h.1 hz.2) 1
        rw [hfz, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by norm_num) (by linarith) hr.le)
      rw [setLAverage_eq, hvol, ENNReal.div_eq_inv_mul, mul_comm _ (2 : ℝ≥0∞)⁻¹]
      exact mul_le_mul_right (hset.trans (lintegral_mono_set hsub)) _
  have hlb_pos : 0 < (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ r) * 2⁻¹) ^ r⁻¹ :=
    ENNReal.rpow_pos_of_nonneg
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' (by norm_num))
      (inv_nonneg.mpr hr.le)
  exact hlb_pos.trans_le (le_iInf fun c ↦ ENNReal.rpow_le_rpow (hpos_inf c) (inv_nonneg.mpr hr.le))

/-- Dimension-sharpness witness: in dimension `d = 0`, every ball is the entire singleton space,
so `sharpMaximalFunctionR μ r f = 0` for ALL `f` (`0 < r`). -/
theorem sharpMaximalFunctionR_eq_zero_of_fin_zero {F : Type*} [SeminormedAddCommGroup F]
    (μ : Measure (EuclideanSpace ℝ (Fin 0))) {r : ℝ} (hr : 0 < r)
    (f : EuclideanSpace ℝ (Fin 0) → F) :
    sharpMaximalFunctionR μ r f = 0 := by
  funext x; refine le_antisymm (sharpMaximalFunctionR_le fun _ _ _ ↦ (iInf_le _ (f 0)).trans_eq ?_)
    zero_le
  have heq : ∀ z : EuclideanSpace ℝ (Fin 0), ‖f z - f 0‖ₑ ^ r = 0 := fun z ↦ by
    rw [Subsingleton.elim z 0, sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos hr]
  simp [heq, ENNReal.zero_rpow_of_pos (inv_pos.mpr hr)]

end Witnesses

end TauCeti

end
