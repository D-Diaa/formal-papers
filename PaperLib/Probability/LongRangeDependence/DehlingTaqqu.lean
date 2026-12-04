module

public import PaperLib.Probability.LongRangeDependence.DyadicQuantile
public import PaperLib.Probability.LongRangeDependence.StationaryGaussian

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.Hermite.Parseval

/-!
# Dehling–Taqqu Control Function, Increment Bounds, and Uniform Empirical Reduction

Canonical Layer 3 module in `ProbabilityTheory` on `CadlagEReal` ($D([-\infty, \infty])$)
developing:

1. **Subordinated CDF, Hermite companion, and Dehling–Taqqu control function**:
   `subordinatedCDF`, `subordinatedCDFCadlag`, `hermiteCompanionFun`, `hermiteCompanion`,
   `dehlingTaqquControlFun`, and `dehlingTaqquControl`, with monotonicity, endpoint values,
   left-limit formulas, and right- and left-limit increment domination.
2. **Subordinated empirical process and empirical Hermite remainder**:
   `subordinatedEmpiricalProcess`, `empiricalHermiteRemainderShift`, and
   `empiricalHermiteRemainder`, together with `CadlagEReal` finite-sum and left-limit APIs.
3. **Dehling–Taqqu increment bounds, uniform weak reduction, and rank-1 FCLT**:
   `integral_weighted_sum_sq_le_toeplitz`,
   `exists_integral_empiricalHermiteRemainderShift_sub_sq_le`,
   `exists_integral_empiricalHermiteRemainder_sub_sq_le`,
   `exists_integral_dyadicCellLeftIncrement_empiricalHermiteRemainderShift_sq_le`,
   `tendstoInMeasure_norm_empiricalHermiteRemainder_zero`, and
   `tendsto_subordinatedEmpiricalProcess_rank_one`.
-/

@[expose] public section

open Filter Finset MeasureTheory Polynomial Set Topology
open scoped Asymptotics ENNReal NNReal Real

namespace ProbabilityTheory

/-! ### 1. Subordinated CDF, Hermite Companion, and Dehling–Taqqu Control Function -/

section SubordinatedFunctions

private lemma memLp_two_hermite_gaussian (m : ℕ) :
    MemLp (fun z : ℝ ↦ aeval z (hermite m)) 2 (gaussianReal 0 1) := by
  simpa only [TauCeti.eval_hermiteℝ] using
    TauCeti.memLp_two_eval_gaussianReal 0 1 (TauCeti.hermiteℝ m)

private lemma integrable_hermite_gaussian (m : ℕ) :
    Integrable (fun z : ℝ ↦ aeval z (hermite m)) (gaussianReal 0 1) :=
  (memLp_two_hermite_gaussian m).integrable one_le_two

private lemma measurableSet_sublevel_le {G : ℝ → ℝ} (hG : Measurable G) (x : EReal) :
    MeasurableSet {z : ℝ | (G z : EReal) ≤ x} := by
  cases x with
  | bot | top => simp
  | coe r => simpa only [EReal.coe_le_coe_iff] using measurableSet_le hG measurable_const

private lemma measurableSet_sublevel_lt {G : ℝ → ℝ} (hG : Measurable G) (x : EReal) :
    MeasurableSet {z : ℝ | (G z : EReal) < x} := by
  cases x with
  | bot | top => simp
  | coe r => simpa only [EReal.coe_lt_coe_iff] using measurableSet_lt hG measurable_const

private lemma integrable_ite_mul {P : ℝ → Prop} [DecidablePred P] (hP : MeasurableSet {z | P z})
    {φ : ℝ → ℝ} (hφ : Integrable φ (gaussianReal 0 1)) :
    Integrable (fun z : ℝ ↦ (if P z then (1 : ℝ) else 0) * φ z) (gaussianReal 0 1) :=
  hφ.abs.mono' ((Measurable.ite hP measurable_const measurable_const).aestronglyMeasurable.mul
      hφ.aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs, abs_mul]; split_ifs <;> simp)

private lemma tendsto_sublevel_integral_nhds {G : ℝ → ℝ} (hG : Measurable G)
    {φ : ℝ → ℝ} (hφ : Integrable φ (gaussianReal 0 1)) (x : EReal) :
    Tendsto (fun y : EReal ↦ ∫ z, (if (G z : EReal) ≤ y then (1 : ℝ) else 0) * φ z
        ∂gaussianReal 0 1) (𝓝[>] x)
      (𝓝 (∫ z, (if (G z : EReal) ≤ x then (1 : ℝ) else 0) * φ z ∂gaussianReal 0 1)) ∧
    Tendsto (fun y : EReal ↦ ∫ z, (if (G z : EReal) ≤ y then (1 : ℝ) else 0) * φ z
        ∂gaussianReal 0 1) (𝓝[<] x)
      (𝓝 (∫ z, (if (G z : EReal) < x then (1 : ℝ) else 0) * φ z ∂gaussianReal 0 1)) := by
  have hm := fun y ↦ (integrable_ite_mul (measurableSet_sublevel_le hG y) hφ).aestronglyMeasurable
  have hb : ∀ y : EReal, ∀ᵐ z ∂gaussianReal 0 1,
      ‖(if (G z : EReal) ≤ y then (1 : ℝ) else 0) * φ z‖ ≤ |φ z| := fun _ ↦
    Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs, abs_mul]; split_ifs <;> simp
  refine ⟨tendsto_integral_filter_of_dominated_convergence (fun z ↦ |φ z|)
      (Eventually.of_forall hm) (Eventually.of_forall hb) hφ.abs (Eventually.of_forall fun z ↦ ?_),
    tendsto_integral_filter_of_dominated_convergence (fun z ↦ |φ z|)
      (Eventually.of_forall hm) (Eventually.of_forall hb) hφ.abs (Eventually.of_forall fun z ↦ ?_)⟩
  · by_cases hz : (G z : EReal) ≤ x
    · exact tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with y hy
        simp [hz, hz.trans (le_of_lt (mem_Ioi.mp hy))])
    · exact tendsto_const_nhds.congr' (by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (not_le.mp hz))] with y hy
        simp [hz, not_le_of_gt (mem_Iio.mp hy)])
  · by_cases hz : (G z : EReal) < x
    · exact tendsto_const_nhds.congr' (by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hz)] with y hy
        simp [hz, le_of_lt (mem_Ioi.mp hy)])
    · exact tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with y hy
        simp [hz, not_le_of_gt (lt_of_lt_of_le (mem_Iio.mp hy) (not_lt.mp hz))])

private lemma isCadlagEReal_sublevel_integral {G : ℝ → ℝ} (hG : Measurable G)
    {φ : ℝ → ℝ} (hφ : Integrable φ (gaussianReal 0 1)) :
    IsCadlagEReal (fun x : EReal ↦
      ∫ z, (if (G z : EReal) ≤ x then (1 : ℝ) else 0) * φ z ∂gaussianReal 0 1) :=
  ⟨fun x _ ↦ (tendsto_sublevel_integral_nhds hG hφ x).1,
    fun x _ ↦ ⟨_, (tendsto_sublevel_integral_nhds hG hφ x).2⟩⟩

/-- Extended-real cumulative distribution function $F_G(x) = \gamma(\{z \mid G(z) \le x\})$. -/
noncomputable def subordinatedCDF (G : ℝ → ℝ) (x : EReal) : ℝ :=
  (gaussianReal 0 1).real {z : ℝ | (G z : EReal) ≤ x}

/-- Definitional expansion of `ProbabilityTheory.subordinatedCDF`. -/
theorem subordinatedCDF_def (G : ℝ → ℝ) :
    subordinatedCDF G = fun x : EReal ↦ (gaussianReal 0 1).real {z : ℝ | (G z : EReal) ≤ x} := rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.subordinatedCDF`. -/
@[simp, grind =] theorem subordinatedCDF_apply (G : ℝ → ℝ) (x : EReal) :
    subordinatedCDF G x = (gaussianReal 0 1).real {z : ℝ | (G z : EReal) ≤ x} := rfl

@[grind =] theorem subordinatedCDF_bot (G : ℝ → ℝ) : subordinatedCDF G ⊥ = 0 := by
  simp [subordinatedCDF_apply]

@[grind =] theorem subordinatedCDF_top (G : ℝ → ℝ) : subordinatedCDF G ⊤ = 1 := by
  simp [subordinatedCDF_apply]

@[grind =] theorem subordinatedCDF_coe (G : ℝ → ℝ) (r : ℝ) :
    subordinatedCDF G (r : EReal) = (gaussianReal 0 1).real {z : ℝ | G z ≤ r} := by
  simp only [subordinatedCDF_apply, EReal.coe_le_coe_iff]

/-- `ProbabilityTheory.subordinatedCDF` is monotone nondecreasing on `EReal`. -/
theorem subordinatedCDF_mono (G : ℝ → ℝ) : Monotone (subordinatedCDF G) := fun _ _ hxy ↦
  measureReal_mono fun _ hz ↦ hz.trans hxy

/-- `ProbabilityTheory.subordinatedCDF` is nonnegative everywhere. -/
theorem subordinatedCDF_nonneg (G : ℝ → ℝ) (x : EReal) : 0 ≤ subordinatedCDF G x :=
  measureReal_nonneg

/-- `ProbabilityTheory.subordinatedCDF` is bounded above by `1`. -/
theorem subordinatedCDF_le_one (G : ℝ → ℝ) (x : EReal) : subordinatedCDF G x ≤ 1 :=
  (subordinatedCDF_mono G le_top).trans_eq (subordinatedCDF_top G)

private lemma subordinatedCDF_eq_integral {G : ℝ → ℝ} (hG : Measurable G) (x : EReal) :
    subordinatedCDF G x =
      ∫ z, (if (G z : EReal) ≤ x then (1 : ℝ) else 0) * (1 : ℝ) ∂gaussianReal 0 1 := by
  rw [subordinatedCDF_apply, ← integral_indicator_one (measurableSet_sublevel_le hG x)]
  congr 1; ext z; by_cases hz : (G z : EReal) ≤ x <;> simp [Set.indicator, hz]

/-- For every measurable `G : ℝ → ℝ`, `subordinatedCDF G` is càdlàg on `EReal`. -/
theorem isCadlagEReal_subordinatedCDF {G : ℝ → ℝ} (hG : Measurable G) :
    IsCadlagEReal (subordinatedCDF G) := by
  rw [show subordinatedCDF G = fun x : EReal ↦
      ∫ z, (if (G z : EReal) ≤ x then (1 : ℝ) else 0) * (1 : ℝ) ∂gaussianReal 0 1 from
    funext (subordinatedCDF_eq_integral hG)]
  exact isCadlagEReal_sublevel_integral hG (integrable_const (1 : ℝ))

/-- The subordinated CDF `subordinatedCDF G` bundled as an element of `CadlagEReal`. -/
noncomputable def subordinatedCDFCadlag (G : ℝ → ℝ) (hG : Measurable G) : CadlagEReal :=
  ⟨subordinatedCDF G, isCadlagEReal_subordinatedCDF hG⟩

/-- Definitional expansion of `ProbabilityTheory.subordinatedCDFCadlag`. -/
theorem subordinatedCDFCadlag_def (G : ℝ → ℝ) (hG : Measurable G) :
    subordinatedCDFCadlag G hG = ⟨subordinatedCDF G, isCadlagEReal_subordinatedCDF hG⟩ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.subordinatedCDFCadlag`. -/
@[simp, grind =] theorem subordinatedCDFCadlag_apply (G : ℝ → ℝ) (hG : Measurable G) (x : EReal) :
    subordinatedCDFCadlag G hG x = subordinatedCDF G x := rfl

/-- Monotonicity of `ProbabilityTheory.subordinatedCDFCadlag`. -/
theorem subordinatedCDFCadlag_mono (G : ℝ → ℝ) (hG : Measurable G) :
    Monotone (subordinatedCDFCadlag G hG) := subordinatedCDF_mono G

/-- Left limit of `ProbabilityTheory.subordinatedCDFCadlag` at any `x ≠ ⊥`. -/
theorem subordinatedCDFCadlag_leftLim {G : ℝ → ℝ} (hG : Measurable G) {x : EReal} (hx : x ≠ ⊥) :
    (subordinatedCDFCadlag G hG).leftLim x =
      (gaussianReal 0 1).real {z : ℝ | (G z : EReal) < x} := by
  refine (subordinatedCDFCadlag G hG).leftLim_eq_of_tendsto hx ?_
  have h1 := (tendsto_sublevel_integral_nhds hG (integrable_const (1 : ℝ)) x).2
  rw [show ∫ z, (if (G z : EReal) < x then (1 : ℝ) else 0) * (1 : ℝ) ∂gaussianReal 0 1 =
      (gaussianReal 0 1).real {z : ℝ | (G z : EReal) < x} by
    rw [← integral_indicator_one (measurableSet_sublevel_lt hG x)]
    congr 1; ext z; by_cases hz : (G z : EReal) < x <;> simp [Set.indicator, hz]] at h1
  exact h1.congr fun y ↦ (subordinatedCDF_eq_integral hG y).symm

/-- The `m`-th Hermite companion function
$J_m(x) = \int \mathbf{1}_{\{G(z) \le x\}} H_m(z)\,d\gamma$ on `EReal`. -/
noncomputable def hermiteCompanionFun (G : ℝ → ℝ) (m : ℕ) (x : EReal) : ℝ :=
  ∫ z : ℝ, (if (G z : EReal) ≤ x then (1 : ℝ) else 0) * aeval z (hermite m) ∂gaussianReal 0 1

/-- Definitional expansion of `ProbabilityTheory.hermiteCompanionFun`. -/
theorem hermiteCompanionFun_def (G : ℝ → ℝ) (m : ℕ) :
    hermiteCompanionFun G m = fun x : EReal ↦
      ∫ z : ℝ, (if (G z : EReal) ≤ x then (1 : ℝ) else 0) *
        aeval z (hermite m) ∂gaussianReal 0 1 := rfl

/-- Pointwise evaluation of `ProbabilityTheory.hermiteCompanionFun`. -/
@[simp, grind =] theorem hermiteCompanionFun_apply (G : ℝ → ℝ) (m : ℕ) (x : EReal) :
    hermiteCompanionFun G m x =
      ∫ z : ℝ, (if (G z : EReal) ≤ x then (1 : ℝ) else 0) *
        aeval z (hermite m) ∂gaussianReal 0 1 := rfl

@[grind =] theorem hermiteCompanionFun_bot (G : ℝ → ℝ) (m : ℕ) :
    hermiteCompanionFun G m ⊥ = 0 := by simp [hermiteCompanionFun_apply]

/-- For every `m ≥ 1`, `hermiteCompanionFun G m ⊤ = 0`. -/
theorem hermiteCompanionFun_top (G : ℝ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    hermiteCompanionFun G m ⊤ = 0 := by
  simp only [hermiteCompanionFun_apply, le_top, ↓reduceIte, one_mul]
  have h := hermiteCoeff_const (1 : ℝ) m
  simp only [hermiteCoeff_apply, one_mul, ite_eq_right (show m ≠ 0 by omega)] at h; exact h

/-- At finite thresholds `r : ℝ`, `hermiteCompanionFun G m (r : EReal)` equals
`hermiteCoeff (fun z ↦ if G z ≤ r then 1 else 0) m`. -/
theorem hermiteCompanionFun_coe (G : ℝ → ℝ) (m : ℕ) (r : ℝ) :
    hermiteCompanionFun G m (r : EReal) = hermiteCoeff (fun z ↦ if G z ≤ r then 1 else 0) m := by
  simp only [hermiteCompanionFun_apply, hermiteCoeff_apply, EReal.coe_le_coe_iff]

/-- If `G` has indicator Hermite rank `m`, then `hermiteCompanionFun G q` vanishes identically on
`EReal` for every `1 ≤ q < m`. -/
theorem hermiteCompanionFun_eq_zero_of_lt_rank {G : ℝ → ℝ} {m q : ℕ}
    (hGr : HasIndicatorHermiteRank G m) (hq1 : 1 ≤ q) (hqm : q < m) (x : EReal) :
    hermiteCompanionFun G q x = 0 := by
  cases x with
  | bot => exact hermiteCompanionFun_bot G q
  | top => exact hermiteCompanionFun_top G hq1
  | coe r =>
    rw [hermiteCompanionFun_coe]; convert hGr.hermiteCoeff_eq_zero hq1 hqm r using 2
    ext z; by_cases hz : G z ≤ r <;> simp [Set.indicator, hz]

/-- For every measurable `G` and `m : ℕ`, `hermiteCompanionFun G m` is càdlàg on `EReal`. -/
theorem isCadlagEReal_hermiteCompanionFun {G : ℝ → ℝ} (hG : Measurable G) (m : ℕ) :
    IsCadlagEReal (hermiteCompanionFun G m) :=
  isCadlagEReal_sublevel_integral hG (integrable_hermite_gaussian m)

/-- The `m`-th Hermite companion function bundled as an element of `CadlagEReal`. -/
noncomputable def hermiteCompanion (G : ℝ → ℝ) (hG : Measurable G) (m : ℕ) : CadlagEReal :=
  ⟨hermiteCompanionFun G m, isCadlagEReal_hermiteCompanionFun hG m⟩

/-- Definitional expansion of `ProbabilityTheory.hermiteCompanion`. -/
theorem hermiteCompanion_def (G : ℝ → ℝ) (hG : Measurable G) (m : ℕ) :
    hermiteCompanion G hG m = ⟨hermiteCompanionFun G m, isCadlagEReal_hermiteCompanionFun hG m⟩ :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.hermiteCompanion`. -/
@[simp, grind =]
theorem hermiteCompanion_apply (G : ℝ → ℝ) (hG : Measurable G) (m : ℕ) (x : EReal) :
    hermiteCompanion G hG m x = hermiteCompanionFun G m x := rfl

/-- Left limit of `ProbabilityTheory.hermiteCompanion` at any `x ≠ ⊥`. -/
theorem hermiteCompanion_leftLim {G : ℝ → ℝ} (hG : Measurable G) (m : ℕ) {x : EReal}
    (hx : x ≠ ⊥) :
    (hermiteCompanion G hG m).leftLim x =
      ∫ z : ℝ, (if (G z : EReal) < x then (1 : ℝ) else 0) *
        aeval z (hermite m) ∂gaussianReal 0 1 :=
  (hermiteCompanion G hG m).leftLim_eq_of_tendsto hx
    (tendsto_sublevel_integral_nhds hG (integrable_hermite_gaussian m) x).2

/-- The Dehling–Taqqu monotone control function
$\Lambda_{G, m}(x) = F_G(x) + \int \mathbf{1}_{\{G(z) \le x\}} (|H_m(z)| / m!)\,d\gamma$. -/
noncomputable def dehlingTaqquControlFun (G : ℝ → ℝ) (m : ℕ) (x : EReal) : ℝ :=
  subordinatedCDF G x + ∫ z : ℝ, (if (G z : EReal) ≤ x then
    |aeval z (hermite m)| / (m.factorial : ℝ) else 0) ∂gaussianReal 0 1

/-- Definitional expansion of `ProbabilityTheory.dehlingTaqquControlFun`. -/
theorem dehlingTaqquControlFun_def (G : ℝ → ℝ) (m : ℕ) :
    dehlingTaqquControlFun G m = fun x : EReal ↦ subordinatedCDF G x +
      ∫ z : ℝ, (if (G z : EReal) ≤ x then
        |aeval z (hermite m)| / (m.factorial : ℝ) else 0) ∂gaussianReal 0 1 := rfl

/-- Pointwise evaluation of `ProbabilityTheory.dehlingTaqquControlFun`. -/
@[simp, grind =]
theorem dehlingTaqquControlFun_apply (G : ℝ → ℝ) (m : ℕ) (x : EReal) :
    dehlingTaqquControlFun G m x = subordinatedCDF G x +
      ∫ z : ℝ, (if (G z : EReal) ≤ x then
        |aeval z (hermite m)| / (m.factorial : ℝ) else 0) ∂gaussianReal 0 1 := rfl

private lemma dehlingTaqquControlFun_second_eq (G : ℝ → ℝ) (m : ℕ) (x : EReal) :
    ∫ z : ℝ, (if (G z : EReal) ≤ x then
        |aeval z (hermite m)| / (m.factorial : ℝ) else 0) ∂gaussianReal 0 1 =
      ∫ z : ℝ, (if (G z : EReal) ≤ x then (1 : ℝ) else 0) *
        (|aeval z (hermite m)| / (m.factorial : ℝ)) ∂gaussianReal 0 1 := by
  congr 1; ext z; split_ifs <;> simp

/-- For every measurable `G` and `m : ℕ`, `dehlingTaqquControlFun G m` is càdlàg on `EReal`. -/
theorem isCadlagEReal_dehlingTaqquControlFun {G : ℝ → ℝ} (hG : Measurable G) (m : ℕ) :
    IsCadlagEReal (dehlingTaqquControlFun G m) := by
  rw [show dehlingTaqquControlFun G m = subordinatedCDF G + fun x : EReal ↦
      ∫ z : ℝ, (if (G z : EReal) ≤ x then (1 : ℝ) else 0) *
        (|aeval z (hermite m)| / (m.factorial : ℝ)) ∂gaussianReal 0 1 by
    ext x; rw [dehlingTaqquControlFun_apply, Pi.add_apply, dehlingTaqquControlFun_second_eq]]
  exact (isCadlagEReal_subordinatedCDF hG).add
    (isCadlagEReal_sublevel_integral hG ((integrable_hermite_gaussian m).abs.div_const _))

/-- The Dehling–Taqqu monotone control function bundled as an element of `CadlagEReal`. -/
noncomputable def dehlingTaqquControl (G : ℝ → ℝ) (hG : Measurable G) (m : ℕ) : CadlagEReal :=
  ⟨dehlingTaqquControlFun G m, isCadlagEReal_dehlingTaqquControlFun hG m⟩

/-- Definitional expansion of `ProbabilityTheory.dehlingTaqquControl`. -/
theorem dehlingTaqquControl_def (G : ℝ → ℝ) (hG : Measurable G) (m : ℕ) :
    dehlingTaqquControl G hG m =
      ⟨dehlingTaqquControlFun G m, isCadlagEReal_dehlingTaqquControlFun hG m⟩ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.dehlingTaqquControl`. -/
@[simp, grind =]
theorem dehlingTaqquControl_apply (G : ℝ → ℝ) (hG : Measurable G) (m : ℕ) (x : EReal) :
    dehlingTaqquControl G hG m x = dehlingTaqquControlFun G m x := rfl

private lemma dehlingTaqquControl_second_mono {G : ℝ → ℝ} (hG : Measurable G) (m : ℕ)
    {x y : EReal} (hxy : x ≤ y) :
    ∫ z : ℝ, (if (G z : EReal) ≤ x then (1 : ℝ) else 0) *
        (|aeval z (hermite m)| / (m.factorial : ℝ)) ∂gaussianReal 0 1 ≤
      ∫ z : ℝ, (if (G z : EReal) ≤ y then (1 : ℝ) else 0) *
        (|aeval z (hermite m)| / (m.factorial : ℝ)) ∂gaussianReal 0 1 := by
  have hint := fun t ↦ integrable_ite_mul (measurableSet_sublevel_le hG t)
    ((integrable_hermite_gaussian m).abs.div_const (m.factorial : ℝ))
  refine integral_mono (hint x) (hint y) fun z ↦ ?_
  by_cases hzx : (G z : EReal) ≤ x
  · simp [hzx, hzx.trans hxy]
  · simp only [hzx, ↓reduceIte, zero_mul]; split_ifs <;> positivity

/-- Monotonicity of `ProbabilityTheory.dehlingTaqquControl`. -/
theorem dehlingTaqquControl_mono (G : ℝ → ℝ) (hG : Measurable G) (m : ℕ) :
    Monotone (dehlingTaqquControl G hG m) := fun _ _ hxy ↦ by
  simp only [dehlingTaqquControl_apply, dehlingTaqquControlFun_apply,
    dehlingTaqquControlFun_second_eq]
  exact add_le_add (subordinatedCDF_mono G hxy) (dehlingTaqquControl_second_mono hG m hxy)

@[grind =]
theorem dehlingTaqquControl_bot (G : ℝ → ℝ) (hG : Measurable G) (m : ℕ) :
    dehlingTaqquControl G hG m ⊥ = 0 := by
  simp [dehlingTaqquControl_apply, dehlingTaqquControlFun_apply]

/-- Lower bound `1 ≤ dehlingTaqquControl G hG m ⊤`. -/
theorem one_le_dehlingTaqquControl_top (G : ℝ → ℝ) (hG : Measurable G) (m : ℕ) :
    1 ≤ dehlingTaqquControl G hG m ⊤ := by
  rw [dehlingTaqquControl_apply, dehlingTaqquControlFun_apply, subordinatedCDF_top]
  linarith [integral_nonneg (μ := gaussianReal 0 1) (f := fun z ↦
    if (G z : EReal) ≤ ⊤ then |aeval z (hermite m)| / (m.factorial : ℝ) else 0)
    fun z ↦ by dsimp only; split_ifs <;> positivity]

/-- Strict positivity `0 < dehlingTaqquControl G hG m ⊤`. -/
theorem dehlingTaqquControl_top_pos (G : ℝ → ℝ) (hG : Measurable G) (m : ℕ) :
    0 < dehlingTaqquControl G hG m ⊤ :=
  lt_of_lt_of_le zero_lt_one (one_le_dehlingTaqquControl_top G hG m)

/-- Increment domination of `subordinatedCDF` by `dehlingTaqquControl` for `x ≤ y`. -/
theorem subordinatedCDF_sub_le_dehlingTaqquControl_sub (G : ℝ → ℝ) (hG : Measurable G)
    (m : ℕ) {x y : EReal} (hxy : x ≤ y) :
    subordinatedCDF G y - subordinatedCDF G x ≤
      dehlingTaqquControl G hG m y - dehlingTaqquControl G hG m x := by
  simp only [dehlingTaqquControl_apply, dehlingTaqquControlFun_apply,
    dehlingTaqquControlFun_second_eq]
  linarith [dehlingTaqquControl_second_mono hG m hxy]

/-- Increment domination of `|J_m(y) - J_m(x)| / m!` by `Λ(y) - Λ(x)` for `x ≤ y`. -/
theorem abs_hermiteCompanion_sub_div_factorial_le_dehlingTaqquControl_sub (G : ℝ → ℝ)
    (hG : Measurable G) (m : ℕ) {x y : EReal} (hxy : x ≤ y) :
    |hermiteCompanion G hG m y - hermiteCompanion G hG m x| / (m.factorial : ℝ) ≤
      dehlingTaqquControl G hG m y - dehlingTaqquControl G hG m x := by
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr m.factorial_pos
  have hJ := fun t ↦ integrable_ite_mul (measurableSet_sublevel_le hG t)
    (integrable_hermite_gaussian m)
  have hA := fun t ↦ integrable_ite_mul (measurableSet_sublevel_le hG t)
    ((integrable_hermite_gaussian m).abs.div_const (m.factorial : ℝ))
  have hnorm : |hermiteCompanion G hG m y - hermiteCompanion G hG m x| / (m.factorial : ℝ) ≤
      (∫ z : ℝ, (if (G z : EReal) ≤ y then (1 : ℝ) else 0) *
        (|aeval z (hermite m)| / (m.factorial : ℝ)) ∂gaussianReal 0 1) -
      (∫ z : ℝ, (if (G z : EReal) ≤ x then (1 : ℝ) else 0) *
        (|aeval z (hermite m)| / (m.factorial : ℝ)) ∂gaussianReal 0 1) := by
    conv_lhs => rw [← abs_of_pos hfac, ← abs_div]
    rw [hermiteCompanion_apply, hermiteCompanion_apply, hermiteCompanionFun_apply,
      hermiteCompanionFun_apply, ← integral_sub (hJ y) (hJ x), ← integral_div,
      ← integral_sub (hA y) (hA x)]
    refine abs_integral_le_integral_abs.trans (integral_mono (((hJ y).sub (hJ x)).div_const _).abs
      ((hA y).sub (hA x)) fun z ↦ ?_)
    by_cases hzx : (G z : EReal) ≤ x
    · simp [hzx, hzx.trans hxy]
    · by_cases hzy : (G z : EReal) ≤ y <;>
        simp [hzx, hzy, abs_div, abs_of_pos hfac]
  simp only [dehlingTaqquControl_apply, dehlingTaqquControlFun_apply,
    dehlingTaqquControlFun_second_eq]
  linarith [sub_nonneg.mpr (subordinatedCDF_mono G hxy)]

private lemma nhdsLT_neBot_ereal' {x : EReal} (hx : x ≠ ⊥) : (𝓝[<] x).NeBot := by
  rw [Filter.neBot_iff]; intro hbot
  rcases (mem_nhdsLT_iff_exists_Ioo_subset' (bot_lt_iff_ne_bot.mpr hx)).mp
    (show (∅ : Set EReal) ∈ 𝓝[<] x by rw [hbot]; trivial) with ⟨a, hax, ha⟩
  obtain ⟨y, hay, hyx⟩ := exists_between (mem_Iio.mp hax); exact ha ⟨hay, hyx⟩

/-- Left-limit increment domination of `subordinatedCDFCadlag` by `dehlingTaqquControl`. -/
theorem subordinatedCDFCadlag_leftLim_sub_le_dehlingTaqquControl (G : ℝ → ℝ)
    (hG : Measurable G) (m : ℕ) {x y : EReal} (hxy : x < y) :
    (subordinatedCDFCadlag G hG).leftLim y - subordinatedCDF G x ≤
      (dehlingTaqquControl G hG m).leftLim y - dehlingTaqquControl G hG m x := by
  have hy := ne_bot_of_gt hxy; have : (𝓝[<] y).NeBot := nhdsLT_neBot_ereal' hy
  refine le_of_tendsto_of_tendsto
    (((subordinatedCDFCadlag G hG).tendsto_leftLim hy).sub tendsto_const_nhds)
    (((dehlingTaqquControl G hG m).tendsto_leftLim hy).sub tendsto_const_nhds) ?_
  filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hxy)] with t ht
  exact subordinatedCDF_sub_le_dehlingTaqquControl_sub G hG m (le_of_lt (mem_Ioi.mp ht))

/-- Left-limit increment domination of `|J_m(y-) - J_m(x)| / m!` by `Λ(y-) - Λ(x)`. -/
theorem abs_hermiteCompanion_leftLim_sub_div_factorial_le_dehlingTaqquControl (G : ℝ → ℝ)
    (hG : Measurable G) (m : ℕ) {x y : EReal} (hxy : x < y) :
    |(hermiteCompanion G hG m).leftLim y - hermiteCompanion G hG m x| / (m.factorial : ℝ) ≤
      (dehlingTaqquControl G hG m).leftLim y - dehlingTaqquControl G hG m x := by
  have hy := ne_bot_of_gt hxy; have : (𝓝[<] y).NeBot := nhdsLT_neBot_ereal' hy
  refine le_of_tendsto_of_tendsto
    (((((hermiteCompanion G hG m).tendsto_leftLim hy).sub tendsto_const_nhds).abs).div_const _)
    (((dehlingTaqquControl G hG m).tendsto_leftLim hy).sub tendsto_const_nhds) ?_
  filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hxy)] with t ht
  exact abs_hermiteCompanion_sub_div_factorial_le_dehlingTaqquControl_sub G hG m
    (le_of_lt (mem_Ioi.mp ht))

/-- Dyadic cell left-limit increment of `subordinatedCDFCadlag` is bounded by that of
`dehlingTaqquControl` for any control `Λ : CadlagEReal`. -/
theorem dyadicCellLeftIncrement_subordinatedCDF_le_control (Λ : CadlagEReal) (G : ℝ → ℝ)
    (hG : Measurable G) (m k i : ℕ) :
    dyadicCellLeftIncrement Λ (subordinatedCDFCadlag G hG) k i ≤
      dyadicCellLeftIncrement Λ (dehlingTaqquControl G hG m) k i := by
  by_cases hlt : dyadicQuantileEReal Λ k i < dyadicQuantileEReal Λ k (i + 1)
  · rw [dyadicCellLeftIncrement_of_lt _ _ hlt, dyadicCellLeftIncrement_of_lt _ _ hlt]
    exact subordinatedCDFCadlag_leftLim_sub_le_dehlingTaqquControl G hG m hlt
  · simp [dyadicCellLeftIncrement_of_ge _ _ (not_lt.mp hlt)]

/-- Dyadic cell left-limit increment of `|J_m| / m!` is bounded by that of
`dehlingTaqquControl` for any control `Λ : CadlagEReal`. -/
theorem abs_dyadicCellLeftIncrement_hermiteCompanion_div_le_control (Λ : CadlagEReal)
    (G : ℝ → ℝ) (hG : Measurable G) (m k i : ℕ) :
    |dyadicCellLeftIncrement Λ (hermiteCompanion G hG m) k i| / (m.factorial : ℝ) ≤
      dyadicCellLeftIncrement Λ (dehlingTaqquControl G hG m) k i := by
  by_cases hlt : dyadicQuantileEReal Λ k i < dyadicQuantileEReal Λ k (i + 1)
  · rw [dyadicCellLeftIncrement_of_lt _ _ hlt, dyadicCellLeftIncrement_of_lt _ _ hlt]
    exact abs_hermiteCompanion_leftLim_sub_div_factorial_le_dehlingTaqquControl G hG m hlt
  · simp [dyadicCellLeftIncrement_of_ge _ _ (not_lt.mp hlt)]

end SubordinatedFunctions

/-! ### 2. Subordinated Empirical Process and Empirical Hermite Remainder -/

section EmpiricalProcesses

/-- Pointwise evaluation of a finite sum in `CadlagEReal`. -/
theorem cadlagEReal_sum_apply {ι : Type*} (s : Finset ι) (f : ι → CadlagEReal) (x : EReal) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Left limit of a finite sum in `CadlagEReal`. -/
theorem cadlagEReal_leftLim_sum {ι : Type*} (s : Finset ι) (f : ι → CadlagEReal) (x : EReal) :
    (∑ i ∈ s, f i).leftLim x = ∑ i ∈ s, (f i).leftLim x := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => rw [Finset.sum_insert ha, CadlagEReal.leftLim_add, ih,
      Finset.sum_insert ha]

/-- Left limit of `CadlagEReal.indicatorIic a` at any `x : EReal`. -/
theorem cadlagEReal_indicatorIic_leftLim (a : ℝ) (x : EReal) :
    (CadlagEReal.indicatorIic a).leftLim x = if (a : EReal) < x then (1 : ℝ) else 0 := by
  by_cases hx : x = ⊥
  · subst hx; simp
  · refine (CadlagEReal.indicatorIic a).leftLim_eq_of_tendsto hx ?_
    by_cases hax : (a : EReal) < x
    · simp only [hax, ↓reduceIte]; exact tendsto_const_nhds.congr' (by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hax)] with y hy
        simp [le_of_lt (mem_Ioi.mp hy)])
    · simp only [hax, ↓reduceIte]; exact tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with y hy
        simp [not_le_of_gt (lt_of_lt_of_le (mem_Iio.mp hy) (not_lt.mp hax))])

/-- The scaled subordinated empirical process in `CadlagEReal`. -/
noncomputable def subordinatedEmpiricalProcess {Ω : Type*} (X : ℕ → Ω → ℝ)
    (G : ℝ → ℝ) (hG : Measurable G) (d : ℝ) (n : ℕ) (ω : Ω) : CadlagEReal :=
  d⁻¹ • ∑ i ∈ Finset.range n,
    (CadlagEReal.indicatorIic (G (X i ω)) - subordinatedCDFCadlag G hG)

/-- Definitional expansion of `ProbabilityTheory.subordinatedEmpiricalProcess`. -/
theorem subordinatedEmpiricalProcess_def {Ω : Type*} (X : ℕ → Ω → ℝ) (G : ℝ → ℝ)
    (hG : Measurable G) (d : ℝ) (n : ℕ) (ω : Ω) :
    subordinatedEmpiricalProcess X G hG d n ω = d⁻¹ • ∑ i ∈ Finset.range n,
      (CadlagEReal.indicatorIic (G (X i ω)) - subordinatedCDFCadlag G hG) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.subordinatedEmpiricalProcess`. -/
@[simp, grind =]
theorem subordinatedEmpiricalProcess_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (G : ℝ → ℝ)
    (hG : Measurable G) (d : ℝ) (n : ℕ) (ω : Ω) (x : EReal) :
    subordinatedEmpiricalProcess X G hG d n ω x = d⁻¹ * ∑ i ∈ Finset.range n,
      ((if (G (X i ω) : EReal) ≤ x then (1 : ℝ) else 0) - subordinatedCDF G x) := by
  simp [subordinatedEmpiricalProcess, cadlagEReal_sum_apply]

/-- The shifted-block empirical Hermite remainder in `CadlagEReal`. -/
noncomputable def empiricalHermiteRemainderShift {Ω : Type*} (X : ℕ → Ω → ℝ)
    (G : ℝ → ℝ) (hG : Measurable G) (m : ℕ) (d : ℝ) (s l : ℕ) (ω : Ω) : CadlagEReal :=
  d⁻¹ • ∑ i ∈ Finset.range l,
    (CadlagEReal.indicatorIic (G (X (s + i) ω)) - subordinatedCDFCadlag G hG -
      (aeval (X (s + i) ω) (hermite m) / (m.factorial : ℝ)) • hermiteCompanion G hG m)

/-- Definitional expansion of `ProbabilityTheory.empiricalHermiteRemainderShift`. -/
theorem empiricalHermiteRemainderShift_def {Ω : Type*} (X : ℕ → Ω → ℝ) (G : ℝ → ℝ)
    (hG : Measurable G) (m : ℕ) (d : ℝ) (s l : ℕ) (ω : Ω) :
    empiricalHermiteRemainderShift X G hG m d s l ω = d⁻¹ • ∑ i ∈ Finset.range l,
      (CadlagEReal.indicatorIic (G (X (s + i) ω)) - subordinatedCDFCadlag G hG -
        (aeval (X (s + i) ω) (hermite m) / (m.factorial : ℝ)) • hermiteCompanion G hG m) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.empiricalHermiteRemainderShift`. -/
@[simp, grind =]
theorem empiricalHermiteRemainderShift_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (G : ℝ → ℝ)
    (hG : Measurable G) (m : ℕ) (d : ℝ) (s l : ℕ) (ω : Ω) (x : EReal) :
    empiricalHermiteRemainderShift X G hG m d s l ω x = d⁻¹ * ∑ i ∈ Finset.range l,
      ((if (G (X (s + i) ω) : EReal) ≤ x then (1 : ℝ) else 0) - subordinatedCDF G x -
        (aeval (X (s + i) ω) (hermite m) / (m.factorial : ℝ)) * hermiteCompanionFun G m x) := by
  simp [empiricalHermiteRemainderShift, cadlagEReal_sum_apply]

/-- Left limit of `ProbabilityTheory.empiricalHermiteRemainderShift` at any `y : EReal`. -/
theorem empiricalHermiteRemainderShift_leftLim {Ω : Type*} (X : ℕ → Ω → ℝ)
    (G : ℝ → ℝ) (hG : Measurable G) (m : ℕ) (d : ℝ) (s l : ℕ) (ω : Ω) (y : EReal) :
    (empiricalHermiteRemainderShift X G hG m d s l ω).leftLim y =
      d⁻¹ * ∑ i ∈ Finset.range l,
        ((if (G (X (s + i) ω) : EReal) < y then (1 : ℝ) else 0) -
          (subordinatedCDFCadlag G hG).leftLim y -
          (aeval (X (s + i) ω) (hermite m) / (m.factorial : ℝ)) *
            (hermiteCompanion G hG m).leftLim y) := by
  rw [empiricalHermiteRemainderShift_def, CadlagEReal.leftLim_smul, cadlagEReal_leftLim_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [CadlagEReal.leftLim_sub, CadlagEReal.leftLim_sub, CadlagEReal.leftLim_smul,
    cadlagEReal_indicatorIic_leftLim]

@[grind =]
theorem empiricalHermiteRemainderShift_bot {Ω : Type*} (X : ℕ → Ω → ℝ) (G : ℝ → ℝ)
    (hG : Measurable G) (m : ℕ) (d : ℝ) (s l : ℕ) (ω : Ω) :
    empiricalHermiteRemainderShift X G hG m d s l ω ⊥ = 0 := by
  simp [empiricalHermiteRemainderShift_apply]

/-- For `1 ≤ m`, `empiricalHermiteRemainderShift` vanishes at `⊤`. -/
theorem empiricalHermiteRemainderShift_top {Ω : Type*} (X : ℕ → Ω → ℝ) (G : ℝ → ℝ)
    (hG : Measurable G) {m : ℕ} (hm : 1 ≤ m) (d : ℝ) (s l : ℕ) (ω : Ω) :
    empiricalHermiteRemainderShift X G hG m d s l ω ⊤ = 0 := by
  rw [empiricalHermiteRemainderShift_apply, hermiteCompanionFun_top G hm]; simp

/-- The unshifted empirical Hermite remainder `empiricalHermiteRemainderShift X G hG m d 0 n ω`. -/
noncomputable def empiricalHermiteRemainder {Ω : Type*} (X : ℕ → Ω → ℝ) (G : ℝ → ℝ)
    (hG : Measurable G) (m : ℕ) (d : ℝ) (n : ℕ) (ω : Ω) : CadlagEReal :=
  empiricalHermiteRemainderShift X G hG m d 0 n ω

/-- Definitional expansion of `ProbabilityTheory.empiricalHermiteRemainder`. -/
theorem empiricalHermiteRemainder_def {Ω : Type*} (X : ℕ → Ω → ℝ) (G : ℝ → ℝ)
    (hG : Measurable G) (m : ℕ) (d : ℝ) (n : ℕ) (ω : Ω) :
    empiricalHermiteRemainder X G hG m d n ω =
      empiricalHermiteRemainderShift X G hG m d 0 n ω := rfl

/-- Pointwise evaluation of `ProbabilityTheory.empiricalHermiteRemainder`. -/
@[simp, grind =]
theorem empiricalHermiteRemainder_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (G : ℝ → ℝ)
    (hG : Measurable G) (m : ℕ) (d : ℝ) (n : ℕ) (ω : Ω) (x : EReal) :
    empiricalHermiteRemainder X G hG m d n ω x = d⁻¹ * ∑ i ∈ Finset.range n,
      ((if (G (X i ω) : EReal) ≤ x then (1 : ℝ) else 0) - subordinatedCDF G x -
        (aeval (X i ω) (hermite m) / (m.factorial : ℝ)) * hermiteCompanionFun G m x) := by
  simp [empiricalHermiteRemainder]

/-- Exact algebraic decomposition of `subordinatedEmpiricalProcess` into its leading `m`-th Hermite
rank-one term plus `empiricalHermiteRemainder`. -/
theorem subordinatedEmpiricalProcess_eq_add_empiricalHermiteRemainder {Ω : Type*}
    (X : ℕ → Ω → ℝ) (G : ℝ → ℝ) (hG : Measurable G) (m : ℕ) (d : ℝ) (n : ℕ) (ω : Ω) :
    subordinatedEmpiricalProcess X G hG d n ω =
      ((d⁻¹ * (∑ i ∈ Finset.range n, aeval (X i ω) (hermite m)) / (m.factorial : ℝ)) •
        hermiteCompanion G hG m) + empiricalHermiteRemainder X G hG m d n ω := by
  ext x
  simp only [CadlagEReal.coe_add, CadlagEReal.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    subordinatedEmpiricalProcess_apply, empiricalHermiteRemainder_apply, hermiteCompanion_apply,
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div]; ring

end EmpiricalProcesses

/-! ### 3. Dehling–Taqqu Increment Bound, Uniform Reduction, and Rank-1 FCLT -/

section DehlingTaqquBounds

private lemma memLp_finset_sum_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι : Type*}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact MemLp.zero'
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma sublevel_diff_data {G : ℝ → ℝ} (hG : Measurable G) {x : EReal}
    {P_hi : ℝ → Prop} [DecidablePred P_hi] (hPm : MeasurableSet {z : ℝ | P_hi z})
    (hsub : {z : ℝ | (G z : EReal) ≤ x} ⊆ {z : ℝ | P_hi z})
    {F_hi : ℝ} (hF : (gaussianReal 0 1).real {z : ℝ | P_hi z} = F_hi)
    {J_hi : ℕ → ℝ}
    (hJ : ∀ q, ∫ z, (if P_hi z then (1 : ℝ) else 0) * aeval z (hermite q) ∂gaussianReal 0 1 =
      J_hi q) :
    MeasurableSet {z : ℝ | x < (G z : EReal) ∧ P_hi z} ∧
      (∀ z : ℝ, (if P_hi z then (1 : ℝ) else 0) -
        (if (G z : EReal) ≤ x then (1 : ℝ) else 0) =
        {z : ℝ | x < (G z : EReal) ∧ P_hi z}.indicator 1 z) ∧
      (gaussianReal 0 1).real {z : ℝ | x < (G z : EReal) ∧ P_hi z} =
        F_hi - subordinatedCDF G x ∧
      ∀ q : ℕ, hermiteCoeff ({z : ℝ | x < (G z : EReal) ∧ P_hi z}.indicator 1) q =
        J_hi q - hermiteCompanionFun G q x := by
  set S : Set ℝ := {z : ℝ | x < (G z : EReal) ∧ P_hi z}
  have hS_eq : S = {z : ℝ | P_hi z} \ {z : ℝ | (G z : EReal) ≤ x} := by
    ext z; simp only [S, mem_ofPred_eq, Set.mem_sdiff, not_le]; exact and_comm
  have hind : ∀ z : ℝ, (if P_hi z then (1 : ℝ) else 0) -
      (if (G z : EReal) ≤ x then (1 : ℝ) else 0) = S.indicator 1 z := fun z ↦ by
    by_cases hzx : (G z : EReal) ≤ x
    · have hzy : P_hi z := hsub hzx
      simp [hzx, hzy, Set.indicator_of_notMem (show z ∉ S from fun h ↦ not_lt_of_ge hzx h.1)]
    · by_cases hzy : P_hi z
      · simp [hzx, hzy, Set.indicator_of_mem (show z ∈ S from ⟨lt_of_not_ge hzx, hzy⟩)]
      · simp [hzx, hzy, Set.indicator_of_notMem (show z ∉ S from fun h ↦ hzy h.2)]
  refine ⟨hS_eq ▸ hPm.diff (measurableSet_sublevel_le hG x), hind,
    by rw [hS_eq, measureReal_sdiff hsub (measurableSet_sublevel_le hG x) (measure_ne_top _ _),
      hF, subordinatedCDF_apply], fun q ↦ ?_⟩
  rw [hermiteCoeff_apply, ← hJ q, hermiteCompanionFun_apply, ← integral_sub
    (integrable_ite_mul hPm (integrable_hermite_gaussian q))
    (integrable_ite_mul (measurableSet_sublevel_le hG x) (integrable_hermite_gaussian q))]
  congr 1; ext z; rw [← hind z]; ring

/-- Gaussian measure of `{z | x < G z ≤ y}` equals `subordinatedCDF G y - subordinatedCDF G x`
for all `x ≤ y` in `EReal`. -/
theorem subordinatedCDF_sub_eq_measureReal_Ioc {G : ℝ → ℝ} (hG : Measurable G)
    {x y : EReal} (hxy : x ≤ y) :
    (gaussianReal 0 1).real {z : ℝ | x < (G z : EReal) ∧ (G z : EReal) ≤ y} =
      subordinatedCDF G y - subordinatedCDF G x :=
  (sublevel_diff_data hG (measurableSet_sublevel_le hG y) (fun _ hz ↦ hz.trans hxy)
    (F_hi := subordinatedCDF G y) rfl (J_hi := fun q ↦ hermiteCompanionFun G q y)
    (fun _ ↦ rfl)).2.2.1

/-- Hermite coefficient of the indicator of `{z | x < G z ≤ y}` equals
`hermiteCompanionFun G q y - hermiteCompanionFun G q x` for all `x ≤ y` in `EReal`. -/
theorem hermiteCompanionFun_sub_eq_hermiteCoeff_Ioc {G : ℝ → ℝ} (hG : Measurable G)
    {x y : EReal} (hxy : x ≤ y) (q : ℕ) :
    hermiteCoeff ({z : ℝ | x < (G z : EReal) ∧ (G z : EReal) ≤ y}.indicator 1) q =
      hermiteCompanionFun G q y - hermiteCompanionFun G q x :=
  (sublevel_diff_data hG (measurableSet_sublevel_le hG y) (fun _ hz ↦ hz.trans hxy)
    (F_hi := subordinatedCDF G y) rfl (J_hi := fun q ↦ hermiteCompanionFun G q y)
    (fun _ ↦ rfl)).2.2.2 q

/-- Gaussian measure of `{z | x < G z < y}` equals
`(subordinatedCDFCadlag G hG).leftLim y - subordinatedCDF G x` for all `x < y` in `EReal`. -/
theorem subordinatedCDFCadlag_leftLim_sub_eq_measureReal_Ioo {G : ℝ → ℝ} (hG : Measurable G)
    {x y : EReal} (hxy : x < y) :
    (gaussianReal 0 1).real {z : ℝ | x < (G z : EReal) ∧ (G z : EReal) < y} =
      (subordinatedCDFCadlag G hG).leftLim y - subordinatedCDF G x :=
  (sublevel_diff_data hG (measurableSet_sublevel_lt hG y) (fun _ hz ↦ lt_of_le_of_lt hz hxy)
    (subordinatedCDFCadlag_leftLim hG (ne_bot_of_gt hxy)).symm
    (fun q ↦ (hermiteCompanion_leftLim hG q (ne_bot_of_gt hxy)).symm)).2.2.1

/-- Hermite coefficient of the indicator of `{z | x < G z < y}` equals
`(hermiteCompanion G hG q).leftLim y - hermiteCompanionFun G q x` for all `x < y` in `EReal`. -/
theorem hermiteCompanion_leftLim_sub_eq_hermiteCoeff_Ioo {G : ℝ → ℝ} (hG : Measurable G)
    {x y : EReal} (hxy : x < y) (q : ℕ) :
    hermiteCoeff ({z : ℝ | x < (G z : EReal) ∧ (G z : EReal) < y}.indicator 1) q =
      (hermiteCompanion G hG q).leftLim y - hermiteCompanionFun G q x :=
  (sublevel_diff_data hG (measurableSet_sublevel_lt hG y) (fun _ hz ↦ lt_of_le_of_lt hz hxy)
    (subordinatedCDFCadlag_leftLim hG (ne_bot_of_gt hxy)).symm
    (fun q ↦ (hermiteCompanion_leftLim hG q (ne_bot_of_gt hxy)).symm)).2.2.2 q

/-- **Weighted Hermite-tail Toeplitz $L^2$ bound**: for a stationary centered unit-variance
Gaussian sequence, any `f ∈ L^2(γ)` whose Hermite coefficients vanish below degree `k` with tail
sum at most `M`, and nonnegative weights `0 ≤ w i ≤ W`, the second moment of `∑ i < l, w i * f(X_i)`
is bounded by `W^2 * (∑ i, j < l, |r(|i - j|)|^k) * M`. -/
theorem integral_weighted_sum_sq_le_toeplitz {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ}
    (hX : IsStationaryCenteredGaussianSeq X P r) {f : ℝ → ℝ} (hf : MemLp f 2 (gaussianReal 0 1))
    {k : ℕ} (hvan : ∀ q < k, hermiteCoeff f q = 0) {M : ℝ}
    (htail : ∑' q : ℕ, hermiteCoeff f (q + k) ^ 2 / ((q + k).factorial : ℝ) ≤ M)
    (w : ℕ → ℝ) (W : ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ W) (l : ℕ) :
    ∫ ω, (∑ i ∈ Finset.range l, w i * f (X i ω)) ^ 2 ∂P ≤
      W ^ 2 * (∑ i ∈ Finset.range l, ∑ j ∈ Finset.range l,
        |r (Int.natAbs ((i : ℤ) - j))| ^ k) * M := by
  have hint : ∀ i j : ℕ, Integrable (fun ω ↦ (w i * w j) * (f (X i ω) * f (X j ω))) P :=
    fun i j ↦ ((hX.memLp_two_comp hf i).integrable_mul (hX.memLp_two_comp hf j)).const_mul _
  have hpt : ∀ ω : Ω, (∑ i ∈ Finset.range l, w i * f (X i ω)) ^ 2 =
      ∑ i ∈ Finset.range l, ∑ j ∈ Finset.range l, (w i * w j) * (f (X i ω) * f (X j ω)) :=
    fun ω ↦ by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hpt]
  rw [integral_finsetSum (Finset.range l) fun i _ ↦
    integrable_finsetSum (Finset.range l) fun j _ ↦ hint i j]
  simp_rw [integral_finsetSum (Finset.range l) fun j _ ↦ hint _ j, integral_const_mul]
  have hM : 0 ≤ M := (tsum_nonneg fun q ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)).trans htail
  have hterm : ∀ i j : ℕ, w i * w j * ∫ ω, f (X i ω) * f (X j ω) ∂P ≤
      W ^ 2 * (|r (Int.natAbs ((i : ℤ) - j))| ^ k * M) := fun i j ↦ by
    have hcov : ∫ ω, f (X i ω) * f (X j ω) ∂P ≤ |r (Int.natAbs ((i : ℤ) - j))| ^ k * M := by
      have hb := abs_integral_mul_le_pow_mul_tail_of_bivariateGaussian
        (hX.hasGaussianLaw_pair i j) (hX.integral_eq_zero i) (hX.integral_eq_zero j)
        (hX.integral_sq_eq_one i) (hX.integral_sq_eq_one j) hf hvan
      rw [hX.integral_mul_eq i j] at hb
      exact (le_abs_self _).trans (hb.trans (mul_le_mul_of_nonneg_left htail (by positivity)))
    have hww : w i * w j ≤ W ^ 2 := by
      rw [sq]; exact mul_le_mul (hw i).2 (hw j).2 (hw j).1 ((hw i).1.trans (hw i).2)
    exact (mul_le_mul_of_nonneg_left hcov (mul_nonneg (hw i).1 (hw j).1)).trans
      (mul_le_mul_of_nonneg_right hww (mul_nonneg (by positivity) hM))
  exact (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j).trans_eq (by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring)

private lemma memLp_indicator_gaussian {S : Set ℝ} (hS : MeasurableSet S) :
    MemLp (S.indicator (1 : ℝ → ℝ)) 2 (gaussianReal 0 1) :=
  MemLp.of_bound (measurable_const.indicator hS).aestronglyMeasurable 1
    (Eventually.of_forall fun z ↦ by by_cases hz : z ∈ S <;> simp [hz])

private lemma tsum_indicator_tail_le {S : Set ℝ} (hS : MeasurableSet S) (k : ℕ) :
    ∑' q : ℕ, hermiteCoeff (S.indicator 1) (q + k) ^ 2 / ((q + k).factorial : ℝ) ≤
      (gaussianReal 0 1).real S := by
  have hle := tsum_hermiteCoeff_tail_sq_div_factorial_le (memLp_indicator_gaussian hS) k
  rwa [show (fun z : ℝ ↦ S.indicator (1 : ℝ → ℝ) z ^ 2) = S.indicator 1 by
    ext z; by_cases hz : z ∈ S <;> simp [hz], integral_indicator_one hS] at hle

private lemma integral_set_remainder_sum_sq_le_toeplitz {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ}
    (hX : IsStationaryCenteredGaussianSeq X P r) {S : Set ℝ} (hS : MeasurableSet S)
    {m : ℕ} (hm : 1 ≤ m)
    (hzero : ∀ q, 1 ≤ q → q < m → hermiteCoeff (S.indicator 1) q = 0)
    (d : ℝ) (s l : ℕ) :
    ∫ ω, (d⁻¹ * ∑ i ∈ Finset.range l,
        (S.indicator 1 (X (s + i) ω) - (gaussianReal 0 1).real S -
          (aeval (X (s + i) ω) (hermite m) / (m.factorial : ℝ)) *
            hermiteCoeff (S.indicator 1) m)) ^ 2 ∂P ≤
      (d ^ 2)⁻¹ * (∑ i ∈ Finset.range l, ∑ j ∈ Finset.range l,
        |r (Int.natAbs ((i : ℤ) - j))| ^ (m + 1)) * (gaussianReal 0 1).real S := by
  have hI := memLp_indicator_gaussian hS
  have hIc : MemLp (fun z : ℝ ↦ S.indicator (1 : ℝ → ℝ) z - (gaussianReal 0 1).real S) 2
      (gaussianReal 0 1) := hI.sub (memLp_const _)
  have hHc : MemLp (fun z : ℝ ↦ (hermiteCoeff (S.indicator 1) m / (m.factorial : ℝ)) *
      aeval z (hermite m)) 2 (gaussianReal 0 1) := (memLp_two_hermite_gaussian m).const_mul _
  let rem : ℝ → ℝ := fun z ↦ (S.indicator (1 : ℝ → ℝ) z - (gaussianReal 0 1).real S) -
    (hermiteCoeff (S.indicator 1) m / (m.factorial : ℝ)) * aeval z (hermite m)
  have hcoeff : ∀ q : ℕ, hermiteCoeff rem q = hermiteCoeff (S.indicator 1) q -
      (if q = 0 then (gaussianReal 0 1).real S else 0) -
      (hermiteCoeff (S.indicator 1) m / (m.factorial : ℝ)) *
        (if q = m then (m.factorial : ℝ) else 0) := fun q ↦ by
    rw [hermiteCoeff_sub hIc hHc, hermiteCoeff_sub hI (memLp_const _),
      hermiteCoeff_const, hermiteCoeff_const_mul, hermiteCoeff_hermite]
  have hm0 : m ≠ 0 := by omega
  have hvan : ∀ q < m + 1, hermiteCoeff rem q = 0 := fun q hq ↦ by
    rw [hcoeff q]
    rcases eq_or_ne q 0 with rfl | hq0
    · rw [ite_eq_left rfl, ite_eq_right hm0.symm, mul_zero, sub_zero,
        hermiteCoeff_indicator_zero hS, sub_self]
    · rcases eq_or_ne q m with rfl | hqm
      · rw [ite_eq_right hm0, ite_eq_left rfl, sub_zero,
          div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.factorial_ne_zero), sub_self]
      · rw [ite_eq_right hq0, ite_eq_right hqm, mul_zero, sub_zero, sub_zero]
        exact hzero q (Nat.one_le_iff_ne_zero.mpr hq0) (by omega)
  have htail : ∑' q : ℕ, hermiteCoeff rem (q + (m + 1)) ^ 2 / ((q + (m + 1)).factorial : ℝ) ≤
      (gaussianReal 0 1).real S := by
    have hteq : ∀ q, hermiteCoeff rem (q + (m + 1)) = hermiteCoeff (S.indicator 1) (q + (m + 1)) :=
      fun q ↦ by rw [hcoeff (q + (m + 1)), ite_eq_right (by omega), ite_eq_right (by omega)]; ring
    simp_rw [hteq]; exact tsum_indicator_tail_le hS (m + 1)
  simp_rw [show ∀ ω, (d⁻¹ * ∑ i ∈ Finset.range l,
      (S.indicator 1 (X (s + i) ω) - (gaussianReal 0 1).real S -
        (aeval (X (s + i) ω) (hermite m) / (m.factorial : ℝ)) *
          hermiteCoeff (S.indicator 1) m)) ^ 2 =
      (d ^ 2)⁻¹ * (∑ i ∈ Finset.range l, (1 : ℝ) * rem (X (s + i) ω)) ^ 2 from fun ω ↦ by
    rw [mul_pow, inv_pow]; congr 2; exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [rem]; ring]
  rw [integral_const_mul, mul_assoc]
  have hb := integral_weighted_sum_sq_le_toeplitz (hX.shift s) (hIc.sub hHc) hvan htail
    (fun _ ↦ (1 : ℝ)) 1 (fun _ ↦ ⟨zero_le_one, le_rfl⟩) l
  rw [one_pow, one_mul] at hb; exact mul_le_mul_of_nonneg_left hb (by positivity)

private lemma exists_hermitePartialSumVar_toeplitz_succ_decay {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ} {D : ℝ} {L : ℝ → ℝ}
    (hX : IsLRDStationaryGaussianSeq X P r D L) {m : ℕ} (hmD : (m : ℝ) * D < 1) :
    ∃ γ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ((hermitePartialSumScale r m n) ^ 2)⁻¹ *
        (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          |r (Int.natAbs ((i : ℤ) - j))| ^ (m + 1)) ≤ C * (n : ℝ) ^ (-γ) := by
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hX.lrd.eventually_hermitePartialSumVar_pos hmD)
  let v : ℕ → ℝ := fun k ↦ if k < K₀ then 1 else hermitePartialSumVar r m k
  have hv_pos : ∀ k : ℕ, 1 ≤ k → 0 < v k := fun k _ ↦ by
    dsimp only [v]; split_ifs with hk
    · exact zero_lt_one
    · exact hK₀ k (not_lt.mp hk)
  have hc_v : 0 < 2 * (m.factorial : ℝ) / ((1 - (m : ℝ) * D) * (2 - (m : ℝ) * D)) :=
    div_pos (mul_pos two_pos (Nat.cast_pos.mpr m.factorial_pos))
      (mul_pos (sub_pos.mpr hmD) (by linarith))
  have hv_lim : Tendsto (fun k : ℕ ↦ v k / ((k : ℝ) ^ (2 - (m : ℝ) * D) * L k ^ m))
      atTop (𝓝 (2 * (m.factorial : ℝ) / ((1 - (m : ℝ) * D) * (2 - (m : ℝ) * D)))) :=
    (hX.lrd.tendsto_hermitePartialSumVar_div hmD).congr' (eventually_atTop.mpr
      ⟨K₀, fun k hk ↦ by dsimp only [v]; rw [ite_eq_right (not_lt.mpr hk)]⟩)
  obtain ⟨γ, hγ, C₀, hC₀, hbnd⟩ :=
    hX.lrd.exists_sum_toeplitz_abs_pow_succ_div_le hmD hv_pos hc_v hv_lim
  let T : ℕ → ℝ := fun n ↦ ((hermitePartialSumScale r m n) ^ 2)⁻¹ *
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, |r (Int.natAbs ((i : ℤ) - j))| ^ (m + 1)
  refine ⟨γ, hγ, max C₀ (∑ j ∈ Finset.Ico 1 K₀, T j / (j : ℝ) ^ (-γ)),
    hC₀.trans_le (le_max_left _ _), fun n hn ↦ ?_⟩
  by_cases hlt : n < K₀
  · exact (div_le_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)).mp
      ((Finset.single_le_sum (f := fun j ↦ T j / (j : ℝ) ^ (-γ)) (fun j _ ↦
        div_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity))
          (Real.rpow_nonneg (Nat.cast_nonneg j) _)) (Finset.mem_Ico.mpr ⟨hn, hlt⟩)).trans
        (le_max_right _ _))
  · have hbn := hbnd n hn
    rw [show v n = (hermitePartialSumScale r m n) ^ 2 by dsimp only [v]; rw [ite_eq_right hlt,
      hermitePartialSumScale_sq (hX.stationary.hermitePartialSumVar_nonneg m n)],
      div_eq_inv_mul] at hbn
    exact hbn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

private lemma integral_sublevel_diff_rem_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ} (hX : IsStationaryCenteredGaussianSeq X P r)
    {G : ℝ → ℝ} {m : ℕ} (hGr : HasIndicatorHermiteRank G m) {x : EReal}
    {P_hi : ℝ → Prop} [DecidablePred P_hi] (hPm : MeasurableSet {z : ℝ | P_hi z})
    (hsub : {z : ℝ | (G z : EReal) ≤ x} ⊆ {z : ℝ | P_hi z})
    {F_hi : ℝ} (hF : (gaussianReal 0 1).real {z : ℝ | P_hi z} = F_hi)
    {J_hi : ℕ → ℝ}
    (hJ : ∀ q, ∫ z, (if P_hi z then (1 : ℝ) else 0) * aeval z (hermite q) ∂gaussianReal 0 1 =
      J_hi q)
    (hJ0 : ∀ q, 1 ≤ q → q < m → J_hi q = 0) {d B : ℝ} {s n : ℕ}
    (hdec : (d ^ 2)⁻¹ * (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      |r (Int.natAbs ((i : ℤ) - j))| ^ (m + 1)) ≤ B) :
    ∫ ω, (d⁻¹ * ∑ i ∈ Finset.range n,
        ((if P_hi (X (s + i) ω) then (1 : ℝ) else 0) - F_hi -
          (aeval (X (s + i) ω) (hermite m) / (m.factorial : ℝ)) * J_hi m) -
      empiricalHermiteRemainderShift X G hGr.measurable m d s n ω x) ^ 2 ∂P ≤
      B * (F_hi - subordinatedCDF G x) := by
  obtain ⟨hS, hind, hprob, hJq⟩ := sublevel_diff_data hGr.measurable hPm hsub hF hJ
  simp_rw [show ∀ ω, d⁻¹ * ∑ i ∈ Finset.range n,
        ((if P_hi (X (s + i) ω) then (1 : ℝ) else 0) - F_hi -
          (aeval (X (s + i) ω) (hermite m) / (m.factorial : ℝ)) * J_hi m) -
      empiricalHermiteRemainderShift X G hGr.measurable m d s n ω x =
      d⁻¹ * ∑ i ∈ Finset.range n,
        ({z : ℝ | x < (G z : EReal) ∧ P_hi z}.indicator 1 (X (s + i) ω) -
          (gaussianReal 0 1).real {z : ℝ | x < (G z : EReal) ∧ P_hi z} -
          (aeval (X (s + i) ω) (hermite m) / (m.factorial : ℝ)) *
            hermiteCoeff ({z : ℝ | x < (G z : EReal) ∧ P_hi z}.indicator 1) m) from fun ω ↦ by
    rw [empiricalHermiteRemainderShift_apply, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← hind (X (s + i) ω), hprob, hJq m]; ring]
  refine (integral_set_remainder_sum_sq_le_toeplitz hX hS hGr.one_le (fun q h1 h2 ↦ by
    rw [hJq q, hJ0 q h1 h2, hermiteCompanionFun_eq_zero_of_lt_rank hGr h1 h2 x, sub_self])
    d s n).trans ?_
  rw [hprob]; exact mul_le_mul_of_nonneg_right hdec (hprob ▸ measureReal_nonneg)

/-- **Dehling–Taqqu increment bound (shifted blocks)**: for an LRD stationary Gaussian sequence
and a transform `G` of indicator Hermite rank `m` with `m * D < 1`, there exist `γ > 0` and
`C > 0` such that for all `n ≥ 1`, all shifts `s : ℕ`, and all `x ≤ y` in `EReal`,
`∫ ω, (S_{s, n}(y) - S_{s, n}(x))^2 ∂P ≤ C * n^(-γ) * (F_G(y) - F_G(x))`. -/
theorem exists_integral_empiricalHermiteRemainderShift_sub_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ} {D : ℝ} {L : ℝ → ℝ}
    (hX : IsLRDStationaryGaussianSeq X P r D L) {G : ℝ → ℝ} {m : ℕ}
    (hGr : HasIndicatorHermiteRank G m) (hmD : (m : ℝ) * D < 1) :
    ∃ γ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ n : ℕ, 1 ≤ n → ∀ s : ℕ, ∀ x y : EReal, x ≤ y →
      ∫ ω, (empiricalHermiteRemainderShift X G hGr.measurable m
            (hermitePartialSumScale r m n) s n ω y -
          empiricalHermiteRemainderShift X G hGr.measurable m
            (hermitePartialSumScale r m n) s n ω x) ^ 2 ∂P ≤
        C * (n : ℝ) ^ (-γ) * (subordinatedCDF G y - subordinatedCDF G x) := by
  obtain ⟨γ, hγ, C, hC, hdec⟩ := exists_hermitePartialSumVar_toeplitz_succ_decay hX hmD
  refine ⟨γ, hγ, C, hC, fun n hn s x y hxy ↦ ?_⟩
  simpa only [empiricalHermiteRemainderShift_apply] using
    integral_sublevel_diff_rem_sq_le hX.stationary hGr (measurableSet_sublevel_le hGr.measurable y)
      (fun _ hz ↦ hz.trans hxy) (F_hi := subordinatedCDF G y) rfl
      (J_hi := fun q ↦ hermiteCompanionFun G q y) (fun _ ↦ rfl)
      (fun q h1 h2 ↦ hermiteCompanionFun_eq_zero_of_lt_rank hGr h1 h2 y) (hdec n hn)

/-- **Dehling–Taqqu increment bound** (unshifted `s = 0` specialization). -/
theorem exists_integral_empiricalHermiteRemainder_sub_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ} {D : ℝ} {L : ℝ → ℝ}
    (hX : IsLRDStationaryGaussianSeq X P r D L) {G : ℝ → ℝ} {m : ℕ}
    (hGr : HasIndicatorHermiteRank G m) (hmD : (m : ℝ) * D < 1) :
    ∃ γ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → ∀ x y : EReal, x ≤ y →
      ∫ ω, (empiricalHermiteRemainder X G hGr.measurable m
            (hermitePartialSumScale r m n) n ω y -
          empiricalHermiteRemainder X G hGr.measurable m
            (hermitePartialSumScale r m n) n ω x) ^ 2 ∂P ≤
        C * (n : ℝ) ^ (-γ) * (subordinatedCDF G y - subordinatedCDF G x) := by
  obtain ⟨γ, hγ, C, hC, h⟩ :=
    exists_integral_empiricalHermiteRemainderShift_sub_sq_le hX hGr hmD
  exact ⟨γ, hγ, C, hC, fun n hn x y hxy ↦ h n hn 0 x y hxy⟩

/-- **Dehling–Taqqu left-limit increment bound** on dyadic cells. -/
theorem exists_integral_dyadicCellLeftIncrement_empiricalHermiteRemainderShift_sq_le
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ} {D : ℝ}
    {L : ℝ → ℝ} (hX : IsLRDStationaryGaussianSeq X P r D L) {G : ℝ → ℝ} {m : ℕ}
    (hGr : HasIndicatorHermiteRank G m) (hmD : (m : ℝ) * D < 1) :
    ∃ γ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ n : ℕ, 1 ≤ n → ∀ (s : ℕ) (Λ : CadlagEReal) (k i : ℕ),
      ∫ ω, (dyadicCellLeftIncrement Λ (empiricalHermiteRemainderShift X G hGr.measurable m
            (hermitePartialSumScale r m n) s n ω) k i) ^ 2 ∂P ≤
        C * (n : ℝ) ^ (-γ) *
          dyadicCellLeftIncrement Λ (subordinatedCDFCadlag G hGr.measurable) k i := by
  obtain ⟨γ, hγ, C, hC, hdec⟩ := exists_hermitePartialSumVar_toeplitz_succ_decay hX hmD
  refine ⟨γ, hγ, C, hC, fun n hn s Λ k i ↦ ?_⟩
  by_cases hlt : dyadicQuantileEReal Λ k i < dyadicQuantileEReal Λ k (i + 1)
  · have hy := ne_bot_of_gt hlt
    simp_rw [dyadicCellLeftIncrement_of_lt _ _ hlt, empiricalHermiteRemainderShift_leftLim,
      subordinatedCDFCadlag_apply]
    exact integral_sublevel_diff_rem_sq_le hX.stationary hGr
      (measurableSet_sublevel_lt hGr.measurable _) (fun _ hz ↦ lt_of_le_of_lt hz hlt)
      (subordinatedCDFCadlag_leftLim hGr.measurable hy).symm
      (fun q ↦ (hermiteCompanion_leftLim hGr.measurable q hy).symm)
      (fun q h1 h2 ↦ (hermiteCompanion G hGr.measurable q).leftLim_eq_of_tendsto hy
        (tendsto_const_nhds.congr fun t ↦
          (hermiteCompanionFun_eq_zero_of_lt_rank hGr h1 h2 t).symm))
      (hdec n hn)
  · simp [dyadicCellLeftIncrement_of_ge _ _ (not_lt.mp hlt)]

private lemma abs_empiricalHermiteRemainder_cell_osc_le {Ω : Type*} (X : ℕ → Ω → ℝ)
    (G : ℝ → ℝ) (hG : Measurable G) (m : ℕ) {d : ℝ} (hd : 0 < d) (n K i : ℕ) (ω : Ω)
    {x : EReal} (hx_ge : dyadicQuantileEReal (dehlingTaqquControl G hG m) K i ≤ x)
    (hx_lt : x < dyadicQuantileEReal (dehlingTaqquControl G hG m) K (i + 1)) :
    let Λ := dehlingTaqquControl G hG m
    let S := empiricalHermiteRemainder X G hG m d n ω
    |S x - S (dyadicQuantileEReal Λ K i)| ≤
      |dyadicCellLeftIncrement Λ S K i| + 2 * (n : ℝ) * d⁻¹ * dyadicCellLeftIncrement Λ Λ K i +
        d⁻¹ * |∑ j ∈ Finset.range n, aeval (X j ω) (hermite m)| *
          (2 * dyadicCellLeftIncrement Λ Λ K i) := by
  intro Λ S; set a := dyadicQuantileEReal Λ K i; set b := dyadicQuantileEReal Λ K (i + 1)
  have hab : a < b := lt_of_le_of_lt hx_ge hx_lt
  let p_x : ℕ → ℝ := fun j ↦ if (G (X j ω) : EReal) ≤ x then 1 else 0
  let p_a : ℕ → ℝ := fun j ↦ if (G (X j ω) : EReal) ≤ a then 1 else 0
  let p_b : ℕ → ℝ := fun j ↦ if (G (X j ω) : EReal) < b then 1 else 0
  set I_x : ℝ := d⁻¹ * ∑ j ∈ Finset.range n, (p_x j - p_a j)
  set I_b : ℝ := d⁻¹ * ∑ j ∈ Finset.range n, (p_b j - p_a j)
  have hmono : ∀ j, 0 ≤ p_x j - p_a j ∧ p_x j - p_a j ≤ p_b j - p_a j := fun j ↦ by
    dsimp only [p_x, p_a, p_b]; by_cases h1 : (G (X j ω) : EReal) ≤ a
    · simp [h1, h1.trans hx_ge, lt_of_le_of_lt h1 hab]
    · by_cases h2 : (G (X j ω) : EReal) ≤ x
      · simp [h1, h2, lt_of_le_of_lt h2 hx_lt]
      · simp only [h1, h2, ↓reduceIte, sub_zero, le_refl, true_and]; split_ifs <;> norm_num
  have hIx_nn : 0 ≤ I_x := mul_nonneg (inv_nonneg.mpr hd.le)
    (Finset.sum_nonneg fun j _ ↦ (hmono j).1)
  have hIx_le : I_x ≤ I_b := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ ↦ (hmono j).2) (inv_nonneg.mpr hd.le)
  set Hsum : ℝ := ∑ j ∈ Finset.range n, aeval (X j ω) (hermite m)
  have hsplit : ∀ (p q : ℕ → ℝ) (c₁ c₂ j₁ j₂ : ℝ),
      d⁻¹ * ∑ r ∈ Finset.range n, (p r - c₁ - aeval (X r ω) (hermite m) / (m.factorial : ℝ) * j₁) -
      d⁻¹ * ∑ r ∈ Finset.range n, (q r - c₂ - aeval (X r ω) (hermite m) / (m.factorial : ℝ) * j₂) =
      d⁻¹ * ∑ r ∈ Finset.range n, (p r - q r) - (n : ℝ) * d⁻¹ * (c₁ - c₂) -
        d⁻¹ * Hsum * ((j₁ - j₂) / (m.factorial : ℝ)) := fun p q c₁ c₂ j₁ j₂ ↦ by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [show ∀ r, p r - c₁ - aeval (X r ω) (hermite m) / (m.factorial : ℝ) * j₁ -
        (q r - c₂ - aeval (X r ω) (hermite m) / (m.factorial : ℝ) * j₂) =
      (p r - q r) - (c₁ - c₂) - aeval (X r ω) (hermite m) * ((j₁ - j₂) / (m.factorial : ℝ))
      from fun _ ↦ by ring, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.sum_mul]; ring
  have hSx : S x - S a = I_x - (n : ℝ) * d⁻¹ * (subordinatedCDF G x - subordinatedCDF G a) -
      d⁻¹ * Hsum * ((hermiteCompanion G hG m x - hermiteCompanion G hG m a) / (m.factorial : ℝ)) :=
    by dsimp only [S, I_x, p_x, p_a]; simpa only [empiricalHermiteRemainder_apply,
      hermiteCompanion_apply] using hsplit _ _ _ _ _ _
  have hSb : dyadicCellLeftIncrement Λ S K i =
      I_b - (n : ℝ) * d⁻¹ * ((subordinatedCDFCadlag G hG).leftLim b - subordinatedCDF G a) -
      d⁻¹ * Hsum * (((hermiteCompanion G hG m).leftLim b - hermiteCompanion G hG m a) /
        (m.factorial : ℝ)) := by
    dsimp only [S, I_b, p_b, p_a]
    rw [dyadicCellLeftIncrement_of_lt Λ _ hab, empiricalHermiteRemainder_def,
      empiricalHermiteRemainderShift_leftLim, empiricalHermiteRemainderShift_apply]
    simpa only [zero_add, hermiteCompanion_apply] using hsplit _ _ _ _ _ _
  have hFx_le := (subordinatedCDF_sub_le_dehlingTaqquControl_sub G hG m hx_ge).trans
    (sub_le_dyadicCellLeftIncrement_of_monotone Λ (dehlingTaqquControl_mono G hG m) hx_ge hx_lt)
  have hFb_le : (subordinatedCDFCadlag G hG).leftLim b - subordinatedCDF G a ≤
      dyadicCellLeftIncrement Λ Λ K i := dyadicCellLeftIncrement_of_lt Λ Λ hab ▸
    subordinatedCDFCadlag_leftLim_sub_le_dehlingTaqquControl G hG m hab
  have hH_bnd : ∀ {u : ℝ}, |u| / (m.factorial : ℝ) ≤ dyadicCellLeftIncrement Λ Λ K i →
      |d⁻¹ * Hsum * (u / (m.factorial : ℝ))| ≤ d⁻¹ * |Hsum| * dyadicCellLeftIncrement Λ Λ K i :=
    fun hu ↦ by
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hd), abs_div,
        abs_of_pos (a := (m.factorial : ℝ)) (Nat.cast_pos.mpr m.factorial_pos)]
      exact mul_le_mul_of_nonneg_left hu (by positivity)
  have hH_x := abs_le.mp (hH_bnd ((abs_hermiteCompanion_sub_div_factorial_le_dehlingTaqquControl_sub
    G hG m hx_ge).trans (sub_le_dyadicCellLeftIncrement_of_monotone Λ
      (dehlingTaqquControl_mono G hG m) hx_ge hx_lt)))
  have hH_b := abs_le.mp (hH_bnd (dyadicCellLeftIncrement_of_lt Λ Λ hab ▸
    abs_hermiteCompanion_leftLim_sub_div_factorial_le_dehlingTaqquControl G hG m hab))
  have hcell_nn := dyadicCellLeftIncrement_nonneg_of_monotone Λ
    (dehlingTaqquControl_mono G hG m) K i
  have hnd_nn : 0 ≤ (n : ℝ) * d⁻¹ := by positivity
  have h_nFx_nn := mul_nonneg hnd_nn (sub_nonneg.mpr (subordinatedCDF_mono G hx_ge))
  have h_nFx_le := mul_le_mul_of_nonneg_left hFx_le hnd_nn
  have h_nFb_le := mul_le_mul_of_nonneg_left hFb_le hnd_nn
  have h_nL_nn := mul_nonneg hnd_nn hcell_nn
  have h_HL_nn : 0 ≤ d⁻¹ * |Hsum| * dyadicCellLeftIncrement Λ Λ K i := by positivity
  exact abs_le.mpr ⟨by linarith [abs_nonneg (dyadicCellLeftIncrement Λ S K i)],
    by linarith [le_abs_self (dyadicCellLeftIncrement Λ S K i)]⟩

private lemma exists_pow_two_between {t : ℝ} (ht : 1 ≤ t) :
    ∃ K : ℕ, t ≤ (2 : ℝ) ^ K ∧ (2 : ℝ) ^ K < 2 * t := by
  have hex : ∃ K : ℕ, t ≤ (2 : ℝ) ^ K := by
    obtain ⟨K, hK⟩ := exists_nat_gt t
    exact ⟨K, hK.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := K)).le)⟩
  classical
  let K := Nat.find hex; have hK : t ≤ (2 : ℝ) ^ K := Nat.find_spec hex
  refine ⟨K, hK, ?_⟩
  rcases eq_or_ne K 0 with h0 | hK0
  · rw [h0] at hK ⊢; simp at hK ⊢; linarith
  · have hlt : (2 : ℝ) ^ (K - 1) < t :=
      not_le.mp (Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hK0) zero_lt_one))
    have hpow : (2 : ℝ) ^ K = 2 * (2 : ℝ) ^ (K - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hK0), pow_succ']
    linarith

private lemma sum_inv_sq_add_two_lt_one (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 2) ^ 2 < 1 := by
  have hsum : ∑ k ∈ Finset.range K, ((1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
      1 - 1 / ((K : ℝ) + 1) := by
    have h := Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) K
    rw [Nat.cast_zero, zero_add, div_one] at h
    rw [← h]; exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.cast_add, Nat.cast_one]; ring
  calc ∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 2) ^ 2
      ≤ ∑ k ∈ Finset.range K, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) :=
        Finset.sum_le_sum fun k _ ↦ by
          have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
          rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (sq_pos_of_pos h2) (mul_pos h1 h2)]
          nlinarith
    _ = 1 - 1 / ((K : ℝ) + 1) := hsum
    _ < 1 := by linarith [show (0 : ℝ) < 1 / ((K : ℝ) + 1) by positivity]

private lemma measure_abs_gt_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf_sq : Integrable (fun ω ↦ (f ω) ^ 2) P) {η : ℝ} (hη : 0 < η) :
    P {ω | η < |f ω|} ≤ ENNReal.ofReal ((∫ ω, (f ω) ^ 2 ∂P) / η ^ 2) := by
  calc P {ω | η < |f ω|}
      ≤ P {ω | ENNReal.ofReal (η ^ 2) ≤ ENNReal.ofReal ((f ω) ^ 2)} :=
        measure_mono fun ω (hω : η < |f ω|) ↦
          ENNReal.ofReal_le_ofReal (by nlinarith [sq_abs (f ω), hω])
    _ ≤ (∫⁻ ω, ENNReal.ofReal ((f ω) ^ 2) ∂P) / ENNReal.ofReal (η ^ 2) :=
        mul_meas_ge_le_lintegral₀ (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
          hf_sq.aemeasurable) _ |> fun h ↦ by
            rwa [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hη)).ne')
              (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    _ = ENNReal.ofReal ((∫ ω, (f ω) ^ 2 ∂P) / η ^ 2) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hf_sq (Eventually.of_forall fun _ ↦ sq_nonneg _),
          ENNReal.ofReal_div_of_pos (sq_pos_of_pos hη)]

private lemma tendsto_rpow_neg_mul_log_poly_zero {γ α : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-γ) *
      ((Real.log 2)⁻¹ * (Real.log 2 + α * Real.log (n : ℝ)) *
        ((Real.log 2)⁻¹ * (Real.log 2 + α * Real.log (n : ℝ)) + 2) ^ 4)) atTop (𝓝 0) := by
  have hl := (isLittleO_log_rpow_atTop (by positivity : 0 < γ / 5)).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop
  have hinv := (tendsto_rpow_neg_atTop (by positivity : 0 < γ / 5)).comp
    tendsto_natCast_atTop_atTop
  have hlin : Tendsto (fun n : ℕ ↦ (Real.log 2)⁻¹ * (Real.log 2 * (n : ℝ) ^ (-(γ / 5)) +
      α * (Real.log (n : ℝ) / (n : ℝ) ^ (γ / 5)))) atTop (𝓝 0) := by
    simpa using ((hinv.const_mul _).add (hl.const_mul _)).const_mul (Real.log 2)⁻¹
  have hlin2 : Tendsto (fun n : ℕ ↦ (Real.log 2)⁻¹ * (Real.log 2 * (n : ℝ) ^ (-(γ / 5)) +
      α * (Real.log (n : ℝ) / (n : ℝ) ^ (γ / 5))) + 2 * (n : ℝ) ^ (-(γ / 5)))
      atTop (𝓝 0) := by simpa using hlin.add (hinv.const_mul 2)
  have hprod := hlin.mul (hlin2.pow 4); rw [zero_pow (by norm_num), mul_zero] at hprod
  refine hprod.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsplit : (n : ℝ) ^ (-γ) = (n : ℝ) ^ (-(γ / 5)) * ((n : ℝ) ^ (-(γ / 5))) ^ 4 := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]; congr 1; ring
  simp_rw [show ∀ a : ℝ, a / (n : ℝ) ^ (γ / 5) = a * (n : ℝ) ^ (-(γ / 5)) from fun a ↦ by
    rw [Real.rpow_neg hn_pos.le, div_eq_mul_inv], hsplit]; ring

private lemma memLp_sublevel_rem (m : ℕ) (P_hi : ℝ → Prop) [DecidablePred P_hi]
    (hP : MeasurableSet {z | P_hi z}) (c₁ c₂ : ℝ) :
    MemLp (fun z : ℝ ↦ (if P_hi z then (1 : ℝ) else 0) - c₁ -
      (aeval z (hermite m) / (m.factorial : ℝ)) * c₂) 2 (gaussianReal 0 1) :=
  ((MemLp.of_bound (Measurable.ite hP measurable_const measurable_const).aestronglyMeasurable 1
    (Eventually.of_forall fun z ↦ by split_ifs <;> simp)).sub (memLp_const _)).sub
    (((memLp_two_hermite_gaussian m).const_mul (c₂ / (m.factorial : ℝ))).ae_eq
      (Eventually.of_forall fun z ↦ by ring))

private lemma measure_biUnion_abs_gt_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} {w : ι → ℝ} {η M : ℝ} (hη : 0 < η) (hM : 0 ≤ M)
    (hint : ∀ i ∈ s, Integrable (fun ω ↦ (f i ω) ^ 2) P)
    (hbnd : ∀ i ∈ s, ∫ ω, (f i ω) ^ 2 ∂P ≤ M * w i) (hsum : ∑ i ∈ s, w i ≤ 1) :
    P (⋃ i ∈ s, {ω | η < |f i ω|}) ≤ ENNReal.ofReal (M / η ^ 2) := by
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun i hi ↦
    measure_abs_gt_le_integral_sq (hint i hi) hη).trans ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
    div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∑ i ∈ s, (∫ ω, (f i ω) ^ 2 ∂P) / η ^ 2
      ≤ ∑ i ∈ s, (M * w i) / η ^ 2 :=
        Finset.sum_le_sum fun i hi ↦ div_le_div_of_nonneg_right (hbnd i hi) (sq_nonneg _)
    _ = (M / η ^ 2) * ∑ i ∈ s, w i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (M / η ^ 2) * 1 := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = M / η ^ 2 := mul_one _

private lemma measure_norm_empiricalHermiteRemainder_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ}
    (hX : IsStationaryCenteredGaussianSeq X P r) {G : ℝ → ℝ} {m : ℕ}
    (hGr : HasIndicatorHermiteRank G m) {n K : ℕ} {ε M₀ M₁ : ℝ}
    (hε : 0 < ε) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hd_pos : 0 < hermitePartialSumScale r m n)
    (hdet : 2 * (n : ℝ) * (hermitePartialSumScale r m n)⁻¹ *
      (dehlingTaqquControl G hGr.measurable m ⊤ / (2 : ℝ) ^ K) < ε / 4)
    (hinc : ∀ x y : EReal, x ≤ y →
      ∫ ω, (empiricalHermiteRemainder X G hGr.measurable m (hermitePartialSumScale r m n) n ω y -
        empiricalHermiteRemainder X G hGr.measurable m (hermitePartialSumScale r m n) n ω x) ^ 2
        ∂P ≤ M₀ * (subordinatedCDF G y - subordinatedCDF G x))
    (hincL : ∀ i : ℕ,
      ∫ ω, (dyadicCellLeftIncrement (dehlingTaqquControl G hGr.measurable m)
        (empiricalHermiteRemainderShift X G hGr.measurable m
          (hermitePartialSumScale r m n) 0 n ω) K i) ^ 2 ∂P ≤
      M₁ * dyadicCellLeftIncrement (dehlingTaqquControl G hGr.measurable m)
        (subordinatedCDFCadlag G hGr.measurable) K i) :
    P {ω | ε < ‖empiricalHermiteRemainder X G hGr.measurable m
        (hermitePartialSumScale r m n) n ω‖} ≤
      ENNReal.ofReal ((16 / ε ^ 2) * M₀ * ((K : ℝ) * ((K : ℝ) + 2) ^ 4) +
        (16 / ε ^ 2) * M₁ +
        (64 * (dehlingTaqquControl G hGr.measurable m ⊤) ^ 2 / ε ^ 2) * ((2 : ℝ) ^ K)⁻¹ ^ 2) := by
  have := hX.isProbabilityMeasure
  let Λ := dehlingTaqquControl G hGr.measurable m
  have hΛ_mono := dehlingTaqquControl_mono G hGr.measurable m
  have hΛ_bot := dehlingTaqquControl_bot G hGr.measurable m
  have hΛ_top_pos := dehlingTaqquControl_top_pos G hGr.measurable m
  set d := hermitePartialSumScale r m n
  set S : Ω → CadlagEReal := empiricalHermiteRemainder X G hGr.measurable m d n
  have hS_pt : ∀ t : EReal, MemLp (fun ω ↦ S ω t) 2 P := fun t ↦ by
    have hf := memLp_sublevel_rem m _ (measurableSet_sublevel_le hGr.measurable t)
      (subordinatedCDF G t) (hermiteCompanionFun G m t)
    simpa only [S, empiricalHermiteRemainder_apply] using
      (memLp_finset_sum_two (Finset.range n) fun i _ ↦ hX.memLp_two_comp hf i).const_mul d⁻¹
  have hS_inc_int : ∀ i, Integrable (fun ω ↦ (dyadicCellLeftIncrement Λ (S ω) K i) ^ 2) P :=
    fun i ↦ by
      by_cases hlt : dyadicQuantileEReal Λ K i < dyadicQuantileEReal Λ K (i + 1)
      · set a := dyadicQuantileEReal Λ K i; set b := dyadicQuantileEReal Λ K (i + 1)
        have hf := (memLp_sublevel_rem m _ (measurableSet_sublevel_lt hGr.measurable b)
          ((subordinatedCDFCadlag G hGr.measurable).leftLim b)
          ((hermiteCompanion G hGr.measurable m).leftLim b)).sub
          (memLp_sublevel_rem m _ (measurableSet_sublevel_le hGr.measurable a)
            (subordinatedCDF G a) (hermiteCompanionFun G m a))
        refine (((memLp_finset_sum_two (Finset.range n) fun j _ ↦
          hX.memLp_two_comp hf j).const_mul d⁻¹).ae_eq (Eventually.of_forall fun ω ↦ ?_))
          |>.integrable_sq
        rw [dyadicCellLeftIncrement_of_lt _ _ hlt]; dsimp only [S]
        rw [empiricalHermiteRemainder_def, empiricalHermiteRemainderShift_leftLim,
          empiricalHermiteRemainderShift_apply, ← mul_sub, ← Finset.sum_sub_distrib]
        simp only [zero_add, a, b, Pi.sub_apply]
      · simp [dyadicCellLeftIncrement_of_ge _ _ (not_lt.mp hlt)]
  set E₁ : Set Ω := ⋃ k ∈ Finset.range K, ⋃ j ∈ Finset.range (2 ^ k),
    {ω | ε / (4 * ((k : ℝ) + 2) ^ 2) < |S ω (dyadicQuantileEReal Λ (k + 1) (2 * j + 1)) -
      S ω (dyadicQuantileEReal Λ (k + 1) (2 * j))|}
  set E₂ : Set Ω := ⋃ i ∈ Finset.range (2 ^ K), {ω | ε / 4 < |dyadicCellLeftIncrement Λ (S ω) K i|}
  set E₃ : Set Ω := {ω | ε / 4 < d⁻¹ *
    |∑ j ∈ Finset.range n, aeval (X j ω) (hermite m)| * (2 * (Λ ⊤ / (2 : ℝ) ^ K))}
  have hsub : {ω | ε < ‖S ω‖} ⊆ E₁ ∪ E₂ ∪ E₃ := fun ω hω ↦ by
    by_contra hnot
    have h1 : ∀ k ∈ Finset.range K, ∀ j ∈ Finset.range (2 ^ k),
        |S ω (dyadicQuantileEReal Λ (k + 1) (2 * j + 1)) -
          S ω (dyadicQuantileEReal Λ (k + 1) (2 * j))| ≤ ε / (4 * ((k : ℝ) + 2) ^ 2) :=
      fun k hk j hj ↦ not_lt.mp fun hlt ↦
        hnot (Or.inl (Or.inl (mem_biUnion hk (mem_biUnion hj hlt))))
    have h2 : ∀ i ∈ Finset.range (2 ^ K), |dyadicCellLeftIncrement Λ (S ω) K i| ≤ ε / 4 :=
      fun i hi ↦ not_lt.mp fun hlt ↦ hnot (Or.inl (Or.inr (mem_biUnion hi hlt)))
    have h3 : d⁻¹ * |∑ j ∈ Finset.range n, aeval (X j ω) (hermite m)| *
        (2 * (Λ ⊤ / (2 : ℝ) ^ K)) ≤ ε / 4 := not_lt.mp fun hlt ↦ hnot (Or.inr hlt)
    have hch := norm_le_of_dyadicChaining (Λ := Λ) (f := S ω) hΛ_top_pos.le
      (empiricalHermiteRemainderShift_bot X G hGr.measurable m d 0 n ω)
      (empiricalHermiteRemainderShift_top X G hGr.measurable hGr.one_le d 0 n ω)
      K (by positivity : 0 ≤ 3 * ε / 4) (fun i hi x hx_ge hx_lt ↦ by
        have hosc := abs_empiricalHermiteRemainder_cell_osc_le X G hGr.measurable m hd_pos n K i
          ω hx_ge hx_lt
        have hcell := dyadicCellLeftIncrement_control_le hΛ_mono hΛ_bot hΛ_top_pos.le hi
        have hH_nn : 0 ≤ d⁻¹ * |∑ j ∈ Finset.range n, aeval (X j ω) (hermite m)| := by positivity
        linarith [h2 i (Finset.mem_range.mpr hi),
          mul_le_mul_of_nonneg_left hcell (show 0 ≤ 2 * (n : ℝ) * d⁻¹ by positivity),
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcell zero_le_two) hH_nn])
    have hsum1 : ∑ k ∈ Finset.range K,
        (Finset.range (2 ^ k)).sup' (Finset.nonempty_range_iff.mpr (Nat.two_pow_pos k).ne')
          (fun j ↦ |S ω (dyadicQuantileEReal Λ (k + 1) (2 * j + 1)) -
            S ω (dyadicQuantileEReal Λ (k + 1) (2 * j))|) < ε / 4 := by
      refine (Finset.sum_le_sum fun k hk ↦ Finset.sup'_le _ _ fun j hj ↦ h1 k hk j hj).trans_lt ?_
      rw [show ∑ k ∈ Finset.range K, ε / (4 * ((k : ℝ) + 2) ^ 2) =
          (ε / 4) * ∑ k ∈ Finset.range K, 1 / ((k : ℝ) + 2) ^ 2 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
          have hk : ((k : ℝ) + 2) ^ 2 ≠ 0 := by positivity
          field_simp [hk]]
      simpa only [mul_one] using
        mul_lt_mul_of_pos_left (sum_inv_sq_add_two_lt_one K) (by positivity)
    linarith [hω.out]
  have hP1 : P E₁ ≤ ENNReal.ofReal ((16 / ε ^ 2) * M₀ * ((K : ℝ) * ((K : ℝ) + 2) ^ 4)) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun k _ ↦
      measure_biUnion_abs_gt_le (Finset.range (2 ^ k)) (by positivity) hM₀
        (fun j _ ↦ ((hS_pt _).sub (hS_pt _)).integrable_sq)
        (fun j _ ↦ hinc _ _ (monotone_dyadicQuantileEReal Λ hΛ_top_pos.le (k + 1) (by omega)))
        (by
          refine (Finset.sum_le_sum (g := fun j ↦
              subordinatedCDF G (dyadicQuantileEReal Λ (k + 1) (2 * (j + 1))) -
                subordinatedCDF G (dyadicQuantileEReal Λ (k + 1) (2 * j))) fun j _ ↦
            sub_le_sub_right (subordinatedCDF_mono G
              (monotone_dyadicQuantileEReal Λ hΛ_top_pos.le (k + 1) (by omega))) _).trans_eq ?_
          rw [Finset.sum_range_sub (fun j ↦
              subordinatedCDF G (dyadicQuantileEReal Λ (k + 1) (2 * j))) (2 ^ k),
            ← pow_succ', dyadicQuantileEReal_two_pow, mul_zero, dyadicQuantileEReal_zero,
            subordinatedCDF_top, subordinatedCDF_bot, sub_zero])).trans ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity]; refine ENNReal.ofReal_le_ofReal ?_
    have hpow4 : ∑ k ∈ Finset.range K, ((k : ℝ) + 2) ^ 4 ≤ (K : ℝ) * ((K : ℝ) + 2) ^ 4 :=
      (Finset.sum_le_sum (g := fun _ ↦ ((K : ℝ) + 2) ^ 4) fun k hk ↦ pow_le_pow_left₀
        (by positivity) (by linarith [Nat.cast_le (α := ℝ).mpr (Finset.mem_range.mp hk).le]) 4)
        |>.trans_eq (by simp)
    rw [show ∑ k ∈ Finset.range K, M₀ / (ε / (4 * ((k : ℝ) + 2) ^ 2)) ^ 2 =
        (16 / ε ^ 2) * M₀ * ∑ k ∈ Finset.range K, ((k : ℝ) + 2) ^ 4 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by field_simp [hε.ne']; ring]
    exact mul_le_mul_of_nonneg_left hpow4 (by positivity)
  have hP2 : P E₂ ≤ ENNReal.ofReal ((16 / ε ^ 2) * M₁) :=
    (measure_biUnion_abs_gt_le (Finset.range (2 ^ K)) (by positivity) hM₁
      (fun i _ ↦ hS_inc_int i) (fun i _ ↦ hincL i) (by
        simpa only [subordinatedCDFCadlag_apply, subordinatedCDF_top, subordinatedCDF_bot, sub_zero]
          using sum_dyadicCellLeftIncrement_le hΛ_top_pos.le
            (subordinatedCDFCadlag_mono G hGr.measurable) K)).trans_eq
      (congrArg ENNReal.ofReal (by field_simp [hε.ne']; ring))
  have hP3 : P E₃ ≤ ENNReal.ofReal ((64 * (Λ ⊤) ^ 2 / ε ^ 2) * ((2 : ℝ) ^ K)⁻¹ ^ 2) := by
    let cH : ℝ := 2 * (Λ ⊤ / (2 : ℝ) ^ K); have hcH : 0 < cH := by positivity
    have hH_mem : MemLp (fun ω ↦ d⁻¹ * ∑ j ∈ Finset.range n, aeval (X j ω) (hermite m)) 2 P :=
      (memLp_finset_sum_two (Finset.range n) fun j _ ↦
        hX.memLp_two_comp (memLp_two_hermite_gaussian m) j).const_mul d⁻¹
    rw [show E₃ = {ω | (ε / (4 * cH)) <
        |d⁻¹ * ∑ j ∈ Finset.range n, aeval (X j ω) (hermite m)|} by
      ext ω; simp only [E₃, mem_ofPred_eq, abs_mul, abs_of_pos (inv_pos.mpr hd_pos)]
      rw [div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hcH),
        div_lt_iff₀ (by norm_num : (0 : ℝ) < 4)]; constructor <;> intro h <;> nlinarith]
    refine (measure_abs_gt_le_integral_sq hH_mem.integrable_sq (by positivity)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hvar : ∫ ω, (d⁻¹ * ∑ j ∈ Finset.range n, aeval (X j ω) (hermite m)) ^ 2 ∂P = 1 := by
      simp_rw [mul_pow, inv_pow]
      rw [integral_const_mul, hX.integral_sum_hermite_sq m n,
        ← hermitePartialSumScale_sq (hX.hermitePartialSumVar_nonneg m n),
        inv_mul_cancel₀ (sq_pos_of_pos hd_pos).ne']
    rw [hvar]; dsimp only [cH]; field_simp [hε.ne']; ring_nf; exact le_rfl
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add_left (measure_union_le _ _) _).trans
      ((add_le_add (add_le_add hP1 hP2) hP3).trans_eq
        (by rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]))))

private lemma tendsto_prob_norm_empiricalHermiteRemainder_gt_zero {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ} {D : ℝ} {L : ℝ → ℝ}
    (hX : IsLRDStationaryGaussianSeq X P r D L) {G : ℝ → ℝ} {m : ℕ}
    (hGr : HasIndicatorHermiteRank G m) (hmD : (m : ℝ) * D < 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P {ω | ε < ‖empiricalHermiteRemainder X G hGr.measurable m
        (hermitePartialSumScale r m n) n ω‖}) atTop (𝓝 0) := by
  obtain ⟨γ, hγ, C₀, hC₀, hinc⟩ := exists_integral_empiricalHermiteRemainder_sub_sq_le hX hGr hmD
  obtain ⟨γ', hγ', C₁, hC₁, hincL⟩ :=
    exists_integral_dyadicCellLeftIncrement_empiricalHermiteRemainderShift_sq_le hX hGr hmD
  let Λ := dehlingTaqquControl G hGr.measurable m
  have hΛ_top_pos := dehlingTaqquControl_top_pos G hGr.measurable m
  obtain ⟨c₁, hc₁, _, _, hsand⟩ := hX.exists_hermitePartialSumScale_rpow_sandwich hmD
    (show 0 < (1 - (m : ℝ) * D) / 4 by linarith)
  let α : ℝ := (m : ℝ) * D / 2 + (1 - (m : ℝ) * D) / 4 + 1 / 4
  have hα_pos : 0 < α := by
    have := div_nonneg (mul_nonneg (Nat.cast_nonneg m) hX.lrd.D_pos.le) zero_le_two
    dsimp only [α]; linarith
  choose K hK_ge hK_lt using fun n : ℕ ↦
    exists_pow_two_between (t := if n = 0 then 1 else (n : ℝ) ^ α) (by
      split_ifs with hn
      · exact le_rfl
      · exact Real.one_le_rpow (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) hα_pos.le)
  have hK_le : ∀ n : ℕ, 1 ≤ n →
      (K n : ℝ) ≤ (Real.log 2)⁻¹ * (Real.log 2 + α * Real.log (n : ℝ)) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlog := Real.log_lt_log (pow_pos two_pos _)
      (show (2 : ℝ) ^ K n < 2 * (n : ℝ) ^ α by simpa [Nat.one_le_iff_ne_zero.mp hn] using hK_lt n)
    rw [Real.log_pow, Real.log_mul two_ne_zero (Real.rpow_pos_of_pos hn_pos _).ne',
      Real.log_rpow hn_pos] at hlog
    exact ((le_div_iff₀ (Real.log_pos one_lt_two)).mpr (by linarith)).trans_eq (div_eq_inv_mul _ _)
  have h2K_inv : ∀ n : ℕ, 1 ≤ n → ((2 : ℝ) ^ (K n))⁻¹ ≤ (n : ℝ) ^ (-α) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [Real.rpow_neg hn_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos _)
      (by simpa [Nat.one_le_iff_ne_zero.mp hn] using hK_ge n)
  have hdet_zero : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) * (hermitePartialSumScale r m n)⁻¹ *
      (Λ ⊤ / (2 : ℝ) ^ (K n))) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ by
      have := hermitePartialSumScale_nonneg r m n; positivity) ?_
      (by simpa [mul_zero] using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop).const_mul (2 * Λ ⊤ / c₁))
    filter_upwards [eventually_ge_atTop 1, hsand,
      hX.lrd.eventually_hermitePartialSumScale_pos hmD] with n hn ⟨hlo, _⟩ _
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hd_inv : (hermitePartialSumScale r m n)⁻¹ ≤
        c₁⁻¹ * (n : ℝ) ^ (-(1 - (m : ℝ) * D / 2 - (1 - (m : ℝ) * D) / 4)) := by
      rw [Real.rpow_neg hn_pos.le, ← mul_inv]
      exact inv_anti₀ (mul_pos hc₁ (Real.rpow_pos_of_pos hn_pos _)) hlo
    calc 2 * (n : ℝ) * (hermitePartialSumScale r m n)⁻¹ * (Λ ⊤ / (2 : ℝ) ^ (K n))
        ≤ 2 * (n : ℝ) * (c₁⁻¹ * (n : ℝ) ^ (-(1 - (m : ℝ) * D / 2 - (1 - (m : ℝ) * D) / 4))) *
            (Λ ⊤ * (n : ℝ) ^ (-α)) := by rw [div_eq_mul_inv]; have := h2K_inv n hn; gcongr
      _ = (2 * Λ ⊤ / c₁) * ((n : ℝ) ^ (1 : ℝ) *
            (n : ℝ) ^ (-(1 - (m : ℝ) * D / 2 - (1 - (m : ℝ) * D) / 4)) * (n : ℝ) ^ (-α)) := by
          rw [Real.rpow_one]; ring
      _ = (2 * Λ ⊤ / c₁) * (n : ℝ) ^ (-(4⁻¹ : ℝ)) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 2; dsimp only [α]; ring
  have hB_zero : Tendsto (fun n : ℕ ↦
      (16 / ε ^ 2) * (C₀ * (n : ℝ) ^ (-γ)) * ((K n : ℝ) * ((K n : ℝ) + 2) ^ 4) +
      (16 / ε ^ 2) * (C₁ * (n : ℝ) ^ (-γ')) + (64 * (Λ ⊤) ^ 2 / ε ^ 2) * ((2 : ℝ) ^ (K n))⁻¹ ^ 2)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (16 / ε ^ 2) * (C₀ * (n : ℝ) ^ (-γ)) *
        ((K n : ℝ) * ((K n : ℝ) + 2) ^ 4)) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
        (by simpa [mul_zero] using
          (tendsto_rpow_neg_mul_log_poly_zero (α := α) hγ).const_mul ((16 / ε ^ 2) * C₀))
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hK1 := hK_le n hn
      have hmul : (K n : ℝ) * ((K n : ℝ) + 2) ^ 4 ≤
          (Real.log 2)⁻¹ * (Real.log 2 + α * Real.log (n : ℝ)) *
            ((Real.log 2)⁻¹ * (Real.log 2 + α * Real.log (n : ℝ)) + 2) ^ 4 :=
        mul_le_mul hK1 (pow_le_pow_left₀ (by positivity) (by linarith) 4)
          (by positivity) ((Nat.cast_nonneg _).trans hK1)
      linarith [mul_le_mul_of_nonneg_left hmul
        (show 0 ≤ (16 / ε ^ 2) * C₀ * (n : ℝ) ^ (-γ) by positivity)]
    have h2 : Tendsto (fun n : ℕ ↦ (16 / ε ^ 2) * (C₁ * (n : ℝ) ^ (-γ'))) atTop (𝓝 0) := by
      have h2' := ((tendsto_rpow_neg_atTop hγ').comp tendsto_natCast_atTop_atTop).const_mul
        ((16 / ε ^ 2) * C₁)
      rw [mul_zero] at h2'; exact h2'.congr fun n ↦ by dsimp only [Function.comp_apply]; ring
    have h3 : Tendsto (fun n : ℕ ↦ (64 * (Λ ⊤) ^ 2 / ε ^ 2) * ((2 : ℝ) ^ (K n))⁻¹ ^ 2)
        atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
        (by simpa [mul_zero] using ((tendsto_rpow_neg_atTop (mul_pos two_pos hα_pos)).comp
          tendsto_natCast_atTop_atTop).const_mul (64 * (Λ ⊤) ^ 2 / ε ^ 2))
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) (h2K_inv n hn) 2).trans_eq
        (by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]; congr 1; ring)) (by positivity)
    simpa only [add_zero] using (h1.add h2).add h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hB_zero)
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_ge_atTop 1, hX.lrd.eventually_hermitePartialSumScale_pos hmD,
    hdet_zero.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))] with n hn hd_pos hdet
  exact measure_norm_empiricalHermiteRemainder_gt_le hX.stationary hGr hε (by positivity)
    (by positivity) hd_pos hdet (hinc n hn) (fun i ↦ hincL n hn 0 Λ (K n) i)

/-- **Dehling–Taqqu uniform empirical reduction in probability**: for an LRD stationary Gaussian
sequence and a measurable transform `G` of indicator Hermite rank `m` with `m * D < 1`, the
uniform norm `‖empiricalHermiteRemainder X G hG m (hermitePartialSumScale r m n) n ω‖`
converges to `0` in `P`-measure. -/
theorem tendstoInMeasure_norm_empiricalHermiteRemainder_zero {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ} {D : ℝ} {L : ℝ → ℝ}
    (hX : IsLRDStationaryGaussianSeq X P r D L) {G : ℝ → ℝ} {m : ℕ}
    (hGr : HasIndicatorHermiteRank G m) (hmD : (m : ℝ) * D < 1) :
    TendstoInMeasure P
      (fun n ω ↦ ‖empiricalHermiteRemainder X G hGr.measurable m
        (hermitePartialSumScale r m n) n ω‖)
      atTop (fun _ ↦ (0 : ℝ)) := by
  intro ε hε
  by_cases htop : ε = ⊤
  · subst htop; refine tendsto_const_nhds.congr fun n ↦ ?_
    symm; rw [show {ω : Ω | ⊤ ≤ edist ‖empiricalHermiteRemainder X G hGr.measurable m
      (hermitePartialSumScale r m n) n ω‖ 0} = ∅ by ext ω; simp, measure_empty]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_prob_norm_empiricalHermiteRemainder_gt_zero hX hGr hmD
        (half_pos (ENNReal.toReal_pos hε.ne' htop)))
      (fun _ ↦ bot_le) fun n ↦ measure_mono fun ω hω ↦ ?_
    simp only [mem_ofPred_eq, edist_dist, Real.dist_eq, sub_zero,
      abs_of_nonneg (norm_nonneg _)] at hω ⊢
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hω
    rw [ENNReal.toReal_ofReal (norm_nonneg _)] at hle
    linarith [ENNReal.toReal_pos hε.ne' htop]

/-- **Rank-1 functional central limit theorem for subordinated LRD empirical processes**: under
`IsLRDStationaryGaussianSeq X P r D L` and `HasIndicatorHermiteRank G 1`, if
`subordinatedEmpiricalProcess` is `P`-a.e. measurable into `CadlagEReal`, then its law converges
weakly in `ProbabilityMeasure CadlagEReal` to the law of `Z • hermiteCompanion G hG 1` for
`Z ~ gaussianReal 0 1`. -/
theorem tendsto_subordinatedEmpiricalProcess_rank_one {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ} {D : ℝ} {L : ℝ → ℝ}
    (hX : IsLRDStationaryGaussianSeq X P r D L) {G : ℝ → ℝ}
    (hGr : HasIndicatorHermiteRank G 1)
    (hW_meas : ∀ n, AEMeasurable (subordinatedEmpiricalProcess X G hGr.measurable
      (hermitePartialSumScale r 1 n) n) P) :
    let : IsProbabilityMeasure P := hX.stationary.isProbabilityMeasure
    Tendsto
      (fun n : ℕ ↦ P.toProbabilityMeasure.map
        (subordinatedEmpiricalProcess X G hGr.measurable (hermitePartialSumScale r 1 n) n))
      atTop
      (𝓝 ((gaussianReal 0 1).toProbabilityMeasure.map
        (fun z : ℝ ↦ z • hermiteCompanion G hGr.measurable 1))) := by
  have : IsProbabilityMeasure P := hX.stationary.isProbabilityMeasure
  have h1D : ((1 : ℕ) : ℝ) * D < 1 := by simpa using hX.lrd.D_lt_one
  let Y : ℕ → Ω → CadlagEReal := fun n ω ↦
    ((hermitePartialSumScale r 1 n)⁻¹ * ∑ i ∈ Finset.range n, X i ω) •
      hermiteCompanion G hGr.measurable 1
  let R := fun n ω ↦
    empiricalHermiteRemainder X G hGr.measurable 1 (hermitePartialSumScale r 1 n) n ω
  have hWR : ∀ n, subordinatedEmpiricalProcess X G hGr.measurable
      (hermitePartialSumScale r 1 n) n = fun ω ↦ Y n ω + R n ω := fun n ↦ by
    ext ω x; simpa [Y, R, hermite_one, aeval_X] using DFunLike.congr_fun
      (subordinatedEmpiricalProcess_eq_add_empiricalHermiteRemainder X G hGr.measurable 1
        (hermitePartialSumScale r 1 n) n ω) x
  have hsum_meas : ∀ n, AEMeasurable
      (fun ω ↦ (hermitePartialSumScale r 1 n)⁻¹ * ∑ i ∈ Finset.range n, X i ω) P := fun n ↦
    (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ ↦
      (hX.stationary.hasGaussianLaw_eval i).aemeasurable).const_mul _
  have hcont : Continuous (fun z : ℝ ↦ z • hermiteCompanion G hGr.measurable 1) := by
    simpa only [one_mul] using
      CadlagEReal.continuous_smul_line 1 (hermiteCompanion G hGr.measurable 1)
  have hY_lim : Tendsto (fun n ↦ P.toProbabilityMeasure.map (Y n)) atTop
      (𝓝 ((gaussianReal 0 1).toProbabilityMeasure.map
        (fun z : ℝ ↦ z • hermiteCompanion G hGr.measurable 1))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hX.lrd.eventually_hermitePartialSumScale_pos h1D] with n hd_pos
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure]
    have hmap_Z : P.map (fun ω ↦ (hermitePartialSumScale r 1 n)⁻¹ *
        ∑ i ∈ Finset.range n, X i ω) = gaussianReal 0 1 := by
      let s := hermitePartialSumScale r 1 n
      let L_clm : (Fin n → ℝ) →L[ℝ] ℝ :=
        s⁻¹ • ∑ i : Fin n, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
      have hgauss : HasGaussianLaw (fun ω ↦ s⁻¹ * ∑ i ∈ Finset.range n, X i ω) P :=
        ((hX.stationary.hasGaussianLaw_fin (k := n) (fun i ↦ i.val)).map L_clm).congr
          (Eventually.of_forall fun ω ↦ by
            simp only [Function.comp_apply, L_clm, smul_apply, sum_apply,
              ContinuousLinearMap.proj_apply, smul_eq_mul]
            rw [Fin.sum_univ_eq_sum_range (fun i ↦ X i ω) n])
      have hmean : ∫ ω, (s⁻¹ * ∑ i ∈ Finset.range n, X i ω) ∂P = 0 := by
        rw [integral_const_mul, integral_finsetSum (Finset.range n) fun i _ ↦
            (hX.stationary.hasGaussianLaw_eval i).integrable,
          Finset.sum_eq_zero fun i _ ↦ hX.stationary.integral_eq_zero i, mul_zero]
      have hvar : Var[fun ω ↦ s⁻¹ * ∑ i ∈ Finset.range n, X i ω; P] = 1 := by
        rw [variance_of_integral_eq_zero hgauss.aemeasurable hmean]; simp_rw [mul_pow, inv_pow]
        have hsq := hX.stationary.integral_sum_hermite_sq 1 n
        simp only [hermite_one, aeval_X] at hsq
        rw [integral_const_mul, hsq,
          ← hermitePartialSumScale_sq (hX.stationary.hermitePartialSumVar_nonneg 1 n),
          inv_mul_cancel₀ (sq_pos_of_pos hd_pos).ne']
      simpa only [s, hmean, hvar, Real.toNNReal_one] using hgauss.map_eq_gaussianReal
    rw [← hmap_Z, AEMeasurable.map_map_of_aemeasurable hcont.measurable.aemeasurable
      (hsum_meas n)]; rfl
  simp_rw [hWR]
  exact tendsto_map_add_of_tendsto_prob_norm_gt (μ := fun _ ↦ P.toProbabilityMeasure) (Y := Y)
    (R := R) (fun n ↦ hcont.measurable.comp_aemeasurable (hsum_meas n))
    (fun n ↦ hWR n ▸ hW_meas n) hY_lim fun δ hδ ↦ by
      have hprob := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (tendsto_prob_norm_empiricalHermiteRemainder_gt_zero hX hGr h1D hδ)
      rw [ENNReal.toReal_zero] at hprob; exact hprob

end DehlingTaqquBounds

end ProbabilityTheory
