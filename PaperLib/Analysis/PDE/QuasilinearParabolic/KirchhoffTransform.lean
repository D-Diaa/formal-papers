module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Integral Kirchhoff Transforms, Capillary Legendre Energy, and Monotone Graph Parametrizations

1D real-analytic infrastructure in standard Lean axioms for heterogeneous quasilinear parabolic
equations: integral Kirchhoff transforms `PaperLib.PDE.kirchhoffTransform`, extended inverse
compositions `PaperLib.PDE.kirchhoffCompInv`, $C^1$/Lipschitz quadratic-root transitions
`PaperLib.PDE.kirchhoffSqComp`, $1$-Lipschitz dominated transitions, secant/growth estimates and
one-sided counterexample, capillary pressure laws `PaperLib.PDE.IsCapillaryPressureLaw` with
Cavalieri–Tonelli right-inverse integrability and Legendre backward-Euler dissipation
`PaperLib.PDE.capillaryEnergy_sub_le`, and Brenner–Cancès monotone graph parametrizations.

## References

- H. W. Alt and S. Luckhaus, *Quasilinear elliptic-parabolic differential equations*, Math. Z.
  **183** (1983), no. 3, 311–341, `doi:10.1007/bf01176474`.
- G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  `doi:10.1142/3302`.
- H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  New York, 2010, `doi:10.1007/978-0-387-70914-7`.
- T. Roubíček, *Nonlinear Partial Differential Equations with Applications*, Springer, Basel,
  2012, `doi:10.1007/978-3-0348-0513-1`.
- S. Sturm, *Existence of weak solutions of doubly nonlinear parabolic equations*, J. Math. Anal.
  Appl. **455** (2017), no. 1, 842–863, `doi:10.1016/j.jmaa.2017.06.024`.
-/

public section

noncomputable section

namespace PaperLib.PDE

open Set Filter Topology MeasureTheory

private lemma loc_ii {ω : ℝ → ℝ} (h : LocallyIntegrable ω volume) (a b : ℝ) :
    IntervalIntegrable ω volume a b :=
  intervalIntegrable_iff.mpr ((h.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)

private lemma loc_iIoc {ω : ℝ → ℝ} (h : LocallyIntegrable ω volume) (a b : ℝ) :
    IntegrableOn ω (Ioc a b) :=
  (h.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self

/-! ### Integral Kirchhoff transform -/

section KirchhoffTransform

variable {ω : ℝ → ℝ}

/-- The **integral Kirchhoff transform** $\mathcal{K}_\omega(p) = \int_0^p \omega(a)\,da$. -/
def kirchhoffTransform (ω : ℝ → ℝ) (p : ℝ) : ℝ := ∫ a in (0 : ℝ)..p, ω a

/-- Unfolding formula for `kirchhoffTransform`. -/
theorem kirchhoffTransform_def (ω : ℝ → ℝ) (p : ℝ) :
    kirchhoffTransform ω p = ∫ a in (0 : ℝ)..p, ω a := by rfl

@[simp, grind =]
theorem kirchhoffTransform_zero (ω : ℝ → ℝ) : kirchhoffTransform ω 0 = 0 := by
  simp [kirchhoffTransform_def]

/-- Increment identity $\mathcal{K}_\omega(q) - \mathcal{K}_\omega(p) = \int_p^q \omega(a)\,da$. -/
theorem kirchhoffTransform_sub {p q : ℝ} (hp : IntervalIntegrable ω volume 0 p)
    (hq : IntervalIntegrable ω volume 0 q) :
    kirchhoffTransform ω q - kirchhoffTransform ω p = ∫ a in p..q, ω a :=
  intervalIntegral.integral_interval_sub_left hq hp

/-- Monotonicity of `kirchhoffTransform ω` for locally integrable nonnegative `ω`. -/
theorem monotone_kirchhoffTransform (hω_loc : LocallyIntegrable ω volume)
    (hω_nonneg : ∀ x, 0 ≤ ω x) : Monotone (kirchhoffTransform ω) := fun p q hpq ↦ by
  rw [← sub_nonneg, kirchhoffTransform_sub (loc_ii hω_loc 0 p) (loc_ii hω_loc 0 q)]
  exact intervalIntegral.integral_nonneg hpq fun x _ ↦ hω_nonneg x

/-- Strict monotonicity of `kirchhoffTransform ω` for locally integrable `ω > 0` (no continuity). -/
theorem strictMono_kirchhoffTransform (hω_loc : LocallyIntegrable ω volume)
    (hω_pos : ∀ x, 0 < ω x) : StrictMono (kirchhoffTransform ω) := fun p q hpq ↦ by
  rw [← sub_pos, kirchhoffTransform_sub (loc_ii hω_loc 0 p) (loc_ii hω_loc 0 q),
    intervalIntegral.integral_of_le hpq.le, setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun x ↦ (hω_pos x).le) (loc_iIoc hω_loc p q),
    show Function.support ω ∩ Ioc p q = Ioc p q from by ext x; simp [(hω_pos x).ne'],
    Real.volume_Ioc, ENNReal.ofReal_pos]; linarith

/-- Global `M`-Lipschitz continuity of `kirchhoffTransform ω` when `|ω x| ≤ M`. -/
theorem lipschitzWith_kirchhoffTransform {M : ℝ} (hω_loc : LocallyIntegrable ω volume)
    (hM : ∀ x, |ω x| ≤ M) : LipschitzWith (Real.toNNReal M) (kirchhoffTransform ω) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro q p
  rw [Real.dist_eq, Real.dist_eq, kirchhoffTransform_sub (loc_ii hω_loc 0 p) (loc_ii hω_loc 0 q),
    Real.coe_toNNReal M ((abs_nonneg (ω 0)).trans (hM 0)), ← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (a := p) (b := q)
    fun x _ ↦ by simpa only [Real.norm_eq_abs] using hM x

/-- Continuity of `kirchhoffTransform ω` for locally integrable `ω`. -/
theorem continuous_kirchhoffTransform (hω_loc : LocallyIntegrable ω volume) :
    Continuous (kirchhoffTransform ω) := intervalIntegral.continuous_primitive (loc_ii hω_loc) 0

/-- Pointwise derivative of `kirchhoffTransform ω` for continuous `ω`. -/
theorem hasDerivAt_kirchhoffTransform (hω : Continuous ω) (p : ℝ) :
    HasDerivAt (kirchhoffTransform ω) (ω p) p :=
  intervalIntegral.integral_hasDerivAt_right (hω.intervalIntegrable 0 p)
    (hω.stronglyMeasurableAtFilter volume (𝓝 p)) hω.continuousAt

/-- Global $C^1$ regularity of `kirchhoffTransform ω` for continuous `ω`. -/
theorem contDiff_kirchhoffTransform (hω : Continuous ω) : ContDiff ℝ 1 (kirchhoffTransform ω) :=
  contDiff_one_iff_deriv.mpr ⟨fun p ↦ (hasDerivAt_kirchhoffTransform hω p).differentiableAt, by
    simpa only [show deriv (kirchhoffTransform ω) = ω from
      funext fun p ↦ (hasDerivAt_kirchhoffTransform hω p).deriv] using hω⟩

/-- Left-tail limit $\lim_{p \to -\infty} \mathcal{K}_\omega(p) = -\int_{(-\infty, 0]} \omega$. -/
theorem tendsto_kirchhoffTransform_atBot (hω_int : IntegrableOn ω (Iic 0)) :
    Tendsto (kirchhoffTransform ω) atBot (𝓝 (-∫ a in Iic 0, ω a)) :=
  (intervalIntegral_tendsto_integral_Iic (0 : ℝ) hω_int tendsto_id).neg.congr fun p ↦ by
    simp only [id_eq, kirchhoffTransform_def, intervalIntegral.integral_symm p 0]

/-- Right-tail divergence $\lim_{p \to +\infty} \mathcal{K}_\omega(p) = +\infty$. -/
theorem tendsto_kirchhoffTransform_atTop {c : ℝ} (hω_loc : LocallyIntegrable ω volume)
    (hc : 0 < c) (hω_low : ∀ p ≥ 0, c ≤ ω p) : Tendsto (kirchhoffTransform ω) atTop atTop :=
  tendsto_atTop_mono' atTop (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with p hp
    simpa only [id_eq, kirchhoffTransform_def, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, mul_comm] using intervalIntegral.integral_mono_on hp intervalIntegrable_const
      (loc_ii hω_loc 0 p) fun a ha ↦ hω_low a ha.1) (tendsto_id.const_mul_atTop hc)

private lemma integrableOn_Iic_of_Iic0 (hω_loc : LocallyIntegrable ω volume)
    (hω_int : IntegrableOn ω (Iic 0)) (p : ℝ) : IntegrableOn ω (Iic p) := by
  rcases le_or_gt p 0 with hp | hp
  · exact hω_int.mono_set (Iic_subset_Iic.mpr hp)
  · rw [← Iic_union_Ioc_eq_Iic hp.le]; exact hω_int.union (loc_iIoc hω_loc 0 p)

private lemma kirchhoffTransform_add_integral_Iic (hω_loc : LocallyIntegrable ω volume)
    (hω_int : IntegrableOn ω (Iic 0)) (p : ℝ) :
    kirchhoffTransform ω p + ∫ a in Iic 0, ω a = ∫ a in Iic p, ω a := by
  rcases le_or_gt p 0 with hp | hp
  · have h := setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      (hω_int.mono_set (Iic_subset_Iic.mpr hp)) (loc_iIoc hω_loc p 0)
    rw [Iic_union_Ioc_eq_Iic hp] at h; rw [kirchhoffTransform_def,
      intervalIntegral.integral_symm p 0, intervalIntegral.integral_of_le hp]; linarith
  · have h := setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hω_int
      (loc_iIoc hω_loc 0 p)
    rw [Iic_union_Ioc_eq_Iic hp.le] at h
    rw [kirchhoffTransform_def, intervalIntegral.integral_of_le hp.le]; linarith

/-- Every value of `kirchhoffTransform ω` lies strictly above `-∫ a in Iic 0, ω a`. -/
theorem neg_integral_Iic_lt_kirchhoffTransform (hω_loc : LocallyIntegrable ω volume)
    (hω_pos : ∀ x, 0 < ω x) (hω_int : IntegrableOn ω (Iic 0)) (p : ℝ) :
    -∫ a in Iic 0, ω a < kirchhoffTransform ω p := by
  have htail : 0 < ∫ a in Iic p, ω a := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x ↦ (hω_pos x).le)
      (integrableOn_Iic_of_Iic0 hω_loc hω_int p),
      show Function.support ω ∩ Iic p = Iic p from by ext x; simp [(hω_pos x).ne'],
      Real.volume_Iic]; simp
  linarith [kirchhoffTransform_add_integral_Iic hω_loc hω_int p]

/-- Exact range of `kirchhoffTransform ω`: `Set.range (kirchhoffTransform ω) = Set.Ioi (-L)`. -/
theorem range_kirchhoffTransform {c : ℝ} (hω_loc : LocallyIntegrable ω volume)
    (hω_pos : ∀ x, 0 < ω x) (hω_int : IntegrableOn ω (Iic 0)) (hc : 0 < c)
    (hω_low : ∀ p ≥ 0, c ≤ ω p) :
    Set.range (kirchhoffTransform ω) = Set.Ioi (-∫ a in Iic 0, ω a) := by
  refine Subset.antisymm (fun _ ⟨p, hp⟩ ↦ hp ▸
    neg_integral_Iic_lt_kirchhoffTransform hω_loc hω_pos hω_int p) fun y hy ↦ ?_
  obtain ⟨p₁, hp₁⟩ := ((tendsto_kirchhoffTransform_atBot hω_int).eventually
    (eventually_lt_nhds hy)).exists
  obtain ⟨p₂, hp₂⟩ := ((tendsto_kirchhoffTransform_atTop hω_loc hc hω_low).eventually
    (eventually_gt_atTop y)).exists
  obtain ⟨p, _, hp⟩ := intermediate_value_Icc
    (by by_contra! h; linarith [(strictMono_kirchhoffTransform hω_loc hω_pos h).le])
    (continuous_kirchhoffTransform hω_loc).continuousOn ⟨hp₁.le, hp₂.le⟩
  exact ⟨p, hp⟩

end KirchhoffTransform

/-! ### Extended inverse compositions, quadratic-root composition, and dominated transition -/

section KirchhoffCompInv

variable {ω g : ℝ → ℝ}

/-- Extended inverse composition of `g` with `kirchhoffTransform ω`, taking `g (K_ω⁻¹ y)` for
`y > -∫ a in Iic 0, ω a` and `g_neg` for `y ≤ -∫ a in Iic 0, ω a`. -/
def kirchhoffCompInv (ω g : ℝ → ℝ) (g_neg y : ℝ) : ℝ :=
  if -∫ a in Iic 0, ω a < y then g (Function.invFun (kirchhoffTransform ω) y) else g_neg

/-- Unfolding formula for `kirchhoffCompInv`. -/
theorem kirchhoffCompInv_def (ω g : ℝ → ℝ) (g_neg y : ℝ) :
    kirchhoffCompInv ω g g_neg y =
      if -∫ a in Iic 0, ω a < y then g (Function.invFun (kirchhoffTransform ω) y) else g_neg := by
  rfl

@[simp, grind =]
theorem kirchhoffCompInv_of_le (ω g : ℝ → ℝ) (g_neg : ℝ) {y : ℝ}
    (hy : y ≤ -∫ a in Iic 0, ω a) : kirchhoffCompInv ω g g_neg y = g_neg := by
  simp [kirchhoffCompInv_def, not_lt.mpr hy]

/-- Evaluation of `kirchhoffCompInv` above `-∫ a in Iic 0, ω a`. -/
theorem kirchhoffCompInv_of_lt (ω g : ℝ → ℝ) (g_neg : ℝ) {y : ℝ}
    (hy : -∫ a in Iic 0, ω a < y) :
    kirchhoffCompInv ω g g_neg y = g (Function.invFun (kirchhoffTransform ω) y) := by
  dsimp [kirchhoffCompInv]; split_ifs; rfl

/-- On `kirchhoffTransform ω p`, `kirchhoffCompInv ω g g_neg` evaluates to `g p` for all `p`. -/
theorem kirchhoffCompInv_kirchhoffTransform (g : ℝ → ℝ) (g_neg : ℝ)
    (hω_loc : LocallyIntegrable ω volume) (hω_pos : ∀ x, 0 < ω x)
    (hω_int : IntegrableOn ω (Iic 0)) (p : ℝ) :
    kirchhoffCompInv ω g g_neg (kirchhoffTransform ω p) = g p := by
  rw [kirchhoffCompInv_of_lt ω g g_neg
      (neg_integral_Iic_lt_kirchhoffTransform hω_loc hω_pos hω_int p),
    Function.leftInverse_invFun (strictMono_kirchhoffTransform hω_loc hω_pos).injective p]

section Regularity
variable {c : ℝ} (hω_loc : LocallyIntegrable ω volume) (hω_pos : ∀ x, 0 < ω x)
  (hω_int : IntegrableOn ω (Iic 0)) (hc : 0 < c) (hω_low : ∀ p ≥ 0, c ≤ ω p)
include hω_loc hω_pos hω_int hc hω_low

private lemma invFun_k_spec {y : ℝ} (hy : -∫ a in Iic 0, ω a < y) :
    kirchhoffTransform ω (Function.invFun (kirchhoffTransform ω) y) = y :=
  Function.invFun_eq (Set.mem_range.mp <|
    (range_kirchhoffTransform hω_loc hω_pos hω_int hc hω_low).symm ▸ hy)

private lemma continuousAt_invFun_k {y₀ : ℝ} (hy₀ : -∫ a in Iic 0, ω a < y₀) :
    ContinuousAt (Function.invFun (kirchhoffTransform ω)) y₀ := by
  set p₀ := Function.invFun (kirchhoffTransform ω) y₀
  have hp₀ := invFun_k_spec hω_loc hω_pos hω_int hc hω_low hy₀
  have hmono := strictMono_kirchhoffTransform hω_loc hω_pos
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp <| Ioo_mem_nhds
    (hp₀ ▸ hmono (by linarith : p₀ - ε < p₀)) (hp₀ ▸ hmono (by linarith : p₀ < p₀ + ε))
  refine ⟨δ, hδ, fun {y} hy ↦ ?_⟩
  have hy_eq := invFun_k_spec hω_loc hω_pos hω_int hc hω_low
    ((neg_integral_Iic_lt_kirchhoffTransform hω_loc hω_pos hω_int (p₀ - ε)).trans (hsub hy).1)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hmono.lt_iff_lt.mp (hy_eq.symm ▸ (hsub hy).1)],
    by linarith [hmono.lt_iff_lt.mp (hy_eq.symm ▸ (hsub hy).2)]⟩

/-- Global continuity of `kirchhoffCompInv ω g g_neg` when `g` is continuous with limit `g_neg`. -/
theorem continuous_kirchhoffCompInv {g_neg : ℝ} (hg_cont : Continuous g)
    (hg_bot : Tendsto g atBot (𝓝 g_neg)) : Continuous (kirchhoffCompInv ω g g_neg) := by
  set L := ∫ a in Iic 0, ω a; rw [continuous_iff_continuousAt]; intro y
  rcases lt_trichotomy y (-L) with hy | rfl | hy
  · exact (continuousAt_const (y := g_neg)).congr <| by
      filter_upwards [Iio_mem_nhds hy] with z (hz : z < -L)
      exact (kirchhoffCompInv_of_le ω g g_neg hz.le).symm
  · have hgt : Tendsto (Function.invFun (kirchhoffTransform ω)) (𝓝[>] (-L)) atBot := by
      rw [tendsto_atBot]; intro M
      filter_upwards [Ioo_mem_nhdsGT
        (neg_integral_Iic_lt_kirchhoffTransform hω_loc hω_pos hω_int M)] with z hz
      exact ((strictMono_kirchhoffTransform hω_loc hω_pos).lt_iff_lt.mp
        ((invFun_k_spec hω_loc hω_pos hω_int hc hω_low hz.1).symm ▸ hz.2)).le
    rw [continuousAt_iff_continuous_left'_right', ContinuousWithinAt, ContinuousWithinAt,
      kirchhoffCompInv_of_le ω g g_neg le_rfl]
    refine ⟨tendsto_const_nhds.congr' ?_, (hg_bot.comp hgt).congr' ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with z (hz : z ∈ Iio (-L))
      exact (kirchhoffCompInv_of_le ω g g_neg hz.le).symm
    · filter_upwards [self_mem_nhdsWithin] with z (hz : -L < z)
      exact (kirchhoffCompInv_of_lt ω g g_neg hz).symm
  · exact (hg_cont.continuousAt.comp (continuousAt_invFun_k
      hω_loc hω_pos hω_int hc hω_low hy)).congr <| by
      filter_upwards [Ioi_mem_nhds hy] with z (hz : -L < z)
      exact (kirchhoffCompInv_of_lt ω g g_neg hz).symm

/-- Global monotonicity of `kirchhoffCompInv ω g g_neg` when `g` is monotone with limit `g_neg`. -/
theorem monotone_kirchhoffCompInv {g_neg : ℝ} (hg_mono : Monotone g)
    (hg_bot : Tendsto g atBot (𝓝 g_neg)) : Monotone (kirchhoffCompInv ω g g_neg) := by
  set L := ∫ a in Iic 0, ω a; intro y₁ y₂ hy₁₂
  by_cases h₂ : -L < y₂
  · rw [kirchhoffCompInv_of_lt ω g g_neg h₂]
    by_cases h₁ : -L < y₁
    · rw [kirchhoffCompInv_of_lt ω g g_neg h₁]
      refine hg_mono ((strictMono_kirchhoffTransform hω_loc hω_pos).le_iff_le.mp ?_)
      rwa [invFun_k_spec hω_loc hω_pos hω_int hc hω_low h₁,
        invFun_k_spec hω_loc hω_pos hω_int hc hω_low h₂]
    · rw [kirchhoffCompInv_of_le ω g g_neg (not_lt.mp h₁)]
      exact le_of_tendsto hg_bot (eventually_atBot.2 ⟨_, fun _ hq ↦ hg_mono hq⟩)
  · rw [kirchhoffCompInv_of_le ω g g_neg (hy₁₂.trans (not_lt.mp h₂)),
      kirchhoffCompInv_of_le ω g g_neg (not_lt.mp h₂)]

end Regularity

/-- Global uniform bound on `kirchhoffCompInv ω g g_neg` inherited from `|g p| ≤ C`. -/
theorem abs_kirchhoffCompInv_le {g_neg C : ℝ} (hg_bdd : ∀ p, |g p| ≤ C)
    (hg_bot : Tendsto g atBot (𝓝 g_neg)) (y : ℝ) : |kirchhoffCompInv ω g g_neg y| ≤ C := by
  have := le_of_tendsto hg_bot.abs (Eventually.of_forall hg_bdd)
  rw [kirchhoffCompInv_def]; split_ifs <;> simp_all

/-- Extended quadratic-root Kirchhoff transition $\Phi \circ \Theta^{-1}$ for
$\Theta = \mathcal{K}_\omega$ and $\Phi = \mathcal{K}_{\omega^2}$. -/
def kirchhoffSqComp (ω : ℝ → ℝ) : ℝ → ℝ :=
  kirchhoffCompInv ω (kirchhoffTransform (fun a ↦ (ω a) ^ 2)) (-∫ a in Iic 0, (ω a) ^ 2)

/-- Unfolding formula for `kirchhoffSqComp`. -/
theorem kirchhoffSqComp_def (ω : ℝ → ℝ) (y : ℝ) :
    kirchhoffSqComp ω y = kirchhoffCompInv ω (kirchhoffTransform (fun a ↦ (ω a) ^ 2))
      (-∫ a in Iic 0, (ω a) ^ 2) y := by rfl

/-- Left-tail integrability of $\omega^2$ from left-tail integrability and `0 ≤ ω ≤ M`. -/
theorem integrableOn_sq_Iic_of_bdd {M : ℝ} (hω_loc : LocallyIntegrable ω volume)
    (hω_nonneg : ∀ x, 0 ≤ ω x) (hω_bdd : ∀ x, ω x ≤ M) (hω_int : IntegrableOn ω (Iic 0)) :
    IntegrableOn (fun a ↦ (ω a) ^ 2) (Iic 0) :=
  (hω_int.const_mul M).mono' (hω_loc.aestronglyMeasurable.pow 2).restrict <|
    Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (ω x)), sq, mul_comm]
      exact mul_le_mul_of_nonneg_right (hω_bdd x) (hω_nonneg x)

/-- `kirchhoffSqComp ω (kirchhoffTransform ω p) = kirchhoffTransform (fun a ↦ (ω a) ^ 2) p`. -/
theorem kirchhoffSqComp_kirchhoffTransform (hω_loc : LocallyIntegrable ω volume)
    (hω_pos : ∀ x, 0 < ω x) (hω_int : IntegrableOn ω (Iic 0)) (p : ℝ) :
    kirchhoffSqComp ω (kirchhoffTransform ω p) = kirchhoffTransform (fun a ↦ (ω a) ^ 2) p :=
  kirchhoffCompInv_kirchhoffTransform _ _ hω_loc hω_pos hω_int p

section SqComp
variable {M c : ℝ} (hω_cont : Continuous ω) (hω_pos : ∀ x, 0 < ω x) (hω_bdd : ∀ x, ω x ≤ M)
  (hω_int : IntegrableOn ω (Iic 0)) (hc : 0 < c) (hω_low : ∀ p ≥ 0, c ≤ ω p)
  (hω_bot : Tendsto ω atBot (𝓝 0))
include hω_cont hω_pos hω_bdd hω_int hc hω_low hω_bot

/-- Global differentiability of `kirchhoffSqComp ω` with derivative `kirchhoffCompInv ω ω 0`. -/
theorem hasDerivAt_kirchhoffSqComp (y : ℝ) :
    HasDerivAt (kirchhoffSqComp ω) (kirchhoffCompInv ω ω 0 y) y := by
  set L := ∫ a in Iic 0, ω a; set L₂ := ∫ a in Iic 0, (ω a) ^ 2
  set F := kirchhoffSqComp ω; set f := kirchhoffCompInv ω ω 0
  have hω_loc : LocallyIntegrable ω volume := hω_cont.locallyIntegrable
  have hω2_cont : Continuous (fun a ↦ (ω a) ^ 2) := hω_cont.pow 2
  have hF_cont : Continuous F := continuous_kirchhoffCompInv hω_loc hω_pos hω_int hc hω_low
    (continuous_kirchhoffTransform hω2_cont.locallyIntegrable) (tendsto_kirchhoffTransform_atBot
      (integrableOn_sq_Iic_of_bdd hω_loc (fun x ↦ (hω_pos x).le) hω_bdd hω_int))
  have hf_cont : Continuous f :=
    continuous_kirchhoffCompInv hω_loc hω_pos hω_int hc hω_low hω_cont hω_bot
  have hd_ne : ∀ z ≠ -L, HasDerivAt F (f z) z := fun z hz ↦ by
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · rw [show f z = 0 from kirchhoffCompInv_of_le ω ω 0 hlt.le]
      exact (hasDerivAt_const z (-L₂)).congr_of_eventuallyEq <| by
        filter_upwards [Iio_mem_nhds hlt] with w hw; exact kirchhoffCompInv_of_le ω _ _ hw.le
    · set p := Function.invFun (kirchhoffTransform ω) z
      rw [show f z = ω p from kirchhoffCompInv_of_lt ω ω 0 hgt]
      refine (((hasDerivAt_kirchhoffTransform hω2_cont p).comp z
        (HasDerivAt.of_local_left_inverse
          (continuousAt_invFun_k hω_loc hω_pos hω_int hc hω_low hgt)
          (hasDerivAt_kirchhoffTransform hω_cont p) (hω_pos p).ne' <| by
            filter_upwards [Ioi_mem_nhds hgt] with w hw
            exact invFun_k_spec hω_loc hω_pos hω_int hc hω_low hw)).congr_deriv
        (by have := (hω_pos p).ne'; field_simp)).congr_of_eventuallyEq <| by
          filter_upwards [Ioi_mem_nhds hgt] with w hw
          exact kirchhoffCompInv_of_lt ω (kirchhoffTransform fun a ↦ (ω a) ^ 2) (-L₂) hw
  rcases ne_or_eq y (-L) with hy | rfl
  · exact hd_ne y hy
  · rw [hasDerivAt_iff_tendsto_slope, show f (-L) = 0 from kirchhoffCompInv_of_le ω ω 0 le_rfl,
      Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt ε hε
    refine ⟨δ, hδ, fun {z} hz hdist ↦ ?_⟩
    rcases lt_or_gt_of_ne (hz : z ≠ -L) with hlt | hgt
    · have hFz : F z = F (-L) := by
        dsimp only [F, kirchhoffSqComp]
        rw [kirchhoffCompInv_of_le ω _ _ hlt.le, kirchhoffCompInv_of_le ω _ _ le_rfl]
      simpa only [slope_def_field, hFz, sub_self, zero_div, dist_zero_right, norm_zero] using hε
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope F f hgt hF_cont.continuousOn
        fun x hx ↦ hd_ne x (by linarith [hx.1])
      rw [slope_def_field, ← hslope,
        show (0 : ℝ) = f (-L) from (kirchhoffCompInv_of_le ω ω 0 le_rfl).symm]
      refine hδ_ball ?_; rw [Real.dist_eq] at hdist ⊢
      rw [abs_of_pos (sub_pos.mpr hξ.1)]; rw [abs_of_pos (sub_pos.mpr hgt)] at hdist
      linarith [hξ.2]

/-- Global $C^1$ regularity of `kirchhoffSqComp ω`. -/
theorem contDiff_kirchhoffSqComp : ContDiff ℝ 1 (kirchhoffSqComp ω) := by
  have hd := hasDerivAt_kirchhoffSqComp hω_cont hω_pos hω_bdd hω_int hc hω_low hω_bot
  exact contDiff_one_iff_deriv.mpr ⟨fun y ↦ (hd y).differentiableAt, by
    rw [show deriv (kirchhoffSqComp ω) = kirchhoffCompInv ω ω 0 from funext fun y ↦ (hd y).deriv]
    exact continuous_kirchhoffCompInv hω_cont.locallyIntegrable hω_pos hω_int hc hω_low hω_cont
      hω_bot⟩

/-- Global `M`-Lipschitz continuity of `kirchhoffSqComp ω`. -/
theorem lipschitzWith_kirchhoffSqComp : LipschitzWith (Real.toNNReal M) (kirchhoffSqComp ω) := by
  have hd := hasDerivAt_kirchhoffSqComp hω_cont hω_pos hω_bdd hω_int hc hω_low hω_bot
  refine lipschitzWith_of_nnNorm_deriv_le (fun y ↦ (hd y).differentiableAt) fun y ↦ ?_
  rw [(hd y).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
    Real.coe_toNNReal M ((hω_pos 0).le.trans (hω_bdd 0))]
  exact abs_kirchhoffCompInv_le (fun p ↦ by rw [abs_of_pos (hω_pos p)]; exact hω_bdd p) hω_bot y

end SqComp

/-- Global $1$-Lipschitz continuity of the dominated Kirchhoff transition
$\mathcal{K}_{\omega_1} \circ \mathcal{K}_{\omega_2}^{-1}$ when $0 \le \omega_1 \le \omega_2$. -/
theorem lipschitzWith_kirchhoffCompInv_kirchhoffTransform {ω₁ ω₂ : ℝ → ℝ} {c₂ : ℝ}
    (hω₁_loc : LocallyIntegrable ω₁ volume) (hω₂_loc : LocallyIntegrable ω₂ volume)
    (hω₁_nonneg : ∀ p, 0 ≤ ω₁ p) (hω₂_pos : ∀ p, 0 < ω₂ p) (hle : ∀ p, ω₁ p ≤ ω₂ p)
    (hω₂_int : IntegrableOn ω₂ (Iic 0)) (hc₂ : 0 < c₂) (hω₂_low : ∀ p ≥ 0, c₂ ≤ ω₂ p) :
    LipschitzWith 1 (kirchhoffCompInv ω₂ (kirchhoffTransform ω₁) (-∫ a in Iic 0, ω₁ a)) := by
  have hω₁_int : IntegrableOn ω₁ (Iic 0) := hω₂_int.mono' hω₁_loc.aestronglyMeasurable.restrict <|
    Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hω₁_nonneg x)]; exact hle x
  set L₁ := ∫ a in Iic 0, ω₁ a; set L₂ := ∫ a in Iic 0, ω₂ a
  set H := kirchhoffCompInv ω₂ (kirchhoffTransform ω₁) (-L₁)
  have hmono_H : Monotone H := monotone_kirchhoffCompInv hω₂_loc hω₂_pos hω₂_int hc₂ hω₂_low
    (monotone_kirchhoffTransform hω₁_loc hω₁_nonneg) (tendsto_kirchhoffTransform_atBot hω₁_int)
  rw [lipschitzWith_iff_dist_le_mul]; intro y₂ y₁
  wlog hy : y₁ ≤ y₂ generalizing y₁ y₂
  · rw [dist_comm y₂ y₁, dist_comm (H y₂) (H y₁)]; exact this y₁ y₂ (le_of_not_ge hy)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr (hmono_H hy)), abs_of_nonneg (sub_nonneg.mpr hy)]
  by_cases hy₂ : -L₂ < y₂
  · set p₂ := Function.invFun (kirchhoffTransform ω₂) y₂
    have hp₂ := invFun_k_spec hω₂_loc hω₂_pos hω₂_int hc₂ hω₂_low hy₂
    have hH₂ : H y₂ = kirchhoffTransform ω₁ p₂ := kirchhoffCompInv_of_lt ω₂ _ (-L₁) hy₂
    by_cases hy₁ : -L₂ < y₁
    · set p₁ := Function.invFun (kirchhoffTransform ω₂) y₁
      have hp₁ := invFun_k_spec hω₂_loc hω₂_pos hω₂_int hc₂ hω₂_low hy₁
      rw [show H y₁ = kirchhoffTransform ω₁ p₁ from kirchhoffCompInv_of_lt ω₂ _ (-L₁) hy₁, hH₂,
        kirchhoffTransform_sub (loc_ii hω₁_loc 0 p₁) (loc_ii hω₁_loc 0 p₂), ← hp₁, ← hp₂,
        kirchhoffTransform_sub (loc_ii hω₂_loc 0 p₁) (loc_ii hω₂_loc 0 p₂)]
      exact intervalIntegral.integral_mono_on ((strictMono_kirchhoffTransform hω₂_loc
        hω₂_pos).le_iff_le.mp (hp₁.symm ▸ hp₂.symm ▸ hy)) (loc_ii hω₁_loc p₁ p₂)
        (loc_ii hω₂_loc p₁ p₂) fun a _ ↦ hle a
    · have hH₁ : H y₁ = -L₁ := kirchhoffCompInv_of_le ω₂ _ _ (not_lt.mp hy₁)
      have := setIntegral_mono_on (integrableOn_Iic_of_Iic0 hω₁_loc hω₁_int p₂)
        (integrableOn_Iic_of_Iic0 hω₂_loc hω₂_int p₂) measurableSet_Iic fun a _ ↦ hle a
      linarith [kirchhoffTransform_add_integral_Iic hω₁_loc hω₁_int p₂,
        kirchhoffTransform_add_integral_Iic hω₂_loc hω₂_int p₂, not_lt.mp hy₁]
  · rw [show H y₁ = -L₁ from kirchhoffCompInv_of_le ω₂ _ _ (hy.trans (not_lt.mp hy₂)),
      show H y₂ = -L₁ from kirchhoffCompInv_of_le ω₂ _ _ (not_lt.mp hy₂), sub_self]
    exact sub_nonneg.mpr hy

end KirchhoffCompInv

/-! ### Secant dissipation, two-sided linear growth, and one-sided counterexample -/

section SecantAndGrowth

/-- Max-mobility secant inequality: $(\mathcal{K}_\omega(q) - \mathcal{K}_\omega(p))^2
\le B(q-p)^2$ whenever $\omega(r)^2 \le B$ on `[[p, q]]`. -/
theorem sq_kirchhoffTransform_sub_le {ω : ℝ → ℝ} {p q B : ℝ}
    (hω_loc : LocallyIntegrable ω volume) (hω_nonneg : ∀ r, 0 ≤ ω r)
    (hB : ∀ r ∈ Set.uIcc p q, (ω r) ^ 2 ≤ B) :
    (kirchhoffTransform ω q - kirchhoffTransform ω p) ^ 2 ≤ B * (q - p) ^ 2 := by
  have hB0 : 0 ≤ B := (sq_nonneg (ω p)).trans (hB p Set.left_mem_uIcc)
  rw [kirchhoffTransform_sub (loc_ii hω_loc 0 p) (loc_ii hω_loc 0 q), ← sq_abs (∫ a in p..q, ω a)]
  have hnorm : |∫ a in p..q, ω a| ≤ Real.sqrt B * |q - p| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (a := p) (b := q) fun r hr ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hω_nonneg r)]
      exact Real.le_sqrt_of_sq_le (hB r (uIoc_subset_uIcc hr))
  exact (sq_le_sq' (by linarith [abs_nonneg (∫ a in p..q, ω a)]) hnorm).trans_eq
    (by rw [mul_pow, Real.sq_sqrt hB0, sq_abs])

/-- Two-sided linear growth comparison:
$|\mathcal{K}_{\omega_1}(p)| \le C (1 + |\mathcal{K}_{\omega_2}(p)|)$ for all $p \in \mathbb{R}$. -/
theorem exists_abs_kirchhoffTransform_le_mul_one_add {ω₁ ω₂ : ℝ → ℝ} {M₁ c₂ : ℝ}
    (hω₁_loc : LocallyIntegrable ω₁ volume) (hω₂_loc : LocallyIntegrable ω₂ volume)
    (hω₁_nonneg : ∀ p, 0 ≤ ω₁ p) (hω₂_nonneg : ∀ p, 0 ≤ ω₂ p)
    (hω₁_int : IntegrableOn ω₁ (Iic 0)) (hω₁_bdd : ∀ p ≥ 0, ω₁ p ≤ M₁)
    (hc₂ : 0 < c₂) (hω₂_low : ∀ p ≥ 0, c₂ ≤ ω₂ p) :
    ∃ C > 0, ∀ p : ℝ, |kirchhoffTransform ω₁ p| ≤ C * (1 + |kirchhoffTransform ω₂ p|) := by
  set L₁ := ∫ a in Iic 0, ω₁ a; set C := max 1 (max L₁ (M₁ / c₂))
  refine ⟨C, lt_of_lt_of_le one_pos (le_max_left _ _), fun p ↦ ?_⟩
  have hC1 : 1 ≤ C := le_max_left _ _
  rcases le_or_gt p 0 with hp | hp
  · have hneg : -kirchhoffTransform ω₁ p ≤ L₁ := by
      rw [kirchhoffTransform_def, intervalIntegral.integral_symm p 0, neg_neg,
        intervalIntegral.integral_of_le hp]
      exact setIntegral_mono_set hω₁_int (Eventually.of_forall hω₁_nonneg)
        Ioc_subset_Iic_self.eventuallySubset
    rw [abs_of_nonpos (by simpa only [kirchhoffTransform_zero] using
      monotone_kirchhoffTransform hω₁_loc hω₁_nonneg hp)]
    exact (hneg.trans ((le_max_left _ _).trans (le_max_right _ _))).trans
      (le_mul_of_one_le_right (by linarith) (le_add_of_nonneg_right (abs_nonneg _)))
  · have hk₁ : kirchhoffTransform ω₁ p ≤ M₁ * p := by
      simpa only [kirchhoffTransform_def, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
        mul_comm] using intervalIntegral.integral_mono_on hp.le (loc_ii hω₁_loc 0 p)
        intervalIntegrable_const fun a ha ↦ hω₁_bdd a ha.1
    have hk₂ : c₂ * p ≤ kirchhoffTransform ω₂ p := by
      simpa only [kirchhoffTransform_def, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
        mul_comm] using intervalIntegral.integral_mono_on hp.le intervalIntegrable_const
        (loc_ii hω₂_loc 0 p) fun a ha ↦ hω₂_low a ha.1
    rw [abs_of_nonneg (by simpa only [kirchhoffTransform_zero] using
        monotone_kirchhoffTransform hω₁_loc hω₁_nonneg hp.le),
      abs_of_nonneg (by simpa only [kirchhoffTransform_zero] using
        monotone_kirchhoffTransform hω₂_loc hω₂_nonneg hp.le)]
    calc kirchhoffTransform ω₁ p ≤ M₁ * p := hk₁
      _ = (M₁ / c₂) * (c₂ * p) := by field_simp
      _ ≤ C * kirchhoffTransform ω₂ p := mul_le_mul ((le_max_right _ _).trans (le_max_right _ _))
        hk₂ (mul_nonneg hc₂.le hp.le) (by linarith)
      _ ≤ C * (1 + kirchhoffTransform ω₂ p) := by nlinarith

/-- **One-sided sign counterexample**: continuous positive `ω₁, ω₂` with `ω₂ ≤ ω₁`, integrable on
`Iic 0`, constant `10` and `1` on `Ici 0`, with no `C` satisfying
`kirchhoffTransform ω₁ p ≤ C * (1 + kirchhoffTransform ω₂ p)` for all `p : ℝ`. -/
theorem not_exists_oneSided_kirchhoffTransform_bound :
    ∃ ω₁ ω₂ : ℝ → ℝ, Continuous ω₁ ∧ Continuous ω₂ ∧
      (∀ p, 0 < ω₂ p) ∧ (∀ p, ω₂ p ≤ ω₁ p) ∧
      IntegrableOn ω₁ (Iic 0) ∧ IntegrableOn ω₂ (Iic 0) ∧
      (∀ p ≥ 0, ω₁ p = 10) ∧ (∀ p ≥ 0, ω₂ p = 1) ∧
      ¬ ∃ C : ℝ, ∀ p : ℝ, kirchhoffTransform ω₁ p ≤ C * (1 + kirchhoffTransform ω₂ p) := by
  let ω₁ : ℝ → ℝ := fun p ↦ if p ≤ 0 then 9 * Real.exp p + Real.exp (p / 6) else 10
  let ω₂ : ℝ → ℝ := fun p ↦ if p ≤ 0 then Real.exp (p / 6) else 1
  have h6 : Continuous (fun p : ℝ ↦ Real.exp (p / 6)) :=
    Real.continuous_exp.comp (continuous_id.div_const 6)
  have hint6 : IntegrableOn (fun p : ℝ ↦ Real.exp (p / 6)) (Iic 0) :=
    (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1 / 6) 0).congr
      (ae_of_all _ fun x ↦ by simp [div_eq_inv_mul, mul_comm])
  refine ⟨ω₁, ω₂,
    continuous_if_le continuous_id continuous_const ((continuous_const.mul Real.continuous_exp).add
      h6).continuousOn continuous_const.continuousOn fun x hx ↦ by simp [hx]; norm_num,
    continuous_if_le continuous_id continuous_const h6.continuousOn continuous_const.continuousOn
      fun x hx ↦ by simp [hx],
    fun p ↦ by dsimp [ω₂]; split_ifs; exacts [Real.exp_pos _, one_pos],
    fun p ↦ by dsimp [ω₁, ω₂]; split_ifs; exacts [by linarith [Real.exp_pos p], by norm_num],
    (((integrableOn_exp_Iic 0).const_mul 9).add hint6).congr
      (ae_restrict_of_forall_mem measurableSet_Iic fun x (hx : x ≤ 0) ↦ by simp [ω₁, hx]),
    hint6.congr (ae_restrict_of_forall_mem measurableSet_Iic fun x (hx : x ≤ 0) ↦ by simp [ω₂, hx]),
    fun p hp ↦ by dsimp [ω₁]; split_ifs with h; exacts [by rw [le_antisymm h hp]; norm_num, rfl],
    fun p hp ↦ by dsimp [ω₂]; split_ifs with h; exacts [by rw [le_antisymm h hp]; norm_num, rfl],
    fun ⟨C, hC⟩ ↦ ?_⟩
  have hk_pos : ∀ (f : ℝ → ℝ) (v : ℝ), (∀ x > 0, f x = v) → kirchhoffTransform f 100 = 100 * v :=
    fun f v hf ↦ by
      rw [kirchhoffTransform_def, intervalIntegral.integral_congr_ae (g := fun _ ↦ v)
        (ae_of_all _ fun x hx ↦ by
          rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 100)] at hx; exact hf x hx.1)]
      simp [intervalIntegral.integral_const]
  have hC_ge : 9 < C := by
    have h := hC 100; rw [hk_pos ω₁ 10 (fun x hx ↦ by simp [ω₁, not_le.mpr hx]),
      hk_pos ω₂ 1 (fun x hx ↦ by simp [ω₂, not_le.mpr hx])] at h; linarith
  have hI6 : ∫ a in (-6 : ℝ)..0, Real.exp (a / 6) = 6 * (1 - Real.exp (-1)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ 6 * Real.exp (x / 6))
      (fun a _ ↦ (((hasDerivAt_id a).div_const 6).exp.const_mul 6).congr_deriv
        (by simp only [id_eq]; ring)) (h6.intervalIntegrable _ _)]; norm_num; ring
  have hk₂ : kirchhoffTransform ω₂ (-6) = 6 * Real.exp (-1) - 6 := by
    rw [kirchhoffTransform_def, intervalIntegral.integral_symm (-6) 0,
      intervalIntegral.integral_congr (g := fun a ↦ Real.exp (a / 6)) fun a ha ↦ by
        rw [uIcc_of_le (by norm_num : (-6 : ℝ) ≤ 0)] at ha; simp [ω₂, ha.2], hI6]; ring
  have hk₁ : kirchhoffTransform ω₁ (-6) = 9 * Real.exp (-6) + 6 * Real.exp (-1) - 15 := by
    rw [kirchhoffTransform_def, intervalIntegral.integral_symm (-6) 0,
      intervalIntegral.integral_congr (g := fun a ↦ 9 * Real.exp a + Real.exp (a / 6)) fun a ha ↦ by
        rw [uIcc_of_le (by norm_num : (-6 : ℝ) ≤ 0)] at ha; simp [ω₁, ha.2],
      intervalIntegral.integral_add ((Real.continuous_exp.intervalIntegrable _ _).const_mul 9)
        (h6.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      show ∫ a in (-6 : ℝ)..0, Real.exp a = 1 - Real.exp (-6) from by simp, hI6]; ring
  have hexp1 : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ two_pos (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  have hneg := hC (-6); rw [hk₁, hk₂] at hneg
  nlinarith [Real.exp_pos (-6 : ℝ), Real.exp_pos (-1 : ℝ)]

end SecantAndGrowth

/-! ### Capillary pressure laws, right-inverses, and Legendre energy dissipation -/

section CapillaryEnergy

variable {S : ℝ → ℝ} {pBar : ℝ}

/-- A **capillary pressure–saturation law** `S : ℝ → ℝ` with entry threshold `pBar ≤ 0`. -/
structure IsCapillaryPressureLaw (S : ℝ → ℝ) (pBar : ℝ) : Prop where
  pBar_nonpos : pBar ≤ 0
  continuous : Continuous S
  monotone : Monotone S
  strictMonoOn : StrictMonoOn S (Iic pBar)
  tendsto_atBot : Tendsto S atBot (𝓝 0)
  eq_one_of_ge : ∀ p, pBar ≤ p → S p = 1
  integrableOn_Iic : IntegrableOn S (Iic 0)

/-- Characterization of `IsCapillaryPressureLaw S pBar`. -/
@[grind =]
theorem isCapillaryPressureLaw_iff :
    IsCapillaryPressureLaw S pBar ↔
      pBar ≤ 0 ∧ Continuous S ∧ Monotone S ∧ StrictMonoOn S (Iic pBar) ∧
        Tendsto S atBot (𝓝 0) ∧ (∀ p, pBar ≤ p → S p = 1) ∧ IntegrableOn S (Iic 0) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩

namespace IsCapillaryPressureLaw

/-- Every value of a capillary pressure law is strictly positive. -/
theorem pos (hS : IsCapillaryPressureLaw S pBar) (p : ℝ) : 0 < S p := by
  have h0 : ∀ q, 0 ≤ S q := fun q ↦
    le_of_tendsto hS.tendsto_atBot (eventually_atBot.2 ⟨q, fun _ hr ↦ hS.monotone hr⟩)
  rcases le_or_gt p pBar with hp | hp
  · exact (h0 (p - 1)).trans_lt (hS.strictMonoOn (show p - 1 ≤ pBar by linarith) hp (by linarith))
  · rw [hS.eq_one_of_ge p hp.le]; exact one_pos

/-- Every value of a capillary pressure law is at most `1`. -/
theorem le_one (hS : IsCapillaryPressureLaw S pBar) (p : ℝ) : S p ≤ 1 := by
  rcases le_or_gt p pBar with hp | hp
  · simpa only [hS.eq_one_of_ge pBar le_rfl] using hS.monotone hp
  · rw [hS.eq_one_of_ge p hp.le]

/-- Every value of a capillary pressure law lies in `Set.Ioc 0 1`. -/
theorem mem_Ioc (hS : IsCapillaryPressureLaw S pBar) (p : ℝ) : S p ∈ Ioc 0 1 :=
  ⟨hS.pos p, hS.le_one p⟩

/-- A capillary pressure law maps `(-∞, pBar]` onto `(0, 1]`. -/
theorem image_Iic (hS : IsCapillaryPressureLaw S pBar) : S '' Iic pBar = Ioc 0 1 := by
  refine Subset.antisymm (fun _ ⟨p, _, hp⟩ ↦ hp ▸ hS.mem_Ioc p) fun s hs ↦ ?_
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · exact ⟨pBar, le_rfl, hS.eq_one_of_ge pBar le_rfl⟩
  · obtain ⟨q, hq⟩ := (hS.tendsto_atBot.eventually (eventually_lt_nhds hs.1)).exists
    obtain ⟨p, hp_mem, hp⟩ := intermediate_value_Icc
      (by by_contra! h; rw [hS.eq_one_of_ge q h.le] at hq; linarith)
      hS.continuous.continuousOn ⟨hq.le, (hS.eq_one_of_ge pBar le_rfl).symm ▸ hs.2⟩
    exact ⟨p, hp_mem.2, hp⟩

end IsCapillaryPressureLaw

/-- Right-inverse $\mathcal{S}^{-1}$ of `S` on `(0, 1]` into `(-∞, pBar]`, clamped to `pBar`. -/
def capillaryInv (S : ℝ → ℝ) (pBar s : ℝ) : ℝ :=
  if s ∈ Ioc 0 1 then Function.invFunOn S (Iic pBar) s else pBar

/-- Unfolding formula for `capillaryInv`. -/
theorem capillaryInv_def (S : ℝ → ℝ) (pBar s : ℝ) :
    capillaryInv S pBar s =
      if s ∈ Ioc 0 1 then Function.invFunOn S (Iic pBar) s else pBar := by rfl

/-- For `s ∈ (0, 1]`, `capillaryInv S pBar s` lies in `(-∞, pBar]`. -/
theorem capillaryInv_mem_Iic (hS : IsCapillaryPressureLaw S pBar) {s : ℝ} (hs : s ∈ Ioc 0 1) :
    capillaryInv S pBar s ∈ Iic pBar := by
  have h : s ∈ S '' Iic pBar := by rw [hS.image_Iic]; exact hs
  simp only [capillaryInv_def, hs, ↓reduceIte]; exact Function.invFunOn_mem h

/-- Right-inverse property `S (capillaryInv S pBar s) = s` for all `s ∈ (0, 1]`. -/
theorem apply_capillaryInv (hS : IsCapillaryPressureLaw S pBar) {s : ℝ} (hs : s ∈ Ioc 0 1) :
    S (capillaryInv S pBar s) = s := by
  have h : s ∈ S '' Iic pBar := by rw [hS.image_Iic]; exact hs
  simp only [capillaryInv_def, hs, ↓reduceIte]; exact Function.invFunOn_eq h

/-- Left-inverse property `capillaryInv S pBar (S p) = min p pBar` for all `p : ℝ`. -/
theorem capillaryInv_apply (hS : IsCapillaryPressureLaw S pBar) (p : ℝ) :
    capillaryInv S pBar (S p) = min p pBar := by
  rcases le_or_gt p pBar with hp | hp
  · rw [min_eq_left hp]
    exact hS.strictMonoOn.injOn (capillaryInv_mem_Iic hS (hS.mem_Ioc p)) hp
      (apply_capillaryInv hS (hS.mem_Ioc p))
  · rw [min_eq_right hp.le, hS.eq_one_of_ge p hp.le]
    exact hS.strictMonoOn.injOn (capillaryInv_mem_Iic hS ⟨one_pos, le_rfl⟩) le_rfl
      ((apply_capillaryInv hS ⟨one_pos, le_rfl⟩).trans (hS.eq_one_of_ge pBar le_rfl).symm)

@[simp, grind =]
theorem capillaryInv_one (hS : IsCapillaryPressureLaw S pBar) : capillaryInv S pBar 1 = pBar := by
  simpa only [hS.eq_one_of_ge pBar le_rfl, min_self] using capillaryInv_apply hS pBar

/-- Strict monotonicity of `capillaryInv S pBar` on `(0, 1]`. -/
theorem strictMonoOn_capillaryInv (hS : IsCapillaryPressureLaw S pBar) :
    StrictMonoOn (capillaryInv S pBar) (Ioc 0 1) := fun _ hs₁ _ hs₂ hlt ↦ by
  by_contra! hge
  have hle := hS.strictMonoOn.monotoneOn (capillaryInv_mem_Iic hS hs₂)
    (capillaryInv_mem_Iic hS hs₁) hge
  rw [apply_capillaryInv hS hs₂, apply_capillaryInv hS hs₁] at hle; linarith

/-- Continuity of `capillaryInv S pBar` on `(0, 1]`. -/
theorem continuousOn_capillaryInv (hS : IsCapillaryPressureLaw S pBar) :
    ContinuousOn (capillaryInv S pBar) (Ioc 0 1) := by
  intro s₀ hs₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  set p₀ := capillaryInv S pBar s₀; have hp₀ := capillaryInv_mem_Iic hS hs₀
  have hSp₀ := apply_capillaryInv hS hs₀
  have hinv_lt : ∀ {a b s : ℝ}, a ≤ pBar → b ≤ pBar → s ∈ Ioc 0 1 → S a < s →
      (s < S b → capillaryInv S pBar s < b) ∧ a < capillaryInv S pBar s := fun ha hb hs h1 ↦
    ⟨fun h2 ↦ by
      by_contra! h; have hm := hS.strictMonoOn.monotoneOn hb (capillaryInv_mem_Iic hS hs) h
      rw [apply_capillaryInv hS hs] at hm; linarith, by
      by_contra! h; have hm := hS.strictMonoOn.monotoneOn (capillaryInv_mem_Iic hS hs) ha h
      rw [apply_capillaryInv hS hs] at hm; linarith⟩
  rcases eq_or_lt_of_le hs₀.2 with rfl | hs₀_lt
  · have hlo : S (pBar - ε) < 1 := (hS.eq_one_of_ge pBar le_rfl) ▸
      hS.strictMonoOn (show pBar - ε ≤ pBar by linarith) le_rfl (by linarith)
    refine ⟨1 - S (pBar - ε), sub_pos.mpr hlo, fun {s} hs hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)] at hdist
    have h1 := (hinv_lt (show pBar - ε ≤ pBar by linarith) le_rfl hs (by linarith)).2
    dsimp only [p₀]; rw [capillaryInv_one hS, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith [(show capillaryInv S pBar s ≤ pBar from
      capillaryInv_mem_Iic hS hs)]⟩
  · have hp₀_lt : p₀ < pBar := by
      by_contra! h; rw [le_antisymm hp₀ h, hS.eq_one_of_ge pBar le_rfl] at hSp₀; linarith
    set δp := min ε (pBar - p₀)
    have hδp_pos : 0 < δp := lt_min hε (sub_pos.mpr hp₀_lt)
    have hδp_le : p₀ + δp ≤ pBar := by linarith [min_le_right ε (pBar - p₀)]
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp <| Ioo_mem_nhds
      (hSp₀ ▸ hS.strictMonoOn (show p₀ - δp ≤ pBar by linarith) hp₀ (by linarith))
      (hSp₀ ▸ hS.strictMonoOn hp₀ hδp_le (by linarith))
    refine ⟨δ, hδ, fun {s} hs hdist ↦ ?_⟩
    have ⟨h2, h1⟩ := hinv_lt (show p₀ - δp ≤ pBar by linarith) hδp_le hs (hsub hdist).1
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [min_le_left ε (pBar - p₀)],
      by linarith [min_le_left ε (pBar - p₀), h2 (hsub hdist).2]⟩

/-- Cavalieri–Tonelli integrability of `capillaryInv S pBar` on `(0, 1)`. -/
theorem integrableOn_capillaryInv_Ioo (hS : IsCapillaryPressureLaw S pBar) :
    IntegrableOn (capillaryInv S pBar) (Ioo 0 1) := by
  have hmeas_g : AEStronglyMeasurable (fun s ↦ pBar - capillaryInv S pBar s)
      (volume.restrict (Ioo 0 1)) :=
    (continuousOn_const.sub ((continuousOn_capillaryInv hS).mono
      Ioo_subset_Ioc_self)).aestronglyMeasurable measurableSet_Ioo
  set A : Set (ℝ × ℝ) := {q | q.1 < S q.2}
  have h_swap : ∫⁻ s in Ioo (0 : ℝ) 1, ∫⁻ p in Iic pBar, A.indicator (fun _ ↦ 1) (s, p) =
      ∫⁻ p in Iic pBar, ∫⁻ s in Ioo (0 : ℝ) 1, A.indicator (fun _ ↦ 1) (s, p) :=
    lintegral_lintegral_swap (measurable_const.indicator
      (measurableSet_lt measurable_fst (hS.continuous.measurable.comp measurable_snd))).aemeasurable
  have hlhs : ∫⁻ s in Ioo (0 : ℝ) 1, ∫⁻ p in Iic pBar, A.indicator (fun _ ↦ 1) (s, p) =
      ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (pBar - capillaryInv S pBar s) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hs' := Ioo_subset_Ioc_self hs
    have hset : Iic pBar ∩ {p | s < S p} = Ioc (capillaryInv S pBar s) pBar := by
      ext p; refine ⟨fun ⟨(hp : p ≤ pBar), (hlt : s < S p)⟩ ↦ ⟨?_, hp⟩, fun ⟨hlt, hp⟩ ↦ ⟨hp, ?_⟩⟩
      · by_contra! hle
        have hm := hS.strictMonoOn.monotoneOn hp (capillaryInv_mem_Iic hS hs') hle
        rw [apply_capillaryInv hS hs'] at hm; linarith
      · exact show s < S p from by
          simpa only [apply_capillaryInv hS hs'] using
            hS.strictMonoOn (capillaryInv_mem_Iic hS hs') hp hlt
    rw [show (fun p ↦ A.indicator (fun _ ↦ (1 : ENNReal)) (s, p)) =
        {p | s < S p}.indicator (fun _ ↦ 1) from by ext p; simp [A, Set.indicator_apply],
      lintegral_indicator (measurableSet_lt measurable_const hS.continuous.measurable),
      setLIntegral_one, Measure.restrict_apply' measurableSet_Iic, Set.inter_comm, hset,
      Real.volume_Ioc]
  have hrhs : ∫⁻ p in Iic pBar, ∫⁻ s in Ioo (0 : ℝ) 1, A.indicator (fun _ ↦ 1) (s, p) =
      ∫⁻ p in Iic pBar, ENNReal.ofReal (S p) := by
    refine setLIntegral_congr_fun measurableSet_Iic fun p _ ↦ ?_
    have hset : Ioo (0 : ℝ) 1 ∩ Iio (S p) = Ioo 0 (S p) := by
      ext s; exact ⟨fun ⟨hs, h⟩ ↦ ⟨hs.1, h⟩, fun ⟨h0, h⟩ ↦ ⟨⟨h0, h.trans_le (hS.le_one p)⟩, h⟩⟩
    rw [show (fun s ↦ A.indicator (fun _ ↦ (1 : ENNReal)) (s, p)) =
        (Iio (S p)).indicator (fun _ ↦ 1) from by ext s; simp [A, Set.indicator_apply],
      lintegral_indicator measurableSet_Iio, setLIntegral_one,
      Measure.restrict_apply' measurableSet_Ioo, Set.inter_comm, hset, Real.volume_Ioo, sub_zero]
  have hfin : ∫⁻ s in Ioo (0 : ℝ) 1, ‖pBar - capillaryInv S pBar s‖ₑ < ⊤ := by
    rw [setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sub_nonneg.mpr
          (capillaryInv_mem_Iic hS (Ioo_subset_Ioc_self hs)))],
      ← hlhs, h_swap, hrhs]
    exact lt_of_le_of_lt (setLIntegral_mono' measurableSet_Iic fun p _ ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (hS.pos p)])
      (hS.integrableOn_Iic.mono_set (Iic_subset_Iic.mpr hS.pBar_nonpos)).2
  have hint_diff : IntegrableOn (fun s ↦ pBar - capillaryInv S pBar s) (Ioo 0 1) := ⟨hmeas_g, hfin⟩
  exact ((integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ ↦ pBar) (Ioo 0 1)).sub
    hint_diff).congr_fun (fun s _ ↦ sub_sub_cancel pBar _) measurableSet_Ioo

private lemma ii_capInv_sub (hS : IsCapillaryPressureLaw S pBar) (pD : ℝ)
    {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    IntervalIntegrable (fun s ↦ capillaryInv S pBar s - pD) volume a b :=
  (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
    (integrableOn_capillaryInv_Ioo hS)).mono_set
      (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc ha hb)).sub intervalIntegrable_const

/-- Legendre-type **capillary energy density**:
$\mathcal{E}(s) = \varphi \int_{\mathcal{S}(p^{\mathrm{D}})}^{s}
(\mathcal{S}^{-1}(\varsigma) - p^{\mathrm{D}})\,d\varsigma$. -/
def capillaryEnergy (S : ℝ → ℝ) (pBar φ pD s : ℝ) : ℝ :=
  φ * ∫ a in S pD..s, (capillaryInv S pBar a - pD)

/-- Unfolding formula for `capillaryEnergy`. -/
theorem capillaryEnergy_def (S : ℝ → ℝ) (pBar φ pD s : ℝ) :
    capillaryEnergy S pBar φ pD s = φ * ∫ a in S pD..s, (capillaryInv S pBar a - pD) := by rfl

@[simp, grind =]
theorem capillaryEnergy_self (S : ℝ → ℝ) (pBar φ pD : ℝ) :
    capillaryEnergy S pBar φ pD (S pD) = 0 := by simp [capillaryEnergy_def]

/-- **Exact backward-Euler convexity dissipation inequality**:
$\mathcal{E}(\mathcal{S}(p)) - \mathcal{E}(s_{\mathrm{prev}}) \le
\varphi (\mathcal{S}(p) - s_{\mathrm{prev}})(p - p^{\mathrm{D}})$. -/
theorem capillaryEnergy_sub_le {φ pD p sPrev : ℝ} (hS : IsCapillaryPressureLaw S pBar)
    (hφ : 0 ≤ φ) (hs : sPrev ∈ Icc 0 1) :
    capillaryEnergy S pBar φ pD (S p) - capillaryEnergy S pBar φ pD sPrev ≤
      φ * (S p - sPrev) * (p - pD) := by
  have hS_Icc := Ioc_subset_Icc_self (hS.mem_Ioc pD)
  have hSp_Icc := Ioc_subset_Icc_self (hS.mem_Ioc p)
  have hsub := intervalIntegral.integral_interval_sub_left
    (ii_capInv_sub hS pD hS_Icc hSp_Icc) (ii_capInv_sub hS pD hS_Icc hs)
  have hint_le : ∫ a in sPrev..S p, (capillaryInv S pBar a - pD) ≤ (S p - sPrev) * (p - pD) := by
    rcases le_or_gt sPrev (S p) with hle | hlt
    · rw [intervalIntegral.integral_of_le hle]
      have hmono : ∫ a in Ioc sPrev (S p), (capillaryInv S pBar a - pD) ≤
          ∫ _ in Ioc sPrev (S p), (p - pD) :=
        setIntegral_mono_on (ii_capInv_sub hS pD hs hSp_Icc).1
          (integrableOn_const (by simp [Real.volume_Ioc])) measurableSet_Ioc fun a ha ↦ by
            have hinv := (strictMonoOn_capillaryInv hS).monotoneOn
              ⟨(hs.1 : 0 ≤ sPrev).trans_lt ha.1, ha.2.trans (hS.le_one p)⟩ (hS.mem_Ioc p) ha.2
            rw [capillaryInv_apply hS p] at hinv; linarith [min_le_left p pBar]
      refine hmono.trans_eq ?_
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hle), smul_eq_mul]
    · have hp_lt : p < pBar := by
        by_contra! hge; linarith [hlt.trans_le hs.2, hS.eq_one_of_ge p hge]
      rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg,
        intervalIntegral.integral_of_le hlt.le, show (fun a ↦ -(capillaryInv S pBar a - pD)) =
          (fun a ↦ pD - capillaryInv S pBar a) from by ext a; ring]
      have h0 : 0 < S p := hS.pos p
      have hmono : ∫ a in Ioc (S p) sPrev, (pD - capillaryInv S pBar a) ≤
          ∫ _ in Ioc (S p) sPrev, (pD - p) :=
        setIntegral_mono_on (((ii_capInv_sub hS pD hSp_Icc hs).1.neg).congr_fun
          (fun _ _ ↦ by dsimp only [Pi.neg_apply]; ring) measurableSet_Ioc)
          (integrableOn_const (by simp [Real.volume_Ioc])) measurableSet_Ioc fun a ha ↦ by
            have hinv := (strictMonoOn_capillaryInv hS).monotoneOn (hS.mem_Ioc p)
              ⟨lt_trans h0 ha.1, ha.2.trans hs.2⟩ ha.1.le
            rw [capillaryInv_apply hS p, min_eq_left hp_lt.le] at hinv; linarith
      refine hmono.trans_eq ?_
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hlt.le), smul_eq_mul]; ring
  rw [capillaryEnergy_def, capillaryEnergy_def, ← mul_sub, hsub, mul_assoc]
  exact mul_le_mul_of_nonneg_left hint_le hφ

/-- Nonnegativity of `capillaryEnergy S pBar φ pD s` for `φ ≥ 0` and `s ∈ [0, 1]`. -/
theorem capillaryEnergy_nonneg {φ pD s : ℝ} (hS : IsCapillaryPressureLaw S pBar) (hφ : 0 ≤ φ)
    (hs : s ∈ Icc 0 1) : 0 ≤ capillaryEnergy S pBar φ pD s := by
  have h := capillaryEnergy_sub_le (p := pD) (pD := pD) hS hφ hs
  rw [capillaryEnergy_self, sub_self, mul_zero] at h; linarith

/-- Explicit upper bound on `capillaryEnergy S pBar φ pD s` for `s ∈ [0, 1]`. -/
theorem capillaryEnergy_le {φ pD s : ℝ} (hS : IsCapillaryPressureLaw S pBar) (hs : s ∈ Icc 0 1) :
    capillaryEnergy S pBar φ pD s ≤
      |φ| * ((∫ a in Ioo 0 1, |capillaryInv S pBar a|) + |pD|) := by
  have hint_abs : IntegrableOn (fun a ↦ |capillaryInv S pBar a - pD|) (Ioo 0 1) :=
    ((integrableOn_capillaryInv_Ioo hS).sub (integrableOn_const (by simp))).abs
  have hIoc_le : ∀ {a b : ℝ}, a ≤ b → a ∈ Icc 0 1 → b ∈ Icc 0 1 →
      |∫ x in a..b, (capillaryInv S pBar x - pD)| ≤
        ∫ x in Ioo 0 1, |capillaryInv S pBar x - pD| := fun hab ha hb ↦ by
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans (by
      simpa only [Real.norm_eq_abs] using setIntegral_mono_set hint_abs
        (Eventually.of_forall fun _ ↦ abs_nonneg _) (Ioo_subset_Ioo ha.1 hb.2).eventuallySubset)
  have hbound : |∫ a in S pD..s, (capillaryInv S pBar a - pD)| ≤
      ∫ a in Ioo 0 1, |capillaryInv S pBar a - pD| := by
    have hS_Icc := Ioc_subset_Icc_self (hS.mem_Ioc pD)
    rcases le_total (S pD) s with hle | hle
    · exact hIoc_le hle hS_Icc hs
    · rw [intervalIntegral.integral_symm, abs_neg]; exact hIoc_le hle hs hS_Icc
  have htri : ∫ a in Ioo 0 1, |capillaryInv S pBar a - pD| ≤
      (∫ a in Ioo 0 1, |capillaryInv S pBar a|) + |pD| := by
    have h1 := (integrableOn_capillaryInv_Ioo hS).abs
    have h2 : IntegrableOn (fun _ : ℝ ↦ |pD|) (Ioo 0 1) := integrableOn_const (by simp)
    have hle := setIntegral_mono_on hint_abs (h1.add h2) measurableSet_Ioo fun a _ ↦
      abs_sub (capillaryInv S pBar a) pD
    have hadd := integral_add h1 h2
    have hc : ∫ _ in Ioo (0 : ℝ) 1, |pD| = |pD| := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioo]; norm_num
    dsimp only [Pi.add_apply] at hle hadd; linarith
  calc capillaryEnergy S pBar φ pD s ≤ |capillaryEnergy S pBar φ pD s| := le_abs_self _
    _ = |φ| * |∫ a in S pD..s, (capillaryInv S pBar a - pD)| := abs_mul _ _
    _ ≤ |φ| * ((∫ a in Ioo 0 1, |capillaryInv S pBar a|) + |pD|) :=
      mul_le_mul_of_nonneg_left (hbound.trans htri) (abs_nonneg φ)

/-- Existence of a uniform upper bound on `capillaryEnergy S pBar φ pD s` for `s ∈ [0, 1]`. -/
theorem exists_capillaryEnergy_le (hS : IsCapillaryPressureLaw S pBar) (φ pD : ℝ) :
    ∃ M ≥ 0, ∀ s ∈ Icc 0 1, capillaryEnergy S pBar φ pD s ≤ M :=
  ⟨|φ| * ((∫ a in Ioo 0 1, |capillaryInv S pBar a|) + |pD|),
    mul_nonneg (abs_nonneg φ) (add_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
      abs_nonneg _) (abs_nonneg pD)), fun _ hs ↦ capillaryEnergy_le hS hs⟩

end CapillaryEnergy

/-! ### Brenner–Cancès monotone graph parametrization and nontrivial witnesses -/

section BrennerCances

variable {S : ℝ → ℝ} {pBar pSw α : ℝ}

/-- Canonical bijection `I ≃ {(p, S p) | p : ℝ}` induced by a monotone switch parametrization. -/
def monotoneGraphEquiv (S : ℝ → ℝ) {I : Set ℝ} {pParam sParam : ℝ → ℝ}
    (hs_eq : ∀ τ ∈ I, sParam τ = S (pParam τ))
    (hstrict : StrictMonoOn (fun τ ↦ pParam τ + sParam τ) I)
    (hsurj : pParam '' I = Set.univ) : I ≃ {q : ℝ × ℝ // q.2 = S q.1} where
  toFun τ := ⟨(pParam τ.1, sParam τ.1), hs_eq τ.1 τ.2⟩
  invFun q :=
    have hmem : ∃ τ ∈ I, pParam τ = q.1.1 := by rw [← Set.mem_image, hsurj]; exact mem_univ _
    ⟨Classical.choose hmem, (Classical.choose_spec hmem).1⟩
  left_inv τ := by
    have hmem : ∃ τ' ∈ I, pParam τ' = pParam τ.1 := by rw [← Set.mem_image, hsurj]; exact mem_univ _
    have hspec := Classical.choose_spec hmem
    exact Subtype.ext (hstrict.injOn hspec.1 τ.2 (by rw [hs_eq _ hspec.1, hs_eq _ τ.2, hspec.2]))
  right_inv q := by
    have hmem : ∃ τ ∈ I, pParam τ = q.1.1 := by rw [← Set.mem_image, hsurj]; exact mem_univ _
    have hspec := Classical.choose_spec hmem
    refine Subtype.ext (Prod.ext hspec.2 ?_)
    change sParam (Classical.choose hmem) = q.1.2; rw [hs_eq _ hspec.1, hspec.2, q.2]

@[simp, grind =]
theorem monotoneGraphEquiv_apply (S : ℝ → ℝ) {I : Set ℝ} {pParam sParam : ℝ → ℝ}
    (hs_eq : ∀ τ ∈ I, sParam τ = S (pParam τ))
    (hstrict : StrictMonoOn (fun τ ↦ pParam τ + sParam τ) I)
    (hsurj : pParam '' I = Set.univ) (τ : I) :
    ((monotoneGraphEquiv S hs_eq hstrict hsurj τ : {q : ℝ × ℝ // q.2 = S q.1}) : ℝ × ℝ) =
      (pParam τ.1, sParam τ.1) := by rfl

/-- Explicit Brenner–Cancès switch pressure coordinate `𝔭(τ)` on `(0, +∞)`. -/
def brennerCancesP (S : ℝ → ℝ) (pBar pSw α τ : ℝ) : ℝ :=
  if τ ≤ S pSw then capillaryInv S pBar τ else pSw + (τ - S pSw) / α

/-- Explicit Brenner–Cancès switch saturation coordinate `𝔰(τ)` on `(0, +∞)`. -/
def brennerCancesS (S : ℝ → ℝ) (pSw α τ : ℝ) : ℝ :=
  if τ ≤ S pSw then τ else S (pSw + (τ - S pSw) / α)

/-- Unfolding formula for `brennerCancesP`. -/
theorem brennerCancesP_def (S : ℝ → ℝ) (pBar pSw α τ : ℝ) :
    brennerCancesP S pBar pSw α τ =
      if τ ≤ S pSw then capillaryInv S pBar τ else pSw + (τ - S pSw) / α := by rfl

/-- Unfolding formula for `brennerCancesS`. -/
theorem brennerCancesS_def (S : ℝ → ℝ) (pSw α τ : ℝ) :
    brennerCancesS S pSw α τ =
      if τ ≤ S pSw then τ else S (pSw + (τ - S pSw) / α) := by rfl

/-- Graph relation `brennerCancesS S pSw α τ = S (brennerCancesP S pBar pSw α τ)` on `(0, +∞)`. -/
theorem brennerCancesS_eq_comp (pBar α : ℝ) (hS : IsCapillaryPressureLaw S pBar) {τ : ℝ}
    (hτ : 0 < τ) : brennerCancesS S pSw α τ = S (brennerCancesP S pBar pSw α τ) := by
  rw [brennerCancesS_def, brennerCancesP_def]; split_ifs with hle
  exacts [(apply_capillaryInv hS ⟨hτ, hle.trans (hS.le_one pSw)⟩).symm, rfl]

/-- Strict monotonicity of `brennerCancesP` on `(0, +∞)` for `pSw ≤ pBar` and `α > 0`. -/
theorem strictMonoOn_brennerCancesP (hS : IsCapillaryPressureLaw S pBar) (hpSw : pSw ≤ pBar)
    (hα : 0 < α) : StrictMonoOn (brennerCancesP S pBar pSw α) (Ioi 0) := fun τ₁ hτ₁ τ₂ hτ₂ hlt ↦ by
  have hSw : capillaryInv S pBar (S pSw) = pSw := by
    rw [capillaryInv_apply hS pSw, min_eq_left hpSw]
  rw [brennerCancesP_def, brennerCancesP_def]; split_ifs with h₁ h₂ h₂
  · exact strictMonoOn_capillaryInv hS ⟨hτ₁, h₁.trans (hS.le_one pSw)⟩
      ⟨hτ₂, h₂.trans (hS.le_one pSw)⟩ hlt
  · have hle : capillaryInv S pBar τ₁ ≤ pSw := hSw ▸ (strictMonoOn_capillaryInv hS).monotoneOn
      ⟨hτ₁, h₁.trans (hS.le_one pSw)⟩ (hS.mem_Ioc pSw) h₁
    linarith [div_pos (sub_pos.mpr (not_le.mp h₂)) hα]
  · linarith [not_le.mp h₁]
  · linarith [div_lt_div_of_pos_right (sub_lt_sub_right hlt (S pSw)) hα]

/-- Strict monotonicity of `τ ↦ brennerCancesP τ + brennerCancesS τ` on `(0, +∞)`. -/
theorem strictMonoOn_brennerCancesP_add_brennerCancesS (hS : IsCapillaryPressureLaw S pBar)
    (hpSw : pSw ≤ pBar) (hα : 0 < α) :
    StrictMonoOn (fun τ ↦ brennerCancesP S pBar pSw α τ + brennerCancesS S pSw α τ) (Ioi 0) :=
  fun τ₁ hτ₁ τ₂ hτ₂ hlt ↦ by
    have hp := strictMonoOn_brennerCancesP hS hpSw hα hτ₁ hτ₂ hlt
    have hs : brennerCancesS S pSw α τ₁ ≤ brennerCancesS S pSw α τ₂ := by
      rw [brennerCancesS_eq_comp pBar α hS hτ₁, brennerCancesS_eq_comp pBar α hS hτ₂]
      exact hS.monotone hp.le
    linarith

/-- Continuity of `brennerCancesP` on `(0, +∞)` for `pSw ≤ pBar`. -/
theorem continuousOn_brennerCancesP (hS : IsCapillaryPressureLaw S pBar) (hpSw : pSw ≤ pBar) :
    ContinuousOn (brennerCancesP S pBar pSw α) (Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_if_le continuous_subtype_val continuous_const
    ((continuousOn_capillaryInv hS).comp continuous_subtype_val.continuousOn
      fun τ (h : τ.1 ≤ S pSw) ↦ ⟨τ.2, h.trans (hS.le_one pSw)⟩)
    (continuous_const.add
      ((continuous_subtype_val.sub continuous_const).div_const α)).continuousOn
    fun τ hτ ↦ by simp [hτ, capillaryInv_apply hS pSw, min_eq_left hpSw]

/-- Surjectivity of `brennerCancesP S pBar pSw α` from `(0, +∞)` onto `ℝ`. -/
theorem image_brennerCancesP_Ioi (hS : IsCapillaryPressureLaw S pBar) (hpSw : pSw ≤ pBar)
    (hα : 0 < α) : brennerCancesP S pBar pSw α '' Ioi 0 = Set.univ := by
  refine Subset.antisymm (subset_univ _) fun p _ ↦ ?_
  rcases le_or_gt p pSw with hp | hp
  · exact ⟨S p, hS.pos p, by simp only [brennerCancesP_def, hS.monotone hp, ↓reduceIte,
      capillaryInv_apply hS p, min_eq_left (hp.trans hpSw)]⟩
  · have hmul : 0 < α * (p - pSw) := mul_pos hα (sub_pos.mpr hp)
    refine ⟨S pSw + α * (p - pSw), lt_trans (hS.pos pSw) (by linarith), ?_⟩
    simp only [brennerCancesP_def, show ¬ S pSw + α * (p - pSw) ≤ S pSw by linarith, ↓reduceIte]
    field_simp; ring

/-- Explicit Brenner–Cancès switch bijection `(0, +∞) ≃ {(p, S p) | p : ℝ}`. -/
def brennerCancesGraphEquiv (hS : IsCapillaryPressureLaw S pBar) (hpSw : pSw ≤ pBar)
    (hα : 0 < α) : Ioi (0 : ℝ) ≃ {q : ℝ × ℝ // q.2 = S q.1} :=
  monotoneGraphEquiv S (fun _ hτ ↦ brennerCancesS_eq_comp pBar α hS hτ)
    (strictMonoOn_brennerCancesP_add_brennerCancesS hS hpSw hα)
    (image_brennerCancesP_Ioi hS hpSw hα)

/-- Exact $C^1$ matching of `brennerCancesP` at `S pSw` when `HasDerivAt S α pSw` (`α > 0`). -/
theorem hasDerivAt_brennerCancesP_switch (hS : IsCapillaryPressureLaw S pBar) (hpSw : pSw < pBar)
    (hα : 0 < α) (hS_deriv : HasDerivAt S α pSw) :
    HasDerivAt (brennerCancesP S pBar pSw α) α⁻¹ (S pSw) := by
  have hlt1 : S pSw < 1 :=
    (hS.strictMonoOn hpSw.le le_rfl hpSw).trans_eq (hS.eq_one_of_ge pBar le_rfl)
  have hP0 : capillaryInv S pBar (S pSw) = pSw := by
    rw [capillaryInv_apply hS pSw, min_eq_left hpSw.le]
  have hinv := HasDerivAt.of_local_left_inverse
    ((continuousOn_capillaryInv hS).continuousAt (Ioc_mem_nhds (hS.pos pSw) hlt1))
    (hP0.symm ▸ hS_deriv) hα.ne' <| by
      filter_upwards [Ioo_mem_nhds (hS.pos pSw) hlt1] with y hy
      exact apply_capillaryInv hS (Ioo_subset_Ioc_self hy)
  have hlin : HasDerivAt (fun τ ↦ pSw + (τ - S pSw) / α) α⁻¹ (S pSw) :=
    ((((hasDerivAt_id (S pSw)).sub_const (S pSw)).div_const α).const_add pSw).congr_deriv
      (by simp [one_div])
  rw [hasDerivAt_iff_tendsto_slope, show ({S pSw}ᶜ : Set ℝ) = Iio (S pSw) ∪ Ioi (S pSw) from
    Iio_union_Ioi.symm, nhdsWithin_union, tendsto_sup]
  refine ⟨(hasDerivAt_iff_tendsto_slope.mp hinv |>.mono_left
      (nhdsWithin_mono _ fun τ (h : τ ∈ Iio (S pSw)) ↦ h.ne)).congr' ?_,
    (hasDerivAt_iff_tendsto_slope.mp hlin |>.mono_left
      (nhdsWithin_mono _ fun τ (h : τ ∈ Ioi (S pSw)) ↦ h.ne')).congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ < S pSw)
    simp only [slope, vsub_eq_sub, smul_eq_mul, brennerCancesP_def, hτ.le, le_rfl, ↓reduceIte]
  · filter_upwards [self_mem_nhdsWithin] with τ (hτ : S pSw < τ)
    simp only [slope, vsub_eq_sub, smul_eq_mul, brennerCancesP_def, not_le.mpr hτ, le_rfl,
      ↓reduceIte, hP0, sub_self, zero_div, add_zero]

/-- Exact $C^1$ matching of `brennerCancesS` at `S pSw` with unit slope `1`. -/
theorem hasDerivAt_brennerCancesS_switch (hS : IsCapillaryPressureLaw S pBar) (hpSw : pSw < pBar)
    (hα : 0 < α) (hS_deriv : HasDerivAt S α pSw) :
    HasDerivAt (brennerCancesS S pSw α) 1 (S pSw) := by
  have hP0 : brennerCancesP S pBar pSw α (S pSw) = pSw := by
    simp only [brennerCancesP_def, le_rfl, ↓reduceIte, capillaryInv_apply hS pSw,
      min_eq_left hpSw.le]
  refine ((HasDerivAt.comp (S pSw) (hP0.symm ▸ hS_deriv)
    (hasDerivAt_brennerCancesP_switch hS hpSw hα hS_deriv)).congr_deriv
    (mul_inv_cancel₀ hα.ne')).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (hS.pos pSw)] with τ hτ
  exact brennerCancesS_eq_comp pBar α hS hτ

/-- Concrete exponential capillary-pressure law $S_{\exp}(p) = \min(e^p, 1)$. -/
def expCapillaryLaw (p : ℝ) : ℝ := if p ≤ 0 then Real.exp p else 1

/-- Unfolding formula for `expCapillaryLaw`. -/
theorem expCapillaryLaw_def (p : ℝ) :
    expCapillaryLaw p = if p ≤ 0 then Real.exp p else 1 := by rfl

/-- `expCapillaryLaw` satisfies `IsCapillaryPressureLaw expCapillaryLaw 0`. -/
theorem isCapillaryPressureLaw_expCapillaryLaw : IsCapillaryPressureLaw expCapillaryLaw 0 where
  pBar_nonpos := le_rfl
  continuous := continuous_if_le continuous_id continuous_const Real.continuous_exp.continuousOn
    continuous_const.continuousOn fun x hx ↦ by simp [hx]
  monotone p q hpq := by
    dsimp only [expCapillaryLaw]; split_ifs with hp hq hq
    exacts [Real.exp_le_exp.mpr hpq, Real.exp_le_one_iff.mpr hp, by linarith, le_rfl]
  strictMonoOn p _ q (hq : q ≤ 0) hpq := by
    simp only [expCapillaryLaw, hpq.le.trans hq, hq, ↓reduceIte, Real.exp_lt_exp, hpq]
  tendsto_atBot := Real.tendsto_exp_atBot.congr' <| by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with p hp; simp [expCapillaryLaw, hp]
  eq_one_of_ge p hp := by
    dsimp only [expCapillaryLaw]; split_ifs with h
    exacts [by rw [le_antisymm h hp, Real.exp_zero], rfl]
  integrableOn_Iic := (integrableOn_exp_Iic 0).congr
    (ae_restrict_of_forall_mem measurableSet_Iic fun x (hx : x ≤ 0) ↦ by simp [expCapillaryLaw, hx])

/-- Active `[Nontrivial]` witness realizing the full Kirchhoff, quadratic-root $C^1$/Lipschitz,
and capillary energy dissipation pipeline on `expCapillaryLaw`. -/
private theorem exists_nontrivial_kirchhoffSqComp_witness :
    ∃ ω : ℝ → ℝ, IsCapillaryPressureLaw ω 0 ∧ ContDiff ℝ 1 (kirchhoffSqComp ω) ∧
      LipschitzWith 1 (kirchhoffSqComp ω) ∧
      (∀ sPrev ∈ Icc 0 1, ∀ p,
        capillaryEnergy ω 0 1 0 (ω p) - capillaryEnergy ω 0 1 0 sPrev ≤
          1 * (ω p - sPrev) * (p - 0)) := by
  have hS := isCapillaryPressureLaw_expCapillaryLaw
  exact ⟨expCapillaryLaw, hS,
    contDiff_kirchhoffSqComp hS.continuous hS.pos hS.le_one hS.integrableOn_Iic
      one_pos (fun p hp ↦ (hS.eq_one_of_ge p hp).ge) hS.tendsto_atBot,
    by simpa only [Real.toNNReal_one] using
      lipschitzWith_kirchhoffSqComp hS.continuous hS.pos hS.le_one hS.integrableOn_Iic
        one_pos (fun p hp ↦ (hS.eq_one_of_ge p hp).ge) hS.tendsto_atBot,
    fun sPrev hs p ↦ capillaryEnergy_sub_le hS zero_le_one hs⟩

/-- Negative witness: the constant law `1` is not a capillary pressure law. -/
theorem not_isCapillaryPressureLaw_const_one : ¬ IsCapillaryPressureLaw (fun _ ↦ 1) 0 := fun h ↦ by
  have hlim : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h.tendsto_atBot
  norm_num at hlim

/-- Negative witness: `kirchhoffTransform 0` is not strictly monotone. -/
theorem not_strictMono_kirchhoffTransform_zero : ¬ StrictMono (kirchhoffTransform 0) := fun h ↦ by
  have := h zero_lt_one; simp [kirchhoffTransform_def] at this

end BrennerCances

end PaperLib.PDE
