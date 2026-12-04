module

public import PaperLib.MeasureTheory.Geometric.MetricCurrent.ChainRule
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Convolution

/-!
# Smooth Bump Mollification, Convolution Interchange, and Sharp Mass Bounds

This module constructs smooth symmetric bump mollifiers on $(\mathbb{R}^d, \|\cdot\|_\infty)$,
establishes the Fubini convolution interchange identity
$$\int_{\mathbb{R}^d} h(x)\, S(\rho_\varepsilon(x - \cdot), \pi)\, dx =
  S(\rho_\varepsilon * h, \pi)$$
for one-dimensional Ambrosio-Kirchheim metric currents $S$ on `Fin d → ℝ`, defines the smooth
mollified vector field $v_\varepsilon(x)_i = S(\rho_\varepsilon(x - \cdot), y_i)$, and proves the
sharp $L^1(\|\cdot\|_\infty)$ bound $\int_{\mathbb{R}^d} \|v_\varepsilon(x)\|_\infty\, dx \le
\mathbb{M}(S)$.

## Main definitions

- `PaperLib.MeasureTheory.bumpMollifier`: smooth symmetric nonnegative bump mollifier on
  `Fin d → ℝ`.
- `PaperLib.MeasureTheory.convBump`: convolution $\rho_\varepsilon * h$ of a function with
  `bumpMollifier`.
- `PaperLib.MeasureTheory.MetricCurrent1.mollifyVec`: smooth mollified vector field
  $v_\varepsilon$ of a $1$-current on `Fin d → ℝ`.

## Main results

- `PaperLib.MeasureTheory.isBoundedLip_shift_bumpMollifier`: bounded Lipschitz regularity of
  translates of `bumpMollifier`.
- `PaperLib.MeasureTheory.isBoundedLip_convBump`,
  `PaperLib.MeasureTheory.abs_convBump_sub_le`: non-expansion of `lipConst` and `supNorm` under
  convolution and uniform $O(\varepsilon)$ approximation error.
- `PaperLib.MeasureTheory.MetricCurrent1.integral_mul_eval_bumpMollifier_eq`: Fubini convolution
  interchange for $1$-currents on `Fin d → ℝ`.
- `PaperLib.MeasureTheory.MetricCurrent1.norm_mollifyVec_le_integral`,
  `PaperLib.MeasureTheory.MetricCurrent1.integral_norm_mollifyVec_le_totalMass`: pointwise
  domination and sharp $L^1(\|\cdot\|_\infty)$ total-mass bound.

## References

- L. Ambrosio and B. Kirchheim, *Currents in metric spaces*, Acta Math. **185** (2000),
  no. 1, 1–80, <https://doi.org/10.1007/bf02392711>.
- E. Paolini and E. Stepanov, *Decomposition of acyclic normal currents in a metric space*,
  J. Funct. Anal. **263** (2012), no. 11, 3358–3390,
  <https://doi.org/10.1016/j.jfa.2012.08.009>.
- H. Federer, *Geometric Measure Theory*, Springer-Verlag, Berlin, 1996,
  <https://doi.org/10.1007/978-3-642-62010-2>.
-/

namespace PaperLib.MeasureTheory

public section

open Filter Set ContinuousLinearMap
open _root_.MeasureTheory
open scoped ENNReal NNReal Topology Convolution

private noncomputable def bump0 (d : ℕ) {ε : ℝ} (hε : 0 < ε) : ContDiffBump (0 : Fin d → ℝ) where
  rIn := ε / 2
  rOut := ε
  rIn_pos := half_pos hε
  rIn_lt_rOut := half_lt_self hε

/-- Smooth symmetric nonnegative bump mollifier on `Fin d → ℝ` supported in `ball 0 ε` with unit
Lebesgue integral. -/
noncomputable def bumpMollifier (d : ℕ) {ε : ℝ} (hε : 0 < ε) : (Fin d → ℝ) → ℝ :=
  (bump0 d hε).normed volume

lemma bumpMollifier_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) (z : Fin d → ℝ) :
    0 ≤ bumpMollifier d hε z :=
  (bump0 d hε).nonneg_normed z

lemma bumpMollifier_neg (d : ℕ) {ε : ℝ} (hε : 0 < ε) (z : Fin d → ℝ) :
    bumpMollifier d hε (-z) = bumpMollifier d hε z :=
  (bump0 d hε).normed_neg z

lemma bumpMollifier_sub_comm (d : ℕ) {ε : ℝ} (hε : 0 < ε) (x y : Fin d → ℝ) :
    bumpMollifier d hε (x - y) = bumpMollifier d hε (y - x) := by
  rw [← bumpMollifier_neg d hε (x - y), neg_sub]

lemma contDiff_bumpMollifier (d : ℕ) {ε : ℝ} (hε : 0 < ε) {n : ℕ∞} :
    ContDiff ℝ n (bumpMollifier d hε) :=
  (bump0 d hε).contDiff_normed

lemma continuous_bumpMollifier (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Continuous (bumpMollifier d hε) :=
  (bump0 d hε).continuous_normed

lemma hasCompactSupport_bumpMollifier (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (bumpMollifier d hε) :=
  (bump0 d hε).hasCompactSupport_normed

lemma support_bumpMollifier (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Function.support (bumpMollifier d hε) = Metric.ball 0 ε :=
  (bump0 d hε).support_normed_eq

lemma integrable_bumpMollifier (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (bumpMollifier d hε) volume :=
  (bump0 d hε).integrable_normed

lemma integral_bumpMollifier (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∫ z, bumpMollifier d hε z = 1 :=
  (bump0 d hε).integral_normed

lemma bumpMollifier_eq_zero_of_le {d : ℕ} {ε : ℝ} (hε : 0 < ε) {z : Fin d → ℝ}
    (hz : ε ≤ ‖z‖) : bumpMollifier d hε z = 0 := by
  by_contra hne
  have hmem : z ∈ Function.support (bumpMollifier d hε) := hne
  rw [support_bumpMollifier d hε, Metric.mem_ball, dist_zero_right] at hmem
  linarith

/-- Translating `bumpMollifier d hε` around $x \in \mathbb{R}^d$ gives a bounded Lipschitz
function. -/
lemma isBoundedLip_shift_bumpMollifier (d : ℕ) {ε : ℝ} (hε : 0 < ε) (x : Fin d → ℝ) :
    IsBoundedLip (fun y : Fin d → ℝ ↦ bumpMollifier d hε (x - y)) := by
  have hcd : ContDiff ℝ 1 (fun y : Fin d → ℝ ↦ bumpMollifier d hε (x - y)) :=
    (contDiff_bumpMollifier d hε (n := 1)).comp (contDiff_const.sub contDiff_id)
  have hcs : HasCompactSupport (fun y : Fin d → ℝ ↦ bumpMollifier d hε (x - y)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x ε) fun y hy ↦ ?_
    rw [Function.mem_support] at hy
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    by_contra hlt
    exact hy (bumpMollifier_eq_zero_of_le hε (le_of_lt (not_le.mp hlt)))
  exact isBoundedLip_of_contDiff_hasCompactSupport hcd hcs

/-- Convolution $(\rho_\varepsilon * h)(y) = \int \rho_\varepsilon(z) h(y - z)\, dz$ of a function
$h : (\mathrm{Fin}\,d \to \mathbb{R}) \to \mathbb{R}$ with `bumpMollifier d hε`. -/
noncomputable def convBump (d : ℕ) {ε : ℝ} (hε : 0 < ε) (h : (Fin d → ℝ) → ℝ) :
    (Fin d → ℝ) → ℝ :=
  bumpMollifier d hε ⋆ h

lemma hasCompactSupport_convBump (d : ℕ) {ε : ℝ} (hε : 0 < ε) {h : (Fin d → ℝ) → ℝ}
    (hhc : HasCompactSupport h) : HasCompactSupport (convBump d hε h) :=
  HasCompactSupport.convolution (ContinuousLinearMap.lsmul ℝ ℝ)
    (hasCompactSupport_bumpMollifier d hε) hhc

lemma contDiff_convBump (d : ℕ) {ε : ℝ} (hε : 0 < ε) {h : (Fin d → ℝ) → ℝ}
    (hh : Continuous h) {n : ℕ∞} : ContDiff ℝ n (convBump d hε h) :=
  HasCompactSupport.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (hasCompactSupport_bumpMollifier d hε) (contDiff_bumpMollifier d hε (n := n))
    hh.locallyIntegrable

lemma fderiv_convBump_apply (d : ℕ) {ε : ℝ} (hε : 0 < ε) {h : (Fin d → ℝ) → ℝ}
    (hhc : HasCompactSupport h) (hh : ContDiff ℝ 1 h) (y v : Fin d → ℝ) :
    fderiv ℝ (convBump d hε h) y v = convBump d hε (fun z ↦ fderiv ℝ h z v) y :=
  hhc.fderiv_convolution_right_apply (L := ContinuousLinearMap.lsmul ℝ ℝ)
    (integrable_bumpMollifier d hε).locallyIntegrable hh y v

lemma convBump_apply (d : ℕ) {ε : ℝ} (hε : 0 < ε) (h : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) :
    convBump d hε h y = ∫ z, bumpMollifier d hε z * h (y - z) := by
  simp [convBump, convolution_lsmul]

lemma convBump_eq_integral_sub (d : ℕ) {ε : ℝ} (hε : 0 < ε) (h : (Fin d → ℝ) → ℝ)
    (y : Fin d → ℝ) :
    convBump d hε h y = ∫ x, h x * bumpMollifier d hε (x - y) := by
  rw [convBump_apply]
  have hsub : (∫ x, bumpMollifier d hε (y - x) * h (y - (y - x))) =
      ∫ z, bumpMollifier d hε z * h (y - z) :=
    integral_sub_left_eq_self (fun z : Fin d → ℝ ↦ bumpMollifier d hε z * h (y - z)) volume y
  rw [← hsub]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [sub_sub_cancel, bumpMollifier_sub_comm d hε y x, mul_comm]

private lemma integrable_bump_mul_of_bounded {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {h : (Fin d → ℝ) → ℝ} (hcont : Continuous h) {M : ℝ} (hM : ∀ x, |h x| ≤ M)
    (y : Fin d → ℝ) :
    Integrable (fun z ↦ bumpMollifier d hε z * h (y - z)) volume := by
  refine ((integrable_bumpMollifier d hε).mul_const (max M 0)).mono'
    ((continuous_bumpMollifier d hε).mul
      (hcont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bumpMollifier_nonneg d hε z)]
  exact mul_le_mul_of_nonneg_left ((hM _).trans (le_max_left M 0)) (bumpMollifier_nonneg d hε z)

lemma convBump_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) {h : (Fin d → ℝ) → ℝ}
    (hh : ∀ x, 0 ≤ h x) (y : Fin d → ℝ) : 0 ≤ convBump d hε h y := by
  rw [convBump_apply]
  exact integral_nonneg fun z ↦ mul_nonneg (bumpMollifier_nonneg d hε z) (hh _)

/-- Convolution with `bumpMollifier` preserves bounded Lipschitz regularity without increasing
either `lipConst` or `supNorm`. -/
theorem isBoundedLip_convBump (d : ℕ) {ε : ℝ} (hε : 0 < ε) {h : (Fin d → ℝ) → ℝ}
    (hh : IsBoundedLip h) :
    IsBoundedLip (convBump d hε h) ∧
      lipConst (convBump d hε h) ≤ lipConst h ∧
      supNorm (convBump d hε h) ≤ supNorm h := by
  have hint : ∀ y, Integrable (fun z ↦ bumpMollifier d hε z * h (y - z)) volume :=
    fun y ↦ integrable_bump_mul_of_bounded hε hh.continuous hh.abs_le_supNorm y
  have hlip_bd : ∀ y₁ y₂ : Fin d → ℝ,
      |convBump d hε h y₁ - convBump d hε h y₂| ≤ lipConst h * dist y₁ y₂ := fun y₁ y₂ ↦ by
    rw [convBump_apply, convBump_apply, ← integral_sub (hint y₁) (hint y₂)]
    calc |∫ z, (bumpMollifier d hε z * h (y₁ - z) - bumpMollifier d hε z * h (y₂ - z))|
        ≤ ∫ z, |bumpMollifier d hε z * (h (y₁ - z) - h (y₂ - z))| := by
          simp_rw [← mul_sub]; exact abs_integral_le_integral_abs
      _ ≤ ∫ z, bumpMollifier d hε z * (lipConst h * dist y₁ y₂) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            ((integrable_bumpMollifier d hε).mul_const _) (Eventually.of_forall fun z ↦ ?_)
          dsimp only
          rw [abs_mul, abs_of_nonneg (bumpMollifier_nonneg d hε z)]
          refine mul_le_mul_of_nonneg_left ?_ (bumpMollifier_nonneg d hε z)
          simpa [dist_sub_right] using abs_sub_le_lipConst_mul_dist hh.isLip (y₁ - z) (y₂ - z)
      _ = lipConst h * dist y₁ y₂ := by
          rw [integral_mul_const, integral_bumpMollifier d hε, one_mul]
  have hsup_bd : ∀ y : Fin d → ℝ, |convBump d hε h y| ≤ supNorm h := fun y ↦ by
    rw [convBump_apply]
    calc |∫ z, bumpMollifier d hε z * h (y - z)|
        ≤ ∫ z, |bumpMollifier d hε z * h (y - z)| := abs_integral_le_integral_abs
      _ ≤ ∫ z, bumpMollifier d hε z * supNorm h := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            ((integrable_bumpMollifier d hε).mul_const _) (Eventually.of_forall fun z ↦ ?_)
          dsimp only
          rw [abs_mul, abs_of_nonneg (bumpMollifier_nonneg d hε z)]
          exact mul_le_mul_of_nonneg_left (hh.abs_le_supNorm _) (bumpMollifier_nonneg d hε z)
      _ = supNorm h := by rw [integral_mul_const, integral_bumpMollifier d hε, one_mul]
  exact ⟨⟨⟨lipConst h, lipConst_nonneg h, hlip_bd⟩, supNorm h, supNorm_nonneg h, hsup_bd⟩,
    lipConst_le (lipConst_nonneg h) hlip_bd, supNorm_le (supNorm_nonneg h) hsup_bd⟩

/-- Uniform approximation error of `convBump` on bounded Lipschitz functions:
$|(\rho_\varepsilon * h)(y) - h(y)| \le \mathrm{Lip}(h)\, \varepsilon$. -/
theorem abs_convBump_sub_le (d : ℕ) {ε : ℝ} (hε : 0 < ε) {h : (Fin d → ℝ) → ℝ}
    (hh : IsBoundedLip h) (y : Fin d → ℝ) :
    |convBump d hε h y - h y| ≤ lipConst h * ε := by
  have hint := integrable_bump_mul_of_bounded hε hh.continuous hh.abs_le_supNorm y
  have hconst : h y = ∫ z, bumpMollifier d hε z * h y := by
    rw [integral_mul_const, integral_bumpMollifier d hε, one_mul]
  rw [convBump_apply, hconst, ← integral_sub hint ((integrable_bumpMollifier d hε).mul_const _)]
  calc |∫ z, (bumpMollifier d hε z * h (y - z) - bumpMollifier d hε z * h y)|
      ≤ ∫ z, |bumpMollifier d hε z * (h (y - z) - h y)| := by
        simp_rw [← mul_sub]; exact abs_integral_le_integral_abs
    _ ≤ ∫ z, bumpMollifier d hε z * (lipConst h * ε) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
          ((integrable_bumpMollifier d hε).mul_const _) (Eventually.of_forall fun z ↦ ?_)
        dsimp only
        by_cases hz : bumpMollifier d hε z = 0
        · simp [hz]
        · have hz_ball : z ∈ Metric.ball (0 : Fin d → ℝ) ε := by
            rw [← support_bumpMollifier d hε]; exact hz
          have hdist : dist (y - z) y ≤ ε := by
            rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, ← dist_zero_right]
            exact (Metric.mem_ball.mp hz_ball).le
          rw [abs_mul, abs_of_nonneg (bumpMollifier_nonneg d hε z)]
          exact mul_le_mul_of_nonneg_left
            ((abs_sub_le_lipConst_mul_dist hh.isLip _ _).trans
              (mul_le_mul_of_nonneg_left hdist (lipConst_nonneg h)))
            (bumpMollifier_nonneg d hε z)
    _ = lipConst h * ε := by
        rw [integral_mul_const, integral_bumpMollifier d hε, one_mul]

private lemma isBoundedLip_finset_sum_local {α E : Type*} [PseudoMetricSpace E] (s : Finset α)
    (f : α → E → ℝ) (hf : ∀ a ∈ s, IsBoundedLip (f a)) :
    IsBoundedLip (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBoundedLip_const 0
  | @insert a s ha ih =>
    have ha_lip := hf a (Finset.mem_insert_self a s)
    have hs_lip := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simpa only [Finset.sum_insert ha] using ha_lip.add hs_lip

private lemma integrable_finset_sum_local {α X : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset α) {f : α → X → ℝ} (hf : ∀ a ∈ s, Integrable (f a) μ) :
    Integrable (fun x ↦ ∑ a ∈ s, f a x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma integral_finset_sum_local {α X : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset α) {f : α → X → ℝ} (hf : ∀ a ∈ s, Integrable (f a) μ) :
    ∫ x, (∑ a ∈ s, f a x) ∂μ = ∑ a ∈ s, ∫ x, f a x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_local s fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

private noncomputable def gridPt {d : ℕ} (R M : ℕ) (α : Fin d → Fin (2 * R * M)) : Fin d → ℝ :=
  fun i ↦ -(R : ℝ) + ((α i : ℕ) : ℝ) / (M : ℝ)

private lemma abs_integral_sub_riemannSum_le {d : ℕ} (R M : ℕ) (hM : 0 < M)
    {ψ : (Fin d → ℝ) → ℝ} (hψ_int : Integrable ψ volume) {L : ℝ} (hL : 0 ≤ L)
    (hψ_lip : ∀ x₁ x₂, |ψ x₁ - ψ x₂| ≤ L * dist x₁ x₂)
    (hψ_supp : ∀ x, x ∉ Set.pi univ (fun _ : Fin d ↦ Ico (-(R : ℝ)) (R : ℝ)) → ψ x = 0) :
    |(∫ x, ψ x) - ∑ α : Fin d → Fin (2 * R * M), (1 / (M : ℝ)) ^ d * ψ (gridPt R M α)| ≤
      (2 * (R : ℝ)) ^ d * L * (1 / (M : ℝ)) := by
  have hM_r : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let cell1D : Fin (2 * R * M) → Set ℝ := fun k ↦
    Ico (-(R : ℝ) + ((k : ℕ) : ℝ) / (M : ℝ)) (-(R : ℝ) + (((k : ℕ) + 1 : ℕ) : ℝ) / (M : ℝ))
  let cell : (Fin d → Fin (2 * R * M)) → Set (Fin d → ℝ) := fun α ↦
    Set.pi univ fun i ↦ cell1D (α i)
  have hmeas : ∀ α, MeasurableSet (cell α) :=
    fun α ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hdisj1D : ∀ j k : Fin (2 * R * M), j ≠ k → Disjoint (cell1D j) (cell1D k) :=
    fun j k hjk ↦ by
      rw [Set.disjoint_left]
      intro t htj htk
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
      · have hle : ((j : ℕ) + 1 : ℝ) ≤ (k : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        have hdiv : (((j : ℕ) + 1 : ℕ) : ℝ) / (M : ℝ) ≤ ((k : ℕ) : ℝ) / (M : ℝ) := by
          push_cast; exact div_le_div_of_nonneg_right hle hM_r.le
        linarith [htj.2, htk.1]
      · have hle : ((k : ℕ) + 1 : ℝ) ≤ (j : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        have hdiv : (((k : ℕ) + 1 : ℕ) : ℝ) / (M : ℝ) ≤ ((j : ℕ) : ℝ) / (M : ℝ) := by
          push_cast; exact div_le_div_of_nonneg_right hle hM_r.le
        linarith [htk.2, htj.1]
  have hdisj : ∀ α β : Fin d → Fin (2 * R * M), α ≠ β → Disjoint (cell α) (cell β) :=
    fun α β hαβ ↦ by
      have hex : ∃ i : Fin d, α i ≠ β i := by
        by_contra hall; push Not at hall; exact hαβ (funext hall)
      obtain ⟨i, hi⟩ := hex
      rw [Set.disjoint_left]
      intro x hxα hxβ
      exact Set.disjoint_left.mp (hdisj1D (α i) (β i) hi) (hxα i (mem_univ i)) (hxβ i (mem_univ i))
  have hunion1D : (⋃ k : Fin (2 * R * M), cell1D k) = Ico (-(R : ℝ)) (R : ℝ) := by
    ext t; simp only [mem_iUnion, cell1D, mem_Ico]
    constructor
    · rintro ⟨k, hk1, hk2⟩
      have hk_le : ((k : ℕ) + 1 : ℝ) ≤ 2 * (R : ℝ) * (M : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt k.isLt
      have hdiv : (((k : ℕ) + 1 : ℕ) : ℝ) / (M : ℝ) ≤ 2 * (R : ℝ) := by
        rw [div_le_iff₀ hM_r]; push_cast; linarith
      exact ⟨by linarith [show (0 : ℝ) ≤ ((k : ℕ) : ℝ) / (M : ℝ) by positivity], by linarith⟩
    · rintro ⟨ht1, ht2⟩
      let u : ℝ := (t + (R : ℝ)) * (M : ℝ)
      have hu0 : 0 ≤ u := mul_nonneg (by linarith) hM_r.le
      have hu_lt : u < (2 * R * M : ℕ) := by push_cast; dsimp [u]; nlinarith
      let m : ℕ := ⌊u⌋₊
      have hm_le : (m : ℝ) ≤ u := Nat.floor_le hu0
      have hu_lt_m : u < (m : ℝ) + 1 := Nat.lt_floor_add_one u
      have hm_lt : m < 2 * R * M := by
        by_contra hge; push Not at hge
        have : ((2 * R * M : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hge
        linarith
      refine ⟨⟨m, hm_lt⟩, ?_, ?_⟩
      · dsimp only
        have hdiv : (m : ℝ) / (M : ℝ) ≤ t + (R : ℝ) := (div_le_iff₀ hM_r).mpr hm_le
        linarith
      · dsimp only
        push_cast
        have hdiv : t + (R : ℝ) < ((m : ℝ) + 1) / (M : ℝ) := (lt_div_iff₀ hM_r).mpr hu_lt_m
        linarith
  have hunion : (⋃ α : Fin d → Fin (2 * R * M), cell α) =
      Set.pi univ (fun _ : Fin d ↦ Ico (-(R : ℝ)) (R : ℝ)) := by
    ext x; simp only [mem_iUnion, cell, mem_univ_pi, ← hunion1D]
    exact ⟨fun ⟨α, hα⟩ i ↦ ⟨α i, hα i⟩, fun h ↦ ⟨fun i ↦ (h i).choose, fun i ↦ (h i).choose_spec⟩⟩
  have hunion_bi :
      (⋃ α ∈ (Finset.univ : Finset (Fin d → Fin (2 * R * M))), cell α) = ⋃ α, cell α := by simp
  have hfull : ∫ x, ψ x = ∑ α : Fin d → Fin (2 * R * M), ∫ x in cell α, ψ x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hψ_supp, ← hunion, ← hunion_bi,
      integral_biUnion_finset Finset.univ (fun α _ ↦ hmeas α)
        (fun α _ β _ hαβ ↦ hdisj α β hαβ) (fun α _ ↦ hψ_int.integrableOn)]
  have hcell_vol : ∀ α, volume.real (cell α) = (1 / (M : ℝ)) ^ d := fun α ↦ by
    rw [Measure.real_def, Real.volume_pi_Ico_toReal]
    · rw [Finset.prod_congr rfl fun i _ ↦ (show
        (-(R : ℝ) + (((α i : ℕ) + 1 : ℕ) : ℝ) / (M : ℝ)) -
          (-(R : ℝ) + ((α i : ℕ) : ℝ) / (M : ℝ)) = 1 / (M : ℝ) by push_cast; ring),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · intro i
      have hstep : 0 ≤ (1 : ℝ) / (M : ℝ) := (one_div_pos.mpr hM_r).le
      have heq : (-(R : ℝ) + (((α i : ℕ) + 1 : ℕ) : ℝ) / (M : ℝ)) -
          (-(R : ℝ) + ((α i : ℕ) : ℝ) / (M : ℝ)) = 1 / (M : ℝ) := by push_cast; ring
      linarith
  have hcell_fin : ∀ α, volume (cell α) < ⊤ := fun α ↦ by
    dsimp only [cell, cell1D]
    rw [Real.volume_pi_Ico]
    exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top
  have hcell_dist : ∀ α, ∀ x ∈ cell α, dist x (gridPt R M α) ≤ 1 / (M : ℝ) := fun α x hx ↦ by
    rw [dist_pi_le_iff (one_div_pos.mpr hM_r).le]
    intro i
    have hi := hx i (mem_univ i)
    rw [Real.dist_eq]
    dsimp only [cell1D, gridPt] at hi ⊢
    have hge : 0 ≤ x i - (-(R : ℝ) + ((α i : ℕ) : ℝ) / (M : ℝ)) := sub_nonneg.mpr hi.1
    have hlt : x i - (-(R : ℝ) + ((α i : ℕ) : ℝ) / (M : ℝ)) ≤ 1 / (M : ℝ) := by
      have : (-(R : ℝ) + (((α i : ℕ) + 1 : ℕ) : ℝ) / (M : ℝ)) =
          -(R : ℝ) + ((α i : ℕ) : ℝ) / (M : ℝ) + 1 / (M : ℝ) := by push_cast; ring
      linarith [hi.2]
    rw [abs_of_nonneg hge]; exact hlt
  have hrew : (∑ α : Fin d → Fin (2 * R * M), (1 / (M : ℝ)) ^ d * ψ (gridPt R M α)) =
      ∑ α : Fin d → Fin (2 * R * M), ∫ _ in cell α, ψ (gridPt R M α) := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [setIntegral_const, smul_eq_mul, hcell_vol α]
  rw [hfull, hrew, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ α : Fin d → Fin (2 * R * M), _
      ≤ ∑ α : Fin d → Fin (2 * R * M), volume.real (cell α) * (L * (1 / (M : ℝ))) := by
        refine Finset.sum_le_sum fun α _ ↦ ?_
        rw [← integral_sub hψ_int.integrableOn (integrableOn_const (hcell_fin α).ne)]
        refine abs_integral_le_integral_abs.trans ?_
        have hmono := setIntegral_mono_on (μ := volume)
          (hψ_int.integrableOn.sub (integrableOn_const (hcell_fin α).ne)).abs
          (integrableOn_const (hcell_fin α).ne) (hmeas α) fun x hx ↦
            (hψ_lip x (gridPt R M α)).trans (mul_le_mul_of_nonneg_left (hcell_dist α x hx) hL)
        simpa [setIntegral_const, smul_eq_mul] using hmono
    _ = (2 * (R : ℝ)) ^ d * L * (1 / (M : ℝ)) := by
        simp_rw [hcell_vol]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        push_cast
        have hpow : (((2 * (R : ℝ) * (M : ℝ)) ^ d) * (1 / (M : ℝ)) ^ d) = (2 * (R : ℝ)) ^ d := by
          rw [← mul_pow]; congr 1; field_simp [hM_r.ne']
        calc ((2 * (R : ℝ) * (M : ℝ)) ^ d) * ((1 / (M : ℝ)) ^ d * (L * (1 / (M : ℝ))))
            = (((2 * (R : ℝ) * (M : ℝ)) ^ d) * (1 / (M : ℝ)) ^ d) * L * (1 / (M : ℝ)) := by ring
          _ = (2 * (R : ℝ)) ^ d * L * (1 / (M : ℝ)) := by rw [hpow]

private noncomputable def riemannBumpKernel {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (h : (Fin d → ℝ) → ℝ) (R M : ℕ) (y : Fin d → ℝ) : ℝ :=
  ∑ α : Fin d → Fin (2 * R * M),
    ((1 / (M : ℝ)) ^ d * h (gridPt R M α)) * bumpMollifier d hε (gridPt R M α - y)

private lemma isBoundedLip_riemannBumpKernel {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (h : (Fin d → ℝ) → ℝ) (R M : ℕ) :
    IsBoundedLip (riemannBumpKernel hε h R M) :=
  isBoundedLip_finset_sum_local Finset.univ
    (fun (α : Fin d → Fin (2 * R * M)) (y : Fin d → ℝ) ↦
      ((1 / (M : ℝ)) ^ d * h (gridPt R M α)) * bumpMollifier d hε (gridPt R M α - y))
    (fun α _ ↦ (isBoundedLip_shift_bumpMollifier d hε (gridPt R M α)).smul _)

private lemma riemannSum_eval_eq_eval_riemannBumpKernel {d : ℕ}
    (S : MetricCurrent1 (Fin d → ℝ)) {ε : ℝ} (hε : 0 < ε)
    (h : (Fin d → ℝ) → ℝ) {π : (Fin d → ℝ) → ℝ} (hπ : IsLip π) (R M : ℕ) :
    (∑ α : Fin d → Fin (2 * R * M),
      (1 / (M : ℝ)) ^ d * (h (gridPt R M α) *
        S ⟨fun y ↦ bumpMollifier d hε (gridPt R M α - y),
          isBoundedLip_shift_bumpMollifier d hε (gridPt R M α), π, hπ⟩)) =
      S ⟨riemannBumpKernel hε h R M, isBoundedLip_riemannBumpKernel hε h R M, π, hπ⟩ := by
  change _ = S ⟨fun y ↦ ∑ α ∈ Finset.univ,
    ((1 / (M : ℝ)) ^ d * h (gridPt R M α)) * bumpMollifier d hε (gridPt R M α - y),
    isBoundedLip_riemannBumpKernel hε h R M, π, hπ⟩
  rw [S.map_finset_sum_left Finset.univ _
    (fun α ↦ (isBoundedLip_shift_bumpMollifier d hε (gridPt R M α)).smul _) hπ
    (isBoundedLip_riemannBumpKernel hε h R M)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [S.map_smul_left ((1 / (M : ℝ)) ^ d * h (gridPt R M α))
    ⟨fun y ↦ bumpMollifier d hε (gridPt R M α - y),
      isBoundedLip_shift_bumpMollifier d hε (gridPt R M α), π, hπ⟩]
  ring

private lemma abs_eval_riemannBumpKernel_sub_convBump_le {d : ℕ}
    (S : MetricCurrent1 (Fin d → ℝ)) {μ : Measure (Fin d → ℝ)}
    (hμ : IsMassDominatingMeasure1 S μ) {ε : ℝ} (hε : 0 < ε)
    {L_ρ : ℝ≥0} (hρ_lip : LipschitzWith L_ρ (bumpMollifier d hε))
    (hM_ρ : ∀ z, ‖bumpMollifier d hε z‖ ≤ L_ρ)
    {h : (Fin d → ℝ) → ℝ} (hh : IsBoundedLip h) (hhc : HasCompactSupport h)
    {π : (Fin d → ℝ) → ℝ} (hπ : IsLip π) (R M : ℕ) (hM_pos : 0 < M)
    (hh_out : ∀ x, x ∉ Set.pi univ (fun _ : Fin d ↦ Ico (-(R : ℝ)) (R : ℝ)) → h x = 0) :
    |S ⟨riemannBumpKernel hε h R M, isBoundedLip_riemannBumpKernel hε h R M, π, hπ⟩ -
      S ⟨convBump d hε h, (isBoundedLip_convBump d hε hh).1, π, hπ⟩| ≤
      (2 * (R : ℝ)) ^ d *
        (lipConst π * (supNorm h * (L_ρ : ℝ) + lipConst h * (L_ρ : ℝ)) * μ.real univ) *
        (1 / (M : ℝ)) := by
  have := hμ.1
  let L_prod2 : ℝ := supNorm h * (L_ρ : ℝ) + lipConst h * (L_ρ : ℝ)
  have hL2_nn : 0 ≤ L_prod2 := add_nonneg (mul_nonneg (supNorm_nonneg h) L_ρ.coe_nonneg)
    (mul_nonneg (lipConst_nonneg h) L_ρ.coe_nonneg)
  have hpt_err : ∀ y : Fin d → ℝ,
      |riemannBumpKernel hε h R M y - convBump d hε h y| ≤
        (2 * (R : ℝ)) ^ d * L_prod2 * (1 / (M : ℝ)) := fun y ↦ by
    dsimp only [riemannBumpKernel]
    rw [convBump_eq_integral_sub d hε h y, abs_sub_comm]
    have hfy_int : Integrable (fun x ↦ h x * bumpMollifier d hε (x - y)) volume :=
      (hh.continuous.mul ((continuous_bumpMollifier d hε).comp
        (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport hhc.mul_right
    simpa only [mul_assoc] using abs_integral_sub_riemannSum_le R M hM_pos hfy_int hL2_nn
      (fun x₁ x₂ ↦ by
        rw [show h x₁ * bumpMollifier d hε (x₁ - y) - h x₂ * bumpMollifier d hε (x₂ - y) =
          h x₁ * (bumpMollifier d hε (x₁ - y) - bumpMollifier d hε (x₂ - y)) +
            bumpMollifier d hε (x₂ - y) * (h x₁ - h x₂) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have h1 := mul_le_mul (hh.abs_le_supNorm x₁)
          (by simpa [Real.dist_eq, dist_sub_right] using hρ_lip.dist_le_mul (x₁ - y) (x₂ - y))
          (abs_nonneg _) (supNorm_nonneg h)
        have h2 := mul_le_mul (by simpa [Real.norm_eq_abs] using hM_ρ (x₂ - y))
          (abs_sub_le_lipConst_mul_dist hh.isLip x₁ x₂) (abs_nonneg _) L_ρ.coe_nonneg
        dsimp only [L_prod2]; linarith)
      (fun x hx ↦ by rw [hh_out x hx, zero_mul])
  let diffForm : MetricForm1 (Fin d → ℝ) :=
    ⟨fun y ↦ riemannBumpKernel hε h R M y - convBump d hε h y,
      (isBoundedLip_riemannBumpKernel hε h R M).sub (isBoundedLip_convBump d hε hh).1, π, hπ⟩
  rw [← S.map_sub_left (isBoundedLip_riemannBumpKernel hε h R M)
    (isBoundedLip_convBump d hε hh).1 hπ]
  calc |S diffForm|
      ≤ lipConst π * ∫ y, |riemannBumpKernel hε h R M y - convBump d hε h y| ∂μ := hμ.2 diffForm
    _ ≤ lipConst π * ∫ _ : Fin d → ℝ, (2 * (R : ℝ)) ^ d * L_prod2 * (1 / (M : ℝ)) ∂μ :=
        mul_le_mul_of_nonneg_left
          (integral_mono
            (integrable_abs_of_isBoundedLip μ
              ((isBoundedLip_riemannBumpKernel hε h R M).sub (isBoundedLip_convBump d hε hh).1))
            (integrable_const _) hpt_err)
          (lipConst_nonneg π)
    _ = (2 * (R : ℝ)) ^ d * (lipConst π * L_prod2 * μ.real univ) * (1 / (M : ℝ)) := by
        rw [integral_const, smul_eq_mul]; ring

/-- **Convolution interchange for metric $1$-currents on `Fin d → ℝ`**: for any compactly
supported $h \in \mathrm{Lip}_b(\mathrm{Fin}\,d \to \mathbb{R})$ and $\pi \in
\mathrm{Lip}(\mathrm{Fin}\,d \to \mathbb{R})$,
$$\int_{\mathbb{R}^d} h(x)\, S(\rho_\varepsilon(x - \cdot), \pi)\, dx =
  S(\rho_\varepsilon * h, \pi).$$ -/
theorem MetricCurrent1.integral_mul_eval_bumpMollifier_eq {d : ℕ}
    (S : MetricCurrent1 (Fin d → ℝ)) {ε : ℝ} (hε : 0 < ε)
    {h : (Fin d → ℝ) → ℝ} (hh : IsBoundedLip h) (hhc : HasCompactSupport h)
    {π : (Fin d → ℝ) → ℝ} (hπ : IsLip π) :
    ∫ x, h x * S ⟨fun y ↦ bumpMollifier d hε (x - y),
        isBoundedLip_shift_bumpMollifier d hε x, π, hπ⟩ =
      S ⟨convBump d hε h, (isBoundedLip_convBump d hε hh).1, π, hπ⟩ := by
  rcases Nat.eq_zero_or_pos d with rfl | _
  · have hsub : Subsingleton (Fin 0 → ℝ) := inferInstance
    have h0 : ∀ x, S ⟨fun y ↦ bumpMollifier 0 hε (x - y),
        isBoundedLip_shift_bumpMollifier 0 hε x, π, hπ⟩ = 0 :=
      fun x ↦ S.locality _ (π 0) fun y _ ↦ congrArg π (hsub.elim y 0)
    simp_rw [h0, mul_zero, integral_zero]
    exact (S.locality _ (π 0) fun y _ ↦ congrArg π (hsub.elim y 0)).symm
  obtain ⟨μ, hμ⟩ := S.exists_massDominatingMeasure
  have := hμ.1
  obtain ⟨L_ρ, hL_ρ_hol, hM_ρ⟩ := ContDiff.exists_holderWith_and_norm_le_of_hasCompactSupport
    (contDiff_bumpMollifier d hε (n := 1)) (hasCompactSupport_bumpMollifier d hε) (α := 1) le_rfl
  have hρ_lip : LipschitzWith L_ρ (bumpMollifier d hε) := by simpa using hL_ρ_hol
  let evalX : (Fin d → ℝ) → ℝ := fun x ↦
    S ⟨fun y ↦ bumpMollifier d hε (x - y), isBoundedLip_shift_bumpMollifier d hε x, π, hπ⟩
  have hC_eval_nn : 0 ≤ lipConst π * (L_ρ : ℝ) * μ.real univ :=
    mul_nonneg (mul_nonneg (lipConst_nonneg π) L_ρ.coe_nonneg) ENNReal.toReal_nonneg
  have heval_lip : ∀ x₁ x₂ : Fin d → ℝ,
      |evalX x₁ - evalX x₂| ≤ lipConst π * (L_ρ : ℝ) * μ.real univ * dist x₁ x₂ :=
    fun x₁ x₂ ↦ by
      dsimp only [evalX]
      rw [← S.map_sub_left (isBoundedLip_shift_bumpMollifier d hε x₁)
        (isBoundedLip_shift_bumpMollifier d hε x₂) hπ]
      calc |S _| ≤ lipConst π * ∫ y, |bumpMollifier d hε (x₁ - y) -
              bumpMollifier d hε (x₂ - y)| ∂μ := hμ.2 _
        _ ≤ lipConst π * ∫ _ : Fin d → ℝ, (L_ρ : ℝ) * dist x₁ x₂ ∂μ :=
            mul_le_mul_of_nonneg_left
              (integral_mono
                (integrable_abs_of_isBoundedLip μ
                  ((isBoundedLip_shift_bumpMollifier d hε x₁).sub
                    (isBoundedLip_shift_bumpMollifier d hε x₂)))
                (integrable_const _) fun y ↦ by
                  dsimp only; rw [← Real.dist_eq]
                  simpa [dist_sub_right] using hρ_lip.dist_le_mul (x₁ - y) (x₂ - y))
              (lipConst_nonneg π)
        _ = lipConst π * (L_ρ : ℝ) * μ.real univ * dist x₁ x₂ := by
            rw [integral_const, smul_eq_mul]; ring
  have heval_bdd : ∀ x : Fin d → ℝ, |evalX x| ≤ lipConst π * (L_ρ : ℝ) * μ.real univ := fun x ↦ by
    calc |evalX x| ≤ lipConst π * ∫ y, |bumpMollifier d hε (x - y)| ∂μ := hμ.2 _
      _ ≤ lipConst π * ∫ _ : Fin d → ℝ, (L_ρ : ℝ) ∂μ :=
          mul_le_mul_of_nonneg_left
            (integral_mono (integrable_abs_of_isBoundedLip μ
              (isBoundedLip_shift_bumpMollifier d hε x)) (integrable_const _) fun y ↦ by
                simpa [Real.norm_eq_abs] using hM_ρ (x - y))
            (lipConst_nonneg π)
      _ = lipConst π * (L_ρ : ℝ) * μ.real univ := by rw [integral_const, smul_eq_mul]; ring
  obtain ⟨R₀, hR₀⟩ := hhc.isCompact.isBounded.subset_closedBall (0 : Fin d → ℝ)
  obtain ⟨R, hR_gt⟩ := exists_nat_gt (max R₀ 1 + 1)
  have hh_out : ∀ x : Fin d → ℝ,
      x ∉ Set.pi univ (fun _ : Fin d ↦ Ico (-(R : ℝ)) (R : ℝ)) → h x = 0 := fun x hx ↦ by
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hx fun i _ ↦ ?_
    have hi : |x i| ≤ R₀ := by
      simpa [Real.dist_eq] using (dist_le_pi_dist x 0 i).trans (Metric.mem_closedBall.mp (hR₀ hmem))
    have hltR : R₀ < (R : ℝ) := lt_of_le_of_lt ((le_max_left R₀ 1).trans (by linarith)) hR_gt
    rw [abs_le] at hi; exact ⟨by linarith, by linarith⟩
  have heval_cont : Continuous evalX :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (lipConst π * (L_ρ : ℝ) * μ.real univ))
      fun x₁ x₂ ↦ by
        rw [Real.dist_eq, Real.coe_toNNReal _ hC_eval_nn]
        exact heval_lip x₁ x₂).continuous
  have hψ_int : Integrable (fun x ↦ h x * evalX x) volume :=
    (hh.continuous.mul heval_cont).integrable_of_hasCompactSupport hhc.mul_right
  refine sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_forall_pos_le_add fun δ hδ ↦ ?_))
  rw [zero_add]
  let L_prod1 : ℝ := supNorm h * (lipConst π * (L_ρ : ℝ) * μ.real univ) +
    lipConst h * (lipConst π * (L_ρ : ℝ) * μ.real univ)
  let L_prod2 : ℝ := supNorm h * (L_ρ : ℝ) + lipConst h * (L_ρ : ℝ)
  have hL1_nn : 0 ≤ L_prod1 := add_nonneg (mul_nonneg (supNorm_nonneg h) hC_eval_nn)
    (mul_nonneg (lipConst_nonneg h) hC_eval_nn)
  have hL2_nn : 0 ≤ L_prod2 := add_nonneg (mul_nonneg (supNorm_nonneg h) L_ρ.coe_nonneg)
    (mul_nonneg (lipConst_nonneg h) L_ρ.coe_nonneg)
  let V_box : ℝ := (2 * (R : ℝ)) ^ d
  have hV_nn : 0 ≤ V_box := by positivity
  let C_tot : ℝ := V_box * (L_prod1 + lipConst π * L_prod2 * μ.real univ) + 1
  have hC_pos : 0 < C_tot := by
    have hmid : 0 ≤ V_box * (L_prod1 + lipConst π * L_prod2 * μ.real univ) :=
      mul_nonneg hV_nn (add_nonneg hL1_nn
        (mul_nonneg (mul_nonneg (lipConst_nonneg π) hL2_nn) ENNReal.toReal_nonneg))
    dsimp only [C_tot]; linarith
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (C_tot / δ)
  have hM_pos : 0 < M := Nat.cast_pos.mp ((div_nonneg hC_pos.le hδ.le).trans_lt hM_gt)
  have hM_r : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  let S_riem : ℝ :=
    ∑ α : Fin d → Fin (2 * R * M), (1 / (M : ℝ)) ^ d * (h (gridPt R M α) * evalX (gridPt R M α))
  have herr1 : |(∫ x, h x * evalX x) - S_riem| ≤ V_box * L_prod1 * (1 / (M : ℝ)) :=
    abs_integral_sub_riemannSum_le R M hM_pos hψ_int hL1_nn
      (fun x₁ x₂ ↦ by
        rw [show h x₁ * evalX x₁ - h x₂ * evalX x₂ =
          h x₁ * (evalX x₁ - evalX x₂) + evalX x₂ * (h x₁ - h x₂) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have h1 := mul_le_mul (hh.abs_le_supNorm x₁) (heval_lip x₁ x₂)
          (abs_nonneg _) (supNorm_nonneg h)
        have h2 := mul_le_mul (heval_bdd x₂) (abs_sub_le_lipConst_mul_dist hh.isLip x₁ x₂)
          (abs_nonneg _) hC_eval_nn
        dsimp only [L_prod1]; linarith)
      (fun x hx ↦ by rw [hh_out x hx, zero_mul])
  have herr2 : |S_riem - S ⟨convBump d hε h, (isBoundedLip_convBump d hε hh).1, π, hπ⟩| ≤
      V_box * (lipConst π * L_prod2 * μ.real univ) * (1 / (M : ℝ)) := by
    rw [show S_riem = S ⟨riemannBumpKernel hε h R M,
        isBoundedLip_riemannBumpKernel hε h R M, π, hπ⟩ from
      riemannSum_eval_eq_eval_riemannBumpKernel S hε h hπ R M]
    exact abs_eval_riemannBumpKernel_sub_convBump_le S hμ hε hρ_lip hM_ρ hh hhc hπ R M hM_pos hh_out
  have hlt_δ : C_tot * (1 / (M : ℝ)) < δ := by
    rw [mul_one_div, div_lt_iff₀ hM_r]; linarith [(div_lt_iff₀ hδ).mp hM_gt]
  set I_lhs := ∫ x, h x * evalX x
  set I_rhs := S ⟨convBump d hε h, (isBoundedLip_convBump d hε hh).1, π, hπ⟩
  have htri : |I_lhs - I_rhs| ≤ |I_lhs - S_riem| + |S_riem - I_rhs| := by
    rw [show I_lhs - I_rhs = (I_lhs - S_riem) + (S_riem - I_rhs) by ring]; exact abs_add_le _ _
  have hsum_le : |I_lhs - S_riem| + |S_riem - I_rhs| ≤ C_tot * (1 / (M : ℝ)) := by
    have : V_box * L_prod1 * (1 / (M : ℝ)) +
        V_box * (lipConst π * L_prod2 * μ.real univ) * (1 / (M : ℝ)) ≤
        C_tot * (1 / (M : ℝ)) := by
      rw [show V_box * L_prod1 * (1 / (M : ℝ)) +
          V_box * (lipConst π * L_prod2 * μ.real univ) * (1 / (M : ℝ)) =
          (V_box * (L_prod1 + lipConst π * L_prod2 * μ.real univ)) * (1 / (M : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_right (by dsimp only [C_tot]; linarith) (one_div_pos.mpr hM_r).le
    linarith
  exact htri.trans (hsum_le.trans hlt_δ.le)

/-- Smooth mollified vector field $v_\varepsilon : \mathbb{R}^d \to \mathbb{R}^d$ associated to a
$1$-current $S \in \mathcal{M}_1(\mathrm{Fin}\,d \to \mathbb{R})$, with $i$-th component
$v_{\varepsilon, i}(x) = S(\rho_\varepsilon(x - \cdot), y_i)$. -/
noncomputable def MetricCurrent1.mollifyVec {d : ℕ} (S : MetricCurrent1 (Fin d → ℝ))
    {ε : ℝ} (hε : 0 < ε) (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  S ⟨fun y ↦ bumpMollifier d hε (x - y), isBoundedLip_shift_bumpMollifier d hε x,
    fun y ↦ y i, isLip_coordFun i⟩

lemma MetricCurrent1.mollifyVec_apply {d : ℕ} (S : MetricCurrent1 (Fin d → ℝ))
    {ε : ℝ} (hε : 0 < ε) (x : Fin d → ℝ) (i : Fin d) :
    S.mollifyVec hε x i = S ⟨fun y ↦ bumpMollifier d hε (x - y),
      isBoundedLip_shift_bumpMollifier d hε x, fun y ↦ y i, isLip_coordFun i⟩ := by
  rfl

@[simp]
lemma MetricCurrent1.mollifyVec_zero {d : ℕ} {ε : ℝ} (hε : 0 < ε) (x : Fin d → ℝ) :
    (0 : MetricCurrent1 (Fin d → ℝ)).mollifyVec hε x = 0 := by
  ext i; rfl

lemma MetricCurrent1.norm_mollifyVec_le_integral {d : ℕ} (S : MetricCurrent1 (Fin d → ℝ))
    {ε : ℝ} (hε : 0 < ε) {μ : Measure (Fin d → ℝ)} (hμ : IsMassDominatingMeasure1 S μ)
    (x : Fin d → ℝ) :
    ‖S.mollifyVec hε x‖ ≤ ∫ y, bumpMollifier d hε (x - y) ∂μ := by
  have := hμ.1
  rw [pi_norm_le_iff_of_nonneg (integral_nonneg fun y ↦ bumpMollifier_nonneg d hε (x - y))]
  intro i
  rw [Real.norm_eq_abs]
  calc |S.mollifyVec hε x i|
      ≤ lipConst (fun y : Fin d → ℝ ↦ y i) * ∫ y, |bumpMollifier d hε (x - y)| ∂μ := hμ.2 _
    _ ≤ 1 * ∫ y, |bumpMollifier d hε (x - y)| ∂μ :=
        mul_le_mul_of_nonneg_right (lipConst_coordFun_le i) (integral_nonneg fun _ ↦ abs_nonneg _)
    _ = ∫ y, bumpMollifier d hε (x - y) ∂μ := by
        rw [one_mul]; exact integral_congr_ae (Eventually.of_forall fun y ↦
          abs_of_nonneg (bumpMollifier_nonneg d hε _))

lemma MetricCurrent1.exists_lipschitzWith_mollifyVec {d : ℕ} (S : MetricCurrent1 (Fin d → ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ≥0, LipschitzWith L (S.mollifyVec hε) := by
  obtain ⟨μ, hμ⟩ := S.exists_massDominatingMeasure
  have := hμ.1
  obtain ⟨L_ρ, hL_ρ_hol, _⟩ := ContDiff.exists_holderWith_and_norm_le_of_hasCompactSupport
    (contDiff_bumpMollifier d hε (n := 1)) (hasCompactSupport_bumpMollifier d hε) (α := 1) le_rfl
  have hρ_lip : LipschitzWith L_ρ (bumpMollifier d hε) := by simpa using hL_ρ_hol
  refine ⟨Real.toNNReal ((L_ρ : ℝ) * μ.real univ), LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
  rw [Real.coe_toNNReal _ (by positivity), dist_pi_le_iff (by positivity)]
  intro i
  rw [Real.dist_eq]
  change |S _ - S _| ≤ _
  rw [← S.map_sub_left (isBoundedLip_shift_bumpMollifier d hε x₁)
    (isBoundedLip_shift_bumpMollifier d hε x₂) (isLip_coordFun i)]
  calc |S _| ≤ lipConst (fun y : Fin d → ℝ ↦ y i) *
          ∫ y, |bumpMollifier d hε (x₁ - y) - bumpMollifier d hε (x₂ - y)| ∂μ := hμ.2 _
    _ ≤ 1 * ∫ _ : Fin d → ℝ, (L_ρ : ℝ) * dist x₁ x₂ ∂μ :=
        mul_le_mul (lipConst_coordFun_le i)
          (integral_mono
            (integrable_abs_of_isBoundedLip μ
              ((isBoundedLip_shift_bumpMollifier d hε x₁).sub
                (isBoundedLip_shift_bumpMollifier d hε x₂)))
            (integrable_const _) fun y ↦ by
              dsimp only; rw [← Real.dist_eq]
              simpa [dist_sub_right] using hρ_lip.dist_le_mul (x₁ - y) (x₂ - y))
          (integral_nonneg fun _ ↦ abs_nonneg _) zero_le_one
    _ = (L_ρ : ℝ) * μ.real univ * dist x₁ x₂ := by
        rw [one_mul, integral_const, smul_eq_mul]; ring

lemma MetricCurrent1.integrable_norm_mollifyVec {d : ℕ} (S : MetricCurrent1 (Fin d → ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x ↦ ‖S.mollifyVec hε x‖) volume := by
  obtain ⟨μ, hμ⟩ := S.exists_massDominatingMeasure
  have := hμ.1
  obtain ⟨L_v, hLv⟩ := S.exists_lipschitzWith_mollifyVec hε
  refine ⟨hLv.continuous.norm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ norm_nonneg _)]
  have hmeas_prod : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      ENNReal.ofReal (bumpMollifier d hε (p.1 - p.2))) :=
    ((continuous_bumpMollifier d hε).comp
      (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal
  calc ∫⁻ x, ENNReal.ofReal ‖S.mollifyVec hε x‖ ∂volume
      ≤ ∫⁻ x, ENNReal.ofReal (∫ y, bumpMollifier d hε (x - y) ∂μ) ∂volume :=
        lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (S.norm_mollifyVec_le_integral hε hμ x)
    _ = ∫⁻ x, (∫⁻ y, ENNReal.ofReal (bumpMollifier d hε (x - y)) ∂μ) ∂volume := by
        refine lintegral_congr fun x ↦ ofReal_integral_eq_lintegral_ofReal ?_
          (Eventually.of_forall fun y ↦ bumpMollifier_nonneg d hε (x - y))
        exact (integrable_abs_of_isBoundedLip μ (isBoundedLip_shift_bumpMollifier d hε x)).congr
          (Eventually.of_forall fun y ↦ abs_of_nonneg (bumpMollifier_nonneg d hε _))
    _ = ∫⁻ y, (∫⁻ x, ENNReal.ofReal (bumpMollifier d hε (x - y)) ∂volume) ∂μ :=
        lintegral_lintegral_swap hmeas_prod.aemeasurable
    _ = ∫⁻ _ : Fin d → ℝ, (1 : ℝ≥0∞) ∂μ := by
        refine lintegral_congr fun y ↦ ?_
        rw [← ofReal_integral_eq_lintegral_ofReal
          ((integrable_bumpMollifier d hε).comp_sub_right y)
          (Eventually.of_forall fun x ↦ bumpMollifier_nonneg d hε (x - y)),
          integral_sub_right_eq_self (bumpMollifier d hε) y,
          integral_bumpMollifier d hε, ENNReal.ofReal_one]
    _ = μ univ := by simp
    _ < ⊤ := measure_lt_top μ univ

/-- **Sharp $L^1(\|\cdot\|_\infty)$ bound for the mollified vector field**:
$\int_{\mathbb{R}^d} \|v_\varepsilon(x)\|_\infty\, dx \le \mathbb{M}(S)$. -/
theorem MetricCurrent1.integral_norm_mollifyVec_le_totalMass {d : ℕ}
    (S : MetricCurrent1 (Fin d → ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∫ x, ‖S.mollifyVec hε x‖ ≤ S.totalMass := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have h0 : ∀ x : Fin 0 → ℝ, ‖S.mollifyVec hε x‖ = 0 := fun x ↦ by
      rw [norm_eq_zero]; ext i; exact Fin.elim0 i
    simp_rw [h0, integral_zero]; exact S.totalMass_nonneg
  let _ : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  obtain ⟨L_v, hLv⟩ := S.exists_lipschitzWith_mollifyVec hε
  have hint_norm := S.integrable_norm_mollifyVec hε
  have hball_le : ∀ R : ℕ,
      ∫ x in Metric.closedBall (0 : Fin d → ℝ) (R : ℝ), ‖S.mollifyVec hε x‖ ≤ S.totalMass :=
    fun R ↦ by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      let V_ball : ℝ := volume.real (Metric.closedBall (0 : Fin d → ℝ) ((R : ℝ) + 2))
      let B_err : ℝ := 2 * ((L_v : ℝ) + 1) * (V_ball + 1)
      have hB_pos : 0 < B_err := by
        have : 0 ≤ V_ball := ENNReal.toReal_nonneg
        have : 0 ≤ (L_v : ℝ) := L_v.coe_nonneg
        positivity
      obtain ⟨M, hM_gt⟩ := exists_nat_gt (B_err / δ)
      have hM_pos : 0 < M := Nat.cast_pos.mp ((div_nonneg hB_pos.le hδ.le).trans_lt hM_gt)
      have hM_r : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
      let I_box : Finset ℤ := Finset.Icc (-(M * R : ℤ) - 1) ((M * R : ℤ) + 1)
      let G_idx : Finset (Fin d → ℤ) := Fintype.piFinset fun _ ↦ I_box
      let center : (Fin d → ℤ) → (Fin d → ℝ) := fun k i ↦ (k i : ℝ) / (M : ℝ)
      have hex_max : ∀ k : Fin d → ℤ, ∃ (i : Fin d) (σ : ℝ),
          |σ| = 1 ∧ σ * S.mollifyVec hε (center k) i = ‖S.mollifyVec hε (center k)‖ := fun k ↦ by
        obtain ⟨i, _, hi_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun i : Fin d ↦ |S.mollifyVec hε (center k) i|)
        have hnorm_eq : ‖S.mollifyVec hε (center k)‖ = |S.mollifyVec hε (center k) i| := by
          apply le_antisymm
          · rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
            intro j
            rw [Real.norm_eq_abs, ← hi_eq]
            exact Finset.le_sup' (fun j : Fin d ↦ |S.mollifyVec hε (center k) j|)
              (Finset.mem_univ j)
          · simpa [Real.norm_eq_abs] using norm_le_pi_norm (S.mollifyVec hε (center k)) i
        by_cases hsign : 0 ≤ S.mollifyVec hε (center k) i
        · exact ⟨i, 1, by simp, by rw [one_mul, hnorm_eq, abs_of_nonneg hsign]⟩
        · refine ⟨i, -1, by simp, ?_⟩
          rw [neg_one_mul, hnorm_eq, abs_of_neg (not_le.mp hsign)]
      let i_sel : (Fin d → ℤ) → Fin d := fun k ↦ (hex_max k).choose
      let σ_sel : (Fin d → ℤ) → ℝ := fun k ↦ (hex_max k).choose_spec.choose
      have hσ_abs : ∀ k, |σ_sel k| = 1 := fun k ↦ (hex_max k).choose_spec.choose_spec.1
      have hσ_eq : ∀ k, σ_sel k * S.mollifyVec hε (center k) (i_sel k) =
          ‖S.mollifyVec hε (center k)‖ := fun k ↦ (hex_max k).choose_spec.choose_spec.2
      let e := G_idx.equivFin
      let formOf : (Fin d → ℤ) → MetricForm1 (Fin d → ℝ) := fun k ↦
        ⟨convBump d hε (cubeTent M k),
          (isBoundedLip_convBump d hε (isBoundedLip_cubeTent M k)).1,
          fun y ↦ σ_sel k * y (i_sel k), (isLip_coordFun (i_sel k)).smul (σ_sel k)⟩
      let ωSeq : ℕ → MetricForm1 (Fin d → ℝ) := fun p ↦
        if hp : p < G_idx.card then formOf (e.symm ⟨p, hp⟩).1 else MetricForm1.zero
      have hadm : IsAdmissibleMassSeq ωSeq := by
        rw [isAdmissibleMassSeq_iff_real]
        refine ⟨fun p ↦ ?_, fun y ↦ ?_⟩
        · dsimp only [ωSeq]
          split_ifs with hp
          · dsimp only [formOf]
            rw [lipConst_smul, hσ_abs _, one_mul]
            exact lipConst_coordFun_le _
          · simp
        · have hsum_fin : Summable (fun p : ℕ ↦ |(ωSeq p).f y|) :=
            summable_of_ne_finset_zero (s := Finset.range G_idx.card) fun p hp ↦ by
              rw [Finset.mem_range, not_lt] at hp
              simp [ωSeq, not_lt.mpr hp]
          refine ⟨hsum_fin, ?_⟩
          rw [tsum_eq_sum (s := Finset.range G_idx.card) fun p hp ↦ by
            rw [Finset.mem_range, not_lt] at hp
            simp [ωSeq, not_lt.mpr hp]]
          have hbij : (∑ p ∈ Finset.range G_idx.card, |(ωSeq p).f y|) =
              ∑ k ∈ G_idx, convBump d hε (cubeTent M k) y := by
            rw [← Fin.sum_univ_eq_sum_range]
            have heq1 := Fintype.sum_equiv e.symm
              (fun j : Fin G_idx.card ↦ |(ωSeq j.1).f y|)
              (fun k : G_idx ↦ convBump d hε (cubeTent M k.1) y)
              (fun j ↦ by
                simp only [ωSeq, Fin.is_lt, ↓reduceDIte, formOf]
                exact abs_of_nonneg (convBump_nonneg d hε (cubeTent_nonneg M _) y))
            rw [heq1, Finset.sum_coe_sort G_idx (fun k ↦ convBump d hε (cubeTent M k) y)]
          rw [hbij]
          have hint_k : ∀ k ∈ G_idx,
              Integrable (fun z ↦ bumpMollifier d hε z * cubeTent M k (y - z)) volume :=
            fun k _ ↦ integrable_bump_mul_of_bounded hε (isBoundedLip_cubeTent M k).continuous
              (isBoundedLip_cubeTent M k).abs_le_supNorm y
          simp_rw [convBump_apply]
          rw [← integral_finset_sum_local G_idx hint_k]
          calc ∫ z, ∑ k ∈ G_idx, bumpMollifier d hε z * cubeTent M k (y - z)
              ≤ ∫ z, bumpMollifier d hε z * 1 := by
                refine integral_mono_of_nonneg
                  (Eventually.of_forall fun z ↦ Finset.sum_nonneg fun k _ ↦
                    mul_nonneg (bumpMollifier_nonneg d hε z) (cubeTent_nonneg M k _))
                  ((integrable_bumpMollifier d hε).mul_const 1)
                  (Eventually.of_forall fun z ↦ ?_)
                dsimp only; rw [← Finset.mul_sum]
                exact mul_le_mul_of_nonneg_left (sum_cubeTent_le_one M I_box (y - z))
                  (bumpMollifier_nonneg d hε z)
            _ = 1 := by simp [integral_bumpMollifier d hε]
      have hsum_eval_le : ∑ k ∈ G_idx, S (formOf k) ≤ S.totalMass := by
        have h1 := (S.summable_abs_eval_of_admissible hadm).sum_le_tsum
          (Finset.range G_idx.card) (fun _ _ ↦ abs_nonneg _)
        have h2 := h1.trans (S.tsum_abs_eval_le_totalMass hadm)
        have hbij : (∑ k ∈ G_idx, S (formOf k)) ≤
            ∑ p ∈ Finset.range G_idx.card, |S (ωSeq p)| := by
          rw [← Fin.sum_univ_eq_sum_range]
          have heq2 := Fintype.sum_equiv e
            (fun k : G_idx ↦ |S (formOf k.1)|)
            (fun j : Fin G_idx.card ↦ |S (ωSeq j.1)|)
            (fun k ↦ by simp [ωSeq])
          rw [← heq2, Finset.sum_coe_sort G_idx (fun k ↦ |S (formOf k)|)]
          exact Finset.sum_le_sum fun k _ ↦ le_abs_self _
        exact hbij.trans h2
      have hform_eq : ∀ k, S (formOf k) =
          ∫ x, cubeTent M k x * (σ_sel k * S.mollifyVec hε x (i_sel k)) := fun k ↦ by
        dsimp only [formOf]
        rw [S.map_smul_right (σ_sel k) ⟨convBump d hε (cubeTent M k),
          (isBoundedLip_convBump d hε (isBoundedLip_cubeTent M k)).1,
          fun y ↦ y (i_sel k), isLip_coordFun (i_sel k)⟩,
          ← S.integral_mul_eval_bumpMollifier_eq hε (isBoundedLip_cubeTent M k)
            (hasCompactSupport_cubeTent hM_pos k) (isLip_coordFun (i_sel k)),
          ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only [MetricCurrent1.mollifyVec]; ring)
      have hsupp_R2 : ∀ k ∈ G_idx, ∀ x, cubeTent M k x ≠ 0 →
          x ∈ Metric.closedBall (0 : Fin d → ℝ) ((R : ℝ) + 2) := fun k hk x hne ↦ by
        have hx_c := cubeTent_mem_closedBall hM_pos k hne
        rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)]
        intro i
        have hki : k i ∈ I_box := (Fintype.mem_piFinset.mp hk) i
        rw [Finset.mem_Icc] at hki
        have hci : |center k i| ≤ (R : ℝ) + 1 := by
          dsimp only [center]
          rw [abs_div, abs_of_pos hM_r, div_le_iff₀ hM_r, abs_le]
          have h1 : (-(M * R : ℤ) - 1 : ℝ) ≤ (k i : ℝ) := by exact_mod_cast hki.1
          have h2 : (k i : ℝ) ≤ ((M * R : ℤ) + 1 : ℝ) := by exact_mod_cast hki.2
          push_cast at h1 h2
          constructor <;> nlinarith [show (1 : ℝ) ≤ M by exact_mod_cast hM_pos]
        have hxi : |x i - center k i| ≤ 1 / (M : ℝ) := by
          rw [← Real.dist_eq]
          exact (dist_le_pi_dist x (center k) i).trans (Metric.mem_closedBall.mp hx_c)
        have h1M : 1 / (M : ℝ) ≤ 1 := div_le_one_of_le₀
          (by exact_mod_cast hM_pos) hM_r.le
        rw [Real.dist_eq, Pi.zero_apply, sub_zero]
        linarith [abs_sub_abs_le_abs_sub (x i) (center k i)]
      have hpt_diff : ∀ k ∈ G_idx, ∀ x,
          cubeTent M k x * ‖S.mollifyVec hε x‖ ≤
            cubeTent M k x * (σ_sel k * S.mollifyVec hε x (i_sel k)) +
              cubeTent M k x * (2 * (L_v : ℝ) * (1 / (M : ℝ))) := fun k _ x ↦ by
        by_cases h0 : cubeTent M k x = 0
        · simp [h0]
        · have hx_c := cubeTent_mem_closedBall hM_pos k h0
          have hd_v : dist (S.mollifyVec hε x) (S.mollifyVec hε (center k)) ≤
              (L_v : ℝ) * (1 / (M : ℝ)) :=
            (hLv.dist_le_mul x (center k)).trans
              (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hx_c) L_v.coe_nonneg)
          have hcoord_sub : |σ_sel k * S.mollifyVec hε (center k) (i_sel k) -
              σ_sel k * S.mollifyVec hε x (i_sel k)| ≤ (L_v : ℝ) * (1 / (M : ℝ)) := by
            rw [← mul_sub, abs_mul, hσ_abs k, one_mul, abs_sub_comm, ← Real.dist_eq]
            exact (dist_le_pi_dist _ _ (i_sel k)).trans hd_v
          rw [hσ_eq k] at hcoord_sub
          have hnorm_sub : ‖S.mollifyVec hε x‖ - ‖S.mollifyVec hε (center k)‖ ≤
              (L_v : ℝ) * (1 / (M : ℝ)) :=
            (norm_sub_norm_le (S.mollifyVec hε x) (S.mollifyVec hε (center k))).trans
              (by rwa [← dist_eq_norm])
          have hsum_bd : ‖S.mollifyVec hε x‖ ≤
              σ_sel k * S.mollifyVec hε x (i_sel k) + 2 * (L_v : ℝ) * (1 / (M : ℝ)) := by
            linarith [le_abs_self (‖S.mollifyVec hε (center k)‖ -
              σ_sel k * S.mollifyVec hε x (i_sel k))]
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left hsum_bd (cubeTent_nonneg M k x)
      have hint_norm_k : ∀ k, Integrable (fun x ↦ cubeTent M k x * ‖S.mollifyVec hε x‖) volume :=
        fun k ↦ ((isBoundedLip_cubeTent M k).continuous.mul
          hLv.continuous.norm).integrable_of_hasCompactSupport
          (hasCompactSupport_cubeTent hM_pos k).mul_right
      have hint_sig_k : ∀ k, Integrable
          (fun x ↦ cubeTent M k x * (σ_sel k * S.mollifyVec hε x (i_sel k))) volume :=
        fun k ↦ ((isBoundedLip_cubeTent M k).continuous.mul
          (continuous_const.mul ((continuous_apply (i_sel k)).comp
            hLv.continuous))).integrable_of_hasCompactSupport
          (hasCompactSupport_cubeTent hM_pos k).mul_right
      have hint_tent_k : ∀ k : Fin d → ℤ,
          Integrable (fun x ↦ cubeTent M k x * (2 * (L_v : ℝ) * (1 / (M : ℝ)))) volume :=
        fun k ↦ ((isBoundedLip_cubeTent M k).continuous.integrable_of_hasCompactSupport
          (hasCompactSupport_cubeTent hM_pos k)).mul_const _
      have hball_meas : MeasurableSet (Metric.closedBall (0 : Fin d → ℝ) (R : ℝ)) :=
        measurableSet_closedBall
      have hballR2_meas : MeasurableSet (Metric.closedBall (0 : Fin d → ℝ) ((R : ℝ) + 2)) :=
        measurableSet_closedBall
      have hball_int : ∫ x in Metric.closedBall (0 : Fin d → ℝ) (R : ℝ), ‖S.mollifyVec hε x‖ ≤
          ∑ k ∈ G_idx, ∫ x, cubeTent M k x * ‖S.mollifyVec hε x‖ := by
        rw [← integral_indicator hball_meas,
          ← integral_finset_sum_local G_idx (fun k _ ↦ hint_norm_k k)]
        refine integral_mono (hint_norm.indicator hball_meas)
          (integrable_finset_sum_local G_idx fun k _ ↦ hint_norm_k k) fun x ↦ ?_
        dsimp only
        rw [← Finset.sum_mul]
        by_cases hx : x ∈ Metric.closedBall (0 : Fin d → ℝ) (R : ℝ)
        · rw [Set.indicator_of_mem hx, sum_cubeTent_eq_one M R hx, one_mul]
        · rw [Set.indicator_of_notMem hx]
          exact mul_nonneg (Finset.sum_nonneg fun k _ ↦ cubeTent_nonneg M k x) (norm_nonneg _)
      have herr_sum : (∑ k ∈ G_idx, ∫ x, cubeTent M k x * (2 * (L_v : ℝ) * (1 / (M : ℝ)))) ≤
          2 * (L_v : ℝ) * (1 / (M : ℝ)) * V_ball := by
        have hsum_eq : (∑ k ∈ G_idx, ∫ x, cubeTent M k x * (2 * (L_v : ℝ) * (1 / (M : ℝ)))) =
            (2 * (L_v : ℝ) * (1 / (M : ℝ))) *
              ∫ x in Metric.closedBall (0 : Fin d → ℝ) ((R : ℝ) + 2),
                ∑ k ∈ G_idx, cubeTent M k x := by
          rw [← integral_finset_sum_local G_idx (fun k _ ↦ hint_tent_k k)]
          simp_rw [← Finset.sum_mul]
          rw [integral_mul_const, mul_comm,
            setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
              Finset.sum_eq_zero fun k hk ↦ by
                by_contra hne; exact hx (hsupp_R2 k hk x hne)]
        rw [hsum_eq]
        refine (mul_le_mul_of_nonneg_left
          (setIntegral_mono_on
            ((integrable_finset_sum_local G_idx fun k _ ↦
              (isBoundedLip_cubeTent M k).continuous.integrable_of_hasCompactSupport
                (hasCompactSupport_cubeTent hM_pos k)).integrableOn)
            (integrableOn_const measure_closedBall_lt_top.ne)
            hballR2_meas fun x _ ↦ sum_cubeTent_le_one M I_box x)
          (by positivity)).trans_eq ?_
        rw [setIntegral_const, smul_eq_mul, mul_one]
      have htot_step : ∑ k ∈ G_idx, ∫ x, cubeTent M k x * ‖S.mollifyVec hε x‖ ≤
          S.totalMass + 2 * (L_v : ℝ) * (1 / (M : ℝ)) * V_ball := by
        calc ∑ k ∈ G_idx, ∫ x, cubeTent M k x * ‖S.mollifyVec hε x‖
            ≤ ∑ k ∈ G_idx, ((∫ x, cubeTent M k x * (σ_sel k * S.mollifyVec hε x (i_sel k))) +
                (∫ x, cubeTent M k x * (2 * (L_v : ℝ) * (1 / (M : ℝ))))) :=
              Finset.sum_le_sum fun k hk ↦ by
                rw [← integral_add (hint_sig_k k) (hint_tent_k k)]
                exact integral_mono (hint_norm_k k) ((hint_sig_k k).add (hint_tent_k k))
                  (hpt_diff k hk)
          _ = (∑ k ∈ G_idx, S (formOf k)) +
                ∑ k ∈ G_idx, ∫ x, cubeTent M k x * (2 * (L_v : ℝ) * (1 / (M : ℝ))) := by
              rw [Finset.sum_add_distrib]; simp_rw [hform_eq]
          _ ≤ S.totalMass + 2 * (L_v : ℝ) * (1 / (M : ℝ)) * V_ball :=
              add_le_add hsum_eval_le herr_sum
      have hlt_δ : 2 * (L_v : ℝ) * (1 / (M : ℝ)) * V_ball < δ := by
        have hle_B : 2 * (L_v : ℝ) * (1 / (M : ℝ)) * V_ball ≤ B_err * (1 / (M : ℝ)) := by
          rw [show 2 * (L_v : ℝ) * (1 / (M : ℝ)) * V_ball =
            (2 * (L_v : ℝ) * V_ball) * (1 / (M : ℝ)) by ring]
          refine mul_le_mul_of_nonneg_right ?_ (one_div_pos.mpr hM_r).le
          dsimp only [B_err]
          have : 0 ≤ V_ball := ENNReal.toReal_nonneg
          have : 0 ≤ (L_v : ℝ) := L_v.coe_nonneg
          nlinarith
        have hlt_B : B_err * (1 / (M : ℝ)) < δ := by
          rw [mul_one_div, div_lt_iff₀ hM_r]; linarith [(div_lt_iff₀ hδ).mp hM_gt]
        exact hle_B.trans_lt hlt_B
      linarith
  have htend : Tendsto (fun R : ℕ ↦
      ∫ x in Metric.closedBall (0 : Fin d → ℝ) (R : ℝ), ‖S.mollifyVec hε x‖)
      atTop (𝓝 (∫ x, ‖S.mollifyVec hε x‖)) := by
    have hunion : (⋃ R : ℕ, Metric.closedBall (0 : Fin d → ℝ) (R : ℝ)) = univ := by
      ext x; simp only [mem_iUnion, Metric.mem_closedBall, dist_zero_right, mem_univ, iff_true]
      obtain ⟨R, hR⟩ := exists_nat_ge ‖x‖; exact ⟨R, hR⟩
    rw [← setIntegral_univ, ← hunion]
    exact _root_.MeasureTheory.tendsto_setIntegral_of_monotone
      (fun R : ℕ ↦ (measurableSet_closedBall :
        MeasurableSet (Metric.closedBall (0 : Fin d → ℝ) (R : ℝ))))
      (fun _ _ h12 ↦ Metric.closedBall_subset_closedBall (Nat.cast_le.mpr h12))
      hint_norm.integrableOn
  exact le_of_tendsto htend (Eventually.of_forall hball_le)

end

end PaperLib.MeasureTheory
