module

public import PaperLib.Analysis.HerzSpace.Basic
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
public import TauCeti.MeasureTheory.Integral.JohnNirenberg

/-!
# Central Bounded Mean Oscillation Spaces and Dyadic Central-Ball Oscillations

This module develops the theory of central bounded mean oscillation spaces $C\dot{M}O^q(E, F; \mu)$
on pseudometric and finite-dimensional normed measure spaces with a distinguished origin `0 : E`:
the extended central BMO seminorm `MeasureTheory.eCentralBMOSeminorm`, the membership predicate
`MeasureTheory.MemCentralBMO`, the submodule structure `MeasureTheory.centralBMOSubmodule`, the
embeddings $\mathrm{BMO} \subseteq C\dot{M}O^1$,
$\mathrm{BMO}(\mathbb{R}^n) \subseteq C\dot{M}O^q(\mathbb{R}^n)$ ($0 < q < \infty$),
$L^\infty \subseteq C\dot{M}O^q$, and $C\dot{M}O^q \subseteq C\dot{M}O^p$
($0 < p \le q < \infty$), and dyadic logarithmic mean-drift estimates between concentric centered
balls $B(0, r)$ and $B(0, s r)$.

## Main declarations

* `MeasureTheory.eCentralBMOSeminorm`: the extended central BMO seminorm
  $\sup_{r > 0} \mu(B(0, r))^{-1/q} \lVert f - f_{B(0, r)} \rVert_{L^q(B(0, r), \mu)}$.
* `MeasureTheory.eLpNorm_sub_setAverage_ball_le_eCentralBMOSeminorm`,
  `MeasureTheory.eLpNorm_sub_setAverage_herzBall_le_eCentralBMOSeminorm`: $L^q$ oscillation bounds
  on arbitrary centered balls and dyadic balls `herzBall E k`.
* `MeasureTheory.MemCentralBMO`, `MeasureTheory.centralBMOSubmodule`: membership in
  $C\dot{M}O^q(E, F; \mu)$ and its submodule structure for $1 \le q$.
* `MeasureTheory.eCentralBMOSeminorm_one_le_bmoSeminorm`, `MeasureTheory.MemCentralBMO.of_memBMO`,
  `MeasureTheory.exists_eCentralBMOSeminorm_le_mul_bmoSeminorm`,
  `MeasureTheory.MemCentralBMO.of_memBMO_euclidean`,
  `MeasureTheory.eCentralBMOSeminorm_le_two_mul_eLpNorm_top`,
  `MeasureTheory.MemLp.memCentralBMO`, `MeasureTheory.eCentralBMOSeminorm_le_of_le`,
  `MeasureTheory.MemCentralBMO.of_le`: embeddings $\mathrm{BMO} \subseteq C\dot{M}O^q$,
  $L^\infty \subseteq C\dot{M}O^q$, and $C\dot{M}O^q \subseteq C\dot{M}O^p$
  ($0 < p \le q < \infty$).
* `MeasureTheory.centralBMOLogFactor`,
  `MeasureTheory.enorm_setAverage_sub_setAverage_ball_le`,
  `MeasureTheory.enorm_setAverage_ball_div_two_pow_sub_le`,
  `MeasureTheory.enorm_setAverage_ball_mul_two_pow_sub_le`,
  `MeasureTheory.enorm_setAverage_ball_sub_setAverage_smul_ball_le`: subset mean-difference bounds
  and dyadic logarithmic central-ball telescoping inequalities on finite-dimensional real normed
  spaces equipped with an additive Haar measure.
-/

public section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Central BMO Extended Seminorm and Space -/

section PseudoMetricSpace

variable {E F : Type*} [PseudoMetricSpace E] [Zero E] [MeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The extended **central BMO seminorm** `‖f‖_{CṀO^q(μ)}` of `f : E → F` with exponent `q : ℝ≥0∞`
with respect to `μ`: the supremum over all centered open balls `B(0, r)` (`r > 0`) of the
volume-normalized `L^q` mean oscillation
`μ(B(0, r)) ^ (-1 / q) * ‖f - ⨍_{B(0, r)} f‖_{L^q(B(0, r), μ)}`, and `0` when `q = 0`. -/
noncomputable def eCentralBMOSeminorm (μ : Measure E) (q : ℝ≥0∞) (f : E → F) : ℝ≥0∞ :=
  if q = 0 then 0
  else ⨆ (r : ℝ) (_ : 0 < r),
    μ (Metric.ball (0 : E) r) ^ (-(1 / q.toReal)) *
      eLpNorm (fun x ↦ f x - ⨍ y in Metric.ball (0 : E) r, f y ∂μ) q
        (μ.restrict (Metric.ball (0 : E) r))

theorem eCentralBMOSeminorm_def (μ : Measure E) (q : ℝ≥0∞) (f : E → F) :
    eCentralBMOSeminorm μ q f =
      if q = 0 then 0
      else ⨆ (r : ℝ) (_ : 0 < r),
        μ (Metric.ball (0 : E) r) ^ (-(1 / q.toReal)) *
          eLpNorm (fun x ↦ f x - ⨍ y in Metric.ball (0 : E) r, f y ∂μ) q
            (μ.restrict (Metric.ball (0 : E) r)) := by
  rfl

@[simp, grind =]
theorem eCentralBMOSeminorm_exponent_zero (μ : Measure E) (f : E → F) :
    eCentralBMOSeminorm μ 0 f = 0 := by
  simp [eCentralBMOSeminorm_def]

/-- For `q ≠ 0`, `eCentralBMOSeminorm μ q f` is the supremum over `r > 0`. -/
private theorem eCentralBMOSeminorm_eq_iSup {q : ℝ≥0∞} (hq0 : q ≠ 0) (μ : Measure E) (f : E → F) :
    eCentralBMOSeminorm μ q f =
      ⨆ (r : ℝ) (_ : 0 < r),
        μ (Metric.ball (0 : E) r) ^ (-(1 / q.toReal)) *
          eLpNorm (fun x ↦ f x - ⨍ y in Metric.ball (0 : E) r, f y ∂μ) q
            (μ.restrict (Metric.ball (0 : E) r)) := by
  simp [eCentralBMOSeminorm_def, hq0]

/-- The volume-normalized `L^q` mean oscillation of `f` on any centered ball `B(0, r)` (`r > 0`,
`q ≠ 0`) is at most `eCentralBMOSeminorm μ q f`. -/
theorem mul_eLpNorm_sub_setAverage_ball_le_eCentralBMOSeminorm (μ : Measure E) {q : ℝ≥0∞}
    (hq0 : q ≠ 0) (f : E → F) {r : ℝ} (hr : 0 < r) :
    μ (Metric.ball (0 : E) r) ^ (-(1 / q.toReal)) *
      eLpNorm (fun x ↦ f x - ⨍ y in Metric.ball (0 : E) r, f y ∂μ) q
        (μ.restrict (Metric.ball (0 : E) r)) ≤
      eCentralBMOSeminorm μ q f := by
  rw [eCentralBMOSeminorm_eq_iSup hq0]
  exact le_iSup₂_of_le r hr le_rfl

/-- For `q ≠ 0`, the central BMO seminorm is at most `a` if and only if the volume-normalized `L^q`
mean oscillation on every centered open ball `B(0, r)` (`r > 0`) is at most `a`. -/
theorem eCentralBMOSeminorm_le_iff {μ : Measure E} {q : ℝ≥0∞} (hq0 : q ≠ 0) {f : E → F}
    {a : ℝ≥0∞} :
    eCentralBMOSeminorm μ q f ≤ a ↔
      ∀ r : ℝ, 0 < r →
        μ (Metric.ball (0 : E) r) ^ (-(1 / q.toReal)) *
          eLpNorm (fun x ↦ f x - ⨍ y in Metric.ball (0 : E) r, f y ∂μ) q
            (μ.restrict (Metric.ball (0 : E) r)) ≤ a := by
  rw [eCentralBMOSeminorm_eq_iSup hq0, iSup₂_le_iff]

/-- A uniform bound on the volume-normalized `L^q` mean oscillation of `f` over all centered balls
`B(0, r)` (`r > 0`) bounds `eCentralBMOSeminorm μ q f`. -/
theorem eCentralBMOSeminorm_le {μ : Measure E} {q : ℝ≥0∞} {f : E → F} {a : ℝ≥0∞}
    (h : ∀ r : ℝ, 0 < r →
      μ (Metric.ball (0 : E) r) ^ (-(1 / q.toReal)) *
        eLpNorm (fun x ↦ f x - ⨍ y in Metric.ball (0 : E) r, f y ∂μ) q
          (μ.restrict (Metric.ball (0 : E) r)) ≤ a) :
    eCentralBMOSeminorm μ q f ≤ a := by
  by_cases hq0 : q = 0
  · subst hq0; simp
  · exact (eCentralBMOSeminorm_le_iff hq0).mpr h

/-- For any centered open ball `B(0, r)` (`r > 0`, `q ≠ 0`) of finite measure, the `L^q` deviation
of `f` from its ball average `⨍_{B(0, r)} f` is at most
`μ(B(0, r)) ^ (1 / q) * eCentralBMOSeminorm μ q f`. -/
theorem eLpNorm_sub_setAverage_ball_le_eCentralBMOSeminorm {μ : Measure E} {q : ℝ≥0∞}
    (hq0 : q ≠ 0) (f : E → F) {r : ℝ} (hr : 0 < r) (htop : μ (Metric.ball (0 : E) r) ≠ ∞) :
    eLpNorm (fun x ↦ f x - ⨍ y in Metric.ball (0 : E) r, f y ∂μ) q
      (μ.restrict (Metric.ball (0 : E) r)) ≤
      μ (Metric.ball (0 : E) r) ^ (1 / q.toReal) * eCentralBMOSeminorm μ q f := by
  rcases eq_or_ne (μ (Metric.ball (0 : E) r)) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.mpr h0]
  calc eLpNorm (fun x ↦ f x - ⨍ y in Metric.ball (0 : E) r, f y ∂μ) q
        (μ.restrict (Metric.ball (0 : E) r))
    _ = μ (Metric.ball (0 : E) r) ^ (1 / q.toReal) *
          (μ (Metric.ball (0 : E) r) ^ (-(1 / q.toReal)) *
            eLpNorm (fun x ↦ f x - ⨍ y in Metric.ball (0 : E) r, f y ∂μ) q
              (μ.restrict (Metric.ball (0 : E) r))) := by
        rw [← mul_assoc, ← ENNReal.rpow_add _ _ h0 htop, add_neg_cancel, ENNReal.rpow_zero,
          one_mul]
    _ ≤ μ (Metric.ball (0 : E) r) ^ (1 / q.toReal) * eCentralBMOSeminorm μ q f :=
        mul_le_mul_right (mul_eLpNorm_sub_setAverage_ball_le_eCentralBMOSeminorm μ hq0 f hr) _

/-- For any dyadic ball `B_k = herzBall E k` (`q ≠ 0`) of finite measure, the `L^q` deviation of
`f` from its dyadic-ball average `⨍_{B_k} f` is at most
`μ(B_k) ^ (1 / q) * eCentralBMOSeminorm μ q f`. -/
theorem eLpNorm_sub_setAverage_herzBall_le_eCentralBMOSeminorm {μ : Measure E} {q : ℝ≥0∞}
    (hq0 : q ≠ 0) (f : E → F) (k : ℤ) (htop : μ (herzBall E k) ≠ ∞) :
    eLpNorm (fun x ↦ f x - ⨍ y in herzBall E k, f y ∂μ) q (μ.restrict (herzBall E k)) ≤
      μ (herzBall E k) ^ (1 / q.toReal) * eCentralBMOSeminorm μ q f :=
  eLpNorm_sub_setAverage_ball_le_eCentralBMOSeminorm hq0 f (zpow_pos two_pos k) htop

/-- The central BMO seminorm of the zero function vanishes. -/
@[simp, grind =]
theorem eCentralBMOSeminorm_zero (μ : Measure E) (q : ℝ≥0∞) :
    eCentralBMOSeminorm μ q (0 : E → F) = 0 := by
  refine le_antisymm (eCentralBMOSeminorm_le fun r _ ↦ ?_) zero_le
  simp

/-- The central BMO seminorm of a constant function vanishes when `q ≠ ∞`. -/
@[simp]
theorem eCentralBMOSeminorm_const [CompleteSpace F] (μ : Measure E) {q : ℝ≥0∞} (hq : q ≠ ∞)
    (b : F) : eCentralBMOSeminorm μ q (fun _ : E ↦ b) = 0 := by
  by_cases hq0 : q = 0
  · subst hq0; simp
  refine le_antisymm (eCentralBMOSeminorm_le fun r _ ↦ ?_) zero_le
  set B := Metric.ball (0 : E) r
  rcases eq_or_ne (μ B) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.mpr h0]
  rcases eq_or_ne (μ B) ∞ with htop | htop
  · have hneg : -(1 / q.toReal) < 0 :=
      neg_neg_of_pos (one_div_pos.mpr (ENNReal.toReal_pos hq0 hq))
    rw [htop, ENNReal.top_rpow_of_neg hneg, zero_mul]
  rw [setAverage_const h0 htop b]
  simp

/-- The central BMO seminorm depends only on the `μ`-a.e. equivalence class of `f`. -/
theorem eCentralBMOSeminorm_congr_ae {μ : Measure E} {q : ℝ≥0∞} {f g : E → F} (h : f =ᵐ[μ] g) :
    eCentralBMOSeminorm μ q f = eCentralBMOSeminorm μ q g := by
  by_cases hq0 : q = 0
  · subst hq0; simp
  simp only [eCentralBMOSeminorm_eq_iSup hq0]
  congr 1; ext r; congr 1; ext _
  have hr : f =ᵐ[μ.restrict (Metric.ball (0 : E) r)] g := ae_restrict_of_ae h
  rw [average_congr hr]
  congr 1
  exact eLpNorm_congr_ae (hr.mono fun x hx ↦ by simp [hx])

omit [PseudoMetricSpace E] [Zero E] [NormedSpace ℝ F] in
/-- On a set `s` of finite measure, if `f` is not integrable on `s` and `1 ≤ q`, then the `L^q`
distance of `f` from any constant `c` on `s` is infinite. -/
private theorem eLpNorm_sub_const_eq_top_of_not_integrableOn {μ : Measure E} {s : Set E}
    (hs : μ s ≠ ∞) {q : ℝ≥0∞} (hq : 1 ≤ q) {f : E → F} (hfs : ¬ IntegrableOn f s μ) (c : F) :
    eLpNorm (fun x ↦ f x - c) q (μ.restrict s) = ∞ := by
  by_contra hne
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hs
  have hmem : MemLp (fun x ↦ f x - c) q (μ.restrict s) :=
    memLp_iff.mpr (lt_top_iff_ne_top.mpr hne)
  have hint : IntegrableOn (fun x ↦ f x - c) s μ := hmem.integrable hq
  exact hfs ((hint.add (integrableOn_const hs)).congr (.of_forall fun x ↦ by simp))

/-- Adding a constant to `f` leaves `eCentralBMOSeminorm μ q f` unchanged for `1 ≤ q < ∞`. -/
@[simp]
theorem eCentralBMOSeminorm_add_const [CompleteSpace F] {μ : Measure E} {q : ℝ≥0∞}
    (hq1 : 1 ≤ q) (hq : q ≠ ∞) (f : E → F) (b : F) :
    eCentralBMOSeminorm μ q (fun x ↦ f x + b) = eCentralBMOSeminorm μ q f := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  simp only [eCentralBMOSeminorm_eq_iSup hq0]
  congr 1; ext r; congr 1; ext _
  set B := Metric.ball (0 : E) r
  rcases eq_or_ne (μ B) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.mpr h0]
  rcases eq_or_ne (μ B) ∞ with htop | htop
  · have hneg : -(1 / q.toReal) < 0 :=
      neg_neg_of_pos (one_div_pos.mpr (ENNReal.toReal_pos hq0 hq))
    rw [htop, ENNReal.top_rpow_of_neg hneg, zero_mul, zero_mul]
  have : IsFiniteMeasure (μ.restrict B) := isFiniteMeasure_restrict.mpr htop
  by_cases hfs : IntegrableOn f B μ
  · have havg : ⨍ z in B, (f z + b) ∂μ = (⨍ z in B, f z ∂μ) + b := by
      have h := average_add hfs (integrable_const b)
      simp only [Pi.add_apply] at h
      rw [h, setAverage_const h0 htop]
    simp_rw [havg, add_sub_add_right_eq_sub]
  · have hfbs : ¬ IntegrableOn (fun x ↦ f x + b) B μ := fun h ↦
      hfs (integrable_add_const_iff.mp h)
    rw [eLpNorm_sub_const_eq_top_of_not_integrableOn htop hq1 hfs,
      eLpNorm_sub_const_eq_top_of_not_integrableOn htop hq1 hfbs]

/-- The central BMO seminorm is homogeneous: `‖c • f‖_{CṀO^q(μ)} = ‖c‖ₑ * ‖f‖_{CṀO^q(μ)}`. -/
@[simp, grind =]
theorem eCentralBMOSeminorm_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F]
    [NormSMulClass 𝕜 F] [SMulCommClass ℝ 𝕜 F] (μ : Measure E) (q : ℝ≥0∞) (c : 𝕜) (f : E → F) :
    eCentralBMOSeminorm μ q (c • f) = ‖c‖ₑ * eCentralBMOSeminorm μ q f := by
  by_cases hq0 : q = 0
  · subst hq0; simp
  simp only [eCentralBMOSeminorm_eq_iSup hq0, ENNReal.mul_iSup]
  congr 1; ext r; congr 1; ext _
  have havg : ⨍ y in Metric.ball (0 : E) r, c • f y ∂μ =
      c • ⨍ y in Metric.ball (0 : E) r, f y ∂μ := by
    simp only [setAverage_eq, integral_smul, smul_comm _ c]
  have hfun : (fun x ↦ (c • f) x - ⨍ y in Metric.ball (0 : E) r, (c • f) y ∂μ) =
      c • fun x ↦ f x - ⨍ y in Metric.ball (0 : E) r, f y ∂μ := by
    ext x; simp only [Pi.smul_apply, havg, smul_sub]
  rw [hfun, eLpNorm_const_smul, mul_left_comm]

/-- The central BMO seminorm is invariant under negation. -/
@[simp, grind =]
theorem eCentralBMOSeminorm_neg (μ : Measure E) (q : ℝ≥0∞) (f : E → F) :
    eCentralBMOSeminorm μ q (-f) = eCentralBMOSeminorm μ q f := by
  simpa using eCentralBMOSeminorm_const_smul (μ := μ) (q := q) (-1 : ℝ) f

/-- Minkowski subadditivity of `eCentralBMOSeminorm` for `1 ≤ q`. -/
theorem eCentralBMOSeminorm_add_le {μ : Measure E} {q : ℝ≥0∞} (hq : 1 ≤ q) (f g : E → F) :
    eCentralBMOSeminorm μ q (f + g) ≤
      eCentralBMOSeminorm μ q f + eCentralBMOSeminorm μ q g := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  refine eCentralBMOSeminorm_le fun r hr ↦ ?_
  set B := Metric.ball (0 : E) r
  rcases eq_or_ne (μ B) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.mpr h0]
  rcases eq_or_ne (μ B) ∞ with htop | htop
  · have havg_zero (h : E → F) : ⨍ y in B, h y ∂μ = 0 := by
      simp [setAverage_eq, measureReal_def, htop]
    simp only [Pi.add_apply, havg_zero, sub_zero]
    calc μ B ^ (-(1 / q.toReal)) * eLpNorm (fun x ↦ f x + g x) q (μ.restrict B)
      _ ≤ μ B ^ (-(1 / q.toReal)) *
            (eLpNorm f q (μ.restrict B) + eLpNorm g q (μ.restrict B)) :=
          mul_le_mul_right (eLpNorm_add_le hq) _
      _ = μ B ^ (-(1 / q.toReal)) *
            eLpNorm (fun x ↦ f x - ⨍ y in B, f y ∂μ) q (μ.restrict B) +
          μ B ^ (-(1 / q.toReal)) *
            eLpNorm (fun x ↦ g x - ⨍ y in B, g y ∂μ) q (μ.restrict B) := by
          simp only [havg_zero, sub_zero, mul_add]
      _ ≤ eCentralBMOSeminorm μ q f + eCentralBMOSeminorm μ q g :=
          add_le_add (mul_eLpNorm_sub_setAverage_ball_le_eCentralBMOSeminorm μ hq0 f hr)
            (mul_eLpNorm_sub_setAverage_ball_le_eCentralBMOSeminorm μ hq0 g hr)
  have hpow_ne_zero : μ B ^ (-(1 / q.toReal)) ≠ 0 := by
    simp [ENNReal.rpow_eq_zero_iff, h0, htop]
  by_cases hfs : IntegrableOn f B μ
  swap
  · have hftop : μ B ^ (-(1 / q.toReal)) *
        eLpNorm (fun x ↦ f x - ⨍ y in B, f y ∂μ) q (μ.restrict B) = ∞ := by
      rw [eLpNorm_sub_const_eq_top_of_not_integrableOn htop hq hfs,
        ENNReal.mul_top hpow_ne_zero]
    have hfle : ∞ ≤ eCentralBMOSeminorm μ q f :=
      hftop ▸ mul_eLpNorm_sub_setAverage_ball_le_eCentralBMOSeminorm μ hq0 f hr
    simp [top_unique hfle]
  by_cases hgs : IntegrableOn g B μ
  swap
  · have hgtop : μ B ^ (-(1 / q.toReal)) *
        eLpNorm (fun x ↦ g x - ⨍ y in B, g y ∂μ) q (μ.restrict B) = ∞ := by
      rw [eLpNorm_sub_const_eq_top_of_not_integrableOn htop hq hgs,
        ENNReal.mul_top hpow_ne_zero]
    have hgle : ∞ ≤ eCentralBMOSeminorm μ q g :=
      hgtop ▸ mul_eLpNorm_sub_setAverage_ball_le_eCentralBMOSeminorm μ hq0 g hr
    simp [top_unique hgle]
  have havg : ⨍ y in B, (f y + g y) ∂μ = (⨍ y in B, f y ∂μ) + ⨍ y in B, g y ∂μ :=
    average_add hfs hgs
  have hfun : (fun x ↦ (f + g) x - ⨍ y in B, (f + g) y ∂μ) =
      (fun x ↦ f x - ⨍ y in B, f y ∂μ) + (fun x ↦ g x - ⨍ y in B, g y ∂μ) := by
    ext x
    simp only [Pi.add_apply]
    rw [havg, add_sub_add_comm]
  calc μ B ^ (-(1 / q.toReal)) *
        eLpNorm (fun x ↦ (f + g) x - ⨍ y in B, (f + g) y ∂μ) q (μ.restrict B)
    _ ≤ μ B ^ (-(1 / q.toReal)) *
          (eLpNorm (fun x ↦ f x - ⨍ y in B, f y ∂μ) q (μ.restrict B) +
            eLpNorm (fun x ↦ g x - ⨍ y in B, g y ∂μ) q (μ.restrict B)) := by
        rw [hfun]; exact mul_le_mul_right (eLpNorm_add_le hq) _
    _ = μ B ^ (-(1 / q.toReal)) *
          eLpNorm (fun x ↦ f x - ⨍ y in B, f y ∂μ) q (μ.restrict B) +
        μ B ^ (-(1 / q.toReal)) *
          eLpNorm (fun x ↦ g x - ⨍ y in B, g y ∂μ) q (μ.restrict B) := mul_add _ _ _
    _ ≤ eCentralBMOSeminorm μ q f + eCentralBMOSeminorm μ q g :=
        add_le_add (mul_eLpNorm_sub_setAverage_ball_le_eCentralBMOSeminorm μ hq0 f hr)
          (mul_eLpNorm_sub_setAverage_ball_le_eCentralBMOSeminorm μ hq0 g hr)

/-- Minkowski difference inequality for `eCentralBMOSeminorm` (`1 ≤ q`). -/
theorem eCentralBMOSeminorm_sub_le {μ : Measure E} {q : ℝ≥0∞} (hq : 1 ≤ q) (f g : E → F) :
    eCentralBMOSeminorm μ q (f - g) ≤
      eCentralBMOSeminorm μ q f + eCentralBMOSeminorm μ q g := by
  simpa [sub_eq_add_neg] using eCentralBMOSeminorm_add_le hq f (-g)

/-- Membership in the **central BMO space** $C\dot{M}O^q(E, F; \mu)$: `f` is locally integrable
with respect to `μ` and `eCentralBMOSeminorm μ q f < ∞`. -/
def MemCentralBMO (μ : Measure E) (q : ℝ≥0∞) (f : E → F) : Prop :=
  LocallyIntegrable f μ ∧ eCentralBMOSeminorm μ q f < ∞

theorem memCentralBMO_def (μ : Measure E) (q : ℝ≥0∞) (f : E → F) :
    MemCentralBMO μ q f = (LocallyIntegrable f μ ∧ eCentralBMOSeminorm μ q f < ∞) := by
  rfl

@[simp, grind =]
theorem memCentralBMO_iff {μ : Measure E} {q : ℝ≥0∞} {f : E → F} :
    MemCentralBMO μ q f ↔ LocallyIntegrable f μ ∧ eCentralBMOSeminorm μ q f < ∞ := Iff.rfl

theorem MemCentralBMO.locallyIntegrable {μ : Measure E} {q : ℝ≥0∞} {f : E → F}
    (hf : MemCentralBMO μ q f) : LocallyIntegrable f μ := hf.1

theorem MemCentralBMO.eCentralBMOSeminorm_lt_top {μ : Measure E} {q : ℝ≥0∞} {f : E → F}
    (hf : MemCentralBMO μ q f) : eCentralBMOSeminorm μ q f < ∞ := hf.2

theorem MemCentralBMO.eCentralBMOSeminorm_ne_top {μ : Measure E} {q : ℝ≥0∞} {f : E → F}
    (hf : MemCentralBMO μ q f) : eCentralBMOSeminorm μ q f ≠ ∞ := hf.2.ne

theorem MemCentralBMO.congr_ae {μ : Measure E} {q : ℝ≥0∞} {f g : E → F}
    (hf : MemCentralBMO μ q f) (h : f =ᵐ[μ] g) : MemCentralBMO μ q g :=
  ⟨hf.1.congr h, eCentralBMOSeminorm_congr_ae h ▸ hf.2⟩

theorem memCentralBMO_zero (μ : Measure E) (q : ℝ≥0∞) :
    MemCentralBMO μ q (0 : E → F) :=
  ⟨locallyIntegrable_zero, by simp⟩

theorem memCentralBMO_const {μ : Measure E} [IsLocallyFiniteMeasure μ] [CompleteSpace F]
    {q : ℝ≥0∞} (hq : q ≠ ∞) (b : F) : MemCentralBMO μ q (fun _ : E ↦ b) :=
  ⟨locallyIntegrable_const b, by simp [hq]⟩

theorem MemCentralBMO.const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F]
    [NormSMulClass 𝕜 F] [SMulCommClass ℝ 𝕜 F] {μ : Measure E} {q : ℝ≥0∞} {f : E → F}
    (hf : MemCentralBMO μ q f) (c : 𝕜) : MemCentralBMO μ q (c • f) :=
  ⟨hf.1.smul c, by
    rw [eCentralBMOSeminorm_const_smul]
    exact ENNReal.mul_lt_top eNorm_lt_top hf.2⟩

theorem MemCentralBMO.neg {μ : Measure E} {q : ℝ≥0∞} {f : E → F}
    (hf : MemCentralBMO μ q f) : MemCentralBMO μ q (-f) :=
  ⟨hf.1.neg, by rw [eCentralBMOSeminorm_neg]; exact hf.2⟩

theorem MemCentralBMO.add {μ : Measure E} {q : ℝ≥0∞} (hq : 1 ≤ q) {f g : E → F}
    (hf : MemCentralBMO μ q f) (hg : MemCentralBMO μ q g) : MemCentralBMO μ q (f + g) :=
  ⟨hf.1.add hg.1,
    (eCentralBMOSeminorm_add_le hq f g).trans_lt (ENNReal.add_lt_top.mpr ⟨hf.2, hg.2⟩)⟩

theorem MemCentralBMO.sub {μ : Measure E} {q : ℝ≥0∞} (hq : 1 ≤ q) {f g : E → F}
    (hf : MemCentralBMO μ q f) (hg : MemCentralBMO μ q g) : MemCentralBMO μ q (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hq hg.neg

/-- The central BMO space $C\dot{M}O^q(E, F; \mu)$ as a `𝕜`-submodule of `E → F` for `1 ≤ q`. -/
def centralBMOSubmodule (𝕜 : Type*) [NormedDivisionRing 𝕜] [Module 𝕜 F] [NormSMulClass 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (μ : Measure E) {q : ℝ≥0∞} (hq : 1 ≤ q) : Submodule 𝕜 (E → F) where
  carrier := {f | MemCentralBMO μ q f}
  zero_mem' := memCentralBMO_zero μ q
  add_mem' hf hg := hf.add hq hg
  smul_mem' c _ hf := hf.const_smul c

@[simp, grind =]
theorem mem_centralBMOSubmodule_iff {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F]
    [NormSMulClass 𝕜 F] [SMulCommClass ℝ 𝕜 F] (μ : Measure E) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {f : E → F} : f ∈ centralBMOSubmodule 𝕜 μ hq ↔ MemCentralBMO μ q f := Iff.rfl

/-! ### 2. Embeddings Between $\mathrm{BMO}$, $L^\infty$, and $C\dot{M}O^q$ -/

/-- **Embedding $\mathrm{BMO} \subseteq C\dot{M}O^1$**: for an a.e. strongly measurable `f`, the
central BMO seminorm at exponent `q = 1` is at most the classical BMO seminorm
`TauCeti.bmoSeminorm f μ`. -/
theorem eCentralBMOSeminorm_one_le_bmoSeminorm {μ : Measure E} {f : E → F}
    (hf : AEStronglyMeasurable f μ) :
    eCentralBMOSeminorm μ 1 f ≤ TauCeti.bmoSeminorm f μ := by
  refine eCentralBMOSeminorm_le fun r _ ↦ ?_
  set B := Metric.ball (0 : E) r
  have hmeas : AEStronglyMeasurable (fun x ↦ f x - ⨍ y in B, f y ∂μ) (μ.restrict B) :=
    hf.restrict.sub aestronglyMeasurable_const
  rw [ENNReal.toReal_one, div_one, ENNReal.rpow_neg_one,
    eLpNorm_one_eq_lintegral_eNorm hmeas, ← ENNReal.div_eq_inv_mul, ← setLAverage_eq]
  exact TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm f μ (0 : E) r

/-- Every function of bounded mean oscillation on a second-countable pseudometric space belongs to
$C\dot{M}O^1(E, F; \mu)$. -/
theorem MemCentralBMO.of_memBMO [SecondCountableTopology E] {μ : Measure E} {f : E → F}
    (hf : TauCeti.MemBMO f μ) : MemCentralBMO μ 1 f :=
  ⟨hf.locallyIntegrable,
    (eCentralBMOSeminorm_one_le_bmoSeminorm hf.locallyIntegrable.aestronglyMeasurable).trans_lt
      hf.bmoSeminorm_lt_top⟩

/-- **John–Nirenberg embedding $\mathrm{BMO}(\mathbb{R}^n) \subseteq C\dot{M}O^q(\mathbb{R}^n)$ for
all $0 < q < \infty$**: on `EuclideanSpace ℝ ι` (`[Fintype ι]`) with an additive Haar measure `μ`,
there exists a constant `C : ℝ≥0` depending only on `ι` and `q` such that every locally integrable
Banach-valued function `f` satisfies
`eCentralBMOSeminorm μ q f ≤ C * TauCeti.bmoSeminorm f μ`. -/
theorem exists_eCentralBMOSeminorm_le_mul_bmoSeminorm {ι : Type*} [Fintype ι]
    {q : ℝ≥0∞} (hq0 : 0 < q) (hq_top : q ≠ ∞) :
    ∃ C : ℝ≥0, ∀ {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
      {f : EuclideanSpace ℝ ι → G}, LocallyIntegrable f μ →
        eCentralBMOSeminorm μ q f ≤ (C : ℝ≥0∞) * TauCeti.bmoSeminorm f μ := by
  have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0.ne' hq_top
  obtain ⟨C₀, hC₀⟩ :=
    TauCeti.exists_setLAverage_enorm_sub_setAverage_rpow_le_mul_bmoSeminorm_rpow (ι := ι) hqr
  refine ⟨C₀ ^ (1 / q.toReal), fun {G} _ _ _ μ _ f hf ↦ ?_⟩
  refine eCentralBMOSeminorm_le fun r _ ↦ ?_
  set B : Set (EuclideanSpace ℝ ι) := Metric.ball (0 : EuclideanSpace ℝ ι) r
  have hmeas : AEStronglyMeasurable (fun x ↦ f x - ⨍ y in B, f y ∂μ) (μ.restrict B) :=
    hf.aestronglyMeasurable.restrict.sub aestronglyMeasurable_const
  have hjn := hC₀ hf (0 : EuclideanSpace ℝ ι) r
  have hlhs :
      μ B ^ (-(1 / q.toReal)) * eLpNorm (fun x ↦ f x - ⨍ y in B, f y ∂μ) q (μ.restrict B) =
        (⨍⁻ x in B, ‖f x - ⨍ y in B, f y ∂μ‖ₑ ^ q.toReal ∂μ) ^ (1 / q.toReal) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0.ne' hq_top hmeas, setLAverage_eq,
      ENNReal.div_eq_inv_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.inv_rpow,
      ← ENNReal.rpow_neg]
  rw [hlhs]
  calc (⨍⁻ x in B, ‖f x - ⨍ y in B, f y ∂μ‖ₑ ^ q.toReal ∂μ) ^ (1 / q.toReal)
    _ ≤ ((C₀ : ℝ≥0∞) * TauCeti.bmoSeminorm f μ ^ q.toReal) ^ (1 / q.toReal) :=
        ENNReal.rpow_le_rpow hjn (by positivity)
    _ = ((C₀ : ℝ≥0∞) ^ (1 / q.toReal)) * TauCeti.bmoSeminorm f μ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hqr.ne', ENNReal.rpow_one]
    _ = ((C₀ ^ (1 / q.toReal) : ℝ≥0) : ℝ≥0∞) * TauCeti.bmoSeminorm f μ := by
        rw [ENNReal.coe_rpow_of_nonneg C₀ (by positivity)]

/-- On `EuclideanSpace ℝ ι` (`[Fintype ι]`) with an additive Haar measure `μ`, every Banach-valued
function in `BMO` belongs to $C\dot{M}O^q(\mu)$ for every $0 < q < \infty$. -/
theorem MemCentralBMO.of_memBMO_euclidean {ι : Type*} [Fintype ι] [CompleteSpace F]
    {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure] {q : ℝ≥0∞} (hq0 : 0 < q)
    (hq_top : q ≠ ∞) {f : EuclideanSpace ℝ ι → F} (hf : TauCeti.MemBMO f μ) :
    MemCentralBMO μ q f := by
  obtain ⟨C, hC⟩ := exists_eCentralBMOSeminorm_le_mul_bmoSeminorm (ι := ι) hq0 hq_top
  exact ⟨hf.locallyIntegrable, (hC hf.locallyIntegrable).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.bmoSeminorm_lt_top)⟩

/-- **Monotonicity in the exponent ($C\dot{M}O^q \subseteq C\dot{M}O^p$ for
$0 < p \le q < \infty$)**: by Hölder's inequality on each centered ball `B(0, r)`, the normalized
`L^p` mean oscillation is bounded by the normalized `L^q` mean oscillation. -/
theorem eCentralBMOSeminorm_le_of_le {μ : Measure E} {p q : ℝ≥0∞} (hp : 0 < p) (hpq : p ≤ q)
    (hq : q ≠ ∞) (f : E → F) :
    eCentralBMOSeminorm μ p f ≤ eCentralBMOSeminorm μ q f := by
  have hp0 : p ≠ 0 := hp.ne'
  have hq0 : q ≠ 0 := (hp.trans_le hpq).ne'
  have hp_top : p ≠ ∞ := (hpq.trans_lt hq.lt_top).ne
  refine eCentralBMOSeminorm_le fun r hr ↦ ?_
  set B := Metric.ball (0 : E) r
  rcases eq_or_ne (μ B) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.mpr h0]
  rcases eq_or_ne (μ B) ∞ with htop | htop
  · have hneg : -(1 / p.toReal) < 0 :=
      neg_neg_of_pos (one_div_pos.mpr (ENNReal.toReal_pos hp0 hp_top))
    rw [htop, ENNReal.top_rpow_of_neg hneg, zero_mul]
    exact zero_le
  have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
    (μ := μ.restrict B) (f := fun x ↦ f x - ⨍ y in B, f y ∂μ) hpq hp
  rw [Measure.restrict_apply_univ] at hholder
  calc μ B ^ (-(1 / p.toReal)) *
        eLpNorm (fun x ↦ f x - ⨍ y in B, f y ∂μ) p (μ.restrict B)
    _ ≤ μ B ^ (-(1 / p.toReal)) *
          (eLpNorm (fun x ↦ f x - ⨍ y in B, f y ∂μ) q (μ.restrict B) *
            μ B ^ (1 / p.toReal - 1 / q.toReal)) :=
        mul_le_mul_right hholder _
    _ = (μ B ^ (-(1 / p.toReal)) * μ B ^ (1 / p.toReal - 1 / q.toReal)) *
          eLpNorm (fun x ↦ f x - ⨍ y in B, f y ∂μ) q (μ.restrict B) := by ring
    _ = μ B ^ (-(1 / q.toReal)) *
          eLpNorm (fun x ↦ f x - ⨍ y in B, f y ∂μ) q (μ.restrict B) := by
        rw [← ENNReal.rpow_add _ _ h0 htop]
        congr 2; ring
    _ ≤ eCentralBMOSeminorm μ q f :=
        mul_eLpNorm_sub_setAverage_ball_le_eCentralBMOSeminorm μ hq0 f hr

/-- Membership embedding $C\dot{M}O^q(E, F; \mu) \subseteq C\dot{M}O^p(E, F; \mu)$ for
$0 < p \le q < \infty$. -/
theorem MemCentralBMO.of_le {μ : Measure E} {p q : ℝ≥0∞} (hp : 0 < p) (hpq : p ≤ q)
    (hq : q ≠ ∞) {f : E → F} (hf : MemCentralBMO μ q f) : MemCentralBMO μ p f :=
  ⟨hf.1, (eCentralBMOSeminorm_le_of_le hp hpq hq f).trans_lt hf.2⟩

/-- **Embedding $L^\infty \subseteq C\dot{M}O^q$**: `‖f‖_{CṀO^q(μ)} ≤ 2 ‖f‖_{L^∞(μ)}`. -/
theorem eCentralBMOSeminorm_le_two_mul_eLpNorm_top (μ : Measure E) (q : ℝ≥0∞) (f : E → F) :
    eCentralBMOSeminorm μ q f ≤ 2 * eLpNorm f ∞ μ := by
  by_cases hfm : AEStronglyMeasurable f μ
  swap
  · simp [eLpNorm_of_not_aestronglyMeasurable hfm, ENNReal.mul_top]
  by_cases hq0 : q = 0
  · subst hq0; simp
  refine eCentralBMOSeminorm_le fun r _ ↦ ?_
  set B := Metric.ball (0 : E) r
  have hmeas : AEStronglyMeasurable (fun x ↦ f x - ⨍ y in B, f y ∂μ) (μ.restrict B) :=
    hfm.restrict.sub aestronglyMeasurable_const
  have hae : ∀ᵐ y ∂μ.restrict B, ‖f y‖ₑ ≤ eLpNorm f ∞ μ :=
    ae_restrict_of_ae (ae_le_eLpNormEssSup.mono fun _ hy ↦ hy.trans eLpNormEssSup_le_eLpNorm_top)
  have havg : ‖⨍ z in B, f z ∂μ‖ₑ ≤ eLpNorm f ∞ μ :=
    (TauCeti.enorm_setAverage_le_setLAverage μ f B).trans
      ((laverage_le_essSup _).trans (essSup_le_of_ae_le _ hae))
  have hsub_ae : ∀ᵐ y ∂μ.restrict B, ‖f y - ⨍ z in B, f z ∂μ‖ₑ ≤ 2 * eLpNorm f ∞ μ :=
    hae.mono fun y hy ↦ by
      rw [two_mul]
      exact eNorm_sub_le.trans (add_le_add hy havg)
  have htop_bound : eLpNorm (fun x ↦ f x - ⨍ y in B, f y ∂μ) ∞ (μ.restrict B) ≤
      2 * eLpNorm f ∞ μ := by
    rw [eLpNorm_exponent_top hmeas, eLpNormEssSup]
    exact essSup_le_of_ae_le _ hsub_ae
  rcases eq_or_ne q ∞ with rfl | hq
  · simpa using htop_bound
  rcases eq_or_ne (μ B) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.mpr h0]
  rcases eq_or_ne (μ B) ∞ with htop | htop
  · have hneg : -(1 / q.toReal) < 0 :=
      neg_neg_of_pos (one_div_pos.mpr (ENNReal.toReal_pos hq0 hq))
    rw [htop, ENNReal.top_rpow_of_neg hneg, zero_mul]
    exact zero_le
  have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (μ := μ.restrict B) (p := q) (q := ∞) le_top hmeas
  rw [Measure.restrict_apply_univ, ENNReal.toReal_top, _root_.div_zero, sub_zero] at hholder
  calc μ B ^ (-(1 / q.toReal)) *
        eLpNorm (fun x ↦ f x - ⨍ y in B, f y ∂μ) q (μ.restrict B)
    _ ≤ μ B ^ (-(1 / q.toReal)) *
          (eLpNorm (fun x ↦ f x - ⨍ y in B, f y ∂μ) ∞ (μ.restrict B) *
            μ B ^ (1 / q.toReal)) :=
        mul_le_mul_right hholder _
    _ = (μ B ^ (-(1 / q.toReal)) * μ B ^ (1 / q.toReal)) *
          eLpNorm (fun x ↦ f x - ⨍ y in B, f y ∂μ) ∞ (μ.restrict B) := by ring
    _ = eLpNorm (fun x ↦ f x - ⨍ y in B, f y ∂μ) ∞ (μ.restrict B) := by
        rw [← ENNReal.rpow_add _ _ h0 htop, neg_add_cancel, ENNReal.rpow_zero, one_mul]
    _ ≤ 2 * eLpNorm f ∞ μ := htop_bound

/-- Essentially bounded functions on a locally finite measure space belong to
$C\dot{M}O^q(E, F; \mu)$ for every `q : ℝ≥0∞`. -/
theorem MemLp.memCentralBMO {μ : Measure E} [IsLocallyFiniteMeasure μ] {f : E → F}
    (hf : MemLp f ∞ μ) (q : ℝ≥0∞) : MemCentralBMO μ q f :=
  ⟨hf.locallyIntegrable le_top, (eCentralBMOSeminorm_le_two_mul_eLpNorm_top μ q f).trans_lt
    (ENNReal.mul_lt_top (by simp) hf.eLpNorm_lt_top)⟩

/-! ### 3. Central-Ball Mean Oscillation and Dyadic Logarithmic Telescoping -/

/-- The logarithmic scale factor governing the mean drift between centered balls `B(0, r)` and
`B(0, s * r)`: `log (2 / s)` for `s < 1` and `log (2 * s)` for `s ≥ 1`. -/
noncomputable def centralBMOLogFactor (s : ℝ) : ℝ :=
  if s < 1 then Real.log (2 / s) else Real.log (2 * s)

theorem centralBMOLogFactor_def (s : ℝ) :
    centralBMOLogFactor s = if s < 1 then Real.log (2 / s) else Real.log (2 * s) := by
  rfl

/-- For every `s > 0`, `Real.log 2 ≤ centralBMOLogFactor s`. -/
theorem log_two_le_centralBMOLogFactor {s : ℝ} (hs : 0 < s) :
    Real.log 2 ≤ centralBMOLogFactor s := by
  rw [centralBMOLogFactor_def]
  split_ifs with hs1
  · exact Real.log_le_log two_pos ((le_div_iff₀ hs).mpr (by linarith))
  · push Not at hs1
    exact Real.log_le_log two_pos (by linarith)

/-- For every `s > 0`, `0 < centralBMOLogFactor s`. -/
theorem centralBMOLogFactor_pos {s : ℝ} (hs : 0 < s) : 0 < centralBMOLogFactor s :=
  (Real.log_pos one_lt_two).trans_le (log_two_le_centralBMOLogFactor hs)

/-- **Subset mean-difference bound**: for any subset `S ⊆ B(0, R)` (`R > 0`) with
`0 < μ S` and `μ(B(0, R)) < ∞`, and any `1 ≤ q < ∞`, the difference between the averages of `f`
over `S` and over `B(0, R)` is at most `(μ(B(0, R)) / μ S) * eCentralBMOSeminorm μ q f`. -/
theorem enorm_setAverage_sub_setAverage_ball_le [CompleteSpace F] {μ : Measure E} {S : Set E}
    {R : ℝ} (hSR : S ⊆ Metric.ball (0 : E) R) (hR : 0 < R) (hS0 : μ S ≠ 0)
    (hB_top : μ (Metric.ball (0 : E) R) ≠ ∞) {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq : q ≠ ∞)
    (f : E → F) :
    ‖(⨍ x in S, f x ∂μ) - (⨍ x in Metric.ball (0 : E) R, f x ∂μ)‖ₑ ≤
      (μ (Metric.ball (0 : E) R) / μ S) * eCentralBMOSeminorm μ q f := by
  set B := Metric.ball (0 : E) R
  have hB0 : μ B ≠ 0 := fun h0 ↦ hS0 (measure_mono_null hSR h0)
  have hS_top : μ S ≠ ∞ := ne_top_of_le_ne_top hB_top (measure_mono hSR)
  have hratio_ne_zero : μ B / μ S ≠ 0 := by
    rw [Ne, ENNReal.div_eq_zero_iff, not_or]
    exact ⟨hB0, hS_top⟩
  by_cases hfB : AEStronglyMeasurable f (μ.restrict B)
  swap
  · have hnot : ¬ AEStronglyMeasurable (fun x ↦ f x - ⨍ y in B, f y ∂μ) (μ.restrict B) :=
      fun h ↦ hfB ((h.add (aestronglyMeasurable_const (b := ⨍ y in B, f y ∂μ))).congr
        (.of_forall fun x ↦ sub_add_cancel (f x) _))
    have htop1 : eCentralBMOSeminorm μ 1 f = ∞ := by
      refine top_unique ?_
      have hle := mul_eLpNorm_sub_setAverage_ball_le_eCentralBMOSeminorm μ one_ne_zero f hR
      have hpow : μ B ^ (-(1 / (1 : ℝ≥0∞).toReal)) ≠ 0 := by
        simp [ENNReal.rpow_eq_zero_iff, hB0, hB_top]
      rwa [eLpNorm_of_not_aestronglyMeasurable hnot, ENNReal.mul_top hpow] at hle
    have htopq : eCentralBMOSeminorm μ q f = ∞ :=
      top_unique (htop1 ▸ eCentralBMOSeminorm_le_of_le zero_lt_one hq1 hq f)
    simp [htopq, ENNReal.mul_top hratio_ne_zero]
  have hmeas : AEStronglyMeasurable (fun x ↦ f x - ⨍ y in B, f y ∂μ) (μ.restrict B) :=
    hfB.sub aestronglyMeasurable_const
  calc ‖(⨍ x in S, f x ∂μ) - (⨍ y in B, f y ∂μ)‖ₑ
    _ ≤ (μ B / μ S) * ⨍⁻ x in B, ‖f x - ⨍ y in B, f y ∂μ‖ₑ ∂μ :=
        TauCeti.enorm_setAverage_sub_le_of_subset hSR hS0 hB_top (hfB.mono_set hSR) _
    _ = (μ B / μ S) *
          (μ B ^ (-(1 / (1 : ℝ≥0∞).toReal)) *
            eLpNorm (fun x ↦ f x - ⨍ y in B, f y ∂μ) 1 (μ.restrict B)) := by
        congr 1
        rw [setLAverage_eq, ENNReal.div_eq_inv_mul, ENNReal.toReal_one, div_one,
          ENNReal.rpow_neg_one, eLpNorm_one_eq_lintegral_eNorm hmeas]
    _ ≤ (μ B / μ S) * eCentralBMOSeminorm μ 1 f :=
        mul_le_mul_right
          (mul_eLpNorm_sub_setAverage_ball_le_eCentralBMOSeminorm μ one_ne_zero f hR) _
    _ ≤ (μ B / μ S) * eCentralBMOSeminorm μ q f :=
        mul_le_mul_right (eCentralBMOSeminorm_le_of_le zero_lt_one hq1 hq f) _

end PseudoMetricSpace

section AddHaar

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Single-step central-ball oscillation bound: for `0 < ρ ≤ R ≤ 2 * ρ` and `1 ≤ q < ∞`, the
averages of `f` over `B(0, ρ)` and `B(0, R)` differ by at most
`2 ^ (finrank ℝ E) * eCentralBMOSeminorm μ q f`. -/
private theorem enorm_setAverage_ball_sub_le_of_le_two_mul {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq : q ≠ ∞)
    (f : E → F) {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) (hR2 : R ≤ 2 * ρ) :
    ‖(⨍ x in Metric.ball (0 : E) ρ, f x ∂μ) - (⨍ x in Metric.ball (0 : E) R, f x ∂μ)‖ₑ ≤
      (2 : ℝ≥0∞) ^ finrank ℝ E * eCentralBMOSeminorm μ q f := by
  have hR : 0 < R := hρ.trans_le hρR
  have h0 : μ (Metric.ball (0 : E) ρ) ≠ 0 := (measure_ball_pos μ (0 : E) hρ).ne'
  have htop : μ (Metric.ball (0 : E) ρ) ≠ ∞ := measure_ball_lt_top.ne
  have hvol : μ (Metric.ball (0 : E) R) / μ (Metric.ball (0 : E) ρ) ≤
      (2 : ℝ≥0∞) ^ finrank ℝ E := by
    calc μ (Metric.ball (0 : E) R) / μ (Metric.ball (0 : E) ρ)
      _ ≤ μ (Metric.ball (0 : E) (2 * ρ)) / μ (Metric.ball (0 : E) ρ) :=
          ENNReal.div_le_div_right (measure_mono (Metric.ball_subset_ball hR2)) _
      _ = (2 : ℝ≥0∞) ^ finrank ℝ E := by
          rw [μ.addHaar_ball_mul_of_pos (0 : E) two_pos, ENNReal.ofReal_pow zero_le_two,
            ENNReal.ofReal_ofNat, ENNReal.mul_div_cancel_right h0 htop]
  exact (enorm_setAverage_sub_setAverage_ball_le (Metric.ball_subset_ball hρR) hR h0
    measure_ball_lt_top.ne hq1 hq f).trans (mul_le_mul_left hvol _)

/-- **Dyadic expanding central-ball telescoping bound**: on an `n`-dimensional real normed space
with additive Haar measure `μ`, for `1 ≤ q < ∞`, `r > 0`, and `j : ℕ`, the averages of `f` over
`B(0, 2^j r)` and `B(0, r)` differ by at most `j * 2^n * eCentralBMOSeminorm μ q f`. -/
theorem enorm_setAverage_ball_mul_two_pow_sub_le {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq : q ≠ ∞)
    (f : E → F) {r : ℝ} (hr : 0 < r) (j : ℕ) :
    ‖(⨍ x in Metric.ball (0 : E) ((2 : ℝ) ^ j * r), f x ∂μ) -
        (⨍ x in Metric.ball (0 : E) r, f x ∂μ)‖ₑ ≤
      (j : ℝ≥0∞) * (2 : ℝ≥0∞) ^ finrank ℝ E * eCentralBMOSeminorm μ q f := by
  induction j with
  | zero => simp
  | succ j ih =>
    have htri (u v w : F) : ‖u - w‖ₑ ≤ ‖u - v‖ₑ + ‖v - w‖ₑ := by
      simpa only [eDist_eq_eNorm_sub] using edist_triangle u v w
    have hρ : 0 < (2 : ℝ) ^ j * r := by positivity
    have hpow : (2 : ℝ) ^ (j + 1) * r = 2 * ((2 : ℝ) ^ j * r) := by rw [pow_succ']; ring
    have hstep : ‖(⨍ x in Metric.ball (0 : E) ((2 : ℝ) ^ (j + 1) * r), f x ∂μ) -
        (⨍ x in Metric.ball (0 : E) ((2 : ℝ) ^ j * r), f x ∂μ)‖ₑ ≤
        (2 : ℝ≥0∞) ^ finrank ℝ E * eCentralBMOSeminorm μ q f := by
      rw [eNorm_sub_rev]
      exact enorm_setAverage_ball_sub_le_of_le_two_mul hq1 hq f hρ
        (by linarith) (by linarith)
    calc ‖(⨍ x in Metric.ball (0 : E) ((2 : ℝ) ^ (j + 1) * r), f x ∂μ) -
          (⨍ x in Metric.ball (0 : E) r, f x ∂μ)‖ₑ
      _ ≤ ‖(⨍ x in Metric.ball (0 : E) ((2 : ℝ) ^ (j + 1) * r), f x ∂μ) -
            (⨍ x in Metric.ball (0 : E) ((2 : ℝ) ^ j * r), f x ∂μ)‖ₑ +
          ‖(⨍ x in Metric.ball (0 : E) ((2 : ℝ) ^ j * r), f x ∂μ) -
            (⨍ x in Metric.ball (0 : E) r, f x ∂μ)‖ₑ := htri _ _ _
      _ ≤ (2 : ℝ≥0∞) ^ finrank ℝ E * eCentralBMOSeminorm μ q f +
          (j : ℝ≥0∞) * (2 : ℝ≥0∞) ^ finrank ℝ E * eCentralBMOSeminorm μ q f :=
          add_le_add hstep ih
      _ = ((j + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞) ^ finrank ℝ E * eCentralBMOSeminorm μ q f := by
          push_cast; ring

/-- **Dyadic shrinking central-ball telescoping bound**: on an `n`-dimensional real normed space
with additive Haar measure `μ`, for `1 ≤ q < ∞`, `r > 0`, and `j : ℕ`, the averages of `f` over
`B(0, 2^{-j} r)` and `B(0, r)` differ by at most `j * 2^n * eCentralBMOSeminorm μ q f`. -/
theorem enorm_setAverage_ball_div_two_pow_sub_le {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq : q ≠ ∞)
    (f : E → F) {r : ℝ} (hr : 0 < r) (j : ℕ) :
    ‖(⨍ x in Metric.ball (0 : E) ((2 : ℝ)⁻¹ ^ j * r), f x ∂μ) -
        (⨍ x in Metric.ball (0 : E) r, f x ∂μ)‖ₑ ≤
      (j : ℝ≥0∞) * (2 : ℝ≥0∞) ^ finrank ℝ E * eCentralBMOSeminorm μ q f := by
  have hr' : 0 < (2 : ℝ)⁻¹ ^ j * r := by positivity
  have hmul : (2 : ℝ) ^ j * ((2 : ℝ)⁻¹ ^ j * r) = r := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]
  rw [eNorm_sub_rev]
  simpa [hmul] using enorm_setAverage_ball_mul_two_pow_sub_le hq1 hq f hr' j

/-- Elementary dyadic bracketing lemma: for any `u ≥ 1`, `j = ⌊log u / log 2⌋₊` satisfies
`2 ^ j ≤ u ≤ 2 * 2 ^ j` and `(j + 1 : ℝ) ≤ log (2 * u) / log 2`. -/
private theorem pow_two_le_and_le_two_mul_pow_two_of_one_le {u : ℝ} (hu : 1 ≤ u) :
    let j : ℕ := ⌊Real.log u / Real.log 2⌋₊
    (2 : ℝ) ^ j ≤ u ∧ u ≤ 2 * (2 : ℝ) ^ j ∧
      ((j + 1 : ℕ) : ℝ) ≤ Real.log (2 * u) / Real.log 2 := by
  dsimp only
  set j : ℕ := ⌊Real.log u / Real.log 2⌋₊
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdiv : 0 ≤ Real.log u / Real.log 2 := div_nonneg (Real.log_nonneg hu) hlog2.le
  have hj_le : (j : ℝ) ≤ Real.log u / Real.log 2 := Nat.floor_le hdiv
  have hj_lt : Real.log u / Real.log 2 < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.log_le_log_iff (by positivity) hu0, Real.log_pow]
    exact (le_div_iff₀ hlog2).mp hj_le
  · rw [← Real.log_le_log_iff hu0 (by positivity),
      Real.log_mul two_ne_zero (by positivity), Real.log_pow]
    linarith [(div_le_iff₀ hlog2).mp hj_lt.le]
  · calc ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
      _ ≤ Real.log u / Real.log 2 + 1 := by linarith
      _ = (Real.log 2 + Real.log u) / Real.log 2 := by rw [div_add_one hlog2.ne']; ring
      _ = Real.log (2 * u) / Real.log 2 := by rw [Real.log_mul two_ne_zero hu0.ne']

/-- **General central-ball scale ratio bound**: on an `n`-dimensional real normed space with
additive Haar measure `μ`, for `1 ≤ q < ∞`, `r > 0`, and `s > 0`, the averages of `f` over
`B(0, r)` and `B(0, s * r)` differ by at most
`(2^n / log 2) * centralBMOLogFactor s * eCentralBMOSeminorm μ q f`. -/
theorem enorm_setAverage_ball_sub_setAverage_smul_ball_le {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq : q ≠ ∞)
    (f : E → F) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ‖(⨍ x in Metric.ball (0 : E) r, f x ∂μ) -
        (⨍ x in Metric.ball (0 : E) (s * r), f x ∂μ)‖ₑ ≤
      ((2 : ℝ≥0∞) ^ finrank ℝ E / ENNReal.ofReal (Real.log 2)) *
        ENNReal.ofReal (centralBMOLogFactor s) * eCentralBMOSeminorm μ q f := by
  have htri (u v w : F) : ‖u - w‖ₑ ≤ ‖u - v‖ₑ + ‖v - w‖ₑ := by
    simpa only [eDist_eq_eNorm_sub] using edist_triangle u v w
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcast_bound (j : ℕ) (hj : ((j + 1 : ℕ) : ℝ) ≤ centralBMOLogFactor s / Real.log 2) :
      ((j + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞) ^ finrank ℝ E * eCentralBMOSeminorm μ q f ≤
        ((2 : ℝ≥0∞) ^ finrank ℝ E / ENNReal.ofReal (Real.log 2)) *
          ENNReal.ofReal (centralBMOLogFactor s) * eCentralBMOSeminorm μ q f := by
    have h1 : ((j + 1 : ℕ) : ℝ≥0∞) ≤
        ENNReal.ofReal (centralBMOLogFactor s) / ENNReal.ofReal (Real.log 2) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hlog2]
      exact ENNReal.ofReal_le_ofReal hj
    calc ((j + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞) ^ finrank ℝ E * eCentralBMOSeminorm μ q f
      _ ≤ (ENNReal.ofReal (centralBMOLogFactor s) / ENNReal.ofReal (Real.log 2)) *
            (2 : ℝ≥0∞) ^ finrank ℝ E * eCentralBMOSeminorm μ q f := by gcongr
      _ = ((2 : ℝ≥0∞) ^ finrank ℝ E / ENNReal.ofReal (Real.log 2)) *
            ENNReal.ofReal (centralBMOLogFactor s) * eCentralBMOSeminorm μ q f := by
          simp only [ENNReal.div_eq_inv_mul]; ring
  rcases lt_or_ge s 1 with hs1 | hs1
  · have hu : 1 ≤ s⁻¹ := one_le_inv₀ hs |>.mpr hs1.le
    obtain ⟨h1, h2, hj_log⟩ := pow_two_le_and_le_two_mul_pow_two_of_one_le hu
    set j : ℕ := ⌊Real.log s⁻¹ / Real.log 2⌋₊
    have hs_le : s ≤ (2 : ℝ)⁻¹ ^ j := by
      rw [inv_pow]
      simpa using (inv_le_inv₀ (inv_pos.mpr hs) (by positivity)).mpr h1
    have hpow_le : (2 : ℝ)⁻¹ ^ j ≤ 2 * s := by
      rw [inv_pow]
      have h2' : (2 * (2 : ℝ) ^ j)⁻¹ ≤ s := by
        simpa using (inv_le_inv₀ (by positivity) (inv_pos.mpr hs)).mpr h2
      linarith [show ((2 : ℝ) ^ j)⁻¹ = 2 * (2 * (2 : ℝ) ^ j)⁻¹ by field]
    have hstep1 : ‖(⨍ x in Metric.ball (0 : E) r, f x ∂μ) -
        (⨍ x in Metric.ball (0 : E) ((2 : ℝ)⁻¹ ^ j * r), f x ∂μ)‖ₑ ≤
        (j : ℝ≥0∞) * (2 : ℝ≥0∞) ^ finrank ℝ E * eCentralBMOSeminorm μ q f := by
      rw [eNorm_sub_rev]
      exact enorm_setAverage_ball_div_two_pow_sub_le hq1 hq f hr j
    have hstep2 : ‖(⨍ x in Metric.ball (0 : E) ((2 : ℝ)⁻¹ ^ j * r), f x ∂μ) -
        (⨍ x in Metric.ball (0 : E) (s * r), f x ∂μ)‖ₑ ≤
        (2 : ℝ≥0∞) ^ finrank ℝ E * eCentralBMOSeminorm μ q f := by
      rw [eNorm_sub_rev]
      exact enorm_setAverage_ball_sub_le_of_le_two_mul hq1 hq f (mul_pos hs hr)
        (mul_le_mul_of_nonneg_right hs_le hr.le)
        (by linarith [mul_le_mul_of_nonneg_right hpow_le hr.le])
    have hj_bound : ((j + 1 : ℕ) : ℝ) ≤ centralBMOLogFactor s / Real.log 2 := by
      simpa [centralBMOLogFactor_def, hs1, div_eq_mul_inv] using hj_log
    refine (htri _ (⨍ x in Metric.ball (0 : E) ((2 : ℝ)⁻¹ ^ j * r), f x ∂μ) _).trans ?_
    refine (add_le_add hstep1 hstep2).trans ?_
    refine (le_of_eq (by push_cast; ring :
      (j : ℝ≥0∞) * (2 : ℝ≥0∞) ^ finrank ℝ E * eCentralBMOSeminorm μ q f +
        (2 : ℝ≥0∞) ^ finrank ℝ E * eCentralBMOSeminorm μ q f =
      ((j + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞) ^ finrank ℝ E * eCentralBMOSeminorm μ q f)).trans
      (hcast_bound j hj_bound)
  · obtain ⟨h1, h2, hj_log⟩ := pow_two_le_and_le_two_mul_pow_two_of_one_le hs1
    set j : ℕ := ⌊Real.log s / Real.log 2⌋₊
    have hstep1 : ‖(⨍ x in Metric.ball (0 : E) r, f x ∂μ) -
        (⨍ x in Metric.ball (0 : E) ((2 : ℝ) ^ j * r), f x ∂μ)‖ₑ ≤
        (j : ℝ≥0∞) * (2 : ℝ≥0∞) ^ finrank ℝ E * eCentralBMOSeminorm μ q f := by
      rw [eNorm_sub_rev]
      exact enorm_setAverage_ball_mul_two_pow_sub_le hq1 hq f hr j
    have hstep2 : ‖(⨍ x in Metric.ball (0 : E) ((2 : ℝ) ^ j * r), f x ∂μ) -
        (⨍ x in Metric.ball (0 : E) (s * r), f x ∂μ)‖ₑ ≤
        (2 : ℝ≥0∞) ^ finrank ℝ E * eCentralBMOSeminorm μ q f :=
      enorm_setAverage_ball_sub_le_of_le_two_mul hq1 hq f (by positivity)
        (mul_le_mul_of_nonneg_right h1 hr.le)
        (by linarith [mul_le_mul_of_nonneg_right h2 hr.le])
    have hj_bound : ((j + 1 : ℕ) : ℝ) ≤ centralBMOLogFactor s / Real.log 2 := by
      simpa [centralBMOLogFactor_def, not_lt.mpr hs1] using hj_log
    refine (htri _ (⨍ x in Metric.ball (0 : E) ((2 : ℝ) ^ j * r), f x ∂μ) _).trans ?_
    refine (add_le_add hstep1 hstep2).trans ?_
    refine (le_of_eq (by push_cast; ring :
      (j : ℝ≥0∞) * (2 : ℝ≥0∞) ^ finrank ℝ E * eCentralBMOSeminorm μ q f +
        (2 : ℝ≥0∞) ^ finrank ℝ E * eCentralBMOSeminorm μ q f =
      ((j + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞) ^ finrank ℝ E * eCentralBMOSeminorm μ q f)).trans
      (hcast_bound j hj_bound)

end AddHaar

end MeasureTheory
