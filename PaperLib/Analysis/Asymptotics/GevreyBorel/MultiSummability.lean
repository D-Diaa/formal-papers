module

public import PaperLib.Analysis.Asymptotics.GevreyBorel.DirectionalBorel
public import Mathlib.Analysis.Analytic.Basic

import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Circle-Boundary Singularities, $m$-Summability, and Multi-Summability

This module develops circle-boundary singularity obstructions for complex power series with finite
positive radius of convergence, residue-class ramification of formal sequences
(`Asymptotics.ramifySeries`), $m$-summability (`Asymptotics.IsMSummable`), and finite-level
multi-summability (`Asymptotics.IsMultiSummable`), together with complete algebraic closure, sharp
Gevrey-$(1/m)$ and Gevrey-$1$ necessity, and concrete Euler, even-ramified Euler, and
squared-factorial witnesses.

## Main definitions

- `Asymptotics.ramifySeries`: residue-class ramification $n \mapsto c(m n + r)$ modulo $m$ with
  full `@[simp]` / `_def` / `_apply` algebraic and composition API.
- `Asymptotics.IsMSummable`: $m$-summability ($m \ge 1$) of a formal complex series via
  $1$-summability of each of its $m$ residue-ramified components.
- `Asymptotics.IsMultiSummable`: finite-level multi-summability of a formal complex series as a
  finite sum of $m_i$-summable series.
- `Asymptotics.eulerEvenCoeff`: even-ramified Euler sequence $c_{2n} = (-1)^n n!$, $c_{2n+1} = 0$,
  witnessing $2$-summability.

## Main results

- `Asymptotics.exists_mem_sphere_not_analyticAt_of_radius_eq`,
  `Asymptotics.not_analyticOnNhd_closedBall_of_radius_eq`,
  `Asymptotics.exists_mem_sphere_not_analyticAt_evalAt_of_radius_eq`,
  `Asymptotics.not_differentiableOn_ball_of_radius_eq`,
  `Asymptotics.radius_borelTransform_mk_eulerCoeff`,
  `Asymptotics.exists_mem_sphere_one_not_analyticAt_borel_eulerCoeff`: boundary singularity on the
  circle of convergence and application to the Borel transform of Euler's series.
- `Asymptotics.not_isMSummable_zero`, `Asymptotics.isMSummable_one_iff`,
  `Asymptotics.IsOneSummable.isMSummable_one`, `Asymptotics.IsMSummable.zero`,
  `Asymptotics.IsMSummable.add`, `Asymptotics.IsMSummable.const_smul`,
  `Asymptotics.IsMSummable.smul`, `Asymptotics.IsMSummable.neg`, `Asymptotics.IsMSummable.sub`,
  `Asymptotics.IsMSummable.sum`, `Asymptotics.IsMSummable.isGevreySeries_inv`,
  `Asymptotics.IsMSummable.isGevreySeries`: algebraic closure and Gevrey-$(1/m)$ / Gevrey-$1$
  necessity for $m$-summability.
- `Asymptotics.IsMSummable.isMultiSummable`, `Asymptotics.IsOneSummable.isMultiSummable`,
  `Asymptotics.IsMultiSummable.zero`, `Asymptotics.IsMultiSummable.add`,
  `Asymptotics.IsMultiSummable.const_smul`, `Asymptotics.IsMultiSummable.smul`,
  `Asymptotics.IsMultiSummable.neg`, `Asymptotics.IsMultiSummable.sub`,
  `Asymptotics.IsMultiSummable.sum`, `Asymptotics.IsMultiSummable.isGevreySeries`: algebraic
  closure and Gevrey-$1$ necessity for multi-summability.
- `Asymptotics.isMSummable_one_eulerCoeff`, `Asymptotics.isMultiSummable_eulerCoeff`,
  `Asymptotics.isMSummable_two_eulerEvenCoeff`, `Asymptotics.isMultiSummable_eulerEvenCoeff`,
  `Asymptotics.isMultiSummable_eulerCoeff_add_eulerEvenCoeff`,
  `Asymptotics.not_isMSummable_factorial_sq`, `Asymptotics.not_isMultiSummable_factorial_sq`,
  `Asymptotics.exists_isMSummable_one`, `Asymptotics.exists_isMSummable_two`,
  `Asymptotics.exists_not_isMSummable`, `Asymptotics.exists_isMultiSummable`,
  `Asymptotics.exists_not_isMultiSummable`: positive and negative witnesses.
-/

@[expose] public section

open Filter Finset Metric Set
open scoped Topology BigOperators ENNReal NNReal PowerSeries

namespace Asymptotics

/-! ### Circle-Boundary Singularities -/

section BoundarySingularities

/-- **Boundary singularity on the circle of convergence**: if $f \in \mathbb{C}⟦X⟧$ has finite
positive radius of convergence $r > 0$ and $g : \mathbb{C} \to \mathbb{C}$ agrees with
`f.evalAt` on the open disk $B(0, r)$, then $g$ fails to be analytic at least at one point on the
boundary circle $|w| = r$. -/
theorem exists_mem_sphere_not_analyticAt_of_radius_eq {f : ℂ⟦X⟧} {g : ℂ → ℂ} {r : ℝ≥0}
    (hr : 0 < r) (hf : f.radius = (r : ℝ≥0∞))
    (hg : Set.EqOn g f.evalAt (Metric.ball (0 : ℂ) r)) :
    ∃ w ∈ Metric.sphere (0 : ℂ) r, ¬ AnalyticAt ℂ g w := by
  by_contra hnone
  push Not at hnone
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun k ↦ PowerSeries.coeff k f
  have hp_rad : p.radius = (r : ℝ≥0∞) := by
    rw [← PowerSeries.radius_eq_radius_ofScalars ℂ f, hf]
  have hp_ball : HasFPowerSeriesOnBall p.sum p 0 p.radius :=
    p.hasFPowerSeriesOnBall (by rw [hp_rad]; exact ENNReal.coe_pos.mpr hr)
  have heval_eq : ∀ z : ℂ, f.evalAt z = p.sum z := fun z ↦ by
    rw [PowerSeries.evalAt_eq_ofScalarsSum]
    refine (FormalMultilinearSeries.ofScalars_sum_eq _ z).trans (tsum_congr fun n ↦ ?_)
    exact (FormalMultilinearSeries.ofScalars_apply_eq (𝕜 := ℂ) (E := ℂ)
      (fun k ↦ PowerSeries.coeff k f) z n).symm
  have hclosed_sub : Metric.closedBall (0 : ℂ) (r : ℝ) ⊆ {w : ℂ | AnalyticAt ℂ g w} := by
    intro w hw
    rw [← Metric.ball_union_sphere] at hw
    rcases hw with hw | hw
    · have hw_eb : w ∈ Metric.eball (0 : ℂ) p.radius := by
        rw [hp_rad, Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe]
        simpa [Metric.mem_ball, ← NNReal.coe_lt_coe] using hw
      refine (hp_ball.analyticAt_of_mem hw_eb).congr ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hw] with z hz
      exact (heval_eq z).symm.trans (hg hz).symm
    · exact hnone w hw
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_closedBall (0 : ℂ) (r : ℝ)).exists_thickening_subset_open
    (isOpen_analyticAt ℂ g) hclosed_sub
  let R : ℝ≥0 := r + ⟨δ / 2, (half_pos hδ).le⟩
  have hR_gt : r < R := lt_add_of_pos_right r (half_pos hδ)
  have hcl_thick : Metric.closedBall (0 : ℂ) (R : ℝ) ⊆
      Metric.thickening δ (Metric.closedBall (0 : ℂ) (r : ℝ)) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    by_cases hwr : ‖w‖ ≤ (r : ℝ)
    · exact Metric.mem_thickening_iff.mpr ⟨w, by simpa using hwr, by simpa using hδ⟩
    · have hw_gt : (r : ℝ) < ‖w‖ := lt_of_not_ge hwr
      have hw0 : ‖w‖ ≠ 0 := (lt_trans (NNReal.coe_pos.mpr hr) hw_gt).ne'
      let u : ℂ := (((r : ℝ) / ‖w‖ : ℝ) : ℂ) * w
      have hu_norm : ‖u‖ = (r : ℝ) := by
        dsimp [u]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
          (div_nonneg (NNReal.coe_nonneg r) (norm_nonneg _)), div_mul_cancel₀ _ hw0]
      have hdist : dist w u < δ := by
        have hdiff : w - u = (((1 - (r : ℝ) / ‖w‖ : ℝ) : ℂ)) * w := by
          dsimp [u]; rw [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
        have hnn : 0 ≤ 1 - (r : ℝ) / ‖w‖ :=
          sub_nonneg.mpr ((div_le_one (lt_trans (NNReal.coe_pos.mpr hr) hw_gt)).mpr hw_gt.le)
        rw [dist_eq_norm, hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn,
          sub_mul, one_mul, div_mul_cancel₀ _ hw0]
        have hR_val : (R : ℝ) = (r : ℝ) + δ / 2 := rfl
        linarith
      exact Metric.mem_thickening_iff.mpr ⟨u, by simpa using hu_norm.le, hdist⟩
  have hg_diff : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) R) := fun w hw ↦
    (hthick (hcl_thick hw)).differentiableAt.differentiableWithinAt
  have hq : HasFPowerSeriesOnBall g (cauchyPowerSeries g 0 R) 0 R :=
    hg_diff.hasFPowerSeriesOnBall (hr.trans hR_gt)
  have hqp : cauchyPowerSeries g 0 R = p :=
    hq.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually hp_ball.hasFPowerSeriesAt
      (Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) hr) fun z hz ↦
        (hg hz).trans (heval_eq z))
  exact (ENNReal.coe_lt_coe.mpr hR_gt).not_ge
    (hq.r_le.trans (by rw [hqp, hp_rad]))

/-- No function agreeing with `f.evalAt` on the open disk $B(0, r)$ of a power series with finite
positive radius $r > 0$ can be analytic on the entire closed disk $\overline{B}(0, r)$. -/
theorem not_analyticOnNhd_closedBall_of_radius_eq {f : ℂ⟦X⟧} {g : ℂ → ℂ} {r : ℝ≥0}
    (hr : 0 < r) (hf : f.radius = (r : ℝ≥0∞))
    (hg : Set.EqOn g f.evalAt (Metric.ball (0 : ℂ) r)) :
    ¬ AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) r) := fun han ↦
  let ⟨w, hw, hnot⟩ := exists_mem_sphere_not_analyticAt_of_radius_eq hr hf hg
  hnot (han w (Metric.sphere_subset_closedBall hw))

/-- Direct boundary-singularity specialization for `f.evalAt` itself: if $f \in \mathbb{C}⟦X⟧$ has
finite positive radius $r > 0$, then `f.evalAt` fails to be analytic at some point of the circle
$|w| = r$. -/
theorem exists_mem_sphere_not_analyticAt_evalAt_of_radius_eq {f : ℂ⟦X⟧} {r : ℝ≥0}
    (hr : 0 < r) (hf : f.radius = (r : ℝ≥0∞)) :
    ∃ w ∈ Metric.sphere (0 : ℂ) r, ¬ AnalyticAt ℂ f.evalAt w :=
  exists_mem_sphere_not_analyticAt_of_radius_eq hr hf (Set.eqOn_refl _ _)

/-- No function agreeing with `f.evalAt` on $B(0, r)$ ($0 < r = \mathrm{radius}(f)$) extends
holomorphically to any strictly larger open disk $B(0, R)$ ($r < R$). -/
theorem not_differentiableOn_ball_of_radius_eq {f : ℂ⟦X⟧} {g : ℂ → ℂ} {r : ℝ≥0} {R : ℝ}
    (hr : 0 < r) (hR : (r : ℝ) < R) (hf : f.radius = (r : ℝ≥0∞))
    (hg : Set.EqOn g f.evalAt (Metric.ball (0 : ℂ) r)) :
    ¬ DifferentiableOn ℂ g (Metric.ball (0 : ℂ) R) := fun hdiff ↦
  not_analyticOnNhd_closedBall_of_radius_eq hr hf hg
    ((hdiff.analyticOnNhd Metric.isOpen_ball).mono (Metric.closedBall_subset_ball hR))

/-- The formal Borel transform of Euler's series $\sum (-1)^k k! X^k$ equals $\sum (-1)^k X^k$ and
therefore has convergence radius $1$. -/
theorem radius_borelTransform_mk_eulerCoeff :
    (PowerSeries.borelTransform (PowerSeries.mk eulerCoeff)).radius = 1 := by
  have heq : PowerSeries.borelTransform (PowerSeries.mk eulerCoeff) =
      PowerSeries.mk fun k : ℕ ↦ (-1 : ℂ) ^ k := by
    ext k
    have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [PowerSeries.coeff_borelTransform_eq_div, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      eulerCoeff_apply, mul_div_cancel_right₀ _ hfac]
  rw [heq, PowerSeries.radius_mk_pow (-1 : ℂ)]
  simp

/-- Any function agreeing with the Borel transform of Euler's series on the open unit disk
$B(0, 1)$ has a singularity on the unit circle $|w| = 1$. -/
theorem exists_mem_sphere_one_not_analyticAt_borel_eulerCoeff {g : ℂ → ℂ}
    (hg : Set.EqOn g (PowerSeries.borelTransform (PowerSeries.mk eulerCoeff)).evalAt
      (Metric.ball (0 : ℂ) 1)) :
    ∃ w ∈ Metric.sphere (0 : ℂ) 1, ¬ AnalyticAt ℂ g w :=
  exists_mem_sphere_not_analyticAt_of_radius_eq (r := 1) zero_lt_one
    (by simpa using radius_borelTransform_mk_eulerCoeff) (by simpa using hg)

end BoundarySingularities

/-! ### Residue-Class Ramification -/

section Ramification

/-- Residue-class ramification of a sequence $c : \mathbb{N} \to \alpha$ modulo $m$: the $r$-th
ramified component ($r \in \mathrm{Fin}\, m$) is the subsequence $n \mapsto c(m n + r)$. -/
def ramifySeries {α : Type*} (m : ℕ) (c : ℕ → α) (r : Fin m) (n : ℕ) : α :=
  c (m * n + r.1)

/-- Definitional unfolding of `ramifySeries`. -/
lemma ramifySeries_def {α : Type*} (m : ℕ) :
    ramifySeries (α := α) m = fun (c : ℕ → α) (r : Fin m) (n : ℕ) ↦ c (m * n + r.1) := rfl

/-- Evaluation formula for `ramifySeries m c r n`. -/
@[simp, grind =]
lemma ramifySeries_apply {α : Type*} (m : ℕ) (c : ℕ → α) (r : Fin m) (n : ℕ) :
    ramifySeries m c r n = c (m * n + r.1) := rfl

/-- Ramification modulo $1$ is the identity on sequences. -/
@[simp]
lemma ramifySeries_one {α : Type*} (c : ℕ → α) (r : Fin 1) :
    ramifySeries 1 c r = c := by
  ext n; simp

/-- Ramification of the zero sequence is zero. -/
@[simp]
lemma ramifySeries_zero {α : Type*} [Zero α] (m : ℕ) (r : Fin m) :
    ramifySeries m (0 : ℕ → α) r = 0 := rfl

/-- Ramification distributes over pointwise addition. -/
@[simp]
lemma ramifySeries_add {α : Type*} [Add α] (m : ℕ) (c₁ c₂ : ℕ → α) (r : Fin m) :
    ramifySeries m (c₁ + c₂) r = ramifySeries m c₁ r + ramifySeries m c₂ r := rfl

/-- Ramification commutes with pointwise negation. -/
@[simp]
lemma ramifySeries_neg {α : Type*} [Neg α] (m : ℕ) (c : ℕ → α) (r : Fin m) :
    ramifySeries m (-c) r = -ramifySeries m c r := rfl

/-- Ramification distributes over pointwise subtraction. -/
@[simp]
lemma ramifySeries_sub {α : Type*} [Sub α] (m : ℕ) (c₁ c₂ : ℕ → α) (r : Fin m) :
    ramifySeries m (c₁ - c₂) r = ramifySeries m c₁ r - ramifySeries m c₂ r := rfl

/-- Ramification commutes with pointwise scalar multiplication. -/
@[simp]
lemma ramifySeries_smul {R α : Type*} [SMul R α] (m : ℕ) (a : R) (c : ℕ → α) (r : Fin m) :
    ramifySeries m (a • c) r = a • ramifySeries m c r := rfl

/-- Ramification commutes with left multiplication by a constant. -/
lemma ramifySeries_mul_left {α : Type*} [Mul α] (m : ℕ) (a : α) (c : ℕ → α) (r : Fin m) :
    ramifySeries m (fun k ↦ a * c k) r = fun n ↦ a * ramifySeries m c r n := rfl

/-- Pointwise congruence for `ramifySeries`. -/
lemma ramifySeries_congr {α : Type*} {m : ℕ} {c₁ c₂ : ℕ → α} (h : ∀ k : ℕ, c₁ k = c₂ k)
    (r : Fin m) : ramifySeries m c₁ r = ramifySeries m c₂ r :=
  funext fun n ↦ h (m * n + r.1)

/-- Extensionality from ramified components: for $m > 0$, a sequence is uniquely determined by
all of its residue-ramified components modulo $m$. -/
lemma ramifySeries_ext {α : Type*} {m : ℕ} (hm : 0 < m) {c₁ c₂ : ℕ → α}
    (h : ∀ r : Fin m, ramifySeries m c₁ r = ramifySeries m c₂ r) : c₁ = c₂ := by
  ext k
  have hk := congrFun (h ⟨k % m, Nat.mod_lt k hm⟩) (k / m)
  simpa [ramifySeries_apply, Nat.div_add_mod] using hk

/-- Composition law for iterated ramification modulo $m_1$ and $m_2$. -/
lemma ramifySeries_comp {α : Type*} (m₁ m₂ : ℕ) (c : ℕ → α) (r₁ : Fin m₁) (r₂ : Fin m₂) :
    ramifySeries m₂ (ramifySeries m₁ c r₁) r₂ =
      ramifySeries (m₁ * m₂) c
        ⟨m₁ * r₂.1 + r₁.1, by
          calc m₁ * r₂.1 + r₁.1 < m₁ * r₂.1 + m₁ := Nat.add_lt_add_left r₁.2 _
            _ = m₁ * (r₂.1 + 1) := by ring
            _ ≤ m₁ * m₂ := Nat.mul_le_mul_left m₁ r₂.2⟩ := by
  ext n
  simp only [ramifySeries_apply]
  congr 1
  ring

end Ramification

/-! ### $m$-Summability and Multi-Summability -/

section MultiSummability

/-- A formal coefficient sequence $c : \mathbb{N} \to \mathbb{C}$ is *$m$-summable* ($m \ge 1$) if
each residue-ramified component $n \mapsto c(m n + r)$ ($r \in \mathrm{Fin}\, m$) is $1$-summable.
-/
def IsMSummable (m : ℕ) (c : ℕ → ℂ) : Prop :=
  1 ≤ m ∧ ∀ r : Fin m, IsOneSummable (ramifySeries m c r)

/-- Definitional unfolding of `IsMSummable`. -/
lemma isMSummable_def :
    IsMSummable = fun (m : ℕ) (c : ℕ → ℂ) ↦
      1 ≤ m ∧ ∀ r : Fin m, IsOneSummable (ramifySeries m c r) := rfl

/-- Characterization of `IsMSummable m c` in terms of residue subsequences $n \mapsto c(m n + r)$.
-/
lemma isMSummable_iff {m : ℕ} {c : ℕ → ℂ} :
    IsMSummable m c ↔ 1 ≤ m ∧ ∀ r : Fin m, IsOneSummable (fun n : ℕ ↦ c (m * n + r.1)) :=
  Iff.rfl

/-- No formal coefficient sequence is $0$-summable. -/
@[simp]
theorem not_isMSummable_zero (c : ℕ → ℂ) : ¬ IsMSummable 0 c := fun h ↦
  Nat.not_succ_le_zero 0 h.1

/-- An $m$-summable series has positive summability level $m > 0$. -/
theorem IsMSummable.pos {m : ℕ} {c : ℕ → ℂ} (h : IsMSummable m c) : 0 < m := h.1

/-- Every residue-ramified component of an $m$-summable series is $1$-summable. -/
theorem IsMSummable.ramifySeries {m : ℕ} {c : ℕ → ℂ} (h : IsMSummable m c) (r : Fin m) :
    IsOneSummable (Asymptotics.ramifySeries m c r) := h.2 r

/-- $1$-summability coincides with `IsMSummable 1`. -/
@[simp]
lemma isMSummable_one_iff {c : ℕ → ℂ} : IsMSummable 1 c ↔ IsOneSummable c := by
  refine ⟨fun h ↦ by simpa using h.2 0, fun h ↦ ⟨le_rfl, fun r ↦ ?_⟩⟩
  simpa using h

/-- Every $1$-summable series is $1$-summable as an `IsMSummable 1` series. -/
theorem IsOneSummable.isMSummable_one {c : ℕ → ℂ} (h : IsOneSummable c) : IsMSummable 1 c :=
  isMSummable_one_iff.mpr h

/-- The zero series is $m$-summable for every $m \ge 1$. -/
theorem IsMSummable.zero {m : ℕ} (hm : 1 ≤ m) : IsMSummable m 0 :=
  ⟨hm, fun _ ↦ IsOneSummable.zero⟩

/-- Pointwise addition preserves `IsMSummable m`. -/
theorem IsMSummable.add {m : ℕ} {c₁ c₂ : ℕ → ℂ}
    (h₁ : IsMSummable m c₁) (h₂ : IsMSummable m c₂) : IsMSummable m (c₁ + c₂) :=
  ⟨h₁.1, fun r ↦ (h₁.2 r).add (h₂.2 r)⟩

/-- Constant scalar multiplication preserves `IsMSummable m`. -/
theorem IsMSummable.const_smul (a : ℂ) {m : ℕ} {c : ℕ → ℂ} (h : IsMSummable m c) :
    IsMSummable m (fun k ↦ a * c k) :=
  ⟨h.1, fun r ↦ (h.2 r).const_smul a⟩

/-- Pointwise complex scalar multiplication preserves `IsMSummable m`. -/
theorem IsMSummable.smul (a : ℂ) {m : ℕ} {c : ℕ → ℂ} (h : IsMSummable m c) :
    IsMSummable m (a • c) :=
  h.const_smul a

/-- Pointwise negation preserves `IsMSummable m`. -/
theorem IsMSummable.neg {m : ℕ} {c : ℕ → ℂ} (h : IsMSummable m c) : IsMSummable m (-c) :=
  ⟨h.1, fun r ↦ (h.2 r).neg⟩

/-- Pointwise subtraction preserves `IsMSummable m`. -/
theorem IsMSummable.sub {m : ℕ} {c₁ c₂ : ℕ → ℂ}
    (h₁ : IsMSummable m c₁) (h₂ : IsMSummable m c₂) : IsMSummable m (c₁ - c₂) :=
  ⟨h₁.1, fun r ↦ (h₁.2 r).sub (h₂.2 r)⟩

/-- Finite sums preserve `IsMSummable m` for $m \ge 1$. -/
theorem IsMSummable.sum {ι : Type*} {m : ℕ} (hm : 1 ≤ m) (s : Finset ι) {cs : ι → ℕ → ℂ}
    (h : ∀ i ∈ s, IsMSummable m (cs i)) : IsMSummable m (∑ i ∈ s, cs i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsMSummable.zero hm
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma factorial_pow_le_mul_factorial (m n : ℕ) :
    n.factorial ^ m ≤ (m * n).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    have hmul : (m * n).factorial * n.factorial ≤ (m * n + n).factorial := by
      rw [← Nat.add_choose_mul_factorial_mul_factorial (m * n) n, mul_assoc]
      exact Nat.le_mul_of_pos_left _ (Nat.choose_pos (Nat.le_add_left n (m * n)))
    exact (Nat.mul_le_mul_right _ ih).trans hmul

/-- Every $m$-summable series is a Gevrey-$(1/m)$ formal series. -/
theorem IsMSummable.isGevreySeries_inv {m : ℕ} {c : ℕ → ℂ} (h : IsMSummable m c) :
    IsGevreySeries ((m : ℝ)⁻¹) c := by
  have hm : 0 < m := h.1
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  choose Cs hCs As hAs hbd using fun r : Fin m ↦ isGevreySeries_iff.mp (h.2 r).isGevreySeries
  let C : ℝ := 1 + ∑ r : Fin m, Cs r
  let A : ℝ := 1 + ∑ r : Fin m, As r
  have hCnn : 0 ≤ ∑ r : Fin m, Cs r := Finset.sum_nonneg fun r _ ↦ (hCs r).le
  have hAnn : 0 ≤ ∑ r : Fin m, As r := Finset.sum_nonneg fun r _ ↦ (hAs r).le
  rw [isGevreySeries_iff]
  refine ⟨C, by linarith, A, by linarith, fun k ↦ ?_⟩
  let r : Fin m := ⟨k % m, Nat.mod_lt k hm⟩
  let n : ℕ := k / m
  have hk_eq : m * n + r.1 = k := Nat.div_add_mod k m
  have hn_le : n ≤ k := by
    rw [← hk_eq]; exact (Nat.le_mul_of_pos_left n hm).trans (Nat.le_add_right _ _)
  have hn_pow_fac : n.factorial ^ m ≤ k.factorial :=
    (factorial_pow_le_mul_factorial m n).trans
      (Nat.factorial_le (hk_eq ▸ Nat.le_add_right (m * n) r.1))
  have hfac_real : (n.factorial : ℝ) ^ (1 : ℝ) ≤ (k.factorial : ℝ) ^ (m : ℝ)⁻¹ := by
    have hcast : ((n.factorial : ℝ) ^ (m : ℕ)) ≤ (k.factorial : ℝ) := by exact_mod_cast hn_pow_fac
    have hrpow : (((n.factorial : ℝ) ^ (m : ℕ)) ^ (m : ℝ)⁻¹) ≤ (k.factorial : ℝ) ^ (m : ℝ)⁻¹ :=
      Real.rpow_le_rpow (by positivity) hcast (inv_nonneg.mpr hm_real.le)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      mul_inv_cancel₀ hm_real.ne'] at hrpow
    exact hrpow
  have hCr : Cs r ≤ C := by
    linarith [Finset.single_le_sum (s := Finset.univ) (fun j _ ↦ (hCs j).le) (Finset.mem_univ r)]
  have hAr : As r ≤ A := by
    linarith [Finset.single_le_sum (s := Finset.univ) (fun j _ ↦ (hAs j).le) (Finset.mem_univ r)]
  have hpow : (As r) ^ n ≤ A ^ k :=
    (pow_le_pow_left₀ (hAs r).le hAr n).trans (pow_le_pow_right₀ (by linarith) hn_le)
  have hterm := hbd r n
  rw [ramifySeries_apply, hk_eq] at hterm
  calc ‖c k‖ ≤ Cs r * (As r) ^ n * (n.factorial : ℝ) ^ (1 : ℝ) := hterm
    _ ≤ C * A ^ k * (k.factorial : ℝ) ^ (m : ℝ)⁻¹ :=
        mul_le_mul (mul_le_mul hCr hpow (pow_nonneg (hAs r).le n) (by linarith))
          hfac_real (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (mul_nonneg (by linarith) (pow_nonneg (by linarith) k))

/-- Every $m$-summable series is a Gevrey-$1$ formal series. -/
theorem IsMSummable.isGevreySeries {m : ℕ} {c : ℕ → ℂ} (h : IsMSummable m c) :
    IsGevreySeries 1 c :=
  h.isGevreySeries_inv.mono (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr h.1))

/-- A formal coefficient sequence $c : \mathbb{N} \to \mathbb{C}$ is *multi-summable* if it is a
finite sum $c = \sum_{i < n} c_i$ of sequences $c_i$ that are each $m_i$-summable. -/
def IsMultiSummable (c : ℕ → ℂ) : Prop :=
  ∃ (n : ℕ) (m : Fin n → ℕ) (cs : Fin n → ℕ → ℂ),
    (∀ i : Fin n, IsMSummable (m i) (cs i)) ∧ c = ∑ i : Fin n, cs i

/-- Definitional unfolding of `IsMultiSummable`. -/
lemma isMultiSummable_def :
    IsMultiSummable = fun c : ℕ → ℂ ↦
      ∃ (n : ℕ) (m : Fin n → ℕ) (cs : Fin n → ℕ → ℂ),
        (∀ i : Fin n, IsMSummable (m i) (cs i)) ∧ c = ∑ i : Fin n, cs i := rfl

/-- Characterization of `IsMultiSummable c` as a finite sum of $m_i$-summable sequences. -/
lemma isMultiSummable_iff {c : ℕ → ℂ} :
    IsMultiSummable c ↔
      ∃ (n : ℕ) (m : Fin n → ℕ) (cs : Fin n → ℕ → ℂ),
        (∀ i : Fin n, IsMSummable (m i) (cs i)) ∧ c = ∑ i : Fin n, cs i := Iff.rfl

/-- Every $m$-summable series is multi-summable. -/
theorem IsMSummable.isMultiSummable {m : ℕ} {c : ℕ → ℂ} (h : IsMSummable m c) :
    IsMultiSummable c :=
  ⟨1, fun _ ↦ m, fun _ ↦ c, fun _ ↦ h, by simp⟩

/-- Every $1$-summable series is multi-summable. -/
theorem IsOneSummable.isMultiSummable {c : ℕ → ℂ} (h : IsOneSummable c) : IsMultiSummable c :=
  h.isMSummable_one.isMultiSummable

/-- The zero series is multi-summable. -/
theorem IsMultiSummable.zero : IsMultiSummable 0 :=
  (IsMSummable.zero le_rfl).isMultiSummable

/-- Pointwise addition preserves `IsMultiSummable`. -/
theorem IsMultiSummable.add {c₁ c₂ : ℕ → ℂ} (h₁ : IsMultiSummable c₁) (h₂ : IsMultiSummable c₂) :
    IsMultiSummable (c₁ + c₂) := by
  obtain ⟨n₁, m₁, cs₁, hm₁, rfl⟩ := h₁
  obtain ⟨n₂, m₂, cs₂, hm₂, rfl⟩ := h₂
  refine ⟨n₁ + n₂, Fin.addCases m₁ m₂, Fin.addCases cs₁ cs₂,
    Fin.addCases (fun j ↦ by simpa using hm₁ j) (fun j ↦ by simpa using hm₂ j), by
    simp [Fin.sum_univ_add]⟩

/-- Constant scalar multiplication preserves `IsMultiSummable`. -/
theorem IsMultiSummable.const_smul (a : ℂ) {c : ℕ → ℂ} (h : IsMultiSummable c) :
    IsMultiSummable (fun k ↦ a * c k) := by
  obtain ⟨n, m, cs, hm, hc⟩ := h
  exact ⟨n, m, fun i k ↦ a * cs i k, fun i ↦ (hm i).const_smul a, by
    ext k; rw [hc]; simp [Finset.mul_sum]⟩

/-- Pointwise complex scalar multiplication preserves `IsMultiSummable`. -/
theorem IsMultiSummable.smul (a : ℂ) {c : ℕ → ℂ} (h : IsMultiSummable c) :
    IsMultiSummable (a • c) :=
  h.const_smul a

/-- Pointwise negation preserves `IsMultiSummable`. -/
theorem IsMultiSummable.neg {c : ℕ → ℂ} (h : IsMultiSummable c) : IsMultiSummable (-c) := by
  have heq : -c = fun k ↦ (-1 : ℂ) * c k := funext fun k ↦ by simp
  rw [heq]
  exact h.const_smul (-1 : ℂ)

/-- Pointwise subtraction preserves `IsMultiSummable`. -/
theorem IsMultiSummable.sub {c₁ c₂ : ℕ → ℂ} (h₁ : IsMultiSummable c₁) (h₂ : IsMultiSummable c₂) :
    IsMultiSummable (c₁ - c₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

/-- Finite sums preserve `IsMultiSummable`. -/
theorem IsMultiSummable.sum {ι : Type*} (s : Finset ι) {cs : ι → ℕ → ℂ}
    (h : ∀ i ∈ s, IsMultiSummable (cs i)) : IsMultiSummable (∑ i ∈ s, cs i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsMultiSummable.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Every multi-summable series is a Gevrey-$1$ formal series. -/
theorem IsMultiSummable.isGevreySeries {c : ℕ → ℂ} (h : IsMultiSummable c) :
    IsGevreySeries 1 c := by
  obtain ⟨n, m, cs, hm, rfl⟩ := h
  induction n with
  | zero => simpa using IsGevreySeries.zero (E := ℂ) 1
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    exact (ih (fun i ↦ m i.castSucc) (fun i ↦ cs i.castSucc) (fun i ↦ hm i.castSucc)).add
      ((hm (Fin.last n)).isGevreySeries)

end MultiSummability

/-! ### Concrete Witnesses -/

section ConcreteWitnesses

/-- Euler's alternating factorial series $c_k = (-1)^k k!$ is $1$-summable as an `IsMSummable 1`
series. -/
theorem isMSummable_one_eulerCoeff : IsMSummable 1 eulerCoeff :=
  isOneSummable_eulerCoeff.isMSummable_one

/-- Euler's alternating factorial series $c_k = (-1)^k k!$ is multi-summable. -/
theorem isMultiSummable_eulerCoeff : IsMultiSummable eulerCoeff :=
  isOneSummable_eulerCoeff.isMultiSummable

/-- Even-ramified Euler series $c_{2n} = (-1)^n n!$, $c_{2n+1} = 0$, witnessing $2$-summability. -/
def eulerEvenCoeff (k : ℕ) : ℂ := if k % 2 = 0 then eulerCoeff (k / 2) else 0

/-- Definitional unfolding of `eulerEvenCoeff`. -/
lemma eulerEvenCoeff_def :
    eulerEvenCoeff = fun k : ℕ ↦ if k % 2 = 0 then eulerCoeff (k / 2) else 0 := rfl

/-- Evaluation formula for `eulerEvenCoeff k`. -/
@[simp, grind =]
lemma eulerEvenCoeff_apply (k : ℕ) :
    eulerEvenCoeff k = if k % 2 = 0 then eulerCoeff (k / 2) else 0 := rfl

/-- On even indices, `eulerEvenCoeff (2 * n)` equals `eulerCoeff n`. -/
lemma eulerEvenCoeff_two_mul (n : ℕ) : eulerEvenCoeff (2 * n) = eulerCoeff n := by
  simp [eulerEvenCoeff_apply]

/-- On odd indices, `eulerEvenCoeff (2 * n + 1)` vanishes. -/
lemma eulerEvenCoeff_two_mul_add_one (n : ℕ) : eulerEvenCoeff (2 * n + 1) = 0 := by
  simp [eulerEvenCoeff_apply]

/-- The even-ramified Euler series is $2$-summable. -/
theorem isMSummable_two_eulerEvenCoeff : IsMSummable 2 eulerEvenCoeff := by
  refine ⟨by decide, fun r ↦ ?_⟩
  fin_cases r
  · convert isOneSummable_eulerCoeff using 1
    ext n; simp [eulerEvenCoeff_apply]
  · convert IsOneSummable.zero using 1
    ext n; simp [eulerEvenCoeff_apply]

/-- The even-ramified Euler series is multi-summable. -/
theorem isMultiSummable_eulerEvenCoeff : IsMultiSummable eulerEvenCoeff :=
  isMSummable_two_eulerEvenCoeff.isMultiSummable

/-- Multi-level witness: the sum of Euler's $1$-summable series and the even-ramified
$2$-summable Euler series is multi-summable. -/
theorem isMultiSummable_eulerCoeff_add_eulerEvenCoeff :
    IsMultiSummable (eulerCoeff + eulerEvenCoeff) :=
  isMultiSummable_eulerCoeff.add isMultiSummable_eulerEvenCoeff

/-- The squared-factorial sequence $c_k = (k!)^2$ is not multi-summable. -/
theorem not_isMultiSummable_factorial_sq :
    ¬ IsMultiSummable (fun k : ℕ ↦ ((k.factorial : ℂ)) ^ 2) := fun h ↦ by
  obtain ⟨C, hC, A, hA, hb⟩ := isGevreySeries_iff.mp h.isGevreySeries
  exact not_isGevreySeries_one_factorial_sq (isGevreySeries_iff.mpr ⟨C, hC, A, hA, fun k ↦ by
    simpa [norm_pow, Complex.norm_natCast] using hb k⟩)

/-- The squared-factorial sequence $c_k = (k!)^2$ is not $m$-summable for any $m \in \mathbb{N}$. -/
theorem not_isMSummable_factorial_sq (m : ℕ) :
    ¬ IsMSummable m (fun k : ℕ ↦ ((k.factorial : ℂ)) ^ 2) := fun h ↦
  not_isMultiSummable_factorial_sq h.isMultiSummable

/-- Non-vacuity witness: there exists a $1$-summable formal series in `IsMSummable 1`. -/
theorem exists_isMSummable_one : ∃ c : ℕ → ℂ, IsMSummable 1 c :=
  ⟨eulerCoeff, isMSummable_one_eulerCoeff⟩

/-- Non-vacuity witness: there exists a $2$-summable formal series in `IsMSummable 2`. -/
theorem exists_isMSummable_two : ∃ c : ℕ → ℂ, IsMSummable 2 c :=
  ⟨eulerEvenCoeff, isMSummable_two_eulerEvenCoeff⟩

/-- Non-tautology witness: for every $m \in \mathbb{N}$, there exists a formal sequence that is not
$m$-summable. -/
theorem exists_not_isMSummable (m : ℕ) : ∃ c : ℕ → ℂ, ¬ IsMSummable m c :=
  ⟨fun k : ℕ ↦ ((k.factorial : ℂ)) ^ 2, not_isMSummable_factorial_sq m⟩

/-- Non-vacuity witness: there exists a multi-summable formal coefficient sequence. -/
theorem exists_isMultiSummable : ∃ c : ℕ → ℂ, IsMultiSummable c :=
  ⟨eulerCoeff + eulerEvenCoeff, isMultiSummable_eulerCoeff_add_eulerEvenCoeff⟩

/-- Non-tautology witness: there exists a formal coefficient sequence that is not multi-summable.
-/
theorem exists_not_isMultiSummable : ∃ c : ℕ → ℂ, ¬ IsMultiSummable c :=
  ⟨fun k : ℕ ↦ ((k.factorial : ℂ)) ^ 2, not_isMultiSummable_factorial_sq⟩

end ConcreteWitnesses

end Asymptotics
