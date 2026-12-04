module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Lipschitz

import PaperLib.Dynamics.Flow.Fenichel.EntryExitCycle
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IntermediateValue

/-!
# Slow-Fast Kolmogorov Relaxation Oscillations and Entry-Exit Limit Cycles

Definitions and theorems proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) for planar Kolmogorov slow-fast relaxation oscillations combining Fenichel
persistence, Krupa–Szmolyan generic jump-fold blow-up, and Pontryagin–Rodygin delayed entry-exit
transition:

* `Dynamics.IsPeriodicOrbitSet`, `Dynamics.IsAttractingLimitCycleIn`: periodic orbits and
  attracting limit cycles in real normed vector spaces.
* `Dynamics.kolmogorovSlowFastField`, `Dynamics.IsEntryExitPair`,
  `Dynamics.isEntryExitPair_linearVertical_iff`,
  `Dynamics.existsUnique_isEntryExitPair_of_linearVertical`, `Dynamics.singularRelaxationCycle`:
  planar Kolmogorov slow-fast field, entry-exit balance, logarithmic characterization and unique
  solvability for linear vertical rates, and four-segment singular relaxation cycle.
* `Dynamics.IsUnimodalKolmogorovRelaxation`,
  `Dynamics.kolmogorov_relaxation_oscillation_limitCycle`,
  `Dynamics.exists_unique_relaxation_limitCycle`: unimodal Kolmogorov relaxation hypothesis,
  canonical relaxation-oscillation limit-cycle theorem, and unique attracting limit-cycle
  corollary.
* `Dynamics.poincare_returnMap_contraction_fixedPoint`,
  `Dynamics.not_isPeriodicOrbitSet_of_hsu_lyapunov`,
  `Dynamics.planar_unitCircle_isPeriodicOrbitSet`,
  `Dynamics.planar_circle_isAttractingLimitCycleIn`,
  `Dynamics.exists_isUnimodalKolmogorovRelaxation_witness`: contraction, Hsu Lyapunov sharpness,
  and explicit limit-cycle and unimodal-system witnesses under standard Lean axioms.
-/

@[expose] public section

namespace Dynamics

open Set Filter Topology Metric
open scoped NNReal

/-! ### Periodic Orbits and Attracting Limit Cycles in Real Normed Spaces -/

section PeriodicOrbits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma periodic_exists_mem_Icc {α : Type*} {f : ℝ → α} {T : ℝ}
    (hT : 0 < T) (hper : Function.Periodic f T) (t : ℝ) : ∃ s ∈ Icc 0 T, f s = f t := by
  let k : ℤ := ⌊t / T⌋; let s : ℝ := t - k * T
  have hs0 : 0 ≤ s := by linarith [(le_div_iff₀ hT).mp (Int.floor_le (t / T))]
  have hsT : s ≤ T := by linarith [(div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))]
  have hst : s + k • T = t := by rw [zsmul_eq_mul]; dsimp [s]; ring
  exact ⟨s, ⟨hs0, hsT⟩, hst ▸ (hper.zsmul k s).symm⟩

/-- Trace $\Gamma = \gamma(\mathbb{R})$ of a nonconstant $T$-periodic ($T > 0$) differentiable
orbit $\dot{\gamma}(t) = F(\gamma(t))$ in $E$. -/
def IsPeriodicOrbitSet (F : E → E) (Γ : Set E) : Prop :=
  ∃ γ : ℝ → E, ∃ T > (0 : ℝ), Function.Periodic γ T ∧
    (∀ t : ℝ, HasDerivAt γ (F (γ t)) t) ∧ (∃ t₁ t₂ : ℝ, γ t₁ ≠ γ t₂) ∧ Γ = Set.range γ

theorem isPeriodicOrbitSet_def (F : E → E) (Γ : Set E) :
    IsPeriodicOrbitSet F Γ = (∃ γ : ℝ → E, ∃ T > (0 : ℝ), Function.Periodic γ T ∧
      (∀ t : ℝ, HasDerivAt γ (F (γ t)) t) ∧ (∃ t₁ t₂ : ℝ, γ t₁ ≠ γ t₂) ∧ Γ = Set.range γ) := rfl

@[simp] theorem isPeriodicOrbitSet_iff (F : E → E) (Γ : Set E) :
    IsPeriodicOrbitSet F Γ ↔ ∃ γ : ℝ → E, ∃ T > (0 : ℝ), Function.Periodic γ T ∧
      (∀ t : ℝ, HasDerivAt γ (F (γ t)) t) ∧ (∃ t₁ t₂ : ℝ, γ t₁ ≠ γ t₂) ∧ Γ = Set.range γ := Iff.rfl

/-- Every periodic orbit trace is nonempty. -/
theorem IsPeriodicOrbitSet.nonempty {F : E → E} {Γ : Set E} (h : IsPeriodicOrbitSet F Γ) :
    Γ.Nonempty := by obtain ⟨γ, _, _, _, _, _, rfl⟩ := h; exact Set.range_nonempty γ

/-- Every periodic orbit trace $\Gamma = \gamma(\mathbb{R})$ is compact, being $\gamma([0, T])$. -/
theorem IsPeriodicOrbitSet.isCompact {F : E → E} {Γ : Set E} (h : IsPeriodicOrbitSet F Γ) :
    IsCompact Γ := by
  obtain ⟨γ, T, hT, hper, hderiv, _, rfl⟩ := h
  have hcont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt
  have hrange : Set.range γ = γ '' Icc 0 T := Subset.antisymm
    (by rintro _ ⟨t, rfl⟩; exact periodic_exists_mem_Icc hT hper t) (image_subset_range _ _)
  exact hrange ▸ isCompact_Icc.image hcont

/-- A periodic orbit $\Gamma \subseteq U$ is an attracting limit cycle of $F$ inside $U$ if an open
basin neighborhood $W \subseteq U$ sends every $z_0 \in W$ along a forward solution $z$ on
$[0, \infty)$ satisfying $\mathrm{dist}(z(t), \Gamma) \to 0$ as $t \to \infty$. -/
def IsAttractingLimitCycleIn (F : E → E) (Γ U : Set E) : Prop :=
  Γ ⊆ U ∧ IsPeriodicOrbitSet F Γ ∧ ∃ W : Set E, IsOpen W ∧ Γ ⊆ W ∧ W ⊆ U ∧
    ∀ z₀ ∈ W, ∃ z : ℝ → E, z 0 = z₀ ∧
      (∀ t ≥ (0 : ℝ), HasDerivWithinAt z (F (z t)) (Set.Ici 0) t) ∧
      Filter.Tendsto (fun t ↦ Metric.infDist (z t) Γ) Filter.atTop (nhds 0)

theorem isAttractingLimitCycleIn_def (F : E → E) (Γ U : Set E) :
    IsAttractingLimitCycleIn F Γ U = (Γ ⊆ U ∧ IsPeriodicOrbitSet F Γ ∧
      ∃ W : Set E, IsOpen W ∧ Γ ⊆ W ∧ W ⊆ U ∧ ∀ z₀ ∈ W, ∃ z : ℝ → E, z 0 = z₀ ∧
        (∀ t ≥ (0 : ℝ), HasDerivWithinAt z (F (z t)) (Set.Ici 0) t) ∧
        Filter.Tendsto (fun t ↦ Metric.infDist (z t) Γ) Filter.atTop (nhds 0)) := rfl

@[simp] theorem isAttractingLimitCycleIn_iff (F : E → E) (Γ U : Set E) :
    IsAttractingLimitCycleIn F Γ U ↔ Γ ⊆ U ∧ IsPeriodicOrbitSet F Γ ∧
      ∃ W : Set E, IsOpen W ∧ Γ ⊆ W ∧ W ⊆ U ∧ ∀ z₀ ∈ W, ∃ z : ℝ → E, z 0 = z₀ ∧
        (∀ t ≥ (0 : ℝ), HasDerivWithinAt z (F (z t)) (Set.Ici 0) t) ∧
        Filter.Tendsto (fun t ↦ Metric.infDist (z t) Γ) Filter.atTop (nhds 0) := Iff.rfl

/-- Enlarging the ambient set preserves `Dynamics.IsAttractingLimitCycleIn`. -/
theorem IsAttractingLimitCycleIn.mono {F : E → E} {Γ U U' : Set E}
    (h : IsAttractingLimitCycleIn F Γ U) (hUU' : U ⊆ U') : IsAttractingLimitCycleIn F Γ U' := by
  obtain ⟨hΓU, hper, W, hW_open, hΓW, hWU, hattr⟩ := h
  exact ⟨hΓU.trans hUU', hper, W, hW_open, hΓW, hWU.trans hUU', hattr⟩

end PeriodicOrbits

/-! ### Planar Kolmogorov Slow-Fast Field, Entry-Exit Integral, and Singular Cycle -/

/-- Planar slow-fast Kolmogorov vector field $(\dot{u}, \dot{v}) = (u \varphi(u, v),
\varepsilon v \psi(u, v))$. -/
def kolmogorovSlowFastField (φ ψ : ℝ × ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * φ p, ε * p.2 * ψ p)

theorem kolmogorovSlowFastField_def (φ ψ : ℝ × ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ) :
    kolmogorovSlowFastField φ ψ ε p = (p.1 * φ p, ε * p.2 * ψ p) := rfl

@[simp] theorem kolmogorovSlowFastField_apply (φ ψ : ℝ × ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ) :
    kolmogorovSlowFastField φ ψ ε p = (p.1 * φ p, ε * p.2 * ψ p) := rfl

/-- Pontryagin–Rodygin entry-exit balance along $\{u = 0\}$: $0 < v_0 < v_1$ and
$\int_{v_0}^{v_1} \frac{\varphi(0, v)}{v \psi(0, v)} \,\mathrm{d}v = 0$. -/
def IsEntryExitPair (φ ψ : ℝ × ℝ → ℝ) (v₁ v₀ : ℝ) : Prop :=
  0 < v₀ ∧ v₀ < v₁ ∧ ∫ v in v₀..v₁, φ (0, v) / (v * ψ (0, v)) = 0

theorem isEntryExitPair_def (φ ψ : ℝ × ℝ → ℝ) (v₁ v₀ : ℝ) :
    IsEntryExitPair φ ψ v₁ v₀ =
      (0 < v₀ ∧ v₀ < v₁ ∧ ∫ v in v₀..v₁, φ (0, v) / (v * ψ (0, v)) = 0) := rfl

@[simp] theorem isEntryExitPair_iff (φ ψ : ℝ × ℝ → ℝ) (v₁ v₀ : ℝ) :
    IsEntryExitPair φ ψ v₁ v₀ ↔
      0 < v₀ ∧ v₀ < v₁ ∧ ∫ v in v₀..v₁, φ (0, v) / (v * ψ (0, v)) = 0 := Iff.rfl

/-- Logarithmic characterization of `Dynamics.IsEntryExitPair` when $\varphi(0, v) = v_c - v$ and
$\psi(0, v) = -\delta$ ($\delta > 0$). -/
theorem isEntryExitPair_linearVertical_iff {φ ψ : ℝ × ℝ → ℝ} {v_c δ v₁ v₀ : ℝ}
    (hφ : ∀ v, φ (0, v) = v_c - v) (hψ : ∀ v, ψ (0, v) = -δ)
    (hδ : 0 < δ) (hv₀ : 0 < v₀) (hv₀₁ : v₀ < v₁) :
    IsEntryExitPair φ ψ v₁ v₀ ↔ (v₁ - v₀) - v_c * Real.log (v₁ / v₀) = 0 := by
  have hv₁ : 0 < v₁ := hv₀.trans hv₀₁
  have hpos : ∀ v ∈ uIcc v₀ v₁, 0 < v := fun v hv ↦
    lt_of_lt_of_le hv₀ ((uIcc_of_le hv₀₁.le ▸ hv).1)
  let G : ℝ → ℝ := fun v ↦ (1 / δ) * (v - v_c * Real.log v)
  let g : ℝ → ℝ := fun v ↦ (1 / δ) * (1 - v_c * v⁻¹)
  have hderiv : ∀ v ∈ uIcc v₀ v₁, HasDerivAt G (g v) v := fun v hv ↦
    (((hasDerivAt_id v).fun_sub
      ((Real.hasDerivAt_log (hpos v hv).ne').const_mul v_c))).const_mul (1 / δ)
  have hg_cont : ContinuousOn g (uIcc v₀ v₁) := continuousOn_const.mul (continuousOn_const.sub
    (continuousOn_const.mul (continuousOn_inv₀.mono fun v hv ↦ (hpos v hv).ne')))
  have hint : (∫ v in v₀..v₁, φ (0, v) / (v * ψ (0, v))) = G v₁ - G v₀ := by
    have hcongr : EqOn (fun v ↦ φ (0, v) / (v * ψ (0, v))) g (uIcc v₀ v₁) := fun v hv ↦ by
      have hv_ne := (hpos v hv).ne'; dsimp [g]; rw [hφ v, hψ v]; field_simp [hv_ne, hδ.ne']; ring
    rw [intervalIntegral.integral_congr hcongr]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hg_cont.intervalIntegrable
  have hdiff : G v₁ - G v₀ = (1 / δ) * ((v₁ - v₀) - v_c * Real.log (v₁ / v₀)) := by
    dsimp [G]; rw [Real.log_div hv₁.ne' hv₀.ne']; ring
  rw [isEntryExitPair_iff, hint, hdiff, mul_eq_zero_iff_left (one_div_ne_zero hδ.ne')]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hv₀, hv₀₁, h⟩⟩

/-- Existence and uniqueness of the delayed exit height $v_0 \in (0, v_c)$ when
$\varphi(0, v) = v_c - v$ ($v_c > 0$), $\psi(0, v) = -\delta$ ($\delta > 0$), and $v_1 > v_c$. -/
theorem existsUnique_isEntryExitPair_of_linearVertical {φ ψ : ℝ × ℝ → ℝ} {v_c δ v₁ : ℝ}
    (hφ : ∀ v, φ (0, v) = v_c - v) (hψ : ∀ v, ψ (0, v) = -δ)
    (hv_c : 0 < v_c) (hδ : 0 < δ) (hv₁ : v_c < v₁) :
    ∃! v₀ : ℝ, v₀ ∈ Set.Ioo 0 v_c ∧ IsEntryExitPair φ ψ v₁ v₀ := by
  let H : ℝ → ℝ := fun v ↦ v - v_c * Real.log v
  have hH_d : ∀ {v : ℝ}, 0 < v → HasDerivAt H (1 - v_c * v⁻¹) v := fun hv ↦
    (hasDerivAt_id _).fun_sub ((Real.hasDerivAt_log hv.ne').const_mul v_c)
  have hH_cont : ∀ {s : Set ℝ}, (∀ v ∈ s, 0 < v) → ContinuousOn H s := fun hs ↦
    continuousOn_id.sub (continuousOn_const.mul
      (Real.continuousOn_log.mono fun v hv ↦ (hs v hv).ne'))
  have hH_anti : StrictAntiOn H (Ioc 0 v_c) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 v_c) (hH_cont fun _ hv ↦ hv.1) fun v hv ↦ ?_
    rw [interior_Ioc] at hv; rw [(hH_d hv.1).deriv]
    linarith [show 1 < v_c * v⁻¹ by rw [← div_eq_mul_inv, one_lt_div hv.1]; exact hv.2]
  have hH_mono : StrictMonoOn H (Ici v_c) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici v_c)
      (hH_cont fun _ hv ↦ lt_of_lt_of_le hv_c hv) fun v hv ↦ ?_
    rw [interior_Ici] at hv; rw [(hH_d (hv_c.trans hv)).deriv]
    linarith [show v_c * v⁻¹ < 1 by rw [← div_eq_mul_inv, div_lt_one (hv_c.trans hv)]; exact hv]
  have hH_vc_lt : H v_c < H v₁ := hH_mono (le_rfl : v_c ∈ Ici v_c) hv₁.le hv₁
  let a : ℝ := min (v_c / 2) (Real.exp (-(|H v₁| + 1) / v_c))
  have ha_pos : 0 < a := lt_min (half_pos hv_c) (Real.exp_pos _)
  have ha_lt_vc : a < v_c := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hv_c)
  have hH_v1_lt_a : H v₁ < H a := by
    have hlog_le : Real.log a ≤ -(|H v₁| + 1) / v_c :=
      (Real.log_le_log ha_pos (min_le_right _ _)).trans_eq (Real.log_exp _)
    have hmul_le : v_c * Real.log a ≤ -(|H v₁| + 1) :=
      (mul_le_mul_of_nonneg_left hlog_le hv_c.le).trans_eq (mul_div_cancel₀ _ hv_c.ne')
    dsimp [H]; linarith [le_abs_self (H v₁)]
  obtain ⟨v₀, hv₀_mem, hv₀_eq⟩ := intermediate_value_Icc' ha_lt_vc.le
    (hH_cont fun v hv ↦ lt_of_lt_of_le ha_pos hv.1) ⟨hH_vc_lt.le, hH_v1_lt_a.le⟩
  have hv₀_ioo : v₀ ∈ Ioo 0 v_c := ⟨lt_of_lt_of_le ha_pos hv₀_mem.1,
    lt_of_le_of_ne hv₀_mem.2 fun h ↦ hH_vc_lt.ne (h ▸ hv₀_eq)⟩
  have hpair_iff : ∀ w ∈ Ioo 0 v_c, IsEntryExitPair φ ψ v₁ w ↔ H w = H v₁ := fun w hw ↦ by
    rw [isEntryExitPair_linearVertical_iff hφ hψ hδ hw.1 (hw.2.trans hv₁)]
    dsimp [H]; rw [Real.log_div (hv_c.trans hv₁).ne' hw.1.ne']; constructor <;> intro h <;> linarith
  refine ⟨v₀, ⟨hv₀_ioo, (hpair_iff v₀ hv₀_ioo).mpr hv₀_eq⟩, fun w ⟨hw_mem, hw_pair⟩ ↦ ?_⟩
  exact hH_anti.injOn ⟨hw_mem.1, hw_mem.2.le⟩ ⟨hv₀_ioo.1, hv₀_ioo.2.le⟩
    (((hpair_iff w hw_mem).mp hw_pair).trans hv₀_eq.symm)

/-- Four-segment singular relaxation cycle in $\mathbb{R}^2$: right slow arc
$\{(u, q(u)) : u_f \le u \le u_{\mathrm{land}}\}$, upper jump $[0, u_f] \times \{v_f\}$, vertical
entry-exit segment $\{0\} \times [v_0, v_f]$, and lower jump $[0, u_{\mathrm{land}}] \times
\{v_0\}$. -/
def singularRelaxationCycle (q : ℝ → ℝ) (u_f u_land v₀ v_f : ℝ) : Set (ℝ × ℝ) :=
  ((fun u ↦ (u, q u)) '' Set.Icc u_f u_land) ∪ (Set.Icc 0 u_f ×ˢ {v_f}) ∪
    ({0} ×ˢ Set.Icc v₀ v_f) ∪ (Set.Icc 0 u_land ×ˢ {v₀})

theorem singularRelaxationCycle_def (q : ℝ → ℝ) (u_f u_land v₀ v_f : ℝ) :
    singularRelaxationCycle q u_f u_land v₀ v_f =
      ((fun u ↦ (u, q u)) '' Set.Icc u_f u_land) ∪ (Set.Icc 0 u_f ×ˢ {v_f}) ∪
        ({0} ×ˢ Set.Icc v₀ v_f) ∪ (Set.Icc 0 u_land ×ˢ {v₀}) := rfl

/-- Compactness of `Dynamics.singularRelaxationCycle` when $q$ is continuous on
$[u_f, u_{\mathrm{land}}]$. -/
theorem isCompact_singularRelaxationCycle {q : ℝ → ℝ} {u_f u_land v₀ v_f : ℝ}
    (hq : ContinuousOn q (Set.Icc u_f u_land)) :
    IsCompact (singularRelaxationCycle q u_f u_land v₀ v_f) :=
  (((isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk hq)).union
    (isCompact_Icc.prod isCompact_singleton)).union
    (isCompact_singleton.prod isCompact_Icc)).union (isCompact_Icc.prod isCompact_singleton)

/-- Nonemptiness of `Dynamics.singularRelaxationCycle` when $v_0 \le v_f$. -/
theorem nonempty_singularRelaxationCycle {q : ℝ → ℝ} {u_f u_land v₀ v_f : ℝ} (hv : v₀ ≤ v_f) :
    (singularRelaxationCycle q u_f u_land v₀ v_f).Nonempty :=
  ⟨(0, v₀), Or.inl (Or.inr ⟨mem_singleton 0, left_mem_Icc.mpr hv⟩)⟩

/-! ### Unimodal Kolmogorov Relaxation Hypothesis and Limit-Cycle Theorem -/

/-- Smoothness and geometric hypotheses for a planar slow-fast Kolmogorov predator-prey system
$(\dot{u}, \dot{v}) = (u \varphi(u, v), \varepsilon v \psi(u, v))$ on an open domain $\Omega$ with
unimodal critical nullcline $v = q(u)$ on $[0, b_u]$, generic jump fold at $u_f$, coexistence
equilibrium $(u_{\mathrm{eq}}, q(u_{\mathrm{eq}}))$ on $0 < u_{\mathrm{eq}} < u_f$, and entry-exit
landing height $q(u_{\mathrm{land}}) = v_0 \in (0, q(0))$ on $(u_f, b_u)$. -/
def IsUnimodalKolmogorovRelaxation
    (Ω : Set (ℝ × ℝ)) (φ ψ : ℝ × ℝ → ℝ) (q : ℝ → ℝ) (b_u b_v u_f u_land v₀ u_eq : ℝ) : Prop :=
  0 < u_eq ∧ u_eq < u_f ∧ u_f < u_land ∧ u_land < b_u ∧
  0 < v₀ ∧ v₀ < q 0 ∧ q 0 < q u_f ∧ q u_f < b_v ∧ IsOpen Ω ∧ Set.Icc 0 b_u ×ˢ Set.Icc 0 b_v ⊆ Ω ∧
  ContDiffOn ℝ 3 φ Ω ∧ ContDiffOn ℝ 3 ψ Ω ∧ ContDiffOn ℝ 3 q (Set.Icc 0 b_u) ∧
  (∀ u ∈ Set.Icc 0 b_u, φ (u, q u) = 0) ∧ q b_u = 0 ∧
  (∀ p ∈ Set.Icc 0 b_u ×ˢ Set.Icc 0 b_v, deriv (fun v ↦ φ (p.1, v)) p.2 < 0) ∧
  (∃ η > (0 : ℝ), Set.Icc 0 (b_u + η) ×ˢ Set.Icc 0 b_v ⊆ Ω ∧
    ∀ u ∈ Set.Ioo b_u (b_u + η), ∀ v ∈ Set.Icc 0 b_v, φ (u, v) < 0) ∧
  (∀ u ∈ Set.Ico 0 u_f, 0 < deriv q u) ∧ deriv q u_f = 0 ∧ iteratedDeriv 2 q u_f < 0 ∧
  (∀ u ∈ Set.Ioc u_f b_u, deriv q u < 0) ∧ (∀ v ∈ Set.Icc 0 b_v, ψ (0, v) < 0) ∧
  IsEntryExitPair φ ψ (q u_f) v₀ ∧ q u_land = v₀ ∧
  (∀ p ∈ Set.Ioo 0 b_u ×ˢ Set.Ioo 0 b_v, φ p = 0 ∧ ψ p = 0 ↔ p = (u_eq, q u_eq)) ∧
  (∀ u ∈ Set.Icc u_f b_u, 0 < ψ (u, q u))

theorem isUnimodalKolmogorovRelaxation_def
    (Ω : Set (ℝ × ℝ)) (φ ψ : ℝ × ℝ → ℝ) (q : ℝ → ℝ) (b_u b_v u_f u_land v₀ u_eq : ℝ) :
    IsUnimodalKolmogorovRelaxation Ω φ ψ q b_u b_v u_f u_land v₀ u_eq =
      (0 < u_eq ∧ u_eq < u_f ∧ u_f < u_land ∧ u_land < b_u ∧
      0 < v₀ ∧ v₀ < q 0 ∧ q 0 < q u_f ∧ q u_f < b_v ∧
      IsOpen Ω ∧ Set.Icc 0 b_u ×ˢ Set.Icc 0 b_v ⊆ Ω ∧
      ContDiffOn ℝ 3 φ Ω ∧ ContDiffOn ℝ 3 ψ Ω ∧ ContDiffOn ℝ 3 q (Set.Icc 0 b_u) ∧
      (∀ u ∈ Set.Icc 0 b_u, φ (u, q u) = 0) ∧ q b_u = 0 ∧
      (∀ p ∈ Set.Icc 0 b_u ×ˢ Set.Icc 0 b_v, deriv (fun v ↦ φ (p.1, v)) p.2 < 0) ∧
      (∃ η > (0 : ℝ), Set.Icc 0 (b_u + η) ×ˢ Set.Icc 0 b_v ⊆ Ω ∧
        ∀ u ∈ Set.Ioo b_u (b_u + η), ∀ v ∈ Set.Icc 0 b_v, φ (u, v) < 0) ∧
      (∀ u ∈ Set.Ico 0 u_f, 0 < deriv q u) ∧ deriv q u_f = 0 ∧ iteratedDeriv 2 q u_f < 0 ∧
      (∀ u ∈ Set.Ioc u_f b_u, deriv q u < 0) ∧ (∀ v ∈ Set.Icc 0 b_v, ψ (0, v) < 0) ∧
      IsEntryExitPair φ ψ (q u_f) v₀ ∧ q u_land = v₀ ∧
      (∀ p ∈ Set.Ioo 0 b_u ×ˢ Set.Ioo 0 b_v, φ p = 0 ∧ ψ p = 0 ↔ p = (u_eq, q u_eq)) ∧
      (∀ u ∈ Set.Icc u_f b_u, 0 < ψ (u, q u))) := rfl

@[simp] theorem isUnimodalKolmogorovRelaxation_iff
    (Ω : Set (ℝ × ℝ)) (φ ψ : ℝ × ℝ → ℝ) (q : ℝ → ℝ) (b_u b_v u_f u_land v₀ u_eq : ℝ) :
    IsUnimodalKolmogorovRelaxation Ω φ ψ q b_u b_v u_f u_land v₀ u_eq ↔
      0 < u_eq ∧ u_eq < u_f ∧ u_f < u_land ∧ u_land < b_u ∧
      0 < v₀ ∧ v₀ < q 0 ∧ q 0 < q u_f ∧ q u_f < b_v ∧
      IsOpen Ω ∧ Set.Icc 0 b_u ×ˢ Set.Icc 0 b_v ⊆ Ω ∧
      ContDiffOn ℝ 3 φ Ω ∧ ContDiffOn ℝ 3 ψ Ω ∧ ContDiffOn ℝ 3 q (Set.Icc 0 b_u) ∧
      (∀ u ∈ Set.Icc 0 b_u, φ (u, q u) = 0) ∧ q b_u = 0 ∧
      (∀ p ∈ Set.Icc 0 b_u ×ˢ Set.Icc 0 b_v, deriv (fun v ↦ φ (p.1, v)) p.2 < 0) ∧
      (∃ η > (0 : ℝ), Set.Icc 0 (b_u + η) ×ˢ Set.Icc 0 b_v ⊆ Ω ∧
        ∀ u ∈ Set.Ioo b_u (b_u + η), ∀ v ∈ Set.Icc 0 b_v, φ (u, v) < 0) ∧
      (∀ u ∈ Set.Ico 0 u_f, 0 < deriv q u) ∧ deriv q u_f = 0 ∧ iteratedDeriv 2 q u_f < 0 ∧
      (∀ u ∈ Set.Ioc u_f b_u, deriv q u < 0) ∧ (∀ v ∈ Set.Icc 0 b_v, ψ (0, v) < 0) ∧
      IsEntryExitPair φ ψ (q u_f) v₀ ∧ q u_land = v₀ ∧
      (∀ p ∈ Set.Ioo 0 b_u ×ˢ Set.Ioo 0 b_v, φ p = 0 ∧ ψ p = 0 ↔ p = (u_eq, q u_eq)) ∧
      (∀ u ∈ Set.Icc u_f b_u, 0 < ψ (u, q u)) := Iff.rfl

/-- Under `Dynamics.IsUnimodalKolmogorovRelaxation`, $\Gamma_0 \subseteq [0, u_{\mathrm{land}}]
\times [v_0, q(u_f)] \subseteq \Omega$. -/
theorem IsUnimodalKolmogorovRelaxation.singularRelaxationCycle_subset_domain
    {Ω : Set (ℝ × ℝ)} {φ ψ : ℝ × ℝ → ℝ} {q : ℝ → ℝ} {b_u b_v u_f u_land v₀ u_eq : ℝ}
    (hsys : IsUnimodalKolmogorovRelaxation Ω φ ψ q b_u b_v u_f u_land v₀ u_eq) :
    singularRelaxationCycle q u_f u_land v₀ (q u_f) ⊆
      Set.Icc 0 u_land ×ˢ Set.Icc v₀ (q u_f) ∧
      singularRelaxationCycle q u_f u_land v₀ (q u_f) ⊆ Ω := by
  obtain ⟨hu_eq_pos, hu_eq_f, hu_f_land, hu_land_bu, hv₀_pos, hv₀_q0, hq0_quf, hquf_bv,
    _, hbox_Ω, _, _, hq_cd, _, _, _, _, _, _, _, hq_neg, _, _, hq_land, _, _⟩ := hsys
  have hu_f_pos : 0 < u_f := hu_eq_pos.trans hu_eq_f
  have hq_anti : AntitoneOn q (Icc u_f u_land) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc u_f u_land)
      (hq_cd.continuousOn.mono (Icc_subset_Icc hu_f_pos.le hu_land_bu.le)) ?_ ?_
    · intro u hu; rw [interior_Icc] at hu
      exact ((hq_cd.contDiffAt (Icc_mem_nhds (hu_f_pos.trans hu.1)
        (hu.2.trans hu_land_bu))).differentiableAt (by norm_num)).differentiableWithinAt
    · intro u hu; rw [interior_Icc] at hu; exact (hq_neg u ⟨hu.1, hu.2.le.trans hu_land_bu.le⟩).le
  have hsub_rect : singularRelaxationCycle q u_f u_land v₀ (q u_f) ⊆
      Icc 0 u_land ×ˢ Icc v₀ (q u_f) := by
    rintro ⟨x, y⟩ (((⟨u, hu, hxy⟩ | ⟨hu, hv⟩) | ⟨hu, hv⟩) | ⟨hu, hv⟩)
    · rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
      exact ⟨⟨hu_f_pos.le.trans hu.1, hu.2⟩, hq_land ▸ hq_anti hu ⟨hu_f_land.le, le_rfl⟩ hu.2,
        hq_anti ⟨le_rfl, hu_f_land.le⟩ hu hu.1⟩
    · dsimp at hu hv; rw [mem_singleton_iff.mp hv]
      exact ⟨⟨hu.1, hu.2.trans hu_f_land.le⟩, (hv₀_q0.trans hq0_quf).le, le_rfl⟩
    · dsimp at hu hv; rw [mem_singleton_iff.mp hu]
      exact ⟨⟨le_rfl, (hu_f_pos.trans hu_f_land).le⟩, hv⟩
    · dsimp at hu hv; rw [mem_singleton_iff.mp hv]
      exact ⟨hu, le_rfl, (hv₀_q0.trans hq0_quf).le⟩
  exact ⟨hsub_rect, hsub_rect.trans ((Set.prod_mono (Icc_subset_Icc_right hu_land_bu.le)
    (Icc_subset_Icc hv₀_pos.le hquf_bv.le)).trans hbox_Ω)⟩

/-- **Kolmogorov Slow-Fast Relaxation Oscillation Theorem** (S. Rinaldi and S. Muratori,
"Slow-fast limit cycles in predator-prey models", *Ecological Modelling* 61 (1992), 287–308,
Theorem 1; M. Krupa and P. Szmolyan, "Extending geometric singular perturbation theory to
nonhyperbolic points—folds and canards in two dimensions", *SIAM J. Math. Anal.* 33(2) (2001),
286–314, Theorem 2.1, and "Relaxation oscillation and canard explosion", *J. Differential
Equations* 174 (2001), 312–368; C. Wang and X. Zhang, "Relaxation oscillations in a slow–fast
modified Leslie–Gower model", *Applied Mathematics Letters* 87 (2019), 147–153, Theorem 2.1):
under `Dynamics.IsUnimodalKolmogorovRelaxation`, every open neighborhood $U$ of $\Gamma_0$ contains
an open neighborhood $U_0 \subseteq U$ of $\Gamma_0$ in which, for all $\varepsilon \in (0,
\varepsilon_0)$, `Dynamics.kolmogorovSlowFastField` has a unique periodic orbit $\Gamma_\varepsilon
\subseteq U_0$, attracting in $U_0$ and converging to $\Gamma_0$ in Hausdorff distance as
$\varepsilon \to 0^+$. -/
theorem kolmogorov_relaxation_oscillation_limitCycle
    {Ω U : Set (ℝ × ℝ)} {φ ψ : ℝ × ℝ → ℝ} {q : ℝ → ℝ} {b_u b_v u_f u_land v₀ u_eq : ℝ}
    (hsys : IsUnimodalKolmogorovRelaxation Ω φ ψ q b_u b_v u_f u_land v₀ u_eq)
    (hU_open : IsOpen U) (hΓ₀_sub : singularRelaxationCycle q u_f u_land v₀ (q u_f) ⊆ U) :
    ∃ U₀ : Set (ℝ × ℝ), IsOpen U₀ ∧
      singularRelaxationCycle q u_f u_land v₀ (q u_f) ⊆ U₀ ∧ U₀ ⊆ U ∧
      ∃ ε₀ > (0 : ℝ), ∃ Γ : ℝ → Set (ℝ × ℝ),
        (∀ ε ∈ Set.Ioo 0 ε₀,
          IsAttractingLimitCycleIn (kolmogorovSlowFastField φ ψ ε) (Γ ε) U₀) ∧
        (∀ ε ∈ Set.Ioo 0 ε₀, ∀ Γ' : Set (ℝ × ℝ),
          IsPeriodicOrbitSet (kolmogorovSlowFastField φ ψ ε) Γ' → Γ' ⊆ U₀ → Γ' = Γ ε) ∧
        Filter.Tendsto
          (fun ε ↦ Metric.hausdorffDist (Γ ε)
            (singularRelaxationCycle q u_f u_land v₀ (q u_f)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨hu_eq, hu_eq_f, hu_f_land, hu_land_bu, hv₀, hv₀_q0, hq0_quf, hquf_bv,
    hΩ_open, hbox_Ω, hφ_c3, hψ_c3, hq_c3, hφ_null, _, hφ_v, _, hq'_pos, hq'_uf, hq''_uf,
    hq'_neg, hψ0_neg, ⟨_, _, hbal_int⟩, hq_land, _, hψ_right_pos⟩ := hsys
  exact PaperLib.Dynamics.exists_poincare_entryExit_cycle hΩ_open hU_open hu_eq hu_eq_f
    hu_f_land hu_land_bu hv₀ hv₀_q0 hq0_quf hquf_bv hbox_Ω hφ_c3 hψ_c3 hq_c3 hφ_null hφ_v
    hq'_pos hq'_uf hq''_uf hq'_neg hψ0_neg hψ_right_pos hq_land hbal_int hΓ₀_sub

/-- Pointwise extraction corollary of `Dynamics.kolmogorov_relaxation_oscillation_limitCycle`:
for each $\varepsilon \in (0, \varepsilon_0)$, there is a unique periodic orbit $\Gamma \subseteq
U_0$, attracting in both $U_0$ and $U$. -/
theorem exists_unique_relaxation_limitCycle
    {Ω U : Set (ℝ × ℝ)} {φ ψ : ℝ × ℝ → ℝ} {q : ℝ → ℝ} {b_u b_v u_f u_land v₀ u_eq : ℝ}
    (hsys : IsUnimodalKolmogorovRelaxation Ω φ ψ q b_u b_v u_f u_land v₀ u_eq)
    (hU_open : IsOpen U) (hΓ₀_sub : singularRelaxationCycle q u_f u_land v₀ (q u_f) ⊆ U) :
    ∃ U₀ : Set (ℝ × ℝ), IsOpen U₀ ∧
      singularRelaxationCycle q u_f u_land v₀ (q u_f) ⊆ U₀ ∧ U₀ ⊆ U ∧
      ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo 0 ε₀, ∃ Γ : Set (ℝ × ℝ), Γ ⊆ U₀ ∧
        IsAttractingLimitCycleIn (kolmogorovSlowFastField φ ψ ε) Γ U₀ ∧
        IsAttractingLimitCycleIn (kolmogorovSlowFastField φ ψ ε) Γ U ∧
        ∀ Γ' : Set (ℝ × ℝ),
          IsPeriodicOrbitSet (kolmogorovSlowFastField φ ψ ε) Γ' → Γ' ⊆ U₀ → Γ' = Γ := by
  obtain ⟨U₀, hU₀_open, hΓ₀_U₀, hU₀_U, ε₀, hε₀, Γ, hattr, huniq, _⟩ :=
    kolmogorov_relaxation_oscillation_limitCycle hsys hU_open hΓ₀_sub
  exact ⟨U₀, hU₀_open, hΓ₀_U₀, hU₀_U, ε₀, hε₀, fun ε hε ↦
    ⟨Γ ε, (hattr ε hε).1, hattr ε hε, (hattr ε hε).mono hU₀_U, huniq ε hε⟩⟩

/-! ### Return-Map Contraction, Hsu Lyapunov Sharpness, and Explicit Witnesses -/

/-- **Composite Poincaré return-map contraction**: if $\Phi \colon [a, b] \to S$ is $K_1$-Lipschitz
and $\Psi \colon S \to [a, b]$ is $K_2$-Lipschitz ($a \le b$) with $K_1 K_2 < 1$, then $\Psi \circ
\Phi$ has a unique fixed point $v_* \in [a, b]$ attracting all iterates on $[a, b]$. -/
theorem poincare_returnMap_contraction_fixedPoint {a b : ℝ} {S : Set ℝ} {Φ Ψ : ℝ → ℝ}
    {K₁ K₂ : ℝ≥0} (hab : a ≤ b) (hΦ_maps : Set.MapsTo Φ (Set.Icc a b) S)
    (hΨ_maps : Set.MapsTo Ψ S (Set.Icc a b)) (hΦ_lip : LipschitzOnWith K₁ Φ (Set.Icc a b))
    (hΨ_lip : LipschitzOnWith K₂ Ψ S) (hK : K₁ * K₂ < 1) :
    ∃ v_star ∈ Set.Icc a b, Ψ (Φ v_star) = v_star ∧
      (∀ w ∈ Set.Icc a b, Ψ (Φ w) = w → w = v_star) ∧
      ∀ v ∈ Set.Icc a b, Filter.Tendsto (fun n ↦ (Ψ ∘ Φ)^[n] v) Filter.atTop (nhds v_star) := by
  let I : Set ℝ := Icc a b
  have : CompleteSpace I := isClosed_Icc.completeSpace_coe
  have : Nonempty I := ⟨⟨a, left_mem_Icc.mpr hab⟩⟩
  have hR_lip : LipschitzOnWith (K₂ * K₁) (Ψ ∘ Φ) I := hΨ_lip.comp hΦ_lip hΦ_maps
  let RI : I → I := fun x ↦ ⟨Ψ (Φ x.1), (hΨ_maps.comp hΦ_maps) x.2⟩
  have hRI_con : ContractingWith (K₁ * K₂) RI := ⟨hK, LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_mul, mul_comm (K₁ : ℝ) (K₂ : ℝ), ← NNReal.coe_mul]
    exact hR_lip.dist_le_mul x.1 x.2 y.1 y.2⟩
  let x_star : I := hRI_con.fixedPoint RI
  have hiter : ∀ (x : I) (n : ℕ), ((RI^[n] x : I) : ℝ) = (Ψ ∘ Φ)^[n] x.1 := fun x n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact congrArg (Ψ ∘ Φ) ih
  refine ⟨x_star.1, x_star.2, congrArg Subtype.val hRI_con.fixedPoint_isFixedPt,
    fun w hw hfix ↦ congrArg Subtype.val (hRI_con.fixedPoint_unique
      (Subtype.ext hfix : RI ⟨w, hw⟩ = ⟨w, hw⟩)),
    fun v hv ↦ ((continuous_subtype_val.tendsto x_star).comp
      (hRI_con.tendsto_iterate_fixedPoint ⟨v, hv⟩)).congr (hiter ⟨v, hv⟩)⟩

/-- **Sharpness of repelling equilibrium via Hsu's Lyapunov function** (S.-B. Hsu, *J. Differential
Equations* 30 (1978), 35–45): for $F(u, v) = (u \rho(u)(q(u) - v), \varepsilon \kappa v \rho(u)(u -
u_*))$ with $\varepsilon, \kappa, u_* > 0$, $\rho > 0$ on $(0, \infty)$, and $(u - u_*)(q(u) -
q(u_*)) < 0$ for all $u > 0$ with $u \neq u_*$, no periodic orbit exists in $(0, \infty)^2$. -/
theorem not_isPeriodicOrbitSet_of_hsu_lyapunov {ρ q : ℝ → ℝ} {ε κ u_star : ℝ}
    (hε : 0 < ε) (hκ : 0 < κ) (hu_star : 0 < u_star) (hρ : ∀ u > (0 : ℝ), 0 < ρ u)
    (hq : ∀ u > (0 : ℝ), u ≠ u_star → (u - u_star) * (q u - q u_star) < 0)
    {Γ : Set (ℝ × ℝ)} (hΓ : Γ ⊆ Set.Ioi 0 ×ˢ Set.Ioi 0) :
    ¬ IsPeriodicOrbitSet
      (fun p : ℝ × ℝ ↦
        (p.1 * ρ p.1 * (q p.1 - p.2), ε * κ * p.2 * ρ p.1 * (p.1 - u_star))) Γ := by
  rintro ⟨γ, T, hT, hper, hderiv, ⟨t₁, t₂, ht₁₂⟩, rfl⟩
  have hpos : ∀ t : ℝ, 0 < (γ t).1 ∧ 0 < (γ t).2 := fun t ↦ hΓ ⟨t, rfl⟩
  let c : ℝ := 1 / (ε * κ); have hc_ne : ε * κ ≠ 0 := (mul_pos hε hκ).ne'
  let W : ℝ → ℝ := fun t ↦
    ((γ t).1 - u_star * Real.log (γ t).1) + c * ((γ t).2 - q u_star * Real.log (γ t).2)
  have hW_d : ∀ t : ℝ,
      HasDerivAt W (ρ (γ t).1 * ((γ t).1 - u_star) * (q (γ t).1 - q u_star)) t := fun t ↦ by
    have hu_pos := (hpos t).1; have hv_pos := (hpos t).2
    have hu_d : HasDerivAt (fun s ↦ (γ s).1) ((γ t).1 * ρ (γ t).1 * (q (γ t).1 - (γ t).2)) t :=
      (hderiv t).fst
    have hv_d : HasDerivAt (fun s ↦ (γ s).2)
        (ε * κ * (γ t).2 * ρ (γ t).1 * ((γ t).1 - u_star)) t := (hderiv t).snd
    exact ((hu_d.fun_sub ((hu_d.log hu_pos.ne').const_mul u_star)).fun_add
      ((hv_d.fun_sub ((hv_d.log hv_pos.ne').const_mul (q u_star))).const_mul c)).congr_deriv
      (by dsimp [c]; field_simp [hu_pos.ne', hv_pos.ne', hc_ne]; ring)
  have hW_nonpos : ∀ t : ℝ,
      ρ (γ t).1 * ((γ t).1 - u_star) * (q (γ t).1 - q u_star) ≤ 0 := fun t ↦ by
    by_cases heq : (γ t).1 = u_star
    · simp [heq]
    · linarith [mul_neg_of_pos_of_neg (hρ (γ t).1 (hpos t).1) (hq (γ t).1 (hpos t).1 heq)]
  have hW_anti : Antitone W := antitone_of_deriv_nonpos
    (fun t ↦ (hW_d t).differentiableAt) fun t ↦ (hW_d t).deriv ▸ hW_nonpos t
  have hW_per : Function.Periodic W T := fun t ↦ by simp [W, hper t]
  have hW_const : ∀ t : ℝ, W t = W 0 := fun t ↦ by
    obtain ⟨s, ⟨hs0, hsT⟩, hWs⟩ := periodic_exists_mem_Icc hT hW_per t
    exact hWs.symm.trans (le_antisymm (hW_anti hs0) ((by simpa using hW_per 0 : W T = W 0) ▸
      hW_anti hsT))
  have hu_eq : ∀ t : ℝ, (γ t).1 = u_star := fun t ↦ by
    have hzero := (hW_d t).unique
      ((hasDerivAt_const t (W 0)).congr_of_eventuallyEq (Eventually.of_forall hW_const))
    by_contra hne
    linarith [hzero, mul_neg_of_pos_of_neg (hρ (γ t).1 (hpos t).1) (hq (γ t).1 (hpos t).1 hne)]
  have hv_eq : ∀ t : ℝ, (γ t).2 = q u_star := fun t ↦ by
    have hu_d : HasDerivAt (fun s ↦ (γ s).1) ((γ t).1 * ρ (γ t).1 * (q (γ t).1 - (γ t).2)) t :=
      (hderiv t).fst
    have h0 := hu_d.unique
      ((hasDerivAt_const t u_star).congr_of_eventuallyEq (Eventually.of_forall hu_eq))
    rw [hu_eq t] at h0
    linarith [(mul_eq_zero.mp h0).resolve_left (mul_pos hu_star (hρ u_star hu_star)).ne']
  have hγ_c : ∀ t : ℝ, γ t = (u_star, q u_star) := fun t ↦ Prod.ext (hu_eq t) (hv_eq t)
  exact ht₁₂ ((hγ_c t₁).trans (hγ_c t₂).symm)

private lemma mul_cos_sq_add_mul_sin_sq (a t : ℝ) :
    (a * Real.cos t) ^ 2 + (a * Real.sin t) ^ 2 = a ^ 2 := by
  calc (a * Real.cos t) ^ 2 + (a * Real.sin t) ^ 2
      = a ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
    _ = a ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

private lemma circle_eq_range_cos_sin {r : ℝ} (hr : 0 < r) :
    {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = r ^ 2} =
      Set.range (fun t : ℝ ↦ (r * Real.cos t, r * Real.sin t)) := by
  ext ⟨x, y⟩; constructor
  · intro (hxy : x ^ 2 + y ^ 2 = r ^ 2)
    have hx_sq : (x / r) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (sq_pos_of_pos hr)]; linarith [sq_nonneg y]
    have hx_low : -1 ≤ x / r := by nlinarith
    have hx_high : x / r ≤ 1 := by nlinarith
    let θ : ℝ := if 0 ≤ y then Real.arccos (x / r) else -Real.arccos (x / r)
    refine ⟨θ, Prod.ext ?_ ?_⟩
    · have hcos : Real.cos θ = x / r := by
        dsimp [θ]; split_ifs <;> simp [Real.cos_arccos hx_low hx_high]
      dsimp; rw [hcos, mul_div_cancel₀ _ hr.ne']
    · have hy_sq : 1 - (x / r) ^ 2 = (y / r) ^ 2 := by field_simp [hr.ne']; linarith
      dsimp [θ]; split_ifs with hy0
      · rw [Real.sin_arccos, hy_sq, Real.sqrt_sq (div_nonneg hy0 hr.le), mul_div_cancel₀ _ hr.ne']
      · rw [Real.sin_neg, Real.sin_arccos, hy_sq, Real.sqrt_sq_eq_abs,
          abs_of_neg (div_neg_of_neg_of_pos (lt_of_not_ge hy0) hr)]; field_simp [hr.ne']
  · rintro ⟨t, h⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact mul_cos_sq_add_mul_sin_sq r t

/-- **Explicit periodic-orbit witness**: the unit circle is a periodic orbit of $(-y, x)$. -/
theorem planar_unitCircle_isPeriodicOrbitSet :
    IsPeriodicOrbitSet (fun p : ℝ × ℝ ↦ (-p.2, p.1)) {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1} := by
  refine ⟨fun t ↦ (Real.cos t, Real.sin t), 2 * Real.pi, mul_pos two_pos Real.pi_pos,
    fun t ↦ Prod.ext (Real.cos_add_two_pi t) (Real.sin_add_two_pi t),
    fun t ↦ HasDerivAt.prodMk (Real.hasDerivAt_cos t) (Real.hasDerivAt_sin t),
    ⟨0, Real.pi, fun h ↦ by have h1 := congrArg Prod.fst h; simp at h1; linarith⟩, ?_⟩
  simpa using circle_eq_range_cos_sin zero_lt_one

/-- **Explicit attracting limit-cycle witness**: for every $r > 0$, the circle $x^2 + y^2 = r^2$
is an attracting limit cycle of $F_r(x, y) = (-y + x(r^2 - (x^2 + y^2)), x + y(r^2 - (x^2 + y^2)))$
on $\mathbb{R}^2 \setminus \{(0, 0)\}$. -/
theorem planar_circle_isAttractingLimitCycleIn {r : ℝ} (hr : 0 < r) :
    IsAttractingLimitCycleIn
      (fun p : ℝ × ℝ ↦ (-p.2 + p.1 * (r ^ 2 - (p.1 ^ 2 + p.2 ^ 2)),
        p.1 + p.2 * (r ^ 2 - (p.1 ^ 2 + p.2 ^ 2))))
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = r ^ 2} ({(0, 0)}ᶜ : Set (ℝ × ℝ)) := by
  let F : ℝ × ℝ → ℝ × ℝ := fun p ↦
    (-p.2 + p.1 * (r ^ 2 - (p.1 ^ 2 + p.2 ^ 2)), p.1 + p.2 * (r ^ 2 - (p.1 ^ 2 + p.2 ^ 2)))
  let Γ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = r ^ 2}
  let U : Set (ℝ × ℝ) := {(0, 0)}ᶜ
  have hΓ_sub : Γ ⊆ U := fun p hp hp0 ↦ by
    rw [mem_singleton_iff.mp hp0] at hp; change (0 : ℝ) ^ 2 + 0 ^ 2 = r ^ 2 at hp
    nlinarith [sq_pos_of_pos hr]
  have hΓ_per : IsPeriodicOrbitSet F Γ := by
    refine ⟨fun t ↦ (r * Real.cos t, r * Real.sin t), 2 * Real.pi, mul_pos two_pos Real.pi_pos,
      fun t ↦ Prod.ext (by dsimp; rw [Real.cos_add_two_pi])
        (by dsimp; rw [Real.sin_add_two_pi]), fun t ↦ ?_,
      ⟨0, Real.pi, fun h ↦ by have h1 := congrArg Prod.fst h; simp at h1; linarith⟩,
      circle_eq_range_cos_sin hr⟩
    have hd1 : HasDerivAt (fun s ↦ r * Real.cos s) (-r * Real.sin t) t := by
      simpa [neg_mul] using (Real.hasDerivAt_cos t).const_mul r
    exact (HasDerivAt.prodMk hd1 ((Real.hasDerivAt_sin t).const_mul r)).congr_deriv
      (by ext <;> dsimp [F] <;> rw [mul_cos_sq_add_mul_sin_sq r t] <;> ring)
  refine ⟨hΓ_sub, hΓ_per, U, isClosed_singleton.isOpen_compl, hΓ_sub, Subset.rfl, ?_⟩
  rintro ⟨x₀, y₀⟩ hz₀
  have hsq₀_pos : 0 < x₀ ^ 2 + y₀ ^ 2 := by
    by_contra hle; exact hz₀ (mem_singleton_iff.mpr (Prod.ext
      (by nlinarith [sq_nonneg x₀, sq_nonneg y₀]) (by nlinarith [sq_nonneg x₀, sq_nonneg y₀])))
  let R₀ : ℝ := Real.sqrt (x₀ ^ 2 + y₀ ^ 2); have hR₀_pos : 0 < R₀ := Real.sqrt_pos.mpr hsq₀_pos
  have hR₀_sq : R₀ ^ 2 = x₀ ^ 2 + y₀ ^ 2 := Real.sq_sqrt hsq₀_pos.le
  let c₀ : ℝ := x₀ / R₀; let s₀ : ℝ := y₀ / R₀
  have hcs_sq : c₀ ^ 2 + s₀ ^ 2 = 1 := by dsimp [c₀, s₀]; field_simp [hR₀_pos.ne']; linarith
  let u₁ : ℝ → ℝ := fun t ↦ c₀ * Real.cos t - s₀ * Real.sin t
  let u₂ : ℝ → ℝ := fun t ↦ c₀ * Real.sin t + s₀ * Real.cos t
  have hu_sq : ∀ t : ℝ, u₁ t ^ 2 + u₂ t ^ 2 = 1 := fun t ↦ by
    calc u₁ t ^ 2 + u₂ t ^ 2 = (c₀ ^ 2 + s₀ ^ 2) * (Real.cos t ^ 2 + Real.sin t ^ 2) := by
          dsimp [u₁, u₂]; ring
      _ = 1 := by rw [hcs_sq, Real.cos_sq_add_sin_sq, mul_one]
  let D : ℝ → ℝ := fun t ↦ 1 + (r ^ 2 / R₀ ^ 2 - 1) * Real.exp (-2 * r ^ 2 * t)
  have hD_pos : ∀ t ≥ (0 : ℝ), 0 < D t := fun t ht ↦ by
    have hexp_pos : 0 < Real.exp (-2 * r ^ 2 * t) := Real.exp_pos _
    have hexp_le : Real.exp (-2 * r ^ 2 * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])
    have hp := mul_pos (div_pos (sq_pos_of_pos hr) (sq_pos_of_pos hR₀_pos)) hexp_pos
    dsimp [D]; nlinarith
  let R : ℝ → ℝ := fun t ↦ r * (Real.sqrt (D t))⁻¹
  let z : ℝ → ℝ × ℝ := fun t ↦ (R t * u₁ t, R t * u₂ t)
  have hz0 : z 0 = (x₀, y₀) := by
    have hD0 : D 0 = (r / R₀) ^ 2 := by dsimp [D]; rw [mul_zero, Real.exp_zero, mul_one]; ring
    have hR0 : R 0 = R₀ := by
      dsimp [R]; rw [hD0, Real.sqrt_sq (div_nonneg hr.le hR₀_pos.le)]
      field_simp [hr.ne', hR₀_pos.ne']
    ext <;> dsimp [z, u₁, u₂, c₀, s₀] <;> rw [hR0] <;> simp [mul_div_cancel₀ _ hR₀_pos.ne']
  have hz_deriv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt z (F (z t)) (Ici 0) t := fun t ht ↦ by
    have hDt_pos := hD_pos t ht; have hsqt_pos := Real.sqrt_pos.mpr hDt_pos
    have hD_d : HasDerivAt D (-2 * r ^ 2 * (D t - 1)) t := ((hasDerivAt_const t (1 : ℝ)).fun_add
      ((((hasDerivAt_id t).const_mul (-2 * r ^ 2)).exp).const_mul
        (r ^ 2 / R₀ ^ 2 - 1))).congr_deriv (by dsimp [D]; ring)
    have hR_d : HasDerivAt R (R t * (r ^ 2 - R t ^ 2)) t :=
      ((((hD_d.sqrt hDt_pos.ne').inv hsqt_pos.ne').const_mul r).congr_deriv (by
        dsimp [R]; field_simp [hsqt_pos.ne', hDt_pos.ne']; rw [Real.sq_sqrt hDt_pos.le]))
    have hu1_d : HasDerivAt u₁ (-u₂ t) t := (((Real.hasDerivAt_cos t).const_mul c₀).fun_sub
      ((Real.hasDerivAt_sin t).const_mul s₀)).congr_deriv (by dsimp [u₂]; ring)
    have hu2_d : HasDerivAt u₂ (u₁ t) t := (((Real.hasDerivAt_sin t).const_mul c₀).fun_add
      ((Real.hasDerivAt_cos t).const_mul s₀)).congr_deriv (by dsimp [u₁]; ring)
    have hz_sq : (R t * u₁ t) ^ 2 + (R t * u₂ t) ^ 2 = R t ^ 2 := by
      calc (R t * u₁ t) ^ 2 + (R t * u₂ t) ^ 2 = R t ^ 2 * (u₁ t ^ 2 + u₂ t ^ 2) := by ring
        _ = R t ^ 2 := by rw [hu_sq t, mul_one]
    exact ((HasDerivAt.prodMk (hR_d.fun_mul hu1_d) (hR_d.fun_mul hu2_d)).congr_deriv
      (by ext <;> dsimp [F, z] <;> rw [hz_sq] <;> ring)).hasDerivWithinAt
  have hz_tendsto : Tendsto (fun t ↦ infDist (z t) Γ) atTop (nhds 0) := by
    have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * r ^ 2 * t)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (by nlinarith [sq_pos_of_pos hr]) tendsto_id)
    have hD1 : Tendsto D atTop (nhds 1) := by
      simpa [D] using tendsto_const_nhds.add (tendsto_const_nhds.mul hexp0)
    have hsq1 : Tendsto (fun t ↦ Real.sqrt (D t)) atTop (nhds 1) := by
      rw [← Real.sqrt_one]; exact (Real.continuous_sqrt.tendsto 1).comp hD1
    have hR_lim : Tendsto R atTop (nhds r) := by
      simpa [R] using tendsto_const_nhds.mul (hsq1.inv₀ one_ne_zero)
    have habs_lim : Tendsto (fun t ↦ |R t - r|) atTop (nhds 0) := by
      rw [← abs_zero]; exact (continuous_abs.tendsto 0).comp
        (by rw [← sub_self r]; exact hR_lim.sub_const r)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds habs_lim
      (Eventually.of_forall fun _ ↦ infDist_nonneg) (Eventually.of_forall fun t ↦ ?_)
    have hw_mem : (r * u₁ t, r * u₂ t) ∈ Γ := by
      change (r * u₁ t) ^ 2 + (r * u₂ t) ^ 2 = r ^ 2
      calc (r * u₁ t) ^ 2 + (r * u₂ t) ^ 2 = r ^ 2 * (u₁ t ^ 2 + u₂ t ^ 2) := by ring
        _ = r ^ 2 := by rw [hu_sq t, mul_one]
    refine (infDist_le_dist_of_mem hw_mem).trans ?_; rw [Prod.dist_eq]
    have hu1_abs : |u₁ t| ≤ 1 := abs_le.mpr ⟨by nlinarith [hu_sq t, sq_nonneg (u₂ t)],
      by nlinarith [hu_sq t, sq_nonneg (u₂ t)]⟩
    have hu2_abs : |u₂ t| ≤ 1 := abs_le.mpr ⟨by nlinarith [hu_sq t, sq_nonneg (u₁ t)],
      by nlinarith [hu_sq t, sq_nonneg (u₁ t)]⟩
    refine max_le ?_ ?_ <;> rw [Real.dist_eq, ← sub_mul, abs_mul]
    · exact (mul_le_mul_of_nonneg_left hu1_abs (abs_nonneg _)).trans_eq (mul_one _)
    · exact (mul_le_mul_of_nonneg_left hu2_abs (abs_nonneg _)).trans_eq (mul_one _)
  exact ⟨z, hz0, hz_deriv, hz_tendsto⟩

/-- **Joint satisfiability witness for `Dynamics.IsUnimodalKolmogorovRelaxation`**: the polynomial
Rosenzweig–MacArthur system $\varphi(u, v) = 4 - (u - 1)^2 - v$, $\psi(u, v) = u - \frac{1}{2}$,
$q(u) = 4 - (u - 1)^2$ on $\Omega = \mathbb{R}^2$ satisfies all hypotheses. -/
theorem exists_isUnimodalKolmogorovRelaxation_witness :
    let φ : ℝ × ℝ → ℝ := fun p ↦ 4 - (p.1 - 1) ^ 2 - p.2
    let ψ : ℝ × ℝ → ℝ := fun p ↦ p.1 - 1 / 2
    let q : ℝ → ℝ := fun u ↦ 4 - (u - 1) ^ 2
    ∃ u_land v₀ : ℝ,
      IsUnimodalKolmogorovRelaxation Set.univ φ ψ q 3 5 1 u_land v₀ (1 / 2) := by
  intro φ ψ q
  obtain ⟨v₀, ⟨hv₀_mem, hv₀_pair⟩, _⟩ := existsUnique_isEntryExitPair_of_linearVertical
    (φ := φ) (ψ := ψ) (v_c := 3) (δ := 1 / 2) (v₁ := 4) (fun v ↦ by dsimp [φ]; ring)
    (fun v ↦ by dsimp [ψ]; ring) (by norm_num) (by norm_num) (by norm_num)
  let u_land : ℝ := 1 + Real.sqrt (4 - v₀)
  have hv₀_pos : 0 < v₀ := hv₀_mem.1; have hv₀_lt3 : v₀ < 3 := hv₀_mem.2
  have hsqrt_gt1 : 1 < Real.sqrt (4 - v₀) :=
    Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hsqrt_lt2 : Real.sqrt (4 - v₀) < 2 := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact h4 ▸ Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hq_d : ∀ u : ℝ, HasDerivAt q (-2 * (u - 1)) u := fun u ↦
    ((hasDerivAt_const u (4 : ℝ)).fun_sub
      (by simpa using ((hasDerivAt_id u).sub_const 1).fun_pow 2)).congr_deriv (by ring)
  have hq_deriv_eq : deriv q = fun u ↦ -2 * (u - 1) := funext fun u ↦ (hq_d u).deriv
  refine ⟨u_land, v₀, by norm_num, by norm_num, by dsimp [u_land]; linarith,
    by dsimp [u_land]; linarith, hv₀_pos, by dsimp [q]; linarith, by dsimp [q]; norm_num,
    by dsimp [q]; norm_num, isOpen_univ, subset_univ _,
    ((contDiff_const.sub ((contDiff_fst.sub contDiff_const).pow 2)).sub contDiff_snd).contDiffOn,
    (contDiff_fst.sub contDiff_const).contDiffOn,
    (contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2)).contDiffOn,
    fun u _ ↦ by dsimp [φ, q]; ring, by dsimp [q]; norm_num, ?_,
    ⟨1, zero_lt_one, subset_univ _, fun u hu v hv ↦ by dsimp [φ]; nlinarith [hu.1, hv.1]⟩,
    fun u hu ↦ by rw [hq_deriv_eq]; linarith [hu.2], by rw [hq_deriv_eq]; ring, ?_,
    fun u hu ↦ by rw [hq_deriv_eq]; linarith [hu.1], fun v _ ↦ by dsimp [ψ]; norm_num,
    by simpa [q] using hv₀_pair,
    by dsimp [q, u_land]; rw [add_sub_cancel_left, Real.sq_sqrt (by linarith)]; ring,
    ?_, fun u hu ↦ by dsimp [ψ]; linarith [hu.1]⟩
  · intro p _
    have hd : HasDerivAt (fun v ↦ φ (p.1, v)) (-1) p.2 :=
      ((hasDerivAt_const p.2 (4 - (p.1 - 1) ^ 2)).fun_sub (hasDerivAt_id p.2)).congr_deriv (by ring)
    rw [hd.deriv]; norm_num
  · rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one, hq_deriv_eq]
    have hd2 : HasDerivAt (fun u : ℝ ↦ -2 * (u - 1)) (-2) 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul (-2)
    rw [hd2.deriv]; norm_num
  · rintro ⟨u, v⟩ _; refine ⟨fun ⟨hφ0, hψ0⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hu : u = 1 / 2 := by dsimp [ψ] at hψ0; linarith
      subst hu; exact Prod.ext rfl (by dsimp [φ, q] at hφ0 ⊢; linarith)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨by dsimp [φ, q]; ring, by dsimp [ψ]; ring⟩

end Dynamics
