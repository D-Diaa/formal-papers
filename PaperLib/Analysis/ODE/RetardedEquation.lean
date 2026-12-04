module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Probability.ParabolicSPDE.MildSolution
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.ODE.Gronwall

/-!
# Global Well-Posedness and Grönwall Stability for Retarded Functional Differential Equations

Global existence, uniqueness, and Grönwall continuous dependence for autonomous retarded
functional differential equations (RFDEs) $x'(t) = f(x_t)$ with finite delay $\tau \ge 0$.

## Main declarations

* History segments & norm: `ODE.historySegment`, `ODE.historySupNorm`,
  `ODE.norm_apply_le_historySupNorm`, `ODE.historySupNorm_le_of_forall_le`,
  `ODE.historySupNorm_add_le`, `ODE.historySupNorm_smul`, `ODE.historySupNorm_projIcc_eq_norm`,
  `ODE.continuousOn_historySupNorm_historySegment`.
* Retarded Lipschitz fields & solutions: `ODE.IsRetardedLipschitz`,
  `ODE.IsRetardedLipschitz.continuousOn_historySegment`,
  `ODE.IsRetardedLipschitz.continuousOn_historySegment_Ici`, `ODE.IsGlobalRetardedSol`,
  `ODE.IsGlobalRetardedSol.shift`, `ODE.isGlobalRetardedSol_iff_integral`.
* Well-posedness & Grönwall stability: `ODE.existsUnique_on_Icc_of_isRetardedLipschitz`,
  `ODE.exists_isGlobalRetardedSol_of_isRetardedLipschitz`,
  `ODE.historySupNorm_historySegment_sub_le_of_isGlobalRetardedSol`,
  `ODE.norm_sub_le_of_isGlobalRetardedSol`, `ODE.eqOn_of_isGlobalRetardedSol`.
* Damped delay integral & Leibniz rule: `ODE.dampedDelayIntegral`, `ODE.dampedDelayIntegral_def`,
  `ODE.dampedDelayIntegral_zero_delay`, `ODE.dampedDelayIntegral_zero_left`,
  `ODE.dampedDelayIntegral_nonneg`, `ODE.dampedDelayIntegral_shift_eq`,
  `ODE.hasDerivWithinAt_dampedDelayIntegral`.
* Witnesses: `ODE.isRetardedLipschitz_neg_eval_zero`, `ODE.isRetardedLipschitz_eval_neg_delay`,
  `ODE.exists_isGlobalRetardedSol_neg_eval_zero`, `ODE.not_isRetardedLipschitz_norm_smul`,
  `ODE.not_isRetardedLipschitz_sq`, `ODE.not_isGlobalRetardedSol_zero_of_ne_zero`,
  `ODE.not_isGlobalRetardedSol_zero_const_field`.
-/

@[expose] public section

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped NNReal Topology

namespace ODE

section HistorySegments

/-- History segment $x_t(\theta) = x(t + \theta)$ of $x \colon \mathbb{R} \to E$. -/
def historySegment {E : Type*} (x : ℝ → E) (t : ℝ) : ℝ → E := fun θ ↦ x (t + θ)

/-- Definitional unfolding of the history segment $x_t$. -/
lemma historySegment_def {E : Type*} (x : ℝ → E) (t : ℝ) :
    historySegment x t = fun θ ↦ x (t + θ) := rfl

/-- Pointwise evaluation of a history segment: $x_t(\theta) = x(t + \theta)$. -/
@[simp, grind =] lemma historySegment_apply {E : Type*} (x : ℝ → E) (t θ : ℝ) :
    historySegment x t θ = x (t + θ) := rfl

/-- History segment at $t = 0$ coincides with the original curve. -/
@[simp, grind =] lemma historySegment_zero {E : Type*} (x : ℝ → E) :
    historySegment x 0 = x := by ext θ; simp

/-- Semigroup shift identity for history segments: $x_{t + s} = (x_t)_s$. -/
lemma historySegment_add {E : Type*} (x : ℝ → E) (t s : ℝ) :
    historySegment x (t + s) = historySegment (historySegment x t) s := by ext θ; simp [add_assoc]

/-- Difference of two curves commutes with taking history segments. -/
lemma historySegment_sub {E : Type*} [Sub E] (x y : ℝ → E) (t : ℝ) :
    historySegment (x - y) t = historySegment x t - historySegment y t := rfl

/-- Continuity on $s$ transfers to continuity of $x_t$ on $u$ when $t + u \subseteq s$. -/
theorem continuousOn_historySegment_of_continuousOn {E : Type*} [TopologicalSpace E]
    {x : ℝ → E} {s u : Set ℝ} {t : ℝ} (hx : ContinuousOn x s)
    (hmap : MapsTo (fun θ ↦ t + θ) u s) : ContinuousOn (historySegment x t) u :=
  hx.comp (continuous_const.add continuous_id).continuousOn hmap

private lemma continuousOn_historySegment_Icc {E : Type*} [TopologicalSpace E]
    {x : ℝ → E} {τ T s : ℝ} (hx : ContinuousOn x (Icc (-τ) T)) (hs : s ∈ Icc 0 T) :
    ContinuousOn (historySegment x s) (Icc (-τ) 0) :=
  continuousOn_historySegment_of_continuousOn hx
    fun _ hθ ↦ ⟨by linarith [hs.1, hθ.1], by linarith [hs.2, hθ.2]⟩

private lemma continuousOn_historySegment_Ici {E : Type*} [TopologicalSpace E]
    {x : ℝ → E} {τ s : ℝ} (hx : ContinuousOn x (Ici (-τ))) (hs : 0 ≤ s) :
    ContinuousOn (historySegment x s) (Icc (-τ) 0) :=
  continuousOn_historySegment_of_continuousOn hx fun _ hθ ↦ by simp only [mem_Ici]; linarith [hθ.1]

private lemma Icc_mem_nhdsWithin_Ici_of_lt {a b t : ℝ} (hb : t < b) : Icc a b ∈ 𝓝[Ici a] t :=
  mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, mem_Iio.mpr hb, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1.le⟩⟩

end HistorySegments

section HistorySupNorm

variable {E : Type*} [NormedAddCommGroup E]

/-- Supremum norm $\|\varphi\|_\tau = \sup_{\theta \in [-\tau, 0]} \|\varphi(\theta)\|$. -/
noncomputable def historySupNorm (τ : ℝ) (φ : ℝ → E) : ℝ :=
  sSup ((fun θ ↦ ‖φ θ‖) '' Icc (-τ) 0)

/-- Definitional unfolding of the history supremum norm on $[-\tau, 0]$. -/
lemma historySupNorm_def (τ : ℝ) (φ : ℝ → E) :
    historySupNorm τ φ = sSup ((fun θ ↦ ‖φ θ‖) '' Icc (-τ) 0) := rfl

/-- Nonnegativity of the history supremum norm. -/
theorem historySupNorm_nonneg (τ : ℝ) (φ : ℝ → E) : 0 ≤ historySupNorm τ φ :=
  Real.sSup_nonneg <| forall_mem_image.2 fun _ _ ↦ norm_nonneg _

/-- For $\tau < 0$, $[-\tau, 0]$ is empty so the history supremum norm vanishes. -/
@[grind =] lemma historySupNorm_of_neg {τ : ℝ} (hτ : τ < 0) (φ : ℝ → E) :
    historySupNorm τ φ = 0 := by simp [historySupNorm, Icc_eq_empty (by linarith : ¬ (-τ ≤ 0))]

/-- The history supremum norm of the zero function vanishes. -/
@[simp, grind =] lemma historySupNorm_zero (τ : ℝ) : historySupNorm τ (0 : ℝ → E) = 0 := by
  rcases lt_or_ge τ 0 with hτ | hτ
  · exact historySupNorm_of_neg hτ 0
  · simp [historySupNorm, (nonempty_Icc.mpr (neg_nonpos.mpr hτ)).image_const]

/-- At delay $\tau = 0$, the history supremum norm equals $\|\varphi(0)\|$. -/
@[simp, grind =] lemma historySupNorm_zero_delay (φ : ℝ → E) :
    historySupNorm 0 φ = ‖φ 0‖ := by simp [historySupNorm]

/-- Negation invariance of the history supremum norm. -/
@[simp, grind =] lemma historySupNorm_neg (τ : ℝ) (φ : ℝ → E) :
    historySupNorm τ (-φ) = historySupNorm τ φ := by simp [historySupNorm]

/-- Symmetry of the history supremum norm on differences. -/
lemma historySupNorm_sub_comm (τ : ℝ) (φ ψ : ℝ → E) :
    historySupNorm τ (φ - ψ) = historySupNorm τ (ψ - φ) := by simp [historySupNorm, norm_sub_rev]

/-- Congruence of the history supremum norm for functions agreeing on $[-\tau, 0]$. -/
lemma historySupNorm_congr {τ : ℝ} {φ ψ : ℝ → E} (h : EqOn φ ψ (Icc (-τ) 0)) :
    historySupNorm τ φ = historySupNorm τ ψ :=
  congrArg sSup (image_congr fun θ hθ ↦ by rw [h hθ])

/-- Pointwise norm domination guarded by continuity on $[-\tau, 0]$. -/
theorem norm_apply_le_historySupNorm {τ : ℝ} {φ : ℝ → E}
    (hφ : ContinuousOn φ (Icc (-τ) 0)) {θ : ℝ} (hθ : θ ∈ Icc (-τ) 0) :
    ‖φ θ‖ ≤ historySupNorm τ φ :=
  le_csSup (isCompact_Icc.bddAbove_image (continuous_norm.comp_continuousOn hφ)) ⟨θ, hθ, rfl⟩

/-- Upper bound criterion for the history supremum norm guarded by $\tau \ge 0$. -/
theorem historySupNorm_le_of_forall_le {τ C : ℝ} {φ : ℝ → E} (hτ : 0 ≤ τ)
    (h : ∀ θ ∈ Icc (-τ) 0, ‖φ θ‖ ≤ C) : historySupNorm τ φ ≤ C :=
  csSup_le ((nonempty_Icc.mpr (neg_nonpos.mpr hτ)).image _) (forall_mem_image.2 h)

/-- Triangle inequality for the history supremum norm on continuous functions on $[-\tau, 0]$. -/
theorem historySupNorm_add_le {τ : ℝ} {φ ψ : ℝ → E}
    (hφ : ContinuousOn φ (Icc (-τ) 0)) (hψ : ContinuousOn ψ (Icc (-τ) 0)) :
    historySupNorm τ (φ + ψ) ≤ historySupNorm τ φ + historySupNorm τ ψ := by
  rcases lt_or_ge τ 0 with hτ | hτ
  · simp [historySupNorm_of_neg hτ]
  · exact historySupNorm_le_of_forall_le hτ fun θ hθ ↦ (norm_add_le (φ θ) (ψ θ)).trans
      (add_le_add (norm_apply_le_historySupNorm hφ hθ) (norm_apply_le_historySupNorm hψ hθ))

/-- Difference triangle inequality for the history supremum norm on $[-\tau, 0]$. -/
theorem historySupNorm_sub_le {τ : ℝ} {φ ψ : ℝ → E}
    (hφ : ContinuousOn φ (Icc (-τ) 0)) (hψ : ContinuousOn ψ (Icc (-τ) 0)) :
    historySupNorm τ (φ - ψ) ≤ historySupNorm τ φ + historySupNorm τ ψ := by
  rw [sub_eq_add_neg, ← historySupNorm_neg τ ψ]; exact historySupNorm_add_le hφ hψ.neg

/-- Reverse triangle inequality for the history supremum norm on $[-\tau, 0]$. -/
theorem abs_historySupNorm_sub_le {τ : ℝ} {φ ψ : ℝ → E}
    (hφ : ContinuousOn φ (Icc (-τ) 0)) (hψ : ContinuousOn ψ (Icc (-τ) 0)) :
    |historySupNorm τ φ - historySupNorm τ ψ| ≤ historySupNorm τ (φ - ψ) := by
  have h1 : historySupNorm τ φ ≤ historySupNorm τ ψ + historySupNorm τ (φ - ψ) := by
    simpa only [add_sub_cancel] using historySupNorm_add_le hψ (hφ.sub hψ)
  have h2 : historySupNorm τ ψ ≤ historySupNorm τ φ + historySupNorm τ (φ - ψ) := by
    rw [historySupNorm_sub_comm]
    simpa only [add_sub_cancel] using historySupNorm_add_le hφ (hψ.sub hφ)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Scalar homogeneity $\|c \cdot \varphi\|_\tau = |c|\,\|\varphi\|_\tau$. -/
theorem historySupNorm_smul [NormedSpace ℝ E] (τ c : ℝ) (φ : ℝ → E) :
    historySupNorm τ (c • φ) = |c| * historySupNorm τ φ := by
  rcases eq_or_ne c 0 with rfl | hc; · simp
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  let S : Set ℝ := (fun θ ↦ ‖φ θ‖) '' Icc (-τ) 0
  rw [historySupNorm, historySupNorm, show (fun θ ↦ ‖(c • φ) θ‖) '' Icc (-τ) 0 = (|c| * ·) '' S
    by ext r; simp only [S, mem_image, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
       exact ⟨fun ⟨θ, hθ, hr⟩ ↦ ⟨_, ⟨θ, hθ, rfl⟩, hr⟩, fun ⟨_, ⟨θ, hθ, rfl⟩, hr⟩ ↦ ⟨θ, hθ, hr⟩⟩]
  change sSup ((|c| * ·) '' S) = |c| * sSup S
  rcases S.eq_empty_or_nonempty with hS | hS; · simp [hS]
  by_cases hbdd : BddAbove S
  · have hbdd' : BddAbove ((|c| * ·) '' S) := ⟨|c| * hbdd.some, forall_mem_image.2 fun x hx ↦
      mul_le_mul_of_nonneg_left (hbdd.some_mem hx) hc_pos.le⟩
    refine le_antisymm (csSup_le (hS.image _) (forall_mem_image.2 fun x hx ↦
      mul_le_mul_of_nonneg_left (le_csSup hbdd hx) hc_pos.le)) ?_
    rw [← le_div_iff₀' hc_pos]
    exact csSup_le hS fun x hx ↦ (le_div_iff₀' hc_pos).mpr (le_csSup hbdd' ⟨x, hx, rfl⟩)
  · have hbdd' : ¬ BddAbove ((|c| * ·) '' S) := fun ⟨M, hM⟩ ↦
      hbdd ⟨M / |c|, fun x hx ↦ (le_div_iff₀' hc_pos).mpr (hM ⟨x, hx, rfl⟩)⟩
    rw [Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove hbdd', mul_zero]

/-- Isometric bridge to $C([-\tau, 0], E)$ via projection onto $[-\tau, 0]$ for $\tau \ge 0$. -/
theorem historySupNorm_projIcc_eq_norm {τ : ℝ} (hτ : 0 ≤ τ) (ϕ : C(Icc (-τ) 0, E)) :
    historySupNorm τ (fun θ ↦ ϕ (projIcc (-τ) 0 (neg_nonpos.mpr hτ) θ)) = ‖ϕ‖ := by
  refine le_antisymm (historySupNorm_le_of_forall_le hτ fun θ hθ ↦ by
      rw [projIcc_of_mem (neg_nonpos.mpr hτ) hθ]; exact ϕ.norm_coe_le_norm ⟨θ, hθ⟩) ?_
  refine (ContinuousMap.norm_le ϕ (historySupNorm_nonneg _ _)).mpr fun θ ↦ ?_
  have hcont : Continuous (fun s ↦ ϕ (projIcc (-τ) 0 (neg_nonpos.mpr hτ) s)) :=
    ϕ.continuous.comp continuous_projIcc
  simpa only [projIcc_of_mem (neg_nonpos.mpr hτ) θ.2] using
    norm_apply_le_historySupNorm hcont.continuousOn θ.2

private lemma exists_delta_historySupNorm_sub_le {τ T ε : ℝ} {x : ℝ → E}
    (hτ : 0 ≤ τ) (hx : ContinuousOn x (Icc (-τ) T)) (hε : 0 < ε) :
    ∃ δ > 0, ∀ s₁ ∈ Icc 0 T, ∀ s₂ ∈ Icc 0 T, dist s₁ s₂ < δ →
      historySupNorm τ (historySegment x s₁ - historySegment x s₂) ≤ ε := by
  obtain ⟨δ, hδ, huc⟩ :=
    Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hx) ε hε
  refine ⟨δ, hδ, fun s₁ hs₁ s₂ hs₂ hdist ↦ historySupNorm_le_of_forall_le hτ fun θ hθ ↦ ?_⟩
  change ‖x (s₁ + θ) - x (s₂ + θ)‖ ≤ ε; rw [← dist_eq_norm]
  exact (huc (s₁ + θ) ⟨by linarith [hs₁.1, hθ.1], by linarith [hs₁.2, hθ.2]⟩
    (s₂ + θ) ⟨by linarith [hs₂.1, hθ.1], by linarith [hs₂.2, hθ.2]⟩
    (by simpa only [Real.dist_eq, add_sub_add_right_eq_sub] using hdist)).le

/-- Continuity of $t \mapsto \|x_t\|_\tau$ on $[0, T]$ when $x$ is continuous on $[-\tau, T]$. -/
theorem continuousOn_historySupNorm_historySegment {τ T : ℝ} (hτ : 0 ≤ τ) {x : ℝ → E}
    (hx : ContinuousOn x (Icc (-τ) T)) :
    ContinuousOn (fun t ↦ historySupNorm τ (historySegment x t)) (Icc 0 T) := by
  rw [Metric.continuousOn_iff]; intro t ht ε hε
  obtain ⟨δ, hδ, hsub⟩ := exists_delta_historySupNorm_sub_le hτ hx (half_pos hε)
  refine ⟨δ, hδ, fun t' ht' hdist ↦ ?_⟩
  rw [Real.dist_eq]
  exact ((abs_historySupNorm_sub_le (continuousOn_historySegment_Icc hx ht')
    (continuousOn_historySegment_Icc hx ht)).trans (hsub t' ht' t ht hdist)).trans_lt
      (half_lt_self hε)

end HistorySupNorm

section RetardedLipschitz

variable {E : Type*} [NormedAddCommGroup E]

/-- A vector field $f \colon (\mathbb{R} \to E) \to E$ is **history-Lipschitz** with delay $\tau$
and constant $L \ge 0$ if $\|f(\varphi_1) - f(\varphi_2)\| \le L\,\|\varphi_1 - \varphi_2\|_\tau$
for all $\varphi_1, \varphi_2$ continuous on $[-\tau, 0]$. -/
def IsRetardedLipschitz (f : (ℝ → E) → E) (τ L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ φ₁ φ₂ : ℝ → E, ContinuousOn φ₁ (Icc (-τ) 0) → ContinuousOn φ₂ (Icc (-τ) 0) →
    ‖f φ₁ - f φ₂‖ ≤ L * historySupNorm τ (φ₁ - φ₂)

/-- Definitional unfolding of the history-Lipschitz predicate. -/
lemma isRetardedLipschitz_def (f : (ℝ → E) → E) (τ L : ℝ) :
    IsRetardedLipschitz f τ L = (0 ≤ L ∧ ∀ φ₁ φ₂ : ℝ → E,
      ContinuousOn φ₁ (Icc (-τ) 0) → ContinuousOn φ₂ (Icc (-τ) 0) →
      ‖f φ₁ - f φ₂‖ ≤ L * historySupNorm τ (φ₁ - φ₂)) := rfl

/-- Equivalent characterization of the history-Lipschitz predicate. -/
@[grind =] lemma isRetardedLipschitz_iff (f : (ℝ → E) → E) (τ L : ℝ) :
    IsRetardedLipschitz f τ L ↔ 0 ≤ L ∧ ∀ φ₁ φ₂ : ℝ → E,
      ContinuousOn φ₁ (Icc (-τ) 0) → ContinuousOn φ₂ (Icc (-τ) 0) →
      ‖f φ₁ - f φ₂‖ ≤ L * historySupNorm τ (φ₁ - φ₂) := Iff.rfl

/-- A history-Lipschitz constant is nonnegative. -/
lemma IsRetardedLipschitz.nonneg {f : (ℝ → E) → E} {τ L : ℝ}
    (hf : IsRetardedLipschitz f τ L) : 0 ≤ L := hf.1

/-- Lipschitz difference estimate on histories continuous on $[-\tau, 0]$. -/
theorem IsRetardedLipschitz.norm_sub_le {f : (ℝ → E) → E} {τ L : ℝ}
    (hf : IsRetardedLipschitz f τ L) {φ₁ φ₂ : ℝ → E}
    (hφ₁ : ContinuousOn φ₁ (Icc (-τ) 0)) (hφ₂ : ContinuousOn φ₂ (Icc (-τ) 0)) :
    ‖f φ₁ - f φ₂‖ ≤ L * historySupNorm τ (φ₁ - φ₂) := hf.2 φ₁ φ₂ hφ₁ hφ₂

/-- Monotonicity with respect to larger Lipschitz constants $L' \ge L$. -/
theorem IsRetardedLipschitz.mono {f : (ℝ → E) → E} {τ L L' : ℝ}
    (hf : IsRetardedLipschitz f τ L) (hL : L ≤ L') : IsRetardedLipschitz f τ L' :=
  ⟨hf.nonneg.trans hL, fun _ _ h₁ h₂ ↦ (hf.norm_sub_le h₁ h₂).trans
    (mul_le_mul_of_nonneg_right hL (historySupNorm_nonneg _ _))⟩

/-- Congruence on continuous histories agreeing on $[-\tau, 0]$. -/
theorem IsRetardedLipschitz.congr {f : (ℝ → E) → E} {τ L : ℝ}
    (hf : IsRetardedLipschitz f τ L) {φ₁ φ₂ : ℝ → E} (hφ₁ : ContinuousOn φ₁ (Icc (-τ) 0))
    (hφ₂ : ContinuousOn φ₂ (Icc (-τ) 0)) (heq : EqOn φ₁ φ₂ (Icc (-τ) 0)) : f φ₁ = f φ₂ := by
  have hsub := hf.norm_sub_le hφ₁ hφ₂
  rw [historySupNorm_congr (ψ := (0 : ℝ → E)) fun θ hθ ↦ by simp [heq hθ],
    historySupNorm_zero, mul_zero] at hsub
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hsub)

/-- Continuity of $s \mapsto f(x_s)$ on $[0, T]$ when $\tau \ge 0$, $f$ is history-Lipschitz,
and $x$ is continuous on $[-\tau, T]$. -/
theorem IsRetardedLipschitz.continuousOn_historySegment {f : (ℝ → E) → E} {τ L T : ℝ}
    (hτ : 0 ≤ τ) (hf : IsRetardedLipschitz f τ L) {x : ℝ → E}
    (hx : ContinuousOn x (Icc (-τ) T)) :
    ContinuousOn (fun s ↦ f (historySegment x s)) (Icc 0 T) := by
  rw [Metric.continuousOn_iff]; intro s hs ε hε
  have hL1 : 0 < L + 1 := by linarith [hf.nonneg]
  obtain ⟨δ, hδ, hsub⟩ := exists_delta_historySupNorm_sub_le hτ hx (div_pos hε hL1)
  refine ⟨δ, hδ, fun s' hs' hdist ↦ ?_⟩
  rw [dist_eq_norm]
  calc ‖f (historySegment x s') - f (historySegment x s)‖
    _ ≤ L * historySupNorm τ (historySegment x s' - historySegment x s) := hf.norm_sub_le
        (continuousOn_historySegment_Icc hx hs') (continuousOn_historySegment_Icc hx hs)
    _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left (hsub s' hs' s hs hdist) hf.nonneg
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_right (by linarith) (div_pos hε hL1)
    _ = ε := mul_div_cancel₀ ε hL1.ne'

/-- Continuity of $s \mapsto f(x_s)$ on $[0, \infty)$ when $\tau \ge 0$, $f$ is history-Lipschitz,
and $x$ is continuous on $[-\tau, \infty)$. -/
theorem IsRetardedLipschitz.continuousOn_historySegment_Ici {f : (ℝ → E) → E} {τ L : ℝ}
    (hτ : 0 ≤ τ) (hf : IsRetardedLipschitz f τ L) {x : ℝ → E}
    (hx : ContinuousOn x (Ici (-τ))) :
    ContinuousOn (fun s ↦ f (historySegment x s)) (Ici 0) := fun s hs ↦
  ((hf.continuousOn_historySegment hτ (hx.mono (Icc_subset_Ici_self : Icc (-τ) (s + 1) ⊆ _))) s
    ⟨hs, by linarith⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsWithin_Ici_of_lt (by linarith))

end RetardedLipschitz

section GlobalRetardedSol

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve $x \colon \mathbb{R} \to E$ is a **global solution** of $x'(t) = f(x_t)$ from initial
history $\varphi$ with delay $\tau$ if $x = \varphi$ on $[-\tau, 0]$, $x$ is continuous on
$[-\tau, \infty)$, and $x$ has derivative $f(x_t)$ within $[0, \infty)$ for all $t \ge 0$. -/
def IsGlobalRetardedSol (τ : ℝ) (f : (ℝ → E) → E) (φ x : ℝ → E) : Prop :=
  EqOn x φ (Icc (-τ) 0) ∧ ContinuousOn x (Ici (-τ)) ∧
    ∀ t ∈ Ici 0, HasDerivWithinAt x (f (historySegment x t)) (Ici 0) t

/-- Definitional unfolding of the global retarded solution predicate. -/
lemma isGlobalRetardedSol_def (τ : ℝ) (f : (ℝ → E) → E) (φ x : ℝ → E) :
    IsGlobalRetardedSol τ f φ x = (EqOn x φ (Icc (-τ) 0) ∧ ContinuousOn x (Ici (-τ)) ∧
      ∀ t ∈ Ici 0, HasDerivWithinAt x (f (historySegment x t)) (Ici 0) t) := rfl

/-- Equivalent characterization of global retarded solutions. -/
@[grind =] lemma isGlobalRetardedSol_iff (τ : ℝ) (f : (ℝ → E) → E) (φ x : ℝ → E) :
    IsGlobalRetardedSol τ f φ x ↔ EqOn x φ (Icc (-τ) 0) ∧ ContinuousOn x (Ici (-τ)) ∧
      ∀ t ∈ Ici 0, HasDerivWithinAt x (f (historySegment x t)) (Ici 0) t := Iff.rfl

/-- Initial-history agreement of a global retarded solution on $[-\tau, 0]$. -/
lemma IsGlobalRetardedSol.eqOn {τ : ℝ} {f : (ℝ → E) → E} {φ x : ℝ → E}
    (hx : IsGlobalRetardedSol τ f φ x) : EqOn x φ (Icc (-τ) 0) := hx.1

/-- Forward continuity of a global retarded solution on $[-\tau, \infty)$. -/
lemma IsGlobalRetardedSol.continuousOn {τ : ℝ} {f : (ℝ → E) → E} {φ x : ℝ → E}
    (hx : IsGlobalRetardedSol τ f φ x) : ContinuousOn x (Ici (-τ)) := hx.2.1

/-- Forward derivative within $[0, \infty)$ of a global retarded solution. -/
lemma IsGlobalRetardedSol.hasDerivWithinAt {τ : ℝ} {f : (ℝ → E) → E} {φ x : ℝ → E}
    (hx : IsGlobalRetardedSol τ f φ x) :
    ∀ t ∈ Ici 0, HasDerivWithinAt x (f (historySegment x t)) (Ici 0) t := hx.2.2

/-- Initial value at $t = 0$ when $\tau \ge 0$: $x(0) = \varphi(0)$. -/
lemma IsGlobalRetardedSol.apply_zero {τ : ℝ} {f : (ℝ → E) → E} {φ x : ℝ → E}
    (hτ : 0 ≤ τ) (hx : IsGlobalRetardedSol τ f φ x) : x 0 = φ 0 :=
  hx.eqOn ⟨neg_nonpos.mpr hτ, le_rfl⟩

/-- Two-sided derivative at any strictly positive time $t > 0$. -/
theorem IsGlobalRetardedSol.hasDerivAt {τ : ℝ} {f : (ℝ → E) → E} {φ x : ℝ → E}
    (hx : IsGlobalRetardedSol τ f φ x) {t : ℝ} (ht : 0 < t) :
    HasDerivAt x (f (historySegment x t)) t :=
  (hx.hasDerivWithinAt t ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Replacing the initial history by one agreeing on $[-\tau, 0]$ preserves being a solution. -/
theorem IsGlobalRetardedSol.of_eqOn_init {τ : ℝ} {f : (ℝ → E) → E} {φ₁ φ₂ x : ℝ → E}
    (hx : IsGlobalRetardedSol τ f φ₁ x) (hφ : EqOn φ₁ φ₂ (Icc (-τ) 0)) :
    IsGlobalRetardedSol τ f φ₂ x := ⟨hx.eqOn.trans hφ, hx.continuousOn, hx.hasDerivWithinAt⟩

/-- Time-shift invariance: for $s \ge 0$, $x_s$ is a global solution starting from $x_s$. -/
theorem IsGlobalRetardedSol.shift {τ s : ℝ} {f : (ℝ → E) → E} {φ x : ℝ → E}
    (hs : 0 ≤ s) (hx : IsGlobalRetardedSol τ f φ x) :
    IsGlobalRetardedSol τ f (historySegment x s) (historySegment x s) := by
  refine ⟨eqOn_refl _ _, continuousOn_historySegment_of_continuousOn hx.continuousOn fun θ hθ ↦
    by simp only [mem_Ici] at hθ ⊢; linarith, fun t ht ↦ ?_⟩
  simpa only [Function.comp_def, one_smul, historySegment_add, historySegment_def, add_assoc] using
    (hx.hasDerivWithinAt (s + t) (add_nonneg hs ht)).scomp t
      ((hasDerivWithinAt_id t (Ici 0)).const_add s)
      fun u hu ↦ by simp only [mem_Ici] at hu ⊢; linarith

private lemma hasDerivWithinAt_integral_of_continuousOn_Icc [CompleteSpace E] {g : ℝ → E}
    {a b : ℝ} (hg : ContinuousOn g (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun u ↦ ∫ s in a..u, g s) (g t) (Icc a b) t := by
  have hint : IntervalIntegrable g volume a t :=
    (hg.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
  have : Fact (t ∈ Icc a b) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right hint
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hg t ht)

/-- **Volterra integral equivalence**: on a real Banach space, for $\tau \ge 0$, $f$
history-Lipschitz, and $x$ continuous on $[-\tau, \infty)$, $x$ is a global solution from $\varphi$
iff $x = \varphi$ on $[-\tau, 0]$ and $x(t) = \varphi(0) + \int_0^t f(x_s)\,\mathrm{d}s$ for all
$t \ge 0$. -/
theorem isGlobalRetardedSol_iff_integral [CompleteSpace E] {τ L : ℝ} {f : (ℝ → E) → E}
    {φ x : ℝ → E} (hτ : 0 ≤ τ) (hf : IsRetardedLipschitz f τ L)
    (hx : ContinuousOn x (Ici (-τ))) :
    IsGlobalRetardedSol τ f φ x ↔
      EqOn x φ (Icc (-τ) 0) ∧ ∀ t ≥ 0, x t = φ 0 + ∫ s in 0..t, f (historySegment x s) := by
  have hg := hf.continuousOn_historySegment_Ici hτ hx
  refine ⟨fun hsol ↦ ⟨hsol.eqOn, fun t ht ↦ ?_⟩, fun ⟨heq, hint⟩ ↦ ⟨heq, hx, fun t ht ↦ ?_⟩⟩
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (hx.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (neg_nonpos.mpr hτ))))
      (fun s hs ↦ hsol.hasDerivAt hs.1)
      (hg.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable
    rw [hftc, hsol.apply_zero hτ]; abel
  · have hd := (hasDerivWithinAt_integral_of_continuousOn_Icc
      (hg.mono (Icc_subset_Ici_self : Icc 0 (t + 1) ⊆ _)) ⟨ht, by linarith⟩).const_add (φ 0)
    exact (hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsWithin_Ici_of_lt (by linarith))).congr
      (fun u hu ↦ hint u hu) (hint t ht)

end GlobalRetardedSol

section WellPosedness

private noncomputable def glueCurve {E : Type*} [TopologicalSpace E] {T : ℝ} (hT : 0 ≤ T)
    (φ : ℝ → E) (u : C(Icc (0 : ℝ) T, E)) (t : ℝ) : E :=
  if t ≤ 0 then φ t else u (projIcc 0 T hT t)

private lemma continuousOn_glueCurve {E : Type*} [TopologicalSpace E] {τ T : ℝ} (hτ : 0 ≤ τ)
    (hT : 0 ≤ T) {φ : ℝ → E} (hφ : ContinuousOn φ (Icc (-τ) 0)) {u : C(Icc (0 : ℝ) T, E)}
    (hu : u ⟨0, le_rfl, hT⟩ = φ 0) : ContinuousOn (glueCurve hT φ u) (Icc (-τ) T) := by
  have hc : ContinuousOn (fun t ↦ u (projIcc 0 T hT t)) (Icc 0 T) :=
    (u.continuous.comp continuous_projIcc).continuousOn
  have h2 : ContinuousOn (glueCurve hT φ u) (Icc 0 T) := hc.congr fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | ht0 <;> simp [glueCurve, *]
  rw [← Icc_union_Icc_eq_Icc (neg_nonpos.mpr hτ) hT]
  exact (hφ.congr fun t ht ↦ by simp [glueCurve, ht.2]).union_of_isClosed h2
    isClosed_Icc isClosed_Icc

private lemma glueCurve_eqOn_Icc {E : Type*} [TopologicalSpace E] {T : ℝ} (hT : 0 ≤ T)
    (φ : ℝ → E) {u : C(Icc (0 : ℝ) T, E)} (hu : u ⟨0, le_rfl, hT⟩ = φ 0) {t : ℝ}
    (ht : t ∈ Icc 0 T) : glueCurve hT φ u t = u ⟨t, ht⟩ := by
  rcases ht.1.eq_or_lt with rfl | ht0 <;> simp [glueCurve, projIcc_of_mem hT ht, *]

private lemma integral_exp_mul_le_exp_div {β t : ℝ} (hβ : 0 < β) :
    ∫ s in (0 : ℝ)..t, Real.exp (β * s) ≤ Real.exp (β * t) / β := by
  rw [intervalIntegral.integral_comp_mul_left Real.exp hβ.ne', mul_zero, integral_exp,
    Real.exp_zero, smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (inv_nonneg.mpr hβ.le)).trans_eq
    (by ring)

section BieleckiStep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma integral_historySegment_congr {τ L T t : ℝ} {f : (ℝ → E) → E}
    (hf : IsRetardedLipschitz f τ L) {x y : ℝ → E}
    (hx : ContinuousOn x (Icc (-τ) T)) (hy : ContinuousOn y (Icc (-τ) T))
    (heq : EqOn x y (Icc (-τ) T)) (ht : t ∈ Icc 0 T) :
    ∫ s in (0 : ℝ)..t, f (historySegment x s) = ∫ s in (0 : ℝ)..t, f (historySegment y s) :=
  intervalIntegral.integral_congr fun s hs ↦ by
    rw [uIcc_of_le ht.1] at hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    exact hf.congr (continuousOn_historySegment_Icc hx hsT)
      (continuousOn_historySegment_Icc hy hsT)
      fun θ hθ ↦ heq ⟨by linarith [hsT.1, hθ.1], by linarith [hsT.2, hθ.2]⟩

private noncomputable def retardedPicard {τ L T : ℝ} (hτ : 0 ≤ τ) (hT : 0 ≤ T)
    {f : (ℝ → E) → E} (hf : IsRetardedLipschitz f τ L) {φ : ℝ → E}
    (hφ : ContinuousOn φ (Icc (-τ) 0))
    (u : {w : C(Icc (0 : ℝ) T, E) // w ⟨0, le_rfl, hT⟩ = φ 0}) :
    {w : C(Icc (0 : ℝ) T, E) // w ⟨0, le_rfl, hT⟩ = φ 0} :=
  ⟨⟨fun t ↦ φ 0 + ∫ s in 0..(t : ℝ), f (historySegment (glueCurve hT φ u.1) s), by
      have hcg := hf.continuousOn_historySegment hτ (continuousOn_glueCurve hτ hT hφ u.2)
      have hprim := intervalIntegral.continuousOn_primitive_interval
        (by rw [uIcc_of_le hT]; exact hcg.integrableOn_Icc (μ := volume))
      rw [uIcc_of_le hT] at hprim
      exact continuous_const.add (hprim.comp_continuous continuous_subtype_val fun t ↦ t.2)⟩,
    by simp⟩

private lemma retardedPicard_bieleckiNorm_sub_le {τ L T β : ℝ} (hτ : 0 ≤ τ) (hT : 0 ≤ T)
    (hβ : 0 < β) {f : (ℝ → E) → E} (hf : IsRetardedLipschitz f τ L) {φ : ℝ → E}
    (hφ : ContinuousOn φ (Icc (-τ) 0))
    (u₁ u₂ : {w : C(Icc (0 : ℝ) T, E) // w ⟨0, le_rfl, hT⟩ = φ 0}) :
    bieleckiNorm β T ((retardedPicard hτ hT hf hφ u₁).1 - (retardedPicard hτ hT hf hφ u₂).1) ≤
      (L / β) * bieleckiNorm β T (u₁.1 - u₂.1) := by
  rw [bieleckiNorm_le_iff (mul_nonneg (div_nonneg hf.nonneg hβ.le) (bieleckiNorm_nonneg _ _ _))]
  intro t
  let g (u : {w : C(Icc (0 : ℝ) T, E) // w ⟨0, le_rfl, hT⟩ = φ 0}) (s : ℝ) :=
    f (historySegment (glueCurve hT φ u.1) s)
  have hi (u : {w : C(Icc (0 : ℝ) T, E) // w ⟨0, le_rfl, hT⟩ = φ 0}) :
      IntervalIntegrable (g u) volume 0 (t : ℝ) :=
    ((hf.continuousOn_historySegment hτ (continuousOn_glueCurve hτ hT hφ u.2)).mono
      (by rw [uIcc_of_le t.2.1]; exact Icc_subset_Icc_right t.2.2)).intervalIntegrable
  have hpt : ∀ s ∈ Icc (0 : ℝ) (t : ℝ),
      ‖g u₁ s - g u₂ s‖ ≤ (L * bieleckiNorm β T (u₁.1 - u₂.1)) * Real.exp (β * s) :=
    fun s hs ↦ by
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans t.2.2⟩
      have hsup : historySupNorm τ (historySegment (glueCurve hT φ u₁.1) s -
            historySegment (glueCurve hT φ u₂.1) s) ≤
          Real.exp (β * s) * bieleckiNorm β T (u₁.1 - u₂.1) :=
        historySupNorm_le_of_forall_le hτ fun θ hθ ↦ by
          change ‖glueCurve hT φ u₁.1 (s + θ) - glueCurve hT φ u₂.1 (s + θ)‖ ≤ _
          by_cases hst : s + θ ≤ 0
          · simp only [glueCurve, hst, ↓reduceIte, sub_self, norm_zero]
            exact mul_nonneg (Real.exp_nonneg _) (bieleckiNorm_nonneg _ _ _)
          · have hmem : s + θ ∈ Icc 0 T := ⟨by linarith, by linarith [hsT.2, hθ.2]⟩
            rw [glueCurve_eqOn_Icc hT φ u₁.2 hmem, glueCurve_eqOn_Icc hT φ u₂.2 hmem]
            exact (norm_apply_le_exp_mul_bieleckiNorm β T (u₁.1 - u₂.1) ⟨s + θ, hmem⟩).trans
              (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hθ.2]))
                (bieleckiNorm_nonneg _ _ _))
      exact ((hf.norm_sub_le
        (continuousOn_historySegment_Icc (continuousOn_glueCurve hτ hT hφ u₁.2) hsT)
        (continuousOn_historySegment_Icc (continuousOn_glueCurve hτ hT hφ u₂.2) hsT)).trans
        (mul_le_mul_of_nonneg_left hsup hf.nonneg)).trans_eq (by ring)
  have hint_le : ‖(retardedPicard hτ hT hf hφ u₁).1 t -
        (retardedPicard hτ hT hf hφ u₂).1 t‖ ≤
      (L * bieleckiNorm β T (u₁.1 - u₂.1)) * (Real.exp (β * (t : ℝ)) / β) := by
    change ‖(φ 0 + ∫ s in (0 : ℝ)..(t : ℝ), g u₁ s) -
      (φ 0 + ∫ s in (0 : ℝ)..(t : ℝ), g u₂ s)‖ ≤ _
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hi u₁) (hi u₂)]
    refine (intervalIntegral.norm_integral_le_integral_norm t.2.1).trans <|
      (intervalIntegral.integral_mono_on t.2.1 ((hi u₁).sub (hi u₂)).norm
        (Continuous.intervalIntegrable (by fun_prop) 0 (t : ℝ)) hpt).trans ?_
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_exp_mul_le_exp_div hβ)
      (mul_nonneg hf.nonneg (bieleckiNorm_nonneg _ _ _))
  have hexp : Real.exp (-β * (t : ℝ)) * Real.exp (β * (t : ℝ)) = 1 := by
    rw [← Real.exp_add, show -β * (t : ℝ) + β * (t : ℝ) = 0 by ring, Real.exp_zero]
  exact (mul_le_mul_of_nonneg_left hint_le (Real.exp_nonneg (-β * (t : ℝ)))).trans_eq
    (by linear_combination (L / β) * bieleckiNorm β T (u₁.1 - u₂.1) * hexp)

end BieleckiStep

section Existence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Finite-horizon existence and uniqueness on $[0, T]$** via the Bielecki weighted norm on
$C([0, T], E)$ with $\beta = 2 L + 1$ and contraction factor $L / (2 L + 1) < 1 / 2$. -/
theorem existsUnique_on_Icc_of_isRetardedLipschitz {τ L T : ℝ} {f : (ℝ → E) → E} {φ : ℝ → E}
    (hτ : 0 ≤ τ) (hT : 0 ≤ T) (hf : IsRetardedLipschitz f τ L)
    (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    ∃ x : ℝ → E, EqOn x φ (Icc (-τ) 0) ∧ ContinuousOn x (Icc (-τ) T) ∧
      (∀ t ∈ Icc 0 T, x t = φ 0 + ∫ s in 0..t, f (historySegment x s)) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt x (f (historySegment x t)) (Icc 0 T) t) ∧
      ∀ y : ℝ → E, EqOn y φ (Icc (-τ) 0) → ContinuousOn y (Icc (-τ) T) →
        (∀ t ∈ Icc 0 T, y t = φ 0 + ∫ s in 0..t, f (historySegment y s)) →
        EqOn y x (Icc (-τ) T) := by
  let t₀ : Icc (0 : ℝ) T := ⟨0, le_rfl, hT⟩
  let S : Set C(Icc (0 : ℝ) T, E) := {w | w t₀ = φ 0}
  have hS_comp : CompleteSpace S :=
    (isClosed_eq (continuous_eval_const t₀) continuous_const).completeSpace_coe
  have hS_ne : Nonempty S := ⟨⟨ContinuousMap.const _ (φ 0), rfl⟩⟩
  let β : ℝ := 2 * L + 1
  have hβ : 0 < β := by linarith [hf.nonneg]
  let wrap (u : S) : S := ⟨bieleckiRescale E β T u.1,
    by have hu : u.1 t₀ = φ 0 := u.2; change bieleckiRescale E β T u.1 t₀ = φ 0; simpa [t₀]⟩
  let unwrap (w : S) : S := ⟨(bieleckiRescale E β T).symm w.1,
    by have hw : w.1 t₀ = φ 0 := w.2; change _ = φ 0; simpa [t₀] using hw⟩
  let Mβ (w : S) : S := wrap (retardedPicard hτ hT hf hφ (unwrap w))
  let θ : ℝ≥0 := ⟨L / β, div_nonneg hf.nonneg hβ.le⟩
  have hθ_lt : θ < 1 := by change L / (2 * L + 1) < 1; rw [div_lt_one hβ]; linarith [hf.nonneg]
  have hcontr : ContractingWith θ Mβ := ⟨hθ_lt, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
    change dist (wrap (retardedPicard hτ hT hf hφ (unwrap w₁))).1
      (wrap (retardedPicard hτ hT hf hφ (unwrap w₂))).1 ≤ (L / β) * dist w₁.1 w₂.1
    rw [dist_eq_norm, dist_eq_norm, ← map_sub (bieleckiRescale E β T), ← bieleckiNorm_def]
    simpa only [unwrap, ← map_sub, bieleckiNorm_symm] using
      retardedPicard_bieleckiNorm_sub_le hτ hT hβ hf hφ (unwrap w₁) (unwrap w₂)⟩
  let uStar : S := unwrap (hcontr.fixedPoint Mβ)
  have huStar_fix : retardedPicard hτ hT hf hφ uStar = uStar := Subtype.ext <|
    (bieleckiRescale E β T).injective <| by
      simpa [uStar, unwrap, wrap] using congrArg Subtype.val hcontr.fixedPoint_isFixedPt
  let x : ℝ → E := glueCurve hT φ uStar.1
  have hx_eq : EqOn x φ (Icc (-τ) 0) := fun t ht ↦ by simp [x, glueCurve, ht.2]
  have hx_cont : ContinuousOn x (Icc (-τ) T) := continuousOn_glueCurve hτ hT hφ uStar.2
  have hx_int : ∀ t ∈ Icc 0 T, x t = φ 0 + ∫ s in 0..t, f (historySegment x s) := fun t ht ↦ by
    dsimp only [x]; rw [glueCurve_eqOn_Icc hT φ uStar.2 ht]
    exact (congrArg (fun u : S ↦ u.1 ⟨t, ht⟩) huStar_fix).symm
  refine ⟨x, hx_eq, hx_cont, hx_int, fun t ht ↦ ((hasDerivWithinAt_integral_of_continuousOn_Icc
    (hf.continuousOn_historySegment hτ hx_cont) ht).const_add (φ 0)).congr
      (fun u hu ↦ hx_int u hu) (hx_int t ht), fun y hy_eq hy_cont hy_int ↦ ?_⟩
  let v : S := ⟨⟨fun t ↦ y t.1, (hy_cont.mono (Icc_subset_Icc_left
    (neg_nonpos.mpr hτ))).comp_continuous continuous_subtype_val fun t ↦ t.2⟩,
    hy_eq ⟨neg_nonpos.mpr hτ, le_rfl⟩⟩
  have hv_glue : EqOn (glueCurve hT φ v.1) y (Icc (-τ) T) := fun t ht ↦ by
    by_cases ht0 : t ≤ 0
    · simp [glueCurve, ht0, (hy_eq ⟨ht.1, ht0⟩).symm]
    · rw [glueCurve_eqOn_Icc hT φ v.2 ⟨(not_le.mp ht0).le, ht.2⟩]; rfl
  have hv_fix : retardedPicard hτ hT hf hφ v = v := Subtype.ext <| ContinuousMap.ext fun t ↦ by
    change φ 0 + ∫ s in (0 : ℝ)..(t : ℝ), f (historySegment (glueCurve hT φ v.1) s) = y t.1
    rw [integral_historySegment_congr hf (continuousOn_glueCurve hτ hT hφ v.2) hy_cont hv_glue t.2]
    exact (hy_int t.1 t.2).symm
  have hWv : Mβ (wrap v) = wrap v := Subtype.ext <| by
    have huv : unwrap (wrap v) = v := Subtype.ext (by simp [unwrap, wrap])
    change bieleckiRescale E β T (retardedPicard hτ hT hf hφ (unwrap (wrap v))).1 = _
    rw [huv, hv_fix]
  have hv_eq_uStar : v = uStar := Subtype.ext <| (bieleckiRescale E β T).injective <| by
    simpa [uStar, unwrap, wrap] using congrArg Subtype.val (hcontr.fixedPoint_unique hWv)
  intro t ht
  by_cases ht0 : t ≤ 0
  · exact (hy_eq ⟨ht.1, ht0⟩).trans (hx_eq ⟨ht.1, ht0⟩).symm
  · dsimp only [x]
    rw [glueCurve_eqOn_Icc hT φ uStar.2 ⟨(not_le.mp ht0).le, ht.2⟩, ← hv_eq_uStar]; rfl

/-- **Global existence for history-Lipschitz RFDEs** via patching finite-horizon solutions. -/
theorem exists_isGlobalRetardedSol_of_isRetardedLipschitz {τ L : ℝ} {f : (ℝ → E) → E}
    {φ : ℝ → E} (hτ : 0 ≤ τ) (hf : IsRetardedLipschitz f τ L)
    (hφ : ContinuousOn φ (Icc (-τ) 0)) : ∃ x : ℝ → E, IsGlobalRetardedSol τ f φ x := by
  choose xn hxn_eq hxn_cont hxn_int _ hxn_uniq using fun n : ℕ ↦
    existsUnique_on_Icc_of_isRetardedLipschitz (T := (n : ℝ) + 1) hτ (by positivity) hf hφ
  have hpatch : ∀ {m n : ℕ}, m ≤ n → EqOn (xn n) (xn m) (Icc (-τ) ((m : ℝ) + 1)) :=
    fun {m n} hmn ↦ hxn_uniq m (xn n) (hxn_eq n)
      ((hxn_cont n).mono (Icc_subset_Icc_right (by exact_mod_cast Nat.succ_le_succ hmn)))
      fun t ht ↦ hxn_int n t (Icc_subset_Icc_right (by exact_mod_cast Nat.succ_le_succ hmn) ht)
  let x : ℝ → E := fun t ↦ if t ≤ 0 then φ t else xn (Nat.floor t) t
  have hx_agree (m : ℕ) : EqOn x (xn m) (Icc (-τ) ((m : ℝ) + 1)) := fun t ht ↦ by
    by_cases ht0 : t ≤ 0
    · simp only [x, ht0, ↓reduceIte]; exact (hxn_eq m ⟨ht.1, ht0⟩).symm
    · simp only [x, ht0, ↓reduceIte]
      rcases le_total (Nat.floor t) m with hkm | hmk
      · exact (hpatch hkm ⟨ht.1, (Nat.lt_floor_add_one t).le⟩).symm
      · exact hpatch hmk ht
  have hx_cont : ContinuousOn x (Ici (-τ)) := fun t ht ↦ by
    obtain ⟨m, hm⟩ := exists_nat_gt t
    exact (((hxn_cont m).congr fun s hs ↦ hx_agree m hs) t
      ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsWithin_Ici_of_lt (by linarith))
  have hx_int : ∀ t ≥ 0, x t = φ 0 + ∫ s in 0..t, f (historySegment x s) := fun t ht ↦ by
    let m := Nat.floor t
    have hm_lt : t < (m : ℝ) + 1 := Nat.lt_floor_add_one t
    rw [hx_agree m ⟨by linarith, hm_lt.le⟩,
      integral_historySegment_congr hf (hx_cont.mono Icc_subset_Ici_self) (hxn_cont m)
        (hx_agree m) ⟨ht, hm_lt.le⟩]
    exact hxn_int m t ⟨ht, hm_lt.le⟩
  exact ⟨x, (isGlobalRetardedSol_iff_integral hτ hf hx_cont).mpr
    ⟨fun t ht ↦ by simp [x, ht.2], hx_int⟩⟩

end Existence

section GronwallStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Quantitative Grönwall continuous dependence in the history norm**:
$\|(x_1 - x_2)_t\|_\tau \le \|\varphi_1 - \varphi_2\|_\tau\, e^{L t}$ for all $t \ge 0$. -/
theorem historySupNorm_historySegment_sub_le_of_isGlobalRetardedSol
    {τ L : ℝ} {f : (ℝ → E) → E} {φ₁ φ₂ x₁ x₂ : ℝ → E}
    (hτ : 0 ≤ τ) (hf : IsRetardedLipschitz f τ L)
    (hx₁ : IsGlobalRetardedSol τ f φ₁ x₁) (hx₂ : IsGlobalRetardedSol τ f φ₂ x₂)
    {t : ℝ} (ht : 0 ≤ t) :
    historySupNorm τ (historySegment (x₁ - x₂) t) ≤
      historySupNorm τ (φ₁ - φ₂) * Real.exp (L * t) := by
  let w : ℝ → E := x₁ - x₂
  let m : ℝ → ℝ := fun s ↦ historySupNorm τ (historySegment w s)
  have hx_cont : ContinuousOn w (Ici (-τ)) := hx₁.continuousOn.sub hx₂.continuousOn
  have hm_cont : ContinuousOn m (Icc 0 t) :=
    continuousOn_historySupNorm_historySegment hτ (hx_cont.mono Icc_subset_Ici_self)
  have hφ_cont : ContinuousOn (φ₁ - φ₂) (Icc (-τ) 0) :=
    (hx_cont.mono Icc_subset_Ici_self).congr fun θ hθ ↦ by simp [w, hx₁.eqOn hθ, hx₂.eqOn hθ]
  let B : ℝ → ℝ := fun s ↦ historySupNorm τ (φ₁ - φ₂) + L * ∫ σ in 0..s, m σ
  have hB_cont : ContinuousOn B (Icc 0 t) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval
      (uIcc_of_le ht ▸ hm_cont.integrableOn_Icc (μ := volume))
    rw [uIcc_of_le ht] at hprim
    exact continuousOn_const.add (continuousOn_const.mul hprim)
  have hB_deriv : ∀ s ∈ Ico 0 t, HasDerivWithinAt B (L * m s) (Ici s) s := fun s hs ↦ by
    have hmem : Icc 0 t ∈ 𝓝[>] s := Icc_mem_nhdsGT_of_mem hs
    have hsub : uIcc 0 s ⊆ Icc 0 t := uIcc_of_le hs.1 ▸ Icc_subset_Icc_right hs.2.le
    have hint : IntervalIntegrable m volume 0 s :=
      (hm_cont.integrableOn_Icc.mono_set hsub).intervalIntegrable
    have hd : HasDerivWithinAt (fun x ↦ ∫ σ in (0 : ℝ)..x, m σ) (m s) (Ici s) s :=
      intervalIntegral.integral_hasDerivWithinAt_right hint
        ((hm_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s).filter_mono
          (nhdsWithin_le_of_mem hmem))
        ((hm_cont s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin hmem)
    exact (hd.const_mul L).const_add (historySupNorm τ (φ₁ - φ₂))
  have hw_deriv : ∀ s ∈ Ico 0 t,
      HasDerivWithinAt w (f (historySegment x₁ s) - f (historySegment x₂ s)) (Ici s) s :=
    fun s hs ↦ ((hx₁.hasDerivWithinAt s hs.1).sub (hx₂.hasDerivWithinAt s hs.1)).mono
      (Ici_subset_Ici.mpr hs.1)
  have hw0 : ‖w 0‖ ≤ B 0 := by
    have hwz : w 0 = φ₁ 0 - φ₂ 0 := by simp [w, hx₁.apply_zero hτ, hx₂.apply_zero hτ]
    simpa [B, hwz] using norm_apply_le_historySupNorm hφ_cont ⟨neg_nonpos.mpr hτ, le_rfl⟩
  have hw_le : ∀ ⦃u⦄, u ∈ Icc 0 t → ‖w u‖ ≤ B u :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (hx_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (neg_nonpos.mpr hτ))))
      hw_deriv hw0 hB_cont hB_deriv fun s hs ↦ by
        simpa only [m, w, historySegment_sub] using hf.norm_sub_le
          (continuousOn_historySegment_Ici hx₁.continuousOn hs.1)
          (continuousOn_historySegment_Ici hx₂.continuousOn hs.1)
  have hgr_hyp : ∀ r ∈ Icc 0 t, m r ≤ historySupNorm τ (φ₁ - φ₂) + L * ∫ s in 0..r, m s :=
    fun r hr ↦ historySupNorm_le_of_forall_le hτ fun θ hθ ↦ by
      change ‖w (r + θ)‖ ≤ B r
      by_cases hrt : r + θ ≤ 0
      · have hmem : r + θ ∈ Icc (-τ) 0 := ⟨by linarith [hr.1, hθ.1], hrt⟩
        have hwr : w (r + θ) = φ₁ (r + θ) - φ₂ (r + θ) := by
          simp [w, hx₁.eqOn hmem, hx₂.eqOn hmem]
        rw [hwr]
        exact (norm_apply_le_historySupNorm hφ_cont hmem).trans <| le_add_of_nonneg_right <|
          mul_nonneg hf.nonneg (intervalIntegral.integral_nonneg hr.1
            fun _ _ ↦ historySupNorm_nonneg _ _)
      · have hrt_pos : 0 ≤ r + θ := (not_le.mp hrt).le
        have hrt_le : r + θ ≤ r := by linarith [hθ.2]
        have hmono : ∫ s in 0..(r + θ), m s ≤ ∫ s in 0..r, m s :=
          intervalIntegral.integral_mono_interval le_rfl hrt_pos hrt_le
            (Eventually.of_forall fun _ ↦ historySupNorm_nonneg _ _)
            (hm_cont.mono (uIcc_of_le hr.1 ▸ Icc_subset_Icc_right hr.2)).intervalIntegrable
        exact (hw_le ⟨hrt_pos, hrt_le.trans hr.2⟩).trans <|
          add_le_add_right (mul_le_mul_of_nonneg_left hmono hf.nonneg) _
  simpa only [sub_zero] using
    TauCeti.le_mul_exp_of_le_add_mul_integral hm_cont hf.nonneg hgr_hyp t ⟨ht, le_rfl⟩

/-- **Pointwise Grönwall continuous-dependence bound**:
$\|x_1(t) - x_2(t)\| \le \|\varphi_1 - \varphi_2\|_\tau\, e^{L t}$ for all $t \ge 0$. -/
theorem norm_sub_le_of_isGlobalRetardedSol {τ L : ℝ} {f : (ℝ → E) → E} {φ₁ φ₂ x₁ x₂ : ℝ → E}
    (hτ : 0 ≤ τ) (hf : IsRetardedLipschitz f τ L)
    (hx₁ : IsGlobalRetardedSol τ f φ₁ x₁) (hx₂ : IsGlobalRetardedSol τ f φ₂ x₂)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖x₁ t - x₂ t‖ ≤ historySupNorm τ (φ₁ - φ₂) * Real.exp (L * t) := by
  have hpt : ‖x₁ t - x₂ t‖ ≤ historySupNorm τ (historySegment (x₁ - x₂) t) := by
    simpa only [historySegment_apply, Pi.sub_apply, add_zero] using norm_apply_le_historySupNorm
      (continuousOn_historySegment_Ici (hx₁.continuousOn.sub hx₂.continuousOn) ht)
      ⟨neg_nonpos.mpr hτ, le_rfl⟩
  exact hpt.trans (historySupNorm_historySegment_sub_le_of_isGlobalRetardedSol hτ hf hx₁ hx₂ ht)

/-- **Global uniqueness for history-Lipschitz RFDEs**: agreeing initial histories on $[-\tau, 0]$
force global retarded solutions to coincide on $[-\tau, \infty)$. -/
theorem eqOn_of_isGlobalRetardedSol {τ L : ℝ} {f : (ℝ → E) → E} {φ₁ φ₂ x₁ x₂ : ℝ → E}
    (hτ : 0 ≤ τ) (hf : IsRetardedLipschitz f τ L)
    (hx₁ : IsGlobalRetardedSol τ f φ₁ x₁) (hx₂ : IsGlobalRetardedSol τ f φ₂ x₂)
    (hφ : EqOn φ₁ φ₂ (Icc (-τ) 0)) : EqOn x₁ x₂ (Ici (-τ)) := fun t ht ↦ by
  by_cases ht0 : t ≤ 0
  · exact (hx₁.eqOn ⟨ht, ht0⟩).trans ((hφ ⟨ht, ht0⟩).trans (hx₂.eqOn ⟨ht, ht0⟩).symm)
  · have hnorm := norm_sub_le_of_isGlobalRetardedSol hτ hf hx₁ hx₂ (not_le.mp ht0).le
    rw [historySupNorm_congr (ψ := (0 : ℝ → E)) fun θ hθ ↦ by simp [hφ hθ],
      historySupNorm_zero, zero_mul] at hnorm
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)

end GronwallStability

end WellPosedness

section DampedDelayIntegral

/-- Damped delay integral
$\int_{t - \tau}^t G(u)\,\exp\!\left(-\int_u^t H(z)\,\mathrm{d}z\right)\mathrm{d}u$. -/
noncomputable def dampedDelayIntegral (G H : ℝ → ℝ) (τ t : ℝ) : ℝ :=
  ∫ u in (t - τ)..t, G u * Real.exp (-(∫ z in u..t, H z))

/-- Definitional unfolding of the damped delay integral. -/
lemma dampedDelayIntegral_def (G H : ℝ → ℝ) (τ t : ℝ) :
    dampedDelayIntegral G H τ t =
      ∫ u in (t - τ)..t, G u * Real.exp (-(∫ z in u..t, H z)) := rfl

/-- At zero delay $\tau = 0$, the damped delay integral vanishes. -/
@[simp, grind =] lemma dampedDelayIntegral_zero_delay (G H : ℝ → ℝ) (t : ℝ) :
    dampedDelayIntegral G H 0 t = 0 := by
  simp [dampedDelayIntegral]

/-- Vanishing of the damped delay integral when the source $G$ is identically zero. -/
@[simp, grind =] lemma dampedDelayIntegral_zero_left (H : ℝ → ℝ) (τ t : ℝ) :
    dampedDelayIntegral 0 H τ t = 0 := by
  simp [dampedDelayIntegral]

/-- Nonnegativity of the damped delay integral when $\tau \ge 0$, $G$ and $H$ are continuous on
$[t - \tau, t]$, and $G \ge 0$ on $[t - \tau, t]$. -/
theorem dampedDelayIntegral_nonneg {G H : ℝ → ℝ} {τ t : ℝ} (hτ : 0 ≤ τ)
    (hG : ContinuousOn G (Icc (t - τ) t)) (hH : ContinuousOn H (Icc (t - τ) t))
    (hG_nonneg : ∀ u ∈ Icc (t - τ) t, 0 ≤ G u) :
    0 ≤ dampedDelayIntegral G H τ t := by
  have hle : t - τ ≤ t := by linarith
  have hprim : ContinuousOn (fun u ↦ ∫ z in (t - τ)..u, H z) (Icc (t - τ) t) := by
    rw [← uIcc_of_le hle]
    exact intervalIntegral.continuousOn_primitive_interval
      (uIcc_of_le hle ▸ hH.integrableOn_Icc (μ := volume))
  have hexp_cont : ContinuousOn (fun u ↦ Real.exp (-(∫ z in u..t, H z))) (Icc (t - τ) t) := by
    refine (Real.continuous_exp.comp_continuousOn
      ((continuousOn_const (c := ∫ z in (t - τ)..t, H z)).sub hprim).neg).congr fun u hu ↦ ?_
    have hsplit : (∫ z in (t - τ)..u, H z) + (∫ z in u..t, H z) = ∫ z in (t - τ)..t, H z :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hH.mono (uIcc_of_le hu.1 ▸ Icc_subset_Icc_right hu.2)).intervalIntegrable)
        ((hH.mono (uIcc_of_le hu.2 ▸ Icc_subset_Icc_left hu.1)).intervalIntegrable)
    change Real.exp (-(∫ z in u..t, H z)) =
      Real.exp (-((∫ z in (t - τ)..t, H z) - ∫ z in (t - τ)..u, H z))
    congr 1; linarith
  have hint : IntervalIntegrable (fun u ↦ G u * Real.exp (-(∫ z in u..t, H z))) volume (t - τ) t :=
    ((hG.mul hexp_cont).mono (uIcc_of_le hle ▸ Subset.rfl)).intervalIntegrable
  simpa only [dampedDelayIntegral, intervalIntegral.integral_zero] using
    intervalIntegral.integral_mono_on hle intervalIntegrable_const hint fun u hu ↦
      mul_nonneg (hG_nonneg u hu) (Real.exp_nonneg _)

/-- Change-of-variables shift identity expressing the damped delay integral over $[-\tau, 0]$. -/
theorem dampedDelayIntegral_shift_eq (G H : ℝ → ℝ) (τ t : ℝ) :
    dampedDelayIntegral G H τ t =
      ∫ u in (-τ)..0, G (t + u) * Real.exp (-(∫ z in u..0, H (t + z))) := by
  have hinner : ∀ u : ℝ, ∫ z in u..0, H (t + z) = ∫ z in (t + u)..t, H z := fun u ↦ by
    simpa only [add_zero] using intervalIntegral.integral_comp_add_left H t (a := u) (b := 0)
  simp_rw [hinner]
  simpa only [dampedDelayIntegral, sub_eq_add_neg, add_zero] using
    (intervalIntegral.integral_comp_add_left
      (fun u ↦ G u * Real.exp (-(∫ z in u..t, H z))) t (a := -τ) (b := 0)).symm

/-- **Leibniz differentiation formula for the damped delay integral** on $[0, \infty)$:
for $\tau \ge 0$, $G, H$ continuous on $[-\tau, \infty)$, and $t \ge 0$,
$\frac{\mathrm{d}}{\mathrm{d}t}\int_{t-\tau}^t G(u) e^{-\int_u^t H(z)\,\mathrm{d}z}\,\mathrm{d}u
= G(t) - G(t - \tau) e^{-\int_{t-\tau}^t H(z)\,\mathrm{d}z} - H(t)
  \int_{t-\tau}^t G(u) e^{-\int_u^t H(z)\,\mathrm{d}z}\,\mathrm{d}u$. -/
theorem hasDerivWithinAt_dampedDelayIntegral {G H : ℝ → ℝ} {τ t : ℝ} (hτ : 0 ≤ τ)
    (hG : ContinuousOn G (Ici (-τ))) (hH : ContinuousOn H (Ici (-τ))) (ht : 0 ≤ t) :
    HasDerivWithinAt (dampedDelayIntegral G H τ)
      (G t - G (t - τ) * Real.exp (-(∫ z in (t - τ)..t, H z)) - H t * dampedDelayIntegral G H τ t)
      (Ici 0) t := by
  let P : ℝ → ℝ := fun s ↦ ∫ z in (-τ)..s, H z
  let F : ℝ → ℝ := fun u ↦ G u * Real.exp (P u)
  let Q : ℝ → ℝ := fun s ↦ ∫ u in (-τ)..s, F u
  have hsub : Icc (-τ) (t + 1) ⊆ Ici (-τ) := Icc_subset_Ici_self
  have hG_Icc : ContinuousOn G (Icc (-τ) (t + 1)) := hG.mono hsub
  have hH_Icc : ContinuousOn H (Icc (-τ) (t + 1)) := hH.mono hsub
  have hP_deriv : ∀ r ∈ Icc (-τ) (t + 1), HasDerivWithinAt P (H r) (Icc (-τ) (t + 1)) r :=
    fun r hr ↦ hasDerivWithinAt_integral_of_continuousOn_Icc hH_Icc hr
  have hP_cont : ContinuousOn P (Icc (-τ) (t + 1)) := fun r hr ↦ (hP_deriv r hr).continuousWithinAt
  have hF_cont : ContinuousOn F (Icc (-τ) (t + 1)) :=
    hG_Icc.mul (Real.continuous_exp.comp_continuousOn hP_cont)
  have hQ_deriv : ∀ r ∈ Icc (-τ) (t + 1), HasDerivWithinAt Q (F r) (Icc (-τ) (t + 1)) r :=
    fun r hr ↦ hasDerivWithinAt_integral_of_continuousOn_Icc hF_cont hr
  have hH_split : ∀ a b, a ∈ Icc (-τ) (t + 1) → b ∈ Icc (-τ) (t + 1) →
      P a + ∫ z in a..b, H z = P b := fun a b ha hb ↦
    intervalIntegral.integral_add_adjacent_intervals
      ((hH_Icc.mono (uIcc_of_le ha.1 ▸ Icc_subset_Icc_right ha.2)).intervalIntegrable)
      ((hH_Icc.mono (ordConnected_Icc.uIcc_subset ha hb)).intervalIntegrable)
  have hfactor : ∀ s ∈ Icc 0 (t + 1),
      dampedDelayIntegral G H τ s = Real.exp (-P s) * (Q s - Q (s - τ)) := fun s hs ↦ by
    have hs_mem : s ∈ Icc (-τ) (t + 1) := ⟨by linarith [hs.1], hs.2⟩
    have hst_mem : s - τ ∈ Icc (-τ) (t + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hcongr : dampedDelayIntegral G H τ s =
        ∫ u in (s - τ)..s, Real.exp (-P s) * F u := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le (by linarith : s - τ ≤ s)] at hu
      have hu_mem : u ∈ Icc (-τ) (t + 1) := ⟨by linarith [hs.1, hu.1], hu.2.trans hs.2⟩
      have hsplit := hH_split u s hu_mem hs_mem
      have hexp : Real.exp (-(∫ z in u..s, H z)) = Real.exp (-P s) * Real.exp (P u) := by
        rw [← Real.exp_add]; congr 1; linarith
      dsimp only [F]; rw [hexp]; ring
    rw [hcongr, intervalIntegral.integral_const_mul]
    have hQ_split : Q (s - τ) + ∫ u in (s - τ)..s, F u = Q s :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hF_cont.mono (uIcc_of_le hst_mem.1 ▸ Icc_subset_Icc_right hst_mem.2)).intervalIntegrable)
        ((hF_cont.mono (ordConnected_Icc.uIcc_subset hst_mem hs_mem)).intervalIntegrable)
    congr 1; linarith
  have ht_Icc : t ∈ Icc 0 (t + 1) := ⟨ht, by linarith⟩
  have hsub0 : Icc 0 (t + 1) ⊆ Icc (-τ) (t + 1) := Icc_subset_Icc_left (neg_nonpos.mpr hτ)
  have hd_exp : HasDerivWithinAt (fun s ↦ Real.exp (-P s))
      (Real.exp (-P t) * (-H t)) (Icc 0 (t + 1)) t :=
    ((hP_deriv t (hsub0 ht_Icc)).mono hsub0).neg.exp
  have hd_Q : HasDerivWithinAt Q (F t) (Icc 0 (t + 1)) t :=
    (hQ_deriv t (hsub0 ht_Icc)).mono hsub0
  have hd_Q_shift : HasDerivWithinAt (fun s ↦ Q (s - τ)) (F (t - τ)) (Icc 0 (t + 1)) t := by
    have hmaps : MapsTo (fun s : ℝ ↦ s - τ) (Icc 0 (t + 1)) (Icc (-τ) (t + 1)) :=
      fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simpa only [Function.comp_def, id_eq, mul_one] using
      (hQ_deriv (t - τ) ⟨by linarith, by linarith⟩).comp t
        ((hasDerivWithinAt_id t (Icc 0 (t + 1))).sub_const τ) hmaps
  have hd_prod := hd_exp.fun_mul (hd_Q.fun_sub hd_Q_shift)
  have hderiv_eq : (Real.exp (-P t) * (-H t)) * (Q t - Q (t - τ)) +
        Real.exp (-P t) * (F t - F (t - τ)) =
      G t - G (t - τ) * Real.exp (-(∫ z in (t - τ)..t, H z)) -
        H t * dampedDelayIntegral G H τ t := by
    have h1 : Real.exp (-P t) * F t = G t := by
      dsimp only [F]; rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have h2 : Real.exp (-P t) * F (t - τ) =
        G (t - τ) * Real.exp (-(∫ z in (t - τ)..t, H z)) := by
      have hsplit := hH_split (t - τ) t ⟨by linarith, by linarith⟩ (hsub0 ht_Icc)
      dsimp only [F]; rw [mul_left_comm, ← Real.exp_add]; congr 2; linarith
    rw [hfactor t ht_Icc]
    linear_combination h1 - h2
  exact ((hd_prod.congr_deriv hderiv_eq).congr hfactor (hfactor t ht_Icc)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsWithin_Ici_of_lt (by linarith))

end DampedDelayIntegral

section Witnesses

private lemma historySupNorm_const_le {E : Type*} [NormedAddCommGroup E] (τ : ℝ) (v : E) :
    historySupNorm τ (fun _ ↦ v) ≤ ‖v‖ := by
  rcases lt_or_ge τ 0 with hτ | hτ
  · rw [historySupNorm_of_neg hτ]; exact norm_nonneg _
  · exact historySupNorm_le_of_forall_le hτ fun _ _ ↦ le_rfl

/-- Positive witness: $\varphi \mapsto -\varphi(0)$ is $1$-history-Lipschitz for $\tau \ge 0$. -/
theorem isRetardedLipschitz_neg_eval_zero {E : Type*} [NormedAddCommGroup E] {τ : ℝ}
    (hτ : 0 ≤ τ) : IsRetardedLipschitz (fun φ : ℝ → E ↦ -(φ 0)) τ 1 := by
  refine ⟨zero_le_one, fun φ₁ φ₂ h₁ h₂ ↦ ?_⟩
  rw [one_mul, show -φ₁ 0 - -φ₂ 0 = -(φ₁ - φ₂) 0 by simp; abel, norm_neg]
  exact norm_apply_le_historySupNorm (h₁.sub h₂) ⟨neg_nonpos.mpr hτ, le_rfl⟩

/-- Positive delay witness: $\varphi \mapsto \varphi(-\tau)$ is $1$-history-Lipschitz for
$\tau \ge 0$. -/
theorem isRetardedLipschitz_eval_neg_delay {E : Type*} [NormedAddCommGroup E] {τ : ℝ}
    (hτ : 0 ≤ τ) : IsRetardedLipschitz (fun φ : ℝ → E ↦ φ (-τ)) τ 1 := by
  refine ⟨zero_le_one, fun φ₁ φ₂ h₁ h₂ ↦ ?_⟩
  rw [one_mul]; exact norm_apply_le_historySupNorm (h₁.sub h₂) ⟨le_rfl, neg_nonpos.mpr hτ⟩

/-- Negative witness on $\mathbb{R}$: $\varphi \mapsto \varphi(0)^2$ is not history-Lipschitz. -/
theorem not_isRetardedLipschitz_sq (τ L : ℝ) :
    ¬ IsRetardedLipschitz (fun φ : ℝ → ℝ ↦ (φ 0) ^ 2) τ L := by
  intro hf
  have hlip := hf.norm_sub_le (φ₁ := fun _ ↦ L + 1) (φ₂ := 0) continuousOn_const
    continuousOn_const
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    Real.norm_eq_abs, abs_sq] at hlip
  have hsup := (historySupNorm_const_le τ (L + 1)).trans_eq (by
    simpa only [Real.norm_eq_abs] using abs_of_nonneg (by linarith [hf.nonneg] : 0 ≤ L + 1))
  nlinarith [hf.nonneg]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive non-vacuity witness for global retarded solutions on any nontrivial space. -/
theorem exists_isGlobalRetardedSol_neg_eval_zero [Nontrivial E] (τ : ℝ) :
    ∃ φ x : ℝ → E, IsGlobalRetardedSol τ (fun ψ ↦ -(ψ 0)) φ x ∧ x 0 ≠ 0 ∧ x 1 ≠ x 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let x : ℝ → E := fun t ↦ Real.exp (-t) • v
  refine ⟨x, x, ⟨eqOn_refl _ _, (Continuous.smul (Real.continuous_exp.comp continuous_neg)
    continuous_const).continuousOn, fun t _ ↦ ?_⟩, by simpa [x] using hv, fun h ↦ ?_⟩
  · have hd : HasDerivAt x (-(Real.exp (-t) • v)) t :=
      ((hasDerivAt_neg t).exp.smul_const v).congr_deriv (by simp only [mul_neg, mul_one, neg_smul])
    simpa only [historySegment_apply, add_zero] using hd.hasDerivWithinAt
  · have hsub : (Real.exp (-1) - 1) • v = 0 := by
      simpa only [x, neg_zero, Real.exp_zero, one_smul, sub_smul, sub_eq_zero] using h
    rcases smul_eq_zero.mp hsub with hexp | hv0
    · linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
    · exact hv hv0

/-- Negative witness on any nontrivial space: $\varphi \mapsto \|\varphi(0)\| \cdot \varphi(0)$ is
not history-Lipschitz for any $\tau, L \in \mathbb{R}$. -/
theorem not_isRetardedLipschitz_norm_smul [Nontrivial E] (τ L : ℝ) :
    ¬ IsRetardedLipschitz (fun φ : ℝ → E ↦ ‖φ 0‖ • φ 0) τ L := by
  intro hf; obtain ⟨v, hv⟩ := exists_ne (0 : E); have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let c : ℝ := (L + 1) / ‖v‖
  have hcv : ‖c • v‖ = L + 1 := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith [hf.nonneg]) hv_pos.le),
      div_mul_cancel₀ _ hv_pos.ne']
  have hlip := hf.norm_sub_le (φ₁ := fun _ ↦ c • v) (φ₂ := 0) continuousOn_const
    continuousOn_const
  simp only [Pi.zero_apply, norm_zero, zero_smul, sub_zero, norm_smul, hcv,
    Real.norm_of_nonneg (by linarith [hf.nonneg] : 0 ≤ L + 1)] at hlip
  have hsup := (historySupNorm_const_le τ (c • v)).trans_eq hcv
  nlinarith [hf.nonneg]

/-- Negative witness for global solutions (violated initial condition): for $\tau \ge 0$,
$x \equiv 0$ fails to solve the problem from any nonzero constant history. -/
theorem not_isGlobalRetardedSol_zero_of_ne_zero [Nontrivial E] {τ : ℝ} (hτ : 0 ≤ τ)
    (f : (ℝ → E) → E) : ∃ φ : ℝ → E, ¬ IsGlobalRetardedSol τ f φ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨fun _ ↦ v, fun hx ↦ hv (by simpa using (hx.apply_zero hτ).symm)⟩

/-- Negative witness for global solutions (violated derivative): $x \equiv 0$ with $\varphi = 0$
fails to solve the equation for a nonzero constant vector field. -/
theorem not_isGlobalRetardedSol_zero_const_field [Nontrivial E] (τ : ℝ) :
    ∃ f : (ℝ → E) → E, ¬ IsGlobalRetardedSol τ f 0 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun _ ↦ v, fun hx ↦ hv ?_⟩
  have hd0 : HasDerivWithinAt (0 : ℝ → E) 0 (Ici 0) 0 := hasDerivWithinAt_const 0 (Ici 0) 0
  exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hd0 (hx.hasDerivWithinAt 0 le_rfl) |>.symm

end Witnesses

end ODE

