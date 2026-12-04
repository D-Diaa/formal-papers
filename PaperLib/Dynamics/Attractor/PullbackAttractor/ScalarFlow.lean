module

public import PaperLib.Dynamics.Attractor.PullbackAttractor.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.EReal.Operations

public import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Maximal Local Flows for Non-Autonomous Scalar Equations

This module constructs the canonical maximal existence interval and two-parameter local flow
$(t, s, x_0) \mapsto x(t, s; x_0)$ for continuous locally state-Lipschitz non-autonomous scalar
ordinary differential equations $\dot{x} = F(t, x)$, together with cocycle laws, time/state
symmetries, openness of the flow domain, joint continuity, strict and nonstrict order preservation,
and bridges to `PaperLib.Dynamics.IsProcessOn`, `PaperLib.Dynamics.IsOrderPreservingProcessOn`, and
`PaperLib.Dynamics.IsTwoSidedProcessOn`:
1. Locally state-Lipschitz scalar vector fields `PaperLib.Dynamics.IsLocallyStateLipschitz`,
   smoothness bridge from $C^1$ regularity, time/state reversal symmetries, algebraic closure
   (including non-autonomous polynomial/power fields), and uniform bounds and Lipschitz constants on
   compact rectangles
   `PaperLib.Dynamics.IsLocallyStateLipschitz.exists_bound_and_lipschitz_on_Icc`.
2. Initial value problem solutions `PaperLib.Dynamics.IsScalarIVPSolOn`, the maximal open existence
   interval `PaperLib.Dynamics.scalarMaxInterval` with extended-real endpoints
   `PaperLib.Dynamics.scalarBlowupNeg` and `PaperLib.Dynamics.scalarBlowupPos`, the open flow
   domain `PaperLib.Dynamics.scalarFlowDomain`, and the canonical maximal local flow
   `PaperLib.Dynamics.scalarMaxFlow`.
3. Existence, uniqueness, compact-interval and global-solution characterizations, the two-sided
   cocycle law (`PaperLib.Dynamics.scalarMaxInterval_step`, `PaperLib.Dynamics.scalarMaxFlow_comp`),
   time and state reversal identities, openness of `PaperLib.Dynamics.scalarFlowDomain`, joint
   continuity `PaperLib.Dynamics.continuousOn_scalarMaxFlow`, strict and nonstrict monotonicity in
   the initial state, and process restrictions.

## Main declarations

- `PaperLib.Dynamics.IsLocallyStateLipschitz`, `PaperLib.Dynamics.IsScalarIVPSolOn`,
  `PaperLib.Dynamics.scalarMaxInterval`, `PaperLib.Dynamics.scalarBlowupNeg`,
  `PaperLib.Dynamics.scalarBlowupPos`, `PaperLib.Dynamics.scalarFlowDomain`,
  `PaperLib.Dynamics.scalarMaxFlow`: locally state-Lipschitz scalar equations, IVP solutions,
  maximal intervals, blow-up endpoints, flow domain, and canonical maximal flow.
- `PaperLib.Dynamics.isScalarIVPSolOn_scalarMaxFlow`, `PaperLib.Dynamics.hasDerivAt_scalarMaxFlow`,
  `PaperLib.Dynamics.eq_scalarMaxFlow_of_isScalarIVPSolOn`,
  `PaperLib.Dynamics.Icc_subset_scalarMaxInterval_of_isScalarIVPSolOn`,
  `PaperLib.Dynamics.scalarMaxFlow_of_hasDerivAt`: maximal-interval existence, uniqueness, and
  compact/global solution characterizations.
- `PaperLib.Dynamics.scalarMaxInterval_step`, `PaperLib.Dynamics.scalarMaxFlow_comp`,
  `PaperLib.Dynamics.isOpen_scalarFlowDomain`, `PaperLib.Dynamics.continuousOn_scalarMaxFlow`,
  `PaperLib.Dynamics.scalarMaxFlow_strictMono`, `PaperLib.Dynamics.scalarMaxFlow_mono`,
  `PaperLib.Dynamics.isProcessOn_scalarMaxFlow`,
  `PaperLib.Dynamics.isOrderPreservingProcessOn_scalarMaxFlow`,
  `PaperLib.Dynamics.isTwoSidedProcessOn_scalarMaxFlow`: cocycle law, openness, joint continuity,
  order preservation, and process bridges.

- `\label{def:pa-flow-maximal}`
  `PaperLib.Dynamics.IsLocallyStateLipschitz`,
  `PaperLib.Dynamics.IsLocallyStateLipschitz.exists_bound_and_lipschitz_on_Icc`,
  `PaperLib.Dynamics.IsScalarIVPSolOn`, `PaperLib.Dynamics.scalarMaxInterval`,
  `PaperLib.Dynamics.scalarBlowupNeg`, `PaperLib.Dynamics.scalarBlowupPos`,
  `PaperLib.Dynamics.scalarMaxInterval_eq_Ioo_ereal`, `PaperLib.Dynamics.scalarFlowDomain`,
  `PaperLib.Dynamics.scalarMaxFlow`.
- `\label{thm:pa-flow-properties}`
  `PaperLib.Dynamics.mem_scalarMaxInterval_self`, `PaperLib.Dynamics.isOpen_scalarMaxInterval`,
  `PaperLib.Dynamics.ordConnected_scalarMaxInterval`,
  `PaperLib.Dynamics.isScalarIVPSolOn_scalarMaxFlow`, `PaperLib.Dynamics.hasDerivAt_scalarMaxFlow`,
  `PaperLib.Dynamics.eq_scalarMaxFlow_of_isScalarIVPSolOn`,
  `PaperLib.Dynamics.subset_scalarMaxInterval_of_isOpen`,
  `PaperLib.Dynamics.Icc_subset_scalarMaxInterval_of_isScalarIVPSolOn`,
  `PaperLib.Dynamics.scalarMaxFlow_of_hasDerivAt`, `PaperLib.Dynamics.scalarMaxInterval_step`,
  `PaperLib.Dynamics.scalarMaxFlow_comp`, `PaperLib.Dynamics.isOpen_scalarFlowDomain`,
  `PaperLib.Dynamics.continuousOn_scalarMaxFlow`, `PaperLib.Dynamics.isProcessOn_scalarMaxFlow`,
  `PaperLib.Dynamics.isOrderPreservingProcessOn_scalarMaxFlow`,
  `PaperLib.Dynamics.isTwoSidedProcessOn_scalarMaxFlow`,
  `PaperLib.Dynamics.scalarMaxFlow_strictMono`, `PaperLib.Dynamics.scalarMaxFlow_mono`.
-/

public section

open Filter Function Metric Real Set
open scoped ContDiff NNReal Topology

namespace PaperLib.Dynamics

/-! ### 1. Locally state-Lipschitz scalar vector fields and compact-rectangle bounds -/

/-- A non-autonomous scalar vector field $F : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is
continuous and locally Lipschitz in the state variable if $(t, x) \mapsto F(t, x)$ is continuous on
$\mathbb{R} \times \mathbb{R}$ and every $(t_0, x_0)$ admits a neighborhood $U$ and $L \ge 0$ such
that $|F(t, x) - F(t, y)| \le L |x - y|$ for all $(t, x), (t, y) \in U$. -/
@[expose]
def IsLocallyStateLipschitz (F : ℝ → ℝ → ℝ) : Prop :=
  Continuous (uncurry F) ∧
    ∀ t₀ x₀ : ℝ, ∃ U ∈ 𝓝 (t₀, x₀), ∃ L : ℝ≥0,
      ∀ t x y, (t, x) ∈ U → (t, y) ∈ U → |F t x - F t y| ≤ L * |x - y|

lemma isLocallyStateLipschitz_def :
    IsLocallyStateLipschitz = fun F : ℝ → ℝ → ℝ ↦
      Continuous (uncurry F) ∧ ∀ t₀ x₀ : ℝ, ∃ U ∈ 𝓝 (t₀, x₀), ∃ L : ℝ≥0,
        ∀ t x y, (t, x) ∈ U → (t, y) ∈ U → |F t x - F t y| ≤ L * |x - y| := rfl

@[grind =]
lemma isLocallyStateLipschitz_iff {F : ℝ → ℝ → ℝ} :
    IsLocallyStateLipschitz F ↔
      Continuous (uncurry F) ∧ ∀ t₀ x₀ : ℝ, ∃ U ∈ 𝓝 (t₀, x₀), ∃ L : ℝ≥0,
        ∀ t x y, (t, x) ∈ U → (t, y) ∈ U → |F t x - F t y| ≤ L * |x - y| := Iff.rfl

/-- Joint continuity of $(t, x) \mapsto F(t, x)$ from
`PaperLib.Dynamics.IsLocallyStateLipschitz`. -/
lemma IsLocallyStateLipschitz.continuous {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F) :
    Continuous (uncurry F) := hF.1

/-- Every $C^1$ scalar vector field $(t, x) \mapsto F(t, x)$ is continuous and locally Lipschitz in
the state variable. -/
theorem IsLocallyStateLipschitz.of_contDiff {F : ℝ → ℝ → ℝ} (hF : ContDiff ℝ 1 (uncurry F)) :
    IsLocallyStateLipschitz F := by
  refine ⟨hF.continuous, fun t₀ x₀ ↦ ?_⟩
  obtain ⟨L, U, hU, hLip⟩ := hF.locallyLipschitz (t₀, x₀)
  refine ⟨U, hU, L, fun t x y hx hy ↦ ?_⟩
  have hd := hLip.dist_le_mul (t, x) hx (t, y) hy
  simpa only [uncurry, Real.dist_eq, Prod.dist_eq, sub_self, abs_zero,
    max_eq_right (abs_nonneg (x - y))] using hd

/-- Any constant vector field $(t, x) \mapsto c$ is locally state-Lipschitz. -/
theorem IsLocallyStateLipschitz.const (c : ℝ) : IsLocallyStateLipschitz (fun _ _ ↦ c) :=
  ⟨continuous_const, fun _ _ ↦ ⟨univ, univ_mem, 0, fun _ _ _ _ _ ↦ by simp⟩⟩

/-- Any continuous state-independent forcing $(t, x) \mapsto a(t)$ is locally state-Lipschitz. -/
theorem IsLocallyStateLipschitz.const_time {a : ℝ → ℝ} (ha : Continuous a) :
    IsLocallyStateLipschitz (fun t _ ↦ a t) :=
  ⟨ha.comp continuous_fst, fun _ _ ↦ ⟨univ, univ_mem, 0, fun _ _ _ _ _ ↦ by simp⟩⟩

/-- The linear state field $(t, x) \mapsto x$ is locally state-Lipschitz. -/
theorem IsLocallyStateLipschitz.id_state : IsLocallyStateLipschitz (fun _ x ↦ x) :=
  of_contDiff contDiff_snd

/-- For every $k \in \mathbb{N}$, the power field $(t, x) \mapsto x^k$ is locally
state-Lipschitz. -/
theorem IsLocallyStateLipschitz.pow_state (k : ℕ) : IsLocallyStateLipschitz (fun _ x ↦ x ^ k) :=
  of_contDiff (contDiff_snd.pow k)

/-- Negation preserves `PaperLib.Dynamics.IsLocallyStateLipschitz`. -/
theorem IsLocallyStateLipschitz.neg {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F) :
    IsLocallyStateLipschitz (fun t x ↦ -F t x) := by
  refine ⟨hF.1.neg, fun t₀ x₀ ↦ ?_⟩
  obtain ⟨U, hU, L, hL⟩ := hF.2 t₀ x₀
  exact ⟨U, hU, L, fun t x y hx hy ↦ by simpa only [neg_sub_neg, abs_sub_comm] using hL t y x hy hx⟩

/-- Time reflection $(t, x) \mapsto F(-t, x)$ preserves
`PaperLib.Dynamics.IsLocallyStateLipschitz`. -/
theorem IsLocallyStateLipschitz.comp_neg_time {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F) :
    IsLocallyStateLipschitz (fun t x ↦ F (-t) x) := by
  refine ⟨hF.1.comp (continuous_fst.neg.prodMk continuous_snd), fun t₀ x₀ ↦ ?_⟩
  obtain ⟨U, hU, L, hL⟩ := hF.2 (-t₀) x₀
  have hc : Continuous (fun p : ℝ × ℝ ↦ (-p.1, p.2)) := continuous_fst.neg.prodMk continuous_snd
  exact ⟨(fun p : ℝ × ℝ ↦ (-p.1, p.2)) ⁻¹' U, hc.continuousAt.preimage_mem_nhds hU, L,
    fun t x y hx hy ↦ hL (-t) x y hx hy⟩

/-- State reflection $(t, x) \mapsto F(t, -x)$ preserves
`PaperLib.Dynamics.IsLocallyStateLipschitz`. -/
theorem IsLocallyStateLipschitz.comp_neg_state {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F) :
    IsLocallyStateLipschitz (fun t x ↦ F t (-x)) := by
  refine ⟨hF.1.comp (continuous_fst.prodMk continuous_snd.neg), fun t₀ x₀ ↦ ?_⟩
  obtain ⟨U, hU, L, hL⟩ := hF.2 t₀ (-x₀)
  have hc : Continuous (fun p : ℝ × ℝ ↦ (p.1, -p.2)) := continuous_fst.prodMk continuous_snd.neg
  exact ⟨(fun p : ℝ × ℝ ↦ (p.1, -p.2)) ⁻¹' U, hc.continuousAt.preimage_mem_nhds hU, L,
    fun t x y hx hy ↦ by
      simpa only [neg_sub_neg, abs_sub_comm] using hL t (-x) (-y) hx hy⟩

/-- Time-reversed vector field $(t, x) \mapsto -F(-t, x)$ preserves
`PaperLib.Dynamics.IsLocallyStateLipschitz`. -/
theorem IsLocallyStateLipschitz.timeRev {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F) :
    IsLocallyStateLipschitz (fun t x ↦ -F (-t) x) :=
  hF.comp_neg_time.neg

/-- State-reversed vector field $(t, x) \mapsto -F(t, -x)$ preserves
`PaperLib.Dynamics.IsLocallyStateLipschitz`. -/
theorem IsLocallyStateLipschitz.stateRev {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F) :
    IsLocallyStateLipschitz (fun t x ↦ -F t (-x)) :=
  hF.comp_neg_state.neg

/-- Combined time-and-state reversal $(t, x) \mapsto -F(-t, -x)$ preserves
`PaperLib.Dynamics.IsLocallyStateLipschitz`. -/
theorem IsLocallyStateLipschitz.timeStateRev {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F) :
    IsLocallyStateLipschitz (fun t x ↦ -F (-t) (-x)) :=
  hF.comp_neg_time.comp_neg_state.neg

/-- Sum of two locally state-Lipschitz scalar vector fields. -/
theorem IsLocallyStateLipschitz.add {F G : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F)
    (hG : IsLocallyStateLipschitz G) : IsLocallyStateLipschitz (fun t x ↦ F t x + G t x) := by
  refine ⟨hF.1.add hG.1, fun t₀ x₀ ↦ ?_⟩
  obtain ⟨U₁, hU₁, L₁, hL₁⟩ := hF.2 t₀ x₀
  obtain ⟨U₂, hU₂, L₂, hL₂⟩ := hG.2 t₀ x₀
  refine ⟨U₁ ∩ U₂, inter_mem hU₁ hU₂, L₁ + L₂, fun t x y hx hy ↦ ?_⟩
  calc |F t x + G t x - (F t y + G t y)|
    _ = |(F t x - F t y) + (G t x - G t y)| := by ring_nf
    _ ≤ |F t x - F t y| + |G t x - G t y| := abs_add_le _ _
    _ ≤ L₁ * |x - y| + L₂ * |x - y| := add_le_add (hL₁ t x y hx.1 hy.1) (hL₂ t x y hx.2 hy.2)
    _ = ↑(L₁ + L₂) * |x - y| := by push_cast; ring

/-- Difference of two locally state-Lipschitz scalar vector fields. -/
theorem IsLocallyStateLipschitz.sub {F G : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F)
    (hG : IsLocallyStateLipschitz G) : IsLocallyStateLipschitz (fun t x ↦ F t x - G t x) := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg

/-- Multiplication on the left by a continuous time-dependent coefficient $a : \mathbb{R} \to
\mathbb{R}$ preserves `PaperLib.Dynamics.IsLocallyStateLipschitz`. -/
theorem IsLocallyStateLipschitz.mul_left {a : ℝ → ℝ} {F : ℝ → ℝ → ℝ} (ha : Continuous a)
    (hF : IsLocallyStateLipschitz F) : IsLocallyStateLipschitz (fun t x ↦ a t * F t x) := by
  refine ⟨(ha.comp continuous_fst).mul hF.1, fun t₀ x₀ ↦ ?_⟩
  obtain ⟨U, hU, L, hL⟩ := hF.2 t₀ x₀
  let V : Set (ℝ × ℝ) := {p | |a p.1| < |a t₀| + 1}
  have hV : V ∈ 𝓝 (t₀, x₀) :=
    ((ha.comp continuous_fst).norm.continuousAt.eventually
      (gt_mem_nhds (lt_add_one |a t₀|)))
  let C : ℝ≥0 := ⟨|a t₀| + 1, by positivity⟩
  refine ⟨U ∩ V, inter_mem hU hV, C * L, fun t x y hx hy ↦ ?_⟩
  have ha_le : |a t| ≤ C := le_of_lt hx.2
  calc |a t * F t x - a t * F t y|
    _ = |a t| * |F t x - F t y| := by rw [← mul_sub, abs_mul]
    _ ≤ C * (L * |x - y|) := mul_le_mul ha_le (hL t x y hx.1 hy.1) (abs_nonneg _) C.2
    _ = ↑(C * L) * |x - y| := by push_cast; ring

/-- Non-autonomous forcing-minus-power vector fields $(t, x) \mapsto a(t) - g(t) x^k$ with
continuous $a, g : \mathbb{R} \to \mathbb{R}$ are locally state-Lipschitz. -/
theorem isLocallyStateLipschitz_sub_mul_pow {a g : ℝ → ℝ} (ha : Continuous a) (hg : Continuous g)
    (k : ℕ) : IsLocallyStateLipschitz (fun t x ↦ a t - g t * x ^ k) :=
  (IsLocallyStateLipschitz.const_time ha).sub ((IsLocallyStateLipschitz.pow_state k).mul_left hg)

/-- Non-autonomous Bernoulli/Chafee–Infante power vector fields $(t, x) \mapsto a(t) x - g(t) x^k$
with continuous $a, g : \mathbb{R} \to \mathbb{R}$ are locally state-Lipschitz. -/
theorem isLocallyStateLipschitz_linear_sub_mul_pow {a g : ℝ → ℝ} (ha : Continuous a)
    (hg : Continuous g) (k : ℕ) : IsLocallyStateLipschitz (fun t x ↦ a t * x - g t * x ^ k) :=
  (IsLocallyStateLipschitz.id_state.mul_left ha).sub
    ((IsLocallyStateLipschitz.pow_state k).mul_left hg)

/-- On every compact rectangle $[a, b] \times [-R, R]$ ($a \le b$, $R \ge 0$), a locally
state-Lipschitz scalar vector field $F$ is uniformly bounded by some $M \ge 0$ and satisfies a
uniform state Lipschitz bound $|F(t, x) - F(t, y)| \le L |x - y|$ with $L \ge 0$. -/
theorem IsLocallyStateLipschitz.exists_bound_and_lipschitz_on_Icc {F : ℝ → ℝ → ℝ}
    (hF : IsLocallyStateLipschitz F) {a b R : ℝ} (hab : a ≤ b) (hR : 0 ≤ R) :
    ∃ M ≥ 0, ∃ L ≥ 0,
      (∀ t ∈ Icc a b, ∀ x ∈ Icc (-R) R, |F t x| ≤ M) ∧
        (∀ t ∈ Icc a b, ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, |F t x - F t y| ≤ L * |x - y|) := by
  let K : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (-R) R
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(a, 0), ⟨le_rfl, hab⟩, ⟨by linarith, hR⟩⟩
  obtain ⟨M₀, hM₀⟩ := hK_comp.exists_bound_of_continuousOn hF.1.continuousOn
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM_bound : ∀ t ∈ Icc a b, ∀ x ∈ Icc (-R) R, |F t x| ≤ M := fun t ht x hx ↦
    (hM₀ (t, x) ⟨ht, hx⟩).trans (le_max_left _ _)
  have hloc : ∀ p : ℝ × ℝ, ∃ r > 0, ∃ Lp : ℝ≥0,
      ∀ t x y, (t, x) ∈ ball p (2 * r) → (t, y) ∈ ball p (2 * r) → |F t x - F t y| ≤ Lp * |x - y| :=
    fun p ↦ by
      obtain ⟨U, hU, Lp, hLp⟩ := hF.2 p.1 p.2
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
      exact ⟨ε / 2, half_pos hε, Lp, fun t x y hx hy ↦
        hLp t x y (hball (by simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using hx))
          (hball (by simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using hy))⟩
  choose r hr_pos Lp hLp using hloc
  obtain ⟨S, _, hS_cov⟩ :=
    hK_comp.elim_nhds_subcover (fun p ↦ ball p (r p)) fun p _ ↦ ball_mem_nhds p (hr_pos p)
  have hS_ne : S.Nonempty := by
    rcases hK_ne with ⟨p₀, hp₀⟩
    obtain ⟨q, hqS, _⟩ := mem_iUnion₂.mp (hS_cov hp₀)
    exact ⟨q, hqS⟩
  let δ : ℝ := S.inf' hS_ne r
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hS_ne).mpr fun q _ ↦ hr_pos q
  let L₁ : ℝ := S.sup' hS_ne fun q ↦ (Lp q : ℝ)
  have hL₁_nn : 0 ≤ L₁ := by
    obtain ⟨q, hq⟩ := hS_ne
    exact (Lp q).2.trans (Finset.le_sup' (fun p ↦ (Lp p : ℝ)) hq)
  let L : ℝ := max L₁ (2 * M / δ)
  have hL_nn : 0 ≤ L := hL₁_nn.trans (le_max_left _ _)
  refine ⟨M, hM_nn, L, hL_nn, hM_bound, fun t ht x hx y hy ↦ ?_⟩
  rcases lt_or_ge |x - y| δ with hlt | hge
  · obtain ⟨q, hqS, hqx⟩ := mem_iUnion₂.mp (hS_cov (⟨ht, hx⟩ : (t, x) ∈ K))
    have hδ_le : δ ≤ r q := Finset.inf'_le r hqS
    have hxq2 : (t, x) ∈ ball q (2 * r q) :=
      mem_ball.mpr (lt_trans (mem_ball.mp hqx) (by linarith [hr_pos q]))
    have hyq2 : (t, y) ∈ ball q (2 * r q) := by
      rw [mem_ball]
      have hdyx : dist (t, y) (t, x) = |x - y| := by
        simp [Prod.dist_eq, Real.dist_eq, abs_sub_comm]
      linarith [dist_triangle (t, y) (t, x) q, mem_ball.mp hqx]
    have hqL : (Lp q : ℝ) ≤ L :=
      (Finset.le_sup' (fun p ↦ (Lp p : ℝ)) hqS).trans (le_max_left _ _)
    exact (hLp q t x y hxq2 hyq2).trans (mul_le_mul_of_nonneg_right hqL (abs_nonneg _))
  · calc |F t x - F t y|
      _ ≤ |F t x| + |F t y| := abs_sub _ _
      _ ≤ M + M := add_le_add (hM_bound t ht x hx) (hM_bound t ht y hy)
      _ = (2 * M / δ) * δ := by field_simp [hδ_pos.ne']; ring
      _ ≤ (2 * M / δ) * |x - y| := mul_le_mul_of_nonneg_left hge (by positivity)
      _ ≤ L * |x - y| := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

/-! ### Clamped vector field helpers on compact rectangles -/

/-- State-clamped extension of $F$ from $[a, b] \times [-R, R]$ to $\mathbb{R} \times \mathbb{R}$,
allowing application of `ODE.nonautFlow` without global Lipschitz assumptions. -/
noncomputable def clampScalarField (F : ℝ → ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) (R t x : ℝ) : ℝ :=
  F (projIcc a b hab t) (max (-R) (min R x))

lemma clampScalarField_eq_of_mem (F : ℝ → ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) {R t x : ℝ}
    (ht : t ∈ Icc a b) (hx : |x| ≤ R) : clampScalarField F hab R t x = F t x := by
  have hx' := abs_le.mp hx
  simp only [clampScalarField, projIcc_of_mem hab ht, min_eq_right hx'.2, max_eq_right hx'.1]

lemma continuous_clampScalarField {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F) {a b : ℝ}
    (hab : a ≤ b) (R : ℝ) : Continuous (uncurry (clampScalarField F hab R)) := by
  have ht : Continuous (fun p : ℝ × ℝ ↦ (projIcc a b hab p.1 : ℝ)) :=
    continuous_subtype_val.comp ((continuous_projIcc (h := hab)).comp continuous_fst)
  have hx : Continuous (fun p : ℝ × ℝ ↦ max (-R) (min R p.2)) :=
    continuous_const.max (continuous_const.min continuous_snd)
  exact hF.1.comp (ht.prodMk hx)

lemma clampScalarField_bounds {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F) {a b R : ℝ}
    (hab : a ≤ b) (hR : 0 ≤ R) :
    ∃ M ≥ 0, ∃ L ≥ 0,
      (∀ t x, |clampScalarField F hab R t x| ≤ M) ∧
        (∀ t x y, |clampScalarField F hab R t x - clampScalarField F hab R t y| ≤ L * |x - y|) := by
  obtain ⟨M, hM, L, hL, hMb, hLb⟩ := hF.exists_bound_and_lipschitz_on_Icc hab hR
  have hmem : ∀ z : ℝ, max (-R) (min R z) ∈ Icc (-R) R :=
    fun z ↦ ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hlip : ∀ x y : ℝ, |max (-R) (min R x) - max (-R) (min R y)| ≤ |x - y| := fun x y ↦ by
    have h1 : LipschitzWith 1 (fun z : ℝ ↦ max (-R) (min R z)) := by
      simpa only [sup_idem, zero_sup, Function.id_def] using
        (LipschitzWith.const (-R)).max ((LipschitzWith.const R).min LipschitzWith.id)
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using h1.dist_le_mul x y
  refine ⟨M, hM, L, hL, fun t x ↦ hMb _ (projIcc a b hab t).2 _ (hmem x),
    fun t x y ↦ ?_⟩
  exact (hLb _ (projIcc a b hab t).2 _ (hmem x) _ (hmem y)).trans
    (mul_le_mul_of_nonneg_left (hlip x y) hL)

lemma abs_nonautFlow_sub_le_bound {G : ℝ → ℝ → ℝ} {a b M L s t : ℝ} (x₀ : ℝ)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hG_cont : Continuous (uncurry G))
    (hG_bdd : ∀ τ x, |G τ x| ≤ M)
    (hG_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖G τ x - G τ y‖ ≤ L * ‖x - y‖) :
    |ODE.nonautFlow G a b s x₀ t - x₀| ≤ M * |t - s| := by
  let w := ODE.nonautFlow G a b s x₀
  have hw_eq := ODE.nonautFlow_eq_integral hs hG_cont.continuousOn hG_lip x₀ ht
  have hsub : w t - x₀ = ∫ σ in s..t, G σ (w σ) := by linarith
  rw [hsub, ← Real.norm_eq_abs]
  rcases le_total s t with hst | hts
  · calc ‖∫ σ in s..t, G σ (w σ)‖
      _ ≤ ∫ _ in s..t, M := intervalIntegral.norm_integral_le_of_norm_le hst
          (Eventually.of_forall fun σ _ ↦ by simpa only [Real.norm_eq_abs] using hG_bdd σ (w σ))
          intervalIntegrable_const
      _ = M * |t - s| := by simp [abs_of_nonneg (sub_nonneg.mpr hst), mul_comm]
  · rw [intervalIntegral.integral_symm, norm_neg]
    calc ‖∫ σ in t..s, G σ (w σ)‖
      _ ≤ ∫ _ in t..s, M := intervalIntegral.norm_integral_le_of_norm_le hts
          (Eventually.of_forall fun σ _ ↦ by simpa only [Real.norm_eq_abs] using hG_bdd σ (w σ))
          intervalIntegrable_const
      _ = M * |t - s| := by
        rw [intervalIntegral.integral_const, smul_eq_mul, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr hts), mul_comm]

/-! ### 2. Scalar IVP solutions, maximal existence interval, and maximal local flow -/

/-- A function $u : \mathbb{R} \to \mathbb{R}$ solves the scalar initial value problem
$\dot{x}(t) = F(t, x(t))$, $x(s) = x_0$ on $J \subseteq \mathbb{R}$ if $s \in J$, $u(s) = x_0$, and
$u$ has derivative $F(t, u(t))$ within $J$ at every $t \in J$. -/
@[expose]
def IsScalarIVPSolOn (F : ℝ → ℝ → ℝ) (s x₀ : ℝ) (J : Set ℝ) (u : ℝ → ℝ) : Prop :=
  s ∈ J ∧ u s = x₀ ∧ ∀ t ∈ J, HasDerivWithinAt u (F t (u t)) J t

lemma isScalarIVPSolOn_def :
    IsScalarIVPSolOn = fun F s x₀ J u ↦
      s ∈ J ∧ u s = x₀ ∧ ∀ t ∈ J, HasDerivWithinAt u (F t (u t)) J t := rfl

@[grind =]
lemma isScalarIVPSolOn_iff {F : ℝ → ℝ → ℝ} {s x₀ : ℝ} {J : Set ℝ} {u : ℝ → ℝ} :
    IsScalarIVPSolOn F s x₀ J u ↔
      s ∈ J ∧ u s = x₀ ∧ ∀ t ∈ J, HasDerivWithinAt u (F t (u t)) J t := Iff.rfl

/-- Continuity of an IVP solution $u$ on its domain $J$. -/
lemma IsScalarIVPSolOn.continuousOn {F : ℝ → ℝ → ℝ} {s x₀ : ℝ} {J : Set ℝ} {u : ℝ → ℝ}
    (hu : IsScalarIVPSolOn F s x₀ J u) : ContinuousOn u J :=
  fun t ht ↦ (hu.2.2 t ht).continuousWithinAt

/-- Interior `HasDerivAt` of an IVP solution when $J \in \mathcal{N}(t)$. -/
lemma IsScalarIVPSolOn.hasDerivAt {F : ℝ → ℝ → ℝ} {s x₀ t : ℝ} {J : Set ℝ} {u : ℝ → ℝ}
    (hu : IsScalarIVPSolOn F s x₀ J u) (ht : t ∈ J) (hJ : J ∈ 𝓝 t) :
    HasDerivAt u (F t (u t)) t :=
  (hu.2.2 t ht).hasDerivAt hJ

/-- `HasDerivAt` of an IVP solution on an open set $J$. -/
lemma IsScalarIVPSolOn.hasDerivAt_of_isOpen {F : ℝ → ℝ → ℝ} {s x₀ t : ℝ} {J : Set ℝ} {u : ℝ → ℝ}
    (hu : IsScalarIVPSolOn F s x₀ J u) (hJ : IsOpen J) (ht : t ∈ J) :
    HasDerivAt u (F t (u t)) t :=
  hu.hasDerivAt ht (hJ.mem_nhds ht)

/-- Restriction of an IVP solution to a subset $J' \subseteq J$ containing $s$. -/
lemma IsScalarIVPSolOn.mono {F : ℝ → ℝ → ℝ} {s x₀ : ℝ} {J J' : Set ℝ} {u : ℝ → ℝ}
    (hu : IsScalarIVPSolOn F s x₀ J u) (hsub : J' ⊆ J) (hs : s ∈ J') :
    IsScalarIVPSolOn F s x₀ J' u :=
  ⟨hs, hu.2.1, fun t ht ↦ (hu.2.2 t (hsub ht)).mono hsub⟩

/-- Time reversal $t \mapsto u(-t)$ maps solutions of $\dot{x} = F(t, x)$ on $J$ to solutions of
$\dot{y} = -F(-t, y)$ on $\{t \mid -t \in J\}$. -/
theorem IsScalarIVPSolOn.timeRev {F : ℝ → ℝ → ℝ} {s x₀ : ℝ} {J : Set ℝ} {u : ℝ → ℝ}
    (hu : IsScalarIVPSolOn F s x₀ J u) :
    IsScalarIVPSolOn (fun t x ↦ -F (-t) x) (-s) x₀ ((fun t ↦ -t) ⁻¹' J) (fun t ↦ u (-t)) := by
  refine ⟨by simpa using hu.1, by simpa using hu.2.1, fun t ht ↦ ?_⟩
  have hd := (hu.2.2 (-t) ht).comp t (hasDerivAt_id t).neg.hasDerivWithinAt
    (fun τ hτ ↦ mem_preimage.mp hτ)
  simpa only [Function.comp_def, smul_eq_mul, mul_neg, mul_one, neg_mul] using hd

/-- State negation $t \mapsto -u(t)$ maps solutions of $\dot{x} = F(t, x)$ to solutions of
$\dot{y} = -F(t, -y)$ on $J$. -/
theorem IsScalarIVPSolOn.stateRev {F : ℝ → ℝ → ℝ} {s x₀ : ℝ} {J : Set ℝ} {u : ℝ → ℝ}
    (hu : IsScalarIVPSolOn F s x₀ J u) :
    IsScalarIVPSolOn (fun t x ↦ -F t (-x)) s (-x₀) J (fun t ↦ -u t) := by
  refine ⟨hu.1, neg_inj.mpr (by simpa using hu.2.1), fun t ht ↦ ?_⟩
  have hd : HasDerivWithinAt (fun τ ↦ -u τ) (-F t (u t)) J t := (hu.2.2 t ht).neg
  simpa only [neg_neg] using hd

/-- Combined time and state reversal $t \mapsto -u(-t)$ maps solutions of $\dot{x} = F(t, x)$ on
$J$ to solutions of $\dot{y} = -F(-t, -y)$ on $\{t \mid -t \in J\}$. -/
theorem IsScalarIVPSolOn.timeStateRev {F : ℝ → ℝ → ℝ} {s x₀ : ℝ} {J : Set ℝ} {u : ℝ → ℝ}
    (hu : IsScalarIVPSolOn F s x₀ J u) :
    IsScalarIVPSolOn (fun t x ↦ F (-t) (-x)) (-s) (-x₀) ((fun t ↦ -t) ⁻¹' J)
      (fun t ↦ -u (-t)) := by
  have h1 := hu.timeRev.stateRev
  simpa only [neg_neg] using h1

/-- The **maximal existence interval** $I(s, x_0) \subseteq \mathbb{R}$ of $\dot{x} = F(t, x)$,
$x(s) = x_0$, defined as the union of all open order-connected intervals $J$ on which the initial
value problem admits a solution. -/
def scalarMaxInterval (F : ℝ → ℝ → ℝ) (s x₀ : ℝ) : Set ℝ :=
  ⋃₀ {J : Set ℝ | IsOpen J ∧ J.OrdConnected ∧ ∃ u, IsScalarIVPSolOn F s x₀ J u}

lemma scalarMaxInterval_def (F : ℝ → ℝ → ℝ) (s x₀ : ℝ) :
    scalarMaxInterval F s x₀ =
      ⋃₀ {J : Set ℝ | IsOpen J ∧ J.OrdConnected ∧ ∃ u, IsScalarIVPSolOn F s x₀ J u} := by rfl

lemma mem_scalarMaxInterval_iff {F : ℝ → ℝ → ℝ} {t s x₀ : ℝ} :
    t ∈ scalarMaxInterval F s x₀ ↔
      ∃ J u, IsOpen J ∧ J.OrdConnected ∧ IsScalarIVPSolOn F s x₀ J u ∧ t ∈ J := by
  simp only [scalarMaxInterval, mem_sUnion, mem_ofPred_eq]
  exact ⟨fun ⟨J, ⟨hJo, hJord, u, hu⟩, ht⟩ ↦ ⟨J, u, hJo, hJord, hu, ht⟩,
    fun ⟨J, u, hJo, hJord, hu, ht⟩ ↦ ⟨J, ⟨hJo, hJord, u, hu⟩, ht⟩⟩

/-- Every open order-connected solution interval $J$ is contained in
`PaperLib.Dynamics.scalarMaxInterval F s x₀`. -/
theorem subset_scalarMaxInterval_of_isOpen {F : ℝ → ℝ → ℝ} {s x₀ : ℝ} {J : Set ℝ} {u : ℝ → ℝ}
    (hJ_open : IsOpen J) (hJ_ord : J.OrdConnected) (hu : IsScalarIVPSolOn F s x₀ J u) :
    J ⊆ scalarMaxInterval F s x₀ :=
  fun _ ht ↦ mem_scalarMaxInterval_iff.mpr ⟨J, u, hJ_open, hJ_ord, hu, ht⟩

/-- `PaperLib.Dynamics.scalarMaxInterval F s x₀` is always open in $\mathbb{R}$. -/
theorem isOpen_scalarMaxInterval (F : ℝ → ℝ → ℝ) (s x₀ : ℝ) :
    IsOpen (scalarMaxInterval F s x₀) :=
  isOpen_sUnion fun _ hJ ↦ hJ.1

/-- `PaperLib.Dynamics.scalarMaxInterval F s x₀` is always order-connected (an interval in
$\mathbb{R}$). -/
theorem ordConnected_scalarMaxInterval (F : ℝ → ℝ → ℝ) (s x₀ : ℝ) :
    (scalarMaxInterval F s x₀).OrdConnected := by
  refine ⟨fun x hx y hy z hz ↦ ?_⟩
  obtain ⟨J₁, u₁, hJ₁o, hJ₁ord, hu₁, hx₁⟩ := mem_scalarMaxInterval_iff.mp hx
  obtain ⟨J₂, u₂, hJ₂o, hJ₂ord, hu₂, hy₂⟩ := mem_scalarMaxInterval_iff.mp hy
  rcases le_total z s with hzs | hsz
  · exact subset_scalarMaxInterval_of_isOpen hJ₁o hJ₁ord hu₁ (hJ₁ord.out hx₁ hu₁.1 ⟨hz.1, hzs⟩)
  · exact subset_scalarMaxInterval_of_isOpen hJ₂o hJ₂ord hu₂ (hJ₂ord.out hu₂.1 hy₂ ⟨hsz, hz.2⟩)

/-- Lower (backward) blow-up endpoint $t^-(s, x_0) = \inf I(s, x_0) \in [-\infty, +\infty]$. -/
noncomputable def scalarBlowupNeg (F : ℝ → ℝ → ℝ) (s x₀ : ℝ) : EReal :=
  sInf ((↑) '' scalarMaxInterval F s x₀)

lemma scalarBlowupNeg_def (F : ℝ → ℝ → ℝ) (s x₀ : ℝ) :
    scalarBlowupNeg F s x₀ = sInf ((↑) '' scalarMaxInterval F s x₀) := by rfl

/-- Upper (forward) blow-up endpoint $t^+(s, x_0) = \sup I(s, x_0) \in [-\infty, +\infty]$. -/
noncomputable def scalarBlowupPos (F : ℝ → ℝ → ℝ) (s x₀ : ℝ) : EReal :=
  sSup ((↑) '' scalarMaxInterval F s x₀)

lemma scalarBlowupPos_def (F : ℝ → ℝ → ℝ) (s x₀ : ℝ) :
    scalarBlowupPos F s x₀ = sSup ((↑) '' scalarMaxInterval F s x₀) := by rfl

/-- Representation of `PaperLib.Dynamics.scalarMaxInterval F s x₀` as the open interval between
`PaperLib.Dynamics.scalarBlowupNeg F s x₀` and `PaperLib.Dynamics.scalarBlowupPos F s x₀` in
`EReal`. -/
theorem scalarMaxInterval_eq_Ioo_ereal (F : ℝ → ℝ → ℝ) (s x₀ : ℝ) :
    scalarMaxInterval F s x₀ =
      {t : ℝ | scalarBlowupNeg F s x₀ < (t : EReal) ∧ (t : EReal) < scalarBlowupPos F s x₀} := by
  ext t
  simp only [mem_ofPred_eq, scalarBlowupNeg, scalarBlowupPos]
  constructor
  · intro ht
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_scalarMaxInterval F s x₀) t ht
    have ht_neg : t - δ / 2 ∈ scalarMaxInterval F s x₀ :=
      hball (mem_ball.mpr (by rw [Real.dist_eq]; ring_nf; rw [abs_of_neg (by linarith)]; linarith))
    have ht_pos : t + δ / 2 ∈ scalarMaxInterval F s x₀ :=
      hball (mem_ball.mpr (by rw [Real.dist_eq]; ring_nf; rw [abs_of_pos (by linarith)]; linarith))
    exact ⟨lt_of_le_of_lt (sInf_le ⟨t - δ / 2, ht_neg, rfl⟩)
        (EReal.coe_lt_coe_iff.mpr (by linarith)),
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith))
        (le_sSup ⟨t + δ / 2, ht_pos, rfl⟩)⟩
  · rintro ⟨h_lo, h_hi⟩
    obtain ⟨_, ⟨a, ha, rfl⟩, hat⟩ := sInf_lt_iff.mp h_lo
    obtain ⟨_, ⟨b, hb, rfl⟩, htb⟩ := lt_sSup_iff.mp h_hi
    exact (ordConnected_scalarMaxInterval F s x₀).out ha hb
      ⟨(EReal.coe_lt_coe_iff.mp hat).le, (EReal.coe_lt_coe_iff.mp htb).le⟩

/-- The open three-parameter **scalar flow domain**
$\mathcal{D}_F = \{(t, s, x_0) \in \mathbb{R}^3 \mid t \in I(s, x_0)\}$. -/
def scalarFlowDomain (F : ℝ → ℝ → ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ scalarMaxInterval F p.2.1 p.2.2}

lemma scalarFlowDomain_def (F : ℝ → ℝ → ℝ) :
    scalarFlowDomain F = {p | p.1 ∈ scalarMaxInterval F p.2.1 p.2.2} := by rfl

@[simp, grind =]
lemma mem_scalarFlowDomain_iff {F : ℝ → ℝ → ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ scalarFlowDomain F ↔ p.1 ∈ scalarMaxInterval F p.2.1 p.2.2 := by rfl

/-- The **canonical maximal local flow** $x(t, s; x_0)$ of $\dot{x} = F(t, x)$, evaluating at
$t \in I(s, x_0)$ any open-interval IVP solution containing $t$ and defaulting to $x_0$ outside
$I(s, x_0)$. -/
noncomputable def scalarMaxFlow (F : ℝ → ℝ → ℝ) (t s x₀ : ℝ) : ℝ :=
  @dite _ (∃ J u, IsOpen J ∧ J.OrdConnected ∧ IsScalarIVPSolOn F s x₀ J u ∧ t ∈ J)
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose (Classical.choose_spec h) t)
    (fun _ ↦ x₀)

lemma scalarMaxFlow_def (F : ℝ → ℝ → ℝ) (t s x₀ : ℝ) :
    scalarMaxFlow F t s x₀ =
      @dite _ (∃ J u, IsOpen J ∧ J.OrdConnected ∧ IsScalarIVPSolOn F s x₀ J u ∧ t ∈ J)
        (Classical.propDecidable _)
        (fun h ↦ Classical.choose (Classical.choose_spec h) t)
        (fun _ ↦ x₀) := by rfl

/-- At $t = s$, `PaperLib.Dynamics.scalarMaxFlow F s s x₀ = x₀` unconditionally. -/
@[simp, grind =]
theorem scalarMaxFlow_self (F : ℝ → ℝ → ℝ) (s x₀ : ℝ) : scalarMaxFlow F s s x₀ = x₀ := by
  rw [scalarMaxFlow_def]
  split_ifs with h
  · exact (Classical.choose_spec (Classical.choose_spec h)).2.2.1.2.1
  · rfl

/-! ### 3. Existence, uniqueness, cocycle, symmetries, continuity, and order preservation -/

section FlowProperties

/-- Uniqueness of IVP solutions on any order-connected interval $J$ under
`PaperLib.Dynamics.IsLocallyStateLipschitz`. -/
private lemma eqOn_of_isScalarIVPSolOn {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F)
    {s x₀ : ℝ} {J : Set ℝ} (hJ : J.OrdConnected) {u₁ u₂ : ℝ → ℝ}
    (hu₁ : IsScalarIVPSolOn F s x₀ J u₁) (hu₂ : IsScalarIVPSolOn F s x₀ J u₂) :
    EqOn u₁ u₂ J := by
  intro t ht
  let a := min s t
  let b := max s t
  have hab : a ≤ b := (min_le_left s t).trans (le_max_left s t)
  have hs_mem : s ∈ Icc a b := ⟨min_le_left s t, le_max_left s t⟩
  have ht_mem : t ∈ Icc a b := ⟨min_le_right s t, le_max_right s t⟩
  have hsub : Icc a b ⊆ J := hJ.uIcc_subset hu₁.1 ht
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (hu₁.continuousOn.mono hsub)
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (hu₂.continuousOn.mono hsub)
  let R := max (max R₁ R₂) 0
  have hR : 0 ≤ R := le_max_right _ _
  obtain ⟨_, _, L, _, _, hLip⟩ := clampScalarField_bounds hF hab hR
  have hG_cont := (continuous_clampScalarField hF hab R).continuousOn (s := Icc a b ×ˢ univ)
  have hG_lip : ∀ τ ∈ Icc a b, ∀ x y,
      ‖clampScalarField F hab R τ x - clampScalarField F hab R τ y‖ ≤ L * ‖x - y‖ :=
    fun τ _ x y ↦ by simpa only [Real.norm_eq_abs] using hLip τ x y
  have hsol₁ := ODE.eq_nonautFlow_of_hasDerivWithinAt hs_mem hG_cont hG_lip
    (hu₁.continuousOn.mono hsub) hu₁.2.1 (fun τ hτ ↦ by
      have hb₁ : |u₁ τ| ≤ R := (hR₁ τ hτ).trans ((le_max_left _ _).trans (le_max_left _ _))
      rw [clampScalarField_eq_of_mem F hab hτ hb₁]
      exact (hu₁.2.2 τ (hsub hτ)).mono hsub) ht_mem
  have hsol₂ := ODE.eq_nonautFlow_of_hasDerivWithinAt hs_mem hG_cont hG_lip
    (hu₂.continuousOn.mono hsub) hu₂.2.1 (fun τ hτ ↦ by
      have hb₂ : |u₂ τ| ≤ R := (hR₂ τ hτ).trans ((le_max_right _ _).trans (le_max_left _ _))
      rw [clampScalarField_eq_of_mem F hab hτ hb₂]
      exact (hu₂.2.2 τ (hsub hτ)).mono hsub) ht_mem
  exact hsol₁.trans hsol₂.symm

/-- Two-sided local Picard–Lindelöf existence: $s \in I(s, x_0)$ whenever $F$ is locally
state-Lipschitz. -/
theorem mem_scalarMaxInterval_self {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F)
    (s x₀ : ℝ) : s ∈ scalarMaxInterval F s x₀ := by
  have hab : s - 1 ≤ s + 1 := by linarith
  let R : ℝ := |x₀| + 1
  have hR : 0 ≤ R := by positivity
  obtain ⟨M, hM, L, _, hMb, hLb⟩ := clampScalarField_bounds hF hab hR
  have hG_cont := continuous_clampScalarField hF hab R
  have hG_lip : ∀ τ ∈ Icc (s - 1) (s + 1), ∀ x y,
      ‖clampScalarField F hab R τ x - clampScalarField F hab R τ y‖ ≤ L * ‖x - y‖ :=
    fun τ _ x y ↦ by simpa only [Real.norm_eq_abs] using hLb τ x y
  have hs_mem : s ∈ Icc (s - 1) (s + 1) := ⟨by linarith, by linarith⟩
  let w := ODE.nonautFlow (clampScalarField F hab R) (s - 1) (s + 1) s x₀
  let h : ℝ := min (1 / 2) (1 / (2 * (M + 1)))
  have hh_pos : 0 < h := lt_min (by norm_num) (by positivity)
  have hJ_sub : Ioo (s - h) (s + h) ⊆ Ioo (s - 1) (s + 1) := fun t ht ↦
    ⟨by linarith [ht.1, min_le_left (1 / 2 : ℝ) (1 / (2 * (M + 1)))],
     by linarith [ht.2, min_le_left (1 / 2 : ℝ) (1 / (2 * (M + 1)))]⟩
  have hsol : IsScalarIVPSolOn F s x₀ (Ioo (s - h) (s + h)) w := by
    refine ⟨⟨by linarith, by linarith⟩, ODE.nonautFlow_init _ hs_mem x₀, fun t ht ↦ ?_⟩
    have ht_Ioo := hJ_sub ht
    have ht_Icc := Ioo_subset_Icc_self ht_Ioo
    have hts : |t - s| ≤ h := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hdiff := abs_nonautFlow_sub_le_bound x₀ hs_mem ht_Icc hG_cont hMb hG_lip
    have hMh : M * |t - s| ≤ 1 := by
      calc M * |t - s| ≤ M * h := mul_le_mul_of_nonneg_left hts hM
        _ ≤ (M + 1) * (1 / (2 * (M + 1))) :=
          mul_le_mul (by linarith) (min_le_right _ _) (by positivity) (by positivity)
        _ = 1 / 2 := by field_simp
        _ ≤ 1 := by norm_num
    have hw_R : |w t| ≤ R := by linarith [abs_sub_abs_le_abs_sub (w t) x₀]
    have hd := ODE.hasDerivAt_nonautFlow hs_mem hG_cont.continuousOn hG_lip x₀ ht_Ioo
    rw [clampScalarField_eq_of_mem F hab ht_Icc hw_R] at hd
    exact hd.hasDerivWithinAt
  exact subset_scalarMaxInterval_of_isOpen isOpen_Ioo ordConnected_Ioo hsol
    ⟨by linarith, by linarith⟩

/-- Strict inequality $t^-(s, x_0) < s$ under `PaperLib.Dynamics.IsLocallyStateLipschitz`. -/
theorem scalarBlowupNeg_lt_self {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F) (s x₀ : ℝ) :
    scalarBlowupNeg F s x₀ < (s : EReal) := by
  have hs := mem_scalarMaxInterval_self hF s x₀
  rw [scalarMaxInterval_eq_Ioo_ereal] at hs
  exact hs.1

/-- Strict inequality $s < t^+(s, x_0)$ under `PaperLib.Dynamics.IsLocallyStateLipschitz`. -/
theorem self_lt_scalarBlowupPos {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F) (s x₀ : ℝ) :
    (s : EReal) < scalarBlowupPos F s x₀ := by
  have hs := mem_scalarMaxInterval_self hF s x₀
  rw [scalarMaxInterval_eq_Ioo_ereal] at hs
  exact hs.2

/-- Every solution $u$ of the IVP on an order-connected set $J$ coincides with
`PaperLib.Dynamics.scalarMaxFlow F · s x₀` on $J \cap I(s, x_0)$. -/
theorem eq_scalarMaxFlow_of_isScalarIVPSolOn {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F)
    {s x₀ : ℝ} {J : Set ℝ} {u : ℝ → ℝ} (hJ : J.OrdConnected) (hu : IsScalarIVPSolOn F s x₀ J u) :
    ∀ t ∈ J ∩ scalarMaxInterval F s x₀, u t = scalarMaxFlow F t s x₀ := by
  rintro t ⟨htJ, htI⟩
  have hex : ∃ J' u', IsOpen J' ∧ J'.OrdConnected ∧ IsScalarIVPSolOn F s x₀ J' u' ∧ t ∈ J' :=
    mem_scalarMaxInterval_iff.mp htI
  rw [scalarMaxFlow_def, dite_eq_left hex]
  set J' := Classical.choose hex
  set u' := Classical.choose (Classical.choose_spec hex)
  obtain ⟨_, hJ'ord, hu', htJ'⟩ := Classical.choose_spec (Classical.choose_spec hex)
  have h_inter : (J ∩ J').OrdConnected := hJ.inter hJ'ord
  have hs_inter : s ∈ J ∩ J' := ⟨hu.1, hu'.1⟩
  exact eqOn_of_isScalarIVPSolOn hF h_inter (hu.mono inter_subset_left hs_inter)
    (hu'.mono inter_subset_right hs_inter) ⟨htJ, htJ'⟩

/-- Pointwise derivative $\partial_t x(t, s; x_0) = F(t, x(t, s; x_0))$ at every
$t \in I(s, x_0)$. -/
theorem hasDerivAt_scalarMaxFlow {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F) {t s x₀ : ℝ}
    (ht : t ∈ scalarMaxInterval F s x₀) :
    HasDerivAt (fun τ ↦ scalarMaxFlow F τ s x₀) (F t (scalarMaxFlow F t s x₀)) t := by
  obtain ⟨J, u, hJo, hJord, hu, htJ⟩ := mem_scalarMaxInterval_iff.mp ht
  have heq : ∀ τ ∈ J, u τ = scalarMaxFlow F τ s x₀ := fun τ hτ ↦
    eq_scalarMaxFlow_of_isScalarIVPSolOn hF hJord hu τ
      ⟨hτ, subset_scalarMaxInterval_of_isOpen hJo hJord hu hτ⟩
  rw [← heq t htJ]
  refine (hu.hasDerivAt_of_isOpen hJo htJ).congr_of_eventuallyEq ?_
  filter_upwards [hJo.mem_nhds htJ] with τ hτ
  exact (heq τ hτ).symm

/-- `t ↦ scalarMaxFlow F t s x₀` solves the initial value problem on the maximal existence
interval `scalarMaxInterval F s x₀`. -/
theorem isScalarIVPSolOn_scalarMaxFlow {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F)
    (s x₀ : ℝ) :
    IsScalarIVPSolOn F s x₀ (scalarMaxInterval F s x₀) (fun t ↦ scalarMaxFlow F t s x₀) :=
  ⟨mem_scalarMaxInterval_self hF s x₀, scalarMaxFlow_self F s x₀,
    fun _ ht ↦ (hasDerivAt_scalarMaxFlow hF ht).hasDerivWithinAt⟩

/-- Time continuity of `t ↦ scalarMaxFlow F t s x₀` on `scalarMaxInterval F s x₀`. -/
theorem continuousOn_scalarMaxFlow_time {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F)
    (s x₀ : ℝ) : ContinuousOn (fun t ↦ scalarMaxFlow F t s x₀) (scalarMaxInterval F s x₀) :=
  (isScalarIVPSolOn_scalarMaxFlow hF s x₀).continuousOn

/-- Any solution of the IVP on a compact interval $[a, b]$ containing $s$ extends to an open
interval around $[a, b]$, so $[a, b] \subseteq I(s, x_0)$ and $u$ coincides with
`PaperLib.Dynamics.scalarMaxFlow` on $[a, b]$. -/
theorem Icc_subset_scalarMaxInterval_of_isScalarIVPSolOn {F : ℝ → ℝ → ℝ}
    (hF : IsLocallyStateLipschitz F) {a b s x₀ : ℝ} {u : ℝ → ℝ}
    (hu : IsScalarIVPSolOn F s x₀ (Icc a b) u) :
    Icc a b ⊆ scalarMaxInterval F s x₀ ∧ ∀ t ∈ Icc a b, u t = scalarMaxFlow F t s x₀ := by
  have hab : a ≤ b := hu.1.1.trans hu.1.2
  have hab' : a - 1 ≤ b + 1 := by linarith
  obtain ⟨R₀, hR₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.continuousOn
  let R : ℝ := max R₀ 0 + 1
  have hR : 0 ≤ R := by positivity
  obtain ⟨M, hM, L, _, hMb, hLb⟩ := clampScalarField_bounds hF hab' hR
  have hG_cont := continuous_clampScalarField hF hab' R
  have hG_lip : ∀ τ ∈ Icc (a - 1) (b + 1), ∀ x y,
      ‖clampScalarField F hab' R τ x - clampScalarField F hab' R τ y‖ ≤ L * ‖x - y‖ :=
    fun τ _ x y ↦ by simpa only [Real.norm_eq_abs] using hLb τ x y
  have hsub_big : Icc a b ⊆ Icc (a - 1) (b + 1) := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hs_big : s ∈ Icc (a - 1) (b + 1) := hsub_big hu.1
  let w := ODE.nonautFlow (clampScalarField F hab' R) (a - 1) (b + 1) s x₀
  have hu_eq_w : EqOn u w (Icc a b) := fun t ht ↦ by
    have h1 := ODE.eq_nonautFlow_of_hasDerivWithinAt (a := a) (b := b) hu.1
      (hG_cont.continuousOn.mono (prod_mono_left hsub_big)) (fun τ hτ ↦ hG_lip τ (hsub_big hτ))
      hu.continuousOn hu.2.1 (fun τ hτ ↦ by
        have hb₀ : |u τ| ≤ R := by
          have hτ₀ := hR₀ τ hτ
          rw [Real.norm_eq_abs] at hτ₀
          linarith [le_max_left R₀ 0]
        rw [clampScalarField_eq_of_mem F hab' (hsub_big hτ) hb₀]
        exact hu.2.2 τ hτ) ht
    have h2 := ODE.eq_nonautFlow_of_hasDerivWithinAt (a := a) (b := b) hu.1
      (hG_cont.continuousOn.mono (prod_mono_left hsub_big)) (fun τ hτ ↦ hG_lip τ (hsub_big hτ))
      ((ODE.continuousOn_nonautFlow hs_big hG_cont.continuousOn hG_lip x₀).mono hsub_big)
      (ODE.nonautFlow_init _ hs_big x₀) (fun τ hτ ↦
        (ODE.hasDerivWithinAt_nonautFlow hs_big hG_cont.continuousOn hG_lip x₀ (hsub_big hτ)).mono
          hsub_big) ht
    exact h1.trans h2.symm
  let h : ℝ := min (1 / 2) (1 / (2 * (M + 1)))
  have hh_pos : 0 < h := lt_min (by norm_num) (by positivity)
  have hJ_sub : Ioo (a - h) (b + h) ⊆ Ioo (a - 1) (b + 1) := fun t ht ↦
    ⟨by linarith [ht.1, min_le_left (1 / 2 : ℝ) (1 / (2 * (M + 1)))],
     by linarith [ht.2, min_le_left (1 / 2 : ℝ) (1 / (2 * (M + 1)))]⟩
  have hMh_le : ∀ d : ℝ, d ≤ h → 0 ≤ d → M * d ≤ 1 := fun d hd _ ↦ by
    calc M * d ≤ M * h := mul_le_mul_of_nonneg_left hd hM
      _ ≤ (M + 1) * (1 / (2 * (M + 1))) :=
        mul_le_mul (by linarith) (min_le_right _ _) (by positivity) (by positivity)
      _ = 1 / 2 := by field_simp
      _ ≤ 1 := by norm_num
  have hw_sol : IsScalarIVPSolOn F s x₀ (Ioo (a - h) (b + h)) w := by
    refine ⟨⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩, ODE.nonautFlow_init _ hs_big x₀,
      fun t ht ↦ ?_⟩
    have ht_Ioo := hJ_sub ht
    have ht_Icc := Ioo_subset_Icc_self ht_Ioo
    have hw_R : |w t| ≤ R := by
      rcases lt_or_ge t a with hta | hat
      · have ha_big : a ∈ Icc (a - 1) (b + 1) := hsub_big ⟨le_rfl, hab⟩
        have hcomp := ODE.nonautFlow_comp hs_big ha_big ht_Icc hG_cont.continuousOn hG_lip x₀
        have hd := abs_nonautFlow_sub_le_bound (w a) ha_big ht_Icc hG_cont hMb hG_lip
        rw [hcomp, ← hu_eq_w ⟨le_rfl, hab⟩] at hd
        have hta' : |t - a| ≤ h := abs_le.mpr ⟨by linarith [ht.1], by linarith⟩
        have hMh := hMh_le |t - a| hta' (abs_nonneg _)
        have hRa := hR₀ a ⟨le_rfl, hab⟩
        rw [Real.norm_eq_abs] at hRa
        linarith [abs_sub_abs_le_abs_sub (w t) (u a), le_max_left R₀ 0]
      · rcases le_or_gt t b with htb | hbt
        · rw [← hu_eq_w ⟨hat, htb⟩]
          have hRt := hR₀ t ⟨hat, htb⟩
          rw [Real.norm_eq_abs] at hRt
          linarith [le_max_left R₀ 0]
        · have hb_big : b ∈ Icc (a - 1) (b + 1) := hsub_big ⟨hab, le_rfl⟩
          have hcomp := ODE.nonautFlow_comp hs_big hb_big ht_Icc hG_cont.continuousOn hG_lip x₀
          have hd := abs_nonautFlow_sub_le_bound (w b) hb_big ht_Icc hG_cont hMb hG_lip
          rw [hcomp, ← hu_eq_w ⟨hab, le_rfl⟩] at hd
          have htb' : |t - b| ≤ h := abs_le.mpr ⟨by linarith, by linarith [ht.2]⟩
          have hMh := hMh_le |t - b| htb' (abs_nonneg _)
          have hRb := hR₀ b ⟨hab, le_rfl⟩
          rw [Real.norm_eq_abs] at hRb
          linarith [abs_sub_abs_le_abs_sub (w t) (u b), le_max_left R₀ 0]
    have hd := ODE.hasDerivAt_nonautFlow hs_big hG_cont.continuousOn hG_lip x₀ ht_Ioo
    rw [clampScalarField_eq_of_mem F hab' ht_Icc hw_R] at hd
    exact hd.hasDerivWithinAt
  have hsub_max : Icc a b ⊆ scalarMaxInterval F s x₀ := fun t ht ↦
    subset_scalarMaxInterval_of_isOpen isOpen_Ioo ordConnected_Ioo hw_sol
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact ⟨hsub_max, fun t ht ↦
    eq_scalarMaxFlow_of_isScalarIVPSolOn hF ordConnected_Icc hu t ⟨ht, hsub_max ht⟩⟩

/-- Global solution characterization: if $u : \mathbb{R} \to \mathbb{R}$ satisfies
$u'(t) = F(t, u(t))$ everywhere on $\mathbb{R}$, then $I(s, u(s)) = \mathbb{R}$ and
$x(t, s; u(s)) = u(t)$ for all $t \in \mathbb{R}$. -/
theorem scalarMaxFlow_of_hasDerivAt {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F) {u : ℝ → ℝ}
    (hu : ∀ t, HasDerivAt u (F t (u t)) t) (s : ℝ) :
    scalarMaxInterval F s (u s) = univ ∧ ∀ t, scalarMaxFlow F t s (u s) = u t := by
  have hsol : IsScalarIVPSolOn F s (u s) univ u :=
    ⟨mem_univ s, rfl, fun t _ ↦ (hu t).hasDerivWithinAt⟩
  have huniv : scalarMaxInterval F s (u s) = univ :=
    univ_subset_iff.mp (subset_scalarMaxInterval_of_isOpen isOpen_univ ordConnected_univ hsol)
  exact ⟨huniv, fun t ↦ (eq_scalarMaxFlow_of_isScalarIVPSolOn hF ordConnected_univ hsol t
    ⟨mem_univ t, huniv ▸ mem_univ t⟩).symm⟩

/-- **Maximal-interval invariance along orbits**: for every $\tau \in I(s, x_0)$,
$I(\tau, x(\tau, s; x_0)) = I(s, x_0)$. -/
theorem scalarMaxInterval_step {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F) {τ s x₀ : ℝ}
    (hτ : τ ∈ scalarMaxInterval F s x₀) :
    scalarMaxInterval F τ (scalarMaxFlow F τ s x₀) = scalarMaxInterval F s x₀ := by
  have hsol₁ : IsScalarIVPSolOn F τ (scalarMaxFlow F τ s x₀) (scalarMaxInterval F s x₀)
      (fun t ↦ scalarMaxFlow F t s x₀) :=
    ⟨hτ, rfl, fun _ ht ↦ (hasDerivAt_scalarMaxFlow hF ht).hasDerivWithinAt⟩
  have hsub₁ : scalarMaxInterval F s x₀ ⊆ scalarMaxInterval F τ (scalarMaxFlow F τ s x₀) :=
    subset_scalarMaxInterval_of_isOpen (isOpen_scalarMaxInterval F s x₀)
      (ordConnected_scalarMaxInterval F s x₀) hsol₁
  have hs_mem : s ∈ scalarMaxInterval F τ (scalarMaxFlow F τ s x₀) :=
    hsub₁ (mem_scalarMaxInterval_self hF s x₀)
  have heq_s : scalarMaxFlow F s τ (scalarMaxFlow F τ s x₀) = x₀ := by
    have h := eq_scalarMaxFlow_of_isScalarIVPSolOn hF (ordConnected_scalarMaxInterval F s x₀)
      hsol₁ s ⟨mem_scalarMaxInterval_self hF s x₀, hs_mem⟩
    simpa only [scalarMaxFlow_self] using h.symm
  have hsol₂ : IsScalarIVPSolOn F s x₀ (scalarMaxInterval F τ (scalarMaxFlow F τ s x₀))
      (fun t ↦ scalarMaxFlow F t τ (scalarMaxFlow F τ s x₀)) :=
    ⟨hs_mem, heq_s, fun _ ht ↦ (hasDerivAt_scalarMaxFlow hF ht).hasDerivWithinAt⟩
  exact Subset.antisymm
    (subset_scalarMaxInterval_of_isOpen (isOpen_scalarMaxInterval _ _ _)
      (ordConnected_scalarMaxInterval _ _ _) hsol₂) hsub₁

/-- **Two-sided cocycle identity**: for $\tau \in I(s, x_0)$ and $t \in I(s, x_0)$,
$x(t, \tau; x(\tau, s; x_0)) = x(t, s; x_0)$. -/
theorem scalarMaxFlow_comp {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F) {t τ s x₀ : ℝ}
    (hτ : τ ∈ scalarMaxInterval F s x₀) (ht : t ∈ scalarMaxInterval F s x₀) :
    scalarMaxFlow F t τ (scalarMaxFlow F τ s x₀) = scalarMaxFlow F t s x₀ := by
  have hsol : IsScalarIVPSolOn F τ (scalarMaxFlow F τ s x₀) (scalarMaxInterval F s x₀)
      (fun r ↦ scalarMaxFlow F r s x₀) :=
    ⟨hτ, rfl, fun _ hr ↦ (hasDerivAt_scalarMaxFlow hF hr).hasDerivWithinAt⟩
  exact (eq_scalarMaxFlow_of_isScalarIVPSolOn hF (ordConnected_scalarMaxInterval F s x₀) hsol t
    ⟨ht, (scalarMaxInterval_step hF hτ).symm ▸ ht⟩).symm

/-- Time-reversal identity for `PaperLib.Dynamics.scalarMaxInterval` under
$(t, x) \mapsto -F(-t, x)$. -/
theorem scalarMaxInterval_timeRev (F : ℝ → ℝ → ℝ) (s x₀ : ℝ) :
    scalarMaxInterval (fun τ y ↦ -F (-τ) y) (-s) x₀ =
      (fun t ↦ -t) ⁻¹' scalarMaxInterval F s x₀ := by
  ext t
  simp only [mem_preimage, mem_scalarMaxInterval_iff]
  constructor
  · rintro ⟨J, u, hJo, hJord, hu, ht⟩
    refine ⟨(fun r ↦ -r) ⁻¹' J, fun r ↦ u (-r), hJo.preimage continuous_neg,
      ⟨fun x hx y hy z hz ↦ hJord.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩⟩, ?_,
      by simpa using ht⟩
    simpa only [neg_neg] using hu.timeRev
  · rintro ⟨J, u, hJo, hJord, hu, ht⟩
    exact ⟨(fun r ↦ -r) ⁻¹' J, fun r ↦ u (-r), hJo.preimage continuous_neg,
      ⟨fun x hx y hy z hz ↦ hJord.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩⟩, hu.timeRev, ht⟩

/-- Time-reversal identity for `PaperLib.Dynamics.scalarMaxFlow` under
$(t, x) \mapsto -F(-t, x)$. -/
theorem scalarMaxFlow_timeRev {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F) {t s x₀ : ℝ}
    (ht : t ∈ scalarMaxInterval F s x₀) :
    scalarMaxFlow (fun τ y ↦ -F (-τ) y) (-t) (-s) x₀ = scalarMaxFlow F t s x₀ := by
  have hsol := (isScalarIVPSolOn_scalarMaxFlow hF s x₀).timeRev
  have hmem : -t ∈ ((fun r ↦ -r) ⁻¹' scalarMaxInterval F s x₀) ∩
      scalarMaxInterval (fun τ y ↦ -F (-τ) y) (-s) x₀ := by
    rw [scalarMaxInterval_timeRev]
    exact ⟨by simpa using ht, by simpa using ht⟩
  have hord : ((fun r : ℝ ↦ -r) ⁻¹' scalarMaxInterval F s x₀).OrdConnected :=
    ⟨fun x hx y hy z hz ↦
      (ordConnected_scalarMaxInterval F s x₀).out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩⟩
  simpa only [neg_neg] using (eq_scalarMaxFlow_of_isScalarIVPSolOn hF.timeRev hord hsol (-t)
    hmem).symm

/-- Upper blow-up endpoint of the time-reversed equation equals $-t^-(s, x_0)$. -/
theorem scalarBlowupPos_timeRev (F : ℝ → ℝ → ℝ) (s x₀ : ℝ) :
    scalarBlowupPos (fun τ y ↦ -F (-τ) y) (-s) x₀ = -scalarBlowupNeg F s x₀ := by
  rw [scalarBlowupPos_def, scalarBlowupNeg_def, scalarMaxInterval_timeRev]
  apply le_antisymm
  · refine sSup_le fun z hz ↦ ?_
    rcases hz with ⟨t, ht, rfl⟩
    rw [EReal.le_neg]
    exact sInf_le ⟨-t, ht, by simp⟩
  · rw [← EReal.neg_le_neg_iff, neg_neg]
    refine le_sInf fun z hz ↦ ?_
    rcases hz with ⟨t, ht, rfl⟩
    rw [EReal.neg_le]
    exact le_sSup ⟨-t, by simpa using ht, by simp⟩

/-- State-reversal identity for `PaperLib.Dynamics.scalarMaxInterval` under
$(t, x) \mapsto -F(t, -x)$. -/
theorem scalarMaxInterval_stateRev (F : ℝ → ℝ → ℝ) (s x₀ : ℝ) :
    scalarMaxInterval (fun τ y ↦ -F τ (-y)) s (-x₀) = scalarMaxInterval F s x₀ := by
  ext t
  simp only [mem_scalarMaxInterval_iff]
  constructor
  · rintro ⟨J, u, hJo, hJord, hu, ht⟩
    refine ⟨J, fun r ↦ -u r, hJo, hJord, ?_, ht⟩
    simpa only [neg_neg] using hu.stateRev
  · rintro ⟨J, u, hJo, hJord, hu, ht⟩
    exact ⟨J, fun r ↦ -u r, hJo, hJord, hu.stateRev, ht⟩

/-- State-reversal identity for `PaperLib.Dynamics.scalarMaxFlow` under
$(t, x) \mapsto -F(t, -x)$. -/
theorem scalarMaxFlow_stateRev {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F) {t s x₀ : ℝ}
    (ht : t ∈ scalarMaxInterval F s x₀) :
    scalarMaxFlow (fun τ y ↦ -F τ (-y)) t s (-x₀) = -scalarMaxFlow F t s x₀ := by
  have hsol := (isScalarIVPSolOn_scalarMaxFlow hF s x₀).stateRev
  exact (eq_scalarMaxFlow_of_isScalarIVPSolOn hF.stateRev (ordConnected_scalarMaxInterval F s x₀)
    hsol t ⟨ht, (scalarMaxInterval_stateRev F s x₀).symm ▸ ht⟩).symm

/-- Upper blow-up endpoint is invariant under state negation $(t, x) \mapsto -F(t, -x)$. -/
theorem scalarBlowupPos_stateRev (F : ℝ → ℝ → ℝ) (s x₀ : ℝ) :
    scalarBlowupPos (fun τ y ↦ -F τ (-y)) s (-x₀) = scalarBlowupPos F s x₀ := by
  rw [scalarBlowupPos_def, scalarBlowupPos_def, scalarMaxInterval_stateRev]

/-- Combined time-and-state reversal identity for `PaperLib.Dynamics.scalarMaxInterval`. -/
theorem scalarMaxInterval_timeStateRev (F : ℝ → ℝ → ℝ) (s x₀ : ℝ) :
    scalarMaxInterval (fun τ y ↦ F (-τ) (-y)) (-s) (-x₀) =
      (fun t ↦ -t) ⁻¹' scalarMaxInterval F s x₀ := by
  have h1 := scalarMaxInterval_stateRev (fun τ y ↦ -F (-τ) y) (-s) x₀
  have h2 := scalarMaxInterval_timeRev F s x₀
  rw [← h2, ← h1]
  ext t
  simp only [mem_scalarMaxInterval_iff, neg_neg]

/-- Combined time-and-state reversal identity for `PaperLib.Dynamics.scalarMaxFlow`. -/
theorem scalarMaxFlow_timeStateRev {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F) {t s x₀ : ℝ}
    (ht : t ∈ scalarMaxInterval F s x₀) :
    scalarMaxFlow (fun τ y ↦ F (-τ) (-y)) (-t) (-s) (-x₀) = -scalarMaxFlow F t s x₀ := by
  have hsol := (isScalarIVPSolOn_scalarMaxFlow hF s x₀).timeStateRev
  have hord : ((fun r : ℝ ↦ -r) ⁻¹' scalarMaxInterval F s x₀).OrdConnected :=
    ⟨fun x hx y hy z hz ↦
      (ordConnected_scalarMaxInterval F s x₀).out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩⟩
  have hmem : -t ∈ ((fun r ↦ -r) ⁻¹' scalarMaxInterval F s x₀) ∩
      scalarMaxInterval (fun τ y ↦ F (-τ) (-y)) (-s) (-x₀) := by
    rw [scalarMaxInterval_timeStateRev]
    exact ⟨by simpa using ht, by simpa using ht⟩
  simpa only [neg_neg] using
    (eq_scalarMaxFlow_of_isScalarIVPSolOn (hF.comp_neg_time.comp_neg_state) hord hsol (-t)
      hmem).symm

/-- Local Grönwall perturbation tube around a reference point $(\bar{t}, \bar{s}, \bar{x}_0) \in
\mathcal{D}_F$, proving both openness of `PaperLib.Dynamics.scalarFlowDomain F` and joint
continuity of `PaperLib.Dynamics.scalarMaxFlow F`. -/
private lemma exists_tube_around_scalarFlowDomain {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F)
    {t₀ s₀ x₀ : ℝ} (hp : (t₀, s₀, x₀) ∈ scalarFlowDomain F) :
    ∃ U ∈ 𝓝 (t₀, s₀, x₀), U ⊆ scalarFlowDomain F ∧
      ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ scalarMaxFlow F p.1 p.2.1 p.2.2) (t₀, s₀, x₀) := by
  have ht₀ : t₀ ∈ scalarMaxInterval F s₀ x₀ := hp
  have hs₀ : s₀ ∈ scalarMaxInterval F s₀ x₀ := mem_scalarMaxInterval_self hF s₀ x₀
  have hmin_mem : min s₀ t₀ ∈ scalarMaxInterval F s₀ x₀ := by
    rcases min_cases s₀ t₀ with ⟨h, _⟩ | ⟨h, _⟩ <;> rwa [h]
  have hmax_mem : max s₀ t₀ ∈ scalarMaxInterval F s₀ x₀ := by
    rcases max_cases s₀ t₀ with ⟨h, _⟩ | ⟨h, _⟩ <;> rwa [h]
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.isOpen_iff.mp (isOpen_scalarMaxInterval F s₀ x₀) _ hmin_mem
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.isOpen_iff.mp (isOpen_scalarMaxInterval F s₀ x₀) _ hmax_mem
  let a := min s₀ t₀ - δ₁ / 2
  let b := max s₀ t₀ + δ₂ / 2
  have ha_mem : a ∈ scalarMaxInterval F s₀ x₀ := hb₁ (mem_ball.mpr (by
    rw [Real.dist_eq, show a - min s₀ t₀ = -(δ₁ / 2) by simp [a], abs_neg,
      abs_of_pos (half_pos hδ₁)]
    linarith))
  have hb_mem : b ∈ scalarMaxInterval F s₀ x₀ := hb₂ (mem_ball.mpr (by
    rw [Real.dist_eq, show b - max s₀ t₀ = δ₂ / 2 by simp [b], abs_of_pos (half_pos hδ₂)]
    linarith))
  have hab_sub : Icc a b ⊆ scalarMaxInterval F s₀ x₀ :=
    (ordConnected_scalarMaxInterval F s₀ x₀).out ha_mem hb_mem
  have hs_ab : s₀ ∈ Ioo a b :=
    ⟨by simp [a]; linarith [min_le_left s₀ t₀], by simp [b]; linarith [le_max_left s₀ t₀]⟩
  have ht_ab : t₀ ∈ Ioo a b :=
    ⟨by simp [a]; linarith [min_le_right s₀ t₀], by simp [b]; linarith [le_max_right s₀ t₀]⟩
  have hab : a ≤ b := hs_ab.1.le.trans hs_ab.2.le
  let u₀ := fun τ ↦ scalarMaxFlow F τ s₀ x₀
  have hu₀_cont : ContinuousOn u₀ (Icc a b) :=
    (continuousOn_scalarMaxFlow_time hF s₀ x₀).mono hab_sub
  obtain ⟨R₀, hR₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hu₀_cont
  let R := max R₀ 0 + 1
  have hR : 0 ≤ R := by positivity
  obtain ⟨_, _, L, hL, _, hLb⟩ := clampScalarField_bounds hF hab hR
  have hG_cont := continuous_clampScalarField hF hab R
  have hG_lip : ∀ τ ∈ Icc a b, ∀ x y,
      ‖clampScalarField F hab R τ x - clampScalarField F hab R τ y‖ ≤ L * ‖x - y‖ :=
    fun τ _ x y ↦ by simpa only [Real.norm_eq_abs] using hLb τ x y
  have hu₀_flow : EqOn u₀ (ODE.nonautFlow (clampScalarField F hab R) a b s₀ x₀) (Icc a b) :=
    ODE.eq_nonautFlow_of_hasDerivAt (Ioo_subset_Icc_self hs_ab) hG_cont.continuousOn hG_lip
      hu₀_cont (scalarMaxFlow_self F s₀ x₀) fun τ hτ ↦ by
        have hRτ := hR₀ τ (Ioo_subset_Icc_self hτ)
        rw [Real.norm_eq_abs] at hRτ
        have hbR : |u₀ τ| ≤ R := by linarith [le_max_left R₀ 0]
        rw [clampScalarField_eq_of_mem F hab (Ioo_subset_Icc_self hτ) hbR]
        exact hasDerivAt_scalarMaxFlow hF (hab_sub (Ioo_subset_Icc_self hτ))
  have hu₀_at_s₀ : ContinuousAt u₀ s₀ := (hasDerivAt_scalarMaxFlow hF hs₀).continuousAt
  have hu₀_at_t₀ : ContinuousAt u₀ t₀ := (hasDerivAt_scalarMaxFlow hF ht₀).continuousAt
  let err : ℝ × ℝ × ℝ → ℝ := fun p ↦ |p.2.2 - u₀ p.2.1| * Real.exp (L * (b - a))
  have herr_cont : ContinuousAt err (t₀, s₀, x₀) := by
    have hx_cont : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2) (t₀, s₀, x₀) :=
      continuousAt_snd.comp continuousAt_snd
    have hs_cont : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ u₀ p.2.1) (t₀, s₀, x₀) :=
      ContinuousAt.comp (g := u₀) (f := fun p : ℝ × ℝ × ℝ ↦ p.2.1)
        hu₀_at_s₀ (continuousAt_fst.comp continuousAt_snd)
    exact ((hx_cont.sub hs_cont).abs).mul continuousAt_const
  have herr_zero : err (t₀, s₀, x₀) = 0 := by simp [err, u₀]
  let U : Set (ℝ × ℝ × ℝ) := {p | p.1 ∈ Ioo a b ∧ p.2.1 ∈ Ioo a b ∧ err p < 1}
  have hU_nhds : U ∈ 𝓝 (t₀, s₀, x₀) := by
    have h1U : (fun p : ℝ × ℝ × ℝ ↦ p.1) ⁻¹' Ioo a b ∈ 𝓝 (t₀, s₀, x₀) :=
      continuousAt_fst.preimage_mem_nhds (Ioo_mem_nhds ht_ab.1 ht_ab.2)
    have h2U : (fun p : ℝ × ℝ × ℝ ↦ p.2.1) ⁻¹' Ioo a b ∈ 𝓝 (t₀, s₀, x₀) :=
      (continuousAt_fst.comp (continuousAt_snd : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ p.2)
        (t₀, s₀, x₀))).preimage_mem_nhds (Ioo_mem_nhds hs_ab.1 hs_ab.2)
    have h3U : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (t₀, s₀, x₀), err p < 1 :=
      herr_cont.eventually (herr_zero ▸ gt_mem_nhds zero_lt_one)
    have h1E : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (t₀, s₀, x₀), p.1 ∈ Ioo a b := h1U
    have h2E : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (t₀, s₀, x₀), p.2.1 ∈ Ioo a b := h2U
    exact Filter.eventually_iff.mp (h1E.and (h2E.and h3U))
  have hU_flow : ∀ p ∈ U, p ∈ scalarFlowDomain F ∧
      |scalarMaxFlow F p.1 p.2.1 p.2.2 - u₀ p.1| ≤ err p := by
    rintro ⟨t, s, x⟩ ⟨ht_mem, hs_mem, herr_lt⟩
    let w := ODE.nonautFlow (clampScalarField F hab R) a b s x
    have hs_Icc := Ioo_subset_Icc_self hs_mem
    have hw_diff : ∀ τ ∈ Icc a b, |w τ - u₀ τ| ≤ err (t, s, x) := fun τ hτ ↦ by
      have hc := ODE.nonautFlow_comp (Ioo_subset_Icc_self hs_ab) hs_Icc hτ
        hG_cont.continuousOn hG_lip x₀
      rw [← hu₀_flow hs_Icc, ← hu₀_flow hτ] at hc
      have hd := ODE.dist_nonautFlow_self_le hs_Icc hτ hG_cont.continuousOn hG_lip x (u₀ s)
      rw [hc, Real.dist_eq, Real.dist_eq] at hd
      have hts_le : |τ - s| ≤ b - a :=
        abs_sub_le_iff.mpr ⟨by linarith [hτ.1, hτ.2, hs_Icc.1, hs_Icc.2],
          by linarith [hτ.1, hτ.2, hs_Icc.1, hs_Icc.2]⟩
      exact hd.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hts_le hL)) (abs_nonneg _))
    have hw_sol : IsScalarIVPSolOn F s x (Ioo a b) w := by
      refine ⟨hs_mem, ODE.nonautFlow_init _ hs_Icc x, fun τ hτ ↦ ?_⟩
      have hτ_Icc := Ioo_subset_Icc_self hτ
      have hRτ := hR₀ τ hτ_Icc
      rw [Real.norm_eq_abs] at hRτ
      have hw_R : |w τ| ≤ R := by
        linarith [abs_sub_abs_le_abs_sub (w τ) (u₀ τ), hw_diff τ hτ_Icc, herr_lt,
          le_max_left R₀ 0]
      have hd := ODE.hasDerivAt_nonautFlow hs_Icc hG_cont.continuousOn hG_lip x hτ
      rw [clampScalarField_eq_of_mem F hab hτ_Icc hw_R] at hd
      exact hd.hasDerivWithinAt
    have hIoo_sub := subset_scalarMaxInterval_of_isOpen isOpen_Ioo ordConnected_Ioo hw_sol
    have hw_eq := eq_scalarMaxFlow_of_isScalarIVPSolOn hF ordConnected_Ioo hw_sol t
      ⟨ht_mem, hIoo_sub ht_mem⟩
    exact ⟨hIoo_sub ht_mem, hw_eq ▸ hw_diff t (Ioo_subset_Icc_self ht_mem)⟩
  refine ⟨U, hU_nhds, fun _ hp' ↦ (hU_flow _ hp').1, Metric.continuousAt_iff'.mpr fun ε hε ↦ ?_⟩
  have h_err_ev : ∀ᶠ p in 𝓝 (t₀, s₀, x₀), err p < ε / 2 :=
    herr_cont.eventually (herr_zero ▸ gt_mem_nhds (half_pos hε))
  have h_u₀_ev : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (t₀, s₀, x₀), |u₀ p.1 - u₀ t₀| < ε / 2 :=
    (Metric.continuousAt_iff'.mp (ContinuousAt.comp (g := u₀) (f := fun p : ℝ × ℝ × ℝ ↦ p.1)
      hu₀_at_t₀ continuousAt_fst) (ε / 2) (half_pos hε)).mono
      fun _ hp' ↦ by simpa only [Real.dist_eq, Function.comp_apply] using hp'
  filter_upwards [hU_nhds, h_err_ev, h_u₀_ev] with p hpU hp_err hp_u₀
  rw [Real.dist_eq]
  linarith [abs_sub_le (scalarMaxFlow F p.1 p.2.1 p.2.2) (u₀ p.1) (u₀ t₀), (hU_flow p hpU).2]

/-- The three-parameter flow domain $\mathcal{D}_F$ is open in $\mathbb{R}^3$. -/
theorem isOpen_scalarFlowDomain {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F) :
    IsOpen (scalarFlowDomain F) :=
  isOpen_iff_mem_nhds.mpr fun _ hp ↦
    let ⟨_, hU, hsub, _⟩ := exists_tube_around_scalarFlowDomain hF hp
    mem_of_superset hU hsub

/-- Joint continuity of $(t, s, x_0) \mapsto x(t, s; x_0)$ on
`PaperLib.Dynamics.scalarFlowDomain F`. -/
theorem continuousOn_scalarMaxFlow {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ scalarMaxFlow F p.1 p.2.1 p.2.2) (scalarFlowDomain F) :=
  fun _ hp ↦ (exists_tube_around_scalarFlowDomain hF hp).choose_spec.2.2.continuousWithinAt

/-- **Strict forward and backward order preservation**: if $x_0 < y_0$ and
$t \in I(s, x_0) \cap I(s, y_0)$, then $x(t, s; x_0) < x(t, s; y_0)$. -/
theorem scalarMaxFlow_strictMono {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F)
    {t s x₀ y₀ : ℝ} (hxy : x₀ < y₀) (htx : t ∈ scalarMaxInterval F s x₀)
    (hty : t ∈ scalarMaxInterval F s y₀) :
    scalarMaxFlow F t s x₀ < scalarMaxFlow F t s y₀ := by
  by_contra! hle
  have hsub_x : uIcc s t ⊆ scalarMaxInterval F s x₀ :=
    (ordConnected_scalarMaxInterval F s x₀).uIcc_subset
      (mem_scalarMaxInterval_self hF s x₀) htx
  have hsub_y : uIcc s t ⊆ scalarMaxInterval F s y₀ :=
    (ordConnected_scalarMaxInterval F s y₀).uIcc_subset
      (mem_scalarMaxInterval_self hF s y₀) hty
  let g : ℝ → ℝ := fun τ ↦ scalarMaxFlow F τ s y₀ - scalarMaxFlow F τ s x₀
  have hg_cont : ContinuousOn g (uIcc s t) :=
    ((continuousOn_scalarMaxFlow_time hF s y₀).mono hsub_y).sub
      ((continuousOn_scalarMaxFlow_time hF s x₀).mono hsub_x)
  have h0_mem : (0 : ℝ) ∈ uIcc (g s) (g t) :=
    Icc_subset_uIcc' ⟨sub_nonpos.mpr hle, by simp [g]; linarith⟩
  obtain ⟨τ, hτ, hgτ⟩ := intermediate_value_uIcc hg_cont h0_mem
  have heq : scalarMaxFlow F τ s x₀ = scalarMaxFlow F τ s y₀ := (sub_eq_zero.mp hgτ).symm
  have hx₀ := scalarMaxFlow_comp hF (hsub_x hτ) (mem_scalarMaxInterval_self hF s x₀)
  have hy₀ := scalarMaxFlow_comp hF (hsub_y hτ) (mem_scalarMaxInterval_self hF s y₀)
  rw [scalarMaxFlow_self, heq] at hx₀
  rw [scalarMaxFlow_self] at hy₀
  exact hxy.ne (hx₀.symm.trans hy₀)

/-- **Nonstrict forward and backward order preservation**: if $x_0 \le y_0$ and
$t \in I(s, x_0) \cap I(s, y_0)$, then $x(t, s; x_0) \le x(t, s; y_0)$. -/
theorem scalarMaxFlow_mono {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F) {t s x₀ y₀ : ℝ}
    (hxy : x₀ ≤ y₀) (htx : t ∈ scalarMaxInterval F s x₀)
    (hty : t ∈ scalarMaxInterval F s y₀) :
    scalarMaxFlow F t s x₀ ≤ scalarMaxFlow F t s y₀ := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · exact (scalarMaxFlow_strictMono hF hlt htx hty).le

/-- Whenever $D \subseteq \mathbb{R}$ is forward-invariant with forward completeness under
`PaperLib.Dynamics.scalarMaxFlow F`, `PaperLib.Dynamics.scalarMaxFlow F` restricts to a continuous
process on $D$. -/
theorem isProcessOn_scalarMaxFlow {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F) {D : Set ℝ}
    (hD : ∀ s t, s ≤ t → ∀ x₀ ∈ D, t ∈ scalarMaxInterval F s x₀ ∧ scalarMaxFlow F t s x₀ ∈ D) :
    IsProcessOn (scalarMaxFlow F) D := by
  rw [isProcessOn_iff]
  refine ⟨fun t x _ ↦ scalarMaxFlow_self F t x, fun t s hst x hx ↦ (hD s t hst x hx).2,
    fun t τ s hsτ hτt x hx ↦ scalarMaxFlow_comp hF (hD s τ hsτ x hx).1
      (hD s t (hsτ.trans hτt) x hx).1,
    (continuousOn_scalarMaxFlow hF).mono fun p hp ↦ (hD p.2.1 p.1 hp.1 p.2.2 hp.2).1⟩

/-- Whenever $D \subseteq \mathbb{R}$ is forward-invariant with forward completeness under
`PaperLib.Dynamics.scalarMaxFlow F`, `PaperLib.Dynamics.scalarMaxFlow F` restricts to an
order-preserving process on $D$. -/
theorem isOrderPreservingProcessOn_scalarMaxFlow {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F)
    {D : Set ℝ}
    (hD : ∀ s t, s ≤ t → ∀ x₀ ∈ D, t ∈ scalarMaxInterval F s x₀ ∧ scalarMaxFlow F t s x₀ ∈ D) :
    IsOrderPreservingProcessOn (scalarMaxFlow F) D := by
  rw [isOrderPreservingProcessOn_iff]
  exact ⟨isProcessOn_scalarMaxFlow hF hD, fun t s hst x y hx hy hxy ↦
    scalarMaxFlow_mono hF hxy (hD s t hst x hx).1 (hD s t hst y hy).1⟩

/-- Whenever $D \subseteq \mathbb{R}$ is two-sided invariant with global completeness under
`PaperLib.Dynamics.scalarMaxFlow F`, `PaperLib.Dynamics.scalarMaxFlow F` restricts to a two-sided
process on $D$. -/
theorem isTwoSidedProcessOn_scalarMaxFlow {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F)
    {D : Set ℝ}
    (hD : ∀ s t, ∀ x₀ ∈ D, t ∈ scalarMaxInterval F s x₀ ∧ scalarMaxFlow F t s x₀ ∈ D) :
    IsTwoSidedProcessOn (scalarMaxFlow F) D := by
  rw [isTwoSidedProcessOn_iff]
  exact ⟨fun t x _ ↦ scalarMaxFlow_self F t x, fun t s x hx ↦ (hD s t x hx).2,
    fun t τ s x hx ↦ scalarMaxFlow_comp hF (hD s τ x hx).1 (hD s t x hx).1,
    (continuousOn_scalarMaxFlow hF).mono fun p hp ↦ (hD p.2.1 p.1 p.2.2 hp).1⟩

end FlowProperties

end PaperLib.Dynamics
