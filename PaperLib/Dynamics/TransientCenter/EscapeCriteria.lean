module

public import PaperLib.Dynamics.TransientCenter.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Finite-Time Escape Criteria for Continuous-Time Transient Centers

This module develops verifiable finite-time escape criteria and a preliminary transport lemma for
identifying continuous-time transient centers along nonequilibrium candidate trajectories in real
normed spaces.

## Main declarations

- `Dynamics.slowExitTime_le_of_alpha_criterion`,
  `Dynamics.slowExitTime_lt_top_of_alpha_criterion`,
  `Dynamics.isTransientCenter_of_alpha_criterion`: quantitative exponential escape bound and
  transient-center criterion when the second orbital derivative factors as $D g = \alpha g$ with
  $\alpha \ge m > 0$ on a slowly invariant open set.
- `Dynamics.slowExitTime_lt_top_of_comparison_criterion`,
  `Dynamics.isTransientCenter_of_comparison_criterion`: nonlinear comparison criterion controlling
  escape through $D(g^2) \ge \chi(g^2)$ for a positive continuous function $\chi$ on
  $(0, S^2]$.
- `Dynamics.slowExitTime_le_of_auxiliary_criterion`,
  `Dynamics.slowExitTime_lt_top_of_auxiliary_criterion`,
  `Dynamics.isTransientCenter_of_auxiliary_criterion`,
  `Dynamics.notMem_of_auxiliary_criterion`,
  `Dynamics.mem_frontier_of_auxiliary_criterion`: auxiliary-function escape criterion via an
  upper-bounded scalar observable $\Lambda$ with strictly positive orbital derivative $D \Lambda
  \ge c > 0$, together with the boundary placement $x \in \partial W$.
- `Dynamics.min_slowExitTime_levelHitTime_le`,
  `Dynamics.slowExitTime_lt_top_of_levelHitTime_escape`: transport lemma bounding
  $\min\{T_S(z_0), \tau_\kappa(z_0)\}$ when an auxiliary function $\psi$ increases at a uniform
  rate before hitting level $\kappa$, and the resulting finite-time escape bridge.
-/

@[expose] public section

open Filter Function Set
open scoped ENNReal Topology

namespace Dynamics

section PrivateHelpers

private lemma exists_gt_of_ofReal_lt {a : ℝ} (ha : 0 ≤ a) {b : ℝ≥0∞}
    (hab : ENNReal.ofReal a < b) :
    ∃ t : ℝ, a < t ∧ ENNReal.ofReal t < b := by
  by_cases hb : b = ⊤
  · subst hb
    exact ⟨a + 1, by linarith, ENNReal.ofReal_lt_top⟩
  · set r : ℝ := b.toReal
    have hr : ENNReal.ofReal r = b := ENNReal.ofReal_toReal hb
    have hlt : a < r := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha).mp (hr.symm ▸ hab)
    refine ⟨(a + r) / 2, by linarith, ?_⟩
    rw [← hr]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)

private lemma linear_lower_bound_of_hasDerivAt_ge {u : ℝ → ℝ} {c t : ℝ} (ht : 0 ≤ t)
    (hderiv : ∀ τ ∈ Set.Icc 0 t, ∃ d : ℝ, HasDerivAt u d τ ∧ c ≤ d) :
    u 0 + c * t ≤ u t := by
  let w : ℝ → ℝ := fun τ ↦ u τ - c * τ
  have hw_deriv : ∀ τ ∈ Set.Icc 0 t, ∃ d : ℝ, HasDerivAt w (d - c) τ ∧ 0 ≤ d - c := by
    intro τ hτ
    obtain ⟨d, hd, hcd⟩ := hderiv τ hτ
    have hcτ : HasDerivAt (fun s ↦ c * s) c τ := by
      simpa only [mul_one] using (hasDerivAt_id' τ).const_mul c
    exact ⟨d, hd.sub hcτ, sub_nonneg.mpr hcd⟩
  have hw_cont : ContinuousOn w (Set.Icc 0 t) := fun τ hτ ↦ by
    obtain ⟨_, hd, _⟩ := hw_deriv τ hτ
    exact hd.continuousAt.continuousWithinAt
  have hw_diff : DifferentiableOn ℝ w (interior (Set.Icc 0 t)) := fun τ hτ ↦ by
    obtain ⟨_, hd, _⟩ := hw_deriv τ (interior_subset hτ)
    exact hd.differentiableAt.differentiableWithinAt
  have hw_nonneg : ∀ τ ∈ interior (Set.Icc 0 t), 0 ≤ deriv w τ := by
    intro τ hτ
    obtain ⟨_, hd, hge⟩ := hw_deriv τ (interior_subset hτ)
    rwa [hd.deriv]
  have hmono : MonotoneOn w (Set.Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hw_cont hw_diff hw_nonneg
  have hle : w 0 ≤ w t := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [w, mul_zero, sub_zero] at hle
  linarith

private lemma ofReal_lt_slowExitTime_of_continuous_abs {E : Type*} [TopologicalSpace E]
    {φ : Flow ℝ E} {g : E → ℝ} {s T : ℝ} {ξ : E}
    (hT : 0 ≤ T) (hcont : Continuous (fun t ↦ |g (φ t ξ)|))
    (h : ∀ t ∈ Set.Icc 0 T, |g (φ t ξ)| < s) :
    ENNReal.ofReal T < slowExitTime φ g s ξ := by
  have hopen : IsOpen {t : ℝ | |g (φ t ξ)| < s} := isOpen_lt hcont continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen T (h T ⟨hT, le_rfl⟩)
  have hle : ENNReal.ofReal (T + ε / 2) ≤ slowExitTime φ g s ξ := by
    refine ofReal_le_slowExitTime_of_forall_abs_le fun t ht ↦ ?_
    by_cases htT : t ≤ T
    · exact le_of_lt (h t ⟨ht.1, htT⟩)
    · push Not at htT
      have hdist : dist t T < ε := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htT)]
        linarith [ht.2]
      exact le_of_lt (hball hdist)
  exact lt_of_lt_of_le
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith : T < T + ε / 2)) hle

private lemma isTransientCenter_of_forall_nhds_slowExitTime_lt_top
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Flow ℝ E} {f : E → E} {v : E → ℝ} {S : ℝ} {x : E}
    (hx : x ∈ candidateSet φ f v)
    (habs_cont : Continuous (fun y ↦ |orbitalDeriv f v y|))
    (hS : 0 < S)
    (hesc : ∀ U ∈ 𝓝 x, ∃ ξ ∈ U, slowExitTime φ (orbitalDeriv f v) S ξ < ⊤) :
    IsTransientCenter φ f v x := by
  refine ⟨S, hS, fun s hs0 hsS T hT U hU ↦ ?_⟩
  let F : ℝ × E → ℝ := fun p ↦ |orbitalDeriv f v (φ p.1 p.2)|
  have hF_cont : Continuous F := habs_cont.comp (φ.continuous continuous_fst continuous_snd)
  have hO_open : IsOpen {p : ℝ × E | F p < s} := isOpen_lt hF_cont continuous_const
  have hsub : Set.Icc 0 T ×ˢ ({x} : Set E) ⊆ {p : ℝ × E | F p < s} := by
    rintro ⟨t, y⟩ ⟨_, hy⟩
    simp only [Set.mem_singleton_iff] at hy
    subst hy
    simp only [Set.mem_ofPred_eq, F, hx t, abs_zero, hs0]
  obtain ⟨W₁, V, _, hV_open, hIcc_sub, hxV_sub, hprod_sub⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hO_open hsub
  have hxV : x ∈ V := hxV_sub rfl
  obtain ⟨ξ, ⟨hξU, hξV⟩, hξ_fin⟩ :=
    hesc (U ∩ V) (Filter.inter_mem hU (hV_open.mem_nhds hxV))
  refine ⟨ξ, hξU, ?_, ?_⟩
  · refine ofReal_lt_slowExitTime_of_continuous_abs (le_of_lt hT)
      (habs_cont.comp (φ.continuous continuous_id continuous_const)) fun t ht ↦ ?_
    exact hprod_sub (show (t, ξ) ∈ W₁ ×ˢ V from ⟨hIcc_sub ht, hξV⟩)
  · exact lt_of_le_of_lt (slowExitTime_mono_threshold φ _ (le_of_lt hsS) ξ) hξ_fin

end PrivateHelpers

/-! ### Exponential factorization ($\alpha$-criterion) -/

section AlphaCriterion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise quantitative upper bound on `slowExitTime` under the $\alpha$-criterion: if the
orbital derivative $g = D v$ satisfies $D g = \alpha g$ with $\alpha \ge m > 0$ on a slowly
invariant open set $W$, then any trajectory starting in $W$ with $0 < |g(z)| \le S$ exits the
$S$-slow regime no later than $\frac{1}{m}\log(S / |g(z)|)$. -/
theorem slowExitTime_le_of_alpha_criterion
    {φ : Flow ℝ E} {f : E → E} {v : E → ℝ} {W : Set E} {α : E → ℝ} {m S : ℝ} {z : E}
    (hφ : IsFlowOf φ f) (hW : IsOpen W)
    (hg : DifferentiableOn ℝ (orbitalDeriv f v) W)
    (hm : 0 < m) (hgz_pos : 0 < |orbitalDeriv f v z|) (hgz_le : |orbitalDeriv f v z| ≤ S)
    (hinv : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < slowExitTime φ (orbitalDeriv f v) S z →
      φ t z ∈ W)
    (hα : ∀ y ∈ W, |orbitalDeriv f v y| ≤ S →
      orbitalDeriv f (orbitalDeriv f v) y = α y * orbitalDeriv f v y ∧ m ≤ α y) :
    slowExitTime φ (orbitalDeriv f v) S z ≤
      ENNReal.ofReal (Real.log (S / |orbitalDeriv f v z|) / m) := by
  have hratio_ge : 1 ≤ S / |orbitalDeriv f v z| := (one_le_div hgz_pos).mpr hgz_le
  have htstar_nonneg : 0 ≤ Real.log (S / |orbitalDeriv f v z|) / m :=
    div_nonneg (Real.log_nonneg hratio_ge) (le_of_lt hm)
  by_contra hlt
  push Not at hlt
  obtain ⟨t, ht_gt, ht_lt⟩ := exists_gt_of_ofReal_lt htstar_nonneg hlt
  have ht_nonneg : 0 ≤ t := le_trans htstar_nonneg (le_of_lt ht_gt)
  let G : ℝ → ℝ := fun τ ↦ orbitalDeriv f v (φ τ z)
  let u : ℝ → ℝ := fun τ ↦ G τ ^ 2 * Real.exp (-2 * m * τ)
  have hu_ge : u 0 + 0 * t ≤ u t := by
    refine linear_lower_bound_of_hasDerivAt_ge ht_nonneg fun τ hτ ↦ ?_
    have hτ_lt : ENNReal.ofReal τ < slowExitTime φ (orbitalDeriv f v) S z :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hτ.2) ht_lt
    have hφW : φ τ z ∈ W := hinv τ hτ.1 hτ_lt
    have hG_le : |G τ| ≤ S := abs_le_of_ofReal_lt_slowExitTime hτ.1 hτ_lt
    have hG_deriv : HasDerivAt G (orbitalDeriv f (orbitalDeriv f v) (φ τ z)) τ :=
      hφ.hasDerivAt_comp_orbitalDeriv (hg.differentiableAt (hW.mem_nhds hφW))
    obtain ⟨hfac, hαm⟩ := hα (φ τ z) hφW hG_le
    have hGsq_deriv : HasDerivAt (fun s ↦ G s ^ 2) (2 * G τ * (α (φ τ z) * G τ)) τ := by
      have hmul := hG_deriv.mul hG_deriv
      have hsq : (fun s ↦ G s ^ 2) = fun s ↦ G s * G s := funext fun s ↦ sq (G s)
      rw [hsq, hfac] at *
      convert hmul using 1
      ring
    have hexp_deriv : HasDerivAt (fun s ↦ Real.exp (-2 * m * s))
        (Real.exp (-2 * m * τ) * (-2 * m)) τ := by
      have hlin : HasDerivAt (fun s ↦ -2 * m * s) (-2 * m) τ := by
        simpa only [mul_one] using (hasDerivAt_id' τ).const_mul (-2 * m)
      exact (Real.hasDerivAt_exp (-2 * m * τ)).comp τ hlin
    have hu_deriv : HasDerivAt u
        (2 * (α (φ τ z) - m) * G τ ^ 2 * Real.exp (-2 * m * τ)) τ := by
      convert hGsq_deriv.mul hexp_deriv using 1
      ring
    refine ⟨_, hu_deriv, ?_⟩
    have hsub_nonneg : 0 ≤ α (φ τ z) - m := sub_nonneg.mpr hαm
    positivity
  have hG0 : G 0 = orbitalDeriv f v z := by simp only [G, φ.map_zero_apply]
  have hu0 : u 0 = orbitalDeriv f v z ^ 2 := by
    simp only [u, hG0, mul_zero, Real.exp_zero, mul_one]
  have hGt_le : |G t| ≤ S := abs_le_of_ofReal_lt_slowExitTime ht_nonneg ht_lt
  have hGtsq_le : G t ^ 2 ≤ S ^ 2 := by
    rw [← sq_abs (G t)]
    exact pow_le_pow_left₀ (abs_nonneg _) hGt_le 2
  have hexp_pos : 0 < Real.exp (2 * m * t) := Real.exp_pos _
  have hsq_bound : orbitalDeriv f v z ^ 2 * Real.exp (2 * m * t) ≤ S ^ 2 := by
    have h1 : orbitalDeriv f v z ^ 2 ≤ G t ^ 2 * Real.exp (-2 * m * t) := by
      simpa only [hu0, zero_mul, add_zero, u] using hu_ge
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hexp_pos)
    rw [mul_assoc (G t ^ 2), ← Real.exp_add] at h2
    have hzero : -2 * m * t + 2 * m * t = 0 := by ring
    rw [hzero, Real.exp_zero, mul_one] at h2
    exact le_trans h2 hGtsq_le
  have hlin_bound : |orbitalDeriv f v z| * Real.exp (m * t) ≤ S := by
    have hS_nonneg : 0 ≤ S := le_trans (abs_nonneg _) hgz_le
    have hlhs_nonneg : 0 ≤ |orbitalDeriv f v z| * Real.exp (m * t) :=
      mul_nonneg (abs_nonneg _) (le_of_lt (Real.exp_pos _))
    have hsq_eq : (|orbitalDeriv f v z| * Real.exp (m * t)) ^ 2 =
        orbitalDeriv f v z ^ 2 * Real.exp (2 * m * t) := by
      rw [mul_pow, sq_abs, ← Real.exp_nat_mul]
      congr 2
      ring
    nlinarith [sq_nonneg (|orbitalDeriv f v z| * Real.exp (m * t) - S)]
  have hexp_le : Real.exp (m * t) ≤ S / |orbitalDeriv f v z| :=
    (le_div_iff₀ hgz_pos).mpr (by rwa [mul_comm])
  have hmt_le : m * t ≤ Real.log (S / |orbitalDeriv f v z|) := by
    rw [← Real.log_exp (m * t)]
    exact Real.log_le_log (Real.exp_pos _) hexp_le
  have ht_le : t ≤ Real.log (S / |orbitalDeriv f v z|) / m :=
    (le_div_iff₀ hm).mpr (by rwa [mul_comm])
  linarith

/-- Pointwise finite-time escape under the $\alpha$-criterion. -/
theorem slowExitTime_lt_top_of_alpha_criterion
    {φ : Flow ℝ E} {f : E → E} {v : E → ℝ} {W : Set E} {α : E → ℝ} {m S : ℝ} {z : E}
    (hφ : IsFlowOf φ f) (hW : IsOpen W)
    (hg : DifferentiableOn ℝ (orbitalDeriv f v) W)
    (hm : 0 < m) (hgz_pos : 0 < |orbitalDeriv f v z|) (hgz_le : |orbitalDeriv f v z| ≤ S)
    (hinv : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < slowExitTime φ (orbitalDeriv f v) S z →
      φ t z ∈ W)
    (hα : ∀ y ∈ W, |orbitalDeriv f v y| ≤ S →
      orbitalDeriv f (orbitalDeriv f v) y = α y * orbitalDeriv f v y ∧ m ≤ α y) :
    slowExitTime φ (orbitalDeriv f v) S z < ⊤ :=
  lt_of_le_of_lt
    (slowExitTime_le_of_alpha_criterion hφ hW hg hm hgz_pos hgz_le hinv hα)
    ENNReal.ofReal_lt_top

/-- Exponential factorization ($\alpha$-criterion) for continuous-time transient centers: a
candidate point $x \in \Xi$ is a $v$-transient center whenever arbitrarily close points in a slowly
invariant open set $W$ have small nonzero observable speed and $D g = \alpha g$ with
$\alpha \ge m > 0$ on $W \cap \{|g| \le S\}$. -/
theorem isTransientCenter_of_alpha_criterion
    {φ : Flow ℝ E} {f : E → E} {v : E → ℝ} {W : Set E} {α : E → ℝ} {m S : ℝ} {x : E}
    (hφ : IsFlowOf φ f) (hx : x ∈ candidateSet φ f v) (hW : IsOpen W)
    (hg : Differentiable ℝ (orbitalDeriv f v))
    (hm : 0 < m) (hS : 0 < S)
    (hA1 : ∀ V ∈ 𝓝 x, ∃ z ∈ V ∩ W,
      0 < |orbitalDeriv f v z| ∧ |orbitalDeriv f v z| ≤ S)
    (hA2 : ∀ z ∈ W, |orbitalDeriv f v z| ≤ S →
      ∀ t : ℝ, 0 ≤ t →
        ENNReal.ofReal t < slowExitTime φ (orbitalDeriv f v) S z → φ t z ∈ W)
    (hA3 : ∀ y ∈ W, |orbitalDeriv f v y| ≤ S →
      orbitalDeriv f (orbitalDeriv f v) y = α y * orbitalDeriv f v y ∧ m ≤ α y) :
    IsTransientCenter φ f v x :=
  isTransientCenter_of_forall_nhds_slowExitTime_lt_top hx hg.continuous.abs hS fun V hV ↦ by
    obtain ⟨z, ⟨hzV, hzW⟩, hgz_pos, hgz_le⟩ := hA1 V hV
    exact ⟨z, hzV, slowExitTime_lt_top_of_alpha_criterion hφ hW hg.differentiableOn hm hgz_pos
      hgz_le (hA2 z hzW hgz_le) hA3⟩

end AlphaCriterion

/-! ### Nonlinear comparison criterion -/

section ComparisonCriterion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise finite-time escape under the nonlinear comparison criterion: if $D(g^2) \ge \chi(g^2)$
on $W \cap \{0 < |g| \le S\}$ for a positive continuous function $\chi$ on $(0, S^2]$, then any
trajectory starting with $0 < |g(z)|$ that remains in $W$ while $S$-slow must exit the $S$-slow
regime in finite time. -/
theorem slowExitTime_lt_top_of_comparison_criterion
    {φ : Flow ℝ E} {f : E → E} {v : E → ℝ} {W : Set E} {χ : ℝ → ℝ} {S : ℝ} {z : E}
    (hφ : IsFlowOf φ f) (hW : IsOpen W)
    (hg2 : DifferentiableOn ℝ (fun y ↦ (orbitalDeriv f v y) ^ 2) W)
    (hχ_cont : ContinuousOn χ (Set.Ioc 0 (S ^ 2)))
    (hχ_pos : ∀ r ∈ Set.Ioc 0 (S ^ 2), 0 < χ r)
    (hgz_pos : 0 < |orbitalDeriv f v z|)
    (hinv : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < slowExitTime φ (orbitalDeriv f v) S z →
      φ t z ∈ W)
    (hχ : ∀ y ∈ W, 0 < |orbitalDeriv f v y| → |orbitalDeriv f v y| ≤ S →
      χ ((orbitalDeriv f v y) ^ 2) ≤
        orbitalDeriv f (fun w ↦ (orbitalDeriv f v w) ^ 2) y) :
    slowExitTime φ (orbitalDeriv f v) S z < ⊤ := by
  by_contra hnot
  have htop : slowExitTime φ (orbitalDeriv f v) S z = ⊤ :=
    by_contra fun hne ↦ hnot (lt_top_iff_ne_top.mpr hne)
  let X : ℝ → ℝ := fun t ↦ (orbitalDeriv f v (φ t z)) ^ 2
  have habs_le : ∀ t : ℝ, 0 ≤ t → |orbitalDeriv f v (φ t z)| ≤ S :=
    (slowExitTime_eq_top_iff φ (orbitalDeriv f v) S z).mp htop
  have hX_le : ∀ t : ℝ, 0 ≤ t → X t ≤ S ^ 2 := fun t ht ↦ by
    change (orbitalDeriv f v (φ t z)) ^ 2 ≤ S ^ 2
    rw [← sq_abs (orbitalDeriv f v (φ t z))]
    exact pow_le_pow_left₀ (abs_nonneg _) (habs_le t ht) 2
  have hmemW : ∀ t : ℝ, 0 ≤ t → φ t z ∈ W := fun t ht ↦
    hinv t ht (htop ▸ ENNReal.ofReal_lt_top)
  have hX_deriv : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt X (orbitalDeriv f (fun w ↦ (orbitalDeriv f v w) ^ 2) (φ t z)) t :=
    fun t ht ↦ hφ.hasDerivAt_comp_orbitalDeriv (hg2.differentiableAt (hW.mem_nhds (hmemW t ht)))
  have hX0_pos : 0 < X 0 := by
    simpa only [X, φ.map_zero_apply, sq_pos_iff, ne_eq, ← abs_pos] using hgz_pos
  have hX_pos : ∀ t : ℝ, 0 ≤ t → 0 < X t := by
    by_contra hnotpos
    push Not at hnotpos
    obtain ⟨t₁, ht₁, hXt₁⟩ := hnotpos
    let Z : Set ℝ := {t : ℝ | 0 ≤ t ∧ X t = 0}
    have hZ_ne : Z.Nonempty := ⟨t₁, ht₁, le_antisymm hXt₁ (sq_nonneg _)⟩
    have hZ_bdd : BddBelow Z := ⟨0, fun _ ht ↦ ht.1⟩
    let τ : ℝ := sInf Z
    have hτ_nonneg : 0 ≤ τ := le_csInf hZ_ne fun _ ht ↦ ht.1
    have hX_before : ∀ s ∈ Set.Ico 0 τ, 0 < X s := fun s hs ↦ by
      by_contra hle
      push Not at hle
      have hsZ : s ∈ Z := ⟨hs.1, le_antisymm hle (sq_nonneg _)⟩
      exact not_lt_of_ge (csInf_le hZ_bdd hsZ) hs.2
    have hXτ_zero : X τ = 0 := by
      by_contra hne
      have hpos : 0 < X τ := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
      have hcont : ContinuousAt X τ := (hX_deriv τ hτ_nonneg).continuousAt
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
        (isOpen_lt continuous_const continuous_id) (X τ) hpos
      obtain ⟨δ, hδ, hδball⟩ := Metric.continuousAt_iff.mp hcont ε hε
      obtain ⟨t, htZ, ht_lt⟩ := exists_lt_of_csInf_lt hZ_ne (by linarith : τ < τ + δ)
      have hτt : τ ≤ t := csInf_le hZ_bdd htZ
      have hdist : dist t τ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτt)]
        linarith
      have hXt_pos : 0 < X t := hball (hδball hdist)
      linarith [htZ.2]
    have hX_cont : ContinuousOn X (Set.Icc 0 τ) := fun s hs ↦
      (hX_deriv s hs.1).continuousAt.continuousWithinAt
    have hX_diff : DifferentiableOn ℝ X (interior (Set.Icc 0 τ)) := fun s hs ↦
      (hX_deriv s (interior_subset hs).1).differentiableAt.differentiableWithinAt
    have hX_nonneg : ∀ s ∈ interior (Set.Icc 0 τ), 0 ≤ deriv X s := by
      intro s hs
      rw [interior_Icc] at hs
      have hs0 : 0 ≤ s := le_of_lt hs.1
      have hXs_pos : 0 < X s := hX_before s ⟨hs0, hs.2⟩
      have habs_pos : 0 < |orbitalDeriv f v (φ s z)| := by
        simpa only [X, sq_pos_iff, ne_eq, ← abs_pos] using hXs_pos
      have hderiv_eq : deriv X s =
          orbitalDeriv f (fun w ↦ (orbitalDeriv f v w) ^ 2) (φ s z) :=
        (hX_deriv s hs0).deriv
      rw [hderiv_eq]
      exact le_of_lt <| lt_of_lt_of_le
        (hχ_pos (X s) ⟨hXs_pos, hX_le s hs0⟩)
        (hχ (φ s z) (hmemW s hs0) habs_pos (habs_le s hs0))
    have hmono : MonotoneOn X (Set.Icc 0 τ) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 τ) hX_cont hX_diff hX_nonneg
    have hle : X 0 ≤ X τ := hmono ⟨le_rfl, hτ_nonneg⟩ ⟨hτ_nonneg, le_rfl⟩ hτ_nonneg
    linarith
  have hX_ge_X0 : ∀ t : ℝ, 0 ≤ t → X 0 ≤ X t := fun t ht ↦ by
    have h := linear_lower_bound_of_hasDerivAt_ge (u := X) (c := 0) ht fun s hs ↦ by
      have hXs_pos : 0 < X s := hX_pos s hs.1
      have habs_pos : 0 < |orbitalDeriv f v (φ s z)| := by
        simpa only [X, sq_pos_iff, ne_eq, ← abs_pos] using hXs_pos
      refine ⟨_, hX_deriv s hs.1, le_of_lt ?_⟩
      exact lt_of_lt_of_le
        (hχ_pos (X s) ⟨hXs_pos, hX_le s hs.1⟩)
        (hχ (φ s z) (hmemW s hs.1) habs_pos (habs_le s hs.1))
    linarith
  have hsub_Ioc : Set.Icc (X 0) (S ^ 2) ⊆ Set.Ioc 0 (S ^ 2) :=
    fun r hr ↦ ⟨lt_of_lt_of_le hX0_pos hr.1, hr.2⟩
  have hIcc_ne : (Set.Icc (X 0) (S ^ 2)).Nonempty := ⟨X 0, le_rfl, hX_le 0 le_rfl⟩
  obtain ⟨r₀, hr₀_mem, hr₀_min⟩ :=
    isCompact_Icc.exists_isMinOn hIcc_ne (hχ_cont.mono hsub_Ioc)
  let k : ℝ := χ r₀
  have hk_pos : 0 < k := hχ_pos r₀ (hsub_Ioc hr₀_mem)
  have hX_lin : ∀ t : ℝ, 0 ≤ t → X 0 + k * t ≤ X t := fun t ht ↦
    linear_lower_bound_of_hasDerivAt_ge ht fun s hs ↦ by
      have hXs_pos : 0 < X s := hX_pos s hs.1
      have habs_pos : 0 < |orbitalDeriv f v (φ s z)| := by
        simpa only [X, sq_pos_iff, ne_eq, ← abs_pos] using hXs_pos
      have hk_le : k ≤ χ (X s) := hr₀_min ⟨hX_ge_X0 s hs.1, hX_le s hs.1⟩
      exact ⟨_, hX_deriv s hs.1,
        le_trans hk_le (hχ (φ s z) (hmemW s hs.1) habs_pos (habs_le s hs.1))⟩
  let t₂ : ℝ := (S ^ 2 - X 0) / k + 1
  have ht₂_nonneg : 0 ≤ t₂ := by
    have hdiff : 0 ≤ S ^ 2 - X 0 := sub_nonneg.mpr (hX_le 0 le_rfl)
    positivity
  have hbound : X 0 + k * t₂ ≤ X t₂ := hX_lin t₂ ht₂_nonneg
  have hval : X 0 + k * t₂ = S ^ 2 + k := by
    dsimp only [t₂]
    field_simp [hk_pos.ne']
    ring
  linarith [hX_le t₂ ht₂_nonneg]

/-- Nonlinear comparison criterion for continuous-time transient centers: a candidate point
$x \in \Xi$ is a $v$-transient center whenever $g^2$ is differentiable and satisfies
$D(g^2) \ge \chi(g^2)$ on a slowly invariant open set $W \cap \{0 < |g| \le S\}$ approaching $x$
for a positive continuous function $\chi$ on $(0, S^2]$. -/
theorem isTransientCenter_of_comparison_criterion
    {φ : Flow ℝ E} {f : E → E} {v : E → ℝ} {W : Set E} {χ : ℝ → ℝ} {S : ℝ} {x : E}
    (hφ : IsFlowOf φ f) (hx : x ∈ candidateSet φ f v) (hW : IsOpen W)
    (hg2 : Differentiable ℝ (fun y ↦ (orbitalDeriv f v y) ^ 2))
    (hS : 0 < S)
    (hχ_cont : ContinuousOn χ (Set.Ioc 0 (S ^ 2)))
    (hχ_pos : ∀ r ∈ Set.Ioc 0 (S ^ 2), 0 < χ r)
    (hB1 : ∀ V ∈ 𝓝 x, ∃ z ∈ V ∩ W,
      0 < |orbitalDeriv f v z| ∧ |orbitalDeriv f v z| ≤ S)
    (hB2 : ∀ z ∈ W, |orbitalDeriv f v z| ≤ S →
      ∀ t : ℝ, 0 ≤ t →
        ENNReal.ofReal t < slowExitTime φ (orbitalDeriv f v) S z → φ t z ∈ W)
    (hB3 : ∀ y ∈ W, 0 < |orbitalDeriv f v y| → |orbitalDeriv f v y| ≤ S →
      χ ((orbitalDeriv f v y) ^ 2) ≤
        orbitalDeriv f (fun w ↦ (orbitalDeriv f v w) ^ 2) y) :
    IsTransientCenter φ f v x := by
  have habs_cont : Continuous (fun y ↦ |orbitalDeriv f v y|) := by
    have heq : (fun y ↦ |orbitalDeriv f v y|) = fun y ↦ Real.sqrt ((orbitalDeriv f v y) ^ 2) :=
      funext fun y ↦ (Real.sqrt_sq_eq_abs _).symm
    rw [heq]
    exact hg2.continuous.sqrt
  refine isTransientCenter_of_forall_nhds_slowExitTime_lt_top hx habs_cont hS fun V hV ↦ ?_
  obtain ⟨z, ⟨hzV, hzW⟩, hgz_pos, hgz_le⟩ := hB1 V hV
  exact ⟨z, hzV, slowExitTime_lt_top_of_comparison_criterion hφ hW hg2.differentiableOn hχ_cont
    hχ_pos hgz_pos (hB2 z hzW hgz_le) hB3⟩

end ComparisonCriterion

/-! ### Auxiliary-function escape criterion -/

section AuxiliaryCriterion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise quantitative upper bound on `slowExitTime` under the auxiliary-function criterion:
if an observable $\Lambda$ differentiable on an open set $W$ satisfies $\Lambda \le m$ and
$D \Lambda \ge c > 0$ on $W \cap \{|g| \le S\}$, then any slowly invariant trajectory starting at
$z \in W$ with $|g(z)| \le S$ exits the $S$-slow regime no later than $(m - \Lambda(z)) / c$. -/
theorem slowExitTime_le_of_auxiliary_criterion
    {φ : Flow ℝ E} {f : E → E} {v Λ : E → ℝ} {W : Set E} {S c m : ℝ} {z : E}
    (hφ : IsFlowOf φ f) (hW : IsOpen W) (hΛ : DifferentiableOn ℝ Λ W)
    (hc : 0 < c) (hzW : z ∈ W) (hgz_le : |orbitalDeriv f v z| ≤ S)
    (hinv : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < slowExitTime φ (orbitalDeriv f v) S z →
      φ t z ∈ W)
    (hC3 : ∀ y ∈ W, |orbitalDeriv f v y| ≤ S → Λ y ≤ m ∧ c ≤ orbitalDeriv f Λ y) :
    slowExitTime φ (orbitalDeriv f v) S z ≤ ENNReal.ofReal ((m - Λ z) / c) := by
  have hΛz_le : Λ z ≤ m := (hC3 z hzW hgz_le).1
  have htstar_nonneg : 0 ≤ (m - Λ z) / c := div_nonneg (sub_nonneg.mpr hΛz_le) (le_of_lt hc)
  by_contra hlt
  push Not at hlt
  obtain ⟨t, ht_gt, ht_lt⟩ := exists_gt_of_ofReal_lt htstar_nonneg hlt
  have ht_nonneg : 0 ≤ t := le_trans htstar_nonneg (le_of_lt ht_gt)
  have hlin : Λ (φ 0 z) + c * t ≤ Λ (φ t z) :=
    linear_lower_bound_of_hasDerivAt_ge ht_nonneg fun τ hτ ↦ by
      have hτ_lt : ENNReal.ofReal τ < slowExitTime φ (orbitalDeriv f v) S z :=
        lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hτ.2) ht_lt
      have hφW : φ τ z ∈ W := hinv τ hτ.1 hτ_lt
      have hg_le : |orbitalDeriv f v (φ τ z)| ≤ S :=
        abs_le_of_ofReal_lt_slowExitTime hτ.1 hτ_lt
      exact ⟨_, hφ.hasDerivAt_comp_orbitalDeriv (hΛ.differentiableAt (hW.mem_nhds hφW)),
        (hC3 (φ τ z) hφW hg_le).2⟩
  have hΛt_le : Λ (φ t z) ≤ m :=
    (hC3 (φ t z) (hinv t ht_nonneg ht_lt) (abs_le_of_ofReal_lt_slowExitTime ht_nonneg ht_lt)).1
  rw [φ.map_zero_apply] at hlin
  have hct_gt : m - Λ z < c * t := by
    have := (div_lt_iff₀ hc).mp ht_gt
    linarith
  linarith

/-- Pointwise finite-time escape under the auxiliary-function criterion. -/
theorem slowExitTime_lt_top_of_auxiliary_criterion
    {φ : Flow ℝ E} {f : E → E} {v Λ : E → ℝ} {W : Set E} {S c m : ℝ} {z : E}
    (hφ : IsFlowOf φ f) (hW : IsOpen W) (hΛ : DifferentiableOn ℝ Λ W)
    (hc : 0 < c) (hzW : z ∈ W) (hgz_le : |orbitalDeriv f v z| ≤ S)
    (hinv : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < slowExitTime φ (orbitalDeriv f v) S z →
      φ t z ∈ W)
    (hC3 : ∀ y ∈ W, |orbitalDeriv f v y| ≤ S → Λ y ≤ m ∧ c ≤ orbitalDeriv f Λ y) :
    slowExitTime φ (orbitalDeriv f v) S z < ⊤ :=
  lt_of_le_of_lt
    (slowExitTime_le_of_auxiliary_criterion hφ hW hΛ hc hzW hgz_le hinv hC3)
    ENNReal.ofReal_lt_top

/-- Auxiliary-function criterion for continuous-time transient centers: a candidate point
$x \in \Xi$ is a $v$-transient center whenever a slowly invariant open set $W$ approaching $x$
carries a differentiable scalar function $\Lambda$ on $W$ with $\Lambda \le m$ and
$D \Lambda \ge c > 0$ on $W \cap \{|g| \le S\}$. -/
theorem isTransientCenter_of_auxiliary_criterion
    {φ : Flow ℝ E} {f : E → E} {v Λ : E → ℝ} {W : Set E} {S c m : ℝ} {x : E}
    (hφ : IsFlowOf φ f) (hx : x ∈ candidateSet φ f v)
    (hg_cont : Continuous (orbitalDeriv f v))
    (hW : IsOpen W) (hΛ : DifferentiableOn ℝ Λ W) (hc : 0 < c) (hS : 0 < S)
    (hC1 : ∀ V ∈ 𝓝 x, ∃ z ∈ V ∩ W, |orbitalDeriv f v z| ≤ S)
    (hC2 : ∀ z ∈ W, |orbitalDeriv f v z| ≤ S →
      ∀ t : ℝ, 0 ≤ t →
        ENNReal.ofReal t < slowExitTime φ (orbitalDeriv f v) S z → φ t z ∈ W)
    (hC3 : ∀ y ∈ W, |orbitalDeriv f v y| ≤ S → Λ y ≤ m ∧ c ≤ orbitalDeriv f Λ y) :
    IsTransientCenter φ f v x :=
  isTransientCenter_of_forall_nhds_slowExitTime_lt_top hx hg_cont.abs hS fun V hV ↦ by
    obtain ⟨z, ⟨hzV, hzW⟩, hgz_le⟩ := hC1 V hV
    exact ⟨z, hzV,
      slowExitTime_lt_top_of_auxiliary_criterion hφ hW hΛ hc hzW hgz_le (hC2 z hzW hgz_le) hC3⟩

/-- Under the hypotheses of the auxiliary-function criterion, a candidate point $x \in \Xi$ cannot
belong to the open set $W$. -/
theorem notMem_of_auxiliary_criterion
    {φ : Flow ℝ E} {f : E → E} {v Λ : E → ℝ} {W : Set E} {S c m : ℝ} {x : E}
    (hφ : IsFlowOf φ f) (hx : x ∈ candidateSet φ f v) (hW : IsOpen W)
    (hΛ : DifferentiableOn ℝ Λ W) (hc : 0 < c) (hS : 0 ≤ S)
    (hC2 : ∀ z ∈ W, |orbitalDeriv f v z| ≤ S →
      ∀ t : ℝ, 0 ≤ t →
        ENNReal.ofReal t < slowExitTime φ (orbitalDeriv f v) S z → φ t z ∈ W)
    (hC3 : ∀ y ∈ W, |orbitalDeriv f v y| ≤ S → Λ y ≤ m ∧ c ≤ orbitalDeriv f Λ y) :
    x ∉ W := by
  intro hxW
  have hgx_le : |orbitalDeriv f v x| ≤ S := by
    have h0 := hx 0
    rw [φ.map_zero_apply] at h0
    rwa [h0, abs_zero]
  have htop : slowExitTime φ (orbitalDeriv f v) S x = ⊤ :=
    (slowExitTime_eq_top_iff φ (orbitalDeriv f v) S x).mpr fun t _ ↦ by
      rw [hx t, abs_zero]
      exact hS
  have hlt : slowExitTime φ (orbitalDeriv f v) S x < ⊤ :=
    slowExitTime_lt_top_of_auxiliary_criterion hφ hW hΛ hc hxW hgx_le (hC2 x hxW hgx_le) hC3
  exact lt_irrefl ⊤ (htop ▸ hlt)

/-- Under the hypotheses of the auxiliary-function criterion, the candidate point $x \in \Xi$ lies
on the boundary $\partial W$ of the open set $W$. -/
theorem mem_frontier_of_auxiliary_criterion
    {φ : Flow ℝ E} {f : E → E} {v Λ : E → ℝ} {W : Set E} {S c m : ℝ} {x : E}
    (hφ : IsFlowOf φ f) (hx : x ∈ candidateSet φ f v) (hW : IsOpen W)
    (hΛ : DifferentiableOn ℝ Λ W) (hc : 0 < c) (hS : 0 ≤ S)
    (hC1 : ∀ V ∈ 𝓝 x, ∃ z ∈ V ∩ W, |orbitalDeriv f v z| ≤ S)
    (hC2 : ∀ z ∈ W, |orbitalDeriv f v z| ≤ S →
      ∀ t : ℝ, 0 ≤ t →
        ENNReal.ofReal t < slowExitTime φ (orbitalDeriv f v) S z → φ t z ∈ W)
    (hC3 : ∀ y ∈ W, |orbitalDeriv f v y| ≤ S → Λ y ≤ m ∧ c ≤ orbitalDeriv f Λ y) :
    x ∈ frontier W := by
  refine ⟨?_, ?_⟩
  · rw [mem_closure_iff_nhds]
    intro V hV
    obtain ⟨z, hzVW, _⟩ := hC1 V hV
    exact ⟨z, hzVW⟩
  · rw [hW.interior_eq]
    exact notMem_of_auxiliary_criterion hφ hx hW hΛ hc hS hC2 hC3

end AuxiliaryCriterion

/-! ### Preliminary transport lemma -/

section Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Transport lemma: if an auxiliary observable $\psi$ differentiable on an open set $R$ satisfies
$D \psi \ge c > 0$ on $R \cap \{|g| \le S\} \cap \{\psi < \kappa\}$, and a trajectory starting with
$\psi(z_0) < \kappa$ stays in $R$ until time $\min\{T_S(z_0), \tau_\kappa(z_0)\}$, then
$\min\{T_S(z_0), \tau_\kappa(z_0)\} \le (\kappa - \psi(z_0)) / c$. -/
theorem min_slowExitTime_levelHitTime_le
    {φ : Flow ℝ E} {f : E → E} {v ψ : E → ℝ} {R : Set E} {S κ c : ℝ} {z₀ : E}
    (hφ : IsFlowOf φ f) (hR : IsOpen R) (hψ : DifferentiableOn ℝ ψ R)
    (hc : 0 < c) (hψz : ψ z₀ < κ)
    (hL2 : ∀ t : ℝ, 0 ≤ t →
      ENNReal.ofReal t < min (slowExitTime φ (orbitalDeriv f v) S z₀)
        (levelHitTime φ ψ κ z₀) → φ t z₀ ∈ R)
    (hL3 : ∀ y ∈ R, |orbitalDeriv f v y| ≤ S → ψ y < κ → c ≤ orbitalDeriv f ψ y) :
    min (slowExitTime φ (orbitalDeriv f v) S z₀) (levelHitTime φ ψ κ z₀) ≤
      ENNReal.ofReal ((κ - ψ z₀) / c) := by
  have htstar_nonneg : 0 ≤ (κ - ψ z₀) / c :=
    div_nonneg (sub_nonneg.mpr (le_of_lt hψz)) (le_of_lt hc)
  by_contra hlt
  push Not at hlt
  obtain ⟨t, ht_gt, ht_lt⟩ := exists_gt_of_ofReal_lt htstar_nonneg hlt
  have ht_nonneg : 0 ≤ t := le_trans htstar_nonneg (le_of_lt ht_gt)
  have hlin : ψ (φ 0 z₀) + c * t ≤ ψ (φ t z₀) :=
    linear_lower_bound_of_hasDerivAt_ge ht_nonneg fun τ hτ ↦ by
      have hτ_lt : ENNReal.ofReal τ <
          min (slowExitTime φ (orbitalDeriv f v) S z₀) (levelHitTime φ ψ κ z₀) :=
        lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hτ.2) ht_lt
      have hφR : φ τ z₀ ∈ R := hL2 τ hτ.1 hτ_lt
      have hg_le : |orbitalDeriv f v (φ τ z₀)| ≤ S :=
        abs_le_of_ofReal_lt_slowExitTime hτ.1 (lt_of_lt_of_le hτ_lt (min_le_left _ _))
      have hψ_lt : ψ (φ τ z₀) < κ :=
        lt_of_ofReal_lt_levelHitTime hτ.1 (lt_of_lt_of_le hτ_lt (min_le_right _ _))
      exact ⟨_, hφ.hasDerivAt_comp_orbitalDeriv (hψ.differentiableAt (hR.mem_nhds hφR)),
        hL3 (φ τ z₀) hφR hg_le hψ_lt⟩
  have hψt_lt : ψ (φ t z₀) < κ :=
    lt_of_ofReal_lt_levelHitTime ht_nonneg (lt_of_lt_of_le ht_lt (min_le_right _ _))
  rw [φ.map_zero_apply] at hlin
  have hct_gt : κ - ψ z₀ < c * t := by
    have := (div_lt_iff₀ hc).mp ht_gt
    linarith
  linarith

end Transport

section TransportBridge

variable {E : Type*} [TopologicalSpace E]

/-- Finite-time escape bridge from the transport lemma: if $\min\{T_S(z_0), \tau_\kappa(z_0)\} <
\infty$, $t \mapsto \psi(\varphi_t z_0)$ is continuous with $\psi(z_0) < \kappa$, and any point
reached at the first hitting time of level $\kappa$ along an $S$-slow trajectory escapes in finite
time, then $T_S(z_0) < \infty$. -/
theorem slowExitTime_lt_top_of_levelHitTime_escape
    {φ : Flow ℝ E} {g ψ : E → ℝ} {S κ : ℝ} {z₀ : E}
    (hmin : min (slowExitTime φ g S z₀) (levelHitTime φ ψ κ z₀) < ⊤)
    (hcont : Continuous (fun t ↦ ψ (φ t z₀))) (hψz : ψ z₀ < κ)
    (hesc : ∀ t : ℝ, 0 < t → ψ (φ t z₀) = κ →
      (∀ s ∈ Set.Ico 0 t, ψ (φ s z₀) < κ) →
      (∀ s : ℝ, 0 ≤ s → |g (φ s z₀)| ≤ S) →
      slowExitTime φ g S (φ t z₀) < ⊤) :
    slowExitTime φ g S z₀ < ⊤ := by
  by_contra hnot
  have htop : slowExitTime φ g S z₀ = ⊤ :=
    by_contra fun hne ↦ hnot (lt_top_iff_ne_top.mpr hne)
  have hhit_fin : levelHitTime φ ψ κ z₀ < ⊤ := by
    simpa only [htop, min_eq_right le_top] using hmin
  obtain ⟨hτ_pos, hτ_eq, hτ_before⟩ := levelHitTime_attained hcont hψz hhit_fin
  have hslow_all : ∀ s : ℝ, 0 ≤ s → |g (φ s z₀)| ≤ S :=
    (slowExitTime_eq_top_iff φ g S z₀).mp htop
  have htail : slowExitTime φ g S (φ (levelHitTime φ ψ κ z₀).toReal z₀) < ⊤ :=
    hesc _ hτ_pos hτ_eq hτ_before hslow_all
  have hshift := slowExitTime_shift_le φ g S (le_of_lt hτ_pos) z₀
  have hlt : slowExitTime φ g S z₀ < ⊤ :=
    lt_of_le_of_lt hshift (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, htail⟩)
  exact lt_irrefl ⊤ (htop ▸ hlt)

end TransportBridge

end Dynamics
