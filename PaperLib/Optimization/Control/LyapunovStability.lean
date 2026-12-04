module

public import PaperLib.Analysis.ODE.BarbashinKrasovskii
public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.LyapunovComparison
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Analysis.ODE.SetLasalle
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Lyapunov's Direct Method, LaSalle's Invariance Principle, and Barbalat's Lemma

This module provides control-theoretic stability theorems for autonomous ordinary differential
equations $\dot{x} = f(x)$ on proper real normed spaces, extending the core predicates
`ODE.IsLyapunovStable`, `ODE.IsLocallyAsymptoticallyStable`,
`ODE.IsGloballyAsymptoticallyStableIn`, and `ODE.IsPositivelyInvariant` from
`PaperLib.Analysis.ODE.PlanarEquilibrium`.

## Main declarations

- **Lyapunov's direct method**:
  - `ODE.isLyapunovStable_of_lyapunovOn`: local Lyapunov stability from a positive-definite
    differentiable Lyapunov function $V$ with $V'(x)(f(x)) \le 0$ on an open neighborhood $D$.
  - `ODE.isLocallyAsymptoticallyStable_of_lyapunov`: local asymptotic stability when additionally
    $f$ and $V'$ are continuous on $D$ and $V'(x)(f(x)) < 0$ on $D \setminus \{x_0\}$.
  - `ODE.exists_norm_le_of_radiallyUnbounded_lyapunov`: uniform norm boundedness of global forward
    solutions from a radially unbounded Lyapunov function ($V(x) \to +\infty$ along
    `Filter.cocompact E`) with $V'(x)(f(x)) \le 0$.
  - `ODE.isGloballyAsymptoticallyStableIn_univ_of_cocompact_lyapunov`: global asymptotic stability
    in `Set.univ` from a radially unbounded strictly dissipative Lyapunov function.
- **LaSalle's invariance principle and Barbashin–Krasovskii corollaries**:
  - `ODE.largestForwardInvariant`: the largest subset of $S$ consisting of initial states of global
    forward solutions remaining in $S$, with unfolding and invariance API
    (`ODE.largestForwardInvariant_def`, `ODE.mem_largestForwardInvariant_iff`,
    `ODE.largestForwardInvariant_subset`, `ODE.mem_largestForwardInvariant_of_sol`,
    `ODE.largestForwardInvariant_isPositivelyInvariant`,
    `ODE.subset_largestForwardInvariant_of_isPositivelyInvariant`).
  - `ODE.tendsto_infDist_zero_of_compact_lasalle`: convergence of a forward trajectory in a compact
    set $\Omega$ to the largest forward-invariant subset $M \subseteq \{y \in \Omega \mid
    V'(y)(f(y)) = 0\}$.
  - `ODE.isLocallyAsymptoticallyStable_of_lasalle`: local Barbashin–Krasovskii asymptotic stability
    under negative-semidefinite dissipation and trivial invariance of $\{V' \cdot f = 0\}$.
  - `ODE.isGloballyAsymptoticallyStableIn_univ_of_lasalle`: global Barbashin–Krasovskii asymptotic
    stability with radial unboundedness along `Filter.cocompact E`.
- **Barbalat's lemma (derivative form)**:
  - `ODE.tendsto_deriv_zero_of_tendsto_of_uniformContinuousOn`: convergence $f'(t) \to 0$ when
    $f(t) \to L$ and $f'$ is uniformly continuous on $[a, \infty)$.
  - `ODE.tendsto_deriv_zero_of_tendsto_of_uniformContinuous`: global uniform-continuity corollary.
  - `ODE.tendsto_deriv_zero_of_tendsto_of_secondDeriv_bounded`: bounded-second-derivative
    corollary.
- **Worked example**:
  - `ODE.dampedOscillator_isGloballyAsymptoticallyStableIn`: global asymptotic stability of the
    damped harmonic oscillator $(x, y) \mapsto (y, -x - y)$ via LaSalle's principle.

## Axioms

All results in this module rely strictly on standard Lean axioms.
-/

public section

open Filter Function Metric Set Bornology
open scoped NNReal Topology

namespace ODE

/-! ## 1. Auxiliary Compactness and Monotonicity Helpers -/

private lemma isCompact_sublevel_of_cocompact {E : Type*} [SeminormedAddCommGroup E]
    {V : E → ℝ} (hV : Continuous V) (hrad : Tendsto V (cocompact E) atTop)
    (c : ℝ) : IsCompact {x : E | V x ≤ c} := by
  have hmem : {x : E | c < V x} ∈ cocompact E := hrad (Ioi_mem_atTop c)
  rw [mem_cocompact] at hmem
  obtain ⟨K, hK, hKsub⟩ := hmem
  have hsub : {x : E | V x ≤ c} ⊆ K := by
    intro x hx
    by_contra hxK
    have hgt : c < V x := hKsub hxK
    have hle : V x ≤ c := hx
    linarith
  exact hK.of_isClosed_subset (isClosed_le hV continuous_const) hsub

private lemma tendsto_cobounded_of_tendsto_cocompact {E : Type*} [SeminormedAddCommGroup E]
    [ProperSpace E] {V : E → ℝ} (hrad : Tendsto V (cocompact E) atTop) :
    Tendsto V (cobounded E) atTop := by
  rwa [Metric.cobounded_eq_cocompact]

private lemma lyapunov_le_of_local_in_domain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {D : Set E} {V : E → ℝ} {V' : E → E →L[ℝ] ℝ} {T : ℝ} {x : ℝ → E}
    (hV : ContinuousOn V D) (hV' : ∀ y ∈ D, HasFDerivAt V (V' y) y)
    (hdiss : ∀ y ∈ D, V' y (f y) ≤ 0)
    (hx : IsLocalForwardODESol f univ (x 0) T x) (hxD : ∀ s ∈ Icc 0 T, x s ∈ D)
    {t : ℝ} (ht : t ∈ Icc 0 T) : V (x t) ≤ V (x 0) := by
  have hle := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := V ∘ x)
    (V' := fun s ↦ V' (x s) (f (x s))) (lam := 0)
    (hV.comp hx.continuousOn fun s hs ↦ hxD s hs)
    (fun s hs ↦ (hV' (x s) (hxD s (Ico_subset_Icc_self hs))).comp_hasDerivWithinAt s
      (hx.hasDerivWithinAt_Ici hs))
    (fun s hs ↦ by simpa using hdiss (x s) (hxD s (Ico_subset_Icc_self hs))) ht
  simpa only [Function.comp_apply, zero_mul, neg_zero, Real.exp_zero, mul_one] using hle

private lemma lyapunov_antitoneOn_of_global {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {D : Set E} {V : E → ℝ} {V' : E → E →L[ℝ] ℝ} {x : ℝ → E}
    (hV : ContinuousOn V D) (hV' : ∀ y ∈ D, HasFDerivAt V (V' y) y)
    (hdiss : ∀ y ∈ D, V' y (f y) ≤ 0)
    (hx : IsGlobalForwardODESol f univ (x 0) x) (hxD : ∀ t ≥ 0, x t ∈ D) :
    AntitoneOn (V ∘ x) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ h12
  have hshift : IsGlobalForwardODESol f univ (x (0 + t₁)) (fun s ↦ x (s + t₁)) := by
    simpa [zero_add] using hx.shift ht₁
  have hloc := hshift.restrict_Icc (sub_nonneg.mpr h12)
  have hle := lyapunov_le_of_local_in_domain hV hV' hdiss hloc
    (fun s hs ↦ hxD (s + t₁) (add_nonneg hs.1 ht₁)) ⟨sub_nonneg.mpr h12, le_rfl⟩
  simpa [Function.comp_apply, sub_add_cancel] using hle

/-! ## 2. Lyapunov's Direct Method -/

section DirectMethod

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- **Lyapunov's direct stability theorem on an open domain**: if `D` is open with `x₀ ∈ D`,
`f x₀ = 0`, and `V : E → ℝ` is continuous on `D`, positive definite at `x₀`, and Fréchet
differentiable on `D` with `V' x (f x) ≤ 0`, then `x₀` is Lyapunov stable. -/
theorem isLyapunovStable_of_lyapunovOn {f : E → E} {D : Set E} {x₀ : E} {V : E → ℝ}
    {V' : E → E →L[ℝ] ℝ} (hD : IsOpen D) (hx₀ : x₀ ∈ D) (hf0 : f x₀ = 0)
    (hV : ContinuousOn V D) (hV0 : V x₀ = 0) (hVpos : ∀ x ∈ D, x ≠ x₀ → 0 < V x)
    (hV' : ∀ x ∈ D, HasFDerivAt V (V' x) x) (hdiss : ∀ x ∈ D, V' x (f x) ≤ 0) :
    IsLyapunovStable f x₀ := by
  refine ⟨hf0, fun ε hε ↦ ?_⟩
  by_cases hsub : Subsingleton E
  · refine ⟨1, zero_lt_one, fun T _ x _ _ t _ ↦ ?_⟩
    have heq : x t = x₀ := Subsingleton.elim _ _
    simpa [heq] using hε
  · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨ρ, hρ, hballD⟩ := Metric.isOpen_iff.mp hD x₀ hx₀
    let r : ℝ := min (ε / 2) (ρ / 2)
    have hr_pos : 0 < r := lt_min (half_pos hε) (half_pos hρ)
    have hr_lt_ε : r < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have hclosed_sub : closedBall x₀ r ⊆ D := by
      intro y hy
      apply hballD
      have hle : dist y x₀ ≤ r := mem_closedBall.mp hy
      exact hle.trans_lt (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ))
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hne : (sphere x₀ r).Nonempty := by
      refine ⟨x₀ + (r / ‖v‖) • v, ?_⟩
      rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hr_pos (norm_pos_iff.mpr hv)), div_mul_cancel₀ _ hv_norm]
    have hsph_sub : sphere x₀ r ⊆ D := sphere_subset_closedBall.trans hclosed_sub
    obtain ⟨y, hy_mem, hy_min⟩ :=
      (isCompact_sphere x₀ r).exists_isMinOn hne (hV.mono hsph_sub)
    have hy_ne : y ≠ x₀ := by
      intro heq
      rw [mem_sphere_iff_norm, heq, sub_self, norm_zero] at hy_mem
      linarith
    have hα_pos : 0 < V y := hVpos y (hsph_sub hy_mem) hy_ne
    have hV_contAt : ContinuousAt V x₀ := hV.continuousAt (hD.mem_nhds hx₀)
    obtain ⟨δ₀, hδ₀, hδ₀_ball⟩ := Metric.continuousAt_iff.mp hV_contAt (V y) hα_pos
    refine ⟨min δ₀ r, lt_min hδ₀ hr_pos, fun T hT x hx hx0 t ht ↦ ?_⟩
    have hlt_r : ‖x t - x₀‖ < r := by
      by_contra hnot
      have hge : r ≤ ‖x t - x₀‖ := not_lt.mp hnot
      let S : Set ℝ := {s ∈ Icc 0 T | r ≤ ‖x s - x₀‖}
      have hS_ne : S.Nonempty := ⟨t, ht, hge⟩
      have hS_bdd : BddBelow S := ⟨0, fun s hs ↦ hs.1.1⟩
      have hS_closed : IsClosed S := by
        have hcont_norm : ContinuousOn (fun s ↦ ‖x s - x₀‖) (Icc 0 T) :=
          (hx.continuousOn.sub continuousOn_const).norm
        have hpre : S = Icc 0 T ∩ (fun s ↦ ‖x s - x₀‖) ⁻¹' Ici r := rfl
        rw [hpre]
        exact hcont_norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      let tStar : ℝ := sInf S
      have htStar_mem : tStar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
      have htStar_le_T : tStar ≤ T := htStar_mem.1.2
      have htStar_nonneg : 0 ≤ tStar := htStar_mem.1.1
      have hx0_lt_r : ‖x 0 - x₀‖ < r := hx0.trans_le (min_le_right δ₀ r)
      have htStar_pos : 0 < tStar := by
        by_contra hle0
        have hzero : tStar = 0 := le_antisymm (not_lt.mp hle0) htStar_nonneg
        have : r ≤ ‖x 0 - x₀‖ := hzero ▸ htStar_mem.2
        linarith
      have hstay : ∀ s ∈ Icc 0 tStar, ‖x s - x₀‖ ≤ r := by
        intro s hs
        by_cases hlt_s : s < tStar
        · by_contra hnot_le
          have hs_mem : s ∈ S :=
            ⟨⟨hs.1, hs.2.trans htStar_le_T⟩, le_of_lt (not_le.mp hnot_le)⟩
          have : tStar ≤ s := csInf_le hS_bdd hs_mem
          linarith
        · have hs_eq : s = tStar := le_antisymm hs.2 (not_lt.mp hlt_s)
          subst hs_eq
          have hcont_tStar : ContinuousWithinAt (fun u ↦ ‖x u - x₀‖) (Icc 0 tStar) tStar :=
            ((hx.continuousOn.mono (Icc_subset_Icc_right htStar_le_T)).sub
              continuousOn_const).norm tStar ⟨htStar_nonneg, le_rfl⟩
          have hlim_le : ‖x tStar - x₀‖ ≤ r := by
            by_contra hgt
            obtain ⟨δ₁, hδ₁, hδ₁_near⟩ :=
              Metric.continuousWithinAt_iff.mp hcont_tStar (‖x tStar - x₀‖ - r) (by linarith)
            let u : ℝ := max 0 (tStar - δ₁ / 2)
            have hu_lt : u < tStar := max_lt htStar_pos (by linarith)
            have hu_mem : u ∈ Icc 0 tStar := ⟨le_max_left _ _, hu_lt.le⟩
            have hu_dist : dist u tStar < δ₁ := by
              rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu_lt.le), neg_sub]
              have : tStar - δ₁ / 2 ≤ u := le_max_right _ _
              linarith
            have hnear := hδ₁_near hu_mem hu_dist
            rw [Real.dist_eq] at hnear
            have hu_ge : r ≤ ‖x u - x₀‖ := by
              have := (abs_lt.mp hnear).1
              linarith
            have hu_S : u ∈ S := ⟨⟨hu_mem.1, hu_mem.2.trans htStar_le_T⟩, hu_ge⟩
            exact not_lt_of_ge (csInf_le hS_bdd hu_S) hu_lt
          exact hlim_le
      have hx_tStar_sph : x tStar ∈ sphere x₀ r := by
        rw [mem_sphere_iff_norm]
        exact le_antisymm (hstay tStar ⟨htStar_nonneg, le_rfl⟩) htStar_mem.2
      have hx_subD : ∀ s ∈ Icc 0 tStar, x s ∈ D := fun s hs ↦
        hclosed_sub (mem_closedBall_iff_norm.mpr (hstay s hs))
      have hloc_tStar : IsLocalForwardODESol f univ (x 0) tStar x :=
        hx.restrict_Icc htStar_nonneg htStar_le_T
      have hV_le : V (x tStar) ≤ V (x 0) :=
        lyapunov_le_of_local_in_domain hV hV' hdiss hloc_tStar hx_subD ⟨htStar_nonneg, le_rfl⟩
      have hVx0_lt : V (x 0) < V y := by
        have hd : dist (x 0) x₀ < δ₀ := by
          simpa [dist_eq_norm] using hx0.trans_le (min_le_left δ₀ r)
        have hbd := hδ₀_ball hd
        rw [hV0, Real.dist_eq, sub_zero] at hbd
        exact (abs_lt.mp hbd).2
      have hmin_le : V y ≤ V (x tStar) := hy_min hx_tStar_sph
      linarith
    exact hlt_r.trans hr_lt_ε

/-- **Lyapunov's direct local asymptotic stability theorem**: under the hypotheses of
`ODE.isLyapunovStable_of_lyapunovOn` together with continuity of `f` and `V'` on `D` and strict
dissipation `V' x (f x) < 0` on `D \ {x₀}`, `x₀` is locally asymptotically stable. -/
theorem isLocallyAsymptoticallyStable_of_lyapunov {f : E → E} {D : Set E} {x₀ : E} {V : E → ℝ}
    {V' : E → E →L[ℝ] ℝ} (hD : IsOpen D) (hx₀ : x₀ ∈ D) (hf0 : f x₀ = 0)
    (hf : ContinuousOn f D) (hV : ContinuousOn V D) (hV'_cont : ContinuousOn V' D)
    (hV0 : V x₀ = 0) (hVpos : ∀ x ∈ D, x ≠ x₀ → 0 < V x)
    (hV' : ∀ x ∈ D, HasFDerivAt V (V' x) x) (hdiss : ∀ x ∈ D, x ≠ x₀ → V' x (f x) < 0) :
    IsLocallyAsymptoticallyStable f x₀ := by
  have hdiss_le : ∀ x ∈ D, V' x (f x) ≤ 0 := fun x hx ↦ by
    by_cases hxeq : x = x₀
    · rw [hxeq, hf0, map_zero]
    · exact (hdiss x hx hxeq).le
  have hstab : IsLyapunovStable f x₀ :=
    isLyapunovStable_of_lyapunovOn hD hx₀ hf0 hV hV0 hVpos hV' hdiss_le
  refine ⟨hstab, ?_⟩
  obtain ⟨ρ, hρ, hballD⟩ := Metric.isOpen_iff.mp hD x₀ hx₀
  let r : ℝ := ρ / 2
  have hr_pos : 0 < r := half_pos hρ
  have hclosed_sub : closedBall x₀ r ⊆ D := fun y hy ↦
    hballD ((mem_closedBall.mp hy).trans_lt (half_lt_self hρ))
  obtain ⟨δ, hδ, hstay⟩ := hstab.norm_lt_of_global hr_pos
  refine ⟨δ, hδ, fun x hx hx0 ↦ ?_⟩
  have hx_ball : ∀ t ≥ 0, x t ∈ closedBall x₀ r := fun t ht ↦
    mem_closedBall_iff_norm.mpr (hstay x hx hx0 t ht).le
  have hx_D : ∀ t ≥ 0, x t ∈ D := fun t ht ↦ hclosed_sub (hx_ball t ht)
  have hV_nonneg : ∀ t ≥ 0, 0 ≤ V (x t) := fun t ht ↦ by
    by_cases hxt : x t = x₀
    · rw [hxt, hV0]
    · exact (hVpos (x t) (hx_D t ht) hxt).le
  have hV_anti : AntitoneOn (V ∘ x) (Ici 0) :=
    lyapunov_antitoneOn_of_global hV hV' hdiss_le hx hx_D
  have hV_tendsto_zero : Tendsto (fun t ↦ V (x t)) atTop (𝓝 0) := by
    let S : Set ℝ := (V ∘ x) '' Ici 0
    have hS_ne : S.Nonempty := ⟨V (x 0), 0, le_rfl, rfl⟩
    have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hV_nonneg t ht⟩
    let L : ℝ := sInf S
    have hL_nonneg : 0 ≤ L := le_csInf hS_ne (by rintro _ ⟨t, ht, rfl⟩; exact hV_nonneg t ht)
    have hL_zero : L = 0 := by
      by_contra hL_ne
      have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hL_ne)
      have hV_contAt : ContinuousAt V x₀ := hV.continuousAt (hD.mem_nhds hx₀)
      obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.mp hV_contAt L hL_pos
      have hx_far : ∀ t ≥ 0, η ≤ ‖x t - x₀‖ := by
        intro t ht
        by_contra hlt
        have hd : dist (x t) x₀ < η := by simpa [dist_eq_norm] using not_le.mp hlt
        have hbd := hη_ball hd
        rw [hV0, Real.dist_eq, sub_zero] at hbd
        have hVt_lt : V (x t) < L := (abs_lt.mp hbd).2
        have hL_le : L ≤ V (x t) := csInf_le hS_bdd ⟨t, ht, rfl⟩
        linarith
      let A : Set E := {y : E | η ≤ ‖y - x₀‖ ∧ ‖y - x₀‖ ≤ r}
      have hA_sub_closed : A ⊆ closedBall x₀ r := fun y hy ↦ mem_closedBall_iff_norm.mpr hy.2
      have hA_sub_D : A ⊆ D := hA_sub_closed.trans hclosed_sub
      have hA_closed : IsClosed A :=
        (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
          (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)
      have hA_compact : IsCompact A :=
        (isCompact_closedBall x₀ r).of_isClosed_subset hA_closed hA_sub_closed
      have hA_ne : A.Nonempty := ⟨x 0, hx_far 0 le_rfl, (hstay x hx hx0 0 le_rfl).le⟩
      have hcont_d : ContinuousOn (fun y ↦ V' y (f y)) A :=
        (hV'_cont.mono hA_sub_D).clm_apply (hf.mono hA_sub_D)
      obtain ⟨yMax, hyMax_mem, hyMax⟩ := hA_compact.exists_isMaxOn hA_ne hcont_d
      have hyMax_ne : yMax ≠ x₀ := by
        intro heq
        have : η ≤ ‖yMax - x₀‖ := hyMax_mem.1
        rw [heq, sub_self, norm_zero] at this
        linarith
      let γ : ℝ := -(V' yMax (f yMax))
      have hγ_pos : 0 < γ := neg_pos.mpr (hdiss yMax (hA_sub_D hyMax_mem) hyMax_ne)
      have hV_lin : ∀ t ≥ 0, V (x t) ≤ V (x 0) - γ * t := by
        intro t ht
        let g : ℝ → ℝ := fun s ↦ V (x s) + γ * s
        have hg_cont : ContinuousOn g (Icc 0 t) :=
          ((hV.comp (hx.continuousOn.mono Icc_subset_Ici_self)
            (fun s hs ↦ hx_D s hs.1))).add (continuousOn_const.mul continuousOn_id)
        have hg_deriv : ∀ s ∈ Ico 0 t,
            HasDerivWithinAt g (V' (x s) (f (x s)) + γ) (Ici s) s := fun s hs ↦ by
          have h1 : HasDerivWithinAt (V ∘ x) (V' (x s) (f (x s))) (Ici s) s :=
            (hV' (x s) (hx_D s hs.1)).comp_hasDerivWithinAt s (hx.hasDerivWithinAt_Ici hs.1)
          have h2 : HasDerivWithinAt (fun u : ℝ ↦ γ * u) γ (Ici s) s := by
            simpa using ((hasDerivAt_id s).const_mul γ).hasDerivWithinAt
          exact h1.add h2
        have hg_nonpos : ∀ s ∈ Ico 0 t, V' (x s) (f (x s)) + γ ≤ -0 * g s := fun s hs ↦ by
          have hxs_A : x s ∈ A := ⟨hx_far s hs.1, (hstay x hx hx0 s hs.1).le⟩
          have hle_max : V' (x s) (f (x s)) ≤ V' yMax (f yMax) := hyMax hxs_A
          dsimp [γ]
          linarith
        have hle := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := g)
          (V' := fun s ↦ V' (x s) (f (x s)) + γ) (lam := 0)
          hg_cont hg_deriv hg_nonpos ⟨ht, le_rfl⟩
        simp only [g, mul_zero, add_zero, neg_zero, zero_mul, Real.exp_zero, mul_one] at hle
        linarith
      let T : ℝ := (V (x 0) + 1) / γ
      have hT_nonneg : 0 ≤ T := by
        have hV0_nn : 0 ≤ V (x 0) := hV_nonneg 0 le_rfl
        positivity
      have hVT := hV_lin T hT_nonneg
      have hγT : γ * T = V (x 0) + 1 := mul_div_cancel₀ _ hγ_pos.ne'
      have hVT_nn : 0 ≤ V (x T) := hV_nonneg T hT_nonneg
      linarith
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hL_lt : sInf S < ε := by rwa [show sInf S = L from rfl, hL_zero]
    obtain ⟨_, ⟨T, hT, rfl⟩, hVT_lt⟩ := exists_lt_of_csInf_lt hS_ne hL_lt
    refine ⟨T, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := hT.trans ht
    have hVt_le : V (x t) ≤ V (x T) := hV_anti hT ht0 ht
    have hVt_nn : 0 ≤ V (x t) := hV_nonneg t ht0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hVt_nn]
    exact hVt_le.trans_lt hVT_lt
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_cases hge_r : r ≤ ε
  · exact ⟨0, fun t ht ↦ by
      rw [dist_eq_norm]
      exact (hstay x hx hx0 t ht).trans_le hge_r⟩
  · have hε_lt_r : ε < r := not_le.mp hge_r
    let B : Set E := {y : E | ε ≤ ‖y - x₀‖ ∧ ‖y - x₀‖ ≤ r}
    by_cases hB_ne : B.Nonempty
    · have hB_sub_closed : B ⊆ closedBall x₀ r := fun y hy ↦ mem_closedBall_iff_norm.mpr hy.2
      have hB_sub_D : B ⊆ D := hB_sub_closed.trans hclosed_sub
      have hB_closed : IsClosed B :=
        (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
          (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)
      have hB_compact : IsCompact B :=
        (isCompact_closedBall x₀ r).of_isClosed_subset hB_closed hB_sub_closed
      obtain ⟨yMin, hyMin_mem, hyMin⟩ := hB_compact.exists_isMinOn hB_ne (hV.mono hB_sub_D)
      have hyMin_ne : yMin ≠ x₀ := by
        intro heq
        have : ε ≤ ‖yMin - x₀‖ := hyMin_mem.1
        rw [heq, sub_self, norm_zero] at this
        linarith
      have hm_pos : 0 < V yMin := hVpos yMin (hB_sub_D hyMin_mem) hyMin_ne
      obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hV_tendsto_zero (V yMin) hm_pos
      refine ⟨max 0 T, fun t ht ↦ ?_⟩
      have ht0 : 0 ≤ t := (le_max_left 0 T).trans ht
      have htT : T ≤ t := (le_max_right 0 T).trans ht
      have hVt_lt : V (x t) < V yMin := by
        have hbd := hT t htT
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hV_nonneg t ht0)] at hbd
        exact hbd
      rw [dist_eq_norm]
      by_contra hnot
      have hxt_B : x t ∈ B := ⟨not_lt.mp hnot, (hstay x hx hx0 t ht0).le⟩
      have hmin_le : V yMin ≤ V (x t) := hyMin hxt_B
      linarith
    · refine ⟨0, fun t ht ↦ ?_⟩
      rw [dist_eq_norm]
      by_contra hnot
      exact hB_ne ⟨x t, not_lt.mp hnot, (hstay x hx hx0 t ht).le⟩

omit [ProperSpace E] in
/-- **Uniform norm boundedness from a radially unbounded Lyapunov function**: if `V : E → ℝ` is
continuous, satisfies `Tendsto V (Filter.cocompact E) atTop`, and satisfies `V' x (f x) ≤ 0`
everywhere, then every global forward ODE solution has uniformly bounded norm on `[0, ∞)`. -/
theorem exists_norm_le_of_radiallyUnbounded_lyapunov {f : E → E} {V : E → ℝ}
    {V' : E → E →L[ℝ] ℝ} (hV : Continuous V) (hrad : Tendsto V (cocompact E) atTop)
    (hV' : ∀ x, HasFDerivAt V (V' x) x) (hdiss : ∀ x, V' x (f x) ≤ 0)
    {x : ℝ → E} (hx : IsGlobalForwardODESol f univ (x 0) x) :
    ∃ R : ℝ, ∀ t ≥ 0, ‖x t‖ ≤ R := by
  have hK : IsCompact {y : E | V y ≤ V (x 0)} :=
    isCompact_sublevel_of_cocompact hV hrad (V (x 0))
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  refine ⟨R, fun t ht ↦ ?_⟩
  have hle : V (x t) ≤ V (x 0) :=
    lyapunov_le_of_local_in_domain hV.continuousOn (fun y _ ↦ hV' y) (fun y _ ↦ hdiss y)
      (hx.restrict_Icc ht) (fun _ _ ↦ mem_univ _) ⟨ht, le_rfl⟩
  have hmem : x t ∈ closedBall (0 : E) R := hR hle
  simpa [mem_closedBall_zero_iff] using hmem

/-- **Global asymptotic stability via a radially unbounded Lyapunov function (cocompact form)**:
if `f` is continuous with `f x₀ = 0`, `V` is continuously differentiable, positive definite at
`x₀`, radially unbounded (`Tendsto V (Filter.cocompact E) atTop`), and strictly dissipative
(`V' x (f x) < 0` for `x ≠ x₀`), then `x₀` is globally asymptotically stable in `Set.univ`. -/
theorem isGloballyAsymptoticallyStableIn_univ_of_cocompact_lyapunov {f : E → E} {V : E → ℝ}
    {V' : E → E →L[ℝ] ℝ} {x₀ : E} (hf : Continuous f) (hf0 : f x₀ = 0)
    (hV'_cont : Continuous V') (hV0 : V x₀ = 0)
    (hVpos : ∀ x ≠ x₀, 0 < V x) (hrad : Tendsto V (cocompact E) atTop)
    (hV' : ∀ x, HasFDerivAt V (V' x) x) (hdiss : ∀ x ≠ x₀, V' x (f x) < 0) :
    IsGloballyAsymptoticallyStableIn f univ x₀ :=
  isGloballyAsymptoticallyStableIn_univ_of_lyapunov hf hf0 hV' hV'_cont hV0 hVpos
    (tendsto_norm_cobounded_of_tendsto_atTop (tendsto_cobounded_of_tendsto_cocompact hrad)) hdiss

end DirectMethod

/-! ## 3. LaSalle's Invariance Principle and Barbashin–Krasovskii Corollaries -/

section LaSalleInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **largest forward-invariant subset** of `S` for $\dot{x} = f(x)$, consisting of all points
`y ∈ S` from which there exists a global forward ODE solution remaining in `S` for all `t ≥ 0`. -/
def largestForwardInvariant (f : E → E) (S : Set E) : Set E :=
  {y ∈ S | ∃ z : ℝ → E, IsGlobalForwardODESol f univ y z ∧ ∀ t ≥ 0, z t ∈ S}

/-- Defining equality for `ODE.largestForwardInvariant`. -/
theorem largestForwardInvariant_def (f : E → E) (S : Set E) :
    largestForwardInvariant f S =
      {y ∈ S | ∃ z : ℝ → E, IsGlobalForwardODESol f univ y z ∧ ∀ t ≥ 0, z t ∈ S} := by
  rfl

/-- Membership characterization for `ODE.largestForwardInvariant`. -/
theorem mem_largestForwardInvariant_iff {f : E → E} {S : Set E} {y : E} :
    y ∈ largestForwardInvariant f S ↔
      y ∈ S ∧ ∃ z : ℝ → E, IsGlobalForwardODESol f univ y z ∧ ∀ t ≥ 0, z t ∈ S := by
  rfl

/-- `ODE.largestForwardInvariant f S` is a subset of `S`. -/
theorem largestForwardInvariant_subset (f : E → E) (S : Set E) :
    largestForwardInvariant f S ⊆ S := fun _ hy ↦ hy.1

/-- Every point on a global forward ODE solution staying inside `S` belongs to
`ODE.largestForwardInvariant f S`. -/
theorem mem_largestForwardInvariant_of_sol {f : E → E} {S : Set E} {z : ℝ → E}
    (hz : IsGlobalForwardODESol f univ (z 0) z) (hzS : ∀ t ≥ 0, z t ∈ S) {t : ℝ} (ht : 0 ≤ t) :
    z t ∈ largestForwardInvariant f S :=
  ⟨hzS t ht, fun s ↦ z (s + t), hz.shift ht, fun s hs ↦ hzS (s + t) (add_nonneg hs ht)⟩

/-- Any subset `M ⊆ S` whose points all admit global forward solutions remaining in `M` is
contained in `ODE.largestForwardInvariant f S`. -/
theorem subset_largestForwardInvariant_of_isPositivelyInvariant {f : E → E} {S M : Set E}
    (hMS : M ⊆ S) (hinv : IsPositivelyInvariant f M)
    (hex : ∀ y ∈ M, ∃ z : ℝ → E, IsGlobalForwardODESol f univ y z) :
    M ⊆ largestForwardInvariant f S := by
  intro y hy
  obtain ⟨z, hz⟩ := hex y hy
  refine ⟨hMS hy, z, hz, fun t ht ↦ hMS ?_⟩
  have hz' : IsGlobalForwardODESol f univ (z 0) z := by rwa [hz.apply_zero]
  exact hinv z hz' (by rwa [hz.apply_zero]) t ht

/-- If forward solutions from points of `ODE.largestForwardInvariant f S` are unique, then
`ODE.largestForwardInvariant f S` is positively invariant. -/
theorem largestForwardInvariant_isPositivelyInvariant {f : E → E} {S : Set E}
    (huniq : ∀ y ∈ largestForwardInvariant f S, ∀ z₁ z₂ : ℝ → E,
      IsGlobalForwardODESol f univ y z₁ → IsGlobalForwardODESol f univ y z₂ →
      EqOn z₁ z₂ (Ici 0)) :
    IsPositivelyInvariant f (largestForwardInvariant f S) := by
  rw [isPositivelyInvariant_iff]
  intro x hx hx0 t ht
  obtain ⟨_, z, hz, hzS⟩ := (mem_largestForwardInvariant_iff.mp hx0)
  have heq : EqOn x z (Ici 0) := huniq (x 0) hx0 x z hx hz
  have hxS : ∀ s ≥ 0, x s ∈ S := fun s hs ↦ by
    rw [heq hs]
    exact hzS s hs
  exact mem_largestForwardInvariant_of_sol hx hxS ht

/-- **LaSalle's invariance principle on a compact set**: let `Ω ⊆ D` be compact, `f`, `V`, `V'`
continuous on `D`, `V` Fréchet differentiable on `D` with `V' y (f y) ≤ 0` on `Ω`. Setting
`E_set = {y ∈ Ω | V' y (f y) = 0}` and `M = largestForwardInvariant f E_set`, any global forward
solution remaining in `Ω` satisfies `M.Nonempty` and `Metric.infDist (x t) M → 0` as `t → +∞`. -/
theorem tendsto_infDist_zero_of_compact_lasalle {f : E → E} {D Ω : Set E} {V : E → ℝ}
    {V' : E → E →L[ℝ] ℝ} (hΩD : Ω ⊆ D) (hΩ_comp : IsCompact Ω) (hf : ContinuousOn f D)
    (hV : ContinuousOn V D) (hV'_cont : ContinuousOn V' D)
    (hV' : ∀ y ∈ D, HasFDerivAt V (V' y) y) (hdiss : ∀ y ∈ Ω, V' y (f y) ≤ 0)
    {x : ℝ → E} (hx : IsGlobalForwardODESol f Ω (x 0) x) :
    let M := largestForwardInvariant f {y ∈ Ω | V' y (f y) = 0}
    M.Nonempty ∧ Tendsto (fun t ↦ Metric.infDist (x t) M) atTop (𝓝 0) := by
  intro M
  let W : E → ℝ := fun y ↦ -(V' y (f y))
  have hK : IsCompact {y ∈ Ω | V y ≤ V (x 0)} := by
    have : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ_comp
    have hcl_in : IsClosed {y : Ω | V y ≤ V (x 0)} :=
      isClosed_le ((hV.mono hΩD).comp_continuous continuous_subtype_val fun y ↦ y.2)
        continuous_const
    have hcomp_sub : IsCompact ((Subtype.val : Ω → E) '' {y : Ω | V y ≤ V (x 0)}) :=
      hcl_in.isCompact.image continuous_subtype_val
    convert hcomp_sub using 1
    ext y
    constructor
    · rintro ⟨hyΩ, hyV⟩
      exact ⟨⟨y, hyΩ⟩, hyV, rfl⟩
    · rintro ⟨⟨z, hzΩ⟩, hzV, rfl⟩
      exact ⟨hzΩ, hzV⟩
  have hW_cont : ContinuousOn W Ω := ((hV'_cont.mono hΩD).clm_apply (hf.mono hΩD)).neg
  have hW_nonneg : ∀ y ∈ Ω, 0 ≤ W y := fun y hy ↦ neg_nonneg.mpr (hdiss y hy)
  refine tendsto_infDist_zero_of_lasalleOn (X := Ω) (S := M) (f := f) (x := x) (V := V) (W := W)
    (vd := fun t ↦ V' (x t) (f (x t))) (hf.mono hΩD) (fun t ht ↦ hx.mem_domain ht)
    (fun t ht ↦ hx.hasDerivWithinAt ht) (hV.mono hΩD) hK hW_cont hW_nonneg
    (fun t ht ↦ (hV' (x t) (hΩD (hx.mem_domain ht))).comp_hasDerivWithinAt t
      (hx.hasDerivWithinAt_Ici ht))
    (fun _ _ ↦ by dsimp [W]; rw [neg_neg]) ?_
  intro z hz_deriv hz_in t ht
  have hz_sol : IsGlobalForwardODESol f univ (z 0) z :=
    ⟨rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ (hz_deriv s hs).hasDerivWithinAt⟩
  have hz_E : ∀ s ≥ 0, z s ∈ {y ∈ Ω | V' y (f y) = 0} := fun s hs ↦
    ⟨(hz_in s hs).1, neg_eq_zero.mp (hz_in s hs).2.2⟩
  exact mem_largestForwardInvariant_of_sol hz_sol hz_E ht

/-- **Local Barbashin–Krasovskii / LaSalle asymptotic stability theorem**: on a proper real normed
space `E`, if `D` is open with `x₀ ∈ D`, `f x₀ = 0`, `f, V, V'` are continuous on `D`, `V` is
positive definite at `x₀` with `V' y (f y) ≤ 0` on `D`, and the only global forward solution in `D`
along which `V' (z t) (f (z t)) = 0` identically is the constant equilibrium `z t = x₀`, then `x₀`
is locally asymptotically stable. -/
theorem isLocallyAsymptoticallyStable_of_lasalle [ProperSpace E] {f : E → E} {D : Set E} {x₀ : E}
    {V : E → ℝ} {V' : E → E →L[ℝ] ℝ} (hD : IsOpen D) (hx₀ : x₀ ∈ D) (hf0 : f x₀ = 0)
    (hf : ContinuousOn f D) (hV : ContinuousOn V D) (hV'_cont : ContinuousOn V' D)
    (hV0 : V x₀ = 0) (hVpos : ∀ y ∈ D, y ≠ x₀ → 0 < V y)
    (hV' : ∀ y ∈ D, HasFDerivAt V (V' y) y) (hdiss : ∀ y ∈ D, V' y (f y) ≤ 0)
    (honly : ∀ z : ℝ → E, IsGlobalForwardODESol f D (z 0) z →
      (∀ t ≥ 0, V' (z t) (f (z t)) = 0) → ∀ t ≥ 0, z t = x₀) :
    IsLocallyAsymptoticallyStable f x₀ := by
  have hstab : IsLyapunovStable f x₀ :=
    isLyapunovStable_of_lyapunovOn hD hx₀ hf0 hV hV0 hVpos hV' hdiss
  refine ⟨hstab, ?_⟩
  obtain ⟨ρ, hρ, hballD⟩ := Metric.isOpen_iff.mp hD x₀ hx₀
  let r : ℝ := ρ / 2
  have hr_pos : 0 < r := half_pos hρ
  have hclosed_sub : closedBall x₀ r ⊆ D := fun y hy ↦
    hballD ((mem_closedBall.mp hy).trans_lt (half_lt_self hρ))
  obtain ⟨δ, hδ, hstay⟩ := hstab.norm_lt_of_global hr_pos
  refine ⟨δ, hδ, fun x hx hx0 ↦ ?_⟩
  have hx_ball : IsGlobalForwardODESol f (closedBall x₀ r) (x 0) x :=
    ⟨rfl, fun t ht ↦ mem_closedBall_iff_norm.mpr (hstay x hx hx0 t ht).le,
      fun t ht ↦ hx.hasDerivWithinAt ht⟩
  have hlas := tendsto_infDist_zero_of_compact_lasalle hclosed_sub (isCompact_closedBall x₀ r)
    hf hV hV'_cont hV' (fun y hy ↦ hdiss y (hclosed_sub hy)) hx_ball
  let M : Set E := largestForwardInvariant f {y ∈ closedBall x₀ r | V' y (f y) = 0}
  have hM_sub : M ⊆ {x₀} := by
    intro y hy
    obtain ⟨_, z, hz, hzE⟩ := hy
    have hzD : IsGlobalForwardODESol f D (z 0) z :=
      ⟨rfl, fun t ht ↦ hclosed_sub (hzE t ht).1, fun t ht ↦ hz.hasDerivWithinAt ht⟩
    have hz_eq := honly z hzD (fun t ht ↦ (hzE t ht).2) 0 le_rfl
    rw [mem_singleton_iff, ← hz.apply_zero]
    exact hz_eq
  have hM_eq : M = {x₀} := by
    obtain ⟨y, hy⟩ := hlas.1
    have hy0 : y = x₀ := mem_singleton_iff.mp (hM_sub hy)
    exact Subset.antisymm hM_sub (singleton_subset_iff.mpr (hy0 ▸ hy))
  have hdist_lim : Tendsto (fun t ↦ dist (x t) x₀) atTop (𝓝 0) := by
    have hlim := hlas.2
    rw [show largestForwardInvariant f {y ∈ closedBall x₀ r | V' y (f y) = 0} = M from rfl,
      hM_eq] at hlim
    simpa [Metric.infDist_singleton] using hlim
  exact tendsto_iff_dist_tendsto_zero.mpr hdist_lim

/-- **Global Barbashin–Krasovskii / LaSalle asymptotic stability theorem**: on a proper real normed
space `E`, if `f` is continuous with `f x₀ = 0`, `V` is continuously differentiable, positive
definite at `x₀`, radially unbounded (`Tendsto V (Filter.cocompact E) atTop`), satisfies
`V' y (f y) ≤ 0` everywhere, and the only global forward solution along which
`V' (z t) (f (z t)) = 0` identically is the constant equilibrium `z t = x₀`, then `x₀` is globally
asymptotically stable in `Set.univ`. -/
theorem isGloballyAsymptoticallyStableIn_univ_of_lasalle [ProperSpace E] {f : E → E} {x₀ : E}
    {V : E → ℝ} {V' : E → E →L[ℝ] ℝ} (hf : Continuous f) (hf0 : f x₀ = 0)
    (hV : Continuous V) (hV'_cont : Continuous V') (hV0 : V x₀ = 0)
    (hVpos : ∀ y ≠ x₀, 0 < V y) (hrad : Tendsto V (cocompact E) atTop)
    (hV' : ∀ y, HasFDerivAt V (V' y) y) (hdiss : ∀ y, V' y (f y) ≤ 0)
    (honly : ∀ z : ℝ → E, IsGlobalForwardODESol f univ (z 0) z →
      (∀ t ≥ 0, V' (z t) (f (z t)) = 0) → ∀ t ≥ 0, z t = x₀) :
    IsGloballyAsymptoticallyStableIn f univ x₀ := by
  have hstab : IsLyapunovStable f x₀ :=
    isLyapunovStable_of_lyapunovOn isOpen_univ (mem_univ x₀) hf0 hV.continuousOn hV0
      (fun y _ hy ↦ hVpos y hy) (fun y _ ↦ hV' y) (fun y _ ↦ hdiss y)
  refine ⟨mem_univ x₀, hstab, fun x hx _ ↦ ?_⟩
  let Ω : Set E := {y : E | V y ≤ V (x 0)}
  have hΩ_comp : IsCompact Ω := isCompact_sublevel_of_cocompact hV hrad (V (x 0))
  have hx_Ω : IsGlobalForwardODESol f Ω (x 0) x :=
    ⟨rfl, fun t ht ↦ lyapunov_le_of_local_in_domain hV.continuousOn (fun y _ ↦ hV' y)
      (fun y _ ↦ hdiss y) (hx.restrict_Icc ht) (fun _ _ ↦ mem_univ _) ⟨ht, le_rfl⟩,
      fun t ht ↦ hx.hasDerivWithinAt ht⟩
  have hlas := tendsto_infDist_zero_of_compact_lasalle (subset_univ Ω) hΩ_comp hf.continuousOn
    hV.continuousOn hV'_cont.continuousOn (fun y _ ↦ hV' y) (fun y _ ↦ hdiss y) hx_Ω
  let M : Set E := largestForwardInvariant f {y ∈ Ω | V' y (f y) = 0}
  have hM_sub : M ⊆ {x₀} := by
    intro y hy
    obtain ⟨_, z, hz, hzE⟩ := hy
    have hz_sol : IsGlobalForwardODESol f univ (z 0) z := by rwa [hz.apply_zero]
    have hz_eq := honly z hz_sol (fun t ht ↦ (hzE t ht).2) 0 le_rfl
    rw [mem_singleton_iff, ← hz.apply_zero]
    exact hz_eq
  have hM_eq : M = {x₀} := by
    obtain ⟨y, hy⟩ := hlas.1
    have hy0 : y = x₀ := mem_singleton_iff.mp (hM_sub hy)
    exact Subset.antisymm hM_sub (singleton_subset_iff.mpr (hy0 ▸ hy))
  have hdist_lim : Tendsto (fun t ↦ dist (x t) x₀) atTop (𝓝 0) := by
    have hlim := hlas.2
    rw [show largestForwardInvariant f {y ∈ Ω | V' y (f y) = 0} = M from rfl, hM_eq] at hlim
    simpa [Metric.infDist_singleton] using hlim
  exact tendsto_iff_dist_tendsto_zero.mpr hdist_lim

end LaSalleInvariance

/-! ## 4. Barbalat's Lemma (Derivative Form) -/

section BarbalatDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Barbalat's lemma (derivative form on `[a, ∞)`)**: if `f : ℝ → E` converges to `L` as
`t → +∞`, is differentiable on `[a, ∞)` with derivative `f'`, and `f'` is uniformly continuous on
`[a, ∞)`, then `f' t → 0` as `t → +∞`. -/
theorem tendsto_deriv_zero_of_tendsto_of_uniformContinuousOn {f f' : ℝ → E} {a : ℝ} {L : E}
    (hf_lim : Tendsto f atTop (𝓝 L)) (hf_deriv : ∀ t ≥ a, HasDerivAt f (f' t) t)
    (hf'_uc : UniformContinuousOn f' (Ici a)) :
    Tendsto f' atTop (𝓝 0) :=
  tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt
    (fun t ht ↦ (hf_deriv t ht).continuousAt.continuousWithinAt) hf_lim
    (fun t ht ↦ (hf_deriv t ht).hasDerivWithinAt) hf'_uc

/-- **Barbalat's lemma (globally uniformly continuous derivative)**: if `f : ℝ → E` converges to `L`
as `t → +∞`, has derivative `f'` on `[a, ∞)`, and `f'` is globally uniformly continuous, then
`f' t → 0` as `t → +∞`. -/
theorem tendsto_deriv_zero_of_tendsto_of_uniformContinuous {f f' : ℝ → E} {a : ℝ} {L : E}
    (hf_lim : Tendsto f atTop (𝓝 L)) (hf_deriv : ∀ t ≥ a, HasDerivAt f (f' t) t)
    (hf'_uc : UniformContinuous f') :
    Tendsto f' atTop (𝓝 0) :=
  tendsto_deriv_zero_of_tendsto_of_uniformContinuousOn hf_lim hf_deriv
    (hf'_uc.uniformContinuousOn)

/-- **Barbalat's lemma (bounded second derivative)**: if `f : ℝ → E` converges to `L` as `t → +∞`,
is twice differentiable on `[a, ∞)` with derivatives `f'` and `f''`, and `‖f'' t‖ ≤ M` on
`[a, ∞)`, then `f' t → 0` as `t → +∞`. -/
theorem tendsto_deriv_zero_of_tendsto_of_secondDeriv_bounded {f f' f'' : ℝ → E} {a : ℝ} {L : E}
    (hf_lim : Tendsto f atTop (𝓝 L)) (hf_deriv : ∀ t ≥ a, HasDerivAt f (f' t) t)
    (hf'_deriv : ∀ t ≥ a, HasDerivAt f' (f'' t) t) (hbdd : ∃ M : ℝ, ∀ t ≥ a, ‖f'' t‖ ≤ M) :
    Tendsto f' atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hbdd
  have hM0 : 0 ≤ M := (norm_nonneg (f'' a)).trans (hM a le_rfl)
  let K : ℝ≥0 := ⟨M, hM0⟩
  have hlip : LipschitzOnWith K f' (Ici a) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hf'_deriv t ht).hasDerivWithinAt) (fun t ht ↦ hM t ht) (convex_Ici a) hy hx
  exact tendsto_deriv_zero_of_tendsto_of_uniformContinuousOn hf_lim hf_deriv
    hlip.uniformContinuousOn

end BarbalatDerivative

/-! ## 5. Worked Example: Damped Harmonic Oscillator -/

section Examples

/-- The damped harmonic oscillator `(x, y) ↦ (y, -x - y)` on `ℝ × ℝ` is globally asymptotically
stable at `(0, 0)` with energy `V (x, y) = (x ^ 2 + y ^ 2) / 2`, whose orbital derivative
`-y ^ 2 ≤ 0` is only negative semidefinite. -/
theorem dampedOscillator_isGloballyAsymptoticallyStableIn :
    IsGloballyAsymptoticallyStableIn (fun p : ℝ × ℝ ↦ (p.2, -p.1 - p.2)) univ (0, 0) := by
  let f : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.2, -p.1 - p.2)
  let V : ℝ × ℝ → ℝ := fun p ↦ (p.1 ^ 2 + p.2 ^ 2) / 2
  let V' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun p ↦
    p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hf_cont : Continuous f := by fun_prop
  have hf0 : f (0, 0) = (0, 0) := by simp [f]
  have hV_cont : Continuous V := by fun_prop
  have hV'_cont : Continuous V' :=
    (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  have hV0 : V (0, 0) = 0 := by simp [V]
  have hVpos : ∀ p : ℝ × ℝ, p ≠ (0, 0) → 0 < V p := by
    intro p hp
    have hsq : 0 < p.1 ^ 2 + p.2 ^ 2 := by
      by_contra hle
      have h1 : p.1 ^ 2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      have h2 : p.2 ^ 2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      exact hp (Prod.ext (sq_eq_zero_iff.mp h1) (sq_eq_zero_iff.mp h2))
    dsimp [V]
    linarith
  have hrad : Tendsto V (cocompact (ℝ × ℝ)) atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    let R : ℝ := max 1 (Real.sqrt (2 * max b 0) + 1)
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hmem : (closedBall (0 : ℝ × ℝ) R)ᶜ ∈ cocompact (ℝ × ℝ) :=
      Filter.mem_cocompact.mpr ⟨closedBall (0 : ℝ × ℝ) R, isCompact_closedBall _ _, Subset.rfl⟩
    refine Filter.mem_of_superset hmem fun p hp ↦ ?_
    have hgt : R < ‖p‖ := by
      simpa [mem_compl_iff, mem_closedBall_zero_iff, not_le] using hp
    have hle_norm : ‖p‖ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
      rw [Prod.norm_def, max_def]
      split_ifs with h
      · rw [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg p.1]
      · rw [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg p.2]
    have hR_ge : Real.sqrt (2 * max b 0) ≤ R :=
      (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
    have hsq_ge : 2 * max b 0 ≤ R ^ 2 := by
      have hnn : 0 ≤ 2 * max b 0 := by positivity
      calc 2 * max b 0 = (Real.sqrt (2 * max b 0)) ^ 2 := (Real.sq_sqrt hnn).symm
        _ ≤ R ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (2 * max b 0)]) hR_ge
    have hR_lt_p : R ^ 2 < ‖p‖ ^ 2 := by nlinarith
    have hb_le : b ≤ max b 0 := le_max_left _ _
    dsimp [V]
    linarith
  have hV' : ∀ p : ℝ × ℝ, HasFDerivAt V (V' p) p := by
    intro p
    have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2)
        ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
      have hf1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2)
          ((2 * p.1 ^ (2 - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
        (hasDerivAt_pow 2 p.1).comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
      simpa [pow_one] using hf1
    have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 ^ 2)
        ((2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      have hf2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 ^ 2)
          ((2 * p.2 ^ (2 - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
        (hasDerivAt_pow 2 p.2).comp_hasFDerivAt p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      simpa [pow_one] using hf2
    have hsum : HasFDerivAt (fun q : ℝ × ℝ ↦ (2 : ℝ)⁻¹ * (q.1 ^ 2 + q.2 ^ 2))
        ((2 : ℝ)⁻¹ • ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      (h1.add h2).const_mul (2 : ℝ)⁻¹
    have heq : ((2 : ℝ)⁻¹ • ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) = V' p := by
      refine ContinuousLinearMap.ext fun q ↦ ?_
      simp [V']
      ring
    have hV_eq : V = fun q : ℝ × ℝ ↦ (2 : ℝ)⁻¹ * (q.1 ^ 2 + q.2 ^ 2) := by
      ext q; dsimp [V]; ring
    rw [hV_eq, ← heq]
    exact hsum
  have hdiss : ∀ p : ℝ × ℝ, V' p (f p) ≤ 0 := by
    intro p
    have hval : V' p (f p) = -(p.2 ^ 2) := by
      change p.1 * p.2 + p.2 * (-p.1 - p.2) = -(p.2 ^ 2)
      ring
    rw [hval]
    nlinarith [sq_nonneg p.2]
  have honly : ∀ z : ℝ → ℝ × ℝ, IsGlobalForwardODESol f univ (z 0) z →
      (∀ t ≥ 0, V' (z t) (f (z t)) = 0) → ∀ t ≥ 0, z t = (0, 0) := by
    intro z hz hzero
    have hz2 : ∀ t ≥ 0, (z t).2 = 0 := by
      intro t ht
      have hv := hzero t ht
      have hval : V' (z t) (f (z t)) = -((z t).2 ^ 2) := by
        change (z t).1 * (z t).2 + (z t).2 * (-(z t).1 - (z t).2) = -((z t).2 ^ 2)
        ring
      rw [hval] at hv
      have hsq : (z t).2 ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hsq
    have hz1 : ∀ t ≥ 0, (z t).1 = 0 := by
      intro t ht
      have hd_snd : HasDerivWithinAt (fun s ↦ (z s).2) (-((z t).1) - (z t).2) (Ici 0) t :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hz.hasDerivWithinAt ht)
      have hd_zero : HasDerivWithinAt (fun s ↦ (z s).2) 0 (Ici 0) t :=
        (hasDerivWithinAt_const t (Ici 0) (0 : ℝ)).congr (fun s hs ↦ hz2 s hs) (hz2 t ht)
      have hu : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) t := uniqueDiffOn_Ici 0 t ht
      have heq_d : -((z t).1) - (z t).2 = 0 := by
        rw [← HasDerivWithinAt.derivWithin hd_snd hu, HasDerivWithinAt.derivWithin hd_zero hu]
      have h2t : (z t).2 = 0 := hz2 t ht
      linarith
    intro t ht
    exact Prod.ext (hz1 t ht) (hz2 t ht)
  exact isGloballyAsymptoticallyStableIn_univ_of_lasalle hf_cont hf0 hV_cont hV'_cont hV0 hVpos
    hrad hV' hdiss honly

end Examples

end ODE
