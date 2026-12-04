module

public import PaperLib.Analysis.ODE.ParametricFlowExt
public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Mathlib.Analysis.ODE.Gronwall

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Parametric Flow Continuation and Interval Uniqueness

This module develops (under standard Lean axioms) local Grönwall uniqueness on compact time
intervals and continuation of local `C^(n+1)` smooth parametric flows along reference trajectories
of nonautonomous ordinary differential equations `x'(t) = F p t (x t)` on real Banach spaces.

## Main declarations

- `ODE.eqOn_Icc_of_contDiffOn_sol`: local Grönwall uniqueness on `[a, b]` for `C^1` solutions
  remaining inside an open domain `Ω`.
- `ODE.exists_contDiffOn_parametricFlow_of_sol`: continuation of local smooth parametric flows
  along any compact interval `[a, b]` around a reference solution `x`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff NNReal

namespace ODE

/-! ### 1. Local Grönwall Uniqueness on `[a, b]` -/

section IntervalUniqueness

/-- **Local Grönwall uniqueness on `[a, b]`**: if `F : P → ℝ → E → E` is `C^1` on an open set
`Ω ⊆ P × ℝ × E` and two continuous curves `x₁, x₂ : ℝ → E` agree at `t₀ ∈ [a, b]`, solve
`x'(t) = F p t (x t)` on `(a, b)`, and `x₁` stays inside `Ω` on `[a, b]`, then `x₁ = x₂`
throughout `[a, b]`. -/
theorem eqOn_Icc_of_contDiffOn_sol
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (P × ℝ × E)} (hΩ : IsOpen Ω)
    {F : P → ℝ → E → E}
    (hF : ContDiffOn ℝ 1 (fun q : P × ℝ × E ↦ F q.1 q.2.1 q.2.2) Ω)
    {p : P} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b) {x₁ x₂ : ℝ → E}
    (hx₁_cont : ContinuousOn x₁ (Set.Icc a b)) (hx₂_cont : ContinuousOn x₂ (Set.Icc a b))
    (hx₁_mem : ∀ t ∈ Set.Icc a b, (p, t, x₁ t) ∈ Ω)
    (hinit : x₁ t₀ = x₂ t₀)
    (hx₁_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt x₁ (F p t (x₁ t)) t)
    (hx₂_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt x₂ (F p t (x₂ t)) t) :
    Set.EqOn x₁ x₂ (Set.Icc a b) := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  have : ConnectedSpace (Icc a b) := Subtype.connectedSpace (isConnected_Icc hab)
  let Z : Set (Icc a b) := {t | x₁ t = x₂ t}
  have hZ_closed : IsClosed Z :=
    isClosed_eq (hx₁_cont.comp_continuous continuous_subtype_val fun t ↦ t.2)
      (hx₂_cont.comp_continuous continuous_subtype_val fun t ↦ t.2)
  have hZ_open : IsOpen Z := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    obtain ⟨K, U, hU, hFlip⟩ :=
      (hF.contDiffAt (hΩ.mem_nhds (hx₁_mem s s.2))).exists_lipschitzOnWith
    have hc₁ : Continuous (fun t : Icc a b ↦ (p, (t : ℝ), x₁ t)) :=
      continuous_const.prodMk (continuous_subtype_val.prodMk
        (hx₁_cont.comp_continuous continuous_subtype_val fun t ↦ t.2))
    have hc₂ : Continuous (fun t : Icc a b ↦ (p, (t : ℝ), x₂ t)) :=
      continuous_const.prodMk (continuous_subtype_val.prodMk
        (hx₂_cont.comp_continuous continuous_subtype_val fun t ↦ t.2))
    have hU' : U ∈ 𝓝 (p, (s : ℝ), x₂ s) := by rwa [← hs]
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
      ((hc₁.continuousAt.eventually hU).and (hc₂.continuousAt.eventually hU'))
    refine Metric.eventually_nhds_iff.mpr ⟨r, hr, fun t ht ↦ ?_⟩
    have hsub : Icc (min (s : ℝ) t) (max (s : ℝ) t) ⊆ Icc a b := fun τ hτ ↦
      ⟨(le_min s.2.1 t.2.1).trans hτ.1, hτ.2.trans (max_le s.2.2 t.2.2)⟩
    have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
      (f := fun τ ↦ x₁ τ - x₂ τ) (f' := fun τ ↦ F p τ (x₁ τ) - F p τ (x₂ τ))
      (a := min (s : ℝ) t) (b := max (s : ℝ) t) (t₀ := s) (δ := 0) (K := K) (ε := 0)
      ⟨min_le_left _ _, le_max_left _ _⟩ (hx₁_cont.sub hx₂_cont |>.mono hsub)
      (fun τ hτ ↦ (hx₁_deriv τ ⟨lt_of_le_of_lt (le_min s.2.1 t.2.1) hτ.1,
        lt_of_lt_of_le hτ.2 (max_le s.2.2 t.2.2)⟩).sub
        (hx₂_deriv τ ⟨lt_of_le_of_lt (le_min s.2.1 t.2.1) hτ.1,
          lt_of_lt_of_le hτ.2 (max_le s.2.2 t.2.2)⟩))
      (by simp [sub_eq_zero.mpr hs]) (fun τ hτ ↦ by
        have hτ_mem : τ ∈ Icc a b := hsub (Ioo_subset_Icc_self hτ)
        have hτ_dist : dist (⟨τ, hτ_mem⟩ : Icc a b) s < r := by
          rw [Subtype.dist_eq, Real.dist_eq] at ht ⊢
          rcases le_total (s : ℝ) t with hst | hst
          · rw [min_eq_left hst, max_eq_right hst] at hτ
            rw [abs_of_nonneg (sub_nonneg.mpr hτ.1.le)]
            rw [abs_of_nonneg (sub_nonneg.mpr hst)] at ht
            linarith [hτ.2]
          · rw [min_eq_right hst, max_eq_left hst] at hτ
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hτ.2.le)]
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)] at ht
            linarith [hτ.1]
        have hmem := hball hτ_dist
        have hlip := hFlip.dist_le_mul _ hmem.1 _ hmem.2
        simpa only [Prod.dist_eq, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self,
          norm_zero, Real.dist_eq, abs_zero, max_eq_right dist_nonneg, max_eq_right (norm_nonneg _),
          dist_eq_norm, add_zero] using hlip)
      t ⟨min_le_right _ _, le_max_right _ _⟩
    rw [gronwallBound_ε0_δ0] at hgr
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)
  have hZ_univ : Z = univ := IsClopen.eq_univ ⟨hZ_closed, hZ_open⟩ ⟨⟨t₀, ht₀⟩, hinit⟩
  exact fun t ht ↦ Set.ext_iff.mp hZ_univ ⟨t, ht⟩ |>.mpr (mem_univ _)

end IntervalUniqueness

/-! ### 2. Continuation of Local Smooth Parametric Flows Along `[a, b]` -/

section ParametricFlowContinuation

universe u

private lemma hasDerivWithinAt_Ici_union_Iic_ps
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {t₀ : ℝ}
    (h1 : HasDerivWithinAt f f' (Ici t₀) t₀) (h2 : HasDerivWithinAt f f' (Iic t₀) t₀) :
    HasDerivAt f f' t₀ := by
  rw [← hasDerivWithinAt_univ, ← Ici_union_Iic]
  exact h1.union h2

/-- Uniform-radius family of local `C^(n+1)` parametric flows initialized at arbitrary
`s ∈ [a, b]` around `(p₀, x s)`, obtained by applying `exists_contDiffOn_parametricFlow_local`
to the time-shifted augmented parameter space `P × ℝ`. -/
private lemma exists_uniform_radius_charts
    {P E : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {n : ℕ∞} {Ω : Set (P × ℝ × E)} (hΩ : IsOpen Ω)
    {F : P → ℝ → E → E}
    (hF : ContDiffOn ℝ (n + 1) (fun q : P × ℝ × E ↦ F q.1 q.2.1 q.2.2) Ω)
    {p₀ : P} {a b : ℝ} (hab : a ≤ b) {x : ℝ → E}
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_mem : ∀ t ∈ Icc a b, (p₀, t, x t) ∈ Ω) :
    ∃ r : ℝ, 0 < r ∧ ∀ s ∈ Icc a b,
      ∃ (U : Set (P × E)) (Ψ : P × E → ℝ → E),
        IsOpen U ∧ (p₀, x s) ∈ U ∧
        (∀ t ∈ Icc (s - r) (s + r), ContDiffOn ℝ (n + 1) (fun w ↦ Ψ w t) U) ∧
        ∀ w ∈ U,
          (∀ t ∈ Icc (s - r) (s + r), (w.1, t, Ψ w t) ∈ Ω) ∧
          Ψ w s = w.2 ∧
          ContinuousOn (Ψ w) (Icc (s - r) (s + r)) ∧
          ∀ t ∈ Ioo (s - r) (s + r), HasDerivAt (Ψ w) (F w.1 t (Ψ w t)) t := by
  let shift : (P × ℝ) × ℝ × E → P × ℝ × E := fun q ↦ (q.1.1, q.1.2 + q.2.1, q.2.2)
  have hshift_smooth : ContDiff ℝ (n + 1) shift := by unfold shift; fun_prop
  let Ω' : Set ((P × ℝ) × ℝ × E) := shift ⁻¹' Ω
  have hΩ' : IsOpen Ω' := hΩ.preimage hshift_smooth.continuous
  let F' : (P × ℝ) → ℝ → E → E := fun ps τ y ↦ F ps.1 (ps.2 + τ) y
  have hF' : ContDiffOn ℝ (n + 1) (fun q : (P × ℝ) × ℝ × E ↦ F' q.1 q.2.1 q.2.2) Ω' :=
    hF.comp hshift_smooth.contDiffOn fun _ h ↦ h
  have hchart (τ : Icc a b) :
      ∃ (δ : ℝ) (η : ℝ) (W' : Set ((P × ℝ) × E)) (Φ' : (P × ℝ) × E → ℝ → E),
        0 < δ ∧ 0 < η ∧ IsOpen W' ∧
        (∀ s ∈ Icc a b, dist s (τ : ℝ) < η → ((p₀, s), x s) ∈ W') ∧
        (∀ u ∈ Icc (-δ) δ, ContDiffOn ℝ (n + 1) (fun z ↦ Φ' z u) W') ∧
        ∀ z ∈ W',
          (∀ u ∈ Icc (-δ) δ, (z.1.1, z.1.2 + u, Φ' z u) ∈ Ω) ∧
          Φ' z 0 = z.2 ∧
          ContinuousOn (Φ' z) (Icc (-δ) δ) ∧
          ∀ u ∈ Ioo (-δ) δ, HasDerivAt (Φ' z) (F z.1.1 (z.1.2 + u) (Φ' z u)) u := by
    have hbase' : ((p₀, (τ : ℝ)), (0 : ℝ), x τ) ∈ Ω' := by
      simpa [Ω', shift] using hx_mem τ τ.2
    obtain ⟨δ, W', Φ', hδ, hW', hbaseW, hΦ'_smooth, hΦ'_sol⟩ :=
      exists_contDiffOn_parametricFlow_local (n := n) hΩ' hbase' hF'
    have hcurve : ContinuousOn (fun s : ℝ ↦ ((p₀, s), x s)) (Icc a b) :=
      (continuousOn_const.prodMk continuousOn_id).prodMk hx_cont
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hcurve τ τ.2).eventually (hW'.mem_nhds hbaseW))
    refine ⟨δ, η, W', Φ', hδ, hη, hW', fun s hs hdist ↦ hball ⟨hdist, hs⟩, ?_, ?_⟩
    · simpa only [zero_sub, zero_add] using hΦ'_smooth
    · intro z hz
      obtain ⟨h1, h2, h3, _, h5⟩ := hΦ'_sol z hz
      simp only [zero_sub, zero_add] at h1 h3 h5
      exact ⟨h1, h2, h3, h5⟩
  choose δ η W' Φ' hδ hη hW' hη_mem hΦ'_smooth hΦ'_sol using hchart
  have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨S, hS_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun τ : Icc a b ↦ Metric.ball τ (η τ)) (fun _ ↦ Metric.isOpen_ball)
    (fun τ _ ↦ mem_iUnion.mpr ⟨τ, Metric.mem_ball_self (hη τ)⟩)
  have hS_ne : S.Nonempty := by
    obtain ⟨τ, hτS, _⟩ := mem_iUnion₂.mp (hS_cov (mem_univ (⟨a, le_rfl, hab⟩ : Icc a b)))
    exact ⟨τ, hτS⟩
  refine ⟨S.inf' hS_ne δ, (Finset.lt_inf'_iff hS_ne).mpr fun τ _ ↦ hδ τ, fun s hs ↦ ?_⟩
  obtain ⟨τ, hτS, hball⟩ := mem_iUnion₂.mp (hS_cov (mem_univ (⟨s, hs⟩ : Icc a b)))
  rw [Metric.mem_ball, Subtype.dist_eq] at hball
  have hr_le : S.inf' hS_ne δ ≤ δ τ := Finset.inf'_le δ hτS
  have hbase_s : ((p₀, s), x s) ∈ W' τ := hη_mem τ s hs hball
  refine ⟨{w : P × E | ((w.1, s), w.2) ∈ W' τ}, fun w t ↦ Φ' τ ((w.1, s), w.2) (t - s),
    (hW' τ).preimage ((continuous_fst.prodMk continuous_const).prodMk continuous_snd),
    hbase_s, ?_, ?_⟩
  · intro t ht
    have hu : t - s ∈ Icc (-δ τ) (δ τ) :=
      ⟨by linarith [ht.1, hr_le], by linarith [ht.2, hr_le]⟩
    exact (hΦ'_smooth τ (t - s) hu).comp
      ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd).contDiffOn
      fun _ hw ↦ hw
  · intro w hw
    have hsub : Icc (s - S.inf' hS_ne δ) (s + S.inf' hS_ne δ) ⊆
        (fun t ↦ t - s) ⁻¹' Icc (-δ τ) (δ τ) := fun t ht ↦
      ⟨by linarith [ht.1, hr_le], by linarith [ht.2, hr_le]⟩
    refine ⟨fun t ht ↦ ?_, ?_, ?_, ?_⟩
    · simpa only [add_sub_cancel] using (hΦ'_sol τ ((w.1, s), w.2) hw).1 (t - s) (hsub ht)
    · simpa only [sub_self] using (hΦ'_sol τ ((w.1, s), w.2) hw).2.1
    · exact (hΦ'_sol τ ((w.1, s), w.2) hw).2.2.1.comp (continuousOn_id.sub continuousOn_const)
        fun t ht ↦ hsub ht
    · intro t ht
      have hu : t - s ∈ Ioo (-δ τ) (δ τ) :=
        ⟨by linarith [ht.1, hr_le], by linarith [ht.2, hr_le]⟩
      have hd := (hΦ'_sol τ ((w.1, s), w.2) hw).2.2.2 (t - s) hu
      dsimp only
      have hcomp := hd.scomp t ((hasDerivAt_id t).sub_const s)
      simpa only [Function.comp_def, id_eq, one_smul, add_sub_cancel] using hcomp

/-- Forward continuation of a local smooth parametric flow along `[t₀, b]` around a reference
solution `x`. -/
private lemma exists_contDiffOn_parametricFlow_fwd
    {P E : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {n : ℕ∞} {Ω : Set (P × ℝ × E)} (hΩ : IsOpen Ω)
    {F : P → ℝ → E → E}
    (hF : ContDiffOn ℝ (n + 1) (fun q : P × ℝ × E ↦ F q.1 q.2.1 q.2.2) Ω)
    {p₀ : P} {t₀ b : ℝ} (ht₀b : t₀ ≤ b) {x : ℝ → E}
    (hx_cont : ContinuousOn x (Icc t₀ b))
    (hx_mem : ∀ t ∈ Icc t₀ b, (p₀, t, x t) ∈ Ω)
    (hx_deriv : ∀ t ∈ Ioo t₀ b, HasDerivAt x (F p₀ t (x t)) t) :
    ∃ (W : Set (P × E)) (Φ : P × E → ℝ → E),
      IsOpen W ∧ (p₀, x t₀) ∈ W ∧
      (∀ t ∈ Icc t₀ b, Φ (p₀, x t₀) t = x t) ∧
      (∀ t ∈ Icc t₀ b, ContDiffOn ℝ (n + 1) (fun w ↦ Φ w t) W) ∧
      ∀ w ∈ W,
        (∀ t ∈ Icc t₀ b, (w.1, t, Φ w t) ∈ Ω) ∧
        Φ w t₀ = w.2 ∧
        ContinuousOn (Φ w) (Icc t₀ b) ∧
        (∀ t ∈ Icc t₀ b, Φ w t = w.2 + ∫ s in t₀..t, F w.1 s (Φ w s)) ∧
        ∀ t ∈ Ioo t₀ b, HasDerivAt (Φ w) (F w.1 t (Φ w t)) t := by
  rcases eq_or_lt_of_le ht₀b with rfl | ht₀b_lt
  · let W₀ : Set (P × E) := (fun w : P × E ↦ (w.1, t₀, w.2)) ⁻¹' Ω
    refine ⟨W₀, fun w _ ↦ w.2,
      hΩ.preimage (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)),
      by simpa [W₀] using hx_mem t₀ ⟨le_rfl, le_rfl⟩,
      fun t ht ↦ by rw [Icc_self, mem_singleton_iff] at ht; simp [ht],
      fun _ _ ↦ contDiff_snd.contDiffOn,
      fun w hw ↦ ⟨?_, rfl, continuousOn_const, ?_, ?_⟩⟩
    · intro t ht; rw [Icc_self, mem_singleton_iff] at ht; simpa [W₀, ht] using hw
    · intro t ht; rw [Icc_self, mem_singleton_iff] at ht; simp [ht]
    · intro t ht; rw [Ioo_self] at ht; exact False.elim ht
  obtain ⟨r, hr, hcharts⟩ := exists_uniform_radius_charts hΩ hF ht₀b hx_cont hx_mem
  set m : ℕ := Nat.floor ((b - t₀) / r) + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  set h : ℝ := (b - t₀) / (m : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr ht₀b_lt) hm_pos
  have hh_nonneg : 0 ≤ h := hh_pos.le
  have hh_lt : h < r := by
    rw [div_lt_iff₀ hm_pos, mul_comm]
    have hfl : (b - t₀) / r < (m : ℝ) := by
      dsimp only [m]
      push_cast
      exact Nat.lt_floor_add_one _
    exact (div_lt_iff₀ hr).mp hfl
  let s : ℕ → ℝ := fun k ↦ t₀ + (k : ℝ) * h
  have hs_zero : s 0 = t₀ := by simp [s]
  have hs_m : s m = b := by
    simp only [s, h, mul_div_cancel₀ _ hm_pos.ne', add_sub_cancel]
  have hs_mono : Monotone s := fun i j hij ↦ by
    dsimp only [s]
    have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    nlinarith
  have hs_mem (k : ℕ) (hk : k ≤ m) : s k ∈ Icc t₀ b :=
    ⟨hs_zero ▸ hs_mono (Nat.zero_le k), hs_m ▸ hs_mono hk⟩
  have hstep : ∀ k ≤ m, ∃ (W : Set (P × E)) (Φ : P × E → ℝ → E),
      IsOpen W ∧ (p₀, x t₀) ∈ W ∧
      (∀ t ∈ Icc t₀ (s k), ContDiffOn ℝ (n + 1) (fun w ↦ Φ w t) W) ∧
      ∀ w ∈ W,
        (∀ t ∈ Icc t₀ (s k), (w.1, t, Φ w t) ∈ Ω) ∧
        Φ w t₀ = w.2 ∧
        ContinuousOn (Φ w) (Icc t₀ (s k)) ∧
        (∀ t ∈ Ioo t₀ (s k), HasDerivAt (Φ w) (F w.1 t (Φ w t)) t) ∧
        (0 < k → 0 < h →
          HasDerivWithinAt (Φ w) (F w.1 (s k) (Φ w (s k))) (Iic (s k)) (s k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      let W₀ : Set (P × E) := (fun w : P × E ↦ (w.1, t₀, w.2)) ⁻¹' Ω
      refine ⟨W₀, fun w _ ↦ w.2,
        hΩ.preimage (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)),
        by simpa [W₀] using hx_mem t₀ ⟨le_rfl, ht₀b⟩,
        fun _ _ ↦ contDiff_snd.contDiffOn,
        fun w hw ↦ ⟨?_, rfl, continuousOn_const, ?_, fun h0 _ ↦ absurd h0 (by omega)⟩⟩
      · intro t ht
        rw [hs_zero, Icc_self, mem_singleton_iff] at ht
        simpa [W₀, ht] using hw
      · intro t ht
        rw [hs_zero, Ioo_self] at ht
        exact False.elim ht
    | succ k ih =>
      intro hkm1
      have hkm : k ≤ m := Nat.le_of_succ_le hkm1
      obtain ⟨W_k, Φ_k, hWk, hbase_k, hΦk_smooth, hΦk_sol⟩ := ih hkm
      obtain ⟨U_k, Ψ_k, hUk, hbase_Uk, hΨk_smooth, hΨk_sol⟩ := hcharts (s k) (hs_mem k hkm)
      have hsk_step : s (k + 1) = s k + h := by
        simp only [s]; push_cast; ring
      have hsub_chart : Icc (s k) (s (k + 1)) ⊆ Icc (s k - r) (s k + r) := fun t ht ↦
        ⟨by linarith [ht.1, hr], by linarith [ht.2, hsk_step, hh_lt]⟩
      have hbase_val : Φ_k (p₀, x t₀) (s k) = x (s k) := by
        have hsub_k : Icc t₀ (s k) ⊆ Icc t₀ b := Icc_subset_Icc_right (hs_mem k hkm).2
        refine eqOn_Icc_of_contDiffOn_sol hΩ (hF.of_le (by simp))
          ⟨le_rfl, (hs_mem k hkm).1⟩
          (hΦk_sol (p₀, x t₀) hbase_k).2.2.1 (hx_cont.mono hsub_k)
          (hΦk_sol (p₀, x t₀) hbase_k).1 (hΦk_sol (p₀, x t₀) hbase_k).2.1
          (hΦk_sol (p₀, x t₀) hbase_k).2.2.2.1
          (fun t ht ↦ hx_deriv t ⟨ht.1, lt_of_lt_of_le ht.2 (hs_mem k hkm).2⟩)
          ⟨(hs_mem k hkm).1, le_rfl⟩
      let g_k : P × E → P × E := fun w ↦ (w.1, Φ_k w (s k))
      have hgk_cont : ContinuousOn g_k W_k :=
        continuousOn_fst.prodMk (hΦk_smooth (s k) ⟨(hs_mem k hkm).1, le_rfl⟩).continuousOn
      let W_next : Set (P × E) := W_k ∩ g_k ⁻¹' U_k
      have hW_next : IsOpen W_next := hgk_cont.isOpen_inter_preimage hWk hUk
      have hbase_next : (p₀, x t₀) ∈ W_next :=
        ⟨hbase_k, by simpa [g_k, hbase_val] using hbase_Uk⟩
      let Φ_next : P × E → ℝ → E := fun w t ↦
        if t ≤ s k then Φ_k w t else Ψ_k (g_k w) t
      have hagree_sk (w : P × E) (hw : w ∈ W_next) : Ψ_k (g_k w) (s k) = Φ_k w (s k) :=
        (hΨk_sol (g_k w) hw.2).2.1
      refine ⟨W_next, Φ_next, hW_next, hbase_next, ?_, ?_⟩
      · intro t ht
        by_cases hle : t ≤ s k
        · have heq : EqOn (fun w ↦ Φ_next w t) (fun w ↦ Φ_k w t) W_next := fun w _ ↦
            ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hle)
          exact ((hΦk_smooth t ⟨ht.1, hle⟩).mono inter_subset_left).congr heq
        · have heq : EqOn (fun w ↦ Φ_next w t) (fun w ↦ Ψ_k (g_k w) t) W_next := fun w _ ↦
            ite_eq_right_iff.mpr fun hle' ↦ False.elim (hle hle')
          have ht_chart : t ∈ Icc (s k - r) (s k + r) :=
            hsub_chart ⟨le_of_not_ge hle, ht.2⟩
          have hgk_smooth : ContDiffOn ℝ (n + 1) g_k W_next :=
            contDiff_fst.contDiffOn.prodMk
              ((hΦk_smooth (s k) ⟨(hs_mem k hkm).1, le_rfl⟩).mono inter_subset_left)
          exact ((hΨk_smooth t ht_chart).comp hgk_smooth fun _ hw ↦ hw.2).congr heq
      · intro w hw
        have h_eq_left : EqOn (Φ_next w) (Φ_k w) (Icc t₀ (s k)) := fun t ht ↦
          ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ht.2)
        have h_eq_right : EqOn (Φ_next w) (Ψ_k (g_k w)) (Icc (s k) (s (k + 1))) := by
          intro t ht
          by_cases hteq : t = s k
          · subst hteq
            simp [Φ_next, (hagree_sk w hw).symm]
          · exact ite_eq_right_iff.mpr fun hle' ↦
              False.elim (hteq (le_antisymm hle' ht.1))
        have hunion : Icc t₀ (s (k + 1)) = Icc t₀ (s k) ∪ Icc (s k) (s (k + 1)) :=
          (Icc_union_Icc_eq_Icc (hs_mem k hkm).1 (hs_mono (Nat.le_succ k))).symm
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro t ht
          rw [hunion] at ht
          rcases ht with ht1 | ht2
          · rw [h_eq_left ht1]
            exact (hΦk_sol w hw.1).1 t ht1
          · rw [h_eq_right ht2]
            exact (hΨk_sol (g_k w) hw.2).1 t (hsub_chart ht2)
        · rw [h_eq_left ⟨le_rfl, (hs_mem k hkm).1⟩]
          exact (hΦk_sol w hw.1).2.1
        · rw [hunion]
          exact ContinuousOn.union_of_isClosed
            ((hΦk_sol w hw.1).2.2.1.congr h_eq_left)
            (((hΨk_sol (g_k w) hw.2).2.2.1.mono hsub_chart).congr h_eq_right)
            isClosed_Icc isClosed_Icc
        · intro t ht
          rcases lt_trichotomy t (s k) with hlt | heq | hgt
          · rw [h_eq_left ⟨ht.1.le, hlt.le⟩]
            refine ((hΦk_sol w hw.1).2.2.2.1 t ⟨ht.1, hlt⟩).congr_of_eventuallyEq ?_
            filter_upwards [Ioo_mem_nhds ht.1 hlt] with τ hτ
            exact h_eq_left (Ioo_subset_Icc_self hτ)
          · subst t
            have hk_pos : 0 < k := by
              by_contra hk0
              have hk_eq : k = 0 := by omega
              subst hk_eq
              rw [hs_zero] at ht
              exact lt_irrefl t₀ ht.1
            have hh_pos : 0 < h := by
              by_contra hh0
              have hh_eq : h = 0 := le_antisymm (le_of_not_gt hh0) hh_nonneg
              have hsk_eq : s k = t₀ := by simp [s, hh_eq]
              rw [hsk_eq] at ht
              exact lt_irrefl t₀ ht.1
            have hleft : HasDerivWithinAt (Φ_next w) (F w.1 (s k) (Φ_next w (s k)))
                (Iic (s k)) (s k) := by
              have hd := (hΦk_sol w hw.1).2.2.2.2 hk_pos hh_pos
              rw [← h_eq_left ⟨(hs_mem k hkm).1, le_rfl⟩] at hd
              refine hd.congr_of_eventuallyEq ?_ (h_eq_left ⟨(hs_mem k hkm).1, le_rfl⟩)
              filter_upwards [Icc_mem_nhdsLE ht.1] with τ hτ
              exact h_eq_left hτ
            have hright : HasDerivWithinAt (Φ_next w) (F w.1 (s k) (Φ_next w (s k)))
                (Ici (s k)) (s k) := by
              have hsk_in : s k ∈ Ioo (s k - r) (s k + r) := ⟨by linarith, by linarith⟩
              have hd := ((hΨk_sol (g_k w) hw.2).2.2.2 (s k) hsk_in).hasDerivWithinAt
                (s := Ici (s k))
              rw [hagree_sk w hw, ← h_eq_left ⟨(hs_mem k hkm).1, le_rfl⟩] at hd
              refine hd.congr_of_eventuallyEq ?_ (h_eq_right ⟨le_rfl, hs_mono (Nat.le_succ k)⟩)
              filter_upwards [Icc_mem_nhdsGE ht.2] with τ hτ
              exact h_eq_right hτ
            exact hasDerivWithinAt_Ici_union_Iic_ps hright hleft
          · rw [h_eq_right ⟨hgt.le, ht.2.le⟩]
            have ht_chart : t ∈ Ioo (s k - r) (s k + r) :=
              ⟨by linarith [hgt, hr], by linarith [ht.2, hsk_step, hh_lt]⟩
            refine ((hΨk_sol (g_k w) hw.2).2.2.2 t ht_chart).congr_of_eventuallyEq ?_
            filter_upwards [Ioo_mem_nhds hgt ht.2] with τ hτ
            exact h_eq_right (Ioo_subset_Icc_self hτ)
        · intro _ hh_pos
          have hsk1_in : s (k + 1) ∈ Ioo (s k - r) (s k + r) :=
            ⟨by linarith [hs_mono (Nat.le_succ k), hr], by linarith [hsk_step, hh_lt]⟩
          have hd := ((hΨk_sol (g_k w) hw.2).2.2.2 (s (k + 1)) hsk1_in).hasDerivWithinAt
            (s := Iic (s (k + 1)))
          have hsk1_mem : s (k + 1) ∈ Icc (s k) (s (k + 1)) := ⟨hs_mono (Nat.le_succ k), le_rfl⟩
          rw [← h_eq_right hsk1_mem] at hd
          refine hd.congr_of_eventuallyEq ?_ (h_eq_right hsk1_mem)
          have hlt_sk : s k < s (k + 1) := by linarith [hsk_step, hh_pos]
          filter_upwards [Icc_mem_nhdsLE hlt_sk] with τ hτ
          exact h_eq_right hτ
  obtain ⟨W, Φ, hW, hbase_W, hΦ_smooth, hΦ_sol⟩ := hstep m le_rfl
  rw [hs_m] at hΦ_smooth hΦ_sol
  have href : EqOn (Φ (p₀, x t₀)) x (Icc t₀ b) :=
    eqOn_Icc_of_contDiffOn_sol hΩ (hF.of_le (by simp)) ⟨le_rfl, ht₀b⟩
      (hΦ_sol (p₀, x t₀) hbase_W).2.2.1 hx_cont
      (hΦ_sol (p₀, x t₀) hbase_W).1 (hΦ_sol (p₀, x t₀) hbase_W).2.1
      (hΦ_sol (p₀, x t₀) hbase_W).2.2.2.1 hx_deriv
  refine ⟨W, Φ, hW, hbase_W, href, hΦ_smooth, fun w hw ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, _⟩ := hΦ_sol w hw
  have hint : ∀ t ∈ Icc t₀ b, Φ w t = w.2 + ∫ s in t₀..t, F w.1 s (Φ w s) := by
    intro t ht
    have hf_cont : ContinuousOn (fun s ↦ F w.1 s (Φ w s)) (Icc t₀ b) :=
      hF.continuousOn.comp (continuousOn_const.prodMk (continuousOn_id.prodMk h3))
        fun s hs ↦ h1 s hs
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (a := t₀) (b := t) ht.1 (h3.mono (Icc_subset_Icc_right ht.2))
      (fun s hs ↦ h4 s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩)
      ((uIcc_of_le ht.1 ▸ hf_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable)
    rw [hftc, h2, add_sub_cancel]
  exact ⟨h1, h2, h3, hint, h4⟩

/-- **Continuation of local smooth parametric flows along `[a, b]`**: if `F : P → ℝ → E → E` is
`C^(n+1)` on an open set `Ω ⊆ P × ℝ × E` and `x : ℝ → E` is a solution for parameter `p₀` on
`[a, b]` (`t₀ ∈ [a, b]`) remaining in `Ω`, then there exist an open neighborhood `W` of
`(p₀, x t₀)` and a family `Φ : P × E → ℝ → E` extending `x` such that `w ↦ Φ w t` is
`C^(n+1)` on `W` for every `t ∈ [a, b]` and `t ↦ Φ w t` solves the initial-value problem and
Picard integral equation on `[a, b]` inside `Ω`. -/
theorem exists_contDiffOn_parametricFlow_of_sol
    {P E : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {n : ℕ∞} {Ω : Set (P × ℝ × E)} (hΩ : IsOpen Ω)
    {F : P → ℝ → E → E}
    (hF : ContDiffOn ℝ (n + 1) (fun q : P × ℝ × E ↦ F q.1 q.2.1 q.2.2) Ω)
    {p₀ : P} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b) {x : ℝ → E}
    (hx_cont : ContinuousOn x (Set.Icc a b))
    (hx_mem : ∀ t ∈ Set.Icc a b, (p₀, t, x t) ∈ Ω)
    (hx_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt x (F p₀ t (x t)) t) :
    ∃ (W : Set (P × E)) (Φ : P × E → ℝ → E),
      IsOpen W ∧ (p₀, x t₀) ∈ W ∧
      (∀ t ∈ Set.Icc a b, Φ (p₀, x t₀) t = x t) ∧
      (∀ t ∈ Set.Icc a b, ContDiffOn ℝ (n + 1) (fun w ↦ Φ w t) W) ∧
      ∀ w ∈ W,
        (∀ t ∈ Set.Icc a b, (w.1, t, Φ w t) ∈ Ω) ∧
        Φ w t₀ = w.2 ∧
        ContinuousOn (Φ w) (Set.Icc a b) ∧
        (∀ t ∈ Set.Icc a b, Φ w t = w.2 + ∫ s in t₀..t, F w.1 s (Φ w s)) ∧
        ∀ t ∈ Set.Ioo a b, HasDerivAt (Φ w) (F w.1 t (Φ w t)) t := by
  obtain ⟨W_fwd, Φ_fwd, hW_fwd, hbase_fwd, _, hfwd_smooth, hfwd_sol⟩ :=
    exists_contDiffOn_parametricFlow_fwd hΩ hF ht₀.2
      (hx_cont.mono (Icc_subset_Icc_left ht₀.1))
      (fun t ht ↦ hx_mem t (Icc_subset_Icc_left ht₀.1 ht))
      (fun t ht ↦ hx_deriv t ⟨lt_of_le_of_lt ht₀.1 ht.1, ht.2⟩)
  let rev : P × ℝ × E → P × ℝ × E := fun q ↦ (q.1, t₀ - q.2.1, q.2.2)
  have hrev_smooth : ContDiff ℝ (n + 1) rev := by unfold rev; fun_prop
  let Ω_rev : Set (P × ℝ × E) := rev ⁻¹' Ω
  have hΩ_rev : IsOpen Ω_rev := hΩ.preimage hrev_smooth.continuous
  let F_rev : P → ℝ → E → E := fun p u y ↦ -F p (t₀ - u) y
  have hF_rev : ContDiffOn ℝ (n + 1) (fun q : P × ℝ × E ↦ F_rev q.1 q.2.1 q.2.2) Ω_rev :=
    (hF.comp hrev_smooth.contDiffOn fun _ h ↦ h).neg
  let x_rev : ℝ → E := fun u ↦ x (t₀ - u)
  have hmap_rev : MapsTo (fun u : ℝ ↦ t₀ - u) (Icc 0 (t₀ - a)) (Icc a t₀) := fun u hu ↦
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hx_rev_cont : ContinuousOn x_rev (Icc 0 (t₀ - a)) :=
    (hx_cont.mono (Icc_subset_Icc_right ht₀.2)).comp
      (continuousOn_const.sub continuousOn_id) hmap_rev
  have hx_rev_mem : ∀ u ∈ Icc 0 (t₀ - a), (p₀, u, x_rev u) ∈ Ω_rev := fun u hu ↦
    hx_mem (t₀ - u) (Icc_subset_Icc_right ht₀.2 (hmap_rev hu))
  have hx_rev_deriv : ∀ u ∈ Ioo 0 (t₀ - a), HasDerivAt x_rev (F_rev p₀ u (x_rev u)) u := by
    intro u hu
    have hd := hx_deriv (t₀ - u) ⟨by linarith [hu.2], by linarith [hu.1, ht₀.2]⟩
    have hcomp := hd.scomp u ((hasDerivAt_const u t₀).sub (hasDerivAt_id u))
    simpa only [x_rev, F_rev, Function.comp_def, zero_sub, neg_one_smul] using hcomp
  obtain ⟨W_rev, Φ_rev, hW_rev, hbase_rev, _, hrev_smooth_Φ, hrev_sol⟩ :=
    exists_contDiffOn_parametricFlow_fwd hΩ_rev hF_rev (sub_nonneg.mpr ht₀.1)
      hx_rev_cont hx_rev_mem hx_rev_deriv
  let Φ_bwd : P × E → ℝ → E := fun w t ↦ Φ_rev w (t₀ - t)
  have hmap_bwd : MapsTo (fun t : ℝ ↦ t₀ - t) (Icc a t₀) (Icc 0 (t₀ - a)) := fun t ht ↦
    ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
  let W : Set (P × E) := W_rev ∩ W_fwd
  have hW : IsOpen W := hW_rev.inter hW_fwd
  have hbase_W : (p₀, x t₀) ∈ W := ⟨by simpa [x_rev] using hbase_rev, hbase_fwd⟩
  let Φ : P × E → ℝ → E := fun w t ↦ if t ≤ t₀ then Φ_bwd w t else Φ_fwd w t
  have hΦ_smooth : ∀ t ∈ Icc a b, ContDiffOn ℝ (n + 1) (fun w ↦ Φ w t) W := by
    intro t ht
    by_cases hle : t ≤ t₀
    · have heq : EqOn (fun w ↦ Φ w t) (fun w ↦ Φ_bwd w t) W := fun w _ ↦
        ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hle)
      exact ((hrev_smooth_Φ (t₀ - t) (hmap_bwd ⟨ht.1, hle⟩)).mono inter_subset_left).congr heq
    · have heq : EqOn (fun w ↦ Φ w t) (fun w ↦ Φ_fwd w t) W := fun w _ ↦
        ite_eq_right_iff.mpr fun hle' ↦ False.elim (hle hle')
      exact ((hfwd_smooth t ⟨le_of_not_ge hle, ht.2⟩).mono inter_subset_right).congr heq
  have hΦ_sol : ∀ w ∈ W,
      (∀ t ∈ Icc a b, (w.1, t, Φ w t) ∈ Ω) ∧
      Φ w t₀ = w.2 ∧
      ContinuousOn (Φ w) (Icc a b) ∧
      (∀ t ∈ Icc a b, Φ w t = w.2 + ∫ s in t₀..t, F w.1 s (Φ w s)) ∧
      ∀ t ∈ Ioo a b, HasDerivAt (Φ w) (F w.1 t (Φ w t)) t := by
    intro w hw
    have hbwd_init : Φ_bwd w t₀ = w.2 := by
      simpa only [Φ_bwd, sub_self] using (hrev_sol w hw.1).2.1
    have h_eq_left : EqOn (Φ w) (Φ_bwd w) (Icc a t₀) := fun t ht ↦
      ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ht.2)
    have h_eq_right : EqOn (Φ w) (Φ_fwd w) (Icc t₀ b) := by
      intro t ht
      by_cases hteq : t = t₀
      · subst hteq
        simp [Φ, hbwd_init, (hfwd_sol w hw.2).2.1]
      · exact ite_eq_right_iff.mpr fun hle' ↦
          False.elim (hteq (le_antisymm hle' ht.1))
    have hunion : Icc a b = Icc a t₀ ∪ Icc t₀ b := (Icc_union_Icc_eq_Icc ht₀.1 ht₀.2).symm
    have hmem : ∀ t ∈ Icc a b, (w.1, t, Φ w t) ∈ Ω := by
      intro t ht
      rw [hunion] at ht
      rcases ht with ht1 | ht2
      · rw [h_eq_left ht1]
        have hm := (hrev_sol w hw.1).1 (t₀ - t) (hmap_bwd ht1)
        simpa [Ω_rev, rev, Φ_bwd] using hm
      · rw [h_eq_right ht2]
        exact (hfwd_sol w hw.2).1 t ht2
    have hinit : Φ w t₀ = w.2 := by
      rw [h_eq_left ⟨ht₀.1, le_rfl⟩, hbwd_init]
    have hcont_bwd : ContinuousOn (Φ_bwd w) (Icc a t₀) :=
      (hrev_sol w hw.1).2.2.1.comp (continuousOn_const.sub continuousOn_id) hmap_bwd
    have hcont : ContinuousOn (Φ w) (Icc a b) := by
      rw [hunion]
      exact ContinuousOn.union_of_isClosed
        (hcont_bwd.congr h_eq_left)
        ((hfwd_sol w hw.2).2.2.1.congr h_eq_right)
        isClosed_Icc isClosed_Icc
    have hderiv_bwd : ∀ t ∈ Ioo a t₀, HasDerivAt (Φ_bwd w) (F w.1 t (Φ_bwd w t)) t := by
      intro t ht
      have hd := (hrev_sol w hw.1).2.2.2.2 (t₀ - t)
        ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
      have hcomp := hd.scomp t ((hasDerivAt_const t t₀).sub (hasDerivAt_id t))
      simpa only [Φ_bwd, F_rev, Function.comp_def, sub_sub_cancel, zero_sub,
        neg_one_smul, neg_neg] using hcomp
    have hderiv : ∀ t ∈ Ioo a b, HasDerivAt (Φ w) (F w.1 t (Φ w t)) t := by
      intro t ht
      rcases lt_trichotomy t t₀ with hlt | heq | hgt
      · rw [h_eq_left ⟨ht.1.le, hlt.le⟩]
        refine (hderiv_bwd t ⟨ht.1, hlt⟩).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds ht.1 hlt] with τ hτ
        exact h_eq_left (Ioo_subset_Icc_self hτ)
      · subst t
        have hf_cont_bwd : ContinuousOn (fun s ↦ F w.1 s (Φ_bwd w s)) (Icc a t₀) :=
          hF.continuousOn.comp (continuousOn_const.prodMk (continuousOn_id.prodMk hcont_bwd))
            fun s hs ↦ by
              have hm := (hrev_sol w hw.1).1 (t₀ - s) (hmap_bwd hs)
              simpa [Ω_rev, rev, Φ_bwd] using hm
        have hf_cont_fwd : ContinuousOn (fun s ↦ F w.1 s (Φ_fwd w s)) (Icc t₀ b) :=
          hF.continuousOn.comp
            (continuousOn_const.prodMk (continuousOn_id.prodMk (hfwd_sol w hw.2).2.2.1))
            fun s hs ↦ (hfwd_sol w hw.2).1 s hs
        have hleft : HasDerivWithinAt (Φ w) (F w.1 t₀ (Φ w t₀)) (Iic t₀) t₀ := by
          let g : ℝ → E := fun s ↦ F w.1 (projIcc a t₀ ht₀.1 s) (Φ_bwd w (projIcc a t₀ ht₀.1 s))
          have hg_cont : Continuous g :=
            hf_cont_bwd.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
              fun s ↦ (projIcc a t₀ ht₀.1 s).2
          have hprim := (hg_cont.integral_hasStrictDerivAt t₀ t₀).hasDerivAt.const_add w.2
          simp only [g, projIcc_of_mem ht₀.1 ⟨ht₀.1, le_rfl⟩, hbwd_init, ← hinit] at hprim
          refine hprim.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [hinit])
          filter_upwards [Icc_mem_nhdsLE ht.1] with r hr
          rw [h_eq_left hr]
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
            (a := r) (b := t₀) hr.2 (hcont_bwd.mono (Icc_subset_Icc_left hr.1))
            (fun s hs ↦ hderiv_bwd s ⟨lt_of_le_of_lt hr.1 hs.1, hs.2⟩)
            ((uIcc_of_le hr.2 ▸ hf_cont_bwd.mono (Icc_subset_Icc_left hr.1)).intervalIntegrable)
          have hcongr : ∫ s in t₀..r, g s = ∫ s in t₀..r, F w.1 s (Φ_bwd w s) :=
            intervalIntegral.integral_congr fun s hs ↦ by
              simp only [g, projIcc_of_mem ht₀.1 (uIcc_subset_Icc ⟨ht₀.1, le_rfl⟩ hr hs)]
          rw [hcongr, intervalIntegral.integral_symm, hftc, hbwd_init, hinit]
          abel
        have hright : HasDerivWithinAt (Φ w) (F w.1 t₀ (Φ w t₀)) (Ici t₀) t₀ := by
          let g : ℝ → E := fun s ↦ F w.1 (projIcc t₀ b ht₀.2 s) (Φ_fwd w (projIcc t₀ b ht₀.2 s))
          have hg_cont : Continuous g :=
            hf_cont_fwd.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
              fun s ↦ (projIcc t₀ b ht₀.2 s).2
          have hprim := (hg_cont.integral_hasStrictDerivAt t₀ t₀).hasDerivAt.const_add w.2
          simp only [g, projIcc_of_mem ht₀.2 ⟨le_rfl, ht₀.2⟩,
            (hfwd_sol w hw.2).2.1, ← hinit] at hprim
          refine hprim.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [hinit])
          filter_upwards [Icc_mem_nhdsGE ht.2] with r hr
          rw [h_eq_right hr, (hfwd_sol w hw.2).2.2.2.1 r hr, hinit]
          congr 1
          exact intervalIntegral.integral_congr fun s hs ↦ by
            simp only [projIcc_of_mem (mem_Icc.mp ht₀).2
              (uIcc_subset_Icc ⟨le_rfl, (mem_Icc.mp ht₀).2⟩ hr hs)]
        exact hasDerivWithinAt_Ici_union_Iic_ps hright hleft
      · rw [h_eq_right ⟨hgt.le, ht.2.le⟩]
        refine ((hfwd_sol w hw.2).2.2.2.2 t ⟨hgt, ht.2⟩).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hgt ht.2] with τ hτ
        exact h_eq_right (Ioo_subset_Icc_self hτ)
    have hint : ∀ t ∈ Icc a b, Φ w t = w.2 + ∫ s in t₀..t, F w.1 s (Φ w s) := by
      intro t ht
      have hf_cont : ContinuousOn (fun s ↦ F w.1 s (Φ w s)) (Icc a b) :=
        hF.continuousOn.comp (continuousOn_const.prodMk (continuousOn_id.prodMk hcont))
          fun s hs ↦ hmem s hs
      have hsub : uIcc t₀ t ⊆ Icc a b := uIcc_subset_Icc ht₀ ht
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (a := min t₀ t) (b := max t₀ t) (min_le_max (a := t₀) (b := t))
        (hcont.mono hsub) (fun s hs ↦ hderiv s ⟨lt_of_le_of_lt (le_min ht₀.1 ht.1) hs.1,
          lt_of_lt_of_le hs.2 (max_le ht₀.2 ht.2)⟩)
        ((hf_cont.mono (uIcc_of_le (min_le_max (a := t₀) (b := t)) ▸ hsub)).intervalIntegrable)
      rcases le_total t₀ t with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at hftc
        rw [hftc, hinit, add_sub_cancel]
      · rw [min_eq_right hle, max_eq_left hle] at hftc
        rw [intervalIntegral.integral_symm, hftc, hinit]
        abel
    exact ⟨hmem, hinit, hcont, hint, hderiv⟩
  have href : EqOn (Φ (p₀, x t₀)) x (Icc a b) :=
    eqOn_Icc_of_contDiffOn_sol hΩ (hF.of_le (by simp)) ht₀
      (hΦ_sol (p₀, x t₀) hbase_W).2.2.1 hx_cont
      (hΦ_sol (p₀, x t₀) hbase_W).1 (hΦ_sol (p₀, x t₀) hbase_W).2.1
      (hΦ_sol (p₀, x t₀) hbase_W).2.2.2.2 hx_deriv
  exact ⟨W, Φ, hW, hbase_W, href, hΦ_smooth, hΦ_sol⟩

end ParametricFlowContinuation

end ODE
