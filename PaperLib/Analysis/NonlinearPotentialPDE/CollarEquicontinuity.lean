/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.CollarDeviation
public import PaperLib.Analysis.NonlinearPotentialPDE.CollarWolffBound
public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianWolff

import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianHarnack

/-!
# Uniform Upper Bound and Interior Equicontinuity on the Boundary Collar

Proves uniform $L^\infty$ bounds and uniform equicontinuity for any family `uSeq` of $k$-Hessian
Dirichlet solutions $F_k[-u_m] = \nu_m$ dominated on $\Omega$ by $\bar{\nu}$, on every compact
subset $K \subseteq V_{\mathrm{bar}} \cap \Omega$ where $\bar{v}$ is finite and continuous.

## Main declarations

* `TauCeti.PDE.uniform_upper_bound_on_compact_collar`
* `TauCeti.PDE.wolff_small_on_compact_collar`
* `TauCeti.PDE.equicontinuous_on_collar_seq`
* `TauCeti.PDE.continuousOn_monotoneEnvelopeOn_collar`
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped CompactlySupported ContDiff ENNReal Matrix.Norms.Operator NNReal Topology

namespace TauCeti.PDE

section CollarEqui

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

private lemma euclidHessian_congr_eventuallyEq {f g : E → ℝ} {x : E} (h : f =ᶠ[𝓝 x] g) :
    euclidHessian f x = euclidHessian g x := by
  ext i j
  simp only [euclidHessian_apply]
  have hfd : (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ g y (EuclideanSpace.single j 1) := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    rw [hy.fderiv_eq]
  rw [hfd.fderiv_eq]

private lemma continuous_kHessianOp_ce {k : ℕ} {w : E → ℝ} (hw : ContDiff ℝ 2 w) :
    Continuous (fun x ↦ kHessianOp k w x) := by
  have heq : (fun x ↦ kHessianOp k w x) = fun x ↦ elemSymmMatrix k (euclidHessian w x) :=
    funext fun x ↦ kHessianOp_def k w x
  rw [heq]
  have hhess : Continuous (euclidHessian w) :=
    continuousOn_univ.mp
      (contDiffOn_hessianMatrix (n := 0) isOpen_univ hw.contDiffOn).continuousOn
  exact (contDiff_elemSymmMatrix (N := n + 1) (r := (0 : WithTop ℕ∞)) k).continuous.comp hhess

private lemma upperSemicontinuousOn_of_eq_coe_ce {k : ℕ} {Ω U : Set E} (_hΩ : IsOpen Ω)
    {u : E → EReal} (hu : IsKSubharmonicOn k Ω u) (hU : U ⊆ Ω)
    {g : E → ℝ} (hg : ∀ x ∈ U, u x = (g x : EReal)) :
    UpperSemicontinuousOn g U := fun y hy c hc ↦ by
  have hlt : u y < (c : EReal) := by
    rw [hg y hy, EReal.coe_lt_coe_iff]
    exact hc
  have husc := hu.upperSemicontinuousOn y (hU hy) (c : EReal) hlt
  filter_upwards [nhdsWithin_mono y hU husc, self_mem_nhdsWithin] with z hz hzU
  change u z < (c : EReal) at hz
  rw [hg z hzU, EReal.coe_lt_coe_iff] at hz
  exact hz

private lemma exists_compact_collar_nbhd {K U : Set E} (hK : IsCompact K) (hKne : K.Nonempty)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (R : ℝ) (K' : Set E), 0 < R ∧ IsCompact K' ∧ K' ⊆ U ∧
      ∀ x ∈ K, Metric.closedBall x R ⊆ K' := by
  have hex : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ Metric.closedBall x (2 * r) ⊆ U :=
    fun x hx ↦ by
      obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp hU x (hKU hx)
      refine ⟨ρ / 4, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hsub⟩
  choose rad hrad_pos hrad_sub using fun x (hx : x ∈ K) ↦ hex x hx
  have hcov : K ⊆ ⋃ (p : {x // x ∈ K}), Metric.ball p.1 (rad p.1 p.2) := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hrad_pos x hx)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun p : {x // x ∈ K} ↦ Metric.ball p.1 (rad p.1 p.2))
    (fun _ ↦ Metric.isOpen_ball) hcov
  have hs_ne : s.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hKne
    have hx₀' := hs hx₀
    rw [Set.mem_iUnion₂] at hx₀'
    obtain ⟨p, hp, _⟩ := hx₀'
    exact ⟨p, hp⟩
  let R : ℝ := s.inf' hs_ne fun p ↦ rad p.1 p.2
  have hR_pos : 0 < R := (Finset.lt_inf'_iff hs_ne).mpr fun p _ ↦ hrad_pos p.1 p.2
  let K' : Set E := ⋃ p ∈ s, Metric.closedBall p.1 (2 * rad p.1 p.2)
  have hK'_comp : IsCompact K' := s.isCompact_biUnion fun p _ ↦ isCompact_closedBall _ _
  have hK'_sub : K' ⊆ U :=
    Set.iUnion₂_subset fun p _ ↦ hrad_sub p.1 p.2
  refine ⟨R, K', hR_pos, hK'_comp, hK'_sub, fun x hx y hy ↦ ?_⟩
  have hx_cov := hs hx
  rw [Set.mem_iUnion₂] at hx_cov
  obtain ⟨p, hp, hxp⟩ := hx_cov
  have hR_le : R ≤ rad p.1 p.2 := Finset.inf'_le (fun q ↦ rad q.1 q.2) hp
  refine Set.mem_iUnion₂.mpr ⟨p, hp, Metric.mem_closedBall.mpr ?_⟩
  have hyx : dist y x ≤ R := Metric.mem_closedBall.mp hy
  have hxp' : dist x p.1 < rad p.1 p.2 := Metric.mem_ball.mp hxp
  exact (dist_triangle y x p.1).trans (by linarith)

private lemma truncatedWolffPotential_mono_measure {η₁ η₂ : Measure E}
    (hle : η₁ ≤ η₂) {α p s R : ℝ} (hp1 : 1 < p) (x₀ : E) :
    TauCeti.truncatedWolffPotential η₁ α p s R x₀ ≤
      TauCeti.truncatedWolffPotential η₂ α p s R x₀ :=
  TauCeti.truncatedWolffPotential_mono hle α hp1 s R x₀

private lemma lintegral_Ioc_wolff_tail_le {k : ℕ} (hk1 : 1 ≤ k) {η : Measure E} {Ω : Set E}
    (hη_fin : η Ω < ⊤) {R₀ Rmax : ℝ} (hR₀ : 0 < R₀) (hRle : R₀ ≤ Rmax) :
    ∃ C_tail : ℝ, 0 ≤ C_tail ∧
      ∀ x : E,
        ∫⁻ r in Set.Ioc R₀ Rmax,
          TauCeti.wolffIntegrand (η.restrict Ω)
            (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) ((n + 1 : ℕ) : ℝ) x r ≤
          ENNReal.ofReal C_tail := by
  let α : ℝ := 2 * (k : ℝ) / ((k : ℝ) + 1)
  let p : ℝ := (k : ℝ) + 1
  let s : ℝ := ((n + 1 : ℕ) : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hαp_s : α * p - s = 2 * (k : ℝ) - s := by
    dsimp only [α, p]; rw [div_mul_cancel₀ _ hk1_ne]
  have hp_sub : 1 / (p - 1) = 1 / (k : ℝ) := by
    dsimp only [p]; ring_nf
  let B : ℝ := max (R₀ ^ (2 * (k : ℝ) - s)) (Rmax ^ (2 * (k : ℝ) - s))
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.rpow_pos_of_pos hR₀ _) (le_max_left _ _)
  let M_eta : ℝ := (η Ω).toReal
  have hM_nn : 0 ≤ M_eta := ENNReal.toReal_nonneg
  let C_int : ℝ := (M_eta * B) ^ ((1 : ℝ) / (k : ℝ)) / R₀
  let C_tail : ℝ := C_int * (Rmax - R₀)
  refine ⟨C_tail, mul_nonneg (by positivity) (sub_nonneg.mpr hRle), fun x ↦ ?_⟩
  have hpt : ∀ r ∈ Set.Ioc R₀ Rmax,
      TauCeti.wolffIntegrand (η.restrict Ω) α p s x r ≤ ENNReal.ofReal C_int :=
    fun r ⟨hr_lo, hr_hi⟩ ↦ by
      have hr_pos : 0 < r := hR₀.trans hr_lo
      have hmeas_le : (η.restrict Ω) (Metric.ball x r) ≤ ENNReal.ofReal M_eta := by
        calc (η.restrict Ω) (Metric.ball x r)
            ≤ (η.restrict Ω) Set.univ := measure_mono (Set.subset_univ _)
          _ = η Ω := Measure.restrict_apply_univ _
          _ = ENNReal.ofReal M_eta := (ENNReal.ofReal_toReal hη_fin.ne).symm
      have hrpow_le : r ^ (α * p - s) ≤ B := by
        rw [hαp_s]
        by_cases hexp : 0 ≤ 2 * (k : ℝ) - s
        · exact (Real.rpow_le_rpow hr_pos.le hr_hi hexp).trans (le_max_right _ _)
        · push Not at hexp
          exact (Real.rpow_le_rpow_of_nonpos hR₀ hr_lo.le hexp.le).trans (le_max_left _ _)
      have hnum_le : ((η.restrict Ω) (Metric.ball x r) * ENNReal.ofReal (r ^ (α * p - s))) ^
            ((1 : ℝ) / (k : ℝ)) ≤ ENNReal.ofReal ((M_eta * B) ^ ((1 : ℝ) / (k : ℝ))) := by
        calc ((η.restrict Ω) (Metric.ball x r) * ENNReal.ofReal (r ^ (α * p - s))) ^
              ((1 : ℝ) / (k : ℝ))
            ≤ (ENNReal.ofReal M_eta * ENNReal.ofReal B) ^ ((1 : ℝ) / (k : ℝ)) :=
              ENNReal.rpow_le_rpow
                (mul_le_mul' hmeas_le (ENNReal.ofReal_le_ofReal hrpow_le)) (by positivity)
          _ = ENNReal.ofReal ((M_eta * B) ^ ((1 : ℝ) / (k : ℝ))) := by
              rw [← ENNReal.ofReal_mul hM_nn,
                ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hM_nn hB_pos.le) (by positivity)]
      rw [TauCeti.wolffIntegrand_def, hp_sub]
      dsimp only [C_int]
      rw [ENNReal.ofReal_div_of_pos hR₀]
      exact ENNReal.div_le_div hnum_le (ENNReal.ofReal_le_ofReal hr_lo.le)
  calc ∫⁻ r in Set.Ioc R₀ Rmax, TauCeti.wolffIntegrand (η.restrict Ω) α p s x r
      ≤ ∫⁻ _ in Set.Ioc R₀ Rmax, ENNReal.ofReal C_int :=
        setLIntegral_mono' measurableSet_Ioc hpt
    _ = ENNReal.ofReal C_int * volume (Set.Ioc R₀ Rmax) := setLIntegral_const _ _
    _ = ENNReal.ofReal C_tail := by
        rw [Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity)]

/-- **Uniform Upper Bound on Compact Collar**: if `uSeq m` solves $F_k[-u_m] = \nu_m$ on
$\Omega$ with $\nu_m|_\Omega \le \bar{\nu}|_\Omega$, and $\bar{v}$ solves $F_k[-\bar{v}] =
\bar{\nu}$ and is finite and continuous on $V_{\mathrm{bar}} \cap \Omega$, then `uSeq` is
uniformly bounded on every compact $K \subseteq V_{\mathrm{bar}} \cap \Omega$. -/
theorem uniform_upper_bound_on_compact_collar {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω V_bar : Set E} (hΩ : IsUniformlyKMinusOneConvexDomain k Ω) (hV_open : IsOpen V_bar)
    {μOp : (E → EReal) → Measure E} (hTW : IsTrudingerWangMeasureOp k Ω μOp)
    {νBar : Measure E} (hνBar : νBar Ω < ⊤) {vBar : E → EReal}
    (hvBar : IsKHessianDirichletSol k Ω μOp νBar vBar)
    (hvBar_fin : ∀ x ∈ V_bar ∩ Ω, vBar x ≠ ⊥ ∧ vBar x ≠ ⊤)
    (hvBar_cont : ContinuousOn (fun x ↦ (vBar x).toReal) (V_bar ∩ Ω))
    {νSeq : ℕ → Measure E} {uSeq : ℕ → E → EReal}
    (hdom : ∀ m, (νSeq m).restrict Ω ≤ νBar.restrict Ω)
    (hsol : ∀ m, IsKHessianDirichletSol k Ω μOp (νSeq m) (uSeq m))
    {K : Set E} (hK : IsCompact K) (hKV : K ⊆ V_bar ∩ Ω) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m, ∀ x ∈ K, 0 ≤ uSeq m x ∧ uSeq m x ≤ (M : EReal) := by
  by_cases hKne : K.Nonempty
  · obtain ⟨K_pv, hK_pv_pos, hPV⟩ :=
      labutin_phucVerbitsky_kHessianWolffBound_proof (n + 1) k hk1 hkN
    obtain ⟨C_w, hCw_pos, hCw⟩ := wolff_integral_le_ballOsc_of_dirichletSol k hk1 hkN
    obtain ⟨R_nbhd, K', hR_nbhd_pos, hK'_comp, hK'_sub, hK'_ball⟩ :=
      exists_compact_collar_nbhd hK hKne (hV_open.inter hΩ.isOpen) hKV
    let R₀ : ℝ := R_nbhd / 9
    have hR₀_pos : 0 < R₀ := by positivity
    have hv_osc_bd : ∃ M_v : ℝ, 0 ≤ M_v ∧
        ∀ x ∈ K', |(vBar x).toReal| ≤ M_v := by
      have hK'_ne : K'.Nonempty := by
        obtain ⟨x₀, hx₀⟩ := hKne
        exact ⟨x₀, hK'_ball x₀ hx₀ (Metric.mem_closedBall_self hR_nbhd_pos.le)⟩
      obtain ⟨M_v, hM_v⟩ := hK'_comp.bddAbove_image
        ((hvBar_cont.mono hK'_sub).norm)
      refine ⟨max M_v 0, le_max_right _ _, fun x hx ↦ ?_⟩
      exact (hM_v ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    obtain ⟨M_v, hMv_nn, hMv_bd⟩ := hv_osc_bd
    have hwolff_in : ∀ x ∈ K,
        TauCeti.truncatedWolffPotential (νBar.restrict Ω)
          (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) ((n + 1 : ℕ) : ℝ) R₀ x ≤
          ENNReal.ofReal (C_w * (2 * M_v)) := fun x hx ↦ by
      have hball9 : Metric.closedBall x (9 * R₀) ⊆ K' := by
        rw [show 9 * R₀ = R_nbhd by dsimp only [R₀]; ring]
        exact hK'_ball x hx
      have hbd := hCw hΩ hTW hvBar hR₀_pos (hball9.trans (hK'_sub.trans Set.inter_subset_right))
        (fun y hy ↦ hvBar_fin y (hK'_sub (hball9 hy)))
        (hvBar_cont.mono (hball9.trans hK'_sub))
      refine hbd.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hCw_pos.le))
      have hsub8 : Metric.closedBall x (8 * R₀) ⊆ K' :=
        (Metric.closedBall_subset_closedBall (by linarith)).trans hball9
      have hsup : collarBallSup (fun y ↦ (vBar y).toReal) x (8 * R₀) ≤ M_v :=
        collarBallSup_le (by positivity) fun y hy ↦ (abs_le.mp (hMv_bd y (hsub8 hy))).2
      have hinf : -M_v ≤ collarBallInf (fun y ↦ (vBar y).toReal) x (8 * R₀) :=
        le_collarBallInf (by positivity) fun y hy ↦ (abs_le.mp (hMv_bd y (hsub8 hy))).1
      rw [collarBallOsc_def]
      linarith
    obtain ⟨C_tail, hCtail_nn, htail⟩ :=
      lintegral_Ioc_wolff_tail_le (n := n) hk1 hνBar hR₀_pos
        (le_max_left R₀ (2 * Metric.diam Ω))
    let W_max : ℝ := C_w * (2 * M_v) + C_tail
    refine ⟨K_pv * W_max, mul_nonneg hK_pv_pos.le (by positivity), fun m x hx ↦ ?_⟩
    have hsol' := (isKHessianDirichletSol_iff k Ω μOp (νSeq m) (uSeq m)).mp (hsol m)
    have hxΩ : x ∈ Ω := (hKV hx).2
    refine ⟨hsol'.1 x hxΩ, ?_⟩
    have hνm_fin : νSeq m Ω < ⊤ := by
      have h1 : νSeq m Ω = (νSeq m).restrict Ω Ω := by
        rw [Measure.restrict_apply hΩ.isOpen.measurableSet, Set.inter_self]
      have h2 : (νBar.restrict Ω) Ω = νBar Ω := by
        rw [Measure.restrict_apply hΩ.isOpen.measurableSet, Set.inter_self]
      rw [h1]
      exact (hdom m Ω).trans_lt (h2 ▸ hνBar)
    have hpv := hPV Ω hΩ μOp hTW (νSeq m) hνm_fin (uSeq m) (hsol m) x hxΩ
    have hp_gt1 : (1 : ℝ) < (k : ℝ) + 1 := by linarith [Nat.one_le_cast (α := ℝ).mpr hk1]
    have hmono_w := truncatedWolffPotential_mono_measure (hdom m) hp_gt1 x
      (α := 2 * (k : ℝ) / ((k : ℝ) + 1)) (s := ((n + 1 : ℕ) : ℝ)) (R := 2 * Metric.diam Ω)
    have hsplit : TauCeti.truncatedWolffPotential (νBar.restrict Ω)
          (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) ((n + 1 : ℕ) : ℝ)
          (2 * Metric.diam Ω) x ≤ ENNReal.ofReal W_max := by
      rw [TauCeti.truncatedWolffPotential_def]
      calc ∫⁻ r in Set.Ioc 0 (2 * Metric.diam Ω),
            TauCeti.wolffIntegrand (νBar.restrict Ω)
              (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) ((n + 1 : ℕ) : ℝ) x r
          ≤ ∫⁻ r in Set.Ioc 0 (max R₀ (2 * Metric.diam Ω)),
              TauCeti.wolffIntegrand (νBar.restrict Ω)
                (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) ((n + 1 : ℕ) : ℝ) x r :=
            lintegral_mono_set (Set.Ioc_subset_Ioc_right (le_max_right _ _))
        _ = (∫⁻ r in Set.Ioc 0 R₀,
              TauCeti.wolffIntegrand (νBar.restrict Ω)
                (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) ((n + 1 : ℕ) : ℝ) x r) +
            (∫⁻ r in Set.Ioc R₀ (max R₀ (2 * Metric.diam Ω)),
              TauCeti.wolffIntegrand (νBar.restrict Ω)
                (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) ((n + 1 : ℕ) : ℝ) x r) := by
            have hU : Set.Ioc 0 (max R₀ (2 * Metric.diam Ω)) =
                Set.Ioc 0 R₀ ∪ Set.Ioc R₀ (max R₀ (2 * Metric.diam Ω)) :=
              (Set.Ioc_union_Ioc_eq_Ioc hR₀_pos.le (le_max_left _ _)).symm
            rw [hU, lintegral_union measurableSet_Ioc]
            exact Set.Ioc_disjoint_Ioc_of_le le_rfl
        _ ≤ ENNReal.ofReal (C_w * (2 * M_v)) + ENNReal.ofReal C_tail := by
            have h1 := hwolff_in x hx
            rw [TauCeti.truncatedWolffPotential_def] at h1
            exact add_le_add h1 (htail x)
        _ = ENNReal.ofReal W_max :=
            (ENNReal.ofReal_add (mul_nonneg hCw_pos.le (by positivity)) hCtail_nn).symm
    have hmul_le : ENNReal.ofReal K_pv *
          TauCeti.truncatedWolffPotential ((νSeq m).restrict Ω)
            (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) ((n + 1 : ℕ) : ℝ)
            (2 * Metric.diam Ω) x ≤
          ENNReal.ofReal (K_pv * W_max) := by
      calc ENNReal.ofReal K_pv *
            TauCeti.truncatedWolffPotential ((νSeq m).restrict Ω)
              (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) ((n + 1 : ℕ) : ℝ)
              (2 * Metric.diam Ω) x
          ≤ ENNReal.ofReal K_pv *
              TauCeti.truncatedWolffPotential (νBar.restrict Ω)
                (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) ((n + 1 : ℕ) : ℝ)
                (2 * Metric.diam Ω) x :=
            mul_le_mul_of_nonneg_left hmono_w bot_le
        _ ≤ ENNReal.ofReal K_pv * ENNReal.ofReal W_max :=
            mul_le_mul_of_nonneg_left hsplit bot_le
        _ = ENNReal.ofReal (K_pv * W_max) := (ENNReal.ofReal_mul hK_pv_pos.le).symm
    have h_coe : ((ENNReal.ofReal (K_pv * W_max) : ℝ≥0∞) : EReal) =
        ((K_pv * W_max : ℝ) : EReal) := by
      have hW_max_nn : 0 ≤ W_max := add_nonneg (mul_nonneg hCw_pos.le (by positivity)) hCtail_nn
      rw [EReal.coe_ennreal_ofReal, max_eq_left (mul_nonneg hK_pv_pos.le hW_max_nn)]
    exact hpv.trans ((EReal.coe_ennreal_le_coe_ennreal_iff.mpr hmul_le).trans_eq h_coe)
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    exact ⟨0, le_rfl, fun _ _ hx ↦ hx.elim⟩

/-- **Uniform Smallness of Truncated Wolff Potential on a Compact Collar**: if $\bar{v}$ solves
$F_k[-\bar{v}] = \bar{\nu}$ and is finite and continuous on $V_{\mathrm{bar}} \cap \Omega$, then
for any compact $K \subseteq V_{\mathrm{bar}} \cap \Omega$ and $\eta > 0$, there exists
$R_1 > 0$ such that for all $x \in K$, $\overline{B(x, 9 R_1)} \subseteq V_{\mathrm{bar}} \cap
\Omega$ and $\mathcal{W}_{2k/(k+1),\, k+1,\, n+1}^{\bar{\nu}|_\Omega,\, R_1}(x) \le \eta$. -/
theorem wolff_small_on_compact_collar {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω V_bar : Set E} (hΩ : IsUniformlyKMinusOneConvexDomain k Ω) (hV_open : IsOpen V_bar)
    {μOp : (E → EReal) → Measure E} (hTW : IsTrudingerWangMeasureOp k Ω μOp)
    {νBar : Measure E} {vBar : E → EReal}
    (hvBar : IsKHessianDirichletSol k Ω μOp νBar vBar)
    (hvBar_fin : ∀ x ∈ V_bar ∩ Ω, vBar x ≠ ⊥ ∧ vBar x ≠ ⊤)
    (hvBar_cont : ContinuousOn (fun x ↦ (vBar x).toReal) (V_bar ∩ Ω))
    {K : Set E} (hK : IsCompact K) (hKV : K ⊆ V_bar ∩ Ω) {η : ℝ} (hη : 0 < η) :
    ∃ R₁ : ℝ, 0 < R₁ ∧ ∀ x ∈ K,
      Metric.closedBall x (9 * R₁) ⊆ V_bar ∩ Ω ∧
      TauCeti.truncatedWolffPotential (νBar.restrict Ω)
        (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) ((n + 1 : ℕ) : ℝ) R₁ x ≤
        ENNReal.ofReal η := by
  by_cases hKne : K.Nonempty
  · obtain ⟨C_w, hCw_pos, hCw⟩ := wolff_integral_le_ballOsc_of_dirichletSol k hk1 hkN
    obtain ⟨R_nbhd, K', hR_nbhd_pos, hK'_comp, hK'_sub, hK'_ball⟩ :=
      exists_compact_collar_nbhd hK hKne (hV_open.inter hΩ.isOpen) hKV
    obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
      (hK'_comp.uniformContinuousOn_of_continuous (hvBar_cont.mono hK'_sub))
      (η / (3 * C_w)) (by positivity)
    let R₁ : ℝ := min (R_nbhd / 9) (δ / 17)
    have hR₁_pos : 0 < R₁ := lt_min (by positivity) (by positivity)
    refine ⟨R₁, hR₁_pos, fun x hx ↦ ?_⟩
    have hball9 : Metric.closedBall x (9 * R₁) ⊆ K' :=
      (Metric.closedBall_subset_closedBall
        (by nlinarith [min_le_left (R_nbhd / 9) (δ / 17)])).trans (hK'_ball x hx)
    refine ⟨hball9.trans hK'_sub, ?_⟩
    have hbd := hCw hΩ hTW hvBar hR₁_pos (hball9.trans (hK'_sub.trans Set.inter_subset_right))
      (fun y hy ↦ hvBar_fin y (hK'_sub (hball9 hy)))
      (hvBar_cont.mono (hball9.trans hK'_sub))
    refine hbd.trans (ENNReal.ofReal_le_ofReal ?_)
    have hsub8 : Metric.closedBall x (8 * R₁) ⊆ K' :=
      (Metric.closedBall_subset_closedBall (by linarith)).trans hball9
    have hxK' : x ∈ K' := hball9 (Metric.mem_closedBall_self (by positivity))
    have hsup : collarBallSup (fun y ↦ (vBar y).toReal) x (8 * R₁) ≤
        (vBar x).toReal + η / (3 * C_w) :=
      collarBallSup_le (by positivity) fun y hy ↦ by
        have hd : dist y x < δ :=
          (Metric.mem_closedBall.mp hy).trans_lt (by
            nlinarith [min_le_right (R_nbhd / 9) (δ / 17)])
        have hdist := (hδ_uc y (hsub8 hy) x hxK' hd).le
        rw [Real.dist_eq] at hdist
        linarith [(abs_le.mp hdist).2]
    have hinf : (vBar x).toReal - η / (3 * C_w) ≤
        collarBallInf (fun y ↦ (vBar y).toReal) x (8 * R₁) :=
      le_collarBallInf (by positivity) fun y hy ↦ by
        have hd : dist y x < δ :=
          (Metric.mem_closedBall.mp hy).trans_lt (by
            nlinarith [min_le_right (R_nbhd / 9) (δ / 17)])
        have hdist := (hδ_uc y (hsub8 hy) x hxK' hd).le
        rw [Real.dist_eq] at hdist
        linarith [(abs_le.mp hdist).1]
    have hosc : collarBallOsc (fun y ↦ (vBar y).toReal) x (8 * R₁) ≤
        2 * (η / (3 * C_w)) := by
      rw [collarBallOsc_def]; linarith
    calc C_w * collarBallOsc (fun y ↦ (vBar y).toReal) x (8 * R₁)
        ≤ C_w * (2 * (η / (3 * C_w))) := mul_le_mul_of_nonneg_left hosc hCw_pos.le
      _ = 2 / 3 * η := by field_simp [hCw_pos.ne']
      _ ≤ η := by linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    exact ⟨1, one_pos, fun _ hx ↦ hx.elim⟩

private lemma limsup_measure_ball_le_of_tendstoVaguelyOn {Ω : Set E} (hΩ_open : IsOpen Ω)
    {μSeq : ℕ → Measure E} {μ : Measure E}
    (hμSeq_fin : ∀ m, ∀ L : Set E, IsCompact L → L ⊆ Ω → μSeq m L < ⊤)
    (hμ_fin : ∀ L : Set E, IsCompact L → L ⊆ Ω → μ L < ⊤)
    (hvague : TendstoVaguelyOn Ω μSeq μ)
    {x₀ : E} {r : ℝ} (hr : 0 < r) (hball2 : Metric.ball x₀ (2 * r) ⊆ Ω) :
    Filter.limsup (fun m ↦ μSeq m (Metric.ball x₀ r)) atTop ≤
      (μ.restrict Ω) (Metric.ball x₀ (2 * r)) := by
  have hKc : IsCompact (Metric.closedBall x₀ r) := isCompact_closedBall x₀ r
  have hKV : Metric.closedBall x₀ r ⊆ Metric.ball x₀ (2 * r) :=
    Metric.closedBall_subset_ball (by linarith)
  obtain ⟨χ, hχ1, hχcomp, hχsub, hχrange⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hKc Metric.isOpen_ball hKV
  let φ : C_c(E, ℝ) := ⟨χ, hχcomp⟩
  have hφ_int : ∀ {η : Measure E}, (∀ L, IsCompact L → L ⊆ Ω → η L < ⊤) →
      Integrable φ (η.restrict Ω) := fun {η} hη ↦ by
    refine ⟨φ.continuous.aestronglyMeasurable, ?_⟩
    have hpt : ∀ x, ‖φ x‖ₑ ≤ (tsupport φ).indicator (1 : E → ℝ≥0∞) x :=
      fun x ↦ by
        by_cases hx : x ∈ tsupport φ
        · rw [Set.indicator_of_mem hx, Pi.one_apply, show φ x = χ x from rfl,
            Real.eNorm_eq_ofReal (hχrange x).1]
          exact ENNReal.ofReal_le_one.mpr (hχrange x).2
        · rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, eNorm_zero]
    exact ((lintegral_mono_set (Set.subset_univ Ω)).trans ((lintegral_mono hpt).trans_eq
      (by simp [lintegral_indicator (isClosed_tsupport _).measurableSet]))).trans_lt
      (hη _ φ.hasCompactSupport (hχsub.trans hball2))
  have hle_m : ∀ m, μSeq m (Metric.ball x₀ r) ≤
      ENNReal.ofReal (∫ x in Ω, φ x ∂(μSeq m)) := fun m ↦ by
    have hlint := (ofReal_integral_eq_lintegral_ofReal (hφ_int (hμSeq_fin m))
      (Eventually.of_forall fun x ↦ (hχrange x).1) (μ := (μSeq m).restrict Ω)).symm
    rw [← hlint]
    have hpt : (Metric.ball x₀ r).indicator (1 : E → ℝ≥0∞) ≤
        fun x ↦ Ω.indicator (fun y ↦ ENNReal.ofReal (φ y)) x := fun x ↦ by
      by_cases hx : x ∈ Metric.ball x₀ r
      · have hxΩ : x ∈ Ω := hball2 (hKV (Metric.ball_subset_closedBall hx))
        dsimp only
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxΩ, Pi.one_apply,
          show φ x = 1 from hχ1 (Metric.ball_subset_closedBall hx), ENNReal.ofReal_one]
      · dsimp only
        rw [Set.indicator_of_notMem hx]
        exact bot_le
    calc μSeq m (Metric.ball x₀ r)
        = ∫⁻ x, (Metric.ball x₀ r).indicator (1 : E → ℝ≥0∞) x ∂(μSeq m) := by
          simp [lintegral_indicator measurableSet_ball]
      _ ≤ ∫⁻ x, Ω.indicator (fun y ↦ ENNReal.ofReal (φ y)) x ∂(μSeq m) :=
          lintegral_mono hpt
      _ = ∫⁻ x in Ω, ENNReal.ofReal (φ x) ∂(μSeq m) := by
          rw [← lintegral_indicator hΩ_open.measurableSet]
  have hrhs_le : ENNReal.ofReal (∫ x in Ω, φ x ∂μ) ≤
      (μ.restrict Ω) (Metric.ball x₀ (2 * r)) := by
    have hlint := (ofReal_integral_eq_lintegral_ofReal (hφ_int hμ_fin)
      (Eventually.of_forall fun x ↦ (hχrange x).1) (μ := μ.restrict Ω)).symm
    rw [← hlint]
    have hpt : ∀ x, ENNReal.ofReal (φ x) ≤
        (Metric.ball x₀ (2 * r)).indicator (1 : E → ℝ≥0∞) x := fun x ↦ by
      by_cases hx : x ∈ Metric.ball x₀ (2 * r)
      · rw [Set.indicator_of_mem hx, Pi.one_apply]
        exact ENNReal.ofReal_le_one.mpr (hχrange x).2
      · rw [Set.indicator_of_notMem hx,
          show φ x = 0 from image_eq_zero_of_notMem_tsupport fun h ↦ hx (hχsub h),
          ENNReal.ofReal_zero]
    exact (lintegral_mono hpt).trans_eq
      (by simp [lintegral_indicator measurableSet_ball])
  have htend : Tendsto (fun m ↦ ENNReal.ofReal (∫ x in Ω, φ x ∂(μSeq m))) atTop
      (𝓝 (ENNReal.ofReal (∫ x in Ω, φ x ∂μ))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendstoVaguelyOn_iff ..).mp hvague φ (hχsub.trans hball2))
  calc Filter.limsup (fun m ↦ μSeq m (Metric.ball x₀ r)) atTop
      ≤ Filter.limsup (fun m ↦ ENNReal.ofReal (∫ x in Ω, φ x ∂(μSeq m))) atTop :=
        Filter.limsup_le_limsup (Eventually.of_forall hle_m)
    _ = ENNReal.ofReal (∫ x in Ω, φ x ∂μ) := htend.limsup_eq
    _ ≤ (μ.restrict Ω) (Metric.ball x₀ (2 * r)) := hrhs_le

private lemma sum_dyadic_ball_le_wolff_doubled {k : ℕ} (hk1 : 1 ≤ k)
    {lam R₀ : ℝ} (hlam : 8 ≤ lam) (hR₀ : 0 < R₀)
    {η : Measure E} (x₀ : E) (hη_fin : η (Metric.ball x₀ (2 * lam * R₀)) < ⊤) (J : ℕ) :
    let ρ : ℕ → ℝ := fun l ↦ R₀ / lam ^ l
    let b : ℕ → ℝ := fun l ↦
      ((η (Metric.ball x₀ (2 * ρ l))).toReal /
        (ρ l) ^ (((n + 1 : ℕ) : ℝ) - 2 * (k : ℝ))) ^ ((k : ℝ)⁻¹)
    let c_step : ℝ :=
      ((lam - 1) / lam) /
        (max ((2 * lam) ^ (((n + 1 : ℕ) : ℝ) - 2 * (k : ℝ)))
          (2 ^ (((n + 1 : ℕ) : ℝ) - 2 * (k : ℝ)))) ^ ((k : ℝ)⁻¹)
    ENNReal.ofReal (∑ l ∈ Finset.range J, b l) ≤
      ENNReal.ofReal c_step⁻¹ *
        TauCeti.truncatedWolffPotential η
          (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) ((n + 1 : ℕ) : ℝ)
          (2 * lam * R₀) x₀ := by
  intro ρ b c_step
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_nn : 0 ≤ (k : ℝ)⁻¹ := inv_nonneg.mpr hk_pos.le
  have hlam_pos : 0 < lam := by linarith
  have hlam_gt1 : 1 < lam := by linarith
  let expN : ℝ := ((n + 1 : ℕ) : ℝ) - 2 * (k : ℝ)
  have hmax_pos : 0 < max ((2 * lam) ^ expN) ((2 : ℝ) ^ expN) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos _) (le_max_right _ _)
  have hc_pos : 0 < c_step := by
    dsimp only [c_step, expN]
    exact div_pos (div_pos (by linarith) hlam_pos) (Real.rpow_pos_of_pos hmax_pos _)
  have hρ_pos : ∀ l : ℕ, 0 < ρ l := fun l ↦ div_pos hR₀ (pow_pos hlam_pos l)
  have hρ_le_R₀ : ∀ l : ℕ, ρ l ≤ R₀ := fun l ↦
    div_le_self hR₀.le (one_le_pow₀ hlam_gt1.le)
  have hη_ball_fin : ∀ l : ℕ, η (Metric.ball x₀ (2 * ρ l)) ≠ ⊤ := fun l ↦
    ((measure_mono (Metric.ball_subset_ball (by nlinarith [hρ_le_R₀ l]))).trans_lt hη_fin).ne
  have hexp1 :
      2 * (k : ℝ) / ((k : ℝ) + 1) * ((k : ℝ) + 1) - ((n + 1 : ℕ) : ℝ) = -expN := by
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ hk1_ne]; dsimp only [expN]; ring
  have hexp2 : 1 / (((k : ℝ) + 1) - 1) = (k : ℝ)⁻¹ := by simp
  have hb_nn : ∀ l : ℕ, 0 ≤ b l := fun l ↦
    Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (hρ_pos l).le _)) _
  let S : ℕ → Set ℝ := fun l ↦ Set.Ioc (2 * ρ l) (2 * lam * ρ l)
  have hS_disj : Set.PairwiseDisjoint (Finset.range J : Set ℕ) S := by
    have hlt_disj : ∀ ⦃u v : ℕ⦄, u < v → Disjoint (S u) (S v) := fun u v huv ↦ by
      rw [Set.disjoint_left]
      intro t htu htv
      have hv1 : 1 ≤ v := by omega
      have h2 : 2 * lam * ρ v ≤ 2 * ρ u := by
        dsimp only [ρ]
        have heq : 2 * lam * (R₀ / lam ^ v) = 2 * (R₀ / lam ^ (v - 1)) := by
          nth_rw 1 [← Nat.sub_add_cancel hv1, pow_add, pow_one]
          field_simp [hlam_pos.ne']
        rw [heq]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hR₀.le (pow_pos hlam_pos u)
            (pow_le_pow_right₀ hlam_gt1.le (by omega))) two_pos.le
      linarith [htu.1, htv.2]
    intro i _ j _ hij
    rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
    · exact hlt_disj hlt
    · exact (hij rfl).elim
    · exact (hlt_disj hgt).symm
  have hS_sub : ∀ l ∈ Finset.range J, S l ⊆ Set.Ioc 0 (2 * lam * R₀) :=
    fun l _ t ⟨ht_lo, ht_hi⟩ ↦
      ⟨(mul_pos two_pos (hρ_pos l)).trans ht_lo,
        ht_hi.trans (mul_le_mul_of_nonneg_left (hρ_le_R₀ l) (by positivity))⟩
  have hstep_l : ∀ l ∈ Finset.range J, ENNReal.ofReal (c_step * b l) ≤
      ∫⁻ t in S l,
        TauCeti.wolffIntegrand η (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1)
          ((n + 1 : ℕ) : ℝ) x₀ t := fun l _ ↦ by
    set ρl : ℝ := ρ l
    have hρl_pos : 0 < ρl := hρ_pos l
    have hlen : 2 * lam * ρl - 2 * ρl = 2 * (lam - 1) * ρl := by ring
    have hvol_S : volume (S l) = ENNReal.ofReal (2 * (lam - 1) * ρl) := by
      rw [Real.volume_Ioc, hlen]
    have hle_pt : ∀ t ∈ S l, ENNReal.ofReal (b l * c_step) ≤
        TauCeti.wolffIntegrand η
          (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) ((n + 1 : ℕ) : ℝ) x₀ t *
          ENNReal.ofReal (2 * (lam - 1) * ρl) := fun t ⟨ht_lo, ht_hi⟩ ↦ by
      have ht_pos : 0 < t := (mul_pos two_pos hρl_pos).trans ht_lo
      have ht_max : t ≤ 2 * lam * R₀ :=
        ht_hi.trans (mul_le_mul_of_nonneg_left (hρ_le_R₀ l) (by positivity))
      have hηt_fin : η (Metric.ball x₀ t) ≠ ⊤ :=
        ((measure_mono (Metric.ball_subset_ball ht_max)).trans_lt hη_fin).ne
      have hI_mono :
          (η (Metric.ball x₀ (2 * ρl))).toReal ≤ (η (Metric.ball x₀ t)).toReal :=
        ENNReal.toReal_mono hηt_fin (measure_mono (Metric.ball_subset_ball ht_lo.le))
      have hpow_le : t ^ expN ≤ max ((2 * lam) ^ expN) ((2 : ℝ) ^ expN) * ρl ^ expN := by
        by_cases hexp : 0 ≤ expN
        · calc t ^ expN ≤ (2 * lam * ρl) ^ expN := Real.rpow_le_rpow ht_pos.le ht_hi hexp
            _ = (2 * lam) ^ expN * ρl ^ expN := Real.mul_rpow (by positivity) hρl_pos.le
            _ ≤ max ((2 * lam) ^ expN) ((2 : ℝ) ^ expN) * ρl ^ expN :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hρl_pos.le _)
        · push Not at hexp
          calc t ^ expN ≤ (2 * ρl) ^ expN :=
                Real.rpow_le_rpow_of_nonpos (mul_pos two_pos hρl_pos) ht_lo.le hexp.le
            _ = (2 : ℝ) ^ expN * ρl ^ expN := Real.mul_rpow two_pos.le hρl_pos.le
            _ ≤ max ((2 * lam) ^ expN) ((2 : ℝ) ^ expN) * ρl ^ expN :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hρl_pos.le _)
      have hquot_le : (η (Metric.ball x₀ (2 * ρl))).toReal /
            (max ((2 * lam) ^ expN) ((2 : ℝ) ^ expN) * ρl ^ expN) ≤
          (η (Metric.ball x₀ t)).toReal / t ^ expN :=
        (div_le_div_of_nonneg_right hI_mono (by positivity)).trans
          (div_le_div_of_nonneg_left ENNReal.toReal_nonneg (Real.rpow_pos_of_pos ht_pos _) hpow_le)
      have hrpow_eq : ((η (Metric.ball x₀ (2 * ρl))).toReal /
            (max ((2 * lam) ^ expN) ((2 : ℝ) ^ expN) * ρl ^ expN)) ^ ((k : ℝ)⁻¹) =
          b l / (max ((2 * lam) ^ expN) ((2 : ℝ) ^ expN)) ^ ((k : ℝ)⁻¹) := by
        dsimp only [b, ρl, expN]
        rw [mul_comm (max _ _), ← div_div,
          Real.div_rpow (div_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hρl_pos.le _))
            hmax_pos.le]
      have hnum_le : b l / (max ((2 * lam) ^ expN) ((2 : ℝ) ^ expN)) ^ ((k : ℝ)⁻¹) ≤
          ((η (Metric.ball x₀ t)).toReal / t ^ expN) ^ ((k : ℝ)⁻¹) := by
        rw [← hrpow_eq]
        exact Real.rpow_le_rpow (div_nonneg ENNReal.toReal_nonneg (by positivity)) hquot_le hinv_nn
      have hreal_pt : b l * c_step ≤
          (((η (Metric.ball x₀ t)).toReal / t ^ expN) ^ ((k : ℝ)⁻¹) / t) *
            (2 * (lam - 1) * ρl) := by
        have h1 : b l * c_step =
            (b l / (max ((2 * lam) ^ expN) ((2 : ℝ) ^ expN)) ^ ((k : ℝ)⁻¹)) /
              (2 * lam * ρl) * (2 * (lam - 1) * ρl) := by
          dsimp only [c_step, expN]
          have hρl_ne : ρl ≠ 0 := hρl_pos.ne'
          have hlam_ne : lam ≠ 0 := hlam_pos.ne'
          field_simp [hρl_ne, hlam_ne]
        rw [h1]
        refine mul_le_mul_of_nonneg_right ?_ (by nlinarith [hρl_pos, hlam_gt1])
        exact (div_le_div_of_nonneg_right hnum_le (by positivity)).trans
          (div_le_div_of_nonneg_left (Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg
            (Real.rpow_nonneg ht_pos.le _)) _) ht_pos ht_hi)
      have hW_eval : TauCeti.wolffIntegrand η (2 * (k : ℝ) / ((k : ℝ) + 1))
            ((k : ℝ) + 1) ((n + 1 : ℕ) : ℝ) x₀ t =
          ENNReal.ofReal
            (((η (Metric.ball x₀ t)).toReal / t ^ expN) ^ ((k : ℝ)⁻¹) / t) := by
        rw [TauCeti.wolffIntegrand_def, ← ENNReal.ofReal_toReal hηt_fin, hexp1,
          Real.rpow_neg ht_pos.le, hexp2, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ← div_eq_mul_inv, ENNReal.ofReal_rpow_of_nonneg
            (div_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ht_pos.le _)) hinv_nn,
          ← ENNReal.ofReal_div_of_pos ht_pos]
        simp
      rw [hW_eval, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hreal_pt
    have hvol_pos_ne : ENNReal.ofReal (2 * (lam - 1) * ρl) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by nlinarith [hρl_pos, hlam_gt1])).ne'
    have hconst : ENNReal.ofReal (c_step * b l) =
        ∫⁻ _ in S l, ENNReal.ofReal (b l * c_step) / ENNReal.ofReal (2 * (lam - 1) * ρl) := by
      rw [setLIntegral_const, hvol_S, ENNReal.div_mul_cancel hvol_pos_ne ENNReal.ofReal_ne_top,
        mul_comm (b l)]
    rw [hconst]
    refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ENNReal.div_le_of_le_mul (hle_pt t ht)
  have hsum : ENNReal.ofReal (c_step * ∑ l ∈ Finset.range J, b l) ≤
      TauCeti.truncatedWolffPotential η (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1)
        ((n + 1 : ℕ) : ℝ) (2 * lam * R₀) x₀ := by
    rw [TauCeti.truncatedWolffPotential_def]
    calc ENNReal.ofReal (c_step * ∑ l ∈ Finset.range J, b l)
        = ENNReal.ofReal (∑ l ∈ Finset.range J, c_step * b l) := by rw [Finset.mul_sum]
      _ = ∑ l ∈ Finset.range J, ENNReal.ofReal (c_step * b l) :=
          ENNReal.ofReal_sum_of_nonneg fun l _ ↦ mul_nonneg hc_pos.le (hb_nn l)
      _ ≤ ∑ l ∈ Finset.range J, ∫⁻ t in S l,
            TauCeti.wolffIntegrand η
              (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) ((n + 1 : ℕ) : ℝ) x₀ t :=
          Finset.sum_le_sum hstep_l
      _ = ∫⁻ t in ⋃ l ∈ Finset.range J, S l,
            TauCeti.wolffIntegrand η
              (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) ((n + 1 : ℕ) : ℝ) x₀ t :=
          (lintegral_biUnion_finset hS_disj (fun _ _ ↦ measurableSet_Ioc) _).symm
      _ ≤ ∫⁻ t in Set.Ioc 0 (2 * lam * R₀),
            TauCeti.wolffIntegrand η
              (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) ((n + 1 : ℕ) : ℝ) x₀ t :=
          lintegral_mono_set (Set.iUnion₂_subset hS_sub)
  have hbd := mul_le_mul_of_nonneg_left hsum (zero_le (a := ENNReal.ofReal c_step⁻¹))
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le), ← mul_assoc,
    inv_mul_cancel₀ hc_pos.ne', one_mul] at hbd
  exact hbd

private lemma equicontinuous_ball_measures {k : ℕ}
    {Ω : Set E} (hΩ_open : IsOpen Ω)
    {νBar : Measure E} (hνBar : νBar Ω < ⊤)
    {ν_m : Measure E} (hdom_m : ν_m.restrict Ω ≤ νBar.restrict Ω)
    {μSeq : ℕ → Measure E}
    (hμSeq_fin : ∀ j, ∀ L : Set E, IsCompact L → L ⊆ Ω → μSeq j L < ⊤)
    (hνm_fin : ∀ L : Set E, IsCompact L → L ⊆ Ω → ν_m L < ⊤)
    (hμSeq_vague : TendstoVaguelyOn Ω μSeq ν_m)
    {a : E} {lam R₀ expN C_iter ε : ℝ} (hlam : 1 < lam) (hR₀_pos : 0 < R₀)
    (hCiter_pos : 0 < C_iter) (hε : 0 < ε)
    {ρ : ℕ → ℝ} (hρ_pos : ∀ l, 0 < ρ l) (hρ_le : ∀ l, ρ l ≤ R₀)
    (hball2_sub_Ω : Metric.ball a (2 * lam * R₀) ⊆ Ω)
    (J : ℕ) :
    let b_bar : ℕ → ℝ := fun l ↦
      (((νBar.restrict Ω) (Metric.ball a (2 * ρ l))).toReal / (ρ l) ^ expN) ^ ((k : ℝ)⁻¹)
    ∀ᶠ j in atTop, ∀ l ∈ Finset.range J,
      ((μSeq j (Metric.ball a (ρ l))).toReal / (ρ l) ^ expN) ^ ((k : ℝ)⁻¹) ≤
        b_bar l + ε / (5 * C_iter * ((J : ℝ) + 1)) := by
  intro b_bar
  have hev_ball : ∀ l ∈ Finset.range J, ∀ᶠ j in atTop,
      ((μSeq j (Metric.ball a (ρ l))).toReal / (ρ l) ^ expN) ^ ((k : ℝ)⁻¹) ≤
        b_bar l + ε / (5 * C_iter * ((J : ℝ) + 1)) := fun l _ ↦ by
    have h2ρ_le : 2 * ρ l ≤ 2 * lam * R₀ := by
      have h1 : ρ l ≤ R₀ := hρ_le l
      have h2 : ρ l ≤ lam * R₀ := h1.trans (le_mul_of_one_le_left hR₀_pos.le hlam.le)
      linarith
    have hball2ρ_sub : Metric.ball a (2 * ρ l) ⊆ Ω :=
      (Metric.ball_subset_ball h2ρ_le).trans hball2_sub_Ω
    have hlim_l : Filter.limsup (fun j ↦ μSeq j (Metric.ball a (ρ l))) atTop ≤
        (νBar.restrict Ω) (Metric.ball a (2 * ρ l)) :=
      (limsup_measure_ball_le_of_tendstoVaguelyOn hΩ_open hμSeq_fin hνm_fin
        hμSeq_vague (hρ_pos l) hball2ρ_sub).trans (hdom_m (Metric.ball a (2 * ρ l)))
    set νl : ℝ≥0∞ := (νBar.restrict Ω) (Metric.ball a (2 * ρ l))
    have hνl_lt : νl < ⊤ := by
      have h1 : νl ≤ νBar Ω := by
        dsimp only [νl]
        rw [Measure.restrict_apply measurableSet_ball]
        exact measure_mono Set.inter_subset_right
      exact h1.trans_lt hνBar
    let φ_l : ℝ → ℝ := fun t ↦ (t / (ρ l) ^ expN) ^ ((k : ℝ)⁻¹)
    have hφ_cont : Continuous φ_l :=
      (continuous_id.div_const _).rpow_const fun _ ↦ Or.inr (by positivity)
    have hφ_val : φ_l νl.toReal = b_bar l := rfl
    have hδ_pos_ex : ∀ᶠ t in 𝓝 νl.toReal, φ_l t < φ_l νl.toReal +
        ε / (5 * C_iter * ((J : ℝ) + 1)) :=
      hφ_cont.continuousAt.eventually (eventually_lt_nhds (lt_add_of_pos_right _ (by positivity)))
    obtain ⟨δ_l, hδ_l_pos, hδ_l⟩ := Metric.mem_nhds_iff.mp hδ_pos_ex
    have hνl_add_pos : 0 < νl.toReal + δ_l :=
      add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hδ_l_pos
    have hlimsup_lt : Filter.limsup (fun j ↦ μSeq j (Metric.ball a (ρ l))) atTop <
        ENNReal.ofReal (νl.toReal + δ_l) := by
      refine hlim_l.trans_lt ?_
      conv_lhs => rw [← ENNReal.ofReal_toReal hνl_lt.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hνl_add_pos).mpr (by linarith)
    refine (Filter.eventually_lt_of_limsup_lt hlimsup_lt).mono fun j hj_lt ↦ ?_
    have htoReal_lt : (μSeq j (Metric.ball a (ρ l))).toReal < νl.toReal + δ_l := by
      have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hj_lt
      rwa [ENNReal.toReal_ofReal hνl_add_pos.le] at h1
    by_cases hcmp : (μSeq j (Metric.ball a (ρ l))).toReal ≤ νl.toReal
    · have hρ_exp_pos : 0 < (ρ l) ^ expN := Real.rpow_pos_of_pos (hρ_pos l) expN
      have hinv_nn : 0 ≤ (k : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg k)
      have hmono_φ : φ_l (μSeq j (Metric.ball a (ρ l))).toReal ≤ φ_l νl.toReal :=
        Real.rpow_le_rpow (div_nonneg ENNReal.toReal_nonneg hρ_exp_pos.le)
          (div_le_div_of_nonneg_right hcmp hρ_exp_pos.le) hinv_nn
      rw [hφ_val] at hmono_φ
      have h0 : 0 ≤ ε / (5 * C_iter * ((J : ℝ) + 1)) := by positivity
      linarith
    · push Not at hcmp
      have hdist : dist (μSeq j (Metric.ball a (ρ l))).toReal νl.toReal < δ_l := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hcmp)]
        linarith
      exact (hφ_val ▸ hδ_l hdist).le
  exact (Filter.eventually_all_finset (Finset.range J)).mpr hev_ball

private lemma equicontinuous_dir_step {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set E} (hΩ : IsUniformlyKMinusOneConvexDomain k Ω)
    {μOp : (E → EReal) → Measure E} (hTW : IsTrudingerWangMeasureOp k Ω μOp)
    {νBar : Measure E} (hνBar : νBar Ω < ⊤)
    {ν_m : Measure E} (hdom_m : ν_m.restrict Ω ≤ νBar.restrict Ω)
    {u_m : E → EReal} (hsol_m : IsKHessianDirichletSol k Ω μOp ν_m u_m)
    {lam C₀ C_dev : ℝ} (hlam : 8 ≤ lam) (hC₀ : 0 < C₀) (hCdev : 0 < C_dev)
    (hosc :
      ∀ (x₀ : E) {R δ_h : ℝ}, 0 < R → 0 ≤ δ_h →
        ∀ {h : E → ℝ}, ContDiff ℝ 3 h →
          (∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian h x)) →
          (∀ x ∈ Metric.ball x₀ R,
            ¬ IsStrictKAdmKW k (euclidHessian h x - δ_h • 1)) →
          (∀ x ∈ Metric.closedBall x₀ R, h x ≤ 0) →
          ∀ y₁ ∈ Metric.closedBall x₀ (R / lam),
            ∀ y₂ ∈ Metric.closedBall x₀ (R / lam),
              (-h y₁) - (-h y₂) ≤
                (1 / 2) * (⨍ x in Metric.ball x₀ R, (-h x)) + C₀ * R ^ 2 * δ_h)
    (hdev :
      ∀ (x₀ : E) {R : ℝ}, 0 < R →
        ∀ {W htilde : E → ℝ},
          ContDiff ℝ 3 W → ContDiff ℝ 3 htilde →
          (∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian W x)) →
          (∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian htilde x)) →
          (∀ x ∈ Metric.sphere x₀ R, htilde x ≤ W x) →
          (⨍ x in Metric.ball x₀ R, max (htilde x - W x) 0) ≤
            C_dev * ((∫ x in Metric.ball x₀ R, kHessianOp k W x) /
              R ^ (((n + 1 : ℕ) : ℝ) - 2 * (k : ℝ))) ^ ((k : ℝ)⁻¹))
    {K' : Set E} {M_K η_w R₀ ε c_step : ℝ}
    (hMK_nn : 0 ≤ M_K)
    (hMK_bd : ∀ x ∈ K', (0 : EReal) ≤ u_m x ∧ u_m x ≤ (M_K : EReal))
    (hη_w_pos : 0 < η_w) (hR₀_pos : 0 < R₀) (hε : 0 < ε) (hc_pos : 0 < c_step)
    (hc_eq : c_step =
      ((lam - 1) / lam) / (max ((2 * lam) ^ (((n + 1 : ℕ) : ℝ) - 2 * (k : ℝ)))
        ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) - 2 * (k : ℝ)))) ^ ((k : ℝ)⁻¹))
    (hη_w_eq : η_w =
      ε / (5 * (2 * (lam ^ (n + 1) + (lam ^ (n + 1)) ^ 2) * C_dev * c_step⁻¹ + 1)))
    {i : ℕ} (hi_le : 2 * lam ^ (n + 1) * (1 / 2 : ℝ) ^ i * (M_K + 1) ≤ ε / 5)
    {a b : E} (hK_a_sub : Metric.closedBall a (3 * lam * R₀) ⊆ K')
    (hK'_sub_Ω : K' ⊆ Ω)
    (hwolff_bd : TauCeti.truncatedWolffPotential (νBar.restrict Ω)
      (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) ((n + 1 : ℕ) : ℝ)
      (2 * lam * R₀) a ≤ ENNReal.ofReal η_w)
    (_hb_ball : b ∈ Metric.closedBall a (3 * lam * R₀))
    (hab : dist a b < R₀ / lam ^ i) :
    (u_m a).toReal - (u_m b).toReal ≤ ε := by
  let C_lam : ℝ := lam ^ (n + 1)
  have hlam_gt1 : 1 < lam := by linarith
  have hlam_pos : 0 < lam := by linarith
  have hClam_nn : 0 ≤ C_lam := pow_nonneg hlam_pos.le _
  let C_iter : ℝ := 2 * (C_lam + C_lam ^ 2) * C_dev
  have hCiter_pos : 0 < C_iter := by
    have h1 : 0 < C_lam := pow_pos hlam_pos _
    positivity
  let expN : ℝ := ((n + 1 : ℕ) : ℝ) - 2 * (k : ℝ)
  let ρ : ℕ → ℝ := fun l ↦ R₀ / lam ^ l
  have hρ_pos : ∀ l : ℕ, 0 < ρ l := fun l ↦ div_pos hR₀_pos (pow_pos hlam_pos l)
  have hρ_le_R₀ : ∀ l : ℕ, ρ l ≤ R₀ := fun l ↦
    div_le_self hR₀_pos.le (one_le_pow₀ hlam_gt1.le)
  have hsol_m' := (isKHessianDirichletSol_iff k Ω μOp ν_m u_m).mp hsol_m
  let U : E → EReal := -u_m
  have hU_phi : U ∈ PhiKSubharmonic k Ω := hsol_m'.2.1
  have hU_sub : IsKSubharmonicOn k Ω U := ((mem_phiKSubharmonic_iff U).mp hU_phi).1
  have hU_nonpos : ∀ x ∈ Ω, U x ≤ 0 := fun x hx ↦ by
    simpa only [U, Pi.neg_apply, neg_zero] using EReal.neg_le_neg_iff.mpr (hsol_m'.1 x hx)
  have hU_bdry : ContinuousNearBoundaryZero Ω (-U) := by
    simpa only [U, neg_neg] using hsol_m'.2.2.1
  obtain ⟨W₀, Ψ, _, hW₀_sub, hΨ_c2, hΨ_neg, hΨ_zero, hΨ_adm⟩ :=
    exists_strict_kSubharmonic_defining hk1 hkN hΩ
  obtain ⟨_, ψSeq, δSeq, _, hδ_pos, hδ_lim, hψ_c2, hψ_nonpos, _, hψ_adm, hψ_pt,
      hψ_moll, _⟩ :=
    exists_c2_approx_of_continuousNearBoundaryZero hk1 hkN hΩ hW₀_sub hΨ_c2 hΨ_neg hΨ_zero
      hΨ_adm hU_sub hU_nonpos hU_bdry
  have hψ_phi : ∀ j, (fun x ↦ (ψSeq j x : EReal)) ∈ PhiKSubharmonic k Ω := fun j ↦
    (mem_phiKSubharmonic_iff _).mpr
      ⟨isKSubharmonicOn_of_contDiffOn_isKAdmissible hk1 hkN hΩ.isOpen (hψ_c2 j).contDiffOn
          (hψ_adm j),
        let ⟨x, hx⟩ := hΩ.nonempty; ⟨x, hx, EReal.coe_ne_bot _⟩⟩
  let μSeq : ℕ → Measure E := fun j ↦
    volume.withDensity fun x ↦ ENNReal.ofReal (kHessianOp k (ψSeq j) x)
  have hμSeq_eq : ∀ j,
      (μOp (fun x ↦ (ψSeq j x : EReal))).restrict Ω = (μSeq j).restrict Ω := fun j ↦
    hTW.classical_consistent (hψ_phi j) (hψ_c2 j).contDiffOn (fun _ _ ↦ rfl)
  have hμSeq_vague : TendstoVaguelyOn Ω μSeq ν_m :=
    (tendstoVaguelyOn_congr_restrict hμSeq_eq hsol_m'.2.2.2).mp
      (hTW.tendstoVaguelyOn hψ_phi hU_phi
        (fun L _ hLΩ ↦ ⟨0, fun j x hx ↦
          EReal.coe_le_coe_iff.mpr (hψ_nonpos j x (hLΩ hx))⟩)
        ((ae_restrict_iff' hΩ.isOpen.measurableSet).mpr (Eventually.of_forall hψ_pt)))
  have hνm_fin : ∀ L : Set E, IsCompact L → L ⊆ Ω → ν_m L < ⊤ := fun L hL hLΩ ↦ by
    have h1 : ν_m L = ν_m.restrict Ω L := by
      rw [Measure.restrict_apply hL.measurableSet, Set.inter_eq_left.mpr hLΩ]
    rw [h1]
    have h2 : (νBar.restrict Ω) L ≤ νBar Ω := by
      rw [Measure.restrict_apply hL.measurableSet]
      exact measure_mono Set.inter_subset_right
    exact (hdom_m L).trans_lt (h2.trans_lt hνBar)
  have hμSeq_fin : ∀ j, ∀ L : Set E, IsCompact L → L ⊆ Ω → μSeq j L < ⊤ :=
    fun j L hL hLΩ ↦ by
      have h1 : μSeq j L = (μSeq j).restrict Ω L := by
        rw [Measure.restrict_apply hL.measurableSet, Set.inter_eq_left.mpr hLΩ]
      rw [h1, ← hμSeq_eq j, Measure.restrict_apply hL.measurableSet, Set.inter_eq_left.mpr hLΩ]
      exact hTW.measure_compact_lt_top (hψ_phi j) hL hLΩ
  let g_loc : E → ℝ := fun x ↦ -(u_m x).toReal
  have hg_bd : ∀ x ∈ K',
      (U x = (g_loc x : EReal)) ∧ -M_K ≤ g_loc x ∧ g_loc x ≤ 0 ∧ |g_loc x| ≤ M_K :=
    fun x hx ↦ by
      have hux := hMK_bd x hx
      have hbot : u_m x ≠ ⊥ := (EReal.bot_lt_zero.trans_le hux.1).ne'
      have htop : u_m x ≠ ⊤ := (hux.2.trans_lt (EReal.coe_lt_top M_K)).ne
      have h0 : 0 ≤ (u_m x).toReal := EReal.toReal_nonneg hux.1
      have hM : (u_m x).toReal ≤ M_K := by
        simpa using toReal_le_toReal_of_nonneg hux.1 hux.2 (EReal.coe_lt_top M_K)
      have hcoe : ((u_m x).toReal : EReal) = u_m x := EReal.coe_toReal htop hbot
      refine ⟨?_, by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      dsimp only [U, g_loc]
      rw [Pi.neg_apply, EReal.coe_neg, hcoe]
  have hball3_sub_Ω : Metric.ball a (3 * lam * R₀) ⊆ Ω := fun x hx ↦
    hK'_sub_Ω (hK_a_sub (Metric.ball_subset_closedBall hx))
  have hball2_sub_3 : Metric.ball a (2 * lam * R₀) ⊆ Metric.ball a (3 * lam * R₀) :=
    Metric.ball_subset_ball (by
      have h1 : 0 ≤ lam * R₀ := mul_nonneg hlam_pos.le hR₀_pos.le
      linarith)
  have hball2_sub_Ω : Metric.ball a (2 * lam * R₀) ⊆ Ω := hball2_sub_3.trans hball3_sub_Ω
  have hball3_eq : ∀ x ∈ Metric.ball a (3 * lam * R₀), U x = (g_loc x : EReal) :=
    fun x hx ↦ (hg_bd x (hK_a_sub (Metric.ball_subset_closedBall hx))).1
  have hg_usc : UpperSemicontinuousOn g_loc (Metric.ball a (3 * lam * R₀)) :=
    upperSemicontinuousOn_of_eq_coe_ce hΩ.isOpen hU_sub hball3_sub_Ω hball3_eq
  let f_loc : E → ℝ := (Metric.ball a (3 * lam * R₀)).indicator g_loc
  have hf_meas : Measurable f_loc :=
    measurable_indicator_of_upperSemicontinuousOn Metric.isOpen_ball hg_usc
  have hf_int : Integrable f_loc volume := by
    have h_on : IntegrableOn f_loc (Metric.ball a (3 * lam * R₀)) volume := by
      refine IntegrableOn.of_bound measure_ball_lt_top hf_meas.aestronglyMeasurable.restrict
        M_K (ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦ ?_)
      dsimp only [f_loc]
      rw [Real.norm_eq_abs, Set.indicator_of_mem hx]
      exact (hg_bd x (hK_a_sub (Metric.ball_subset_closedBall hx))).2.2.2
    have hind : (Metric.ball a (3 * lam * R₀)).indicator f_loc = f_loc :=
      funext fun x ↦ by
        by_cases hx : x ∈ Metric.ball a (3 * lam * R₀) <;> simp [f_loc, hx]
    simpa only [hind] using (integrable_indicator_iff measurableSet_ball).mpr h_on
  have hf_locInt : LocallyIntegrable f_loc volume := hf_int.locallyIntegrable
  have ha_ball3 : a ∈ Metric.ball a (3 * lam * R₀) := Metric.mem_ball_self (by positivity)
  have husc_a : ∀ᶠ z in 𝓝[Metric.ball a (3 * lam * R₀)] a, g_loc z < g_loc a + ε / 5 :=
    hg_usc a ha_ball3 _ (by linarith)
  rw [Metric.isOpen_ball.nhdsWithin_eq ha_ball3] at husc_a
  obtain ⟨r_usc, hr_usc_pos, hr_usc⟩ := Metric.mem_nhds_iff.mp husc_a
  let r_loc : ℝ := min r_usc (lam * R₀ / 2)
  have hr_loc_pos : 0 < r_loc := lt_min hr_usc_pos (by positivity)
  have hr_loc_sub : Metric.ball a r_loc ⊆ Metric.ball a (3 * lam * R₀) :=
    Metric.ball_subset_ball (by linarith [min_le_right r_usc (lam * R₀ / 2), hlam, hR₀_pos])
  have hpow_tend : Tendsto (fun K_s : ℕ ↦ R₀ / lam ^ (i + K_s)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ R₀ * (lam⁻¹) ^ m) atTop (𝓝 (R₀ * 0)) :=
      tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hlam_pos.le)
          (inv_lt_one_of_one_lt₀ hlam_gt1))
    rw [mul_zero] at h1
    exact (h1.comp (tendsto_add_atTop_nat i)).congr fun K_s ↦ by
      dsimp only [Function.comp_def]
      rw [add_comm K_s i, inv_pow, div_eq_mul_inv]
  obtain ⟨K_step, hK_step⟩ :=
    (hpow_tend.eventually (eventually_lt_nhds (half_pos hr_loc_pos))).exists
  let J : ℕ := i + K_step
  have hρJ_lt : ρ J < r_loc / 2 := hK_step
  let b_bar : ℕ → ℝ := fun l ↦
    (((νBar.restrict Ω) (Metric.ball a (2 * ρ l))).toReal / (ρ l) ^ expN) ^ ((k : ℝ)⁻¹)
  have hev_all_balls := equicontinuous_ball_measures (k := k) (expN := expN) hΩ.isOpen hνBar
    hdom_m hμSeq_fin hνm_fin hμSeq_vague hlam_gt1 hR₀_pos hCiter_pos hε hρ_pos hρ_le_R₀
    hball2_sub_Ω J
  let K_moll : Set E := Metric.closedBall a (2 * lam * R₀)
  have hKmoll_sub : K_moll ⊆ Ω := fun x hx ↦
    hball3_sub_Ω (Metric.closedBall_subset_ball (by
      have h1 : 0 < lam * R₀ := mul_pos hlam_pos hR₀_pos
      linarith) hx)
  have hev_moll := hψ_moll K_moll (isCompact_closedBall a (2 * lam * R₀)) hKmoll_sub
  have hev_δR : ∀ᶠ j in atTop, δSeq j < min R₀ (r_loc / 2) :=
    hδ_lim.eventually (eventually_lt_nhds (lt_min hR₀_pos (half_pos hr_loc_pos)))
  obtain ⟨J₀, hJ₀⟩ := exists_nat_gt M_K
  have hev_jM : ∀ᶠ j : ℕ in atTop, M_K < (j : ℝ) + 1 :=
    Filter.eventually_atTop.mpr ⟨J₀, fun j hj ↦
      hJ₀.trans_le (by exact_mod_cast Nat.le_succ_of_le hj)⟩
  let hSeq : ℕ → E → ℝ := fun j x ↦
    pvMoll (n := n) (δSeq j) f_loc x - 1 / ((j : ℝ) + 1)
  have hh_cd : ∀ j, ContDiff ℝ 3 (hSeq j) := fun j ↦
    ((contDiff_pvMoll (hδ_pos j) hf_locInt).of_le (by norm_cast)).sub contDiff_const
  have hev_b_moll : Tendsto (fun j ↦ hSeq j b) atTop (𝓝 (g_loc b)) := by
    have hb_ball3 : b ∈ Metric.ball a (3 * lam * R₀) :=
      Metric.ball_subset_ball (by
        have h1 : ρ i ≤ R₀ := hρ_le_R₀ i
        have h2 : R₀ ≤ lam * R₀ := le_mul_of_one_le_left hR₀_pos.le hlam_gt1.le
        linarith) (mem_ball.mpr (dist_comm a b ▸ hab))
    obtain ⟨r_b, hr_b_pos, hr_b_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball b hb_ball3
    have hr_b_Ω : Metric.ball b r_b ⊆ Ω := hr_b_sub.trans hball3_sub_Ω
    have hU_eq_b : ∀ x ∈ Metric.ball b r_b, U x = (g_loc x : EReal) :=
      fun x hx ↦ hball3_eq x (hr_b_sub hx)
    have hg_bdd_b : ∀ x ∈ Metric.ball b r_b, |g_loc x| ≤ M_K := fun x hx ↦
      (hg_bd x (hK_a_sub (Metric.ball_subset_closedBall (hr_b_sub hx)))).2.2.2
    have htend_pv := (tendsto_mollify_of_isKSubharmonicOn hk1 hkN hΩ.isOpen hU_sub
      hr_b_pos hr_b_Ω hU_eq_b hg_bdd_b).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hδ_lim
        (Eventually.of_forall fun j ↦ hδ_pos j))
    have hev_congr : ∀ᶠ j in atTop, pvMoll (n := n) (δSeq j) f_loc b =
        pvMoll (n := n) (δSeq j) g_loc b := by
      filter_upwards [hδ_lim.eventually (eventually_lt_nhds hr_b_pos)] with j hj_rb
      refine mollify_congr_closedBall (hδ_pos j) fun y hy ↦ ?_
      have hy_b : y ∈ Metric.ball b r_b :=
        Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hy).trans_lt hj_rb)
      dsimp only [f_loc]
      exact Set.indicator_of_mem (hr_b_sub hy_b) _
    have htend_f : Tendsto (fun j ↦ pvMoll (n := n) (δSeq j) f_loc b) atTop (𝓝 (g_loc b)) :=
      htend_pv.congr' (hev_congr.mono fun _ h ↦ h.symm)
    have hsh : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [sub_zero] using htend_f.sub hsh
  have hev_b_err : ∀ᶠ j in atTop, -hSeq j b ≤ (u_m b).toReal + ε / 5 := by
    have hε5 : 0 < ε / 5 := by linarith only [hε]
    filter_upwards [hev_b_moll.eventually (Metric.ball_mem_nhds (g_loc b) hε5)] with j hj
    have hj' : dist (hSeq j b) (g_loc b) < ε / 5 := hj
    rw [Real.dist_eq, abs_lt] at hj'
    dsimp only [g_loc] at hj'
    linarith [hj'.1]
  have hev_eq_on : ∀ᶠ j in atTop, ∀ x ∈ K_moll, ψSeq j x = hSeq j x := by
    filter_upwards [hev_moll, hev_δR, hev_jM] with j hmoll hδj hjM x hx
    rw [hmoll x hx]
    dsimp only [hSeq]
    congr 1
    refine mollify_congr_closedBall (hδ_pos j) fun y hy ↦ ?_
    have hy_ball3 : y ∈ Metric.ball a (3 * lam * R₀) := by
      have hx' : dist x a ≤ 2 * lam * R₀ := Metric.mem_closedBall.mp hx
      have hy' : dist y x ≤ δSeq j := Metric.mem_closedBall.mp hy
      have hδR₀ : δSeq j < R₀ := hδj.trans_le (min_le_left _ _)
      have hR_le : R₀ ≤ lam * R₀ := le_mul_of_one_le_left hR₀_pos.le hlam_gt1.le
      exact Metric.mem_ball.mpr ((dist_triangle y x a).trans_lt (by linarith))
    have hy_K' : y ∈ K' := hK_a_sub (Metric.ball_subset_closedBall hy_ball3)
    dsimp only [f_loc]
    rw [Set.indicator_of_mem (hball3_sub_Ω hy_ball3), Set.indicator_of_mem hy_ball3]
    have hU_ge : (-(((j : ℝ) : EReal) + 1)) ≤ U y := by
      rw [← EReal.coe_one, ← EReal.coe_add, ← EReal.coe_neg, (hg_bd y hy_K').1,
        EReal.coe_le_coe_iff]
      linarith [(hg_bd y hy_K').2.1]
    rw [max_eq_left hU_ge, (hg_bd y hy_K').1, EReal.toReal_coe]
  obtain ⟨j, hj_all_balls, hj_b_err, hj_eq_on, hj_δR⟩ :=
    (hev_all_balls.and (hev_b_err.and (hev_eq_on.and hev_δR))).exists
  have hδ_lt_R₀ : δSeq j < R₀ := hj_δR.trans_le (min_le_left _ _)
  have hδ_lt_half : δSeq j < r_loc / 2 := hj_δR.trans_le (min_le_right _ _)
  have hh_adm : ∀ x ∈ Metric.ball a (2 * lam * R₀),
      IsKAdmissibleMatrix k (euclidHessian (hSeq j) x) := fun x hx ↦ by
    have hev_x : hSeq j =ᶠ[𝓝 x] ψSeq j :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx) fun y hy ↦
        (hj_eq_on y (Metric.ball_subset_closedBall hy)).symm
    rw [euclidHessian_congr_eventuallyEq hev_x]
    exact hψ_adm j x (hKmoll_sub (Metric.ball_subset_closedBall hx))
  have hint_rm : Integrable (radMollifier (n := n) (δSeq j)) volume :=
    (contDiff_radMollifier (δSeq j)).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_radMollifier (hδ_pos j))
  have hint_f : ∀ z : E,
      Integrable (fun y : E ↦ radMollifier (n := n) (δSeq j) y * f_loc (z - y)) volume :=
    fun z ↦ by
      refine (hint_rm.mul_const M_K).mono' ?_ (Eventually.of_forall fun y ↦ ?_)
      · exact hint_rm.aestronglyMeasurable.mul
          (hf_locInt.aestronglyMeasurable.comp_quasiMeasurePreserving
            (Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving)
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (radMollifier_nonneg (hδ_pos j) y)]
        refine mul_le_mul_of_nonneg_left ?_ (radMollifier_nonneg (hδ_pos j) y)
        by_cases hy : z - y ∈ Metric.ball a (3 * lam * R₀)
        · dsimp only [f_loc]; rw [Set.indicator_of_mem hy]
          exact (hg_bd _ (hK_a_sub (Metric.ball_subset_closedBall hy))).2.2.2
        · dsimp only [f_loc]; rw [Set.indicator_of_notMem hy, abs_zero]; exact hMK_nn
  have hh_nonpos : ∀ z : E, hSeq j z ≤ 0 := fun z ↦ by
    have h1 : pvMoll (n := n) (δSeq j) f_loc z ≤ 0 := by
      rw [mollify_apply]
      refine integral_nonpos_of_ae (Eventually.of_forall fun y ↦ ?_)
      refine mul_nonpos_of_nonneg_of_nonpos (radMollifier_nonneg (hδ_pos j) y) ?_
      by_cases hy : z - y ∈ Metric.ball a (3 * lam * R₀)
      · dsimp only [f_loc]; rw [Set.indicator_of_mem hy]
        exact (hg_bd _ (hK_a_sub (Metric.ball_subset_closedBall hy))).2.2.1
      · dsimp only [f_loc]; rw [Set.indicator_of_notMem hy]
    have hj_pos : (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) := by positivity
    dsimp only [hSeq]
    linarith
  have hh_a_J :
      (u_m a).toReal - ε / 5 ≤ collarBallInf (fun y ↦ -hSeq j y) a (ρ J) := by
    refine le_collarBallInf (hρ_pos J).le fun z hz ↦ ?_
    have hpv_le : pvMoll (n := n) (δSeq j) f_loc z ≤ g_loc a + ε / 5 := by
      rw [mollify_apply]
      calc ∫ y : E, radMollifier (n := n) (δSeq j) y * f_loc (z - y)
          ≤ ∫ y : E, radMollifier (n := n) (δSeq j) y * (g_loc a + ε / 5) := by
            refine integral_mono (hint_f z) (hint_rm.mul_const _) fun y ↦ ?_
            by_cases hy : ‖y‖ ≤ δSeq j
            · have hzy_dist : dist (z - y) a < r_loc := by
                have hz' : dist z a ≤ ρ J := Metric.mem_closedBall.mp hz
                have hzy_z : dist (z - y) z = ‖y‖ := by
                  rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
                exact (dist_triangle (z - y) z a).trans_lt (by linarith)
              have hzy_usc : z - y ∈ Metric.ball a r_usc :=
                Metric.ball_subset_ball (min_le_left _ _) (Metric.mem_ball.mpr hzy_dist)
              have hzy_ball3 : z - y ∈ Metric.ball a (3 * lam * R₀) :=
                hr_loc_sub (Metric.mem_ball.mpr hzy_dist)
              have hf_lt : f_loc (z - y) < g_loc a + ε / 5 := by
                dsimp only [f_loc]; rw [Set.indicator_of_mem hzy_ball3]
                exact hr_usc hzy_usc
              exact mul_le_mul_of_nonneg_left hf_lt.le (radMollifier_nonneg (hδ_pos j) y)
            · have h0 := radMollifier_eq_zero_of_le_norm (hδ_pos j) (le_of_not_ge hy)
              rw [h0, zero_mul, zero_mul]
        _ = g_loc a + ε / 5 := by
            rw [integral_mul_const, integral_radMollifier (hδ_pos j), one_mul]
    have hj_pos : (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) := by positivity
    dsimp only [hSeq, g_loc] at *
    linarith
  let m_j : ℕ → ℝ := fun l ↦ collarBallInf (fun y ↦ -hSeq j y) a (ρ l)
  let E_j : ℕ → ℝ := fun l ↦
    ⨍ x in Metric.ball a (ρ l), (-hSeq j x - collarBallInf (fun y ↦ -hSeq j y) a (ρ l))
  let a_j : ℕ → ℝ := fun l ↦
    ((∫ x in Metric.ball a (ρ l), kHessianOp k (hSeq j) x) /
      (ρ l) ^ expN) ^ ((k : ℝ)⁻¹)
  have hEj_nn : ∀ l, 0 ≤ E_j l := fun l ↦ by
    dsimp only [E_j]
    rw [setAverage_eq, smul_eq_mul]
    refine mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (setIntegral_nonneg measurableSet_ball fun x hx ↦ ?_)
    have h1 := collarBallInf_le (hh_cd j).continuous.neg (Metric.ball_subset_closedBall hx)
    change collarBallInf (fun y ↦ -hSeq j y) a (ρ l) ≤ -hSeq j x at h1
    linarith
  have haj_nn : ∀ l, 0 ≤ a_j l := fun l ↦ by
    refine Real.rpow_nonneg (div_nonneg ?_ (Real.rpow_nonneg (hρ_pos l).le _)) _
    refine setIntegral_nonneg measurableSet_ball fun x hx ↦ ?_
    have hρ_2lam : ρ l ≤ 2 * lam * R₀ := by
      have h1 : ρ l ≤ R₀ := hρ_le_R₀ l
      have h2 : R₀ ≤ lam * R₀ := le_mul_of_one_le_left hR₀_pos.le hlam_gt1.le
      linarith
    have hx2 : x ∈ Metric.ball a (2 * lam * R₀) := Metric.ball_subset_ball hρ_2lam hx
    rw [kHessianOp_def]
    exact ((isKAdmissibleMatrix_iff k _).mp (hh_adm x hx2)).2 k hk1 le_rfl
  have hρ_succ : ∀ l, ρ (l + 1) = ρ l / lam := fun l ↦ by
    dsimp only [ρ]; rw [pow_succ, div_mul_eq_div_div]
  have hstepE : ∀ l < J, E_j (l + 1) ≤ (1 / 2) * E_j l + C_lam * C_dev * a_j l :=
    fun l _ ↦ by
      have hρR_2lam : ρ l + R₀ ≤ 2 * lam * R₀ := by
        have h1 : ρ l ≤ R₀ := hρ_le_R₀ l
        have h2 : R₀ ≤ lam * R₀ := le_mul_of_one_le_left hR₀_pos.le hlam_gt1.le
        linarith
      have hball_σ : ∀ x ∈ Metric.ball a (ρ l + R₀),
          IsKAdmissibleMatrix k (euclidHessian (hSeq j) x) := fun x hx ↦
        hh_adm x (Metric.ball_subset_ball hρR_2lam hx)
      dsimp only [E_j, a_j]
      rw [hρ_succ l]
      simpa only [C_lam, expN] using
        excess_decay_one_step_all hk1 hkN hlam hC₀ hosc hdev (hρ_pos l) hR₀_pos
          (hh_cd j) hball_σ
  have hstepM : ∀ l, i ≤ l → l < J → m_j (l + 1) - m_j l ≤ C_lam * E_j l :=
    fun l _ _ ↦ by
      dsimp only [m_j, E_j]
      rw [hρ_succ l]
      simpa only [C_lam] using
        m_step_le_all hlam (hρ_pos l) (hh_cd j).continuous
  have hiter := interior_excess_iteration_all (i := i) (K := K_step) hClam_nn hCdev.le
    hEj_nn haj_nn hstepE hstepM
  have hE0_le : E_j 0 ≤ M_K + 1 := by
    have hball0 : ∀ x ∈ Metric.ball a (ρ 0), -hSeq j x ≤ M_K + 1 := fun x hx ↦ by
      have hx_R₀ : x ∈ Metric.closedBall a R₀ := by
        simpa only [ρ, pow_zero, div_one] using Metric.ball_subset_closedBall hx
      have hpv_ge : -M_K ≤ pvMoll (n := n) (δSeq j) f_loc x := by
        rw [mollify_apply]
        have hleft : -M_K = ∫ y : E, radMollifier (n := n) (δSeq j) y * (-M_K) := by
          rw [integral_mul_const, integral_radMollifier (hδ_pos j), one_mul]
        rw [hleft]
        refine integral_mono (hint_rm.mul_const (-M_K)) (hint_f x) fun y ↦ ?_
        by_cases hy : ‖y‖ ≤ δSeq j
        · have hxy_ball3 : x - y ∈ Metric.ball a (3 * lam * R₀) := by
            have hx' : dist x a ≤ R₀ := Metric.mem_closedBall.mp hx_R₀
            have hxy_x : dist (x - y) x = ‖y‖ := by
              rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
            have htri : dist (x - y) a ≤ dist (x - y) x + dist x a := dist_triangle (x - y) x a
            have h2_3lam : 2 * R₀ < 3 * lam * R₀ := by
              have h1 : (2 : ℝ) < 3 * lam := by linarith
              calc 2 * R₀ < (3 * lam) * R₀ := mul_lt_mul_of_pos_right h1 hR₀_pos
                _ = 3 * lam * R₀ := rfl
            rw [Metric.mem_ball]
            linarith
          dsimp only [f_loc]; rw [Set.indicator_of_mem hxy_ball3]
          exact mul_le_mul_of_nonneg_left
            (hg_bd _ (hK_a_sub (Metric.ball_subset_closedBall hxy_ball3))).2.1
            (radMollifier_nonneg (hδ_pos j) y)
        · have h0 := radMollifier_eq_zero_of_le_norm (hδ_pos j) (le_of_not_ge hy)
          rw [h0, zero_mul, zero_mul]
      have hj_le1 : 1 / ((j : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      dsimp only [hSeq]; linarith
    have hm0_nn : 0 ≤ m_j 0 := by
      refine le_collarBallInf (hρ_pos 0).le fun z _ ↦ ?_
      linarith [hh_nonpos z]
    have hvol_pos : 0 < volume.real (Metric.ball a (ρ 0)) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume a (hρ_pos 0)).ne'
        measure_ball_lt_top.ne
    have havg_bound : (⨍ x in Metric.ball a (ρ 0), (-hSeq j x - m_j 0)) ≤ M_K + 1 := by
      rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hvol_pos]
      have hconst : (∫ _ in Metric.ball a (ρ 0), (M_K + 1 : ℝ)) =
          volume.real (Metric.ball a (ρ 0)) * (M_K + 1) := by
        rw [setIntegral_const, smul_eq_mul]
      rw [← hconst]
      refine setIntegral_mono_on
        (((hh_cd j).continuous.neg.sub continuous_const).continuousOn.integrableOn_compact
          (isCompact_closedBall a (ρ 0)) |>.mono_set Metric.ball_subset_closedBall)
        (integrableOn_const (hs := measure_ball_lt_top.ne)) measurableSet_ball
        fun x hx ↦ ?_
      have h1 := hball0 x hx
      dsimp only [m_j] at hm0_nn
      linarith
    exact havg_bound
  have haj_eq : ∀ l ∈ Finset.range J, a_j l =
      ((μSeq j (Metric.ball a (ρ l))).toReal / (ρ l) ^ expN) ^ ((k : ℝ)⁻¹) := fun l _ ↦ by
    have hρ_2lam : ρ l ≤ 2 * lam * R₀ := by
      have h1 : ρ l ≤ R₀ := hρ_le_R₀ l
      have h2 : R₀ ≤ lam * R₀ := le_mul_of_one_le_left hR₀_pos.le hlam_gt1.le
      linarith
    have hball_eq : Metric.ball a (ρ l) ⊆ Metric.ball a (2 * lam * R₀) :=
      Metric.ball_subset_ball hρ_2lam
    have h_lint :
        ∫⁻ x in Metric.ball a (ρ l), ENNReal.ofReal (kHessianOp k (hSeq j) x) =
          μSeq j (Metric.ball a (ρ l)) := by
      dsimp only [μSeq]
      rw [withDensity_apply _ measurableSet_ball]
      refine setLIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
      have hx2 := hball_eq hx
      have hev_x : hSeq j =ᶠ[𝓝 x] ψSeq j :=
        Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx2) fun y hy ↦
          (hj_eq_on y (Metric.ball_subset_closedBall hy)).symm
      rw [kHessianOp_def, kHessianOp_def, euclidHessian_congr_eventuallyEq hev_x]
    have hint_nn : IntegrableOn (fun x ↦ kHessianOp k (hSeq j) x) (Metric.ball a (ρ l)) :=
      (continuous_kHessianOp_ce
        ((hh_cd j).of_le (by norm_num))).continuousOn.integrableOn_compact
        (isCompact_closedBall a (ρ l)) |>.mono_set Metric.ball_subset_closedBall
    have h_ae_nn : ∀ᵐ x ∂(volume.restrict (Metric.ball a (ρ l))),
        0 ≤ kHessianOp k (hSeq j) x :=
      ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦ by
        rw [kHessianOp_def]
        exact ((isKAdmissibleMatrix_iff k _).mp (hh_adm x (hball_eq hx))).2 k hk1 le_rfl
    have hint_pos : 0 ≤ ∫ x in Metric.ball a (ρ l), kHessianOp k (hSeq j) x :=
      setIntegral_nonneg measurableSet_ball fun x hx ↦ by
        rw [kHessianOp_def]
        exact ((isKAdmissibleMatrix_iff k _).mp (hh_adm x (hball_eq hx))).2 k hk1 le_rfl
    have hint_eq : (∫ x in Metric.ball a (ρ l), kHessianOp k (hSeq j) x) =
        (μSeq j (Metric.ball a (ρ l))).toReal := by
      rw [← h_lint, ← ofReal_integral_eq_lintegral_ofReal hint_nn h_ae_nn,
        ENNReal.toReal_ofReal hint_pos]
    dsimp only [a_j]
    rw [hint_eq]
  have hsum_aj : C_iter * ∑ l ∈ Finset.range J, a_j l ≤ 2 * (ε / 5) := by
    have hsum_b_le : ∑ l ∈ Finset.range J, b_bar l ≤ c_step⁻¹ * η_w := by
      have hη_fin_a : (νBar.restrict Ω) (Metric.ball a (2 * lam * R₀)) < ⊤ := by
        rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet]
        exact (measure_mono Set.inter_subset_right).trans_lt hνBar
      have hwolff := (sum_dyadic_ball_le_wolff_doubled hk1 hlam hR₀_pos a hη_fin_a J).trans
        (mul_le_mul_of_nonneg_left hwolff_bd bot_le)
      rw [← hc_eq, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le)] at hwolff
      exact (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (inv_nonneg.mpr hc_pos.le) hη_w_pos.le)).mp hwolff
    have hsum_le : ∑ l ∈ Finset.range J, a_j l ≤
        ∑ l ∈ Finset.range J, b_bar l + ε / (5 * C_iter) := by
      calc ∑ l ∈ Finset.range J, a_j l
          ≤ ∑ l ∈ Finset.range J, (b_bar l + ε / (5 * C_iter * ((J : ℝ) + 1))) := by
            refine Finset.sum_le_sum fun l hl ↦ ?_
            rw [haj_eq l hl]
            exact hj_all_balls l hl
        _ = (∑ l ∈ Finset.range J, b_bar l) +
              (J : ℝ) * (ε / (5 * C_iter * ((J : ℝ) + 1))) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (∑ l ∈ Finset.range J, b_bar l) + ε / (5 * C_iter) := by
            refine add_le_add_right ?_ _
            rw [mul_div_assoc']
            refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
            have hC5 : (5 * C_iter) ≠ 0 := by positivity
            calc (J : ℝ) * ε ≤ ((J : ℝ) + 1) * ε :=
                mul_le_mul_of_nonneg_right (by linarith only) hε.le
              _ = ε / (5 * C_iter) * (5 * C_iter * ((J : ℝ) + 1)) := by field_simp [hC5]
    have h1 : C_iter * ∑ l ∈ Finset.range J, b_bar l ≤ ε / 5 := by
      calc C_iter * ∑ l ∈ Finset.range J, b_bar l
          ≤ C_iter * (c_step⁻¹ * η_w) := mul_le_mul_of_nonneg_left hsum_b_le hCiter_pos.le
        _ = (C_iter * c_step⁻¹) * (ε / (5 * (C_iter * c_step⁻¹ + 1))) := by
            rw [hη_w_eq]; dsimp only [C_iter, C_lam]; ring
        _ ≤ ε / 5 := by
            have hc_nn : 0 ≤ C_iter * c_step⁻¹ := by positivity
            rw [mul_div_assoc']
            refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
            have hle : C_iter * c_step⁻¹ ≤ C_iter * c_step⁻¹ + 1 := by linarith only
            calc (C_iter * c_step⁻¹) * ε
                ≤ (C_iter * c_step⁻¹ + 1) * ε := mul_le_mul_of_nonneg_right hle hε.le
              _ = ε / 5 * (5 * (C_iter * c_step⁻¹ + 1)) := by ring
    have h2 : C_iter * (ε / (5 * C_iter)) = ε / 5 := by field_simp [hCiter_pos.ne']
    calc C_iter * ∑ l ∈ Finset.range J, a_j l
        ≤ C_iter * (∑ l ∈ Finset.range J, b_bar l + ε / (5 * C_iter)) :=
            mul_le_mul_of_nonneg_left hsum_le hCiter_pos.le
      _ = C_iter * ∑ l ∈ Finset.range J, b_bar l + C_iter * (ε / (5 * C_iter)) := by ring
      _ ≤ ε / 5 + ε / 5 := by linarith only [h1, h2]
      _ = 2 * (ε / 5) := by ring
  have hterm1 : 2 * C_lam * (1 / 2 : ℝ) ^ i * E_j 0 ≤ ε / 5 :=
    (mul_le_mul_of_nonneg_left hE0_le (by positivity)).trans hi_le
  have hmi_le : m_j i ≤ -hSeq j b := by
    refine collarBallInf_le (hh_cd j).continuous.neg ?_
    rw [Metric.mem_closedBall, dist_comm]
    exact hab.le
  have hiter' : m_j J - m_j i ≤ 2 * C_lam * (1 / 2 : ℝ) ^ i * E_j 0 +
      C_iter * ∑ l ∈ Finset.range J, a_j l := by
    simpa only [J, C_iter] using hiter
  calc (u_m a).toReal - (u_m b).toReal
      ≤ (m_j J + ε / 5) - (m_j i - ε / 5) := by linarith only [hh_a_J, hmi_le, hj_b_err]
    _ = (m_j J - m_j i) + 2 * (ε / 5) := by ring
    _ ≤ (2 * C_lam * (1 / 2 : ℝ) ^ i * E_j 0 + C_iter * ∑ l ∈ Finset.range J, a_j l) +
          2 * (ε / 5) := by linarith only [hiter']
    _ ≤ (ε / 5 + 2 * (ε / 5)) + 2 * (ε / 5) := by linarith only [hterm1, hsum_aj]
    _ = ε := by ring

/-- **Uniform Equicontinuity on the Boundary Collar**: on every compact subset
$K \subseteq V_{\mathrm{bar}} \cap \Omega$, the family $\{u_m\}$ is uniformly bounded and
uniformly equicontinuous. -/
theorem equicontinuous_on_collar_seq {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω V_bar : Set E} (hΩ : IsUniformlyKMinusOneConvexDomain k Ω) (hV_open : IsOpen V_bar)
    {μOp : (E → EReal) → Measure E} (hTW : IsTrudingerWangMeasureOp k Ω μOp)
    {νBar : Measure E} (hνBar : νBar Ω < ⊤) {vBar : E → EReal}
    (hvBar : IsKHessianDirichletSol k Ω μOp νBar vBar)
    (hvBar_fin : ∀ x ∈ V_bar ∩ Ω, vBar x ≠ ⊥ ∧ vBar x ≠ ⊤)
    (hvBar_cont : ContinuousOn (fun x ↦ (vBar x).toReal) (V_bar ∩ Ω))
    {νSeq : ℕ → Measure E} {uSeq : ℕ → E → EReal}
    (hdom : ∀ m, (νSeq m).restrict Ω ≤ νBar.restrict Ω)
    (hsol : ∀ m, IsKHessianDirichletSol k Ω μOp (νSeq m) (uSeq m))
    {K : Set E} (hK : IsCompact K) (hKV : K ⊆ V_bar ∩ Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ m, ∀ y₁ ∈ K, ∀ y₂ ∈ K, dist y₁ y₂ < δ →
        |(uSeq m y₁).toReal - (uSeq m y₂).toReal| ≤ ε := by
  by_cases hKne : K.Nonempty
  · obtain ⟨lam, C₀, hlam, hC₀, hosc⟩ := osc_contract_of_almostKHarmonic (n + 1) k hk1 hkN
    obtain ⟨C_dev, hCdev, hdev⟩ := avg_pos_sub_le_kHessian_rpow_all (n + 1) k hk1 hkN
    have hlam_pos : 0 < lam := by linarith
    let C_lam : ℝ := lam ^ (n + 1)
    let C_iter : ℝ := 2 * (C_lam + C_lam ^ 2) * C_dev
    let expN : ℝ := ((n + 1 : ℕ) : ℝ) - 2 * (k : ℝ)
    let c_step : ℝ :=
      ((lam - 1) / lam) / (max ((2 * lam) ^ expN) ((2 : ℝ) ^ expN)) ^ ((k : ℝ)⁻¹)
    have hc_pos : 0 < c_step := by
      have hmax_pos : 0 < max ((2 * lam) ^ expN) ((2 : ℝ) ^ expN) :=
        lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos _) (le_max_right _ _)
      exact div_pos (div_pos (by linarith) hlam_pos) (Real.rpow_pos_of_pos hmax_pos _)
    obtain ⟨R_nbhd, K', hR_nbhd_pos, hK'_comp, hK'_sub, hK'_ball⟩ :=
      exists_compact_collar_nbhd hK hKne (hV_open.inter hΩ.isOpen) hKV
    obtain ⟨M_K, hMK_nn, hMK_bd⟩ :=
      uniform_upper_bound_on_compact_collar hk1 hkN hΩ hV_open hTW hνBar hvBar hvBar_fin
        hvBar_cont hdom hsol hK'_comp hK'_sub
    let η_w : ℝ := ε / (5 * (C_iter * c_step⁻¹ + 1))
    have hη_w_pos : 0 < η_w := by positivity
    obtain ⟨R_w, hRw_pos, hRw⟩ :=
      wolff_small_on_compact_collar hk1 hkN hΩ hV_open hTW hvBar hvBar_fin hvBar_cont
        hK hKV hη_w_pos
    let R₀ : ℝ := min (R_nbhd / (3 * lam)) (R_w / (2 * lam))
    have hR₀_pos : 0 < R₀ := lt_min (by positivity) (by positivity)
    have hball_K' : ∀ y ∈ K, Metric.closedBall y (3 * lam * R₀) ⊆ K' := fun y hy ↦
      (Metric.closedBall_subset_closedBall (by
        have h1 : R₀ ≤ R_nbhd / (3 * lam) := min_le_left _ _
        calc 3 * lam * R₀ ≤ 3 * lam * (R_nbhd / (3 * lam)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = R_nbhd := by field_simp [hlam_pos.ne'])).trans (hK'_ball y hy)
    have hwolff_bd : ∀ y ∈ K,
        TauCeti.truncatedWolffPotential (νBar.restrict Ω)
          (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) ((n + 1 : ℕ) : ℝ)
          (2 * lam * R₀) y ≤ ENNReal.ofReal η_w := fun y hy ↦ by
      have hle : 2 * lam * R₀ ≤ R_w := by
        have h1 : R₀ ≤ R_w / (2 * lam) := min_le_right _ _
        calc 2 * lam * R₀ ≤ 2 * lam * (R_w / (2 * lam)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = R_w := by field_simp [hlam_pos.ne']
      rw [TauCeti.truncatedWolffPotential_def]
      refine (lintegral_mono_set (Set.Ioc_subset_Ioc_right hle)).trans ?_
      have h1 := (hRw y hy).2
      rwa [TauCeti.truncatedWolffPotential_def] at h1
    have hhalf_tend : Tendsto (fun i : ℕ ↦ (1 / 2 : ℝ) ^ i) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hE0_bound : (0 : ℝ) < ε / (5 * (2 * C_lam * (M_K + 1) + 1)) := by positivity
    obtain ⟨i, hi⟩ := (Metric.tendsto_atTop.mp hhalf_tend) _ hE0_bound
    have hi_le : 2 * C_lam * (1 / 2 : ℝ) ^ i * (M_K + 1) ≤ ε / 5 := by
      have h1 := hi i le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by norm_num) i)] at h1
      calc 2 * C_lam * (1 / 2 : ℝ) ^ i * (M_K + 1)
          = (2 * C_lam * (M_K + 1)) * (1 / 2 : ℝ) ^ i := by ring
        _ ≤ (2 * C_lam * (M_K + 1)) * (ε / (5 * (2 * C_lam * (M_K + 1) + 1))) :=
            mul_le_mul_of_nonneg_left h1.le (by positivity)
        _ ≤ ε / 5 := by
            have hnum : 2 * C_lam * (M_K + 1) ≤ 2 * C_lam * (M_K + 1) + 1 := by linarith
            have hden : (0 : ℝ) < 5 * (2 * C_lam * (M_K + 1) + 1) := by positivity
            rw [mul_div_assoc']
            refine div_le_of_le_mul₀ hden.le (by positivity) ?_
            nlinarith
    have hρi_pos : 0 < R₀ / lam ^ i := div_pos hR₀_pos (pow_pos hlam_pos i)
    refine ⟨R₀ / lam ^ i, hρi_pos, fun m y₁ hy₁ y₂ hy₂ hdist ↦ ?_⟩
    have hK'_sub_Ω : K' ⊆ Ω := fun x hx ↦ (hK'_sub hx).2
    have hdir : ∀ a ∈ K, ∀ b ∈ K, dist a b < R₀ / lam ^ i →
        (uSeq m a).toReal - (uSeq m b).toReal ≤ ε := fun a ha b hb hab ↦ by
      have hb_ball : b ∈ Metric.closedBall a (3 * lam * R₀) := by
        rw [Metric.mem_closedBall, dist_comm]
        have h1 : R₀ / lam ^ i ≤ R₀ := div_le_self hR₀_pos.le (one_le_pow₀ (by linarith))
        have h2 : R₀ ≤ 3 * lam * R₀ := by
          have h3 : (1 : ℝ) ≤ 3 * lam := by linarith
          calc R₀ = 1 * R₀ := (one_mul R₀).symm
            _ ≤ (3 * lam) * R₀ := mul_le_mul_of_nonneg_right h3 hR₀_pos.le
            _ = 3 * lam * R₀ := rfl
        linarith
      exact equicontinuous_dir_step hk1 hkN hΩ hTW hνBar (hdom m) (hsol m) hlam hC₀ hCdev
        hosc hdev hMK_nn (hMK_bd m) hη_w_pos hR₀_pos hε hc_pos rfl rfl hi_le (hball_K' a ha)
        hK'_sub_Ω (hwolff_bd a ha) hb_ball hab
    exact abs_le.mpr ⟨by linarith [hdir y₂ hy₂ y₁ hy₁ (dist_comm y₁ y₂ ▸ hdist)],
      hdir y₁ hy₁ y₂ hy₂ hdist⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    exact ⟨1, one_pos, fun _ _ hy₁ ↦ False.elim hy₁⟩

/-- Each `uSeq m` is finite and continuous on `V_bar ∩ Ω`. -/
theorem continuousOn_of_collar_sol {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω V_bar : Set E} (hΩ : IsUniformlyKMinusOneConvexDomain k Ω) (hV_open : IsOpen V_bar)
    {μOp : (E → EReal) → Measure E} (hTW : IsTrudingerWangMeasureOp k Ω μOp)
    {νBar : Measure E} (hνBar : νBar Ω < ⊤) {vBar : E → EReal}
    (hvBar : IsKHessianDirichletSol k Ω μOp νBar vBar)
    (hvBar_fin : ∀ x ∈ V_bar ∩ Ω, vBar x ≠ ⊥ ∧ vBar x ≠ ⊤)
    (hvBar_cont : ContinuousOn (fun x ↦ (vBar x).toReal) (V_bar ∩ Ω))
    {νSeq : ℕ → Measure E} {uSeq : ℕ → E → EReal}
    (hdom : ∀ m, (νSeq m).restrict Ω ≤ νBar.restrict Ω)
    (hsol : ∀ m, IsKHessianDirichletSol k Ω μOp (νSeq m) (uSeq m)) (m : ℕ) :
    (∀ x ∈ V_bar ∩ Ω, uSeq m x ≠ ⊥ ∧ uSeq m x ≠ ⊤) ∧
      ContinuousOn (fun x ↦ (uSeq m x).toReal) (V_bar ∩ Ω) := by
  have hfin : ∀ x ∈ V_bar ∩ Ω, uSeq m x ≠ ⊥ ∧ uSeq m x ≠ ⊤ := fun x hx ↦ by
    obtain ⟨M, _, hM⟩ := uniform_upper_bound_on_compact_collar hk1 hkN hΩ hV_open hTW hνBar
      hvBar hvBar_fin hvBar_cont hdom hsol isCompact_singleton (Set.singleton_subset_iff.mpr hx)
    have hxM := hM m x (Set.mem_singleton x)
    exact ⟨(EReal.bot_lt_zero.trans_le hxM.1).ne',
      (hxM.2.trans_lt (EReal.coe_lt_top M)).ne⟩
  refine ⟨hfin, fun x hx ↦ ?_⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (hV_open.inter hΩ.isOpen) x hx
  have hcl_sub : Metric.closedBall x (r / 2) ⊆ V_bar ∩ Ω :=
    (Metric.closedBall_subset_ball (by linarith)).trans hr_sub
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := equicontinuous_on_collar_seq hk1 hkN hΩ hV_open hTW hνBar hvBar
    hvBar_fin hvBar_cont hdom hsol (isCompact_closedBall x (r / 2)) hcl_sub (half_pos hε)
  refine ⟨min δ (r / 2), lt_min hδ_pos (half_pos hr_pos), fun y _ hy_dist ↦ ?_⟩
  have hy_cl : y ∈ Metric.closedBall x (r / 2) :=
    Metric.mem_closedBall.mpr (hy_dist.le.trans (min_le_right _ _))
  have hx_cl : x ∈ Metric.closedBall x (r / 2) :=
    Metric.mem_closedBall_self (half_pos hr_pos).le
  have hy_δ : dist y x < δ := hy_dist.trans_le (min_le_left _ _)
  rw [Real.dist_eq]
  exact (hδ m y hy_cl x hx_cl hy_δ).trans_lt (half_lt_self hε)

/-- **Uniform Collar Continuity of the Monotone Envelope**:
on `V_bar ∩ Ω`, `monotoneEnvelopeOn Ω uSeq` is finite and continuous. -/
theorem continuousOn_monotoneEnvelopeOn_collar {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω V_bar : Set E} (hΩ : IsUniformlyKMinusOneConvexDomain k Ω) (hV_open : IsOpen V_bar)
    {μOp : (E → EReal) → Measure E} (hTW : IsTrudingerWangMeasureOp k Ω μOp)
    {νBar : Measure E} (hνBar : νBar Ω < ⊤) {vBar : E → EReal}
    (hvBar : IsKHessianDirichletSol k Ω μOp νBar vBar)
    (hvBar_fin : ∀ x ∈ V_bar ∩ Ω, vBar x ≠ ⊥ ∧ vBar x ≠ ⊤)
    (hvBar_cont : ContinuousOn (fun x ↦ (vBar x).toReal) (V_bar ∩ Ω))
    {νSeq : ℕ → Measure E} {uSeq : ℕ → E → EReal}
    (hmono : ∀ m₁ m₂, m₁ ≤ m₂ → ∀ x ∈ Ω, uSeq m₁ x ≤ uSeq m₂ x)
    (hdom : ∀ m, (νSeq m).restrict Ω ≤ νBar.restrict Ω)
    (hsol : ∀ m, IsKHessianDirichletSol k Ω μOp (νSeq m) (uSeq m)) :
    (∀ x ∈ V_bar ∩ Ω,
        monotoneEnvelopeOn Ω uSeq x ≠ ⊥ ∧ monotoneEnvelopeOn Ω uSeq x ≠ ⊤) ∧
      ContinuousOn (fun x ↦ (monotoneEnvelopeOn Ω uSeq x).toReal) (V_bar ∩ Ω) ∧
      ContinuousOn (monotoneEnvelopeOn Ω uSeq) (V_bar ∩ Ω) := by
  let w : E → EReal := monotoneEnvelopeOn Ω uSeq
  have hfin : ∀ x ∈ V_bar ∩ Ω, w x ≠ ⊥ ∧ w x ≠ ⊤ := fun x hx ↦ by
    obtain ⟨M, _, hM⟩ := uniform_upper_bound_on_compact_collar hk1 hkN hΩ hV_open hTW hνBar
      hvBar hvBar_fin hvBar_cont hdom hsol isCompact_singleton (Set.singleton_subset_iff.mpr hx)
    have h0 : (0 : EReal) ≤ w x := by
      dsimp only [w]
      rw [monotoneEnvelopeOn_of_mem hx.2]
      exact (hM 0 x (Set.mem_singleton x)).1.trans (le_iSup (fun m ↦ uSeq m x) 0)
    have hM_w : w x ≤ (M : EReal) := by
      dsimp only [w]
      rw [monotoneEnvelopeOn_of_mem hx.2]
      exact iSup_le fun m ↦ (hM m x (Set.mem_singleton x)).2
    exact ⟨(EReal.bot_lt_zero.trans_le h0).ne',
      (hM_w.trans_lt (EReal.coe_lt_top M)).ne⟩
  have hcont_r : ContinuousOn (fun x ↦ (w x).toReal) (V_bar ∩ Ω) := fun x hx ↦ by
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (hV_open.inter hΩ.isOpen) x hx
    have hcl_sub : Metric.closedBall x (r / 2) ⊆ V_bar ∩ Ω :=
      (Metric.closedBall_subset_ball (by linarith)).trans hr_sub
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      equicontinuous_on_collar_seq hk1 hkN hΩ hV_open hTW hνBar hvBar
        hvBar_fin hvBar_cont hdom hsol (isCompact_closedBall x (r / 2)) hcl_sub (half_pos hε)
    have htend_pt : ∀ z ∈ V_bar ∩ Ω,
        Tendsto (fun m ↦ (uSeq m z).toReal) atTop (𝓝 (w z).toReal) := fun z hz ↦ by
      rw [Metric.tendsto_atTop]
      intro η hη
      have hbot_w : w z ≠ ⊥ := (hfin z hz).1
      have htop_w : w z ≠ ⊤ := (hfin z hz).2
      have hwz : ((w z).toReal : EReal) = w z := EReal.coe_toReal htop_w hbot_w
      have hlt_w : (((w z).toReal - η / 2 : ℝ) : EReal) < ⨆ m, uSeq m z :=
        calc (((w z).toReal - η / 2 : ℝ) : EReal)
            < ((w z).toReal : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
          _ = w z := hwz
          _ = ⨆ m, uSeq m z := monotoneEnvelopeOn_of_mem hz.2
      obtain ⟨M₀, hM₀⟩ := lt_iSup_iff.mp hlt_w
      refine ⟨M₀, fun m hm ↦ ?_⟩
      have hm_z := hM₀.le.trans (hmono M₀ m hm z hz.2)
      have hle_w : uSeq m z ≤ w z := by
        dsimp only [w]
        rw [monotoneEnvelopeOn_of_mem hz.2]
        exact le_iSup (fun j ↦ uSeq j z) m
      have hbot_m : uSeq m z ≠ ⊥ :=
        (EReal.bot_lt_zero.trans_le
          (((isKHessianDirichletSol_iff ..).mp (hsol m)).1 z hz.2)).ne'
      have htop_m : uSeq m z ≠ ⊤ := (hle_w.trans_lt (lt_top_iff_ne_top.mpr htop_w)).ne
      have hlo_r : (w z).toReal - η / 2 ≤ (uSeq m z).toReal := by
        have h1 := EReal.toReal_le_toReal hm_z (EReal.coe_ne_bot _) htop_m
        rwa [EReal.toReal_coe] at h1
      have hhi_r : (uSeq m z).toReal ≤ (w z).toReal :=
        EReal.toReal_le_toReal hle_w hbot_m htop_w
      rw [Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    refine ⟨min δ (r / 2), lt_min hδ_pos (half_pos hr_pos), fun y hy hy_dist ↦ ?_⟩
    have hy_cl : y ∈ Metric.closedBall x (r / 2) :=
      Metric.mem_closedBall.mpr (hy_dist.le.trans (min_le_right _ _))
    have hx_cl : x ∈ Metric.closedBall x (r / 2) :=
      Metric.mem_closedBall_self (half_pos hr_pos).le
    have hy_δ : dist y x < δ := hy_dist.trans_le (min_le_left _ _)
    have hdiff_le : |(w y).toReal - (w x).toReal| ≤ ε / 2 := by
      have htend_diff : Tendsto (fun m ↦ |(uSeq m y).toReal - (uSeq m x).toReal|) atTop
          (𝓝 |(w y).toReal - (w x).toReal|) :=
        ((htend_pt y hy).sub (htend_pt x hx)).abs
      exact le_of_tendsto htend_diff
        (Eventually.of_forall fun m ↦ hδ m y hy_cl x hx_cl hy_δ)
    rw [Real.dist_eq]
    exact hdiff_le.trans_lt (half_lt_self hε)
  refine ⟨hfin, hcont_r, ?_⟩
  have heq : EqOn (fun x ↦ ((w x).toReal : EReal)) w (V_bar ∩ Ω) := fun x hx ↦
    EReal.coe_toReal (hfin x hx).2 (hfin x hx).1
  exact (continuous_coe_real_ereal.continuousOn.comp hcont_r (Set.mapsTo_univ _ _)).congr heq.symm

end CollarEqui

end TauCeti.PDE

end
