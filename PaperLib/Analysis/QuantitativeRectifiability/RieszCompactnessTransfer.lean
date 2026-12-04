/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.QuantitativeRectifiability.RieszKernelLimits
public import PaperLib.Analysis.QuantitativeRectifiability.RieszSlabRigidity

import PaperLib.Analysis.QuantitativeRectifiability.RieszPotentialConvexity

/-!
# Quantitative Compactness Transfer from Limit Rigidity to Finite Wide-Shell Energy

This module transfers the three zero-gradient limit rigidity theorems — slab constancy and jump
monotonicity (`slab_constancy_and_jump_bounds`, `slab_monotonicity_and_drop`), strict non-flat
jump drop (`slab_nonflat_exists_drop_ball`), and almost-everywhere escape to flatness
(`ae_tendsto_bilateralBeta_zero_of_rieszFieldGrad_zero`) — to locally ADR measures and AD-regular
sets with sufficiently small wide-shell Riesz gradient energy. All results are proved under standard
Lean axioms.

## Main results

* `PaperLib.MeasureTheory.wideShellSet_mono`, `PaperLib.MeasureTheory.tendsto_infDist_moving`,
  `PaperLib.MeasureTheory.lintegral_wideShellSet_lt_top`
* `PaperLib.MeasureTheory.isBilateralFlatWith_of_center_shift`,
  `PaperLib.MeasureTheory.isBilateralFlatWith_of_subset_radius`
* `PaperLib.MeasureTheory.compactness_slab_constancy_and_monotonicity`,
  `PaperLib.MeasureTheory.slab_constancy_and_monotonicity_of_wideShellEnergy`
* `PaperLib.MeasureTheory.compactness_slab_nonflat_drop`,
  `PaperLib.MeasureTheory.slab_nonflat_drop_of_wideShellEnergy`
* `PaperLib.MeasureTheory.compactness_escape_to_flat`,
  `PaperLib.MeasureTheory.escape_to_flat_of_wideShellEnergy`
-/

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal RealInnerProductSpace

namespace PaperLib.MeasureTheory

public section

/-- Moving-point convergence of `Metric.infDist` from pointwise `infDist` convergence. -/
lemma tendsto_infDist_moving {α ι : Type*} [PseudoMetricSpace α] {l : Filter ι}
    {E : ι → Set α} {E_inf : Set α}
    (hinf : ∀ z : α, Tendsto (fun j ↦ Metric.infDist z (E j)) l (𝓝 (Metric.infDist z E_inf)))
    {p : ι → α} {q : α} (hp : Tendsto p l (𝓝 q)) :
    Tendsto (fun j ↦ Metric.infDist (p j) (E j)) l (𝓝 (Metric.infDist q E_inf)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hp (ε / 2) (half_pos hε),
    Metric.tendsto_nhds.mp (hinf q) (ε / 2) (half_pos hε)] with j h1j h2j
  have hlip : |Metric.infDist (p j) (E j) - Metric.infDist q (E j)| ≤ dist (p j) q := by
    simpa [Real.dist_eq, NNReal.coe_one, one_mul] using
      (Metric.lipschitz_infDist_pt (E j)).dist_le_mul (p j) q
  rw [Real.dist_eq] at h2j ⊢
  calc |Metric.infDist (p j) (E j) - Metric.infDist q E_inf|
      ≤ |Metric.infDist (p j) (E j) - Metric.infDist q (E j)| +
          |Metric.infDist q (E j) - Metric.infDist q E_inf| := by
        simpa [sub_add_sub_cancel] using abs_add_le
          (Metric.infDist (p j) (E j) - Metric.infDist q (E j))
          (Metric.infDist q (E j) - Metric.infDist q E_inf)
    _ < ε / 2 + ε / 2 := add_lt_add (hlip.trans_lt h1j) h2j
    _ = ε := add_halves ε

variable {n : ℕ}

lemma wideShellSet_mono {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {x : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ} (hr : 0 < r)
    {L₁ L₂ M₁ M₂ : ℕ} (hL : L₁ ≤ L₂) (hM : M₁ ≤ M₂) :
    wideShellSet E x r L₁ M₁ ⊆ wideShellSet E x r L₂ M₂ := fun z hz ↦ by
  rw [mem_wideShellSet_iff] at hz ⊢
  refine ⟨Metric.ball_subset_ball ?_ hz.1, ?_⟩
  · have hpow : (10 : ℝ) ^ L₁ ≤ (10 : ℝ) ^ L₂ := pow_le_pow_right₀ (by norm_num) hL
    nlinarith
  · have hsc : tenScale M₂ ≤ tenScale M₁ := dyadicScale_antitone hM
    exact (mul_le_mul_of_nonneg_right hsc hr.le).trans hz.2

/-- Shifting the center of `IsBilateralFlatWith` from `z` at radius `r₂` to a nearby point
`y ∈ E` (`dist y z ≤ d`, with `r₁ + d ≤ r₂` and `t * r₂ ≤ r₁ / 2`) at radius `r₁` scales the
flatness threshold linearly by `r₂ / r₁`. -/
lemma isBilateralFlatWith_of_center_shift {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {z y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ∈ E) {d r₁ r₂ t : ℝ} (hr₁ : 0 < r₁)
    (hd : r₁ + d ≤ r₂) (htr : t * r₂ ≤ r₁ / 2) (hdist : dist y z ≤ d)
    (hflat : IsBilateralFlatWith E z r₂ t) :
    IsBilateralFlatWith E y r₁ (t * (r₂ / r₁)) := by
  obtain ⟨ht, p₀, ν, hν, _, h1, h2⟩ := hflat
  have hr₂ : 0 < r₂ := by linarith [dist_nonneg (x := y) (y := z)]
  let p₁ : EuclideanSpace ℝ (Fin (n + 1)) := y - ⟪y - p₀, ν⟫ • ν
  have hp₁_dist : dist p₁ y ≤ r₁ / 2 := by
    rw [dist_eq_norm, show p₁ - y = -(⟪y - p₀, ν⟫ • ν) by dsimp only [p₁]; abel,
      norm_neg, norm_smul, Real.norm_eq_abs, hν, mul_one]
    exact (h1 y ⟨hy, Metric.mem_closedBall.mpr (by linarith)⟩).trans htr
  have hinner_eq : ∀ w : EuclideanSpace ℝ (Fin (n + 1)), ⟪w - p₁, ν⟫ = ⟪w - p₀, ν⟫ := fun w ↦ by
    rw [show w - p₁ = (w - p₀) - (y - p₀) + ⟪y - p₀, ν⟫ • ν by dsimp only [p₁]; abel,
      inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν]
    ring
  have hsub_ball : Metric.closedBall y r₁ ⊆ Metric.closedBall z r₂ := fun w hw ↦
    Metric.mem_closedBall.mpr (by linarith [Metric.mem_closedBall.mp hw, dist_triangle w y z])
  have htr_eq : t * (r₂ / r₁) * r₁ = t * r₂ := by field_simp [hr₁.ne']
  refine ⟨by positivity, p₁, ν, hν, hp₁_dist, fun w ⟨hwE, hwB⟩ ↦ ?_, fun u huB hup ↦ ?_⟩
  · rw [hinner_eq, htr_eq]
    exact h1 w ⟨hwE, hsub_ball hwB⟩
  · rw [hinner_eq] at hup
    obtain ⟨w, hwE, hwd⟩ := h2 u (hsub_ball huB) hup
    exact ⟨w, hwE, by rwa [htr_eq]⟩

/-- Shrinking the radius of `IsBilateralFlatWith` around a point `x ∈ E` scales the flatness
threshold linearly by `r₂ / r₁`, provided `t * r₂ ≤ r₁ / 2`. -/
lemma isBilateralFlatWith_of_subset_radius {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ E)
    {r₁ r₂ t : ℝ} (hr₁ : 0 < r₁) (hrr : r₁ ≤ r₂) (htr : t * r₂ ≤ r₁ / 2)
    (hflat : IsBilateralFlatWith E x r₂ t) :
    IsBilateralFlatWith E x r₁ (t * (r₂ / r₁)) :=
  isBilateralFlatWith_of_center_shift (d := 0) hx hr₁ (by linarith) htr (by simp) hflat

/-- Finiteness of the wide-shell Riesz gradient lintegral for any measure with upper growth. -/
lemma lintegral_wideShellSet_lt_top {A : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : HasUpperGrowth n A μ) (hcompl : μ Eᶜ = 0)
    (x : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ} (hr : 0 < r) (L M : ℕ) :
    ∫⁻ w in wideShellSet E x r L M,
      ENNReal.ofReal (Metric.infDist w E * ‖rieszFieldGrad n μ w‖ ^ 2) ∂volume < ⊤ := by
  by_cases hE : E.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hE
    have hA : 0 < A := hμ.1
    set R_ball : ℝ := 20 * (10 : ℝ) ^ L * r
    set R_inf : ℝ := R_ball + dist x x₀
    set δ_ws : ℝ := tenScale M * r
    have hδ_pos : 0 < δ_ws := mul_pos (tenScale_pos M) hr
    set M_grad : ℝ := ((n : ℝ) + 2) * (4 / 3 : ℝ) ^ (n + 1) * (2 * (2 : ℝ) ^ n * A * δ_ws⁻¹)
    have hpt : ∀ w ∈ wideShellSet E x r L M,
        ENNReal.ofReal (Metric.infDist w E * ‖rieszFieldGrad n μ w‖ ^ 2) ≤
          ENNReal.ofReal (R_inf * M_grad ^ 2) := fun w hw ↦ by
      rw [mem_wideShellSet_iff] at hw
      have hinf_le : Metric.infDist w E ≤ R_inf := by
        have h0 := Metric.infDist_le_dist_of_mem (x := w) hx₀
        have hlt : dist w x < R_ball := Metric.mem_ball.mp hw.1
        linarith [dist_triangle w x x₀]
      have hball_null : μ (Metric.ball w δ_ws) = 0 := by
        refine measure_mono_null (show Metric.ball w δ_ws ⊆ Eᶜ from fun y hy hyE ↦ ?_) hcompl
        have h1 : Metric.infDist w E ≤ dist w y := Metric.infDist_le_dist_of_mem hyE
        have h2 : dist y w < δ_ws := Metric.mem_ball.mp hy
        rw [dist_comm] at h2
        linarith [hw.2]
      have hgrad_le : ‖rieszFieldGrad n μ w‖ ≤ M_grad := by
        have heq : rieszFieldGrad n μ w =
            ∫ y in (Metric.ball w δ_ws)ᶜ, rieszKernelDeriv n (w - y) ∂μ := by
          rw [rieszFieldGrad_def]
          refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
          exact Filter.mem_of_superset (compl_mem_ae_iff.mpr hball_null) fun y hy hnot ↦
            absurd (by simpa using hnot) hy
        rw [heq]
        have htail := norm_setIntegral_rieszKernelDeriv_tail_le hμ (x₀ := w) (x := w)
          (R := δ_ws / 4) (by positivity) (Metric.mem_ball_self (by positivity))
        rwa [show 4 * (δ_ws / 4) = δ_ws by ring] at htail
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : ‖rieszFieldGrad n μ w‖ ^ 2 ≤ M_grad ^ 2 := by
        have hM_nn : 0 ≤ M_grad := by positivity
        nlinarith [norm_nonneg (rieszFieldGrad n μ w)]
      nlinarith [Metric.infDist_nonneg (x := w) (s := E)]
    calc ∫⁻ w in wideShellSet E x r L M,
            ENNReal.ofReal (Metric.infDist w E * ‖rieszFieldGrad n μ w‖ ^ 2) ∂volume
        ≤ ∫⁻ _ in wideShellSet E x r L M, ENNReal.ofReal (R_inf * M_grad ^ 2) ∂volume :=
            setLIntegral_mono' (measurableSet_wideShellSet E x r L M) hpt
      _ = ENNReal.ofReal (R_inf * M_grad ^ 2) * volume (wideShellSet E x r L M) := by
            rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (R_inf * M_grad ^ 2) * volume (Metric.ball x R_ball) := by
            refine mul_le_mul_right (measure_mono fun w hw ↦ ?_) _
            rw [mem_wideShellSet_iff] at hw
            exact hw.1
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  · rw [Set.not_nonempty_iff_eq_empty] at hE
    simp [hE, Metric.infDist_empty]

/-- Exact scaling of `Metric.infDist` under translation and dilation around `x₀ ∈ E`. -/
private lemma infDist_rescale {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} (hx₀ : x₀ ∈ E) {r : ℝ} (hr : 0 < r)
    (p : EuclideanSpace ℝ (Fin (n + 1))) :
    Metric.infDist p E =
      r * Metric.infDist (r⁻¹ • (p - x₀)) ((fun y ↦ r⁻¹ • (y - x₀)) '' E) := by
  set E' := (fun y ↦ r⁻¹ • (y - x₀)) '' E
  have hEne : E.Nonempty := ⟨x₀, hx₀⟩
  have hE'ne : E'.Nonempty := ⟨0, ⟨x₀, hx₀, by simp⟩⟩
  have hdist : ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
      dist p y = r * dist (r⁻¹ • (p - x₀)) (r⁻¹ • (y - x₀)) := fun y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, show (p - x₀) - (y - x₀) = p - y by abel,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← mul_assoc,
      mul_inv_cancel₀ hr.ne', one_mul]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun τ hτ ↦ ?_
    obtain ⟨u, ⟨y, hyE, rfl⟩, hu⟩ := (Metric.infDist_lt_iff hE'ne).mp
      (lt_add_of_pos_right (Metric.infDist (r⁻¹ • (p - x₀)) E') (div_pos hτ hr))
    calc Metric.infDist p E ≤ dist p y := Metric.infDist_le_dist_of_mem hyE
      _ = r * dist (r⁻¹ • (p - x₀)) (r⁻¹ • (y - x₀)) := hdist y
      _ ≤ r * (Metric.infDist (r⁻¹ • (p - x₀)) E' + τ / r) :=
          mul_le_mul_of_nonneg_left hu.le hr.le
      _ = r * Metric.infDist (r⁻¹ • (p - x₀)) E' + τ := by field_simp [hr.ne']
  · rw [← le_div_iff₀' hr]
    refine le_of_forall_pos_le_add fun τ hτ ↦ ?_
    obtain ⟨y, hyE, hy⟩ := (Metric.infDist_lt_iff hEne).mp
      (lt_add_of_pos_right (Metric.infDist p E) (mul_pos hr hτ))
    calc Metric.infDist (r⁻¹ • (p - x₀)) E'
        ≤ dist (r⁻¹ • (p - x₀)) (r⁻¹ • (y - x₀)) := Metric.infDist_le_dist_of_mem ⟨y, hyE, rfl⟩
      _ = dist p y / r := by rw [hdist y]; field_simp [hr.ne']
      _ ≤ (Metric.infDist p E + r * τ) / r := div_le_div_of_nonneg_right hy.le hr.le
      _ = Metric.infDist p E / r + τ := by field_simp [hr.ne']

/-- Pulling back `IsBilateralFlatWith` from the rescaled set `(fun y ↦ r⁻¹ • (y - x₀)) '' E`
to `E`. -/
private lemma isBilateralFlatWith_of_rescale {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {x₀ z : EuclideanSpace ℝ (Fin (n + 1))} {r ρ t : ℝ} (hr : 0 < r)
    (hfl : IsBilateralFlatWith ((fun y ↦ r⁻¹ • (y - x₀)) '' E) (r⁻¹ • (z - x₀)) ρ t) :
    IsBilateralFlatWith E z (ρ * r) t := by
  have hsm := isBilateralFlatWith_smul hr hfl
  have htr := isBilateralFlatWith_image_isometry
    (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin (n + 1)))) x₀ hsm
  have hset : (fun y ↦ (LinearIsometryEquiv.refl ℝ _) y + x₀) ''
      ((fun y ↦ r • y) '' ((fun y ↦ r⁻¹ • (y - x₀)) '' E)) = E := by
    ext y; simp only [Set.mem_image, LinearIsometryEquiv.coe_refl, id_eq]
    constructor
    · rintro ⟨_, ⟨_, ⟨w, hwE, rfl⟩, rfl⟩, rfl⟩
      simpa [smul_smul, mul_inv_cancel₀ hr.ne'] using hwE
    · intro hyE
      exact ⟨y - x₀, ⟨r⁻¹ • (y - x₀), ⟨y, hyE, rfl⟩,
        by simp [smul_smul, mul_inv_cancel₀ hr.ne']⟩, by abel⟩
  have hz : (LinearIsometryEquiv.refl ℝ _) (r • (r⁻¹ • (z - x₀))) + x₀ = z := by
    simp [smul_smul, mul_inv_cancel₀ hr.ne']
  rw [hset, hz, mul_comm r ρ] at htr
  exact htr

/-- Converting `wideShellEnergy ≤ η` to the rescaled lintegral inequality. -/
private lemma wideShell_lintegral_le_of_energy {C R_max r η : ℝ} (hn : 1 ≤ n) (hR_max : 0 < R_max)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} (hx₀ : x₀ ∈ E) (hr : 0 < r)
    (hdiam : ENNReal.ofReal (R_max * r) ≤ Metric.ediam E) {L M : ℕ}
    (hen : wideShellEnergy n E x₀ r L M ≤ η) :
    ∫⁻ w in wideShellSet ((fun y ↦ r⁻¹ • (y - x₀)) '' E) 0 1 L M,
      ENNReal.ofReal (Metric.infDist w ((fun y ↦ r⁻¹ • (y - x₀)) '' E) *
        ‖rieszFieldGrad n (rescaleMeasure n x₀ r (μH[n].restrict E)) w‖ ^ 2) ∂volume ≤
      ENNReal.ofReal η := by
  have hloc := isLocalADRMeasureWith_rescale hn hR_max hE hx₀ hr hdiam
  have hlt := lintegral_wideShellSet_lt_top hloc.hasUpperGrowth hloc.measure_compl 0 one_pos L M
  have heq := wideShellEnergy_rescale E x₀ hr L M
  rw [← ENNReal.ofReal_toReal hlt.ne]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Transferring a slab bound `|⟪y - x₀, ν⟫| ≤ δ_sl * r` on `E ∩ closedBall x₀ (R * r)`
to the rescaled set `(fun y ↦ r⁻¹ • (y - x₀)) '' E`. -/
private lemma slab_of_rescale {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {x₀ ν : EuclideanSpace ℝ (Fin (n + 1))} {r R δ_sl : ℝ} (hr : 0 < r)
    (hflat : ∀ y ∈ E ∩ Metric.closedBall x₀ (R * r), |⟪y - x₀, ν⟫| ≤ δ_sl * r) :
    ∀ y' ∈ ((fun y ↦ r⁻¹ • (y - x₀)) '' E) ∩ Metric.closedBall 0 R, |⟪y', ν⟫| ≤ δ_sl := by
  rintro y' ⟨⟨y, hyE, rfl⟩, hyR⟩
  have hyB : y ∈ Metric.closedBall x₀ (R * r) := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le)] at hyR
    rw [Metric.mem_closedBall, dist_eq_norm]
    have := mul_le_mul_of_nonneg_left hyR hr.le
    rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul, mul_comm] at this
  have h1 := hflat y ⟨hyE, hyB⟩
  rw [real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.mpr hr)]
  exact (inv_mul_le_iff₀ hr).mpr (by linarith)

/-- Common subsequence extraction for contradiction arguments: from a diagonal sequence of locally
`(n, A)`-ADR measures with vanishing wide-shell energies, extract a global `(n, 4^n A)`-ADR limit
whose off-set Riesz field gradient vanishes identically on `E_infᶜ`. -/
private lemma extract_zeroGrad_adr_limit {A : ℝ}
    {μ : ℕ → Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hloc : ∀ j : ℕ, IsLocalADRMeasureWith n A ((j : ℝ) + 1) (μ j) (E j))
    (hen : ∀ j : ℕ,
      ∫⁻ w in wideShellSet (E j) 0 1 j j,
        ENNReal.ofReal (Metric.infDist w (E j) * ‖rieszFieldGrad n (μ j) w‖ ^ 2) ∂volume ≤
      ENNReal.ofReal (1 / ((j : ℝ) + 1))) :
    ∃ (φ : ℕ → ℕ) (μ_inf : Measure (EuclideanSpace ℝ (Fin (n + 1))))
      (E_inf : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      StrictMono φ ∧
      (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ E_inf ∧
      IsADRMeasureWith n ((4 : ℝ) ^ n * A) μ_inf E_inf ∧
      (∀ f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun j ↦ ∫ x, f x ∂μ (φ j)) atTop (𝓝 (∫ x, f x ∂μ_inf))) ∧
      (∀ ρ > 0, ∀ δ > 0, ∀ᶠ j in atTop,
        E_inf ∩ Metric.closedBall 0 ρ ⊆ Metric.thickening δ (E (φ j)) ∧
        E (φ j) ∩ Metric.closedBall 0 ρ ⊆ Metric.thickening δ E_inf) ∧
      (∀ z : EuclideanSpace ℝ (Fin (n + 1)),
        Tendsto (fun j ↦ Metric.infDist z (E (φ j))) atTop (𝓝 (Metric.infDist z E_inf))) ∧
      (∀ w ∈ E_infᶜ, rieszFieldGrad n μ_inf w = 0) := by
  have hR1 : ∀ j : ℕ, (1 : ℝ) ≤ (j : ℝ) + 1 := fun j ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hR_top : Tendsto (fun j : ℕ ↦ (j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  obtain ⟨φ, μ_inf, E_inf, hφ_mono, h0_inf, hADR_inf, hweak, hhaus, hinf⟩ :=
    exists_subseq_weak_adr_limit hR1 hR_top hloc
  have hC_pos : 0 < A := (hloc 0).C_pos
  have hμ_ug : ∀ j, HasUpperGrowth n ((2 : ℝ) ^ n * ((4 : ℝ) ^ n * A)) (μ (φ j)) := fun j ↦ by
    have h1 := (hloc (φ j)).hasUpperGrowth
    refine ⟨by positivity, fun x r hr ↦ (h1.2 x r hr).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hmul : (2 : ℝ) ^ n * A ≤ (2 : ℝ) ^ n * ((4 : ℝ) ^ n * A) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    exact mul_le_mul_of_nonneg_right hmul (pow_nonneg hr.le n)
  have hμ_inf_ug : HasUpperGrowth n ((2 : ℝ) ^ n * ((4 : ℝ) ^ n * A)) μ_inf :=
    hADR_inf.hasUpperGrowth
  have hzero_en : Tendsto (fun j ↦
      ∫⁻ w in wideShellSet (E (φ j)) 0 1 (φ j) (φ j),
        ENNReal.ofReal (Metric.infDist w (E (φ j)) *
          ‖rieszFieldGrad n (μ (φ j)) w‖ ^ 2) ∂volume) atTop (𝓝 0) := by
    have htop0 : Tendsto (fun j : ℕ ↦ ENNReal.ofReal (1 / (((φ j : ℕ) : ℝ) + 1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (h1.comp hφ_mono.tendsto_atTop)
      rw [ENNReal.ofReal_zero] at h2
      exact h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop0
      (fun _ ↦ bot_le) (fun j ↦ hen (φ j))
  have hH_zero : ∀ w ∈ E_infᶜ, rieszFieldGrad n μ_inf w = 0 :=
    rieszFieldGrad_eq_zero_of_tendsto_wideShell hμ_ug
      (fun j ↦ (hloc (φ j)).measure_compl) (fun j ↦ (hloc (φ j)).isClosed)
      hμ_inf_ug hADR_inf.isClosed h0_inf hADR_inf.measure_compl
      hweak hhaus hinf hφ_mono.tendsto_atTop hφ_mono.tendsto_atTop hzero_en
  exact ⟨φ, μ_inf, E_inf, hφ_mono, h0_inf, hADR_inf, hweak, hhaus, hinf, hH_zero⟩

/-- Transfer of the slab inequality `|⟪y, ν_j⟫| ≤ δ_sl` on `E_j ∩ closedBall 0 R₁` to the limit
`(E_inf, ν_inf)` on `E_inf ∩ closedBall 0 R₂` (`0 < R₂ < R₁`). -/
private lemma limit_slab_of_hausdorff {R₁ R₂ δ_sl : ℝ} (hR₂ : 0 < R₂) (hR₁₂ : R₂ < R₁)
    {E : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {E_inf : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hhaus : ∀ ρ > 0, ∀ δ > 0, ∀ᶠ j in atTop,
      E_inf ∩ Metric.closedBall 0 ρ ⊆ Metric.thickening δ (E j) ∧
      E j ∩ Metric.closedBall 0 ρ ⊆ Metric.thickening δ E_inf)
    {ν : ℕ → EuclideanSpace ℝ (Fin (n + 1))} {ν_inf : EuclideanSpace ℝ (Fin (n + 1))}
    (hν_norm : ∀ j, ‖ν j‖ = 1) (hν_lim : Tendsto ν atTop (𝓝 ν_inf))
    (hflat : ∀ j, ∀ y ∈ E j ∩ Metric.closedBall 0 R₁, |⟪y, ν j⟫| ≤ δ_sl) :
    ∀ y ∈ E_inf ∩ Metric.closedBall 0 R₂, |⟪y, ν_inf⟫| ≤ δ_sl := by
  have hν_inf_norm : ‖ν_inf‖ = 1 := by
    have hconst : Tendsto (fun j ↦ ‖ν j‖) atTop (𝓝 1) := by
      simp_rw [hν_norm]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hν_lim.norm hconst
  have hR₁ : 0 < R₁ := hR₂.trans hR₁₂
  intro y ⟨hyE, hyR₂⟩
  refine le_of_forall_pos_le_add fun τ hτ ↦ ?_
  have hδ_pos : 0 < min (R₁ - R₂) (τ / 4) := lt_min (sub_pos.mpr hR₁₂) (by positivity)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (hhaus R₂ hR₂ (min (R₁ - R₂) (τ / 4)) hδ_pos)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hν_lim (τ / (4 * R₁)) (by positivity)
  let j := max N₁ N₂
  have hsub := (hN₁ j (le_max_left _ _)).1
  have hν_cl := hN₂ j (le_max_right _ _)
  obtain ⟨w, hwE, hwy⟩ := Metric.mem_thickening_iff.mp (hsub ⟨hyE, hyR₂⟩)
  have hwR₁ : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R₁ := by
    rw [Metric.mem_closedBall, dist_zero_right] at hyR₂ ⊢
    have htri : ‖w‖ ≤ ‖y‖ + dist y w := by
      simpa [dist_eq_norm, norm_sub_rev] using norm_le_norm_add_norm_sub' w y
    linarith [min_le_left (R₁ - R₂) (τ / 4)]
  have hw_sl := hflat j w ⟨hwE, hwR₁⟩
  have hsplit : ⟪y, ν_inf⟫ = ⟪w, ν j⟫ + ⟪y - w, ν_inf⟫ + ⟪w, ν_inf - ν j⟫ := by
    rw [inner_sub_left, inner_sub_right]; ring
  rw [hsplit]
  have ha1 : |⟪y - w, ν_inf⟫| ≤ τ / 4 := by
    have hcs := abs_real_inner_le_norm (y - w) ν_inf
    rw [hν_inf_norm, mul_one, ← dist_eq_norm] at hcs
    exact hcs.trans (hwy.le.trans (min_le_right _ _))
  have ha2 : |⟪w, ν_inf - ν j⟫| ≤ R₁ * (τ / (4 * R₁)) := by
    have hcs := abs_real_inner_le_norm w (ν_inf - ν j)
    have hwn : ‖w‖ ≤ R₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hwR₁
    have hdn : ‖ν_inf - ν j‖ < τ / (4 * R₁) := by rwa [← dist_eq_norm, dist_comm]
    exact hcs.trans (mul_le_mul hwn hdn.le (norm_nonneg _) hR₁.le)
  have ha2' : |⟪w, ν_inf - ν j⟫| ≤ τ / 4 := by
    have hRτ : R₁ * (τ / (4 * R₁)) = τ / 4 := by field_simp [hR₁.ne']
    linarith
  have htri1 := abs_add_le (⟪w, ν j⟫ + ⟪y - w, ν_inf⟫) ⟪w, ν_inf - ν j⟫
  have htri2 := abs_add_le ⟪w, ν j⟫ ⟪y - w, ν_inf⟫
  linarith

/-- Uniform upper growth of a locally `(n, A)`-ADR measure relative to `(4^n * A)`. -/
private lemma hasUpperGrowth_of_localADR {A R_max : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hloc : IsLocalADRMeasureWith n A R_max μ E) :
    HasUpperGrowth n ((2 : ℝ) ^ n * ((4 : ℝ) ^ n * A)) μ := by
  have h1 := hloc.hasUpperGrowth
  have hA : 0 < A := hloc.C_pos
  refine ⟨by positivity, fun x r hr ↦ (h1.2 x r hr).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hmul : (2 : ℝ) ^ n * A ≤ (2 : ℝ) ^ n * ((4 : ℝ) ^ n * A) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  exact mul_le_mul_of_nonneg_right hmul (pow_nonneg hr.le n)

private lemma smul_mem_compl_of_slab {R h δ_sl : ℝ} (hh_nn : 0 ≤ h) (hhR : h ≤ R)
    (hδ_sl : δ_sl < h) {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {ν : EuclideanSpace ℝ (Fin (n + 1))} (hν : ‖ν‖ = 1)
    (hflat : ∀ y ∈ E ∩ Metric.closedBall 0 R, |⟪y, ν⟫| ≤ δ_sl) :
    (h • ν) ∈ Eᶜ ∧ ((-h) • ν) ∈ Eᶜ := by
  refine ⟨fun hE ↦ ?_, fun hE ↦ ?_⟩
  · have hfl := hflat _ ⟨hE, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hν,
        Real.norm_of_nonneg hh_nn, mul_one]; exact hhR⟩
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hν, one_pow, mul_one,
      abs_of_nonneg hh_nn] at hfl
    linarith
  · have hfl := hflat _ ⟨hE, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hν, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg hh_nn, mul_one]; exact hhR⟩
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hν, one_pow, mul_one] at hfl
    linarith [neg_abs_le (-h)]

/-- Identity `rieszDiff n μ (h • ν) ((-h) • ν) = -v_neg` in a slab. -/
private lemma rieszDiff_ref_eq_neg {C R h δ_sl : ℝ} (hh_nn : 0 ≤ h) (hhR : h ≤ R)
    (hδ_sl : δ_sl < h) {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hADR : IsADRMeasureWith n C μ E)
    {ν v_neg : EuclideanSpace ℝ (Fin (n + 1))} (hν : ‖ν‖ = 1)
    (hflat : ∀ y ∈ E ∩ Metric.closedBall 0 R, |⟪y, ν⟫| ≤ δ_sl)
    (hVneg : rieszDiff n μ ((-h) • ν) (h • ν) = v_neg) :
    (h • ν) ∈ Eᶜ ∧ ((-h) • ν) ∈ Eᶜ ∧ rieszDiff n μ (h • ν) ((-h) • ν) = -v_neg := by
  obtain ⟨hpos_Ec, hneg_Ec⟩ := smul_mem_compl_of_slab hh_nn hhR hδ_sl hν hflat
  obtain ⟨δ1, hδ1, h1_sub⟩ := Metric.isOpen_iff.mp hADR.isClosed.isOpen_compl _ hpos_Ec
  obtain ⟨δ2, hδ2, h2_sub⟩ := Metric.isOpen_iff.mp hADR.isClosed.isOpen_compl _ hneg_Ec
  have h01 := measure_mono_null ((Metric.ball_subset_ball (min_le_left δ1 δ2)).trans h1_sub)
    hADR.measure_compl
  have h02 := measure_mono_null ((Metric.ball_subset_ball (min_le_right δ1 δ2)).trans h2_sub)
    hADR.measure_compl
  have hsum := rieszDiff_add_rieszDiff hADR.hasUpperGrowth (lt_min hδ1 hδ2) h01 h02 h01
  rw [rieszDiff_self, hVneg] at hsum
  exact ⟨hpos_Ec, hneg_Ec, eq_neg_of_add_eq_zero_left hsum⟩

/-- Combined subsequence extraction for a locally ADR sequence with vanishing wide-shell energy
and unit slab normals `ν j`. -/
private lemma extract_zeroGrad_adr_limit_with_normal {A R₁ R₂ δ_sl : ℝ}
    (hR₂ : 0 < R₂) (hR₁₂ : R₂ < R₁)
    {μ : ℕ → Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {ν : ℕ → EuclideanSpace ℝ (Fin (n + 1))}
    (hloc : ∀ j : ℕ, IsLocalADRMeasureWith n A ((j : ℝ) + 1) (μ j) (E j))
    (hen : ∀ j : ℕ, ∫⁻ w in wideShellSet (E j) 0 1 j j,
      ENNReal.ofReal (Metric.infDist w (E j) * ‖rieszFieldGrad n (μ j) w‖ ^ 2) ∂volume ≤
        ENNReal.ofReal (1 / ((j : ℝ) + 1)))
    (hν_norm : ∀ j, ‖ν j‖ = 1)
    (hflat : ∀ j, ∀ y ∈ E j ∩ Metric.closedBall 0 R₁, |⟪y, ν j⟫| ≤ δ_sl) :
    ∃ (θ : ℕ → ℕ) (μ_inf : Measure (EuclideanSpace ℝ (Fin (n + 1))))
      (E_inf : Set (EuclideanSpace ℝ (Fin (n + 1)))) (ν_inf : EuclideanSpace ℝ (Fin (n + 1))),
      StrictMono θ ∧ (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ E_inf ∧
      IsADRMeasureWith n ((4 : ℝ) ^ n * A) μ_inf E_inf ∧
      (∀ f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun j ↦ ∫ x, f x ∂μ (θ j)) atTop (𝓝 (∫ x, f x ∂μ_inf))) ∧
      (∀ ρ > 0, ∀ δ > 0, ∀ᶠ j in atTop,
        E_inf ∩ Metric.closedBall 0 ρ ⊆ Metric.thickening δ (E (θ j)) ∧
        E (θ j) ∩ Metric.closedBall 0 ρ ⊆ Metric.thickening δ E_inf) ∧
      (∀ z : EuclideanSpace ℝ (Fin (n + 1)),
        Tendsto (fun j ↦ Metric.infDist z (E (θ j))) atTop (𝓝 (Metric.infDist z E_inf))) ∧
      (∀ w ∈ E_infᶜ, rieszFieldGrad n μ_inf w = 0) ∧
      ‖ν_inf‖ = 1 ∧ Tendsto (fun j ↦ ν (θ j)) atTop (𝓝 ν_inf) ∧
      (∀ y ∈ E_inf ∩ Metric.closedBall 0 R₂, |⟪y, ν_inf⟫| ≤ δ_sl) := by
  obtain ⟨φ, μ_inf, E_inf, hφ_mono, h0_inf, hADR_inf, hweak0, hhaus0, hinf0, hH_zero⟩ :=
    extract_zeroGrad_adr_limit hloc hen
  have hmem : ∀ j, ν (φ j) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := fun j ↦ by
    rw [Metric.mem_sphere, dist_zero_right]; exact hν_norm (φ j)
  obtain ⟨ν_inf, hν_inf_mem, ψ, hψ_mono, hν_lim⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).tendsto_subseq hmem
  have hν_inf : ‖ν_inf‖ = 1 := by rwa [Metric.mem_sphere, dist_zero_right] at hν_inf_mem
  have hhaus : ∀ ρ > 0, ∀ δ > 0, ∀ᶠ j in atTop,
      E_inf ∩ Metric.closedBall 0 ρ ⊆ Metric.thickening δ (E (φ (ψ j))) ∧
      E (φ (ψ j)) ∩ Metric.closedBall 0 ρ ⊆ Metric.thickening δ E_inf :=
    fun ρ hρ δ hδ ↦ hψ_mono.tendsto_atTop.eventually (hhaus0 ρ hρ δ hδ)
  exact ⟨φ ∘ ψ, μ_inf, E_inf, ν_inf, hφ_mono.comp hψ_mono, h0_inf, hADR_inf,
    fun f hf hcs ↦ (hweak0 f hf hcs).comp hψ_mono.tendsto_atTop, hhaus,
    fun z ↦ (hinf0 z).comp hψ_mono.tendsto_atTop, hH_zero, hν_inf, hν_lim,
    limit_slab_of_hausdorff hR₂ hR₁₂ hhaus (fun j ↦ hν_norm (φ (ψ j))) hν_lim
      (fun j ↦ hflat (φ (ψ j)))⟩

section CompactnessConstancyMonotonicity

/-- Helper for Theorem 1: uniform positive-cap constancy along a convergent ADR sequence. -/
private lemma eventually_posCap_constancy {A R_cap R_ball h δ_sl δ ρ : ℝ}
    (hR_cap : R_cap < R_ball) (hδ : 0 < δ) (hρ : 0 < ρ)
    {μ : ℕ → Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : ∀ j, HasUpperGrowth n A (μ j)) (hcompl : ∀ j, μ j (E j)ᶜ = 0)
    {μ_inf : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E_inf : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ_inf : HasUpperGrowth n A μ_inf) (hE_closed : IsClosed E_inf)
    (hcompl_inf : μ_inf E_infᶜ = 0)
    (hweak : ∀ f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun j ↦ ∫ x, f x ∂μ j) atTop (𝓝 (∫ x, f x ∂μ_inf)))
    (hhaus : ∀ ρ' > 0, ∀ δ' > 0, ∀ᶠ j in atTop,
      E_inf ∩ Metric.closedBall 0 ρ' ⊆ Metric.thickening δ' (E j) ∧
      E j ∩ Metric.closedBall 0 ρ' ⊆ Metric.thickening δ' E_inf)
    {ν : ℕ → EuclideanSpace ℝ (Fin (n + 1))} {ν_inf : EuclideanSpace ℝ (Fin (n + 1))}
    (hν_lim : Tendsto ν atTop (𝓝 ν_inf))
    (hflat_inf : ∀ y ∈ E_inf ∩ Metric.closedBall 0 R_ball, |⟪y, ν_inf⟫| ≤ δ_sl)
    (hpos_Ec : (h • ν_inf) ∈ E_infᶜ)
    (hVpos : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R_ball ∩
      {y | δ_sl < ⟪y, ν_inf⟫}, rieszDiff n μ_inf x (h • ν_inf) = 0) :
    ∀ᶠ j in atTop, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R_cap,
      δ_sl + ρ ≤ ⟪x, ν j⟫ → ‖rieszDiff n (μ j) x (h • ν j)‖ ≤ δ := by
  by_contra hnot
  obtain ⟨θ, hθ_mono, hθ⟩ := Filter.extraction_of_frequently_atTop (Filter.not_eventually.mp hnot)
  have hθ' : ∀ k, ∃ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R_cap,
      δ_sl + ρ ≤ ⟪x, ν (θ k)⟫ ∧
      δ < ‖rieszDiff n (μ (θ k)) x (h • ν (θ k))‖ := fun k ↦ by
    have hk := hθ k; push Not at hk; exact hk
  choose x hxR hxin hxgt using hθ'
  obtain ⟨x_inf, hx_infR, η', hη'_mono, hx_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R_cap).tendsto_subseq hxR
  have hsub_top : Tendsto (fun k ↦ θ (η' k)) atTop atTop :=
    hθ_mono.tendsto_atTop.comp hη'_mono.tendsto_atTop
  have hx_in_inf : δ_sl + ρ ≤ ⟪x_inf, ν_inf⟫ :=
    ge_of_tendsto (hx_lim.inner (𝕜 := ℝ) (hν_lim.comp hsub_top))
      (Eventually.of_forall fun k ↦ hxin (η' k))
  have hx_Bpos : x_inf ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R_ball ∩
      {y | δ_sl < ⟪y, ν_inf⟫} :=
    ⟨Metric.closedBall_subset_ball hR_cap hx_infR,
      by change δ_sl < ⟪x_inf, ν_inf⟫; linarith⟩
  have hx_Ec : x_inf ∈ E_infᶜ := fun hxE ↦ by
    have hfl := hflat_inf x_inf ⟨hxE, Metric.ball_subset_closedBall hx_Bpos.1⟩
    linarith [le_abs_self ⟪x_inf, ν_inf⟫]
  have hdiff_lim : Tendsto (fun k ↦
      rieszDiff n (μ (θ (η' k))) (x (η' k)) (h • ν (θ (η' k))))
      atTop (𝓝 (rieszDiff n μ_inf x_inf (h • ν_inf))) :=
    tendsto_rieszDiff_of_weak_adr_limit (fun k ↦ hμ (θ (η' k))) (fun k ↦ hcompl (θ (η' k)))
      hμ_inf hE_closed hcompl_inf
      (fun f hf hcs ↦ (hweak f hf hcs).comp hsub_top)
      (fun ρ' hρ' δ' hδ' ↦ hsub_top.eventually (hhaus ρ' hρ' δ' hδ'))
      hx_Ec hpos_Ec hx_lim (tendsto_const_nhds.smul (hν_lim.comp hsub_top))
  rw [hVpos x_inf hx_Bpos] at hdiff_lim
  have hge : δ ≤ ‖(0 : EuclideanSpace ℝ (Fin (n + 1)))‖ :=
    ge_of_tendsto hdiff_lim.norm (Eventually.of_forall fun k ↦ (hxgt (η' k)).le)
  rw [norm_zero] at hge; linarith

/-- Helper for Theorem 1: uniform negative-cap constancy along a convergent ADR sequence. -/
private lemma eventually_negCap_constancy {C_lim R_cap R_ball h δ_sl δ ρ : ℝ}
    (hR_cap : R_cap < R_ball) (hδ : 0 < δ) (hρ : 0 < ρ)
    {μ : ℕ → Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : ∀ j, HasUpperGrowth n ((2 : ℝ) ^ n * C_lim) (μ j)) (hcompl : ∀ j, μ j (E j)ᶜ = 0)
    {μ_inf : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E_inf : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hADR_inf : IsADRMeasureWith n C_lim μ_inf E_inf)
    (hweak : ∀ f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun j ↦ ∫ x, f x ∂μ j) atTop (𝓝 (∫ x, f x ∂μ_inf)))
    (hhaus : ∀ ρ' > 0, ∀ δ' > 0, ∀ᶠ j in atTop,
      E_inf ∩ Metric.closedBall 0 ρ' ⊆ Metric.thickening δ' (E j) ∧
      E j ∩ Metric.closedBall 0 ρ' ⊆ Metric.thickening δ' E_inf)
    {ν : ℕ → EuclideanSpace ℝ (Fin (n + 1))} {ν_inf v_neg : EuclideanSpace ℝ (Fin (n + 1))}
    (hν_lim : Tendsto ν atTop (𝓝 ν_inf))
    (hflat_inf : ∀ y ∈ E_inf ∩ Metric.closedBall 0 R_ball, |⟪y, ν_inf⟫| ≤ δ_sl)
    (hpos_Ec : (h • ν_inf) ∈ E_infᶜ) (hneg_Ec : ((-h) • ν_inf) ∈ E_infᶜ)
    (hw_inf_eq : rieszDiff n μ_inf (h • ν_inf) ((-h) • ν_inf) = -v_neg)
    (hVneg : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R_ball ∩
      {y | ⟪y, ν_inf⟫ < -δ_sl}, rieszDiff n μ_inf x (h • ν_inf) = v_neg) :
    ∀ᶠ j in atTop, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R_cap,
      ⟪x, ν j⟫ ≤ -(δ_sl + ρ) → ‖rieszDiff n (μ j) x ((-h) • ν j)‖ ≤ δ := by
  by_contra hnot
  obtain ⟨θ, hθ_mono, hθ⟩ := Filter.extraction_of_frequently_atTop (Filter.not_eventually.mp hnot)
  have hθ' : ∀ k, ∃ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R_cap,
      ⟪x, ν (θ k)⟫ ≤ -(δ_sl + ρ) ∧
      δ < ‖rieszDiff n (μ (θ k)) x ((-h) • ν (θ k))‖ := fun k ↦ by
    have hk := hθ k; push Not at hk; exact hk
  choose x hxR hxin hxgt using hθ'
  obtain ⟨x_inf, hx_infR, η', hη'_mono, hx_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R_cap).tendsto_subseq hxR
  have hsub_top : Tendsto (fun k ↦ θ (η' k)) atTop atTop :=
    hθ_mono.tendsto_atTop.comp hη'_mono.tendsto_atTop
  have hx_in_inf : ⟪x_inf, ν_inf⟫ ≤ -(δ_sl + ρ) :=
    le_of_tendsto (hx_lim.inner (𝕜 := ℝ) (hν_lim.comp hsub_top))
      (Eventually.of_forall fun k ↦ hxin (η' k))
  have hx_Bneg : x_inf ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R_ball ∩
      {y | ⟪y, ν_inf⟫ < -δ_sl} :=
    ⟨Metric.closedBall_subset_ball hR_cap hx_infR,
      by change ⟪x_inf, ν_inf⟫ < -δ_sl; linarith⟩
  have hx_Ec : x_inf ∈ E_infᶜ := fun hxE ↦ by
    have hfl := hflat_inf x_inf ⟨hxE, Metric.ball_subset_closedBall hx_Bneg.1⟩
    linarith [neg_abs_le ⟪x_inf, ν_inf⟫]
  have hdiff_zero : rieszDiff n μ_inf x_inf ((-h) • ν_inf) = 0 := by
    obtain ⟨δ1, hδ1, h1_sub⟩ := Metric.isOpen_iff.mp hADR_inf.isClosed.isOpen_compl _ hx_Ec
    obtain ⟨δ2, hδ2, h2_sub⟩ := Metric.isOpen_iff.mp hADR_inf.isClosed.isOpen_compl _ hpos_Ec
    obtain ⟨δ3, hδ3, h3_sub⟩ := Metric.isOpen_iff.mp hADR_inf.isClosed.isOpen_compl _ hneg_Ec
    set δm := min δ1 (min δ2 δ3)
    have hδm : 0 < δm := lt_min hδ1 (lt_min hδ2 hδ3)
    have hsum := rieszDiff_add_rieszDiff hADR_inf.hasUpperGrowth hδm
      (measure_mono_null ((Metric.ball_subset_ball (min_le_left _ _)).trans h1_sub)
        hADR_inf.measure_compl)
      (measure_mono_null ((Metric.ball_subset_ball
        ((min_le_right _ _).trans (min_le_left _ _))).trans h2_sub) hADR_inf.measure_compl)
      (measure_mono_null ((Metric.ball_subset_ball
        ((min_le_right _ _).trans (min_le_right _ _))).trans h3_sub) hADR_inf.measure_compl)
    rw [hVneg x_inf hx_Bneg, hw_inf_eq, add_neg_cancel] at hsum
    exact hsum.symm
  have hdiff_lim : Tendsto (fun k ↦
      rieszDiff n (μ (θ (η' k))) (x (η' k)) ((-h) • ν (θ (η' k))))
      atTop (𝓝 (rieszDiff n μ_inf x_inf ((-h) • ν_inf))) :=
    tendsto_rieszDiff_of_weak_adr_limit (fun k ↦ hμ (θ (η' k))) (fun k ↦ hcompl (θ (η' k)))
      hADR_inf.hasUpperGrowth hADR_inf.isClosed hADR_inf.measure_compl
      (fun f hf hcs ↦ (hweak f hf hcs).comp hsub_top)
      (fun ρ' hρ' δ' hδ' ↦ hsub_top.eventually (hhaus ρ' hρ' δ' hδ'))
      hx_Ec hneg_Ec hx_lim (tendsto_const_nhds.smul (hν_lim.comp hsub_top))
  rw [hdiff_zero] at hdiff_lim
  have hge : δ ≤ ‖(0 : EuclideanSpace ℝ (Fin (n + 1)))‖ :=
    ge_of_tendsto hdiff_lim.norm (Eventually.of_forall fun k ↦ (hxgt (η' k)).le)
  rw [norm_zero] at hge; linarith

/-- Helper for Theorem 1: uniform monotonicity on `closedBall 0 R_mono` along a convergent
sequence. -/
private lemma eventually_slab_monotonicity {A R_mono R_ball h δ ρ : ℝ}
    (hR_mono : R_mono < R_ball) (hδ : 0 < δ) (hρ : 0 < ρ)
    {μ : ℕ → Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : ∀ j, HasUpperGrowth n A (μ j)) (hcompl : ∀ j, μ j (E j)ᶜ = 0)
    {μ_inf : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E_inf : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ_inf : HasUpperGrowth n A μ_inf) (hE_closed : IsClosed E_inf)
    (hcompl_inf : μ_inf E_infᶜ = 0)
    (hweak : ∀ f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun j ↦ ∫ x, f x ∂μ j) atTop (𝓝 (∫ x, f x ∂μ_inf)))
    (hhaus : ∀ ρ' > 0, ∀ δ' > 0, ∀ᶠ j in atTop,
      E_inf ∩ Metric.closedBall 0 ρ' ⊆ Metric.thickening δ' (E j) ∧
      E j ∩ Metric.closedBall 0 ρ' ⊆ Metric.thickening δ' E_inf)
    (hinf : ∀ z : EuclideanSpace ℝ (Fin (n + 1)),
      Tendsto (fun j ↦ Metric.infDist z (E j)) atTop (𝓝 (Metric.infDist z E_inf)))
    {ν : ℕ → EuclideanSpace ℝ (Fin (n + 1))} {w_inf : EuclideanSpace ℝ (Fin (n + 1))}
    (hw_lim : Tendsto (fun j ↦
      rieszDiff n (μ j) (h • ν j) ((-h) • ν j)) atTop (𝓝 w_inf))
    (hmono_inf : ∀ p₁ ∈ E_infᶜ ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R_ball,
      ∀ p₂ ∈ E_infᶜ ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R_ball,
        ‖rieszDiff n μ_inf p₁ p₂‖ ≤ ‖w_inf‖) :
    ∀ᶠ j in atTop,
      ∀ p₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R_mono,
        ρ ≤ Metric.infDist p₁ (E j) →
        ∀ p₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R_mono,
          ρ ≤ Metric.infDist p₂ (E j) →
          ‖rieszDiff n (μ j) p₁ p₂‖ ≤
            ‖rieszDiff n (μ j) (h • ν j) ((-h) • ν j)‖ + δ := by
  by_contra hnot
  obtain ⟨θ, hθ_mono, hθ⟩ := Filter.extraction_of_frequently_atTop (Filter.not_eventually.mp hnot)
  have hθ' : ∀ k, ∃ p₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R_mono,
      ρ ≤ Metric.infDist p₁ (E (θ k)) ∧
      ∃ p₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R_mono,
        ρ ≤ Metric.infDist p₂ (E (θ k)) ∧
        ‖rieszDiff n (μ (θ k)) (h • ν (θ k)) ((-h) • ν (θ k))‖ + δ <
          ‖rieszDiff n (μ (θ k)) p₁ p₂‖ := fun k ↦ by
    have hk := hθ k; push Not at hk; exact hk
  choose p₁ hp₁R hp₁_inf p₂ hp₂R hp₂_inf hpgt using hθ'
  obtain ⟨q₁, hq₁R, η₁, hη₁_mono, hp₁_lim0⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R_mono).tendsto_subseq hp₁R
  obtain ⟨q₂, hq₂R, η₂, hη₂_mono, hp₂_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R_mono).tendsto_subseq
      (fun k ↦ hp₂R (η₁ k))
  let η' : ℕ → ℕ := fun k ↦ η₁ (η₂ k)
  have hp₁_lim : Tendsto (fun k ↦ p₁ (η' k)) atTop (𝓝 q₁) := hp₁_lim0.comp hη₂_mono.tendsto_atTop
  have hsub_top : Tendsto (fun k ↦ θ (η' k)) atTop atTop :=
    hθ_mono.tendsto_atTop.comp (hη₁_mono.tendsto_atTop.comp hη₂_mono.tendsto_atTop)
  have hq₁_inf : ρ ≤ Metric.infDist q₁ E_inf :=
    ge_of_tendsto (tendsto_infDist_moving (fun z ↦ (hinf z).comp hsub_top) hp₁_lim)
      (Eventually.of_forall fun k ↦ hp₁_inf (η' k))
  have hq₂_inf : ρ ≤ Metric.infDist q₂ E_inf :=
    ge_of_tendsto (tendsto_infDist_moving (fun z ↦ (hinf z).comp hsub_top) hp₂_lim)
      (Eventually.of_forall fun k ↦ hp₂_inf (η' k))
  have hq₁_Ec : q₁ ∈ E_infᶜ := fun hE ↦ by
    rw [Metric.infDist_zero_of_mem hE] at hq₁_inf; linarith
  have hq₂_Ec : q₂ ∈ E_infᶜ := fun hE ↦ by
    rw [Metric.infDist_zero_of_mem hE] at hq₂_inf; linarith
  have hdiff_lim : Tendsto (fun k ↦ rieszDiff n (μ (θ (η' k))) (p₁ (η' k)) (p₂ (η' k)))
      atTop (𝓝 (rieszDiff n μ_inf q₁ q₂)) :=
    tendsto_rieszDiff_of_weak_adr_limit (fun k ↦ hμ (θ (η' k))) (fun k ↦ hcompl (θ (η' k)))
      hμ_inf hE_closed hcompl_inf
      (fun f hf hcs ↦ (hweak f hf hcs).comp hsub_top)
      (fun ρ' hρ' δ' hδ' ↦ hsub_top.eventually (hhaus ρ' hρ' δ' hδ'))
      hq₁_Ec hq₂_Ec hp₁_lim hp₂_lim
  have hrhs_lim : Tendsto (fun k ↦
      ‖rieszDiff n (μ (θ (η' k))) (h • ν (θ (η' k)))
        ((-h) • ν (θ (η' k)))‖ + δ) atTop (𝓝 (‖w_inf‖ + δ)) :=
    (hw_lim.comp hsub_top).norm.add tendsto_const_nhds
  have hge : 0 ≤ ‖rieszDiff n μ_inf q₁ q₂‖ - (‖w_inf‖ + δ) :=
    ge_of_tendsto (hdiff_lim.norm.sub hrhs_lim)
      (Eventually.of_forall fun k ↦ sub_nonneg.mpr (hpgt (η' k)).le)
  have hle := hmono_inf q₁ ⟨hq₁_Ec, Metric.closedBall_subset_ball hR_mono hq₁R⟩
    q₂ ⟨hq₂_Ec, Metric.closedBall_subset_ball hR_mono hq₂R⟩
  linarith

/-- **Quantitative compactness transfer (Theorem 1 — slab constancy, jump bounds, normal alignment,
and monotonicity)**: for locally `(n, A)`-ADR measures in a `10 * ε`-slab on `closedBall 0 81`
with sufficiently small wide-shell Riesz gradient energy, `rieszDiff` is `δ`-constant on both
`±`-caps of `closedBall 0 79`, the jump `w = rieszDiff (50 • ν) (-50 • ν)` satisfies the two-sided
jump and alignment bounds up to `δ`, and `‖rieszDiff p₁ p₂‖ ≤ ‖w‖ + δ` holds for all
`p₁, p₂ ∈ closedBall 0 19` at distance `≥ ρ` from `E`. -/
theorem compactness_slab_constancy_and_monotonicity {A ε δ ρ : ℝ}
    (hn : 1 ≤ n) (hA : 0 < A)
    (hε_pos : 0 < ε)
    (hε_le : ε ≤ min (1 / 100) (slabHalfWidthBound n ((4 : ℝ) ^ n * A) 20 50 1 / 10))
    (hδ : 0 < δ) (hρ : 0 < ρ) :
    ∃ (L M : ℕ) (R_max η : ℝ), 0 < R_max ∧ 0 < η ∧
      ∀ ⦃μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))⦄
        ⦃E : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄,
        IsLocalADRMeasureWith n A R_max μ E →
        (∫⁻ w in wideShellSet E 0 1 L M,
          ENNReal.ofReal (Metric.infDist w E * ‖rieszFieldGrad n μ w‖ ^ 2) ∂volume) ≤
            ENNReal.ofReal η →
        ∀ ⦃ν : EuclideanSpace ℝ (Fin (n + 1))⦄, ‖ν‖ = 1 →
          (∀ y ∈ E ∩ Metric.closedBall 0 81, |⟪y, ν⟫| ≤ 10 * ε) →
          let z_pos : EuclideanSpace ℝ (Fin (n + 1)) := (50 : ℝ) • ν
          let z_neg : EuclideanSpace ℝ (Fin (n + 1)) := (-(50 : ℝ)) • ν
          let w : EuclideanSpace ℝ (Fin (n + 1)) := rieszDiff n μ z_pos z_neg
          (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 79,
            10 * ε + ρ ≤ ⟪x, ν⟫ → ‖rieszDiff n μ x z_pos‖ ≤ δ) ∧
          (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 79,
            ⟪x, ν⟫ ≤ -(10 * ε + ρ) → ‖rieszDiff n μ x z_neg‖ ≤ δ) ∧
          slabJumpLowerBound n ((4 : ℝ) ^ n * A) - δ ≤ ⟪w, ν⟫ ∧
          ‖w‖ ≤ slabJumpUpperBound n ((4 : ℝ) ^ n * A) 20 50 1 + δ ∧
          ‖‖w‖⁻¹ • w - ν‖ ≤ (4 / 5) * ε + δ ∧
          (∀ p₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 19,
            ρ ≤ Metric.infDist p₁ E →
            ∀ p₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 19,
              ρ ≤ Metric.infDist p₂ E →
              ‖rieszDiff n μ p₁ p₂‖ ≤ ‖w‖ + δ) := by
  by_contra hno
  have hex : ∀ j : ℕ, ∃ (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
      (E : Set (EuclideanSpace ℝ (Fin (n + 1)))) (ν : EuclideanSpace ℝ (Fin (n + 1))),
      IsLocalADRMeasureWith n A ((j : ℝ) + 1) μ E ∧
      (∫⁻ w in wideShellSet E 0 1 j j,
        ENNReal.ofReal (Metric.infDist w E * ‖rieszFieldGrad n μ w‖ ^ 2) ∂volume) ≤
          ENNReal.ofReal (1 / ((j : ℝ) + 1)) ∧
      ‖ν‖ = 1 ∧ (∀ y ∈ E ∩ Metric.closedBall 0 81, |⟪y, ν⟫| ≤ 10 * ε) ∧
      ¬ ((∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 79,
          10 * ε + ρ ≤ ⟪x, ν⟫ → ‖rieszDiff n μ x ((50 : ℝ) • ν)‖ ≤ δ) ∧
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 79,
          ⟪x, ν⟫ ≤ -(10 * ε + ρ) → ‖rieszDiff n μ x ((-(50 : ℝ)) • ν)‖ ≤ δ) ∧
        slabJumpLowerBound n ((4 : ℝ) ^ n * A) - δ ≤
          ⟪rieszDiff n μ ((50 : ℝ) • ν) ((-(50 : ℝ)) • ν), ν⟫ ∧
        ‖rieszDiff n μ ((50 : ℝ) • ν) ((-(50 : ℝ)) • ν)‖ ≤
          slabJumpUpperBound n ((4 : ℝ) ^ n * A) 20 50 1 + δ ∧
        ‖‖rieszDiff n μ ((50 : ℝ) • ν) ((-(50 : ℝ)) • ν)‖⁻¹ •
          rieszDiff n μ ((50 : ℝ) • ν) ((-(50 : ℝ)) • ν) - ν‖ ≤ (4 / 5) * ε + δ ∧
        (∀ p₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 19,
          ρ ≤ Metric.infDist p₁ E →
          ∀ p₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 19,
            ρ ≤ Metric.infDist p₂ E →
            ‖rieszDiff n μ p₁ p₂‖ ≤ ‖rieszDiff n μ ((50 : ℝ) • ν) ((-(50 : ℝ)) • ν)‖ + δ)) := by
    intro j
    by_contra hall
    exact hno ⟨j, j, (j : ℝ) + 1, 1 / ((j : ℝ) + 1), by positivity, by positivity,
      fun μ E hloc hen ν hν hfl ↦ by_contra fun hbad ↦ hall ⟨μ, E, ν, hloc, hen, hν, hfl, hbad⟩⟩
  choose μ E ν hloc hen hν_norm hflat hfail using hex
  obtain ⟨θ, μ_inf, E_inf, ν_inf, _, h0_inf, hADR_inf, hweak, hhaus, hinf, hH_zero,
      hν_inf, hν_lim, hflat_inf⟩ :=
    extract_zeroGrad_adr_limit_with_normal (by norm_num : (0 : ℝ) < 80)
      (by norm_num : (80 : ℝ) < 81) hloc hen hν_norm hflat
  have hμ_ug : ∀ j, HasUpperGrowth n ((2 : ℝ) ^ n * ((4 : ℝ) ^ n * A)) (μ (θ j)) :=
    fun j ↦ hasUpperGrowth_of_localADR (hloc (θ j))
  have hcompl' : ∀ j, μ (θ j) (E (θ j))ᶜ = 0 := fun j ↦ (hloc (θ j)).measure_compl
  have hA_lim : 0 < (4 : ℝ) ^ n * A := mul_pos (by positivity) hA
  have hε_100 : ε ≤ 1 / 100 := hε_le.trans (min_le_left _ _)
  have hh_le : 10 * ε ≤ slabHalfWidthBound n ((4 : ℝ) ^ n * A) 20 50 1 := by
    linarith [hε_le.trans (min_le_right _ _)]
  obtain ⟨v_neg, c_neg, hVpos, hΨpos, hVneg, hΨneg, hjump_lo, hw_up, halign', hoffset'⟩ :=
    slab_constancy_and_jump_bounds hn hA_lim hADR_inf h0_inf hH_zero hν_inf
      (by norm_num : (0 : ℝ) < 20) one_pos (by norm_num : 2 * (1 : ℝ) ≤ 80)
      (by linarith : 10 * ε + 20 ≤ 50) (by norm_num : (50 : ℝ) + 20 ≤ 80) (by positivity)
      hh_le hflat_inf
  have halign : ‖‖-v_neg‖⁻¹ • (-v_neg) - ν_inf‖ ≤ (4 / 5) * ε :=
    halign'.trans (by rw [div_le_iff₀ (by linarith)]; nlinarith)
  have hoffset : |c_neg / ‖-v_neg‖| ≤ 12 * ε := by
    have hα_nn : 0 ≤ 2 * (10 * ε) / (80 - 10 * ε) := div_nonneg (by positivity) (by linarith)
    have hα_le : 2 * (10 * ε) / (80 - 10 * ε) ≤ 1 / 100 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hden_ge : (5 / 6 : ℝ) ≤ 1 - (2 * (10 * ε) / (80 - 10 * ε)) ^ 2 / 2 := by nlinarith
    exact hoffset'.trans (by rw [div_le_iff₀ (by linarith)]; nlinarith)
  have hw_pos : 0 < ‖-v_neg‖ := by
    have h1 := slabJumpLowerBound_pos (n := n) hA_lim
    have hcs := real_inner_le_norm (-v_neg) ν_inf
    rw [hν_inf, mul_one] at hcs; linarith
  have h50neg_mem : (-(50 : ℝ)) • ν_inf ∈
      Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 80 ∩ {y | ⟪y, ν_inf⟫ < -(10 * ε)} := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, hν_inf, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (by norm_num)]; norm_num
    · change ⟪(-(50 : ℝ)) • ν_inf, ν_inf⟫ < -(10 * ε)
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hν_inf]; linarith
  obtain ⟨h50pos_Ec, h50neg_Ec, hw_inf_eq⟩ :=
    rieszDiff_ref_eq_neg (by norm_num : (0 : ℝ) ≤ 50) (by norm_num : (50 : ℝ) ≤ 80)
      (by linarith : 10 * ε < 50) hADR_inf hν_inf hflat_inf (hVneg _ h50neg_mem)
  obtain ⟨hmono_inf, _, _⟩ := slab_monotonicity_and_drop hn hADR_inf hH_zero hν_inf hε_pos
    hε_100 hflat_inf (fun x hxB hxgt ↦ hVpos x ⟨hxB, hxgt⟩) hΨpos
    (fun x hxB hxlt ↦ hVneg x ⟨hxB, hxlt⟩) hΨneg hw_pos halign hoffset
  have hw_lim : Tendsto (fun j ↦
      rieszDiff n (μ (θ j)) ((50 : ℝ) • ν (θ j)) ((-(50 : ℝ)) • ν (θ j))) atTop (𝓝 (-v_neg)) := by
    rw [← hw_inf_eq]
    exact tendsto_rieszDiff_of_weak_adr_limit hμ_ug hcompl'
      hADR_inf.hasUpperGrowth hADR_inf.isClosed hADR_inf.measure_compl hweak hhaus
      h50pos_Ec h50neg_Ec (tendsto_const_nhds.smul hν_lim) (tendsto_const_nhds.smul hν_lim)
  have hev1 := eventually_posCap_constancy (by norm_num : (79 : ℝ) < 80) hδ hρ hμ_ug hcompl'
    hADR_inf.hasUpperGrowth hADR_inf.isClosed hADR_inf.measure_compl hweak hhaus hν_lim hflat_inf
    h50pos_Ec hVpos
  have hev2 := eventually_negCap_constancy (by norm_num : (79 : ℝ) < 80) hδ hρ hμ_ug hcompl'
    hADR_inf hweak hhaus hν_lim hflat_inf h50pos_Ec h50neg_Ec hw_inf_eq hVneg
  have hev3 : ∀ᶠ j in atTop, slabJumpLowerBound n ((4 : ℝ) ^ n * A) - δ ≤
      ⟪rieszDiff n (μ (θ j)) ((50 : ℝ) • ν (θ j)) ((-(50 : ℝ)) • ν (θ j)), ν (θ j)⟫ :=
    ((hw_lim.inner (𝕜 := ℝ) hν_lim).eventually (Ioi_mem_nhds (by linarith))).mono fun _ h ↦ h.le
  have hev4 : ∀ᶠ j in atTop, ‖rieszDiff n (μ (θ j)) ((50 : ℝ) • ν (θ j)) ((-(50 : ℝ)) • ν (θ j))‖ ≤
      slabJumpUpperBound n ((4 : ℝ) ^ n * A) 20 50 1 + δ :=
    (hw_lim.norm.eventually (Iio_mem_nhds (by linarith))).mono fun _ h ↦ h.le
  have hev5 : ∀ᶠ j in atTop,
      ‖‖rieszDiff n (μ (θ j)) ((50 : ℝ) • ν (θ j)) ((-(50 : ℝ)) • ν (θ j))‖⁻¹ •
        rieszDiff n (μ (θ j)) ((50 : ℝ) • ν (θ j)) ((-(50 : ℝ)) • ν (θ j)) - ν (θ j)‖ ≤
        (4 / 5) * ε + δ := by
    have hunit : Tendsto (fun j ↦
        ‖rieszDiff n (μ (θ j)) ((50 : ℝ) • ν (θ j)) ((-(50 : ℝ)) • ν (θ j))‖⁻¹ •
          rieszDiff n (μ (θ j)) ((50 : ℝ) • ν (θ j)) ((-(50 : ℝ)) • ν (θ j)) - ν (θ j))
        atTop (𝓝 (‖-v_neg‖⁻¹ • (-v_neg) - ν_inf)) :=
      ((hw_lim.norm.inv₀ hw_pos.ne').smul hw_lim).sub hν_lim
    exact (hunit.norm.eventually (Iio_mem_nhds (by linarith))).mono fun _ h ↦ h.le
  have hev6 := eventually_slab_monotonicity (by norm_num : (19 : ℝ) < 20) hδ hρ hμ_ug hcompl'
    hADR_inf.hasUpperGrowth hADR_inf.isClosed hADR_inf.measure_compl hweak hhaus hinf hw_lim
    hmono_inf
  obtain ⟨j, hj1, hj2, hj3, hj4, hj5, hj6⟩ :=
    (hev1.and (hev2.and (hev3.and (hev4.and (hev5.and hev6))))).exists
  exact hfail (θ j) ⟨hj1, hj2, hj3, hj4, hj5, hj6⟩

/-- Original-scale wrapper for `compactness_slab_constancy_and_monotonicity` on an
`(n, C)`-AD-regular set `E`. -/
theorem slab_constancy_and_monotonicity_of_wideShellEnergy {C ε δ ρ : ℝ}
    (hn : 1 ≤ n) (hC : 0 < C)
    (hε_pos : 0 < ε)
    (hε_le : ε ≤ min (1 / 100)
      (slabHalfWidthBound n ((4 : ℝ) ^ n * ((5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C)) 20 50 1 / 10))
    (hδ : 0 < δ) (hρ : 0 < ρ) :
    ∃ (L M : ℕ) (R_max η : ℝ), 0 < R_max ∧ 0 < η ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄, IsADRegularSetWith n C E →
        ∀ ⦃x₀ : EuclideanSpace ℝ (Fin (n + 1))⦄, x₀ ∈ E →
        ∀ ⦃r : ℝ⦄, 0 < r → ENNReal.ofReal (R_max * r) ≤ Metric.ediam E →
        wideShellEnergy n E x₀ r L M ≤ η →
        ∀ ⦃ν : EuclideanSpace ℝ (Fin (n + 1))⦄, ‖ν‖ = 1 →
          (∀ y ∈ E ∩ Metric.closedBall x₀ (81 * r), |⟪y - x₀, ν⟫| ≤ 10 * ε * r) →
          let μ := μH[n].restrict E
          let z_pos : EuclideanSpace ℝ (Fin (n + 1)) := x₀ + (50 * r) • ν
          let z_neg : EuclideanSpace ℝ (Fin (n + 1)) := x₀ + (-(50 * r)) • ν
          let w : EuclideanSpace ℝ (Fin (n + 1)) := rieszDiff n μ z_pos z_neg
          (∀ x ∈ Metric.closedBall x₀ (79 * r),
            (10 * ε + ρ) * r ≤ ⟪x - x₀, ν⟫ → ‖rieszDiff n μ x z_pos‖ ≤ δ) ∧
          (∀ x ∈ Metric.closedBall x₀ (79 * r),
            ⟪x - x₀, ν⟫ ≤ -((10 * ε + ρ) * r) → ‖rieszDiff n μ x z_neg‖ ≤ δ) ∧
          slabJumpLowerBound n ((4 : ℝ) ^ n * ((5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C)) - δ ≤
            ⟪w, ν⟫ ∧
          ‖w‖ ≤ slabJumpUpperBound n
            ((4 : ℝ) ^ n * ((5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C)) 20 50 1 + δ ∧
          ‖‖w‖⁻¹ • w - ν‖ ≤ (4 / 5) * ε + δ ∧
          (∀ p₁ ∈ Metric.closedBall x₀ (19 * r),
            ρ * r ≤ Metric.infDist p₁ E →
            ∀ p₂ ∈ Metric.closedBall x₀ (19 * r),
              ρ * r ≤ Metric.infDist p₂ E →
              ‖rieszDiff n μ p₁ p₂‖ ≤ ‖w‖ + δ) := by
  obtain ⟨L, M, R_max, η, hR_max, hη, hcomp⟩ :=
    compactness_slab_constancy_and_monotonicity hn
      (by positivity : 0 < (5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C) hε_pos hε_le hδ hρ
  refine ⟨L, M, R_max, η, hR_max, hη, fun E hE x₀ hx₀ r hr hdiam hen ν hν hflat ↦ ?_⟩
  set E' := (fun y ↦ r⁻¹ • (y - x₀)) '' E
  set μ' := rescaleMeasure n x₀ r (μH[n].restrict E)
  have hres := hcomp (isLocalADRMeasureWith_rescale hn hR_max hE hx₀ hr hdiam)
    (wideShell_lintegral_le_of_energy hn hR_max hE hx₀ hr hdiam hen) hν (slab_of_rescale hr hflat)
  have hdiff_id : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin (n + 1)),
      rieszDiff n (μH[n].restrict E) z₁ z₂ =
        rieszDiff n μ' (r⁻¹ • (z₁ - x₀)) (r⁻¹ • (z₂ - x₀)) := fun z₁ z₂ ↦ by
    dsimp only [μ']; rw [rieszDiff_rescaleMeasure x₀ hr]; simp [smul_smul, mul_inv_cancel₀ hr.ne']
  have hzpos_sc : r⁻¹ • (x₀ + (50 * r) • ν - x₀) = (50 : ℝ) • ν := by
    rw [add_sub_cancel_left, smul_smul]; congr 1; field_simp [hr.ne']
  have hzneg_sc : r⁻¹ • (x₀ + (-(50 * r)) • ν - x₀) = (-(50 : ℝ)) • ν := by
    rw [add_sub_cancel_left, smul_smul]; congr 1; field_simp [hr.ne']
  have hw_eq : rieszDiff n (μH[n].restrict E) (x₀ + (50 * r) • ν) (x₀ + (-(50 * r)) • ν) =
      rieszDiff n μ' ((50 : ℝ) • ν) ((-(50 : ℝ)) • ν) := by
    rw [hdiff_id, hzpos_sc, hzneg_sc]
  have hball_sc : ∀ {c : ℝ} {x : EuclideanSpace ℝ (Fin (n + 1))},
      x ∈ Metric.closedBall x₀ (c * r) → r⁻¹ • (x - x₀) ∈ Metric.closedBall 0 c := fun hx ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact (inv_mul_le_iff₀ hr).mpr (by linarith)
  refine ⟨?_, ?_, by rw [hw_eq]; exact hres.2.2.1, by rw [hw_eq]; exact hres.2.2.2.1,
    by rw [hw_eq]; exact hres.2.2.2.2.1, ?_⟩
  · intro x hxB hxin
    rw [hdiff_id, hzpos_sc]
    exact hres.1 (r⁻¹ • (x - x₀)) (hball_sc hxB) (by
      rw [real_inner_smul_left]; exact (le_inv_mul_iff₀ hr).mpr (by linarith))
  · intro x hxB hxin
    rw [hdiff_id, hzneg_sc]
    exact hres.2.1 (r⁻¹ • (x - x₀)) (hball_sc hxB) (by
      rw [real_inner_smul_left]; exact (inv_mul_le_iff₀ hr).mpr (by linarith))
  · intro p₁ hp₁B hp₁_inf p₂ hp₂B hp₂_inf
    rw [hdiff_id, hw_eq]
    refine hres.2.2.2.2.2 (r⁻¹ • (p₁ - x₀)) (hball_sc hp₁B) ?_ (r⁻¹ • (p₂ - x₀)) (hball_sc hp₂B) ?_
    · rw [infDist_rescale hx₀ hr p₁] at hp₁_inf; nlinarith
    · rw [infDist_rescale hx₀ hr p₂] at hp₂_inf; nlinarith

end CompactnessConstancyMonotonicity

section CompactnessNonFlatDrop

/-- **Quantitative compactness transfer (Theorem 2 — strict non-flat jump drop)**: if a locally
`(n, A)`-ADR measure lies in a `10 * ε`-slab on `closedBall 0 81` with sufficiently small
wide-shell energy yet fails `ε_nf`-bilateral flatness on `closedBall 0 (19 / 2)`, then there
exists `x_bad ∈ E ∩ closedBall 0 13` on whose `(ε_nf / 3)`-ball `rieszDiff` drops strictly below
the jump norm. -/
theorem compactness_slab_nonflat_drop {A ε ε_nf δ ρ : ℝ}
    (hn : 1 ≤ n) (hA : 0 < A)
    (hε_pos : 0 < ε)
    (hε_le : ε ≤ min (1 / 100) (slabHalfWidthBound n ((4 : ℝ) ^ n * A) 20 50 1 / 10))
    (hε_nf_pos : 0 < ε_nf) (hε_nf_le : ε_nf ≤ 1)
    (hδ : 0 < δ) (hρ : 0 < ρ) :
    ∃ (L M : ℕ) (R_max η : ℝ), 0 < R_max ∧ 0 < η ∧
      ∀ ⦃μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))⦄
        ⦃E : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄,
        IsLocalADRMeasureWith n A R_max μ E →
        (∫⁻ w in wideShellSet E 0 1 L M,
          ENNReal.ofReal (Metric.infDist w E * ‖rieszFieldGrad n μ w‖ ^ 2) ∂volume) ≤
            ENNReal.ofReal η →
        ∀ ⦃ν : EuclideanSpace ℝ (Fin (n + 1))⦄, ‖ν‖ = 1 →
          (∀ y ∈ E ∩ Metric.closedBall 0 81, |⟪y, ν⟫| ≤ 10 * ε) →
          ¬ IsBilateralFlatWith E 0 (19 / 2) ε_nf →
          ∃ x_bad ∈ E ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 13,
            ∀ p₁ ∈ Metric.closedBall x_bad (ε_nf / 3), ρ ≤ Metric.infDist p₁ E →
            ∀ p₂ ∈ Metric.closedBall x_bad (ε_nf / 3), ρ ≤ Metric.infDist p₂ E →
              ‖rieszDiff n μ p₁ p₂‖ ≤
                (1 - (1 / 2) * min 1 ((ε_nf / 3) / (24 * ε))) *
                  ‖rieszDiff n μ ((50 : ℝ) • ν) ((-(50 : ℝ)) • ν)‖ + δ := by
  by_contra hno
  have hex : ∀ j : ℕ, ∃ (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
      (E : Set (EuclideanSpace ℝ (Fin (n + 1)))) (ν : EuclideanSpace ℝ (Fin (n + 1))),
      IsLocalADRMeasureWith n A ((j : ℝ) + 1) μ E ∧
      (∫⁻ w in wideShellSet E 0 1 j j,
        ENNReal.ofReal (Metric.infDist w E * ‖rieszFieldGrad n μ w‖ ^ 2) ∂volume) ≤
          ENNReal.ofReal (1 / ((j : ℝ) + 1)) ∧
      ‖ν‖ = 1 ∧ (∀ y ∈ E ∩ Metric.closedBall 0 81, |⟪y, ν⟫| ≤ 10 * ε) ∧
      ¬ IsBilateralFlatWith E 0 (19 / 2) ε_nf ∧
      ∀ x_bad ∈ E ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 13,
        ∃ p₁ ∈ Metric.closedBall x_bad (ε_nf / 3), ρ ≤ Metric.infDist p₁ E ∧
        ∃ p₂ ∈ Metric.closedBall x_bad (ε_nf / 3), ρ ≤ Metric.infDist p₂ E ∧
          (1 - (1 / 2) * min 1 ((ε_nf / 3) / (24 * ε))) *
            ‖rieszDiff n μ ((50 : ℝ) • ν) ((-(50 : ℝ)) • ν)‖ + δ <
              ‖rieszDiff n μ p₁ p₂‖ := by
    intro j
    by_contra hall
    refine hno ⟨j, j, (j : ℝ) + 1, 1 / ((j : ℝ) + 1), by positivity, by positivity,
      fun μ E hloc hen ν hν hfl hnf ↦ by_contra fun hbad ↦ ?_⟩
    push Not at hbad
    exact hall ⟨μ, E, ν, hloc, hen, hν, hfl, hnf, hbad⟩
  choose μ E ν hloc hen hν_norm hflat hnot_flat hfail using hex
  obtain ⟨θ, μ_inf, E_inf, ν_inf, _, h0_inf, hADR_inf, hweak, hhaus, hinf, hH_zero,
      hν_inf, hν_lim, hflat_inf⟩ :=
    extract_zeroGrad_adr_limit_with_normal (by norm_num : (0 : ℝ) < 80)
      (by norm_num : (80 : ℝ) < 81) hloc hen hν_norm hflat
  have hμ_ug : ∀ j, HasUpperGrowth n ((2 : ℝ) ^ n * ((4 : ℝ) ^ n * A)) (μ (θ j)) :=
    fun j ↦ hasUpperGrowth_of_localADR (hloc (θ j))
  have hcompl' : ∀ j, μ (θ j) (E (θ j))ᶜ = 0 := fun j ↦ (hloc (θ j)).measure_compl
  have hnot_flat_inf : ¬ IsBilateralFlatWith E_inf 0 10 (ε_nf / 3) := by
    intro hfl_inf
    set δ_h : ℝ := min (1 / 8 : ℝ) (ε_nf / 100)
    have hδ_h : 0 < δ_h := lt_min (by norm_num) (by positivity)
    set r₁ : ℝ := 19 / 2 + 2 * δ_h
    have hr₁_pos : 0 < r₁ := by dsimp only [r₁]; linarith
    have hr₁_le10 : r₁ ≤ 10 := by dsimp only [r₁]; linarith [min_le_left (1 / 8 : ℝ) (ε_nf / 100)]
    have hfl_r1 : IsBilateralFlatWith E_inf 0 (19 / 2 + 2 * δ_h) (ε_nf / 3 * (10 / r₁)) :=
      isBilateralFlatWith_of_subset_radius h0_inf hr₁_pos hr₁_le10 (by linarith) hfl_inf
    set t₁ : ℝ := ε_nf / 3 * (10 / r₁); have ht₁_nn : 0 ≤ t₁ := by dsimp only [t₁]; positivity
    have ht₁_le : t₁ ≤ (20 / 57 : ℝ) * ε_nf := by
      dsimp only [t₁]
      have hdiv : 10 / r₁ ≤ 10 / (19 / 2 : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by dsimp only [r₁]; linarith)
      nlinarith
    obtain ⟨j, hj1, hj2⟩ := (hhaus 15 (by norm_num) δ_h hδ_h).exists
    have h12 : ∀ y ∈ E_inf ∩ Metric.closedBall 0 (19 / 2 + 2 * δ_h + t₁ * (19 / 2 + 2 * δ_h)),
        ∃ w ∈ E (θ j), dist y w ≤ δ_h := fun y ⟨hyE, hyB⟩ ↦ by
      have hy15 : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 15 := by
        refine Metric.closedBall_subset_closedBall ?_ hyB
        change r₁ + t₁ * r₁ ≤ 15
        have ht1_1 : t₁ ≤ 20 / 57 := by linarith
        have : t₁ * r₁ ≤ (20 / 57 : ℝ) * 10 := by nlinarith
        linarith
      obtain ⟨w, hwE, hwy⟩ := Metric.mem_thickening_iff.mp (hj1 ⟨hyE, hy15⟩)
      exact ⟨w, hwE, hwy.le⟩
    have h21 : ∀ w ∈ E (θ j) ∩ Metric.closedBall 0 (19 / 2),
        ∃ y ∈ E_inf, dist w y ≤ δ_h := fun w ⟨hwE, hwB⟩ ↦ by
      obtain ⟨y, hyE, hwy⟩ := Metric.mem_thickening_iff.mp
        (hj2 ⟨hwE, Metric.closedBall_subset_closedBall (by norm_num) hwB⟩)
      exact ⟨y, hyE, hwy.le⟩
    have hfl_j := isBilateralFlatWith_of_local_hausdorff (by norm_num : (0 : ℝ) < 19 / 2)
      hδ_h.le (by simpa using hδ_h.le) h12 h21 hfl_r1
    have ht_lt : t₁ * (1 + 2 * δ_h / (19 / 2)) + 15 * δ_h / (19 / 2) ≤ ε_nf := by
      have hd1 : δ_h ≤ 1 / 8 := min_le_left _ _
      have hd2 : δ_h ≤ ε_nf / 100 := min_le_right _ _
      have hbr : 1 + 2 * δ_h / (19 / 2) ≤ 39 / 38 := by linarith
      have hterm1 : t₁ * (1 + 2 * δ_h / (19 / 2)) ≤ (20 / 57 : ℝ) * ε_nf * (39 / 38 : ℝ) := by
        nlinarith
      linarith
    exact hnot_flat (θ j) (isBilateralFlatWith_mono (by norm_num) ht_lt hfl_j)
  have hA_lim : 0 < (4 : ℝ) ^ n * A := mul_pos (by positivity) hA
  obtain ⟨x_bad_inf, hx_bad_inf, hdrop_inf⟩ := slab_nonflat_exists_drop_ball hn hA_lim hADR_inf
    h0_inf hH_zero hν_inf hε_pos hε_le hflat_inf (by positivity : 0 < ε_nf / 3)
    (by linarith) hnot_flat_inf
  obtain ⟨N₀, hN₀⟩ :=
    Filter.eventually_atTop.mp (hhaus 12 (by norm_num) (ε_nf / 12) (by positivity))
  have hex_bad : ∀ j : ℕ, ∃ x_b ∈ E (θ (j + N₀)) ∩
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 13,
      dist x_bad_inf x_b < ε_nf / 12 := fun j ↦ by
    obtain ⟨w, hwE, hwy⟩ := Metric.mem_thickening_iff.mp
      ((hN₀ (j + N₀) (Nat.le_add_left N₀ j)).1 hx_bad_inf)
    refine ⟨w, ⟨hwE, Metric.mem_closedBall.mpr ?_⟩, hwy⟩
    have hx12 : ‖x_bad_inf‖ ≤ 12 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx_bad_inf.2
    have htri : ‖w‖ ≤ ‖x_bad_inf‖ + dist x_bad_inf w := by
      simpa [dist_eq_norm, norm_sub_rev] using norm_le_norm_add_norm_sub' w x_bad_inf
    rw [dist_zero_right]; linarith
  choose x_b hx_b_mem hx_b_dist using hex_bad
  have hfail_b : ∀ j : ℕ, ∃ p₁ ∈ Metric.closedBall (x_b j) (ε_nf / 3),
      ρ ≤ Metric.infDist p₁ (E (θ (j + N₀))) ∧
      ∃ p₂ ∈ Metric.closedBall (x_b j) (ε_nf / 3),
        ρ ≤ Metric.infDist p₂ (E (θ (j + N₀))) ∧
        (1 - (1 / 2) * min 1 ((ε_nf / 3) / (24 * ε))) *
          ‖rieszDiff n (μ (θ (j + N₀))) ((50 : ℝ) • ν (θ (j + N₀)))
            ((-(50 : ℝ)) • ν (θ (j + N₀)))‖ + δ <
          ‖rieszDiff n (μ (θ (j + N₀))) p₁ p₂‖ :=
    fun j ↦ hfail (θ (j + N₀)) (x_b j) (hx_b_mem j)
  choose p₁ hp₁B hp₁_inf p₂ hp₂B hp₂_inf hpgt using hfail_b
  have hp₁_512 : ∀ j, p₁ j ∈ Metric.closedBall x_bad_inf ((5 / 12 : ℝ) * ε_nf) := fun j ↦ by
    rw [Metric.mem_closedBall]
    have h1 := dist_triangle (p₁ j) (x_b j) x_bad_inf
    rw [dist_comm (x_b j) x_bad_inf] at h1
    linarith [Metric.mem_closedBall.mp (hp₁B j), hx_b_dist j]
  have hp₂_512 : ∀ j, p₂ j ∈ Metric.closedBall x_bad_inf ((5 / 12 : ℝ) * ε_nf) := fun j ↦ by
    rw [Metric.mem_closedBall]
    have h1 := dist_triangle (p₂ j) (x_b j) x_bad_inf
    rw [dist_comm (x_b j) x_bad_inf] at h1
    linarith [Metric.mem_closedBall.mp (hp₂B j), hx_b_dist j]
  obtain ⟨q₁, hq₁B, η₁, hη₁_mono, hp₁_lim0⟩ :=
    (isCompact_closedBall x_bad_inf ((5 / 12 : ℝ) * ε_nf)).tendsto_subseq hp₁_512
  obtain ⟨q₂, hq₂B, η₂, hη₂_mono, hp₂_lim⟩ :=
    (isCompact_closedBall x_bad_inf ((5 / 12 : ℝ) * ε_nf)).tendsto_subseq
      (fun k ↦ hp₂_512 (η₁ k))
  let η' : ℕ → ℕ := fun k ↦ η₁ (η₂ k)
  have hp₁_lim : Tendsto (fun k ↦ p₁ (η' k)) atTop (𝓝 q₁) := hp₁_lim0.comp hη₂_mono.tendsto_atTop
  have hshift_top : Tendsto (fun k ↦ η' k + N₀) atTop atTop :=
    (tendsto_add_atTop_nat N₀).comp (hη₁_mono.tendsto_atTop.comp hη₂_mono.tendsto_atTop)
  have hq₁_inf : ρ ≤ Metric.infDist q₁ E_inf :=
    ge_of_tendsto (tendsto_infDist_moving (fun z ↦ (hinf z).comp hshift_top) hp₁_lim)
      (Eventually.of_forall fun k ↦ hp₁_inf (η' k))
  have hq₂_inf : ρ ≤ Metric.infDist q₂ E_inf :=
    ge_of_tendsto (tendsto_infDist_moving (fun z ↦ (hinf z).comp hshift_top) hp₂_lim)
      (Eventually.of_forall fun k ↦ hp₂_inf (η' k))
  have hq₁_Ec : q₁ ∈ E_infᶜ := fun hE ↦ by
    rw [Metric.infDist_zero_of_mem hE] at hq₁_inf; linarith
  have hq₂_Ec : q₂ ∈ E_infᶜ := fun hE ↦ by
    rw [Metric.infDist_zero_of_mem hE] at hq₂_inf; linarith
  obtain ⟨h50pos_Ec, h50neg_Ec⟩ :=
    smul_mem_compl_of_slab (by norm_num : (0 : ℝ) ≤ 50) (by norm_num : (50 : ℝ) ≤ 80)
      (by linarith [hε_le.trans (min_le_left _ _)] : 10 * ε < 50) hν_inf hflat_inf
  have hdiff_lim : Tendsto (fun k ↦
      rieszDiff n (μ (θ (η' k + N₀))) (p₁ (η' k)) (p₂ (η' k)))
      atTop (𝓝 (rieszDiff n μ_inf q₁ q₂)) :=
    tendsto_rieszDiff_of_weak_adr_limit (fun k ↦ hμ_ug (η' k + N₀)) (fun k ↦ hcompl' (η' k + N₀))
      hADR_inf.hasUpperGrowth hADR_inf.isClosed hADR_inf.measure_compl
      (fun f hf hcs ↦ (hweak f hf hcs).comp hshift_top)
      (fun ρ' hρ' δ' hδ' ↦ hshift_top.eventually (hhaus ρ' hρ' δ' hδ'))
      hq₁_Ec hq₂_Ec hp₁_lim hp₂_lim
  have hw_lim : Tendsto (fun k ↦
      rieszDiff n (μ (θ (η' k + N₀))) ((50 : ℝ) • ν (θ (η' k + N₀)))
        ((-(50 : ℝ)) • ν (θ (η' k + N₀))))
      atTop (𝓝 (rieszDiff n μ_inf ((50 : ℝ) • ν_inf) ((-(50 : ℝ)) • ν_inf))) :=
    tendsto_rieszDiff_of_weak_adr_limit (fun k ↦ hμ_ug (η' k + N₀)) (fun k ↦ hcompl' (η' k + N₀))
      hADR_inf.hasUpperGrowth hADR_inf.isClosed hADR_inf.measure_compl
      (fun f hf hcs ↦ (hweak f hf hcs).comp hshift_top)
      (fun ρ' hρ' δ' hδ' ↦ hshift_top.eventually (hhaus ρ' hρ' δ' hδ'))
      h50pos_Ec h50neg_Ec
      (tendsto_const_nhds.smul (hν_lim.comp hshift_top))
      (tendsto_const_nhds.smul (hν_lim.comp hshift_top))
  have hrhs_lim : Tendsto (fun k ↦
      (1 - (1 / 2) * min 1 ((ε_nf / 3) / (24 * ε))) *
        ‖rieszDiff n (μ (θ (η' k + N₀))) ((50 : ℝ) • ν (θ (η' k + N₀)))
          ((-(50 : ℝ)) • ν (θ (η' k + N₀)))‖ + δ)
      atTop (𝓝 ((1 - (1 / 2) * min 1 ((ε_nf / 3) / (24 * ε))) *
        ‖rieszDiff n μ_inf ((50 : ℝ) • ν_inf) ((-(50 : ℝ)) • ν_inf)‖ + δ)) :=
    (tendsto_const_nhds.mul hw_lim.norm).add tendsto_const_nhds
  have hge : 0 ≤ ‖rieszDiff n μ_inf q₁ q₂‖ -
      ((1 - (1 / 2) * min 1 ((ε_nf / 3) / (24 * ε))) *
        ‖rieszDiff n μ_inf ((50 : ℝ) • ν_inf) ((-(50 : ℝ)) • ν_inf)‖ + δ) :=
    ge_of_tendsto (hdiff_lim.norm.sub hrhs_lim)
      (Eventually.of_forall fun k ↦ sub_nonneg.mpr (hpgt (η' k)).le)
  have hle := hdrop_inf
    q₁ ⟨hq₁_Ec, Metric.closedBall_subset_ball (by linarith) hq₁B⟩
    q₂ ⟨hq₂_Ec, Metric.closedBall_subset_ball (by linarith) hq₂B⟩
  linarith

/-- Original-scale wrapper for `compactness_slab_nonflat_drop` on an `(n, C)`-AD-regular set `E`.
Rescaling around `(x₀, s)` with `s = (20 / 19) * r` matches the cube flatness radius `10 * r`. -/
theorem slab_nonflat_drop_of_wideShellEnergy {C ε ε_nf δ ρ : ℝ}
    (hn : 1 ≤ n) (hC : 0 < C)
    (hε_pos : 0 < ε)
    (hε_le : ε ≤ min (1 / 100)
      (slabHalfWidthBound n ((4 : ℝ) ^ n * ((5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C)) 20 50 1 / 10))
    (hε_nf_pos : 0 < ε_nf) (hε_nf_le : ε_nf ≤ 1)
    (hδ : 0 < δ) (hρ : 0 < ρ) :
    ∃ (L M : ℕ) (R_max η : ℝ), 0 < R_max ∧ 0 < η ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄, IsADRegularSetWith n C E →
        ∀ ⦃x₀ : EuclideanSpace ℝ (Fin (n + 1))⦄, x₀ ∈ E →
        ∀ ⦃s : ℝ⦄, 0 < s → ENNReal.ofReal (R_max * s) ≤ Metric.ediam E →
        wideShellEnergy n E x₀ s L M ≤ η →
        ∀ ⦃ν : EuclideanSpace ℝ (Fin (n + 1))⦄, ‖ν‖ = 1 →
          (∀ y ∈ E ∩ Metric.closedBall x₀ (81 * s), |⟪y - x₀, ν⟫| ≤ 10 * ε * s) →
          ¬ IsBilateralFlatWith E x₀ ((19 / 2) * s) ε_nf →
          ∃ x_bad ∈ E ∩ Metric.closedBall x₀ (13 * s),
            ∀ p₁ ∈ Metric.closedBall x_bad ((ε_nf / 3) * s), ρ * s ≤ Metric.infDist p₁ E →
            ∀ p₂ ∈ Metric.closedBall x_bad ((ε_nf / 3) * s), ρ * s ≤ Metric.infDist p₂ E →
              ‖rieszDiff n (μH[n].restrict E) p₁ p₂‖ ≤
                (1 - (1 / 2) * min 1 ((ε_nf / 3) / (24 * ε))) *
                  ‖rieszDiff n (μH[n].restrict E)
                    (x₀ + (50 * s) • ν) (x₀ + (-(50 * s)) • ν)‖ + δ := by
  obtain ⟨L, M, R_max, η, hR_max, hη, hcomp⟩ :=
    compactness_slab_nonflat_drop hn
      (by positivity : 0 < (5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C)
      hε_pos hε_le hε_nf_pos hε_nf_le hδ hρ
  refine ⟨L, M, R_max, η, hR_max, hη, fun E hE x₀ hx₀ s hs hdiam hen ν hν hflat hnot_flat ↦ ?_⟩
  set E' := (fun y ↦ s⁻¹ • (y - x₀)) '' E
  set μ' := rescaleMeasure n x₀ s (μH[n].restrict E)
  have hnot_flat' : ¬ IsBilateralFlatWith E' 0 (19 / 2) ε_nf := fun hfl' ↦ by
    have h1 : IsBilateralFlatWith E' (s⁻¹ • (x₀ - x₀)) (19 / 2) ε_nf := by simpa using hfl'
    exact hnot_flat (isBilateralFlatWith_of_rescale hs h1)
  obtain ⟨x_bad', ⟨⟨x_bad, hx_badE, hx_eq⟩, hx_bad13⟩, hdrop'⟩ :=
    hcomp (isLocalADRMeasureWith_rescale hn hR_max hE hx₀ hs hdiam)
      (wideShell_lintegral_le_of_energy hn hR_max hE hx₀ hs hdiam hen)
      hν (slab_of_rescale hs hflat) hnot_flat'
  have hx_bad_cb : x_bad ∈ Metric.closedBall x₀ (13 * s) := by
    rw [Metric.mem_closedBall, dist_zero_right] at hx_bad13
    have hx_bad_eq : x_bad = x₀ + s • x_bad' := by
      rw [← hx_eq, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]; abel
    rw [Metric.mem_closedBall, hx_bad_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hs.le]
    nlinarith
  have hdiff_id : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin (n + 1)),
      rieszDiff n (μH[n].restrict E) z₁ z₂ =
        rieszDiff n μ' (s⁻¹ • (z₁ - x₀)) (s⁻¹ • (z₂ - x₀)) := fun z₁ z₂ ↦ by
    dsimp only [μ']; rw [rieszDiff_rescaleMeasure x₀ hs]; simp [smul_smul, mul_inv_cancel₀ hs.ne']
  have hzpos_sc : s⁻¹ • (x₀ + (50 * s) • ν - x₀) = (50 : ℝ) • ν := by
    rw [add_sub_cancel_left, smul_smul]; congr 1; field_simp [hs.ne']
  have hzneg_sc : s⁻¹ • (x₀ + (-(50 * s)) • ν - x₀) = (-(50 : ℝ)) • ν := by
    rw [add_sub_cancel_left, smul_smul]; congr 1; field_simp [hs.ne']
  have hcb_sc : ∀ p : EuclideanSpace ℝ (Fin (n + 1)),
      p ∈ Metric.closedBall x_bad ((ε_nf / 3) * s) →
        s⁻¹ • (p - x₀) ∈ Metric.closedBall x_bad' (ε_nf / 3) := fun p hp ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hp
    rw [Metric.mem_closedBall, ← hx_eq, dist_eq_norm, ← smul_sub,
      show (p - x₀) - (x_bad - x₀) = p - x_bad by abel, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
    exact (inv_mul_le_iff₀ hs).mpr (by linarith)
  refine ⟨x_bad, ⟨hx_badE, hx_bad_cb⟩, fun p₁ hp₁B hp₁_inf p₂ hp₂B hp₂_inf ↦ ?_⟩
  rw [hdiff_id p₁ p₂, hdiff_id (x₀ + (50 * s) • ν), hzpos_sc, hzneg_sc]
  refine hdrop' (s⁻¹ • (p₁ - x₀)) (hcb_sc p₁ hp₁B) ?_ (s⁻¹ • (p₂ - x₀)) (hcb_sc p₂ hp₂B) ?_
  · rw [infDist_rescale hx₀ hs p₁] at hp₁_inf; nlinarith
  · rw [infDist_rescale hx₀ hs p₂] at hp₂_inf; nlinarith

end CompactnessNonFlatDrop

section CompactnessEscapeToFlat

/-- **Quantitative compactness transfer (Theorem 3 — quantitative escape to flatness)**: for every
`ε_flat ∈ (0, 1]`, `κ > 0`, and starting offset `k_min`, there exist `K_esc ≥ k_min` and wide-shell
parameters `(L, M, R_max, η)` such that every locally `(n, A)`-ADR measure with wide-shell energy
`≤ η` escapes to `ε_flat`-bilateral flatness at some scale `m ∈ [k_min, K_esc]` outside a subset
of `E ∩ closedBall 0 2` of measure at most `κ`. -/
theorem compactness_escape_to_flat {A ε_flat κ : ℝ} (hn : 1 ≤ n) (hA : 0 < A)
    (hε_pos : 0 < ε_flat) (hε_le : ε_flat ≤ 1) (hκ : 0 < κ) (k_min : ℕ) :
    ∃ (K_esc L M : ℕ) (R_max η : ℝ), k_min ≤ K_esc ∧ 0 < R_max ∧ 0 < η ∧
      ∀ ⦃μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))⦄
        ⦃E : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄,
        IsLocalADRMeasureWith n A R_max μ E →
        (∫⁻ w in wideShellSet E 0 1 L M,
          ENNReal.ofReal (Metric.infDist w E * ‖rieszFieldGrad n μ w‖ ^ 2) ∂volume) ≤
            ENNReal.ofReal η →
        μ {z ∈ E ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 2 |
            ∀ m ∈ Finset.Icc k_min K_esc,
              ¬ IsBilateralFlatWith E z (12 * tenScale m) ε_flat} ≤
          ENNReal.ofReal κ := by
  have _hA_lim : 0 < (4 : ℝ) ^ n * A := mul_pos (by positivity) hA
  by_contra hno
  have hex : ∀ j : ℕ, ∃ (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
      (E : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      IsLocalADRMeasureWith n A ((j : ℝ) + 1) μ E ∧
      (∫⁻ w in wideShellSet E 0 1 j j,
        ENNReal.ofReal (Metric.infDist w E * ‖rieszFieldGrad n μ w‖ ^ 2) ∂volume) ≤
          ENNReal.ofReal (1 / ((j : ℝ) + 1)) ∧
      ENNReal.ofReal κ <
        μ {z ∈ E ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 2 |
            ∀ m ∈ Finset.Icc k_min (k_min + j),
              ¬ IsBilateralFlatWith E z (12 * tenScale m) ε_flat} := fun j ↦ by
    by_contra hall
    exact hno ⟨k_min + j, j, j, (j : ℝ) + 1, 1 / ((j : ℝ) + 1), Nat.le_add_right _ _,
      by positivity, by positivity, fun μ E hloc hen ↦
        by_contra fun hbad ↦ hall ⟨μ, E, hloc, hen, lt_of_not_ge hbad⟩⟩
  choose μ E hloc hen hbad_gt using hex
  obtain ⟨φ, μ_inf, E_inf, hφ_mono, h0_inf, hADR_inf, hweak, hhaus, _, hH_zero⟩ :=
    extract_zeroGrad_adr_limit hloc hen
  have hae_flat := ae_tendsto_bilateralBeta_zero_of_rieszFieldGrad_zero hn hADR_inf hH_zero
  let δ_sc : ℕ → ℝ := fun m ↦ min ((1 / 4 : ℝ) * tenScale m) ((ε_flat / 40) * tenScale m)
  have hδ_sc_pos : ∀ m, 0 < δ_sc m := fun m ↦ by
    dsimp only [δ_sc]; exact lt_min (mul_pos (by norm_num) (tenScale_pos m))
      (mul_pos (by positivity) (tenScale_pos m))
  let U : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun K ↦
    ⋃ (x ∈ E_inf ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 2)
      (m ∈ Finset.Icc k_min (k_min + K))
      (_ : IsBilateralFlatWith E_inf x (13 * tenScale m) (ε_flat / 4)),
        Metric.ball x (δ_sc m)
  have hU_open : ∀ K, IsOpen (U K) := fun K ↦
    isOpen_biUnion fun _ _ ↦ isOpen_biUnion fun _ _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  let F : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun K ↦
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 2 \ U K
  have hF_closed : ∀ K, IsClosed (F K) := fun K ↦ Metric.isClosed_closedBall.sdiff (hU_open K)
  have hF_anti : Antitone F := fun K₁ K₂ hK z ⟨hzB, hzU⟩ ↦
    ⟨hzB, fun hmem ↦ hzU (by
      simp only [U, Set.mem_iUnion] at hmem ⊢
      obtain ⟨x, hx, m, hm, hfl, hball⟩ := hmem
      exact ⟨x, hx, m, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1,
        (Finset.mem_Icc.mp hm).2.trans (Nat.add_le_add_left hK k_min)⟩, hfl, hball⟩)⟩
  have hF_fin : μ_inf (F 0) ≠ ⊤ := by
    refine ((measure_mono (Set.sdiff_subset.trans
      (Metric.closedBall_subset_ball (by norm_num : (2 : ℝ) < 3)))).trans_lt ?_).ne
    exact (hADR_inf.hasUpperGrowth.2 0 3 (by norm_num)).trans_lt ENNReal.ofReal_lt_top
  have hInter_zero : μ_inf (⋂ K, F K) = 0 := by
    have hsub : (⋂ K, F K) ⊆ E_infᶜ ∪
        {x | ¬ Tendsto (fun r : ℝ ↦ bilateralBeta E_inf x r) (𝓝[>] 0) (𝓝 0)} := by
      intro x hx
      by_cases hxE : x ∈ E_inf
      · right
        intro htend
        have hx2 : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 2 :=
          (Set.mem_iInter.mp hx 0).1
        have hsc0 : Tendsto (fun m : ℕ ↦ 13 * tenScale m) atTop (𝓝[>] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Eventually.of_forall fun m ↦ by
            change 0 < 13 * tenScale m; exact mul_pos (by norm_num) (tenScale_pos m)⟩
          have h1 : Tendsto (fun m : ℕ ↦ tenScale m) atTop (𝓝 0) := by
            simp_rw [dyadicScale_eq_pow]
            exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
          simpa using tendsto_const_nhds.mul h1
        have hbeta_lt : ∀ᶠ m in atTop, bilateralBeta E_inf x (13 * tenScale m) < ε_flat / 4 :=
          (htend.comp hsc0).eventually (Iio_mem_nhds (by positivity))
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hbeta_lt
        let m := max k_min N
        have hm_beta : bilateralBeta E_inf x (13 * tenScale m) ≤ ε_flat / 4 :=
          (hN m (le_max_right _ _)).le
        have hm_rpos : 0 < 13 * tenScale m := mul_pos (by norm_num) (tenScale_pos m)
        have hm_flat : IsBilateralFlatWith E_inf x (13 * tenScale m) (ε_flat / 4) :=
          isBilateralFlatWith_of_bilateralBeta_le hADR_inf.isClosed hm_rpos
            ⟨x, hxE, Metric.mem_closedBall_self hm_rpos.le⟩ hm_beta
        have hxU : x ∈ U (m - k_min) := by
          simp only [U, Set.mem_iUnion]
          refine ⟨x, ⟨hxE, hx2⟩, m, Finset.mem_Icc.mpr ⟨le_max_left _ _, by omega⟩, hm_flat,
            Metric.mem_ball_self (hδ_sc_pos m)⟩
        exact (Set.mem_iInter.mp hx (m - k_min)).2 hxU
      · left; exact hxE
    refine measure_mono_null hsub (measure_union_null hADR_inf.measure_compl ?_)
    exact ae_iff.mp hae_flat
  have hF_lim : Tendsto (fun K ↦ μ_inf (F K)) atTop (𝓝 0) := by
    rw [← hInter_zero]
    exact tendsto_measure_iInter_atTop (fun K ↦ (hF_closed K).measurableSet.nullMeasurableSet)
      hF_anti ⟨0, hF_fin⟩
  obtain ⟨K₀, hK₀⟩ := (hF_lim.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr
    (by positivity : 0 < κ / 4)))).exists
  have hbad_sub : ∀ᶠ j in atTop,
      {z ∈ E (φ j) ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 2 |
        ∀ m ∈ Finset.Icc k_min (k_min + φ j),
          ¬ IsBilateralFlatWith (E (φ j)) z (12 * tenScale m) ε_flat} ⊆ F K₀ := by
    set δ_min : ℝ := δ_sc (k_min + K₀)
    have hδ_min_pos : 0 < δ_min := hδ_sc_pos (k_min + K₀)
    have hK_ev : ∀ᶠ j in atTop, K₀ ≤ φ j :=
      hφ_mono.tendsto_atTop.eventually (Filter.eventually_ge_atTop K₀)
    have hH_ev := hhaus 20 (by norm_num) δ_min hδ_min_pos
    filter_upwards [hK_ev, hH_ev] with j hKj ⟨hH1, hH2⟩ z ⟨⟨hzE, hz2⟩, hz_nf⟩
    refine ⟨hz2, fun hzU ↦ ?_⟩
    simp only [U, Set.mem_iUnion] at hzU
    obtain ⟨x, ⟨hxE, hx2⟩, m, hm_Icc, hfl_inf, hzx⟩ := hzU
    set s : ℝ := tenScale m
    have hs_pos : 0 < s := tenScale_pos m
    have hm_le : m ≤ k_min + K₀ := (Finset.mem_Icc.mp hm_Icc).2
    have hδ_le : δ_min ≤ δ_sc m := by
      dsimp only [δ_min, δ_sc]
      have hsc_le : tenScale (k_min + K₀) ≤ tenScale m := dyadicScale_antitone hm_le
      exact min_le_min (mul_le_mul_of_nonneg_left hsc_le (by norm_num))
        (mul_le_mul_of_nonneg_left hsc_le (by positivity))
    have hs_le1 : s ≤ 1 := by
      simpa [dyadicScale_zero] using dyadicScale_antitone (Nat.zero_le m)
    have hδ_s1 : δ_sc m ≤ (1 / 4) * s := min_le_left _ _
    have hδ_s2 : δ_sc m ≤ (ε_flat / 40) * s := min_le_right _ _
    set r₁ : ℝ := 12 * s + 2 * δ_sc m
    have hr₁_pos : 0 < r₁ := by dsimp only [r₁]; positivity
    have hr₁_le : r₁ ≤ 13 * s := by dsimp only [r₁]; linarith
    have hfl_r1 : IsBilateralFlatWith E_inf x (12 * s + 2 * δ_sc m) (ε_flat / 4 * (13 * s / r₁)) :=
      isBilateralFlatWith_of_subset_radius hxE hr₁_pos hr₁_le (by nlinarith) hfl_inf
    set t₁ : ℝ := ε_flat / 4 * (13 * s / r₁)
    have ht₁_nn : 0 ≤ t₁ := by dsimp only [t₁]; positivity
    have ht₁_le : t₁ ≤ (13 / 48 : ℝ) * ε_flat := by
      dsimp only [t₁]
      have hdiv : 13 * s / r₁ ≤ 13 / 12 := by
        rw [div_le_div_iff₀ hr₁_pos (by norm_num)]; dsimp only [r₁]; linarith
      nlinarith
    have h12 : ∀ y ∈ E_inf ∩ Metric.closedBall x (12 * s + 2 * δ_sc m + t₁ * (12 * s + 2 * δ_sc m)),
        ∃ w ∈ E (φ j), dist y w ≤ δ_sc m := fun y ⟨hyE, hyB⟩ ↦ by
      have hy20 : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 20 := by
        rw [Metric.mem_closedBall, dist_zero_right] at hx2 ⊢
        have hd : dist y x ≤ r₁ + t₁ * r₁ := Metric.mem_closedBall.mp hyB
        have htri : ‖y‖ ≤ ‖x‖ + dist y x := by
          simpa [dist_eq_norm] using norm_le_norm_add_norm_sub' y x
        have ht1_1 : t₁ ≤ 13 / 48 := by linarith
        have hr1_13 : r₁ ≤ 13 := by linarith
        have ht1r1 : t₁ * r₁ ≤ (13 / 48 : ℝ) * 13 := by nlinarith
        linarith
      obtain ⟨w, hwE, hwy⟩ := Metric.mem_thickening_iff.mp (hH1 ⟨hyE, hy20⟩)
      exact ⟨w, hwE, hwy.le.trans hδ_le⟩
    have h21 : ∀ w ∈ E (φ j) ∩ Metric.closedBall z (12 * s),
        ∃ y ∈ E_inf, dist w y ≤ δ_sc m := fun w ⟨hwE, hwB⟩ ↦ by
      have hw20 : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 20 := by
        rw [Metric.mem_closedBall, dist_zero_right] at hz2 ⊢
        have hd : dist w z ≤ 12 * s := Metric.mem_closedBall.mp hwB
        have htri : ‖w‖ ≤ ‖z‖ + dist w z := by
          simpa [dist_eq_norm] using norm_le_norm_add_norm_sub' w z
        linarith
      obtain ⟨y, hyE, hwy⟩ := Metric.mem_thickening_iff.mp (hH2 ⟨hwE, hw20⟩)
      exact ⟨y, hyE, hwy.le.trans hδ_le⟩
    have hxz : dist x z ≤ δ_sc m := by rw [dist_comm]; exact (Metric.mem_ball.mp hzx).le
    have hfl_j := isBilateralFlatWith_of_local_hausdorff (by positivity : 0 < 12 * s)
      (hδ_sc_pos m).le hxz h12 h21 hfl_r1
    have ht_le : t₁ * (1 + 2 * δ_sc m / (12 * s)) + 15 * δ_sc m / (12 * s) ≤ ε_flat := by
      have h1 : 2 * δ_sc m / (12 * s) ≤ 1 / 24 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have h2 : 15 * δ_sc m / (12 * s) ≤ ε_flat / 32 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      nlinarith
    exact hz_nf m (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm_Icc).1,
      hm_le.trans (Nat.add_le_add_left hKj k_min)⟩)
      (isBilateralFlatWith_mono (by positivity) ht_le hfl_j)
  by_cases hFne : (F K₀).Nonempty
  · let T_th : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))) :=
      fun m ↦ Metric.thickening (1 / ((m : ℝ) + 1)) (F K₀)
    have hT_anti : Antitone T_th := fun m₁ m₂ hm ↦ Metric.thickening_mono
      (one_div_le_one_div_of_le (by positivity)
        (by linarith [Nat.cast_le (α := ℝ).mpr hm])) (F K₀)
    have hT_inter : (⋂ m, T_th m) = F K₀ := by
      ext z; simp only [Set.mem_iInter, T_th, Metric.mem_thickening_iff_infDist_lt hFne]
      exact ⟨fun hz ↦ ((hF_closed K₀).mem_iff_infDist_zero hFne).mpr (le_antisymm
          (ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat
            (Eventually.of_forall fun m ↦ (hz m).le)) Metric.infDist_nonneg),
        fun hz m ↦ by rw [Metric.infDist_zero_of_mem hz]; positivity⟩
    have hT0_fin : μ_inf (T_th 0) ≠ ⊤ := by
      have hsub : T_th 0 ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 4 := fun z hz ↦ by
        obtain ⟨y, hyF, hyz⟩ := Metric.mem_thickening_iff.mp hz
        rw [Metric.mem_ball, dist_zero_right]
        have hy2 : ‖y‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hyF.1
        have htri : ‖z‖ ≤ ‖y‖ + dist z y := by
          simpa [dist_eq_norm] using norm_le_norm_add_norm_sub' z y
        have h1 : (1 : ℝ) / ((0 : ℕ) + 1 : ℝ) = 1 := by norm_num
        rw [h1] at hyz; linarith
      exact ((measure_mono hsub).trans_lt
        ((hADR_inf.hasUpperGrowth.2 0 4 (by norm_num)).trans_lt ENNReal.ofReal_lt_top)).ne
    have hT_lim : Tendsto (fun m ↦ μ_inf (T_th m)) atTop (𝓝 (μ_inf (F K₀))) := by
      rw [← hT_inter]
      exact tendsto_measure_iInter_atTop
        (fun m ↦ Metric.isOpen_thickening.measurableSet.nullMeasurableSet) hT_anti ⟨0, hT0_fin⟩
    obtain ⟨m₀, hm₀⟩ := (hT_lim.eventually (Iio_mem_nhds hK₀)).exists
    set δ₀ : ℝ := 1 / ((m₀ : ℝ) + 1); have hδ₀ : 0 < δ₀ := by positivity
    let ψ_bump : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
      fun z ↦ max 0 (1 - Metric.infDist z (F K₀) / δ₀)
    have hψ_cont : Continuous ψ_bump := continuous_const.max
      (continuous_const.sub ((Metric.continuous_infDist_pt (F K₀)).div_const δ₀))
    have hψ_cs : HasCompactSupport ψ_bump := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 + δ₀)) fun z hz ↦ ?_
      have hlt : Metric.infDist z (F K₀) < δ₀ := by
        by_contra hge; push Not at hge
        have h1 : 1 - Metric.infDist z (F K₀) / δ₀ ≤ 0 := by
          linarith [(one_le_div hδ₀).mpr hge]
        exact hz (by simp [ψ_bump, max_eq_left h1])
      obtain ⟨y, hyF, hyz⟩ := (Metric.infDist_lt_iff hFne).mp hlt
      rw [Metric.mem_closedBall, dist_zero_right]
      have hy2 : ‖y‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hyF.1
      have htri : ‖z‖ ≤ ‖y‖ + dist z y := by
        simpa [dist_eq_norm] using norm_le_norm_add_norm_sub' z y
      linarith
    have hψ_inf_lt : ∫ z, ψ_bump z ∂μ_inf < κ / 2 := by
      let _ := hADR_inf.hasUpperGrowth.isLocallyFiniteMeasure
      have hint_ψ : Integrable ψ_bump μ_inf := hψ_cont.integrable_of_hasCompactSupport hψ_cs
      have hT_fin : μ_inf (T_th m₀) < ⊤ :=
        lt_of_lt_of_le (hm₀.trans_le le_rfl) ENNReal.ofReal_lt_top.le
      have hint_ind : Integrable ((T_th m₀).indicator (fun _ ↦ (1 : ℝ))) μ_inf :=
        (integrableOn_const (hs := hT_fin.ne)).integrable_indicator
          Metric.isOpen_thickening.measurableSet
      have hpt : ∀ z, ψ_bump z ≤ (T_th m₀).indicator (fun _ ↦ (1 : ℝ)) z := fun z ↦ by
        by_cases hz : z ∈ T_th m₀
        · rw [Set.indicator_of_mem hz]
          exact max_le (by norm_num) (by
            linarith [div_nonneg (Metric.infDist_nonneg (x := z) (s := F K₀)) hδ₀.le])
        · rw [Set.indicator_of_notMem hz]
          have hge : δ₀ ≤ Metric.infDist z (F K₀) := by
            by_contra hlt; push Not at hlt
            exact hz ((Metric.mem_thickening_iff_infDist_lt hFne).mpr hlt)
          have h1 : 1 - Metric.infDist z (F K₀) / δ₀ ≤ 0 := by
            linarith [(one_le_div hδ₀).mpr hge]
          simp [ψ_bump, max_eq_left h1]
      calc ∫ z, ψ_bump z ∂μ_inf
          ≤ ∫ z, (T_th m₀).indicator (fun _ ↦ (1 : ℝ)) z ∂μ_inf :=
              integral_mono hint_ψ hint_ind hpt
        _ = μ_inf.real (T_th m₀) := by
              rw [integral_indicator_const _ Metric.isOpen_thickening.measurableSet, smul_eq_mul,
                mul_one]
        _ < κ / 2 := ENNReal.toReal_lt_of_lt_ofReal (hm₀.trans
              ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)))
    have hweak_ev : ∀ᶠ j in atTop, ∫ z, ψ_bump z ∂μ (φ j) < 3 * κ / 4 :=
      (hweak ψ_bump hψ_cont hψ_cs).eventually (Iio_mem_nhds (by linarith))
    obtain ⟨j, hj_sub, hj_int⟩ := (hbad_sub.and hweak_ev).exists
    let _ := (hloc (φ j)).hasUpperGrowth.isLocallyFiniteMeasure
    have hint_j : Integrable ψ_bump (μ (φ j)) := hψ_cont.integrable_of_hasCompactSupport hψ_cs
    have hF_fin_j : μ (φ j) (F K₀) < ⊤ :=
      (measure_mono (Set.sdiff_subset.trans
        (Metric.closedBall_subset_ball (by norm_num : (2 : ℝ) < 3)))).trans_lt
        (((hloc (φ j)).hasUpperGrowth.2 0 3 (by norm_num)).trans_lt ENNReal.ofReal_lt_top)
    have hint_ind_j : Integrable ((F K₀).indicator (fun _ ↦ (1 : ℝ))) (μ (φ j)) :=
      (integrableOn_const (hs := hF_fin_j.ne)).integrable_indicator (hF_closed K₀).measurableSet
    have hpt_j : ∀ z, (F K₀).indicator (fun _ ↦ (1 : ℝ)) z ≤ ψ_bump z := fun z ↦ by
      by_cases hz : z ∈ F K₀
      · rw [Set.indicator_of_mem hz]; simp [ψ_bump, Metric.infDist_zero_of_mem hz]
      · rw [Set.indicator_of_notMem hz]; exact le_max_left _ _
    have hle_j : (μ (φ j)).real (F K₀) ≤ ∫ z, ψ_bump z ∂μ (φ j) := by
      have h1 := integral_mono hint_ind_j hint_j hpt_j
      rwa [integral_indicator_const _ (hF_closed K₀).measurableSet, smul_eq_mul, mul_one] at h1
    have hbad_le : μ (φ j) {z ∈ E (φ j) ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 2 |
        ∀ m ∈ Finset.Icc k_min (k_min + φ j),
          ¬ IsBilateralFlatWith (E (φ j)) z (12 * tenScale m) ε_flat} ≤
        ENNReal.ofReal (3 * κ / 4) := by
      calc μ (φ j) {z ∈ E (φ j) ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 2 |
              ∀ m ∈ Finset.Icc k_min (k_min + φ j),
                ¬ IsBilateralFlatWith (E (φ j)) z (12 * tenScale m) ε_flat}
          ≤ μ (φ j) (F K₀) := measure_mono hj_sub
        _ = ENNReal.ofReal ((μ (φ j)).real (F K₀)) := (ENNReal.ofReal_toReal hF_fin_j.ne).symm
        _ ≤ ENNReal.ofReal (3 * κ / 4) := ENNReal.ofReal_le_ofReal (by linarith)
    have hlt := lt_of_lt_of_le (hbad_gt (φ j)) hbad_le
    linarith [(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlt.le]
  · rw [Set.not_nonempty_iff_eq_empty] at hFne
    obtain ⟨j, hj_sub⟩ := hbad_sub.exists
    rw [hFne, Set.subset_empty_iff] at hj_sub
    have hgt := hbad_gt (φ j)
    rw [hj_sub, measure_empty] at hgt
    exact not_lt_of_ge bot_le hgt

/-- Original-scale wrapper for `compactness_escape_to_flat` on an `(n, C)`-AD-regular set `E`. -/
theorem escape_to_flat_of_wideShellEnergy {C ε_flat κ : ℝ} (hn : 1 ≤ n) (hC : 0 < C)
    (hε_pos : 0 < ε_flat) (hε_le : ε_flat ≤ 1) (hκ : 0 < κ) (k_min : ℕ) :
    ∃ (K_esc L M : ℕ) (R_max η : ℝ), k_min ≤ K_esc ∧ 0 < R_max ∧ 0 < η ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄, IsADRegularSetWith n C E →
        ∀ ⦃x₀ : EuclideanSpace ℝ (Fin (n + 1))⦄, x₀ ∈ E →
        ∀ ⦃r : ℝ⦄, 0 < r → ENNReal.ofReal (R_max * r) ≤ Metric.ediam E →
        wideShellEnergy n E x₀ r L M ≤ η →
        (μH[n].restrict E)
          {z ∈ E ∩ Metric.closedBall x₀ (2 * r) |
            ∀ m ∈ Finset.Icc k_min K_esc,
              ¬ IsBilateralFlatWith E z (12 * tenScale m * r) ε_flat} ≤
          ENNReal.ofReal (κ * r ^ n) := by
  obtain ⟨K_esc, L, M, R_max, η, hK_ge, hR_max, hη, hcomp⟩ :=
    compactness_escape_to_flat hn
      (by positivity : 0 < (5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C) hε_pos hε_le hκ k_min
  refine ⟨K_esc, L, M, R_max, η, hK_ge, hR_max, hη, fun E hE x₀ hx₀ r hr hdiam hen ↦ ?_⟩
  set E' := (fun y ↦ r⁻¹ • (y - x₀)) '' E; set μ' := rescaleMeasure n x₀ r (μH[n].restrict E)
  have hbad' := hcomp (isLocalADRMeasureWith_rescale hn hR_max hE hx₀ hr hdiam)
    (wideShell_lintegral_le_of_energy hn hR_max hE hx₀ hr hdiam hen)
  let Bad := {z ∈ E ∩ Metric.closedBall x₀ (2 * r) |
    ∀ m ∈ Finset.Icc k_min K_esc, ¬ IsBilateralFlatWith E z (12 * tenScale m * r) ε_flat}
  let Bad' := {z ∈ E' ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 2 |
    ∀ m ∈ Finset.Icc k_min K_esc, ¬ IsBilateralFlatWith E' z (12 * tenScale m) ε_flat}
  let T_map : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun y ↦ r⁻¹ • (y - x₀)
  have hT_pre : Bad ⊆ T_map ⁻¹' Bad' := fun z ⟨⟨hzE, hzB⟩, hznf⟩ ↦ by
    refine ⟨⟨⟨z, hzE, rfl⟩, ?_⟩, fun m hm hfl' ↦ hznf m hm (isBilateralFlatWith_of_rescale hr hfl')⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hzB
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact (inv_mul_le_iff₀ hr).mpr (by linarith)
  let S' := toMeasurable μ' Bad'
  have hT_meas : Measurable T_map := (measurable_id.sub measurable_const).const_smul r⁻¹
  have hmap_eq : μ' S' = ENNReal.ofReal (r ^ (-(n : ℝ))) * (μH[n].restrict E) (T_map ⁻¹' S') := by
    dsimp only [μ', rescaleMeasure]
    rw [smul_apply, smul_eq_mul, Measure.map_apply hT_meas (measurableSet_toMeasurable μ' Bad')]
  have hmul : (μH[n].restrict E) (T_map ⁻¹' S') = ENNReal.ofReal (r ^ (n : ℝ)) * μ' S' := by
    rw [hmap_eq, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
      ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  calc (μH[n].restrict E) Bad
      ≤ (μH[n].restrict E) (T_map ⁻¹' S') :=
        measure_mono (hT_pre.trans (Set.preimage_mono (subset_toMeasurable μ' Bad')))
    _ = ENNReal.ofReal (r ^ (n : ℝ)) * μ' Bad' := by rw [hmul, measure_toMeasurable Bad']
    _ ≤ ENNReal.ofReal (r ^ (n : ℝ)) * ENNReal.ofReal κ := mul_le_mul_right hbad' _
    _ = ENNReal.ofReal (κ * r ^ n) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), Real.rpow_natCast, mul_comm]

end CompactnessEscapeToFlat
end
end PaperLib.MeasureTheory
