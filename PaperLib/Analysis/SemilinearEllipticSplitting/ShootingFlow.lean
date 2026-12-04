/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SemilinearEllipticSplitting.SingularODE

/-!
# Canonical Radial Ground-State Shooting Flow

Using the unified singular radial ODE solver in `SingularODE`, this module constructs the global
shooting flow `(radU, radV)` and its linearized variation `(radPhi, radPhi')` for
$$u''(r) + \frac{N - 1}{r} u'(r) = g(u(r)), \qquad u(0) = \alpha,\quad u'(0) = 0,$$
where $g(u) = u - (\max(0, u))^{p - 1}$.

Energy monotonicity yields an unconditional a priori upper bound `radU α r < radBox p E₀` on
all of $[0, \infty)$, so the clamped solution solves the unclamped ODE globally. From
`singularODE_dist_bound`, we derive:
* `radU_lipschitz_in_alpha`: uniform Lipschitz dependence of `(radU, radV)` on `α`,
* `radPhi_uniform_continuous_in_alpha`: uniform continuous dependence of `(radPhi, radPhi')`,
* `radU_taylor_in_alpha`: second-order `O((α - α₀)^2)` expansion of `(radU, radV)` wherever
  `radU α₀ > 0`.
-/

public section

open Filter MeasureTheory Set Topology

namespace TauCeti

section ShootingFlow

/-- Radial energy functional `E(u, v) = v^2 / 2 + (max 0 u)^p / p - u^2 / 2`. -/
@[expose] noncomputable def radEnergy (p u v : ℝ) : ℝ :=
  v ^ 2 / 2 + (max 0 u) ^ p / p - u ^ 2 / 2

lemma radEnergy_def (p u v : ℝ) :
    radEnergy p u v = v ^ 2 / 2 + (max 0 u) ^ p / p - u ^ 2 / 2 := rfl

@[simp]
lemma radEnergy_zero_zero {p : ℝ} (hp : 2 < p) : radEnergy p 0 0 = 0 := by
  simp [radEnergy, Real.zero_rpow (by linarith : p ≠ 0)]

/-- Upper a priori box bound for `u` given `radEnergy p u v ≤ E₀`. -/
@[expose] noncomputable def radBox (p E₀ : ℝ) : ℝ :=
  max (p ^ (1 / (p - 2))) (Real.sqrt (2 * E₀)) + 2

lemma radBox_def (p E₀ : ℝ) :
    radBox p E₀ = max (p ^ (1 / (p - 2))) (Real.sqrt (2 * E₀)) + 2 := rfl

lemma radBox_pos {p E₀ : ℝ} (hp : 2 < p) : 0 < radBox p E₀ := by
  unfold radBox
  have h1 : 0 < p ^ (1 / (p - 2)) := Real.rpow_pos_of_pos (by linarith) _
  linarith [le_max_left (p ^ (1 / (p - 2))) (Real.sqrt (2 * E₀))]

/-- Unconditional upper bound on `u` from an upper bound on `radEnergy p u v`. -/
lemma le_radBox_sub_two_of_radEnergy_le {p E₀ u v : ℝ} (hp : 2 < p)
    (hE : radEnergy p u v ≤ E₀) : u ≤ radBox p E₀ - 2 := by
  unfold radBox
  rw [add_sub_cancel_right]
  by_cases hu : u ≤ p ^ (1 / (p - 2))
  · exact hu.trans (le_max_left _ _)
  · push Not at hu
    have hbase_pos : 0 < p ^ (1 / (p - 2)) := Real.rpow_pos_of_pos (by linarith) _
    have hu_pos : 0 < u := lt_trans hbase_pos hu
    have hpow_ge : p ≤ u ^ (p - 2) := by
      have h1 := Real.rpow_le_rpow hbase_pos.le hu.le (by linarith : 0 ≤ p - 2)
      rwa [← Real.rpow_mul (by linarith), one_div_mul_cancel (by linarith : p - 2 ≠ 0),
        Real.rpow_one] at h1
    have hup_ge : p * u ^ 2 ≤ u ^ p := by
      have hsplit : u ^ p = u ^ (p - 2) * u ^ 2 := by
        conv_lhs => rw [show p = (p - 2) + 2 by ring, Real.rpow_add hu_pos, Real.rpow_two]
      rw [hsplit]
      nlinarith [sq_nonneg u]
    have hdiv_ge : u ^ 2 ≤ u ^ p / p := (le_div_iff₀ (by linarith)).mpr (by linarith)
    have hu2_le : u ^ 2 / 2 ≤ E₀ := by
      have hmax : max 0 u = u := max_eq_right hu_pos.le
      unfold radEnergy at hE
      rw [hmax] at hE
      nlinarith [sq_nonneg v]
    have hsqrt : u ≤ Real.sqrt (2 * E₀) := by
      rw [← Real.sqrt_sq hu_pos.le]
      exact Real.sqrt_le_sqrt (by linarith)
    exact hsqrt.trans (le_max_right _ _)

/-- Energy monotonicity along any solution of the unclamped radial ODE. -/
lemma radEnergy_antitone {N : ℕ} (hN : 1 ≤ N) {p a b : ℝ} (hp : 2 < p) (ha : 0 ≤ a) (hab : a ≤ b)
    {u v : ℝ → ℝ} (huc : ContinuousOn u (Icc a b)) (hvc : ContinuousOn v (Icc a b))
    (hud : ∀ r ∈ Ioo a b, HasDerivAt u (v r) r)
    (hvd : ∀ r ∈ Ioo a b, HasDerivAt v (-(((N : ℝ) - 1) / r) * v r + gExt p (u r)) r) :
    radEnergy p (u b) (v b) ≤ radEnergy p (u a) (v a) := by
  have hcont : ContinuousOn (fun r ↦ radEnergy p (u r) (v r)) (Icc a b) := by
    unfold radEnergy
    have h1 : ContinuousOn (fun r ↦ (v r) ^ 2 / 2) (Icc a b) := (hvc.pow 2).div_const 2
    have hpowc : Continuous fun t : ℝ ↦ (max 0 t) ^ p :=
      (continuous_const.max continuous_id).rpow_const fun _ ↦ Or.inr (by linarith)
    have h2 : ContinuousOn (fun r ↦ (max 0 (u r)) ^ p / p) (Icc a b) :=
      (hpowc.comp_continuousOn huc).div_const p
    have h3 : ContinuousOn (fun r ↦ (u r) ^ 2 / 2) (Icc a b) := (huc.pow 2).div_const 2
    exact (h1.add h2).sub h3
  have hderiv : ∀ r ∈ Ioo a b,
      HasDerivAt (fun s ↦ radEnergy p (u s) (v s)) (-(((N : ℝ) - 1) / r) * (v r) ^ 2) r := by
    intro r hr
    have h1 : HasDerivAt (fun s ↦ (v s) ^ 2 / 2)
        (v r * (-(((N : ℝ) - 1) / r) * v r + gExt p (u r))) r := by
      convert ((hvd r hr).pow 2).div_const 2 using 1
      ring
    have h2 : HasDerivAt (fun s ↦ (max 0 (u s)) ^ p / p - (u s) ^ 2 / 2)
        (-gExt p (u r) * v r) r :=
      (hasDerivAt_radPotential hp (u r)).comp r (hud r hr)
    convert h1.add h2 using 1
    · funext s; simp [radEnergy]; ring
    · ring
  have hnonpos : ∀ r ∈ Ioo a b, deriv (fun s ↦ radEnergy p (u s) (v s)) r ≤ 0 := by
    intro r hr
    rw [(hderiv r hr).deriv]
    have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have hr_pos : 0 < r := lt_of_le_of_lt ha hr.1
    have hpos : 0 ≤ (((N : ℝ) - 1) / r) * (v r) ^ 2 := by positivity
    linarith
  exact antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont
    (fun r hr ↦ by
      rw [interior_Icc] at hr
      exact (hderiv r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ by rw [interior_Icc] at hr; exact hnonpos r hr)
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

/-- Canonical global shooting pair `(radU, radV)` for `α ≥ 0`. -/
private noncomputable def radPair (N : ℕ) (hN : 1 ≤ N) {p : ℝ} (hp : 2 < p) (α : ℝ) :
    ℝ → ℝ × ℝ :=
  let E₀ : ℝ := max 1 ((max 0 α) ^ p / p)
  let M : ℝ := radBox p E₀
  let K : ℝ := gLipConst p M
  let δ : ℝ := 1 / Real.sqrt (K + 1)
  have hK : 0 < K := gLipConst_pos hp
  have hδ : 0 < δ := div_pos zero_lt_one (Real.sqrt_pos.mpr (by linarith))
  have hδK : δ ^ 2 * K ≤ 1 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
    calc 1 / (K + 1) * K = K / (K + 1) := by ring
      _ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hHc : Continuous (Function.uncurry fun (_ : ℝ) (y : ℝ) ↦ gClamp p M y) :=
    (continuous_gClamp hp).comp continuous_snd
  have hH0 : ∀ _ : ℝ, |gClamp p M 0| ≤ 0 := by
    intro _; rw [gClamp_zero hp, abs_zero]
  have hHlip : ∀ (_ : ℝ) y₁ y₂, |gClamp p M y₁ - gClamp p M y₂| ≤ K * |y₁ - y₂| :=
    fun _ y₁ y₂ ↦ abs_gClamp_sub_le hp y₁ y₂
  singularSolPair hN hδ hK hδK le_rfl hHc hH0 hHlip α

/-- Canonical shooting profile `u(r, α)` solving `u'' + ((N - 1)/r) u' = gExt p u` with
`u(0) = α`, `u'(0) = 0`. -/
noncomputable def radU (N : ℕ) (hN : 1 ≤ N) {p : ℝ} (hp : 2 < p) (α r : ℝ) : ℝ :=
  (radPair N hN hp α r).1

/-- Derivative `u'(r, α)` of the canonical shooting profile. -/
noncomputable def radV (N : ℕ) (hN : 1 ≤ N) {p : ℝ} (hp : 2 < p) (α r : ℝ) : ℝ :=
  (radPair N hN hp α r).2

/-- The canonical shooting pair `(radU, radV)` satisfies the unclamped radial ODE globally on
`[0, ∞)` and stays strictly below `radBox p (max 1 (α^p / p))`. -/
theorem radU_spec {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 2 < p) {α : ℝ} (hα : 0 ≤ α) :
    radU N hN hp α 0 = α ∧ radV N hN hp α 0 = 0 ∧
    Continuous (radU N hN hp α) ∧ Continuous (radV N hN hp α) ∧
    (∀ r : ℝ, 0 ≤ r → radU N hN hp α r < radBox p (max 1 (α ^ p / p))) ∧
    (∀ r : ℝ, 0 < r → HasDerivAt (radU N hN hp α) (radV N hN hp α r) r) ∧
    (∀ r : ℝ, 0 < r →
      HasDerivAt (radV N hN hp α)
        (-(((N : ℝ) - 1) / r) * radV N hN hp α r + gExt p (radU N hN hp α r)) r) := by
  set E₀ : ℝ := max 1 (α ^ p / p)
  set M : ℝ := radBox p E₀
  have hmaxα : max 0 α = α := max_eq_right hα
  have hKpos : 0 < gLipConst p (radBox p (max 1 ((max 0 α) ^ p / p))) := gLipConst_pos hp
  have hspec := singularSolPair_spec hN
    (δ := 1 / Real.sqrt (gLipConst p (radBox p (max 1 ((max 0 α) ^ p / p))) + 1))
    (K := gLipConst p (radBox p (max 1 ((max 0 α) ^ p / p))))
    (C₀ := 0) (H := fun _ y ↦ gClamp p (radBox p (max 1 ((max 0 α) ^ p / p))) y)
    (div_pos zero_lt_one (Real.sqrt_pos.mpr (by linarith))) hKpos
    (by
      rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
      calc 1 / (gLipConst p _ + 1) * gLipConst p _ = gLipConst p _ / (gLipConst p _ + 1) := by ring
        _ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith))
    le_rfl ((continuous_gClamp hp).comp continuous_snd)
    (fun _ ↦ by rw [gClamp_zero hp, abs_zero])
    (fun _ y₁ y₂ ↦ abs_gClamp_sub_le hp y₁ y₂) α
  obtain ⟨hu0, hv0, huc, hvc, hud, hvd_clamp⟩ := hspec
  change radU N hN hp α 0 = α at hu0
  change radV N hN hp α 0 = 0 at hv0
  change Continuous (radU N hN hp α) at huc
  change Continuous (radV N hN hp α) at hvc
  change ∀ r : ℝ, 0 < r → HasDerivAt (radU N hN hp α) (radV N hN hp α r) r at hud
  change ∀ r : ℝ, 0 < r →
    HasDerivAt (radV N hN hp α)
      (-(((N : ℝ) - 1) / r) * radV N hN hp α r +
        gClamp p (radBox p (max 1 ((max 0 α) ^ p / p))) (radU N hN hp α r)) r at hvd_clamp
  simp only [hmaxα] at hvd_clamp
  have hE_init : radEnergy p (radU N hN hp α 0) (radV N hN hp α 0) ≤ E₀ := by
    rw [hu0, hv0]
    unfold radEnergy
    rw [hmaxα]
    have h1 : α ^ p / p ≤ E₀ := le_max_right _ _
    nlinarith [sq_nonneg α]
  have hltM : ∀ r : ℝ, 0 ≤ r → radU N hN hp α r < M := by
    by_contra hnot
    push Not at hnot
    set S : Set ℝ := {r : ℝ | 0 ≤ r ∧ M ≤ radU N hN hp α r}
    have hS_ne : S.Nonempty := hnot
    have hS_bdd : BddBelow S := ⟨0, fun r hr ↦ hr.1⟩
    set r_star : ℝ := sInf S
    have hr_star_nn : 0 ≤ r_star := le_csInf hS_ne fun r hr ↦ hr.1
    have hS_closed : IsClosed S := isClosed_Ici.inter (isClosed_le continuous_const huc)
    have hr_star_mem : r_star ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hu_le_on : ∀ r ∈ Icc 0 r_star, radU N hN hp α r ≤ M := by
      intro r hr
      rcases eq_or_lt_of_le hr.2 with rfl | hlt
      · by_contra hgt
        push Not at hgt
        have hopen : IsOpen {s : ℝ | M < radU N hN hp α s} := isOpen_lt continuous_const huc
        have hmem_nhds := hopen.mem_nhds hgt
        rw [Metric.mem_nhds_iff] at hmem_nhds
        obtain ⟨ε, hε, hball⟩ := hmem_nhds
        have hr_pos : 0 < r_star := by
          rcases eq_or_lt_of_le hr_star_nn with h0 | hpos
          · have h0lt : radU N hN hp α 0 ≤ M - 2 := le_radBox_sub_two_of_radEnergy_le hp hE_init
            linarith [hr_star_mem.2, h0 ▸ h0lt]
          · exact hpos
        set r' : ℝ := max 0 (r_star - ε / 2)
        have hr'_in : r' ∈ S := by
          refine ⟨le_max_left _ _, le_of_lt (hball ?_)⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [le_max_right (0 : ℝ) (r_star - ε / 2),
            max_le hr_star_nn (show r_star - ε / 2 ≤ r_star by linarith)]
        have hle := csInf_le hS_bdd hr'_in
        have hr'_lt : r' < r_star := max_lt hr_pos (by linarith)
        linarith
      · by_contra hgt
        push Not at hgt
        linarith [csInf_le hS_bdd ⟨hr.1, le_of_lt hgt⟩]
    have hvd_unclamp : ∀ r ∈ Ioo 0 r_star,
        HasDerivAt (radV N hN hp α)
          (-(((N : ℝ) - 1) / r) * radV N hN hp α r + gExt p (radU N hN hp α r)) r := by
      intro r hr
      have hcl := hvd_clamp r hr.1
      rwa [gClamp_eq_gExt (hu_le_on r ⟨hr.1.le, hr.2.le⟩)] at hcl
    have hE_le := radEnergy_antitone hN hp le_rfl hr_star_nn huc.continuousOn hvc.continuousOn
      (fun r hr ↦ hud r hr.1) hvd_unclamp
    have hu_bound := le_radBox_sub_two_of_radEnergy_le hp (hE_le.trans hE_init)
    linarith [hr_star_mem.2]
  refine ⟨hu0, hv0, huc, hvc, hltM, hud, fun r hr ↦ ?_⟩
  have hcl := hvd_clamp r hr
  rwa [gClamp_eq_gExt (hltM r hr.le).le] at hcl

/-- Canonical linearized variation pair `(radPhi, radPhi')` solving
`φ'' + ((N - 1)/r) φ' = gExtDeriv p (radU α r) * φ` with `φ(0) = 1`, `φ'(0) = 0`. -/
private noncomputable def radPhiPair (N : ℕ) (hN : 1 ≤ N) {p : ℝ} (hp : 2 < p) (α : ℝ) :
    ℝ → ℝ × ℝ :=
  let E₀ : ℝ := max 1 ((max 0 α) ^ p / p)
  let M : ℝ := radBox p E₀
  let K : ℝ := gLipConst p M
  let δ : ℝ := 1 / Real.sqrt (K + 1)
  let u := radU N hN hp α
  have hK : 0 < K := gLipConst_pos hp
  have hδ : 0 < δ := div_pos zero_lt_one (Real.sqrt_pos.mpr (by linarith))
  have hδK : δ ^ 2 * K ≤ 1 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
    calc 1 / (K + 1) * K = K / (K + 1) := by ring
      _ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have huc : Continuous u := by
    unfold u radU radPair
    exact (singularSolPair_spec hN _ _ _ _ _ _ _ _).2.2.1
  have hHc : Continuous (Function.uncurry fun r y : ℝ ↦ gClampDeriv p M (u r) * y) :=
    (((continuous_gClampDeriv hp).comp huc).comp continuous_fst).mul continuous_snd
  have hH0 : ∀ r : ℝ, |gClampDeriv p M (u r) * 0| ≤ 0 := fun _ ↦ by simp
  have hHlip : ∀ r y₁ y₂ : ℝ,
      |gClampDeriv p M (u r) * y₁ - gClampDeriv p M (u r) * y₂| ≤ K * |y₁ - y₂| :=
    fun r y₁ y₂ ↦ by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_gClampDeriv_le hp (u r)) (abs_nonneg _)
  singularSolPair hN hδ hK hδK le_rfl hHc hH0 hHlip 1

/-- Canonical linearized variation `φ(r, α)` of `radU` with `φ(0) = 1`, `φ'(0) = 0`. -/
noncomputable def radPhi (N : ℕ) (hN : 1 ≤ N) {p : ℝ} (hp : 2 < p) (α r : ℝ) : ℝ :=
  (radPhiPair N hN hp α r).1

/-- Derivative `φ'(r, α)` of the canonical linearized variation. -/
noncomputable def radPhi' (N : ℕ) (hN : 1 ≤ N) {p : ℝ} (hp : 2 < p) (α r : ℝ) : ℝ :=
  (radPhiPair N hN hp α r).2

/-- Global ODE specification for `(radPhi, radPhi')` on `[0, ∞)`. -/
theorem radPhi_spec {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 2 < p) {α : ℝ} (hα : 0 ≤ α) :
    radPhi N hN hp α 0 = 1 ∧ radPhi' N hN hp α 0 = 0 ∧
    Continuous (radPhi N hN hp α) ∧ Continuous (radPhi' N hN hp α) ∧
    (∀ r : ℝ, 0 < r → HasDerivAt (radPhi N hN hp α) (radPhi' N hN hp α r) r) ∧
    (∀ r : ℝ, 0 < r →
      HasDerivAt (radPhi' N hN hp α)
        (-(((N : ℝ) - 1) / r) * radPhi' N hN hp α r +
          gExtDeriv p (radU N hN hp α r) * radPhi N hN hp α r) r) := by
  have hKpos : 0 < gLipConst p (radBox p (max 1 ((max 0 α) ^ p / p))) := gLipConst_pos hp
  have hspec := singularSolPair_spec hN
    (δ := 1 / Real.sqrt (gLipConst p (radBox p (max 1 ((max 0 α) ^ p / p))) + 1))
    (K := gLipConst p (radBox p (max 1 ((max 0 α) ^ p / p))))
    (C₀ := 0)
    (H := fun r y ↦ gClampDeriv p (radBox p (max 1 ((max 0 α) ^ p / p))) (radU N hN hp α r) * y)
    (div_pos zero_lt_one (Real.sqrt_pos.mpr (by linarith))) hKpos
    (by
      rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
      calc 1 / (gLipConst p _ + 1) * gLipConst p _ = gLipConst p _ / (gLipConst p _ + 1) := by ring
        _ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith))
    le_rfl
    ((((continuous_gClampDeriv hp).comp (radU_spec hN hp hα).2.2.1).comp continuous_fst).mul
      continuous_snd)
    (fun _ ↦ by simp)
    (fun r y₁ y₂ ↦ by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_gClampDeriv_le hp _) (abs_nonneg _)) 1
  obtain ⟨hφ0, hψ0, hφc, hψc, hφd, hψd⟩ := hspec
  change radPhi N hN hp α 0 = 1 at hφ0
  change radPhi' N hN hp α 0 = 0 at hψ0
  change Continuous (radPhi N hN hp α) at hφc
  change Continuous (radPhi' N hN hp α) at hψc
  change ∀ r : ℝ, 0 < r → HasDerivAt (radPhi N hN hp α) (radPhi' N hN hp α r) r at hφd
  change ∀ r : ℝ, 0 < r →
    HasDerivAt (radPhi' N hN hp α)
      (-(((N : ℝ) - 1) / r) * radPhi' N hN hp α r +
        gClampDeriv p (radBox p (max 1 ((max 0 α) ^ p / p))) (radU N hN hp α r) *
          radPhi N hN hp α r) r at hψd
  have hltM := (radU_spec hN hp hα).2.2.2.2.1
  have hmaxα : max 0 α = α := max_eq_right hα
  refine ⟨hφ0, hψ0, hφc, hψc, hφd, fun r hr ↦ ?_⟩
  have hcl := hψd r hr
  simp only [hmaxα] at hcl
  rwa [gClampDeriv_eq_gExtDeriv (hltM r hr.le).le] at hcl

/-- Uniform Lipschitz dependence of `(radU, radV)` on `α ∈ [0, A]` over any compact interval
`[0, R]`. -/
theorem radU_lipschitz_in_alpha {N : ℕ} (hN : 1 ≤ N) {p A R : ℝ} (hp : 2 < p) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ α₁ ∈ Icc (0 : ℝ) A, ∀ α₂ ∈ Icc (0 : ℝ) A, ∀ r ∈ Icc 0 R,
      |radU N hN hp α₁ r - radU N hN hp α₂ r| ≤ C * |α₁ - α₂| ∧
      |radV N hN hp α₁ r - radV N hN hp α₂ r| ≤ C * |α₁ - α₂| := by
  let M_A : ℝ := radBox p (max 1 ((max 0 A) ^ p / p))
  let K : ℝ := gLipConst p M_A
  let r₀ : ℝ := min R (1 / Real.sqrt (K + 1))
  let K_g : ℝ := 1 + ((N : ℝ) - 1) / r₀ + K
  have hK : 0 < K := gLipConst_pos hp
  have hr₀_pos : 0 < r₀ := lt_min hR (by positivity)
  set C : ℝ := max 2 (2 * K * r₀) * Real.exp (K_g * R)
  have hC_pos : 0 < C :=
    mul_pos (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) (Real.exp_pos _)
  refine ⟨C, hC_pos, fun α₁ hα₁ α₂ hα₂ r hr ↦ ?_⟩
  have hu₁ := radU_spec hN hp hα₁.1
  have hu₂ := radU_spec hN hp hα₂.1
  have hbox_mono : ∀ α ∈ Icc (0 : ℝ) A, radBox p (max 1 (α ^ p / p)) ≤ M_A := fun α hα ↦ by
    have hpow : α ^ p / p ≤ (max 0 A) ^ p / p :=
      div_le_div_of_nonneg_right
        (Real.rpow_le_rpow hα.1 (hα.2.trans (le_max_right 0 A)) (by linarith)) (by linarith)
    unfold M_A radBox
    gcongr
  have hlt₁ : ∀ t ∈ Icc 0 R, radU N hN hp α₁ t ≤ M_A :=
    fun t ht ↦ (hu₁.2.2.2.2.1 t ht.1).le.trans (hbox_mono α₁ hα₁)
  have hlt₂ : ∀ t ∈ Icc 0 R, radU N hN hp α₂ t ≤ M_A :=
    fun t ht ↦ (hu₂.2.2.2.2.1 t ht.1).le.trans (hbox_mono α₂ hα₂)
  have hcont_sub : ContinuousOn
      (fun t : ℝ ↦ t ^ (N - 1) * (gExt p (radU N hN hp α₁ t) - gExt p (radU N hN hp α₂ t)))
      (Icc 0 R) :=
    ((continuous_id.pow (N - 1)).mul
      (((continuous_gExt hp).comp hu₁.2.2.1).sub
        ((continuous_gExt hp).comp hu₂.2.2.1))).continuousOn
  have hdist := singularODE_dist_bound hN hR hK le_rfl
    (H₁ := fun _ y ↦ gExt p y) (H₂ := fun _ y ↦ gExt p y)
    hu₁.2.2.1.continuousOn hu₁.2.2.2.1.continuousOn
    hu₂.2.2.1.continuousOn hu₂.2.2.2.1.continuousOn
    hu₁.2.1 hu₂.2.1 hcont_sub
    (fun t ht ↦ by
      rw [add_zero, ← gClamp_eq_gExt (hlt₁ t ht), ← gClamp_eq_gExt (hlt₂ t ht)]
      exact abs_gClamp_sub_le hp _ _)
    (fun t ht ↦ hu₁.2.2.2.2.2.1 t ht.1) (fun t ht ↦ hu₁.2.2.2.2.2.2 t ht.1)
    (fun t ht ↦ hu₂.2.2.2.2.2.1 t ht.1) (fun t ht ↦ hu₂.2.2.2.2.2.2 t ht.1) r hr
  simp only [hu₁.1, hu₂.1, mul_zero, add_zero, gronwallBound_ε0] at hdist
  have hmax_eq : max (2 * |α₁ - α₂|) (K * (2 * |α₁ - α₂|) * r₀) =
      max 2 (2 * K * r₀) * |α₁ - α₂| := by
    have h1 : K * (2 * |α₁ - α₂|) * r₀ = (2 * K * r₀) * |α₁ - α₂| := by ring
    rw [h1, ← max_mul_of_nonneg _ _ (abs_nonneg (α₁ - α₂))]
  rw [hmax_eq, mul_right_comm] at hdist
  exact hdist

private lemma gronwallSlope_pos {N : ℕ} (hN : 1 ≤ N) {K r₀ : ℝ} (hK : 0 < K) (hr₀ : 0 < r₀) :
    0 < 1 + ((N : ℝ) - 1) / r₀ + K := by
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have : 0 ≤ ((N : ℝ) - 1) / r₀ := div_nonneg hN1 hr₀.le
  linarith

/-- Uniform continuous dependence of `(radPhi, radPhi')` on `α ≥ 0` over `[0, R]`. -/
theorem radPhi_uniform_continuous_in_alpha {N : ℕ} (hN : 1 ≤ N) {p α₀ R ε : ℝ} (hp : 2 < p)
    (hα₀ : 0 ≤ α₀) (hR : 0 < R) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α : ℝ, 0 ≤ α → |α - α₀| < δ → ∀ r ∈ Icc 0 R,
      |radPhi N hN hp α r - radPhi N hN hp α₀ r| < ε ∧
      |radPhi' N hN hp α r - radPhi' N hN hp α₀ r| < ε := by
  set A : ℝ := α₀ + 1
  obtain ⟨C_u, hCu_pos, hCu⟩ := radU_lipschitz_in_alpha hN hp (A := A) hR
  have hu₀ := radU_spec hN hp hα₀
  have hφ₀ := radPhi_spec hN hp hα₀
  obtain ⟨B_φ, hB_φ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφ₀.2.2.1.continuousOn (s := Icc 0 R))
  set B_φ' : ℝ := max 1 B_φ
  have hBφ_pos : 0 < B_φ' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨B_u0, hB_u0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hu₀.2.2.1.continuousOn (s := Icc 0 R))
  set B_u : ℝ := max 1 B_u0 + C_u
  set E_A : ℝ := max 1 (A ^ p / p)
  set M_A : ℝ := radBox p E_A
  set K : ℝ := gLipConst p M_A
  set r₀ : ℝ := min R (1 / Real.sqrt (K + 1))
  set K_g : ℝ := 1 + ((N : ℝ) - 1) / r₀ + K
  have hK : 0 < K := gLipConst_pos hp
  have hr₀_pos : 0 < r₀ := lt_min hR (by positivity)
  have hKg_pos : 0 < K_g := gronwallSlope_pos hN hK hr₀_pos
  have hcont_gron : Continuous fun η : ℝ ↦
      gronwallBound (max (r₀ ^ 2 * η) ((K * (r₀ ^ 2 * η) + η) * r₀)) K_g η R := by
    have heq : (fun η : ℝ ↦
        gronwallBound (max (r₀ ^ 2 * η) ((K * (r₀ ^ 2 * η) + η) * r₀)) K_g η R) =
        fun η : ℝ ↦ max (r₀ ^ 2 * η) ((K * (r₀ ^ 2 * η) + η) * r₀) * Real.exp (K_g * R) +
          η / K_g * (Real.exp (K_g * R) - 1) := by
      funext η
      rw [gronwallBound_of_K_ne_0 hKg_pos.ne']
    rw [heq]
    fun_prop
  have hgron0 : gronwallBound (max (r₀ ^ 2 * 0) ((K * (r₀ ^ 2 * 0) + 0) * r₀)) K_g 0 R = 0 := by
    simp [gronwallBound_ε0_δ0]
  have hnhds := (hcont_gron.continuousAt (x := 0)).tendsto.eventually
    (Iio_mem_nhds (show gronwallBound
      (max (r₀ ^ 2 * 0) ((K * (r₀ ^ 2 * 0) + 0) * r₀)) K_g 0 R < ε by rwa [hgron0]))
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨η₀, hη₀_pos, hη₀_lt⟩ := hnhds
  set η : ℝ := η₀ / 2
  have hη_pos : 0 < η := half_pos hη₀_pos
  have hη_bound : gronwallBound (max (r₀ ^ 2 * η) ((K * (r₀ ^ 2 * η) + η) * r₀)) K_g η R < ε :=
    hη₀_lt (by rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]; dsimp only [η]; linarith)
  have huc_g' : UniformContinuousOn (gExtDeriv p) (Icc (-B_u) B_u) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (continuous_gExtDeriv hp).continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc_g'
  obtain ⟨γ, hγ_pos, hγ⟩ := huc_g' (η / B_φ') (div_pos hη_pos hBφ_pos)
  set δ : ℝ := min 1 (γ / C_u)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hγ_pos hCu_pos)
  refine ⟨δ, hδ_pos, fun α hα hα_dist r hr ↦ ?_⟩
  have hα_lt1 : |α - α₀| < 1 := lt_of_lt_of_le hα_dist (min_le_left _ _)
  have hα_memA : α ∈ Icc (0 : ℝ) A := ⟨hα, by linarith [(abs_lt.mp hα_lt1).2]⟩
  have hα₀_memA : α₀ ∈ Icc (0 : ℝ) A := ⟨hα₀, by linarith⟩
  have hu := radU_spec hN hp hα
  have hφ := radPhi_spec hN hp hα
  have hbox_mono : radBox p (max 1 (α ^ p / p)) ≤ M_A := by
    have hpow : α ^ p / p ≤ A ^ p / p :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow hα hα_memA.2 (by linarith)) (by linarith)
    unfold M_A E_A radBox
    gcongr
  have hdist := singularODE_dist_bound hN hR hK hη_pos.le
    (H₁ := fun t y ↦ gExtDeriv p (radU N hN hp α t) * y)
    (H₂ := fun t y ↦ gExtDeriv p (radU N hN hp α₀ t) * y)
    hφ.2.2.1.continuousOn hφ.2.2.2.1.continuousOn
    hφ₀.2.2.1.continuousOn hφ₀.2.2.2.1.continuousOn
    hφ.2.1 hφ₀.2.1
    (((continuous_id.pow (N - 1)).mul
      ((((continuous_gExtDeriv hp).comp hu.2.2.1).mul hφ.2.2.1).sub
        (((continuous_gExtDeriv hp).comp hu₀.2.2.1).mul hφ₀.2.2.1))).continuousOn)
    (fun t ht ↦ by
      have hsplit : gExtDeriv p (radU N hN hp α t) * radPhi N hN hp α t -
          gExtDeriv p (radU N hN hp α₀ t) * radPhi N hN hp α₀ t =
          gExtDeriv p (radU N hN hp α t) * (radPhi N hN hp α t - radPhi N hN hp α₀ t) +
          (gExtDeriv p (radU N hN hp α t) - gExtDeriv p (radU N hN hp α₀ t)) *
            radPhi N hN hp α₀ t := by ring
      rw [hsplit]
      have hterm1 : |gExtDeriv p (radU N hN hp α t) *
          (radPhi N hN hp α t - radPhi N hN hp α₀ t)| ≤
          K * |radPhi N hN hp α t - radPhi N hN hp α₀ t| := by
        rw [abs_mul, ← gClampDeriv_eq_gExtDeriv ((hu.2.2.2.2.1 t ht.1).le.trans hbox_mono)]
        exact mul_le_mul_of_nonneg_right (abs_gClampDeriv_le hp _) (abs_nonneg _)
      have hu_diff : |radU N hN hp α t - radU N hN hp α₀ t| < γ := by
        have h1 := (hCu α hα_memA α₀ hα₀_memA t ht).1
        have h2 : |α - α₀| < γ / C_u := lt_of_lt_of_le hα_dist (min_le_right _ _)
        have h3 : C_u * |α - α₀| < γ := (lt_div_iff₀' hCu_pos).mp h2
        linarith
      have hu₀_memB : radU N hN hp α₀ t ∈ Icc (-B_u) B_u := by
        have h1 : |radU N hN hp α₀ t| ≤ B_u0 := by
          simpa [Real.norm_eq_abs] using hB_u0 t ht
        have h2 : B_u0 ≤ B_u := by linarith [le_max_right (1 : ℝ) B_u0]
        exact abs_le.mp (h1.trans h2)
      have hu_memB : radU N hN hp α t ∈ Icc (-B_u) B_u := by
        have h1 : |radU N hN hp α₀ t| ≤ B_u0 := by
          simpa [Real.norm_eq_abs] using hB_u0 t ht
        have h2 : |radU N hN hp α t - radU N hN hp α₀ t| ≤ C_u := by
          have := (hCu α hα_memA α₀ hα₀_memA t ht).1
          nlinarith
        have htri : |radU N hN hp α t| ≤ B_u0 + C_u := by
          have := abs_sub_abs_le_abs_sub (radU N hN hp α t) (radU N hN hp α₀ t)
          linarith
        exact abs_le.mp (htri.trans (by linarith [le_max_right (1 : ℝ) B_u0]))
      have hg'_diff : |gExtDeriv p (radU N hN hp α t) - gExtDeriv p (radU N hN hp α₀ t)| <
          η / B_φ' := by
        simpa [Real.dist_eq] using hγ _ hu_memB _ hu₀_memB (by simpa [Real.dist_eq] using hu_diff)
      have hφ₀_le : |radPhi N hN hp α₀ t| ≤ B_φ' := by
        have h1 : |radPhi N hN hp α₀ t| ≤ B_φ := by simpa [Real.norm_eq_abs] using hB_φ t ht
        exact h1.trans (le_max_right _ _)
      have hterm2 : |(gExtDeriv p (radU N hN hp α t) - gExtDeriv p (radU N hN hp α₀ t)) *
          radPhi N hN hp α₀ t| ≤ η := by
        rw [abs_mul]
        calc |gExtDeriv p (radU N hN hp α t) - gExtDeriv p (radU N hN hp α₀ t)| *
              |radPhi N hN hp α₀ t|
            ≤ (η / B_φ') * B_φ' :=
              mul_le_mul hg'_diff.le hφ₀_le (abs_nonneg _) (div_nonneg hη_pos.le hBφ_pos.le)
          _ = η := div_mul_cancel₀ η hBφ_pos.ne'
      exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2))
    (fun t ht ↦ hφ.2.2.2.2.1 t ht.1) (fun t ht ↦ hφ.2.2.2.2.2 t ht.1)
    (fun t ht ↦ hφ₀.2.2.2.2.1 t ht.1) (fun t ht ↦ hφ₀.2.2.2.2.2 t ht.1) r hr
  simp only [hφ.1, hφ₀.1, sub_self, abs_zero, mul_zero, zero_add] at hdist
  exact ⟨lt_of_le_of_lt hdist.1 hη_bound, lt_of_le_of_lt hdist.2 hη_bound⟩

/-- Second-order Taylor expansion of `(radU, radV)` in `α` around any `α₀ > 0` whose trajectory
remains strictly positive on `[0, R]`. -/
theorem radU_taylor_in_alpha {N : ℕ} (hN : 1 ≤ N) {p α₀ R : ℝ} (hp : 2 < p)
    (hα₀ : 0 < α₀) (hR : 0 < R) (hpos : ∀ r ∈ Icc 0 R, 0 < radU N hN hp α₀ r) :
    ∃ (δ C : ℝ), 0 < δ ∧ 0 < C ∧ ∀ α : ℝ, |α - α₀| < δ → ∀ r ∈ Icc 0 R,
      |radU N hN hp α r - radU N hN hp α₀ r - (α - α₀) * radPhi N hN hp α₀ r| ≤
        C * (α - α₀) ^ 2 ∧
      |radV N hN hp α r - radV N hN hp α₀ r - (α - α₀) * radPhi' N hN hp α₀ r| ≤
        C * (α - α₀) ^ 2 := by
  have hu₀ := radU_spec hN hp hα₀.le
  have hφ₀ := radPhi_spec hN hp hα₀.le
  set A : ℝ := α₀ + 1
  obtain ⟨C_u, hCu_pos, hCu⟩ := radU_lipschitz_in_alpha hN hp (A := A) hR
  obtain ⟨r_min, hr_min_mem, hr_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hR.le) (hu₀.2.2.1.continuousOn (s := Icc 0 R))
  set m : ℝ := radU N hN hp α₀ r_min / 2
  have hm_pos : 0 < m := half_pos (hpos r_min hr_min_mem)
  set E_A : ℝ := max 1 (A ^ p / p)
  set M_A : ℝ := radBox p E_A
  set δ : ℝ := min (min α₀ 1) (m / C_u)
  have hδ_pos : 0 < δ := lt_min (lt_min hα₀ zero_lt_one) (div_pos hm_pos hCu_pos)
  set C_T : ℝ := (p - 1) * (p - 2) * max (m ^ (p - 3)) (M_A ^ (p - 3)) * C_u ^ 2
  have hCT_nn : 0 ≤ C_T := by
    have h1 : 0 ≤ m ^ (p - 3) := Real.rpow_nonneg hm_pos.le _
    exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
      (le_trans h1 (le_max_left _ _))) (sq_nonneg _)
  set K : ℝ := gLipConst p M_A
  have hK : 0 < K := gLipConst_pos hp
  set r₀ : ℝ := min R (1 / Real.sqrt (K + 1))
  have hr₀_pos : 0 < r₀ := lt_min hR (by positivity)
  set K_g : ℝ := 1 + ((N : ℝ) - 1) / r₀ + K
  have hKg_pos : 0 < K_g := gronwallSlope_pos hN hK hr₀_pos
  set B_fac : ℝ :=
    max (r₀ ^ 2) ((K * r₀ ^ 2 + 1) * r₀) * Real.exp (K_g * R) +
      (Real.exp (K_g * R) - 1) / K_g
  set C : ℝ := max 1 (B_fac * C_T)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨δ, C, hδ_pos, hC_pos, fun α hα_dist r hr ↦ ?_⟩
  have hα_pos : 0 < α := by
    have hlt : |α - α₀| < α₀ := lt_of_lt_of_le hα_dist ((min_le_left _ _).trans (min_le_left _ _))
    linarith [(abs_lt.mp hlt).1]
  have hα_memA : α ∈ Icc (0 : ℝ) A := by
    have hlt : |α - α₀| < 1 := lt_of_lt_of_le hα_dist ((min_le_left _ _).trans (min_le_right _ _))
    exact ⟨hα_pos.le, by linarith [(abs_lt.mp hlt).2]⟩
  have hα₀_memA : α₀ ∈ Icc (0 : ℝ) A := ⟨hα₀.le, by linarith⟩
  have hu := radU_spec hN hp hα_pos.le
  have hbox_mono : ∀ a ∈ Icc (0 : ℝ) A, radBox p (max 1 (a ^ p / p)) ≤ M_A := fun a ha ↦ by
    have hpow : a ^ p / p ≤ A ^ p / p :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow ha.1 ha.2 (by linarith)) (by linarith)
    unfold M_A E_A radBox
    gcongr
  set η : ℝ := C_T * (α - α₀) ^ 2
  have hη_nn : 0 ≤ η := mul_nonneg hCT_nn (sq_nonneg _)
  have hdist := singularODE_dist_bound hN hR hK hη_nn
    (y₁ := fun t ↦ radU N hN hp α t - radU N hN hp α₀ t)
    (v₁ := fun t ↦ radV N hN hp α t - radV N hN hp α₀ t)
    (y₂ := fun t ↦ (α - α₀) * radPhi N hN hp α₀ t)
    (v₂ := fun t ↦ (α - α₀) * radPhi' N hN hp α₀ t)
    (H₁ := fun t w ↦ gExt p (radU N hN hp α₀ t + w) - gExt p (radU N hN hp α₀ t))
    (H₂ := fun t w ↦ gExtDeriv p (radU N hN hp α₀ t) * w)
    (hu.2.2.1.sub hu₀.2.2.1).continuousOn (hu.2.2.2.1.sub hu₀.2.2.2.1).continuousOn
    (continuous_const.mul hφ₀.2.2.1).continuousOn (continuous_const.mul hφ₀.2.2.2.1).continuousOn
    (by simp [hu.2.1, hu₀.2.1]) (by simp [hφ₀.2.1])
    (((continuous_id.pow (N - 1)).mul
      ((((continuous_gExt hp).comp (hu₀.2.2.1.add (hu.2.2.1.sub hu₀.2.2.1))).sub
        ((continuous_gExt hp).comp hu₀.2.2.1)).sub
        (((continuous_gExtDeriv hp).comp hu₀.2.2.1).mul
          (continuous_const.mul hφ₀.2.2.1)))).continuousOn)
    (fun t ht ↦ by
      simp only [add_sub_cancel]
      have hsplit : gExt p (radU N hN hp α t) - gExt p (radU N hN hp α₀ t) -
          gExtDeriv p (radU N hN hp α₀ t) * ((α - α₀) * radPhi N hN hp α₀ t) =
          gExtDeriv p (radU N hN hp α₀ t) *
            ((radU N hN hp α t - radU N hN hp α₀ t) - (α - α₀) * radPhi N hN hp α₀ t) +
          (gExt p (radU N hN hp α t) - gExt p (radU N hN hp α₀ t) -
            gExtDeriv p (radU N hN hp α₀ t) * (radU N hN hp α t - radU N hN hp α₀ t)) := by ring
      rw [hsplit]
      have hterm1 : |gExtDeriv p (radU N hN hp α₀ t) *
          ((radU N hN hp α t - radU N hN hp α₀ t) - (α - α₀) * radPhi N hN hp α₀ t)| ≤
          K * |(radU N hN hp α t - radU N hN hp α₀ t) - (α - α₀) * radPhi N hN hp α₀ t| := by
        rw [abs_mul,
          ← gClampDeriv_eq_gExtDeriv ((hu₀.2.2.2.2.1 t ht.1).le.trans (hbox_mono α₀ hα₀_memA))]
        exact mul_le_mul_of_nonneg_right (abs_gClampDeriv_le hp _) (abs_nonneg _)
      have hge_min : 2 * m ≤ radU N hN hp α₀ t := by
        have h1 : radU N hN hp α₀ r_min ≤ radU N hN hp α₀ t := hr_min ht
        dsimp only [m]; linarith
      have hu₀_in : radU N hN hp α₀ t ∈ Icc m M_A :=
        ⟨by linarith, (hu₀.2.2.2.2.1 t ht.1).le.trans (hbox_mono α₀ hα₀_memA)⟩
      have hu_diff_le : |radU N hN hp α t - radU N hN hp α₀ t| ≤ C_u * |α - α₀| :=
        (hCu α hα_memA α₀ hα₀_memA t ht).1
      have hu_in : radU N hN hp α t ∈ Icc m M_A := by
        refine ⟨?_, (hu.2.2.2.2.1 t ht.1).le.trans (hbox_mono α hα_memA)⟩
        have hlt_m : |α - α₀| < m / C_u := lt_of_lt_of_le hα_dist (min_le_right _ _)
        have hCu_lt : C_u * |α - α₀| < m := (lt_div_iff₀' hCu_pos).mp hlt_m
        have h1 : radU N hN hp α₀ t - radU N hN hp α t ≤
            |radU N hN hp α t - radU N hN hp α₀ t| := by
          rw [abs_sub_comm]; exact le_abs_self _
        linarith
      have htaylor := abs_gExt_taylor_le hp hm_pos hu_in hu₀_in
      have hsq_le : (radU N hN hp α t - radU N hN hp α₀ t) ^ 2 ≤ C_u ^ 2 * (α - α₀) ^ 2 := by
        have hpow := pow_le_pow_left₀ (abs_nonneg _) hu_diff_le 2
        rw [sq_abs, mul_pow, sq_abs] at hpow
        exact hpow
      have hterm2 : |gExt p (radU N hN hp α t) - gExt p (radU N hN hp α₀ t) -
          gExtDeriv p (radU N hN hp α₀ t) * (radU N hN hp α t - radU N hN hp α₀ t)| ≤ η := by
        have hpref_nn : 0 ≤ (p - 1) * (p - 2) * max (m ^ (p - 3)) (M_A ^ (p - 3)) :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith))
            (le_trans (Real.rpow_nonneg hm_pos.le _) (le_max_left _ _))
        calc |gExt p (radU N hN hp α t) - gExt p (radU N hN hp α₀ t) -
                gExtDeriv p (radU N hN hp α₀ t) * (radU N hN hp α t - radU N hN hp α₀ t)|
            ≤ (p - 1) * (p - 2) * max (m ^ (p - 3)) (M_A ^ (p - 3)) *
                (radU N hN hp α t - radU N hN hp α₀ t) ^ 2 := htaylor
          _ ≤ (p - 1) * (p - 2) * max (m ^ (p - 3)) (M_A ^ (p - 3)) *
                (C_u ^ 2 * (α - α₀) ^ 2) := mul_le_mul_of_nonneg_left hsq_le hpref_nn
          _ = η := by simp only [η, C_T]; ring
      exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2))
    (fun t ht ↦ (hu.2.2.2.2.2.1 t ht.1).sub (hu₀.2.2.2.2.2.1 t ht.1))
    (fun t ht ↦ by
      convert (hu.2.2.2.2.2.2 t ht.1).sub (hu₀.2.2.2.2.2.2 t ht.1) using 1
      simp only [add_sub_cancel]; ring)
    (fun t ht ↦ (hφ₀.2.2.2.2.1 t ht.1).const_mul (α - α₀))
    (fun t ht ↦ by
      convert (hφ₀.2.2.2.2.2 t ht.1).const_mul (α - α₀) using 1
      ring) r hr
  simp only [hu.1, hu₀.1, hφ₀.1, mul_one, sub_self, abs_zero, mul_zero, zero_add] at hdist
  have hgron_le : gronwallBound (max (r₀ ^ 2 * η) ((K * (r₀ ^ 2 * η) + η) * r₀)) K_g η R ≤
      C * (α - α₀) ^ 2 := by
    rw [gronwallBound_of_K_ne_0 hKg_pos.ne']
    dsimp only
    have hmax_fac : max (r₀ ^ 2 * η) ((K * (r₀ ^ 2 * η) + η) * r₀) =
        max (r₀ ^ 2) ((K * r₀ ^ 2 + 1) * r₀) * η := by
      have h1 : (K * (r₀ ^ 2 * η) + η) * r₀ = ((K * r₀ ^ 2 + 1) * r₀) * η := by ring
      rw [h1, ← max_mul_of_nonneg _ _ hη_nn]
    rw [hmax_fac]
    have heq : max (r₀ ^ 2) ((K * r₀ ^ 2 + 1) * r₀) * η * Real.exp (K_g * R) +
        η / K_g * (Real.exp (K_g * R) - 1) = B_fac * C_T * (α - α₀) ^ 2 := by
      simp only [B_fac, η]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right (le_max_right 1 (B_fac * C_T)) (sq_nonneg _)
  exact ⟨hdist.1.trans hgron_le, hdist.2.trans hgron_le⟩

end ShootingFlow

end TauCeti
