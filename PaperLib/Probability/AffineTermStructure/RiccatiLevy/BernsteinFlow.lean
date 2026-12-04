module

public import PaperLib.Probability.AffineTermStructure.Riccati
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.Basic

import PaperLib.Probability.AffineTermStructure.RiccatiLevy.PicardBernstein
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.CompletelyMonotone.Bernstein.LevyKhintchine.Basic
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Limits
import TauCeti.Analysis.CompletelyMonotone.Composition

/-!
# Bernstein Regularity of the Conservative CBI Riccati Semiflow

This module formalizes, constructing the
canonical homogeneous Riccati semiflow `(cbiPsi, cbiPhi)` for conservative `P : CBIParams` and
proving its semiflow identities, boundary differentiability, and Bernstein regularity on `[0, ∞)`.

## Main declarations

* `ProbabilityTheory.cbiPsiTrajectory`, `ProbabilityTheory.cbiPsi`, `ProbabilityTheory.cbiPhi`.
* `ProbabilityTheory.cbiPsi_add`, `ProbabilityTheory.cbiPhi_add`,
  `ProbabilityTheory.isBernsteinFunction_immigrationMechanism`,
  `ProbabilityTheory.isBernsteinFunction_cbiPsi`,
  `ProbabilityTheory.isBernsteinFunction_cbiPhi`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Canonical Homogeneous Riccati Semiflow `(cbiPsi, cbiPhi)` -/

/-- Canonical global trajectory $t \mapsto \psi(t, \lambda)$ solving
$\psi' = \mathcal{R}_P(\psi)$, $\psi(0) = \lambda$, for $\lambda \ge 0$ (and $0$ for
$\lambda < 0$). -/
def cbiPsiTrajectory (P : CBIParams) (hcons : P.IsConservative) (lam : ℝ) : ℝ → ℝ :=
  if h : 0 ≤ lam then (exists_unique_riccati_psi P hcons h).choose else fun _ ↦ 0

/-- Canonical homogeneous branching Riccati exponent $\psi(t, \lambda)$ at
$t \in \mathbb{R}_{\ge 0}$ and $\lambda \in \mathbb{R}$. -/
def cbiPsi (P : CBIParams) (hcons : P.IsConservative) (t : ℝ≥0) (lam : ℝ) : ℝ :=
  cbiPsiTrajectory P hcons lam (t : ℝ)

lemma cbiPsi_def (P : CBIParams) (hcons : P.IsConservative) (t : ℝ≥0) (lam : ℝ) :
    cbiPsi P hcons t lam = cbiPsiTrajectory P hcons lam (t : ℝ) := rfl

/-- Canonical homogeneous immigration Riccati exponent
$\phi(t, \lambda) = \int_0^t \mathcal{F}_P(\psi(s, \lambda))\,\mathrm{d}s$ for $\lambda \ge 0$
(and $0$ for $\lambda < 0$). -/
def cbiPhi (P : CBIParams) (hcons : P.IsConservative) (t : ℝ≥0) (lam : ℝ) : ℝ :=
  if 0 ≤ lam then
    ∫ s in (0 : ℝ)..(t : ℝ), P.immigrationMechanism (cbiPsiTrajectory P hcons lam s)
  else 0

lemma cbiPsiTrajectory_spec (P : CBIParams) (hcons : P.IsConservative) {lam : ℝ} (hlam : 0 ≤ lam) :
    ContDiffOn ℝ 1 (cbiPsiTrajectory P hcons lam) (Ici 0) ∧
    ODE.IsGlobalODESolutionIci (fun _ y ↦ P.branchingMechanism y) lam
      (cbiPsiTrajectory P hcons lam) ∧
    (∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ cbiPsiTrajectory P hcons lam t) ∧
    ∀ τ : ℝ → ℝ,
      ODE.IsGlobalODESolutionIci (fun _ y ↦ P.branchingMechanism y) lam τ →
      (∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ τ t) →
      EqOn τ (cbiPsiTrajectory P hcons lam) (Ici 0) := by
  simp only [cbiPsiTrajectory, hlam, ↓reduceDIte]
  exact (exists_unique_riccati_psi P hcons hlam).choose_spec

lemma cbiPsi_eq_of_riccati (P : CBIParams) (hcons : P.IsConservative) {lam : ℝ} (hlam : 0 ≤ lam)
    {τ : ℝ → ℝ} (hτ : ODE.IsGlobalODESolutionIci (fun _ y ↦ P.branchingMechanism y) lam τ)
    (hτ_nn : ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ τ t) (t : ℝ≥0) :
    τ (t : ℝ) = cbiPsi P hcons t lam :=
  (cbiPsiTrajectory_spec P hcons hlam).2.2.2 τ hτ hτ_nn t.coe_nonneg

lemma cbiPsi_nonneg (P : CBIParams) (hcons : P.IsConservative) (t : ℝ≥0) (lam : ℝ) :
    0 ≤ cbiPsi P hcons t lam := by
  dsimp only [cbiPsi, cbiPsiTrajectory]
  split_ifs with hlam
  · exact (exists_unique_riccati_psi P hcons hlam).choose_spec.2.2.1 t.coe_nonneg
  · exact le_rfl

lemma cbiPsi_of_neg (P : CBIParams) (hcons : P.IsConservative) (t : ℝ≥0) {lam : ℝ}
    (hlam : lam < 0) : cbiPsi P hcons t lam = 0 := by
  dsimp only [cbiPsi, cbiPsiTrajectory]
  split_ifs with h
  · exact absurd h (not_le.mpr hlam)
  · rfl

lemma cbiPsi_zero_time (P : CBIParams) (hcons : P.IsConservative) {lam : ℝ} (hlam : 0 ≤ lam) :
    cbiPsi P hcons 0 lam = lam :=
  (cbiPsiTrajectory_spec P hcons hlam).2.1.apply_zero

lemma cbiPsiTrajectory_zero_lam (P : CBIParams) (hcons : P.IsConservative) {s : ℝ} (hs : 0 ≤ s) :
    cbiPsiTrajectory P hcons 0 s = 0 := by
  have h0_ode : ODE.IsGlobalODESolutionIci (fun _ y ↦ P.branchingMechanism y) 0 (fun _ ↦ 0) :=
    ⟨continuousOn_const, rfl, fun u _ ↦ by
      simpa using hasDerivWithinAt_const u (Ici (0 : ℝ)) (0 : ℝ)⟩
  exact ((cbiPsiTrajectory_spec P hcons le_rfl).2.2.2 (fun _ ↦ 0) h0_ode (fun _ _ ↦ le_rfl) hs).symm

lemma cbiPsi_zero_lam (P : CBIParams) (hcons : P.IsConservative) (t : ℝ≥0) :
    cbiPsi P hcons t 0 = 0 :=
  cbiPsiTrajectory_zero_lam P hcons t.coe_nonneg

lemma cbiPsi_pos (P : CBIParams) (hcons : P.IsConservative) {lam : ℝ} (hlam : 0 < lam)
    (t : ℝ≥0) : 0 < cbiPsi P hcons t lam := by
  obtain ⟨ψ, _, hψ_ode, hψ_pos, _⟩ := exists_unique_riccati_psi_pos P hlam
  rw [← cbiPsi_eq_of_riccati P hcons hlam.le hψ_ode (fun _ hs ↦ (hψ_pos hs).le) t]
  exact hψ_pos t.coe_nonneg

lemma cbiPhi_of_nonneg (P : CBIParams) (hcons : P.IsConservative) (t : ℝ≥0) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    cbiPhi P hcons t lam =
      ∫ s in (0 : ℝ)..(t : ℝ), P.immigrationMechanism (cbiPsiTrajectory P hcons lam s) := by
  simp [cbiPhi, hlam]

lemma cbiPhi_nonneg (P : CBIParams) (hcons : P.IsConservative) (t : ℝ≥0) (lam : ℝ) :
    0 ≤ cbiPhi P hcons t lam := by
  dsimp only [cbiPhi]
  split_ifs with hlam
  · refine intervalIntegral.integral_nonneg t.coe_nonneg fun s hs ↦ ?_
    exact P.immigrationMechanism_nonneg ((cbiPsiTrajectory_spec P hcons hlam).2.2.1 hs.1)
  · exact le_rfl

@[simp]
lemma cbiPhi_zero_time (P : CBIParams) (hcons : P.IsConservative) (lam : ℝ) :
    cbiPhi P hcons 0 lam = 0 := by
  simp [cbiPhi]

lemma cbiPhi_zero_lam (P : CBIParams) (hcons : P.IsConservative) (t : ℝ≥0) :
    cbiPhi P hcons t 0 = 0 := by
  rw [cbiPhi_of_nonneg P hcons t le_rfl]
  have hc : ∫ s in (0 : ℝ)..(t : ℝ), P.immigrationMechanism (cbiPsiTrajectory P hcons 0 s) =
      ∫ _ in (0 : ℝ)..(t : ℝ), (0 : ℝ) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le t.coe_nonneg] at hs
      rw [cbiPsiTrajectory_zero_lam P hcons hs.1, P.immigrationMechanism_zero]
  rw [hc, intervalIntegral.integral_zero]

lemma cbiPsiTrajectory_add (P : CBIParams) (hcons : P.IsConservative) (s : ℝ≥0) {u lam : ℝ}
    (hu : 0 ≤ u) (hlam : 0 ≤ lam) :
    cbiPsiTrajectory P hcons lam ((s : ℝ) + u) =
      cbiPsiTrajectory P hcons (cbiPsi P hcons s lam) u := by
  have hspec := cbiPsiTrajectory_spec P hcons hlam
  let τ : ℝ → ℝ := fun r ↦ cbiPsiTrajectory P hcons lam ((s : ℝ) + r)
  have hτ_ode : ODE.IsGlobalODESolutionIci (fun _ y ↦ P.branchingMechanism y)
      (cbiPsi P hcons s lam) τ := by
    refine ⟨hspec.2.1.continuousOn.comp (continuous_const.add continuous_id).continuousOn
      (fun r (hr : 0 ≤ r) ↦ add_nonneg s.coe_nonneg hr), ?_, fun r (hr : 0 ≤ r) ↦ ?_⟩
    · simp [τ, cbiPsi]
    · have hd := ((hspec.2.1.hasDerivWithinAt (add_nonneg s.coe_nonneg hr)).comp r
        ((hasDerivWithinAt_id r (Ici 0)).const_add (s : ℝ))
        (fun w (hw : 0 ≤ w) ↦ add_nonneg s.coe_nonneg hw)).congr_deriv (by ring)
      exact hd
  exact (cbiPsiTrajectory_spec P hcons (cbiPsi_nonneg P hcons s lam)).2.2.2 τ hτ_ode
    (fun r hr ↦ hspec.2.2.1 (add_nonneg s.coe_nonneg hr)) hu

theorem cbiPsi_add (P : CBIParams) (hcons : P.IsConservative) (s t : ℝ≥0) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    cbiPsi P hcons (s + t) lam = cbiPsi P hcons t (cbiPsi P hcons s lam) := by
  dsimp only [cbiPsi]
  rw [NNReal.coe_add]
  exact cbiPsiTrajectory_add P hcons s t.coe_nonneg hlam

theorem cbiPhi_add (P : CBIParams) (hcons : P.IsConservative) (s t : ℝ≥0) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    cbiPhi P hcons (s + t) lam =
      cbiPhi P hcons s lam + cbiPhi P hcons t (cbiPsi P hcons s lam) := by
  have hspec := cbiPsiTrajectory_spec P hcons hlam
  have hF_cont : ContinuousOn (fun u ↦ P.immigrationMechanism (cbiPsiTrajectory P hcons lam u))
      (Ici 0) :=
    P.continuousOn_immigrationMechanism.comp hspec.2.1.continuousOn fun _ hu ↦ hspec.2.2.1 hu
  rw [cbiPhi_of_nonneg P hcons (s + t) hlam, cbiPhi_of_nonneg P hcons s hlam,
    cbiPhi_of_nonneg P hcons t (cbiPsi_nonneg P hcons s lam), NNReal.coe_add]
  have hi1 : IntervalIntegrable (fun u ↦ P.immigrationMechanism (cbiPsiTrajectory P hcons lam u))
      volume 0 (s : ℝ) :=
    (hF_cont.mono fun u (hu : u ∈ Icc 0 (s : ℝ)) ↦ hu.1).intervalIntegrable_of_Icc s.coe_nonneg
  have hi2 : IntervalIntegrable (fun u ↦ P.immigrationMechanism (cbiPsiTrajectory P hcons lam u))
      volume (s : ℝ) ((s : ℝ) + (t : ℝ)) :=
    (hF_cont.mono fun u (hu : u ∈ Icc (s : ℝ) ((s : ℝ) + (t : ℝ))) ↦
      s.coe_nonneg.trans hu.1).intervalIntegrable_of_Icc (le_add_of_nonneg_right t.coe_nonneg)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  congr 1
  have hshift := intervalIntegral.integral_comp_add_right
    (a := (0 : ℝ)) (b := (t : ℝ))
    (fun u ↦ P.immigrationMechanism (cbiPsiTrajectory P hcons lam u)) (s : ℝ)
  rw [zero_add, add_comm (t : ℝ) (s : ℝ)] at hshift
  rw [← hshift]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [uIcc_of_le t.coe_nonneg] at hu
  rw [add_comm u (s : ℝ), cbiPsiTrajectory_add P hcons s hu.1 hlam]

lemma continuous_cbiPsi_time (P : CBIParams) (hcons : P.IsConservative) {lam : ℝ}
    (hlam : 0 ≤ lam) : Continuous (fun t : ℝ≥0 ↦ cbiPsi P hcons t lam) :=
  (cbiPsiTrajectory_spec P hcons hlam).2.1.continuousOn.comp_continuous NNReal.continuous_coe
    fun t ↦ t.coe_nonneg

lemma continuous_cbiPhi_time (P : CBIParams) (hcons : P.IsConservative) {lam : ℝ}
    (hlam : 0 ≤ lam) : Continuous (fun t : ℝ≥0 ↦ cbiPhi P hcons t lam) := by
  have hspec := cbiPsiTrajectory_spec P hcons hlam
  let g : ℝ → ℝ := fun s ↦ P.immigrationMechanism (cbiPsiTrajectory P hcons lam (max 0 s))
  have hg_cont : Continuous g :=
    P.continuousOn_immigrationMechanism.comp_continuous
      (hspec.2.1.continuousOn.comp_continuous (continuous_const.max continuous_id)
        fun _ ↦ le_max_left _ _)
      fun _ ↦ hspec.2.2.1 (le_max_left _ _)
  have hprim : Continuous (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, g s) :=
    intervalIntegral.continuous_primitive (fun u v ↦ hg_cont.intervalIntegrable u v) 0
  have heq : (fun t : ℝ≥0 ↦ cbiPhi P hcons t lam) =
      fun t : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(t : ℝ), g s := funext fun t ↦ by
    rw [cbiPhi_of_nonneg P hcons t hlam]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le t.coe_nonneg] at hs
    simp [g, max_eq_right hs.1]
  rw [heq]
  exact hprim.comp NNReal.continuous_coe

lemma hasDerivWithinAt_cbiPsi_zero (P : CBIParams) (hcons : P.IsConservative) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    HasDerivWithinAt (cbiPsiTrajectory P hcons lam) (P.branchingMechanism lam) (Ici 0) 0 := by
  have hspec := cbiPsiTrajectory_spec P hcons hlam
  have hd := hspec.2.1.hasDerivWithinAt (le_rfl : (0 : ℝ) ≤ 0)
  rwa [hspec.2.1.apply_zero] at hd

lemma hasDerivWithinAt_cbiPhi_zero (P : CBIParams) (hcons : P.IsConservative) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    HasDerivWithinAt (fun t : ℝ ↦
      ∫ s in (0 : ℝ)..t, P.immigrationMechanism (cbiPsiTrajectory P hcons lam s))
      (P.immigrationMechanism lam) (Ici 0) 0 := by
  have hspec := cbiPsiTrajectory_spec P hcons hlam
  have hF_cont : ContinuousOn (fun s ↦ P.immigrationMechanism (cbiPsiTrajectory P hcons lam s))
      (Ici 0) :=
    P.continuousOn_immigrationMechanism.comp hspec.2.1.continuousOn fun _ hs ↦ hspec.2.2.1 hs
  let g : ℝ → ℝ := fun s ↦ P.immigrationMechanism (cbiPsiTrajectory P hcons lam (max 0 s))
  have hg_cont : Continuous g :=
    hF_cont.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _
  have hd := (hg_cont.integral_hasStrictDerivAt 0 0).hasDerivAt.hasDerivWithinAt (s := Ici 0)
  have hg0 : g 0 = P.immigrationMechanism lam := by
    simp [g, hspec.2.1.apply_zero]
  rw [hg0] at hd
  refine hd.congr (fun t (ht : 0 ≤ t) ↦ ?_) (by simp)
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht] at hs
  simp [g, max_eq_right hs.1]

/-! ### 2. Bernstein Property of Immigration Mechanism -/

theorem isBernsteinFunction_immigrationMechanism (P : CBIParams) :
    TauCeti.IsBernsteinFunction P.immigrationMechanism := by
  let ν : Measure ℝ≥0 := (P.immMeasure.restrict (Ioi 0)).map Real.toNNReal
  have hν_int : Integrable (fun x : ℝ≥0 ↦ min 1 (x : ℝ)) ν := by
    rw [integrable_map_measure (by fun_prop) continuous_real_toNNReal.measurable.aemeasurable]
    refine P.integrableOn_imm_min.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
    have hy0 : 0 < y := hy
    simp [Real.coe_toNNReal y hy0.le]
  refine (TauCeti.isBernsteinFunction_bernsteinLevyKhintchineExponent_of_integrable_min_one
    hν_int le_rfl P.immDrift_nonneg).congr fun lam (hlam : 0 ≤ lam) ↦ ?_
  rw [TauCeti.bernsteinLevyKhintchineExponent_apply, zero_add,
    TauCeti.bernsteinLevyJumpExponent_apply, P.immigrationMechanism_def]
  congr 1
  rw [integral_map continuous_real_toNNReal.measurable.aemeasurable (by fun_prop)]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  have hy0 : 0 < y := hy
  rw [Real.coe_toNNReal y hy0.le, neg_mul]

/-! ### 3. Compound-Poisson Approximation and Bernstein Regularity of `(cbiPsi, cbiPhi)` -/

private theorem exists_approx_bernstein_riccati (P : CBIParams) :
    ∃ (K : ℕ → ℝ) (Φ : ℕ → ℝ → ℝ),
      (∀ n, 0 ≤ K n) ∧
      (∀ n y, 0 ≤ Φ n y) ∧
      (∀ n, TauCeti.IsBernsteinFunction (Φ n)) ∧
      (∀ n, ∃ L ≥ 0, ∀ y₁ y₂, |Φ n y₁ - Φ n y₂| ≤ L * |y₁ - y₂|) ∧
      ∀ {B : ℝ}, 0 ≤ B → ∀ {δ : ℝ}, 0 < δ →
        ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ y ∈ Icc 0 B,
          |(-K n * y + Φ n y) - P.branchingMechanism y| ≤ δ := by
  let ε_fn (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let N_fn (n : ℕ) : ℝ := (n : ℝ) + 2
  have hε_pos (n : ℕ) : 0 < ε_fn n := div_pos zero_lt_one (by positivity)
  have hε_le1 (n : ℕ) : ε_fn n ≤ 1 :=
    div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let μ_rest (n : ℕ) : Measure ℝ := P.branchMeasure.restrict (Ioo (ε_fn n) (N_fn n))
  have hμ_fin : ∀ n : ℕ, IsFiniteMeasure (μ_rest n) := fun n ↦ by
    refine ⟨?_⟩
    dsimp only [μ_rest]
    rw [Measure.restrict_apply_univ]
    have hsq_pos : 0 < (ε_fn n) ^ 2 := sq_pos_of_pos (hε_pos n)
    have hle : ENNReal.ofReal ((ε_fn n) ^ 2) * P.branchMeasure (Ioo (ε_fn n) (N_fn n)) ≤
        ∫⁻ z in Ioi 0, ENNReal.ofReal (min 1 (z ^ 2)) ∂P.branchMeasure := by
      calc ENNReal.ofReal ((ε_fn n) ^ 2) * P.branchMeasure (Ioo (ε_fn n) (N_fn n))
          = ∫⁻ _ in Ioo (ε_fn n) (N_fn n), ENNReal.ofReal ((ε_fn n) ^ 2) ∂P.branchMeasure := by
            rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
        _ ≤ ∫⁻ z in Ioo (ε_fn n) (N_fn n), ENNReal.ofReal (min 1 (z ^ 2)) ∂P.branchMeasure := by
            refine setLIntegral_mono' measurableSet_Ioo fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
            refine le_min ?_ (pow_le_pow_left₀ (hε_pos n).le hz.1.le 2)
            nlinarith [hε_pos n, hε_le1 n]
        _ ≤ ∫⁻ z in Ioi 0, ENNReal.ofReal (min 1 (z ^ 2)) ∂P.branchMeasure :=
            lintegral_mono_set (fun z hz ↦ (hε_pos n).trans hz.1)
    have htop : ∫⁻ z in Ioi 0, ENNReal.ofReal (min 1 (z ^ 2)) ∂P.branchMeasure < ⊤ := by
      have hi := P.integrableOn_branch_min.2
      refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi fun z _ ↦ ?_) hi
      rw [Real.eNorm_eq_ofReal (le_min zero_le_one (sq_nonneg z))]
    have hc_ne0 : ENNReal.ofReal ((ε_fn n) ^ 2) ≠ 0 := ENNReal.ofReal_pos.mpr hsq_pos |>.ne'
    by_contra h_inf
    rw [not_lt_top_iff] at h_inf
    rw [h_inf, ENNReal.mul_top hc_ne0] at hle
    exact (lt_of_le_of_lt hle htop).false
  let μ_nn (n : ℕ) : Measure ℝ≥0 := (μ_rest n).map Real.toNNReal
  let K_fn (n : ℕ) : ℝ :=
    max 0 (-P.linDrift) + 2 * P.diffCoeff / ε_fn n + ∫ z, min 1 z ∂(μ_rest n)
  let Φ_fn (n : ℕ) (y : ℝ) : ℝ :=
    max 0 P.linDrift * max 0 y +
      (2 * P.diffCoeff / (ε_fn n) ^ 2) * (1 - Real.exp (-ε_fn n * max 0 y)) +
      TauCeti.bernsteinLevyJumpExponent (μ_nn n) (max 0 y)
  have hmin_int_rest : ∀ n : ℕ, Integrable (fun z : ℝ ↦ min 1 z) (μ_rest n) := fun n ↦ by
    let _ := hμ_fin n
    refine Integrable.of_bound (continuous_const.min continuous_id).aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have hz0 : 0 < z := (hε_pos n).trans hz.1
    rw [Real.norm_of_nonneg (le_min zero_le_one hz0.le)]
    exact min_le_left 1 z
  have hmin_int_nn : ∀ n : ℕ, Integrable (fun x : ℝ≥0 ↦ min 1 (x : ℝ)) (μ_nn n) := fun n ↦ by
    let _ : IsFiniteMeasure (μ_nn n) := by
      let _ := hμ_fin n
      exact Measure.isFiniteMeasure_map _ _
    exact Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (le_min zero_le_one x.coe_nonneg)]
      exact min_le_left _ _)
  have hid_int_nn : ∀ n : ℕ, Integrable (fun x : ℝ≥0 ↦ (x : ℝ)) (μ_nn n) := fun n ↦ by
    let _ := hμ_fin n
    rw [integrable_map_measure (by fun_prop) continuous_real_toNNReal.measurable.aemeasurable]
    refine Integrable.of_bound
      (continuous_real_toNNReal.measurable.coe_nnreal_real).aestronglyMeasurable (N_fn n) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have hz0 : 0 < z := (hε_pos n).trans hz.1
    dsimp only [Function.comp_apply]
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg _), Real.coe_toNNReal z hz0.le]
    exact hz.2.le
  refine ⟨K_fn, Φ_fn, fun n ↦ ?_, fun n y ↦ ?_, fun n ↦ ?_, fun n ↦ ?_,
    fun {B} hB {δ} hδ ↦ ?_⟩
  · refine add_nonneg (add_nonneg (le_max_left _ _)
      (div_nonneg (mul_nonneg zero_le_two P.diffCoeff_nonneg) (hε_pos n).le)) ?_
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact le_min zero_le_one ((hε_pos n).trans hz.1).le
  · dsimp only [Φ_fn]
    refine add_nonneg (add_nonneg
      (mul_nonneg (le_max_left _ _) (le_max_left _ _))
      (mul_nonneg (div_nonneg (mul_nonneg zero_le_two P.diffCoeff_nonneg) (sq_nonneg _))
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (by nlinarith [hε_pos n, le_max_left (0 : ℝ) y])))))
      (TauCeti.bernsteinLevyJumpExponent_nonneg (μ_nn n) (le_max_left 0 y))
  · have hb1 : TauCeti.IsBernsteinFunction (fun y ↦ max 0 P.linDrift * y) :=
      (TauCeti.isBernsteinFunction_id.smul (le_max_left 0 P.linDrift)).congr fun _ _ ↦ rfl
    have hb2 : TauCeti.IsBernsteinFunction
        (fun y ↦ (2 * P.diffCoeff / (ε_fn n) ^ 2) * (1 - Real.exp (-ε_fn n * y))) :=
      ((TauCeti.isBernsteinFunction_one_sub_exp_neg_mul (hε_pos n).le).smul
        (div_nonneg (mul_nonneg zero_le_two P.diffCoeff_nonneg) (sq_nonneg _))).congr fun _ _ ↦ rfl
    have hb3 : TauCeti.IsBernsteinFunction (TauCeti.bernsteinLevyJumpExponent (μ_nn n)) :=
      TauCeti.isBernsteinFunction_bernsteinLevyJumpExponent_of_integrable_min_one (hmin_int_nn n)
    refine ((hb1.add hb2).add hb3).congr fun y (hy : 0 ≤ y) ↦ ?_
    dsimp only [Φ_fn, Pi.add_apply]
    rw [max_eq_right hy]
  · let L_n : ℝ := max 0 P.linDrift + 2 * P.diffCoeff / ε_fn n + ∫ x : ℝ≥0, (x : ℝ) ∂(μ_nn n)
    have hL_nn : 0 ≤ L_n := add_nonneg
      (add_nonneg (le_max_left _ _)
        (div_nonneg (mul_nonneg zero_le_two P.diffCoeff_nonneg) (hε_pos n).le))
      (integral_nonneg fun x ↦ x.coe_nonneg)
    refine ⟨L_n, hL_nn, fun y₁ y₂ ↦ ?_⟩
    have hmax_lip : |max 0 y₁ - max 0 y₂| ≤ |y₁ - y₂| := by
      rcases le_total 0 y₁ with h1 | h1
      · rcases le_total 0 y₂ with h2 | h2
        · simp [max_eq_right h1, max_eq_right h2]
        · rw [max_eq_right h1, max_eq_left h2, sub_zero, abs_of_nonneg h1,
            abs_of_nonneg (by linarith)]
          linarith
      · rcases le_total 0 y₂ with h2 | h2
        · rw [max_eq_left h1, max_eq_right h2, zero_sub, abs_neg, abs_of_nonneg h2,
            abs_of_nonpos (by linarith)]
          linarith
        · simp [max_eq_left h1, max_eq_left h2]
    let u₁ : ℝ := max 0 y₁
    let u₂ : ℝ := max 0 y₂
    have hu₁ : 0 ≤ u₁ := le_max_left 0 y₁
    have hu₂ : 0 ≤ u₂ := le_max_left 0 y₂
    have ht1 : |max 0 P.linDrift * u₁ - max 0 P.linDrift * u₂| ≤
        max 0 P.linDrift * |y₁ - y₂| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (le_max_left _ _)]
      exact mul_le_mul_of_nonneg_left hmax_lip (le_max_left _ _)
    have ht2 : |(2 * P.diffCoeff / (ε_fn n) ^ 2) * (1 - Real.exp (-ε_fn n * u₁)) -
        (2 * P.diffCoeff / (ε_fn n) ^ 2) * (1 - Real.exp (-ε_fn n * u₂))| ≤
        (2 * P.diffCoeff / ε_fn n) * |y₁ - y₂| := by
      rw [← mul_sub, show (1 - Real.exp (-ε_fn n * u₁)) - (1 - Real.exp (-ε_fn n * u₂)) =
          Real.exp (-(ε_fn n * u₂)) - Real.exp (-(ε_fn n * u₁)) by
          simp only [neg_mul]
          linarith,
        abs_mul, abs_of_nonneg
          (div_nonneg (mul_nonneg zero_le_two P.diffCoeff_nonneg) (sq_nonneg _))]
      have hexp_d := abs_exp_neg_sub_le_abs (mul_nonneg (hε_pos n).le hu₂)
        (mul_nonneg (hε_pos n).le hu₁)
      rw [← mul_sub, abs_mul, abs_of_pos (hε_pos n), abs_sub_comm u₂ u₁] at hexp_d
      calc (2 * P.diffCoeff / (ε_fn n) ^ 2) *
            |Real.exp (-(ε_fn n * u₂)) - Real.exp (-(ε_fn n * u₁))|
          ≤ (2 * P.diffCoeff / (ε_fn n) ^ 2) * (ε_fn n * |y₁ - y₂|) :=
            mul_le_mul_of_nonneg_left
              (hexp_d.trans (mul_le_mul_of_nonneg_left hmax_lip (hε_pos n).le))
              (div_nonneg (mul_nonneg zero_le_two P.diffCoeff_nonneg) (sq_nonneg _))
        _ = (2 * P.diffCoeff / ε_fn n) * |y₁ - y₂| := by
            have hne : ε_fn n ≠ 0 := (hε_pos n).ne'
            field_simp [hne]
    have ht3 : |TauCeti.bernsteinLevyJumpExponent (μ_nn n) u₁ -
        TauCeti.bernsteinLevyJumpExponent (μ_nn n) u₂| ≤
        (∫ x : ℝ≥0, (x : ℝ) ∂(μ_nn n)) * |y₁ - y₂| := by
      let _ : IsFiniteMeasure (μ_nn n) := by
        let _ := hμ_fin n
        exact Measure.isFiniteMeasure_map _ _
      rw [TauCeti.bernsteinLevyJumpExponent_apply, TauCeti.bernsteinLevyJumpExponent_apply,
        ← integral_sub
          (TauCeti.integrable_one_sub_exp_neg_mul_of_integrable_min_one (hmin_int_nn n) hu₁)
          (TauCeti.integrable_one_sub_exp_neg_mul_of_integrable_min_one (hmin_int_nn n) hu₂),
        ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le ((hid_int_nn n).mul_const |u₁ - u₂|) ?_).trans ?_
      · refine Eventually.of_forall fun x ↦ ?_
        rw [Real.norm_eq_abs, show (1 - Real.exp (-(u₁ * (x : ℝ)))) -
            (1 - Real.exp (-(u₂ * (x : ℝ)))) =
            Real.exp (-(u₂ * (x : ℝ))) - Real.exp (-(u₁ * (x : ℝ))) by linarith]
        have hd :=
          abs_exp_neg_sub_le_abs (mul_nonneg hu₂ x.coe_nonneg) (mul_nonneg hu₁ x.coe_nonneg)
        rw [← sub_mul, abs_mul, abs_of_nonneg x.coe_nonneg, abs_sub_comm u₂ u₁] at hd
        linarith
      · rw [integral_mul_const]
        exact mul_le_mul_of_nonneg_left hmax_lip (integral_nonneg fun x ↦ x.coe_nonneg)
    dsimp only [Φ_fn, L_n]
    have hsplit : (max 0 P.linDrift * u₁ +
          (2 * P.diffCoeff / (ε_fn n) ^ 2) * (1 - Real.exp (-ε_fn n * u₁)) +
          TauCeti.bernsteinLevyJumpExponent (μ_nn n) u₁) -
        (max 0 P.linDrift * u₂ +
          (2 * P.diffCoeff / (ε_fn n) ^ 2) * (1 - Real.exp (-ε_fn n * u₂)) +
          TauCeti.bernsteinLevyJumpExponent (μ_nn n) u₂) =
        (max 0 P.linDrift * u₁ - max 0 P.linDrift * u₂) +
          ((2 * P.diffCoeff / (ε_fn n) ^ 2) * (1 - Real.exp (-ε_fn n * u₁)) -
            (2 * P.diffCoeff / (ε_fn n) ^ 2) * (1 - Real.exp (-ε_fn n * u₂))) +
          (TauCeti.bernsteinLevyJumpExponent (μ_nn n) u₁ -
            TauCeti.bernsteinLevyJumpExponent (μ_nn n) u₂) := by ring
    change |(max 0 P.linDrift * u₁ + _ + _) - (max 0 P.linDrift * u₂ + _ + _)| ≤ _
    rw [hsplit]
    have htri1 := abs_add_le
      ((max 0 P.linDrift * u₁ - max 0 P.linDrift * u₂) +
        ((2 * P.diffCoeff / (ε_fn n) ^ 2) * (1 - Real.exp (-ε_fn n * u₁)) -
          (2 * P.diffCoeff / (ε_fn n) ^ 2) * (1 - Real.exp (-ε_fn n * u₂))))
      (TauCeti.bernsteinLevyJumpExponent (μ_nn n) u₁ -
        TauCeti.bernsteinLevyJumpExponent (μ_nn n) u₂)
    have htri2 := abs_add_le
      (max 0 P.linDrift * u₁ - max 0 P.linDrift * u₂)
      ((2 * P.diffCoeff / (ε_fn n) ^ 2) * (1 - Real.exp (-ε_fn n * u₁)) -
        (2 * P.diffCoeff / (ε_fn n) ^ 2) * (1 - Real.exp (-ε_fn n * u₂)))
    linarith
  · have hε_tend0 : Tendsto ε_fn atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hdiff_lim : Tendsto (fun n : ℕ ↦ 2 * P.diffCoeff * B ^ 3 * ε_fn n) atTop (𝓝 0) := by
      simpa using hε_tend0.const_mul (2 * P.diffCoeff * B ^ 3)
    let tail_fn (n : ℕ) (z : ℝ) : ℝ :=
      (1 - (Ioo (ε_fn n) (N_fn n)).indicator (fun _ ↦ (1 : ℝ)) z) * min 1 (z ^ 2)
    have htail_lim : Tendsto (fun n : ℕ ↦
        (B ^ 2 + B + 1) * ∫ z in Ioi 0, tail_fn n z ∂P.branchMeasure) atTop (𝓝 0) := by
      have hint_zero : Tendsto (fun n : ℕ ↦ ∫ z in Ioi 0, tail_fn n z ∂P.branchMeasure)
          atTop (𝓝 (∫ _ in Ioi (0 : ℝ), (0 : ℝ) ∂P.branchMeasure)) :=
        tendsto_integral_of_dominated_convergence (fun z ↦ min 1 (z ^ 2))
          (fun n ↦ (((measurable_const.sub (measurable_const.indicator measurableSet_Ioo)).mul
            (continuous_const.min (continuous_id.pow 2)).measurable)).aestronglyMeasurable)
          P.integrableOn_branch_min
          (fun n ↦ Eventually.of_forall fun z ↦ by
            dsimp only [tail_fn]
            by_cases hm : z ∈ Ioo (ε_fn n) (N_fn n)
            · rw [indicator_of_mem hm, sub_self, zero_mul, norm_zero]
              exact le_min zero_le_one (sq_nonneg z)
            · rw [indicator_of_notMem hm, sub_zero, one_mul,
                Real.norm_of_nonneg (le_min zero_le_one (sq_nonneg z))])
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
            have hz0 : 0 < z := hz
            obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hε_tend0) z hz0
            obtain ⟨N₂, hN₂⟩ := exists_nat_gt z
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [eventually_ge_atTop (max N₁ N₂)] with n hn
            have h1 : ε_fn n < z := by
              have hd := hN₁ n (le_trans (le_max_left _ _) hn)
              rwa [Real.dist_eq, sub_zero, abs_of_pos (hε_pos n)] at hd
            have h2 : z < N_fn n := by
              have hle : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) hn)
              dsimp only [N_fn]
              linarith
            have hm : z ∈ Ioo (ε_fn n) (N_fn n) := ⟨h1, h2⟩
            simp [tail_fn, hm])
      rw [integral_zero] at hint_zero
      simpa using hint_zero.const_mul (B ^ 2 + B + 1)
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hdiff_lim) (δ / 2) (half_pos hδ)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp htail_lim) (δ / 2) (half_pos hδ)
    refine ⟨max N₁ N₂, fun n hn y hy ↦ ?_⟩
    have hd1 : 2 * P.diffCoeff * B ^ 3 * ε_fn n < δ / 2 := by
      have hd := hN₁ n (le_trans (le_max_left _ _) hn)
      rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (by positivity [P.diffCoeff_nonneg, hB, (hε_pos n).le])] at hd
    have hd2 : (B ^ 2 + B + 1) * ∫ z in Ioi 0, tail_fn n z ∂P.branchMeasure < δ / 2 := by
      have hnn_int : 0 ≤ ∫ z in Ioi 0, tail_fn n z ∂P.branchMeasure :=
        setIntegral_nonneg measurableSet_Ioi fun z _ ↦ by
          dsimp only [tail_fn]
          by_cases hm : z ∈ Ioo (ε_fn n) (N_fn n)
          · simp [hm]
          · simp [hm, le_min zero_le_one (sq_nonneg z)]
      have hd := hN₂ n (le_trans (le_max_right _ _) hn)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) hnn_int)] at hd
    have hjump_nn : TauCeti.bernsteinLevyJumpExponent (μ_nn n) y =
        ∫ z in Ioo (ε_fn n) (N_fn n), (1 - Real.exp (-y * z)) ∂P.branchMeasure := by
      rw [TauCeti.bernsteinLevyJumpExponent_apply,
        integral_map continuous_real_toNNReal.measurable.aemeasurable (by fun_prop)]
      refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
      have hz0 : 0 < z := (hε_pos n).trans hz.1
      rw [Real.coe_toNNReal z hz0.le, neg_mul]
    have hjump_sub : TauCeti.bernsteinLevyJumpExponent (μ_nn n) y -
        y * ∫ z, min 1 z ∂(μ_rest n) =
        ∫ z in Ioo (ε_fn n) (N_fn n),
          (1 - Real.exp (-y * z) - y * min 1 z) ∂P.branchMeasure := by
      let _ := hμ_fin n
      have hi_exp : Integrable (fun z : ℝ ↦ 1 - Real.exp (-y * z)) (μ_rest n) :=
        Integrable.of_bound (by fun_prop) 1 (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
          have hz0 : 0 < z := (hε_pos n).trans hz.1
          rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hy.1])))]
          linarith [Real.exp_pos (-y * z)])
      rw [hjump_nn, ← integral_const_mul, ← integral_sub hi_exp ((hmin_int_rest n).const_mul y)]
    have hdrift_split : -max 0 (-P.linDrift) * y + max 0 P.linDrift * y = P.linDrift * y := by
      rcases le_total 0 P.linDrift with hlin | hlin
      · rw [max_eq_right hlin, max_eq_left (by linarith)]
        ring
      · rw [max_eq_left hlin, max_eq_right (by linarith)]
        ring
    have halg : (-K_fn n * y + Φ_fn n y) - P.branchingMechanism y =
        ((2 * P.diffCoeff / (ε_fn n) ^ 2) * (1 - Real.exp (-ε_fn n * y) - ε_fn n * y) +
          P.diffCoeff * y ^ 2) +
        ((∫ z in Ioo (ε_fn n) (N_fn n),
            (1 - Real.exp (-y * z) - y * min 1 z) ∂P.branchMeasure) -
          ∫ z in Ioi 0, (1 - Real.exp (-y * z) - y * min 1 z) ∂P.branchMeasure) := by
      dsimp only [K_fn, Φ_fn]
      rw [max_eq_right hy.1, P.branchingMechanism_def]
      have h1 : (2 * P.diffCoeff / (ε_fn n) ^ 2) * (1 - Real.exp (-ε_fn n * y)) -
          (2 * P.diffCoeff / ε_fn n) * y =
          (2 * P.diffCoeff / (ε_fn n) ^ 2) * (1 - Real.exp (-ε_fn n * y) - ε_fn n * y) := by
        have hne : ε_fn n ≠ 0 := (hε_pos n).ne'
        field_simp [hne]
      linarith [hjump_sub, hdrift_split, h1]
    have herr_diff : |(2 * P.diffCoeff / (ε_fn n) ^ 2) *
        (1 - Real.exp (-ε_fn n * y) - ε_fn n * y) + P.diffCoeff * y ^ 2| ≤
        2 * P.diffCoeff * B ^ 3 * ε_fn n := by
      have hrw : (2 * P.diffCoeff / (ε_fn n) ^ 2) *
          (1 - Real.exp (-ε_fn n * y) - ε_fn n * y) + P.diffCoeff * y ^ 2 =
          (2 * P.diffCoeff / (ε_fn n) ^ 2) *
            (1 - Real.exp (-(ε_fn n * y)) - (ε_fn n * y) + (ε_fn n * y) ^ 2 / 2) := by
        have hne : ε_fn n ≠ 0 := (hε_pos n).ne'
        field_simp [hne]
      rw [hrw, abs_mul, abs_of_nonneg
        (div_nonneg (mul_nonneg zero_le_two P.diffCoeff_nonneg) (sq_nonneg _))]
      calc (2 * P.diffCoeff / (ε_fn n) ^ 2) *
            |1 - Real.exp (-(ε_fn n * y)) - (ε_fn n * y) + (ε_fn n * y) ^ 2 / 2|
          ≤ (2 * P.diffCoeff / (ε_fn n) ^ 2) * (ε_fn n * y) ^ 3 :=
            mul_le_mul_of_nonneg_left
              (abs_diff_approx_quad_le (mul_nonneg (hε_pos n).le hy.1))
              (div_nonneg (mul_nonneg zero_le_two P.diffCoeff_nonneg) (sq_nonneg _))
        _ = 2 * P.diffCoeff * y ^ 3 * ε_fn n := by
            have hne : ε_fn n ≠ 0 := (hε_pos n).ne'
            field_simp [hne]
        _ ≤ 2 * P.diffCoeff * B ^ 3 * ε_fn n := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.1 hy.2 3)
                (mul_nonneg zero_le_two P.diffCoeff_nonneg)) (hε_pos n).le
    have herr_jump : |(∫ z in Ioo (ε_fn n) (N_fn n),
          (1 - Real.exp (-y * z) - y * min 1 z) ∂P.branchMeasure) -
        ∫ z in Ioi 0, (1 - Real.exp (-y * z) - y * min 1 z) ∂P.branchMeasure| ≤
        (B ^ 2 + B + 1) * ∫ z in Ioi 0, tail_fn n z ∂P.branchMeasure := by
      let k_br (z : ℝ) : ℝ := 1 - Real.exp (-y * z) - y * min 1 z
      have hk_int : IntegrableOn k_br (Ioi 0) P.branchMeasure :=
        P.integrableOn_branchingKernel hy.1
      have hsub_set : Ioo (ε_fn n) (N_fn n) ⊆ Ioi 0 := fun z hz ↦ (hε_pos n).trans hz.1
      have hind_eq : ∫ z in Ioo (ε_fn n) (N_fn n), k_br z ∂P.branchMeasure =
          ∫ z in Ioi 0, (Ioo (ε_fn n) (N_fn n)).indicator k_br z ∂P.branchMeasure := by
        rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi,
          indicator_indicator, inter_eq_right.mpr hsub_set]
      have hind_int : IntegrableOn ((Ioo (ε_fn n) (N_fn n)).indicator k_br)
          (Ioi 0) P.branchMeasure :=
        hk_int.indicator measurableSet_Ioo
      rw [hind_eq, ← integral_sub hind_int hk_int, ← Real.norm_eq_abs]
      have htail_int : IntegrableOn (tail_fn n) (Ioi 0) P.branchMeasure := by
        refine P.integrableOn_branch_min.mono'
          (((measurable_const.sub (measurable_const.indicator measurableSet_Ioo)).mul
            (continuous_const.min (continuous_id.pow 2)).measurable)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with z _
        dsimp only [tail_fn]
        by_cases hm : z ∈ Ioo (ε_fn n) (N_fn n)
        · rw [indicator_of_mem hm, sub_self, zero_mul, norm_zero]
          exact le_min zero_le_one (sq_nonneg z)
        · rw [indicator_of_notMem hm, sub_zero, one_mul,
            Real.norm_of_nonneg (le_min zero_le_one (sq_nonneg z))]
      refine (norm_integral_le_of_norm_le (htail_int.const_mul (B ^ 2 + B + 1)) ?_).trans_eq
        (integral_const_mul _ _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      have hz0 : 0 < z := hz
      rw [Real.norm_eq_abs]
      by_cases hm : z ∈ Ioo (ε_fn n) (N_fn n)
      · simp [hm, tail_fn]
      · rw [indicator_of_notMem hm, zero_sub, abs_neg]
        dsimp only [tail_fn]
        rw [indicator_of_notMem hm, sub_zero, one_mul]
        exact abs_branchKernel_le_unif hy hz0
    rw [halg]
    linarith [abs_add_le
      ((2 * P.diffCoeff / (ε_fn n) ^ 2) *
        (1 - Real.exp (-ε_fn n * y) - ε_fn n * y) + P.diffCoeff * y ^ 2)
      ((∫ z in Ioo (ε_fn n) (N_fn n),
          (1 - Real.exp (-y * z) - y * min 1 z) ∂P.branchMeasure) -
        ∫ z in Ioi 0, (1 - Real.exp (-y * z) - y * min 1 z) ∂P.branchMeasure)]

/-- For every conservative `P : CBIParams` and $t \in \mathbb{R}_{\ge 0}$, the branching Riccati
exponent $\lambda \mapsto \psi(t, \lambda)$ is a Bernstein function on $[0, \infty)$. -/
theorem isBernsteinFunction_cbiPsi (P : CBIParams) (hcons : P.IsConservative) (t : ℝ≥0) :
    TauCeti.IsBernsteinFunction (cbiPsi P hcons t) := by
  obtain ⟨K_fn, Φ_fn, hK_nn, hΦ_nn, hΦ_bern, hΦ_lip_ex, hR_approx⟩ :=
    exists_approx_bernstein_riccati P
  choose L_fn hL_nn hΦ_lip using hΦ_lip_ex
  have hsol_ex : ∀ (n : ℕ) (lam : ℝ),
      ∃ y : ℝ → ℝ,
        ODE.IsGlobalODESolutionIci (fun _ z ↦ -K_fn n * z + Φ_fn n z) lam y := fun n lam ↦ by
    refine ODE.exists_isGlobalODESolutionIci
      (f := fun _ z ↦ -K_fn n * z + Φ_fn n z)
      (L := fun _ ↦ K_fn n + L_fn n)
      continuousOn_const (fun _ ↦ continuousOn_const) (fun _ _ z₁ z₂ ↦ ?_) lam
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      show (-K_fn n * z₁ + Φ_fn n z₁) - (-K_fn n * z₂ + Φ_fn n z₂) =
        -K_fn n * (z₁ - z₂) + (Φ_fn n z₁ - Φ_fn n z₂) by ring]
    have ht1 : |-K_fn n * (z₁ - z₂)| = K_fn n * |z₁ - z₂| := by
      rw [abs_mul, abs_neg, abs_of_nonneg (hK_nn n)]
    have ht2 := hΦ_lip n z₁ z₂
    linarith [abs_add_le (-K_fn n * (z₁ - z₂)) (Φ_fn n z₁ - Φ_fn n z₂)]
  choose ψ_n hψ_n_ode using hsol_ex
  have hψ_n_bern : ∀ (n : ℕ) (s : ℝ≥0),
      TauCeti.IsBernsteinFunction (fun lam ↦ ψ_n n lam (s : ℝ)) := fun n s ↦ by
    have hpic := picardIter_props (hK_nn n) (hL_nn n) (hΦ_bern n) (hΦ_nn n) (hΦ_lip n)
    have hlip_lam : ∀ lam₁ lam₂ : ℝ,
        |ψ_n n lam₁ (s : ℝ) - ψ_n n lam₂ (s : ℝ)| ≤
          Real.exp ((K_fn n + L_fn n + 1) * (s : ℝ)) * |lam₁ - lam₂| := fun lam₁ lam₂ ↦ by
      let e : ℝ → ℝ := fun r ↦ ψ_n n lam₁ r - ψ_n n lam₂ r
      have he_cont : ContinuousOn e (Icc 0 (s : ℝ)) :=
        ((hψ_n_ode n lam₁).continuousOn_Icc (s : ℝ)).sub
          ((hψ_n_ode n lam₂).continuousOn_Icc (s : ℝ))
      have hgr := smooth_gronwall_sq s.coe_nonneg (add_nonneg (hK_nn n) (hL_nn n)) le_rfl he_cont
        (fun r hr ↦ by
          have hd : HasDerivAt e
              ((-K_fn n * ψ_n n lam₁ r + Φ_fn n (ψ_n n lam₁ r)) -
                (-K_fn n * ψ_n n lam₂ r + Φ_fn n (ψ_n n lam₂ r))) r :=
            ((hψ_n_ode n lam₁).hasDerivAt hr.1).sub ((hψ_n_ode n lam₂).hasDerivAt hr.1)
          refine ⟨hd.differentiableAt, ?_⟩
          rw [hd.deriv, zero_add,
            show (-K_fn n * ψ_n n lam₁ r + Φ_fn n (ψ_n n lam₁ r)) -
                (-K_fn n * ψ_n n lam₂ r + Φ_fn n (ψ_n n lam₂ r)) =
              -K_fn n * e r + (Φ_fn n (ψ_n n lam₁ r) - Φ_fn n (ψ_n n lam₂ r)) by
              dsimp only [e]
              ring]
          have ht1 : |-K_fn n * e r| = K_fn n * |e r| := by
            rw [abs_mul, abs_neg, abs_of_nonneg (hK_nn n)]
          have ht2 := hΦ_lip n (ψ_n n lam₁ r) (ψ_n n lam₂ r)
          dsimp only [e] at ht1 ⊢
          linarith [abs_add_le (-K_fn n * (ψ_n n lam₁ r - ψ_n n lam₂ r))
            (Φ_fn n (ψ_n n lam₁ r) - Φ_fn n (ψ_n n lam₂ r))])
        (s : ℝ) ⟨s.coe_nonneg, le_rfl⟩
      simpa only [e, (hψ_n_ode n lam₁).apply_zero, (hψ_n_ode n lam₂).apply_zero, add_zero]
        using hgr
    have hcont_lam : Continuous (fun lam ↦ ψ_n n lam (s : ℝ)) := by
      rw [continuous_iff_continuousAt]
      intro lam₀
      rw [Metric.continuousAt_iff]
      intro ε hε
      let C_lip : ℝ := Real.exp ((K_fn n + L_fn n + 1) * (s : ℝ))
      have hC_pos : 0 < C_lip := Real.exp_pos _
      refine ⟨ε / C_lip, div_pos hε hC_pos, fun lam hlam ↦ ?_⟩
      rw [Real.dist_eq] at hlam ⊢
      calc |ψ_n n lam (s : ℝ) - ψ_n n lam₀ (s : ℝ)|
          ≤ C_lip * |lam - lam₀| := hlip_lam lam lam₀
        _ < C_lip * (ε / C_lip) := mul_lt_mul_of_pos_left hlam hC_pos
        _ = ε := mul_div_cancel₀ ε hC_pos.ne'
    exact TauCeti.isBernsteinFunction_of_tendsto
      (Eventually.of_forall fun k ↦ hpic.2.2.1 k s.coe_nonneg)
      (fun lam hlam ↦ hpic.2.2.2 hlam.le (hψ_n_ode n lam) s.coe_nonneg)
      hcont_lam.continuousAt.continuousWithinAt
  have hlim_pos : ∀ (s : ℝ≥0) {lam : ℝ}, 0 < lam →
      Tendsto (fun n ↦ ψ_n n lam (s : ℝ)) atTop (𝓝 (cbiPsi P hcons s lam)) := by
    intro s lam hlam
    rcases eq_or_lt_of_le s.coe_nonneg with hs0 | hs_pos
    · have hs_eq : s = 0 := NNReal.eq hs0.symm
      subst hs_eq
      simp only [NNReal.coe_zero, (hψ_n_ode _ lam).apply_zero, cbiPsi_zero_time P hcons hlam.le]
      exact tendsto_const_nhds
    · have hψ₀_spec := cbiPsiTrajectory_spec P hcons hlam.le
      obtain ⟨ψ_pos, _, hψ_pos_ode, hψ_pos_gt, _⟩ := exists_unique_riccati_psi_pos P hlam
      have hψ₀_pos : ∀ r ≥ 0, 0 < cbiPsiTrajectory P hcons lam r := fun r hr ↦ by
        rw [← hψ₀_spec.2.2.2 ψ_pos hψ_pos_ode (fun _ hu ↦ (hψ_pos_gt hu).le) hr]
        exact hψ_pos_gt hr
      obtain ⟨r_min, hr_min, hmin⟩ := isCompact_Icc.exists_isMinOn
        (nonempty_Icc.mpr s.coe_nonneg) (hψ₀_spec.2.1.continuousOn_Icc (s : ℝ))
      obtain ⟨r_max, hr_max, hmax⟩ := isCompact_Icc.exists_isMaxOn
        (nonempty_Icc.mpr s.coe_nonneg) (hψ₀_spec.2.1.continuousOn_Icc (s : ℝ))
      let a₀ : ℝ := cbiPsiTrajectory P hcons lam r_min / 2
      let B₀ : ℝ := cbiPsiTrajectory P hcons lam r_max + 1
      let η₀ : ℝ := min a₀ (1 / 2)
      have ha₀_pos : 0 < a₀ := half_pos (hψ₀_pos r_min hr_min.1)
      have hη₀_pos : 0 < η₀ := lt_min ha₀_pos (by norm_num)
      have hab₀ : a₀ ≤ B₀ := by
        have hle : cbiPsiTrajectory P hcons lam r_min ≤ cbiPsiTrajectory P hcons lam r_max :=
          hmin hr_max
        dsimp only [a₀, B₀] at ha₀_pos ⊢
        linarith
      obtain ⟨L₀, hL₀_nn, hL₀_lip⟩ := P.lipschitzOn_branchingMechanism_Icc ha₀_pos hab₀
      rw [Metric.tendsto_atTop]
      intro ε hε
      let η : ℝ := min η₀ (ε / 2)
      have hη_pos : 0 < η := lt_min hη₀_pos (half_pos hε)
      let δ : ℝ := η / (2 * Real.exp ((L₀ + 1) * (s : ℝ)))
      have hδ_pos : 0 < δ := div_pos hη_pos (mul_pos zero_lt_two (Real.exp_pos _))
      obtain ⟨N₀, hN₀⟩ := hR_approx (ha₀_pos.le.trans hab₀) hδ_pos
      refine ⟨N₀, fun n hn ↦ ?_⟩
      have hstay : ∀ r ∈ Icc 0 (s : ℝ),
          |ψ_n n lam r - cbiPsiTrajectory P hcons lam r| < η := by
        intro r hr
        by_contra hnot
        let E : Set ℝ :=
          {u ∈ Icc 0 (s : ℝ) | η ≤ |ψ_n n lam u - cbiPsiTrajectory P hcons lam u|}
        have hE_ne : E.Nonempty := ⟨r, hr, not_lt.mp hnot⟩
        have hE_bdd : BddBelow E := ⟨0, fun u hu ↦ hu.1.1⟩
        let e_ext : ℝ → ℝ :=
          fun u ↦ ψ_n n lam (max 0 u) - cbiPsiTrajectory P hcons lam (max 0 u)
        have he_ext_cont : Continuous e_ext :=
          (((hψ_n_ode n lam).continuousOn.comp_continuous (continuous_const.max continuous_id)
            fun _ ↦ le_max_left _ _)).sub
            (hψ₀_spec.2.1.continuousOn.comp_continuous (continuous_const.max continuous_id)
              fun _ ↦ le_max_left _ _)
        have hE_closed : IsClosed E := by
          have heq : E = Icc 0 (s : ℝ) ∩ (fun u ↦ |e_ext u|) ⁻¹' Ici η := by
            ext u
            simp only [E, mem_ofPred_eq, mem_inter_iff, mem_Icc, mem_preimage, mem_Ici, e_ext]
            exact ⟨fun ⟨hu, hge⟩ ↦ ⟨hu, by rwa [max_eq_right hu.1]⟩,
              fun ⟨hu, hge⟩ ↦ ⟨hu, by rwa [max_eq_right hu.1] at hge⟩⟩
          rw [heq]
          exact isClosed_Icc.inter (isClosed_Ici.preimage (continuous_abs.comp he_ext_cont))
        let r_s : ℝ := sInf E
        have hrs_mem : r_s ∈ E := hE_closed.csInf_mem hE_ne hE_bdd
        have hrs_pos : 0 < r_s := lt_of_le_of_ne hrs_mem.1.1 fun h0 ↦ by
          have hz := hrs_mem.2
          rw [← h0, (hψ_n_ode n lam).apply_zero, hψ₀_spec.2.1.apply_zero, sub_self,
            abs_zero] at hz
          linarith
        let e : ℝ → ℝ := fun u ↦ ψ_n n lam u - cbiPsiTrajectory P hcons lam u
        have he_cont : ContinuousOn e (Icc 0 r_s) :=
          ((hψ_n_ode n lam).continuousOn_Icc r_s).sub (hψ₀_spec.2.1.continuousOn_Icc r_s)
        have hgr := smooth_gronwall_sq hrs_pos.le hL₀_nn hδ_pos.le he_cont
          (fun u hu ↦ by
            have hu_lt : |ψ_n n lam u - cbiPsiTrajectory P hcons lam u| < η := by
              by_contra hge
              exact not_lt_of_ge
                (csInf_le hE_bdd ⟨⟨hu.1.le, hu.2.le.trans hrs_mem.1.2⟩, not_lt.mp hge⟩) hu.2
            have hu_Icc : u ∈ Icc 0 (s : ℝ) := ⟨hu.1.le, hu.2.le.trans hrs_mem.1.2⟩
            have hψ₀_in : cbiPsiTrajectory P hcons lam u ∈ Icc a₀ B₀ := by
              have h1 : cbiPsiTrajectory P hcons lam r_min ≤
                  cbiPsiTrajectory P hcons lam u := hmin hu_Icc
              have h2 : cbiPsiTrajectory P hcons lam u ≤
                  cbiPsiTrajectory P hcons lam r_max := hmax hu_Icc
              dsimp only [a₀, B₀] at ha₀_pos ⊢
              exact ⟨by linarith, by linarith⟩
            have hψn_in : ψ_n n lam u ∈ Icc a₀ B₀ := by
              have h1 : cbiPsiTrajectory P hcons lam r_min ≤
                  cbiPsiTrajectory P hcons lam u := hmin hu_Icc
              have h2 : cbiPsiTrajectory P hcons lam u ≤
                  cbiPsiTrajectory P hcons lam r_max := hmax hu_Icc
              have habs := abs_sub_lt_iff.mp (hu_lt.trans_le (min_le_left _ _))
              have hle_a₀ : η₀ ≤ a₀ := min_le_left _ _
              have hle_half : η₀ ≤ 1 / 2 := min_le_right _ _
              dsimp only [a₀, B₀] at ha₀_pos hle_a₀ ⊢
              exact ⟨by linarith [habs.2], by linarith [habs.1]⟩
            have hd : HasDerivAt e
                ((-K_fn n * ψ_n n lam u + Φ_fn n (ψ_n n lam u)) -
                  P.branchingMechanism (cbiPsiTrajectory P hcons lam u)) u :=
              ((hψ_n_ode n lam).hasDerivAt hu.1).sub (hψ₀_spec.2.1.hasDerivAt hu.1)
            refine ⟨hd.differentiableAt, ?_⟩
            rw [hd.deriv, show (-K_fn n * ψ_n n lam u + Φ_fn n (ψ_n n lam u)) -
                  P.branchingMechanism (cbiPsiTrajectory P hcons lam u) =
                ((-K_fn n * ψ_n n lam u + Φ_fn n (ψ_n n lam u)) -
                  P.branchingMechanism (ψ_n n lam u)) +
                (P.branchingMechanism (ψ_n n lam u) -
                  P.branchingMechanism (cbiPsiTrajectory P hcons lam u)) by ring]
            have hb1 := hN₀ n hn (ψ_n n lam u) ⟨ha₀_pos.le.trans hψn_in.1, hψn_in.2⟩
            have hb2 := hL₀_lip (ψ_n n lam u) hψn_in (cbiPsiTrajectory P hcons lam u) hψ₀_in
            dsimp only [e]
            linarith [abs_add_le
              ((-K_fn n * ψ_n n lam u + Φ_fn n (ψ_n n lam u)) -
                P.branchingMechanism (ψ_n n lam u))
              (P.branchingMechanism (ψ_n n lam u) -
                P.branchingMechanism (cbiPsiTrajectory P hcons lam u))])
          r_s ⟨hrs_pos.le, le_rfl⟩
        have he0 : e 0 = 0 := by
          dsimp only [e]
          rw [(hψ_n_ode n lam).apply_zero, hψ₀_spec.2.1.apply_zero, sub_self]
        rw [he0, abs_zero, zero_add] at hgr
        have hexp_le : Real.exp ((L₀ + 1) * r_s) ≤ Real.exp ((L₀ + 1) * (s : ℝ)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrs_mem.1.2 (by positivity))
        have hlt_η : Real.exp ((L₀ + 1) * (s : ℝ)) * δ = η / 2 := by
          dsimp only [δ]
          have hne : Real.exp ((L₀ + 1) * (s : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
          field_simp [hne]
        have hrs_bd : |e r_s| ≤ η / 2 :=
          (hgr.trans (mul_le_mul_of_nonneg_right hexp_le hδ_pos.le)).trans_eq hlt_η
        dsimp only [e] at hrs_bd
        linarith [hrs_mem.2]
      rw [Real.dist_eq]
      exact lt_of_le_of_lt
        ((hstay (s : ℝ) ⟨s.coe_nonneg, le_rfl⟩).le.trans (min_le_right _ _))
        (half_lt_self hε)
  have hmono : ∀ s : ℝ≥0, MonotoneOn (cbiPsi P hcons s) (Ici 0) := fun s lam₁ h1 lam₂ h2 hle ↦ by
    rcases eq_or_lt_of_le (mem_Ici.mp h1) with rfl | hlam₁_pos
    · rw [cbiPsi_zero_lam]
      exact cbiPsi_nonneg P hcons s lam₂
    · exact le_of_tendsto_of_tendsto (hlim_pos s hlam₁_pos) (hlim_pos s (hlam₁_pos.trans_le hle))
        (Eventually.of_forall fun n ↦ (hψ_n_bern n s).monotoneOn h1 h2 hle)
  have hcont_zero : ContinuousWithinAt (cbiPsi P hcons t) (Ici 0) 0 := by
    let lam_m (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
    have hlam_pos : ∀ m : ℕ, 0 < lam_m m := fun m ↦ div_pos zero_lt_one (by positivity)
    have hlam_anti : Antitone lam_m := fun m₁ m₂ hm ↦
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    let ψ_seq (m : ℕ) (s : ℝ) : ℝ := cbiPsi P hcons s.toNNReal (lam_m m)
    let τ (s : ℝ) : ℝ := ⨅ m : ℕ, ψ_seq m s
    have hseq_anti : ∀ s : ℝ, Antitone (fun m ↦ ψ_seq m s) := fun s m₁ m₂ hm ↦
      hmono _ (hlam_pos m₂).le (hlam_pos m₁).le (hlam_anti hm)
    have hseq_bdd : ∀ s : ℝ, BddBelow (range fun m ↦ ψ_seq m s) := fun s ↦
      ⟨0, by
        rintro _ ⟨m, rfl⟩
        exact cbiPsi_nonneg _ _ _ _⟩
    have hτ_tend : ∀ s : ℝ, Tendsto (fun m ↦ ψ_seq m s) atTop (𝓝 (τ s)) := fun s ↦
      tendsto_atTop_ciInf (hseq_anti s) (hseq_bdd s)
    have hτ_nn : ∀ s : ℝ, 0 ≤ τ s := fun s ↦ le_ciInf fun m ↦ cbiPsi_nonneg _ _ _ _
    have hτ_le0 : ∀ m s, ψ_seq m s ≤ ψ_seq 0 s := fun m s ↦ hseq_anti s (Nat.zero_le m)
    have hlip_Icc : ∀ S : ℝ, 0 ≤ S → ∃ M_S > 0,
        (∀ m : ℕ, ∀ u ∈ Icc 0 S, |P.branchingMechanism (ψ_seq m u)| ≤ M_S) ∧
        ∀ s₁ ∈ Icc 0 S, ∀ s₂ ∈ Icc 0 S, |τ s₁ - τ s₂| ≤ M_S * |s₁ - s₂| := fun S hS ↦ by
      have h0_cont : ContinuousOn (ψ_seq 0) (Icc 0 S) :=
        ((continuous_cbiPsi_time P hcons (hlam_pos 0).le).comp
          continuous_real_toNNReal).continuousOn
      obtain ⟨u_max, _, hmax_S⟩ :=
        isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hS) h0_cont
      let B_S : ℝ := ψ_seq 0 u_max
      obtain ⟨M_S, hM_pos, hM_bd⟩ := (isCompact_Icc.image_of_continuousOn
        (P.continuousOn_branchingMechanism.mono (Icc_subset_Ici_self : Icc 0 B_S ⊆ Ici 0)))
        |>.isBounded.exists_pos_norm_le
      have hR_bd : ∀ y ∈ Icc 0 B_S, |P.branchingMechanism y| ≤ M_S := fun y hy ↦ by
        simpa [Real.norm_eq_abs] using hM_bd (P.branchingMechanism y) ⟨y, hy, rfl⟩
      have hm_in : ∀ m : ℕ, ∀ u ∈ Icc 0 S, ψ_seq m u ∈ Icc 0 B_S := fun m u hu ↦
        ⟨cbiPsi_nonneg _ _ _ _, (hτ_le0 m u).trans (hmax_S hu)⟩
      have hord : ∀ {a b : ℝ}, a ∈ Icc 0 S → b ∈ Icc 0 S → a ≤ b →
          |τ b - τ a| ≤ M_S * (b - a) := fun {a b} ha hb hab ↦ by
        refine le_of_tendsto (((hτ_tend b).sub (hτ_tend a)).abs) (Eventually.of_forall fun m ↦ ?_)
        have hspec := (cbiPsiTrajectory_spec P hcons (hlam_pos m).le).2.1
        have h_ig : IntervalIntegrable
            (fun u ↦ P.branchingMechanism (cbiPsiTrajectory P hcons (lam_m m) u)) volume a b :=
          ((P.continuousOn_branchingMechanism.comp hspec.continuousOn fun u hu ↦
            (cbiPsiTrajectory_spec P hcons (hlam_pos m).le).2.2.1 hu).mono
            fun u (hu : u ∈ Icc a b) ↦ ha.1.trans hu.1).intervalIntegrable_of_Icc hab
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
          (hspec.continuousOn.mono fun u (hu : u ∈ Icc a b) ↦ ha.1.trans hu.1)
          (fun u hu ↦ hspec.hasDerivAt (ha.1.trans_lt hu.1)) h_ig
        have hseq_eq : ψ_seq m b - ψ_seq m a =
            cbiPsiTrajectory P hcons (lam_m m) b - cbiPsiTrajectory P hcons (lam_m m) a := by
          dsimp only [ψ_seq, cbiPsi]
          rw [Real.coe_toNNReal b hb.1, Real.coe_toNNReal a ha.1]
        rw [hseq_eq, ← hftc, ← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M_S) fun u hu ↦ ?_)
          |>.trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hab), mul_comm])
        rw [uIoc_of_le hab] at hu
        have hu_Icc : u ∈ Icc 0 S := ⟨ha.1.trans hu.1.le, hu.2.trans hb.2⟩
        have heq_u : cbiPsiTrajectory P hcons (lam_m m) u = ψ_seq m u := by
          dsimp only [ψ_seq, cbiPsi]
          rw [Real.coe_toNNReal u hu_Icc.1]
        rw [Real.norm_eq_abs, heq_u]
        exact hR_bd _ (hm_in m u hu_Icc)
      refine ⟨M_S, hM_pos, fun m u hu ↦ hR_bd _ (hm_in m u hu), fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
      rcases le_total s₁ s₂ with hle | hle
      · rw [abs_sub_comm, abs_sub_comm s₁ s₂, abs_of_nonneg (sub_nonneg.mpr hle)]
        exact hord hs₁ hs₂ hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact hord hs₂ hs₁ hle
    have hτ_cont_Ici : ContinuousOn τ (Ici 0) := fun s (hs : 0 ≤ s) ↦ by
      obtain ⟨M_S, hM_pos, _, hlip⟩ := hlip_Icc (s + 1) (by linarith)
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      refine ⟨min 1 (ε / M_S), lt_min zero_lt_one (div_pos hε hM_pos), fun u hu hdist ↦ ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have hu_Icc : u ∈ Icc 0 (s + 1) := by
        refine ⟨hu, ?_⟩
        have hlt1 : |u - s| < 1 := hdist.trans_le (min_le_left _ _)
        linarith [(abs_lt.mp hlt1).2]
      calc |τ u - τ s|
          ≤ M_S * |u - s| := hlip u hu_Icc s ⟨hs, by linarith⟩
        _ < M_S * (ε / M_S) :=
            mul_lt_mul_of_pos_left (hdist.trans_le (min_le_right _ _)) hM_pos
        _ = ε := mul_div_cancel₀ ε hM_pos.ne'
    have hτ_cont : Continuous τ := by
      have hmax_nn : ∀ s : ℝ, (max 0 s).toNNReal = s.toNNReal := fun s ↦ by
        rcases le_total 0 s with hs | hs
        · rw [max_eq_right hs]
        · rw [max_eq_left hs, Real.toNNReal_zero, Real.toNNReal_of_nonpos hs]
      have heq : τ = fun s ↦ τ (max 0 s) := funext fun s ↦ by
        dsimp only [τ, ψ_seq]
        simp only [hmax_nn]
      rw [heq]
      exact hτ_cont_Ici.comp_continuous (continuous_const.max continuous_id)
        fun _ ↦ le_max_left 0 _
    have hRτ_cont : Continuous (fun u ↦ P.branchingMechanism (τ u)) :=
      P.continuousOn_branchingMechanism.comp_continuous hτ_cont hτ_nn
    have hτ_int_eq : ∀ s ≥ 0, τ s = ∫ u in (0 : ℝ)..s, P.branchingMechanism (τ u) :=
      fun s hs ↦ by
        obtain ⟨M_S, _, hm_bd, _⟩ := hlip_Icc s hs
        have hlim_lam0 : Tendsto lam_m atTop (𝓝 0) := by
          simpa [lam_m] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        have hlim_int : Tendsto
            (fun m ↦ ∫ u in Ioc 0 s, P.branchingMechanism (ψ_seq m u))
            atTop (𝓝 (∫ u in Ioc 0 s, P.branchingMechanism (τ u))) :=
          tendsto_integral_of_dominated_convergence (fun _ ↦ M_S)
            (fun m ↦ by
              have hc : Continuous (ψ_seq m) :=
                (continuous_cbiPsi_time P hcons (hlam_pos m).le).comp continuous_real_toNNReal
              exact (P.continuousOn_branchingMechanism.comp_continuous hc
                fun _ ↦ cbiPsi_nonneg _ _ _ _).aestronglyMeasurable)
            (continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
            (fun m ↦ by
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
              rw [Real.norm_eq_abs]
              exact hm_bd m u (Ioc_subset_Icc_self hu))
            (by
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with u _
              exact (P.continuousOn_branchingMechanism (τ u) (hτ_nn u)).tendsto.comp
                (tendsto_nhdsWithin_iff.mpr
                  ⟨hτ_tend u, Eventually.of_forall fun _ ↦ cbiPsi_nonneg _ _ _ _⟩))
        have hm_eq : ∀ m : ℕ, ψ_seq m s =
            lam_m m + ∫ u in Ioc 0 s, P.branchingMechanism (ψ_seq m u) := fun m ↦ by
          have hspec := (cbiPsiTrajectory_spec P hcons (hlam_pos m).le).2.1
          have h_ig : IntervalIntegrable
              (fun u ↦ P.branchingMechanism (cbiPsiTrajectory P hcons (lam_m m) u)) volume 0 s :=
            ((P.continuousOn_branchingMechanism.comp hspec.continuousOn fun u hu ↦
              (cbiPsiTrajectory_spec P hcons (hlam_pos m).le).2.2.1 hu).mono
              fun u (hu : u ∈ Icc 0 s) ↦ hu.1).intervalIntegrable_of_Icc hs
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs
            (hspec.continuousOn_Icc s) (fun u hu ↦ hspec.hasDerivAt hu.1) h_ig
          rw [hspec.apply_zero, intervalIntegral.integral_of_le hs] at hftc
          have hc_int :
              ∫ u in Ioc 0 s, P.branchingMechanism (cbiPsiTrajectory P hcons (lam_m m) u) =
                ∫ u in Ioc 0 s, P.branchingMechanism (ψ_seq m u) :=
            setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
              dsimp only [ψ_seq, cbiPsi]
              rw [Real.coe_toNNReal u hu.1.le]
          have hseq_s : ψ_seq m s = cbiPsiTrajectory P hcons (lam_m m) s := by
            dsimp only [ψ_seq, cbiPsi]
            rw [Real.coe_toNNReal s hs]
          linarith
        have hrhs : Tendsto (fun m ↦ ψ_seq m s) atTop
            (𝓝 (0 + ∫ u in Ioc 0 s, P.branchingMechanism (τ u))) := by
          simpa only [← hm_eq] using hlim_lam0.add hlim_int
        rw [zero_add, ← intervalIntegral.integral_of_le hs] at hrhs
        exact tendsto_nhds_unique (hτ_tend s) hrhs
    have hτ_ode : ODE.IsGlobalODESolutionIci (fun _ y ↦ P.branchingMechanism y) 0 τ :=
      ⟨hτ_cont.continuousOn, by rw [hτ_int_eq 0 le_rfl, intervalIntegral.integral_same],
        fun s hs ↦ ((hRτ_cont.integral_hasStrictDerivAt 0 s).hasDerivAt.hasDerivWithinAt).congr
          (fun u hu ↦ hτ_int_eq u hu) (hτ_int_eq s hs)⟩
    have hτ_zero : τ (t : ℝ) = 0 :=
      ((cbiPsiTrajectory_spec P hcons le_rfl).2.2.2 τ hτ_ode (fun s _ ↦ hτ_nn s) t.coe_nonneg)
        |>.trans (cbiPsiTrajectory_zero_lam P hcons t.coe_nonneg)
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have ht_zero : Tendsto (fun m ↦ cbiPsi P hcons t (lam_m m)) atTop (𝓝 0) := by
      have heq_t : (fun m ↦ cbiPsi P hcons t (lam_m m)) = fun m ↦ ψ_seq m (t : ℝ) := by
        funext m
        simp [ψ_seq]
      rw [heq_t, ← hτ_zero]
      exact hτ_tend (t : ℝ)
    obtain ⟨m₀, hm₀⟩ := (Metric.tendsto_atTop.mp ht_zero) ε hε
    refine ⟨lam_m m₀, hlam_pos m₀, fun lam hlam hdist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hlam] at hdist
    rw [Real.dist_eq, cbiPsi_zero_lam, sub_zero, abs_of_nonneg (cbiPsi_nonneg P hcons t lam)]
    have hm₀_lt : cbiPsi P hcons t (lam_m m₀) < ε := by
      have hd := hm₀ m₀ le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (cbiPsi_nonneg P hcons t (lam_m m₀))] at hd
    exact (hmono t hlam (hlam_pos m₀).le hdist.le).trans_lt hm₀_lt
  exact TauCeti.isBernsteinFunction_of_tendsto
    (Eventually.of_forall fun n ↦ hψ_n_bern n t)
    (fun _ hlam ↦ hlim_pos t hlam) hcont_zero

/-- For every conservative `P : CBIParams` and $t \in \mathbb{R}_{\ge 0}$, the immigration Riccati
exponent $\lambda \mapsto \phi(t, \lambda)$ is a Bernstein function on $[0, \infty)$. -/
theorem isBernsteinFunction_cbiPhi (P : CBIParams) (hcons : P.IsConservative) (t : ℝ≥0) :
    TauCeti.IsBernsteinFunction (cbiPhi P hcons t) := by
  have hb : TauCeti.IsBernsteinFunction (fun lam ↦
      ∫ s in (0 : ℝ)..(t : ℝ), P.immigrationMechanism (cbiPsi P hcons s.toNNReal lam)) :=
    isBernsteinFunction_integral_of_continuous t.coe_nonneg
      (fun s _ ↦ (isBernsteinFunction_immigrationMechanism P).comp
        (isBernsteinFunction_cbiPsi P hcons s.toNNReal))
      (fun lam hlam ↦ P.continuousOn_immigrationMechanism.comp
        (((continuous_cbiPsi_time P hcons hlam).comp continuous_real_toNNReal).continuousOn)
        fun s _ ↦ cbiPsi_nonneg P hcons s.toNNReal lam)
  refine hb.congr fun lam (hlam : 0 ≤ lam) ↦ ?_
  rw [cbiPhi_of_nonneg P hcons t hlam]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le t.coe_nonneg] at hs
  dsimp only [cbiPsi]
  rw [Real.coe_toNNReal s hs.1]

end ProbabilityTheory

end
