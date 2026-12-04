/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.KreinResolvent.RankOne
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Perturbative Krein Eigenvalue Shifts, Residue Wave Functions, and Sokhotski–Plemelj Jumps

This module develops two analytical components of rank-one and multi-center Krein resolvent
perturbation theory under standard Lean axioms:

1. **Small-coupling Krein eigenvalue shift expansions (`O(α³)`)**: local existence via Banach
   contraction and exact quadratic Taylor asymptotics via self-substitution for both the regular
   shift equation `δ + α c_k - α δ f_reg(E_k + δ) = 0` and the renormalized shift equation
   `δ + α_R c_k + α_R (c_k / (E_k + s)) δ - α_R δ f_ren(E_k + δ) = 0`.
2. **Normalized residue wave-function second-order expansions (`O(δ³)` and `O(α³)`)**: the phase
   factor `LinearPMap.kreinPhaseFactor`, the residue wave-function evaluation
   `LinearPMap.kreinResidueWaveAt`, its quadratic `O(δ³)` expansion on `𝓝[≠] 0`, and its composed
   `O(α³)` expansion in both regular and renormalized regimes.
3. **Sokhotski–Plemelj boundary-value jump factorization (`1`-center and `N`-center)**: exact
   rank-one factorization `G_+(x, y) - G_-(x, y) = 2πi η(x) conj(η(y))` across the continuous
   spectrum for single-center Krein kernels and general `N`-center Hermitian-conjugate Krein
   matrices (covering both regular `LinearPMap.kreinMatrix` and renormalized matrices).
4. **Concrete witnesses**: an explicit two-level root branch and residue wave-function expansion at
   `E_k = 1`, and a one-dimensional chiral continuum Green-kernel jump witness.

## Main declarations

* `LinearPMap.exists_kreinShiftRoot_of_contDiffAt`, `LinearPMap.isBigO_kreinShiftRoot_id`,
  `LinearPMap.hasDerivAt_kreinShiftRoot_zero`,
  `LinearPMap.isBigO_kreinShiftRoot_sub_quadratic`: regular small-coupling root existence and
  `O(α³)` shift expansion.
* `LinearPMap.kreinRenormShiftEq_of_inv_eq`,
  `LinearPMap.exists_kreinRenormShiftRoot_of_contDiffAt`,
  `LinearPMap.hasDerivAt_kreinRenormShiftRoot_zero`,
  `LinearPMap.isBigO_kreinRenormShiftRoot_sub_quadratic`: renormalized small-coupling root
  existence and `O(α_R³)` shift expansion.
* `LinearPMap.kreinPhaseFactor`, `LinearPMap.kreinResidueWaveAt`, `LinearPMap.realSign`,
  `LinearPMap.kreinWaveZero`, `LinearPMap.kreinWaveFirst`, `LinearPMap.kreinWaveSecond`,
  `LinearPMap.isBigO_kreinResidueWaveAt_sub_quadratic`,
  `LinearPMap.isBigO_kreinResidueWaveAt_comp_shift_sub_quadratic`,
  `LinearPMap.isBigO_kreinResidueWaveAt_comp_renormShift_sub_quadratic`,
  `LinearPMap.kreinRenormModeCoeff_eq`: normalized residue wave-function second-order asymptotics.
* `LinearPMap.kreinPrincipal_inv_sub_conj`, `LinearPMap.kreinJump_oneCenter`,
  `LinearPMap.kreinMultiCenterEigenmode`, `LinearPMap.isUnit_det_of_eq_conjTranspose`,
  `LinearPMap.kreinJump_multiCenter`, `LinearPMap.kreinMatrix_conjTranspose`,
  `LinearPMap.kreinMatrix_sub_kreinMatrix`, `LinearPMap.kreinJump_kreinMatrix`: single-center and
  multi-center Sokhotski–Plemelj jump factorizations.
* `LinearPMap.twoLevelShift`, `LinearPMap.isBigO_twoLevelShift_sub_quadratic`,
  `LinearPMap.isBigO_twoLevel_kreinResidueWaveAt_sub_quadratic`,
  `LinearPMap.chiralFreeGreenPlus`, `LinearPMap.chiralFreeGreenMinus`,
  `LinearPMap.chiralPlaneWave`, `LinearPMap.chiralFreeGreen_kreinJump_oneCenter`: concrete
  two-level and chiral continuum witnesses.
-/

public section

noncomputable section

open Asymptotics Filter Set Topology
open scoped ContDiff Topology

namespace LinearPMap

/-! ### Small-coupling Krein eigenvalue shift expansions -/

section EigenvalueShift

private def clampSymm (r x : ℝ) : ℝ := max (-r) (min r x)

private lemma abs_clampSymm_le {r : ℝ} (hr : 0 ≤ r) (x : ℝ) : |clampSymm r x| ≤ r :=
  abs_le.mpr ⟨le_max_left (-r) (min r x), max_le (by linarith) (min_le_left r x)⟩

private lemma clampSymm_eq_of_abs_le {r x : ℝ} (hx : |x| ≤ r) : clampSymm r x = x := by
  rcases abs_le.mp hx with ⟨h1, h2⟩
  simp [clampSymm, min_eq_right h2, max_eq_right h1]

private lemma abs_clampSymm_sub_le (r x y : ℝ) :
    |clampSymm r x - clampSymm r y| ≤ |x - y| := by
  have hmin : |min r x - min r y| ≤ |x - y| := by
    rcases le_total r x with hx | hx <;> rcases le_total r y with hy | hy
    · simp [min_eq_left hx, min_eq_left hy]
    · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (by linarith)]
      exact (by linarith : r - y ≤ x - y).trans (le_abs_self _)
    · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (by linarith)]
      linarith [neg_le_abs (x - y)]
    · simp [min_eq_right hx, min_eq_right hy]
  simp only [clampSymm]
  rcases le_total (-r) (min r x) with hx | hx <;> rcases le_total (-r) (min r y) with hy | hy
  · simpa [max_eq_right hx, max_eq_right hy] using hmin
  · rw [max_eq_right hx, max_eq_left hy, abs_of_nonneg (by linarith)]
    linarith [(abs_le.mp hmin).2]
  · rw [max_eq_left hx, max_eq_right hy, abs_of_nonpos (by linarith)]
    linarith [(abs_le.mp hmin).1]
  · simp [max_eq_left hx, max_eq_left hy]

/-- Local existence, continuity, sign, and principal-function zero property of the small-coupling
Krein eigenvalue shift solving `δ α + α * c_k - α * δ α * f_reg (E_k + δ α) = 0`. -/
theorem exists_kreinShiftRoot_of_contDiffAt {f_reg : ℝ → ℝ} {c_k E_k : ℝ} {n : ℕ∞ω}
    (hc : 0 < c_k) (hf : ContDiffAt ℝ n f_reg E_k) (hn : 1 ≤ n) :
    ∃ η > 0, ∃ δ : ℝ → ℝ,
      δ 0 = 0 ∧
      ContinuousOn δ (Metric.ball 0 η) ∧
      (∀ α, |α| < η → δ α + α * c_k - α * δ α * f_reg (E_k + δ α) = 0) ∧
      (∀ α, |α| < η → (0 < α → δ α < 0) ∧ (α < 0 → 0 < δ α)) ∧
      (∀ α, |α| < η → α ≠ 0 → α⁻¹ - (c_k / (-δ α) + f_reg (E_k + δ α)) = 0) := by
  classical
  obtain ⟨K, t, ht_nhds, hLip_t⟩ := (hf.of_le hn).exists_lipschitzOnWith
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp ht_nhds
  let r : ℝ := r₀ / 2
  have hr_pos : 0 < r := half_pos hr₀_pos
  have hcb_sub : Metric.closedBall E_k r ⊆ t :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀_pos)).trans hr₀_sub
  have hLip : ∀ u v, |u| ≤ r → |v| ≤ r →
      |f_reg (E_k + u) - f_reg (E_k + v)| ≤ (K : ℝ) * |u - v| := fun u v hu hv ↦ by
    have hu_m : E_k + u ∈ Metric.closedBall E_k r := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hu
    have hv_m : E_k + v ∈ Metric.closedBall E_k r := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hv
    simpa [Real.dist_eq] using (hLip_t.mono hcb_sub).dist_le_mul (E_k + u) hu_m (E_k + v) hv_m
  let M : ℝ := |f_reg E_k| + (K : ℝ) * r
  have hbound : ∀ u, |u| ≤ r → |f_reg (E_k + u)| ≤ M := fun u hu ↦ by
    have h0 : |f_reg (E_k + u) - f_reg E_k| ≤ (K : ℝ) * |u| := by
      simpa [add_zero, sub_zero] using hLip u 0 hu (by simp [hr_pos.le])
    have htri : |f_reg (E_k + u)| ≤ |f_reg E_k| + |f_reg (E_k + u) - f_reg E_k| := by
      simpa [add_sub_cancel] using abs_add_le (f_reg E_k) (f_reg (E_k + u) - f_reg E_k)
    have h0' : |f_reg (E_k + u) - f_reg E_k| ≤ (K : ℝ) * r :=
      h0.trans (mul_le_mul_of_nonneg_left hu K.coe_nonneg)
    linarith
  let η₁ : ℝ := 1 / (2 * (M + r * (K : ℝ) + 1))
  let η₂ : ℝ := r / (c_k + r * M + 1)
  let η : ℝ := min η₁ η₂
  have hη₁_pos : 0 < η₁ := by positivity
  have hη₂_pos : 0 < η₂ := by positivity
  have hη_pos : 0 < η := lt_min hη₁_pos hη₂_pos
  let G : ℝ → ℝ → ℝ := fun α x ↦ -α * c_k + α * clampSymm r x * f_reg (E_k + clampSymm r x)
  have hContract : ∀ α, |α| < η → ContractingWith (1 / 2 : NNReal) (G α) := fun α hα ↦ by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
    let u := clampSymm r x
    let v := clampSymm r y
    have hu : |u| ≤ r := abs_clampSymm_le hr_pos.le x
    have hv : |v| ≤ r := abs_clampSymm_le hr_pos.le y
    have huv : |u - v| ≤ |x - y| := abs_clampSymm_sub_le r x y
    have hdiff : G α x - G α y =
        α * ((u - v) * f_reg (E_k + u) + v * (f_reg (E_k + u) - f_reg (E_k + v))) := by
      dsimp [G, u, v]; ring
    have h1 : |(u - v) * f_reg (E_k + u)| ≤ M * |x - y| := by
      rw [abs_mul, mul_comm M]
      exact mul_le_mul huv (hbound u hu) (abs_nonneg _) (abs_nonneg _)
    have h2 : |v * (f_reg (E_k + u) - f_reg (E_k + v))| ≤ r * (K : ℝ) * |x - y| := by
      rw [abs_mul, mul_assoc]
      exact (mul_le_mul hv (hLip u v hu hv) (abs_nonneg _) hr_pos.le).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left huv K.coe_nonneg) hr_pos.le)
    have hα_le : |α| * (M + r * (K : ℝ)) ≤ 1 / 2 := by
      have hα₁ : |α| ≤ η₁ := (hα.trans_le (min_le_left _ _)).le
      have hden : 0 < M + r * (K : ℝ) + 1 := by positivity
      calc
        |α| * (M + r * (K : ℝ))
          ≤ η₁ * (M + r * (K : ℝ) + 1) :=
            mul_le_mul hα₁ (by linarith) (by positivity) hη₁_pos.le
        _ = 1 / 2 := by dsimp [η₁]; field_simp [hden.ne']
    rw [Real.dist_eq, Real.dist_eq, hdiff, abs_mul]
    have hsum : |(u - v) * f_reg (E_k + u) + v * (f_reg (E_k + u) - f_reg (E_k + v))| ≤
        (M + r * (K : ℝ)) * |x - y| := by
      linarith [abs_add_le ((u - v) * f_reg (E_k + u)) (v * (f_reg (E_k + u) - f_reg (E_k + v)))]
    calc
      |α| * |(u - v) * f_reg (E_k + u) + v * (f_reg (E_k + u) - f_reg (E_k + v))|
        ≤ (|α| * (M + r * (K : ℝ))) * |x - y| := by
          simpa [mul_assoc] using mul_le_mul_of_nonneg_left hsum (abs_nonneg α)
      _ ≤ ((1 / 2 : NNReal) : ℝ) * |x - y| := by
          norm_num; exact mul_le_mul_of_nonneg_right hα_le (abs_nonneg _)
  let δ : ℝ → ℝ := fun α ↦
    if hα : |α| < η then ContractingWith.fixedPoint (G α) (hContract α hα) else 0
  have hδ_eq : ∀ α (hα : |α| < η), δ α = G α (δ α) := fun α hα ↦ by
    have hsel : δ α = ContractingWith.fixedPoint (G α) (hContract α hα) := by
      dsimp only [δ]; exact dite_eq_left hα
    rw [hsel]
    exact ((hContract α hα).fixedPoint_isFixedPt).symm
  have hδ_bound : ∀ α, |α| < η → |δ α| ≤ r := fun α hα ↦ by
    rw [hδ_eq α hα]
    let u := clampSymm r (δ α)
    have hu : |u| ≤ r := abs_clampSymm_le hr_pos.le (δ α)
    have hfu : |f_reg (E_k + u)| ≤ M := hbound u hu
    have hα₂ : |α| ≤ η₂ := (hα.trans_le (min_le_right _ _)).le
    have hden : 0 < c_k + r * M + 1 := by positivity
    calc
      |-α * c_k + α * u * f_reg (E_k + u)|
        ≤ |α| * c_k + |α| * (|u| * |f_reg (E_k + u)|) := by
          simpa [abs_mul, abs_of_pos hc, mul_assoc] using
            abs_add_le (-α * c_k) (α * u * f_reg (E_k + u))
      _ ≤ |α| * (c_k + r * M) := by
          have hp : |u| * |f_reg (E_k + u)| ≤ r * M :=
            mul_le_mul hu hfu (abs_nonneg _) hr_pos.le
          nlinarith [abs_nonneg α]
      _ ≤ η₂ * (c_k + r * M + 1) := mul_le_mul hα₂ (by linarith) (by positivity) hη₂_pos.le
      _ = r := by dsimp [η₂]; field_simp [hden.ne']
  have hδ_root : ∀ α, |α| < η → δ α + α * c_k - α * δ α * f_reg (E_k + δ α) = 0 := fun α hα ↦ by
    have hfix := hδ_eq α hα
    dsimp [G] at hfix
    rw [clampSymm_eq_of_abs_le (hδ_bound α hα)] at hfix
    linarith
  have hδ0 : δ 0 = 0 := by linarith [hδ_root 0 (by simpa using hη_pos)]
  have hδ_cont : ContinuousOn δ (Metric.ball 0 η) := by
    have hLipδ : LipschitzOnWith ⟨2 * (c_k + r * M), by positivity⟩ δ (Metric.ball 0 η) := by
      refine lipschitzOnWith_iff_dist_le_mul.mpr fun α hα β hβ ↦ ?_
      have hα' : |α| < η := by simpa [Metric.mem_ball, Real.dist_eq] using hα
      have hβ' : |β| < η := by simpa [Metric.mem_ball, Real.dist_eq] using hβ
      have hsα : δ α = ContractingWith.fixedPoint (G α) (hContract α hα') := by
        dsimp only [δ]; exact dite_eq_left hα'
      have hsβ : δ β = ContractingWith.fixedPoint (G β) (hContract β hβ') := by
        dsimp only [δ]; exact dite_eq_left hβ'
      rw [hsα, hsβ]
      have hG_diff : ∀ z, dist (G α z) (G β z) ≤ |α - β| * (c_k + r * M) := fun z ↦ by
        let u := clampSymm r z
        have hu : |u| ≤ r := abs_clampSymm_le hr_pos.le z
        have hfu : |f_reg (E_k + u)| ≤ M := hbound u hu
        have hsub : G α z - G β z = (α - β) * (-c_k + u * f_reg (E_k + u)) := by
          dsimp [G, u]; ring
        rw [Real.dist_eq, hsub, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have htri := abs_add_le (-c_k) (u * f_reg (E_k + u))
        rw [abs_neg, abs_of_pos hc, abs_mul] at htri
        have hp : |u| * |f_reg (E_k + u)| ≤ r * M :=
          mul_le_mul hu hfu (abs_nonneg _) hr_pos.le
        linarith
      have hres := (hContract α hα').fixedPoint_lipschitz_in_map (hContract β hβ') hG_diff
      refine hres.trans_eq ?_
      rw [Real.dist_eq]
      norm_num
      change |α - β| * (c_k + r * M) / (1 / 2) = (2 * (c_k + r * M)) * |α - β|
      ring
    exact hLipδ.continuousOn
  have hδ_sign : ∀ α, |α| < η → (0 < α → δ α < 0) ∧ (α < 0 → 0 < δ α) := fun α hα ↦ by
    have hfac : 0 < 1 - α * f_reg (E_k + δ α) := by
      have hf_le : |f_reg (E_k + δ α)| ≤ M := hbound (δ α) (hδ_bound α hα)
      have hα₁ : |α| ≤ η₁ := (hα.trans_le (min_le_left _ _)).le
      have hden : 0 < M + r * (K : ℝ) + 1 := by positivity
      have hαM : |α * f_reg (E_k + δ α)| ≤ 1 / 2 := by
        rw [abs_mul]
        calc
          |α| * |f_reg (E_k + δ α)|
            ≤ η₁ * (M + r * (K : ℝ) + 1) :=
              mul_le_mul hα₁ (by linarith [mul_nonneg hr_pos.le K.coe_nonneg])
                (abs_nonneg _) hη₁_pos.le
          _ = 1 / 2 := by dsimp [η₁]; field_simp [hden.ne']
      linarith [(abs_le.mp hαM).2]
    have hprod : δ α * (1 - α * f_reg (E_k + δ α)) = -α * c_k := by linarith [hδ_root α hα]
    exact ⟨fun hpos ↦ by
      by_contra hnot; push Not at hnot
      nlinarith [mul_nonneg hnot hfac.le], fun hneg ↦ by
      by_contra hnot; push Not at hnot
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hnot hfac.le]⟩
  refine ⟨η, hη_pos, δ, hδ0, hδ_cont, hδ_root, hδ_sign, fun α hα hα_ne ↦ ?_⟩
  have hδ_ne : δ α ≠ 0 :=
    (lt_or_gt_of_ne hα_ne).elim (fun hn ↦ ((hδ_sign α hα).2 hn).ne')
      (fun hp ↦ ((hδ_sign α hα).1 hp).ne)
  have hroot := hδ_root α hα
  field_simp [hα_ne, neg_ne_zero.mpr hδ_ne]
  linarith

/-- Any root branch `δ` of the regular Krein shift equation tending to `0` at `0` satisfies
`δ =O[𝓝 0] id`. -/
theorem isBigO_kreinShiftRoot_id {f_reg δ : ℝ → ℝ} {c_k E_k : ℝ}
    (hf : ContinuousAt f_reg E_k) (hδ0 : Tendsto δ (𝓝 0) (𝓝 0))
    (heq : ∀ᶠ α in 𝓝 0, δ α + α * c_k - α * δ α * f_reg (E_k + δ α) = 0) :
    δ =O[𝓝 0] id := by
  have hadd : Tendsto (fun α ↦ E_k + δ α) (𝓝 (0 : ℝ)) (𝓝 E_k) := by
    simpa using (tendsto_const_nhds (x := E_k)).add hδ0
  have hmul : Tendsto (fun α ↦ α * f_reg (E_k + δ α)) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul (hf.tendsto.comp hadd)
  have hsmall : ∀ᶠ α in 𝓝 0, |α * f_reg (E_k + δ α)| < 1 / 2 := by
    filter_upwards [hmul.eventually
      (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))] with α hα
    simpa [Real.dist_eq] using hα
  refine isBigO_iff.mpr ⟨2 * |c_k|, ?_⟩
  filter_upwards [heq, hsmall] with α hα_eq hα_lt
  have hfac : 1 / 2 ≤ |1 - α * f_reg (E_k + δ α)| :=
    (by linarith [(abs_lt.mp hα_lt).2] : 1 / 2 ≤ 1 - α * f_reg (E_k + δ α)).trans (le_abs_self _)
  have hprod : |δ α| * |1 - α * f_reg (E_k + δ α)| = |α| * |c_k| := by
    rw [← abs_mul, ← abs_mul, show δ α * (1 - α * f_reg (E_k + δ α)) = -(α * c_k) by linarith,
      abs_neg]
  simp only [Real.norm_eq_abs, id_eq]
  linarith [(mul_le_mul_of_nonneg_left hfac (abs_nonneg (δ α))).trans_eq hprod]

private lemma isBigO_kreinShiftRoot_sub_linear {f_reg δ : ℝ → ℝ} {c_k E_k : ℝ}
    (hf : ContinuousAt f_reg E_k) (hδ0 : Tendsto δ (𝓝 0) (𝓝 0))
    (heq : ∀ᶠ α in 𝓝 0, δ α + α * c_k - α * δ α * f_reg (E_k + δ α) = 0) :
    (fun α ↦ δ α - (-α * c_k)) =O[𝓝 0] (fun α ↦ α ^ 2) := by
  have hadd : Tendsto (fun α ↦ E_k + δ α) (𝓝 (0 : ℝ)) (𝓝 E_k) := by
    simpa using (tendsto_const_nhds (x := E_k)).add hδ0
  have hf_O : (fun α ↦ f_reg (E_k + δ α)) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (hf.tendsto.comp hadd).isBigO_one ℝ
  have hprod := ((isBigO_refl id (𝓝 (0 : ℝ))).mul (isBigO_kreinShiftRoot_id hf hδ0 heq)).mul hf_O
  refine hprod.congr' ?_ (Filter.Eventually.of_forall fun α ↦ by simp [sq])
  filter_upwards [heq] with α hα
  dsimp only [id_eq]
  linarith

/-- First-order derivative `δ'(0) = -c_k` of any small-coupling root branch of the regular Krein
shift equation. -/
theorem hasDerivAt_kreinShiftRoot_zero {f_reg δ : ℝ → ℝ} {c_k E_k : ℝ}
    (hf : ContinuousAt f_reg E_k) (hδ0 : Tendsto δ (𝓝 0) (𝓝 0))
    (heq : ∀ᶠ α in 𝓝 0, δ α + α * c_k - α * δ α * f_reg (E_k + δ α) = 0) :
    HasDerivAt δ (-c_k) 0 := by
  have h0 : δ 0 = 0 := by linarith [heq.self_of_nhds]
  have hsq_o : (fun α : ℝ ↦ α ^ 2) =o[𝓝 0] (fun α : ℝ ↦ α - 0) := by
    refine isLittleO_iff.mpr fun ε hε ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with α hα
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hα
    simp only [Real.norm_eq_abs, abs_pow, sub_zero]
    rw [sq]
    exact mul_le_mul_of_nonneg_right hα.le (abs_nonneg α)
  rw [hasDerivAt_iff_isLittleO]
  refine ((isBigO_kreinShiftRoot_sub_linear hf hδ0 heq).trans_isLittleO hsq_o).congr_left fun α ↦ ?_
  simp only [h0, sub_zero, smul_eq_mul]
  ring

/-- Exact second-order asymptotic expansion
`δ α = -α c_k - α² c_k f_reg(E_k) + O(α³)` on `𝓝 0` for any small-coupling root branch of the
regular Krein shift equation. -/
theorem isBigO_kreinShiftRoot_sub_quadratic {f_reg δ : ℝ → ℝ} {c_k E_k : ℝ}
    (hf : DifferentiableAt ℝ f_reg E_k) (hδ0 : Tendsto δ (𝓝 0) (𝓝 0))
    (heq : ∀ᶠ α in 𝓝 0, δ α + α * c_k - α * δ α * f_reg (E_k + δ α) = 0) :
    (fun α ↦ δ α - (-α * c_k - α ^ 2 * c_k * f_reg E_k)) =O[𝓝 0] (fun α ↦ α ^ 3) := by
  have hadd : Tendsto (fun α ↦ E_k + δ α) (𝓝 (0 : ℝ)) (𝓝 E_k) := by
    simpa using (tendsto_const_nhds (x := E_k)).add hδ0
  have hf_O : (fun α ↦ f_reg (E_k + δ α)) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (hf.continuousAt.tendsto.comp hadd).isBigO_one ℝ
  have hlin := isBigO_kreinShiftRoot_sub_linear hf.continuousAt hδ0 heq
  have ht1 : (fun α ↦ α * (δ α - (-α * c_k)) * f_reg (E_k + δ α)) =O[𝓝 0] (fun α ↦ α ^ 3) :=
    (((isBigO_refl id (𝓝 (0 : ℝ))).mul hlin).mul hf_O).congr_right
      fun α ↦ by dsimp only [id_eq]; ring
  have hf_diff : (fun α ↦ f_reg (E_k + δ α) - f_reg E_k) =O[𝓝 0] id :=
    ((hf.isBigO_sub.comp_tendsto hadd).congr_right fun _ ↦ add_sub_cancel_left _ _).trans
      (isBigO_kreinShiftRoot_id hf.continuousAt hδ0 heq)
  have ht2 : (fun α ↦ c_k * (α ^ 2 * (f_reg (E_k + δ α) - f_reg E_k))) =O[𝓝 0] (fun α ↦ α ^ 3) :=
    (((isBigO_refl (fun α : ℝ ↦ α ^ 2) (𝓝 0)).mul hf_diff).const_mul_left c_k).congr_right
      fun α ↦ by dsimp only [id_eq]; ring
  refine (ht1.sub ht2).congr' ?_ EventuallyEq.rfl
  filter_upwards [heq] with α hα
  linarith

/-- Clearing denominators in the renormalized Krein principal equation yields the polynomial shift
equation `δ + α_R c_k + α_R (c_k / (E_k + s)) δ - α_R δ f_ren(E_k + δ) = 0`. -/
theorem kreinRenormShiftEq_of_inv_eq {f_ren : ℝ → ℝ} {α_R c_k E_k s δ_val : ℝ}
    (hα : α_R ≠ 0) (hδ : δ_val ≠ 0) (hs : E_k + s ≠ 0)
    (hinv : α_R⁻¹ - (c_k * (E_k + δ_val + s) / ((-δ_val) * (E_k + s)) +
      f_ren (E_k + δ_val)) = 0) :
    δ_val + α_R * c_k + α_R * (c_k / (E_k + s)) * δ_val -
      α_R * δ_val * f_ren (E_k + δ_val) = 0 := by
  have hneg : -δ_val ≠ 0 := neg_ne_zero.mpr hδ
  field_simp [hα, hneg, hs] at hinv ⊢
  linarith

/-- Local existence, continuity, sign, and principal-function zero property of the small-coupling
renormalized Krein eigenvalue shift (`E_k + s ≠ 0`). -/
theorem exists_kreinRenormShiftRoot_of_contDiffAt {f_ren : ℝ → ℝ} {c_k E_k s : ℝ} {n : ℕ∞ω}
    (hc : 0 < c_k) (hs : E_k + s ≠ 0) (hf : ContDiffAt ℝ n f_ren E_k) (hn : 1 ≤ n) :
    ∃ η > 0, ∃ δ : ℝ → ℝ,
      δ 0 = 0 ∧
      ContinuousOn δ (Metric.ball 0 η) ∧
      (∀ α_R, |α_R| < η →
        δ α_R + α_R * c_k + α_R * (c_k / (E_k + s)) * δ α_R -
          α_R * δ α_R * f_ren (E_k + δ α_R) = 0) ∧
      (∀ α_R, |α_R| < η → (0 < α_R → δ α_R < 0) ∧ (α_R < 0 → 0 < δ α_R)) ∧
      (∀ α_R, |α_R| < η → α_R ≠ 0 →
        α_R⁻¹ - (c_k * (E_k + δ α_R + s) / ((-δ α_R) * (E_k + s)) +
          f_ren (E_k + δ α_R)) = 0) := by
  obtain ⟨η, hη, δ, hδ0, hδ_cont, hδ_root, hδ_sign, hδ_inv⟩ :=
    exists_kreinShiftRoot_of_contDiffAt hc (hf.sub contDiffAt_const) hn
  refine ⟨η, hη, δ, hδ0, hδ_cont, fun α_R hα ↦ by linarith [hδ_root α_R hα], hδ_sign,
    fun α_R hα hα_ne ↦ ?_⟩
  have hδ_ne : δ α_R ≠ 0 :=
    (lt_or_gt_of_ne hα_ne).elim (fun hn ↦ ((hδ_sign α_R hα).2 hn).ne')
      (fun hp ↦ ((hδ_sign α_R hα).1 hp).ne)
  have hfrac : c_k * (E_k + δ α_R + s) / ((-δ α_R) * (E_k + s)) =
      c_k / (-δ α_R) - c_k / (E_k + s) := by
    field_simp [neg_ne_zero.mpr hδ_ne, hs]; ring
  rw [hfrac]
  linarith [hδ_inv α_R hα hα_ne]

/-- First-order derivative `δ'(0) = -c_k` of any small-coupling root branch of the renormalized
Krein shift equation. -/
theorem hasDerivAt_kreinRenormShiftRoot_zero {f_ren δ : ℝ → ℝ} {c_k E_k s : ℝ}
    (hf : ContinuousAt f_ren E_k) (hδ0 : Tendsto δ (𝓝 0) (𝓝 0))
    (heq : ∀ᶠ α_R in 𝓝 0,
      δ α_R + α_R * c_k + α_R * (c_k / (E_k + s)) * δ α_R -
        α_R * δ α_R * f_ren (E_k + δ α_R) = 0) :
    HasDerivAt δ (-c_k) 0 :=
  hasDerivAt_kreinShiftRoot_zero (f_reg := fun E ↦ f_ren E - c_k / (E_k + s)) (c_k := c_k)
    (hf.sub continuousAt_const) hδ0 (by filter_upwards [heq] with α_R hα; linarith)

/-- Exact second-order asymptotic expansion
`δ α_R = -α_R c_k + α_R² c_k (c_k / (E_k + s) - f_ren(E_k)) + O(α_R³)` on `𝓝 0` for any
small-coupling root branch of the renormalized Krein shift equation. -/
theorem isBigO_kreinRenormShiftRoot_sub_quadratic {f_ren δ : ℝ → ℝ} {c_k E_k s : ℝ}
    (hf : DifferentiableAt ℝ f_ren E_k) (hδ0 : Tendsto δ (𝓝 0) (𝓝 0))
    (heq : ∀ᶠ α_R in 𝓝 0,
      δ α_R + α_R * c_k + α_R * (c_k / (E_k + s)) * δ α_R -
        α_R * δ α_R * f_ren (E_k + δ α_R) = 0) :
    (fun α_R ↦ δ α_R - (-α_R * c_k + α_R ^ 2 * c_k * (c_k / (E_k + s) - f_ren E_k)))
      =O[𝓝 0] (fun α_R ↦ α_R ^ 3) :=
  (isBigO_kreinShiftRoot_sub_quadratic (f_reg := fun E ↦ f_ren E - c_k / (E_k + s)) (c_k := c_k)
    (hf.sub (differentiableAt_const _)) hδ0
    (by filter_upwards [heq] with α_R hα; linarith)).congr_left fun _ ↦ by ring

end EigenvalueShift

/-! ### Normalized residue wave-function second-order expansions -/

section ResidueWaveFunction

/-- The **Krein boundary phase factor** `-conj(φa) / ‖φa‖ = e^{-iθ + iπ}` associated with an
unperturbed mode value `φa = ‖φa‖ e^{iθ} ∈ ℂ`. -/
def kreinPhaseFactor (φa : ℂ) : ℂ := -star φa / (‖φa‖ : ℂ)

/-- Definitional unfolding of `LinearPMap.kreinPhaseFactor`. -/
theorem kreinPhaseFactor_def (φa : ℂ) :
    kreinPhaseFactor φa = -star φa / (‖φa‖ : ℂ) := by rfl

@[simp] theorem norm_kreinPhaseFactor {φa : ℂ} (hφa : φa ≠ 0) :
    ‖kreinPhaseFactor φa‖ = 1 := by
  rw [kreinPhaseFactor_def, norm_div, norm_neg, norm_star, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg φa)]
  exact div_self (norm_ne_zero_iff.mpr hφa)

/-- Multiplying `φa ≠ 0` by `LinearPMap.kreinPhaseFactor φa` yields `-‖φa‖`. -/
theorem mul_kreinPhaseFactor_self {φa : ℂ} (hφa : φa ≠ 0) :
    φa * kreinPhaseFactor φa = -(‖φa‖ : ℂ) := by
  have hn : (‖φa‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hφa)
  rw [kreinPhaseFactor_def, mul_div_assoc', mul_neg, RCLike.star_def, Complex.mul_conj']
  field_simp [hn]

/-- Left-multiplied variant of `LinearPMap.mul_kreinPhaseFactor_self`. -/
theorem kreinPhaseFactor_mul_self {φa : ℂ} (hφa : φa ≠ 0) :
    kreinPhaseFactor φa * φa = -(‖φa‖ : ℂ) := by
  rw [mul_comm, mul_kreinPhaseFactor_self hφa]

/-- The **normalized Krein residue wave-function value** at shifted energy `E = E_k + δ`:
`(φx * conj(φa) / (-δ) + g_xa(E_k + δ)) / sqrt(‖φa‖² / δ² + dG_reg(E_k + δ))`. -/
def kreinResidueWaveAt (φx φa : ℂ) (g_xa : ℝ → ℂ) (dG_reg : ℝ → ℝ) (E_k δ : ℝ) : ℂ :=
  (φx * star φa / (-(δ : ℂ)) + g_xa (E_k + δ)) /
    (Real.sqrt (‖φa‖ ^ 2 / δ ^ 2 + dG_reg (E_k + δ)) : ℂ)

/-- Definitional unfolding of `LinearPMap.kreinResidueWaveAt`. -/
theorem kreinResidueWaveAt_def (φx φa : ℂ) (g_xa : ℝ → ℂ) (dG_reg : ℝ → ℝ) (E_k δ : ℝ) :
    kreinResidueWaveAt φx φa g_xa dG_reg E_k δ =
      (φx * star φa / (-(δ : ℂ)) + g_xa (E_k + δ)) /
        (Real.sqrt (‖φa‖ ^ 2 / δ ^ 2 + dG_reg (E_k + δ)) : ℂ) := by rfl

@[simp, grind =] theorem kreinResidueWaveAt_apply (φx φa : ℂ) (g_xa : ℝ → ℂ)
    (dG_reg : ℝ → ℝ) (E_k δ : ℝ) :
    kreinResidueWaveAt φx φa g_xa dG_reg E_k δ =
      (φx * star φa / (-(δ : ℂ)) + g_xa (E_k + δ)) /
        (Real.sqrt (‖φa‖ ^ 2 / δ ^ 2 + dG_reg (E_k + δ)) : ℂ) := by rfl

/-- Real sign function taking values `1` on `(0, ∞)`, `-1` on `(-∞, 0)`, and `0` at `0`. -/
def realSign (δ : ℝ) : ℝ :=
  if 0 < δ then 1 else if δ < 0 then -1 else 0

/-- Definitional unfolding of `LinearPMap.realSign`. -/
theorem realSign_def (δ : ℝ) :
    realSign δ = if 0 < δ then 1 else if δ < 0 then -1 else 0 := by rfl

@[simp] theorem realSign_zero : realSign 0 = 0 := by simp [realSign_def]

@[simp] theorem realSign_of_pos {δ : ℝ} (h : 0 < δ) : realSign δ = 1 := by simp [realSign_def, h]

@[simp] theorem realSign_of_neg {δ : ℝ} (h : δ < 0) : realSign δ = -1 := by
  rw [realSign_def, ite_eq_right_iff.mpr fun hp ↦ absurd (lt_trans h hp) (lt_irrefl _),
    ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

@[simp] theorem realSign_neg (δ : ℝ) : realSign (-δ) = -realSign δ := by
  rcases lt_trichotomy δ 0 with h | rfl | h
  · simp [realSign_of_neg h, realSign_of_pos (neg_pos.mpr h)]
  · simp
  · simp [realSign_of_pos h, realSign_of_neg (neg_lt_zero.mpr h)]

/-- Product of `LinearPMap.realSign` with `|δ|` recovers `δ`. -/
theorem realSign_mul_abs (δ : ℝ) : realSign δ * |δ| = δ := by
  rcases lt_trichotomy δ 0 with h | rfl | h
  · simp [realSign_of_neg h, abs_of_neg h]
  · simp
  · simp [realSign_of_pos h, abs_of_pos h]

/-- For `δ ≠ 0`, `(realSign δ)² = 1`. -/
theorem realSign_sq_of_ne_zero {δ : ℝ} (h : δ ≠ 0) : realSign δ ^ 2 = 1 := by
  rcases lt_or_gt_of_ne h with hneg | hpos <;> simp [*]

/-- Zeroth-order Krein bound-state wave-function term `e^{-iθ_k + iπ} φ_k(x)`. -/
def kreinWaveZero (φx φa : ℂ) : ℂ := kreinPhaseFactor φa * φx

/-- Definitional unfolding of `LinearPMap.kreinWaveZero`. -/
theorem kreinWaveZero_def (φx φa : ℂ) :
    kreinWaveZero φx φa = kreinPhaseFactor φa * φx := by rfl

@[simp, grind =] theorem kreinWaveZero_apply (φx φa : ℂ) :
    kreinWaveZero φx φa = kreinPhaseFactor φa * φx := by rfl

/-- First-order Krein bound-state wave-function correction
`α φ_k(a) e^{-iθ_k + iπ} g_{x,a}(E_k)`. -/
def kreinWaveFirst (φa g_xa_Ek : ℂ) (α : ℝ) : ℂ :=
  (α : ℂ) * φa * kreinPhaseFactor φa * g_xa_Ek

/-- Definitional unfolding of `LinearPMap.kreinWaveFirst`. -/
theorem kreinWaveFirst_def (φa g_xa_Ek : ℂ) (α : ℝ) :
    kreinWaveFirst φa g_xa_Ek α = (α : ℂ) * φa * kreinPhaseFactor φa * g_xa_Ek := by rfl

@[simp, grind =] theorem kreinWaveFirst_apply (φa g_xa_Ek : ℂ) (α : ℝ) :
    kreinWaveFirst φa g_xa_Ek α = (α : ℂ) * φa * kreinPhaseFactor φa * g_xa_Ek := by rfl

/-- Second-order Krein bound-state wave-function correction at coupling `α`. -/
def kreinWaveSecond (φx φa : ℂ) (f_Ek dG_Ek : ℝ) (g_xa_Ek dg_xa_Ek : ℂ) (α : ℝ) : ℂ :=
  -((α ^ 2 / 2 : ℝ) : ℂ) * φx * kreinPhaseFactor φa * ((‖φa‖ ^ 2 * dG_Ek : ℝ) : ℂ) +
    ((α ^ 2 : ℝ) : ℂ) * φa * kreinPhaseFactor φa *
      ((f_Ek : ℂ) * g_xa_Ek - (‖φa‖ ^ 2 : ℂ) * dg_xa_Ek)

/-- Definitional unfolding of `LinearPMap.kreinWaveSecond`. -/
theorem kreinWaveSecond_def (φx φa : ℂ) (f_Ek dG_Ek : ℝ) (g_xa_Ek dg_xa_Ek : ℂ) (α : ℝ) :
    kreinWaveSecond φx φa f_Ek dG_Ek g_xa_Ek dg_xa_Ek α =
      -((α ^ 2 / 2 : ℝ) : ℂ) * φx * kreinPhaseFactor φa * ((‖φa‖ ^ 2 * dG_Ek : ℝ) : ℂ) +
        ((α ^ 2 : ℝ) : ℂ) * φa * kreinPhaseFactor φa *
          ((f_Ek : ℂ) * g_xa_Ek - (‖φa‖ ^ 2 : ℂ) * dg_xa_Ek) := by rfl

@[simp, grind =] theorem kreinWaveSecond_apply (φx φa : ℂ) (f_Ek dG_Ek : ℝ)
    (g_xa_Ek dg_xa_Ek : ℂ) (α : ℝ) :
    kreinWaveSecond φx φa f_Ek dG_Ek g_xa_Ek dg_xa_Ek α =
      -((α ^ 2 / 2 : ℝ) : ℂ) * φx * kreinPhaseFactor φa * ((‖φa‖ ^ 2 * dG_Ek : ℝ) : ℂ) +
        ((α ^ 2 : ℝ) : ℂ) * φa * kreinPhaseFactor φa *
          ((f_Ek : ℂ) * g_xa_Ek - (‖φa‖ ^ 2 : ℂ) * dg_xa_Ek) := by rfl

private lemma isBigO_ofReal {l : Filter ℝ} {f g : ℝ → ℝ} (h : f =O[l] g) :
    (fun x ↦ (f x : ℂ)) =O[l] g := by
  simpa only [isBigO_iff, Complex.norm_real] using isBigO_iff.mp h

private lemma abs_inv_sqrt_one_add_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |(Real.sqrt (1 + u))⁻¹ - (1 - u / 2)| ≤ 2 * u ^ 2 := by
  rcases abs_le.mp hu with ⟨hu_lo, hu_hi⟩
  let s : ℝ := Real.sqrt (1 + u)
  have hsq : s ^ 2 = 1 + u := Real.sq_sqrt (by linarith)
  have hs_ge : 1 / 2 ≤ s := by nlinarith [Real.sqrt_nonneg (1 + u)]
  have hs_pos : 0 < s := by linarith
  have h2u_pos : 0 < 2 - u := by linarith
  have h2s_pos : 0 < 2 + s * (2 - u) := by positivity
  have hden_ge : 2 ≤ 2 * s * (2 + s * (2 - u)) := by nlinarith [mul_nonneg hs_pos.le h2u_pos.le]
  have hden_pos : 0 < 2 * s * (2 + s * (2 - u)) := by positivity
  have halg : s⁻¹ - (1 - u / 2) = u ^ 2 * (3 - u) / (2 * s * (2 + s * (2 - u))) := by
    field_simp [hs_pos.ne', h2s_pos.ne']; nlinarith [hsq]
  dsimp only [s] at halg hden_ge hden_pos ⊢
  have h3u : |3 - u| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    |(Real.sqrt (1 + u))⁻¹ - (1 - u / 2)|
      = |(u ^ 2 * (3 - u)) / (2 * Real.sqrt (1 + u) * (2 + Real.sqrt (1 + u) * (2 - u)))| := by
        rw [halg]
    _ = u ^ 2 * |3 - u| / (2 * Real.sqrt (1 + u) * (2 + Real.sqrt (1 + u) * (2 - u))) := by
        rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg u), abs_of_pos hden_pos]
    _ ≤ (u ^ 2 * 4) / 2 :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h3u (sq_nonneg u))
          zero_lt_two hden_ge
    _ = 2 * u ^ 2 := by ring

private lemma isBigO_sub_taylor_one_of_contDiffAt_two {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℝ → F} {E_k : ℝ} (hg : ContDiffAt ℝ 2 g E_k) :
    (fun δ : ℝ ↦ g (E_k + δ) - g E_k - δ • deriv g E_k) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 2) := by
  obtain ⟨C, hC_ev⟩ := isBigO_iff.mp hg.differentiableAt_deriv_two.isBigO_sub
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp hC_ev
  obtain ⟨r₂, hr₂_pos, hr₂⟩ :=
    Metric.eventually_nhds_iff.mp (hg.eventually_differentiableAt (by norm_num))
  refine isBigO_iff.mpr ⟨max C 0, ?_⟩
  filter_upwards [Metric.ball_mem_nhds 0 (half_pos (lt_min hr₁_pos hr₂_pos))] with δ hδ
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hδ
  let s : Set ℝ := Metric.closedBall E_k |δ|
  have hy_lt : ∀ y ∈ s, dist y E_k < min r₁ r₂ := fun y hy ↦
    (Metric.mem_closedBall.mp hy).trans_lt (hδ.trans (half_lt_self (lt_min hr₁_pos hr₂_pos)))
  have hf_w : ∀ y ∈ s, HasDerivWithinAt g (deriv g y) s y := fun y hy ↦
    (hr₂ ((hy_lt y hy).trans_le (min_le_right _ _))).hasDerivAt.hasDerivWithinAt
  have hbd : ∀ y ∈ s, ‖deriv g y - deriv g E_k‖ ≤ max C 0 * |δ| := fun y hy ↦ by
    have h1 := hr₁ ((hy_lt y hy).trans_le (min_le_left _ _))
    rw [Metric.mem_closedBall, Real.dist_eq] at hy
    rw [Real.norm_eq_abs] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_right (le_max_left C 0) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hy (le_max_right C 0)))
  have hy_mem : E_k + δ ∈ s := by simp [s, Metric.mem_closedBall]
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le' hf_w hbd
    (convex_closedBall E_k |δ|) (Metric.mem_closedBall_self (abs_nonneg δ)) hy_mem
  simpa [Real.norm_eq_abs, abs_pow, sq, mul_assoc, add_sub_cancel_left] using hm

/-- Second-order `O(δ³)` expansion of `(realSign δ) * kreinResidueWaveAt` on `𝓝[≠] 0` from a
first-order Taylor remainder bound on `g_xa` and differentiability of `dG_reg` at `E_k`. -/
theorem isBigO_kreinResidueWaveAt_sub_quadratic_of_taylor {φx φa dg : ℂ} {g_xa : ℝ → ℂ}
    {dG_reg : ℝ → ℝ} {E_k : ℝ} (hφa : φa ≠ 0)
    (hg : (fun δ : ℝ ↦ g_xa (E_k + δ) - g_xa E_k - (δ : ℂ) * dg) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 2))
    (hdG : DifferentiableAt ℝ dG_reg E_k) :
    (fun δ : ℝ ↦
      (realSign δ : ℂ) * kreinResidueWaveAt φx φa g_xa dG_reg E_k δ -
        (kreinPhaseFactor φa * φx + (δ / ‖φa‖ : ℂ) * g_xa E_k +
          ((δ ^ 2 : ℝ) : ℂ) *
            (dg / (‖φa‖ : ℂ) -
              (kreinPhaseFactor φa * φx) * ((dG_reg E_k / (2 * ‖φa‖ ^ 2) : ℝ) : ℂ))))
      =O[𝓝[≠] 0] (fun δ : ℝ ↦ δ ^ 3) := by
  have hn_pos : 0 < ‖φa‖ := norm_pos_iff.mpr hφa
  let u : ℝ → ℝ := fun δ ↦ δ ^ 2 * dG_reg (E_k + δ) / ‖φa‖ ^ 2
  let s : ℝ → ℝ := fun δ ↦ Real.sqrt (1 + u δ)
  have hadd_id : Tendsto (fun δ : ℝ ↦ E_k + δ) (𝓝 (0 : ℝ)) (𝓝 E_k) := by
    simpa using (tendsto_const_nhds (x := E_k)).add (tendsto_id (x := 𝓝 (0 : ℝ)))
  have hdG_cont : Tendsto (fun δ ↦ dG_reg (E_k + δ)) (𝓝 0) (𝓝 (dG_reg E_k)) :=
    hdG.continuousAt.tendsto.comp hadd_id
  have hu_tendsto : Tendsto u (𝓝 0) (𝓝 0) := by
    simpa [u] using (((tendsto_id (x := 𝓝 (0 : ℝ))).pow 2).mul hdG_cont).div_const (‖φa‖ ^ 2)
  have hu_small : ∀ᶠ δ in 𝓝 0, |u δ| ≤ 1 / 2 := by
    filter_upwards [hu_tendsto.eventually
      (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))] with δ hδ
    rw [Real.dist_eq, sub_zero] at hδ; exact hδ.le
  have hu_O : u =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 2) :=
    (((isBigO_refl (fun δ : ℝ ↦ δ ^ 2) (𝓝 0)).mul (hdG_cont.isBigO_one ℝ)).const_mul_left
      ((‖φa‖ ^ 2)⁻¹)).congr' (Filter.Eventually.of_forall fun δ ↦ by dsimp [u]; ring)
      (Filter.Eventually.of_forall fun δ ↦ by ring)
  have hpow4_3 : (fun δ : ℝ ↦ δ ^ 4) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 3) := by
    refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with δ hδ
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hδ
    simp only [Real.norm_eq_abs, abs_pow, one_mul]
    calc
      |δ| ^ 4 = |δ| ^ 3 * |δ| := by ring
      _ ≤ |δ| ^ 3 * 1 := mul_le_mul_of_nonneg_left hδ.le (by positivity)
      _ = |δ| ^ 3 := mul_one _
  have hs_rem : (fun δ ↦ (s δ)⁻¹ - (1 - u δ / 2)) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 3) := by
    have h1 : (fun δ ↦ (s δ)⁻¹ - (1 - u δ / 2)) =O[𝓝 0] (fun δ ↦ (u δ) ^ 2) := by
      refine isBigO_iff.mpr ⟨2, ?_⟩
      filter_upwards [hu_small] with δ hδ
      simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (u δ))] using
        abs_inv_sqrt_one_add_sub_le hδ
    exact (h1.trans ((hu_O.pow 2).congr_right fun δ ↦ by ring)).trans hpow4_3
  have hdG_diff : (fun δ ↦ dG_reg (E_k + δ) - dG_reg E_k) =O[𝓝 0] id :=
    (hdG.isBigO_sub.comp_tendsto hadd_id).congr_right fun _ ↦ add_sub_cancel_left _ _
  let Rs : ℝ → ℝ := fun δ ↦ (s δ)⁻¹ - (1 - δ ^ 2 * (dG_reg E_k / (2 * ‖φa‖ ^ 2)))
  have hRs : Rs =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 3) := by
    have hu_diff : (fun δ ↦ δ ^ 2 * (dG_reg (E_k + δ) - dG_reg E_k) / (2 * ‖φa‖ ^ 2)) =O[𝓝 0]
        (fun δ : ℝ ↦ δ ^ 3) := by
      have hp := ((isBigO_refl (fun δ : ℝ ↦ δ ^ 2) (𝓝 0)).mul hdG_diff).const_mul_left
        ((2 * ‖φa‖ ^ 2)⁻¹)
      refine hp.congr' (Filter.Eventually.of_forall fun δ ↦ by ring)
        (Filter.Eventually.of_forall fun δ ↦ by simp [id_eq]; ring)
    refine (hs_rem.sub hu_diff).congr_left fun δ ↦ ?_
    dsimp [Rs, u]; field_simp [hn_pos.ne']; ring
  have hs_tendsto : Tendsto (fun δ ↦ (s δ)⁻¹) (𝓝 0) (𝓝 1) := by
    have h1 : Tendsto s (𝓝 0) (𝓝 1) := by
      have h : Tendsto (fun δ ↦ Real.sqrt (1 + u δ)) (𝓝 0) (𝓝 (Real.sqrt (1 + 0))) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp (hu_tendsto.const_add 1)
      simpa only [add_zero, Real.sqrt_one] using h
    simpa using h1.inv₀ one_ne_zero
  have hs_O1 : (fun δ ↦ ((s δ)⁻¹ : ℂ)) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (isBigO_ofReal (hs_tendsto.isBigO_one ℝ)).congr_left fun _ ↦ Complex.ofReal_inv _
  have hs_sub1 : (fun δ ↦ (((s δ)⁻¹ - 1 : ℝ) : ℂ)) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 2) := by
    have hquad : (fun δ : ℝ ↦ -(δ ^ 2 * (dG_reg E_k / (2 * ‖φa‖ ^ 2)))) =O[𝓝 0]
        (fun δ : ℝ ↦ δ ^ 2) :=
      ((isBigO_refl (fun δ : ℝ ↦ δ ^ 2) (𝓝 0)).const_mul_left
        (-(dG_reg E_k / (2 * ‖φa‖ ^ 2)))).congr_left fun _ ↦ by ring
    have hR2 : Rs =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 2) := by
      refine isBigO_iff.mpr ?_
      obtain ⟨C, hC⟩ := isBigO_iff.mp hRs
      refine ⟨max C 0, ?_⟩
      filter_upwards [hC, Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with δ hδ h1
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at h1
      simp only [Real.norm_eq_abs, abs_pow] at hδ ⊢
      calc
        |Rs δ| ≤ max C 0 * (|δ| ^ 2 * |δ|) := by
          simpa [pow_succ] using
            hδ.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
        _ ≤ max C 0 * (|δ| ^ 2 * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1.le (by positivity))
            (le_max_right C 0)
        _ = max C 0 * |δ| ^ 2 := by ring
    exact isBigO_ofReal ((hquad.add hR2).congr_left fun δ ↦ by dsimp [Rs]; ring)
  let A₀ : ℂ := kreinPhaseFactor φa * φx
  let Rg : ℝ → ℂ := fun δ ↦ g_xa (E_k + δ) - g_xa E_k - (δ : ℂ) * dg
  have hδ_R : (fun δ : ℝ ↦ δ / ‖φa‖) =O[𝓝 0] id :=
    ((isBigO_refl id (𝓝 (0 : ℝ))).const_mul_left (‖φa‖⁻¹)).congr_left
      fun x ↦ by simp [id_eq, div_eq_mul_inv, mul_comm]
  have hδ_C : (fun δ : ℝ ↦ (δ / ‖φa‖ : ℂ)) =O[𝓝 0] id :=
    (isBigO_ofReal hδ_R).congr_left fun δ ↦ by push_cast; rfl
  have hlin_O1 : (fun δ : ℝ ↦ g_xa E_k + (δ : ℂ) * dg) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    have ht : Tendsto (fun δ : ℝ ↦ g_xa E_k + (δ : ℂ) * dg) (𝓝 0) (𝓝 (g_xa E_k)) := by
      have h0 : Tendsto (fun δ : ℝ ↦ (δ : ℂ) * dg) (𝓝 0) (𝓝 ((0 : ℂ) * dg)) :=
        (Complex.continuous_ofReal.continuousAt.tendsto).mul tendsto_const_nhds
      simpa using (tendsto_const_nhds (x := g_xa E_k)).add h0
    exact ht.isBigO_one ℝ
  have hsum_O : (fun δ : ℝ ↦
      (δ / ‖φa‖ : ℂ) * Rg δ * ((s δ)⁻¹ : ℂ) +
        A₀ * (Rs δ : ℂ) +
        (δ / ‖φa‖ : ℂ) * (g_xa E_k + (δ : ℂ) * dg) * (((s δ)⁻¹ - 1 : ℝ) : ℂ))
      =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 3) := by
    have hp1 : (fun δ : ℝ ↦ (δ / ‖φa‖ : ℂ) * Rg δ * ((s δ)⁻¹ : ℂ)) =O[𝓝 0]
        (fun δ : ℝ ↦ δ ^ 3) :=
      ((hδ_C.mul hg).mul hs_O1).congr_right fun δ ↦ by simp [id_eq]; ring
    have hp2 : (fun δ : ℝ ↦ A₀ * (Rs δ : ℂ)) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 3) :=
      (isBigO_ofReal hRs).const_mul_left A₀
    have hp3 : (fun δ : ℝ ↦ (δ / ‖φa‖ : ℂ) * (g_xa E_k + (δ : ℂ) * dg) *
        (((s δ)⁻¹ - 1 : ℝ) : ℂ)) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 3) :=
      ((hδ_C.mul hlin_O1).mul hs_sub1).congr_right fun δ ↦ by simp [id_eq]; ring
    exact (hp1.add hp2).add hp3
  refine (hsum_O.mono nhdsWithin_le_nhds).congr' ?_ EventuallyEq.rfl
  filter_upwards [nhdsWithin_le_nhds hu_small, self_mem_nhdsWithin] with δ hu_le hδ_ne
  replace hδ_ne : δ ≠ 0 := hδ_ne
  have hs_pos : 0 < s δ := Real.sqrt_pos.mpr (by linarith [(abs_le.mp hu_le).1])
  have hsqrt_eq : Real.sqrt (‖φa‖ ^ 2 / δ ^ 2 + dG_reg (E_k + δ)) = (‖φa‖ / |δ|) * s δ := by
    have hfac : ‖φa‖ ^ 2 / δ ^ 2 + dG_reg (E_k + δ) = (‖φa‖ ^ 2 / δ ^ 2) * (1 + u δ) := by
      dsimp [u]; field_simp [hδ_ne, hn_pos.ne']
    rw [hfac, Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
      Real.sqrt_sq hn_pos.le, Real.sqrt_sq_eq_abs]
  have hnc : (‖φa‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
  have hwave_eq : (realSign δ : ℂ) * kreinResidueWaveAt φx φa g_xa dG_reg E_k δ =
      (A₀ + (δ / ‖φa‖ : ℂ) * g_xa (E_k + δ)) * ((s δ)⁻¹ : ℂ) := by
    rw [kreinResidueWaveAt_apply, hsqrt_eq]
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ_ne
    have habsc : ((|δ| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hδ_ne)
    have hsc : (s δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    have hsign_abs : (realSign δ : ℂ) * ((|δ| : ℝ) : ℂ) = (δ : ℂ) := by
      exact_mod_cast realSign_mul_abs δ
    dsimp [A₀]
    rw [kreinPhaseFactor_def]
    push_cast
    simp only [Complex.star_def]
    field_simp [hδc, hnc, habsc, hsc]
    linear_combination (-(φx * (starRingEnd ℂ) φa) + (δ : ℂ) * g_xa (E_k + δ)) * hsign_abs
  rw [hwave_eq]
  have hg_eq : g_xa (E_k + δ) = g_xa E_k + (δ : ℂ) * dg + Rg δ := by dsimp [Rg]; ring
  have hs_eq : ((s δ)⁻¹ : ℂ) =
      1 - ((δ ^ 2 : ℝ) : ℂ) * ((dG_reg E_k / (2 * ‖φa‖ ^ 2) : ℝ) : ℂ) + (Rs δ : ℂ) := by
    dsimp [Rs]; push_cast; ring
  have hs1_eq : (((s δ)⁻¹ - 1 : ℝ) : ℂ) = ((s δ)⁻¹ : ℂ) - 1 := by push_cast; ring
  rw [hg_eq, hs1_eq]
  symm
  calc
    (A₀ + (δ / ‖φa‖ : ℂ) * (g_xa E_k + (δ : ℂ) * dg + Rg δ)) * ((s δ)⁻¹ : ℂ) -
        (A₀ + (δ / ‖φa‖ : ℂ) * g_xa E_k +
          ((δ ^ 2 : ℝ) : ℂ) * (dg / (‖φa‖ : ℂ) -
            A₀ * ((dG_reg E_k / (2 * ‖φa‖ ^ 2) : ℝ) : ℂ)))
      = (δ / ‖φa‖ : ℂ) * Rg δ * ((s δ)⁻¹ : ℂ) +
          A₀ * (((s δ)⁻¹ : ℂ) -
            (1 - ((δ ^ 2 : ℝ) : ℂ) * ((dG_reg E_k / (2 * ‖φa‖ ^ 2) : ℝ) : ℂ))) +
          (δ / ‖φa‖ : ℂ) * (g_xa E_k + (δ : ℂ) * dg) * (((s δ)⁻¹ : ℂ) - 1) := by
        push_cast; field_simp [hnc]; ring
    _ = (δ / ‖φa‖ : ℂ) * Rg δ * ((s δ)⁻¹ : ℂ) + A₀ * (Rs δ : ℂ) +
          (δ / ‖φa‖ : ℂ) * (g_xa E_k + (δ : ℂ) * dg) * (((s δ)⁻¹ : ℂ) - 1) := by
        rw [hs_eq]; ring

/-- Second-order `O(δ³)` expansion of `(realSign δ) * kreinResidueWaveAt` on `𝓝[≠] 0` when
`g_xa` is `C²` at `E_k` and `dG_reg` is differentiable at `E_k`. -/
theorem isBigO_kreinResidueWaveAt_sub_quadratic {φx φa : ℂ} {g_xa : ℝ → ℂ}
    {dG_reg : ℝ → ℝ} {E_k : ℝ} (hφa : φa ≠ 0) (hg : ContDiffAt ℝ 2 g_xa E_k)
    (hdG : DifferentiableAt ℝ dG_reg E_k) :
    (fun δ : ℝ ↦
      (realSign δ : ℂ) * kreinResidueWaveAt φx φa g_xa dG_reg E_k δ -
        (kreinPhaseFactor φa * φx + (δ / ‖φa‖ : ℂ) * g_xa E_k +
          ((δ ^ 2 : ℝ) : ℂ) *
            (deriv g_xa E_k / (‖φa‖ : ℂ) -
              (kreinPhaseFactor φa * φx) * ((dG_reg E_k / (2 * ‖φa‖ ^ 2) : ℝ) : ℂ))))
      =O[𝓝[≠] 0] (fun δ : ℝ ↦ δ ^ 3) :=
  isBigO_kreinResidueWaveAt_sub_quadratic_of_taylor hφa
    (by simpa [Complex.real_smul] using isBigO_sub_taylor_one_of_contDiffAt_two hg) hdG

/-- Composed second-order `O(α³)` expansion of the normalized Krein residue wave function along a
small-coupling shift branch on `𝓝[≠] 0` (from a Taylor remainder bound on `g_xa`). -/
theorem isBigO_kreinResidueWaveAt_comp_shift_sub_quadratic_of_taylor {φx φa dg : ℂ}
    {f_reg dG_reg δ : ℝ → ℝ} {g_xa : ℝ → ℂ} {E_k : ℝ} (hφa : φa ≠ 0)
    (hf : DifferentiableAt ℝ f_reg E_k)
    (hg : (fun d : ℝ ↦ g_xa (E_k + d) - g_xa E_k - (d : ℂ) * dg) =O[𝓝 0] (fun d : ℝ ↦ d ^ 2))
    (hdG : DifferentiableAt ℝ dG_reg E_k) (hδ0 : Tendsto δ (𝓝 0) (𝓝 0))
    (heq : ∀ᶠ α in 𝓝 0, δ α + α * ‖φa‖ ^ 2 - α * δ α * f_reg (E_k + δ α) = 0) :
    (fun α : ℝ ↦
      (realSign (-α) : ℂ) * kreinResidueWaveAt φx φa g_xa dG_reg E_k (δ α) -
        (kreinWaveZero φx φa + kreinWaveFirst φa (g_xa E_k) α +
          kreinWaveSecond φx φa (f_reg E_k) (dG_reg E_k) (g_xa E_k) dg α))
      =O[𝓝[≠] 0] (fun α : ℝ ↦ α ^ 3) := by
  have hn_pos : 0 < ‖φa‖ := norm_pos_iff.mpr hφa
  have hc_pos : 0 < ‖φa‖ ^ 2 := sq_pos_of_pos hn_pos
  have hadd : Tendsto (fun α ↦ E_k + δ α) (𝓝 (0 : ℝ)) (𝓝 E_k) := by
    simpa using (tendsto_const_nhds (x := E_k)).add hδ0
  have hmul : Tendsto (fun α ↦ α * f_reg (E_k + δ α)) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul (hf.continuousAt.tendsto.comp hadd)
  have hfac_pos : ∀ᶠ α in 𝓝 0, 0 < 1 - α * f_reg (E_k + δ α) := by
    filter_upwards [hmul.eventually
      (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))] with α hα
    rw [Real.dist_eq, sub_zero] at hα; linarith [(abs_lt.mp hα).2]
  have hsign_ne : ∀ᶠ α in 𝓝[≠] 0, δ α ≠ 0 ∧ realSign (δ α) = realSign (-α) := by
    filter_upwards [nhdsWithin_le_nhds heq, nhdsWithin_le_nhds hfac_pos, self_mem_nhdsWithin]
      with α hα_eq hfac hα_ne
    have hprod : δ α * (1 - α * f_reg (E_k + δ α)) = -α * ‖φa‖ ^ 2 := by linarith
    rcases lt_or_gt_of_ne (hα_ne : α ≠ 0) with hneg | hpos
    · have hδ_pos : 0 < δ α := by
        by_contra hnot; push Not at hnot
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hnot hfac.le]
      exact ⟨hδ_pos.ne', by simp [realSign_of_pos hδ_pos, realSign_of_pos (neg_pos.mpr hneg)]⟩
    · have hδ_neg : δ α < 0 := by
        by_contra hnot; push Not at hnot
        nlinarith [mul_nonneg hnot hfac.le]
      exact ⟨hδ_neg.ne, by simp [realSign_of_neg hδ_neg, realSign_of_neg (neg_lt_zero.mpr hpos)]⟩
  have hδ_tendsto_ne : Tendsto δ (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hδ0.mono_left nhdsWithin_le_nhds, hsign_ne.mono fun _ h ↦ h.1⟩
  let Q : ℂ := dg / (‖φa‖ : ℂ) -
    (kreinPhaseFactor φa * φx) * ((dG_reg E_k / (2 * ‖φa‖ ^ 2) : ℝ) : ℂ)
  let P : ℝ → ℂ := fun d ↦
    kreinPhaseFactor φa * φx + (d / ‖φa‖ : ℂ) * g_xa E_k + ((d ^ 2 : ℝ) : ℂ) * Q
  have hδ_id : δ =O[𝓝 0] id := isBigO_kreinShiftRoot_id hf.continuousAt hδ0 heq
  have hpart1 : (fun α ↦ (realSign (-α) : ℂ) *
      kreinResidueWaveAt φx φa g_xa dG_reg E_k (δ α) - P (δ α)) =O[𝓝[≠] 0] (fun α ↦ α ^ 3) := by
    have hc_raw :=
      (isBigO_kreinResidueWaveAt_sub_quadratic_of_taylor (φx := φx) hφa hg hdG).comp_tendsto
        hδ_tendsto_ne
    refine (hc_raw.trans ((hδ_id.pow 3).mono nhdsWithin_le_nhds)).congr' ?_ EventuallyEq.rfl
    filter_upwards [hsign_ne] with α hα; dsimp only [Function.comp_apply]; rw [hα.2]
  have hR₂ := isBigO_kreinShiftRoot_sub_quadratic hf hδ0 heq
  have hR₁ := isBigO_kreinShiftRoot_sub_linear hf.continuousAt hδ0 heq
  have hsq_diff : (fun α ↦ (δ α) ^ 2 - α ^ 2 * ‖φa‖ ^ 4) =O[𝓝 0] (fun α ↦ α ^ 3) := by
    have hsum : (fun α ↦ δ α - α * ‖φa‖ ^ 2) =O[𝓝 0] id :=
      hδ_id.sub (((isBigO_refl id (𝓝 (0 : ℝ))).const_mul_left (‖φa‖ ^ 2)).congr_left
        fun _ ↦ by simp [id_eq]; ring)
    exact (hR₁.mul hsum).congr' (Filter.Eventually.of_forall fun α ↦ by ring)
      (Filter.Eventually.of_forall fun α ↦ by simp [id_eq]; ring)
  have hpart2 : (fun α ↦ P (δ α) - (kreinWaveZero φx φa + kreinWaveFirst φa (g_xa E_k) α +
      kreinWaveSecond φx φa (f_reg E_k) (dG_reg E_k) (g_xa E_k) dg α)) =O[𝓝 0]
      (fun α ↦ α ^ 3) := by
    have ht1 : (fun α ↦ (g_xa E_k / (‖φa‖ : ℂ)) *
        ((δ α - (-α * ‖φa‖ ^ 2 - α ^ 2 * ‖φa‖ ^ 2 * f_reg E_k) : ℝ) : ℂ)) =O[𝓝 0]
        (fun α ↦ α ^ 3) :=
      (isBigO_ofReal hR₂).const_mul_left (g_xa E_k / (‖φa‖ : ℂ))
    have ht2 : (fun α ↦ Q * (((δ α) ^ 2 - α ^ 2 * ‖φa‖ ^ 4 : ℝ) : ℂ)) =O[𝓝 0]
        (fun α ↦ α ^ 3) :=
      (isBigO_ofReal hsq_diff).const_mul_left Q
    have hph : φa * kreinPhaseFactor φa = -(‖φa‖ : ℂ) := mul_kreinPhaseFactor_self hφa
    have hnc : (‖φa‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
    refine (ht1.add ht2).congr_left fun α ↦ ?_
    dsimp [P, Q]
    rw [kreinWaveZero_apply, kreinWaveFirst_apply, kreinWaveSecond_apply]
    have h1 : (α : ℂ) * φa * kreinPhaseFactor φa = -(α : ℂ) * (‖φa‖ : ℂ) := by
      rw [mul_assoc, hph]; ring
    have h2 : ((α ^ 2 : ℝ) : ℂ) * φa * kreinPhaseFactor φa = -((α ^ 2 : ℝ) : ℂ) * (‖φa‖ : ℂ) := by
      rw [mul_assoc, hph]; ring
    rw [h1, h2]; push_cast; field_simp [hnc]; ring
  exact (hpart1.add (hpart2.mono nhdsWithin_le_nhds)).congr_left fun _ ↦ by ring

/-- Composed second-order `O(α³)` expansion of the normalized Krein residue wave function along a
small-coupling regular shift branch on `𝓝[≠] 0`. -/
theorem isBigO_kreinResidueWaveAt_comp_shift_sub_quadratic {φx φa : ℂ}
    {f_reg dG_reg δ : ℝ → ℝ} {g_xa : ℝ → ℂ} {E_k : ℝ} (hφa : φa ≠ 0)
    (hf : DifferentiableAt ℝ f_reg E_k) (hg : ContDiffAt ℝ 2 g_xa E_k)
    (hdG : DifferentiableAt ℝ dG_reg E_k) (hδ0 : Tendsto δ (𝓝 0) (𝓝 0))
    (heq : ∀ᶠ α in 𝓝 0, δ α + α * ‖φa‖ ^ 2 - α * δ α * f_reg (E_k + δ α) = 0) :
    (fun α : ℝ ↦
      (realSign (-α) : ℂ) * kreinResidueWaveAt φx φa g_xa dG_reg E_k (δ α) -
        (kreinWaveZero φx φa + kreinWaveFirst φa (g_xa E_k) α +
          kreinWaveSecond φx φa (f_reg E_k) (dG_reg E_k) (g_xa E_k) (deriv g_xa E_k) α))
      =O[𝓝[≠] 0] (fun α : ℝ ↦ α ^ 3) :=
  isBigO_kreinResidueWaveAt_comp_shift_sub_quadratic_of_taylor hφa hf
    (by simpa [Complex.real_smul] using isBigO_sub_taylor_one_of_contDiffAt_two hg) hdG hδ0 heq

/-- Composed second-order `O(α_R³)` expansion of the normalized Krein residue wave function along
a small-coupling renormalized shift branch on `𝓝[≠] 0` (from a Taylor remainder bound on
`g_xa`). -/
theorem isBigO_kreinResidueWaveAt_comp_renormShift_sub_quadratic_of_taylor {φx φa dg : ℂ}
    {f_ren dG_reg δ : ℝ → ℝ} {g_xa : ℝ → ℂ} {E_k s : ℝ} (hφa : φa ≠ 0)
    (hf : DifferentiableAt ℝ f_ren E_k)
    (hg : (fun d : ℝ ↦ g_xa (E_k + d) - g_xa E_k - (d : ℂ) * dg) =O[𝓝 0] (fun d : ℝ ↦ d ^ 2))
    (hdG : DifferentiableAt ℝ dG_reg E_k) (hδ0 : Tendsto δ (𝓝 0) (𝓝 0))
    (heq : ∀ᶠ α_R in 𝓝 0,
      δ α_R + α_R * ‖φa‖ ^ 2 + α_R * (‖φa‖ ^ 2 / (E_k + s)) * δ α_R -
        α_R * δ α_R * f_ren (E_k + δ α_R) = 0) :
    (fun α_R : ℝ ↦
      (realSign (-α_R) : ℂ) * kreinResidueWaveAt φx φa g_xa dG_reg E_k (δ α_R) -
        (kreinWaveZero φx φa + kreinWaveFirst φa (g_xa E_k) α_R +
          kreinWaveSecond φx φa (f_ren E_k - ‖φa‖ ^ 2 / (E_k + s)) (dG_reg E_k)
            (g_xa E_k) dg α_R))
      =O[𝓝[≠] 0] (fun α_R : ℝ ↦ α_R ^ 3) :=
  isBigO_kreinResidueWaveAt_comp_shift_sub_quadratic_of_taylor
    (f_reg := fun E ↦ f_ren E - ‖φa‖ ^ 2 / (E_k + s))
    hφa (hf.sub (differentiableAt_const _)) hg hdG hδ0
    (by filter_upwards [heq] with α_R hα; linarith)

/-- Composed second-order `O(α_R³)` expansion of the normalized Krein residue wave function along
a small-coupling renormalized shift branch on `𝓝[≠] 0`. -/
theorem isBigO_kreinResidueWaveAt_comp_renormShift_sub_quadratic {φx φa : ℂ}
    {f_ren dG_reg δ : ℝ → ℝ} {g_xa : ℝ → ℂ} {E_k s : ℝ} (hφa : φa ≠ 0)
    (hf : DifferentiableAt ℝ f_ren E_k) (hg : ContDiffAt ℝ 2 g_xa E_k)
    (hdG : DifferentiableAt ℝ dG_reg E_k) (hδ0 : Tendsto δ (𝓝 0) (𝓝 0))
    (heq : ∀ᶠ α_R in 𝓝 0,
      δ α_R + α_R * ‖φa‖ ^ 2 + α_R * (‖φa‖ ^ 2 / (E_k + s)) * δ α_R -
        α_R * δ α_R * f_ren (E_k + δ α_R) = 0) :
    (fun α_R : ℝ ↦
      (realSign (-α_R) : ℂ) * kreinResidueWaveAt φx φa g_xa dG_reg E_k (δ α_R) -
        (kreinWaveZero φx φa + kreinWaveFirst φa (g_xa E_k) α_R +
          kreinWaveSecond φx φa (f_ren E_k - ‖φa‖ ^ 2 / (E_k + s)) (dG_reg E_k)
            (g_xa E_k) (deriv g_xa E_k) α_R))
      =O[𝓝[≠] 0] (fun α_R : ℝ ↦ α_R ^ 3) :=
  isBigO_kreinResidueWaveAt_comp_renormShift_sub_quadratic_of_taylor hφa hf
    (by simpa [Complex.real_smul] using isBigO_sub_taylor_one_of_contDiffAt_two hg) hdG hδ0 heq

/-- Modewise algebraic identity rewriting each spectral term in the renormalized second-order
wave-function bracket into combined fraction form. -/
theorem kreinRenormModeCoeff_eq {K : Type*} [Field K] {f_ren_Ek c_k E_k s lam : K}
    (hlam : lam ≠ E_k) (hs : E_k + s ≠ 0) :
    (1 / (lam - E_k)) * (f_ren_Ek - c_k / (E_k + s) - c_k / (lam - E_k)) =
      (1 / (lam - E_k)) * (f_ren_Ek - c_k * (lam + s) / ((lam - E_k) * (E_k + s))) := by
  field_simp [sub_ne_zero.mpr hlam, hs]; ring

end ResidueWaveFunction

/-! ### Sokhotski–Plemelj jump factorization (`1`-center and `N`-center) -/

section SokhotskiPlemelj

variable {X : Type*}

/-- Jump of the reciprocal single-center Krein principal function across the continuous
spectrum. -/
theorem kreinPrincipal_inv_sub_conj {G_plus G_minus : X → X → ℂ} {χ : X → ℂ}
    {α : ℝ} {a : X} (hconj : ∀ u v, G_minus u v = star (G_plus v u))
    (hjump : ∀ u v, G_plus u v - G_minus u v = (2 * Real.pi * Complex.I) * χ u * star (χ v))
    (hΦ : (α : ℂ)⁻¹ - G_plus a a ≠ 0) :
    ((α : ℂ)⁻¹ - G_plus a a)⁻¹ - ((α : ℂ)⁻¹ - G_minus a a)⁻¹ =
      (2 * Real.pi * Complex.I) * χ a * star (χ a) /
        (((α : ℂ)⁻¹ - G_plus a a) * ((α : ℂ)⁻¹ - G_minus a a)) := by
  have hΦ_minus_eq : (α : ℂ)⁻¹ - G_minus a a = star ((α : ℂ)⁻¹ - G_plus a a) := by
    rw [hconj a a, star_sub, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hΦ_minus : (α : ℂ)⁻¹ - G_minus a a ≠ 0 := hΦ_minus_eq ▸ star_ne_zero.mpr hΦ
  have hdiff : ((α : ℂ)⁻¹ - G_minus a a) - ((α : ℂ)⁻¹ - G_plus a a) =
      (2 * Real.pi * Complex.I) * χ a * star (χ a) := by
    linear_combination hjump a a
  rw [inv_sub_inv' hΦ hΦ_minus, hdiff, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Single-center Sokhotski–Plemelj jump factorization of the perturbed Krein Green kernel into
`2πi η(x) conj(η(y))` with Lippmann–Schwinger mode `η(u) = χ(u) + G_+(u, a) χ(a) / Φ_+`. -/
theorem kreinJump_oneCenter {G_plus G_minus : X → X → ℂ} {χ : X → ℂ}
    {α : ℝ} {a : X} (hconj : ∀ u v, G_minus u v = star (G_plus v u))
    (hjump : ∀ u v, G_plus u v - G_minus u v = (2 * Real.pi * Complex.I) * χ u * star (χ v))
    (hΦ : (α : ℂ)⁻¹ - G_plus a a ≠ 0) (x y : X) :
    (G_plus x y + G_plus x a * G_plus a y / ((α : ℂ)⁻¹ - G_plus a a)) -
      (G_minus x y + G_minus x a * G_minus a y / ((α : ℂ)⁻¹ - G_minus a a)) =
      (2 * Real.pi * Complex.I) *
        (χ x + G_plus x a * χ a / ((α : ℂ)⁻¹ - G_plus a a)) *
        star (χ y + G_plus y a * χ a / ((α : ℂ)⁻¹ - G_plus a a)) := by
  let Φp : ℂ := (α : ℂ)⁻¹ - G_plus a a
  let Φm : ℂ := (α : ℂ)⁻¹ - G_minus a a
  let C : ℂ := 2 * Real.pi * Complex.I
  have hΦp : Φp ≠ 0 := hΦ
  have hΦm_eq : Φm = star Φp := by
    change (α : ℂ)⁻¹ - G_minus a a = star ((α : ℂ)⁻¹ - G_plus a a)
    rw [hconj a a, star_sub, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hΦm : Φm ≠ 0 := hΦm_eq ▸ star_ne_zero.mpr hΦp
  have hstar_rhs : star (χ y + G_plus y a * χ a / Φp) =
      star (χ y) + G_minus a y * star (χ a) / Φm := by
    rw [star_add, star_div₀, star_mul', ← hconj a y, ← hΦm_eq]
  change (G_plus x y + G_plus x a * G_plus a y / Φp) -
      (G_minus x y + G_minus x a * G_minus a y / Φm) =
    C * (χ x + G_plus x a * χ a / Φp) * star (χ y + G_plus y a * χ a / Φp)
  rw [hstar_rhs]
  have hj_aa : C * χ a * star (χ a) = Φm - Φp := by
    change (2 * Real.pi * Complex.I) * χ a * star (χ a) =
      ((α : ℂ)⁻¹ - G_minus a a) - ((α : ℂ)⁻¹ - G_plus a a)
    linear_combination -(hjump a a)
  calc
    (G_plus x y + G_plus x a * G_plus a y / Φp) -
        (G_minus x y + G_minus x a * G_minus a y / Φm)
      = (G_plus x y - G_minus x y) +
          G_plus x a * (G_plus a y - G_minus a y) / Φp +
          (G_plus x a - G_minus x a) * G_minus a y / Φm +
          G_plus x a * (Φm - Φp) * G_minus a y / (Φp * Φm) := by
        field_simp [hΦp, hΦm]; ring
    _ = (C * χ x * star (χ y)) +
          G_plus x a * (C * χ a * star (χ y)) / Φp +
          (C * χ x * star (χ a)) * G_minus a y / Φm +
          G_plus x a * (C * χ a * star (χ a)) * G_minus a y / (Φp * Φm) := by
        rw [(hjump x y).symm, (hjump a y).symm, (hjump x a).symm, hj_aa]
    _ = C * (χ x + G_plus x a * χ a / Φp) * (star (χ y) + G_minus a y * star (χ a) / Φm) := by
        field_simp [hΦp, hΦm]; ring

/-- Perturbed multi-center generalized eigenmode
`η(u) = χ(u) + ∑ i, ∑ j, G_+(u, a_i) (Φ_+)⁻¹_{ij} χ(a_j)`. -/
def kreinMultiCenterEigenmode {N : ℕ} (G_plus : X → X → ℂ) (χ : X → ℂ)
    (a : Fin N → X) (Φ_plus : Matrix (Fin N) (Fin N) ℂ) (u : X) : ℂ :=
  χ u + ∑ i : Fin N, ∑ j : Fin N, G_plus u (a i) * Φ_plus⁻¹ i j * χ (a j)

/-- Definitional unfolding of `LinearPMap.kreinMultiCenterEigenmode`. -/
theorem kreinMultiCenterEigenmode_def {N : ℕ} (G_plus : X → X → ℂ) (χ : X → ℂ)
    (a : Fin N → X) (Φ_plus : Matrix (Fin N) (Fin N) ℂ) (u : X) :
    kreinMultiCenterEigenmode G_plus χ a Φ_plus u =
      χ u + ∑ i : Fin N, ∑ j : Fin N, G_plus u (a i) * Φ_plus⁻¹ i j * χ (a j) := by rfl

@[simp, grind =] theorem kreinMultiCenterEigenmode_apply {N : ℕ} (G_plus : X → X → ℂ)
    (χ : X → ℂ) (a : Fin N → X) (Φ_plus : Matrix (Fin N) (Fin N) ℂ) (u : X) :
    kreinMultiCenterEigenmode G_plus χ a Φ_plus u =
      χ u + ∑ i : Fin N, ∑ j : Fin N, G_plus u (a i) * Φ_plus⁻¹ i j * χ (a j) := by rfl

/-- Invertibility of `Φ_minus.det` when `Φ_minus = Φ_plus.conjTranspose` and `Φ_plus.det` is a
unit. -/
theorem isUnit_det_of_eq_conjTranspose {N : ℕ} {Φ_plus Φ_minus : Matrix (Fin N) (Fin N) ℂ}
    (hΦ_conj : Φ_minus = Φ_plus.conjTranspose) (hdet : IsUnit Φ_plus.det) :
    IsUnit Φ_minus.det := by
  rw [hΦ_conj, Matrix.det_conjTranspose]; exact hdet.star

/-- Multi-center Sokhotski–Plemelj jump factorization for any Hermitian-conjugate pair of
matrices `Φ_plus, Φ_minus` whose jump equals `G_+(a_i, a_j) - G_-(a_i, a_j)` (covering both
regular and renormalized `N`-center Krein matrices). -/
theorem kreinJump_multiCenter {N : ℕ} {G_plus G_minus : X → X → ℂ} {χ : X → ℂ}
    {a : Fin N → X} {Φ_plus Φ_minus : Matrix (Fin N) (Fin N) ℂ}
    (hconj : ∀ u v, G_minus u v = star (G_plus v u))
    (hjump : ∀ u v, G_plus u v - G_minus u v = (2 * Real.pi * Complex.I) * χ u * star (χ v))
    (hΦ_conj : Φ_minus = Φ_plus.conjTranspose)
    (hΦ_jump : ∀ i j, Φ_minus i j - Φ_plus i j = G_plus (a i) (a j) - G_minus (a i) (a j))
    (hdet : IsUnit Φ_plus.det) (x y : X) :
    (G_plus x y + ∑ i : Fin N, ∑ j : Fin N, G_plus x (a i) * Φ_plus⁻¹ i j * G_plus (a j) y) -
      (G_minus x y +
        ∑ i : Fin N, ∑ j : Fin N, G_minus x (a i) * Φ_minus⁻¹ i j * G_minus (a j) y) =
      (2 * Real.pi * Complex.I) * kreinMultiCenterEigenmode G_plus χ a Φ_plus x *
        star (kreinMultiCenterEigenmode G_plus χ a Φ_plus y) := by
  let C : ℂ := 2 * Real.pi * Complex.I
  have hdet_minus : IsUnit Φ_minus.det := isUnit_det_of_eq_conjTranspose hΦ_conj hdet
  have hinv_conj : ∀ k l : Fin N, star (Φ_plus⁻¹ k l) = Φ_minus⁻¹ l k := fun k l ↦ by
    rw [hΦ_conj, ← Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_apply]
  have hinv_diff : Φ_plus⁻¹ * (Φ_minus - Φ_plus) * Φ_minus⁻¹ = Φ_plus⁻¹ - Φ_minus⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hdet_minus, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one,
      Matrix.one_mul]
  have hinv_entry : ∀ i l : Fin N,
      ∑ j : Fin N, ∑ k : Fin N,
        Φ_plus⁻¹ i j * (Φ_minus j k - Φ_plus j k) * Φ_minus⁻¹ k l =
        Φ_plus⁻¹ i l - Φ_minus⁻¹ i l := fun i l ↦ by
    have h := congr_fun (congr_fun hinv_diff i) l
    simp only [Matrix.mul_apply, Matrix.sub_apply, Finset.sum_mul] at h
    rwa [Finset.sum_comm]
  have hstar_mode : star (kreinMultiCenterEigenmode G_plus χ a Φ_plus y) =
      star (χ y) + ∑ k : Fin N, ∑ l : Fin N,
        star (χ (a k)) * Φ_minus⁻¹ k l * G_minus (a l) y := by
    rw [kreinMultiCenterEigenmode_apply, star_add, star_sum, ← Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [star_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [star_mul', star_mul', ← hconj (a l) y, hinv_conj l k]; ring
  change (G_plus x y + ∑ i : Fin N, ∑ j : Fin N, G_plus x (a i) * Φ_plus⁻¹ i j * G_plus (a j) y) -
      (G_minus x y +
        ∑ i : Fin N, ∑ j : Fin N, G_minus x (a i) * Φ_minus⁻¹ i j * G_minus (a j) y) =
    C * kreinMultiCenterEigenmode G_plus χ a Φ_plus x *
      star (kreinMultiCenterEigenmode G_plus χ a Φ_plus y)
  rw [hstar_mode, kreinMultiCenterEigenmode_apply]
  have hquad :
      (∑ i : Fin N, ∑ j : Fin N, G_plus x (a i) * Φ_plus⁻¹ i j * χ (a j)) *
        (∑ k : Fin N, ∑ l : Fin N, star (χ (a k)) * Φ_minus⁻¹ k l * G_minus (a l) y) * C =
      ∑ i : Fin N, ∑ l : Fin N,
        G_plus x (a i) * (Φ_plus⁻¹ i l - Φ_minus⁻¹ i l) * G_minus (a l) y := by
    calc
      (∑ i : Fin N, ∑ j : Fin N, G_plus x (a i) * Φ_plus⁻¹ i j * χ (a j)) *
          (∑ k : Fin N, ∑ l : Fin N, star (χ (a k)) * Φ_minus⁻¹ k l * G_minus (a l) y) * C
        = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
            G_plus x (a i) * (Φ_plus⁻¹ i j * (Φ_minus j k - Φ_plus j k) * Φ_minus⁻¹ k l) *
              G_minus (a l) y := by
          have hexp1 :
              (∑ i : Fin N, ∑ j : Fin N, G_plus x (a i) * Φ_plus⁻¹ i j * χ (a j)) *
                (∑ k : Fin N, ∑ l : Fin N, star (χ (a k)) * Φ_minus⁻¹ k l * G_minus (a l) y) =
              ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
                (G_plus x (a i) * Φ_plus⁻¹ i j * χ (a j)) *
                  (star (χ (a k)) * Φ_minus⁻¹ k l * G_minus (a l) y) := by
            simp_rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            simp_rw [Finset.mul_sum]
          rw [hexp1]
          simp_rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          have hj : C * χ (a j) * star (χ (a k)) = Φ_minus j k - Φ_plus j k :=
            (hjump (a j) (a k)).symm.trans (hΦ_jump j k).symm
          linear_combination G_plus x (a i) * Φ_plus⁻¹ i j * Φ_minus⁻¹ k l * G_minus (a l) y * hj
      _ = ∑ i : Fin N, ∑ l : Fin N, ∑ j : Fin N, ∑ k : Fin N,
            G_plus x (a i) * (Φ_plus⁻¹ i j * (Φ_minus j k - Φ_plus j k) * Φ_minus⁻¹ k l) *
              G_minus (a l) y := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
          exact Finset.sum_comm
      _ = ∑ i : Fin N, ∑ l : Fin N,
            G_plus x (a i) * (Φ_plus⁻¹ i l - Φ_minus⁻¹ i l) * G_minus (a l) y := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [← hinv_entry i l, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
  have h10 : C * (∑ i : Fin N, ∑ j : Fin N, G_plus x (a i) * Φ_plus⁻¹ i j * χ (a j)) *
      star (χ y) =
      ∑ i : Fin N, ∑ j : Fin N,
        G_plus x (a i) * Φ_plus⁻¹ i j * (G_plus (a j) y - G_minus (a j) y) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : C * χ (a j) * star (χ y) = G_plus (a j) y - G_minus (a j) y := (hjump (a j) y).symm
    linear_combination G_plus x (a i) * Φ_plus⁻¹ i j * hj
  have h01 : C * χ x *
      (∑ i : Fin N, ∑ j : Fin N, star (χ (a i)) * Φ_minus⁻¹ i j * G_minus (a j) y) =
      ∑ i : Fin N, ∑ j : Fin N,
        (G_plus x (a i) - G_minus x (a i)) * Φ_minus⁻¹ i j * G_minus (a j) y := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : C * χ x * star (χ (a i)) = G_plus x (a i) - G_minus x (a i) := (hjump x (a i)).symm
    linear_combination Φ_minus⁻¹ i j * G_minus (a j) y * hj
  have hexpand : C *
      (χ x + ∑ i : Fin N, ∑ j : Fin N, G_plus x (a i) * Φ_plus⁻¹ i j * χ (a j)) *
      (star (χ y) + ∑ i : Fin N, ∑ j : Fin N,
        star (χ (a i)) * Φ_minus⁻¹ i j * G_minus (a j) y) =
      C * χ x * star (χ y) +
        C * (∑ i : Fin N, ∑ j : Fin N, G_plus x (a i) * Φ_plus⁻¹ i j * χ (a j)) * star (χ y) +
        C * χ x *
          (∑ i : Fin N, ∑ j : Fin N, star (χ (a i)) * Φ_minus⁻¹ i j * G_minus (a j) y) +
        (∑ i : Fin N, ∑ j : Fin N, G_plus x (a i) * Φ_plus⁻¹ i j * χ (a j)) *
          (∑ k : Fin N, ∑ l : Fin N, star (χ (a k)) * Φ_minus⁻¹ k l * G_minus (a l) y) * C := by
    ring
  rw [hexpand, h10, h01, hquad, show C * χ x * star (χ y) = G_plus x y - G_minus x y from
    (hjump x y).symm]
  have hcomb :
      (∑ i : Fin N, ∑ j : Fin N,
        G_plus x (a i) * Φ_plus⁻¹ i j * (G_plus (a j) y - G_minus (a j) y)) +
      (∑ i : Fin N, ∑ j : Fin N,
        (G_plus x (a i) - G_minus x (a i)) * Φ_minus⁻¹ i j * G_minus (a j) y) +
      (∑ i : Fin N, ∑ j : Fin N,
        G_plus x (a i) * (Φ_plus⁻¹ i j - Φ_minus⁻¹ i j) * G_minus (a j) y) =
      (∑ i : Fin N, ∑ j : Fin N, G_plus x (a i) * Φ_plus⁻¹ i j * G_plus (a j) y) -
      (∑ i : Fin N, ∑ j : Fin N, G_minus x (a i) * Φ_minus⁻¹ i j * G_minus (a j) y) := by
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  linear_combination -hcomb

/-- For real couplings `α : Fin N → ℝ` and conjugate-transpose kernels `G_minus u v =
conj(G_plus v u)`, the unrenormalized Krein matrices satisfy
`kreinMatrix G_minus α a = (kreinMatrix G_plus α a).conjTranspose`. -/
theorem kreinMatrix_conjTranspose {N : ℕ} {G_plus G_minus : X → X → ℂ}
    (α : Fin N → ℝ) (a : Fin N → X)
    (hconj : ∀ u v, G_minus u v = star (G_plus v u)) :
    kreinMatrix G_minus (fun i ↦ (α i : ℂ)) a =
      (kreinMatrix G_plus (fun i ↦ (α i : ℂ)) a).conjTranspose := by
  ext i j
  rw [Matrix.conjTranspose_apply, kreinMatrix_apply, kreinMatrix_apply, hconj (a i) (a j),
    star_sub]
  congr 1
  by_cases hij : i = j
  · subst hij; simp [Complex.conj_ofReal]
  · simp [hij, Ne.symm hij]

/-- Entrywise difference of two `LinearPMap.kreinMatrix` matrices sharing the same couplings. -/
theorem kreinMatrix_sub_kreinMatrix {N : ℕ} (G_plus G_minus : X → X → ℂ)
    (α : Fin N → ℂ) (a : Fin N → X) (i j : Fin N) :
    kreinMatrix G_minus α a i j - kreinMatrix G_plus α a i j =
      G_plus (a i) (a j) - G_minus (a i) (a j) := by
  rw [kreinMatrix_apply, kreinMatrix_apply]; ring

/-- Multi-center Sokhotski–Plemelj jump factorization specialized to unrenormalized
`LinearPMap.kreinMultiCenterMatrixKernel` with real couplings `α : Fin N → ℝ`. -/
theorem kreinJump_kreinMatrix {N : ℕ} {G_plus G_minus : X → X → ℂ} {χ : X → ℂ}
    {α : Fin N → ℝ} {a : Fin N → X}
    (hconj : ∀ u v, G_minus u v = star (G_plus v u))
    (hjump : ∀ u v, G_plus u v - G_minus u v = (2 * Real.pi * Complex.I) * χ u * star (χ v))
    (hdet : IsUnit (kreinMatrix G_plus (fun i ↦ (α i : ℂ)) a).det) (x y : X) :
    kreinMultiCenterMatrixKernel G_plus (fun i ↦ (α i : ℂ)) a x y -
      kreinMultiCenterMatrixKernel G_minus (fun i ↦ (α i : ℂ)) a x y =
      (2 * Real.pi * Complex.I) *
        kreinMultiCenterEigenmode G_plus χ a (kreinMatrix G_plus (fun i ↦ (α i : ℂ)) a) x *
        star (kreinMultiCenterEigenmode G_plus χ a
          (kreinMatrix G_plus (fun i ↦ (α i : ℂ)) a) y) := by
  rw [kreinMultiCenterMatrixKernel_apply, kreinMultiCenterMatrixKernel_apply]
  exact kreinJump_multiCenter hconj hjump (kreinMatrix_conjTranspose α a hconj)
    (kreinMatrix_sub_kreinMatrix G_plus G_minus (fun i ↦ (α i : ℂ)) a) hdet x y

end SokhotskiPlemelj

/-! ### Concrete two-level and chiral continuum witnesses -/

section Witnesses

/-- Exact small-coupling eigenvalue shift branch `δ(α) = 1 - α - sqrt(1 + α²)` for the two-level
system with `c_k = 1`, `E_k = 1`, and regular remainder `f_reg(E) = 1 / (3 - E)`. -/
def twoLevelShift (α : ℝ) : ℝ := 1 - α - Real.sqrt (1 + α ^ 2)

/-- Definitional unfolding of `LinearPMap.twoLevelShift`. -/
theorem twoLevelShift_def (α : ℝ) :
    twoLevelShift α = 1 - α - Real.sqrt (1 + α ^ 2) := by rfl

@[simp, grind =] theorem twoLevelShift_apply (α : ℝ) :
    twoLevelShift α = 1 - α - Real.sqrt (1 + α ^ 2) := by rfl

/-- `LinearPMap.twoLevelShift` solves the regular Krein shift equation at `E_k = 1` with `c_k = 1`
and `f_reg(E) = 1 / (3 - E)` for every real coupling `α`. -/
theorem twoLevelShift_eq_zero (α : ℝ) :
    twoLevelShift α + α * 1 - α * twoLevelShift α * (1 / (3 - (1 + twoLevelShift α))) = 0 := by
  rw [twoLevelShift_apply]
  let s : ℝ := Real.sqrt (1 + α ^ 2)
  have hs_sq : s ^ 2 = 1 + α ^ 2 := Real.sq_sqrt (by positivity)
  have hs_gt : |α| < s := by nlinarith [Real.sqrt_nonneg (1 + α ^ 2), sq_abs α]
  have hden : 3 - (1 + (1 - α - s)) ≠ 0 := by linarith [neg_le_abs α]
  change (1 - α - s) + α * 1 - α * (1 - α - s) * (1 / (3 - (1 + (1 - α - s)))) = 0
  field_simp [hden]
  linear_combination -hs_sq

private lemma tendsto_twoLevelShift_zero : Tendsto twoLevelShift (𝓝 0) (𝓝 0) := by
  have hc : Continuous twoLevelShift := by
    rw [funext twoLevelShift_apply]
    fun_prop
  simpa [show twoLevelShift 0 = 0 by simp] using hc.continuousAt (x := 0) |>.tendsto

/-- First-order derivative `twoLevelShift'(0) = -1`. -/
theorem hasDerivAt_twoLevelShift_zero : HasDerivAt twoLevelShift (-1) 0 :=
  hasDerivAt_kreinShiftRoot_zero
    (continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num))
    tendsto_twoLevelShift_zero (Filter.Eventually.of_forall twoLevelShift_eq_zero)

/-- Quadratic Taylor expansion `twoLevelShift α = -α - α² / 2 + O(α³)` on `𝓝 0`. -/
theorem isBigO_twoLevelShift_sub_quadratic :
    (fun α : ℝ ↦ twoLevelShift α - (-α - α ^ 2 / 2)) =O[𝓝 0] (fun α : ℝ ↦ α ^ 3) := by
  have hdiff : DifferentiableAt ℝ (fun E : ℝ ↦ 1 / (3 - E)) 1 :=
    (differentiableAt_const (1 : ℝ)).div
      ((differentiableAt_const (3 : ℝ)).sub differentiableAt_id) (by norm_num)
  exact (isBigO_kreinShiftRoot_sub_quadratic hdiff tendsto_twoLevelShift_zero
    (Filter.Eventually.of_forall twoLevelShift_eq_zero)).congr_left fun α ↦ by norm_num; ring

/-- Concrete second-order `O(α³)` residue wave-function expansion for the two-level system at
center `1 : Fin 2` and eigenvalue `E_k = 1`. -/
theorem isBigO_twoLevel_kreinResidueWaveAt_sub_quadratic (x : Fin 2) :
    (fun α : ℝ ↦
      (realSign (-α) : ℂ) *
        kreinResidueWaveAt (twoLevelModeZero x) (twoLevelModeZero 1)
          (fun E : ℝ ↦ twoLevelModeOne x * star (twoLevelModeOne 1) / ((3 - E : ℝ) : ℂ))
          (fun E : ℝ ↦ 1 / (3 - E) ^ 2) 1 (twoLevelShift α) -
        (kreinWaveZero (twoLevelModeZero x) (twoLevelModeZero 1) +
          kreinWaveFirst (twoLevelModeZero 1)
            (twoLevelModeOne x * star (twoLevelModeOne 1) / 2) α +
          kreinWaveSecond (twoLevelModeZero x) (twoLevelModeZero 1) (1 / 2) (1 / 4)
            (twoLevelModeOne x * star (twoLevelModeOne 1) / 2)
            (twoLevelModeOne x * star (twoLevelModeOne 1) / 4) α))
      =O[𝓝[≠] 0] (fun α : ℝ ↦ α ^ 3) := by
  have hφ1 : twoLevelModeZero 1 = 1 := by simp [twoLevelModeZero_apply]
  have hφa : twoLevelModeZero 1 ≠ 0 := by simp
  have hf : DifferentiableAt ℝ (fun E : ℝ ↦ 1 / (3 - E)) 1 :=
    (differentiableAt_const (1 : ℝ)).div
      ((differentiableAt_const (3 : ℝ)).sub differentiableAt_id) (by norm_num)
  have hdG : DifferentiableAt ℝ (fun E : ℝ ↦ 1 / (3 - E) ^ 2) 1 :=
    (differentiableAt_const (1 : ℝ)).div
      (((differentiableAt_const (3 : ℝ)).sub differentiableAt_id).pow 2) (by norm_num)
  let c : ℂ := twoLevelModeOne x * star (twoLevelModeOne 1)
  let g_xa : ℝ → ℂ := fun E ↦ c / ((3 - E : ℝ) : ℂ)
  have hgtaylor : (fun d : ℝ ↦ g_xa (1 + d) - g_xa 1 - (d : ℂ) * (c / 4)) =O[𝓝 0]
      (fun d : ℝ ↦ d ^ 2) := by
    refine isBigO_iff.mpr ⟨‖c‖ / 4, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with d hd
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hd
    have h2d_pos : 0 < 2 - d := by linarith [(abs_lt.mp hd).2]
    have h2dc' : (2 : ℂ) - (d : ℂ) ≠ 0 := by exact_mod_cast h2d_pos.ne'
    have halg : g_xa (1 + d) - g_xa 1 - (d : ℂ) * (c / 4) =
        c * ((d : ℂ) ^ 2) / ((4 * (2 - d) : ℝ) : ℂ) := by
      dsimp [g_xa]
      have h1 : ((3 - (1 + d) : ℝ) : ℂ) = (2 : ℂ) - (d : ℂ) := by push_cast; ring
      have h2 : ((3 - (1 : ℝ) : ℝ) : ℂ) = 2 := by norm_num
      rw [h1, h2]; push_cast; field_simp [h2dc']; ring
    rw [halg, norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ 4 * (2 - d)),
      Real.norm_eq_abs, abs_pow]
    exact (div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (by linarith [(abs_lt.mp hd).2] : 4 ≤ 4 * (2 - d))).trans_eq (by ring)
  have heq : ∀ᶠ α in 𝓝 0,
      twoLevelShift α + α * ‖twoLevelModeZero 1‖ ^ 2 -
        α * twoLevelShift α * (1 / (3 - (1 + twoLevelShift α))) = 0 := by
    simp only [hφ1, norm_one, one_pow]
    exact Filter.Eventually.of_forall twoLevelShift_eq_zero
  have hmain := isBigO_kreinResidueWaveAt_comp_shift_sub_quadratic_of_taylor
    (φx := twoLevelModeZero x) (g_xa := g_xa) (dg := c / 4)
    hφa hf hgtaylor hdG tendsto_twoLevelShift_zero heq
  refine hmain.congr_left fun α ↦ ?_
  dsimp [g_xa, c]; norm_num

/-- Outgoing one-dimensional chiral continuum Green kernel `G_+(x, y) = i π exp(i (x - y))`. -/
def chiralFreeGreenPlus (x y : ℝ) : ℂ :=
  Complex.I * Real.pi * Complex.exp (Complex.I * ((x - y : ℝ) : ℂ))

/-- Definitional unfolding of `LinearPMap.chiralFreeGreenPlus`. -/
theorem chiralFreeGreenPlus_def (x y : ℝ) :
    chiralFreeGreenPlus x y =
      Complex.I * Real.pi * Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) := by rfl

@[simp, grind =] theorem chiralFreeGreenPlus_apply (x y : ℝ) :
    chiralFreeGreenPlus x y =
      Complex.I * Real.pi * Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) := by rfl

/-- Incoming one-dimensional chiral continuum Green kernel `G_-(x, y) = -i π exp(i (x - y))`. -/
def chiralFreeGreenMinus (x y : ℝ) : ℂ :=
  -Complex.I * Real.pi * Complex.exp (Complex.I * ((x - y : ℝ) : ℂ))

/-- Definitional unfolding of `LinearPMap.chiralFreeGreenMinus`. -/
theorem chiralFreeGreenMinus_def (x y : ℝ) :
    chiralFreeGreenMinus x y =
      -Complex.I * Real.pi * Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) := by rfl

@[simp, grind =] theorem chiralFreeGreenMinus_apply (x y : ℝ) :
    chiralFreeGreenMinus x y =
      -Complex.I * Real.pi * Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) := by rfl

/-- Unperturbed chiral continuum plane wave `χ(x) = exp(i x)`. -/
def chiralPlaneWave (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))

/-- Definitional unfolding of `LinearPMap.chiralPlaneWave`. -/
theorem chiralPlaneWave_def (x : ℝ) :
    chiralPlaneWave x = Complex.exp (Complex.I * (x : ℂ)) := by rfl

@[simp, grind =] theorem chiralPlaneWave_apply (x : ℝ) :
    chiralPlaneWave x = Complex.exp (Complex.I * (x : ℂ)) := by rfl

/-- Conjugate-transpose symmetry `G_-(u, v) = conj(G_+(v, u))` of the chiral Green kernels. -/
theorem chiralFreeGreenMinus_eq_star (u v : ℝ) :
    chiralFreeGreenMinus u v = star (chiralFreeGreenPlus v u) := by
  rw [chiralFreeGreenMinus_apply, chiralFreeGreenPlus_apply, Complex.star_def, map_mul, map_mul,
    Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal]
  push_cast
  rw [show -Complex.I * ((v : ℂ) - (u : ℂ)) = Complex.I * ((u : ℂ) - (v : ℂ)) by ring]

/-- Sokhotski–Plemelj jump `G_+(u, v) - G_-(u, v) = 2πi χ(u) conj(χ(v))` of the unperturbed
chiral Green kernels. -/
theorem chiralFreeGreen_jump (u v : ℝ) :
    chiralFreeGreenPlus u v - chiralFreeGreenMinus u v =
      (2 * Real.pi * Complex.I) * chiralPlaneWave u * star (chiralPlaneWave v) := by
  rw [chiralFreeGreenPlus_apply, chiralFreeGreenMinus_apply, chiralPlaneWave_apply,
    chiralPlaneWave_apply, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal]
  have hexp : Complex.exp (Complex.I * (u : ℂ)) * Complex.exp (-Complex.I * (v : ℂ)) =
      Complex.exp (Complex.I * ((u - v : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  linear_combination -(2 * (Real.pi : ℂ) * Complex.I * hexp)

/-- Concrete single-center Sokhotski–Plemelj jump factorization for the chiral continuum Green
kernel at any real coupling `α` and center `a`. -/
theorem chiralFreeGreen_kreinJump_oneCenter (α a x y : ℝ) :
    (chiralFreeGreenPlus x y +
        chiralFreeGreenPlus x a * chiralFreeGreenPlus a y /
          ((α : ℂ)⁻¹ - chiralFreeGreenPlus a a)) -
      (chiralFreeGreenMinus x y +
        chiralFreeGreenMinus x a * chiralFreeGreenMinus a y /
          ((α : ℂ)⁻¹ - chiralFreeGreenMinus a a)) =
      (2 * Real.pi * Complex.I) *
        (chiralPlaneWave x +
          chiralFreeGreenPlus x a * chiralPlaneWave a /
            ((α : ℂ)⁻¹ - chiralFreeGreenPlus a a)) *
        star (chiralPlaneWave y +
          chiralFreeGreenPlus y a * chiralPlaneWave a /
            ((α : ℂ)⁻¹ - chiralFreeGreenPlus a a)) := by
  have hΦ : (α : ℂ)⁻¹ - chiralFreeGreenPlus a a ≠ 0 := by
    rw [chiralFreeGreenPlus_apply, sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one]
    intro h
    have him := congr_arg Complex.im h
    have hinv_im : ((α : ℂ)⁻¹).im = 0 := by rw [← Complex.ofReal_inv]; exact Complex.ofReal_im _
    simp [hinv_im, Real.pi_ne_zero] at him
  exact kreinJump_oneCenter chiralFreeGreenMinus_eq_star chiralFreeGreen_jump hΦ x y

end Witnesses

end LinearPMap
