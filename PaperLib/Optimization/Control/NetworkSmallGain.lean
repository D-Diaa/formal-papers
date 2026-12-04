module

public import PaperLib.Analysis.ODE.HurwitzISS
public import PaperLib.Combinatorics.SpectralGraph.EquitableQuotient
public import PaperLib.LinearAlgebra.Matrix.SmallGain
public import PaperLib.Optimization.Control.MonotoneSisoPlant

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Coupled SISO Networks, Heterogeneous Steady-State Emergence, and Network Small-Gain Stability

Symmetry-breaking heterogeneous equilibria from bipartite-quotient instability and network
$\mathcal{L}_2$ small-gain local exponential stability for interconnected $C^1$ SISO ODE networks:
* **Coupled SISO networks & bipartite-quotient steady-state emergence**:
  `PaperLib.Dynamics.networkSisoVf`, `PaperLib.Dynamics.IsNetworkEquilibrium`,
  `PaperLib.Dynamics.IsNetworkEquilibrium.const_of_rowSum_eq_one`,
  `PaperLib.Dynamics.IsNetworkEquilibrium.comp_of_isEquitablePartition`, and
  `PaperLib.Dynamics.exists_heterogeneous_networkEquilibrium_of_bipartiteQuotient`.
* **Linear $\mathcal{L}_2$ gain & network small-gain stability**:
  `PaperLib.Dynamics.HasLinearL2Gain`,
  `PaperLib.Dynamics.hasLinearL2Gain_of_constantSign_impulse`,
  `PaperLib.Dynamics.hasLinearL2Gain_of_cone_positive`, `PaperLib.Dynamics.networkSisoFDeriv`,
  `PaperLib.Dynamics.hasFDerivAt_networkSisoVf`,
  `PaperLib.Dynamics.isHurwitzStable_networkSisoFDeriv`,
  `PaperLib.Dynamics.exists_ball_localExpDecay_networkSiso`, and
  `PaperLib.Dynamics.exists_ball_localExpDecay_networkSiso_of_equitableQuotient`.
-/

public section

open Dynamics Filter Finset MeasureTheory NormedSpace Polynomial Set Topology
open scoped Matrix NNReal ENNReal

namespace PaperLib.Dynamics

/-! ### 1. Coupled SISO Networks and Heterogeneous Steady-State Emergence -/

/-- Coupled network vector field `x'_i = P.vf x_i ((M *ᵥ (P.out ∘ x))_i)`. -/
@[expose] def networkSisoVf {n N : ℕ} (P : SisoPlant n) (M : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin N) : EuclideanSpace ℝ (Fin n) :=
  P.vf (x i) ((M *ᵥ fun j ↦ P.out (x j)) i)

/-- Pointwise evaluation of `PaperLib.Dynamics.networkSisoVf`. -/
@[simp, grind =]
theorem networkSisoVf_apply {n N : ℕ} (P : SisoPlant n) (M : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin N) :
    networkSisoVf P M x i = P.vf (x i) ((M *ᵥ fun j ↦ P.out (x j)) i) := rfl

/-- Equilibrium predicate `networkSisoVf P M x = 0` for a coupled SISO network. -/
@[expose] def IsNetworkEquilibrium {n N : ℕ} (P : SisoPlant n) (M : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) : Prop := networkSisoVf P M x = 0

/-- Characterization of `PaperLib.Dynamics.IsNetworkEquilibrium`. -/
@[grind =]
theorem isNetworkEquilibrium_iff {n N : ℕ} {P : SisoPlant n} {M : Matrix (Fin N) (Fin N) ℝ}
    {x : Fin N → EuclideanSpace ℝ (Fin n)} :
    IsNetworkEquilibrium P M x ↔ networkSisoVf P M x = 0 := Iff.rfl

/-- Homogeneous equilibrium `fun _ ↦ x₀` when `M` is row-stochastic and `P.vf x₀ (P.out x₀) = 0`. -/
theorem IsNetworkEquilibrium.const_of_rowSum_eq_one {n N : ℕ} {P : SisoPlant n}
    {M : Matrix (Fin N) (Fin N) ℝ} (hrow : ∀ i : Fin N, ∑ j : Fin N, M i j = 1)
    {x₀ : EuclideanSpace ℝ (Fin n)} (heq : P.IsEquilibrium x₀ (P.out x₀)) :
    IsNetworkEquilibrium P M (fun _ ↦ x₀) := by
  funext i; have hu : (M *ᵥ fun _ : Fin N ↦ P.out x₀) i = P.out x₀ := by
    simp [Matrix.mulVec, dotProduct, ← Finset.sum_mul, hrow i]
  simpa [IsNetworkEquilibrium, networkSisoVf, hu] using heq

/-- **Equitable quotient lifting**: if `π : Fin N → Fin r` is an equitable partition of `M` with
quotient `Mbar`, then any quotient equilibrium `z` lifts to `z ∘ π`. -/
theorem IsNetworkEquilibrium.comp_of_isEquitablePartition {n N r : ℕ} {P : SisoPlant n}
    {M : Matrix (Fin N) (Fin N) ℝ} {π : Fin N → Fin r} {Mbar : Matrix (Fin r) (Fin r) ℝ}
    (hπ : Matrix.IsEquitablePartition π Mbar M) {z : Fin r → EuclideanSpace ℝ (Fin n)}
    (hz : IsNetworkEquilibrium P Mbar z) :
    IsNetworkEquilibrium P M (z ∘ π) := by
  funext i
  have hmul : (M *ᵥ fun j : Fin N ↦ P.out ((z ∘ π) j)) i =
      (Mbar *ᵥ fun b : Fin r ↦ P.out (z b)) (π i) :=
    congrFun (hπ.mulVec_comp (fun b : Fin r ↦ P.out (z b))) i
  dsimp only [IsNetworkEquilibrium, networkSisoVf, Function.comp_apply] at hmul ⊢
  rw [hmul]
  exact congrFun hz (π i)

private lemma exists_self_fixedPt_of_antitone {yMin yMax α β v : ℝ}
    (hy : yMin ≤ yMax) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : α + β = 1) (hv : v ∈ Set.Icc yMin yMax)
    {T : ℝ → ℝ} (hT_cont : ContinuousOn T (Set.Icc yMin yMax))
    (hT_anti : AntitoneOn T (Set.Icc yMin yMax))
    (hT_maps : Set.MapsTo T (Set.Icc yMin yMax) (Set.Icc yMin yMax)) :
    ∃! y ∈ Set.Icc yMin yMax, y = T (α * y + β * v) := by
  have hconv : ∀ y ∈ Set.Icc yMin yMax, α * y + β * v ∈ Set.Icc yMin yMax := by
    intro y hy_mem
    have h1 : α * yMin + β * yMin = yMin := by linear_combination yMin * hsum
    have h2 : α * yMax + β * yMax = yMax := by linear_combination yMax * hsum
    exact ⟨by nlinarith [hy_mem.1, hv.1], by nlinarith [hy_mem.2, hv.2]⟩
  let g : ℝ → ℝ := fun y ↦ y - T (α * y + β * v)
  have hg_cont : ContinuousOn g (Set.Icc yMin yMax) :=
    continuousOn_id.sub (hT_cont.comp ((continuousOn_const.mul continuousOn_id).add
      continuousOn_const) hconv)
  have hg_lo : g yMin ≤ 0 := sub_nonpos.mpr (hT_maps (hconv yMin ⟨le_rfl, hy⟩)).1
  have hg_hi : 0 ≤ g yMax := sub_nonneg.mpr (hT_maps (hconv yMax ⟨hy, le_rfl⟩)).2
  obtain ⟨y₀, hy₀, hg0⟩ := intermediate_value_Icc hy hg_cont ⟨hg_lo, hg_hi⟩
  refine ⟨y₀, ⟨hy₀, sub_eq_zero.mp hg0⟩, fun y₁ ⟨hy₁, hy₁_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy y₁ y₀ with hlt | rfl | hgt
  · have harg : α * y₁ + β * v ≤ α * y₀ + β * v := by nlinarith
    have hTle := hT_anti (hconv y₁ hy₁) (hconv y₀ hy₀) harg
    linarith [sub_eq_zero.mp hg0]
  · rfl
  · have harg : α * y₀ + β * v ≤ α * y₁ + β * v := by nlinarith
    have hTle := hT_anti (hconv y₀ hy₀) (hconv y₁ hy₁) harg
    linarith [sub_eq_zero.mp hg0]

/-- **Heterogeneous steady-state emergence from bipartite-quotient instability** (Ferreira et al.
2013, Theorem 4): if `Mbar` is a row-stochastic quotient matrix with two-sided bipartition
`s : Fin r → Bool` having constant intra-side weight sum `α` and cross-side weight sum `β = 1 - α`
(`0 ≤ α < β`), and the decreasing steady-state transfer function `T(u) = P.out (S u)` has an
interior homogeneous fixed point `u* ∈ (yMin, yMax)` satisfying `|T'(u*)| * (α - β) < -1`, then
there exist `wStar < u* < vStar` in `[yMin, yMax]` defining a two-sided heterogeneous equilibrium
`z` of `networkSisoVf P Mbar` (which lifts to `z ∘ π` for any equitable partition `π`). -/
theorem exists_heterogeneous_networkEquilibrium_of_bipartiteQuotient {n r : ℕ}
    {P : SisoPlant n} {Mbar : Matrix (Fin r) (Fin r) ℝ} {s : Fin r → Bool}
    (hs_true : ∃ a : Fin r, s a = true) (hs_false : ∃ b : Fin r, s b = false)
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (hsum : α + β = 1)
    (hM_same : ∀ a : Fin r, ∑ b ∈ Finset.univ.filter (fun b ↦ s b = s a), Mbar a b = α)
    (hM_diff : ∀ a : Fin r, ∑ b ∈ Finset.univ.filter (fun b ↦ s b ≠ s a), Mbar a b = β)
    {yMin yMax uStar dT : ℝ} (hu_lo : yMin < uStar) (hu_hi : uStar < yMax)
    {S : ℝ → EuclideanSpace ℝ (Fin n)}
    (hS : ∀ u ∈ Set.Icc yMin yMax, P.IsEquilibrium (S u) u)
    (hT_cont : ContinuousOn (P.transferFun S) (Set.Icc yMin yMax))
    (hT_anti : AntitoneOn (P.transferFun S) (Set.Icc yMin yMax))
    (hT_maps : Set.MapsTo (P.transferFun S) (Set.Icc yMin yMax) (Set.Icc yMin yMax))
    (hT_fix : P.transferFun S uStar = uStar)
    (hT_deriv : HasDerivAt (P.transferFun S) dT uStar)
    (hinstab : |dT| * (α - β) < -1) :
    ∃ wStar ∈ Set.Icc yMin yMax, ∃ vStar ∈ Set.Icc yMin yMax,
      wStar < uStar ∧ uStar < vStar ∧
      wStar = P.transferFun S (α * wStar + β * vStar) ∧
      vStar = P.transferFun S (α * vStar + β * wStar) ∧
      let z : Fin r → EuclideanSpace ℝ (Fin n) :=
        fun a ↦ S (if s a = true then α * wStar + β * vStar else α * vStar + β * wStar)
      IsNetworkEquilibrium P Mbar z ∧
        (∀ a : Fin r, P.out (z a) = if s a = true then wStar else vStar) ∧
        ∃ a b : Fin r, z a ≠ z b := by
  let T := P.transferFun S
  have hy_le : yMin ≤ yMax := (hu_lo.trans hu_hi).le
  have hu_mem : uStar ∈ Set.Icc yMin yMax := ⟨hu_lo.le, hu_hi.le⟩
  have hβ : 0 < β := lt_of_le_of_lt hα hαβ
  have hconv_Icc : ∀ u v : ℝ, u ∈ Set.Icc yMin yMax → v ∈ Set.Icc yMin yMax →
      α * u + β * v ∈ Set.Icc yMin yMax := by
    intro u v hu hv
    have h1 : α * yMin + β * yMin = yMin := by linear_combination yMin * hsum
    have h2 : α * yMax + β * yMax = yMax := by linear_combination yMax * hsum
    exact ⟨by nlinarith [hu.1, hv.1], by nlinarith [hu.2, hv.2]⟩
  have hdT_nonpos : dT ≤ 0 := by
    by_contra hpos; push Not at hpos
    obtain ⟨δ₁, hδ₁, hrem₁⟩ := Metric.eventually_nhds_iff.mp
      (Asymptotics.isLittleO_iff.mp hT_deriv.isLittleO (half_pos hpos))
    let r : ℝ := min ((yMax - uStar) / 2) (δ₁ / 2)
    have hr_pos : 0 < r := lt_min (by linarith) (half_pos hδ₁)
    have hr_dist : dist (uStar + r) uStar < δ₁ := by
      rw [dist_eq_norm, add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos hr_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ₁)
    have h1 := hrem₁ hr_dist
    simp only [add_sub_cancel_left, smul_eq_mul, Real.norm_eq_abs, abs_of_pos hr_pos] at h1
    have hT_le : P.transferFun S (uStar + r) ≤ uStar := hT_fix ▸ hT_anti hu_mem
      ⟨by linarith, by linarith [min_le_left ((yMax - uStar) / 2) (δ₁ / 2)]⟩ (by linarith)
    rw [hT_fix] at h1
    nlinarith [(abs_le.mp h1).1]
  have hdT_neg : dT < 0 := by
    rcases hdT_nonpos.eq_or_lt with rfl | hlt
    · simp at hinstab; linarith
    · exact hlt
  have hinstab' : 1 + α * (-dT) < β * (-dT) := by rw [abs_of_neg hdT_neg] at hinstab; linarith
  choose Ψ hΨ_prop _ using fun (v : ℝ) (hv : v ∈ Set.Icc yMin yMax) ↦
    exists_self_fixedPt_of_antitone hy_le hα hβ.le hsum hv hT_cont hT_anti hT_maps
  have hΨ_mem : ∀ (v : ℝ) (hv : v ∈ Set.Icc yMin yMax), Ψ v hv ∈ Set.Icc yMin yMax :=
    fun v hv ↦ (hΨ_prop v hv).1
  have hΨ_eq : ∀ (v : ℝ) (hv : v ∈ Set.Icc yMin yMax), Ψ v hv = T (α * Ψ v hv + β * v) :=
    fun v hv ↦ (hΨ_prop v hv).2
  have hΨ_uStar : Ψ uStar hu_mem = uStar := by
    obtain ⟨_, _, huniq⟩ := exists_self_fixedPt_of_antitone hy_le hα hβ.le hsum hu_mem
      hT_cont hT_anti hT_maps
    have h1 : α * uStar + β * uStar = uStar := by linear_combination uStar * hsum
    exact (huniq (Ψ uStar hu_mem) ⟨hΨ_mem uStar hu_mem, hΨ_eq uStar hu_mem⟩).trans
      (huniq uStar ⟨hu_mem, by rw [h1]; exact hT_fix.symm⟩).symm
  have hΨ_anti : ∀ {v₁ v₂ : ℝ} (hv₁ : v₁ ∈ Set.Icc yMin yMax) (hv₂ : v₂ ∈ Set.Icc yMin yMax),
      v₁ ≤ v₂ → Ψ v₂ hv₂ ≤ Ψ v₁ hv₁ := by
    intro v₁ v₂ hv₁ hv₂ hv12
    by_contra hlt; push Not at hlt
    have harg : α * Ψ v₁ hv₁ + β * v₁ ≤ α * Ψ v₂ hv₂ + β * v₂ := by nlinarith
    have hTle := hT_anti (hconv_Icc _ _ (hΨ_mem v₁ hv₁) hv₁)
      (hconv_Icc _ _ (hΨ_mem v₂ hv₂) hv₂) harg
    linarith [hΨ_eq v₁ hv₁, hΨ_eq v₂ hv₂]
  let ε : ℝ := (β * (-dT) - (1 + α * (-dT))) / (2 * (α + β))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨δ₀, hδ₀, hderiv_bound⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hT_deriv.isLittleO hε)
  let δ : ℝ := min (min (uStar - yMin) (yMax - uStar)) (δ₀ / (2 * (β + 1)))
  have hδ : 0 < δ := by positivity
  have hβ_bound : ∀ d ≤ δ, β * d < δ₀ := fun d hd ↦ by
    have hd_le : d ≤ δ₀ / (2 * (β + 1)) := hd.trans (min_le_right _ _)
    have h1 : β * d ≤ β * (δ₀ / (2 * (β + 1))) := mul_le_mul_of_nonneg_left hd_le hβ.le
    have h2 : β * (δ₀ / (2 * (β + 1))) < δ₀ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have hden : 0 < 1 + α * (-dT - ε) := by
    have : ε ≤ (-dT) / 2 := by
      dsimp only [ε]; rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith
    nlinarith
  let c : ℝ := β * (-dT - ε) / (1 + α * (-dT - ε))
  have hc1 : 1 < c := by
    dsimp only [c]; rw [one_lt_div hden]
    have h2ab : 0 < 2 * (α + β) := by linarith
    suffices (1 + α * (-dT - ε)) * (2 * (α + β)) < (β * (-dT - ε)) * (2 * (α + β)) from
      lt_of_mul_lt_mul_right this h2ab.le
    have hε_eq : ε * (2 * (α + β)) = β * -dT - (1 + α * -dT) := div_mul_cancel₀ _ h2ab.ne'
    nlinarith
  have harg_u : ∀ x y : ℝ, α * x + β * y = uStar + (α * (x - uStar) + β * (y - uStar)) :=
    fun x y ↦ by linear_combination uStar * hsum
  have hstep_hi : ∀ {v : ℝ} (hv : v ∈ Set.Icc yMin yMax),
      uStar ≤ v → v - uStar ≤ δ →
      ∃ c > (1 : ℝ), uStar - Ψ v hv ≥ c * (v - uStar) ∧ Ψ v hv ≤ uStar := by
    intro v hv hvu hvδ
    have hΨ_le : Ψ v hv ≤ uStar := hΨ_uStar ▸ hΨ_anti hu_mem hv hvu
    let dv := v - uStar; let dw := uStar - Ψ v hv
    have hdv : 0 ≤ dv := sub_nonneg.mpr hvu; have hdw : 0 ≤ dw := sub_nonneg.mpr hΨ_le
    let h := α * (Ψ v hv - uStar) + β * (v - uStar)
    have hh_eq : h = β * dv - α * dw := by dsimp [h, dv, dw]; ring
    have hh_nonneg : 0 ≤ h := by
      by_contra hneg; push Not at hneg
      have hlt_u : α * Ψ v hv + β * v ≤ uStar := by
        rw [harg_u]; change uStar + h ≤ uStar; linarith
      have hTge := hT_anti (hconv_Icc _ _ (hΨ_mem v hv) hv) hu_mem hlt_u
      dsimp only [T] at hΨ_eq hT_fix
      rw [← hΨ_eq v hv, hT_fix] at hTge
      have hdw0 : dw = 0 := by dsimp [dw]; linarith
      rw [hh_eq, hdw0, mul_zero, sub_zero] at hneg; nlinarith
    have hh_lt : dist (uStar + h) uStar < δ₀ := by
      rw [dist_eq_norm, add_sub_cancel_left, Real.norm_eq_abs, abs_of_nonneg hh_nonneg]
      exact (show h ≤ β * dv by rw [hh_eq]; nlinarith).trans_lt (hβ_bound dv hvδ)
    have hrem := hderiv_bound hh_lt
    simp only [add_sub_cancel_left, smul_eq_mul] at hrem
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hh_nonneg, abs_le] at hrem
    have hT_le : T (uStar + h) ≤ uStar + (dT + ε) * h := by
      dsimp only [T]; ring_nf at hrem ⊢; linarith [hT_fix, hrem.2]
    have hΨ_sub : dw ≥ (-dT - ε) * (β * dv - α * dw) := by
      have h1 : Ψ v hv ≤ uStar + (dT + ε) * h := by rw [hΨ_eq v hv, harg_u]; exact hT_le
      dsimp [dw]; rw [← hh_eq]; linarith
    refine ⟨c, hc1, ?_, hΨ_le⟩
    dsimp only [c]; rw [div_mul_eq_mul_div, ge_iff_le, div_le_iff₀ hden]; linarith
  have hstep_lo : ∀ {w : ℝ} (hw : w ∈ Set.Icc yMin yMax),
      w ≤ uStar → uStar - w ≤ δ →
      ∃ c > (1 : ℝ), Ψ w hw - uStar ≥ c * (uStar - w) ∧ uStar ≤ Ψ w hw := by
    intro w hw hwu hwδ
    have hΨ_ge : uStar ≤ Ψ w hw := hΨ_uStar ▸ hΨ_anti hw hu_mem hwu
    let dw := uStar - w; let dv := Ψ w hw - uStar
    have hdw : 0 ≤ dw := sub_nonneg.mpr hwu; have hdv : 0 ≤ dv := sub_nonneg.mpr hΨ_ge
    let h := α * (Ψ w hw - uStar) + β * (w - uStar)
    have hh_eq : h = -(β * dw - α * dv) := by dsimp [h, dw, dv]; ring
    have hh_nonpos : h ≤ 0 := by
      by_contra hpos; push Not at hpos
      have hgt_u : uStar ≤ α * Ψ w hw + β * w := by
        rw [harg_u]; change uStar ≤ uStar + h; linarith
      have hTle := hT_anti hu_mem (hconv_Icc _ _ (hΨ_mem w hw) hw) hgt_u
      dsimp only [T] at hΨ_eq hT_fix
      rw [← hΨ_eq w hw, hT_fix] at hTle
      have hdv0 : dv = 0 := by dsimp [dv]; linarith
      rw [hh_eq, hdv0, mul_zero, sub_zero] at hpos; nlinarith
    have hh_lt : dist (uStar + h) uStar < δ₀ := by
      rw [dist_eq_norm, add_sub_cancel_left, Real.norm_eq_abs, abs_of_nonpos hh_nonpos]
      exact (show -h ≤ β * dw by rw [hh_eq]; nlinarith).trans_lt (hβ_bound dw hwδ)
    have hrem := hderiv_bound hh_lt
    simp only [add_sub_cancel_left, smul_eq_mul] at hrem
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos hh_nonpos, abs_le] at hrem
    have hT_ge : uStar + (dT + ε) * h ≤ T (uStar + h) := by
      dsimp only [T]
      have h0 := hrem.1
      rw [hT_fix, show -(ε * -h) = ε * h by ring, le_sub_iff_add_le, le_sub_iff_add_le] at h0
      exact (show uStar + (dT + ε) * h = ε * h + h * dT + uStar by ring).trans_le h0
    have hΨ_sub : dv ≥ (-dT - ε) * (β * dw - α * dv) := by
      have h1 : uStar + (dT + ε) * h ≤ Ψ w hw := by rw [hΨ_eq w hw, harg_u]; exact hT_ge
      dsimp [dv]; rw [hh_eq] at h1; linarith
    refine ⟨c, hc1, ?_, hΨ_ge⟩
    dsimp only [c]; rw [div_mul_eq_mul_div, ge_iff_le, div_le_iff₀ hden]; linarith
  let F : {v : ℝ // v ∈ Set.Icc yMin yMax} → {v : ℝ // v ∈ Set.Icc yMin yMax} :=
    fun v ↦ ⟨Ψ (Ψ v.1 v.2) (hΨ_mem v.1 v.2), hΨ_mem _ _⟩
  have hF_mono : Monotone F := fun v₁ v₂ h12 ↦
    hΨ_anti (hΨ_mem v₂.1 v₂.2) (hΨ_mem v₁.1 v₁.2) (hΨ_anti v₁.2 v₂.2 h12)
  let v₀ : {v : ℝ // v ∈ Set.Icc yMin yMax} := ⟨yMax, ⟨hy_le, le_rfl⟩⟩
  let seq : ℕ → {v : ℝ // v ∈ Set.Icc yMin yMax} := fun k ↦ F^[k] v₀
  have hseq_anti : Antitone (fun k ↦ (seq k).1) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    induction k with
    | zero => exact (F v₀).2.2
    | succ k ih =>
      dsimp only [seq] at *
      rw [Function.iterate_succ_apply' (f := F) k] at ih
      rw [Function.iterate_succ_apply' (f := F) (k + 1), Function.iterate_succ_apply' (f := F) k]
      exact hF_mono ih
  have hδ_lo : δ ≤ uStar - yMin := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_hi : δ ≤ yMax - uStar := (min_le_left _ _).trans (min_le_right _ _)
  let wδ : {v : ℝ // v ∈ Set.Icc yMin yMax} := ⟨uStar - δ, ⟨by linarith, by linarith⟩⟩
  have hwδ_out : uStar + δ ≤ Ψ wδ.1 wδ.2 := by
    obtain ⟨c₂, hc₂, h2, _⟩ := hstep_lo wδ.2 (by dsimp [wδ]; linarith) (by dsimp [wδ]; linarith)
    dsimp [wδ] at h2; nlinarith
  have hF_step : ∀ {v : ℝ} (hv : v ∈ Set.Icc yMin yMax),
      uStar + δ ≤ v → v - uStar ≤ δ → uStar + δ ≤ Ψ (Ψ v hv) (hΨ_mem v hv) := by
    intro v hv hvu hvδ
    obtain ⟨c₁, hc₁, h1, hΨ1_le⟩ := hstep_hi hv (by linarith) hvδ
    have hΨ1_mem : Ψ v hv ∈ Set.Icc yMin yMax := hΨ_mem _ _
    rcases le_or_gt (uStar - Ψ v hv) δ with hgap | hgap
    · obtain ⟨c₂, hc₂, h2, _⟩ := hstep_lo hΨ1_mem hΨ1_le hgap; nlinarith
    · exact hwδ_out.trans (hΨ_anti hΨ1_mem wδ.2 (by dsimp [wδ]; linarith))
  have hseq_lb : ∀ k : ℕ, uStar + δ ≤ (seq k).1 := by
    intro k; induction k with
    | zero => dsimp [seq, v₀]; linarith
    | succ k ih =>
      have hk_mem : (seq k).1 ∈ Set.Icc yMin yMax := (seq k).2
      rcases le_or_gt ((seq k).1 - uStar) δ with hle | hgt
      · have hstep := hF_step hk_mem ih hle
        dsimp only [seq] at *; rw [Function.iterate_succ_apply']; exact hstep
      · let vδ : {v : ℝ // v ∈ Set.Icc yMin yMax} := ⟨uStar + δ, ⟨by linarith, by linarith⟩⟩
        have hvδ_le : vδ ≤ seq k := Subtype.mk_le_mk.mpr (show uStar + δ ≤ (seq k).1 by linarith)
        have hFδ : uStar + δ ≤ (F vδ).1 :=
          hF_step vδ.2 (by dsimp [vδ]; linarith) (by dsimp [vδ]; linarith)
        have hmono_k : (F vδ).1 ≤ (F (seq k)).1 := hF_mono hvδ_le
        dsimp only [seq] at hmono_k ⊢; rw [Function.iterate_succ_apply']; exact hFδ.trans hmono_k
  let wseq : ℕ → ℝ := fun k ↦ Ψ (seq k).1 (seq k).2
  have hwseq_mono : Monotone wseq := fun i j hij ↦ hΨ_anti (seq j).2 (seq i).2 (hseq_anti hij)
  let vStar : ℝ := ⨅ k, (seq k).1; let wStar : ℝ := ⨆ k, wseq k
  have hv_ge : uStar + δ ≤ vStar := le_ciInf hseq_lb
  have hwseq_ub : ∀ k : ℕ, wseq k ≤ Ψ (uStar + δ) ⟨by linarith, by linarith⟩ := fun k ↦
    hΨ_anti ⟨by linarith, by linarith⟩ (seq k).2 (hseq_lb k)
  have hw_lt : wStar < uStar := by
    obtain ⟨c₁, hc₁, h1, _⟩ := hstep_hi (v := uStar + δ) ⟨by linarith, by linarith⟩
      (by linarith) (by linarith)
    linarith [ciSup_le hwseq_ub, mul_pos (sub_pos.mpr hc₁) hδ]
  have hvStar_lim : Tendsto (fun k ↦ (seq k).1) atTop (𝓝 vStar) :=
    tendsto_atTop_ciInf hseq_anti ⟨uStar + δ, Set.forall_mem_range.mpr hseq_lb⟩
  have hwStar_lim : Tendsto wseq atTop (𝓝 wStar) :=
    tendsto_atTop_ciSup hwseq_mono ⟨_, Set.forall_mem_range.mpr hwseq_ub⟩
  have hvStar_mem : vStar ∈ Set.Icc yMin yMax :=
    ⟨by linarith, ciInf_le ⟨uStar + δ, Set.forall_mem_range.mpr hseq_lb⟩ 0⟩
  have hwStar_mem : wStar ∈ Set.Icc yMin yMax :=
    ⟨le_ciSup_of_le ⟨_, Set.forall_mem_range.mpr hwseq_ub⟩ 0 (hΨ_mem _ _).1,
     hw_lt.le.trans hu_hi.le⟩
  have hvStar_eq : vStar = T (α * vStar + β * wStar) := by
    have hlim1 : Tendsto (fun k ↦ (seq (k + 1)).1) atTop (𝓝 vStar) :=
      hvStar_lim.comp (tendsto_add_atTop_nat 1)
    have hlim2 : Tendsto (fun k ↦ T (α * (seq (k + 1)).1 + β * wseq k)) atTop
        (𝓝 (T (α * vStar + β * wStar))) :=
      (hT_cont (α * vStar + β * wStar) (hconv_Icc _ _ hvStar_mem hwStar_mem)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((tendsto_const_nhds.mul hlim1).add (tendsto_const_nhds.mul hwStar_lim))
          (Eventually.of_forall fun k ↦ hconv_Icc _ _ (seq (k + 1)).2 (hΨ_mem _ _)))
    have heq_k : (fun k ↦ (seq (k + 1)).1) = fun k ↦ T (α * (seq (k + 1)).1 + β * wseq k) :=
      funext fun k ↦ by
        dsimp only [seq]; rw [Function.iterate_succ_apply']; exact hΨ_eq (wseq k) (hΨ_mem _ _)
    rw [heq_k] at hlim1; exact tendsto_nhds_unique hlim1 hlim2
  have hwStar_eq : wStar = T (α * wStar + β * vStar) := by
    have hlim2 : Tendsto (fun k ↦ T (α * wseq k + β * (seq k).1)) atTop
        (𝓝 (T (α * wStar + β * vStar))) :=
      (hT_cont (α * wStar + β * vStar) (hconv_Icc _ _ hwStar_mem hvStar_mem)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((tendsto_const_nhds.mul hwStar_lim).add (tendsto_const_nhds.mul hvStar_lim))
          (Eventually.of_forall fun k ↦ hconv_Icc _ _ (hΨ_mem _ _) (seq k).2))
    have heq_k : wseq = fun k ↦ T (α * wseq k + β * (seq k).1) :=
      funext fun k ↦ hΨ_eq (seq k).1 (seq k).2
    exact tendsto_nhds_unique (heq_k ▸ hwStar_lim) hlim2
  let y : Fin r → ℝ := fun a ↦ if s a = true then wStar else vStar
  have hMy : ∀ a : Fin r, (Mbar *ᵥ y) a = if s a = true then α * wStar + β * vStar
      else α * vStar + β * wStar := fun a ↦ by
    rw [show (Mbar *ᵥ y) a = (∑ b ∈ Finset.univ.filter (fun b ↦ s b = s a), Mbar a b * y b) +
        (∑ b ∈ Finset.univ.filter (fun b ↦ s b ≠ s a), Mbar a b * y b) from
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun b ↦ s b = s a) _).symm]
    have h1 : (∑ b ∈ Finset.univ.filter (fun b ↦ s b = s a), Mbar a b * y b) =
        α * (if s a = true then wStar else vStar) := by
      rw [Finset.sum_congr rfl fun b hb ↦ by rw [show y b = if s a = true then wStar else vStar
        from by simp [y, (Finset.mem_filter.mp hb).2]], ← Finset.sum_mul, hM_same a]
    have h2 : (∑ b ∈ Finset.univ.filter (fun b ↦ s b ≠ s a), Mbar a b * y b) =
        β * (if s a = true then vStar else wStar) := by
      rw [Finset.sum_congr rfl fun b hb ↦ by
        have hne := (Finset.mem_filter.mp hb).2
        have hsb : y b = if s a = true then vStar else wStar := by
          dsimp only [y]; revert hne; cases s a <;> cases s b <;> simp
        rw [hsb], ← Finset.sum_mul, hM_diff a]
    rw [h1, h2]; split_ifs <;> rfl
  let z : Fin r → EuclideanSpace ℝ (Fin n) :=
    fun a ↦ S (if s a = true then α * wStar + β * vStar else α * vStar + β * wStar)
  have hz_eq : ∀ a : Fin r, z a = S ((Mbar *ᵥ y) a) := fun a ↦ by simp only [z, hMy a]
  have hMu_mem : ∀ a : Fin r, (Mbar *ᵥ y) a ∈ Set.Icc yMin yMax := fun a ↦ by
    rw [hMy a]; split_ifs
    · exact hconv_Icc _ _ hwStar_mem hvStar_mem
    · exact hconv_Icc _ _ hvStar_mem hwStar_mem
  have hout_z : ∀ a : Fin r, P.out (z a) = y a := fun a ↦ by
    rw [hz_eq a]; change T ((Mbar *ᵥ y) a) = y a; rw [hMy a]; dsimp [y]
    split_ifs <;> [exact hwStar_eq.symm; exact hvStar_eq.symm]
  have hz_net : IsNetworkEquilibrium P Mbar z := by
    refine funext fun a ↦ ?_
    have hMz : (Mbar *ᵥ fun b ↦ P.out (z b)) a = (Mbar *ᵥ y) a := by
      simp [Matrix.mulVec, dotProduct, hout_z]
    dsimp only [networkSisoVf, Pi.zero_apply]
    rw [hz_eq a, hMz]
    exact hS ((Mbar *ᵥ y) a) (hMu_mem a)
  have hz_diff : ∃ a b : Fin r, z a ≠ z b := by
    obtain ⟨a, ha⟩ := hs_true; obtain ⟨b, hb⟩ := hs_false
    refine ⟨a, b, fun hzab ↦ ?_⟩
    have hout_eq := congrArg P.out hzab
    rw [hout_z a, hout_z b] at hout_eq; simp [y, ha, hb] at hout_eq
    linarith
  exact ⟨wStar, hwStar_mem, vStar, hvStar_mem, hw_lt, by linarith, hwStar_eq, hvStar_eq,
    hz_net, hout_z, hz_diff⟩

/-! ### 2. Linear $\mathcal{L}_2$ Gain and Network Small-Gain Local Exponential Stability -/

/-- A linear SISO triple `(A, b, C)` has finite $\mathcal{L}_2$ gain `q ≥ 0` if every zero-initial
state trajectory `z' = A z + u • b` with continuous `u` on `[0, T]` (`T ≥ 0`) satisfies
`∫ t in 0..T, (C (z t)) ^ 2 ≤ q ^ 2 * ∫ t in 0..T, u t ^ 2`. -/
@[expose] def HasLinearL2Gain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (b : E) (C : E →L[ℝ] ℝ) (q : ℝ) : Prop :=
  0 ≤ q ∧ ∀ (T : ℝ) (u : ℝ → ℝ) (z : ℝ → E),
    0 ≤ T → ContinuousOn u (Set.Icc 0 T) → z 0 = 0 →
    (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt z (A (z t) + u t • b) (Set.Icc 0 T) t) →
    ∫ t in (0 : ℝ)..T, (C (z t)) ^ 2 ≤ q ^ 2 * ∫ t in (0 : ℝ)..T, u t ^ 2

/-- Characterization of `PaperLib.Dynamics.HasLinearL2Gain`. -/
@[grind =]
theorem hasLinearL2Gain_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E →L[ℝ] E} {b : E} {C : E →L[ℝ] ℝ} {q : ℝ} :
    HasLinearL2Gain A b C q ↔
      0 ≤ q ∧ ∀ (T : ℝ) (u : ℝ → ℝ) (z : ℝ → E),
        0 ≤ T → ContinuousOn u (Set.Icc 0 T) → z 0 = 0 →
        (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt z (A (z t) + u t • b) (Set.Icc 0 T) t) →
        ∫ t in (0 : ℝ)..T, (C (z t)) ^ 2 ≤ q ^ 2 * ∫ t in (0 : ℝ)..T, u t ^ 2 := Iff.rfl

private lemma integral_congr_Ioc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) {f g : ℝ → E} (h : ∀ x ∈ Set.Ioc a b, f x = g x) :
    ∫ x in a..b, f x = ∫ x in a..b, g x :=
  intervalIntegral.integral_congr_ae_restrict
    (ae_restrict_of_forall_mem measurableSet_uIoc fun x hx ↦ h x (Set.uIoc_of_le hab ▸ hx))

private lemma intervalIntegrable_of_eqOn_Ioc {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} (hab : a ≤ b) {f g : ℝ → E} (hf : IntervalIntegrable f volume a b)
    (h : ∀ x ∈ Set.Ioc a b, f x = g x) :
    IntervalIntegrable g volume a b :=
  hf.congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc fun x hx ↦
    h x (Set.uIoc_of_le hab ▸ hx))

private lemma integral_exp_neg_sub_le {a b c : ℝ} (hc : 0 < c) :
    ∫ s in a..b, Real.exp (-c * (b - s)) ≤ 1 / c := by
  let F : ℝ → ℝ := fun s ↦ (1 / c) * Real.exp (-c * (b - s))
  have hFd : ∀ s ∈ Set.uIcc a b, HasDerivAt F (Real.exp (-c * (b - s))) s := fun s _ ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ -c * (b - r)) c s := by
      simpa using ((hasDerivAt_const s b).sub (hasDerivAt_id s)).const_mul (-c)
    exact (hlin.exp.const_mul (1 / c)).congr_deriv (by field_simp [hc.ne'])
  have hcont : Continuous (fun s : ℝ ↦ Real.exp (-c * (b - s))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd (hcont.intervalIntegrable a b)]
  dsimp only [F]; rw [sub_self, mul_zero, Real.exp_zero, mul_one]
  linarith [show 0 ≤ (1 / c) * Real.exp (-c * (b - a)) by positivity]

private lemma sq_intervalIntegral_le_mul_sq_intervalIntegral {a b : ℝ} (hab : a ≤ b)
    {f g : ℝ → ℝ} (hf2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume a b)
    (hfg : IntervalIntegrable (fun x ↦ f x * g x) volume a b)
    (hg2 : IntervalIntegrable (fun x ↦ g x ^ 2) volume a b) :
    (∫ x in a..b, f x * g x) ^ 2 ≤ (∫ x in a..b, f x ^ 2) * (∫ x in a..b, g x ^ 2) := by
  set I₁ : ℝ := ∫ x in a..b, f x ^ 2; set I₁₂ : ℝ := ∫ x in a..b, f x * g x
  set I₂ : ℝ := ∫ x in a..b, g x ^ 2
  have hI₁_nn : 0 ≤ I₁ := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hquad : ∀ r : ℝ, 0 ≤ r ^ 2 * I₁ - 2 * r * I₁₂ + I₂ := fun r ↦ by
    have hnn : 0 ≤ ∫ x in a..b, (r * f x - g x) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hexp : (fun x : ℝ ↦ (r * f x - g x) ^ 2) =
        fun x ↦ r ^ 2 * f x ^ 2 - 2 * r * (f x * g x) + g x ^ 2 := by ext x; ring
    rwa [hexp, intervalIntegral.integral_add
      ((hf2.const_mul (r ^ 2)).sub (hfg.const_mul (2 * r))) hg2,
      intervalIntegral.integral_sub (hf2.const_mul (r ^ 2)) (hfg.const_mul (2 * r)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
  rcases hI₁_nn.eq_or_lt with hI₁_zero | hI₁_pos
  · by_cases h12 : I₁₂ = 0
    · simp [← hI₁_zero, h12]
    · exfalso; have hq := hquad ((I₂ + 1) / (2 * I₁₂))
      rw [← hI₁_zero, mul_zero, zero_sub] at hq
      linarith [show 2 * ((I₂ + 1) / (2 * I₁₂)) * I₁₂ = I₂ + 1 by field_simp [h12]]
  · have hq := hquad (I₁₂ / I₁)
    have hsimp : (I₁₂ / I₁) ^ 2 * I₁ - 2 * (I₁₂ / I₁) * I₁₂ + I₂ = I₂ - I₁₂ ^ 2 / I₁ := by
      field_simp [hI₁_pos.ne']; ring
    rwa [hsimp, sub_nonneg, div_le_iff₀ hI₁_pos, mul_comm I₂ I₁] at hq

private lemma continuousOn_intervalIntegral_prod {T : ℝ} (hT : 0 ≤ T) {H : ℝ → ℝ → ℝ}
    (hH : ContinuousOn (Function.uncurry H) (Set.Icc 0 T ×ˢ Set.Icc 0 T)) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, H t s) (Set.Icc 0 T) := by
  have hbox_comp : IsCompact (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hbox_comp.exists_bound_of_continuousOn hH
  set M : ℝ := max M₀ 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have huc := hbox_comp.uniformContinuousOn_of_continuous hH
  rw [Metric.continuousOn_iff]; intro t₁ ht₁ ε hε
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ :=
    Metric.uniformContinuousOn_iff.mp huc (ε / (2 * (T + 1))) (by positivity)
  refine ⟨min δ₁ (ε / (2 * M)), lt_min hδ₁ (by positivity), fun t₂ ht₂ ht_dist ↦ ?_⟩
  rw [Real.dist_eq] at ht_dist ⊢
  have hH1 : ContinuousOn (fun s ↦ H t₁ s) (Set.Icc 0 T) :=
    hH.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs ↦ ⟨ht₁, hs⟩)
  have hH2 : ContinuousOn (fun s ↦ H t₂ s) (Set.Icc 0 T) :=
    hH.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs ↦ ⟨ht₂, hs⟩)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hH1.mono (Set.Icc_subset_Icc_right ht₁.2)).intervalIntegrable_of_Icc ht₁.1)
    ((hH1.mono (Set.uIcc_subset_Icc ht₁ ht₂)).intervalIntegrable)
  have hdiff_eq : (∫ s in (0 : ℝ)..t₂, H t₂ s) - (∫ s in (0 : ℝ)..t₁, H t₁ s) =
      (∫ s in (0 : ℝ)..t₂, (H t₂ s - H t₁ s)) + ∫ s in t₁..t₂, H t₁ s := by
    rw [intervalIntegral.integral_sub
      ((hH2.mono (Set.Icc_subset_Icc_right ht₂.2)).intervalIntegrable_of_Icc ht₂.1)
      ((hH1.mono (Set.Icc_subset_Icc_right ht₂.2)).intervalIntegrable_of_Icc ht₂.1), ← hsplit]
    ring
  have hpart1 : ‖∫ s in (0 : ℝ)..t₂, (H t₂ s - H t₁ s)‖ ≤ (ε / (2 * (T + 1))) * |t₂ - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    rw [Set.uIoc_of_le ht₂.1] at hs; have hs_Icc : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans ht₂.2⟩
    have hpd : dist (t₂, s) (t₁, s) < δ₁ := by
      rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _)]
      exact ht_dist.trans_le (min_le_left _ _)
    simpa [Real.dist_eq] using (hδ₁_spec (t₂, s) ⟨ht₂, hs_Icc⟩ (t₁, s) ⟨ht₁, hs_Icc⟩ hpd).le
  have hpart1_lt : ‖∫ s in (0 : ℝ)..t₂, (H t₂ s - H t₁ s)‖ < ε / 2 := by
    have habs : |t₂ - 0| ≤ T := by rw [sub_zero, abs_of_nonneg ht₂.1]; exact ht₂.2
    have h1 : (ε / (2 * (T + 1))) * |t₂ - 0| ≤ (ε / (2 * (T + 1))) * T :=
      mul_le_mul_of_nonneg_left habs (by positivity)
    have h2 : (ε / (2 * (T + 1))) * T < ε / 2 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]; nlinarith
    exact (hpart1.trans h1).trans_lt h2
  have hpart2_lt : ‖∫ s in t₁..t₂, H t₁ s‖ < ε / 2 := by
    have h2 : ‖∫ s in t₁..t₂, H t₁ s‖ ≤ M * |t₂ - t₁| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
        (hM₀ (t₁, s) ⟨ht₁, (Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ht₁ ht₂)) hs⟩).trans
          (le_max_left M₀ 1)
    calc ‖∫ s in t₁..t₂, H t₁ s‖ ≤ M * |t₂ - t₁| := h2
      _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left (ht_dist.trans_le (min_le_right _ _)) hM
      _ = ε / 2 := by field_simp [hM.ne']
  rw [← Real.norm_eq_abs, hdiff_eq]
  linarith [(norm_add_le _ _).trans_lt (add_lt_add hpart1_lt hpart2_lt)]

private lemma intervalIntegral_triangle_swap {T : ℝ} (hT : 0 ≤ T) {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Set.Icc 0 T ×ˢ Set.Icc 0 T)) :
    (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, G t s) =
      ∫ s in (0 : ℝ)..T, ∫ t in s..T, G t s := by
  let F : ℝ → ℝ → ℝ := fun t s ↦ if s ≤ t then G t s else 0
  have hF_eq : Function.uncurry F = {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (Function.uncurry G) := by
    ext ⟨t, s⟩; simp [F, Set.indicator_apply]
  have hbox_comp : IsCompact (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hbox_comp.exists_bound_of_continuousOn hG
  have hG_int : IntegrableOn (Function.uncurry G) (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
    IntegrableOn.of_bound hbox_comp.measure_lt_top
      (hG.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)) M
      (ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Icc) hM)
  have hF_int : IntegrableOn (Function.uncurry F) (Set.uIoc 0 T ×ˢ Set.uIoc 0 T) := by
    rw [hF_eq]; refine (hG_int.indicator (measurableSet_le measurable_snd measurable_fst)).mono_set
      (by
        rw [Set.uIoc_of_le hT]
        exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hswap := MeasureTheory.intervalIntegral_intervalIntegral_swap hF_int
  have hlhs : ∀ t ∈ Set.Icc (0 : ℝ) T, (∫ s in (0 : ℝ)..T, F t s) = ∫ s in (0 : ℝ)..t, G t s := by
    intro t ht
    have hGt : ContinuousOn (fun s ↦ G t s) (Set.Icc 0 T) :=
      hG.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs ↦ ⟨ht, hs⟩)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_eqOn_Ioc (g := fun s ↦ F t s) ht.1
        ((hGt.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
        (fun s hs ↦ by simp [F, hs.2]))
      (intervalIntegrable_of_eqOn_Ioc (g := fun s ↦ F t s) ht.2
        (intervalIntegrable_const (c := (0 : ℝ))) (fun s hs ↦ by simp [F, not_le.mpr hs.1]))
    have h1 : (∫ s in (0 : ℝ)..t, F t s) = ∫ s in (0 : ℝ)..t, G t s :=
      integral_congr_Ioc ht.1 (fun s hs ↦ by simp [F, hs.2])
    have h2 : (∫ s in t..T, F t s) = 0 := by
      simpa using integral_congr_Ioc ht.2 (f := fun s ↦ F t s) (g := fun _ ↦ (0 : ℝ))
        (fun s hs ↦ by simp [F, not_le.mpr hs.1])
    linarith
  have hrhs : ∀ s ∈ Set.Icc (0 : ℝ) T, (∫ t in (0 : ℝ)..T, F t s) = ∫ t in s..T, G t s := by
    intro s hs
    have hGs : ContinuousOn (fun t ↦ G t s) (Set.Icc 0 T) :=
      hG.comp (continuousOn_id.prodMk continuousOn_const) (fun t ht ↦ ⟨ht, hs⟩)
    have h0_ae : (fun t ↦ F t s) =ᵐ[volume.restrict (Set.uIoc 0 s)] fun _ ↦ (0 : ℝ) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [Measure.ae_ne volume s] with t hne htu
      rw [Set.uIoc_of_le hs.1] at htu; simp [F, not_le.mpr (lt_of_le_of_ne htu.2 hne)]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_const (c := (0 : ℝ))).congr_ae h0_ae.symm)
      (intervalIntegrable_of_eqOn_Ioc (g := fun t ↦ F t s) hs.2
        ((hGs.mono (Set.Icc_subset_Icc_left hs.1)).intervalIntegrable_of_Icc hs.2)
        (fun t ht ↦ by simp [F, ht.1.le]))
    have h1 : (∫ t in (0 : ℝ)..s, F t s) = 0 := by
      simpa using intervalIntegral.integral_congr_ae_restrict h0_ae
    have h2 : (∫ t in s..T, F t s) = ∫ t in s..T, G t s :=
      integral_congr_Ioc hs.2 (fun t ht ↦ by simp [F, ht.1.le])
    linarith
  rwa [integral_congr_Ioc hT (fun t ht ↦ hlhs t (Set.Ioc_subset_Icc_self ht)),
    integral_congr_Ioc hT (fun s hs ↦ hrhs s (Set.Ioc_subset_Icc_self hs))] at hswap

private lemma intervalIntegral_sq_convolution_le {T : ℝ} (hT : 0 ≤ T) {k v : ℝ → ℝ}
    (hk_cont : ContinuousOn k (Set.Icc 0 T)) (hk_nn : ∀ τ ∈ Set.Icc (0 : ℝ) T, 0 ≤ k τ)
    (hv_cont : ContinuousOn v (Set.Icc 0 T)) :
    ∫ t in (0 : ℝ)..T, (∫ s in (0 : ℝ)..t, k (t - s) * v s) ^ 2 ≤
      (∫ τ in (0 : ℝ)..T, k τ) ^ 2 * ∫ s in (0 : ℝ)..T, v s ^ 2 := by
  set K₁ : ℝ := ∫ τ in (0 : ℝ)..T, k τ
  have hK₁_nn : 0 ≤ K₁ := intervalIntegral.integral_nonneg hT hk_nn
  have hk_int : IntervalIntegrable k volume 0 T := hk_cont.intervalIntegrable_of_Icc hT
  let H₁ : ℝ → ℝ → ℝ := fun t s ↦ k (max (t - s) 0) * v s
  let H₂ : ℝ → ℝ → ℝ := fun t s ↦ k (max (t - s) 0) * v s ^ 2
  have hk_max_cont : ContinuousOn (fun p : ℝ × ℝ ↦ k (max (p.1 - p.2) 0))
      (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
    hk_cont.comp ((continuousOn_fst.sub continuousOn_snd).sup continuousOn_const)
      (fun p hp ↦ ⟨le_max_right _ _, max_le (by linarith [hp.1.2, hp.2.1]) hT⟩)
  have hv_snd : ContinuousOn (fun p : ℝ × ℝ ↦ v p.2) (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
    hv_cont.comp continuousOn_snd (fun _ hp ↦ hp.2)
  have hH₁_cont : ContinuousOn (Function.uncurry H₁) (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
    hk_max_cont.mul hv_snd
  have hH₂_cont : ContinuousOn (Function.uncurry H₂) (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
    hk_max_cont.mul (hv_snd.pow 2)
  have hI₁_eq : ∀ t ∈ Set.Icc (0 : ℝ) T,
      (∫ s in (0 : ℝ)..t, H₁ t s) = ∫ s in (0 : ℝ)..t, k (t - s) * v s := fun t ht ↦
    integral_congr_Ioc ht.1 (fun s hs ↦ by simp [H₁, max_eq_left (sub_nonneg.mpr hs.2)])
  have hI₂_eq : ∀ t ∈ Set.Icc (0 : ℝ) T,
      (∫ s in (0 : ℝ)..t, H₂ t s) = ∫ s in (0 : ℝ)..t, k (t - s) * v s ^ 2 := fun t ht ↦
    integral_congr_Ioc ht.1 (fun s hs ↦ by simp [H₂, max_eq_left (sub_nonneg.mpr hs.2)])
  have hinner_le : ∀ t ∈ Set.Icc (0 : ℝ) T,
      (∫ s in (0 : ℝ)..t, H₁ t s) ^ 2 ≤ K₁ * ∫ s in (0 : ℝ)..t, H₂ t s := by
    intro t ht; rw [hI₁_eq t ht, hI₂_eq t ht]
    have hkt_cont : ContinuousOn (fun s ↦ k (t - s)) (Set.Icc 0 t) :=
      hk_cont.comp (continuousOn_const.sub continuousOn_id)
        fun s hs ↦ ⟨sub_nonneg.mpr hs.2, (sub_le_self t hs.1).trans ht.2⟩
    have hvt_cont : ContinuousOn v (Set.Icc 0 t) := hv_cont.mono (Set.Icc_subset_Icc_right ht.2)
    let f : ℝ → ℝ := fun s ↦ Real.sqrt (k (t - s))
    let g : ℝ → ℝ := fun s ↦ Real.sqrt (k (t - s)) * v s
    have hcs := sq_intervalIntegral_le_mul_sq_intervalIntegral ht.1
      ((hkt_cont.sqrt.pow 2).intervalIntegrable_of_Icc ht.1)
      ((hkt_cont.sqrt.mul (hkt_cont.sqrt.mul hvt_cont)).intervalIntegrable_of_Icc ht.1)
      (((hkt_cont.sqrt.mul hvt_cont).pow 2).intervalIntegrable_of_Icc ht.1)
    change (∫ s in (0 : ℝ)..t, f s * g s) ^ 2 ≤
      (∫ s in (0 : ℝ)..t, f s ^ 2) * ∫ s in (0 : ℝ)..t, g s ^ 2 at hcs
    have hfg_eq : (∫ s in (0 : ℝ)..t, f s * g s) = ∫ s in (0 : ℝ)..t, k (t - s) * v s :=
      integral_congr_Ioc ht.1 fun s hs ↦ by
        simp only [f, g]; rw [← mul_assoc, Real.mul_self_sqrt
          (hk_nn (t - s) ⟨sub_nonneg.mpr hs.2, (sub_le_self t hs.1.le).trans ht.2⟩)]
    have hf2_eq : (∫ s in (0 : ℝ)..t, f s ^ 2) = ∫ s in (0 : ℝ)..t, k (t - s) :=
      integral_congr_Ioc ht.1 fun s hs ↦ Real.sq_sqrt
        (hk_nn (t - s) ⟨sub_nonneg.mpr hs.2, (sub_le_self t hs.1.le).trans ht.2⟩)
    have hg2_eq : (∫ s in (0 : ℝ)..t, g s ^ 2) = ∫ s in (0 : ℝ)..t, k (t - s) * v s ^ 2 :=
      integral_congr_Ioc ht.1 fun s hs ↦ by
        simp only [g, mul_pow, Real.sq_sqrt
          (hk_nn (t - s) ⟨sub_nonneg.mpr hs.2, (sub_le_self t hs.1.le).trans ht.2⟩)]
    have hkt_le : ∫ s in (0 : ℝ)..t, k (t - s) ≤ K₁ := by
      rw [intervalIntegral.integral_comp_sub_left k t, sub_self, sub_zero]
      exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦
          hk_nn τ (Set.Ioc_subset_Icc_self hτ)) hk_int
    have hg2_nn : 0 ≤ ∫ s in (0 : ℝ)..t, k (t - s) * v s ^ 2 :=
      intervalIntegral.integral_nonneg (μ := volume) ht.1 fun s hs ↦
        mul_nonneg (hk_nn (t - s) ⟨sub_nonneg.mpr hs.2, (sub_le_self t hs.1).trans ht.2⟩)
          (sq_nonneg _)
    rw [hfg_eq, hf2_eq, hg2_eq] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hkt_le hg2_nn)
  have houter_mono := intervalIntegral.integral_mono_on (μ := volume) hT
    (((continuousOn_intervalIntegral_prod hT hH₁_cont).pow 2).intervalIntegrable_of_Icc hT)
    (((continuousOn_intervalIntegral_prod hT hH₂_cont).const_mul K₁).intervalIntegrable_of_Icc hT)
    hinner_le
  have hlhs_eq : (∫ t in (0 : ℝ)..T, (∫ s in (0 : ℝ)..t, k (t - s) * v s) ^ 2) =
      ∫ t in (0 : ℝ)..T, (∫ s in (0 : ℝ)..t, H₁ t s) ^ 2 :=
    integral_congr_Ioc hT fun t ht ↦ by rw [hI₁_eq t (Set.Ioc_subset_Icc_self ht)]
  rw [hlhs_eq]; refine houter_mono.trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral_triangle_swap hT hH₂_cont]
  have hs_le : ∀ s ∈ Set.Icc (0 : ℝ) T, (∫ t in s..T, H₂ t s) ≤ K₁ * v s ^ 2 := by
    intro s hs
    have hcongr : (∫ t in s..T, H₂ t s) = (∫ t in s..T, k (t - s)) * v s ^ 2 := by
      rw [← intervalIntegral.integral_mul_const]
      exact integral_congr_Ioc hs.2 (fun t ht ↦ by simp [H₂, max_eq_left (sub_nonneg.mpr ht.1.le)])
    have hk_sub_le : ∫ t in s..T, k (t - s) ≤ K₁ := by
      rw [intervalIntegral.integral_comp_sub_right k s, sub_self]
      exact intervalIntegral.integral_mono_interval le_rfl (sub_nonneg.mpr hs.2)
        (sub_le_self T hs.1)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦
          hk_nn τ (Set.Ioc_subset_Icc_self hτ)) hk_int
    rw [hcongr]; exact mul_le_mul_of_nonneg_right hk_sub_le (sq_nonneg _)
  have hint_swap : IntervalIntegrable (fun s ↦ ∫ t in s..T, H₂ t s) volume 0 T := by
    have hfull_cont : ContinuousOn (fun s ↦ ∫ t in (0 : ℝ)..T, H₂ t s) (Set.Icc 0 T) := by
      rw [Metric.continuousOn_iff]; intro s₁ hs₁ ε hε
      obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.uniformContinuousOn_iff.mp
        ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hH₂_cont)
        (ε / (T + 1)) (by positivity)
      refine ⟨δ₁, hδ₁, fun s₂ hs₂ hs_dist ↦ ?_⟩
      have hi1 : IntervalIntegrable (fun t ↦ H₂ t s₁) volume 0 T :=
        (hH₂_cont.comp (continuousOn_id.prodMk continuousOn_const)
          (fun t ht ↦ ⟨ht, hs₁⟩)).intervalIntegrable_of_Icc hT
      have hi2 : IntervalIntegrable (fun t ↦ H₂ t s₂) volume 0 T :=
        (hH₂_cont.comp (continuousOn_id.prodMk continuousOn_const)
          (fun t ht ↦ ⟨ht, hs₂⟩)).intervalIntegrable_of_Icc hT
      rw [Real.dist_eq, ← Real.norm_eq_abs, ← intervalIntegral.integral_sub hi2 hi1]
      have hbound : ‖∫ t in (0 : ℝ)..T, (H₂ t s₂ - H₂ t s₁)‖ ≤ (ε / (T + 1)) * |T - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
        rw [Set.uIoc_of_le hT] at ht
        have hpd : dist (t, s₂) (t, s₁) < δ₁ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hs_dist
        simpa [Real.dist_eq] using (hδ₁_spec (t, s₂) ⟨Set.Ioc_subset_Icc_self ht, hs₂⟩
          (t, s₁) ⟨Set.Ioc_subset_Icc_self ht, hs₁⟩ hpd).le
      have habs : |T - 0| ≤ T := by rw [sub_zero, abs_of_nonneg hT]
      have h2 : (ε / (T + 1)) * T < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; linarith
      exact (hbound.trans (mul_le_mul_of_nonneg_left habs (by positivity))).trans_lt h2
    have hG_swap : ContinuousOn (Function.uncurry fun s t ↦ H₂ t s)
        (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
      hH₂_cont.comp (continuousOn_snd.prodMk continuousOn_fst) (fun p hp ↦ ⟨hp.2, hp.1⟩)
    refine intervalIntegrable_of_eqOn_Ioc hT
      ((hfull_cont.sub (continuousOn_intervalIntegral_prod hT hG_swap)).intervalIntegrable_of_Icc
        hT) fun s hs ↦ ?_
    have hs_Icc := Set.Ioc_subset_Icc_self hs
    have hGs : ContinuousOn (fun t ↦ H₂ t s) (Set.Icc 0 T) :=
      hH₂_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun t ht ↦ ⟨ht, hs_Icc⟩)
    exact sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hGs.mono (Set.Icc_subset_Icc_right hs_Icc.2)).intervalIntegrable_of_Icc hs_Icc.1)
      ((hGs.mono (Set.Icc_subset_Icc_left hs_Icc.1)).intervalIntegrable_of_Icc hs_Icc.2)).symm
  have hfinal := intervalIntegral.integral_mono_on (μ := volume) hT hint_swap
    (((hv_cont.pow 2).const_mul K₁).intervalIntegrable_of_Icc hT) hs_le
  rw [intervalIntegral.integral_const_mul] at hfinal
  calc K₁ * (∫ s in (0 : ℝ)..T, ∫ t in s..T, H₂ t s)
      ≤ K₁ * (K₁ * ∫ s in (0 : ℝ)..T, v s ^ 2) := mul_le_mul_of_nonneg_left hfinal hK₁_nn
    _ = K₁ ^ 2 * ∫ s in (0 : ℝ)..T, v s ^ 2 := by ring

private lemma variationOfConstants_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A : E →L[ℝ] E} {g z : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (hg_cont : ContinuousOn g (Set.Icc 0 T))
    (hz_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt z (A (z t) + g t) (Set.Icc 0 T) t) :
    ∀ t ∈ Set.Icc 0 T,
      z t = exp (t • A) (z 0) + ∫ s in (0 : ℝ)..t, exp ((t - s) • A) (g s) := by
  have hz_cont : ContinuousOn z (Set.Icc 0 T) := fun t ht ↦ (hz_deriv t ht).continuousWithinAt
  have hftc_sub : ∀ t ∈ Set.Icc 0 T, ∫ s in (0 : ℝ)..t, (A (z s) + g s) = z t - z 0 := fun t ht ↦
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
      (hz_cont.mono (Set.Icc_subset_Icc_right ht.2))
      (fun s hs ↦ ((hz_deriv s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))).hasDerivWithinAt)
      ((((A.continuous.comp_continuousOn hz_cont).add hg_cont).mono
        (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
  let gExt : ℝ → E := fun t ↦ if t ≤ T then g t else - A (z T)
  let zExt : ℝ → E := fun t ↦ z (min t T)
  have hzExt_le : ∀ t ≤ T, zExt t = z t := fun t ht ↦ by simp [zExt, min_eq_left ht]
  have hzExt_ge : ∀ t ≥ T, zExt t = z T := fun t ht ↦ by simp [zExt, min_eq_right ht]
  have hsol : ODE.IsLinearCaratheodorySolFrom A gExt 0 zExt := by
    rw [ODE.isLinearCaratheodorySolFrom_iff]
    refine ⟨hz_cont.comp (continuous_id.min continuous_const).continuousOn
      (fun t ht ↦ ⟨le_min ht hT, min_le_right t T⟩), fun T' hT' ↦ ?_⟩
    have hgExt_int : IntervalIntegrable gExt volume 0 T' := by
      rcases le_total T' T with hle | hge
      · exact intervalIntegrable_of_eqOn_Ioc hT'.le
          ((hg_cont.mono (Set.Icc_subset_Icc_right hle)).intervalIntegrable_of_Icc hT'.le)
          (fun s hs ↦ by simp [gExt, hs.2.trans hle])
      · exact (intervalIntegrable_of_eqOn_Ioc hT (hg_cont.intervalIntegrable_of_Icc hT)
          (fun s hs ↦ by simp [gExt, hs.2])).trans
          (intervalIntegrable_of_eqOn_Ioc hge (intervalIntegrable_const (c := - A (z T)))
            (fun s hs ↦ by simp [gExt, not_le.mpr hs.1]))
    refine ⟨hgExt_int, fun t ht ↦ ?_⟩; rw [hzExt_le 0 hT]
    rcases le_total t T with hle | hge
    · rw [hzExt_le t hle, integral_congr_Ioc ht.1 (g := fun s ↦ A (z s) + g s)
        (fun s hs ↦ by rw [hzExt_le s (hs.2.trans hle)]; simp [gExt, hs.2.trans hle]),
        hftc_sub t ⟨ht.1, hle⟩]; abel
    · have hzExt_cont : ContinuousOn zExt (Set.Icc 0 t) :=
        hz_cont.comp (continuous_id.min continuous_const).continuousOn
          (fun s hs ↦ ⟨le_min hs.1 hT, min_le_right s T⟩)
      have hint_rhs : IntervalIntegrable (fun s ↦ A (zExt s) + gExt s) volume 0 t :=
        ((A.continuous.comp_continuousOn hzExt_cont).intervalIntegrable_of_Icc ht.1).add
          (hgExt_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
            (Set.mem_uIcc_of_le ht.1 ht.2)))
      have hc1 : (∫ s in (0 : ℝ)..T, (A (zExt s) + gExt s)) =
          ∫ s in (0 : ℝ)..T, (A (z s) + g s) :=
        integral_congr_Ioc hT fun s hs ↦ by rw [hzExt_le s hs.2]; simp [gExt, hs.2]
      have hc2 : (∫ s in T..t, (A (zExt s) + gExt s)) = 0 := by
        simpa using integral_congr_Ioc hge (f := fun s ↦ A (zExt s) + gExt s)
          (g := fun _ ↦ (0 : E))
          (fun s hs ↦ by rw [hzExt_ge s hs.1.le]; simp [gExt, not_le.mpr hs.1])
      rw [hzExt_ge t hge, ← intervalIntegral.integral_add_adjacent_intervals
        (hint_rhs.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hT hge)))
        (hint_rhs.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hT hge) Set.right_mem_uIcc)),
        hc1, hc2, hftc_sub T ⟨hT, le_rfl⟩]; simp
  intro t ht
  have hvoc := hsol.eq_variationOfConstants ht.1
  rw [hzExt_le t ht.2, hzExt_le 0 hT, sub_zero] at hvoc
  exact hvoc.trans (congrArg _ (integral_congr_Ioc ht.1 fun s hs ↦ by simp [gExt, hs.2.trans ht.2]))

/-- **Exact $\mathcal{L}_2$ gain for Hurwitz linear SISO systems with constant-sign impulse
response**: `HasLinearL2Gain A b C |C (e.symm b)|` when `A` is Hurwitz stable with
`(e : E →L[ℝ] E) = A` and `τ ↦ C (exp (τ • A) b)` has constant sign on `[0, ∞)`. -/
theorem hasLinearL2Gain_of_constantSign_impulse
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A : E →L[ℝ] E} (hA : A.IsHurwitzStable) (e : E ≃L[ℝ] E) (he : (e : E →L[ℝ] E) = A)
    (b : E) (C : E →L[ℝ] ℝ)
    (hsign : (∀ τ ≥ (0 : ℝ), 0 ≤ C (exp (τ • A) b)) ∨
      (∀ τ ≥ (0 : ℝ), C (exp (τ • A) b) ≤ 0)) :
    HasLinearL2Gain A b C |C (e.symm b)| := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine ⟨abs_nonneg _, fun T u z hT hu hz0 hz ↦ ?_⟩
  let h : ℝ → ℝ := fun τ ↦ C (exp (τ • A) b)
  have hh_cont : Continuous h :=
    C.continuous.comp ((differentiable_exp_smul_const ℝ A).continuous.clm_apply continuous_const)
  have hF_mono : MonotoneOn (fun R : ℝ ↦ ∫ τ in (0 : ℝ)..R, |h τ|) (Set.Ici 0) :=
    fun R₁ _ R₂ _ hR₁₂ ↦ by
      have hnn : 0 ≤ ∫ τ in R₁..R₂, |h τ| :=
        intervalIntegral.integral_nonneg (μ := volume) hR₁₂ fun _ _ ↦ abs_nonneg _
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (hh_cont.abs.intervalIntegrable (μ := volume) 0 R₁)
        (hh_cont.abs.intervalIntegrable (μ := volume) R₁ R₂)]
  have hF_eq : ∀ R ≥ (0 : ℝ),
      (∫ τ in (0 : ℝ)..R, |h τ|) = |C (exp (R • A) (e.symm b)) - C (e.symm b)| := by
    intro R hR
    have hb_eq : A (e.symm b) = b := by rw [← he]; exact e.apply_symm_apply b
    have hduh := ContinuousLinearMap.exp_smul_apply_sub_eq_intervalIntegral A R (e.symm b)
    rw [hb_eq] at hduh
    have hint_exp : IntervalIntegrable (fun τ ↦ exp (τ • A) b) volume 0 R :=
      ((differentiable_exp_smul_const ℝ A).continuous.clm_apply
        continuous_const).intervalIntegrable (μ := volume) 0 R
    have hC_int : (∫ τ in (0 : ℝ)..R, h τ) = C (exp (R • A) (e.symm b)) - C (e.symm b) := by
      have hcomm := C.intervalIntegral_comp_comm hint_exp
      rw [← hduh, map_sub] at hcomm; exact hcomm
    rw [← hC_int]
    rcases hsign with hnonneg | hnonpos
    · rw [integral_congr_Ioc hR fun τ hτ ↦ abs_of_nonneg (hnonneg τ hτ.1.le),
        abs_of_nonneg (intervalIntegral.integral_nonneg hR fun τ hτ ↦ hnonneg τ hτ.1)]
    · have hc : (∫ τ in (0 : ℝ)..R, |h τ|) = - ∫ τ in (0 : ℝ)..R, h τ := by
        rw [← intervalIntegral.integral_neg]
        exact integral_congr_Ioc hR fun τ hτ ↦ abs_of_nonpos (hnonpos τ hτ.1.le)
      have hnn : 0 ≤ ∫ τ in (0 : ℝ)..R, -h τ :=
        intervalIntegral.integral_nonneg hR fun τ hτ ↦ neg_nonneg.mpr (hnonpos τ hτ.1)
      rw [intervalIntegral.integral_neg] at hnn; rw [hc, abs_of_nonpos (by linarith)]
  have htend_F : Tendsto (fun R : ℝ ↦ ∫ τ in (0 : ℝ)..R, |h τ|) atTop (𝓝 |C (e.symm b)|) := by
    obtain ⟨K, α, _, hα, hdecay⟩ := hA.exists_exp_decay
    have htend_exp : Tendsto (fun R : ℝ ↦ exp (R • A) (e.symm b)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (g := fun R : ℝ ↦ K * Real.exp (-α * R) * ‖e.symm b‖)
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (eventually_atTop.mpr ⟨0, fun R hR ↦ (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hdecay R hR) (norm_nonneg _))⟩) ?_
      have hexp : Tendsto (fun R : ℝ ↦ Real.exp (-α * R)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
      simpa [mul_zero, zero_mul] using (hexp.const_mul K).mul_const ‖e.symm b‖
    have h0 : Tendsto (fun R : ℝ ↦ |C (exp (R • A) (e.symm b)) - C (e.symm b)|)
        atTop (𝓝 |C 0 - C (e.symm b)|) :=
      ((C.continuous.sub continuous_const).abs).continuousAt.tendsto.comp htend_exp
    simp only [map_zero, zero_sub, abs_neg] at h0
    exact h0.congr' (eventually_atTop.mpr ⟨0, fun R hR ↦ (hF_eq R hR).symm⟩)
  have hFT_le : ∫ τ in (0 : ℝ)..T, |h τ| ≤ |C (e.symm b)| :=
    ge_of_tendsto htend_F
      (eventually_atTop.mpr ⟨T, fun R hTR ↦ hF_mono hT (hT.trans hTR) hTR⟩)
  have hu_vec : ContinuousOn (fun s ↦ u s • b) (Set.Icc 0 T) :=
    fun s hs ↦ (hu s hs).smul continuousWithinAt_const
  have hvoc := variationOfConstants_Icc hT hu_vec hz
  have hCz_eq : ∀ t ∈ Set.Icc (0 : ℝ) T, C (z t) = ∫ s in (0 : ℝ)..t, h (t - s) * u s := by
    intro t ht
    rw [hvoc t ht, hz0, map_zero, zero_add]
    have hint : IntervalIntegrable (fun s ↦ exp ((t - s) • A) (u s • b)) volume 0 t := by
      have h1 : ContinuousOn (fun s ↦ exp ((t - s) • A)) (Set.Icc 0 t) :=
        ((differentiable_exp_smul_const ℝ A).continuous.comp
          (continuous_const.sub continuous_id)).continuousOn
      exact (h1.clm_apply (hu_vec.mono (Set.Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc
        ht.1
    calc C (∫ s in (0 : ℝ)..t, exp ((t - s) • A) (u s • b))
        = ∫ s in (0 : ℝ)..t, C (exp ((t - s) • A) (u s • b)) :=
            (C.intervalIntegral_comp_comm hint).symm
      _ = ∫ s in (0 : ℝ)..t, h (t - s) * u s :=
          integral_congr_Ioc ht.1 fun s _ ↦ by simp [h, map_smul, smul_eq_mul, mul_comm]
  have hz_cont : ContinuousOn z (Set.Icc 0 T) := fun t ht ↦ (hz t ht).continuousWithinAt
  have hI_cont : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, |h (max (t - s) 0)| * |u s|)
      (Set.Icc 0 T) := by
    have hdiff : ContinuousOn (fun p : ℝ × ℝ ↦ max (p.1 - p.2) 0)
        (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
      ((continuous_fst.sub continuous_snd).max continuous_const).continuousOn
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ |h (max (p.1 - p.2) 0)|)
        (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
      hh_cont.abs.comp_continuousOn hdiff
    have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ |u p.2|) (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
      fun p hp ↦ (hu p.2 hp.2).abs.comp continuousWithinAt_snd (fun _ h ↦ h.2)
    exact continuousOn_intervalIntegral_prod hT (h1.mul h2)
  have hI_eq : ∀ t ∈ Set.Icc (0 : ℝ) T,
      (∫ s in (0 : ℝ)..t, |h (max (t - s) 0)| * |u s|) = ∫ s in (0 : ℝ)..t, |h (t - s)| * |u s| :=
    fun t ht ↦ integral_congr_Ioc ht.1 fun s hs ↦ by simp [max_eq_left (sub_nonneg.mpr hs.2)]
  have houter : (∫ t in (0 : ℝ)..T, (C (z t)) ^ 2) ≤
      ∫ t in (0 : ℝ)..T, (∫ s in (0 : ℝ)..t, |h (max (t - s) 0)| * |u s|) ^ 2 :=
    intervalIntegral.integral_mono_on hT
      (((C.continuous.comp_continuousOn hz_cont).pow 2).intervalIntegrable_of_Icc hT)
      ((hI_cont.pow 2).intervalIntegrable_of_Icc hT) fun t ht ↦ by
        rw [hI_eq t ht, hCz_eq t ht, ← sq_abs (∫ s in (0 : ℝ)..t, h (t - s) * u s)]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        exact (intervalIntegral.abs_integral_le_integral_abs ht.1).trans_eq
          (integral_congr_Ioc ht.1 fun s _ ↦ abs_mul _ _)
  have houter_eq : (∫ t in (0 : ℝ)..T, (∫ s in (0 : ℝ)..t, |h (max (t - s) 0)| * |u s|) ^ 2) =
      ∫ t in (0 : ℝ)..T, (∫ s in (0 : ℝ)..t, |h (t - s)| * |u s|) ^ 2 :=
    integral_congr_Ioc hT fun t ht ↦ by rw [hI_eq t (Set.Ioc_subset_Icc_self ht)]
  rw [houter_eq] at houter
  have hconv := intervalIntegral_sq_convolution_le hT
    hh_cont.abs.continuousOn (fun _ _ ↦ abs_nonneg _) hu.abs
  rw [integral_congr_Ioc hT fun s _ ↦ sq_abs (u s)] at hconv
  exact houter.trans (hconv.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (intervalIntegral.integral_nonneg hT fun _ _ ↦ abs_nonneg _) hFT_le 2)
    (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)))

/-- Cone-positive specialization of `Dynamics.hasLinearL2Gain_of_constantSign_impulse`. -/
theorem hasLinearL2Gain_of_cone_positive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A : E →L[ℝ] E} (hA : A.IsHurwitzStable) (e : E ≃L[ℝ] E) (he : (e : E →L[ℝ] E) = A)
    {b : E} {C : E →L[ℝ] ℝ} (KX : PointedCone ℝ E)
    (horb : ∀ τ ≥ (0 : ℝ), exp (τ • A) b ∈ KX)
    (hC : ∀ x ∈ KX, 0 ≤ C x) :
    HasLinearL2Gain A b C |C (e.symm b)| :=
  hasLinearL2Gain_of_constantSign_impulse hA e he b C
    (Or.inl fun τ hτ ↦ hC _ (horb τ hτ))

/-- Linearized coupled SISO network operator
`(DF δx)_i = A_i (δx_i) + (∑_j M_{i,j} C_j (δx_j)) • b_i`. -/
noncomputable def networkSisoFDeriv {n N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (A : Fin N → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (b : Fin N → EuclideanSpace ℝ (Fin n))
    (C : Fin N → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    (Fin N → EuclideanSpace ℝ (Fin n)) →L[ℝ] (Fin N → EuclideanSpace ℝ (Fin n)) :=
  ContinuousLinearMap.pi fun i ↦
    (A i).comp (ContinuousLinearMap.proj i) +
      (ContinuousLinearMap.toSpanSingleton ℝ (b i)).comp
        (∑ j : Fin N, (M i j) • ((C j).comp (ContinuousLinearMap.proj j)))

/-- Coordinatewise evaluation of `Dynamics.networkSisoFDeriv`. -/
@[simp, grind =]
theorem networkSisoFDeriv_apply {n N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (A : Fin N → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (b : Fin N → EuclideanSpace ℝ (Fin n))
    (C : Fin N → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (δx : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin N) :
    networkSisoFDeriv M A b C δx i =
      A i (δx i) + (∑ j : Fin N, M i j * C j (δx j)) • b i := by
  simp [networkSisoFDeriv, ContinuousLinearMap.toSpanSingleton_apply, Finset.sum_smul]

/-- Total Fréchet derivative of `networkSisoVf P M` at `x⋆`. -/
theorem hasFDerivAt_networkSisoVf {n N : ℕ} (P : SisoPlant n) (M : Matrix (Fin N) (Fin N) ℝ)
    {xStar : Fin N → EuclideanSpace ℝ (Fin n)}
    {A : Fin N → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {b : Fin N → EuclideanSpace ℝ (Fin n)}
    {C : Fin N → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hA : ∀ i, HasFDerivAt (fun x ↦ P.vf x ((M *ᵥ fun j ↦ P.out (xStar j)) i)) (A i) (xStar i))
    (hb : ∀ i, HasDerivAt (fun u ↦ P.vf (xStar i) u) (b i)
      ((M *ᵥ fun j ↦ P.out (xStar j)) i))
    (hC : ∀ i, HasFDerivAt P.out (C i) (xStar i)) :
    HasFDerivAt (networkSisoVf P M) (networkSisoFDeriv M A b C) xStar := by
  refine hasFDerivAt_pi.mpr fun i ↦ ?_
  let ui : (Fin N → EuclideanSpace ℝ (Fin n)) → ℝ := fun x ↦ (M *ᵥ fun j ↦ P.out (x j)) i
  have hui : HasFDerivAt ui
      (∑ j : Fin N, (M i j) • ((C j).comp (ContinuousLinearMap.proj j))) xStar := by
    let prj : Fin N → (Fin N → EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      fun j ↦ ContinuousLinearMap.proj (R := ℝ) j
    have hsum : ui = fun x ↦ ∑ j ∈ Finset.univ, M i j * (P.out ∘ prj j) x := by
      ext x; simp [ui, prj, Matrix.mulVec, dotProduct]
    rw [hsum]
    exact HasFDerivAt.fun_sum fun j _ ↦
      ((hC j).comp xStar (prj j).hasFDerivAt).const_mul (M i j)
  have hpair : HasFDerivAt (fun x ↦ (x i, ui x))
      ((ContinuousLinearMap.proj i).prod
        (∑ j : Fin N, (M i j) • ((C j).comp (ContinuousLinearMap.proj j)))) xStar :=
    (ContinuousLinearMap.proj i).hasFDerivAt.prodMk hui
  refine ((P.hasFDerivAt_vf (hA i) (hb i)).comp xStar hpair).congr_fderiv ?_
  ext δx; simp [ContinuousLinearMap.toSpanSingleton_apply]

private lemma exists_l2_l1_forcing_bound_of_isHurwitzStable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A : E →L[ℝ] E} (hA : A.IsHurwitzStable) :
    ∃ K₀ ≥ (0 : ℝ), ∃ K_g ≥ (0 : ℝ),
      ∀ (T : ℝ) (g z : ℝ → E),
        0 ≤ T → ContinuousOn g (Set.Icc 0 T) →
        (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt z (A (z t) + g t) (Set.Icc 0 T) t) →
        ∫ t in (0 : ℝ)..T, ‖z t‖ ^ 2 ≤
          K₀ * ‖z 0‖ ^ 2 + K_g * ∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨K, α, hK_pos, hα, hdecay⟩ := hA.exists_exp_decay
  have hK : 0 ≤ K := hK_pos.le
  refine ⟨K ^ 2 / α, by positivity, 2 * K ^ 2 / α ^ 2, by positivity, fun T g z hT hg hz ↦ ?_⟩
  let k : ℝ → ℝ := fun τ ↦ K * Real.exp (-α * τ)
  let v : ℝ → ℝ := fun s ↦ ‖g s‖
  have hk_cont : Continuous k :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hk_nn : ∀ τ, 0 ≤ k τ := fun τ ↦ by dsimp [k]; positivity
  have hv_cont : ContinuousOn v (Set.Icc 0 T) := hg.norm
  have hz_cont : ContinuousOn z (Set.Icc 0 T) := fun t ht ↦ (hz t ht).continuousWithinAt
  have hvoc := variationOfConstants_Icc hT hg hz
  have hpt_conv : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖z t‖ ≤ K * Real.exp (-α * t) * ‖z 0‖ + ∫ s in (0 : ℝ)..t, k (t - s) * v s := by
    intro t ht; rw [hvoc t ht]
    have h1 : ‖exp (t • A) (z 0)‖ ≤ K * Real.exp (-α * t) * ‖z 0‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hdecay t ht.1)
        (norm_nonneg _))
    have h2 : ‖∫ s in (0 : ℝ)..t, exp ((t - s) • A) (g s)‖ ≤
        ∫ s in (0 : ℝ)..t, k (t - s) * v s := by
      have hint_norm : IntervalIntegrable (fun s ↦ k (t - s) * v s) volume 0 t :=
        ((hk_cont.comp (continuous_const.sub continuous_id)).continuousOn.mul
          (hv_cont.mono (Set.Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
      refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (ae_of_all _ fun s hs ↦ ?_)
        hint_norm
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hdecay (t - s) (sub_nonneg.mpr hs.2)) (norm_nonneg _))
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  let H : ℝ → ℝ → ℝ := fun t s ↦ k (max (t - s) 0) * v s
  have hI_cont : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, H t s) (Set.Icc 0 T) :=
    continuousOn_intervalIntegral_prod hT
      ((hk_cont.comp_continuousOn ((continuousOn_fst.sub continuousOn_snd).sup
        continuousOn_const)).mul (hv_cont.comp continuousOn_snd (fun _ hp ↦ hp.2)))
  have hI_eq : ∀ t ∈ Set.Icc (0 : ℝ) T,
      (∫ s in (0 : ℝ)..t, H t s) = ∫ s in (0 : ℝ)..t, k (t - s) * v s := fun t ht ↦
    integral_congr_Ioc ht.1 fun s hs ↦ by simp [H, max_eq_left (sub_nonneg.mpr hs.2)]
  have hsq_pt : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖z t‖ ^ 2 ≤ 2 * (K ^ 2 * ‖z 0‖ ^ 2) * Real.exp (-(2 * α) * t) +
        2 * (∫ s in (0 : ℝ)..t, H t s) ^ 2 := by
    intro t ht
    have hle := hpt_conv t ht; rw [← hI_eq t ht] at hle
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hsq2 : (K * Real.exp (-α * t) * ‖z 0‖ + ∫ s in (0 : ℝ)..t, H t s) ^ 2 ≤
        2 * (K * Real.exp (-α * t) * ‖z 0‖) ^ 2 + 2 * (∫ s in (0 : ℝ)..t, H t s) ^ 2 := by
      nlinarith [sq_nonneg (K * Real.exp (-α * t) * ‖z 0‖ - ∫ s in (0 : ℝ)..t, H t s)]
    have hexp : (Real.exp (-α * t)) ^ 2 = Real.exp (-(2 * α) * t) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc ‖z t‖ ^ 2
        ≤ 2 * (K * Real.exp (-α * t) * ‖z 0‖) ^ 2 + 2 * (∫ s in (0 : ℝ)..t, H t s) ^ 2 :=
          hsq1.trans hsq2
      _ = 2 * (K ^ 2 * ‖z 0‖ ^ 2) * Real.exp (-(2 * α) * t) +
            2 * (∫ s in (0 : ℝ)..t, H t s) ^ 2 := by rw [mul_pow, mul_pow, hexp]; ring
  have hint1 : IntervalIntegrable
      (fun t ↦ 2 * (K ^ 2 * ‖z 0‖ ^ 2) * Real.exp (-(2 * α) * t)) volume 0 T :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 T
  have hint2 : IntervalIntegrable (fun t ↦ 2 * (∫ s in (0 : ℝ)..t, H t s) ^ 2) volume 0 T :=
    ((hI_cont.pow 2).const_mul 2).intervalIntegrable_of_Icc hT
  have hmono := intervalIntegral.integral_mono_on hT
    ((hz_cont.norm.pow 2).intervalIntegrable_of_Icc hT) (hint1.add hint2) hsq_pt
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hmono
  have hrhs_eq : (∫ x in (0 : ℝ)..T, (∫ s in (0 : ℝ)..x, H x s) ^ 2) =
      ∫ t in (0 : ℝ)..T, (∫ s in (0 : ℝ)..t, k (t - s) * v s) ^ 2 :=
    integral_congr_Ioc hT fun t ht ↦ by rw [hI_eq t (Set.Ioc_subset_Icc_self ht)]
  rw [hrhs_eq] at hmono
  have hexp_int : ∫ t in (0 : ℝ)..T, Real.exp (-(2 * α) * t) ≤ 1 / (2 * α) := by
    have hsub := integral_exp_neg_sub_le (a := 0) (b := T) (by positivity : 0 < 2 * α)
    rwa [intervalIntegral.integral_comp_sub_left (fun r ↦ Real.exp (-(2 * α) * r)) T,
      sub_self, sub_zero] at hsub
  have hk_int_le : ∫ τ in (0 : ℝ)..T, k τ ≤ K / α := by
    have hsub := integral_exp_neg_sub_le (a := 0) (b := T) hα
    rw [intervalIntegral.integral_comp_sub_left (fun r ↦ Real.exp (-α * r)) T,
      sub_self, sub_zero] at hsub
    rw [intervalIntegral.integral_const_mul, div_eq_mul_inv, ← one_div]
    exact mul_le_mul_of_nonneg_left hsub hK
  have hconv' : ∫ t in (0 : ℝ)..T, (∫ s in (0 : ℝ)..t, k (t - s) * v s) ^ 2 ≤
      (K / α) ^ 2 * ∫ s in (0 : ℝ)..T, ‖g s‖ ^ 2 :=
    (intervalIntegral_sq_convolution_le hT hk_cont.continuousOn (fun _ _ ↦ hk_nn _) hv_cont).trans
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (intervalIntegral.integral_nonneg hT fun _ _ ↦ hk_nn _) hk_int_le 2)
        (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _))
  have hterm1 : 2 * (K ^ 2 * ‖z 0‖ ^ 2) * ∫ t in (0 : ℝ)..T, Real.exp (-(2 * α) * t) ≤
      (K ^ 2 / α) * ‖z 0‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hexp_int (by positivity)).trans_eq (by field_simp [hα.ne'])
  have hterm2 : 2 * ∫ t in (0 : ℝ)..T, (∫ s in (0 : ℝ)..t, k (t - s) * v s) ^ 2 ≤
      (2 * K ^ 2 / α ^ 2) * ∫ s in (0 : ℝ)..T, ‖g s‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hconv' zero_le_two).trans_eq (by ring)
  change ∫ t in (0 : ℝ)..T, ‖z t‖ ^ 2 ≤ _ at hmono; linarith

private lemma intervalIntegrable_sum_finset {N : ℕ} {a b : ℝ} (f : Fin N → ℝ → ℝ)
    (hf : ∀ j, IntervalIntegrable (f j) volume a b) (S : Finset (Fin N)) :
    IntervalIntegrable (fun t ↦ ∑ j ∈ S, f j t) volume a b := by
  classical
  induction S using Finset.induction with
  | empty => simp [intervalIntegrable_const]
  | @insert x S hx ih =>
    rw [show (fun t ↦ ∑ j ∈ insert x S, f j t) = fun t ↦ f x t + ∑ j ∈ S, f j t by
      ext t; rw [Finset.sum_insert hx]]; exact (hf x).add ih

private lemma intervalIntegral_sum_fin {N : ℕ} {a b : ℝ} (f : Fin N → ℝ → ℝ)
    (hf : ∀ j, IntervalIntegrable (f j) volume a b) :
    (∫ t in a..b, ∑ j : Fin N, f j t) = ∑ j : Fin N, ∫ t in a..b, f j t := by
  classical
  suffices ∀ S : Finset (Fin N), (∫ t in a..b, ∑ j ∈ S, f j t) = ∑ j ∈ S, ∫ t in a..b, f j t from
    this Finset.univ
  intro S; induction S using Finset.induction with
  | empty => simp
  | @insert x S hx ih =>
    rw [show (fun t ↦ ∑ j ∈ insert x S, f j t) = fun t ↦ f x t + ∑ j ∈ S, f j t by
      ext t; rw [Finset.sum_insert hx],
      intervalIntegral.integral_add (hf x) (intervalIntegrable_sum_finset f hf S),
      Finset.sum_insert hx, ih]

private lemma continuous_sum_fin {N : ℕ} (f : Fin N → ℝ → ℝ) (hf : ∀ j, Continuous (f j)) :
    Continuous (fun t ↦ ∑ j : Fin N, f j t) := by
  classical
  suffices ∀ S : Finset (Fin N), Continuous (fun t ↦ ∑ j ∈ S, f j t) from this Finset.univ
  intro S; induction S using Finset.induction with
  | empty => simp [continuous_const]
  | @insert x S hx ih =>
    rw [show (fun t ↦ ∑ j ∈ insert x S, f j t) = fun t ↦ f x t + ∑ j ∈ S, f j t by
      ext t; rw [Finset.sum_insert hx]]; exact (hf x).add ih

private lemma sqrt_integral_add_le {T : ℝ} (hT : 0 ≤ T) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContinuousOn g₁ (Set.Icc 0 T)) (hg₂ : ContinuousOn g₂ (Set.Icc 0 T)) :
    Real.sqrt (∫ t in (0 : ℝ)..T, (g₁ t + g₂ t) ^ 2) ≤
      Real.sqrt (∫ t in (0 : ℝ)..T, g₁ t ^ 2) + Real.sqrt (∫ t in (0 : ℝ)..T, g₂ t ^ 2) := by
  have hi1 : IntervalIntegrable (fun t ↦ g₁ t ^ 2) volume 0 T :=
    (hg₁.pow 2).intervalIntegrable_of_Icc hT
  have hi2 : IntervalIntegrable (fun t ↦ g₂ t ^ 2) volume 0 T :=
    (hg₂.pow 2).intervalIntegrable_of_Icc hT
  have h12 : IntervalIntegrable (fun t ↦ g₁ t * g₂ t) volume 0 T :=
    (hg₁.mul hg₂).intervalIntegrable_of_Icc hT
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [show (fun t : ℝ ↦ (g₁ t + g₂ t) ^ 2) = fun t ↦ g₁ t ^ 2 + 2 * (g₁ t * g₂ t) + g₂ t ^ 2 by
    ext t; ring, intervalIntegral.integral_add (hi1.add (h12.const_mul 2)) hi2,
    intervalIntegral.integral_add hi1 (h12.const_mul 2), intervalIntegral.integral_const_mul]
  have hcs_sqrt : ∫ t in (0 : ℝ)..T, g₁ t * g₂ t ≤
      Real.sqrt (∫ t in (0 : ℝ)..T, g₁ t ^ 2) * Real.sqrt (∫ t in (0 : ℝ)..T, g₂ t ^ 2) :=
    (Real.le_sqrt_of_sq_le le_rfl).trans ((Real.sqrt_le_sqrt
      (sq_intervalIntegral_le_mul_sq_intervalIntegral hT hi1 h12 hi2)).trans_eq
      (Real.sqrt_mul (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _) _))
  have hsq1 : Real.sqrt (∫ t in (0 : ℝ)..T, g₁ t ^ 2) ^ 2 = ∫ t in (0 : ℝ)..T, g₁ t ^ 2 :=
    Real.sq_sqrt (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)
  have hsq2 : Real.sqrt (∫ t in (0 : ℝ)..T, g₂ t ^ 2) ^ 2 = ∫ t in (0 : ℝ)..T, g₂ t ^ 2 :=
    Real.sq_sqrt (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)
  nlinarith

private lemma sqrt_integral_sum_le {N : ℕ} {T : ℝ} (hT : 0 ≤ T) {w : Fin N → ℝ}
    (hw : ∀ j, 0 ≤ w j) {f : Fin N → ℝ → ℝ} (hf : ∀ j, ContinuousOn (f j) (Set.Icc 0 T)) :
    Real.sqrt (∫ t in (0 : ℝ)..T, (∑ j : Fin N, w j * f j t) ^ 2) ≤
      ∑ j : Fin N, w j * Real.sqrt (∫ t in (0 : ℝ)..T, f j t ^ 2) := by
  classical
  suffices ∀ s : Finset (Fin N), Real.sqrt (∫ t in (0 : ℝ)..T, (∑ j ∈ s, w j * f j t) ^ 2) ≤
      ∑ j ∈ s, w j * Real.sqrt (∫ t in (0 : ℝ)..T, f j t ^ 2) from this Finset.univ
  intro s; induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [show (fun t : ℝ ↦ (∑ j ∈ insert a s, w j * f j t) ^ 2) =
      fun t ↦ (w a * f a t + ∑ j ∈ s, w j * f j t) ^ 2 by ext t; rw [Finset.sum_insert ha],
      Finset.sum_insert ha]
    have hfs : ContinuousOn (fun t ↦ ∑ j ∈ s, w j * f j t) (Set.Icc 0 T) := by
      clear ha ih; induction s using Finset.induction with
      | empty => simp [continuousOn_const]
      | @insert b s' hb ih' =>
        rw [show (fun t ↦ ∑ j ∈ insert b s', w j * f j t) =
          fun t ↦ w b * f b t + ∑ j ∈ s', w j * f j t by ext t; rw [Finset.sum_insert hb]]
        exact (continuousOn_const.mul (hf b)).add ih'
    have ha_eq : Real.sqrt (∫ t in (0 : ℝ)..T, (w a * f a t) ^ 2) =
        w a * Real.sqrt (∫ t in (0 : ℝ)..T, f a t ^ 2) := by
      rw [show (fun t : ℝ ↦ (w a * f a t) ^ 2) = fun t ↦ w a ^ 2 * f a t ^ 2 by ext t; ring,
        intervalIntegral.integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hw a)]
    exact (sqrt_integral_add_le hT (continuousOn_const.mul (hf a)) hfs).trans
      (add_le_add ha_eq.le ih)

/-- **Network $\mathcal{L}_2$ small-gain Hurwitz theorem**: if every isolated plant
`(A i, b i, C i)` is Hurwitz stable with linear $\mathcal{L}_2$ gain `q i ≥ 0`, `M` is entrywise
nonnegative, and `(M * Matrix.diagonal q).realSpectralRadius < 1`, then the coupled network
Jacobian `networkSisoFDeriv M A b C` is Hurwitz stable. -/
theorem isHurwitzStable_networkSisoFDeriv {n N : ℕ}
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {A : Fin N → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {b : Fin N → EuclideanSpace ℝ (Fin n)} {C : Fin N → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {q : Fin N → ℝ} (hA : ∀ i, (A i).IsHurwitzStable)
    (hgain : ∀ i, HasLinearL2Gain (A i) (b i) (C i) (q i))
    (hρ : (M * Matrix.diagonal q).realSpectralRadius < 1) :
    (networkSisoFDeriv M A b C).IsHurwitzStable := by
  have : CompleteSpace (EuclideanSpace ℝ (Fin n)) := FiniteDimensional.completeSpace ℝ _
  let DF := networkSisoFDeriv M A b C
  let L : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal q * M
  have hL_nn : L.IsEntrywiseNonneg := fun i j ↦ by
    simp only [L, Matrix.diagonal_mul]; exact mul_nonneg (hgain i).1 (hM i j)
  have hL_perron : Matrix.perronRoot L < 1 :=
    (PaperLib.Matrix.realSpectralRadius_mul_comm (Matrix.diagonal q) M).trans_lt hρ
  have hinv_nn : ((1 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) - L)⁻¹.IsEntrywiseNonneg :=
    Matrix.inv_smul_one_sub_isEntrywiseNonneg_of_perronRoot_lt hL_nn hL_perron
  have hunit : IsUnit ((1 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) - L) :=
    Matrix.isUnit_smul_one_sub_of_perronRoot_lt hL_perron
  choose K₀ hK₀ Kg hKg hforced using fun i ↦
    exists_l2_l1_forcing_bound_of_isHurwitzStable (hA i)
  have h_l2_bound : ∀ (x : ℝ → Fin N → EuclideanSpace ℝ (Fin n)),
      (∀ t : ℝ, HasDerivAt x (DF (x t)) t) →
      ∃ B ≥ (0 : ℝ), ∀ T ≥ (0 : ℝ), ∫ t in (0 : ℝ)..T, ∑ i : Fin N, ‖x t i‖ ^ 2 ≤ B := by
    intro x hx
    have hx_cont : Continuous x :=
      continuous_iff_continuousAt.mpr fun t ↦ (hx t).continuousAt
    let B₀ : Fin N → ℝ := fun i ↦ K₀ i * ‖x 0 i‖ ^ 2
    let c₀ : Fin N → ℝ := fun i ↦ ‖C i‖ * Real.sqrt (B₀ i)
    let Y_ub : Fin N → ℝ := ((1 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) - L)⁻¹ *ᵥ c₀
    have hY_ub_nn : ∀ i, 0 ≤ Y_ub i := fun i ↦ by
      dsimp only [Y_ub, Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hinv_nn i j) (by dsimp [c₀]; positivity)
    let U_ub : Fin N → ℝ := fun i ↦ ∑ j : Fin N, M i j * Y_ub j
    let B : ℝ := ∑ i : Fin N, (K₀ i * ‖x 0 i‖ ^ 2 + Kg i * (‖b i‖ ^ 2 * U_ub i ^ 2))
    refine ⟨B, Finset.sum_nonneg fun i _ ↦ by
      have : 0 ≤ K₀ i := hK₀ i; have : 0 ≤ Kg i := hKg i; positivity, fun T hT ↦ ?_⟩
    let u : Fin N → ℝ → ℝ := fun i t ↦ ∑ j : Fin N, M i j * C j (x t j)
    let z : Fin N → ℝ → EuclideanSpace ℝ (Fin n) := fun i t ↦ x t i - exp (t • A i) (x 0 i)
    have hu_cont : ∀ i, Continuous (u i) := fun i ↦
      continuous_sum_fin _ fun j ↦
        continuous_const.mul ((C j).continuous.comp ((continuous_apply j).comp hx_cont))
    have hz_deriv : ∀ i (t : ℝ), HasDerivAt (z i) (A i (z i t) + u i t • b i) t := by
      intro i t
      have hxi : HasDerivAt (fun s ↦ x s i) (DF (x t) i) t :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))
          i).hasFDerivAt.comp_hasDerivAt t (hx t))
      have hexp_d : HasDerivAt (fun s ↦ exp (s • A i) (x 0 i)) (A i (exp (t • A i) (x 0 i))) t := by
        simpa using (hasDerivAt_exp_smul_const' (A i) t).clm_apply (hasDerivAt_const t (x 0 i))
      refine (hxi.sub hexp_d).congr_deriv ?_
      simp only [DF, networkSisoFDeriv, ContinuousLinearMap.pi_apply, add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.toSpanSingleton_apply, FunLike.coe_sum, FunLike.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, z, u, map_sub]
      abel
    let Y : Fin N → ℝ := fun i ↦ Real.sqrt (∫ t in (0 : ℝ)..T, (C i (x t i)) ^ 2)
    have hY_le : ∀ i, Y i ≤ (L *ᵥ Y) i + c₀ i := by
      intro i
      have hgain_i := (hgain i).2 T (u i) (z i) hT (hu_cont i).continuousOn
        (by simp [z]) (fun t _ ↦ (hz_deriv i t).hasDerivWithinAt)
      have hfree_bound : ∫ t in (0 : ℝ)..T, (C i (exp (t • A i) (x 0 i))) ^ 2 ≤
          ‖C i‖ ^ 2 * B₀ i := by
        have hzero_sol : ∀ t ∈ Set.Icc (0 : ℝ) T,
            HasDerivWithinAt (fun s ↦ exp (s • A i) (x 0 i))
              (A i (exp (t • A i) (x 0 i)) + (0 : EuclideanSpace ℝ (Fin n))) (Set.Icc 0 T) t :=
          fun t _ ↦ by
            simpa using ((hasDerivAt_exp_smul_const' (A i) t).clm_apply
              (hasDerivAt_const t (x 0 i))).hasDerivWithinAt
        have hfb := hforced i T (fun _ ↦ 0) (fun s ↦ exp (s • A i) (x 0 i)) hT
          continuousOn_const hzero_sol
        simp only [zero_smul, NormedSpace.exp_zero, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          intervalIntegral.integral_zero, mul_zero, add_zero] at hfb
        have hfb' : ∫ t in (0 : ℝ)..T, ‖exp (t • A i) (x 0 i)‖ ^ 2 ≤ B₀ i := by
          simpa [B₀] using hfb
        have hpt : ∀ t ∈ Set.Icc (0 : ℝ) T,
            (C i (exp (t • A i) (x 0 i))) ^ 2 ≤ ‖C i‖ ^ 2 * ‖exp (t • A i) (x 0 i)‖ ^ 2 :=
          fun t _ ↦ by
            rw [← mul_pow, ← sq_abs, ← Real.norm_eq_abs]
            exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm (C i) _) 2
        have hcont_l : Continuous (fun t ↦ (C i (exp (t • A i) (x 0 i))) ^ 2) :=
          (C i).continuous.comp (((differentiable_exp_smul_const ℝ (A i)).continuous.clm_apply
            continuous_const)) |>.pow 2
        have hcont_r : Continuous (fun t ↦ ‖C i‖ ^ 2 * ‖exp (t • A i) (x 0 i)‖ ^ 2) :=
          continuous_const.mul ((((differentiable_exp_smul_const ℝ (A i)).continuous.clm_apply
            continuous_const).norm).pow 2)
        calc ∫ t in (0 : ℝ)..T, (C i (exp (t • A i) (x 0 i))) ^ 2
            ≤ ∫ t in (0 : ℝ)..T, ‖C i‖ ^ 2 * ‖exp (t • A i) (x 0 i)‖ ^ 2 :=
              intervalIntegral.integral_mono_on hT (hcont_l.intervalIntegrable 0 T)
                (hcont_r.intervalIntegrable 0 T) hpt
          _ = ‖C i‖ ^ 2 * ∫ t in (0 : ℝ)..T, ‖exp (t • A i) (x 0 i)‖ ^ 2 :=
              intervalIntegral.integral_const_mul _ _
          _ ≤ ‖C i‖ ^ 2 * B₀ i := mul_le_mul_of_nonneg_left hfb' (sq_nonneg _)
      have hY_tri : Y i ≤ Real.sqrt (∫ t in (0 : ℝ)..T, (C i (z i t)) ^ 2) +
          Real.sqrt (∫ t in (0 : ℝ)..T, (C i (exp (t • A i) (x 0 i))) ^ 2) := by
        dsimp only [Y]
        rw [show (fun t ↦ C i (x t i) ^ 2) =
            fun t ↦ (C i (z i t) + C i (exp (t • A i) (x 0 i))) ^ 2 by ext t; simp [z, map_sub]]
        exact sqrt_integral_add_le hT
          ((C i).continuous.comp (continuous_iff_continuousAt.mpr
            fun t ↦ (hz_deriv i t).continuousAt) |>.continuousOn)
          ((C i).continuous.comp ((differentiable_exp_smul_const ℝ (A i)).continuous.clm_apply
            continuous_const) |>.continuousOn)
      have hz_sqrt : Real.sqrt (∫ t in (0 : ℝ)..T, (C i (z i t)) ^ 2) ≤
          q i * Real.sqrt (∫ t in (0 : ℝ)..T, (u i t) ^ 2) :=
        (Real.sqrt_le_sqrt hgain_i).trans_eq
          (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hgain i).1])
      have hu_sqrt : Real.sqrt (∫ t in (0 : ℝ)..T, (u i t) ^ 2) ≤ ∑ j : Fin N, M i j * Y j :=
        sqrt_integral_sum_le hT (fun j ↦ hM i j)
          (fun j ↦ ((C j).continuous.comp ((continuous_apply j).comp hx_cont)).continuousOn)
      have hfree_sqrt : Real.sqrt (∫ t in (0 : ℝ)..T, (C i (exp (t • A i) (x 0 i))) ^ 2) ≤
          c₀ i :=
        (Real.sqrt_le_sqrt hfree_bound).trans_eq
          (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)])
      have hL_row : (L *ᵥ Y) i = q i * ∑ j : Fin N, M i j * Y j := by
        simp only [L, Matrix.mulVec, dotProduct, Matrix.diagonal_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hL_row]; nlinarith [(hgain i).1]
    have hY_ub : ∀ i, Y i ≤ Y_ub i := fun i ↦ by
      have hmul : ((1 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) - L)⁻¹ *ᵥ
          (((1 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) - L) *ᵥ Y) = Y := by
        rw [Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
      rw [← congrFun hmul i]; dsimp only [Y_ub]
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hinv_nn i j)
      rw [Matrix.sub_mulVec, one_smul, Matrix.one_mulVec, Pi.sub_apply]; linarith [hY_le j]
    have hu_sq_ub : ∀ i, ∫ t in (0 : ℝ)..T, (u i t) ^ 2 ≤ U_ub i ^ 2 := fun i ↦ by
      have hu_sqrt : Real.sqrt (∫ t in (0 : ℝ)..T, (u i t) ^ 2) ≤ U_ub i :=
        (sqrt_integral_sum_le hT (fun j ↦ hM i j)
          (fun j ↦ ((C j).continuous.comp ((continuous_apply j).comp hx_cont)).continuousOn)).trans
          (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hY_ub j) (hM i j))
      calc ∫ t in (0 : ℝ)..T, (u i t) ^ 2
          = (Real.sqrt (∫ t in (0 : ℝ)..T, (u i t) ^ 2)) ^ 2 :=
            (Real.sq_sqrt (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)).symm
        _ ≤ U_ub i ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hu_sqrt 2
    have hxi_sq : ∀ i, ∫ t in (0 : ℝ)..T, ‖x t i‖ ^ 2 ≤
        K₀ i * ‖x 0 i‖ ^ 2 + Kg i * (‖b i‖ ^ 2 * U_ub i ^ 2) := fun i ↦ by
      have hxi_d : ∀ t ∈ Set.Icc (0 : ℝ) T,
          HasDerivWithinAt (fun s ↦ x s i) (A i (x t i) + u i t • b i) (Set.Icc 0 T) t :=
        fun t _ ↦ by
          have hd := ((ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) i).hasFDerivAt.comp_hasDerivAt
            t (hx t))
          refine hd.hasDerivWithinAt.congr_deriv ?_
          simp only [DF, networkSisoFDeriv, ContinuousLinearMap.pi_apply, add_apply,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
            ContinuousLinearMap.toSpanSingleton_apply, FunLike.coe_sum, FunLike.coe_smul,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul, u]
      have hfi := hforced i T (fun t ↦ u i t • b i) (fun s ↦ x s i) hT
        ((hu_cont i).continuousOn.smul continuousOn_const) hxi_d
      have hg_int : ∫ t in (0 : ℝ)..T, ‖u i t • b i‖ ^ 2 ≤ ‖b i‖ ^ 2 * U_ub i ^ 2 := by
        have heq : (fun t ↦ ‖u i t • b i‖ ^ 2) = fun t ↦ ‖b i‖ ^ 2 * (u i t) ^ 2 := by
          ext t; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
        rw [heq, intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hu_sq_ub i) (sq_nonneg _)
      exact hfi.trans (add_le_add_right (mul_le_mul_of_nonneg_left hg_int (hKg i)) _)
    rw [intervalIntegral_sum_fin (fun i t ↦ ‖x t i‖ ^ 2) fun i ↦
      (((continuous_apply i).comp hx_cont).norm.pow 2).intervalIntegrable 0 T]
    exact Finset.sum_le_sum fun i _ ↦ hxi_sq i
  rw [ContinuousLinearMap.isHurwitzStable_iff]; intro z hz_root; by_contra hre; push Not at hre
  let e : (Fin N × Fin n → ℝ) ≃L[ℝ] (Fin N → EuclideanSpace ℝ (Fin n)) :=
    { toFun := fun ξ i ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (fun k ↦ ξ (i, k)),
      invFun := fun x p ↦ EuclideanSpace.equiv (Fin n) ℝ (x p.1) p.2,
      left_inv := fun ξ ↦ by ext ⟨i, k⟩; simp, right_inv := fun x ↦ by ext i k; simp,
      map_add' := fun ξ η ↦ by ext i k; simp, map_smul' := fun r ξ ↦ by ext i k; simp,
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  let T_lin : (Fin N × Fin n → ℝ) →ₗ[ℝ] (Fin N × Fin n → ℝ) :=
    e.symm.toLinearEquiv.conj DF.toLinearMap
  let M_DF : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin N × Fin n)) (Pi.basisFun ℝ (Fin N × Fin n)) T_lin
  have hchar_M : M_DF.charpoly = DF.toLinearMap.charpoly := by
    rw [LinearMap.charpoly_toMatrix, LinearEquiv.charpoly_conj]
  have hdet0 : Matrix.det (Matrix.scalar (Fin N × Fin n) z - M_DF.map Complex.ofRealHom) = 0 := by
    rw [← Matrix.eval_charpoly, Matrix.charpoly_map, hchar_M, Polynomial.eval_map]; exact hz_root
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hv_eig : (M_DF.map Complex.ofRealHom) *ᵥ v = z • v := by
    ext p; have hp := congrFun hv_ker p
    simp only [Matrix.sub_mulVec, Matrix.scalar_apply, Matrix.mulVec_diagonal, Pi.sub_apply,
      Pi.zero_apply, sub_eq_zero, Pi.smul_apply, smul_eq_mul] at hp ⊢
    exact hp.symm
  let u_vec : Fin N × Fin n → ℝ := fun p ↦ (v p).re
  let w_vec : Fin N × Fin n → ℝ := fun p ↦ (v p).im
  have hMu : M_DF *ᵥ u_vec = z.re • u_vec - z.im • w_vec := by
    ext p; have hp := congrArg Complex.re (congrFun hv_eig p)
    simpa [u_vec, w_vec, Matrix.mulVec, dotProduct, Complex.mul_re] using hp
  have hMw : M_DF *ᵥ w_vec = z.im • u_vec + z.re • w_vec := by
    ext p; have hp := congrArg Complex.im (congrFun hv_eig p)
    simpa [u_vec, w_vec, Matrix.mulVec, dotProduct, Complex.mul_im, add_comm] using hp
  have he_mulVec : ∀ ξ : Fin N × Fin n → ℝ, e (M_DF *ᵥ ξ) = DF (e ξ) := by
    intro ξ
    have hrepr := LinearMap.toMatrix_mulVec_repr
      (Pi.basisFun ℝ (Fin N × Fin n)) (Pi.basisFun ℝ (Fin N × Fin n)) T_lin ξ
    change M_DF *ᵥ ξ = e.symm (DF (e ξ)) at hrepr
    rw [hrepr, e.apply_symm_apply]
  let sol : (Fin N × Fin n → ℝ) → (Fin N × Fin n → ℝ) → ℝ → Fin N → EuclideanSpace ℝ (Fin n) :=
    fun a b t ↦ e (Real.exp (z.re * t) • (Real.cos (z.im * t) • a - Real.sin (z.im * t) • b))
  have hsol_deriv : ∀ (a b : Fin N × Fin n → ℝ),
      M_DF *ᵥ a = z.re • a - z.im • b → M_DF *ᵥ b = z.im • a + z.re • b →
      ∀ t : ℝ, HasDerivAt (sol a b) (DF (sol a b t)) t := by
    intro a b ha hb t
    have de := (Real.hasDerivAt_exp _).comp t ((hasDerivAt_id t).const_mul z.re)
    have dc := (Real.hasDerivAt_cos _).comp t ((hasDerivAt_id t).const_mul z.im)
    have ds := (Real.hasDerivAt_sin _).comp t ((hasDerivAt_id t).const_mul z.im)
    have hcurve : HasDerivAt
        (fun s : ℝ ↦ Real.exp (z.re * s) • (Real.cos (z.im * s) • a - Real.sin (z.im * s) • b))
        (M_DF *ᵥ (Real.exp (z.re * t) • (Real.cos (z.im * t) • a - Real.sin (z.im * t) • b)))
        t := by
      refine (de.smul ((dc.smul_const a).sub (ds.smul_const b))).congr_deriv ?_
      rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, ha, hb]
      ext p; simp only [Function.comp_def, id_eq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]; ring
    have hcomp : HasDerivAt (sol a b)
        (e (M_DF *ᵥ (Real.exp (z.re * t) • (Real.cos (z.im * t) • a - Real.sin (z.im * t) • b))))
        t := e.hasFDerivAt.comp_hasDerivAt t hcurve
    rwa [he_mulVec] at hcomp
  let x₁ := sol u_vec w_vec; let x₂ := sol w_vec (-u_vec)
  have hx₁_d : ∀ t : ℝ, HasDerivAt x₁ (DF (x₁ t)) t := hsol_deriv u_vec w_vec hMu hMw
  have hx₂_d : ∀ t : ℝ, HasDerivAt x₂ (DF (x₂ t)) t := hsol_deriv w_vec (-u_vec)
    (by simp [hMw, sub_neg_eq_add, add_comm]) (by rw [Matrix.mulVec_neg, hMu, smul_neg]; abel)
  obtain ⟨B₁, _, hB₁⟩ := h_l2_bound x₁ hx₁_d; obtain ⟨B₂, _, hB₂⟩ := h_l2_bound x₂ hx₂_d
  let C₀ : ℝ := ∑ p : Fin N × Fin n, Complex.normSq (v p)
  have hC₀_pos : 0 < C₀ := by
    obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hv_ne
    exact Finset.sum_pos' (fun p _ ↦ Complex.normSq_nonneg (v p))
      ⟨p₀, Finset.mem_univ p₀, Complex.normSq_pos.mpr hp₀⟩
  have hsum_ge : ∀ t ≥ (0 : ℝ), C₀ ≤ ∑ i : Fin N, (‖x₁ t i‖ ^ 2 + ‖x₂ t i‖ ^ 2) := by
    intro t ht
    have hnorm_eq : ∀ i : Fin N,
        ‖x₁ t i‖ ^ 2 + ‖x₂ t i‖ ^ 2 = ∑ k : Fin n, (x₁ t i k ^ 2 + x₂ t i k ^ 2) := fun i ↦ by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    simp_rw [hnorm_eq]
    rw [← Fintype.sum_prod_type (f := fun p : Fin N × Fin n ↦ x₁ t p.1 p.2 ^ 2 + x₂ t p.1 p.2 ^ 2)]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have hexp_ge : 1 ≤ Real.exp (z.re * t) ^ 2 := by
      have h1 : 1 ≤ Real.exp (z.re * t) := Real.one_le_exp (mul_nonneg hre ht); nlinarith
    have hid : x₁ t p.1 p.2 ^ 2 + x₂ t p.1 p.2 ^ 2 =
        Real.exp (z.re * t) ^ 2 * Complex.normSq (v p) := by
      change (Real.exp (z.re * t) * (Real.cos (z.im * t) * (v p).re -
          Real.sin (z.im * t) * (v p).im)) ^ 2 +
        (Real.exp (z.re * t) * (Real.cos (z.im * t) * (v p).im -
          Real.sin (z.im * t) * -(v p).re)) ^ 2 =
        Real.exp (z.re * t) ^ 2 * ((v p).re * (v p).re + (v p).im * (v p).im)
      linear_combination Real.exp (z.re * t) ^ 2 *
        ((v p).re ^ 2 + (v p).im ^ 2) * Real.cos_sq_add_sin_sq (z.im * t)
    rw [hid]; nlinarith [Complex.normSq_nonneg (v p)]
  let T : ℝ := (B₁ + B₂ + 1) / C₀; have hT : 0 ≤ T := by positivity
  have hint_x₁ : Continuous (fun t ↦ ∑ i : Fin N, ‖x₁ t i‖ ^ 2) := continuous_sum_fin _ fun i ↦
    (((continuous_apply i).comp (continuous_iff_continuousAt.mpr fun t ↦
      (hx₁_d t).continuousAt)).norm.pow 2)
  have hint_x₂ : Continuous (fun t ↦ ∑ i : Fin N, ‖x₂ t i‖ ^ 2) := continuous_sum_fin _ fun i ↦
    (((continuous_apply i).comp (continuous_iff_continuousAt.mpr fun t ↦
      (hx₂_d t).continuousAt)).norm.pow 2)
  have hsplit : (fun t ↦ ∑ i : Fin N, (‖x₁ t i‖ ^ 2 + ‖x₂ t i‖ ^ 2)) =
      fun t ↦ (∑ i : Fin N, ‖x₁ t i‖ ^ 2) + ∑ i : Fin N, ‖x₂ t i‖ ^ 2 :=
    funext fun _ ↦ Finset.sum_add_distrib
  have hint_add : ∫ t in (0 : ℝ)..T, ∑ i : Fin N, (‖x₁ t i‖ ^ 2 + ‖x₂ t i‖ ^ 2) ≤ B₁ + B₂ := by
    rw [hsplit, intervalIntegral.integral_add (hint_x₁.intervalIntegrable 0 T)
      (hint_x₂.intervalIntegrable 0 T)]; exact add_le_add (hB₁ T hT) (hB₂ T hT)
  have hint_lb : C₀ * T ≤ ∫ t in (0 : ℝ)..T, ∑ i : Fin N, (‖x₁ t i‖ ^ 2 + ‖x₂ t i‖ ^ 2) := by
    rw [hsplit]; exact (by simp [mul_comm] : C₀ * T = ∫ _t in (0 : ℝ)..T, C₀).trans_le
      (intervalIntegral.integral_mono_on hT intervalIntegrable_const
        ((hint_x₁.intervalIntegrable 0 T).add (hint_x₂.intervalIntegrable 0 T))
        (fun t ht ↦ (hsum_ge t ht.1).trans_eq Finset.sum_add_distrib))
  have hCT_eq : C₀ * T = B₁ + B₂ + 1 := mul_div_cancel₀ _ hC₀_pos.ne'
  linarith

/-- **Network small-gain local exponential stability**: `xStar` is locally exponentially
stable when each isolated plant is Hurwitz with $\mathcal{L}_2$ gain `q i ≥ 0`, `M ≥ 0`, and
`(M * Matrix.diagonal q).realSpectralRadius < 1`. -/
theorem exists_ball_localExpDecay_networkSiso {n N : ℕ} (P : SisoPlant n)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {xStar : Fin N → EuclideanSpace ℝ (Fin n)} (heq : IsNetworkEquilibrium P M xStar)
    {A : Fin N → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {b : Fin N → EuclideanSpace ℝ (Fin n)} {C : Fin N → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {q : Fin N → ℝ}
    (hA_deriv : ∀ i, HasFDerivAt (fun x ↦ P.vf x ((M *ᵥ fun j ↦ P.out (xStar j)) i))
      (A i) (xStar i))
    (hb_deriv : ∀ i, HasDerivAt (fun u ↦ P.vf (xStar i) u) (b i)
      ((M *ᵥ fun j ↦ P.out (xStar j)) i))
    (hC_deriv : ∀ i, HasFDerivAt P.out (C i) (xStar i))
    (hA_hurwitz : ∀ i, (A i).IsHurwitzStable) (hgain : ∀ i, HasLinearL2Gain (A i) (b i) (C i) (q i))
    (hρ : (M * Matrix.diagonal q).realSpectralRadius < 1) {r : ℝ} (hr : 0 < r) :
    ∃ δ > (0 : ℝ), δ < r ∧ ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin N → EuclideanSpace ℝ (Fin n),
        (∀ t ≥ (0 : ℝ), HasDerivWithinAt x (networkSisoVf P M (x t)) (Set.Ici 0) t) →
        ‖x 0 - xStar‖ < δ → ∀ t ≥ (0 : ℝ),
          ‖x t - xStar‖ < r ∧ ‖x t - xStar‖ ≤ K * Real.exp (-α * t) * ‖x 0 - xStar‖ :=
  let ⟨δ, ⟨hδ_pos, hδ_lt⟩, K, hK, α, hα, hdec⟩ :=
    ODE.exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable hr heq
      (hasFDerivAt_networkSisoVf P M hA_deriv hb_deriv hC_deriv)
      (isHurwitzStable_networkSisoFDeriv hM hA_hurwitz hgain hρ)
  ⟨δ, hδ_pos, hδ_lt, K, hK, α, hα, fun x hx hx0 ↦
    hdec x (fun t ht ↦ (hx t ht).continuousWithinAt) hx hx0⟩

/-- **Equitable quotient small-gain local exponential stability**: reduces network small-gain
stability to `(Mbar * Matrix.diagonal q).realSpectralRadius < 1` on an `r × r` quotient. -/
theorem exists_ball_localExpDecay_networkSiso_of_equitableQuotient {n N r : ℕ} (P : SisoPlant n)
    {M : Matrix (Fin N) (Fin N) ℝ} (hMnn : ∀ i j, 0 ≤ M i j)
    {π : Fin N → Fin r} {Mbar : Matrix (Fin r) (Fin r) ℝ}
    (hπ : Matrix.IsEquitablePartition π Mbar M) (hsurj : Function.Surjective π)
    {xStar : Fin N → EuclideanSpace ℝ (Fin n)} (heq : IsNetworkEquilibrium P M xStar)
    {A : Fin N → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {b : Fin N → EuclideanSpace ℝ (Fin n)} {C : Fin N → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {q : Fin r → ℝ}
    (hA_deriv : ∀ i, HasFDerivAt (fun x ↦ P.vf x ((M *ᵥ fun j ↦ P.out (xStar j)) i))
      (A i) (xStar i))
    (hb_deriv : ∀ i, HasDerivAt (fun u ↦ P.vf (xStar i) u) (b i)
      ((M *ᵥ fun j ↦ P.out (xStar j)) i))
    (hC_deriv : ∀ i, HasFDerivAt P.out (C i) (xStar i)) (hA_hurwitz : ∀ i, (A i).IsHurwitzStable)
    (hgain : ∀ i, HasLinearL2Gain (A i) (b i) (C i) (q (π i)))
    (hρ : (Mbar * Matrix.diagonal q).realSpectralRadius < 1) {rad : ℝ} (hrad : 0 < rad) :
    ∃ δ > (0 : ℝ), δ < rad ∧ ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin N → EuclideanSpace ℝ (Fin n),
        (∀ t ≥ (0 : ℝ), HasDerivWithinAt x (networkSisoVf P M (x t)) (Set.Ici 0) t) →
        ‖x 0 - xStar‖ < δ → ∀ t ≥ (0 : ℝ),
          ‖x t - xStar‖ < rad ∧ ‖x t - xStar‖ ≤ K * Real.exp (-α * t) * ‖x 0 - xStar‖ :=
  exists_ball_localExpDecay_networkSiso P hMnn heq hA_deriv hb_deriv hC_deriv hA_hurwitz hgain
    ((PaperLib.Matrix.realSpectralRadius_mul_diagonal_eq_quotient hMnn hπ hsurj
      (fun a ↦ by obtain ⟨i, rfl⟩ := hsurj a; exact (hgain i).1)).trans_lt hρ) hrad
end PaperLib.Dynamics
