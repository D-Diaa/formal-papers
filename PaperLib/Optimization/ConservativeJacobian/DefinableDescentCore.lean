module

public import PaperLib.Optimization.ConservativeJacobian.Basic
public import PaperLib.Optimization.ConservativeJacobian.DefinableSetValued
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Piecewise-Linear Interpolation and Limit-Curve Stationarity for Definable Descent

This module provides the continuous-time piecewise-linear interpolation, Arzelà–Ascoli
subsequential limit-curve extraction, and conservative-gradient differential-inclusion
stationarity engine underlying `Optimization.bolte_pauwels_definable_descent`:

- `Optimization.exists_bound_on_compact_of_isConservativeGradient`: uniform norm bound for a
  conservative gradient on compact sets.
- `Optimization.bolte_pauwels_definable_descent_pos`: Bolte–Pauwels convergence under strictly
  positive diminishing square-summable step sizes `α_k > 0`.

## Main declarations

- `Optimization.exists_bound_on_compact_of_isConservativeGradient`
- `Optimization.bolte_pauwels_definable_descent_pos`
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal Pointwise InnerProductSpace

namespace Optimization

section BoltePauwelsCore

/-- Local boundedness of a conservative gradient implies uniform boundedness on compact sets. -/
lemma exists_bound_on_compact_of_isConservativeGradient {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {φ : E → ℝ} {J : E → Set E}
    (hJ : IsConservativeGradient φ J) {K : Set E} (hK : IsCompact K) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ K, ∀ v ∈ J x, ‖v‖ ≤ M := by
  classical
  have hex : ∀ x : E, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ y ∈ U, ∀ v ∈ J y, ‖v‖ ≤ M := by
    intro x
    obtain ⟨U₀, hU₀, M₀, hM₀⟩ := hJ.2.1 x
    obtain ⟨U, hUU₀, hUo, hxU⟩ := _root_.mem_nhds_iff.1 hU₀
    exact ⟨U, hUo, hxU, max M₀ 0, le_max_right M₀ 0,
      fun y hy v hv ↦ (hM₀ y (hUU₀ hy) v hv).trans (le_max_left M₀ 0)⟩
  choose U hUo hxU Mx hMx0 hMx using hex
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hUo fun x _ ↦ mem_iUnion.2 ⟨x, hxU x⟩
  refine ⟨1 + ∑ x ∈ s, Mx x, by positivity [Finset.sum_nonneg (s := s) fun x _ ↦ hMx0 x], ?_⟩
  intro y hy v hv
  obtain ⟨x, hxs, hyx⟩ := mem_iUnion₂.1 (hs hy)
  exact (hMx x y hyx v hv).trans
    ((Finset.single_le_sum (fun z _ ↦ hMx0 z) hxs).trans (by linarith))

private lemma exists_lipschitzOnWith_of_isCompact {E : Type*} [NormedAddCommGroup E]
    {φ : E → ℝ} (hφ : LocallyLipschitz φ) {K : Set E} (hK : IsCompact K) :
    ∃ L : ℝ≥0, LipschitzOnWith L φ K := by
  classical
  have hex : ∀ x : E,
      ∃ Kx : ℝ≥0, ∃ r > (0 : ℝ), LipschitzOnWith Kx φ (Metric.ball x (2 * r)) := by
    intro x
    obtain ⟨Kx, U, hU, hlip⟩ := hφ x
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨Kx, r / 2, half_pos hr, hlip.mono ?_⟩
    rwa [mul_div_cancel₀ r two_ne_zero]
  choose Kx rx hrx hlipx using hex
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x ↦ Metric.ball x (rx x))
    (fun _ ↦ Metric.isOpen_ball) fun x _ ↦ mem_iUnion.2 ⟨x, Metric.mem_ball_self (hrx x)⟩
  let r₀ : ℝ := if hne : s.Nonempty then s.inf' hne rx else 1
  have hr₀ : 0 < r₀ := by
    dsimp only [r₀]
    split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).2 fun x _ ↦ hrx x
    · exact zero_lt_one
  obtain ⟨B, hB⟩ := (hK.image hφ.continuous).isBounded.subset_closedBall (0 : ℝ)
  let B₀ : ℝ := max B 0
  have hB₀ : ∀ y ∈ K, |φ y| ≤ B₀ := fun y hy ↦ by
    have hmem := hB (mem_image_of_mem φ hy)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    exact hmem.trans (le_max_left B 0)
  let L₀ : ℝ≥0 := s.sup Kx
  let L₁ : ℝ≥0 := ⟨2 * B₀ / r₀, by positivity⟩
  refine ⟨max L₀ L₁, LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  by_cases hlt : dist y z < r₀
  · obtain ⟨x, hxs, hyx⟩ := mem_iUnion₂.1 (hs hy)
    have hne : s.Nonempty := ⟨x, hxs⟩
    have hr₀_le : r₀ ≤ rx x := by
      simp only [r₀, hne, ↓reduceDIte]
      exact Finset.inf'_le rx hxs
    have hy2 : y ∈ Metric.ball x (2 * rx x) := Metric.ball_subset_ball (by linarith [hrx x]) hyx
    have hz2 : z ∈ Metric.ball x (2 * rx x) := by
      rw [Metric.mem_ball] at hyx ⊢
      linarith [dist_triangle z y x, dist_comm z y]
    exact ((hlipx x).dist_le_mul y hy2 z hz2).trans
      (mul_le_mul_of_nonneg_right
        (NNReal.coe_le_coe.2 ((Finset.le_sup hxs).trans (le_max_left L₀ L₁))) dist_nonneg)
  · push Not at hlt
    calc
      dist (φ y) (φ z) = |φ y - φ z| := Real.dist_eq _ _
      _ ≤ |φ y| + |φ z| := abs_sub _ _
      _ ≤ 2 * B₀ := by linarith [hB₀ y hy, hB₀ z hz]
      _ = (2 * B₀ / r₀) * r₀ := by field_simp [hr₀.ne']
      _ ≤ (L₁ : ℝ) * dist y z :=
          mul_le_mul_of_nonneg_left hlt (by positivity)
      _ ≤ (max L₀ L₁ : ℝ≥0) * dist y z :=
          mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (le_max_right L₀ L₁)) dist_nonneg

private lemma mem_convexHull_of_tendsto_compact {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {S K : Set V} (hS : IsCompact S) (hK : IsCompact K)
    {T : ℕ → Set V} (hTK : ∀ n, T n ⊆ K) {xs : ℕ → V} (hx : ∀ n, xs n ∈ convexHull ℝ (T n))
    {x : V} (hlim : Tendsto xs atTop (𝓝 x))
    (hlimT : ∀ {a : ℕ → V} {a₀ : V} {ψ : ℕ → ℕ}, StrictMono ψ →
      (∀ n, a n ∈ T (ψ n)) → Tendsto a atTop (𝓝 a₀) → a₀ ∈ S) :
    x ∈ convexHull ℝ S := by
  by_contra hnot
  obtain ⟨Λ, α, hlt, hgt⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ S)
      (hS.convexHull (𝕜 := ℝ)).isClosed hnot
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (((Λ.continuous.tendsto x).comp hlim).eventually (Ioi_mem_nhds hgt))
  choose y hyT hyα using fun n : ℕ ↦ show ∃ y ∈ T (n + N), α < Λ y by
    by_contra h
    push Not at h
    have hsub : convexHull ℝ (T (n + N)) ⊆ {z | Λ z ≤ α} :=
      convexHull_min h ((convex_Iic α).linear_preimage Λ.toLinearMap)
    exact (hN (n + N) (Nat.le_add_left N n)).not_ge (hsub (hx (n + N)))
  obtain ⟨y₀, _, ψ, hψ, hy_lim⟩ := hK.tendsto_subseq fun n ↦ hTK (n + N) (hyT n)
  exact (hlt y₀ (subset_convexHull ℝ S
    (hlimT (ψ := fun n ↦ ψ n + N) (fun _ _ hab ↦ Nat.add_lt_add_right (hψ hab) N)
      (fun n ↦ hyT (ψ n)) hy_lim))).not_ge
    (ge_of_tendsto ((Λ.continuous.tendsto y₀).comp hy_lim) (.of_forall fun n ↦ (hyα (ψ n)).le))

private noncomputable def cumStepTime (α : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, α i

private lemma cumStepTime_zero (α : ℕ → ℝ) : cumStepTime α 0 = 0 := by
  simp [cumStepTime]

private lemma cumStepTime_succ (α : ℕ → ℝ) (k : ℕ) :
    cumStepTime α (k + 1) = cumStepTime α k + α k := by
  simp [cumStepTime, Finset.sum_range_succ]

private lemma cumStepTime_strictMono {α : ℕ → ℝ} (hα : ∀ k, 0 < α k) :
    StrictMono (cumStepTime α) :=
  strictMono_nat_of_lt_succ fun k ↦ by rw [cumStepTime_succ]; linarith [hα k]

private lemma cumStepTime_tendsto_atTop {α : ℕ → ℝ} (hα : ∀ k, 0 < α k)
    (hα_sum : ¬ Summable α) : Tendsto (cumStepTime α) atTop atTop :=
  (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun j ↦ (hα j).le)).1 hα_sum

private noncomputable def stepIdx (τ : ℕ → ℝ) (t : ℝ) : ℕ :=
  by classical exact if h : ∃ i : ℕ, t < τ (i + 1) then Nat.find h else 0

private lemma stepIdx_spec {τ : ℕ → ℝ} (hτ0 : τ 0 = 0) (hτ_mono : StrictMono τ)
    (hτ_lim : Tendsto τ atTop atTop) {t : ℝ} (ht : 0 ≤ t) :
    τ (stepIdx τ t) ≤ t ∧ t < τ (stepIdx τ t + 1) := by
  classical
  have hex : ∃ i : ℕ, t < τ (i + 1) := by
    obtain ⟨m, hm⟩ := (tendsto_atTop.1 hτ_lim (t + 1)).exists
    exact ⟨m, by linarith [hτ_mono.monotone (Nat.le_succ m)]⟩
  have hdef : stepIdx τ t = Nat.find hex := dite_eq_left hex
  rw [hdef]
  refine ⟨?_, Nat.find_spec hex⟩
  cases h : Nat.find hex with
  | zero => rw [hτ0]; exact ht
  | succ j =>
    have hnot : ¬ (t < τ (j + 1)) := Nat.find_min hex (h ▸ Nat.lt_succ_self j)
    exact not_lt.1 hnot

private lemma stepIdx_eq_of_mem_Ico {τ : ℕ → ℝ} (hτ_mono : StrictMono τ) {t : ℝ} {k : ℕ}
    (ht : t ∈ Ico (τ k) (τ (k + 1))) (h0 : 0 ≤ t) (hτ0 : τ 0 = 0)
    (hτ_lim : Tendsto τ atTop atTop) :
    stepIdx τ t = k := by
  obtain ⟨hle, hlt⟩ := stepIdx_spec hτ0 hτ_mono hτ_lim h0
  rcases lt_trichotomy (stepIdx τ t) k with hlt_k | heq | hgt_k
  · exfalso
    have h1 : τ (stepIdx τ t + 1) ≤ τ k := hτ_mono.monotone (Nat.succ_le_of_lt hlt_k)
    linarith [ht.1]
  · exact heq
  · exfalso
    have h1 : τ (k + 1) ≤ τ (stepIdx τ t) := hτ_mono.monotone (Nat.succ_le_of_lt hgt_k)
    linarith [ht.2]

private lemma stepIdx_mono {τ : ℕ → ℝ} (hτ0 : τ 0 = 0) (hτ_mono : StrictMono τ)
    (hτ_lim : Tendsto τ atTop atTop) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) :
    stepIdx τ t₁ ≤ stepIdx τ t₂ := by
  obtain ⟨_, hlt₁⟩ := stepIdx_spec hτ0 hτ_mono hτ_lim ht₁
  obtain ⟨hle₂, _⟩ := stepIdx_spec hτ0 hτ_mono hτ_lim (ht₁.trans h12)
  by_contra hnot
  push Not at hnot
  have hle : τ (stepIdx τ t₂ + 1) ≤ τ (stepIdx τ t₁) :=
    hτ_mono.monotone (Nat.succ_le_of_lt hnot)
  linarith

private noncomputable def linInterp {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x p : ℕ → E) (τ : ℕ → ℝ) (t : ℝ) : E :=
  let k := stepIdx τ t
  x k - (t - τ k) • p k

private lemma linInterp_apply_Icc {E : Type*} [AddCommGroup E] [Module ℝ E]
    {x p : ℕ → E} {α : ℕ → ℝ} (hstep : ∀ k, x (k + 1) = x k - α k • p k)
    (hα : ∀ k, 0 < α k) (hα_sum : ¬ Summable α) (k : ℕ) {t : ℝ}
    (ht : t ∈ Icc (cumStepTime α k) (cumStepTime α (k + 1))) :
    linInterp x p (cumStepTime α) t = x k - (t - cumStepTime α k) • p k := by
  let τ := cumStepTime α
  have hτ0 : τ 0 = 0 := cumStepTime_zero α
  have hτ_mono : StrictMono τ := cumStepTime_strictMono hα
  have hτ_lim : Tendsto τ atTop atTop := cumStepTime_tendsto_atTop hα hα_sum
  have ht0 : 0 ≤ t := (hτ0 ▸ hτ_mono.monotone (Nat.zero_le k)).trans ht.1
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · have hidx : stepIdx τ (τ (k + 1)) = k + 1 :=
      stepIdx_eq_of_mem_Ico hτ_mono ⟨le_rfl, hτ_mono (Nat.lt_succ_self (k + 1))⟩
        (hτ0 ▸ hτ_mono.monotone (Nat.zero_le (k + 1))) hτ0 hτ_lim
    have hτk : τ (k + 1) = τ k + α k := cumStepTime_succ α k
    change linInterp x p τ (τ (k + 1)) = x k - (τ (k + 1) - τ k) • p k
    dsimp only [linInterp]
    rw [hidx, sub_self, zero_smul, sub_zero, hstep k, hτk, add_sub_cancel_left]
  · have hidx : stepIdx τ t = k := stepIdx_eq_of_mem_Ico hτ_mono ⟨ht.1, hlt⟩ ht0 hτ0 hτ_lim
    change linInterp x p τ t = x k - (t - τ k) • p k
    dsimp only [linInterp]
    rw [hidx]

private lemma linInterp_cumStepTime {E : Type*} [AddCommGroup E] [Module ℝ E]
    {x p : ℕ → E} {α : ℕ → ℝ} (hstep : ∀ k, x (k + 1) = x k - α k • p k)
    (hα : ∀ k, 0 < α k) (hα_sum : ¬ Summable α) (k : ℕ) :
    linInterp x p (cumStepTime α) (cumStepTime α k) = x k := by
  have h := linInterp_apply_Icc hstep hα hα_sum k
    ⟨le_rfl, (cumStepTime_strictMono hα (Nat.lt_succ_self k)).le⟩
  simpa using h

private lemma linInterp_mem_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x p : ℕ → E} {α : ℕ → ℝ} {R : ℝ}
    (hstep : ∀ k, x (k + 1) = x k - α k • p k) (hx_bd : ∀ k, ‖x k‖ ≤ R)
    (hα : ∀ k, 0 < α k) (hα_sum : ¬ Summable α) {t : ℝ} (ht : 0 ≤ t) :
    linInterp x p (cumStepTime α) t ∈ Metric.closedBall (0 : E) R := by
  let τ := cumStepTime α
  obtain ⟨hle, _⟩ := stepIdx_spec (cumStepTime_zero α) (cumStepTime_strictMono hα)
    (cumStepTime_tendsto_atTop hα hα_sum) ht
  set k := stepIdx τ t
  let θ : ℝ := (t - τ k) / α k
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.2 hle) (hα k).le
  have hθ1 : θ ≤ 1 := (div_le_one (hα k)).2 (by linarith [cumStepTime_succ α k])
  have hcomb : linInterp x p τ t = (1 - θ) • x k + θ • x (k + 1) := by
    have hmul : θ * α k = t - τ k := div_mul_cancel₀ _ (hα k).ne'
    dsimp only [linInterp]
    rw [hstep k, ← hmul]
    module
  rw [hcomb]
  refine convex_closedBall (0 : E) R ?_ ?_ (sub_nonneg.2 hθ1) hθ0 (sub_add_cancel 1 θ)
  · rw [Metric.mem_closedBall, dist_zero_right]; exact hx_bd k
  · rw [Metric.mem_closedBall, dist_zero_right]; exact hx_bd (k + 1)

private lemma linInterp_lipschitzOnWith {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x p : ℕ → E} {α : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hstep : ∀ k, x (k + 1) = x k - α k • p k) (hp_bd : ∀ k, ‖p k‖ ≤ M)
    (hα : ∀ k, 0 < α k) (hα_sum : ¬ Summable α) :
    LipschitzOnWith ⟨M, hM⟩ (linInterp x p (cumStepTime α)) (Ici 0) := by
  let τ := cumStepTime α
  have hτ0 : τ 0 = 0 := cumStepTime_zero α
  have hτ_mono : StrictMono τ := cumStepTime_strictMono hα
  have hτ_lim : Tendsto τ atTop atTop := cumStepTime_tendsto_atTop hα hα_sum
  have hsingle : ∀ k t₁ t₂, t₁ ∈ Icc (τ k) (τ (k + 1)) → t₂ ∈ Icc (τ k) (τ (k + 1)) →
      ‖linInterp x p τ t₂ - linInterp x p τ t₁‖ ≤ M * |t₂ - t₁| := by
    intro k t₁ t₂ ht₁ ht₂
    rw [linInterp_apply_Icc hstep hα hα_sum k ht₁, linInterp_apply_Icc hstep hα hα_sum k ht₂]
    have hsub : (x k - (t₂ - τ k) • p k) - (x k - (t₁ - τ k) • p k) = -(t₂ - t₁) • p k := by
      module
    rw [hsub, norm_smul, norm_neg, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hp_bd k) (abs_nonneg _)
  have hind : ∀ m : ℕ, ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ →
      stepIdx τ t₂ ≤ stepIdx τ t₁ + m →
        ‖linInterp x p τ t₂ - linInterp x p τ t₁‖ ≤ M * (t₂ - t₁) := by
    intro m
    induction m with
    | zero =>
      intro t₁ t₂ ht₁ h12 hidx
      have hge := stepIdx_mono hτ0 hτ_mono hτ_lim ht₁ h12
      have heq : stepIdx τ t₂ = stepIdx τ t₁ := le_antisymm hidx (by omega)
      set k := stepIdx τ t₁
      obtain ⟨hle₁, hlt₁⟩ := stepIdx_spec hτ0 hτ_mono hτ_lim ht₁
      obtain ⟨hle₂, hlt₂⟩ := stepIdx_spec hτ0 hτ_mono hτ_lim (ht₁.trans h12)
      rw [heq] at hle₂ hlt₂
      have h := hsingle k t₁ t₂ ⟨hle₁, hlt₁.le⟩ ⟨hle₂, hlt₂.le⟩
      rwa [abs_of_nonneg (sub_nonneg.2 h12)] at h
    | succ m ih =>
      intro t₁ t₂ ht₁ h12 hidx
      by_cases hle_m : stepIdx τ t₂ ≤ stepIdx τ t₁ + m
      · exact ih t₁ t₂ ht₁ h12 hle_m
      · set k₁ := stepIdx τ t₁
        set s := τ (k₁ + 1)
        obtain ⟨hle₁, hlt₁⟩ := stepIdx_spec hτ0 hτ_mono hτ_lim ht₁
        obtain ⟨hle₂, _⟩ := stepIdx_spec hτ0 hτ_mono hτ_lim (ht₁.trans h12)
        have hs0 : 0 ≤ s := hτ0 ▸ hτ_mono.monotone (Nat.zero_le (k₁ + 1))
        have hs_le : s ≤ t₂ := (hτ_mono.monotone (by omega : k₁ + 1 ≤ stepIdx τ t₂)).trans hle₂
        have hs_idx : stepIdx τ s = k₁ + 1 :=
          stepIdx_eq_of_mem_Ico hτ_mono ⟨le_rfl, hτ_mono (Nat.lt_succ_self (k₁ + 1))⟩
            hs0 hτ0 hτ_lim
        have hpart1 : ‖linInterp x p τ s - linInterp x p τ t₁‖ ≤ M * (s - t₁) := by
          have hs_mem : s ∈ Icc (τ k₁) (τ (k₁ + 1)) :=
            ⟨(hτ_mono (Nat.lt_succ_self k₁)).le, le_rfl⟩
          have h := hsingle k₁ t₁ s ⟨hle₁, hlt₁.le⟩ hs_mem
          rwa [abs_of_nonneg (sub_nonneg.2 hlt₁.le)] at h
        have hpart2 : ‖linInterp x p τ t₂ - linInterp x p τ s‖ ≤ M * (t₂ - s) :=
          ih s t₂ hs0 hs_le (by omega)
        calc
          ‖linInterp x p τ t₂ - linInterp x p τ t₁‖
            ≤ ‖linInterp x p τ t₂ - linInterp x p τ s‖ +
                ‖linInterp x p τ s - linInterp x p τ t₁‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ M * (t₂ - s) + M * (s - t₁) := add_le_add hpart2 hpart1
          _ = M * (t₂ - t₁) := by ring
  let M_nn : ℝ≥0 := ⟨M, hM⟩
  change LipschitzOnWith M_nn (linInterp x p τ) (Ici 0)
  refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
  have hM_coe : (M_nn : ℝ) = M := rfl
  rw [hM_coe]
  rcases le_total t₁ t₂ with h12 | h21
  · rw [dist_eq_norm, norm_sub_rev, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h12)]
    exact hind (stepIdx τ t₂ - stepIdx τ t₁) t₁ t₂ ht₁ h12 (by omega)
  · rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h21)]
    exact hind (stepIdx τ t₁ - stepIdx τ t₂) t₂ t₁ ht₂ h21 (by omega)

private def overlapLen (τ : ℕ → ℝ) (a b : ℝ) (k : ℕ) : ℝ :=
  max 0 (min b (τ (k + 1)) - max a (τ k))

private lemma overlapLen_nonneg (τ : ℕ → ℝ) (a b : ℝ) (k : ℕ) : 0 ≤ overlapLen τ a b k :=
  le_max_left 0 _

private lemma linInterp_sub_eq_sum_overlapLen {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x p : ℕ → E} {α : ℕ → ℝ} (hstep : ∀ k, x (k + 1) = x k - α k • p k)
    (hα : ∀ k, 0 < α k) (hα_sum : ¬ Summable α) :
    ∀ (N : ℕ) {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ cumStepTime α N →
      (linInterp x p (cumStepTime α) b - linInterp x p (cumStepTime α) a =
        - ∑ k ∈ Finset.range N, overlapLen (cumStepTime α) a b k • p k) ∧
      (∑ k ∈ Finset.range N, overlapLen (cumStepTime α) a b k = b - a) := by
  let τ := cumStepTime α
  have hτ0 : τ 0 = 0 := cumStepTime_zero α
  have hτ_mono : StrictMono τ := cumStepTime_strictMono hα
  intro N
  change ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ τ N →
    (linInterp x p τ b - linInterp x p τ a = - ∑ k ∈ Finset.range N, overlapLen τ a b k • p k) ∧
    (∑ k ∈ Finset.range N, overlapLen τ a b k = b - a)
  induction N with
  | zero =>
    intro a b ha hab hb0
    rw [hτ0] at hb0
    have ha0 : a = 0 := le_antisymm (hab.trans hb0) ha
    have hb0' : b = 0 := le_antisymm hb0 (ha.trans hab)
    subst ha0 hb0'
    simp
  | succ N ih =>
    intro a b ha hab hbN1
    by_cases hbN : b ≤ τ N
    · obtain ⟨hvec, hlen⟩ := ih ha hab hbN
      have hzero : overlapLen τ a b N = 0 := by
        dsimp only [overlapLen]
        rw [max_eq_left_iff, sub_nonpos]
        exact (min_le_left b (τ (N + 1))).trans (hbN.trans (le_max_right a (τ N)))
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hzero, zero_smul, add_zero, add_zero]
      exact ⟨hvec, hlen⟩
    · push Not at hbN
      by_cases haN : a ≤ τ N
      · obtain ⟨hvec1, hlen1⟩ := ih ha haN le_rfl
        have hagree : ∀ k ∈ Finset.range N, overlapLen τ a (τ N) k = overlapLen τ a b k := by
          intro k hk
          have hkN : τ (k + 1) ≤ τ N := hτ_mono.monotone (Nat.succ_le_of_lt (Finset.mem_range.1 hk))
          dsimp only [overlapLen]
          rw [min_eq_right hkN, min_eq_right (hkN.trans hbN.le)]
        have hoverN : overlapLen τ a b N = b - τ N := by
          dsimp only [overlapLen]
          rw [min_eq_left hbN1, max_eq_right haN, max_eq_right (sub_nonneg.2 hbN.le)]
        have hpart2 : linInterp x p τ b - linInterp x p τ (τ N) = -(b - τ N) • p N := by
          rw [linInterp_apply_Icc hstep hα hα_sum N ⟨hbN.le, hbN1⟩,
            linInterp_apply_Icc hstep hα hα_sum N ⟨le_rfl, (hτ_mono (Nat.lt_succ_self N)).le⟩]
          module
        have hsum_vec : ∑ k ∈ Finset.range N, overlapLen τ a b k • p k =
            ∑ k ∈ Finset.range N, overlapLen τ a (τ N) k • p k :=
          Finset.sum_congr rfl fun k hk ↦ by rw [hagree k hk]
        have hsum_len : ∑ k ∈ Finset.range N, overlapLen τ a b k = τ N - a :=
          (Finset.sum_congr rfl hagree).symm.trans hlen1
        rw [Finset.sum_range_succ, Finset.sum_range_succ, hsum_vec, hoverN]
        refine ⟨?_, by linarith⟩
        calc
          linInterp x p τ b - linInterp x p τ a
            = (linInterp x p τ b - linInterp x p τ (τ N)) +
                (linInterp x p τ (τ N) - linInterp x p τ a) := (sub_add_sub_cancel _ _ _).symm
          _ = -(b - τ N) • p N + -∑ k ∈ Finset.range N, overlapLen τ a (τ N) k • p k := by
              rw [hpart2, hvec1]
          _ = -(∑ k ∈ Finset.range N, overlapLen τ a (τ N) k • p k + (b - τ N) • p N) := by
              module
      · push Not at haN
        have hzero : ∀ k ∈ Finset.range N, overlapLen τ a b k = 0 := by
          intro k hk
          have hkN : τ (k + 1) ≤ τ N := hτ_mono.monotone (Nat.succ_le_of_lt (Finset.mem_range.1 hk))
          dsimp only [overlapLen]
          rw [max_eq_left_iff, sub_nonpos]
          exact (min_le_right b (τ (k + 1))).trans (hkN.trans (haN.le.trans (le_max_left a (τ k))))
        have hoverN : overlapLen τ a b N = b - a := by
          dsimp only [overlapLen]
          rw [min_eq_left hbN1, max_eq_left haN.le, max_eq_right (sub_nonneg.2 hab)]
        have hpart : linInterp x p τ b - linInterp x p τ a = -(b - a) • p N := by
          rw [linInterp_apply_Icc hstep hα hα_sum N ⟨hbN.le, hbN1⟩,
            linInterp_apply_Icc hstep hα hα_sum N ⟨haN.le, hab.trans hbN1⟩]
          module
        rw [Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_eq_zero (fun k hk ↦ by rw [hzero k hk, zero_smul]),
          Finset.sum_eq_zero hzero, zero_add, zero_add, hoverN, hpart]
        exact ⟨by module, rfl⟩

private lemma linInterp_diff_quot_convex_comb {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x p : ℕ → E} {α : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hstep : ∀ k, x (k + 1) = x k - α k • p k) (hp_bd : ∀ k, ‖p k‖ ≤ M)
    (hα : ∀ k, 0 < α k) (hα_sum : ¬ Summable α) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ (s : Finset ℕ) (w : ℕ → ℝ),
      (∀ k ∈ s, 0 ≤ w k) ∧ (∑ k ∈ s, w k = 1) ∧
      (-(b - a)⁻¹ • (linInterp x p (cumStepTime α) b - linInterp x p (cumStepTime α) a) =
        ∑ k ∈ s, w k • p k) ∧
      (∀ k ∈ s, a < cumStepTime α (k + 1) ∧
        ‖x k - linInterp x p (cumStepTime α) a‖ ≤ M * ((b - a) + α k)) := by
  classical
  let τ := cumStepTime α
  have hτ0 : τ 0 = 0 := cumStepTime_zero α
  have hτ_mono : StrictMono τ := cumStepTime_strictMono hα
  obtain ⟨N, hbN⟩ := (tendsto_atTop.1 (cumStepTime_tendsto_atTop hα hα_sum) b).exists
  obtain ⟨hvec, hlen⟩ := linInterp_sub_eq_sum_overlapLen hstep hα hα_sum N ha hab.le hbN
  let s : Finset ℕ := (Finset.range N).filter fun k ↦ 0 < overlapLen τ a b k
  have hsum_s : ∑ k ∈ s, overlapLen τ a b k = b - a := by
    rw [← hlen]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hns ↦ ?_
    have hnot : ¬ (0 < overlapLen τ a b k) := fun hpos ↦ hns (Finset.mem_filter.2 ⟨hk, hpos⟩)
    exact le_antisymm (not_lt.1 hnot) (overlapLen_nonneg τ a b k)
  let w : ℕ → ℝ := fun k ↦ overlapLen τ a b k / (b - a)
  have hba : 0 < b - a := sub_pos.2 hab
  refine ⟨s, w, fun k _ ↦ div_nonneg (overlapLen_nonneg τ a b k) hba.le, ?_, ?_, fun k hk ↦ ?_⟩
  · simp only [w, ← Finset.sum_div, hsum_s, div_self hba.ne']
  · have hvec_s : ∑ k ∈ Finset.range N, overlapLen τ a b k • p k =
        ∑ k ∈ s, overlapLen τ a b k • p k := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun k hk hns ↦ ?_).symm
      have hnot : ¬ (0 < overlapLen τ a b k) := fun hpos ↦ hns (Finset.mem_filter.2 ⟨hk, hpos⟩)
      rw [le_antisymm (not_lt.1 hnot) (overlapLen_nonneg τ a b k), zero_smul]
    change -(b - a)⁻¹ • (linInterp x p τ b - linInterp x p τ a) = ∑ k ∈ s, w k • p k
    have hvec' : linInterp x p τ b - linInterp x p τ a =
        - ∑ k ∈ Finset.range N, overlapLen τ a b k • p k := hvec
    rw [hvec', smul_neg, neg_smul, neg_neg, hvec_s, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [w]
    rw [div_eq_inv_mul, mul_smul]
  · have hpos : 0 < overlapLen τ a b k := (Finset.mem_filter.1 hk).2
    dsimp only [overlapLen] at hpos
    have hlt_min : max a (τ k) < min b (τ (k + 1)) :=
      sub_pos.1 ((lt_max_iff.1 hpos).resolve_left (lt_irrefl 0))
    have ha_lt : a < τ (k + 1) :=
      (le_max_left a (τ k)).trans_lt (hlt_min.trans_le (min_le_right b _))
    have hτk_lt : τ k < b :=
      (le_max_right a (τ k)).trans_lt (hlt_min.trans_le (min_le_left b _))
    refine ⟨ha_lt, ?_⟩
    let M_nn : ℝ≥0 := ⟨M, hM⟩
    have hlip : LipschitzOnWith M_nn (linInterp x p τ) (Ici 0) :=
      linInterp_lipschitzOnWith hM hstep hp_bd hα hα_sum
    have hτk0 : 0 ≤ τ k := hτ0 ▸ hτ_mono.monotone (Nat.zero_le k)
    have hdist : ‖x k - linInterp x p τ a‖ ≤ M * |τ k - a| := by
      rw [← linInterp_cumStepTime hstep hα hα_sum k, ← dist_eq_norm]
      exact hlip.dist_le_mul (τ k) hτk0 a ha
    refine hdist.trans (mul_le_mul_of_nonneg_left ?_ hM)
    rcases le_total a (τ k) with ha_le | hτ_le
    · rw [abs_of_nonneg (sub_nonneg.2 ha_le)]
      linarith [(hα k).le]
    · rw [abs_of_nonpos (sub_nonpos.2 hτ_le)]
      linarith [cumStepTime_succ α k, sub_nonneg.2 hab.le]

private lemma limit_curve_stationarity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {φ : E → ℝ} (hφ_lip : LocallyLipschitz φ)
    {J : E → Set E} (hJ : IsConservativeGradient φ J)
    {x p : ℕ → E} {α : ℕ → ℝ} {R M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ)
    (hstep : ∀ k, x (k + 1) = x k - α k • p k)
    (hp : ∀ k, p k ∈ J (x k))
    (hx_bd : ∀ k, ‖x k‖ ≤ R)
    (hJ_ball_bd : ∀ y ∈ Metric.closedBall (0 : E) R, ∀ v ∈ J y, ‖v‖ ≤ M)
    (hα : ∀ k, 0 < α k)
    (hα_sum : ¬ Summable α)
    (hα_sq : Summable (fun k ↦ α k ^ 2))
    {T : ℕ → ℝ} (hT0 : ∀ m, 0 ≤ T m) (hT_lim : Tendsto T atTop atTop)
    {γ : ℝ → E}
    (hγ_unif : ∀ ε > 0, ∃ M₀ : ℕ, ∀ m ≥ M₀, ∀ s ∈ Icc (0 : ℝ) δ,
      ‖linInterp x p (cumStepTime α) (T m + s) - γ s‖ < ε)
    (hφ_nondec : φ (γ 0) ≤ φ (γ δ)) :
    (0 : E) ∈ convexHull ℝ (J (γ 0)) := by
  let τ := cumStepTime α
  have hτ_mono : StrictMono τ := cumStepTime_strictMono hα
  have hp_bd : ∀ k, ‖p k‖ ≤ M := fun k ↦
    hJ_ball_bd (x k) (by rw [Metric.mem_closedBall, dist_zero_right]; exact hx_bd k) (p k) (hp k)
  have hα_lim : Tendsto α atTop (𝓝 0) := by
    have hsq := hα_sq.tendsto_atTop_zero
    refine squeeze_zero (fun k ↦ (hα k).le) (fun k ↦ ?_) (by simpa using hsq.sqrt)
    rw [Real.sqrt_sq (hα k).le]
  let M_nn : ℝ≥0 := ⟨M, hM.le⟩
  let δ_nn : ℝ≥0 := ⟨δ, hδ.le⟩
  have hX_lip : LipschitzOnWith M_nn (linInterp x p τ) (Ici 0) :=
    linInterp_lipschitzOnWith hM.le hstep hp_bd hα hα_sum
  have hγ_lip : LipschitzOnWith M_nn γ (Icc (0 : ℝ) δ) := by
    refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨M₀, hM₀⟩ := hγ_unif (ε / 2) (half_pos hε)
    have h1 : ‖linInterp x p τ (T M₀ + s₁) - γ s₁‖ < ε / 2 := hM₀ M₀ le_rfl s₁ hs₁
    have h2 : ‖linInterp x p τ (T M₀ + s₂) - γ s₂‖ < ε / 2 := hM₀ M₀ le_rfl s₂ hs₂
    have hX := hX_lip.dist_le_mul (T M₀ + s₁) (add_nonneg (hT0 M₀) hs₁.1)
      (T M₀ + s₂) (add_nonneg (hT0 M₀) hs₂.1)
    have hdist_eq : dist (T M₀ + s₁) (T M₀ + s₂) = dist s₁ s₂ := by simp [Real.dist_eq]
    rw [hdist_eq] at hX
    calc
      dist (γ s₁) (γ s₂)
        ≤ dist (γ s₁) (linInterp x p τ (T M₀ + s₁)) +
            dist (linInterp x p τ (T M₀ + s₁)) (linInterp x p τ (T M₀ + s₂)) +
            dist (linInterp x p τ (T M₀ + s₂)) (γ s₂) := dist_triangle4 _ _ _ _
      _ ≤ ε / 2 + M * dist s₁ s₂ + ε / 2 := by
          have hM_coe : (M_nn : ℝ) = M := rfl
          rw [hM_coe] at hX
          have h1' : dist (γ s₁) (linInterp x p τ (T M₀ + s₁)) < ε / 2 := by
            rw [dist_comm, dist_eq_norm]; exact h1
          have h2' : dist (linInterp x p τ (T M₀ + s₂)) (γ s₂) < ε / 2 := by
            rw [dist_eq_norm]; exact h2
          linarith
      _ = M * dist s₁ s₂ + ε := by ring
  let ρ : ℝ → E := fun t ↦ γ (δ * t)
  have hρ_maps : MapsTo (fun t : ℝ ↦ δ * t) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) δ) := fun t ht ↦
    ⟨mul_nonneg hδ.le ht.1, by simpa using mul_le_mul_of_nonneg_left ht.2 hδ.le⟩
  have hρ_lip : LipschitzOnWith (M_nn * δ_nn) ρ (Icc (0 : ℝ) 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
    have h := hγ_lip.dist_le_mul (δ * t₁) (hρ_maps ht₁) (δ * t₂) (hρ_maps ht₂)
    have hmul : dist (δ * t₁) (δ * t₂) = δ * dist t₁ t₂ := by
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hδ]
    rw [hmul] at h
    exact h.trans_eq (by
      change M * (δ * dist t₁ t₂) = (M * δ) * dist t₁ t₂
      ring)
  have hρ_ac : IsACPath ρ := by
    rw [isACPath_iff]
    exact (hρ_lip.mono (by rw [uIcc_of_le zero_le_one])).absolutelyContinuousOnInterval
  have hJ_comp : ∀ y : E, IsCompact (J y) := fun y ↦ by
    obtain ⟨U, hU, My, hMy⟩ := hJ.2.1 y
    exact (isCompact_closedBall (0 : E) My).of_isClosed_subset
      (hJ.2.2.1.preimage (continuous_const.prodMk continuous_id))
      fun v hv ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hMy y (mem_of_mem_nhds hU) v hv
  have hdiff_incl : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ ρ t →
      -δ⁻¹ • deriv ρ t ∈ convexHull ℝ (J (ρ t)) := by
    intro t ht hρt
    let s : ℝ := δ * t
    have hs0 : 0 ≤ s := mul_nonneg hδ.le ht.1.le
    obtain ⟨J₀, hJ₀⟩ := exists_nat_one_div_lt (sub_pos.2 ht.2)
    let h : ℕ → ℝ := fun j ↦ δ / ((j + J₀ : ℝ) + 1)
    have hh_pos : ∀ j : ℕ, 0 < h j := fun j ↦ div_pos hδ (by positivity)
    have hsh_le : ∀ j : ℕ, s + h j ≤ δ := fun j ↦ by
      have h1 : (1 : ℝ) / ((j + J₀ : ℝ) + 1) ≤ 1 / ((J₀ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j])
      have h2 : t + 1 / ((j + J₀ : ℝ) + 1) ≤ 1 := by linarith
      calc
        s + h j = δ * (t + 1 / ((j + J₀ : ℝ) + 1)) := by dsimp only [s, h]; ring
        _ ≤ δ * 1 := mul_le_mul_of_nonneg_left h2 hδ.le
        _ = δ := mul_one δ
    let r : ℕ → ℝ := fun j ↦ M * h j + 1 / ((j + J₀ : ℝ) + 1)
    have hr_anti : Antitone r := fun j₁ j₂ h12 ↦ by
      have hcast : ((j₁ + J₀ : ℝ) + 1) ≤ (j₂ + J₀ : ℝ) + 1 := by exact_mod_cast by omega
      have hdiv : 1 / ((j₂ + J₀ : ℝ) + 1) ≤ 1 / ((j₁ + J₀ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hcast
      have hhle : h j₂ ≤ h j₁ := div_le_div_of_nonneg_left hδ.le (by positivity) hcast
      dsimp only [r]
      linarith [mul_le_mul_of_nonneg_left hhle hM.le]
    have hr_lim : Tendsto r atTop (𝓝 0) := by
      have hinv : Tendsto (fun j : ℕ ↦ 1 / ((j + J₀ : ℝ) + 1)) atTop (𝓝 0) := by
        have hcomp := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat J₀)
        refine hcomp.congr fun j ↦ ?_
        simp [one_div, add_assoc]
      have hh_lim : Tendsto h atTop (𝓝 0) := by
        simpa [h, div_eq_mul_inv] using hinv.const_mul δ
      simpa [r] using (hh_lim.const_mul M).add hinv
    let B : ℝ → Set E := fun rad ↦ Metric.closedBall 0 R ∩ Metric.closedBall (γ s) rad
    let J_img : ℝ → Set E := fun rad ↦ Prod.snd '' {q : E × E | q.1 ∈ B rad ∧ q.2 ∈ J q.1}
    have hJ_img_sub : ∀ rad : ℝ, J_img rad ⊆ Metric.closedBall 0 M := by
      rintro rad _ ⟨⟨y, v⟩, ⟨hyB, hvJ⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hJ_ball_bd y hyB.1 v hvJ
    have hJ_img_comp : ∀ rad : ℝ, IsCompact (J_img rad) := fun rad ↦ by
      have hB_comp : IsCompact (B rad) :=
        (isCompact_closedBall 0 R).inter_right Metric.isClosed_closedBall
      have hG_closed : IsClosed {q : E × E | q.1 ∈ B rad ∧ q.2 ∈ J q.1} :=
        ((Metric.isClosed_closedBall.inter Metric.isClosed_closedBall).preimage
          continuous_fst).inter hJ.2.2.1
      have hG_sub : {q : E × E | q.1 ∈ B rad ∧ q.2 ∈ J q.1} ⊆ B rad ×ˢ Metric.closedBall 0 M :=
        fun q hq ↦ ⟨hq.1, by
          rw [Metric.mem_closedBall, dist_zero_right]; exact hJ_ball_bd q.1 hq.1.1 q.2 hq.2⟩
      exact ((hB_comp.prod (isCompact_closedBall 0 M)).of_isClosed_subset
        hG_closed hG_sub).image continuous_snd
    have hMα_lim : Tendsto (fun k ↦ M * α k) atTop (𝓝 0) := by
      simpa using hα_lim.const_mul M
    have hquot_mem : ∀ (j₀ j : ℕ), j₀ ≤ j →
        -(h j)⁻¹ • (γ (s + h j) - γ s) ∈ convexHull ℝ (J_img (r j₀)) := by
      intro j₀ j hj₀
      rw [← ((hJ_img_comp (r j₀)).convexHull (𝕜 := ℝ)).isClosed.closure_eq,
        Metric.mem_closure_iff]
      intro ε hε
      let denom : ℝ := (j + J₀ : ℝ) + 1
      have hdenom : 0 < denom := by positivity
      obtain ⟨K₀, hK₀⟩ := eventually_atTop.1
        (hMα_lim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * denom))))
      obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 (hT_lim.eventually (Ici_mem_atTop (τ (K₀ + 1))))
      let η : ℝ := min (1 / (2 * denom)) ((h j * ε) / 4)
      have hη : 0 < η := lt_min (by positivity) (by positivity [hh_pos j])
      obtain ⟨M₂, hM₂⟩ := hγ_unif η hη
      let m : ℕ := max M₁ M₂
      have hm1 : τ (K₀ + 1) ≤ T m + s := by linarith [mem_Ici.1 (hM₁ m (le_max_left M₁ M₂))]
      have hm2_s : ‖linInterp x p τ (T m + s) - γ s‖ < η :=
        hM₂ m (le_max_right M₁ M₂) s ⟨hs0, (hsh_le j).trans' (by linarith [hh_pos j])⟩
      have hm2_sh : ‖linInterp x p τ (T m + s + h j) - γ (s + h j)‖ < η := by
        simpa [add_assoc] using
          hM₂ m (le_max_right M₁ M₂) (s + h j) ⟨by linarith [hh_pos j], hsh_le j⟩
      let q_m : E := -(h j)⁻¹ • (linInterp x p τ (T m + s + h j) - linInterp x p τ (T m + s))
      refine ⟨q_m, ?_, ?_⟩
      · obtain ⟨s_pos, w, hw0, hw1, hq_eq, hk_prop⟩ :=
          linInterp_diff_quot_convex_comb hM.le hstep hp_bd hα hα_sum
            (add_nonneg (hT0 m) hs0) (by linarith [hh_pos j] : T m + s < T m + s + h j)
        have hsub_eq : (T m + s + h j) - (T m + s) = h j := by ring
        rw [hsub_eq] at hq_eq hk_prop
        change -(h j)⁻¹ • (linInterp x p τ (T m + s + h j) - linInterp x p τ (T m + s)) =
          ∑ k ∈ s_pos, w k • p k at hq_eq
        dsimp only [q_m]
        rw [hq_eq]
        refine (convex_convexHull ℝ (J_img (r j₀))).sum_mem hw0 hw1 fun k hk ↦ ?_
        refine subset_convexHull ℝ (J_img (r j₀)) ⟨⟨x k, p k⟩, ⟨⟨?_, ?_⟩, hp k⟩, rfl⟩
        · rw [Metric.mem_closedBall, dist_zero_right]; exact hx_bd k
        · obtain ⟨hτ_gt, hxk_dist⟩ := hk_prop k hk
          have hK_lt : K₀ < k := by
            have hlt : τ (K₀ + 1) < τ (k + 1) := hm1.trans_lt hτ_gt
            have hlt' : K₀ + 1 < k + 1 := (hτ_mono.lt_iff_lt).1 hlt
            omega
          have hαk : M * α k < 1 / (2 * denom) := hK₀ k hK_lt.le
          have hXs : ‖linInterp x p τ (T m + s) - γ s‖ < 1 / (2 * denom) :=
            hm2_s.trans_le (min_le_left _ _)
          change ‖x k - linInterp x p τ (T m + s)‖ ≤ M * (h j + α k) at hxk_dist
          rw [Metric.mem_closedBall, dist_eq_norm]
          calc
            ‖x k - γ s‖
              ≤ ‖x k - linInterp x p τ (T m + s)‖ + ‖linInterp x p τ (T m + s) - γ s‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ M * (h j + α k) + ‖linInterp x p τ (T m + s) - γ s‖ :=
                add_le_add hxk_dist le_rfl
            _ = M * h j + M * α k + ‖linInterp x p τ (T m + s) - γ s‖ := by ring
            _ ≤ M * h j + 1 / (2 * denom) + 1 / (2 * denom) := by linarith
            _ = r j := by
                dsimp only [r, denom]
                field_simp [hdenom.ne']
                ring
            _ ≤ r j₀ := hr_anti hj₀
      · rw [dist_eq_norm, norm_sub_rev]
        have hdiff_eq : q_m - (-(h j)⁻¹ • (γ (s + h j) - γ s)) =
            -(h j)⁻¹ • ((linInterp x p τ (T m + s + h j) - γ (s + h j)) -
              (linInterp x p τ (T m + s) - γ s)) := by
          dsimp only [q_m]; module
        rw [hdiff_eq, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hh_pos j))]
        have h1 : ‖linInterp x p τ (T m + s + h j) - γ (s + h j)‖ < (h j * ε) / 4 :=
          hm2_sh.trans_le (min_le_right _ _)
        have h2 : ‖linInterp x p τ (T m + s) - γ s‖ < (h j * ε) / 4 :=
          hm2_s.trans_le (min_le_right _ _)
        calc
          (h j)⁻¹ * ‖(linInterp x p τ (T m + s + h j) - γ (s + h j)) -
              (linInterp x p τ (T m + s) - γ s)‖
            ≤ (h j)⁻¹ * (‖linInterp x p τ (T m + s + h j) - γ (s + h j)‖ +
                ‖linInterp x p τ (T m + s) - γ s‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.2 (hh_pos j).le)
          _ ≤ (h j)⁻¹ * ((h j * ε) / 4 + (h j * ε) / 4) :=
              mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 (hh_pos j).le)
          _ = ε / 2 := by field_simp [(hh_pos j).ne']; ring
          _ < ε := half_lt_self hε
    have hslope_lim : Tendsto (fun j : ℕ ↦ -(h j)⁻¹ • (γ (s + h j) - γ s)) atTop
        (𝓝 (-δ⁻¹ • deriv ρ t)) := by
      let u : ℕ → ℝ := fun j ↦ t + ((j + J₀ : ℝ) + 1)⁻¹
      have hu_nhds : Tendsto u atTop (𝓝[≠] t) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, .of_forall fun j ↦ ?_⟩
        · have hinv : Tendsto (fun j : ℕ ↦ ((j + J₀ : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
            have hcomp := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
              (tendsto_add_atTop_nat J₀)
            refine hcomp.congr fun j ↦ ?_
            simp [one_div, add_assoc]
          simpa [u] using hinv.const_add t
        · exact ne_of_gt (lt_add_of_pos_right t (inv_pos.2 (by positivity)))
      have hsl := (hasDerivAt_iff_tendsto_slope.1 hρt.hasDerivAt).comp hu_nhds
      have hrewrite : (fun j : ℕ ↦ -(h j)⁻¹ • (γ (s + h j) - γ s)) =
          fun j : ℕ ↦ -δ⁻¹ • slope ρ t (u j) := by
        ext j
        have hpos : (0 : ℝ) < (j + J₀ : ℝ) + 1 := by positivity
        have hu_sub : u j - t = ((j + J₀ : ℝ) + 1)⁻¹ := add_sub_cancel_left t _
        have hγ_eq : γ (s + h j) = ρ (u j) := by
          dsimp only [ρ, s, h, u]
          congr 1; field_simp [hpos.ne']
        have hγ0 : γ s = ρ t := rfl
        rw [hγ_eq, hγ0, slope_def_module, hu_sub, inv_inv]
        dsimp only [h]
        rw [inv_div, div_eq_inv_mul, neg_smul, neg_smul, mul_smul]
      rw [hrewrite]
      exact hsl.const_smul (-δ⁻¹)
    have hmem_all : ∀ j₀ : ℕ, -δ⁻¹ • deriv ρ t ∈ convexHull ℝ (J_img (r j₀)) := fun j₀ ↦
      ((hJ_img_comp (r j₀)).convexHull (𝕜 := ℝ)).isClosed.mem_of_tendsto hslope_lim
        (eventually_atTop.2 ⟨j₀, fun j hj ↦ hquot_mem j₀ j hj⟩)
    refine mem_convexHull_of_tendsto_compact (hJ_comp (ρ t)) (isCompact_closedBall 0 M)
      (fun j₀ ↦ hJ_img_sub (r j₀)) hmem_all tendsto_const_nhds ?_
    rintro a a₀ ψ hψ ha ha_lim
    choose y hyB hay using fun m ↦ show ∃ y ∈ B (r (ψ m)), a m ∈ J y by
      obtain ⟨⟨y, v⟩, ⟨hyB, hvJ⟩, rfl⟩ := ha m
      exact ⟨y, hyB, hvJ⟩
    have hy_lim : Tendsto y atTop (𝓝 (γ s)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ?_) (hr_lim.comp hψ.tendsto_atTop)
      exact Metric.mem_closedBall.1 (hyB m).2
    have hρt_eq : ρ t = γ s := rfl
    rw [hρt_eq]
    exact hJ.2.2.1.mem_of_tendsto (hy_lim.prodMk_nhds ha_lim) (.of_forall hay)
  have hae_chain := (ae_restrict_iff' measurableSet_Icc).1 (hJ.convexHull.2.2.2 ρ hρ_ac)
  have hae_ne0 : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) := by rw [ae_iff]; simp
  have hae_ne1 : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := by rw [ae_iff]; simp
  have hae_formula : ∀ᵐ t ∂volume, t ∈ Ioo (0 : ℝ) 1 →
      DifferentiableAt ℝ ρ t ∧ -deriv (φ ∘ ρ) t = δ⁻¹ * ‖deriv ρ t‖ ^ 2 := by
    filter_upwards [hae_chain, hρ_ac.ae_differentiableAt] with t ht_ch ht_diff htIoo
    have htIcc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self htIoo
    have hρt : DifferentiableAt ℝ ρ t := ht_diff htIcc
    refine ⟨hρt, ?_⟩
    have hv : -δ⁻¹ • deriv ρ t ∈ convexHull ℝ (J (ρ t)) := hdiff_incl t htIoo hρt
    have hchain := (ht_ch htIcc).2 hρt (-δ⁻¹ • deriv ρ t) hv
    rw [hchain, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    ring
  have hae_nonneg_ae : ∀ᵐ t ∂volume, t ∈ Icc (0 : ℝ) 1 → 0 ≤ -deriv (φ ∘ ρ) t := by
    filter_upwards [hae_formula, hae_ne0, hae_ne1] with t ht_f ht0 ht1 htIcc
    have htIoo : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne htIcc.1 ht0.symm, lt_of_le_of_ne htIcc.2 ht1⟩
    rw [(ht_f htIoo).2]
    positivity
  have hae_nonneg : 0 ≤ᵐ[volume.restrict (Icc 0 1)] (fun t ↦ -deriv (φ ∘ ρ) t) :=
    (ae_restrict_iff' measurableSet_Icc).2 hae_nonneg_ae
  have hφρ_ac : AbsolutelyContinuousOnInterval (φ ∘ ρ) 0 1 :=
    hρ_ac.comp_locallyLipschitz hφ_lip
  have hint_eq : ∫ t in (0 : ℝ)..1, (-deriv (φ ∘ ρ) t) = φ (γ 0) - φ (γ δ) := by
    rw [intervalIntegral.integral_neg, hφρ_ac.integral_deriv_eq_sub]
    have h0 : (φ ∘ ρ) 0 = φ (γ 0) := by simp [ρ]
    have h1 : (φ ∘ ρ) 1 = φ (γ δ) := by simp [ρ]
    rw [h0, h1]
    ring
  have hint_zero : ∫ t in (0 : ℝ)..1, (-deriv (φ ∘ ρ) t) = 0 := by
    refine le_antisymm ?_ (intervalIntegral.integral_nonneg_of_ae_restrict zero_le_one hae_nonneg)
    linarith [hφ_nondec, hint_eq]
  have hae_deriv_zero : (fun t ↦ -deriv (φ ∘ ρ) t) =ᵐ[volume.restrict (Ioc 0 1)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one
      (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hae_nonneg)
      hφρ_ac.intervalIntegrable_deriv.neg).1 hint_zero
  have hae_hasDeriv : ∀ᵐ t ∂volume, t ∈ uIcc (0 : ℝ) 1 → HasDerivAt ρ 0 t := by
    have hae_z := (ae_restrict_iff' measurableSet_Ioc).1 hae_deriv_zero
    filter_upwards [hae_formula, hae_z, hae_ne0, hae_ne1] with t ht_f ht_z ht0 ht1 htIcc
    rw [uIcc_of_le zero_le_one] at htIcc
    have htIoo : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne htIcc.1 ht0.symm, lt_of_le_of_ne htIcc.2 ht1⟩
    obtain ⟨hρt, hform⟩ := ht_f htIoo
    have hz : -deriv (φ ∘ ρ) t = 0 := ht_z (Ioo_subset_Ioc_self htIoo)
    rw [hz] at hform
    have hsq0 : ‖deriv ρ t‖ ^ 2 = 0 := (mul_eq_zero.1 hform.symm).resolve_left (inv_pos.2 hδ).ne'
    have hd0 : deriv ρ t = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0)
    exact hd0 ▸ hρt.hasDerivAt
  obtain ⟨C, hC⟩ := hρ_ac.const_of_ae_hasDerivAt_zero hae_hasDeriv
  have hρ_const : ∀ t ∈ Icc (0 : ℝ) 1, ρ t = γ 0 := fun t ht ↦ by
    have h0 : ρ 0 = γ 0 := by simp [ρ]
    have h1 := hC t (uIcc_of_le (zero_le_one' ℝ) ▸ ht)
    have h2 := hC 0 (uIcc_of_le (zero_le_one' ℝ) ▸ ⟨le_rfl, zero_le_one⟩)
    rw [← h0, h1, h2]
  have hex_t₀ : ∃ t₀ ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ ρ t₀ := by
    by_contra hnone
    push Not at hnone
    have hvol0 : volume (Ioo (0 : ℝ) 1) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hρ_ac.ae_differentiableAt] with t ht htIoo
      exact hnone t htIoo (ht (Ioo_subset_Icc_self htIoo))
    have hvol1 : volume (Ioo (0 : ℝ) 1) = 1 := by simp [Real.volume_Ioo]
    exact one_ne_zero (hvol1.symm.trans hvol0)
  obtain ⟨t₀, ht₀, hρt₀⟩ := hex_t₀
  have hderiv0 : deriv ρ t₀ = 0 := by
    have hev : ρ =ᶠ[𝓝 t₀] (fun _ : ℝ ↦ γ 0) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht₀.1 ht₀.2) fun s hs ↦
        hρ_const s (Ioo_subset_Icc_self hs)
    rw [hev.deriv_eq, deriv_const]
  have hincl₀ := hdiff_incl t₀ ht₀ hρt₀
  rw [hderiv0, smul_zero, hρ_const t₀ (Ioo_subset_Icc_self ht₀)] at hincl₀
  exact hincl₀

private lemma exists_arzela_ascoli_subseq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {x p : ℕ → E} {α : ℕ → ℝ} {R M δ : ℝ} (hM : 0 < M)
    (hstep : ∀ k, x (k + 1) = x k - α k • p k) (hx_bd : ∀ k, ‖x k‖ ≤ R)
    (hp_bd : ∀ k, ‖p k‖ ≤ M) (hα : ∀ k, 0 < α k) (hα_sum : ¬ Summable α)
    {T : ℕ → ℝ} (hT0 : ∀ m, 0 ≤ T m) :
    ∃ (ψ : ℕ → ℕ) (γ : ℝ → E), StrictMono ψ ∧
      ∀ ε > 0, ∃ M₀ : ℕ, ∀ m ≥ M₀, ∀ s ∈ Icc (0 : ℝ) δ,
        ‖linInterp x p (cumStepTime α) (T (ψ m) + s) - γ s‖ < ε := by
  classical
  let τ := cumStepTime α
  have hX_lip := linInterp_lipschitzOnWith hM.le hstep hp_bd hα hα_sum
  let I : Type _ := Icc (0 : ℝ) δ
  have hI_comp : CompactSpace I := isCompact_iff_compactSpace.1 isCompact_Icc
  let f : ℕ → BoundedContinuousFunction I E := fun m ↦
    { toFun := fun s : I ↦ linInterp x p τ (T m + s.1)
      continuous_toFun := hX_lip.continuousOn.comp_continuous
        (continuous_const.add continuous_subtype_val) (fun s ↦ add_nonneg (hT0 m) s.2.1)
      map_bounded' := ⟨2 * max R 0, fun s₁ s₂ ↦ by
        have h1 := linInterp_mem_closedBall hstep hx_bd hα hα_sum (add_nonneg (hT0 m) s₁.2.1)
        have h2 := linInterp_mem_closedBall hstep hx_bd hα hα_sum (add_nonneg (hT0 m) s₂.2.1)
        rw [Metric.mem_closedBall, dist_zero_right] at h1 h2
        calc
          dist (linInterp x p τ (T m + s₁.1)) (linInterp x p τ (T m + s₂.1))
            ≤ ‖linInterp x p τ (T m + s₁.1)‖ + ‖linInterp x p τ (T m + s₂.1)‖ :=
              dist_le_norm_add_norm _ _
          _ ≤ max R 0 + max R 0 :=
              add_le_add (h1.trans (le_max_left R 0)) (h2.trans (le_max_left R 0))
          _ = 2 * max R 0 := by ring⟩ }
  let A : Set (BoundedContinuousFunction I E) := Set.range f
  have heq : Equicontinuous ((↑) : A → I → E) := by
    intro s₀
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / M, div_pos hε hM, fun s hs ⟨g, hg⟩ ↦ ?_⟩
    obtain ⟨m, rfl⟩ := hg
    have hlip := hX_lip.dist_le_mul (T m + s₀.1) (add_nonneg (hT0 m) s₀.2.1)
      (T m + s.1) (add_nonneg (hT0 m) s.2.1)
    have hdist_eq : dist (T m + s₀.1) (T m + s.1) = dist s s₀ := by
      rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_add_left_eq_sub, abs_sub_comm]
    rw [hdist_eq] at hlip
    calc
      dist (f m s₀) (f m s) ≤ M * dist s s₀ := hlip
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hs hM
      _ = ε := mul_div_cancel₀ ε hM.ne'
  have hcomp := BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : E) R)
    (isCompact_closedBall 0 R) A
    (by
      rintro _ s ⟨m, rfl⟩
      exact linInterp_mem_closedBall hstep hx_bd hα hα_sum (add_nonneg (hT0 m) s.2.1))
    heq
  obtain ⟨gStar, _, ψ, hψ, hlim⟩ := hcomp.tendsto_subseq fun m ↦ subset_closure ⟨m, rfl⟩
  let γ : ℝ → E := fun s ↦ if hs : s ∈ Icc (0 : ℝ) δ then gStar ⟨s, hs⟩ else 0
  refine ⟨ψ, γ, hψ, fun ε hε ↦ ?_⟩
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hlim ε hε)
  refine ⟨M₀, fun m hm s hs ↦ ?_⟩
  have h1 : dist (f (ψ m)) gStar < ε := hM₀ m hm
  have h2 : dist (f (ψ m) (⟨s, hs⟩ : I)) (gStar (⟨s, hs⟩ : I)) ≤ dist (f (ψ m)) gStar :=
    BoundedContinuousFunction.dist_coe_le_dist (⟨s, hs⟩ : I)
  have hγs : γ s = gStar ⟨s, hs⟩ := dite_eq_left hs
  change ‖linInterp x p τ (T (ψ m) + s) - γ s‖ < ε
  rw [← dist_eq_norm, hγs]
  exact h2.trans_lt h1

/-- Strict-positivity core of the Bolte–Pauwels definable descent convergence theorem. -/
lemma bolte_pauwels_definable_descent_pos {n : ℕ} (D : Real.OMinimalStructure)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_lip : LocallyLipschitz φ)
    (hφ_def : D.IsDefinableFun Set.univ (fun x ↦ φ (WithLp.toLp 2 x)))
    {J : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    (hJ : IsConservativeGradient φ J)
    (hJ_def : IsDefinableSetValuedMapEucl D J)
    {x p : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {R : ℝ}
    (hstep : ∀ k, x (k + 1) = x k - α k • p k)
    (hp : ∀ k, p k ∈ J (x k))
    (hα : ∀ k, 0 < α k)
    (hα_sum : ¬ Summable α)
    (hα_sq : Summable (fun k ↦ α k ^ 2))
    (hx_bd : ∀ k, ‖x k‖ ≤ R) :
    (∃ vStar : ℝ, Tendsto (fun k ↦ φ (x k)) atTop (𝓝 vStar) ∧
      ∀ xStar, MapClusterPt xStar atTop x → φ xStar = vStar) ∧
    (∀ xStar, MapClusterPt xStar atTop x →
      (0 : EuclideanSpace ℝ (Fin n)) ∈ convexHull ℝ (J xStar)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let K : Set E := Metric.closedBall 0 R
  have hK : IsCompact K := isCompact_closedBall 0 R
  have hxK : ∀ k, x k ∈ K := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hx_bd k
  obtain ⟨M, hM, hJ_ball_bd⟩ := exists_bound_on_compact_of_isConservativeGradient hJ hK
  have hp_bd : ∀ k, ‖p k‖ ≤ M := fun k ↦ hJ_ball_bd (x k) (hxK k) (p k) (hp k)
  obtain ⟨Lφ, hφ_K_lip⟩ := exists_lipschitzOnWith_of_isCompact hφ_lip hK
  let τ := cumStepTime α
  have hτ0 : τ 0 = 0 := cumStepTime_zero α
  have hτ_mono : StrictMono τ := cumStepTime_strictMono hα
  have hτ_lim : Tendsto τ atTop atTop := cumStepTime_tendsto_atTop hα hα_sum
  have hX_lip := linInterp_lipschitzOnWith hM.le hstep hp_bd hα hα_sum
  have hα_lim : Tendsto α atTop (𝓝 0) := by
    have hsq := hα_sq.tendsto_atTop_zero
    refine squeeze_zero (fun k ↦ (hα k).le) (fun k ↦ ?_) (by simpa using hsq.sqrt)
    rw [Real.sqrt_sq (hα k).le]
  let S : Set E := {y : E | (0 : E) ∈ convexHull ℝ (J y)}
  have hS_fin : (φ '' S).Finite := finite_image_critical_of_definable hφ_def hJ_def hJ
  have hφ_conv : ∃ vStar : ℝ, Tendsto (fun k ↦ φ (x k)) atTop (𝓝 vStar) := by
    have hφK_comp : IsCompact (φ '' K) := hK.image hφ_lip.continuous
    have hφx_mem : ∀ k, φ (x k) ∈ φ '' K := fun k ↦ ⟨x k, hxK k, rfl⟩
    have hφx_ev : ∀ᶠ k in atTop, (φ ∘ x) k ∈ φ '' K :=
      Filter.Eventually.of_forall (f := atTop) hφx_mem
    have hle_map : Filter.map (φ ∘ x) atTop ≤ 𝓟 (φ '' K) :=
      Filter.le_principal_iff.2 hφx_ev
    obtain ⟨v₀, _, hv₀_clust⟩ := hφK_comp.exists_clusterPt hle_map
    have hv₀_map : MapClusterPt v₀ atTop (φ ∘ x) := hv₀_clust
    by_cases huniq : ∀ v ∈ φ '' K, MapClusterPt v atTop (φ ∘ x) → v = v₀
    · exact ⟨v₀, hφK_comp.tendsto_nhds_of_unique_mapClusterPt hφx_ev huniq⟩
    · exfalso
      push Not at huniq
      obtain ⟨v₁, _, hv₁_clust, hv₁_ne⟩ := huniq
      have htwo : ∃ (w₁ w₂ : ℝ) (ψ₁ ψ₂ : ℕ → ℕ), w₁ < w₂ ∧ StrictMono ψ₁ ∧ StrictMono ψ₂ ∧
          Tendsto (fun m ↦ φ (x (ψ₁ m))) atTop (𝓝 w₁) ∧
          Tendsto (fun m ↦ φ (x (ψ₂ m))) atTop (𝓝 w₂) := by
        rcases lt_trichotomy v₁ v₀ with hlt | heq | hgt
        · obtain ⟨ψ₁, hψ₁, hlim₁⟩ := hv₁_clust.tendsto_subseq
          obtain ⟨ψ₂, hψ₂, hlim₂⟩ := hv₀_map.tendsto_subseq
          exact ⟨v₁, v₀, ψ₁, ψ₂, hlt, hψ₁, hψ₂, hlim₁, hlim₂⟩
        · exact absurd heq hv₁_ne
        · obtain ⟨ψ₁, hψ₁, hlim₁⟩ := hv₀_map.tendsto_subseq
          obtain ⟨ψ₂, hψ₂, hlim₂⟩ := hv₁_clust.tendsto_subseq
          exact ⟨v₀, v₁, ψ₁, ψ₂, hgt, hψ₁, hψ₂, hlim₁, hlim₂⟩
      obtain ⟨w₁, w₂, ψ₁, ψ₂, hw12, hψ₁, hψ₂, hlim₁, hlim₂⟩ := htwo
      have hex_c1 : ∃ c₁ ∈ Ioo w₁ w₂, c₁ ∉ φ '' S := by
        by_contra hsub
        push Not at hsub
        exact (Ioo_infinite hw12) (hS_fin.subset hsub)
      obtain ⟨c₁, hc₁_ioo, hc₁_not_crit⟩ := hex_c1
      let c₂ : ℝ := (c₁ + w₂) / 2
      have hc12 : c₁ < c₂ := by dsimp only [c₂]; linarith [hc₁_ioo.2]
      have hc2_w2 : c₂ < w₂ := by dsimp only [c₂]; linarith [hc₁_ioo.2]
      let g : ℝ → ℝ := fun t ↦ φ (linInterp x p τ t)
      have hg_lip : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → 0 ≤ t₂ →
          |g t₂ - g t₁| ≤ ((Lφ : ℝ) * M + 1) * |t₂ - t₁| := by
        intro t₁ t₂ ht₁ ht₂
        have h1 : linInterp x p τ t₁ ∈ K := linInterp_mem_closedBall hstep hx_bd hα hα_sum ht₁
        have h2 : linInterp x p τ t₂ ∈ K := linInterp_mem_closedBall hstep hx_bd hα hα_sum ht₂
        have hlip1 := hφ_K_lip.dist_le_mul _ h2 _ h1
        have hlip2 := hX_lip.dist_le_mul t₂ ht₂ t₁ ht₁
        rw [Real.dist_eq] at hlip1 hlip2
        calc
          |g t₂ - g t₁| ≤ (Lφ : ℝ) * dist (linInterp x p τ t₂) (linInterp x p τ t₁) := hlip1
          _ ≤ (Lφ : ℝ) * (M * |t₂ - t₁|) := mul_le_mul_of_nonneg_left hlip2 (NNReal.coe_nonneg Lφ)
          _ = ((Lφ : ℝ) * M) * |t₂ - t₁| := by ring
          _ ≤ ((Lφ : ℝ) * M + 1) * |t₂ - t₁| :=
              mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      have hg_cont : ContinuousOn g (Ici 0) :=
        hφ_lip.continuous.comp_continuousOn hX_lip.continuousOn
      have hex_pair : ∀ m : ℕ, ∃ u w : ℝ, (m : ℝ) ≤ u ∧ u < w ∧ g u < c₁ ∧ c₂ < g w := by
        intro m
        obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
          ((hlim₁.eventually (Iio_mem_nhds hc₁_ioo.1)).and
            ((hτ_lim.comp hψ₁.tendsto_atTop).eventually (Ici_mem_atTop (m : ℝ))))
        let k₁ := ψ₁ N₁
        have hk₁_m : (m : ℝ) ≤ τ k₁ := mem_Ici.1 (hN₁ N₁ le_rfl).2
        have hk₁_g : g (τ k₁) < c₁ := by
          dsimp only [g]
          rw [linInterp_cumStepTime hstep hα hα_sum k₁]
          exact (hN₁ N₁ le_rfl).1
        obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
          ((hlim₂.eventually (Ioi_mem_nhds hc2_w2)).and
            ((hτ_lim.comp hψ₂.tendsto_atTop).eventually (Ioi_mem_atTop (τ k₁))))
        let k₂ := ψ₂ N₂
        have hk₂_gt : τ k₁ < τ k₂ := mem_Ioi.1 (hN₂ N₂ le_rfl).2
        have hk₂_g : c₂ < g (τ k₂) := by
          dsimp only [g]
          rw [linInterp_cumStepTime hstep hα hα_sum k₂]
          exact (hN₂ N₂ le_rfl).1
        exact ⟨τ k₁, τ k₂, hk₁_m, hk₂_gt, hk₁_g, hk₂_g⟩
      choose u w hu_ge huw hgu hgw using hex_pair
      let E_set : ℕ → Set ℝ := fun m ↦ {t ∈ Icc (u m) (w m) | g t ≤ c₁}
      have hE_comp : ∀ m, IsCompact (E_set m) := fun m ↦ by
        have hu0 : 0 ≤ u m := (Nat.cast_nonneg m).trans (hu_ge m)
        have hcont_m : ContinuousOn g (Icc (u m) (w m)) :=
          hg_cont.mono fun t ht ↦ hu0.trans ht.1
        have hcl : IsClosed {t ∈ Icc (u m) (w m) | g t ≤ c₁} :=
          hcont_m.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
        exact isCompact_Icc.of_isClosed_subset hcl (fun _ h ↦ h.1)
      have hE_ne : ∀ m, (E_set m).Nonempty := fun m ↦ ⟨u m, ⟨le_rfl, (huw m).le⟩, (hgu m).le⟩
      let a : ℕ → ℝ := fun m ↦ sSup (E_set m)
      have ha_mem : ∀ m, a m ∈ E_set m := fun m ↦ (hE_comp m).sSup_mem (hE_ne m)
      have ha_gt : ∀ m, ∀ t ∈ Ioc (a m) (w m), c₁ < g t := by
        intro m t ht
        by_contra hle
        push Not at hle
        exact ht.1.not_ge (le_csSup (hE_comp m).bddAbove
          ⟨⟨(ha_mem m).1.1.trans ht.1.le, ht.2⟩, hle⟩)
      have hga_eq : ∀ m, g (a m) = c₁ := by
        intro m
        refine le_antisymm (ha_mem m).2 ?_
        have haw : a m < w m := by
          rcases eq_or_lt_of_le (ha_mem m).1.2 with heq | hlt
          · exfalso
            have hmem := ha_mem m
            rw [heq] at hmem
            linarith [hmem.2, hgw m]
          · exact hlt
        let seq : ℕ → ℝ := fun j ↦ a m + (w m - a m) / ((j : ℝ) + 2)
        have hseq_mem : ∀ j : ℕ, seq j ∈ Ioc (a m) (w m) := fun j ↦ by
          have hpos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
          refine ⟨by dsimp [seq]; linarith [div_pos (sub_pos.2 haw) hpos], ?_⟩
          have hle1 : (w m - a m) / ((j : ℝ) + 2) ≤ w m - a m :=
            div_le_self (sub_nonneg.2 haw.le) (by linarith [Nat.cast_nonneg (α := ℝ) j])
          dsimp [seq]; linarith
        have hseq_lim : Tendsto seq atTop (𝓝 (a m)) := by
          have hinv : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
            have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
              (tendsto_add_atTop_nat 1)
            refine h1.congr fun j ↦ ?_
            simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, one_div]
            ring
          have hmul : Tendsto (fun j : ℕ ↦ (w m - a m) * ((j : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
            simpa using hinv.const_mul (w m - a m)
          simpa [seq, div_eq_mul_inv] using hmul.const_add (a m)
        have hu0 : 0 ≤ u m := (Nat.cast_nonneg m).trans (hu_ge m)
        have hg_lim : Tendsto (fun j ↦ g (seq j)) atTop (𝓝 (g (a m))) :=
          (hg_cont.continuousWithinAt (hu0.trans (ha_mem m).1.1)).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
              (.of_forall fun j ↦ hu0.trans ((ha_mem m).1.1.trans (hseq_mem j).1.le)))
        exact ge_of_tendsto hg_lim (.of_forall fun j ↦ (ha_gt m (seq j) (hseq_mem j)).le)
      let K_φ : ℝ := (Lφ : ℝ) * M + 1
      have hK_φ : 0 < K_φ := by positivity
      let δ₀ : ℝ := (c₂ - c₁) / K_φ
      have hδ₀ : 0 < δ₀ := div_pos (sub_pos.2 hc12) hK_φ
      have ha_step : ∀ m, a m + δ₀ ≤ w m := fun m ↦ by
        have ha0 : 0 ≤ a m := (Nat.cast_nonneg m).trans ((hu_ge m).trans (ha_mem m).1.1)
        have hlip := hg_lip (a m) (w m) ha0 (ha0.trans (ha_mem m).1.2)
        have habs : |g (w m) - g (a m)| = g (w m) - g (a m) :=
          abs_of_nonneg (by linarith [hgw m, hga_eq m])
        have hw_abs : |w m - a m| = w m - a m := abs_of_nonneg (sub_nonneg.2 (ha_mem m).1.2)
        rw [habs, hw_abs, hga_eq m] at hlip
        have hdiv : δ₀ < w m - a m := (div_lt_iff₀' hK_φ).2 (by linarith [hgw m])
        linarith
      have ha0 : ∀ m, 0 ≤ a m := fun m ↦ (Nat.cast_nonneg m).trans ((hu_ge m).trans (ha_mem m).1.1)
      obtain ⟨ψ, γ, hψ, hγ_unif⟩ := exists_arzela_ascoli_subseq hM hstep hx_bd hp_bd hα hα_sum ha0
      have hT_lim : Tendsto (a ∘ ψ) atTop atTop :=
        tendsto_atTop_mono (fun m ↦ (hu_ge (ψ m)).trans (ha_mem (ψ m)).1.1)
          (tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop)
      have hγ0_lim : Tendsto (fun m ↦ linInterp x p τ (a (ψ m))) atTop (𝓝 (γ 0)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨M₀, hM₀⟩ := hγ_unif ε hε
        refine eventually_atTop.2 ⟨M₀, fun m hm ↦ ?_⟩
        rw [dist_eq_norm]
        simpa using hM₀ m hm 0 ⟨le_rfl, hδ₀.le⟩
      have hγδ_lim : Tendsto (fun m ↦ linInterp x p τ (a (ψ m) + δ₀)) atTop (𝓝 (γ δ₀)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨M₀, hM₀⟩ := hγ_unif ε hε
        refine eventually_atTop.2 ⟨M₀, fun m hm ↦ ?_⟩
        rw [dist_eq_norm]
        exact hM₀ m hm δ₀ ⟨hδ₀.le, le_rfl⟩
      have hφ_γ0 : φ (γ 0) = c₁ :=
        tendsto_nhds_unique ((hφ_lip.continuous.tendsto (γ 0)).comp hγ0_lim)
          (tendsto_const_nhds.congr fun m ↦ (hga_eq (ψ m)).symm)
      have hφ_γδ : c₁ ≤ φ (γ δ₀) :=
        ge_of_tendsto ((hφ_lip.continuous.tendsto (γ δ₀)).comp hγδ_lim)
          (.of_forall fun m ↦ (ha_gt (ψ m) (a (ψ m) + δ₀)
            ⟨lt_add_of_pos_right _ hδ₀, ha_step (ψ m)⟩).le)
      have hstat0 := limit_curve_stationarity hφ_lip hJ hM hδ₀ hstep hp hx_bd hJ_ball_bd
        hα hα_sum hα_sq (fun m ↦ ha0 (ψ m)) hT_lim hγ_unif (by linarith)
      exact hc₁_not_crit ⟨γ 0, hstat0, hφ_γ0⟩
  obtain ⟨vStar, hv_lim⟩ := hφ_conv
  have hφ_cluster : ∀ xStar, MapClusterPt xStar atTop x → φ xStar = vStar := by
    intro xStar hxStar
    obtain ⟨ψ, hψ, hx_sub⟩ := hxStar.tendsto_subseq
    exact tendsto_nhds_unique ((hφ_lip.continuous.tendsto xStar).comp hx_sub)
      (hv_lim.comp hψ.tendsto_atTop)
  refine ⟨⟨vStar, hv_lim, hφ_cluster⟩, fun xStar hxStar ↦ ?_⟩
  obtain ⟨ψ, hψ, hx_sub⟩ := hxStar.tendsto_subseq
  let T : ℕ → ℝ := fun m ↦ τ (ψ m)
  have hT0 : ∀ m, 0 ≤ T m := fun m ↦ hτ0 ▸ hτ_mono.monotone (Nat.zero_le (ψ m))
  have hT_lim : Tendsto T atTop atTop := hτ_lim.comp hψ.tendsto_atTop
  obtain ⟨ψ', γ, hψ', hγ_unif⟩ := exists_arzela_ascoli_subseq hM hstep hx_bd hp_bd hα hα_sum hT0
  have hγ0_lim : Tendsto (fun m ↦ linInterp x p τ (T (ψ' m))) atTop (𝓝 (γ 0)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := hγ_unif ε hε
    refine eventually_atTop.2 ⟨M₀, fun m hm ↦ ?_⟩
    rw [dist_eq_norm]
    simpa using hM₀ m hm 0 ⟨le_rfl, zero_le_one⟩
  have hγ0_eq : γ 0 = xStar := by
    refine tendsto_nhds_unique hγ0_lim ?_
    have heq : (fun m ↦ linInterp x p τ (T (ψ' m))) = x ∘ ψ ∘ ψ' := by
      funext m
      exact linInterp_cumStepTime hstep hα hα_sum (ψ (ψ' m))
    rw [heq]
    exact hx_sub.comp hψ'.tendsto_atTop
  have hγ1_lim : Tendsto (fun m ↦ linInterp x p τ (T (ψ' m) + 1)) atTop (𝓝 (γ 1)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := hγ_unif ε hε
    refine eventually_atTop.2 ⟨M₀, fun m hm ↦ ?_⟩
    rw [dist_eq_norm]
    exact hM₀ m hm 1 ⟨zero_le_one, le_rfl⟩
  have hLα_lim : Tendsto (fun k ↦ (Lφ : ℝ) * M * α k) atTop (𝓝 0) := by
    simpa using hα_lim.const_mul ((Lφ : ℝ) * M)
  have hφ_X_lim : Tendsto (fun t : ℝ ↦ φ (linInterp x p τ t)) atTop (𝓝 vStar) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.1
      ((hv_lim.eventually (Metric.ball_mem_nhds vStar hε2)).and
        (hLα_lim.eventually (Iio_mem_nhds hε2)))
    refine ⟨τ K₁, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (hτ0 ▸ hτ_mono.monotone (Nat.zero_le K₁)).trans ht
    obtain ⟨hle_k, hlt_k⟩ := stepIdx_spec hτ0 hτ_mono hτ_lim ht0
    set k := stepIdx τ t
    have hk_ge : K₁ ≤ k := by
      by_contra hlt
      push Not at hlt
      have h1 : τ (k + 1) ≤ τ K₁ := hτ_mono.monotone (Nat.succ_le_of_lt hlt)
      linarith
    have hX_mem : linInterp x p τ t ∈ K := linInterp_mem_closedBall hstep hx_bd hα hα_sum ht0
    have hdist_X : dist (linInterp x p τ t) (x k) ≤ M * α k := by
      rw [← linInterp_cumStepTime hstep hα hα_sum k, dist_eq_norm,
        linInterp_apply_Icc hstep hα hα_sum k ⟨hle_k, hlt_k.le⟩,
        linInterp_apply_Icc hstep hα hα_sum k ⟨le_rfl, (hτ_mono (Nat.lt_succ_self k)).le⟩]
      have hsub : (x k - (t - τ k) • p k) - (x k - (τ k - τ k) • p k) = -(t - τ k) • p k := by
        module
      rw [hsub, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hle_k), mul_comm]
      exact mul_le_mul (hp_bd k) (by linarith [cumStepTime_succ α k]) (sub_nonneg.2 hle_k) hM.le
    have h1 : dist (φ (linInterp x p τ t)) (φ (x k)) ≤ (Lφ : ℝ) * (M * α k) :=
      (hφ_K_lip.dist_le_mul _ hX_mem _ (hxK k)).trans
        (mul_le_mul_of_nonneg_left hdist_X (NNReal.coe_nonneg Lφ))
    have h2 : dist (φ (x k)) vStar < ε / 2 := (hK₁ k hk_ge).1
    have h3 : (Lφ : ℝ) * M * α k < ε / 2 := (hK₁ k hk_ge).2
    calc
      dist (φ (linInterp x p τ t)) vStar
        ≤ dist (φ (linInterp x p τ t)) (φ (x k)) + dist (φ (x k)) vStar := dist_triangle _ _ _
      _ ≤ (Lφ : ℝ) * (M * α k) + dist (φ (x k)) vStar := add_le_add h1 le_rfl
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε
  have hT'_lim : Tendsto (fun m ↦ T (ψ' m) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 (hT_lim.comp hψ'.tendsto_atTop)
  have hφ_γ1 : φ (γ 1) = vStar :=
    tendsto_nhds_unique ((hφ_lip.continuous.tendsto (γ 1)).comp hγ1_lim)
      (hφ_X_lim.comp hT'_lim)
  have hφ_γ0 : φ (γ 0) = vStar := by rw [hγ0_eq, hφ_cluster xStar hxStar]
  have hstat := limit_curve_stationarity hφ_lip hJ hM zero_lt_one hstep hp hx_bd hJ_ball_bd
    hα hα_sum hα_sq (fun m ↦ hT0 (ψ' m)) (hT_lim.comp hψ'.tendsto_atTop) hγ_unif (by linarith)
  rwa [hγ0_eq] at hstat

end BoltePauwelsCore

end Optimization
