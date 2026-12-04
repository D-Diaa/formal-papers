/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Classical
public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Measure
public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Subharmonic

import PaperLib.Analysis.NonlinearPotentialPDE.TrudingerWangLimit
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Existence of Trudinger–Wang Radon $k$-Hessian Measure Operators

Extends the $C_c^2(\Omega)$ $k$-Hessian functional `twC2Val` by uniform approximation to a positive
linear functional on $C_c(\Omega, \mathbb{R})$, applies the Riesz–Markov–Kakutani representation
theorem (`RealRMK.rieszMeasure`) on the locally compact Hausdorff open set $\Omega$, pushes the
resulting regular Borel measure forward to $\mathbb{R}^N$, and proves all three properties of
`TauCeti.PDE.IsTrudingerWangMeasureOp`: local finiteness on compacts, classical $C^2$ consistency
with $F_k[w]\,dx$, and vague continuity under locally uniformly upper-bounded a.e. convergence.

## Main declarations

* `TauCeti.PDE.trudingerWang_kHessianMeasure_proof`: pure-proof under standard Lean axioms of the
  Trudinger–Wang
  $k$-Hessian Radon measure existence theorem.
-/

noncomputable section

open Bornology CompactlySupportedContinuousMap Filter Function MeasureTheory Metric Set Topology
open scoped CompactlySupported ENNReal NNReal Topology

namespace TauCeti.PDE

section TrudingerWangMeasure

open PaperLib.Analysis.NonlinearPotentialPDE

variable {N : ℕ}

/-! ### 1. Uniform Mollification of Compactly Supported Continuous Functions -/

/-- Proof-irrelevance congruence for `twC2Val` along equal test functions. -/
private lemma twC2Val_congr {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {u : EuclideanSpace ℝ (Fin N) → EReal} (hu : u ∈ PhiKSubharmonic k Ω)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin N) → ℝ} (heq : φ₁ = φ₂)
    (hφ₁ : ContDiff ℝ 2 φ₁) (hφ₂ : ContDiff ℝ 2 φ₂)
    (hφ₁_supp : HasCompactSupport φ₁) (hφ₂_supp : HasCompactSupport φ₂)
    (hφ₁_sub : tsupport φ₁ ⊆ Ω) (hφ₂_sub : tsupport φ₂ ⊆ Ω) :
    twC2Val hk1 hkN hΩ_open hΩ_conn hu hφ₁ hφ₁_supp hφ₁_sub =
      twC2Val hk1 hkN hΩ_open hΩ_conn hu hφ₂ hφ₂_supp hφ₂_sub := by
  subst heq; rfl

/-- Subtraction linearity for `twC2Val` on $C_c^2(\Omega)$. -/
private lemma twC2Val_sub {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {u : EuclideanSpace ℝ (Fin N) → EReal} (hu : u ∈ PhiKSubharmonic k Ω)
    {φ ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ)
    (hφ_supp : HasCompactSupport φ) (hψ_supp : HasCompactSupport ψ)
    (hφ_sub : tsupport φ ⊆ Ω) (hψ_sub : tsupport ψ ⊆ Ω)
    (hsub_supp : HasCompactSupport (fun y ↦ φ y - ψ y))
    (hsub_sub : tsupport (fun y ↦ φ y - ψ y) ⊆ Ω) :
    twC2Val hk1 hkN hΩ_open hΩ_conn hu (hφ.sub hψ) hsub_supp hsub_sub =
      twC2Val hk1 hkN hΩ_open hΩ_conn hu hφ hφ_supp hφ_sub -
        twC2Val hk1 hkN hΩ_open hΩ_conn hu hψ hψ_supp hψ_sub := by
  let negψ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ (-1 : ℝ) * ψ y
  have hneg_cd : ContDiff ℝ 2 negψ := contDiff_const.mul hψ
  have hneg_supp : HasCompactSupport negψ := hψ_supp.mul_left
  have hneg_sub : tsupport negψ ⊆ Ω :=
    (tsupport_mul_subset_right (f := fun _ ↦ (-1 : ℝ)) (g := ψ)).trans hψ_sub
  have heq : (fun y ↦ φ y - ψ y) = φ + negψ := funext fun y ↦ by
    simp only [Pi.add_apply, negψ]; ring
  rw [twC2Val_congr hk1 hkN hΩ_open hΩ_conn hu heq (hφ.sub hψ) (hφ.add hneg_cd)
    hsub_supp (hφ_supp.add hneg_supp) hsub_sub
    ((tsupport_add (f := φ) (g := negψ)).trans (Set.union_subset hφ_sub hneg_sub))]
  rw [twC2Val_add hk1 hkN hΩ_open hΩ_conn hu hφ hneg_cd hφ_supp hneg_supp hφ_sub hneg_sub]
  rw [twC2Val_smul hk1 hkN hΩ_open hΩ_conn hu (-1) hψ hψ_supp hψ_sub]
  ring

/-- The topological support of `mollify ε hε φ` is contained in `cthickening r K` whenever
`tsupport φ ⊆ K` and `ε ≤ r`. -/
private lemma mollify_tsupport_subset_cthickening {ε r : ℝ} (hε : 0 < ε) (hεr : ε ≤ r)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ_cont : Continuous φ)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hφ_K : tsupport φ ⊆ K) :
    tsupport (mollify ε hε φ) ⊆ Metric.cthickening r K := by
  refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_cthickening
  by_contra hnot
  have hzero : ∀ y ∈ Metric.ball x ε, φ y = 0 := fun y hy ↦ by
    apply image_eq_zero_of_notMem_tsupport
    intro hy_ts
    apply hnot
    refine Metric.mem_cthickening_of_dist_le x y r K (hφ_K hy_ts) ?_
    rw [Metric.mem_ball, dist_comm] at hy
    exact hy.le.trans hεr
  have hle : mollify ε hε φ x ≤ 0 :=
    mollify_le_const hε hφ_cont.locallyIntegrable fun y hy ↦ (hzero y hy).le
  have hge : 0 ≤ mollify ε hε φ x :=
    const_le_mollify hε hφ_cont.locallyIntegrable fun y hy ↦ (hzero y hy).symm.le
  exact hx (le_antisymm hle hge)

/-- Uniform convergence of mollifications of a compactly supported continuous function along any
positive sequence $\varepsilon_n \to 0$. -/
private lemma mollify_tendsto_uniform_of_hasCompactSupport
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ_cont : Continuous φ)
    (hφ_supp : HasCompactSupport φ)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_tend : Tendsto ε atTop (𝓝 0)) :
    ∀ δ > 0, ∀ᶠ n in atTop, ∀ x, |mollify (ε n) (hε_pos n) φ x - φ x| ≤ δ := by
  intro δ hδ
  have huc : UniformContinuous φ := hφ_supp.uniformContinuous_of_continuous hφ_cont
  obtain ⟨r, hr_pos, hr⟩ := Metric.uniformContinuous_iff.mp huc δ hδ
  filter_upwards [hε_tend (Iio_mem_nhds hr_pos)] with n hn x
  have hle : mollify (ε n) (hε_pos n) φ x ≤ φ x + δ := by
    refine mollify_le_const (hε_pos n) hφ_cont.locallyIntegrable fun y hy ↦ ?_
    have hdist : dist y x < r := (Metric.mem_ball.mp hy).trans hn
    have hlt := hr hdist
    rw [Real.dist_eq] at hlt
    linarith [(abs_lt.mp hlt).2]
  have hge : φ x - δ ≤ mollify (ε n) (hε_pos n) φ x := by
    refine const_le_mollify (hε_pos n) hφ_cont.locallyIntegrable fun y hy ↦ ?_
    have hdist : dist y x < r := (Metric.mem_ball.mp hy).trans hn
    have hlt := hr hdist
    rw [Real.dist_eq] at hlt
    linarith [(abs_lt.mp hlt).1]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Canonical mollifying sequence for a continuous function `φ` supported in `K`, remaining
supported inside `cthickening r K` and preserving nonnegativity and uniform bounds. -/
private lemma exists_c2_mollify_approx {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK_comp : IsCompact K) (hφ_K : tsupport φ ⊆ K)
    {r : ℝ} (hr_pos : 0 < r) :
    ∃ ψSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ,
      (∀ n, ContDiff ℝ 2 (ψSeq n)) ∧
      (∀ n, HasCompactSupport (ψSeq n)) ∧
      (∀ n, tsupport (ψSeq n) ⊆ Metric.cthickening r K) ∧
      (∀ δ > 0, ∀ᶠ n in atTop, ∀ x, |ψSeq n x - φ x| ≤ δ) ∧
      ((∀ x, 0 ≤ φ x) → ∀ n x, 0 ≤ ψSeq n x) ∧
      (∀ M : ℝ, (∀ x, |φ x| ≤ M) → ∀ n x, |ψSeq n x| ≤ M) := by
  let ε : ℕ → ℝ := fun n ↦ min (canonEps n) r
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ lt_min (canonEps_pos n) hr_pos
  have hε_le : ∀ n, ε n ≤ r := fun n ↦ min_le_right _ _
  have hε_tend : Tendsto ε atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (hε_pos n).le) (fun n ↦ min_le_left _ _) canonEps_tendsto
  let ψSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun n ↦ mollify (ε n) (hε_pos n) φ
  have hsub : ∀ n, tsupport (ψSeq n) ⊆ Metric.cthickening r K := fun n ↦
    mollify_tsupport_subset_cthickening (hε_pos n) (hε_le n) hφ_cont hφ_K
  refine ⟨ψSeq,
    fun n ↦ (contDiff_mollify (hε_pos n) hφ_cont.locallyIntegrable).of_le
      (show (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp),
    fun n ↦ hK_comp.cthickening.of_isClosed_subset (isClosed_tsupport (ψSeq n)) (hsub n),
    hsub,
    mollify_tendsto_uniform_of_hasCompactSupport hφ_cont hφ_supp hε_pos hε_tend,
    fun hnn n x ↦ const_le_mollify (hε_pos n) hφ_cont.locallyIntegrable fun y _ ↦ hnn y,
    fun M hM n x ↦ abs_le.mpr
      ⟨const_le_mollify (hε_pos n) hφ_cont.locallyIntegrable fun y _ ↦ (abs_le.mp (hM y)).1,
       mollify_le_const (hε_pos n) hφ_cont.locallyIntegrable fun y _ ↦ (abs_le.mp (hM y)).2⟩⟩

/-! ### 2. Continuous Extension `twCcVal` of `twC2Val` to $C_c(\Omega)$ -/

/-- Uniform $C^0$ bound on `twC2Val` for a fixed $u \in \Phi^k(\Omega)$ and compact
$K \subseteq \Omega$. -/
private lemma exists_twC2Val_bound_of_compact {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω K : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ Ω)
    {u : EuclideanSpace ℝ (Fin N) → EReal} (hu : u ∈ PhiKSubharmonic k Ω) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 2 φ)
        (hφ_supp : HasCompactSupport φ) (hφ_K : tsupport φ ⊆ K) {B : ℝ},
        0 ≤ B → (∀ x, |φ x| ≤ B) →
        |twC2Val hk1 hkN hΩ_open hΩ_conn hu hφ hφ_supp (hφ_K.trans hK_sub)| ≤ M * B := by
  obtain ⟨V, hV_open, hKV, hV_comp, hV_sub⟩ := exists_precompact_open_between hΩ_open hK_comp hK_sub
  obtain ⟨CK, hCK_nn, hCK⟩ := twC2Val_abs_le_of_compact hk1 hkN hΩ_open hΩ_conn
    hV_open hV_comp hV_sub hK_comp hKV
  have hu_ksh : IsKSubharmonicOn k Ω u := ((mem_phiKSubharmonic_iff u).mp hu).1
  obtain ⟨C₀, hC₀⟩ := exists_upper_bound_on_compact_of_isKSubharmonicOn hu_ksh hV_comp hV_sub
  set C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right _ _
  have hC_ub : ∀ x ∈ closure V, u x ≤ (C : EReal) := fun x hx ↦
    (hC₀ x hx).trans (EReal.coe_le_coe_iff.mpr (le_max_left _ _))
  have hI_nn : 0 ≤ ∫ x in V, (C + 1 - (u x).toReal) ∂volume := by
    refine setIntegral_nonneg hV_open.measurableSet fun x hx ↦ ?_
    have hle := toReal_le_of_le_coe_of_nonneg (hu_ksh.lt_top (hV_sub (subset_closure hx)))
      (hC_ub x (subset_closure hx)) hC_nn
    linarith
  refine ⟨CK * (∫ x in V, (C + 1 - (u x).toReal) ∂volume) ^ k, by positivity,
    fun {φ} hφ hφ_supp hφ_K {B} hB hφB ↦ ?_⟩
  exact hCK hu hC_nn hC_ub hφ hφ_supp hφ_K hB hφB

/-- Existence of a unique limit of `twC2Val` along any uniformly convergent sequence of
$C_c^2$ test functions supported in a fixed compact subset of $\Omega$. -/
private lemma exists_twCcVal_limit {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {u : EuclideanSpace ℝ (Fin N) → EReal} (hu : u ∈ PhiKSubharmonic k Ω)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ_cont : Continuous φ)
    (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ Ω) :
    ∃ L : ℝ, ∀ {K : Set (EuclideanSpace ℝ (Fin N))} (_ : IsCompact K) (hK_sub : K ⊆ Ω)
      {ψSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
      (hψ_cd : ∀ n, ContDiff ℝ 2 (ψSeq n)) (hψ_supp : ∀ n, HasCompactSupport (ψSeq n))
      (hψ_K : ∀ n, tsupport (ψSeq n) ⊆ K),
      (∀ δ > 0, ∀ᶠ n in atTop, ∀ x, |ψSeq n x - φ x| ≤ δ) →
      Tendsto (fun n ↦ twC2Val hk1 hkN hΩ_open hΩ_conn hu (hψ_cd n) (hψ_supp n)
        ((hψ_K n).trans hK_sub)) atTop (𝓝 L) := by
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := hφ_supp.exists_thickening_subset_open hΩ_open hφ_sub
  set K₀ : Set (EuclideanSpace ℝ (Fin N)) := Metric.cthickening (r₀ / 2) (tsupport φ)
  have hK₀_comp : IsCompact K₀ := hφ_supp.cthickening
  have hK₀_sub : K₀ ⊆ Ω :=
    (Metric.cthickening_subset_thickening' hr₀_pos (half_lt_self hr₀_pos) _).trans hr₀_sub
  obtain ⟨ψ₀, hψ₀_cd, hψ₀_supp, hψ₀_K, hψ₀_unif, _, _⟩ :=
    exists_c2_mollify_approx hφ_cont hφ_supp hφ_supp Subset.rfl (half_pos hr₀_pos)
  obtain ⟨M₀, hM₀_nn, hM₀⟩ :=
    exists_twC2Val_bound_of_compact hk1 hkN hΩ_open hΩ_conn hK₀_comp hK₀_sub hu
  have hcauchy : CauchySeq (fun n ↦ twC2Val hk1 hkN hΩ_open hΩ_conn hu
      (hψ₀_cd n) (hψ₀_supp n) ((hψ₀_K n).trans hK₀_sub)) := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    set η : ℝ := δ / (4 * (M₀ + 1))
    have hη_pos : 0 < η := by positivity
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hψ₀_unif η hη_pos)
    refine ⟨N₀, fun n₁ hn₁ n₂ hn₂ ↦ ?_⟩
    have hdiff_sub : tsupport (fun y ↦ ψ₀ n₁ y - ψ₀ n₂ y) ⊆ K₀ := by
      have h1 : tsupport (fun y ↦ ψ₀ n₁ y - ψ₀ n₂ y) ⊆ tsupport (ψ₀ n₁) ∪ tsupport (ψ₀ n₂) :=
        tsupport_sub (ψ₀ n₁) (ψ₀ n₂)
      exact h1.trans (Set.union_subset (hψ₀_K n₁) (hψ₀_K n₂))
    have hdiff_supp : HasCompactSupport (fun y ↦ ψ₀ n₁ y - ψ₀ n₂ y) :=
      hK₀_comp.of_isClosed_subset (isClosed_tsupport _) hdiff_sub
    rw [Real.dist_eq, ← twC2Val_sub hk1 hkN hΩ_open hΩ_conn hu (hψ₀_cd n₁) (hψ₀_cd n₂)
      (hψ₀_supp n₁) (hψ₀_supp n₂) ((hψ₀_K n₁).trans hK₀_sub) ((hψ₀_K n₂).trans hK₀_sub)
      hdiff_supp (hdiff_sub.trans hK₀_sub)]
    have hpt : ∀ x, |ψ₀ n₁ x - ψ₀ n₂ x| ≤ 2 * η := fun x ↦ by
      have h1 := hN₀ n₁ hn₁ x
      have h2 := hN₀ n₂ hn₂ x
      have htri : |ψ₀ n₁ x - ψ₀ n₂ x| ≤ |ψ₀ n₁ x - φ x| + |ψ₀ n₂ x - φ x| := by
        calc |ψ₀ n₁ x - ψ₀ n₂ x|
            ≤ |ψ₀ n₁ x - φ x| + |φ x - ψ₀ n₂ x| := abs_sub_le _ _ _
          _ = |ψ₀ n₁ x - φ x| + |ψ₀ n₂ x - φ x| := by rw [abs_sub_comm (φ x)]
      linarith
    have hle := hM₀ ((hψ₀_cd n₁).sub (hψ₀_cd n₂)) hdiff_supp hdiff_sub (by positivity) hpt
    have hlt : M₀ * (2 * η) < δ := by
      dsimp only [η]
      have hden : 0 < 4 * (M₀ + 1) := by positivity
      have heq1 : M₀ * (2 * (δ / (4 * (M₀ + 1)))) = M₀ / (M₀ + 1) * (δ / 2) := by
        field_simp [hden.ne']; ring
      rw [heq1]
      have hfrac : M₀ / (M₀ + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      nlinarith
    exact hle.trans_lt hlt
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨L, fun {K} hK_comp hK_sub {ψSeq} hψ_cd hψ_supp hψ_K hψ_unif ↦ ?_⟩
  obtain ⟨M, hM_nn, hM⟩ := exists_twC2Val_bound_of_compact hk1 hkN hΩ_open hΩ_conn
    (hK_comp.union hK₀_comp) (Set.union_subset hK_sub hK₀_sub) hu
  have hdiff_zero : Tendsto (fun n ↦
      twC2Val hk1 hkN hΩ_open hΩ_conn hu (hψ_cd n) (hψ_supp n) ((hψ_K n).trans hK_sub) -
      twC2Val hk1 hkN hΩ_open hΩ_conn hu (hψ₀_cd n) (hψ₀_supp n) ((hψ₀_K n).trans hK₀_sub))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    set η : ℝ := δ / (4 * (M + 1))
    have hη_pos : 0 < η := by positivity
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hψ_unif η hη_pos)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hψ₀_unif η hη_pos)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hdiff_sub : tsupport (fun y ↦ ψSeq n y - ψ₀ n y) ⊆ K ∪ K₀ :=
      (tsupport_sub (ψSeq n) (ψ₀ n)).trans (Set.union_subset ((hψ_K n).trans Set.subset_union_left)
        ((hψ₀_K n).trans Set.subset_union_right))
    have hdiff_supp : HasCompactSupport (fun y ↦ ψSeq n y - ψ₀ n y) :=
      (hK_comp.union hK₀_comp).of_isClosed_subset (isClosed_tsupport _) hdiff_sub
    rw [Real.dist_eq, sub_zero, ← twC2Val_sub hk1 hkN hΩ_open hΩ_conn hu (hψ_cd n) (hψ₀_cd n)
      (hψ_supp n) (hψ₀_supp n) ((hψ_K n).trans hK_sub) ((hψ₀_K n).trans hK₀_sub)
      hdiff_supp (hdiff_sub.trans (Set.union_subset hK_sub hK₀_sub))]
    have hpt : ∀ x, |ψSeq n x - ψ₀ n x| ≤ 2 * η := fun x ↦ by
      have h1 := hN₁ n (le_trans (le_max_left _ _) hn) x
      have h2 := hN₂ n (le_trans (le_max_right _ _) hn) x
      have htri : |ψSeq n x - ψ₀ n x| ≤ |ψSeq n x - φ x| + |ψ₀ n x - φ x| := by
        calc |ψSeq n x - ψ₀ n x|
            ≤ |ψSeq n x - φ x| + |φ x - ψ₀ n x| := abs_sub_le _ _ _
          _ = |ψSeq n x - φ x| + |ψ₀ n x - φ x| := by rw [abs_sub_comm (φ x)]
      linarith
    have hle := hM ((hψ_cd n).sub (hψ₀_cd n)) hdiff_supp hdiff_sub (by positivity) hpt
    have hlt : M * (2 * η) < δ := by
      dsimp only [η]
      have hden : 0 < 4 * (M + 1) := by positivity
      have heq1 : M * (2 * (δ / (4 * (M + 1)))) = M / (M + 1) * (δ / 2) := by
        field_simp [hden.ne']; ring
      rw [heq1]
      have hfrac : M / (M + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      nlinarith
    exact hle.trans_lt hlt
  have hadd := hdiff_zero.add hL
  simpa using hadd

/-- The continuous $k$-Hessian functional $\Lambda_u(\varphi)$ on compactly supported continuous
functions $\varphi \in C_c(\Omega, \mathbb{R})$. -/
private noncomputable def twCcVal {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {u : EuclideanSpace ℝ (Fin N) → EReal} (hu : u ∈ PhiKSubharmonic k Ω)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ_cont : Continuous φ)
    (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ Ω) : ℝ :=
  (exists_twCcVal_limit hk1 hkN hΩ_open hΩ_conn hu hφ_cont hφ_supp hφ_sub).choose

/-- Characterization of `twCcVal` via any uniformly approximating $C_c^2$ sequence supported in a
fixed compact $K \subseteq \Omega$. -/
private lemma twCcVal_spec {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω K : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ Ω)
    {u : EuclideanSpace ℝ (Fin N) → EReal} (hu : u ∈ PhiKSubharmonic k Ω)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ_cont : Continuous φ)
    (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ Ω)
    {ψSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hψ_cd : ∀ n, ContDiff ℝ 2 (ψSeq n)) (hψ_supp : ∀ n, HasCompactSupport (ψSeq n))
    (hψ_K : ∀ n, tsupport (ψSeq n) ⊆ K)
    (hψ_unif : ∀ δ > 0, ∀ᶠ n in atTop, ∀ x, |ψSeq n x - φ x| ≤ δ) :
    Tendsto (fun n ↦ twC2Val hk1 hkN hΩ_open hΩ_conn hu (hψ_cd n) (hψ_supp n)
      ((hψ_K n).trans hK_sub)) atTop
      (𝓝 (twCcVal hk1 hkN hΩ_open hΩ_conn hu hφ_cont hφ_supp hφ_sub)) :=
  (exists_twCcVal_limit hk1 hkN hΩ_open hΩ_conn hu hφ_cont hφ_supp hφ_sub).choose_spec
    hK_comp hK_sub hψ_cd hψ_supp hψ_K hψ_unif

/-- Proof-irrelevance congruence for `twCcVal`. -/
private lemma twCcVal_congr {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {u : EuclideanSpace ℝ (Fin N) → EReal} (hu : u ∈ PhiKSubharmonic k Ω)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin N) → ℝ} (heq : φ₁ = φ₂)
    (hφ₁_cont : Continuous φ₁) (hφ₂_cont : Continuous φ₂)
    (hφ₁_supp : HasCompactSupport φ₁) (hφ₂_supp : HasCompactSupport φ₂)
    (hφ₁_sub : tsupport φ₁ ⊆ Ω) (hφ₂_sub : tsupport φ₂ ⊆ Ω) :
    twCcVal hk1 hkN hΩ_open hΩ_conn hu hφ₁_cont hφ₁_supp hφ₁_sub =
      twCcVal hk1 hkN hΩ_open hΩ_conn hu hφ₂_cont hφ₂_supp hφ₂_sub := by
  subst heq; rfl

/-- `twCcVal` agrees with `twC2Val` on $C_c^2(\Omega)$. -/
private lemma twCcVal_eq_twC2Val {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {u : EuclideanSpace ℝ (Fin N) → EReal} (hu : u ∈ PhiKSubharmonic k Ω)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ Ω) :
    twCcVal hk1 hkN hΩ_open hΩ_conn hu hφ.continuous hφ_supp hφ_sub =
      twC2Val hk1 hkN hΩ_open hΩ_conn hu hφ hφ_supp hφ_sub := by
  have ht := twCcVal_spec hk1 hkN hΩ_open hΩ_conn hφ_supp hφ_sub hu hφ.continuous hφ_supp hφ_sub
    (ψSeq := fun _ ↦ φ) (fun _ ↦ hφ) (fun _ ↦ hφ_supp) (fun _ ↦ Subset.rfl)
    (fun δ hδ ↦ Eventually.of_forall fun _ x ↦ by simp [hδ.le])
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- Additivity of `twCcVal` on $C_c(\Omega)$. -/
private lemma twCcVal_add {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {u : EuclideanSpace ℝ (Fin N) → EReal} (hu : u ∈ PhiKSubharmonic k Ω)
    {φ ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ_cont : Continuous φ) (hψ_cont : Continuous ψ)
    (hφ_supp : HasCompactSupport φ) (hψ_supp : HasCompactSupport ψ)
    (hφ_sub : tsupport φ ⊆ Ω) (hψ_sub : tsupport ψ ⊆ Ω) :
    twCcVal hk1 hkN hΩ_open hΩ_conn hu (hφ_cont.add hψ_cont) (hφ_supp.add hψ_supp)
      ((tsupport_add (f := φ) (g := ψ)).trans (Set.union_subset hφ_sub hψ_sub)) =
    twCcVal hk1 hkN hΩ_open hΩ_conn hu hφ_cont hφ_supp hφ_sub +
      twCcVal hk1 hkN hΩ_open hΩ_conn hu hψ_cont hψ_supp hψ_sub := by
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := hφ_supp.exists_thickening_subset_open hΩ_open hφ_sub
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := hψ_supp.exists_thickening_subset_open hΩ_open hψ_sub
  set K₁ : Set (EuclideanSpace ℝ (Fin N)) := Metric.cthickening (r₁ / 2) (tsupport φ)
  set K₂ : Set (EuclideanSpace ℝ (Fin N)) := Metric.cthickening (r₂ / 2) (tsupport ψ)
  have hK₁_sub : K₁ ⊆ Ω :=
    (Metric.cthickening_subset_thickening' hr₁_pos (half_lt_self hr₁_pos) _).trans hr₁_sub
  have hK₂_sub : K₂ ⊆ Ω :=
    (Metric.cthickening_subset_thickening' hr₂_pos (half_lt_self hr₂_pos) _).trans hr₂_sub
  obtain ⟨aSeq, ha_cd, ha_supp, ha_K, ha_unif, _, _⟩ :=
    exists_c2_mollify_approx hφ_cont hφ_supp hφ_supp Subset.rfl (half_pos hr₁_pos)
  obtain ⟨bSeq, hb_cd, hb_supp, hb_K, hb_unif, _, _⟩ :=
    exists_c2_mollify_approx hψ_cont hψ_supp hψ_supp Subset.rfl (half_pos hr₂_pos)
  have ht1 := twCcVal_spec hk1 hkN hΩ_open hΩ_conn hφ_supp.cthickening hK₁_sub hu
    hφ_cont hφ_supp hφ_sub ha_cd ha_supp ha_K ha_unif
  have ht2 := twCcVal_spec hk1 hkN hΩ_open hΩ_conn hψ_supp.cthickening hK₂_sub hu
    hψ_cont hψ_supp hψ_sub hb_cd hb_supp hb_K hb_unif
  have hab_K : ∀ n, tsupport (aSeq n + bSeq n) ⊆ K₁ ∪ K₂ := fun n ↦
    (tsupport_add (f := aSeq n) (g := bSeq n)).trans (Set.union_subset
      ((ha_K n).trans Set.subset_union_left) ((hb_K n).trans Set.subset_union_right))
  have hab_unif : ∀ δ > 0, ∀ᶠ n in atTop, ∀ x, |(aSeq n + bSeq n) x - (φ + ψ) x| ≤ δ := by
    intro δ hδ
    filter_upwards [ha_unif (δ / 2) (half_pos hδ), hb_unif (δ / 2) (half_pos hδ)] with n h1 h2 x
    have htri : |(aSeq n x + bSeq n x) - (φ x + ψ x)| ≤ |aSeq n x - φ x| + |bSeq n x - ψ x| := by
      have heq : (aSeq n x + bSeq n x) - (φ x + ψ x) = (aSeq n x - φ x) + (bSeq n x - ψ x) := by
        ring
      rw [heq]; exact abs_add_le _ _
    simp only [Pi.add_apply]; linarith [h1 x, h2 x]
  have ht3 := twCcVal_spec hk1 hkN hΩ_open hΩ_conn
    (hφ_supp.cthickening.union hψ_supp.cthickening) (Set.union_subset hK₁_sub hK₂_sub) hu
    (hφ_cont.add hψ_cont) (hφ_supp.add hψ_supp)
    ((tsupport_add (f := φ) (g := ψ)).trans (Set.union_subset hφ_sub hψ_sub))
    (fun n ↦ (ha_cd n).add (hb_cd n)) (fun n ↦ (ha_supp n).add (hb_supp n)) hab_K hab_unif
  have heq : ∀ n, twC2Val hk1 hkN hΩ_open hΩ_conn hu ((ha_cd n).add (hb_cd n))
      ((ha_supp n).add (hb_supp n)) ((hab_K n).trans (Set.union_subset hK₁_sub hK₂_sub)) =
      twC2Val hk1 hkN hΩ_open hΩ_conn hu (ha_cd n) (ha_supp n) ((ha_K n).trans hK₁_sub) +
      twC2Val hk1 hkN hΩ_open hΩ_conn hu (hb_cd n) (hb_supp n) ((hb_K n).trans hK₂_sub) := fun n ↦
    twC2Val_add hk1 hkN hΩ_open hΩ_conn hu (ha_cd n) (hb_cd n) (ha_supp n) (hb_supp n)
      ((ha_K n).trans hK₁_sub) ((hb_K n).trans hK₂_sub)
  exact tendsto_nhds_unique ht3 ((ht1.add ht2).congr fun n ↦ (heq n).symm)

/-- Scalar homogeneity of `twCcVal` on $C_c(\Omega)$. -/
private lemma twCcVal_smul {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {u : EuclideanSpace ℝ (Fin N) → EReal} (hu : u ∈ PhiKSubharmonic k Ω)
    (c : ℝ) {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ Ω) :
    twCcVal hk1 hkN hΩ_open hΩ_conn hu (continuous_const.mul hφ_cont) hφ_supp.mul_left
      ((tsupport_mul_subset_right (f := fun _ ↦ c) (g := φ)).trans hφ_sub) =
    c * twCcVal hk1 hkN hΩ_open hΩ_conn hu hφ_cont hφ_supp hφ_sub := by
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := hφ_supp.exists_thickening_subset_open hΩ_open hφ_sub
  set K₀ : Set (EuclideanSpace ℝ (Fin N)) := Metric.cthickening (r₀ / 2) (tsupport φ)
  have hK₀_sub : K₀ ⊆ Ω :=
    (Metric.cthickening_subset_thickening' hr₀_pos (half_lt_self hr₀_pos) _).trans hr₀_sub
  obtain ⟨aSeq, ha_cd, ha_supp, ha_K, ha_unif, _, _⟩ :=
    exists_c2_mollify_approx hφ_cont hφ_supp hφ_supp Subset.rfl (half_pos hr₀_pos)
  have ht1 := twCcVal_spec hk1 hkN hΩ_open hΩ_conn hφ_supp.cthickening hK₀_sub hu
    hφ_cont hφ_supp hφ_sub ha_cd ha_supp ha_K ha_unif
  have hca_K : ∀ n, tsupport (fun y ↦ c * aSeq n y) ⊆ K₀ := fun n ↦
    (tsupport_mul_subset_right (f := fun _ ↦ c) (g := aSeq n)).trans (ha_K n)
  have hca_unif : ∀ δ > 0, ∀ᶠ n in atTop, ∀ x, |c * aSeq n x - c * φ x| ≤ δ := by
    intro δ hδ
    filter_upwards [ha_unif (δ / (|c| + 1)) (by positivity)] with n hn x
    rw [← mul_sub, abs_mul]
    have h1 := mul_le_mul_of_nonneg_left (hn x) (abs_nonneg c)
    have h2 : |c| * (δ / (|c| + 1)) ≤ δ := by
      have hden : 0 < |c| + 1 := by positivity
      rw [mul_div_assoc', div_le_iff₀ hden]; nlinarith [abs_nonneg c]
    exact h1.trans h2
  have ht2 := twCcVal_spec hk1 hkN hΩ_open hΩ_conn hφ_supp.cthickening hK₀_sub hu
    (continuous_const.mul hφ_cont) hφ_supp.mul_left
    ((tsupport_mul_subset_right (f := fun _ ↦ c) (g := φ)).trans hφ_sub)
    (fun n ↦ contDiff_const.mul (ha_cd n)) (fun n ↦ (ha_supp n).mul_left) hca_K hca_unif
  have heq : ∀ n, twC2Val hk1 hkN hΩ_open hΩ_conn hu (contDiff_const.mul (ha_cd n))
      (ha_supp n).mul_left ((hca_K n).trans hK₀_sub) =
      c * twC2Val hk1 hkN hΩ_open hΩ_conn hu (ha_cd n) (ha_supp n) ((ha_K n).trans hK₀_sub) :=
    fun n ↦ twC2Val_smul hk1 hkN hΩ_open hΩ_conn hu c (ha_cd n) (ha_supp n) ((ha_K n).trans hK₀_sub)
  exact tendsto_nhds_unique ht2 ((ht1.const_mul c).congr fun n ↦ (heq n).symm)

/-- Subtraction linearity of `twCcVal` on $C_c(\Omega)$. -/
private lemma twCcVal_sub {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {u : EuclideanSpace ℝ (Fin N) → EReal} (hu : u ∈ PhiKSubharmonic k Ω)
    {φ ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ_cont : Continuous φ) (hψ_cont : Continuous ψ)
    (hφ_supp : HasCompactSupport φ) (hψ_supp : HasCompactSupport ψ)
    (hφ_sub : tsupport φ ⊆ Ω) (hψ_sub : tsupport ψ ⊆ Ω)
    (hsub_supp : HasCompactSupport (fun y ↦ φ y - ψ y))
    (hsub_sub : tsupport (fun y ↦ φ y - ψ y) ⊆ Ω) :
    twCcVal hk1 hkN hΩ_open hΩ_conn hu (hφ_cont.sub hψ_cont) hsub_supp hsub_sub =
      twCcVal hk1 hkN hΩ_open hΩ_conn hu hφ_cont hφ_supp hφ_sub -
        twCcVal hk1 hkN hΩ_open hΩ_conn hu hψ_cont hψ_supp hψ_sub := by
  let negψ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ (-1 : ℝ) * ψ y
  have hneg_cont : Continuous negψ := continuous_const.mul hψ_cont
  have hneg_supp : HasCompactSupport negψ := hψ_supp.mul_left
  have hneg_sub : tsupport negψ ⊆ Ω :=
    (tsupport_mul_subset_right (f := fun _ ↦ (-1 : ℝ)) (g := ψ)).trans hψ_sub
  have heq : (fun y ↦ φ y - ψ y) = φ + negψ := funext fun y ↦ by
    simp only [Pi.add_apply, negψ]; ring
  rw [twCcVal_congr hk1 hkN hΩ_open hΩ_conn hu heq (hφ_cont.sub hψ_cont) (hφ_cont.add hneg_cont)
    hsub_supp (hφ_supp.add hneg_supp) hsub_sub
    ((tsupport_add (f := φ) (g := negψ)).trans (Set.union_subset hφ_sub hneg_sub))]
  rw [twCcVal_add hk1 hkN hΩ_open hΩ_conn hu hφ_cont hneg_cont hφ_supp hneg_supp hφ_sub hneg_sub]
  rw [twCcVal_smul hk1 hkN hΩ_open hΩ_conn hu (-1) hψ_cont hψ_supp hψ_sub]
  ring

/-- Positivity of `twCcVal` for nonnegative test functions $\varphi \ge 0$. -/
private lemma twCcVal_nonneg {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {u : EuclideanSpace ℝ (Fin N) → EReal} (hu : u ∈ PhiKSubharmonic k Ω)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ_cont : Continuous φ)
    (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ Ω) (hφ_nn : ∀ x, 0 ≤ φ x) :
    0 ≤ twCcVal hk1 hkN hΩ_open hΩ_conn hu hφ_cont hφ_supp hφ_sub := by
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := hφ_supp.exists_thickening_subset_open hΩ_open hφ_sub
  have hK₀_sub : Metric.cthickening (r₀ / 2) (tsupport φ) ⊆ Ω :=
    (Metric.cthickening_subset_thickening' hr₀_pos (half_lt_self hr₀_pos) _).trans hr₀_sub
  obtain ⟨aSeq, ha_cd, ha_supp, ha_K, ha_unif, ha_nn, _⟩ :=
    exists_c2_mollify_approx hφ_cont hφ_supp hφ_supp Subset.rfl (half_pos hr₀_pos)
  have ht := twCcVal_spec hk1 hkN hΩ_open hΩ_conn hφ_supp.cthickening hK₀_sub hu
    hφ_cont hφ_supp hφ_sub ha_cd ha_supp ha_K ha_unif
  exact ge_of_tendsto ht (Eventually.of_forall fun n ↦
    twC2Val_nonneg hk1 hkN hΩ_open hΩ_conn hu (ha_cd n) (ha_supp n) ((ha_K n).trans hK₀_sub)
      (ha_nn hφ_nn n))

/-- Uniform local total-mass bound for `twCcVal` on $C_c(K)$ with constant independent of
$u, \varphi$. -/
private lemma twCcVal_abs_le_of_compact {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω V K : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hV_open : IsOpen V) (hV_comp : IsCompact (closure V)) (hV_sub : closure V ⊆ Ω)
    (hK_comp : IsCompact K) (hKV : K ⊆ V) :
    ∃ CK : ℝ, 0 ≤ CK ∧
      ∀ {u : EuclideanSpace ℝ (Fin N) → EReal} (hu : u ∈ PhiKSubharmonic k Ω) {C : ℝ},
        0 ≤ C → (∀ x ∈ closure V, u x ≤ (C : EReal)) →
        ∀ {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ_cont : Continuous φ)
          (hφ_supp : HasCompactSupport φ) (hφ_K : tsupport φ ⊆ K) {Mφ : ℝ},
          0 ≤ Mφ → (∀ x, |φ x| ≤ Mφ) →
          |twCcVal hk1 hkN hΩ_open hΩ_conn hu hφ_cont hφ_supp
              (hφ_K.trans (hKV.trans (subset_closure.trans hV_sub)))| ≤
            CK * (∫ x in V, (C + 1 - (u x).toReal) ∂volume) ^ k * Mφ := by
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := hK_comp.exists_thickening_subset_open hV_open hKV
  set K₁ : Set (EuclideanSpace ℝ (Fin N)) := Metric.cthickening (r₀ / 2) K
  have hK₁_comp : IsCompact K₁ := hK_comp.cthickening
  have hK₁_V : K₁ ⊆ V :=
    (Metric.cthickening_subset_thickening' hr₀_pos (half_lt_self hr₀_pos) K).trans hr₀_sub
  obtain ⟨CK, hCK_nn, hCK⟩ := twC2Val_abs_le_of_compact hk1 hkN hΩ_open hΩ_conn
    hV_open hV_comp hV_sub hK₁_comp hK₁_V
  refine ⟨CK, hCK_nn, fun {u} hu {C} hC_nn hC_ub {φ} hφ_cont hφ_supp hφ_K {Mφ} hMφ_nn hMφ ↦ ?_⟩
  obtain ⟨aSeq, ha_cd, ha_supp, ha_K₁, ha_unif, _, ha_bnd⟩ :=
    exists_c2_mollify_approx hφ_cont hφ_supp hK_comp hφ_K (half_pos hr₀_pos)
  have ht := twCcVal_spec hk1 hkN hΩ_open hΩ_conn hK₁_comp
    (hK₁_V.trans (subset_closure.trans hV_sub))
    hu hφ_cont hφ_supp (hφ_K.trans (hKV.trans (subset_closure.trans hV_sub)))
    ha_cd ha_supp ha_K₁ ha_unif
  exact le_of_tendsto ht.abs (Eventually.of_forall fun n ↦
    hCK hu hC_nn hC_ub (ha_cd n) (ha_supp n) (ha_K₁ n) hMφ_nn (ha_bnd Mφ hMφ n))

/-- Classical $C^2$ consistency of `twCcVal`: if $u = w$ on $\Omega$ with $w \in C^2(\Omega)$, then
$\Lambda_u(\varphi) = \int_{\mathrm{tsupport}\,\varphi} \varphi\,F_k[w]$. -/
private lemma twCcVal_eq_integral_of_contDiffOn {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {u : EuclideanSpace ℝ (Fin N) → EReal} {w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : u ∈ PhiKSubharmonic k Ω) (hw : ContDiffOn ℝ 2 w Ω)
    (heq : ∀ x ∈ Ω, u x = (w x : EReal))
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ_cont : Continuous φ)
    (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ Ω) :
    twCcVal hk1 hkN hΩ_open hΩ_conn hu hφ_cont hφ_supp hφ_sub =
      ∫ x in tsupport φ, φ x * kHessianOp k w x ∂volume := by
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := hφ_supp.exists_thickening_subset_open hΩ_open hφ_sub
  set K₁ : Set (EuclideanSpace ℝ (Fin N)) := Metric.cthickening (r₀ / 2) (tsupport φ)
  have hK₁_comp : IsCompact K₁ := hφ_supp.cthickening
  have hK₁_sub : K₁ ⊆ Ω :=
    (Metric.cthickening_subset_thickening' hr₀_pos (half_lt_self hr₀_pos) _).trans hr₀_sub
  obtain ⟨aSeq, ha_cd, ha_supp, ha_K₁, ha_unif, _, _⟩ :=
    exists_c2_mollify_approx hφ_cont hφ_supp hφ_supp Subset.rfl (half_pos hr₀_pos)
  have ht := twCcVal_spec hk1 hkN hΩ_open hΩ_conn hK₁_comp hK₁_sub hu
    hφ_cont hφ_supp hφ_sub ha_cd ha_supp ha_K₁ ha_unif
  have hSk_cont : ContinuousOn (fun x ↦ kHessianOp k w x) K₁ :=
    continuousOn_kHessianOp_of_contDiffOn hΩ_open hK₁_sub hw
  obtain ⟨M₀, hM₀⟩ := hK₁_comp.exists_bound_of_continuousOn hSk_cont
  set M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hvol_nn : 0 ≤ volume.real K₁ := measureReal_nonneg
  have hsub_K₁ : tsupport φ ⊆ K₁ := Metric.self_subset_cthickening _
  have heq_n : ∀ n, twC2Val hk1 hkN hΩ_open hΩ_conn hu (ha_cd n) (ha_supp n)
      ((ha_K₁ n).trans hK₁_sub) = ∫ x in K₁, aSeq n x * kHessianOp k w x ∂volume := fun n ↦ by
    rw [twC2Val_eq_integral_of_contDiffOn hk1 hkN hΩ_open hΩ_conn hu hw heq
      (ha_cd n) (ha_supp n) ((ha_K₁ n).trans hK₁_sub)]
    symm
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hK₁_comp.measurableSet.nullMeasurableSet
      (ha_K₁ n) (Eventually.of_forall fun x ⟨_, hnot⟩ ↦ ?_)
    simp [image_eq_zero_of_notMem_tsupport hnot]
  have hφ_K₁_eq : ∫ x in K₁, φ x * kHessianOp k w x ∂volume =
      ∫ x in tsupport φ, φ x * kHessianOp k w x ∂volume := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hK₁_comp.measurableSet.nullMeasurableSet
      hsub_K₁ (Eventually.of_forall fun x ⟨_, hnot⟩ ↦ ?_)
    simp [image_eq_zero_of_notMem_tsupport hnot]
  have ht_int : Tendsto (fun n ↦ ∫ x in K₁, aSeq n x * kHessianOp k w x ∂volume) atTop
      (𝓝 (∫ x in K₁, φ x * kHessianOp k w x ∂volume)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    set η : ℝ := δ / (2 * (M + 1) * (volume.real K₁ + 1))
    have hη_pos : 0 < η := by positivity
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ha_unif η hη_pos)
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hint_n : IntegrableOn (fun x ↦ aSeq n x * kHessianOp k w x) K₁ volume :=
      ((ha_cd n).continuous.continuousOn.mul hSk_cont).integrableOn_compact hK₁_comp
    have hint_φ : IntegrableOn (fun x ↦ φ x * kHessianOp k w x) K₁ volume :=
      (hφ_cont.continuousOn.mul hSk_cont).integrableOn_compact hK₁_comp
    rw [Real.dist_eq, ← integral_sub hint_n hint_φ]
    have h1 := abs_integral_le_integral_abs
      (f := fun x ↦ aSeq n x * kHessianOp k w x - φ x * kHessianOp k w x)
      (μ := volume.restrict K₁)
    have h2 : ∫ x in K₁, |aSeq n x * kHessianOp k w x - φ x * kHessianOp k w x| ∂volume ≤
        ∫ _x in K₁, (η * M) ∂volume := by
      refine setIntegral_mono_on (hint_n.sub hint_φ).abs
        (integrableOn_const (hs := (hK₁_comp.measure_lt_top (μ := volume)).ne))
        hK₁_comp.measurableSet fun x hx ↦ ?_
      rw [← sub_mul, abs_mul]
      exact mul_le_mul (hN₀ n hn x) ((hM₀ x hx).trans (le_max_left M₀ 0)) (abs_nonneg _) hη_pos.le
    rw [setIntegral_const, smul_eq_mul] at h2
    have h3 : volume.real K₁ * (η * M) < δ := by
      dsimp only [η]
      have hden : 0 < 2 * (M + 1) * (volume.real K₁ + 1) := by positivity
      have hprod : volume.real K₁ * M < (M + 1) * (volume.real K₁ + 1) := by nlinarith
      have heq1 : volume.real K₁ * (δ / (2 * (M + 1) * (volume.real K₁ + 1)) * M) =
          (volume.real K₁ * M) / ((M + 1) * (volume.real K₁ + 1)) * (δ / 2) := by
        field_simp [hden.ne']
      rw [heq1]
      have hfrac : (volume.real K₁ * M) / ((M + 1) * (volume.real K₁ + 1)) < 1 :=
        (div_lt_one (by positivity)).mpr hprod
      nlinarith
    linarith
  rw [← hφ_K₁_eq]
  exact tendsto_nhds_unique ht (ht_int.congr fun n ↦ (heq_n n).symm)

/-- Continuity of `twCcVal` under locally uniformly upper-bounded a.e. convergence in
$\Phi^k(\Omega)$. -/
private lemma twCcVal_tendsto_of_ae_tendsto {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal} {u : EuclideanSpace ℝ (Fin N) → EReal}
    (huSeq : ∀ m, uSeq m ∈ PhiKSubharmonic k Ω) (hu : u ∈ PhiKSubharmonic k Ω)
    (hupper : ∀ K, IsCompact K → K ⊆ Ω → ∃ C : ℝ, ∀ m, ∀ x ∈ K, uSeq m x ≤ (C : EReal))
    (hae : ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun m ↦ uSeq m x) atTop (𝓝 (u x)))
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ_cont : Continuous φ)
    (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ Ω) :
    Tendsto (fun m ↦ twCcVal hk1 hkN hΩ_open hΩ_conn (huSeq m) hφ_cont hφ_supp hφ_sub) atTop
      (𝓝 (twCcVal hk1 hkN hΩ_open hΩ_conn hu hφ_cont hφ_supp hφ_sub)) := by
  obtain ⟨V, hV_open, hφ_V, hV_comp, hV_sub⟩ :=
    exists_precompact_open_between hΩ_open hφ_supp hφ_sub
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := hφ_supp.exists_thickening_subset_open hV_open hφ_V
  set K₁ : Set (EuclideanSpace ℝ (Fin N)) := Metric.cthickening (r₀ / 2) (tsupport φ)
  have hK₁_comp : IsCompact K₁ := hφ_supp.cthickening
  have hK₁_V : K₁ ⊆ V :=
    (Metric.cthickening_subset_thickening' hr₀_pos (half_lt_self hr₀_pos) _).trans hr₀_sub
  have hK₁_Ω : K₁ ⊆ Ω := hK₁_V.trans (subset_closure.trans hV_sub)
  obtain ⟨C₀, hC₀⟩ := hupper (closure V) hV_comp hV_sub
  have hu_ksh : IsKSubharmonicOn k Ω u := ((mem_phiKSubharmonic_iff u).mp hu).1
  obtain ⟨C₁, hC₁⟩ := exists_upper_bound_on_compact_of_isKSubharmonicOn hu_ksh hV_comp hV_sub
  set C : ℝ := max (max C₀ C₁) 0
  have hC_nn : 0 ≤ C := le_max_right _ _
  have hC_seq : ∀ m, ∀ x ∈ closure V, uSeq m x ≤ (C : EReal) := fun m x hx ↦
    (hC₀ m x hx).trans (EReal.coe_le_coe_iff.mpr ((le_max_left C₀ C₁).trans (le_max_left _ 0)))
  have hC_u : ∀ x ∈ closure V, u x ≤ (C : EReal) := fun x hx ↦
    (hC₁ x hx).trans (EReal.coe_le_coe_iff.mpr ((le_max_right C₀ C₁).trans (le_max_left _ 0)))
  obtain ⟨⟨B_L1, hB_L1_nn, hB_L1⟩, _⟩ :=
    tendsto_L1_on_compact_of_ae_tendsto hk1 hkN hΩ_open hΩ_conn hV_comp hV_sub
      huSeq hu hupper hae
  have hV_fin : volume V ≠ ⊤ := ((measure_mono subset_closure).trans_lt hV_comp.measure_lt_top).ne
  set A : ℝ := max (volume.real V * (C + 1) + B_L1)
    (max (∫ x in V, (C + 1 - (u x).toReal) ∂volume) 0)
  have hA_nn : 0 ≤ A := (le_max_right _ 0).trans (le_max_right _ _)
  have hIu_le_A : ∫ x in V, (C + 1 - (u x).toReal) ∂volume ≤ A :=
    (le_max_left _ 0).trans (le_max_right _ _)
  have hIu_nn : 0 ≤ ∫ x in V, (C + 1 - (u x).toReal) ∂volume := by
    refine setIntegral_nonneg hV_open.measurableSet fun x hx ↦ ?_
    have hle := toReal_le_of_le_coe_of_nonneg (hu_ksh.lt_top (hV_sub (subset_closure hx)))
      (hC_u x (subset_closure hx)) hC_nn
    linarith
  have hIseq_bounds : ∀ m,
      0 ≤ ∫ x in V, (C + 1 - (uSeq m x).toReal) ∂volume ∧
      ∫ x in V, (C + 1 - (uSeq m x).toReal) ∂volume ≤ A := fun m ↦ by
    have hm_ksh : IsKSubharmonicOn k Ω (uSeq m) :=
      ((mem_phiKSubharmonic_iff (uSeq m)).mp (huSeq m)).1
    have hnn : 0 ≤ ∫ x in V, (C + 1 - (uSeq m x).toReal) ∂volume := by
      refine setIntegral_nonneg hV_open.measurableSet fun x hx ↦ ?_
      have hle := toReal_le_of_le_coe_of_nonneg (hm_ksh.lt_top (hV_sub (subset_closure hx)))
        (hC_seq m x (subset_closure hx)) hC_nn
      linarith
    have hloc_m := (ae_ne_bot_and_locallyIntegrableOn_of_mem_phiKSubharmonic
      hk1 hkN hΩ_open hΩ_conn (huSeq m)).2
    have hm_intV : IntegrableOn (fun x ↦ (uSeq m x).toReal) V volume :=
      (hloc_m.integrableOn_compact_subset hV_sub hV_comp).mono_set subset_closure
    have h1 : ∫ x in V, (C + 1 - (uSeq m x).toReal) ∂volume =
        volume.real V * (C + 1) - ∫ x in V, (uSeq m x).toReal ∂volume := by
      rw [integral_sub (integrableOn_const (hs := hV_fin)) hm_intV, setIntegral_const, smul_eq_mul]
    have h2 : -(∫ x in V, (uSeq m x).toReal ∂volume) ≤
        ∫ x in V, |(uSeq m x).toReal| ∂volume :=
      (neg_le_abs _).trans abs_integral_le_integral_abs
    have h3 : ∫ x in V, |(uSeq m x).toReal| ∂volume ≤
        ∫ x in closure V, |(uSeq m x).toReal| ∂volume :=
      setIntegral_mono_set (hloc_m.integrableOn_compact_subset hV_sub hV_comp).abs
        (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall subset_closure)
    have h4 := hB_L1 m
    exact ⟨hnn, (by linarith : ∫ x in V, (C + 1 - (uSeq m x).toReal) ∂volume ≤
      volume.real V * (C + 1) + B_L1).trans (le_max_left _ _)⟩
  obtain ⟨CK₁, hCK₁_nn, hCK₁⟩ := twCcVal_abs_le_of_compact hk1 hkN hΩ_open hΩ_conn
    hV_open hV_comp hV_sub hK₁_comp hK₁_V
  set M_mass : ℝ := CK₁ * A ^ k
  have hM_mass_nn : 0 ≤ M_mass := by positivity
  obtain ⟨aSeq, ha_cd, ha_supp, ha_K₁, ha_unif, _, _⟩ :=
    exists_c2_mollify_approx hφ_cont hφ_supp hφ_supp Subset.rfl (half_pos hr₀_pos)
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set η : ℝ := δ / (4 * (M_mass + 1))
  have hη_pos : 0 < η := by positivity
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (ha_unif η hη_pos)
  let ψ : EuclideanSpace ℝ (Fin N) → ℝ := aSeq n₀
  have hψ_cd : ContDiff ℝ 2 ψ := ha_cd n₀
  have hψ_supp : HasCompactSupport ψ := ha_supp n₀
  have hψ_K₁ : tsupport ψ ⊆ K₁ := ha_K₁ n₀
  have hψ_Ω : tsupport ψ ⊆ Ω := hψ_K₁.trans hK₁_Ω
  have hdiff_K₁ : tsupport (fun y ↦ φ y - ψ y) ⊆ K₁ :=
    (tsupport_sub φ ψ).trans (Set.union_subset (Metric.self_subset_cthickening _) hψ_K₁)
  have hdiff_supp : HasCompactSupport (fun y ↦ φ y - ψ y) :=
    hK₁_comp.of_isClosed_subset (isClosed_tsupport _) hdiff_K₁
  have hdiff_pt : ∀ x, |φ x - ψ x| ≤ η := fun x ↦ by
    rw [abs_sub_comm]; exact hn₀ n₀ le_rfl x
  have hη_bnd : M_mass * η < δ / 3 := by
    dsimp only [η]
    have hden : 0 < 4 * (M_mass + 1) := by positivity
    have heq1 : M_mass * (δ / (4 * (M_mass + 1))) = M_mass / (M_mass + 1) * (δ / 4) := by
      field_simp [hden.ne']
    rw [heq1]
    have hfrac : M_mass / (M_mass + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    nlinarith
  have herr_u : |twCcVal hk1 hkN hΩ_open hΩ_conn hu hφ_cont hφ_supp hφ_sub -
      twCcVal hk1 hkN hΩ_open hΩ_conn hu hψ_cd.continuous hψ_supp hψ_Ω| < δ / 3 := by
    rw [← twCcVal_sub hk1 hkN hΩ_open hΩ_conn hu hφ_cont hψ_cd.continuous hφ_supp hψ_supp
      hφ_sub hψ_Ω hdiff_supp (hdiff_K₁.trans hK₁_Ω)]
    have h1 := hCK₁ hu hC_nn hC_u (hφ_cont.sub hψ_cd.continuous) hdiff_supp hdiff_K₁
      hη_pos.le hdiff_pt
    have h2 : CK₁ * (∫ x in V, (C + 1 - (u x).toReal) ∂volume) ^ k * η ≤ M_mass * η :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hIu_nn hIu_le_A k) hCK₁_nn) hη_pos.le
    exact (h1.trans h2).trans_lt hη_bnd
  have herr_seq : ∀ m, |twCcVal hk1 hkN hΩ_open hΩ_conn (huSeq m) hφ_cont hφ_supp hφ_sub -
      twCcVal hk1 hkN hΩ_open hΩ_conn (huSeq m) hψ_cd.continuous hψ_supp hψ_Ω| < δ / 3 := fun m ↦ by
    rw [← twCcVal_sub hk1 hkN hΩ_open hΩ_conn (huSeq m) hφ_cont hψ_cd.continuous hφ_supp hψ_supp
      hφ_sub hψ_Ω hdiff_supp (hdiff_K₁.trans hK₁_Ω)]
    have h1 := hCK₁ (huSeq m) hC_nn (hC_seq m) (hφ_cont.sub hψ_cd.continuous) hdiff_supp hdiff_K₁
      hη_pos.le hdiff_pt
    have h2 : CK₁ * (∫ x in V, (C + 1 - (uSeq m x).toReal) ∂volume) ^ k * η ≤ M_mass * η :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hIseq_bounds m).1 (hIseq_bounds m).2 k)
          hCK₁_nn) hη_pos.le
    exact (h1.trans h2).trans_lt hη_bnd
  have ht_ψ := twC2Val_tendsto_of_ae_tendsto hk1 hkN hΩ_open hΩ_conn huSeq hu hupper hae
    hψ_cd hψ_supp hψ_Ω
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp ht_ψ (δ / 3) (by positivity)
  refine ⟨M₀, fun m hm ↦ ?_⟩
  have hmid := hM₀ m hm
  rw [Real.dist_eq,
    ← twCcVal_eq_twC2Val hk1 hkN hΩ_open hΩ_conn (huSeq m) hψ_cd hψ_supp hψ_Ω,
    ← twCcVal_eq_twC2Val hk1 hkN hΩ_open hΩ_conn hu hψ_cd hψ_supp hψ_Ω] at hmid
  rw [Real.dist_eq]
  have htri : |twCcVal hk1 hkN hΩ_open hΩ_conn (huSeq m) hφ_cont hφ_supp hφ_sub -
      twCcVal hk1 hkN hΩ_open hΩ_conn hu hφ_cont hφ_supp hφ_sub| ≤
      |twCcVal hk1 hkN hΩ_open hΩ_conn (huSeq m) hφ_cont hφ_supp hφ_sub -
        twCcVal hk1 hkN hΩ_open hΩ_conn (huSeq m) hψ_cd.continuous hψ_supp hψ_Ω| +
      |twCcVal hk1 hkN hΩ_open hΩ_conn (huSeq m) hψ_cd.continuous hψ_supp hψ_Ω -
        twCcVal hk1 hkN hΩ_open hΩ_conn hu hψ_cd.continuous hψ_supp hψ_Ω| +
      |twCcVal hk1 hkN hΩ_open hΩ_conn hu hφ_cont hφ_supp hφ_sub -
        twCcVal hk1 hkN hΩ_open hΩ_conn hu hψ_cd.continuous hψ_supp hψ_Ω| := by
    have h1 := abs_sub_le
      (twCcVal hk1 hkN hΩ_open hΩ_conn (huSeq m) hφ_cont hφ_supp hφ_sub)
      (twCcVal hk1 hkN hΩ_open hΩ_conn (huSeq m) hψ_cd.continuous hψ_supp hψ_Ω)
      (twCcVal hk1 hkN hΩ_open hΩ_conn hu hφ_cont hφ_supp hφ_sub)
    have h2 := abs_sub_le
      (twCcVal hk1 hkN hΩ_open hΩ_conn (huSeq m) hψ_cd.continuous hψ_supp hψ_Ω)
      (twCcVal hk1 hkN hΩ_open hΩ_conn hu hψ_cd.continuous hψ_supp hψ_Ω)
      (twCcVal hk1 hkN hΩ_open hΩ_conn hu hφ_cont hφ_supp hφ_sub)
    rw [abs_sub_comm (twCcVal hk1 hkN hΩ_open hΩ_conn hu hψ_cd.continuous hψ_supp hψ_Ω)] at h2
    linarith
  linarith [herr_seq m, herr_u]

/-! ### 3. Extension $C_c(\Omega) \leftrightarrow C_c(\mathbb{R}^N)$ and Riesz–Markov–Kakutani -/

/-- Zero-extension of $f \in C_c(\Omega, \mathbb{R})$ to $\mathbb{R}^N$. -/
private noncomputable def extendCcFun (Ω : Set (EuclideanSpace ℝ (Fin N))) (f : C_c(Ω, ℝ))
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  @dite _ (x ∈ Ω) (Classical.propDecidable _) (fun hx ↦ f ⟨x, hx⟩) (fun _ ↦ 0)

private lemma extendCcFun_of_mem {Ω : Set (EuclideanSpace ℝ (Fin N))} {f : C_c(Ω, ℝ)}
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    extendCcFun Ω f x = f ⟨x, hx⟩ := dite_eq_left hx

private lemma extendCcFun_of_notMem {Ω : Set (EuclideanSpace ℝ (Fin N))} {f : C_c(Ω, ℝ)}
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∉ Ω) :
    extendCcFun Ω f x = 0 := dite_eq_right hx

private lemma tsupport_extendCcFun_subset_image (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f : C_c(Ω, ℝ)) :
    tsupport (extendCcFun Ω f) ⊆ Subtype.val '' tsupport f := by
  have hK_comp : IsCompact (Subtype.val '' tsupport f) :=
    f.hasCompactSupport.image continuous_subtype_val
  refine closure_minimal (fun x hx ↦ ?_) hK_comp.isClosed
  by_cases hmem : x ∈ Ω
  · rw [Function.mem_support, extendCcFun_of_mem hmem] at hx
    exact ⟨⟨x, hmem⟩, subset_tsupport _ hx, rfl⟩
  · rw [Function.mem_support, extendCcFun_of_notMem hmem] at hx
    exact (hx rfl).elim

private lemma hasCompactSupport_extendCcFun (Ω : Set (EuclideanSpace ℝ (Fin N))) (f : C_c(Ω, ℝ)) :
    HasCompactSupport (extendCcFun Ω f) :=
  (f.hasCompactSupport.image continuous_subtype_val).of_isClosed_subset
    (isClosed_tsupport _) (tsupport_extendCcFun_subset_image Ω f)

private lemma tsupport_extendCcFun_subset (Ω : Set (EuclideanSpace ℝ (Fin N))) (f : C_c(Ω, ℝ)) :
    tsupport (extendCcFun Ω f) ⊆ Ω :=
  (tsupport_extendCcFun_subset_image Ω f).trans (Subtype.coe_image_subset Ω _)

private lemma continuous_extendCcFun {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    (f : C_c(Ω, ℝ)) : Continuous (extendCcFun Ω f) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ Ω
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hf_at := Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := ⟨x, hx⟩)) ε hε
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hf_at
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.isOpen_iff.mp hΩ x hx
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun y hy ↦ ?_⟩
    have hyΩ : y ∈ Ω := hδ₂ (lt_of_lt_of_le hy (min_le_right _ _))
    have hyd : dist (⟨y, hyΩ⟩ : Ω) ⟨x, hx⟩ < δ₁ := lt_of_lt_of_le hy (min_le_left _ _)
    rw [extendCcFun_of_mem hyΩ, extendCcFun_of_mem hx]
    exact hδ₁ hyd
  · set K : Set (EuclideanSpace ℝ (Fin N)) := Subtype.val '' tsupport f
    have hK_closed : IsClosed K := (f.hasCompactSupport.image continuous_subtype_val).isClosed
    have hx_notK : x ∉ K := fun h ↦ hx (Subtype.coe_image_subset Ω _ h)
    have hnhds : Kᶜ ∈ 𝓝 x := hK_closed.isOpen_compl.mem_nhds hx_notK
    have hev : extendCcFun Ω f =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hnhds] with y hy
      exact image_eq_zero_of_notMem_tsupport fun h ↦ hy (tsupport_extendCcFun_subset_image Ω f h)
    exact continuousAt_const.congr hev.symm

private lemma extendCcFun_add (Ω : Set (EuclideanSpace ℝ (Fin N))) (f g : C_c(Ω, ℝ)) :
    extendCcFun Ω (f + g) = extendCcFun Ω f + extendCcFun Ω g := by
  ext x
  by_cases hx : x ∈ Ω
  · simp [extendCcFun_of_mem hx]
  · simp [extendCcFun_of_notMem hx]

private lemma extendCcFun_smul (Ω : Set (EuclideanSpace ℝ (Fin N))) (c : ℝ) (f : C_c(Ω, ℝ)) :
    extendCcFun Ω (c • f) = fun x ↦ c * extendCcFun Ω f x := by
  ext x
  by_cases hx : x ∈ Ω
  · simp [extendCcFun_of_mem hx]
  · simp [extendCcFun_of_notMem hx]

private lemma extendCcFun_nonneg {Ω : Set (EuclideanSpace ℝ (Fin N))} {f : C_c(Ω, ℝ)}
    (hf : 0 ≤ f) (x : EuclideanSpace ℝ (Fin N)) : 0 ≤ extendCcFun Ω f x := by
  by_cases hx : x ∈ Ω
  · rw [extendCcFun_of_mem hx]; exact hf ⟨x, hx⟩
  · rw [extendCcFun_of_notMem hx]

/-- Restriction of $\varphi \in C_c(\mathbb{R}^N, \mathbb{R})$ with $\mathrm{tsupport}\,\varphi
\subseteq \Omega$ to $C_c(\Omega, \mathbb{R})$. -/
private def restrictCc {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (φ : C_c(EuclideanSpace ℝ (Fin N), ℝ)) (hφ_sub : tsupport φ ⊆ Ω) : C_c(Ω, ℝ) where
  toFun := fun x ↦ φ x.1
  continuous_toFun := φ.continuous.comp continuous_subtype_val
  hasCompactSupport' := by
    have hcomp : IsCompact (Subtype.val ⁻¹' tsupport φ : Set Ω) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage' φ.hasCompactSupport
        (by rwa [Subtype.range_val])
    have hclosed : IsClosed (Subtype.val ⁻¹' tsupport φ : Set Ω) :=
      (isClosed_tsupport φ).preimage continuous_subtype_val
    have hsub : tsupport (fun x : Ω ↦ φ x.1) ⊆ Subtype.val ⁻¹' tsupport φ :=
      closure_minimal (fun x hx ↦ subset_tsupport _ hx) hclosed
    exact hcomp.of_isClosed_subset (isClosed_tsupport _) hsub

private lemma extendCcFun_restrictCc {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (φ : C_c(EuclideanSpace ℝ (Fin N), ℝ)) (hφ_sub : tsupport φ ⊆ Ω) :
    extendCcFun Ω (restrictCc φ hφ_sub) = φ := by
  ext x
  by_cases hx : x ∈ Ω
  · rw [extendCcFun_of_mem hx]; rfl
  · rw [extendCcFun_of_notMem hx]
    exact (image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφ_sub h)).symm

/-- The positive linear functional $\Lambda_u : C_c(\Omega, \mathbb{R}) \to_p \mathbb{R}$
associated to $u \in \Phi^k(\Omega)$. -/
private noncomputable def twPosLinearMap {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {u : EuclideanSpace ℝ (Fin N) → EReal} (hu : u ∈ PhiKSubharmonic k Ω) :
    C_c(Ω, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun f ↦ twCcVal hk1 hkN hΩ_open hΩ_conn hu
        (continuous_extendCcFun hΩ_open f) (hasCompactSupport_extendCcFun Ω f)
        (tsupport_extendCcFun_subset Ω f)
      map_add' := fun f g ↦ by
        rw [twCcVal_congr hk1 hkN hΩ_open hΩ_conn hu (extendCcFun_add Ω f g)
          (continuous_extendCcFun hΩ_open (f + g))
          ((continuous_extendCcFun hΩ_open f).add (continuous_extendCcFun hΩ_open g))
          (hasCompactSupport_extendCcFun Ω (f + g))
          ((hasCompactSupport_extendCcFun Ω f).add (hasCompactSupport_extendCcFun Ω g))
          (tsupport_extendCcFun_subset Ω (f + g))
          ((tsupport_add (f := extendCcFun Ω f) (g := extendCcFun Ω g)).trans
            (Set.union_subset (tsupport_extendCcFun_subset Ω f)
              (tsupport_extendCcFun_subset Ω g)))]
        exact twCcVal_add hk1 hkN hΩ_open hΩ_conn hu
          (continuous_extendCcFun hΩ_open f) (continuous_extendCcFun hΩ_open g)
          (hasCompactSupport_extendCcFun Ω f) (hasCompactSupport_extendCcFun Ω g)
          (tsupport_extendCcFun_subset Ω f) (tsupport_extendCcFun_subset Ω g)
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [twCcVal_congr hk1 hkN hΩ_open hΩ_conn hu (extendCcFun_smul Ω c f)
          (continuous_extendCcFun hΩ_open (c • f))
          (continuous_const.mul (continuous_extendCcFun hΩ_open f))
          (hasCompactSupport_extendCcFun Ω (c • f))
          (hasCompactSupport_extendCcFun Ω f).mul_left
          (tsupport_extendCcFun_subset Ω (c • f))
          ((tsupport_mul_subset_right (f := fun _ ↦ c) (g := extendCcFun Ω f)).trans
            (tsupport_extendCcFun_subset Ω f))]
        exact twCcVal_smul hk1 hkN hΩ_open hΩ_conn hu c
          (continuous_extendCcFun hΩ_open f) (hasCompactSupport_extendCcFun Ω f)
          (tsupport_extendCcFun_subset Ω f) }
    (fun f hf ↦ twCcVal_nonneg hk1 hkN hΩ_open hΩ_conn hu
      (continuous_extendCcFun hΩ_open f) (hasCompactSupport_extendCcFun Ω f)
      (tsupport_extendCcFun_subset Ω f) (extendCcFun_nonneg hf))

/-- The Trudinger–Wang $k$-Hessian Radon measure operator on an open connected set $\Omega$. -/
private noncomputable def twMeasureOp {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (u : EuclideanSpace ℝ (Fin N) → EReal) : Measure (EuclideanSpace ℝ (Fin N)) :=
  @dite _ (u ∈ PhiKSubharmonic k Ω) (Classical.propDecidable _)
    (fun hu ↦
      let _ : LocallyCompactSpace Ω := hΩ_open.locallyCompactSpace
      Measure.map ((↑) : Ω → EuclideanSpace ℝ (Fin N))
        (RealRMK.rieszMeasure (twPosLinearMap hk1 hkN hΩ_open hΩ_conn hu)))
    (fun _ ↦ 0)

/-- Integration against `twMeasureOp` on $\Omega$ recovers `twCcVal` on every
$\varphi \in C_c(\mathbb{R}^N, \mathbb{R})$ with $\mathrm{tsupport}\,\varphi \subseteq \Omega$. -/
private lemma setIntegral_twMeasureOp {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {u : EuclideanSpace ℝ (Fin N) → EReal} (hu : u ∈ PhiKSubharmonic k Ω)
    (φ : C_c(EuclideanSpace ℝ (Fin N), ℝ)) (hφ_sub : tsupport φ ⊆ Ω) :
    ∫ x in Ω, φ x ∂(twMeasureOp hk1 hkN hΩ_open hΩ_conn u) =
      twCcVal hk1 hkN hΩ_open hΩ_conn hu φ.continuous φ.hasCompactSupport hφ_sub := by
  let _ : LocallyCompactSpace Ω := hΩ_open.locallyCompactSpace
  set ν : Measure Ω := RealRMK.rieszMeasure (twPosLinearMap hk1 hkN hΩ_open hΩ_conn hu)
  have hdef : twMeasureOp hk1 hkN hΩ_open hΩ_conn u = Measure.map Subtype.val ν :=
    dite_eq_left hu
  have hrestrict : (Measure.map Subtype.val ν).restrict Ω = Measure.map Subtype.val ν := by
    rw [Measure.restrict_map measurable_subtype_coe hΩ_open.measurableSet]
    have hpre : (Subtype.val : Ω → EuclideanSpace ℝ (Fin N)) ⁻¹' Ω = Set.univ := by
      ext y; exact iff_of_true y.2 trivial
    rw [hpre, Measure.restrict_univ]
  have hφ_meas : AEStronglyMeasurable (fun x ↦ φ x) (Measure.map Subtype.val ν) :=
    φ.continuous.aestronglyMeasurable
  rw [hdef, hrestrict, integral_map measurable_subtype_coe.aemeasurable hφ_meas]
  have hrhs : ∫ y : Ω, φ y.1 ∂ν = ∫ y : Ω, restrictCc φ hφ_sub y ∂ν := rfl
  rw [hrhs, RealRMK.integral_rieszMeasure]
  exact twCcVal_congr hk1 hkN hΩ_open hΩ_conn hu (extendCcFun_restrictCc φ hφ_sub)
    (continuous_extendCcFun hΩ_open _) φ.continuous
    (hasCompactSupport_extendCcFun Ω _) φ.hasCompactSupport
    (tsupport_extendCcFun_subset Ω _) hφ_sub

/-- Pointwise nonnegativity of the classical $k$-Hessian $F_k[w]$ for $w \in C^2(\Omega)$
representing a function $u \in \Phi^k(\Omega)$. -/
private lemma kHessianOp_nonneg_of_mem_phiKSubharmonic {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {u : EuclideanSpace ℝ (Fin N) → EReal} {w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : u ∈ PhiKSubharmonic k Ω) (hw : ContDiffOn ℝ 2 w Ω)
    (heq : ∀ x ∈ Ω, u x = (w x : EReal)) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    0 ≤ kHessianOp k w x := by
  obtain ⟨V, hV_open, hx_V, hV_comp, hV_sub⟩ :=
    exists_precompact_open_between hΩ_open isCompact_singleton (Set.singleton_subset_iff.mpr hx)
  have hf_int : Integrable (V.indicator fun y ↦ (u y).toReal) volume :=
    integrable_indicator_toReal_of_phiKSubharmonic hk1 hkN hΩ_open hΩ_conn hV_open hV_comp hV_sub hu
  have heq_V : EqOn (V.indicator fun y ↦ (u y).toReal) w V := fun y hy ↦ by
    rw [indicator_of_mem hy, heq y (hV_sub (subset_closure hy)), EReal.toReal_coe]
  have hunif := tendsto_kHessianOp_mollify_of_contDiffOn (k := k) hV_open isCompact_singleton hx_V
    hf_int.locallyIntegrable (hw.mono (subset_closure.trans hV_sub)) heq_V canonEps_pos
    canonEps_tendsto
  have htend : Tendsto (fun n ↦ kHessianOp k (mollify (canonEps n) (canonEps_pos n)
      (V.indicator fun y ↦ (u y).toReal)) x) atTop (𝓝 (kHessianOp k w x)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hunif δ hδ)
    exact ⟨N₀, fun n hn ↦ by rw [Real.dist_eq]; exact hN₀ n hn x (Set.mem_singleton x)⟩
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hV_open x (hx_V (Set.mem_singleton x))
  have hev_nn : ∀ᶠ n in atTop,
      0 ≤ kHessianOp k (mollify (canonEps n) (canonEps_pos n)
        (V.indicator fun y ↦ (u y).toReal)) x := by
    filter_upwards [canonEps_tendsto (Iio_mem_nhds hr_pos)] with n hn
    have hcl : Metric.closedBall x (canonEps n) ⊆ V :=
      (Metric.closedBall_subset_ball hn).trans hr_ball
    rw [kHessianOp_def]
    exact elemSymmMatrix_nonneg_of_adm le_rfl
      (isKAdmissibleMatrix_hessianMatrix_mollify hk1 hkN hΩ_open hΩ_conn hV_open hV_comp hV_sub hu
        (canonEps_pos n) hcl)
  exact ge_of_tendsto htend hev_nn

/-- Verification that `twMeasureOp` satisfies `IsTrudingerWangMeasureOp` on every open connected
set $\Omega \subseteq \mathbb{R}^N$. -/
private theorem isTrudingerWangMeasureOp_twMeasureOp {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) :
    IsTrudingerWangMeasureOp k Ω (twMeasureOp hk1 hkN hΩ_open hΩ_conn) := by
  have hfin : ∀ u ∈ PhiKSubharmonic k Ω,
      ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ Ω →
        twMeasureOp hk1 hkN hΩ_open hΩ_conn u K < ⊤ := fun u hu K hK hK_sub ↦ by
    let _ : LocallyCompactSpace Ω := hΩ_open.locallyCompactSpace
    set ν : Measure Ω := RealRMK.rieszMeasure (twPosLinearMap hk1 hkN hΩ_open hΩ_conn hu)
    have hdef : twMeasureOp hk1 hkN hΩ_open hΩ_conn u = Measure.map Subtype.val ν :=
      dite_eq_left hu
    rw [hdef, Measure.map_apply measurable_subtype_coe hK.measurableSet]
    have hK_pre : IsCompact (Subtype.val ⁻¹' K : Set Ω) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by rwa [Subtype.range_val])
    exact hK_pre.measure_lt_top
  rw [isTrudingerWangMeasureOp_iff]
  refine ⟨hfin, ?_, ?_⟩
  · intro u w hu hw heq
    set μ : Measure (EuclideanSpace ℝ (Fin N)) := twMeasureOp hk1 hkN hΩ_open hΩ_conn u
    set ν : Measure (EuclideanSpace ℝ (Fin N)) :=
      volume.withDensity fun x ↦ ENNReal.ofReal (kHessianOp k w x)
    have hν_fin : ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ Ω → ν K < ⊤ := by
      intro K hK hK_sub
      dsimp only [ν]
      rw [withDensity_apply _ hK.measurableSet]
      have hSk_cont : ContinuousOn (fun x ↦ kHessianOp k w x) K :=
        continuousOn_kHessianOp_of_contDiffOn hΩ_open hK_sub hw
      obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hSk_cont
      set M : ℝ := max M₀ 0
      have hle : ∫⁻ x in K, ENNReal.ofReal (kHessianOp k w x) ∂volume ≤
          ∫⁻ _x in K, ENNReal.ofReal M ∂volume := by
        refine setLIntegral_mono' hK.measurableSet fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
        exact (le_abs_self _).trans ((hM₀ x hx).trans (le_max_left M₀ 0))
      rw [setLIntegral_const] at hle
      exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top)
    have hint_eq : ∀ φ : C_c(EuclideanSpace ℝ (Fin N), ℝ), tsupport φ ⊆ Ω →
        ∫ x in Ω, φ x ∂μ = ∫ x in Ω, φ x ∂ν := fun φ hφ_sub ↦ by
      rw [setIntegral_twMeasureOp hk1 hkN hΩ_open hΩ_conn hu φ hφ_sub,
        twCcVal_eq_integral_of_contDiffOn hk1 hkN hΩ_open hΩ_conn hu hw heq
          φ.continuous φ.hasCompactSupport hφ_sub]
      have hSk_contΩ : ContinuousOn (fun x ↦ kHessianOp k w x) Ω :=
        continuousOn_kHessianOp_of_contDiffOn hΩ_open Subset.rfl hw
      have hf_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (kHessianOp k w x))
          (volume.restrict Ω) :=
        (ENNReal.continuous_ofReal.comp_continuousOn hSk_contΩ).aemeasurable hΩ_open.measurableSet
      have hf_top : ∀ᵐ x ∂(volume.restrict Ω), ENNReal.ofReal (kHessianOp k w x) < ⊤ :=
        Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
      dsimp only [ν]
      rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hf_meas hf_top φ
        hΩ_open.measurableSet]
      have hcongr : ∫ x in Ω, (ENNReal.ofReal (kHessianOp k w x)).toReal • φ x ∂volume =
          ∫ x in Ω, φ x * kHessianOp k w x ∂volume := by
        refine setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ ?_
        have hnn := kHessianOp_nonneg_of_mem_phiKSubharmonic hk1 hkN hΩ_open hΩ_conn hu hw heq hx
        rw [ENNReal.toReal_ofReal hnn, smul_eq_mul, mul_comm]
      rw [hcongr]
      symm
      exact setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hΩ_open.measurableSet.nullMeasurableSet
        hφ_sub (Eventually.of_forall fun x ⟨_, hnot⟩ ↦ by
          have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hnot
          rw [h0, zero_mul])
    exact eq_restrict_of_tendstoVaguelyOn hΩ_open (hfin u hu) hν_fin
      (tendstoVaguelyOn_const Ω μ)
      ((tendstoVaguelyOn_iff ..).mpr fun φ hφ ↦ by rw [hint_eq φ hφ]; exact tendsto_const_nhds)
  · intro uSeq u huSeq hu hupper hae
    rw [tendstoVaguelyOn_iff]
    intro φ hφ_sub
    have heq_m : ∀ m, ∫ x in Ω, φ x ∂(twMeasureOp hk1 hkN hΩ_open hΩ_conn (uSeq m)) =
        twCcVal hk1 hkN hΩ_open hΩ_conn (huSeq m) φ.continuous φ.hasCompactSupport hφ_sub :=
      fun m ↦ setIntegral_twMeasureOp hk1 hkN hΩ_open hΩ_conn (huSeq m) φ hφ_sub
    have heq_u : ∫ x in Ω, φ x ∂(twMeasureOp hk1 hkN hΩ_open hΩ_conn u) =
        twCcVal hk1 hkN hΩ_open hΩ_conn hu φ.continuous φ.hasCompactSupport hφ_sub :=
      setIntegral_twMeasureOp hk1 hkN hΩ_open hΩ_conn hu φ hφ_sub
    simp_rw [heq_m, heq_u]
    exact twCcVal_tendsto_of_ae_tendsto hk1 hkN hΩ_open hΩ_conn huSeq hu hupper hae
      φ.continuous φ.hasCompactSupport hφ_sub

end TrudingerWangMeasure

/-- **Trudinger–Wang $k$-Hessian Radon Measure Theorem (1997, 1999, 2002)**:
on every bounded uniformly $(k - 1)$-convex $C^2$ domain $\Omega \subseteq \mathbb{R}^N$
($1 \le k \le N$), there exists a Radon $k$-Hessian measure operator $\mu_{\mathrm{op}}$ satisfying
`IsTrudingerWangMeasureOp k Ω μOp`. -/
public theorem trudingerWang_kHessianMeasure_proof
    {N k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hk1 : 1 ≤ k) (hkN : k ≤ N) (hΩ : IsUniformlyKMinusOneConvexDomain k Ω) :
    ∃ μOp : (EuclideanSpace ℝ (Fin N) → EReal) → Measure (EuclideanSpace ℝ (Fin N)),
      IsTrudingerWangMeasureOp k Ω μOp :=
  ⟨twMeasureOp hk1 hkN hΩ.isOpen hΩ.isConnected,
    isTrudingerWangMeasureOp_twMeasureOp hk1 hkN hΩ.isOpen hΩ.isConnected⟩

end TauCeti.PDE
