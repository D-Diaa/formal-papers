/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import PaperLib.Analysis.ODE.DirichletBVP
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Exhausting Half-Line `C²` Compactness with Varying Nonlinearities

Compactness and uniform `C¹` convergence on expanding half-lines `[t₀, Lₙ]` (`Lₙ → +∞`) for
sequences of `C²` solutions `uₙ'' = Fₙ(t, uₙ)` with varying nonlinearities `Fₙ → F` uniformly on
compact rectangles `[t₀, K] × closedBall 0 M₀`:

1. **Uniform local `C¹` and `C²` bounds**: `ODE.exists_local_bounds_of_exhausting_varying`
   combines finite-dimensional compactness of `[t₀, K] × closedBall 0 M₀`, uniform convergence
   `Fₙ → F`, and Landau–Hadamard `C¹` interpolation
   (`ODE.norm_derivWithin_le_of_contDiffOn_two_Icc`) to establish tail-uniform bounds on `‖uₙ''‖`
   over `(t₀, K)` and on the relative derivative `‖derivWithin (u n) (Icc t₀ (L n))‖` over
   `[t₀, K]` for every `K ≥ t₀ + 2`.
2. **Exhausting half-line `C²([t₀, ∞); E)` compactness**:
   `ODE.exists_contDiffOn_halfLine_of_exhausting_varying` clamps `(uₙ, uₙ')` to `[t₀, Lₙ - 1]` and
   applies Arzelà–Ascoli (`ArzelaAscoli.isCompact_closure_range_of_equicontinuous`) to extract a
   strictly increasing subsequence `φ` converging uniformly together with its relative derivatives
   on every `[t₀, K]` (`K ≥ t₀`) to a global `C²` solution `v` on `[t₀, ∞)` solving `v'' = F(t, v)`
   both ordinarily on `(t₀, ∞)` and in the relative `derivWithin`/`iteratedDerivWithin` sense on
   `[t₀, ∞)` including the left endpoint `t₀`.
3. **Active witness and sharpness counterexample**:
   `ODE.exhausting_varying_oscillatory_witness` verifies the rescaled cosine sequence
   `uₙ(t) = cos (t / (1 + (n + 2)⁻¹))` converging in `C¹([0, K])` to `cos t`, and
   `ODE.not_exists_subseq_exhausting_varying_nonuniform` proves that `uₙ(t) = cos (n t)` solving
   `uₙ'' = -n² uₙ` admits neither a uniformly `C¹`-convergent nor a uniformly `C⁰`-convergent
   subsequence on `[0, 2]` when uniform convergence `Fₙ → F` fails.

## Main declarations

* `ODE.exists_local_bounds_of_exhausting_varying`: uniform local `C¹` and `C²` bounds on `[t₀, K]`.
* `ODE.exists_contDiffOn_halfLine_of_exhausting_varying`: exhausting half-line `C²([t₀, ∞); E)`
  compactness with varying nonlinearities.
* `ODE.exhausting_varying_oscillatory_witness`: active varying-nonlinearity oscillatory witness on
  `[0, ∞)`.
* `ODE.not_exists_subseq_exhausting_varying_nonuniform`: sharpness counterexample without uniform
  convergence `Fₙ → F`.
-/

@[expose] public section

namespace ODE

open Filter Metric Set Topology

section Helpers

private lemma contDiffOn_two_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {a b t : ℝ} (hu : ContDiffOn ℝ 2 u (Icc a b)) (ht : t ∈ Ioo a b) :
    HasDerivAt u (deriv u t) t :=
  ((hu.differentiableOn (by decide)).differentiableAt (Icc_mem_nhds ht.1 ht.2)).hasDerivAt

private lemma contDiffOn_two_deriv_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {a b t : ℝ} (hu : ContDiffOn ℝ 2 u (Icc a b)) (ht : t ∈ Ioo a b) :
    HasDerivAt (deriv u) (deriv (deriv u) t) t :=
  ((((hu.mono Ioo_subset_Icc_self).deriv_of_isOpen (m := 1) isOpen_Ioo
    (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioo.mem_nhds ht)).hasDerivAt

private lemma derivWithin_Icc_eq_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {t₀ K L s : ℝ} (ht₀K : t₀ < K) (hKL : K ≤ L)
    (hu : ContDiffOn ℝ 2 u (Icc t₀ L)) (hs : s ∈ Icc t₀ K) :
    derivWithin u (Icc t₀ K) s = derivWithin u (Icc t₀ L) s :=
  derivWithin_subset (Icc_subset_Icc_right hKL) (uniqueDiffOn_Icc ht₀K s hs)
    (hu.differentiableOn (by decide) s (Icc_subset_Icc_right hKL hs))

private lemma derivWithin_Icc_eq_deriv_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {t₀ L s : ℝ} (hs : s ∈ Ioo t₀ L) :
    derivWithin u (Icc t₀ L) s = deriv u s :=
  derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)

private lemma exists_bound_uncurry_Icc_closedBall_Ici {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {F : ℝ → E → E} {t₀ K R : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Ici t₀ ×ˢ closedBall (0 : E) R)) :
    ∃ M ≥ 0, ∀ s ∈ Icc t₀ K, ∀ x ∈ closedBall (0 : E) R, ‖F s x‖ ≤ M := by
  have hKc : IsCompact (Icc t₀ K ×ˢ closedBall (0 : E) R) :=
    isCompact_Icc.prod (isCompact_closedBall 0 _)
  obtain ⟨M, hM⟩ := (hKc.image_of_continuousOn
    ((hF.mono (prod_mono Icc_subset_Ici_self Subset.rfl)).norm)).isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max M 0, le_max_right M 0, fun s hs x hx ↦ ?_⟩
  have hm := hM ⟨(s, x), ⟨hs, hx⟩, rfl⟩
  rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (norm_nonneg _)] at hm
  exact hm.trans (le_max_left M 0)

private lemma exists_delta_uncurry_Icc_closedBall_Ici {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {F : ℝ → E → E} {t₀ K R ε : ℝ} (hε : 0 < ε)
    (hF : ContinuousOn (Function.uncurry F) (Ici t₀ ×ˢ closedBall (0 : E) R)) :
    ∃ δ > 0, ∀ s ∈ Icc t₀ K, ∀ x ∈ closedBall (0 : E) R, ∀ y ∈ closedBall (0 : E) R,
      dist x y < δ → dist (F s x) (F s y) < ε := by
  have hKc : IsCompact (Icc t₀ K ×ˢ closedBall (0 : E) R) :=
    isCompact_Icc.prod (isCompact_closedBall 0 _)
  obtain ⟨δ, hδ, hδs⟩ := Metric.uniformContinuousOn_iff.mp
    (hKc.uniformContinuousOn_of_continuous
      (hF.mono (prod_mono Icc_subset_Ici_self Subset.rfl))) ε hε
  exact ⟨δ, hδ, fun s hs x hx y hy hxy ↦ hδs (s, x) ⟨hs, hx⟩ (s, y) ⟨hs, hy⟩
    (by rwa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg])⟩

end Helpers

/-! ### 1. Uniform Local `C¹` and `C²` Bounds on Expanding Half-Lines -/

section BoundsAndCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Uniform local `C¹` and `C²` bounds on expanding half-lines**: for `C²` solutions `u n` of
`u'' = Fn n (t, u)` on `[t₀, L n]` (`L n → +∞`) bounded uniformly by `‖u n t‖ ≤ M₀`, with `F`
continuous on `[t₀, ∞) × closedBall 0 M₀` and `Fn n → F` uniformly on `[t₀, K] × closedBall 0 M₀`,
every `K ≥ t₀ + 2` admits a tail index `N` and constant `M₂ ≥ 0` such that for all `n ≥ N`,
`K ≤ L n`, `‖deriv (deriv (u n)) s‖ ≤ M₂` on `(t₀, K)`, and
`‖derivWithin (u n) (Icc t₀ (L n)) s‖ ≤ 2 * M₀ + M₂ / 2` on `[t₀, K]` (and `‖deriv (u n) s‖` on
`(t₀, K)`). -/
theorem exists_local_bounds_of_exhausting_varying
    {t₀ M₀ : ℝ} {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    {F : ℝ → E → E} (hF : ContinuousOn (Function.uncurry F) (Ici t₀ ×ˢ closedBall (0 : E) M₀))
    {Fn : ℕ → ℝ → E → E}
    (hFn : ∀ K ≥ t₀,
      TendstoUniformlyOn (fun n ↦ Function.uncurry (Fn n)) (Function.uncurry F) atTop
        (Icc t₀ K ×ˢ closedBall (0 : E) M₀))
    {u : ℕ → ℝ → E}
    (hu_diff : ∀ n, ContDiffOn ℝ 2 (u n) (Icc t₀ (L n)))
    (hu_bound : ∀ n, ∀ t ∈ Icc t₀ (L n), ‖u n t‖ ≤ M₀)
    (hu_ode : ∀ n, ∀ t ∈ Ioo t₀ (L n), deriv (deriv (u n)) t = Fn n t (u n t))
    {K : ℝ} (hK : t₀ + 2 ≤ K) :
    ∃ N : ℕ, ∃ M₂ ≥ 0, ∀ n ≥ N,
      K ≤ L n ∧
      (∀ s ∈ Ioo t₀ K, ‖deriv (deriv (u n)) s‖ ≤ M₂) ∧
      (∀ s ∈ Icc t₀ K, ‖derivWithin (u n) (Icc t₀ (L n)) s‖ ≤ 2 * M₀ + M₂ / 2) ∧
      (∀ s ∈ Ioo t₀ K, ‖deriv (u n) s‖ ≤ 2 * M₀ + M₂ / 2) := by
  have ht₀K : t₀ < K := by linarith
  obtain ⟨B, hB_nn, hB⟩ := exists_bound_uncurry_Icc_closedBall_Ici (K := K) hF
  obtain ⟨N₁, hN₁⟩ := (hL.eventually_ge_atTop K).exists_forall_of_atTop
  obtain ⟨N₂, hN₂⟩ :=
    (Metric.tendstoUniformlyOn_iff.mp (hFn K ht₀K.le) 1 zero_lt_one).exists_forall_of_atTop
  refine ⟨max N₁ N₂, B + 1, by linarith, fun n hn ↦ ?_⟩
  have hKL : K ≤ L n := hN₁ n ((le_max_left N₁ N₂).trans hn)
  have hFn_err := hN₂ n ((le_max_right N₁ N₂).trans hn)
  have hsub : Icc t₀ K ⊆ Icc t₀ (L n) := Icc_subset_Icc_right hKL
  have hM₂ : ∀ s ∈ Ioo t₀ K, ‖deriv (deriv (u n)) s‖ ≤ B + 1 := fun s hs ↦ by
    have hsL : s ∈ Ioo t₀ (L n) := ⟨hs.1, hs.2.trans_le hKL⟩
    have hmem : (s, u n s) ∈ Icc t₀ K ×ˢ closedBall (0 : E) M₀ :=
      ⟨Ioo_subset_Icc_self hs,
       mem_closedBall_zero_iff.mpr (hu_bound n s (hsub (Ioo_subset_Icc_self hs)))⟩
    rw [hu_ode n s hsL]
    have hdiff_le : ‖Fn n s (u n s) - F s (u n s)‖ ≤ 1 := by
      have hd := hFn_err (s, u n s) hmem
      rw [dist_comm, dist_eq_norm] at hd
      exact hd.le
    calc ‖Fn n s (u n s)‖ = ‖F s (u n s) + (Fn n s (u n s) - F s (u n s))‖ := by
          congr 1; abel
      _ ≤ ‖F s (u n s)‖ + ‖Fn n s (u n s) - F s (u n s)‖ := norm_add_le _ _
      _ ≤ B + 1 := add_le_add (hB s hmem.1 (u n s) hmem.2) hdiff_le
  have hM₁ : ∀ s ∈ Icc t₀ K, ‖derivWithin (u n) (Icc t₀ (L n)) s‖ ≤ 2 * M₀ + (B + 1) / 2 :=
    fun s hs ↦ by
      rw [← derivWithin_Icc_eq_right ht₀K hKL (hu_diff n) hs]
      have hld := norm_derivWithin_le_of_contDiffOn_two_Icc ht₀K zero_lt_one (by linarith)
        ((hu_diff n).mono hsub) (fun t ht ↦ hu_bound n t (hsub ht)) hM₂ hs
      linarith
  refine ⟨hKL, hM₂, hM₁, fun s hs ↦ ?_⟩
  rw [← derivWithin_Icc_eq_deriv_Ioo (L := L n) ⟨hs.1, hs.2.trans_le hKL⟩]
  exact hM₁ s (Ioo_subset_Icc_self hs)

/-! ### 2. Exhausting Half-Line `C²([t₀, ∞); E)` Compactness with Varying Nonlinearities -/

private lemma exhausting_varying_subseq
    {t₀ M₀ : ℝ} {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    {F : ℝ → E → E} (hF : ContinuousOn (Function.uncurry F) (Ici t₀ ×ˢ closedBall (0 : E) M₀))
    {Fn : ℕ → ℝ → E → E}
    (hFn : ∀ K ≥ t₀,
      TendstoUniformlyOn (fun n ↦ Function.uncurry (Fn n)) (Function.uncurry F) atTop
        (Icc t₀ K ×ˢ closedBall (0 : E) M₀))
    {u : ℕ → ℝ → E}
    (hu_diff : ∀ n, ContDiffOn ℝ 2 (u n) (Icc t₀ (L n)))
    (hu_bound : ∀ n, ∀ t ∈ Icc t₀ (L n), ‖u n t‖ ≤ M₀)
    (hu_ode : ∀ n, ∀ t ∈ Ioo t₀ (L n), deriv (deriv (u n)) t = Fn n t (u n t)) :
    ∃ (φ : ℕ → ℕ) (g : C(ℝ, E × E)), StrictMono φ ∧
      (∀ k, t₀ + 2 ≤ L (φ k)) ∧
      ∀ K ≥ t₀,
        TendstoUniformlyOn (fun k ↦ u (φ k)) (fun t ↦ (g t).1) atTop (Icc t₀ K) ∧
        TendstoUniformlyOn (fun k ↦ derivWithin (u (φ k)) (Icc t₀ (L (φ k))))
          (fun t ↦ (g t).2) atTop (Icc t₀ K) := by
  obtain ⟨N₀, hN₀⟩ := (hL.eventually_ge_atTop (t₀ + 2)).exists_forall_of_atTop
  have hM₀_nn : 0 ≤ M₀ :=
    (norm_nonneg (u N₀ t₀)).trans (hu_bound N₀ t₀ ⟨le_rfl, by linarith [hN₀ N₀ le_rfl]⟩)
  let r : ℕ → ℝ := fun k ↦ L (k + N₀) - 1
  have hr : ∀ k, t₀ + 1 ≤ r k := fun k ↦ by
    dsimp [r]; linarith [hN₀ (k + N₀) (Nat.le_add_left N₀ k)]
  let clamp : ℕ → ℝ → ℝ := fun k t ↦ min (max t t₀) (r k)
  have hcmem : ∀ k t, clamp k t ∈ Icc t₀ (r k) := fun k t ↦
    ⟨le_min (le_max_right t t₀) (by linarith [hr k]), min_le_right _ _⟩
  have hclip : ∀ k, LipschitzWith 1 (clamp k) := fun k ↦
    (LipschitzWith.id.max_const t₀).min_const (r k)
  let w : ℕ → C(ℝ, E × E) := fun k ↦
    ⟨fun t ↦ (u (k + N₀) (clamp k t), derivWithin (u (k + N₀)) (Icc t₀ (L (k + N₀))) (clamp k t)),
      by
        have hsub : ∀ t, clamp k t ∈ Icc t₀ (L (k + N₀)) := fun t ↦
          ⟨(hcmem k t).1, (hcmem k t).2.trans (by dsimp [r]; linarith)⟩
        have hud : UniqueDiffOn ℝ (Icc t₀ (L (k + N₀))) :=
          uniqueDiffOn_Icc (by linarith [hN₀ (k + N₀) (Nat.le_add_left N₀ k)])
        exact ((hu_diff (k + N₀)).continuousOn.comp_continuous (hclip k).continuous hsub).prodMk
          (((hu_diff (k + N₀)).continuousOn_derivWithin hud (by norm_num)).comp_continuous
            (hclip k).continuous hsub)⟩
  have hequi : Equicontinuous fun k ↦ ⇑(w k) := fun t₀' ↦ by
    rw [Metric.equicontinuousAt_iff]; intro ε hε
    let K : ℝ := max t₀' t₀ + 2
    have hK : t₀ + 2 ≤ K := by dsimp [K]; linarith [le_max_right t₀' t₀]
    have ht₀K : t₀ < K := by linarith
    obtain ⟨NK, M₂, hM₂_nn, hbounds⟩ :=
      exists_local_bounds_of_exhausting_varying hL hF hFn hu_diff hu_bound hu_ode hK
    let M₁ : ℝ := 2 * M₀ + M₂ / 2
    have hM₁_nn : 0 ≤ M₁ := by dsimp [M₁]; linarith
    let C : ℝ := max M₁ M₂ + 1
    have hC_pos : 0 < C := by dsimp [C]; linarith [le_max_left M₁ M₂]
    have hfin : ∀ᶠ t in 𝓝 t₀', ∀ k ∈ Finset.range NK, dist (w k t) (w k t₀') < ε :=
      (Finset.finite_toSet (Finset.range NK)).eventually_all.mpr fun k _ ↦
        (w k).continuous.continuousAt.eventually (Metric.ball_mem_nhds _ hε)
    obtain ⟨δ₁, hδ₁, hfinδ⟩ := Metric.mem_nhds_iff.mp hfin
    refine ⟨min δ₁ (min 1 (ε / C)),
      lt_min hδ₁ (lt_min zero_lt_one (by positivity)), fun t ht k ↦ ?_⟩
    rcases lt_or_ge (k + N₀) NK with hk_lt | hk_ge
    · rw [dist_comm]
      exact hfinδ (lt_of_lt_of_le ht (min_le_left _ _)) k
        (Finset.mem_range.mpr (lt_of_le_of_lt (Nat.le_add_right k N₀) hk_lt))
    · obtain ⟨hKL, hM₂_oo, hM₁_Icc, -⟩ := hbounds (k + N₀) hk_ge
      have ht1 : |t - t₀'| < 1 := by
        simpa [Real.dist_eq] using
          lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_left _ _))
      have htε : |t - t₀'| < ε / C := by
        simpa [Real.dist_eq] using
          lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_right _ _))
      have hin : ∀ x : ℝ, |x - t₀'| < 1 → clamp k x ∈ Icc t₀ K := fun x hx ↦ by
        refine ⟨(hcmem k x).1, (min_le_left _ _).trans (max_le ?_ (by linarith))⟩
        have hlt : x < t₀' + 1 := by linarith [(abs_lt.mp hx).2]
        exact hlt.le.trans (by dsimp [K]; linarith [le_max_left t₀' t₀])
      have hsubL : Icc t₀ K ⊆ Icc t₀ (L (k + N₀)) := Icc_subset_Icc_right hKL
      have hu'_mv : ‖u (k + N₀) (clamp k t) - u (k + N₀) (clamp k t₀')‖ ≤ M₁ * |t - t₀'| := by
        have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := u (k + N₀)) (f' := derivWithin (u (k + N₀)) (Icc t₀ (L (k + N₀)))) (C := M₁)
          (fun s hs ↦ ((hu_diff (k + N₀)).differentiableOn (by decide) s
            (hsubL hs)).hasDerivWithinAt.mono hsubL)
          hM₁_Icc (convex_Icc t₀ K) (hin t₀' (by simp)) (hin t ht1)
        rw [Real.norm_eq_abs] at hmv
        exact hmv.trans (mul_le_mul_of_nonneg_left
          (by simpa [Real.dist_eq] using (hclip k).dist_le_mul t t₀') hM₁_nn)
      let u'' : ℝ → E := iteratedDerivWithin 2 (u (k + N₀)) (Icc t₀ (L (k + N₀)))
      have hudL : UniqueDiffOn ℝ (Icc t₀ (L (k + N₀))) :=
        uniqueDiffOn_Icc (by linarith [hN₀ (k + N₀) (Nat.le_add_left N₀ k)])
      have hu''_cont : ContinuousOn u'' (Icc t₀ K) :=
        ((hu_diff (k + N₀)).continuousOn_iteratedDerivWithin (m := 2) le_rfl hudL).mono hsubL
      have hu''_oo : ∀ y ∈ Ioo t₀ K, ‖u'' y‖ ≤ M₂ := fun y hy ↦ by
        have hyL : y ∈ Ioo t₀ (L (k + N₀)) := ⟨hy.1, hy.2.trans_le hKL⟩
        have heq : u'' y = deriv (deriv (u (k + N₀))) y := by
          dsimp [u'']
          rw [iteratedDerivWithin_eq_iteratedDeriv hudL
            ((hu_diff (k + N₀)).contDiffAt (Icc_mem_nhds hyL.1 hyL.2)) (Ioo_subset_Icc_self hyL),
            iteratedDeriv_succ, iteratedDeriv_one]
        rw [heq]; exact hM₂_oo y hy
      have hu''_Icc : ∀ y ∈ Icc t₀ K, ‖u'' y‖ ≤ M₂ := fun y hy ↦ by
        have hclosed : IsClosed (Icc t₀ K ∩ (fun z ↦ ‖u'' z‖) ⁻¹' Iic M₂) :=
          hu''_cont.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
        have hsub_closed : closure (Ioo t₀ K) ⊆ Icc t₀ K ∩ (fun z ↦ ‖u'' z‖) ⁻¹' Iic M₂ :=
          closure_minimal (fun z hz ↦ ⟨Ioo_subset_Icc_self hz, hu''_oo z hz⟩) hclosed
        rw [closure_Ioo ht₀K.ne] at hsub_closed
        exact (hsub_closed hy).2
      have hu'_diff : ∀ y ∈ Icc t₀ K,
          HasDerivWithinAt (derivWithin (u (k + N₀)) (Icc t₀ (L (k + N₀)))) (u'' y)
            (Icc t₀ K) y := fun y hy ↦ by
        have hd1 : DifferentiableOn ℝ (iteratedDerivWithin 1 (u (k + N₀)) (Icc t₀ (L (k + N₀))))
            (Icc t₀ (L (k + N₀))) :=
          (hu_diff (k + N₀)).differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) hudL
        have hd := (hd1 y (hsubL hy)).hasDerivWithinAt.mono hsubL
        rw [iteratedDerivWithin_one] at hd
        have hderiv2 : derivWithin (derivWithin (u (k + N₀)) (Icc t₀ (L (k + N₀))))
            (Icc t₀ (L (k + N₀))) y = u'' y := by
          dsimp [u'']; rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
        rwa [hderiv2] at hd
      have hu''_mv :
          ‖derivWithin (u (k + N₀)) (Icc t₀ (L (k + N₀))) (clamp k t) -
            derivWithin (u (k + N₀)) (Icc t₀ (L (k + N₀))) (clamp k t₀')‖ ≤ M₂ * |t - t₀'| := by
        have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          hu'_diff hu''_Icc (convex_Icc t₀ K) (hin t₀' (by simp)) (hin t ht1)
        rw [Real.norm_eq_abs] at hmv
        exact hmv.trans (mul_le_mul_of_nonneg_left
          (by simpa [Real.dist_eq] using (hclip k).dist_le_mul t t₀') hM₂_nn)
      have hp : dist (w k t) (w k t₀') ≤ max M₁ M₂ * |t - t₀'| := by
        rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
        exact max_le
          (hu'_mv.trans (mul_le_mul_of_nonneg_right (le_max_left M₁ M₂) (abs_nonneg _)))
          (hu''_mv.trans (mul_le_mul_of_nonneg_right (le_max_right M₁ M₂) (abs_nonneg _)))
      rw [dist_comm]
      calc dist (w k t) (w k t₀') ≤ C * |t - t₀'| := hp.trans
            (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (abs_nonneg _))
        _ < C * (ε / C) := mul_lt_mul_of_pos_left htε hC_pos
        _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  have hpt : ∀ t : ℝ, ∃ Q : Set (E × E), IsCompact Q ∧ ∀ k : ℕ, w k t ∈ Q := fun t ↦ by
    let K : ℝ := max t t₀ + 2
    have hK : t₀ + 2 ≤ K := by dsimp [K]; linarith [le_max_right t t₀]
    obtain ⟨NK, M₂, -, hbounds⟩ :=
      exists_local_bounds_of_exhausting_varying hL hF hFn hu_diff hu_bound hu_ode hK
    let Rfin : ℝ := ((Finset.range NK).sup fun j ↦ ‖w j t‖₊ : NNReal)
    let R : ℝ := max M₀ (2 * M₀ + M₂ / 2) + Rfin
    refine ⟨closedBall (0 : E × E) R, isCompact_closedBall 0 R, fun k ↦ ?_⟩
    rw [mem_closedBall_zero_iff]
    rcases lt_or_ge (k + N₀) NK with hk_lt | hk_ge
    · have hk_mem : k ∈ Finset.range NK :=
        Finset.mem_range.mpr (lt_of_le_of_lt (Nat.le_add_right k N₀) hk_lt)
      have hle : ‖w k t‖ ≤ Rfin := Finset.le_sup (f := fun j ↦ ‖w j t‖₊) hk_mem
      have hnn : 0 ≤ max M₀ (2 * M₀ + M₂ / 2) := le_max_of_le_left hM₀_nn
      exact hle.trans (by dsimp [R]; linarith)
    · obtain ⟨hKL, -, hM₁_Icc, -⟩ := hbounds (k + N₀) hk_ge
      have hcK : clamp k t ∈ Icc t₀ K :=
        ⟨(hcmem k t).1,
         (min_le_left _ _).trans (by dsimp [K]; linarith [le_max_left t t₀, le_max_right t t₀])⟩
      have hcL : clamp k t ∈ Icc t₀ (L (k + N₀)) := Icc_subset_Icc_right hKL hcK
      rw [Prod.norm_def]
      refine (max_le_max (hu_bound (k + N₀) (clamp k t) hcL)
        (hM₁_Icc (clamp k t) hcK)).trans ?_
      have hRfin_nn : 0 ≤ Rfin := NNReal.coe_nonneg _
      dsimp [R]; linarith
  obtain ⟨g, -, ψ, hψ_mono, hg_lim⟩ :=
    (ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi hpt).tendsto_subseq
      fun k ↦ subset_closure (mem_range_self k)
  let φ : ℕ → ℕ := fun k ↦ ψ k + N₀
  have hφ_mono : StrictMono φ := fun _ _ hab ↦ Nat.add_lt_add_right (hψ_mono hab) N₀
  refine ⟨φ, g, hφ_mono, fun k ↦ hN₀ (φ k) (Nat.le_add_left N₀ (ψ k)), fun K hK ↦ ?_⟩
  have hKu := (tendstoLocallyUniformly_iff_forall_isCompact.mp
    (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hg_lim)) (Icc t₀ K) isCompact_Icc
  have hev : ∀ᶠ k in atTop, K ≤ r (ψ k) := by
    filter_upwards [(hL.comp hφ_mono.tendsto_atTop).eventually_ge_atTop (K + 1)] with k hk
    change K + 1 ≤ L (ψ k + N₀) at hk; change K ≤ L (ψ k + N₀) - 1; linarith
  refine ⟨(uniformContinuous_fst.comp_tendstoUniformlyOn hKu).congr ?_,
    (uniformContinuous_snd.comp_tendstoUniformlyOn hKu).congr ?_⟩ <;>
  · filter_upwards [hev] with k hk t ht
    simp [w, φ, clamp, max_eq_left ht.1, min_eq_left (ht.2.trans hk)]

/-- **Exhausting half-line `C²([t₀, ∞); E)` compactness with varying nonlinearities**: for a
finite-dimensional real normed space `E`, `t₀ M₀ : ℝ`, `L n → +∞`, `F` continuous on
`[t₀, ∞) × closedBall 0 M₀`, `Fn n → F` uniformly on `[t₀, K] × closedBall 0 M₀` for every
`K ≥ t₀`, and `C²` solutions `u n` of `u'' = Fn n (t, u)` on `[t₀, L n]` with `‖u n t‖ ≤ M₀`,
there exist a strictly increasing subsequence `φ` and a global solution `v` with
`ContDiffOn ℝ 2 v (Ici t₀)` satisfying `‖v t‖ ≤ M₀` on `[t₀, ∞)`, `deriv (deriv v) t = F t (v t)`
for all `t > t₀`, relative second-derivative equations
`derivWithin (derivWithin v (Ici t₀)) (Ici t₀) t = F t (v t)` and
`iteratedDerivWithin 2 v (Ici t₀) t = F t (v t)` for all `t ≥ t₀`, and uniform convergence
`u (φ k) → v` and `derivWithin (u (φ k)) (Icc t₀ (L (φ k))) → derivWithin v (Ici t₀)` on every
compact interval `[t₀, K]` (`K ≥ t₀`). -/
theorem exists_contDiffOn_halfLine_of_exhausting_varying
    {t₀ M₀ : ℝ} {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    {F : ℝ → E → E} (hF : ContinuousOn (Function.uncurry F) (Ici t₀ ×ˢ closedBall (0 : E) M₀))
    {Fn : ℕ → ℝ → E → E}
    (hFn : ∀ K ≥ t₀,
      TendstoUniformlyOn (fun n ↦ Function.uncurry (Fn n)) (Function.uncurry F) atTop
        (Icc t₀ K ×ˢ closedBall (0 : E) M₀))
    {u : ℕ → ℝ → E}
    (hu_diff : ∀ n, ContDiffOn ℝ 2 (u n) (Icc t₀ (L n)))
    (hu_bound : ∀ n, ∀ t ∈ Icc t₀ (L n), ‖u n t‖ ≤ M₀)
    (hu_ode : ∀ n, ∀ t ∈ Ioo t₀ (L n), deriv (deriv (u n)) t = Fn n t (u n t)) :
    ∃ (φ : ℕ → ℕ) (v : ℝ → E), StrictMono φ ∧ ContDiffOn ℝ 2 v (Ici t₀) ∧
      (∀ t ≥ t₀, ‖v t‖ ≤ M₀) ∧
      (∀ t > t₀, deriv (deriv v) t = F t (v t)) ∧
      (∀ t ≥ t₀, derivWithin (derivWithin v (Ici t₀)) (Ici t₀) t = F t (v t)) ∧
      (∀ t ≥ t₀, iteratedDerivWithin 2 v (Ici t₀) t = F t (v t)) ∧
      (∀ K ≥ t₀,
        TendstoUniformlyOn (fun k ↦ u (φ k)) v atTop (Icc t₀ K) ∧
        TendstoUniformlyOn (fun k ↦ derivWithin (u (φ k)) (Icc t₀ (L (φ k))))
          (derivWithin v (Ici t₀)) atTop (Icc t₀ K)) := by
  obtain ⟨φ, g, hφ_mono, hLφ_ge, hunif⟩ :=
    exhausting_varying_subseq hL hF hFn hu_diff hu_bound hu_ode
  let v : ℝ → E := fun t ↦ (g t).1
  let v' : ℝ → E := fun t ↦ (g t).2
  have hLφ : Tendsto (fun k ↦ L (φ k)) atTop atTop := hL.comp hφ_mono.tendsto_atTop
  have hv_bound : ∀ t ≥ t₀, ‖v t‖ ≤ M₀ := fun t ht ↦ by
    refine le_of_tendsto ((continuous_norm.tendsto (v t)).comp
      ((hunif t ht).1.tendsto_at ⟨ht, le_rfl⟩)) ?_
    filter_upwards [hLφ.eventually_ge_atTop t] with k hk
    exact hu_bound (φ k) t ⟨ht, hk⟩
  have hv_d_Ioi : ∀ t > t₀, HasDerivAt v (v' t) t := fun t ht ↦ by
    let K : ℝ := t + 1
    have hp := hunif K (by linarith)
    refine hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo (hp.2.mono Ioo_subset_Icc_self) ?_
      (fun s hs ↦ hp.1.tendsto_at (Ioo_subset_Icc_self hs)) ⟨ht, by dsimp [K]; linarith⟩
    filter_upwards [hLφ.eventually_ge_atTop K] with k hk s hs
    have hsL : s ∈ Ioo t₀ (L (φ k)) := ⟨hs.1, hs.2.trans_le hk⟩
    have hloc : derivWithin (u (φ k)) (Icc t₀ (L (φ k))) s = deriv (u (φ k)) s :=
      derivWithin_Icc_eq_deriv_Ioo hsL
    rw [hloc]
    exact contDiffOn_two_hasDerivAt (hu_diff (φ k)) hsL
  have hv_d_t₀ : HasDerivWithinAt v (v' t₀) (Ici t₀) t₀ := by
    have hv_diff_Ioi : DifferentiableOn ℝ v (Ioi t₀) := fun s hs ↦
      (hv_d_Ioi s hs).differentiableAt.differentiableWithinAt
    have hv_cont : ContinuousWithinAt v (Ioi t₀) t₀ :=
      (continuous_fst.comp g.continuous).continuousAt.continuousWithinAt
    have hlim' : Tendsto (fun s ↦ deriv v s) (𝓝[>] t₀) (𝓝 (v' t₀)) := by
      have htv' : Tendsto v' (𝓝[>] t₀) (𝓝 (v' t₀)) :=
        tendsto_inf_left (continuous_snd.comp g.continuous).continuousAt
      refine htv'.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hv_d_Ioi s hs).deriv.symm
    exact hasDerivWithinAt_Ici_of_tendsto_deriv hv_diff_Ioi hv_cont self_mem_nhdsWithin hlim'
  have hv_d_Ici : ∀ t ∈ Ici t₀, HasDerivWithinAt v (v' t) (Ici t₀) t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hgt
    · exact hv_d_t₀
    · exact (hv_d_Ioi t hgt).hasDerivWithinAt
  have hv_rel_eq : ∀ t ∈ Ici t₀, derivWithin v (Ici t₀) t = v' t := fun t ht ↦
    (hv_d_Ici t ht).derivWithin (uniqueDiffOn_Ici t₀ t ht)
  have hv'_d_Ioi : ∀ t > t₀, HasDerivAt v' (F t (v t)) t := fun t ht ↦ by
    let K : ℝ := t + 1
    have hK : t₀ ≤ K := by dsimp [K]; linarith
    have hp := hunif K hK
    have hFu : TendstoUniformlyOn (fun k s ↦ Fn (φ k) s (u (φ k) s)) (fun s ↦ F s (v s))
        atTop (Ioo t₀ K) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      obtain ⟨δ, hδ, hδs⟩ :=
        exists_delta_uncurry_Icc_closedBall_Ici (t₀ := t₀) (K := K) (R := M₀) (ε := ε / 2)
          (by positivity) hF
      have hFnφ : ∀ᶠ k in atTop, ∀ p ∈ Icc t₀ K ×ˢ closedBall (0 : E) M₀,
          dist (F p.1 p.2) (Fn (φ k) p.1 p.2) < ε / 2 :=
        hφ_mono.tendsto_atTop.eventually
          (Metric.tendstoUniformlyOn_iff.mp (hFn K hK) (ε / 2) (by positivity))
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hp.1 δ hδ,
        hFnφ, hLφ.eventually_ge_atTop K] with k hk hFnk hLk s hs
      have hsc : s ∈ Icc t₀ K := Ioo_subset_Icc_self hs
      have hsL : s ∈ Icc t₀ (L (φ k)) := Icc_subset_Icc_right hLk hsc
      have hus : u (φ k) s ∈ closedBall (0 : E) M₀ :=
        mem_closedBall_zero_iff.mpr (hu_bound (φ k) s hsL)
      have hvs : v s ∈ closedBall (0 : E) M₀ := mem_closedBall_zero_iff.mpr (hv_bound s hsc.1)
      have h1 := hδs s hsc (v s) hvs (u (φ k) s) hus (hk s hsc)
      have h2 := hFnk (s, u (φ k) s) ⟨hsc, hus⟩
      exact (dist_triangle _ (F s (u (φ k) s)) _).trans_lt (by linarith)
    refine hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hFu ?_
      (fun s hs ↦ hp.2.tendsto_at (Ioo_subset_Icc_self hs)) ⟨ht, by dsimp [K]; linarith⟩
    filter_upwards [hLφ.eventually_ge_atTop K] with k hk s hs
    have hsL : s ∈ Ioo t₀ (L (φ k)) := ⟨hs.1, hs.2.trans_le hk⟩
    have hloc : derivWithin (u (φ k)) (Icc t₀ (L (φ k))) =ᶠ[𝓝 s] deriv (u (φ k)) :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hsL) fun _ hx ↦ derivWithin_Icc_eq_deriv_Ioo hx
    have hdu := (contDiffOn_two_deriv_hasDerivAt (hu_diff (φ k)) hsL).congr_of_eventuallyEq hloc
    simpa [hu_ode (φ k) s hsL] using hdu
  have hv_rel'_d_Ioi : ∀ t > t₀, HasDerivAt (derivWithin v (Ici t₀)) (F t (v t)) t :=
    fun t ht ↦ (hv'_d_Ioi t ht).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun _ hx ↦ hv_rel_eq _ hx.le)
  have hv_rel'_d_t₀ : HasDerivWithinAt (derivWithin v (Ici t₀)) (F t₀ (v t₀)) (Ici t₀) t₀ := by
    have hdiff : DifferentiableOn ℝ (derivWithin v (Ici t₀)) (Ioi t₀) := fun s hs ↦
      (hv_rel'_d_Ioi s hs).differentiableAt.differentiableWithinAt
    have hcont : ContinuousWithinAt (derivWithin v (Ici t₀)) (Ioi t₀) t₀ := by
      have hv'_cont : ContinuousWithinAt v' (Ici t₀) t₀ :=
        (continuous_snd.comp g.continuous).continuousAt.continuousWithinAt
      exact (hv'_cont.congr (fun s hs ↦ hv_rel_eq s hs) (hv_rel_eq t₀ le_rfl)).mono
        Ioi_subset_Ici_self
    have hFv_cont : ContinuousOn (fun s ↦ F s (v s)) (Ici t₀) :=
      hF.comp ((continuous_id.prodMk (continuous_fst.comp g.continuous)).continuousOn)
        fun s hs ↦ ⟨hs, mem_closedBall_zero_iff.mpr (hv_bound s hs)⟩
    have hlim' : Tendsto (fun s ↦ deriv (derivWithin v (Ici t₀)) s) (𝓝[>] t₀)
        (𝓝 (F t₀ (v t₀))) := by
      have htf : Tendsto (fun s ↦ F s (v s)) (𝓝[>] t₀) (𝓝 (F t₀ (v t₀))) :=
        (hFv_cont t₀ le_rfl).mono_left (nhdsWithin_mono t₀ Ioi_subset_Ici_self)
      refine htf.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hv_rel'_d_Ioi s hs).deriv.symm
    exact hasDerivWithinAt_Ici_of_tendsto_deriv hdiff hcont self_mem_nhdsWithin hlim'
  have hv_rel'_d_Ici : ∀ t ∈ Ici t₀, HasDerivWithinAt (derivWithin v (Ici t₀)) (F t (v t))
      (Ici t₀) t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hgt
    · exact hv_rel'_d_t₀
    · exact (hv_rel'_d_Ioi t hgt).hasDerivWithinAt
  have hv_rel''_eq : ∀ t ∈ Ici t₀,
      derivWithin (derivWithin v (Ici t₀)) (Ici t₀) t = F t (v t) := fun t ht ↦
    (hv_rel'_d_Ici t ht).derivWithin (uniqueDiffOn_Ici t₀ t ht)
  have hv_cd : ContDiffOn ℝ 2 v (Ici t₀) := by
    have hud := uniqueDiffOn_Ici t₀
    have hFv_cont : ContinuousOn (fun s ↦ F s (v s)) (Ici t₀) :=
      hF.comp ((continuous_id.prodMk (continuous_fst.comp g.continuous)).continuousOn)
        fun s hs ↦ ⟨hs, mem_closedBall_zero_iff.mpr (hv_bound s hs)⟩
    have hcd1 : ContDiffOn ℝ 1 (derivWithin v (Ici t₀)) (Ici t₀) :=
      (contDiffOn_one_iff_derivWithin hud).mpr
        ⟨fun t ht ↦ (hv_rel'_d_Ici t ht).differentiableWithinAt,
         hFv_cont.congr fun t ht ↦ hv_rel''_eq t ht⟩
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud]
    exact ⟨fun t ht ↦ (hv_d_Ici t ht).differentiableWithinAt, fun htop ↦ by simp at htop, hcd1⟩
  have hv_d2_Ioi : ∀ t > t₀, deriv (deriv v) t = F t (v t) := fun t ht ↦ by
    have hdv_eq : deriv v =ᶠ[𝓝 t] v' :=
      eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦ (hv_d_Ioi s hs).deriv
    rw [hdv_eq.deriv_eq, (hv'_d_Ioi t ht).deriv]
  have hv_it2 : ∀ t ≥ t₀, iteratedDerivWithin 2 v (Ici t₀) t = F t (v t) := fun t ht ↦ by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, hv_rel''_eq t ht]
  refine ⟨φ, v, hφ_mono, hv_cd, hv_bound, hv_d2_Ioi, hv_rel''_eq, hv_it2, fun K hK ↦ ?_⟩
  exact ⟨(hunif K hK).1, (hunif K hK).2.congr_right fun t ht ↦ (hv_rel_eq t ht.1).symm⟩

end BoundsAndCompactness

/-! ### 3. Active Oscillatory Witness and Non-Uniform Sharpness Counterexample -/

section Witnesses

private lemma cos_rescaled_contDiff_two (c : ℝ) :
    ContDiff ℝ 2 (fun t : ℝ ↦ Real.cos (c * t)) :=
  Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

private lemma cos_rescaled_deriv (c t : ℝ) :
    deriv (fun s : ℝ ↦ Real.cos (c * s)) t = -c * Real.sin (c * t) := by
  have hd : HasDerivAt (fun s : ℝ ↦ Real.cos (c * s)) (-c * Real.sin (c * t)) t := by
    convert (Real.hasDerivAt_cos (c * t)).comp t (by simpa using (hasDerivAt_id t).const_mul c)
      using 1
    · funext s; rfl
    · ring
  exact hd.deriv

private lemma cos_rescaled_deriv2 (c t : ℝ) :
    deriv (deriv (fun s : ℝ ↦ Real.cos (c * s))) t = -(c ^ 2) * Real.cos (c * t) := by
  have hd1 : deriv (fun s : ℝ ↦ Real.cos (c * s)) = fun s ↦ -c * Real.sin (c * s) :=
    funext fun s ↦ cos_rescaled_deriv c s
  have hd2 : HasDerivAt (fun s : ℝ ↦ -c * Real.sin (c * s)) (-(c ^ 2) * Real.cos (c * t)) t := by
    convert ((Real.hasDerivAt_sin (c * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul c)).const_mul (-c) using 1
    · funext s; rfl
    · ring
  rw [hd1]; exact hd2.deriv

/-- **Active oscillatory varying-nonlinearity witness**: on `ℝ` with `t₀ = 0`, the solutions
`uₙ(t) = cos (t / (1 + (n + 2)⁻¹))` of `uₙ'' = -(1 + (n + 2)⁻¹)⁻² uₙ` on `[0, n + 2]` satisfy
all compactness hypotheses with `M₀ = 1` and `F(t, x) = -x`, and the full sequence `(uₙ, uₙ')`
converges uniformly on every `[0, K]` (`K ≥ 0`) to `v(t) = cos t`. -/
theorem exhausting_varying_oscillatory_witness :
    let L : ℕ → ℝ := fun n ↦ (n : ℝ) + 2
    let Fn : ℕ → ℝ → ℝ → ℝ := fun n _ x ↦ -(((1 + ((n : ℝ) + 2)⁻¹) ^ 2)⁻¹) * x
    let F : ℝ → ℝ → ℝ := fun _ x ↦ -x
    let u : ℕ → ℝ → ℝ := fun n t ↦ Real.cos (t / (1 + ((n : ℝ) + 2)⁻¹))
    let v : ℝ → ℝ := Real.cos
    Tendsto L atTop atTop ∧
      ContinuousOn (Function.uncurry F) (Ici 0 ×ˢ closedBall (0 : ℝ) 1) ∧
      (∀ K ≥ (0 : ℝ),
        TendstoUniformlyOn (fun n ↦ Function.uncurry (Fn n)) (Function.uncurry F) atTop
          (Icc 0 K ×ˢ closedBall (0 : ℝ) 1)) ∧
      (∀ n, ContDiffOn ℝ 2 (u n) (Icc 0 (L n))) ∧
      (∀ n, ∀ t ∈ Icc 0 (L n), ‖u n t‖ ≤ 1) ∧
      (∀ n, ∀ t ∈ Ioo 0 (L n), deriv (deriv (u n)) t = Fn n t (u n t)) ∧
      (ContDiffOn ℝ 2 v (Ici 0) ∧ (∀ t ≥ 0, ‖v t‖ ≤ 1) ∧ v 0 = 1 ∧
        derivWithin v (Ici 0) 0 = 0 ∧
        (∀ t > 0, deriv (deriv v) t = F t (v t)) ∧
        (∀ t ≥ 0, derivWithin (derivWithin v (Ici 0)) (Ici 0) t = F t (v t))) ∧
      (∀ K ≥ (0 : ℝ),
        TendstoUniformlyOn u v atTop (Icc 0 K) ∧
        TendstoUniformlyOn (fun n ↦ derivWithin (u n) (Icc 0 (L n)))
          (derivWithin v (Ici 0)) atTop (Icc 0 K)) := by
  intro L Fn F u v
  let ω : ℕ → ℝ := fun n ↦ (1 + ((n : ℝ) + 2)⁻¹)⁻¹
  have hω_pos : ∀ n : ℕ, 0 < ω n := fun n ↦ by dsimp [ω]; positivity
  have hω_le : ∀ n : ℕ, ω n ≤ 1 := fun n ↦ by
    dsimp [ω]
    exact inv_le_one_of_one_le₀
      (by linarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2)])
  have hω_lim : Tendsto ω atTop (𝓝 1) := by
    have hadd : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ) + 2)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa [ω] using hadd.inv₀ (by norm_num)
  have hu_eq : ∀ n t, u n t = Real.cos (ω n * t) := fun n t ↦ by
    dsimp [u, ω]; rw [div_eq_inv_mul]
  have hL : Tendsto L atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hF_cont : ContinuousOn (Function.uncurry F) (Ici 0 ×ˢ closedBall (0 : ℝ) 1) :=
    continuous_snd.neg.continuousOn
  have hFn_unif : ∀ K ≥ (0 : ℝ),
      TendstoUniformlyOn (fun n ↦ Function.uncurry (Fn n)) (Function.uncurry F) atTop
        (Icc 0 K ×ˢ closedBall (0 : ℝ) 1) := fun K _ ↦ by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have hω2_lim : Tendsto (fun n : ℕ ↦ |1 - ω n ^ 2|) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hω_lim.pow 2)).abs
    filter_upwards [(Metric.tendsto_nhds.mp hω2_lim) ε hε] with n hn p hp
    have hx : |p.2| ≤ 1 := by simpa [Real.norm_eq_abs] using mem_closedBall_zero_iff.mp hp.2
    have hdist : dist (Function.uncurry F p) (Function.uncurry (Fn n) p) =
        |1 - ω n ^ 2| * |p.2| := by
      rw [Real.dist_eq]
      dsimp [Function.uncurry, F, Fn, ω]
      rw [show -p.2 - -((1 + ((n : ℝ) + 2)⁻¹) ^ 2)⁻¹ * p.2 =
          ((1 + ((n : ℝ) + 2)⁻¹) ^ 2)⁻¹ * p.2 - p.2 by ring]
      rw [show ((1 + ((n : ℝ) + 2)⁻¹) ^ 2)⁻¹ * p.2 - p.2 =
          -(1 - ((1 + ((n : ℝ) + 2)⁻¹)⁻¹) ^ 2) * p.2 by rw [inv_pow]; ring]
      rw [abs_mul, abs_neg]
    rw [hdist]
    have habs : |1 - ω n ^ 2| < ε := by
      simpa [Real.dist_eq, abs_abs] using hn
    calc |1 - ω n ^ 2| * |p.2| ≤ |1 - ω n ^ 2| * 1 :=
          mul_le_mul_of_nonneg_left hx (abs_nonneg _)
      _ < ε := by linarith
  have hu_cd : ∀ n, ContDiffOn ℝ 2 (u n) (Icc 0 (L n)) := fun n ↦ by
    have h1 : u n = fun s ↦ Real.cos (ω n * s) := funext (hu_eq n)
    rw [h1]; exact (cos_rescaled_contDiff_two (ω n)).contDiffOn
  have hu_bd : ∀ n, ∀ t ∈ Icc 0 (L n), ‖u n t‖ ≤ 1 := fun n t _ ↦ by
    simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _
  have hu_ode : ∀ n, ∀ t ∈ Ioo 0 (L n), deriv (deriv (u n)) t = Fn n t (u n t) := fun n t _ ↦ by
    have h1 : u n = fun s ↦ Real.cos (ω n * s) := funext (hu_eq n)
    rw [h1, cos_rescaled_deriv2 (ω n)]
    dsimp [Fn, ω]; rw [inv_pow]
  have hv_cd : ContDiffOn ℝ 2 v (Ici 0) :=
    (by simpa [v] using (cos_rescaled_contDiff_two 1).contDiffOn)
  have hv_bd : ∀ t ≥ 0, ‖v t‖ ≤ 1 := fun t _ ↦ by
    simpa [v, Real.norm_eq_abs] using Real.abs_cos_le_one t
  have hv_d0 : derivWithin v (Ici 0) 0 = 0 := by
    rw [Real.differentiableAt_cos.derivWithin (uniqueDiffWithinAt_Ici 0), Real.deriv_cos,
      Real.sin_zero, neg_zero]
  have hv_ode : ∀ t > 0, deriv (deriv v) t = F t (v t) := fun t _ ↦ by
    have h1 : v = fun s ↦ Real.cos (1 * s) := funext fun s ↦ by simp [v]
    rw [h1, cos_rescaled_deriv2 1]
    simp [F]
  have hv_ode_rel : ∀ t ≥ 0, derivWithin (derivWithin v (Ici 0)) (Ici 0) t = F t (v t) :=
    fun t ht ↦ by
      have hd1 : EqOn (derivWithin v (Ici 0)) (fun s ↦ -Real.sin s) (Ici 0) := fun s hs ↦ by
        rw [Real.differentiableAt_cos.derivWithin (uniqueDiffOn_Ici 0 s hs), Real.deriv_cos]
      rw [derivWithin_congr hd1 (hd1 ht),
        show (fun s : ℝ ↦ -Real.sin s) = -Real.sin from rfl,
        (Real.differentiableAt_sin.neg).derivWithin (uniqueDiffOn_Ici 0 t ht),
        deriv.neg, Real.deriv_sin]
  have hconv : ∀ K ≥ (0 : ℝ),
      TendstoUniformlyOn u v atTop (Icc 0 K) ∧
      TendstoUniformlyOn (fun n ↦ derivWithin (u n) (Icc 0 (L n)))
        (derivWithin v (Ici 0)) atTop (Icc 0 K) := fun K hK ↦ by
    have hω_sub_lim : Tendsto (fun n : ℕ ↦ |ω n - 1|) atTop (𝓝 0) := by
      simpa using (hω_lim.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs
    refine ⟨?_, ?_⟩
    · rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      filter_upwards [(Metric.tendsto_nhds.mp hω_sub_lim) (ε / (K + 1)) (by positivity)]
        with n hn t ht
      have habs : |ω n - 1| < ε / (K + 1) := by simpa [Real.dist_eq, abs_abs] using hn
      rw [Real.dist_eq, hu_eq n t]
      calc |Real.cos t - Real.cos (ω n * t)| ≤ |t - ω n * t| := Real.abs_cos_sub_cos_le _ _
        _ = |ω n - 1| * |t| := by
            rw [abs_sub_comm, show ω n * t - t = (ω n - 1) * t by ring, abs_mul]
        _ ≤ |ω n - 1| * K := mul_le_mul_of_nonneg_left
            (by rw [abs_of_nonneg ht.1]; exact ht.2) (abs_nonneg _)
        _ < (ε / (K + 1)) * (K + 1) := by
            have h1 : |ω n - 1| * K ≤ |ω n - 1| * (K + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
            exact h1.trans_lt (mul_lt_mul_of_pos_right habs (by linarith))
        _ = ε := div_mul_cancel₀ ε (by linarith)
    · rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      filter_upwards [(Metric.tendsto_nhds.mp hω_sub_lim) (ε / (K + 2)) (by positivity),
        hL.eventually_ge_atTop K] with n hn hLn t ht
      have habs : |ω n - 1| < ε / (K + 2) := by simpa [Real.dist_eq, abs_abs] using hn
      have htL : t ∈ Icc 0 (L n) := ⟨ht.1, ht.2.trans hLn⟩
      have hu_diff_pt : DifferentiableAt ℝ (u n) t := by
        have h1 : u n = fun s ↦ Real.cos (ω n * s) := funext (hu_eq n)
        rw [h1]
        exact Real.differentiableAt_cos.comp t (differentiableAt_const _ |>.mul differentiableAt_id)
      have hudLn : UniqueDiffWithinAt ℝ (Icc 0 (L n)) t :=
        uniqueDiffOn_Icc (by dsimp [L]; positivity) t htL
      rw [Real.dist_eq, Real.differentiableAt_cos.derivWithin (uniqueDiffOn_Ici 0 t ht.1),
        hu_diff_pt.derivWithin hudLn, Real.deriv_cos,
        show u n = fun s ↦ Real.cos (ω n * s) from funext (hu_eq n), cos_rescaled_deriv (ω n) t]
      have htri : |-Real.sin t - -ω n * Real.sin (ω n * t)| ≤
          |ω n| * |Real.sin (ω n * t) - Real.sin t| + |ω n - 1| * |Real.sin t| := by
        have hid : -Real.sin t - -ω n * Real.sin (ω n * t) =
            ω n * (Real.sin (ω n * t) - Real.sin t) + (ω n - 1) * Real.sin t := by ring
        rw [hid]
        exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      have hsin1 : |Real.sin (ω n * t) - Real.sin t| ≤ |ω n - 1| * K := by
        calc |Real.sin (ω n * t) - Real.sin t| ≤ |ω n * t - t| := Real.abs_sin_sub_sin_le _ _
          _ = |ω n - 1| * |t| := by rw [show ω n * t - t = (ω n - 1) * t by ring, abs_mul]
          _ ≤ |ω n - 1| * K := mul_le_mul_of_nonneg_left
              (by rw [abs_of_nonneg ht.1]; exact ht.2) (abs_nonneg _)
      have hω_abs : |ω n| ≤ 1 := abs_le.mpr ⟨by linarith [hω_pos n], hω_le n⟩
      calc |-Real.sin t - -ω n * Real.sin (ω n * t)|
          ≤ |ω n| * (|ω n - 1| * K) + |ω n - 1| * |Real.sin t| :=
            htri.trans (add_le_add (mul_le_mul_of_nonneg_left hsin1 (abs_nonneg _)) le_rfl)
        _ ≤ 1 * (|ω n - 1| * K) + |ω n - 1| * 1 :=
            add_le_add (mul_le_mul_of_nonneg_right hω_abs (mul_nonneg (abs_nonneg _) hK))
              (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one t) (abs_nonneg _))
        _ = |ω n - 1| * (K + 1) := by ring
        _ < (ε / (K + 2)) * (K + 2) := by
            have h1 : |ω n - 1| * (K + 1) ≤ |ω n - 1| * (K + 2) :=
              mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
            exact h1.trans_lt (mul_lt_mul_of_pos_right habs (by linarith))
        _ = ε := div_mul_cancel₀ ε (by linarith)
  exact ⟨hL, hF_cont, hFn_unif, hu_cd, hu_bd, hu_ode,
    ⟨hv_cd, hv_bd, Real.cos_zero, hv_d0, hv_ode, hv_ode_rel⟩, hconv⟩

/-- **Sharpness counterexample without uniform convergence `Fₙ → F`**: on `ℝ` with `t₀ = 0`,
`L n = n + 2`, `M₀ = 1`, `Fₙ(t, x) = -n² x`, the functions `uₙ(t) = cos (n t)` belong to
`C²([0, L n]; ℝ)`, satisfy `‖uₙ(t)‖ ≤ 1` and `uₙ''(t) = Fₙ(t, uₙ(t))` on `(0, L n)`, and attain
`uₙ'(π / (2 n)) = -n` on `[0, 2]` (`n ≥ 1`), so `(uₙ)` admits neither a uniformly
`C¹`-convergent subsequence nor a uniformly `C⁰`-convergent subsequence on `[0, 2]`. -/
theorem not_exists_subseq_exhausting_varying_nonuniform :
    let L : ℕ → ℝ := fun n ↦ (n : ℝ) + 2
    let Fn : ℕ → ℝ → ℝ → ℝ := fun n _ x ↦ -((n : ℝ) ^ 2) * x
    let u : ℕ → ℝ → ℝ := fun n t ↦ Real.cos ((n : ℝ) * t)
    Tendsto L atTop atTop ∧
      (∀ n, ContDiffOn ℝ 2 (u n) (Icc 0 (L n))) ∧
      (∀ n, ∀ t ∈ Icc 0 (L n), ‖u n t‖ ≤ 1) ∧
      (∀ n, ∀ t ∈ Ioo 0 (L n), deriv (deriv (u n)) t = Fn n t (u n t)) ∧
      (∀ n : ℕ, 1 ≤ n → Real.pi / (2 * (n : ℝ)) ∈ Icc 0 2 ∧
        derivWithin (u n) (Icc 0 (L n)) (Real.pi / (2 * (n : ℝ))) = -(n : ℝ)) ∧
      (¬ ∃ (φ : ℕ → ℕ) (v' : ℝ → ℝ), StrictMono φ ∧
        TendstoUniformlyOn (fun k ↦ derivWithin (u (φ k)) (Icc 0 (L (φ k)))) v' atTop
          (Icc 0 2)) ∧
      (¬ ∃ (φ : ℕ → ℕ) (v : ℝ → ℝ), StrictMono φ ∧
        TendstoUniformlyOn (fun k ↦ u (φ k)) v atTop (Icc 0 2)) := by
  intro L Fn u
  have hL : Tendsto L atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hu_cd : ∀ n, ContDiffOn ℝ 2 (u n) (Icc 0 (L n)) := fun n ↦
    (cos_rescaled_contDiff_two (n : ℝ)).contDiffOn
  have hu_bd : ∀ n, ∀ t ∈ Icc 0 (L n), ‖u n t‖ ≤ 1 := fun n t _ ↦ by
    simpa [u, Real.norm_eq_abs] using Real.abs_cos_le_one _
  have hu_ode : ∀ n, ∀ t ∈ Ioo 0 (L n), deriv (deriv (u n)) t = Fn n t (u n t) := fun n t _ ↦ by
    simpa [u, Fn] using cos_rescaled_deriv2 (n : ℝ) t
  have hderiv_eq : ∀ n, ∀ t ∈ Icc 0 (L n),
      derivWithin (u n) (Icc 0 (L n)) t = -(n : ℝ) * Real.sin ((n : ℝ) * t) := fun n t ht ↦ by
    have hd : DifferentiableAt ℝ (u n) t :=
      Real.differentiableAt_cos.comp t (differentiableAt_const _ |>.mul differentiableAt_id)
    rw [hd.derivWithin (uniqueDiffOn_Icc (by dsimp [L]; positivity) t ht),
      cos_rescaled_deriv (n : ℝ) t]
  have hpeak : ∀ n : ℕ, 1 ≤ n → Real.pi / (2 * (n : ℝ)) ∈ Icc 0 2 ∧
      derivWithin (u n) (Icc 0 (L n)) (Real.pi / (2 * (n : ℝ))) = -(n : ℝ) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
    have hn_ge : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hmem : Real.pi / (2 * (n : ℝ)) ∈ Icc 0 2 := by
      refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
      nlinarith [Real.pi_le_four]
    have hmemL : Real.pi / (2 * (n : ℝ)) ∈ Icc 0 (L n) :=
      ⟨hmem.1, hmem.2.trans (by dsimp [L]; linarith)⟩
    refine ⟨hmem, ?_⟩
    rw [hderiv_eq n _ hmemL, show (n : ℝ) * (Real.pi / (2 * (n : ℝ))) = Real.pi / 2 by
      field_simp [hn_pos.ne'], Real.sin_pi_div_two, mul_one]
  refine ⟨hL, hu_cd, hu_bd, hu_ode, hpeak, ?_, ?_⟩
  · rintro ⟨φ, v', hφ, hunif⟩
    have hv'_cont : ContinuousOn v' (Icc 0 2) :=
      hunif.continuousOn (Frequently.of_forall fun k ↦
        (hu_cd (φ k)).continuousOn_derivWithin (uniqueDiffOn_Icc (by dsimp [L]; positivity))
          (by norm_num) |>.mono (Icc_subset_Icc_right (by dsimp [L]; linarith)))
    obtain ⟨M, hM⟩ :=
      (isCompact_Icc.image_of_continuousOn hv'_cont.norm).isBounded.subset_closedBall (0 : ℝ)
    have hv'_bd : ∀ t ∈ Icc (0 : ℝ) 2, |v' t| ≤ M := fun t ht ↦ by
      have hm := hM ⟨t, ht, rfl⟩
      rwa [mem_closedBall_zero_iff, Real.norm_of_nonneg (norm_nonneg _)] at hm
    obtain ⟨K₀, hK₀⟩ :=
      (Metric.tendstoUniformlyOn_iff.mp hunif 1 zero_lt_one).exists_forall_of_atTop
    obtain ⟨k, hk⟩ := exists_nat_gt (max ((max K₀ 1 : ℕ) : ℝ) (M + 1))
    have hk₀ : K₀ ≤ k := by
      exact_mod_cast ((Nat.cast_le.mpr (le_max_left K₀ 1)).trans (le_max_left _ _)).trans hk.le
    have hk1 : 1 ≤ k := by
      exact_mod_cast ((Nat.cast_le.mpr (le_max_right K₀ 1)).trans (le_max_left _ _)).trans hk.le
    have hkM : M + 1 < (k : ℝ) := (le_max_right _ _).trans_lt hk
    have hφ_ge : k ≤ φ k := hφ.id_le k
    have hφ1 : 1 ≤ φ k := hk1.trans hφ_ge
    obtain ⟨ht_mem, hpeak_k⟩ := hpeak (φ k) hφ1
    have hdist := hK₀ k hk₀ (Real.pi / (2 * (φ k : ℝ))) ht_mem
    rw [Real.dist_eq, hpeak_k] at hdist
    have hφ_cast : (k : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr hφ_ge
    have hge : M + 1 < (φ k : ℝ) := hkM.trans_le hφ_cast
    linarith [(abs_lt.mp hdist).2, (abs_le.mp (hv'_bd _ ht_mem)).1]
  · rintro ⟨φ, v, hφ, hunif⟩
    have hv_cont : ContinuousOn v (Icc 0 2) :=
      hunif.continuousOn (Frequently.of_forall fun k ↦
        (hu_cd (φ k)).continuousOn.mono (Icc_subset_Icc_right (by dsimp [L]; linarith)))
    have hv0 : v 0 = 1 := by
      have htend := hunif.tendsto_at ⟨le_rfl, by norm_num⟩
      have hconst : (fun k ↦ u (φ k) 0) = fun _ ↦ (1 : ℝ) := funext fun k ↦ by simp [u]
      rw [hconst] at htend
      exact tendsto_nhds_unique htend tendsto_const_nhds
    obtain ⟨δ, hδ, hδs⟩ := Metric.continuousWithinAt_iff.mp (hv_cont 0 ⟨le_rfl, by norm_num⟩)
      (1 / 2) (by norm_num)
    obtain ⟨K₀, hK₀⟩ :=
      (Metric.tendstoUniformlyOn_iff.mp hunif (1 / 2) (by norm_num)).exists_forall_of_atTop
    let r : ℝ := min δ 2
    have hr : 0 < r := lt_min hδ (by norm_num)
    obtain ⟨k, hk⟩ := exists_nat_gt (max (K₀ : ℝ) (Real.pi / r))
    have hk₀ : K₀ ≤ k := by exact_mod_cast (le_max_left _ _).trans hk.le
    have hkr : Real.pi / r < k := (le_max_right _ _).trans_lt hk
    have hk_pos : (0 : ℝ) < k := (div_pos Real.pi_pos hr).trans hkr
    have hφ_ge : (k : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hφ.id_le k)
    have hφ_pos : (0 : ℝ) < φ k := hk_pos.trans_le hφ_ge
    let t₁ : ℝ := Real.pi / (φ k : ℝ)
    have ht₁_lt_r : t₁ < r := by
      rw [div_lt_iff₀ hφ_pos]
      calc Real.pi = r * (Real.pi / r) := (mul_div_cancel₀ Real.pi hr.ne').symm
        _ < r * k := mul_lt_mul_of_pos_left hkr hr
        _ ≤ r * φ k := mul_le_mul_of_nonneg_left hφ_ge hr.le
    have ht₁_mem : t₁ ∈ Icc 0 2 := ⟨by positivity, ht₁_lt_r.le.trans (min_le_right _ _)⟩
    have hv_t₁ : 1 / 2 < v t₁ := by
      have hd := hδs ht₁_mem (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht₁_mem.1]
        exact ht₁_lt_r.trans_le (min_le_left _ _))
      rw [Real.dist_eq, hv0] at hd
      linarith [(abs_lt.mp hd).1]
    have hu_t₁ : u (φ k) t₁ = -1 := by
      dsimp [u, t₁]
      rw [mul_div_cancel₀ Real.pi hφ_pos.ne', Real.cos_pi]
    have hdist := hK₀ k hk₀ t₁ ht₁_mem
    rw [Real.dist_eq, hu_t₁] at hdist
    linarith [(abs_lt.mp hdist).2]

end Witnesses

end ODE
