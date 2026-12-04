/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import PaperLib.Analysis.Calculus.Flatness

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Hadamard
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.IteratedFDeriv.Flat

/-!
# Coordinate-Free Borel Jet Realization, Flatness Extension, and Dyadic Partitions

This module establishes the finite-dimensional smooth calculus foundations for Malgrange division
and singularity theory under standard Lean axioms, without requiring `CompleteSpace` on target
spaces:

1. **`ContDiffOn.norm_iteratedFDeriv_le_of_zeroJet`**: if a `C^{k+1}` map on a ball around `0`
   has `‖D^{k+1} f‖ ≤ M` and vanishing Taylor jet of order `≤ k` at `0`, then
   `‖D^d f(y)‖ ≤ M * ‖y‖ ^ (k + 1 - d)` for every `d ≤ k`.
2. **`ContDiffOn.contDiffAt_nat_of_compl_zero_flat`**: if a map vanishing at `0` is `C^N` on the
   punctured ball `ball 0 r \ {0}` and every derivative of order `d ≤ N` satisfies a quadratic
   bound `‖D^d F(x)‖ ≤ C * ‖x‖ ^ 2` there, then `F` is `C^N` at `0` with vanishing derivatives
   of order `≤ N`.
3. **`ContDiffAt.exists_contDiff_hasCompactSupport_iteratedFDeriv_eq`**: coordinate-free
   finite-dimensional Borel theorem realizing any `C^∞` jet at `x₀` by a globally `C^∞`,
   compactly supported map without choosing coordinates or assuming target completeness.
4. **`MalgrangeDivision.exists_dyadic_bump_partition`**: smooth compactly supported dyadic shell
   partition of unity on `0 < ‖x‖ ≤ ρ 0 / 2` for any sequence `ρ (n + 1) ≤ ρ n / 4` of positive
   radii, with uniform derivative bounds `‖D^d (χ n)(x)‖ ≤ C_d * ‖x‖⁻¹ ^ d`.

## Main declarations

* `ContDiffOn.norm_iteratedFDeriv_le_of_zeroJet`
* `ContDiffOn.contDiffAt_nat_of_compl_zero_flat`
* `ContDiffAt.exists_contDiff_hasCompactSupport_iteratedFDeriv_eq`
* `MalgrangeDivision.exists_dyadic_bump_partition`
* `MalgrangeDivision.exists_contDiff_hasCompactSupport_iteratedDeriv_exp_zero`
* `MalgrangeDivision.exists_dyadic_bump_partition_real`
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ContDiff Nat

/-! ### 1. Zero-Jet Taylor Bounds and Finite-Order Punctured Extension -/

namespace ContDiffOn

/-- If `f` is `C^{k+1}` on `Metric.ball 0 δ` (`0 < δ`) with `‖iteratedFDeriv ℝ (k + 1) f y‖ ≤ M`
and vanishing derivatives of order `i ≤ k` at `0`, then `‖iteratedFDeriv ℝ d f y‖ ≤ M * ‖y‖ ^
(k + 1 - d)` for all `d ≤ k` and `y ∈ Metric.ball 0 δ`. -/
theorem norm_iteratedFDeriv_le_of_zeroJet {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {k : ℕ} {δ M : ℝ} (hδ : 0 < δ)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) f (Metric.ball (0 : E) δ))
    (hM : ∀ y ∈ Metric.ball (0 : E) δ, ‖iteratedFDeriv ℝ (k + 1) f y‖ ≤ M)
    (hjet : ∀ i ≤ k, iteratedFDeriv ℝ i f 0 = 0) :
    ∀ d ≤ k, ∀ y ∈ Metric.ball (0 : E) δ,
      ‖iteratedFDeriv ℝ d f y‖ ≤ M * ‖y‖ ^ (k + 1 - d) := by
  intro d hd y hy
  have hf_at : ∀ z ∈ Metric.ball (0 : E) δ, ContDiffAt ℝ (k + 1 : ℕ) f z := fun z hz ↦
    hf.contDiffAt (Metric.isOpen_ball.mem_nhds hz)
  have hzero : ∀ i, 1 ≤ i → i ≤ k → iteratedFDeriv ℝ i f 0 = 0 := fun i _ hi ↦ hjet i hi
  have hsub := TauCeti.norm_iteratedFDeriv_sub_le_of_iteratedFDeriv_eq_zero hf_at
    (convex_ball (0 : E) δ) (Metric.mem_ball_self hδ) hM hzero (k - d) (Nat.sub_le k d) y hy
  have hkd : k - (k - d) = d := Nat.sub_sub_self hd
  have hpow : k - d + 1 = k + 1 - d := by omega
  rw [hkd, hpow, hjet d hd, sub_zero, sub_zero] at hsub
  exact hsub

/-- If `F : E → H` satisfies `F 0 = 0`, `ContDiffOn ℝ (N : ℕ) F (Metric.ball 0 r \ {0})`, and
quadratic bounds `‖iteratedFDeriv ℝ d F x‖ ≤ C * ‖x‖ ^ 2` on `Metric.ball 0 r \ {0}` for all
`d ≤ N`, then `ContDiffAt ℝ (N : ℕ) F 0` and `iteratedFDeriv ℝ d F 0 = 0` for all `d ≤ N`. -/
theorem contDiffAt_nat_of_compl_zero_flat {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {N : ℕ} {r : ℝ} {F : E → H} (hr : 0 < r) (h0 : F 0 = 0)
    (hdiff : ContDiffOn ℝ (N : ℕ) F (Metric.ball (0 : E) r \ {0}))
    (hflat : ∀ d ≤ N, ∃ C : ℝ,
      ∀ x ∈ Metric.ball (0 : E) r \ {0}, ‖iteratedFDeriv ℝ d F x‖ ≤ C * ‖x‖ ^ 2) :
    ContDiffAt ℝ (N : ℕ) F 0 ∧ ∀ d ≤ N, iteratedFDeriv ℝ d F 0 = 0 := by
  classical
  let p : E → FormalMultilinearSeries ℝ E H := fun x m ↦
    if x = 0 then 0 else iteratedFDeriv ℝ m F x
  have hopen : IsOpen (Metric.ball (0 : E) r \ {0}) :=
    Metric.isOpen_ball.sdiff isClosed_singleton
  have hp : HasFTaylorSeriesUpToOn (N : ℕ) F p (Metric.ball (0 : E) r) := by
    refine ⟨fun x _ ↦ ?_, fun m hm x hx ↦ ?_, fun m hm ↦ ?_⟩
    · by_cases hx0 : x = 0
      · subst hx0; simp [p, h0]
      · simp [p, hx0]
    · have hmN : m < N := by exact_mod_cast hm
      by_cases hx0 : x = 0
      · subst hx0
        refine HasFDerivAt.hasFDerivWithinAt ?_
        simp only [p, ↓reduceIte]
        rw [hasFDerivAt_iff_tendsto]
        obtain ⟨C, hC⟩ := hflat m hmN.le
        have hbound : ∀ᶠ y in 𝓝 (0 : E),
            ‖‖y - 0‖⁻¹ * ‖(if y = 0 then (0 : E [×m]→L[ℝ] H) else iteratedFDeriv ℝ m F y) -
              0 - (0 : E →L[ℝ] E [×m]→L[ℝ] H) (y - 0)‖‖ ≤ max C 0 * ‖y‖ := by
          filter_upwards [Metric.ball_mem_nhds (0 : E) hr] with y hy
          by_cases hy0 : y = 0
          · subst hy0; simp
          · have hymem : y ∈ Metric.ball (0 : E) r \ {0} := ⟨hy, hy0⟩
            have hnorm_y : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
            have hle : ‖iteratedFDeriv ℝ m F y‖ ≤ max C 0 * ‖y‖ ^ 2 :=
              (hC y hymem).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg _))
            simp only [sub_zero, zero_apply, hy0, ↓reduceIte, norm_mul, norm_inv, norm_norm]
            calc ‖y‖⁻¹ * ‖iteratedFDeriv ℝ m F y‖
                ≤ ‖y‖⁻¹ * (max C 0 * ‖y‖ ^ 2) := by gcongr
              _ = max C 0 * ‖y‖ := by field_simp [hnorm_y]
        have htend : Tendsto (fun y : E ↦ max C 0 * ‖y‖) (𝓝 (0 : E)) (𝓝 0) := by
          simpa using (continuous_const.tendsto (0 : E)).mul (continuous_norm.tendsto 0)
        have hcurry0 : ((0 : E [×(m + 1)]→L[ℝ] H).curryLeft : E →L[ℝ] E [×m]→L[ℝ] H) = 0 := by
          ext; simp
        rw [hcurry0]
        simpa only [p, ↓reduceIte, zero_apply, sub_zero] using
          squeeze_zero_norm' hbound htend
      · have hf_at : ContDiffAt ℝ (N : ℕ) F x := hdiff.contDiffAt (hopen.mem_nhds ⟨hx, hx0⟩)
        have hder : HasFDerivAt (iteratedFDeriv ℝ m F)
            ((iteratedFDeriv ℝ (m + 1) F x).curryLeft) x := by
          have hd := (hf_at.differentiableAt_iteratedFDeriv (m := m)
            (by exact_mod_cast hmN)).hasFDerivAt
          rw [fderiv_iteratedFDeriv] at hd
          exact hd
        have hev : (fun y ↦ p y m) =ᶠ[𝓝 x] iteratedFDeriv ℝ m F := by
          filter_upwards [isOpen_ne.mem_nhds hx0] with y hy
          simp [p, hy]
        have hev_val : (p x (m + 1)).curryLeft = (iteratedFDeriv ℝ (m + 1) F x).curryLeft := by
          simp [p, hx0]
        rw [hev_val]
        exact (hder.congr_of_eventuallyEq hev).hasFDerivWithinAt
    · have hmN : m ≤ N := by exact_mod_cast hm
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0
        refine ContinuousAt.continuousWithinAt ?_
        obtain ⟨C, hC⟩ := hflat m hmN
        have hbound : ∀ᶠ y in 𝓝 (0 : E), ‖p y m - p 0 m‖ ≤ max C 0 * ‖y‖ ^ 2 := by
          filter_upwards [Metric.ball_mem_nhds (0 : E) hr] with y hy
          by_cases hy0 : y = 0
          · subst hy0; simp [p]
          · simp only [p, hy0, ↓reduceIte, sub_zero]
            exact (hC y ⟨hy, hy0⟩).trans
              (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg _))
        have htend : Tendsto (fun y : E ↦ max C 0 * ‖y‖ ^ 2) (𝓝 (0 : E)) (𝓝 0) := by
          simpa using (continuous_const.tendsto (0 : E)).mul
            ((continuous_norm.tendsto 0).pow 2)
        exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
          (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound htend)
      · have hf_at : ContDiffAt ℝ (N : ℕ) F x := hdiff.contDiffAt (hopen.mem_nhds ⟨hx, hx0⟩)
        have hcont : ContinuousAt (iteratedFDeriv ℝ m F) x :=
          hf_at.continuousAt_iteratedFDeriv (by exact_mod_cast hmN)
        have hev : (fun y ↦ p y m) =ᶠ[𝓝 x] iteratedFDeriv ℝ m F := by
          filter_upwards [isOpen_ne.mem_nhds hx0] with y hy
          simp [p, hy]
        exact (hcont.congr_of_eventuallyEq hev).continuousWithinAt
  have hcd : ContDiffOn ℝ (N : ℕ) F (Metric.ball (0 : E) r) := hp.contDiffOn
  refine ⟨hcd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)), fun d hd ↦ ?_⟩
  have heq := hp.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := d) (by exact_mod_cast hd)
    Metric.isOpen_ball.uniqueDiffOn (Metric.mem_ball_self hr)
  rw [iteratedFDerivWithin_of_isOpen d Metric.isOpen_ball (Metric.mem_ball_self hr)] at heq
  simpa [p] using heq.symm

end ContDiffOn

/-! ### 2. Coordinate-Free Finite-Dimensional Borel Jet Realization -/

namespace ContDiffAt

section BorelJet

private lemma iteratedFDeriv_multilinear_diag_eq_zero_of_lt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k j : ℕ} (hkj : k < j) (M : E [×k]→L[ℝ] F) (z : E) :
    iteratedFDeriv ℝ j (fun y ↦ M (fun _ ↦ y)) z = 0 := by
  let diag : E →L[ℝ] (Fin k → E) := ContinuousLinearMap.pi fun _ ↦ .id ℝ E
  have hcomp : (fun y : E ↦ M (fun _ : Fin k ↦ y)) = M ∘ diag := rfl
  rw [hcomp, diag.iteratedFDeriv_comp_right (M.contDiff (n := (⊤ : ℕ∞ω))) z le_top]
  have hnorm : ‖iteratedFDeriv ℝ j M (diag z)‖ ≤ 0 := by
    refine (M.norm_iteratedFDeriv_le j (diag z)).trans ?_
    have hdesc : Nat.descFactorial k j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hkj
    rw [Fintype.card_fin, hdesc]
    simp
  have h0 : iteratedFDeriv ℝ j M (diag z) = 0 := norm_le_zero_iff.mp hnorm
  ext v
  simp [h0]

private lemma iteratedFDeriv_taylorMonomial_eq_zero_of_lt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} (M : E [×k]→L[ℝ] F) {j : ℕ} (hjk : j < k) :
    iteratedFDeriv ℝ j (fun y : E ↦ (k ! : ℝ)⁻¹ • M (fun _ ↦ y)) 0 = 0 := by
  let P : E → F := fun y ↦ (k ! : ℝ)⁻¹ • M (fun _ ↦ y)
  have hP_cd : ContDiff ℝ ∞ P :=
    (M.contDiff.comp (contDiff_pi.mpr fun _ ↦ contDiff_id)).const_smul _
  have hO : P =o[𝓝 (0 : E)] fun y ↦ ‖y - 0‖ ^ j := by
    have hbig : P =O[𝓝 (0 : E)] fun y ↦ ‖y‖ ^ k := by
      refine Asymptotics.IsBigO.of_bound ((k ! : ℝ)⁻¹ * ‖M‖) ?_
      filter_upwards with y
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg y) k), norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
      calc ‖M (fun _ ↦ y)‖
          ≤ ‖M‖ * ∏ _i : Fin k, ‖y‖ := M.le_opNorm _
        _ = ‖M‖ * ‖y‖ ^ k := by simp
    have ho : (fun y : E ↦ ‖y‖ ^ k) =o[𝓝 (0 : E)] fun y ↦ ‖y‖ ^ j :=
      (Asymptotics.isLittleO_pow_pow hjk).comp_tendsto
        (by simpa using continuous_norm.tendsto (0 : E))
    simpa only [sub_zero] using hbig.trans_isLittleO ho
  exact (hP_cd.contDiffAt.of_le (by simp)).iteratedFDeriv_eq_zero_of_isLittleO_pow hO j le_rfl

private lemma iteratedFDeriv_taylorMonomial_eq_zero_of_ne {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {j k : ℕ} (hjk : j ≠ k) :
    iteratedFDeriv ℝ j (fun y : E ↦ (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k f 0 (fun _ ↦ y)) 0 = 0 := by
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact iteratedFDeriv_taylorMonomial_eq_zero_of_lt (iteratedFDeriv ℝ k f 0) hlt
  · have hdiag_cd : ContDiffAt ℝ (j : ℕ)
        (fun y : E ↦ iteratedFDeriv ℝ k f 0 (fun _ ↦ y)) 0 :=
      ((iteratedFDeriv ℝ k f 0).contDiff.comp (contDiff_pi.mpr fun _ ↦ contDiff_id)).contDiffAt
    rw [iteratedFDeriv_const_smul_apply' hdiag_cd,
      iteratedFDeriv_multilinear_diag_eq_zero_of_lt hgt, smul_zero]

private lemma iteratedFDeriv_taylorMonomial_eq_self {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiffAt ℝ ∞ f 0) (j : ℕ) :
    iteratedFDeriv ℝ j (fun y : E ↦ (j ! : ℝ)⁻¹ • iteratedFDeriv ℝ j f 0 (fun _ ↦ y)) 0 =
      iteratedFDeriv ℝ j f 0 := by
  let P : ℕ → E → F := fun m y ↦ (m ! : ℝ)⁻¹ • iteratedFDeriv ℝ m f 0 (fun _ ↦ y)
  have hP_cd : ∀ m : ℕ, ContDiff ℝ ∞ (P m) := fun m ↦
    ((iteratedFDeriv ℝ m f 0).contDiff.comp (contDiff_pi.mpr fun _ ↦ contDiff_id)).const_smul _
  let ι : F →L[ℝ] UniformSpace.Completion F :=
    (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (E := F)).toContinuousLinearMap
  have hf_cd : ContDiffAt ℝ (j + 1 : ℕ) f 0 := hf.of_le (by simp)
  obtain ⟨u, hu, hcu⟩ := hf_cd.contDiffOn le_rfl (by simp)
  have hcont : ContinuousAt (iteratedFDeriv ℝ (j + 1) f) 0 :=
    hf_cd.continuousAt_iteratedFDeriv (by simp)
  have hbd_nhds : ∀ᶠ z in 𝓝 (0 : E),
      ‖iteratedFDeriv ℝ (j + 1) f z‖ ≤ ‖iteratedFDeriv ℝ (j + 1) f 0‖ + 1 := by
    filter_upwards [hcont.tendsto.eventually
      (Metric.ball_mem_nhds (iteratedFDeriv ℝ (j + 1) f 0) zero_lt_one)] with z hz
    rw [dist_eq_norm] at hz
    linarith [norm_sub_norm_le (iteratedFDeriv ℝ (j + 1) f z) (iteratedFDeriv ℝ (j + 1) f 0)]
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp (Filter.inter_mem hu hbd_nhds)
  let M : ℝ := ‖iteratedFDeriv ℝ (j + 1) f 0‖ + 1
  let rem : E → UniformSpace.Completion F :=
    fun y ↦ ι (f y) - ∑ i ∈ Finset.range (j + 1), ι (P i y)
  have hrem_o : rem =o[𝓝 (0 : E)] fun y ↦ ‖y - 0‖ ^ j := by
    have hbound : ∀ᶠ y in 𝓝 (0 : E), ‖rem y‖ ≤ (j ! : ℝ)⁻¹ * M * ‖y‖ ^ (j + 1) := by
      filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with y hy
      have hcomp_at : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ContDiffAt ℝ (j + 1 : ℕ) (ι ∘ f) (0 + t • y) := fun t ht ↦ by
        have hmem : 0 + t • y ∈ Metric.ball (0 : E) δ := by
          rw [zero_add, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
          rw [Metric.mem_ball, dist_zero_right] at hy
          exact (mul_le_of_le_one_left (norm_nonneg y) ht.2).trans_lt hy
        exact ((hcu _ (hball hmem).1).contDiffAt
          (mem_of_superset (Metric.isOpen_ball.mem_nhds hmem)
            (fun z hz ↦ (hball hz).1))).continuousLinearMap_comp ι
      have htay := map_add_eq_sum_add_integral_iteratedFDeriv hcomp_at
      change ι (f (0 + y)) = _ at htay
      rw [zero_add] at htay
      have hsum_eq : ∑ i ∈ Finset.range (j + 1),
          (i ! : ℝ)⁻¹ • iteratedFDeriv ℝ i (ι ∘ f) 0 (fun _ ↦ y) =
          ∑ i ∈ Finset.range (j + 1), ι (P i y) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ι.iteratedFDeriv_comp_left hf (by simp)]
        simp [P, map_smul]
      rw [hsum_eq] at htay
      have hsub_eq : rem y = (j ! : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
          (1 - t) ^ j • iteratedFDeriv ℝ (j + 1) (ι ∘ f) (0 + t • y) (fun _ ↦ y) := by
        dsimp [rem]
        rw [htay, add_sub_cancel_left]
      rw [hsub_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      have hint : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
          ‖(1 - t) ^ j • iteratedFDeriv ℝ (j + 1) (ι ∘ f) (0 + t • y) (fun _ ↦ y)‖ ≤
            M * ‖y‖ ^ (j + 1) := by
        intro t ht
        rw [Set.uIoc_of_le zero_le_one] at ht
        have hmem : 0 + t • y ∈ Metric.ball (0 : E) δ := by
          rw [zero_add, Metric.mem_ball, dist_zero_right, norm_smul,
            Real.norm_of_nonneg ht.1.le]
          rw [Metric.mem_ball, dist_zero_right] at hy
          exact (mul_le_of_le_one_left (norm_nonneg y) ht.2).trans_lt hy
        have h1t : ‖(1 - t) ^ j‖ ≤ 1 := by
          rw [Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) j)]
          exact pow_le_one₀ (sub_nonneg.mpr ht.2) (by linarith [ht.1])
        have hf_t : ContDiffAt ℝ (j + 1 : ℕ) f (0 + t • y) :=
          (hcu _ (hball hmem).1).contDiffAt
            (mem_of_superset (Metric.isOpen_ball.mem_nhds hmem) (fun z hz ↦ (hball hz).1))
        have hcomp_deriv :
            iteratedFDeriv ℝ (j + 1) (ι ∘ f) (0 + t • y) =
              ι.compContinuousMultilinearMap (iteratedFDeriv ℝ (j + 1) f (0 + t • y)) :=
          ι.iteratedFDeriv_comp_left hf_t le_rfl
        have hnorm_ι : ‖iteratedFDeriv ℝ (j + 1) (ι ∘ f) (0 + t • y) (fun _ ↦ y)‖ ≤
            M * ‖y‖ ^ (j + 1) := by
          rw [hcomp_deriv, ContinuousLinearMap.compContinuousMultilinearMap_coe,
            Function.comp_apply]
          have hiso :
              ‖ι (iteratedFDeriv ℝ (j + 1) f (0 + t • y) (fun _ ↦ y))‖ =
                ‖iteratedFDeriv ℝ (j + 1) f (0 + t • y) (fun _ ↦ y)‖ :=
            UniformSpace.Completion.norm_coe _
          rw [hiso]
          calc ‖iteratedFDeriv ℝ (j + 1) f (0 + t • y) (fun _ ↦ y)‖
              ≤ ‖iteratedFDeriv ℝ (j + 1) f (0 + t • y)‖ * ∏ _i : Fin (j + 1), ‖y‖ :=
                (iteratedFDeriv ℝ (j + 1) f (0 + t • y)).le_opNorm _
            _ ≤ M * ‖y‖ ^ (j + 1) := by
                simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                exact mul_le_mul_of_nonneg_right (hball hmem).2 (pow_nonneg (norm_nonneg _) _)
        calc ‖(1 - t) ^ j • iteratedFDeriv ℝ (j + 1) (ι ∘ f) (0 + t • y) (fun _ ↦ y)‖
            = ‖(1 - t) ^ j‖ * ‖iteratedFDeriv ℝ (j + 1) (ι ∘ f) (0 + t • y) (fun _ ↦ y)‖ :=
              norm_smul _ _
          _ ≤ 1 * (M * ‖y‖ ^ (j + 1)) :=
              mul_le_mul h1t hnorm_ι (norm_nonneg _) zero_le_one
          _ = M * ‖y‖ ^ (j + 1) := one_mul _
      have hInt_le := intervalIntegral.norm_integral_le_of_norm_le_const hint
      simp only [sub_zero, abs_one, mul_one] at hInt_le
      calc (j ! : ℝ)⁻¹ *
            ‖∫ t in (0 : ℝ)..1,
              (1 - t) ^ j • iteratedFDeriv ℝ (j + 1) (ι ∘ f) (0 + t • y) (fun _ ↦ y)‖
          ≤ (j ! : ℝ)⁻¹ * (M * ‖y‖ ^ (j + 1)) :=
            mul_le_mul_of_nonneg_left hInt_le (inv_nonneg.mpr (Nat.cast_nonneg _))
        _ = (j ! : ℝ)⁻¹ * M * ‖y‖ ^ (j + 1) := by ring
    have hpow_o : (fun y : E ↦ (j ! : ℝ)⁻¹ * M * ‖y‖ ^ (j + 1)) =o[𝓝 (0 : E)]
        fun y ↦ ‖y - 0‖ ^ j := by
      have h1 : (fun y : E ↦ ‖y‖ ^ (j + 1)) =o[𝓝 (0 : E)] fun y ↦ ‖y‖ ^ j :=
        (Asymptotics.isLittleO_pow_pow (Nat.lt_succ_self j)).comp_tendsto
          (by simpa using continuous_norm.tendsto (0 : E))
      simpa only [sub_zero, mul_assoc] using h1.const_mul_left ((j ! : ℝ)⁻¹ * M)
    exact (Asymptotics.IsBigO.of_bound 1 (by
      filter_upwards [hbound] with y hy
      simpa [Real.norm_of_nonneg (by positivity : 0 ≤ (j ! : ℝ)⁻¹ * M * ‖y‖ ^ (j + 1))]
        using hy)).trans_isLittleO hpow_o
  have hrem_cd : ContDiffAt ℝ (j : ℕ) rem 0 := by
    have hιf : ContDiffAt ℝ (j : ℕ) (ι ∘ f) 0 := (hf.of_le (by simp)).continuousLinearMap_comp ι
    have hsum : ContDiffAt ℝ (j : ℕ) (fun y ↦ ∑ i ∈ Finset.range (j + 1), ι (P i y)) 0 :=
      ContDiffAt.sum fun i _ ↦ ((hP_cd i).contDiffAt.of_le (by simp)).continuousLinearMap_comp ι
    exact hιf.sub hsum
  have hrem_zero : iteratedFDeriv ℝ j rem 0 = 0 :=
    hrem_cd.iteratedFDeriv_eq_zero_of_isLittleO_pow hrem_o j le_rfl
  have hsub_zero : iteratedFDeriv ℝ j (ι ∘ f) 0 -
      ∑ i ∈ Finset.range (j + 1), iteratedFDeriv ℝ j (ι ∘ P i) 0 = 0 := by
    have hsum_cd : ∀ i ∈ Finset.range (j + 1), ContDiffAt ℝ (j : ℕ) (ι ∘ P i) 0 := fun i _ ↦
      ((hP_cd i).contDiffAt.of_le (by simp)).continuousLinearMap_comp ι
    have h1 : iteratedFDeriv ℝ j rem 0 = iteratedFDeriv ℝ j (ι ∘ f) 0 -
        iteratedFDeriv ℝ j (fun y ↦ ∑ i ∈ Finset.range (j + 1), ι (P i y)) 0 :=
      iteratedFDeriv_sub_apply ((hf.of_le (by simp)).continuousLinearMap_comp ι)
        (ContDiffAt.sum hsum_cd)
    have h2 : iteratedFDeriv ℝ j (fun y ↦ ∑ i ∈ Finset.range (j + 1), ι (P i y)) 0 =
        ∑ i ∈ Finset.range (j + 1), iteratedFDeriv ℝ j (ι ∘ P i) 0 := by
      simpa [Finset.sum_fn] using iteratedFDeriv_sum_apply hsum_cd
    rw [h1, h2] at hrem_zero
    exact hrem_zero
  have hlow : ∀ i ∈ Finset.range j, iteratedFDeriv ℝ j (ι ∘ P i) 0 = 0 := by
    intro i hi
    have hij : i < j := Finset.mem_range.mp hi
    rw [ι.iteratedFDeriv_comp_left ((hP_cd i).contDiffAt.of_le (by simp)) le_rfl]
    have hPi : iteratedFDeriv ℝ j (P i) 0 = 0 :=
      iteratedFDeriv_taylorMonomial_eq_zero_of_ne hij.ne'
    ext v
    simp [hPi]
  rw [Finset.sum_range_succ, Finset.sum_eq_zero hlow, zero_add, sub_eq_zero] at hsub_zero
  rw [ι.iteratedFDeriv_comp_left ((hP_cd j).contDiffAt.of_le (by simp)) le_rfl,
    ι.iteratedFDeriv_comp_left (hf.of_le (by simp)) le_rfl] at hsub_zero
  ext v
  have hv := congrArg (fun M ↦ M v) hsub_zero
  change ι (iteratedFDeriv ℝ j f 0 v) = ι (iteratedFDeriv ℝ j (P j) 0 v) at hv
  exact (UniformSpace.Completion.coe_injective F hv).symm

private lemma norm_iteratedFDeriv_rescaled_cutoff_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : E → F} {r B : ℝ} {m d : ℕ} (hr_pos : 0 < r) (hr_le_one : r ≤ 1)
    (hr_mul_B : r * B ≤ (2⁻¹ : ℝ) ^ m) (hQ_cd : ContDiff ℝ ∞ Q) (hB_nonneg : 0 ≤ B)
    (hQ_bd : ∀ z ∈ Metric.ball (0 : E) 3, ‖iteratedFDeriv ℝ ((d + 1) + 1) Q z‖ ≤ B)
    (hQ_jet : ∀ i ≤ d + 1, iteratedFDeriv ℝ i Q 0 = 0)
    (hQ_zero_out : ∀ z : E, 2 ≤ ‖z‖ → iteratedFDeriv ℝ d Q z = 0)
    (hmd : d + 3 ≤ m) (x : E) :
    ‖iteratedFDeriv ℝ d (fun y ↦ r ^ m • Q (r⁻¹ • y)) x‖ ≤ (2⁻¹ : ℝ) ^ m * ‖x‖ ^ 2 := by
  have hm_cd : ContDiffOn ℝ ((d + 1) + 1 : ℕ) Q (Metric.ball (0 : E) 3) :=
    hQ_cd.contDiffOn.of_le (by simp)
  have hQ_bound_ball := ContDiffOn.norm_iteratedFDeriv_le_of_zeroJet (by norm_num : (0 : ℝ) < 3)
    hm_cd hQ_bd hQ_jet d (Nat.le_succ d)
  have hQ_bound : ∀ z : E, ‖iteratedFDeriv ℝ d Q z‖ ≤ B * ‖z‖ ^ 2 := fun z ↦ by
    by_cases hz : z ∈ Metric.ball (0 : E) 3
    · simpa [show d + 1 + 1 - d = 2 by omega] using hQ_bound_ball z hz
    · have hz2 : 2 ≤ ‖z‖ := by
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hz
        linarith
      rw [hQ_zero_out z hz2, norm_zero]
      exact mul_nonneg hB_nonneg (sq_nonneg _)
  have hcomp_cd : ContDiff ℝ ∞ (fun y : E ↦ Q (r⁻¹ • y)) :=
    hQ_cd.comp (contDiff_const.smul contDiff_id)
  rw [iteratedFDeriv_const_smul_apply' (hcomp_cd.contDiffAt.of_le (by simp)), norm_smul,
    Real.norm_of_nonneg (pow_nonneg hr_pos.le m),
    TauCeti.norm_iteratedFDeriv_comp_const_smul Q r⁻¹ x d,
    Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
  have hexp : m = m - d - 3 + 1 + d + 2 := by omega
  have hpow : r ^ m * (r⁻¹ ^ d * r⁻¹ ^ 2) = r ^ (m - d - 3) * r := by
    calc r ^ m * (r⁻¹ ^ d * r⁻¹ ^ 2)
        = r ^ (m - d - 3) * r * (r ^ d * r⁻¹ ^ d) * (r ^ 2 * r⁻¹ ^ 2) := by
            conv_lhs => rw [hexp]
            simp only [pow_add, pow_one]
            ring
      _ = r ^ (m - d - 3) * r := by
          rw [← mul_pow, ← mul_pow, mul_inv_cancel₀ hr_pos.ne']
          simp only [one_pow, mul_one]
  calc r ^ m * (r⁻¹ ^ d * ‖iteratedFDeriv ℝ d Q (r⁻¹ • x)‖)
      ≤ r ^ m * (r⁻¹ ^ d * (B * ‖r⁻¹ • x‖ ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hQ_bound (r⁻¹ • x))
            (by positivity)) (by positivity)
    _ = r ^ (m - d - 3) * (r * B) * ‖x‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), mul_pow]
        calc r ^ m * (r⁻¹ ^ d * (B * (r⁻¹ ^ 2 * ‖x‖ ^ 2)))
            = (r ^ m * (r⁻¹ ^ d * r⁻¹ ^ 2)) * B * ‖x‖ ^ 2 := by ring
          _ = (r ^ (m - d - 3) * r) * B * ‖x‖ ^ 2 := by rw [hpow]
          _ = r ^ (m - d - 3) * (r * B) * ‖x‖ ^ 2 := by ring
    _ ≤ 1 * (2⁻¹ : ℝ) ^ m * ‖x‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_one₀ hr_pos.le hr_le_one)
          hr_mul_B (by positivity) zero_le_one) (sq_nonneg _)
    _ = (2⁻¹ : ℝ) ^ m * ‖x‖ ^ 2 := by rw [one_mul]

private lemma borel_series_smooth {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : ℕ → E → F) (hh_cd : ∀ k, ContDiff ℝ ∞ (h k))
    (hh_zero_0 : ∀ k, 1 ≤ k → h k 0 = 0)
    (hh_fin : ∀ x : E, x ≠ 0 → ∃ K : ℕ, ∀ᶠ y in 𝓝 x, ∀ k ≥ K, h k y = 0)
    (hh_flat : ∀ N m d : ℕ, N + 3 ≤ m → d ≤ N → ∀ x : E,
      ‖iteratedFDeriv ℝ d (h m) x‖ ≤ (2⁻¹ : ℝ) ^ m * ‖x‖ ^ 2)
    (hh_supp : ∀ k : ℕ, ∀ y : E, 1 ≤ ‖y‖ → h k y = 0) :
    ContDiff ℝ ∞ (fun y ↦ ∑' k, h k y) ∧ HasCompactSupport (fun y ↦ ∑' k, h k y) ∧
      ∀ k : ℕ, iteratedFDeriv ℝ k (fun y ↦ ∑' m, h m y) 0 =
        ∑ m ∈ Finset.range (k + 3), iteratedFDeriv ℝ k (h m) 0 := by
  let g₀ : E → F := fun y ↦ ∑' k, h k y
  have hg₀_summable : ∀ y : E, Summable (fun k ↦ h k y) := fun y ↦ by
    by_cases hy0 : y = 0
    · subst hy0
      refine summable_of_ne_finset_zero (s := Finset.range 1) fun k hk ↦ ?_
      rw [Finset.mem_range, not_lt] at hk
      exact hh_zero_0 k hk
    · obtain ⟨K, hK⟩ := hh_fin y hy0
      refine summable_of_ne_finset_zero (s := Finset.range K) fun k hk ↦ ?_
      rw [Finset.mem_range, not_lt] at hk
      exact hK.self_of_nhds k hk
  let R : ℕ → E → F := fun N y ↦ ∑' k, h (k + N) y
  have hR_split : ∀ N y, g₀ y = (∑ k ∈ Finset.range N, h k y) + R N y := fun N y ↦ by
    simpa [g₀, R] using ((hg₀_summable y).sum_add_tsum_nat_add N).symm
  have hR_ev_fin : ∀ N : ℕ, ∀ x : E, x ≠ 0 →
      ∃ K : ℕ, R N =ᶠ[𝓝 x] fun y ↦ ∑ k ∈ Finset.range K, h (k + N) y := by
    intro N x hx
    obtain ⟨K, hK⟩ := hh_fin x hx
    refine ⟨K, ?_⟩
    filter_upwards [hK] with y hy
    dsimp [R]
    refine tsum_eq_sum fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    exact hy (k + N) (by omega)
  have hR_cd_compl : ∀ N : ℕ, ContDiffOn ℝ ∞ (R N) {x : E | x ≠ 0} := fun N x hx ↦ by
    obtain ⟨K, hev⟩ := hR_ev_fin N x hx
    exact ((ContDiff.sum fun k _ ↦ hh_cd (k + N)).contDiffAt.congr_of_eventuallyEq
      hev).contDiffWithinAt
  have hR_at_zero : ∀ N : ℕ,
      ContDiffAt ℝ (N : ℕ) (R (N + 3)) 0 ∧ ∀ d ≤ N, iteratedFDeriv ℝ d (R (N + 3)) 0 = 0 := by
    intro N
    refine ContDiffOn.contDiffAt_nat_of_compl_zero_flat zero_lt_one ?_
      (((hR_cd_compl (N + 3)).mono (t := Metric.ball 0 1 \ {0}) fun _ hx ↦ hx.2).of_le
        (by simp)) (fun d hd ↦ ?_)
    · dsimp [R]
      simp [hh_zero_0 _ (by omega : 1 ≤ _ + (N + 3))]
    · refine ⟨2, fun x hx ↦ ?_⟩
      obtain ⟨K, hev⟩ := hR_ev_fin (N + 3) x hx.2
      have hderiv_sum : iteratedFDeriv ℝ d (R (N + 3)) x =
          ∑ k ∈ Finset.range K, iteratedFDeriv ℝ d (h (k + (N + 3))) x := by
        rw [(hev.iteratedFDeriv ℝ d).eq_of_nhds]
        simpa [Finset.sum_fn] using
          iteratedFDeriv_sum_apply fun k _ ↦ (hh_cd (k + (N + 3))).contDiffAt.of_le (by simp)
      rw [hderiv_sum]
      calc ‖∑ k ∈ Finset.range K, iteratedFDeriv ℝ d (h (k + (N + 3))) x‖
          ≤ ∑ k ∈ Finset.range K, ‖iteratedFDeriv ℝ d (h (k + (N + 3))) x‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range K, (2⁻¹ : ℝ) ^ (k + (N + 3)) * ‖x‖ ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ hh_flat N (k + (N + 3)) d (by omega) hd x
        _ = (∑ k ∈ Finset.range K, (2⁻¹ : ℝ) ^ (k + (N + 3))) * ‖x‖ ^ 2 := by
            rw [← Finset.sum_mul]
        _ ≤ 2 * ‖x‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have hle_sum : ∑ k ∈ Finset.range K, (2⁻¹ : ℝ) ^ (k + (N + 3)) ≤
                ∑ k ∈ Finset.range K, (2⁻¹ : ℝ) ^ k :=
              Finset.sum_le_sum fun k _ ↦ pow_le_pow_of_le_one (by positivity)
                (by norm_num) (by omega)
            have hs : Summable (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ k) :=
              summable_geometric_of_lt_one (by positivity) (by norm_num)
            have hgeo : ∑ k ∈ Finset.range K, (2⁻¹ : ℝ) ^ k ≤ 2 := by
              calc ∑ k ∈ Finset.range K, (2⁻¹ : ℝ) ^ k
                  ≤ ∑' k : ℕ, (2⁻¹ : ℝ) ^ k :=
                    hs.sum_le_tsum (Finset.range K) (fun _ _ ↦ by positivity)
                _ = 2 := by
                    rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
                    norm_num
            exact hle_sum.trans hgeo
  refine ⟨?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx0 : x = 0
    · subst hx0
      rw [contDiffAt_infty]
      intro N
      have heq : g₀ = (fun y ↦ ∑ k ∈ Finset.range (N + 3), h k y) + R (N + 3) := by
        funext y
        exact hR_split (N + 3) y
      change ContDiffAt ℝ (N : ℕ) g₀ 0
      rw [heq]
      have hfin_cd : ContDiffAt ℝ (N : ℕ) (fun y ↦ ∑ k ∈ Finset.range (N + 3), h k y) 0 :=
        (ContDiff.sum fun k _ ↦ hh_cd k).contDiffAt.of_le (by simp)
      exact hfin_cd.add (hR_at_zero N).1
    · obtain ⟨K, hK⟩ := hh_fin x hx0
      have hev : g₀ =ᶠ[𝓝 x] fun y ↦ ∑ k ∈ Finset.range K, h k y := by
        filter_upwards [hK] with y hy
        dsimp [g₀]
        refine tsum_eq_sum fun k hk ↦ ?_
        rw [Finset.mem_range, not_lt] at hk
        exact hy k hk
      exact ((ContDiff.sum fun k _ ↦ hh_cd k).contDiffAt).congr_of_eventuallyEq hev
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) 1)
      fun y hy ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! hy1
    have hzero : ∀ k : ℕ, h k y = 0 := fun k ↦ hh_supp k y hy1.le
    change g₀ y ≠ 0 at hy
    exact hy (by simp [g₀, hzero])
  · intro k
    have heq : g₀ = (fun y ↦ ∑ m ∈ Finset.range (k + 3), h m y) + R (k + 3) := by
      funext y
      exact hR_split (k + 3) y
    have hfin_cd : ∀ m ∈ Finset.range (k + 3), ContDiffAt ℝ (k : ℕ) (h m) 0 := fun m _ ↦
      (hh_cd m).contDiffAt.of_le (by simp)
    change iteratedFDeriv ℝ k g₀ 0 = _
    rw [heq, iteratedFDeriv_add_apply (ContDiffAt.sum hfin_cd) (hR_at_zero k).1,
      (hR_at_zero k).2 k le_rfl, add_zero]
    simpa [Finset.sum_fn] using iteratedFDeriv_sum_apply hfin_cd

end BorelJet

/-- **Coordinate-free finite-dimensional Borel theorem.** Given `f : E → F` on a
finite-dimensional real normed space `E` that is `C^∞` at `x₀ : E`, there exists a globally `C^∞`,
compactly supported function `g : E → F` whose iterated Fréchet derivatives at `x₀` agree with
those of `f` at every order `k : ℕ`. Does not require completeness of `F`. -/
theorem exists_contDiff_hasCompactSupport_iteratedFDeriv_eq {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x₀ : E} (hf : ContDiffAt ℝ ∞ f x₀) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∀ k : ℕ, iteratedFDeriv ℝ k g x₀ = iteratedFDeriv ℝ k f x₀ := by
  let f₀ : E → F := fun y ↦ f (x₀ + y)
  have hf₀ : ContDiffAt ℝ ∞ f₀ 0 := by
    have had : ContDiffAt ℝ ∞ (fun y : E ↦ x₀ + y) 0 :=
      (contDiff_const.add contDiff_id).contDiffAt
    have hf' : ContDiffAt ℝ ∞ f (x₀ + 0) := by simpa only [add_zero] using hf
    exact hf'.comp 0 had
  let P : ℕ → E → F := fun k y ↦ (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k f₀ 0 (fun _ ↦ y)
  have hP_cd : ∀ k, ContDiff ℝ ∞ (P k) := fun k ↦
    ((iteratedFDeriv ℝ k f₀ 0).contDiff.comp (contDiff_pi.mpr fun _ ↦ contDiff_id)).const_smul _
  have hP_self : ∀ k : ℕ, iteratedFDeriv ℝ k (P k) 0 = iteratedFDeriv ℝ k f₀ 0 := fun k ↦
    iteratedFDeriv_taylorMonomial_eq_self hf₀ k
  have hP_ne : ∀ {j k : ℕ}, j ≠ k → iteratedFDeriv ℝ j (P k) 0 = 0 := fun hjk ↦
    iteratedFDeriv_taylorMonomial_eq_zero_of_ne hjk
  obtain ⟨β, hβ_cd, _hβ_range, hβ_one, hβ_supp, hβ_tsupp⟩ :=
    IsCompact.exists_contDiff_cutoff (isCompact_closedBall (0 : E) 1) Metric.isOpen_ball
      (Metric.closedBall_subset_ball one_lt_two)
  let Q : ℕ → E → F := fun k y ↦ β y • P k y
  have hQ_cd : ∀ k, ContDiff ℝ ∞ (Q k) := fun k ↦ hβ_cd.smul (hP_cd k)
  have hQ_supp : ∀ k, HasCompactSupport (Q k) := fun k ↦
    hβ_supp.mono fun z hz ↦ mt (fun h0 ↦ by simp [Q, h0]) hz
  have hQ_zero_out : ∀ k i : ℕ, ∀ z : E, 2 ≤ ‖z‖ → iteratedFDeriv ℝ i (Q k) z = 0 := by
    intro k i z hz
    have hz_ball : z ∉ Metric.ball (0 : E) 2 := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    have hz_tsupp : z ∉ tsupport β := fun h ↦ hz_ball (hβ_tsupp h)
    have hev : Q k =ᶠ[𝓝 z] 0 := by
      filter_upwards [(isClosed_tsupport β).isOpen_compl.mem_nhds hz_tsupp] with w hw
      simp [Q, image_eq_zero_of_notMem_tsupport hw]
    rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds]
    simp
  have hQ_ev_P : ∀ k, Q k =ᶠ[𝓝 (0 : E)] P k := fun k ↦ by
    have h0_int : (0 : E) ∈ interior (β ⁻¹' {1}) :=
      hβ_one (Metric.mem_closedBall_self zero_le_one)
    filter_upwards [isOpen_interior.mem_nhds h0_int] with z hz
    have hβz : β z = 1 := interior_subset hz
    simp [Q, hβz]
  have hQ_ne : ∀ {j k : ℕ}, j ≠ k → iteratedFDeriv ℝ j (Q k) 0 = 0 := fun hjk ↦ by
    rw [((hQ_ev_P _).iteratedFDeriv ℝ _).eq_of_nhds]
    exact hP_ne hjk
  have hB_ex : ∃ B : ℕ → ℝ, (∀ k, 0 ≤ B k) ∧
      ∀ k i : ℕ, i ≤ k → ∀ z : E, ‖iteratedFDeriv ℝ i (Q k) z‖ ≤ B k := by
    have hB : ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ i ≤ k, ∀ z : E, ‖iteratedFDeriv ℝ i (Q k) z‖ ≤ B :=
      fun k ↦ (hQ_supp k).exists_bound_iteratedFDeriv (hQ_cd k) k
    choose B hB_nonneg hB_le using hB
    exact ⟨B, hB_nonneg, hB_le⟩
  obtain ⟨B, hB_nonneg, hB_le⟩ := hB_ex
  have hr_ex : ∃ r : ℕ → ℝ, (∀ k, 0 < r k) ∧ (∀ k, r k ≤ 1 / 2) ∧ (∀ k, r k ≤ 1) ∧
      (∀ k, r k ≤ (2⁻¹ : ℝ) ^ k) ∧ (∀ k, r k * B k ≤ (2⁻¹ : ℝ) ^ k) := by
    let r0 : ℕ → ℝ := fun k ↦ min (1 / 2 : ℝ) ((2⁻¹ : ℝ) ^ k / (1 + B k))
    refine ⟨r0, fun k ↦ lt_min (by norm_num) ?_, fun k ↦ min_le_left _ _,
      fun k ↦ (min_le_left _ _).trans (by norm_num), fun k ↦ ?_, fun k ↦ ?_⟩
    · have hden : 0 < 1 + B k := by linarith [hB_nonneg k]
      positivity
    · exact (min_le_right _ _).trans (div_le_self (by positivity) (by linarith [hB_nonneg k]))
    · have h1 : r0 k ≤ (2⁻¹ : ℝ) ^ k / (1 + B k) := min_le_right _ _
      have h2 : r0 k * B k ≤ ((2⁻¹ : ℝ) ^ k / (1 + B k)) * B k :=
        mul_le_mul_of_nonneg_right h1 (hB_nonneg k)
      have h3 : ((2⁻¹ : ℝ) ^ k / (1 + B k)) * B k = (2⁻¹ : ℝ) ^ k * (B k / (1 + B k)) := by ring
      have h4 : B k / (1 + B k) ≤ 1 := (div_le_one (by linarith [hB_nonneg k])).mpr (by linarith)
      exact h2.trans (h3 ▸ mul_le_of_le_one_right (by positivity) h4)
  obtain ⟨r, hr_pos, hr_le_half, hr_le_one, hr_le_pow, hr_mul_B⟩ := hr_ex
  let h : ℕ → E → F := fun k y ↦ (r k) ^ k • Q k ((r k)⁻¹ • y)
  have hh_cd : ∀ k, ContDiff ℝ ∞ (h k) := fun k ↦
    ((hQ_cd k).comp (contDiff_const.smul contDiff_id)).const_smul _
  have hh_zero_at_zero : ∀ k : ℕ, 1 ≤ k → h k 0 = 0 := fun k hk ↦ by
    have hPk0 : P k 0 = 0 := by
      have h0 : iteratedFDeriv ℝ k f₀ 0 (fun _ ↦ (0 : E)) = 0 :=
        (iteratedFDeriv ℝ k f₀ 0).map_coord_zero ⟨0, hk⟩ rfl
      simp [P, h0]
    have hQ0 : Q k 0 = 0 := by simp [Q, hPk0]
    simp [h, hQ0]
  have hh_ev_P : ∀ k, h k =ᶠ[𝓝 (0 : E)] P k := fun k ↦ by
    have hcont : ContinuousAt (fun y : E ↦ (r k)⁻¹ • y) 0 :=
      (continuous_const.smul continuous_id).continuousAt
    have h0 : (r k)⁻¹ • (0 : E) = 0 := smul_zero _
    filter_upwards [hcont.tendsto.eventually (h0 ▸ hQ_ev_P k)] with y hy
    change (r k) ^ k • Q k ((r k)⁻¹ • y) = P k y
    rw [hy]
    dsimp [P]
    have hmap : iteratedFDeriv ℝ k f₀ 0 (fun _ ↦ (r k)⁻¹ • y) =
        ((r k)⁻¹) ^ k • iteratedFDeriv ℝ k f₀ 0 (fun _ ↦ y) := by
      simpa using (iteratedFDeriv ℝ k f₀ 0).map_smul_univ (fun _ : Fin k ↦ (r k)⁻¹) (fun _ ↦ y)
    rw [hmap, smul_smul, smul_smul]
    congr 1
    calc (r k) ^ k * (k ! : ℝ)⁻¹ * (r k)⁻¹ ^ k
        = (k ! : ℝ)⁻¹ * (r k * (r k)⁻¹) ^ k := by rw [mul_pow]; ring
      _ = (k ! : ℝ)⁻¹ := by rw [mul_inv_cancel₀ (hr_pos k).ne', one_pow, mul_one]
  have hh_zero_of_norm : ∀ k : ℕ, ∀ y : E, 2 * r k ≤ ‖y‖ → h k y = 0 := fun k y hy ↦ by
    have hnorm : 2 ≤ ‖(r k)⁻¹ • y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr_pos k).le)]
      exact (le_inv_mul_iff₀ (hr_pos k)).mpr (by linarith)
    have hz_ball : (r k)⁻¹ • y ∉ Metric.ball (0 : E) 2 := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    have hz_tsupp : (r k)⁻¹ • y ∉ tsupport β := fun hb ↦ hz_ball (hβ_tsupp hb)
    simp [h, Q, image_eq_zero_of_notMem_tsupport hz_tsupp]
  have hh_fin : ∀ x : E, x ≠ 0 → ∃ K : ℕ, ∀ᶠ y in 𝓝 x, ∀ k ≥ K, h k y = 0 := by
    intro x hx
    have hxpos : 0 < ‖x‖ / 4 := by positivity [norm_pos_iff.mpr hx]
    have htend : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨K, hK⟩ := (htend.eventually (gt_mem_nhds hxpos)).exists_forall_of_atTop
    refine ⟨K, ?_⟩
    filter_upwards [Metric.ball_mem_nhds x (half_pos (norm_pos_iff.mpr hx))] with y hy k hk
    have hy_norm : ‖x‖ / 2 < ‖y‖ := by
      rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hy
      linarith [norm_sub_norm_le x y]
    have h2rk : 2 * r k ≤ ‖y‖ := by
      have hk1 : 2 * r k ≤ 2 * (2⁻¹ : ℝ) ^ k := by gcongr; exact hr_le_pow k
      have hk2 : 2 * (2⁻¹ : ℝ) ^ k < 2 * (‖x‖ / 4) := by gcongr; exact hK k hk
      linarith
    exact hh_zero_of_norm k y h2rk
  have hh_flat : ∀ N m d : ℕ, N + 3 ≤ m → d ≤ N → ∀ x : E,
      ‖iteratedFDeriv ℝ d (h m) x‖ ≤ (2⁻¹ : ℝ) ^ m * ‖x‖ ^ 2 := fun N m d hm hd x ↦
    norm_iteratedFDeriv_rescaled_cutoff_le (hr_pos m) (hr_le_one m) (hr_mul_B m) (hQ_cd m)
      (hB_nonneg m) (fun z _ ↦ hB_le m ((d + 1) + 1) (by omega) z) (fun i hi ↦ hQ_ne (by omega))
      (hQ_zero_out m d) (by omega) x
  have hh_supp : ∀ k : ℕ, ∀ y : E, 1 ≤ ‖y‖ → h k y = 0 := fun k y hy ↦
    hh_zero_of_norm k y (by linarith [hr_le_half k])
  obtain ⟨hg₀_cd, hg₀_supp, hg₀_sum⟩ :=
    borel_series_smooth h hh_cd hh_zero_at_zero hh_fin hh_flat hh_supp
  let g₀ : E → F := fun y ↦ ∑' k, h k y
  have hg₀_deriv : ∀ k : ℕ, iteratedFDeriv ℝ k g₀ 0 = iteratedFDeriv ℝ k f₀ 0 := fun k ↦ by
    change iteratedFDeriv ℝ k (fun y ↦ ∑' m, h m y) 0 = iteratedFDeriv ℝ k f₀ 0
    rw [hg₀_sum k]
    have hterm : ∀ m ∈ Finset.range (k + 3),
        iteratedFDeriv ℝ k (h m) 0 = if m = k then iteratedFDeriv ℝ k f₀ 0 else 0 := fun m _ ↦ by
      rw [((hh_ev_P m).iteratedFDeriv ℝ k).eq_of_nhds]
      by_cases hmk : m = k
      · subst hmk; simp [hP_self m]
      · simp [hP_ne (Ne.symm hmk), hmk]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp
  let g : E → F := fun y ↦ g₀ (y - x₀)
  refine ⟨g, hg₀_cd.comp (contDiff_id.sub contDiff_const), ?_, fun k ↦ ?_⟩
  · have heq : g = g₀ ∘ (Homeomorph.subRight x₀) := by funext y; simp [g]
    rw [heq]
    exact hg₀_supp.comp_homeomorph (Homeomorph.subRight x₀)
  · have hshift : g = fun y ↦ g₀ (-x₀ + y) := by
      funext y
      simp [g, sub_eq_neg_add]
    have hf_shift : f₀ = fun y ↦ f (x₀ + y) := rfl
    have hg_at : iteratedFDeriv ℝ k g x₀ = iteratedFDeriv ℝ k g₀ 0 := by
      rw [hshift, iteratedFDeriv_comp_add_left, neg_add_cancel]
    have hf_at : iteratedFDeriv ℝ k f₀ 0 = iteratedFDeriv ℝ k f x₀ := by
      rw [hf_shift, iteratedFDeriv_comp_add_left, add_zero]
    rw [hg_at, hg₀_deriv k, hf_at]

end ContDiffAt

/-! ### 3. Smooth Dyadic Shell Partition of Unity and Uniform Bounds -/

namespace MalgrangeDivision

/-- **Smooth dyadic shell partition of unity.** Given radii `ρ : ℕ → ℝ` with `0 < ρ n` and
`ρ (n + 1) ≤ ρ n / 4` on a finite-dimensional real normed space `E`, there exists a sequence of
compactly supported `C^∞` functions `χ n : E → [0, 1]` supported in the shell
`ρ (n + 1) / 2 ≤ ‖x‖ ≤ ρ n`, forming a locally finite partition of unity on
`0 < ‖x‖ ≤ ρ 0 / 2`, and satisfying the uniform scale-invariant bounds
`‖iteratedFDeriv ℝ d (χ n) x‖ ≤ C_d * ‖x‖⁻¹ ^ d` for all `n : ℕ` and `x ≠ 0`. -/
theorem exists_dyadic_bump_partition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (ρ : ℕ → ℝ) (hρ_pos : ∀ n, 0 < ρ n)
    (hρ_dec : ∀ n, ρ (n + 1) ≤ ρ n / 4) :
    ∃ χ : ℕ → E → ℝ,
      (∀ n, ContDiff ℝ ∞ (χ n)) ∧
      (∀ n, HasCompactSupport (χ n)) ∧
      (∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1) ∧
      (∀ n x, χ n x ≠ 0 → ρ (n + 1) / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ ρ n) ∧
      (∀ x : E, 0 < ‖x‖ → ‖x‖ ≤ ρ 0 / 2 →
        (∃ S : Finset ℕ, ∀ᶠ y in 𝓝 x, ∀ n ∉ S, χ n y = 0) ∧
        ∑' n, χ n x = 1) ∧
      (∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ x : E, x ≠ 0 →
        ‖iteratedFDeriv ℝ d (χ n) x‖ ≤ C * ‖x‖⁻¹ ^ d) := by
  obtain ⟨η, hη_cd, hη_range, hη_one, hη_supp, hη_tsupp⟩ :=
    IsCompact.exists_contDiff_cutoff (isCompact_closedBall (0 : E) (1 / 2)) Metric.isOpen_ball
      (Metric.closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1))
  have hη_bounds : ∀ z : E, 0 ≤ η z ∧ η z ≤ 1 := fun z ↦ hη_range ⟨z, rfl⟩
  have hη_eq_one : ∀ z : E, ‖z‖ ≤ 1 / 2 → η z = 1 := fun z hz ↦
    interior_subset (hη_one (by simpa [Metric.mem_closedBall, dist_zero_right] using hz))
  have hη_eq_zero : ∀ z : E, 1 ≤ ‖z‖ → η z = 0 := fun z hz ↦ by
    have hz_ball : z ∉ Metric.ball (0 : E) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    exact image_eq_zero_of_notMem_tsupport fun h ↦ hz_ball (hη_tsupp h)
  let ηSeq : ℕ → E → ℝ := fun n x ↦ η ((ρ n)⁻¹ • x)
  let χ : ℕ → E → ℝ := fun n x ↦ ηSeq n x - ηSeq (n + 1) x
  have hηSeq_cd : ∀ n, ContDiff ℝ ∞ (ηSeq n) := fun n ↦
    hη_cd.comp (contDiff_const.smul contDiff_id)
  have hηSeq_one : ∀ n x, ‖x‖ ≤ ρ n / 2 → ηSeq n x = 1 := fun n x hx ↦ by
    refine hη_eq_one _ ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hρ_pos n).le)]
    exact (inv_mul_le_iff₀ (hρ_pos n)).mpr (by linarith)
  have hηSeq_zero : ∀ n x, ρ n ≤ ‖x‖ → ηSeq n x = 0 := fun n x hx ↦ by
    refine hη_eq_zero _ ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hρ_pos n).le)]
    exact (le_inv_mul_iff₀ (hρ_pos n)).mpr (by linarith)
  have hρ_anti : Antitone ρ := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    linarith [hρ_dec n, hρ_pos n]
  have hρ_pow : ∀ n : ℕ, ρ n ≤ (4⁻¹ : ℝ) ^ n * ρ 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      calc ρ (n + 1) ≤ ρ n / 4 := hρ_dec n
        _ ≤ ((4⁻¹ : ℝ) ^ n * ρ 0) / 4 := by gcongr
        _ = (4⁻¹ : ℝ) ^ (n + 1) * ρ 0 := by ring
  refine ⟨χ, fun n ↦ (hηSeq_cd n).sub (hηSeq_cd (n + 1)), fun n ↦ ?_, fun n x ↦ ?_,
    fun n x hx ↦ ?_, fun x hx0 hxρ ↦ ?_, fun d ↦ ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (ρ n))
      fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! hx_gt
    have hx1 : ηSeq n x = 0 := hηSeq_zero n x hx_gt.le
    have hx2 : ηSeq (n + 1) x = 0 :=
      hηSeq_zero (n + 1) x ((hρ_anti (Nat.le_succ n)).trans hx_gt.le)
    exact hx (by simp [χ, hx1, hx2])
  · by_cases hx : ‖x‖ ≤ ρ (n + 1)
    · have hhalf : ‖x‖ ≤ ρ n / 2 := hx.trans (by linarith [hρ_dec n, hρ_pos n])
      have h1 : ηSeq n x = 1 := hηSeq_one n x hhalf
      have hbd := hη_bounds ((ρ (n + 1))⁻¹ • x)
      change 0 ≤ ηSeq n x - ηSeq (n + 1) x ∧ ηSeq n x - ηSeq (n + 1) x ≤ 1
      rw [h1]
      exact ⟨by linarith [hbd.2], by linarith [hbd.1]⟩
    · have hx_gt : ρ (n + 1) ≤ ‖x‖ := (not_le.mp hx).le
      have h2 : ηSeq (n + 1) x = 0 := hηSeq_zero (n + 1) x hx_gt
      have hbd := hη_bounds ((ρ n)⁻¹ • x)
      change 0 ≤ ηSeq n x - ηSeq (n + 1) x ∧ ηSeq n x - ηSeq (n + 1) x ≤ 1
      rw [h2, sub_zero]
      exact hbd
  · constructor
    · by_contra! hx_lt
      have h1 : ηSeq n x = 1 :=
        hηSeq_one n x (hx_lt.le.trans (by linarith [hρ_dec n, hρ_pos n]))
      have h2 : ηSeq (n + 1) x = 1 := hηSeq_one (n + 1) x hx_lt.le
      exact hx (by simp [χ, h1, h2])
    · by_contra! hx_gt
      have h1 : ηSeq n x = 0 := hηSeq_zero n x hx_gt.le
      have h2 : ηSeq (n + 1) x = 0 :=
        hηSeq_zero (n + 1) x ((hρ_anti (Nat.le_succ n)).trans hx_gt.le)
      exact hx (by simp [χ, h1, h2])
  · have htend : Tendsto ρ atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ (hρ_pos n).le) hρ_pow ?_
      have h0 : Tendsto (fun n : ℕ ↦ (4⁻¹ : ℝ) ^ n * ρ 0) atTop (𝓝 (0 * ρ 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul tendsto_const_nhds
      simpa using h0
    obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds (half_pos hx0))).exists
    refine ⟨⟨Finset.range (N + 1), ?_⟩, ?_⟩
    · filter_upwards [Metric.ball_mem_nhds x (half_pos hx0)] with y hy n hn
      rw [Finset.mem_range, not_lt] at hn
      have hy_norm : ‖x‖ / 2 < ‖y‖ := by
        rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hy
        linarith [norm_sub_norm_le x y]
      have hρn : ρ n < ‖y‖ := (hρ_anti (by omega)).trans_lt (hN.trans hy_norm)
      have h1 : ηSeq n y = 0 := hηSeq_zero n y hρn.le
      have h2 : ηSeq (n + 1) y = 0 :=
        hηSeq_zero (n + 1) y ((hρ_anti (Nat.le_succ n)).trans hρn.le)
      simp [χ, h1, h2]
    · have hsum : ∑' n, χ n x = ∑ n ∈ Finset.range (N + 1), χ n x := by
        refine tsum_eq_sum fun n hn ↦ ?_
        rw [Finset.mem_range, not_lt] at hn
        have hρn : ρ n < ‖x‖ := (hρ_anti (by omega)).trans_lt (hN.trans (half_lt_self hx0))
        have h1 : ηSeq n x = 0 := hηSeq_zero n x hρn.le
        have h2 : ηSeq (n + 1) x = 0 :=
          hηSeq_zero (n + 1) x ((hρ_anti (Nat.le_succ n)).trans hρn.le)
        simp [χ, h1, h2]
      rw [hsum]
      have htele : ∑ n ∈ Finset.range (N + 1), (ηSeq n x - ηSeq (n + 1) x) =
          ηSeq 0 x - ηSeq (N + 1) x :=
        Finset.sum_range_sub' (fun n ↦ ηSeq n x) (N + 1)
      have h0_one : ηSeq 0 x = 1 := hηSeq_one 0 x hxρ
      have hN_zero : ηSeq (N + 1) x = 0 :=
        hηSeq_zero (N + 1) x ((hρ_anti (Nat.le_succ N)).trans (hN.trans (half_lt_self hx0)).le)
      change ∑ n ∈ Finset.range (N + 1), (ηSeq n x - ηSeq (n + 1) x) = 1
      rw [htele, h0_one, hN_zero, sub_zero]
  · obtain ⟨C₀, hC₀_nonneg, hC₀_bd⟩ := hη_supp.exists_bound_iteratedFDeriv hη_cd d
    refine ⟨2 * C₀, by positivity, fun n x hx ↦ ?_⟩
    have hbound_ηSeq : ∀ m : ℕ, ‖iteratedFDeriv ℝ d (ηSeq m) x‖ ≤ C₀ * ‖x‖⁻¹ ^ d := by
      intro m
      have hnorm : ‖iteratedFDeriv ℝ d (ηSeq m) x‖ =
          (ρ m)⁻¹ ^ d * ‖iteratedFDeriv ℝ d η ((ρ m)⁻¹ • x)‖ := by
        have hm_eq : ηSeq m = fun y ↦ η ((ρ m)⁻¹ • y) := rfl
        rw [hm_eq, TauCeti.norm_iteratedFDeriv_comp_const_smul η (ρ m)⁻¹ x d,
          Real.norm_of_nonneg (inv_nonneg.mpr (hρ_pos m).le)]
      rw [hnorm]
      rcases eq_or_ne d 0 with rfl | hd
      · simp only [pow_zero, one_mul, mul_one]
        exact hC₀_bd 0 le_rfl _
      · by_cases hge : 1 ≤ ‖(ρ m)⁻¹ • x‖
        · have hz_ball : (ρ m)⁻¹ • x ∉ Metric.ball (0 : E) 1 := by
            rw [Metric.mem_ball, dist_zero_right]
            linarith
          have hz_tsupp : (ρ m)⁻¹ • x ∉ tsupport η := fun h ↦ hz_ball (hη_tsupp h)
          have hev : η =ᶠ[𝓝 ((ρ m)⁻¹ • x)] fun _ ↦ (0 : ℝ) := by
            filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hz_tsupp] with z hz
            exact image_eq_zero_of_notMem_tsupport hz
          rw [(hev.iteratedFDeriv ℝ d).eq_of_nhds, iteratedFDeriv_const_of_ne hd, Pi.zero_apply,
            norm_zero, mul_zero]
          positivity
        · have hlt : (ρ m)⁻¹ * ‖x‖ < 1 := by
            have := not_le.mp hge
            rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hρ_pos m).le)] at this
          have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
          have hinv_le : (ρ m)⁻¹ ≤ ‖x‖⁻¹ := by
            rw [inv_eq_one_div ‖x‖, le_div_iff₀ hxpos]
            exact hlt.le
          have hinv_nonneg : 0 ≤ (ρ m)⁻¹ := inv_nonneg.mpr (hρ_pos m).le
          calc (ρ m)⁻¹ ^ d * ‖iteratedFDeriv ℝ d η ((ρ m)⁻¹ • x)‖
              ≤ (‖x‖⁻¹) ^ d * C₀ :=
                mul_le_mul (pow_le_pow_left₀ hinv_nonneg hinv_le d)
                  (hC₀_bd d le_rfl _) (norm_nonneg _) (pow_nonneg (inv_nonneg.mpr hxpos.le) d)
            _ = C₀ * ‖x‖⁻¹ ^ d := by ring
    have hdiff_eq : iteratedFDeriv ℝ d (χ n) x =
        iteratedFDeriv ℝ d (ηSeq n) x - iteratedFDeriv ℝ d (ηSeq (n + 1)) x :=
      iteratedFDeriv_sub_apply ((hηSeq_cd n).contDiffAt.of_le (by simp))
        ((hηSeq_cd (n + 1)).contDiffAt.of_le (by simp))
    rw [hdiff_eq]
    calc ‖iteratedFDeriv ℝ d (ηSeq n) x - iteratedFDeriv ℝ d (ηSeq (n + 1)) x‖
        ≤ ‖iteratedFDeriv ℝ d (ηSeq n) x‖ + ‖iteratedFDeriv ℝ d (ηSeq (n + 1)) x‖ :=
          norm_sub_le _ _
      _ ≤ C₀ * ‖x‖⁻¹ ^ d + C₀ * ‖x‖⁻¹ ^ d :=
          add_le_add (hbound_ηSeq n) (hbound_ηSeq (n + 1))
      _ = 2 * C₀ * ‖x‖⁻¹ ^ d := by ring

/-! ### 4. Concrete Witnesses -/

/-- **Concrete Borel jet witness on `ℝ`.** Realizes the geometric Taylor jet `k ↦ 1` of
`Real.exp` at `0` by a globally `C^∞`, compactly supported function `g : ℝ → ℝ`. -/
theorem exists_contDiff_hasCompactSupport_iteratedDeriv_exp_zero :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∀ k : ℕ, iteratedDeriv k g 0 = 1 := by
  obtain ⟨g, hg_cd, hg_supp, hg_deriv⟩ :=
    ContDiffAt.exists_contDiff_hasCompactSupport_iteratedFDeriv_eq
      (Real.contDiff_exp.contDiffAt (x := (0 : ℝ)))
  refine ⟨g, hg_cd, hg_supp, fun k ↦ ?_⟩
  rw [iteratedDeriv_eq_iteratedFDeriv, hg_deriv k, ← iteratedDeriv_eq_iteratedFDeriv,
    iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.exp_zero]

/-- **Concrete dyadic bump partition witness on `ℝ`.** Instantiates
`MalgrangeDivision.exists_dyadic_bump_partition` for the radii `ρ n = 4⁻¹ ^ n` on `ℝ`. -/
theorem exists_dyadic_bump_partition_real :
    ∃ χ : ℕ → ℝ → ℝ,
      (∀ n, ContDiff ℝ ∞ (χ n)) ∧
      (∀ n, HasCompactSupport (χ n)) ∧
      (∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1) ∧
      (∀ n x, χ n x ≠ 0 → (4⁻¹ : ℝ) ^ (n + 1) / 2 ≤ |x| ∧ |x| ≤ (4⁻¹ : ℝ) ^ n) ∧
      (∀ x : ℝ, 0 < |x| → |x| ≤ (1 / 2 : ℝ) →
        (∃ S : Finset ℕ, ∀ᶠ y in 𝓝 x, ∀ n ∉ S, χ n y = 0) ∧
        ∑' n, χ n x = 1) ∧
      (∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ x : ℝ, x ≠ 0 →
        ‖iteratedDeriv d (χ n) x‖ ≤ C * |x|⁻¹ ^ d) := by
  obtain ⟨χ, h1, h2, h3, h4, h5, h6⟩ :=
    exists_dyadic_bump_partition (E := ℝ) (fun n : ℕ ↦ (4⁻¹ : ℝ) ^ n)
      (fun _ ↦ by positivity) (fun n ↦ by rw [pow_succ, div_eq_mul_inv])
  refine ⟨χ, h1, h2, h3, fun n x hx ↦ by simpa [Real.norm_eq_abs] using h4 n x hx,
    fun x hx0 hx1 ↦ by simpa [Real.norm_eq_abs] using h5 x hx0 (by simpa using hx1),
    fun d ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := h6 d
  refine ⟨C, hC0, fun n x hx ↦ ?_⟩
  simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] using hC n x hx

end MalgrangeDivision
