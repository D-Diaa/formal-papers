/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.Calculus.IteratedFDeriv.Flat

/-!
# 2D Borel Jet Realization and Smooth/Schwartz Extension Across a Flat Origin

This module establishes two reusable calculus pillars for Schwartz test functions and smooth maps
with prescribed or infinitely flat origin behavior:

1. **Two-dimensional Borel jet realization with compact support**
   (`ContDiff.exists_contDiff_hasCompactSupport_iteratedDeriv_zero_two`,
   `SchwartzMap.exists_iteratedDeriv_zero_two`, `SchwartzMap.exists_taylor_jet_two`):
   every double sequence `a : ℕ → ℕ → ℂ` is realized as the mixed partial derivatives at the
   origin of a compactly supported `C^∞` (and hence Schwartz) function on
   `EuclideanSpace ℝ (Fin 2)`. Equivalently, every sequence `P : ℕ → MvPolynomial (Fin 2) ℂ` of
   homogeneous polynomials `(P r).IsHomogeneous r` is realized as the Taylor jet at `0` of a
   compactly supported Schwartz function `f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)` satisfying
   `iteratedFDeriv ℝ r (⇑f) 0 (fun _ ↦ x) = (r ! : ℂ) • MvPolynomial.eval (fun i ↦ (x i : ℂ)) (P r)`
   and `iteratedDeriv r (fun q : ℝ ↦ f (q • x)) 0 =`
   `(r ! : ℂ) * MvPolynomial.eval (fun i ↦ (x i : ℂ)) (P r)`.
2. **Smooth and Schwartz extension across an infinitely flat origin**
   (`ContDiff.contDiff_of_compl_zero_flat`, `SchwartzMap.ofContDiffOnComplZero`):
   a map `F : E → H` between real normed spaces with `F 0 = 0`, `ContDiffOn ℝ ∞ F {x | x ≠ 0}`,
   and quadratic vanishing bounds `‖iteratedFDeriv ℝ d F x‖ ≤ C * ‖x‖ ^ 2` on `closedBall 0 1 \ {0}`
   for all `d : ℕ` extends smoothly across `0` with `iteratedFDeriv ℝ d F 0 = 0` for all `d`;
   combining this with rapid polynomial decay on `1 ≤ ‖x‖` constructs `f : 𝓢(E, H)` with `⇑f = F`.
3. **Nontrivial positive and negative witnesses** on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `ContDiff.exists_contDiff_hasCompactSupport_iteratedDeriv_zero_two`: compactly supported 2D
  Borel theorem on `EuclideanSpace ℝ (Fin 2)`.
* `SchwartzMap.exists_iteratedDeriv_zero_two`: Schwartz-space 2D Borel theorem with compact
  support.
* `SchwartzMap.exists_taylor_jet_two`: homogeneous-polynomial Taylor jet realization on
  `EuclideanSpace ℝ (Fin 2)` in Schwartz space with compact support.
* `ContDiff.contDiff_of_compl_zero_flat`: smooth extension across an infinitely flat origin on
  real normed spaces.
* `SchwartzMap.ofContDiffOnComplZero`, `SchwartzMap.ofContDiffOnComplZero_def`,
  `SchwartzMap.ofContDiffOnComplZero_apply`: Schwartz-space extension across an infinitely flat
  origin.
* `ContDiff.flatExpNormSq`, `ContDiff.contDiff_flatExpNormSq`,
  `ContDiff.not_contDiff_one_norm_complex`, `ContDiff.not_flat_norm_complex`,
  `SchwartzMap.flatExpCutoff`, `SchwartzMap.flatExpCutoffSchwartz`,
  `SchwartzMap.not_exists_schwartzMap_flatExpNormSq`,
  `SchwartzMap.exists_taylor_jet_two_nontrivial_witness`: non-vacuity and sharpness witnesses.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ContDiff Nat

/-! ### 1. Two-Dimensional Borel Jet Realization with Compact Support -/

section Borel2D

private noncomputable def borelBump (t : ℝ) : ℝ :=
  Real.smoothTransition (2 - 2 * t) * Real.smoothTransition (2 + 2 * t)

private lemma contDiff_borelBump : ContDiff ℝ ∞ borelBump :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id)))

private lemma borelBump_eq_one_of_abs_le_half {t : ℝ} (ht : |t| ≤ 1 / 2) : borelBump t = 1 := by
  have h1 := abs_le.mp ht
  simp [borelBump, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - 2 * t),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 + 2 * t)]

private lemma borelBump_eq_zero_of_one_le_abs {t : ℝ} (ht : 1 ≤ |t|) : borelBump t = 0 := by
  rcases le_abs.mp ht with h | h
  · simp [borelBump, Real.smoothTransition.zero_of_nonpos (by linarith : 2 - 2 * t ≤ 0)]
  · simp [borelBump, Real.smoothTransition.zero_of_nonpos (by linarith : 2 + 2 * t ≤ 0)]

private lemma contDiff_euclidCoord (i : Fin 2) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
  contDiff_piLp_apply 2

private lemma contDiff_complexCoordPow (i : Fin 2) (j : ℕ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x i : ℂ) ^ j) :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_euclidCoord i)).pow j

private noncomputable def borelModel (j k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((x 0) ^ j / (j ! : ℝ)) * ((x 1) ^ k / (k ! : ℝ)) * borelBump (x 0) * borelBump (x 1)

private lemma contDiff_borelModel (j k : ℕ) : ContDiff ℝ ∞ (borelModel j k) :=
  ((((((contDiff_euclidCoord 0).pow j).div_const _).mul
    (((contDiff_euclidCoord 1).pow k).div_const _)).mul
    (contDiff_borelBump.comp (contDiff_euclidCoord 0))).mul
    (contDiff_borelBump.comp (contDiff_euclidCoord 1)))

private lemma norm_sq_euclid_two (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma borelModel_eq_zero_of_two_le_norm (j k : ℕ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : 2 ≤ ‖x‖) : borelModel j k x = 0 := by
  have hsq : 4 ≤ x 0 ^ 2 + x 1 ^ 2 := by rw [← norm_sq_euclid_two]; nlinarith
  have hge : 1 ≤ |x 0| ∨ 1 ≤ |x 1| := by
    by_contra hlt
    push Not at hlt
    have h0 : x 0 ^ 2 < 1 := by nlinarith [abs_lt.mp hlt.1]
    have h1 : x 1 ^ 2 < 1 := by nlinarith [abs_lt.mp hlt.2]
    linarith
  rcases hge with h0 | h1
  · simp [borelModel, borelBump_eq_zero_of_one_le_abs h0]
  · simp [borelModel, borelBump_eq_zero_of_one_le_abs h1]

private lemma exists_bound_iteratedFDeriv_borelModel (j k d : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : EuclideanSpace ℝ (Fin 2),
      ‖iteratedFDeriv ℝ d (borelModel j k) y‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).exists_bound_of_continuousOn
      ((contDiff_borelModel j k).continuous_iteratedFDeriv (by simp)).norm.continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun y ↦ ?_⟩
  by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2
  · exact (by simpa [Real.norm_eq_abs, abs_norm] using hM₀ y hy :
      ‖iteratedFDeriv ℝ d (borelModel j k) y‖ ≤ M₀).trans (le_max_left _ _)
  · have hlt : 2 < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hev : borelModel j k =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hlt] with z hz
      exact borelModel_eq_zero_of_two_le_norm j k hz.le
    rw [(hev.iteratedFDeriv ℝ d).eq_of_nhds]
    simp

private lemma exists_common_bound_borelModel (n : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ d ≤ n, ∀ j ≤ n, ∀ y : EuclideanSpace ℝ (Fin 2),
      ‖iteratedFDeriv ℝ d (borelModel j (n - j)) y‖ ≤ M := by
  choose M hM0 hM using exists_bound_iteratedFDeriv_borelModel
  refine ⟨1 + ∑ d ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), M j (n - j) d, ?_, ?_⟩
  · have hsum0 : 0 ≤ ∑ d ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), M j (n - j) d :=
      Finset.sum_nonneg fun d _ ↦ Finset.sum_nonneg fun j _ ↦ hM0 j (n - j) d
    linarith
  · intro d hd j hj y
    have hinner : M j (n - j) d ≤ ∑ j' ∈ Finset.range (n + 1), M j' (n - j') d :=
      Finset.single_le_sum (fun j' _ ↦ hM0 j' (n - j') d)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    have houter : (∑ j' ∈ Finset.range (n + 1), M j' (n - j') d) ≤
        ∑ d' ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1), M j' (n - j') d' :=
      Finset.single_le_sum (fun d' _ ↦ Finset.sum_nonneg fun j' _ ↦ hM0 j' (n - j') d')
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))
    linarith [hM j (n - j) d y]

private noncomputable def borelTerm (c : ℂ) (j k : ℕ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  c * Complex.ofReal (ε ^ (j + k) * borelModel j k (ε⁻¹ • x))

private noncomputable def borelPolyTerm (c : ℂ) (j k : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (c / ((j ! : ℂ) * (k ! : ℂ))) * (x 0 : ℂ) ^ j * (x 1 : ℂ) ^ k

private lemma contDiff_borelTerm (c : ℂ) (j k : ℕ) (ε : ℝ) :
    ContDiff ℝ ∞ (borelTerm c j k ε) :=
  contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul ((contDiff_borelModel j k).comp (contDiff_const_smul ε⁻¹))))

private lemma contDiff_borelPolyTerm (c : ℂ) (j k : ℕ) :
    ContDiff ℝ ∞ (borelPolyTerm c j k) :=
  (contDiff_const.mul (contDiff_complexCoordPow 0 j)).mul (contDiff_complexCoordPow 1 k)

private lemma contDiffAt_nat_of_infty {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : E) :
    ContDiffAt ℝ n f x :=
  hf.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)

private lemma norm_iteratedFDeriv_borelTerm_le (c : ℂ) (j k : ℕ) {M ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) {d : ℕ} (hd : d < j + k)
    (hM : ∀ y : EuclideanSpace ℝ (Fin 2), ‖iteratedFDeriv ℝ d (borelModel j k) y‖ ≤ M)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖iteratedFDeriv ℝ d (borelTerm c j k ε) x‖ ≤ ‖c‖ * M * ε := by
  let L : ℝ →L[ℝ] ℂ := c • Complex.ofRealCLM
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ε ^ (j + k) * borelModel j k (ε⁻¹ • y)
  have hcomp : borelTerm c j k ε = L ∘ g := funext fun y ↦ by simp [borelTerm, L, g]
  have hL_norm : ‖L‖ ≤ ‖c‖ := by
    refine ContinuousLinearMap.opNorm_le_bound L (norm_nonneg c) fun r ↦ ?_
    simp [L, Real.norm_eq_abs]
  have hg_smooth : ContDiff ℝ ∞ g :=
    contDiff_const.mul ((contDiff_borelModel j k).comp (contDiff_const_smul ε⁻¹))
  let bscaled : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ borelModel j k (ε⁻¹ • y)
  have hbscaled : ContDiff ℝ ∞ bscaled := (contDiff_borelModel j k).comp (contDiff_const_smul ε⁻¹)
  have hg_smul : g = (ε ^ (j + k)) • bscaled := rfl
  have hg_eq : iteratedFDeriv ℝ d g x =
      ε ^ (j + k) • (ε⁻¹) ^ d • iteratedFDeriv ℝ d (borelModel j k) (ε⁻¹ • x) := by
    rw [hg_smul, iteratedFDeriv_const_smul_apply (contDiffAt_nat_of_infty hbscaled d x)]
    rw [show bscaled = fun z ↦ borelModel j k (ε⁻¹ • z) from rfl,
      iteratedFDeriv_comp_const_smul ε⁻¹
        ((contDiff_borelModel j k).of_le (WithTop.coe_le_coe.mpr le_top))]
  have hpow : ε ^ (j + k) * (ε⁻¹) ^ d ≤ ε :=
    calc ε ^ (j + k) * (ε⁻¹) ^ d
        = ε ^ (j + k - d) := by
          rw [inv_pow, show ε ^ (j + k) = ε ^ (j + k - d) * ε ^ d by
            rw [← pow_add, Nat.sub_add_cancel hd.le],
            mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hε0.ne'), mul_one]
      _ ≤ ε ^ 1 := pow_le_pow_of_le_one hε0.le hε1 (by omega)
      _ = ε := pow_one ε
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  calc ‖iteratedFDeriv ℝ d (borelTerm c j k ε) x‖
      = ‖iteratedFDeriv ℝ d (L ∘ g) x‖ := by rw [hcomp]
    _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ d g x‖ :=
        L.norm_iteratedFDeriv_comp_left hg_smooth.contDiffAt (by simp)
    _ ≤ ‖c‖ * ‖iteratedFDeriv ℝ d g x‖ := by gcongr
    _ = ‖c‖ * (ε ^ (j + k) * (ε⁻¹) ^ d * ‖iteratedFDeriv ℝ d (borelModel j k) (ε⁻¹ • x)‖) := by
        rw [hg_eq, norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg hε0.le _),
          Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hε0.le) _), mul_assoc]
    _ ≤ ‖c‖ * (ε * M) := by gcongr; exact hM (ε⁻¹ • x)
    _ = ‖c‖ * M * ε := by ring

private lemma borelTerm_eq_zero_of_two_le_norm (c : ℂ) (j k : ℕ) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) {x : EuclideanSpace ℝ (Fin 2)} (hx : 2 ≤ ‖x‖) :
    borelTerm c j k ε x = 0 := by
  have hnorm : 2 ≤ ‖ε⁻¹ • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε0.le)]
    have h1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1
    nlinarith [norm_nonneg x]
  simp [borelTerm, borelModel_eq_zero_of_two_le_norm j k hnorm]

private lemma borelTerm_eventuallyEq_poly (c : ℂ) (j k : ℕ) {ε : ℝ} (hε0 : 0 < ε) :
    borelTerm c j k ε =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin 2))] borelPolyTerm c j k := by
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) (half_pos hε0)] with x hx
  have hxnorm : ‖x‖ < ε / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hx0_le : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
  have hx1_le : |x 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1
  have hb0 : borelBump (ε⁻¹ * x 0) = 1 := borelBump_eq_one_of_abs_le_half <| by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hε0), inv_mul_le_iff₀ hε0]; linarith
  have hb1 : borelBump (ε⁻¹ * x 1) = 1 := borelBump_eq_one_of_abs_le_half <| by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hε0), inv_mul_le_iff₀ hε0]; linarith
  have hreal : ε ^ (j + k) * borelModel j k (ε⁻¹ • x) =
      (x 0 ^ j / (j ! : ℝ)) * (x 1 ^ k / (k ! : ℝ)) := by
    simp only [borelModel, PiLp.smul_apply, smul_eq_mul, hb0, hb1, mul_one]
    rw [mul_pow, mul_pow, inv_pow, inv_pow, pow_add]
    field_simp [hε0.ne', show (j ! : ℝ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero j,
      show (k ! : ℝ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero k]
  rw [borelTerm, hreal, borelPolyTerm]
  push_cast
  ring

private lemma borel_eventuallyEq_sum {α β γ : Type*} [AddCommMonoid γ] {l : Filter α}
    (s : Finset β) {f g : β → α → γ} (h : ∀ b ∈ s, f b =ᶠ[l] g b) :
    (fun x ↦ ∑ b ∈ s, f b x) =ᶠ[l] (fun x ↦ ∑ b ∈ s, g b x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Filter.EventuallyEq]
  | insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (h b (Finset.mem_insert_self b s)).add
      (ih fun c hc ↦ h c (Finset.mem_insert_of_mem hc))

private lemma norm_iteratedFDeriv_iteratedFDeriv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (j k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ j (iteratedFDeriv ℝ k f) x‖ = ‖iteratedFDeriv ℝ (j + k) f x‖ := by
  induction j generalizing k with
  | zero => rw [zero_add, norm_iteratedFDeriv_zero]
  | succ j ih =>
    rw [show j + 1 + k = j + (k + 1) by omega, ← ih (k + 1), ← norm_iteratedFDeriv_fderiv,
      fderiv_iteratedFDeriv]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E)
      F).norm_iteratedFDeriv_comp_left (iteratedFDeriv ℝ (k + 1) f) x j

private lemma iteratedFDeriv_coord_pow_zero (j m : ℕ) (i : Fin 2) (hm : m < j) :
    iteratedFDeriv ℝ m (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x i : ℂ) ^ j) 0 = 0 := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i
  let g : ℝ → ℂ := fun t ↦ (t : ℂ) ^ j
  have hcomp : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x i : ℂ) ^ j) = g ∘ L := rfl
  have hg : ContDiff ℝ ∞ g := (Complex.ofRealCLM.contDiff.comp contDiff_id).pow j
  have hp : ContDiff ℝ ∞ (fun t : ℝ ↦ t ^ j) := contDiff_id.pow j
  have hg0 : iteratedFDeriv ℝ m g 0 = 0 := by
    rw [← norm_eq_zero, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hpow : g = Complex.ofRealCLM ∘ (fun t : ℝ ↦ t ^ j) := funext fun t ↦ by simp [g]
    rw [hpow, iteratedDeriv_eq_iteratedFDeriv,
      Complex.ofRealCLM.iteratedFDeriv_comp_left (contDiffAt_nat_of_infty hp m 0) le_rfl]
    have hzero : iteratedFDeriv ℝ m (fun t : ℝ ↦ t ^ j) 0 = 0 := by
      rw [← norm_eq_zero, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_fun_pow_zero]
      simp [hm.ne]
    simp [hzero]
  rw [hcomp, L.iteratedFDeriv_comp_right hg 0 (by simp), L.map_zero, hg0]
  ext; simp

private lemma iteratedFDeriv_monomial_zero {j k m : ℕ} (hm : m < j + k) :
    iteratedFDeriv ℝ m (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 : ℂ) ^ j * (x 1 : ℂ) ^ k) 0 =
      0 := by
  rw [← norm_eq_zero]
  refine le_antisymm ?_ (norm_nonneg _)
  refine (norm_iteratedFDeriv_mul_le (contDiff_complexCoordPow 0 j) (contDiff_complexCoordPow 1 k)
    0 (by simp)).trans ?_
  have hsum : ∑ i ∈ Finset.range (m + 1),
      (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 : ℂ) ^ j) 0‖ *
        ‖iteratedFDeriv ℝ (m - i) (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1 : ℂ) ^ k) 0‖ = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hij : i < j
    · simp [iteratedFDeriv_coord_pow_zero j i 0 hij]
    · simp [iteratedFDeriv_coord_pow_zero k (m - i) 1 (by omega)]
  exact hsum.le

private lemma iteratedDeriv_snd_slice_eq_iteratedFDeriv {h : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hh : ContDiff ℝ ∞ h) (k : ℕ) (x₀ : ℝ) :
    iteratedDeriv k (fun x₁ : ℝ ↦ h (WithLp.toLp 2 ![x₀, x₁])) 0 =
      iteratedFDeriv ℝ k h (WithLp.toLp 2 ![x₀, 0])
        (fun _ ↦ EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let L₁ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := (1 : ℝ →L[ℝ] ℝ).smulRight e₁
  let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₀, 0]
  have hfun : (fun x₁ : ℝ ↦ h (WithLp.toLp 2 ![x₀, x₁])) = (fun z ↦ h (y₀ + z)) ∘ L₁ := by
    ext x₁
    congr 1
    ext i
    fin_cases i <;> simp [y₀, L₁, e₁]
  have hs : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) ↦ h (y₀ + z)) :=
    hh.comp (contDiff_const.add contDiff_id)
  rw [hfun, iteratedDeriv_eq_iteratedFDeriv, L₁.iteratedFDeriv_comp_right hs 0 (by simp)]
  simp [L₁, y₀, e₁, iteratedFDeriv_comp_add_left]

private lemma contDiff_iteratedDeriv_snd_slice {h : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hh : ContDiff ℝ ∞ h) (k : ℕ) :
    ContDiff ℝ ∞ (fun x₀ : ℝ ↦ iteratedDeriv k (fun x₁ : ℝ ↦ h (WithLp.toLp 2 ![x₀, x₁])) 0) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let eval₁ : (EuclideanSpace ℝ (Fin 2) [×k]→L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin 2)) ℂ (fun _ ↦ e₁)
  let L₀ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := (1 : ℝ →L[ℝ] ℝ).smulRight e₀
  have hfun : (fun x₀ : ℝ ↦ iteratedDeriv k (fun x₁ : ℝ ↦ h (WithLp.toLp 2 ![x₀, x₁])) 0) =
      eval₁ ∘ iteratedFDeriv ℝ k h ∘ L₀ := by
    ext x₀
    have hx0 : WithLp.toLp 2 ![x₀, (0 : ℝ)] = L₀ x₀ := by ext i; fin_cases i <;> simp [L₀, e₀]
    rw [iteratedDeriv_snd_slice_eq_iteratedFDeriv hh k x₀, hx0]
    rfl
  rw [hfun]
  exact eval₁.contDiff.comp ((hh.iteratedFDeriv_right (m := ∞) (i := k) (by simp)).comp L₀.contDiff)

private lemma iteratedDeriv_mixed_eq_zero_of_iteratedFDeriv_zero {h : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hh : ContDiff ℝ ∞ h) {j k : ℕ} (hz : iteratedFDeriv ℝ (j + k) h 0 = 0) :
    iteratedDeriv j
      (fun x₀ : ℝ ↦ iteratedDeriv k (fun x₁ : ℝ ↦ h (WithLp.toLp 2 ![x₀, x₁])) 0) 0 = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let eval₁ : (EuclideanSpace ℝ (Fin 2) [×k]→L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin 2)) ℂ (fun _ ↦ e₁)
  let L₀ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := (1 : ℝ →L[ℝ] ℝ).smulRight e₀
  have hfun : (fun x₀ : ℝ ↦ iteratedDeriv k (fun x₁ : ℝ ↦ h (WithLp.toLp 2 ![x₀, x₁])) 0) =
      (eval₁ ∘ iteratedFDeriv ℝ k h) ∘ L₀ := by
    ext x₀
    have hx0 : WithLp.toLp 2 ![x₀, (0 : ℝ)] = L₀ x₀ := by ext i; fin_cases i <;> simp [L₀, e₀]
    rw [iteratedDeriv_snd_slice_eq_iteratedFDeriv hh k x₀, hx0]
    rfl
  rw [← norm_eq_zero]
  refine le_antisymm ?_ (norm_nonneg _)
  have hsmooth : ContDiff ℝ ∞ (eval₁ ∘ iteratedFDeriv ℝ k h) :=
    eval₁.contDiff.comp (hh.iteratedFDeriv_right (m := ∞) (i := k) (by simp))
  rw [hfun, iteratedDeriv_eq_iteratedFDeriv, L₀.iteratedFDeriv_comp_right hsmooth 0 (by simp)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, L₀,
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul, zero_smul]
  have h1 : ‖iteratedFDeriv ℝ j (eval₁ ∘ iteratedFDeriv ℝ k h) 0 (fun _ ↦ e₀)‖ ≤
      ‖iteratedFDeriv ℝ j (eval₁ ∘ iteratedFDeriv ℝ k h) 0‖ * ∏ _ : Fin j, ‖e₀‖ :=
    ContinuousMultilinearMap.le_opNorm _ _
  have h2 : ‖iteratedFDeriv ℝ j (eval₁ ∘ iteratedFDeriv ℝ k h) 0‖ ≤
      ‖eval₁‖ * ‖iteratedFDeriv ℝ j (iteratedFDeriv ℝ k h) 0‖ :=
    eval₁.norm_iteratedFDeriv_comp_left
      (hh.iteratedFDeriv_right (m := ∞) (i := k) (by simp)).contDiffAt (by simp)
  rw [norm_iteratedFDeriv_iteratedFDeriv, hz, norm_zero, mul_zero] at h2
  have he0 : ‖e₀‖ = 1 := by simp [e₀]
  have h2' : ‖iteratedFDeriv ℝ j (eval₁ ∘ iteratedFDeriv ℝ k h) 0‖ = 0 :=
    le_antisymm h2 (norm_nonneg _)
  simpa [h2', he0] using h1

private lemma iteratedDeriv_complex_pow_zero (m j : ℕ) :
    iteratedDeriv m (fun t : ℝ ↦ (t : ℂ) ^ j) 0 = if m = j then (j ! : ℂ) else 0 := by
  have hp : ContDiff ℝ ∞ (fun t : ℝ ↦ t ^ j) := contDiff_id.pow j
  have hpow : (fun t : ℝ ↦ (t : ℂ) ^ j) = Complex.ofRealCLM ∘ (fun t : ℝ ↦ t ^ j) :=
    funext fun t ↦ by simp
  rw [hpow, iteratedDeriv_eq_iteratedFDeriv,
    Complex.ofRealCLM.iteratedFDeriv_comp_left (contDiffAt_nat_of_infty hp m 0) le_rfl]
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    ← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_fun_pow_zero]
  split_ifs <;> simp

namespace ContDiff

/-- **Two-dimensional Borel theorem with compact support.** Every double sequence `a : ℕ → ℕ → ℂ`
is realized as the mixed partial derivatives `(j, k) ↦ ∂₀^j ∂₁^k f(0, 0)` of a global `C^∞`
compactly supported function `f : EuclideanSpace ℝ (Fin 2) → ℂ`. -/
theorem exists_contDiff_hasCompactSupport_iteratedDeriv_zero_two (a : ℕ → ℕ → ℂ) :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      ∀ j k : ℕ,
        iteratedDeriv j
          (fun x₀ : ℝ ↦ iteratedDeriv k (fun x₁ : ℝ ↦ f (WithLp.toLp 2 ![x₀, x₁])) 0) 0 =
          a j k := by
  choose M hM1 hM using exists_common_bound_borelModel
  let A : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range (n + 1), ‖a j (n - j)‖
  let ε : ℕ → ℝ := fun n ↦ (1 + (2 : ℝ) ^ n * A n * M n)⁻¹
  have hM0 : ∀ n, 0 ≤ M n := fun n ↦ by linarith [hM1 n]
  have hA0 : ∀ n, 0 ≤ A n := fun n ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _
  have hden_ge : ∀ n, 1 ≤ 1 + (2 : ℝ) ^ n * A n * M n := fun n ↦ by
    have hnonneg : 0 ≤ (2 : ℝ) ^ n * A n * M n :=
      mul_nonneg (mul_nonneg (by positivity) (hA0 n)) (hM0 n)
    linarith
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ inv_pos.mpr (by linarith [hden_ge n])
  have hε_le : ∀ n, ε n ≤ 1 := fun n ↦ inv_le_one_of_one_le₀ (hden_ge n)
  let shell : ℕ → EuclideanSpace ℝ (Fin 2) → ℂ := fun n x ↦
    ∑ j ∈ Finset.range (n + 1), borelTerm (a j (n - j)) j (n - j) (ε n) x
  have hshell_smooth : ∀ n, ContDiff ℝ ∞ (shell n) := fun n ↦
    ContDiff.sum fun j _ ↦ contDiff_borelTerm (a j (n - j)) j (n - j) (ε n)
  have hshell_bound : ∀ d n, d < n → ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖iteratedFDeriv ℝ d (shell n) x‖ ≤ (1 / 2 : ℝ) ^ n := by
    intro d n hdn x
    have hsum_deriv : iteratedFDeriv ℝ d (shell n) x =
        ∑ j ∈ Finset.range (n + 1),
          iteratedFDeriv ℝ d (borelTerm (a j (n - j)) j (n - j) (ε n)) x :=
      iteratedFDeriv_fun_sum_apply fun j _ ↦
        contDiffAt_nat_of_infty (contDiff_borelTerm (a j (n - j)) j (n - j) (ε n)) d x
    rw [hsum_deriv]
    calc ‖∑ j ∈ Finset.range (n + 1),
            iteratedFDeriv ℝ d (borelTerm (a j (n - j)) j (n - j) (ε n)) x‖
        ≤ ∑ j ∈ Finset.range (n + 1),
            ‖iteratedFDeriv ℝ d (borelTerm (a j (n - j)) j (n - j) (ε n)) x‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (n + 1), ‖a j (n - j)‖ * M n * ε n := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          exact norm_iteratedFDeriv_borelTerm_le (a j (n - j)) j (n - j) (hε_pos n) (hε_le n)
            (by omega) (hM n d hdn.le j hjn) x
      _ = A n * M n * ε n := by simp [A, Finset.sum_mul]
      _ ≤ (1 / 2 : ℝ) ^ n := by
          rw [show ε n = (1 + (2 : ℝ) ^ n * A n * M n)⁻¹ from rfl, one_div, inv_pow,
            mul_inv_le_iff₀ (by linarith [hden_ge n])]
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          calc A n * M n = ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n * A n * M n) := by
                field_simp [h2pos.ne']
            _ ≤ ((2 : ℝ) ^ n)⁻¹ * (1 + (2 : ℝ) ^ n * A n * M n) := by gcongr; linarith
  have hsum_geom : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have htail_smooth : ∀ s : ℕ, ContDiff ℝ ∞ (fun x ↦ ∑' n : ℕ, shell (n + s) x) := fun s ↦ by
    refine contDiff_tsum_of_eventually (fun n ↦ hshell_smooth (n + s))
      (fun _ _ ↦ hsum_geom.comp_injective (add_left_injective s)) fun d _ ↦ ?_
    rw [Filter.eventually_cofinite]
    exact (Set.finite_le_nat d).subset fun n hn ↦ by
      by_contra hlt
      exact hn (hshell_bound d (n + s) (by have hlt' : d < n := not_le.mp hlt; omega))
  refine ⟨fun x ↦ ∑' n, shell n x, by simpa using htail_smooth 0, ?_, fun j k ↦ ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) fun x hx ↦ ?_
    by_contra hx2
    have hlt : 2 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx2
    have hzero : ∀ n, shell n x = 0 := fun n ↦ Finset.sum_eq_zero fun j _ ↦
      borelTerm_eq_zero_of_two_le_norm (a j (n - j)) j (n - j) (hε_pos n) (hε_le n) hlt.le
    exact hx (by simp [hzero])
  · let N : ℕ := j + k
    let tail : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ ∑' n : ℕ, shell (n + (N + 1)) x
    have hsplit : (fun x ↦ ∑' n, shell n x) =
        fun x ↦ (∑ n ∈ Finset.range (N + 1), shell n x) + tail x := funext fun x ↦ by
      have hsumm : Summable fun n ↦ shell n x := by
        refine Summable.of_norm_bounded_eventually hsum_geom ?_
        rw [Filter.eventually_cofinite]
        exact (Set.finite_le_nat 0).subset fun n hn ↦ by
          by_contra hlt; exact hn (by simpa using hshell_bound 0 n (not_le.mp hlt) x)
      exact (hsumm.sum_add_tsum_nat_add (N + 1)).symm
    have hshell_ev : ∀ n, shell n =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin 2))]
        fun x ↦ ∑ j' ∈ Finset.range (n + 1), borelPolyTerm (a j' (n - j')) j' (n - j') x :=
      fun n ↦ borel_eventuallyEq_sum (Finset.range (n + 1)) fun j' _ ↦
        borelTerm_eventuallyEq_poly (a j' (n - j')) j' (n - j') (hε_pos n)
    have hshell_zero : ∀ m n, m < n → iteratedFDeriv ℝ m (shell n) 0 = 0 := fun m n hmn ↦ by
      rw [((hshell_ev n).iteratedFDeriv ℝ m).eq_of_nhds,
        iteratedFDeriv_fun_sum_apply fun j' _ ↦
          contDiffAt_nat_of_infty (contDiff_borelPolyTerm _ _ _) m 0]
      refine Finset.sum_eq_zero fun j' hj' ↦ ?_
      have hj'n : j' ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj')
      have hmon : borelPolyTerm (a j' (n - j')) j' (n - j') =
          (a j' (n - j') / ((j' ! : ℂ) * ((n - j')! : ℂ))) •
            fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 : ℂ) ^ j' * (x 1 : ℂ) ^ (n - j') := by
        ext x; simp [borelPolyTerm, smul_eq_mul, mul_assoc]
      have hsm : ContDiff ℝ ∞
          (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 : ℂ) ^ j' * (x 1 : ℂ) ^ (n - j')) :=
        (contDiff_complexCoordPow 0 j').mul (contDiff_complexCoordPow 1 (n - j'))
      rw [hmon, iteratedFDeriv_const_smul_apply (contDiffAt_nat_of_infty hsm m 0),
        iteratedFDeriv_monomial_zero (by omega), smul_zero]
    have htail_deriv : iteratedFDeriv ℝ N tail 0 = 0 := by
      have hfd := iteratedFDeriv_tsum (f := fun n x ↦ shell (n + (N + 1)) x) (N := (N : ℕ∞))
        (v := fun _ n ↦ (1 / 2 : ℝ) ^ (n + (N + 1)))
        (fun n ↦ (hshell_smooth (n + (N + 1))).of_le (by simp))
        (fun _ _ ↦ hsum_geom.comp_injective (add_left_injective (N + 1)))
        (fun (d : ℕ) n x hd ↦ hshell_bound d (n + (N + 1))
          (by have hdN : d ≤ N := WithTop.coe_le_coe.mp hd; omega) x) (k := N) le_rfl
      rw [hfd]
      simp_rw [show ∀ n : ℕ, iteratedFDeriv ℝ N (fun x ↦ shell (n + (N + 1)) x) 0 = 0 from
        fun n ↦ hshell_zero N (n + (N + 1)) (by omega)]
      simp
    let Q : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦
      ∑ n ∈ Finset.range (N + 1), ∑ j' ∈ Finset.range (n + 1),
        borelPolyTerm (a j' (n - j')) j' (n - j') x
    have hQ_smooth : ContDiff ℝ ∞ Q := ContDiff.sum fun n _ ↦ ContDiff.sum fun j' _ ↦
      contDiff_borelPolyTerm _ _ _
    have hfin_ev : (fun x ↦ ∑ n ∈ Finset.range (N + 1), shell n x) =ᶠ[𝓝 0] Q :=
      borel_eventuallyEq_sum (Finset.range (N + 1)) fun n _ ↦ hshell_ev n
    have hf_ev : (fun x ↦ ∑' n, shell n x) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin 2))]
        fun x ↦ Q x + tail x := by
      rw [hsplit]; exact hfin_ev.add (Filter.EventuallyEq.refl _ tail)
    obtain ⟨r, hr0, hr⟩ := Metric.mem_nhds_iff.mp hf_ev
    have hslice_ev : (fun x₀ : ℝ ↦ iteratedDeriv k
        (fun x₁ : ℝ ↦ (∑' n, shell n (WithLp.toLp 2 ![x₀, x₁]))) 0) =ᶠ[𝓝 (0 : ℝ)]
        fun x₀ : ℝ ↦ iteratedDeriv k
          (fun x₁ : ℝ ↦ Q (WithLp.toLp 2 ![x₀, x₁]) + tail (WithLp.toLp 2 ![x₀, x₁])) 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hr0)] with x₀ hx₀
      refine Filter.EventuallyEq.iteratedDeriv_eq k ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hr0)] with x₁ hx₁
      have hnorm : ‖WithLp.toLp 2 ![x₀, x₁]‖ < r := by
        have h0 : |x₀| < r / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hx₀
        have h1 : |x₁| < r / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hx₁
        have hsq : ‖WithLp.toLp 2 ![x₀, x₁]‖ ^ 2 < r ^ 2 := by
          rw [norm_sq_euclid_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          nlinarith [abs_lt.mp h0, abs_lt.mp h1]
        exact (sq_lt_sq₀ (norm_nonneg _) hr0.le).mp hsq
      exact hr (by simpa [Metric.mem_ball, dist_zero_right] using hnorm)
    rw [hslice_ev.iteratedDeriv_eq j]
    have hsplit_k : (fun x₀ : ℝ ↦ iteratedDeriv k
        (fun x₁ : ℝ ↦ Q (WithLp.toLp 2 ![x₀, x₁]) + tail (WithLp.toLp 2 ![x₀, x₁])) 0) =
        (fun x₀ : ℝ ↦ iteratedDeriv k (fun x₁ : ℝ ↦ Q (WithLp.toLp 2 ![x₀, x₁])) 0) +
          (fun x₀ : ℝ ↦ iteratedDeriv k (fun x₁ : ℝ ↦ tail (WithLp.toLp 2 ![x₀, x₁])) 0) := by
      ext x₀
      have hmap : ContDiff ℝ ∞ (fun x₁ : ℝ ↦ WithLp.toLp 2 ![x₀, x₁]) :=
        contDiff_piLp' 2 fun i ↦ by fin_cases i <;> [exact contDiff_const; exact contDiff_id]
      exact iteratedDeriv_fun_add (contDiffAt_nat_of_infty (hQ_smooth.comp hmap) k 0)
        (contDiffAt_nat_of_infty ((htail_smooth (N + 1)).comp hmap) k 0)
    rw [hsplit_k, iteratedDeriv_add
      (contDiffAt_nat_of_infty (contDiff_iteratedDeriv_snd_slice hQ_smooth k) j 0)
      (contDiffAt_nat_of_infty (contDiff_iteratedDeriv_snd_slice (htail_smooth (N + 1)) k) j 0),
      iteratedDeriv_mixed_eq_zero_of_iteratedFDeriv_zero (htail_smooth (N + 1)) htail_deriv,
      add_zero]
    have hQ_inner : ∀ x₀ : ℝ,
        iteratedDeriv k (fun x₁ : ℝ ↦ Q (WithLp.toLp 2 ![x₀, x₁])) 0 =
          ∑ n ∈ Finset.range (N + 1), ∑ j' ∈ Finset.range (n + 1),
            (a j' (n - j') / ((j' ! : ℂ) * ((n - j')! : ℂ))) * (x₀ : ℂ) ^ j' *
              (if k = n - j' then ((n - j')! : ℂ) else 0) := fun x₀ ↦ by
      have hQ_eq : (fun x₁ : ℝ ↦ Q (WithLp.toLp 2 ![x₀, x₁])) = fun x₁ : ℝ ↦
          ∑ n ∈ Finset.range (N + 1), ∑ j' ∈ Finset.range (n + 1),
            (a j' (n - j') / ((j' ! : ℂ) * ((n - j')! : ℂ))) * (x₀ : ℂ) ^ j' *
              (x₁ : ℂ) ^ (n - j') := funext fun x₁ ↦ by
        simp [Q, borelPolyTerm]
      rw [hQ_eq, iteratedDeriv_fun_sum]
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [iteratedDeriv_fun_sum]
        · refine Finset.sum_congr rfl fun j' _ ↦ ?_
          rw [iteratedDeriv_const_mul_field, iteratedDeriv_complex_pow_zero]
        · intro j' _
          exact contDiffAt_nat_of_infty
            (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp contDiff_id).pow (n - j'))) k 0
      · intro n _
        exact contDiffAt_nat_of_infty (ContDiff.sum fun j' _ ↦
          contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp contDiff_id).pow (n - j'))) k 0
    simp_rw [hQ_inner]
    rw [iteratedDeriv_fun_sum]
    · calc ∑ n ∈ Finset.range (N + 1),
            iteratedDeriv j (fun x₀ : ℝ ↦ ∑ j' ∈ Finset.range (n + 1),
              (a j' (n - j') / ((j' ! : ℂ) * ((n - j')! : ℂ))) * (x₀ : ℂ) ^ j' *
                (if k = n - j' then ((n - j')! : ℂ) else 0)) 0
          = ∑ n ∈ Finset.range (N + 1), ∑ j' ∈ Finset.range (n + 1),
              (a j' (n - j') / ((j' ! : ℂ) * ((n - j')! : ℂ))) *
                (if j = j' then (j' ! : ℂ) else 0) *
                (if k = n - j' then ((n - j')! : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [iteratedDeriv_fun_sum]
            · refine Finset.sum_congr rfl fun j' _ ↦ ?_
              rw [iteratedDeriv_mul_const_field, iteratedDeriv_const_mul_field,
                iteratedDeriv_complex_pow_zero]
            · intro j' _
              exact contDiffAt_nat_of_infty ((contDiff_const.mul
                ((Complex.ofRealCLM.contDiff.comp contDiff_id).pow j')).mul contDiff_const) j 0
        _ = ∑ n ∈ Finset.range (N + 1), ∑ j' ∈ Finset.range (n + 1),
              if n = N ∧ j' = j then a j k else 0 := by
            refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun j' hj' ↦ ?_
            have hj'n : j' ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj')
            by_cases hcond : n = N ∧ j' = j
            · rcases hcond with ⟨hnN, hj'j⟩
              rw [hnN, hj'j]
              simp only [↓reduceIte, and_self, N, Nat.add_sub_cancel_left]
              field_simp [show (j ! : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero j,
                show (k ! : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero k]
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
              by_cases h1 : j = j' <;> by_cases h2 : k = n - j'
              · exfalso; exact hcond ⟨by omega, h1.symm⟩
              · simp [h2]
              · simp [h1]
              · simp [h1, h2]
        _ = a j k := by
            have hNmem : N ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_self N)
            have hjmem : j ∈ Finset.range (N + 1) :=
              Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right j k))
            rw [Finset.sum_eq_single N]
            · rw [Finset.sum_eq_single j]
              · simp
              · intro j' _ hj'ne; simp [hj'ne]
              · intro hjabs; exact absurd hjmem hjabs
            · intro n _ hnne
              exact Finset.sum_eq_zero fun j' _ ↦ by simp [hnne]
            · intro hNabs; exact absurd hNmem hNabs
    · intro n _
      exact contDiffAt_nat_of_infty (ContDiff.sum fun j' _ ↦ (contDiff_const.mul
        ((Complex.ofRealCLM.contDiff.comp contDiff_id).pow j')).mul contDiff_const) j 0

end ContDiff

end Borel2D

section TaylorJet2D

private noncomputable def partialFstC (v : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  fderiv ℝ v p ((1 : ℝ), (0 : ℝ))

private noncomputable def partialSndC (v : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  fderiv ℝ v p ((0 : ℝ), (1 : ℝ))

private lemma contDiff_partialFstC {v : ℝ × ℝ → ℂ} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (partialFstC v) :=
  (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).contDiff.comp
    ((contDiff_infty_iff_fderiv.mp hv).2)

private lemma contDiff_partialSndC {v : ℝ × ℝ → ℂ} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (partialSndC v) :=
  (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).contDiff.comp
    ((contDiff_infty_iff_fderiv.mp hv).2)

private lemma partialFstC_partialSndC_comm {v : ℝ × ℝ → ℂ} (hv : ContDiff ℝ ∞ v) :
    partialFstC (partialSndC v) = partialSndC (partialFstC v) := by
  ext p
  have hf' : DifferentiableAt ℝ (fderiv ℝ v) p :=
    ((contDiff_infty_iff_fderiv.mp hv).2.differentiable (by simp)) p
  have h1 : fderiv ℝ (partialSndC v) p =
      (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ v) p) :=
    ((ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp p hf'.hasFDerivAt).fderiv
  have h2 : fderiv ℝ (partialFstC v) p =
      (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).comp (fderiv ℝ (fderiv ℝ v) p) :=
    ((ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp p hf'.hasFDerivAt).fderiv
  simp only [partialFstC, partialSndC, h1, h2, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply]
  exact (hv.contDiffAt.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)

private lemma iterate_partialFstC_eq {v : ℝ × ℝ → ℂ} (hv : ContDiff ℝ ∞ v) (j : ℕ)
    (x₀ x₁ : ℝ) :
    partialFstC^[j] v (x₀, x₁) = iteratedDeriv j (fun s : ℝ ↦ v (s, x₁)) x₀ := by
  induction j generalizing v with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih (contDiff_partialFstC hv), iteratedDeriv_succ']
    congr 1; ext s
    have hc : HasDerivAt (fun t : ℝ ↦ (t, x₁)) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s x₁)
    exact ((hv.differentiable (by simp) (s, x₁)).hasFDerivAt.comp_hasDerivAt s hc).deriv.symm

private lemma iterate_partialSndC_eq {v : ℝ × ℝ → ℂ} (hv : ContDiff ℝ ∞ v) (k : ℕ)
    (x₀ x₁ : ℝ) :
    partialSndC^[k] v (x₀, x₁) = iteratedDeriv k (fun t : ℝ ↦ v (x₀, t)) x₁ := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (contDiff_partialSndC hv), iteratedDeriv_succ']
    congr 1; ext t
    have hc : HasDerivAt (fun s : ℝ ↦ (x₀, s)) (0, 1) t :=
      (hasDerivAt_const t x₀).prodMk (hasDerivAt_id t)
    exact ((hv.differentiable (by simp) (x₀, t)).hasFDerivAt.comp_hasDerivAt t hc).deriv.symm

private lemma contDiff_iterate_partialSndC {v : ℝ × ℝ → ℂ} (hv : ContDiff ℝ ∞ v) (k : ℕ) :
    ContDiff ℝ ∞ (partialSndC^[k] v) := by
  induction k generalizing v with
  | zero => exact hv
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (contDiff_partialSndC hv)

private lemma iterate_partialSndC_partialFstC_comm {v : ℝ × ℝ → ℂ} (hv : ContDiff ℝ ∞ v)
    (k : ℕ) : partialSndC^[k] (partialFstC v) = partialFstC (partialSndC^[k] v) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih hv,
      ← partialFstC_partialSndC_comm (contDiff_iterate_partialSndC hv k),
      ← Function.iterate_succ_apply' (f := partialSndC) (n := k)]

private lemma iterate_partialFstC_partialSndC_eq {v : ℝ × ℝ → ℂ} (hv : ContDiff ℝ ∞ v)
    (j k : ℕ) (x₀ x₁ : ℝ) :
    partialFstC^[j] (partialSndC^[k] v) (x₀, x₁) =
      iteratedDeriv j (fun s : ℝ ↦ iteratedDeriv k (fun t : ℝ ↦ v (s, t)) x₁) x₀ := by
  rw [iterate_partialFstC_eq (contDiff_iterate_partialSndC hv k) j x₀ x₁]
  congr 1; ext s
  exact iterate_partialSndC_eq hv k s x₁

private lemma iteratedDeriv_ray_eq_sum {v : ℝ × ℝ → ℂ} (hv : ContDiff ℝ ∞ v)
    (a b : ℝ) (r : ℕ) (q : ℝ) :
    iteratedDeriv r (fun s : ℝ ↦ v (s * a, s * b)) q =
      ∑ j ∈ Finset.range (r + 1), (r.choose j : ℂ) * (a : ℂ) ^ j * (b : ℂ) ^ (r - j) *
        partialFstC^[j] (partialSndC^[r - j] v) (q * a, q * b) := by
  induction r generalizing v with
  | zero => simp
  | succ r ih =>
    have hderiv_line : deriv (fun s : ℝ ↦ v (s * a, s * b)) =
        fun s : ℝ ↦ (a : ℂ) * partialFstC v (s * a, s * b) +
          (b : ℂ) * partialSndC v (s * a, s * b) := funext fun s ↦ by
      have hc : HasDerivAt (fun t : ℝ ↦ (t * a, t * b)) (a, b) s :=
        (hasDerivAt_mul_const a).prodMk (hasDerivAt_mul_const b)
      have hd :=
        ((hv.differentiable (by simp) (s * a, s * b)).hasFDerivAt.comp_hasDerivAt s hc).deriv
      have hab : (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      change deriv (v ∘ fun t : ℝ ↦ (t * a, t * b)) s = _
      rw [hd, hab, map_add, map_smul, map_smul]
      simp [partialFstC, partialSndC, Complex.real_smul]
    have hline_smooth : ∀ w : ℝ × ℝ → ℂ, ContDiff ℝ ∞ w →
        ContDiff ℝ ∞ (fun s : ℝ ↦ w (s * a, s * b)) := fun w hw ↦
      hw.comp ((contDiff_id.mul contDiff_const).prodMk (contDiff_id.mul contDiff_const))
    rw [iteratedDeriv_succ', hderiv_line, iteratedDeriv_fun_add
        (contDiffAt_nat_of_infty (contDiff_const.mul (hline_smooth _ (contDiff_partialFstC hv)))
          r q)
        (contDiffAt_nat_of_infty (contDiff_const.mul (hline_smooth _ (contDiff_partialSndC hv)))
          r q),
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
      ih (contDiff_partialFstC hv), ih (contDiff_partialSndC hv)]
    let term : ℕ → ℂ := fun j ↦ (a : ℂ) ^ j * (b : ℂ) ^ (r + 1 - j) *
      partialFstC^[j] (partialSndC^[r + 1 - j] v) (q * a, q * b)
    have hstep1 : (a : ℂ) * ∑ j ∈ Finset.range (r + 1), (r.choose j : ℂ) * (a : ℂ) ^ j *
        (b : ℂ) ^ (r - j) * partialFstC^[j] (partialSndC^[r - j] (partialFstC v))
          (q * a, q * b) =
        ∑ j ∈ Finset.range (r + 1), (r.choose j : ℂ) * term (j + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [iterate_partialSndC_partialFstC_comm hv, ← Function.iterate_succ_apply]
      simp only [term, Nat.succ_sub_succ, pow_succ']
      ring
    have hstep2 : (b : ℂ) * ∑ j ∈ Finset.range (r + 1), (r.choose j : ℂ) * (a : ℂ) ^ j *
        (b : ℂ) ^ (r - j) * partialFstC^[j] (partialSndC^[r - j] (partialSndC v))
          (q * a, q * b) =
        ∑ j ∈ Finset.range (r + 1), (r.choose j : ℂ) * term j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [← Function.iterate_succ_apply, show (r - j).succ = r + 1 - j by omega]
      simp only [term, show (b : ℂ) ^ (r + 1 - j) = (b : ℂ) * (b : ℂ) ^ (r - j) by
        rw [← pow_succ', show r - j + 1 = r + 1 - j by omega]]
      ring
    have hrhs : (∑ j ∈ Finset.range (r + 2), ((r + 1).choose j : ℂ) * (a : ℂ) ^ j *
          (b : ℂ) ^ (r + 1 - j) * partialFstC^[j] (partialSndC^[r + 1 - j] v) (q * a, q * b)) =
        ∑ j ∈ Finset.range (r + 2), ((r + 1).choose j : ℂ) * term j :=
      Finset.sum_congr rfl fun j _ ↦ by simp only [term]; ring
    rw [hstep1, hstep2]
    change _ = ∑ j ∈ Finset.range (r + 2), ((r + 1).choose j : ℂ) * (a : ℂ) ^ j *
      (b : ℂ) ^ (r + 1 - j) * partialFstC^[j] (partialSndC^[r + 1 - j] v) (q * a, q * b)
    rw [hrhs]
    rw [Finset.sum_range_succ' (f := fun j ↦ ((r + 1).choose j : ℂ) * term j),
      Finset.sum_range_succ (f := fun j ↦ (r.choose j : ℂ) * term (j + 1)),
      Finset.sum_range_succ' (f := fun j ↦ (r.choose j : ℂ) * term j)]
    have hsum_mid : (∑ j ∈ Finset.range r, (r.choose j : ℂ) * term (j + 1)) +
        ∑ j ∈ Finset.range r, (r.choose (j + 1) : ℂ) * term (j + 1) =
        ∑ j ∈ Finset.range r, ((r + 1).choose (j + 1) : ℂ) * term (j + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← add_mul, ← Nat.cast_add, Nat.choose_succ_succ]
    rw [Finset.sum_range_succ (f := fun j ↦ ((r + 1).choose (j + 1) : ℂ) * term (j + 1))]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul]
    linear_combination hsum_mid

private lemma iteratedDeriv_smul_zero_eq_iteratedFDeriv {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H] {f : E → H}
    (hf : ContDiff ℝ ∞ f) (r : ℕ) (x : E) :
    iteratedDeriv r (fun q : ℝ ↦ f (q • x)) 0 = iteratedFDeriv ℝ r f 0 (fun _ ↦ x) := by
  let g : ℝ →L[ℝ] E := (1 : ℝ →L[ℝ] ℝ).smulRight x
  have hcomp : (fun q : ℝ ↦ f (q • x)) = f ∘ g := rfl
  rw [hcomp, iteratedDeriv_eq_iteratedFDeriv, g.iteratedFDeriv_comp_right hf 0 (by simp)]
  simp [g]

private lemma mvPolynomial_eval_homogeneous_two (P : MvPolynomial (Fin 2) ℂ) (r : ℕ)
    (hP : P.IsHomogeneous r) (x : EuclideanSpace ℝ (Fin 2)) :
    MvPolynomial.eval (fun i ↦ (x i : ℂ)) P =
      ∑ j ∈ Finset.range (r + 1),
        P.coeff (Finsupp.single 0 j + Finsupp.single 1 (r - j)) *
          (x 0 : ℂ) ^ j * (x 1 : ℂ) ^ (r - j) := by
  rw [MvPolynomial.eval_eq']
  let fidx : ℕ → (Fin 2 →₀ ℕ) := fun j ↦ Finsupp.single 0 j + Finsupp.single 1 (r - j)
  let S : Finset (Fin 2 →₀ ℕ) := (Finset.range (r + 1)).image fidx
  have hsub : P.support ⊆ S := by
    intro d hd
    have hdeg := hP.degree_eq_sum_deg_support hd
    have hdsum : d 0 + d 1 = r := by
      have hfin : (∑ i : Fin 2, d i) = r := by
        rw [← Finset.sum_subset (Finset.subset_univ d.support)]
        · exact hdeg.symm
        · intro i _ hi; exact Finsupp.notMem_support_iff.mp hi
      simpa [Fin.sum_univ_two] using hfin
    refine Finset.mem_image.mpr ⟨d 0, Finset.mem_range.mpr (by omega), ?_⟩
    ext i
    fin_cases i <;> [simp [fidx]; (simp [fidx]; omega)]
  have hzero : ∀ d ∈ S, d ∉ P.support →
      P.coeff d * ∏ i : Fin 2, (x i : ℂ) ^ d i = 0 := fun d _ hd ↦ by
    simp [MvPolynomial.notMem_support_iff.mp hd]
  rw [Finset.sum_subset hsub hzero, Finset.sum_image]
  · refine Finset.sum_congr rfl fun j _ ↦ by simp [fidx, Fin.prod_univ_two, mul_assoc]
  · intro j₁ _ j₂ _ heq
    have h0 := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) heq
    simpa [fidx] using h0

end TaylorJet2D

namespace SchwartzMap

/-- **Two-dimensional Borel theorem in Schwartz space.** Every double sequence `a : ℕ → ℕ → ℂ` is
realized as the mixed partial derivatives at the origin of a compactly supported Schwartz function
`f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)`. -/
theorem exists_iteratedDeriv_zero_two (a : ℕ → ℕ → ℂ) :
    ∃ f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ),
      HasCompactSupport (f : EuclideanSpace ℝ (Fin 2) → ℂ) ∧
        ∀ j k : ℕ,
          iteratedDeriv j
            (fun x₀ : ℝ ↦ iteratedDeriv k (fun x₁ : ℝ ↦ f (WithLp.toLp 2 ![x₀, x₁])) 0) 0 =
            a j k := by
  obtain ⟨g, hg_smooth, hg_supp, hg_deriv⟩ :=
    ContDiff.exists_contDiff_hasCompactSupport_iteratedDeriv_zero_two a
  exact ⟨hg_supp.toSchwartzMap hg_smooth, hg_supp, hg_deriv⟩

/-- **Homogeneous-polynomial Taylor jet realization on `ℝ²`.** Given any sequence
`P : ℕ → MvPolynomial (Fin 2) ℂ` such that `P r` is homogeneous of degree `r` for each `r : ℕ`,
there exists a compactly supported Schwartz function `f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)` whose
`r`-th Taylor jet at `0` realizes `r ! • P r` both via `iteratedFDeriv ℝ r` and radially via
`iteratedDeriv r (fun q : ℝ ↦ f (q • x)) 0`. -/
theorem exists_taylor_jet_two (P : ℕ → MvPolynomial (Fin 2) ℂ)
    (hP : ∀ r : ℕ, (P r).IsHomogeneous r) :
    ∃ f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ),
      HasCompactSupport (f : EuclideanSpace ℝ (Fin 2) → ℂ) ∧
        (∀ (r : ℕ) (x : EuclideanSpace ℝ (Fin 2)),
          iteratedFDeriv ℝ r (f : EuclideanSpace ℝ (Fin 2) → ℂ) 0 (fun _ ↦ x) =
            (r ! : ℂ) • MvPolynomial.eval (fun i ↦ (x i : ℂ)) (P r)) ∧
        (∀ (r : ℕ) (x : EuclideanSpace ℝ (Fin 2)),
          iteratedDeriv r (fun q : ℝ ↦ f (q • x)) 0 =
            (r ! : ℂ) * MvPolynomial.eval (fun i ↦ (x i : ℂ)) (P r)) := by
  let a : ℕ → ℕ → ℂ := fun j k ↦
    (j ! * k ! : ℂ) * (P (j + k)).coeff (Finsupp.single 0 j + Finsupp.single 1 k)
  obtain ⟨f, hf_supp, hf_deriv⟩ := exists_iteratedDeriv_zero_two a
  have hrad : ∀ (r : ℕ) (x : EuclideanSpace ℝ (Fin 2)),
      iteratedDeriv r (fun q : ℝ ↦ f (q • x)) 0 =
        (r ! : ℂ) * MvPolynomial.eval (fun i ↦ (x i : ℂ)) (P r) := by
    intro r x
    let v : ℝ × ℝ → ℂ := fun p ↦ f (WithLp.toLp 2 ![p.1, p.2])
    have hv_smooth : ContDiff ℝ ∞ v :=
      (f.smooth ⊤).comp ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp
        (contDiff_pi' fun i ↦ by fin_cases i <;> [exact contDiff_fst; exact contDiff_snd]))
    have hline : (fun q : ℝ ↦ f (q • x)) = fun q : ℝ ↦ v (q * x 0, q * x 1) := by
      ext q; congr 1; ext i; fin_cases i <;> simp
    rw [hline, iteratedDeriv_ray_eq_sum hv_smooth (x 0) (x 1) r 0, zero_mul, zero_mul]
    simp_rw [iterate_partialFstC_partialSndC_eq hv_smooth]
    calc ∑ j ∈ Finset.range (r + 1), (r.choose j : ℂ) * (x 0 : ℂ) ^ j * (x 1 : ℂ) ^ (r - j) *
            iteratedDeriv j (fun s : ℝ ↦ iteratedDeriv (r - j) (fun t : ℝ ↦ v (s, t)) 0) 0
        = ∑ j ∈ Finset.range (r + 1), (r.choose j : ℂ) * (x 0 : ℂ) ^ j * (x 1 : ℂ) ^ (r - j) *
            a j (r - j) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hf_deriv j (r - j)]
      _ = ∑ j ∈ Finset.range (r + 1),
            (r ! : ℂ) * ((P r).coeff (Finsupp.single 0 j + Finsupp.single 1 (r - j)) *
              (x 0 : ℂ) ^ j * (x 1 : ℂ) ^ (r - j)) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hchoose : (r.choose j : ℂ) * ((j ! : ℂ) * ((r - j)! : ℂ)) = (r ! : ℂ) := by
            exact_mod_cast (by simpa [mul_assoc] using Nat.choose_mul_factorial_mul_factorial hjr)
          simp only [a, Nat.add_sub_of_le hjr]
          calc (r.choose j : ℂ) * (x 0 : ℂ) ^ j * (x 1 : ℂ) ^ (r - j) *
                ((j ! * (r - j)! : ℂ) * (P r).coeff (Finsupp.single 0 j + Finsupp.single 1 (r - j)))
              = ((r.choose j : ℂ) * ((j ! : ℂ) * ((r - j)! : ℂ))) *
                  ((P r).coeff (Finsupp.single 0 j + Finsupp.single 1 (r - j)) *
                    (x 0 : ℂ) ^ j * (x 1 : ℂ) ^ (r - j)) := by ring
            _ = (r ! : ℂ) * ((P r).coeff (Finsupp.single 0 j + Finsupp.single 1 (r - j)) *
                  (x 0 : ℂ) ^ j * (x 1 : ℂ) ^ (r - j)) := by rw [hchoose]
      _ = (r ! : ℂ) * MvPolynomial.eval (fun i ↦ (x i : ℂ)) (P r) := by
          rw [← Finset.mul_sum, mvPolynomial_eval_homogeneous_two (P r) r (hP r) x]
  refine ⟨f, hf_supp, fun r x ↦ ?_, hrad⟩
  rw [← iteratedDeriv_smul_zero_eq_iteratedFDeriv (f.smooth ⊤) r x, hrad r x, smul_eq_mul]

end SchwartzMap

/-! ### 2. Smooth and Schwartz Extension Across an Infinitely Flat Origin -/

namespace ContDiff

section ComplZeroFlat

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- **Smooth extension across an infinitely flat origin.** If `F : E → H` satisfies `F 0 = 0`,
`ContDiffOn ℝ ∞ F {x : E | x ≠ 0}`, and `‖iteratedFDeriv ℝ d F x‖ ≤ C * ‖x‖ ^ 2` on
`Metric.closedBall 0 1 \ {0}` for every `d : ℕ`, then `ContDiff ℝ ∞ F` and
`iteratedFDeriv ℝ d F 0 = 0` for all `d : ℕ`. -/
theorem contDiff_of_compl_zero_flat {F : E → H}
    (h0 : F 0 = 0) (hdiff : ContDiffOn ℝ ∞ F {x : E | x ≠ 0})
    (hflat : ∀ d : ℕ, ∃ C : ℝ,
      ∀ x ∈ Metric.closedBall (0 : E) 1 \ {0}, ‖iteratedFDeriv ℝ d F x‖ ≤ C * ‖x‖ ^ 2) :
    ContDiff ℝ ∞ F ∧ ∀ d : ℕ, iteratedFDeriv ℝ d F 0 = 0 := by
  classical
  let p : E → FormalMultilinearSeries ℝ E H := fun x m ↦
    if x = 0 then 0 else iteratedFDeriv ℝ m F x
  have hp : HasFTaylorSeriesUpTo ∞ F p := by
    rw [hasFTaylorSeriesUpTo_top_iff' le_rfl]
    refine ⟨fun x ↦ ?_, fun m x ↦ ?_⟩
    · by_cases hx : x = 0
      · subst hx; simp [p, h0]
      · simp [p, hx]
    · by_cases hx : x = 0
      · subst hx
        simp only [p, ↓reduceIte]
        rw [hasFDerivAt_iff_tendsto]
        obtain ⟨C, hC⟩ := hflat m
        have hbound : ∀ᶠ y in 𝓝 (0 : E),
            ‖‖y - 0‖⁻¹ * ‖(if y = 0 then (0 : E [×m]→L[ℝ] H) else iteratedFDeriv ℝ m F y) -
              0 - (0 : E →L[ℝ] E [×m]→L[ℝ] H) (y - 0)‖‖ ≤ max C 0 * ‖y‖ := by
          filter_upwards [Metric.ball_mem_nhds (0 : E) zero_lt_one] with y hy
          have hy1 : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
          by_cases hy0 : y = 0
          · subst hy0; simp
          · have hymem : y ∈ Metric.closedBall (0 : E) 1 \ {0} :=
              ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hy1.le, hy0⟩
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
      · have hf_at : ContDiffAt ℝ ∞ F x := hdiff.contDiffAt (isOpen_ne.mem_nhds hx)
        have hder : HasFDerivAt (iteratedFDeriv ℝ m F)
            ((iteratedFDeriv ℝ (m + 1) F x).curryLeft) x := by
          have hd := (hf_at.differentiableAt_iteratedFDeriv (m := m)
            (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m))).hasFDerivAt
          rw [fderiv_iteratedFDeriv] at hd
          exact hd
        have hev : (fun y ↦ p y m) =ᶠ[𝓝 x] iteratedFDeriv ℝ m F := by
          filter_upwards [isOpen_ne.mem_nhds hx] with y hy
          simp [p, hy]
        have hev_val : (p x (m + 1)).curryLeft = (iteratedFDeriv ℝ (m + 1) F x).curryLeft := by
          simp [p, hx]
        rw [hev_val]
        exact hder.congr_of_eventuallyEq hev
  exact ⟨hp.contDiff, fun d ↦ by simpa [p] using (hp.eq_iteratedFDeriv (m := d) (by simp) 0).symm⟩

end ComplZeroFlat

end ContDiff

namespace SchwartzMap

section OfContDiffOnComplZero

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Construct a Schwartz function `𝓢(E, H)` from a map `F : E → H` that vanishes at `0`, is `C^∞`
on `{x | x ≠ 0}`, satisfies quadratic flatness bounds near `0` at every derivative order, and decays
faster than any inverse power of `‖x‖` on `1 ≤ ‖x‖` at every derivative order. -/
noncomputable def ofContDiffOnComplZero {F : E → H}
    (h0 : F 0 = 0) (hdiff : ContDiffOn ℝ ∞ F {x : E | x ≠ 0})
    (hflat : ∀ d : ℕ, ∃ C : ℝ,
      ∀ x ∈ Metric.closedBall (0 : E) 1 \ {0}, ‖iteratedFDeriv ℝ d F x‖ ≤ C * ‖x‖ ^ 2)
    (hdecay : ∀ k d : ℕ, ∃ C : ℝ,
      ∀ x : E, 1 ≤ ‖x‖ → ‖x‖ ^ k * ‖iteratedFDeriv ℝ d F x‖ ≤ C) :
    𝓢(E, H) where
  toFun := F
  smooth' := (ContDiff.contDiff_of_compl_zero_flat h0 hdiff hflat).1
  decay' k d := by
    obtain ⟨C₁, hC₁⟩ := hflat d
    obtain ⟨C₂, hC₂⟩ := hdecay k d
    have h0deriv := (ContDiff.contDiff_of_compl_zero_flat h0 hdiff hflat).2 d
    refine ⟨max (max C₁ 0) C₂, fun x ↦ ?_⟩
    by_cases hx1 : 1 ≤ ‖x‖
    · exact (hC₂ x hx1).trans (le_max_right _ _)
    · have hxlt : ‖x‖ < 1 := not_le.mp hx1
      by_cases hx0 : x = 0
      · subst hx0
        simp only [h0deriv, norm_zero, mul_zero]
        exact le_trans (le_max_right C₁ 0) (le_max_left _ _)
      · have hxmem : x ∈ Metric.closedBall (0 : E) 1 \ {0} :=
          ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hxlt.le, hx0⟩
        have hpow_le : ‖x‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hxlt.le
        have hderiv_le : ‖iteratedFDeriv ℝ d F x‖ ≤ max C₁ 0 := by
          calc ‖iteratedFDeriv ℝ d F x‖
              ≤ C₁ * ‖x‖ ^ 2 := hC₁ x hxmem
            _ ≤ max C₁ 0 * 1 := mul_le_mul (le_max_left C₁ 0)
                  (by nlinarith [norm_nonneg x]) (sq_nonneg _) (le_max_right C₁ 0)
            _ = max C₁ 0 := mul_one _
        calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ d F x‖
            ≤ 1 * max C₁ 0 := mul_le_mul hpow_le hderiv_le (norm_nonneg _) zero_le_one
          _ = max C₁ 0 := one_mul _
          _ ≤ max (max C₁ 0) C₂ := le_max_left _ _

/-- Definitional unfolding of `SchwartzMap.ofContDiffOnComplZero`. -/
theorem ofContDiffOnComplZero_def {F : E → H}
    (h0 : F 0 = 0) (hdiff : ContDiffOn ℝ ∞ F {x : E | x ≠ 0})
    (hflat : ∀ d : ℕ, ∃ C : ℝ,
      ∀ x ∈ Metric.closedBall (0 : E) 1 \ {0}, ‖iteratedFDeriv ℝ d F x‖ ≤ C * ‖x‖ ^ 2)
    (hdecay : ∀ k d : ℕ, ∃ C : ℝ,
      ∀ x : E, 1 ≤ ‖x‖ → ‖x‖ ^ k * ‖iteratedFDeriv ℝ d F x‖ ≤ C) :
    (ofContDiffOnComplZero h0 hdiff hflat hdecay : E → H) = F := rfl

/-- Pointwise evaluation of `SchwartzMap.ofContDiffOnComplZero`. -/
@[simp, grind =]
theorem ofContDiffOnComplZero_apply {F : E → H}
    (h0 : F 0 = 0) (hdiff : ContDiffOn ℝ ∞ F {x : E | x ≠ 0})
    (hflat : ∀ d : ℕ, ∃ C : ℝ,
      ∀ x ∈ Metric.closedBall (0 : E) 1 \ {0}, ‖iteratedFDeriv ℝ d F x‖ ≤ C * ‖x‖ ^ 2)
    (hdecay : ∀ k d : ℕ, ∃ C : ℝ,
      ∀ x : E, 1 ≤ ‖x‖ → ‖x‖ ^ k * ‖iteratedFDeriv ℝ d F x‖ ≤ C) (x : E) :
    ofContDiffOnComplZero h0 hdiff hflat hdecay x = F x := rfl

end OfContDiffOnComplZero

end SchwartzMap

/-! ### 3. Nontrivial Positive and Negative Witnesses on `ℝ²` -/

section Witnesses

private lemma iteratedFDeriv_expNegInvGlue_zero (i : ℕ) :
    iteratedFDeriv ℝ i expNegInvGlue 0 = 0 := by
  rw [← norm_eq_zero, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hneg : ∀ t : ℝ, t < 0 → iteratedDeriv i expNegInvGlue t = 0 := fun t ht ↦ by
    have hev : expNegInvGlue =ᶠ[𝓝 t] 0 := by
      filter_upwards [gt_mem_nhds ht] with s hs
      exact expNegInvGlue.zero_of_nonpos hs.le
    rw [hev.iteratedDeriv_eq i]; simp
  have htend : Tendsto (fun k : ℕ ↦ iteratedDeriv i expNegInvGlue (-((k + 1 : ℕ) : ℝ)⁻¹))
      atTop (𝓝 (iteratedDeriv i expNegInvGlue 0)) := by
    refine ((expNegInvGlue.contDiff.continuous_iteratedDeriv i
      (WithTop.coe_le_coe.mpr le_top)).tendsto 0).comp ?_
    simpa using (tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))).neg
  have htend0 : Tendsto (fun k : ℕ ↦ iteratedDeriv i expNegInvGlue (-((k + 1 : ℕ) : ℝ)⁻¹))
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr' <| Filter.Eventually.of_forall fun k ↦
      (hneg _ (neg_lt_zero.mpr (inv_pos.mpr (by positivity)))).symm
  rw [tendsto_nhds_unique htend htend0, norm_zero]

private lemma iteratedFDeriv_norm_sq_eq_zero {k : ℕ} (hk : 3 ≤ k) :
    iteratedFDeriv ℝ k (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) 0 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [← norm_eq_zero, ← norm_iteratedFDeriv_iteratedFDeriv]
  have h3 : iteratedFDeriv ℝ 3 (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) = 0 := by
    funext x
    rw [Pi.zero_apply, ← norm_eq_zero]
    have h1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) =
        fun y ↦ 2 • innerSL ℝ y := funext fun y ↦ by rw [fderiv_norm_sq]; rfl
    have h2 : fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)) =
        fun _ ↦ 2 • (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ]
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := funext fun y ↦ by
      rw [h1]; exact (2 • (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).fderiv
    rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, h2,
      iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
  rw [h3]
  simp

private lemma iteratedFDeriv_flat_norm_sq_bound {G : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hG : ContDiff ℝ ∞ G) (hG0 : ∀ i : ℕ, iteratedFDeriv ℝ i G 0 = 0) (d : ℕ) :
    ∃ C : ℝ, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {0},
      ‖iteratedFDeriv ℝ d G x‖ ≤ C * ‖x‖ ^ 2 := by
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).exists_bound_of_continuousOn
      (hG.continuous_iteratedFDeriv (m := d + 2) (by simp)).norm.continuousOn
  refine ⟨max M₀ 0, fun x hx ↦ ?_⟩
  have hbound := TauCeti.norm_iteratedFDeriv_sub_le_of_iteratedFDeriv_eq_zero
    (f := G) (k := d + 1) (s := Metric.closedBall 0 1) (M := max M₀ 0) (x := 0)
    (fun y _ ↦ hG.contDiffAt.of_le (by simp)) (convex_closedBall 0 1)
    (Metric.mem_closedBall_self zero_le_one)
    (fun y hy ↦ (by simpa [Real.norm_eq_abs, abs_norm] using hM₀ y hy :
      ‖iteratedFDeriv ℝ (d + 2) G y‖ ≤ M₀).trans (le_max_left _ _))
    (fun i _ _ ↦ hG0 i) 1 (by omega) x hx.1
  simpa [hG0 d] using hbound

namespace ContDiff

/-- Positive witness for `ContDiff.contDiff_of_compl_zero_flat` on `EuclideanSpace ℝ (Fin 2)`:
`x ↦ Complex.ofReal (Real.exp (-‖x‖⁻¹ ^ 2))` for `x ≠ 0` and `0` at `x = 0`. -/
noncomputable def flatExpNormSq (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  if x = 0 then 0 else Complex.ofReal (Real.exp (-‖x‖⁻¹ ^ 2))

/-- Definitional unfolding of `ContDiff.flatExpNormSq`. -/
theorem flatExpNormSq_def (x : EuclideanSpace ℝ (Fin 2)) :
    flatExpNormSq x = if x = 0 then 0 else Complex.ofReal (Real.exp (-‖x‖⁻¹ ^ 2)) := rfl

@[simp, grind =]
theorem flatExpNormSq_zero : flatExpNormSq 0 = 0 := by
  simp [flatExpNormSq]

@[simp, grind =]
theorem flatExpNormSq_apply_of_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    flatExpNormSq x = Complex.ofReal (Real.exp (-‖x‖⁻¹ ^ 2)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- `ContDiff.flatExpNormSq` agrees everywhere with `Complex.ofReal (expNegInvGlue (‖x‖ ^ 2))`. -/
theorem flatExpNormSq_eq_expNegInvGlue (x : EuclideanSpace ℝ (Fin 2)) :
    flatExpNormSq x = Complex.ofReal (expNegInvGlue (‖x‖ ^ 2)) := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    rw [flatExpNormSq_apply_of_ne_zero hx, expNegInvGlue,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hpos), inv_pow]

/-- `ContDiff.flatExpNormSq` is `C^∞` on `{x | x ≠ 0}`. -/
theorem contDiffOn_flatExpNormSq_compl_zero :
    ContDiffOn ℝ ∞ flatExpNormSq {x : EuclideanSpace ℝ (Fin 2) | x ≠ 0} :=
  ((Complex.ofRealCLM.contDiff.comp (expNegInvGlue.contDiff.comp
    (contDiff_norm_sq ℝ))).contDiffOn).congr fun x _ ↦ flatExpNormSq_eq_expNegInvGlue x

/-- `ContDiff.flatExpNormSq` satisfies the quadratic origin-flatness bound at every order. -/
theorem flatExpNormSq_flat (d : ℕ) :
    ∃ C : ℝ, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {0},
      ‖iteratedFDeriv ℝ d flatExpNormSq x‖ ≤ C * ‖x‖ ^ 2 := by
  have heq : flatExpNormSq = Complex.ofRealCLM ∘ (expNegInvGlue ∘ fun x ↦ ‖x‖ ^ 2) :=
    funext flatExpNormSq_eq_expNegInvGlue
  have hG_smooth : ContDiff ℝ ∞ flatExpNormSq := by
    rw [heq]
    exact Complex.ofRealCLM.contDiff.comp (expNegInvGlue.contDiff.comp (contDiff_norm_sq ℝ))
  have hG0 : ∀ i : ℕ, iteratedFDeriv ℝ i flatExpNormSq 0 = 0 := fun i ↦ by
    let D : ℝ := 1 + ‖fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) 0‖ +
      ‖iteratedFDeriv ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) 0‖
    have hD1 : 1 ≤ D := by
      have hn1 : 0 ≤ ‖fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) 0‖ := norm_nonneg _
      have hn2 : 0 ≤ ‖iteratedFDeriv ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) 0‖ :=
        norm_nonneg _
      linarith
    have hD_bound : ∀ k, 1 ≤ k → k ≤ i →
        ‖iteratedFDeriv ℝ k (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) 0‖ ≤ D ^ k := by
      intro k hk1 _
      rcases eq_or_ne k 1 with rfl | hkne1
      · simp only [pow_one, norm_iteratedFDeriv_one]
        linarith [norm_nonneg (iteratedFDeriv ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) 0)]
      · rcases eq_or_ne k 2 with rfl | hkne2
        · have hle : ‖iteratedFDeriv ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) 0‖ ≤ D := by
            linarith [norm_nonneg (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) 0)]
          exact hle.trans (by nlinarith)
        · rw [iteratedFDeriv_norm_sq_eq_zero (by omega), norm_zero]
          exact pow_nonneg (by linarith) _
    have hcomp0 : iteratedFDeriv ℝ i (expNegInvGlue ∘ fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2)
        0 = 0 := by
      rw [← norm_eq_zero]
      refine le_antisymm ?_ (norm_nonneg _)
      simpa using norm_iteratedFDeriv_comp_le (g := expNegInvGlue)
        (f := fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) expNegInvGlue.contDiff
        (contDiff_norm_sq ℝ) le_rfl 0 (C := 0) (D := D)
        (fun j _ ↦ by simp [iteratedFDeriv_expNegInvGlue_zero j]) hD_bound
    rw [heq, Complex.ofRealCLM.iteratedFDeriv_comp_left
      (contDiffAt_nat_of_infty (expNegInvGlue.contDiff.comp (contDiff_norm_sq ℝ)) i 0) le_rfl,
      hcomp0]
    ext; simp
  exact iteratedFDeriv_flat_norm_sq_bound hG_smooth hG0 d

/-- `ContDiff.flatExpNormSq` extends smoothly across `0` with all iterated derivatives vanishing
at `0`, and is nontrivial at `(1, 0)`. -/
theorem contDiff_flatExpNormSq :
    ContDiff ℝ ∞ flatExpNormSq ∧ (∀ d : ℕ, iteratedFDeriv ℝ d flatExpNormSq 0 = 0) ∧
      flatExpNormSq (EuclideanSpace.single 0 1) ≠ 0 := by
  obtain ⟨hs, hz⟩ := contDiff_of_compl_zero_flat flatExpNormSq_zero
    contDiffOn_flatExpNormSq_compl_zero flatExpNormSq_flat
  refine ⟨hs, hz, ?_⟩
  have hne : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ≠ 0 := by
    intro h; have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp at h0
  rw [flatExpNormSq_apply_of_ne_zero hne]
  simp

/-- Negative witness (punctured-domain smoothness without flatness): `x ↦ (‖x‖ : ℂ)` on
`EuclideanSpace ℝ (Fin 2)` vanishes at `0` and is `C^∞` on `{x | x ≠ 0}`, yet fails to be `C^1`. -/
theorem contDiffOn_norm_complex_compl_zero :
    (‖(0 : EuclideanSpace ℝ (Fin 2))‖ : ℂ) = 0 ∧
      ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (‖x‖ : ℂ)) {x | x ≠ 0} := by
  refine ⟨by simp, IsOpen.contDiffOn_iff isOpen_ne |>.mpr fun _ hx ↦ ?_⟩
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_norm ℝ hx)

/-- `x ↦ (‖x‖ : ℂ)` on `EuclideanSpace ℝ (Fin 2)` is not `C^1` (hence not `C^∞`). -/
theorem not_contDiff_one_norm_complex :
    ¬ ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (‖x‖ : ℂ)) := by
  intro h
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hray : DifferentiableAt ℝ (fun t : ℝ ↦ (‖t • e₀‖ : ℂ)) 0 :=
    ((h.differentiable one_ne_zero).comp (differentiable_id.smul_const e₀)).differentiableAt
  have hre : DifferentiableAt ℝ (fun t : ℝ ↦ Complex.re (‖t • e₀‖ : ℂ)) 0 :=
    Complex.reCLM.differentiableAt.comp 0 hray
  have habs : (fun t : ℝ ↦ Complex.re (‖t • e₀‖ : ℂ)) = _root_.abs := funext fun t ↦ by
    simp [norm_smul, Real.norm_eq_abs, e₀]
  rw [habs] at hre
  exact not_differentiableAt_abs_zero hre

/-- `x ↦ (‖x‖ : ℂ)` on `EuclideanSpace ℝ (Fin 2)` fails the quadratic flatness bound at `d = 0`. -/
theorem not_flat_norm_complex :
    ¬ (∀ d : ℕ, ∃ C : ℝ, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {0},
      ‖iteratedFDeriv ℝ d (fun x : EuclideanSpace ℝ (Fin 2) ↦ (‖x‖ : ℂ)) x‖ ≤ C * ‖x‖ ^ 2) := by
  intro h
  obtain ⟨C, hC⟩ := h 0
  let r : ℝ := (max C 1 + 2)⁻¹
  have hrpos : 0 < r := inv_pos.mpr (by linarith [le_max_right C 1])
  have hrlt : r < 1 := inv_lt_one_of_one_lt₀ (by linarith [le_max_right C 1])
  let x : EuclideanSpace ℝ (Fin 2) := r • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hxnorm : ‖x‖ = r := by simp [x, norm_smul, Real.norm_of_nonneg hrpos.le]
  have hxne : x ≠ 0 := by intro hx0; rw [hx0, norm_zero] at hxnorm; linarith
  have hxmem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {0} :=
    ⟨by simpa [Metric.mem_closedBall, dist_zero_right, hxnorm] using hrlt.le, hxne⟩
  have hle : r ≤ C * r ^ 2 := by
    have h0 := hC x hxmem
    simpa [norm_iteratedFDeriv_zero, Complex.norm_real, Real.norm_of_nonneg hrpos.le,
      hxnorm] using h0
  have hC_lt : max C 1 * r < 1 := by
    rw [show r = (max C 1 + 2)⁻¹ from rfl, ← div_eq_mul_inv,
      div_lt_one (by linarith [le_max_right C 1])]
    linarith
  have hC_le : C * r ^ 2 ≤ (max C 1 * r) * r := by
    have h1 : C * r ≤ max C 1 * r := mul_le_mul_of_nonneg_right (le_max_left C 1) hrpos.le
    calc C * r ^ 2 = (C * r) * r := by ring
      _ ≤ (max C 1 * r) * r := mul_le_mul_of_nonneg_right h1 hrpos.le
  nlinarith

end ContDiff

namespace SchwartzMap

/-- Compactly supported infinitely flat smooth profile on `EuclideanSpace ℝ (Fin 2)`:
`x ↦ Complex.ofReal (Real.exp (-‖x‖⁻¹ ^ 2) * Real.smoothTransition (2 - ‖x‖ ^ 2))` for `x ≠ 0`,
and `0` at `0`. -/
noncomputable def flatExpCutoff (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  if x = 0 then 0 else Complex.ofReal (Real.exp (-‖x‖⁻¹ ^ 2) * Real.smoothTransition (2 - ‖x‖ ^ 2))

/-- Definitional unfolding of `SchwartzMap.flatExpCutoff`. -/
theorem flatExpCutoff_def (x : EuclideanSpace ℝ (Fin 2)) :
    flatExpCutoff x =
      if x = 0 then 0
      else Complex.ofReal (Real.exp (-‖x‖⁻¹ ^ 2) * Real.smoothTransition (2 - ‖x‖ ^ 2)) := rfl

@[simp, grind =]
theorem flatExpCutoff_zero : flatExpCutoff 0 = 0 := by
  simp [flatExpCutoff]

@[simp, grind =]
theorem flatExpCutoff_apply_of_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    flatExpCutoff x =
      Complex.ofReal (Real.exp (-‖x‖⁻¹ ^ 2) * Real.smoothTransition (2 - ‖x‖ ^ 2)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hx

private lemma flatExpCutoff_eq_prod (x : EuclideanSpace ℝ (Fin 2)) :
    flatExpCutoff x =
      ContDiff.flatExpNormSq x * Complex.ofReal (Real.smoothTransition (2 - ‖x‖ ^ 2)) := by
  by_cases hx : x = 0
  · subst hx; simp
  · simp [flatExpCutoff_apply_of_ne_zero hx, ContDiff.flatExpNormSq_apply_of_ne_zero hx,
      Complex.ofReal_mul]

private lemma contDiff_flatExpCutoff_aux : ContDiff ℝ ∞ flatExpCutoff := by
  have hcut : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Complex.ofReal (Real.smoothTransition (2 - ‖x‖ ^ 2))) :=
    Complex.ofRealCLM.contDiff.comp
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ)))
  rw [show flatExpCutoff = fun x ↦ ContDiff.flatExpNormSq x *
      Complex.ofReal (Real.smoothTransition (2 - ‖x‖ ^ 2)) from funext flatExpCutoff_eq_prod]
  exact ContDiff.contDiff_flatExpNormSq.1.mul hcut

/-- `flatExpCutoff` is globally `C^∞` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_flatExpCutoff : ContDiff ℝ ∞ flatExpCutoff :=
  contDiff_flatExpCutoff_aux

/-- Positive witness for `SchwartzMap.ofContDiffOnComplZero`: `flatExpCutoff` defines a nonzero
Schwartz function on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def flatExpCutoffSchwartz : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
  ofContDiffOnComplZero flatExpCutoff_zero
    contDiff_flatExpCutoff.contDiffOn
    (fun d ↦ by
      have heq : flatExpCutoff =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin 2))] ContDiff.flatExpNormSq := by
        filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one] with x hx
        have hx1 : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
        have hst : Real.smoothTransition (2 - ‖x‖ ^ 2) = 1 :=
          Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg x])
        simp [flatExpCutoff_eq_prod, hst]
      have h0 : ∀ i : ℕ, iteratedFDeriv ℝ i flatExpCutoff 0 = 0 := fun i ↦ by
        rw [(heq.iteratedFDeriv ℝ i).eq_of_nhds]
        exact ContDiff.contDiff_flatExpNormSq.2.1 i
      exact iteratedFDeriv_flat_norm_sq_bound contDiff_flatExpCutoff h0 d)
    (fun k d ↦ by
      obtain ⟨M₀, hM₀⟩ :=
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).exists_bound_of_continuousOn
          ((continuous_norm.pow k).mul
            (contDiff_flatExpCutoff.continuous_iteratedFDeriv (m := d) (by simp)).norm).continuousOn
      refine ⟨max M₀ 0, fun x _ ↦ ?_⟩
      by_cases hx2 : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2
      · exact (by simpa [Real.norm_eq_abs, abs_norm] using hM₀ x hx2 :
          ‖x‖ ^ k * ‖iteratedFDeriv ℝ d flatExpCutoff x‖ ≤ M₀).trans (le_max_left _ _)
      · have hgt : 2 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx2
        have hev : flatExpCutoff =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
          have hnonpos : 2 - ‖y‖ ^ 2 ≤ 0 := by nlinarith
          simp [flatExpCutoff_eq_prod, Real.smoothTransition.zero_of_nonpos hnonpos]
        rw [(hev.iteratedFDeriv ℝ d).eq_of_nhds]
        simp [le_max_right M₀ 0])

/-- `SchwartzMap.flatExpCutoffSchwartz` is nontrivial at `(1, 0)`. -/
theorem flatExpCutoffSchwartz_apply_unit_ne_zero :
    flatExpCutoffSchwartz (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ≠ 0 := by
  have hne : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ≠ 0 := by
    intro h; have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp at h0
  rw [flatExpCutoffSchwartz, ofContDiffOnComplZero_apply, flatExpCutoff_apply_of_ne_zero hne]
  simp

/-- Negative witness (flat smooth extension without rapid decay): `ContDiff.flatExpNormSq` is `C^∞`
and infinitely flat at `0`, yet does not lie in `𝓢(EuclideanSpace ℝ (Fin 2), ℂ)`. -/
theorem not_exists_schwartzMap_flatExpNormSq :
    ¬ ∃ f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ),
      (f : EuclideanSpace ℝ (Fin 2) → ℂ) = ContDiff.flatExpNormSq := by
  rintro ⟨f, hf⟩
  obtain ⟨C, _, hC⟩ := f.decay 1 0
  have he0_norm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_euclid_two]
    simp
  have htend : Tendsto (fun n : ℕ ↦ ‖f (((n + 1 : ℕ) : ℝ) • EuclideanSpace.single (0 : Fin 2) 1)‖)
      atTop (𝓝 0) := by
    have hbd : ∀ n : ℕ, ‖f (((n + 1 : ℕ) : ℝ) • EuclideanSpace.single (0 : Fin 2) 1)‖ ≤
        C / ((n + 1 : ℕ) : ℝ) := fun n ↦ by
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hx := hC (((n + 1 : ℕ) : ℝ) • EuclideanSpace.single (0 : Fin 2) 1)
      rw [norm_iteratedFDeriv_zero, norm_smul, Real.norm_of_nonneg hpos.le,
        he0_norm, mul_one, pow_one] at hx
      exact (le_div_iff₀' hpos).mpr hx
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd
      (tendsto_const_div_atTop_nhds_zero_nat C |>.comp (tendsto_add_atTop_nat 1))
  have hlim : Tendsto (fun n : ℕ ↦ ‖f (((n + 1 : ℕ) : ℝ) • EuclideanSpace.single (0 : Fin 2) 1)‖)
      atTop (𝓝 1) := by
    have heq : (fun n : ℕ ↦ ‖f (((n + 1 : ℕ) : ℝ) • EuclideanSpace.single (0 : Fin 2) 1)‖) =
        fun n : ℕ ↦ Real.exp (-(((n + 1 : ℕ) : ℝ)⁻¹ ^ 2)) := by
      ext n
      rw [congrFun hf]
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hne : (((n + 1 : ℕ) : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ≠ 0 := by
        intro h
        have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
        simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Fin.isValue, ↓reduceIte,
          mul_one, PiLp.zero_apply] at h0
        linarith
      rw [ContDiff.flatExpNormSq_apply_of_ne_zero hne, norm_smul, Real.norm_of_nonneg hpos.le,
        he0_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [heq]
    have hinv : Tendsto (fun n : ℕ ↦ -((((n + 1 : ℕ) : ℝ)⁻¹) ^ 2)) atTop (𝓝 (0 : ℝ)) := by
      have ht : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa using (ht.pow 2).neg
    simpa only [Function.comp_def, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp hinv
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique htend hlim
  exact zero_ne_one h01

/-- Positive non-vacuity witness for `SchwartzMap.exists_taylor_jet_two`: realizing the degree-2
homogeneous polynomial `X 0 * X 1` yields a nonzero compactly supported Schwartz function. -/
theorem exists_taylor_jet_two_nontrivial_witness :
    ∃ f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ),
      HasCompactSupport (f : EuclideanSpace ℝ (Fin 2) → ℂ) ∧
        iteratedFDeriv ℝ 2 (f : EuclideanSpace ℝ (Fin 2) → ℂ) 0
          (fun _ ↦ WithLp.toLp 2 ![1, 1]) = 2 ∧
        f ≠ 0 := by
  let P : ℕ → MvPolynomial (Fin 2) ℂ := fun r ↦
    if r = 2 then MvPolynomial.X 0 * MvPolynomial.X 1 else 0
  have hP : ∀ r : ℕ, (P r).IsHomogeneous r := fun r ↦ by
    by_cases hr : r = 2
    · subst hr
      simpa [P] using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).mul
        (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2))
    · simp [P, hr, MvPolynomial.isHomogeneous_zero]
  obtain ⟨f, hf_supp, hf_jet, _⟩ := exists_taylor_jet_two P hP
  refine ⟨f, hf_supp, ?_, ?_⟩
  · simpa [P] using hf_jet 2 (WithLp.toLp 2 ![1, 1])
  · intro hf0
    have h2 := hf_jet 2 (WithLp.toLp 2 ![1, 1])
    rw [hf0] at h2
    simp [P] at h2

end SchwartzMap

end Witnesses
