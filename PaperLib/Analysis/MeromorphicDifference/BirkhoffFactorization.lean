/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MeromorphicDifference.BirkhoffReduction
public import PaperLib.Analysis.MeromorphicDifference.DiskApproximation
import PaperLib.Analysis.Complex.RationalApproximation
import PaperLib.Analysis.MeromorphicDifference.CartanSplitting
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Birkhoff Factorization and Punctured-Plane Matrix Approximation

This module proves the Birkhoff–Grothendieck factorization theorem for invertible holomorphic
matrix functions on an annulus `{w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂}` and deduces punctured-plane
`GL_m`-approximation on compact subannuli.

## Main results

* `TauCeti.RiemannSurface.MeromorphicFunction.exists_birkhoff_factorization_on_annulus`:
  Any holomorphic pointwise-invertible matrix function `G` on `{w | r₁ < ‖w‖ ∧ ‖w‖ < r₂}` factors
  as `G w = Gm w⁻¹ * diagonal (fun j ↦ w ^ k j) * Gp w` with `Gp` holomorphic and invertible on
  `ball 0 r₂` and `Gm` holomorphic and invertible on `ball 0 r₁⁻¹`.
* `TauCeti.RiemannSurface.MeromorphicFunction.exists_puncturedPlane_isUnit_approx_on_annulus`:
  Any holomorphic pointwise-invertible matrix function on `{w | r₁ < ‖w‖ ∧ ‖w‖ < r₂}` can be
  uniformly approximated on `{w | s₁ ≤ ‖w‖ ∧ ‖w‖ ≤ s₂}` (`r₁ < s₁ ≤ s₂ < r₂`) by a matrix
  function holomorphic and invertible on `{0}ᶜ`.
-/

public section

open scoped Matrix Matrix.Norms.Operator Topology Polynomial
open Bornology Complex Filter Metric Set

namespace TauCeti.RiemannSurface.MeromorphicFunction

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-! ### Private Runge, cutoff, and reciprocal-polynomial helpers -/

private noncomputable def entryEvalCLM {m : ℕ} (i j : Fin m) : Matrix (Fin m) (Fin m) ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun A ↦ by
      change ‖A i j‖ ≤ 1 * ‖A‖
      rw [one_mul]
      exact Matrix.norm_apply_le_linfty_opNorm A i j)

private lemma mem_rationalSubalgebraWithPoles_singleton_zero_exists_poly {g : ℂ → ℂ}
    (hg : g ∈ Complex.rationalSubalgebraWithPoles {(0 : ℂ)}) :
    ∃ (P : ℂ[X]) (d : ℕ), ∀ w : ℂ, w ≠ 0 → g w = (w ^ d)⁻¹ * P.eval w := by
  rw [Complex.rationalSubalgebraWithPoles_def] at hg
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hg
  · rintro f (⟨Q, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨Q, 0, fun w _ ↦ by simp⟩
    · simp only [mem_singleton_iff] at hp
      subst hp
      exact ⟨1, 1, fun w _ ↦ by simp⟩
  · intro c
    exact ⟨Polynomial.C c, 0, fun w _ ↦ by simp⟩
  · rintro x y _ _ ⟨P₁, d₁, h₁⟩ ⟨P₂, d₂, h₂⟩
    refine ⟨Polynomial.X ^ d₂ * P₁ + Polynomial.X ^ d₁ * P₂, d₁ + d₂, fun w hw ↦ ?_⟩
    simp only [Pi.add_apply, h₁ w hw, h₂ w hw, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X]
    field_simp [hw]
    ring
  · rintro x y _ _ ⟨P₁, d₁, h₁⟩ ⟨P₂, d₂, h₂⟩
    refine ⟨P₁ * P₂, d₁ + d₂, fun w hw ↦ ?_⟩
    simp only [Pi.mul_apply, h₁ w hw, h₂ w hw, Polynomial.eval_mul, pow_add, mul_inv]
    ring

private lemma annulus_filledHull_meet_zero {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) :
    let K : Set ℂ := {w : ℂ | t₁ ≤ ‖w‖ ∧ ‖w‖ ≤ t₂}
    ∀ x ∈ TauCeti.filledHull K \ K, (connectedComponentIn Kᶜ x ∩ {(0 : ℂ)}).Nonempty := by
  intro K x hx
  have hx_bdd : IsBounded (connectedComponentIn Kᶜ x) := TauCeti.mem_filledHull_iff.mp hx.1
  have hx_notK : x ∉ K := hx.2
  have hlt : ‖x‖ < t₁ := by
    by_contra hge
    push Not at hge
    have hgt : t₂ < ‖x‖ := lt_of_not_ge fun hle ↦ hx_notK ⟨hge, hle⟩
    have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le ht₁ hge
    let ray : Set ℂ := (fun t : ℝ ↦ (t : ℂ) * x) '' Ici (1 : ℝ)
    have hray_conn : IsPreconnected ray :=
      isPreconnected_Ici.image _ (Complex.continuous_ofReal.mul continuous_const).continuousOn
    have hray_sub : ray ⊆ Kᶜ := by
      rintro _ ⟨t, ht1, rfl⟩ hmem
      have ht1' : 1 ≤ t := ht1
      have hnorm : ‖(t : ℂ) * x‖ = t * ‖x‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans ht1')]
      have h1 : ‖x‖ ≤ t * ‖x‖ := by nlinarith
      linarith [hmem.2]
    have hx_ray : x ∈ ray := ⟨1, le_rfl, by simp⟩
    have hray_comp : ray ⊆ connectedComponentIn Kᶜ x :=
      hray_conn.subset_connectedComponentIn hx_ray hray_sub
    obtain ⟨C, hC⟩ := (hx_bdd.subset hray_comp).subset_closedBall (0 : ℂ)
    let t : ℝ := max 1 ((max C 0) / ‖x‖ + 1)
    have ht1 : 1 ≤ t := le_max_left _ _
    have hmem : (t : ℂ) * x ∈ closedBall (0 : ℂ) C := hC ⟨t, ht1, rfl⟩
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans ht1)] at hmem
    have ht2 : (max C 0) / ‖x‖ + 1 ≤ t := le_max_right _ _
    have hmul : max C 0 + ‖x‖ ≤ t * ‖x‖ := by
      calc max C 0 + ‖x‖ = ((max C 0) / ‖x‖ + 1) * ‖x‖ := by field_simp [ne_of_gt hx_pos]
        _ ≤ t * ‖x‖ := mul_le_mul_of_nonneg_right ht2 hx_pos.le
    linarith [le_max_left C 0]
  have hball_sub : ball (0 : ℂ) t₁ ⊆ Kᶜ := fun w hw hmem ↦ by
    rw [mem_ball_zero_iff] at hw
    linarith [hmem.1]
  have hball_conn : IsPreconnected (ball (0 : ℂ) t₁) :=
    (convex_ball (0 : ℂ) t₁).isPreconnected
  have hx_ball : x ∈ ball (0 : ℂ) t₁ := by simpa [mem_ball_zero_iff] using hlt
  have h0_ball : (0 : ℂ) ∈ ball (0 : ℂ) t₁ := mem_ball_self ht₁
  exact ⟨0, hball_conn.subset_connectedComponentIn hx_ball hball_sub h0_ball, rfl⟩

private lemma exists_radial_cutoff_on_annulus {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht : t₁ < t₂) :
    let U₁ : Set ℂ := ball (0 : ℂ) t₂
    let U₂ : Set ℂ := {w : ℂ | t₁ < ‖w‖}
    ∃ (χ : ℂ → ℝ) (Md : ℝ),
      ContDiff ℝ 2 χ ∧
      (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧
      (∀ z ∈ U₁ \ U₂, χ =ᶠ[𝓝 z] 1) ∧
      (∀ z ∈ U₂ \ U₁, χ =ᶠ[𝓝 z] 0) ∧
      0 ≤ Md ∧
      (∀ z, ‖fderiv ℝ χ z‖ ≤ Md) ∧
      (∀ z ∈ U₁ ∩ U₂, fderiv ℝ χ z ≠ 0 → z ∈ closedBall (0 : ℂ) t₂) := by
  intro U₁ U₂
  let a : ℝ := (2 * t₁ + t₂) / 3
  let b : ℝ := (t₁ + 2 * t₂) / 3
  have ha1 : t₁ < a := by dsimp only [a]; linarith
  have hab : a < b := by dsimp only [a, b]; linarith
  have hb2 : b < t₂ := by dsimp only [b]; linarith
  have ha_pos : 0 < a := ht₁.trans ha1
  have hba_pos : 0 < b ^ 2 - a ^ 2 := by nlinarith
  let φ : ℂ → ℝ := fun w ↦ (b ^ 2 - (w.re ^ 2 + w.im ^ 2)) / (b ^ 2 - a ^ 2)
  let χ : ℂ → ℝ := fun w ↦ Real.smoothTransition (φ w)
  have hφ_cd : ContDiff ℝ 2 φ := by
    have hre : ContDiff ℝ 2 (fun w : ℂ ↦ w.re) := Complex.reCLM.contDiff
    have him : ContDiff ℝ 2 (fun w : ℂ ↦ w.im) := Complex.imCLM.contDiff
    exact (contDiff_const.sub ((hre.pow 2).add (him.pow 2))).div_const _
  have hχ_cd : ContDiff ℝ 2 χ := Real.smoothTransition.contDiff.comp hφ_cd
  have hχ_one_ball : ∀ w ∈ ball (0 : ℂ) a, χ w = 1 := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw
    have hnorm2 : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hle : 1 ≤ φ w := by
      dsimp only [φ]
      rw [one_le_div hba_pos, hnorm2]
      nlinarith [norm_nonneg w]
    exact Real.smoothTransition.one_of_one_le hle
  have hχ_zero_out : ∀ w : ℂ, b < ‖w‖ → χ w = 0 := fun w hw ↦ by
    have hnorm2 : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hle : φ w ≤ 0 := by
      dsimp only [φ]
      exact div_nonpos_of_nonpos_of_nonneg
        (by rw [hnorm2]; nlinarith [ha_pos.trans hab]) hba_pos.le
    exact Real.smoothTransition.zero_of_nonpos hle
  have hfd_cpt : HasCompactSupport (fderiv ℝ χ) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) t₂) ?_
    intro z hz
    rw [Function.mem_support] at hz
    by_contra hnot
    rw [mem_closedBall_zero_iff, not_le] at hnot
    have hev : χ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
      filter_upwards
        [(isOpen_lt continuous_const continuous_norm).mem_nhds (hb2.trans hnot)] with w hw
      exact hχ_zero_out w hw
    exact hz (by rw [hev.fderiv_eq]; exact (hasFDerivAt_const (0 : ℝ) z).fderiv)
  have hfd_cont : Continuous (fderiv ℝ χ) := hχ_cd.continuous_fderiv (by norm_num)
  obtain ⟨C, hC⟩ := hfd_cont.norm.bounded_above_of_compact_support
    (hfd_cpt.comp_left norm_zero)
  refine ⟨χ, max 0 C, hχ_cd,
    fun z ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    ?_, ?_, le_max_left _ _, fun z ↦ ?_, ?_⟩
  · intro z hz
    have hz_le : ‖z‖ ≤ t₁ := not_lt.mp hz.2
    have hmem : z ∈ ball (0 : ℂ) a := by rw [mem_ball_zero_iff]; linarith
    filter_upwards [isOpen_ball.mem_nhds hmem] with w hw
    exact hχ_one_ball w hw
  · intro z hz
    have hz_ge : t₂ ≤ ‖z‖ := not_lt.mp (by simpa [U₁, mem_ball_zero_iff] using hz.2)
    have hopen : IsOpen {w : ℂ | b < ‖w‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [hopen.mem_nhds (hb2.trans_le hz_ge)] with w hw
    exact hχ_zero_out w hw
  · have hCz : ‖fderiv ℝ χ z‖ ≤ C := by
      simpa [Real.norm_of_nonneg (norm_nonneg _)] using hC z
    exact hCz.trans (le_max_right _ _)
  · intro z hz _
    exact ball_subset_closedBall hz.1

private lemma revPoly_eval_inv (d : ℕ) (P : ℂ[X]) (hdeg : P.natDegree ≤ d) :
    let R : ℂ[X] := ∑ k ∈ Finset.range (d + 1),
      Polynomial.C (P.coeff k) * Polynomial.X ^ (d - k)
    ∀ ζ : ℂ, ζ ≠ 0 → R.eval ζ = ζ ^ d * P.eval ζ⁻¹ := by
  intro R ζ hζ
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
  dsimp only [R]
  rw [← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  have hpow : ζ ^ d = ζ ^ (d - k) * ζ ^ k := by rw [← pow_add, Nat.sub_add_cancel hkd]
  calc P.coeff k * ζ ^ (d - k)
      = P.coeff k * (ζ ^ (d - k) * (ζ ^ k * (ζ⁻¹) ^ k)) := by
          rw [← mul_pow, mul_inv_cancel₀ hζ, one_pow, mul_one]
    _ = ζ ^ d * (P.coeff k * (ζ⁻¹) ^ k) := by rw [hpow]; ring

/-! ### Main Birkhoff factorization and punctured-plane approximation theorems -/

/-- **Birkhoff–Grothendieck factorization on an annulus**: any holomorphic pointwise-invertible
matrix function `G` on `{w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂}` factors as
`G w = Gm w⁻¹ * diagonal (fun j ↦ w ^ k j) * Gp w` with `Gp` holomorphic and invertible on
`ball 0 r₂` and `Gm` holomorphic and invertible on `ball 0 r₁⁻¹`. -/
theorem exists_birkhoff_factorization_on_annulus {m : ℕ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {G : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hG_diff : DifferentiableOn ℂ G {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂})
    (hG_unit : ∀ w, r₁ < ‖w‖ → ‖w‖ < r₂ → IsUnit (G w)) :
    ∃ (k : Fin m → ℤ) (Gp Gm : ℂ → Matrix (Fin m) (Fin m) ℂ),
      DifferentiableOn ℂ Gp (ball (0 : ℂ) r₂) ∧
      (∀ w ∈ ball (0 : ℂ) r₂, IsUnit (Gp w)) ∧
      DifferentiableOn ℂ Gm (ball (0 : ℂ) r₁⁻¹) ∧
      (∀ ζ ∈ ball (0 : ℂ) r₁⁻¹, IsUnit (Gm ζ)) ∧
      (∀ w, r₁ < ‖w‖ → ‖w‖ < r₂ →
        G w = Gm w⁻¹ * Matrix.diagonal (fun j ↦ w ^ (k j)) * Gp w) := by
  classical
  let A : Set ℂ := {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂}
  have hA_open : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  let t₁ : ℝ := (2 * r₁ + r₂) / 3
  let t₂ : ℝ := (r₁ + 2 * r₂) / 3
  have hrt₁ : r₁ < t₁ := by dsimp only [t₁]; linarith
  have ht₁_pos : 0 < t₁ := hr₁.trans hrt₁
  have ht₁₂ : t₁ < t₂ := by dsimp only [t₁, t₂]; linarith
  have ht₂r : t₂ < r₂ := by dsimp only [t₂]; linarith
  have ht₂_pos : 0 < t₂ := ht₁_pos.trans ht₁₂
  let U₁ : Set ℂ := ball (0 : ℂ) t₂
  let U₂ : Set ℂ := {w : ℂ | t₁ < ‖w‖}
  let K : Set ℂ := {w : ℂ | t₁ ≤ ‖w‖ ∧ ‖w‖ ≤ t₂}
  have hU₁_open : IsOpen U₁ := isOpen_ball
  have hU₂_open : IsOpen U₂ := isOpen_lt continuous_const continuous_norm
  have hK_cpt : IsCompact K := by
    have heq : K = closedBall (0 : ℂ) t₂ ∩ {w : ℂ | t₁ ≤ ‖w‖} := by
      ext w; simp [K, and_comm]
    rw [heq]
    exact (isCompact_closedBall (0 : ℂ) t₂).inter_right
      (isClosed_le continuous_const continuous_norm)
  have hKA : K ⊆ A := fun w hw ↦ ⟨hrt₁.trans_le hw.1, hw.2.trans_lt ht₂r⟩
  have hU12_K : U₁ ∩ U₂ ⊆ K := fun w hw ↦
    ⟨hw.2.le, (mem_ball_zero_iff.mp hw.1).le⟩
  obtain ⟨χ, Md, hχ_cd, hχ_bd, hχ_one, hχ_zero, hMd, hχ_deriv, hχ_supp⟩ :=
    exists_radial_cutoff_on_annulus ht₁_pos ht₁₂
  have hC_ge : 1 ≤ additiveSplitConst t₂ Md := one_le_additiveSplitConst ht₂_pos hMd
  let δ : ℝ := (8 * additiveSplitConst t₂ Md)⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr (by linarith)
  have hGinv_cont : ContinuousOn (fun w ↦ (G w)⁻¹) K :=
    (continuousOn_matrix_inv hG_diff.continuousOn fun w hw ↦ hG_unit w hw.1 hw.2).mono hKA
  obtain ⟨M0, hM0⟩ := hK_cpt.exists_bound_of_continuousOn hGinv_cont
  let M_inv : ℝ := max M0 1
  have hMinv_pos : 0 < M_inv := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hGinv_le : ∀ w ∈ K, ‖(G w)⁻¹‖ ≤ M_inv := fun w hw ↦
    (hM0 w hw).trans (le_max_left _ _)
  let η : ℝ := δ / (M_inv * ((m : ℝ) + 1))
  have hη_pos : 0 < η := div_pos hδ_pos (mul_pos hMinv_pos (by positivity))
  have hex_poly : ∀ i j : Fin m, ∃ (P : ℂ[X]) (d : ℕ),
      ∀ w ∈ K, ‖G w i j - (w ^ d)⁻¹ * P.eval w‖ < η := fun i j ↦ by
    obtain ⟨r, hr_mem, hr_lt⟩ := Complex.runge_rational_approx (P := {(0 : ℂ)}) hK_cpt
      hA_open hKA (differentiableOn_matrix_iff.mp hG_diff i j)
      (annulus_filledHull_meet_zero ht₁_pos) hη_pos
    have hr_mem0 : r ∈ Complex.rationalSubalgebraWithPoles {(0 : ℂ)} := by
      have h0notK : (0 : ℂ) ∉ K := fun h ↦ by linarith [h.1, norm_zero (E := ℂ)]
      have hsub : ({(0 : ℂ)} : Set ℂ) \ K = {(0 : ℂ)} := by
        ext z
        simp only [Set.mem_sdiff, mem_singleton_iff, and_iff_left_iff_imp]
        rintro rfl
        exact h0notK
      rwa [hsub] at hr_mem
    obtain ⟨P, d, hP⟩ := mem_rationalSubalgebraWithPoles_singleton_zero_exists_poly hr_mem0
    refine ⟨P, d, fun w hw ↦ ?_⟩
    have hw0 : w ≠ 0 := norm_pos_iff.mp (ht₁_pos.trans_le hw.1)
    rw [← hP w hw0]
    exact hr_lt w hw
  choose P d hP_lt using hex_poly
  let D : ℕ := (Finset.univ : Finset (Fin m × Fin m)).sup fun p ↦ d p.1 p.2
  let Q : Matrix (Fin m) (Fin m) ℂ[X] :=
    Matrix.of fun i j ↦ Polynomial.X ^ (D - d i j) * P i j
  let R : ℂ → Matrix (Fin m) (Fin m) ℂ := fun w ↦
    (w ^ D)⁻¹ • Matrix.of fun i j ↦ (Q i j).eval w
  have hR_entry : ∀ w : ℂ, w ≠ 0 → ∀ i j : Fin m,
      R w i j = (w ^ d i j)⁻¹ * (P i j).eval w := by
    intro w hw i j
    have hle : d i j ≤ D :=
      Finset.le_sup (f := fun p : Fin m × Fin m ↦ d p.1 p.2) (Finset.mem_univ (i, j))
    simp only [R, Q, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X]
    have hpow : w ^ D = w ^ (d i j) * w ^ (D - d i j) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [hpow, mul_inv]
    field_simp [hw]
  have hRG_norm : ∀ w ∈ K, ‖R w - G w‖ ≤ δ / M_inv := fun w hw ↦ by
    have hw0 : w ≠ 0 := norm_pos_iff.mp (ht₁_pos.trans_le hw.1)
    have hle := matrix_norm_le_of_entry_le hη_pos.le (A := R w - G w) fun i j ↦ by
      change ‖R w i j - G w i j‖ ≤ η
      rw [hR_entry w hw0 i j, norm_sub_rev]
      exact (hP_lt i j w hw).le
    calc ‖R w - G w‖ ≤ (m : ℝ) * η := hle
      _ ≤ ((m : ℝ) + 1) * η := by nlinarith [hη_pos]
      _ = δ / M_inv := by dsimp only [η]; field_simp [ne_of_gt hMinv_pos]
  have hR_diff : DifferentiableOn ℂ R U₂ := by
    refine differentiableOn_matrix_iff.mpr fun i j ↦ ?_
    have heq : (fun w ↦ R w i j) = fun w ↦ (w ^ D)⁻¹ * (Q i j).eval w := funext fun _ ↦ rfl
    rw [heq]
    have hinv_d : DifferentiableOn ℂ (fun w : ℂ ↦ (w ^ D)⁻¹) U₂ := fun w hw ↦
      ((differentiableAt_id.pow D).inv
        (pow_ne_zero D (norm_pos_iff.mp (ht₁_pos.trans hw)))).differentiableWithinAt
    exact hinv_d.mul (Q i j).differentiable.differentiableOn
  let F : ℂ → Matrix (Fin m) (Fin m) ℂ := fun w ↦ (G w)⁻¹ * R w
  have hF_diff : DifferentiableOn ℂ F (U₁ ∩ U₂) :=
    (differentiableOn_matrix_inv (hG_diff.mono (hU12_K.trans hKA))
      (fun w hw ↦ hG_unit w (hKA (hU12_K hw)).1 (hKA (hU12_K hw)).2)).mul
      (hR_diff.mono inter_subset_right)
  have hF_close : ∀ w ∈ U₁ ∩ U₂, ‖F w - 1‖ ≤ (8 * additiveSplitConst t₂ Md)⁻¹ :=
    fun w hw ↦ by
    have hGu := hG_unit w (hKA (hU12_K hw)).1 (hKA (hU12_K hw)).2
    have hmul : (G w)⁻¹ * G w = 1 :=
      Matrix.nonsing_inv_mul (G w) ((Matrix.isUnit_iff_isUnit_det _).mp hGu)
    have hdiff : F w - 1 = (G w)⁻¹ * (R w - G w) := by
      dsimp only [F]; rw [mul_sub, hmul]
    rw [hdiff]
    calc ‖(G w)⁻¹ * (R w - G w)‖ ≤ ‖(G w)⁻¹‖ * ‖R w - G w‖ := norm_mul_le _ _
      _ ≤ M_inv * (δ / M_inv) :=
          mul_le_mul (hGinv_le w (hU12_K hw)) (hRG_norm w (hU12_K hw))
            (norm_nonneg _) hMinv_pos.le
      _ = δ := by field_simp [ne_of_gt hMinv_pos]
  obtain ⟨H₁, H₂, hH₁_d, hH₂_d, hH₁_u, hH₂_u, hCartan, hH₂_inf⟩ :=
    exists_cartan_splitting_of_cutoff hU₁_open hU₂_open hχ_cd hχ_bd hχ_one hχ_zero
      hMd ht₂_pos hχ_deriv hχ_supp hF_diff hF_close
  have hU12_cob : ∀ᶠ w in cobounded ℂ, w ∉ U₁ ∩ U₂ := by
    have hmem : (ball (0 : ℂ) t₂)ᶜ ∈ cobounded ℂ :=
      Bornology.isBounded_def.mp (isBounded_ball (x := (0 : ℂ)) (r := t₂))
    filter_upwards [hmem] with w hw h12
    exact hw h12.1
  have hU₂_cob : U₂ ∈ cobounded ℂ := by
    have hmem : (closedBall (0 : ℂ) t₁)ᶜ ∈ cobounded ℂ :=
      Bornology.isBounded_def.mp (isBounded_closedBall (x := (0 : ℂ)) (r := t₁))
    filter_upwards [hmem] with w hw
    exact not_le.mp fun hle ↦ hw (mem_closedBall_zero_iff.mpr hle)
  have hH₂_lim : Tendsto H₂ (cobounded ℂ) (𝓝 1) := hH₂_inf hU12_cob hU₂_cob
  let M : ℂ → Matrix (Fin m) (Fin m) ℂ := fun w ↦ R w * H₂ w
  let N : ℂ → Matrix (Fin m) (Fin m) ℂ := fun w ↦ (H₁ w)⁻¹
  have hM_d : DifferentiableOn ℂ M U₂ := hR_diff.mul hH₂_d
  have hN_d : DifferentiableOn ℂ N U₁ := differentiableOn_matrix_inv hH₁_d hH₁_u
  have hN_u : ∀ w ∈ U₁, IsUnit (N w) := fun w hw ↦ by
    have hd := (Matrix.isUnit_iff_isUnit_det _).mp (hH₁_u w hw)
    exact Units.isUnit
      ⟨(H₁ w)⁻¹, H₁ w, Matrix.nonsing_inv_mul _ hd, Matrix.mul_nonsing_inv _ hd⟩
  have hfac : ∀ w ∈ U₁ ∩ U₂, G w = M w * N w := fun w hw ↦ by
    have hGu := (Matrix.isUnit_iff_isUnit_det _).mp
      (hG_unit w (hKA (hU12_K hw)).1 (hKA (hU12_K hw)).2)
    have hH1u := (Matrix.isUnit_iff_isUnit_det _).mp (hH₁_u w hw.1)
    have hH2u := (Matrix.isUnit_iff_isUnit_det _).mp (hH₂_u w hw.2)
    have h1 : R w = G w * (H₁ w * (H₂ w)⁻¹) := by
      calc R w = (G w * (G w)⁻¹) * R w := by rw [Matrix.mul_nonsing_inv _ hGu, Matrix.one_mul]
        _ = G w * F w := by dsimp only [F]; simp only [Matrix.mul_assoc]
        _ = G w * (H₁ w * (H₂ w)⁻¹) := by rw [hCartan w hw]
    dsimp only [M, N]
    calc G w = G w * (H₁ w * (H₁ w)⁻¹) := by rw [Matrix.mul_nonsing_inv _ hH1u, Matrix.mul_one]
      _ = G w * (H₁ w * ((H₂ w)⁻¹ * H₂ w) * (H₁ w)⁻¹) := by
          rw [Matrix.nonsing_inv_mul _ hH2u, Matrix.mul_one]
      _ = (G w * (H₁ w * (H₂ w)⁻¹)) * H₂ w * (H₁ w)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = R w * H₂ w * (H₁ w)⁻¹ := by rw [← h1]
  let q : ℂ[X] := Q.det
  let u : ℂ → ℂ := fun w ↦ ((w ^ D)⁻¹) ^ m * (H₂ w).det
  have hdet_M : ∀ w ∈ U₂, (M w).det = u w * q.eval w := fun w _ ↦ by
    have hQev : (Matrix.of fun i j ↦ (Q i j).eval w) = (Polynomial.evalRingHom w).mapMatrix Q := rfl
    dsimp only [M, R, u, q]
    rw [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, hQev,
      ← RingHom.map_det (Polynomial.evalRingHom w) Q]
    simp only [Polynomial.coe_evalRingHom]
    ring
  have hu_c : ContinuousOn u U₂ := by
    have h1 : ContinuousOn (fun w : ℂ ↦ ((w ^ D)⁻¹) ^ m) U₂ := fun w hw ↦
      (((continuousAt_id.pow D).inv₀
        (pow_ne_zero D (norm_pos_iff.mp (ht₁_pos.trans hw)))).pow m).continuousWithinAt
    exact h1.mul (differentiableOn_matrix_det hH₂_d).continuousOn
  have hu_ne : ∀ w ∈ U₂, u w ≠ 0 := fun w hw ↦
    mul_ne_zero
      (pow_ne_zero m (inv_ne_zero (pow_ne_zero D (norm_pos_iff.mp (ht₁_pos.trans hw)))))
      ((Matrix.isUnit_iff_isUnit_det _).mp (hH₂_u w hw)).ne_zero
  have hq_ne : q ≠ 0 := by
    let w₀ : ℂ := ((t₁ + t₂) / 2 : ℝ)
    have hw₀1 : w₀ ∈ U₁ := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have hw₀2 : w₀ ∈ U₂ := by
      change t₁ < ‖w₀‖
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have hGu0 := hG_unit w₀ (hKA (hU12_K ⟨hw₀1, hw₀2⟩)).1 (hKA (hU12_K ⟨hw₀1, hw₀2⟩)).2
    have hdetM0 : (M w₀).det ≠ 0 := by
      have hG0 := ((Matrix.isUnit_iff_isUnit_det _).mp hGu0).ne_zero
      rw [hfac w₀ ⟨hw₀1, hw₀2⟩, Matrix.det_mul] at hG0
      exact left_ne_zero_of_mul hG0
    intro h0
    rw [hdet_M w₀ hw₀2, h0, Polynomial.eval_zero, mul_zero] at hdetM0
    exact hdetM0 rfl
  let d₀ : ℕ :=
    (Finset.univ : Finset (Fin m × Fin m)).sup fun p ↦ (Q p.1 p.2).natDegree
  let R_inf : ℂ → Matrix (Fin m) (Fin m) ℂ := fun ζ ↦
    (ζ ^ D) • Matrix.of fun i j ↦
      (∑ k ∈ Finset.range (d₀ + 1),
        Polynomial.C ((Q i j).coeff k) * Polynomial.X ^ (d₀ - k)).eval ζ
  have hRinf_d : DifferentiableOn ℂ R_inf (ball (0 : ℂ) t₁⁻¹) := by
    refine ((differentiableOn_id :
      DifferentiableOn ℂ (fun ζ : ℂ ↦ ζ) (ball (0 : ℂ) t₁⁻¹)).pow D).smul ?_
    exact differentiableOn_matrix_iff.mpr fun i j ↦ (Polynomial.differentiable _).differentiableOn
  have hRinf_eq : ∀ ζ : ℂ, ζ ≠ 0 → R_inf ζ = ζ ^ d₀ • R ζ⁻¹ := fun ζ hζ ↦ by
    ext i j
    have hdeg : (Q i j).natDegree ≤ d₀ :=
      Finset.le_sup (f := fun p : Fin m × Fin m ↦ (Q p.1 p.2).natDegree)
        (Finset.mem_univ (i, j))
    simp only [R_inf, R, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [revPoly_eval_inv d₀ (Q i j) hdeg ζ hζ, inv_pow, inv_inv]
    ring
  let H₂_inf : ℂ → Matrix (Fin m) (Fin m) ℂ := fun ζ ↦ if ζ = 0 then 1 else H₂ ζ⁻¹
  have hH₂inf_d : DifferentiableOn ℂ H₂_inf (ball (0 : ℂ) t₁⁻¹) := by
    have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) t₁⁻¹ := mem_ball_self (inv_pos.mpr ht₁_pos)
    refine differentiableOn_matrix_iff.mpr fun i j ↦ ?_
    rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (isOpen_ball.mem_nhds h0_mem)]
    refine ⟨?_, ?_⟩
    · have hmaps : MapsTo Inv.inv (ball (0 : ℂ) t₁⁻¹ \ {0}) U₂ := fun ζ hζ ↦ by
        change t₁ < ‖ζ⁻¹‖
        rw [norm_inv]
        have hlt : ‖ζ‖ < t₁⁻¹ := by simpa [mem_ball_zero_iff] using hζ.1
        simpa [inv_inv] using inv_strictAnti₀ (norm_pos_iff.mpr hζ.2) hlt
      have hcomp := differentiableOn_matrix_comp_inv hH₂_d
        (fun _ (hζ : _ ∈ ball (0 : ℂ) t₁⁻¹ \ {0}) ↦ hζ.2) hmaps
      exact (differentiableOn_matrix_iff.mp hcomp i j).congr fun ζ hζ ↦ by
        have hne : ζ ≠ 0 := hζ.2
        dsimp only [H₂_inf]
        rw [ite_eq_right hne]
    · have hlim_mat : Tendsto (fun ζ : ℂ ↦ H₂ ζ⁻¹) (𝓝[≠] (0 : ℂ)) (𝓝 1) :=
        hH₂_lim.comp tendsto_inv₀_nhdsNE_zero
      have hlim_ij : Tendsto (fun ζ : ℂ ↦ H₂ ζ⁻¹ i j) (𝓝[≠] (0 : ℂ))
          (𝓝 ((1 : Matrix (Fin m) (Fin m) ℂ) i j)) :=
        ((entryEvalCLM i j).continuous.tendsto 1).comp hlim_mat
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      rw [Metric.tendsto_nhds] at hlim_ij
      have hev := hlim_ij ε hε
      rw [eventually_nhdsWithin_iff] at hev
      filter_upwards [hev] with ζ hζ
      by_cases h0 : ζ = 0
      · subst h0; simpa [H₂_inf] using hε
      · simpa [H₂_inf, h0] using hζ h0
  let M_inf : ℂ → Matrix (Fin m) (Fin m) ℂ := fun ζ ↦ R_inf ζ * H₂_inf ζ
  have hMinf_d : DifferentiableOn ℂ M_inf (ball (0 : ℂ) t₁⁻¹) := hRinf_d.mul hH₂inf_d
  have hMinf_eq : ∀ ζ ∈ ball (0 : ℂ) t₁⁻¹ \ {0}, M_inf ζ = ζ ^ d₀ • M ζ⁻¹ := fun ζ hζ ↦ by
    have hne : ζ ≠ 0 := hζ.2
    dsimp only [M_inf, M, H₂_inf]
    rw [ite_eq_right hne, hRinf_eq ζ hne, Matrix.smul_mul]
  obtain ⟨M', N', M_inf', hM'_d, hM'_u, hN'_d, hN'_u, hfac', hMinf'_d, hMinf'_eq⟩ :=
    exists_zero_free_factorization_on_annulus ht₁_pos ht₁₂
      (fun w hw ↦ hG_unit w (hKA (hU12_K hw)).1 (hKA (hU12_K hw)).2)
      d₀ q.natDegree q hq_ne le_rfl M N M_inf u hM_d hN_d hN_u hfac hu_c hu_ne hdet_M
      hMinf_d hMinf_eq
  obtain ⟨k, Gp₀, Gm₀, hGp₀_d, hGp₀_u, hGm₀_d, hGm₀_u, hfac₀⟩ :=
    exists_grothendieck_reduction_at_zero ht₁_pos ht₁₂ hM'_d hM'_u hN'_d hN'_u hfac'
      hMinf'_d hMinf'_eq
  obtain ⟨Gp, Gm, hGp_d, hGp_u, hGm_d, hGm_u, hfac_full⟩ :=
    extend_birkhoff_factorization_on_annulus hr₁ hrt₁ ht₁₂ ht₂r hG_diff hG_unit
      hGp₀_d hGp₀_u hGm₀_d hGm₀_u hfac₀
  exact ⟨k, Gp, Gm, hGp_d, hGp_u, hGm_d, hGm_u, hfac_full⟩

/-- **Punctured-plane `GL_m` approximation on an annulus**: any holomorphic pointwise-invertible
matrix function `G` on `{w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂}` can be uniformly approximated on the compact
subannulus `{w : ℂ | s₁ ≤ ‖w‖ ∧ ‖w‖ ≤ s₂}` (`r₁ < s₁ ≤ s₂ < r₂`) by a matrix function `H`
holomorphic and pointwise invertible on `{0}ᶜ`. -/
theorem exists_puncturedPlane_isUnit_approx_on_annulus {m : ℕ} {r₁ s₁ s₂ r₂ ε : ℝ}
    (hr₁ : 0 < r₁) (hs₁ : r₁ < s₁) (hs : s₁ ≤ s₂) (hs₂ : s₂ < r₂) (hε : 0 < ε)
    {G : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hG_diff : DifferentiableOn ℂ G {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂})
    (hG_unit : ∀ w, r₁ < ‖w‖ → ‖w‖ < r₂ → IsUnit (G w)) :
    ∃ H : ℂ → Matrix (Fin m) (Fin m) ℂ,
      DifferentiableOn ℂ H ({(0 : ℂ)}ᶜ) ∧
      (∀ w : ℂ, w ≠ 0 → IsUnit (H w)) ∧
      (∀ w : ℂ, s₁ ≤ ‖w‖ → ‖w‖ ≤ s₂ → ‖H w - G w‖ < ε) := by
  have hs₁_pos : 0 < s₁ := hr₁.trans hs₁
  have hs₂_pos : 0 < s₂ := hs₁_pos.trans_le hs
  have hr : r₁ < r₂ := (hs₁.trans_le hs).trans hs₂
  obtain ⟨k, Gp, Gm, hGp_d, hGp_u, hGm_d, hGm_u, hfac⟩ :=
    exists_birkhoff_factorization_on_annulus hr₁ hr hG_diff hG_unit
  let K : Set ℂ := {w : ℂ | s₁ ≤ ‖w‖ ∧ ‖w‖ ≤ s₂}
  have hK_cpt : IsCompact K := by
    have heq : K = closedBall (0 : ℂ) s₂ ∩ {w : ℂ | s₁ ≤ ‖w‖} := by
      ext w; simp [K, and_comm]
    rw [heq]
    exact (isCompact_closedBall (0 : ℂ) s₂).inter_right
      (isClosed_le continuous_const continuous_norm)
  have hD_cont : ContinuousOn (fun w : ℂ ↦ Matrix.diagonal (fun j : Fin m ↦ w ^ (k j))) K :=
    (differentiableOn_diagonal_zpow k fun w (hw : w ∈ K) ↦
      norm_pos_iff.mp (hs₁_pos.trans_le hw.1)).continuousOn
  obtain ⟨MD0, hMD0⟩ := hK_cpt.exists_bound_of_continuousOn hD_cont
  let MD : ℝ := max MD0 1
  have hMD_pos : 0 < MD := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hD_le : ∀ w ∈ K, ‖Matrix.diagonal (fun j : Fin m ↦ w ^ (k j))‖ ≤ MD := fun w hw ↦
    (hMD0 w hw).trans (le_max_left _ _)
  obtain ⟨Mp0, hMp0⟩ := (isCompact_closedBall (0 : ℂ) s₂).exists_bound_of_continuousOn
    (hGp_d.continuousOn.mono (closedBall_subset_ball hs₂))
  let Mp : ℝ := max Mp0 1
  have hMp_pos : 0 < Mp := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hGp_le : ∀ w ∈ closedBall (0 : ℂ) s₂, ‖Gp w‖ ≤ Mp := fun w hw ↦
    (hMp0 w hw).trans (le_max_left _ _)
  have hs₁_inv_lt : s₁⁻¹ < r₁⁻¹ := inv_strictAnti₀ hr₁ hs₁
  obtain ⟨Mm0, hMm0⟩ := (isCompact_closedBall (0 : ℂ) s₁⁻¹).exists_bound_of_continuousOn
    (hGm_d.continuousOn.mono (closedBall_subset_ball hs₁_inv_lt))
  let Mm : ℝ := max Mm0 1
  have hMm_pos : 0 < Mm := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hGm_le : ∀ ζ ∈ closedBall (0 : ℂ) s₁⁻¹, ‖Gm ζ‖ ≤ Mm := fun ζ hζ ↦
    (hMm0 ζ hζ).trans (le_max_left _ _)
  let δp : ℝ := min 1 (ε / (2 * Mm * MD))
  have hδp_pos : 0 < δp := lt_min zero_lt_one (div_pos hε (by positivity))
  let δm : ℝ := ε / (2 * MD * (Mp + 1))
  have hδm_pos : 0 < δm := div_pos hε (by positivity)
  obtain ⟨Hp, hHp_d, hHp_u, hHp_lt⟩ :=
    exists_entire_isUnit_approx_on_closedBall hs₂_pos.le hs₂ hGp_d hGp_u hδp_pos
  obtain ⟨Hm, hHm_d, hHm_u, hHm_lt⟩ :=
    exists_entire_isUnit_approx_on_closedBall (inv_pos.mpr hs₁_pos).le hs₁_inv_lt
      hGm_d hGm_u hδm_pos
  let H : ℂ → Matrix (Fin m) (Fin m) ℂ := fun w ↦
    Hm w⁻¹ * Matrix.diagonal (fun j ↦ w ^ (k j)) * Hp w
  refine ⟨H, ?_, ?_, ?_⟩
  · have hHmc : DifferentiableOn ℂ (fun w ↦ Hm w⁻¹) ({(0 : ℂ)}ᶜ) :=
      differentiableOn_matrix_comp_inv hHm_d.differentiableOn
        (fun _ hw ↦ hw) (fun _ _ ↦ mem_univ _)
    exact (hHmc.mul (differentiableOn_diagonal_zpow k fun _ hw ↦ hw)).mul
      hHp_d.differentiableOn
  · intro w hw
    exact ((hHm_u w⁻¹).mul (isUnit_diagonal_zpow k hw)).mul (hHp_u w)
  · intro w hw1 hw2
    have hwK : w ∈ K := ⟨hw1, hw2⟩
    have hw_cb : w ∈ closedBall (0 : ℂ) s₂ := by simpa [mem_closedBall_zero_iff] using hw2
    have hwinv_cb : w⁻¹ ∈ closedBall (0 : ℂ) s₁⁻¹ := by
      rw [mem_closedBall_zero_iff, norm_inv]
      exact inv_anti₀ hs₁_pos hw1
    have hGeq := hfac w (hs₁.trans_le hw1) (hw2.trans_lt hs₂)
    have hHp_norm : ‖Hp w‖ ≤ Mp + 1 := by
      have h1 : ‖Hp w - Gp w‖ ≤ 1 := (hHp_lt w hw_cb).le.trans (min_le_left _ _)
      calc ‖Hp w‖ = ‖(Hp w - Gp w) + Gp w‖ := by abel_nf
        _ ≤ ‖Hp w - Gp w‖ + ‖Gp w‖ := norm_add_le _ _
        _ ≤ 1 + Mp := add_le_add h1 (hGp_le w hw_cb)
        _ = Mp + 1 := add_comm _ _
    have hsplit : H w - G w =
        (Hm w⁻¹ - Gm w⁻¹) * (Matrix.diagonal (fun j ↦ w ^ (k j)) * Hp w) +
        (Gm w⁻¹ * Matrix.diagonal (fun j ↦ w ^ (k j))) * (Hp w - Gp w) := by
      dsimp only [H]; rw [hGeq]; noncomm_ring
    rw [hsplit]
    have hterm1 :
        ‖(Hm w⁻¹ - Gm w⁻¹) * (Matrix.diagonal (fun j ↦ w ^ (k j)) * Hp w)‖ < ε / 2 := by
      have h1 : ‖Matrix.diagonal (fun j ↦ w ^ (k j)) * Hp w‖ ≤ MD * (Mp + 1) :=
        (norm_mul_le _ _).trans
          (mul_le_mul (hD_le w hwK) hHp_norm (norm_nonneg _) hMD_pos.le)
      have hM1 : (0 : ℝ) < Mp + 1 := by linarith
      calc ‖(Hm w⁻¹ - Gm w⁻¹) * (Matrix.diagonal (fun j ↦ w ^ (k j)) * Hp w)‖
          ≤ ‖Hm w⁻¹ - Gm w⁻¹‖ * ‖Matrix.diagonal (fun j ↦ w ^ (k j)) * Hp w‖ :=
            norm_mul_le _ _
        _ ≤ ‖Hm w⁻¹ - Gm w⁻¹‖ * (MD * (Mp + 1)) :=
            mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ < δm * (MD * (Mp + 1)) :=
            mul_lt_mul_of_pos_right (hHm_lt w⁻¹ hwinv_cb) (by positivity)
        _ = ε / 2 := by dsimp only [δm]; field_simp [ne_of_gt hMD_pos, ne_of_gt hM1]
    have hterm2 :
        ‖(Gm w⁻¹ * Matrix.diagonal (fun j ↦ w ^ (k j))) * (Hp w - Gp w)‖ < ε / 2 := by
      have h1 : ‖Gm w⁻¹ * Matrix.diagonal (fun j ↦ w ^ (k j))‖ ≤ Mm * MD :=
        (norm_mul_le _ _).trans
          (mul_le_mul (hGm_le w⁻¹ hwinv_cb) (hD_le w hwK) (norm_nonneg _) hMm_pos.le)
      have hδ2 : δp ≤ ε / (2 * Mm * MD) := min_le_right _ _
      calc ‖(Gm w⁻¹ * Matrix.diagonal (fun j ↦ w ^ (k j))) * (Hp w - Gp w)‖
          ≤ ‖Gm w⁻¹ * Matrix.diagonal (fun j ↦ w ^ (k j))‖ * ‖Hp w - Gp w‖ := norm_mul_le _ _
        _ ≤ (Mm * MD) * ‖Hp w - Gp w‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ < (Mm * MD) * δp :=
            mul_lt_mul_of_pos_left (hHp_lt w hw_cb) (mul_pos hMm_pos hMD_pos)
        _ ≤ (Mm * MD) * (ε / (2 * Mm * MD)) :=
            mul_le_mul_of_nonneg_left hδ2 (mul_pos hMm_pos hMD_pos).le
        _ = ε / 2 := by field_simp [ne_of_gt hMm_pos, ne_of_gt hMD_pos]
    calc ‖(Hm w⁻¹ - Gm w⁻¹) * (Matrix.diagonal (fun j ↦ w ^ (k j)) * Hp w) +
            (Gm w⁻¹ * Matrix.diagonal (fun j ↦ w ^ (k j))) * (Hp w - Gp w)‖
        ≤ ‖(Hm w⁻¹ - Gm w⁻¹) * (Matrix.diagonal (fun j ↦ w ^ (k j)) * Hp w)‖ +
          ‖(Gm w⁻¹ * Matrix.diagonal (fun j ↦ w ^ (k j))) * (Hp w - Gp w)‖ :=
          norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hterm1 hterm2
      _ = ε := add_halves ε

end TauCeti.RiemannSurface.MeromorphicFunction
