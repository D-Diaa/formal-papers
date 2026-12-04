/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Brickman's Unit-Sphere Joint-Range Convexity Theorem

For a finite-dimensional real inner product space `E` of dimension at least `3` and symmetric
continuous linear operators `A₁, A₂ : E →L[ℝ] E`, Brickman's theorem (1961) states that the joint
numerical range on the unit sphere `{(⟪u, A₁ u⟫_ℝ, ⟪u, A₂ u⟫_ℝ) | u ∈ Metric.sphere (0 : E) 1}` is
convex in `ℝ × ℝ`. All results in this module are proved under standard Lean axioms:

1. **Dimension `3` (`ContinuousLinearMap.convex_image_sphere_inner_pair_of_finrank_eq_three`)**:
   spectral diagonalization of `C - c • 1` joins any two unit zeros `u₁, u₂` inside the spherical
   quadric to `±u₂`, and the intermediate value theorem recovers every convex combination.
2. **Dimension `N ≥ 3` and symmetric matrix forms**: orthogonal compression to a three-dimensional
   subspace yields `ContinuousLinearMap.convex_image_sphere_inner_pair`,
   `Matrix.convex_image_sphere_quadFormPair_fin_three`, and
   `Matrix.convex_image_sphere_toEuclideanLin_pair`.
3. **Witnesses**: a non-commuting indefinite `Fin 3` witness
   (`Optimization.exists_brickman_sphere_convex_fin_three`) and the `Fin 2` unit-circle
   non-convexity sharpness witness (`Optimization.exists_brickman_nonconvex_fin_two`).

## Main declarations
- `ContinuousLinearMap.convex_image_sphere_inner_pair_of_finrank_eq_three`,
  `ContinuousLinearMap.convex_image_sphere_inner_pair`: operator forms of Brickman's theorem.
- `Matrix.convex_image_sphere_quadFormPair_fin_three`,
  `Matrix.convex_image_sphere_toEuclideanLin_pair`: real symmetric matrix forms on
  `EuclideanSpace ℝ (Fin 3)` and `EuclideanSpace ℝ n`.
- `Optimization.exists_brickman_sphere_convex_fin_three`,
  `Optimization.exists_brickman_nonconvex_fin_two`: `Fin 3` witness and `Fin 2` sharpness.
-/

public section
noncomputable section
open Set
open scoped InnerProductSpace Matrix

namespace ContinuousLinearMap

private lemma norm_eq_one_of_sq {E : Type*} [SeminormedAddCommGroup E] {x : E}
    (h : ‖x‖ ^ 2 = 1) : ‖x‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero).mp h

private def rayNormalizePath {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v₁ v₂ : E) (t : ℝ) : E :=
  let s : ℝ := Set.projIcc (0 : ℝ) 1 zero_le_one t
  ‖(1 - s) • v₁ + s • v₂‖⁻¹ • ((1 - s) • v₁ + s • v₂)

private lemma rayNormalizePath_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v₁ v₂ : E} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (hne : v₁ + v₂ ≠ 0) (s : Icc (0 : ℝ) 1) :
    (1 - (s : ℝ)) • v₁ + (s : ℝ) • v₂ ≠ 0 := fun h0 ↦ by
  have hnorm : ‖(1 - (s : ℝ)) • v₁‖ = ‖-((s : ℝ) • v₂)‖ :=
    congrArg norm (eq_neg_of_add_eq_zero_left h0)
  rw [_root_.norm_neg, norm_smul, norm_smul, hv₁, hv₂, mul_one, mul_one,
    Real.norm_of_nonneg (sub_nonneg.mpr s.2.2), Real.norm_of_nonneg s.2.1] at hnorm
  have hs : (s : ℝ) = 1 / 2 := by linarith
  rw [hs, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← smul_add] at h0
  exact hne ((smul_eq_zero.mp h0).resolve_left (by norm_num))

private lemma continuous_rayNormalizePath {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v₁ v₂ : E} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (hne : v₁ + v₂ ≠ 0) :
    Continuous (rayNormalizePath v₁ v₂) := by
  have hp : Continuous fun t : ℝ ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ) :=
    continuous_subtype_val.comp continuous_projIcc
  have hc : Continuous fun t : ℝ ↦ (1 - (Set.projIcc 0 1 zero_le_one t : ℝ)) • v₁ +
      (Set.projIcc 0 1 zero_le_one t : ℝ) • v₂ :=
    ((continuous_const.sub hp).smul continuous_const).add (hp.smul continuous_const)
  exact Continuous.smul (Continuous.inv₀ hc.norm fun t ↦ norm_ne_zero_iff.mpr
    (rayNormalizePath_ne_zero hv₁ hv₂ hne (Set.projIcc (0 : ℝ) 1 zero_le_one t))) hc

private lemma norm_rayNormalizePath {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v₁ v₂ : E} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (hne : v₁ + v₂ ≠ 0) (t : ℝ) :
    ‖rayNormalizePath v₁ v₂ t‖ = 1 := by
  simp only [rayNormalizePath]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀
    (norm_ne_zero_iff.mpr (rayNormalizePath_ne_zero hv₁ hv₂ hne (Set.projIcc 0 1 zero_le_one t)))]

private lemma rayNormalizePath_mem_ker_lin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {w₁ w₂ : E} {c₁ c₂ : ℝ} {v₁ v₂ : E}
    (h₁ : c₁ * ⟪w₁, v₁⟫_ℝ + c₂ * ⟪w₂, v₁⟫_ℝ = 0)
    (h₂ : c₁ * ⟪w₁, v₂⟫_ℝ + c₂ * ⟪w₂, v₂⟫_ℝ = 0) (t : ℝ) :
    c₁ * ⟪w₁, rayNormalizePath v₁ v₂ t⟫_ℝ + c₂ * ⟪w₂, rayNormalizePath v₁ v₂ t⟫_ℝ = 0 := by
  let s : ℝ := Set.projIcc (0 : ℝ) 1 zero_le_one t
  simp only [rayNormalizePath, real_inner_smul_right, inner_add_right]
  linear_combination (‖(1 - s) • v₁ + s • v₂‖⁻¹ * (1 - s)) * h₁ +
    (‖(1 - s) • v₁ + s • v₂‖⁻¹ * s) * h₂

private def diagQuad3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis (Fin 3) ℝ E) (lam : Fin 3 → ℝ) (x : E) : ℝ :=
  lam 0 * ⟪b 0, x⟫_ℝ ^ 2 + lam 1 * ⟪b 1, x⟫_ℝ ^ 2 + lam 2 * ⟪b 2, x⟫_ℝ ^ 2

private lemma norm_sq_eq_sum_inner_fin3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis (Fin 3) ℝ E) (x : E) :
    ‖x‖ ^ 2 = ⟪b 0, x⟫_ℝ ^ 2 + ⟪b 1, x⟫_ℝ ^ 2 + ⟪b 2, x⟫_ℝ ^ 2 := by
  have h := EuclideanSpace.norm_sq_eq (b.repr x); rw [b.repr.norm_map, Fin.sum_univ_three] at h
  simpa only [OrthonormalBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs, add_assoc] using h

private lemma inner_basis_combo_fin3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis (Fin 3) ℝ E) (c₀ c₁ c₂ : ℝ) (i : Fin 3) :
    ⟪b i, c₀ • b 0 + c₁ • b 1 + c₂ • b 2⟫_ℝ = if i = 0 then c₀ else if i = 1 then c₁ else c₂ := by
  have hbb := orthonormal_iff_ite.mp b.orthonormal
  simp only [inner_add_right, real_inner_smul_right, hbb]; fin_cases i <;> simp

private lemma exists_sphere_path_of_ker {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u₁ u₂ : E} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (P : E → Prop)
    (hP₁ : P u₁) (hray : u₁ + u₂ ≠ 0 → ∀ t : ℝ, P (rayNormalizePath u₁ u₂ t)) :
    ∃ γ : ℝ → E, Continuous γ ∧ (∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ = 1 ∧ P (γ t)) ∧
      γ 0 = u₁ ∧ (γ 1 = u₂ ∨ γ 1 = -u₂) := by
  by_cases hne : u₁ + u₂ = 0
  · exact ⟨fun _ ↦ u₁, continuous_const, fun _ _ ↦ ⟨hu₁, hP₁⟩, rfl,
      Or.inr (eq_neg_of_add_eq_zero_left hne)⟩
  · exact ⟨rayNormalizePath u₁ u₂, continuous_rayNormalizePath hu₁ hu₂ hne,
      fun t _ ↦ ⟨norm_rayNormalizePath hu₁ hu₂ hne t, hray hne t⟩,
      by simp [rayNormalizePath, Set.projIcc_left, hu₁],
      Or.inl (by simp [rayNormalizePath, Set.projIcc_right, hu₂])⟩

private lemma brickman_path_case_two_circles {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : OrthonormalBasis (Fin 3) ℝ E) (lam : Fin 3 → ℝ)
    (h0pos : 0 < lam 0) (h1 : lam 1 = 0) (h2neg : lam 2 < 0)
    {u₁ u₂ : E} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (hQ₁ : diagQuad3 b lam u₁ = 0) (hQ₂ : diagQuad3 b lam u₂ = 0) :
    ∃ γ : ℝ → E, Continuous γ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ = 1 ∧ diagQuad3 b lam (γ t) = 0) ∧
      γ 0 = u₁ ∧ (γ 1 = u₂ ∨ γ 1 = -u₂) := by
  let r₀ := Real.sqrt (lam 0); let r₂ := Real.sqrt (-lam 2)
  have hr₀ : r₀ ^ 2 = lam 0 := Real.sq_sqrt h0pos.le
  have hr₂ : r₂ ^ 2 = -lam 2 := Real.sq_sqrt (by linarith)
  have hsplit : ∀ {u : E}, diagQuad3 b lam u = 0 →
      (r₀ * ⟪b 0, u⟫_ℝ - r₂ * ⟪b 2, u⟫_ℝ = 0) ∨ (r₀ * ⟪b 0, u⟫_ℝ + r₂ * ⟪b 2, u⟫_ℝ = 0) :=
    fun {u} hQu ↦ by
      simp only [diagQuad3, h1, zero_mul, add_zero] at hQu
      have hsq : (r₀ * ⟪b 0, u⟫_ℝ) ^ 2 = (r₂ * ⟪b 2, u⟫_ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, hr₀, hr₂]; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;> [left; right] <;> linarith
  have hquad : ∀ {u : E},
      ((r₀ * ⟪b 0, u⟫_ℝ + (-r₂) * ⟪b 2, u⟫_ℝ = 0) ∨
        (r₀ * ⟪b 0, u⟫_ℝ + r₂ * ⟪b 2, u⟫_ℝ = 0)) →
      diagQuad3 b lam u = 0 := fun {u} hu ↦ by
    have hsq : (r₀ * ⟪b 0, u⟫_ℝ) ^ 2 = (r₂ * ⟪b 2, u⟫_ℝ) ^ 2 := by
      rcases hu with h | h
      · rw [show r₀ * ⟪b 0, u⟫_ℝ = r₂ * ⟪b 2, u⟫_ℝ by linarith]
      · rw [show r₀ * ⟪b 0, u⟫_ℝ = -(r₂ * ⟪b 2, u⟫_ℝ) by linarith, neg_sq]
    simp only [diagQuad3, h1, zero_mul, add_zero]
    linear_combination hsq - ⟪b 0, u⟫_ℝ ^ 2 * hr₀ + ⟪b 2, u⟫_ℝ ^ 2 * hr₂
  have hb1_norm : ‖b 1‖ = 1 := b.orthonormal.1 1
  have hbb := orthonormal_iff_ite.mp b.orthonormal
  have hb1_0 : ⟪b 0, b 1⟫_ℝ = 0 := by simp [hbb]
  have hb1_2 : ⟪b 2, b 1⟫_ℝ = 0 := by simp [hbb]
  by_cases hs1 : (r₀ * ⟪b 0, u₁⟫_ℝ - r₂ * ⟪b 2, u₁⟫_ℝ = 0) ∧
      (r₀ * ⟪b 0, u₂⟫_ℝ - r₂ * ⟪b 2, u₂⟫_ℝ = 0)
  · exact exists_sphere_path_of_ker hu₁ hu₂ (fun x ↦ diagQuad3 b lam x = 0) hQ₁ fun _ t ↦
      hquad (Or.inl (rayNormalizePath_mem_ker_lin (by linarith [hs1.1]) (by linarith [hs1.2]) t))
  by_cases hs2 : (r₀ * ⟪b 0, u₁⟫_ℝ + r₂ * ⟪b 2, u₁⟫_ℝ = 0) ∧
      (r₀ * ⟪b 0, u₂⟫_ℝ + r₂ * ⟪b 2, u₂⟫_ℝ = 0)
  · exact exists_sphere_path_of_ker hu₁ hu₂ (fun x ↦ diagQuad3 b lam x = 0) hQ₁
      fun _ t ↦ hquad (Or.inr (rayNormalizePath_mem_ker_lin hs2.1 hs2.2 t))
  have hu₁_ne : u₁ + b 1 ≠ 0 := fun heq ↦ by
    have hn := eq_neg_of_add_eq_zero_left heq; rcases hsplit hQ₂ with h2 | h2
    · exact hs1 ⟨by simp [hn, hb1_0, hb1_2], h2⟩
    · exact hs2 ⟨by simp [hn, hb1_0, hb1_2], h2⟩
  have hu₂_ne : b 1 + u₂ ≠ 0 := fun heq ↦ by
    have hn := eq_neg_of_add_eq_zero_right heq; rcases hsplit hQ₁ with h1a | h1b
    · exact hs1 ⟨h1a, by simp [hn, hb1_0, hb1_2]⟩
    · exact hs2 ⟨h1b, by simp [hn, hb1_0, hb1_2]⟩
  let γ : ℝ → E := fun t ↦ if t ≤ 1 / 2 then rayNormalizePath u₁ (b 1) (2 * t)
    else rayNormalizePath (b 1) u₂ (2 * t - 1)
  refine ⟨γ, ?_, fun t _ ↦ ?_, by simp [γ, rayNormalizePath, Set.projIcc_left, hu₁], ?_⟩
  · refine Continuous.if_le
      ((continuous_rayNormalizePath hu₁ hb1_norm hu₁_ne).comp (continuous_const.mul continuous_id))
      ((continuous_rayNormalizePath hb1_norm hu₂ hu₂_ne).comp
        ((continuous_const.mul continuous_id).sub continuous_const))
      continuous_id continuous_const fun t ht ↦ ?_
    rw [ht, show (2 : ℝ) * (1 / 2) = 1 by norm_num, show (1 : ℝ) - 1 = 0 by norm_num]
    simp [rayNormalizePath, Set.projIcc_right, Set.projIcc_left, hb1_norm]
  · by_cases ht2 : t ≤ 1 / 2
    · simp only [γ, ht2, ↓reduceIte]
      refine ⟨norm_rayNormalizePath hu₁ hb1_norm hu₁_ne _, hquad ?_⟩
      rcases hsplit hQ₁ with h1a | h1b
      · left; exact rayNormalizePath_mem_ker_lin (by linarith) (by simp [hb1_0, hb1_2]) _
      · right; exact rayNormalizePath_mem_ker_lin h1b (by simp [hb1_0, hb1_2]) _
    · simp only [γ, ht2, ↓reduceIte]
      refine ⟨norm_rayNormalizePath hb1_norm hu₂ hu₂_ne _, hquad ?_⟩
      rcases hsplit hQ₂ with h2a | h2b
      · left; exact rayNormalizePath_mem_ker_lin (by simp [hb1_0, hb1_2]) (by linarith) _
      · right; exact rayNormalizePath_mem_ker_lin (by simp [hb1_0, hb1_2]) h2b _
  · have hn : ¬ (1 : ℝ) ≤ 1 / 2 := by norm_num
    left; simp only [γ, hn, ↓reduceIte]
    rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num]; simp [rayNormalizePath, Set.projIcc_right, hu₂]

private lemma brickman_path_case_ellipse {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : OrthonormalBasis (Fin 3) ℝ E) (lam : Fin 3 → ℝ)
    (h0pos : 0 < lam 0) (h1pos : 0 < lam 1) (h2neg : lam 2 < 0)
    {u₁ u₂ : E} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (hQ₁ : diagQuad3 b lam u₁ = 0) (hQ₂ : diagQuad3 b lam u₂ = 0) :
    ∃ γ : ℝ → E, Continuous γ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ = 1 ∧ diagQuad3 b lam (γ t) = 0) ∧
      γ 0 = u₁ ∧ (γ 1 = u₂ ∨ γ 1 = -u₂) := by
  let q₂ := -lam 2; have hq₂ : 0 < q₂ := by dsimp [q₂]; linarith
  let A₀ := 1 + lam 0 / q₂; let A₁ := 1 + lam 1 / q₂
  have hA₀pos : 0 < A₀ := by dsimp [A₀]; positivity
  have hA₁pos : 0 < A₁ := by dsimp [A₁]; positivity
  have hellipse : ∀ {u : E}, ‖u‖ = 1 → diagQuad3 b lam u = 0 →
      A₀ * ⟪b 0, u⟫_ℝ ^ 2 + A₁ * ⟪b 1, u⟫_ℝ ^ 2 = 1 ∧
      ⟪b 2, u⟫_ℝ ^ 2 = (lam 0 / q₂) * ⟪b 0, u⟫_ℝ ^ 2 + (lam 1 / q₂) * ⟪b 1, u⟫_ℝ ^ 2 ∧
      ⟪b 2, u⟫_ℝ ≠ 0 := fun {u} hu hQu ↦ by
    have hns := norm_sq_eq_sum_inner_fin3 b u; rw [hu, one_pow] at hns
    have h2u : ⟪b 2, u⟫_ℝ ^ 2 =
        (lam 0 / q₂) * ⟪b 0, u⟫_ℝ ^ 2 + (lam 1 / q₂) * ⟪b 1, u⟫_ℝ ^ 2 := by
      simp only [diagQuad3] at hQu
      have hq : q₂ * ⟪b 2, u⟫_ℝ ^ 2 = lam 0 * ⟪b 0, u⟫_ℝ ^ 2 + lam 1 * ⟪b 1, u⟫_ℝ ^ 2 := by
        dsimp [q₂]; linarith
      field_simp [hq₂.ne']; linarith
    have hell : A₀ * ⟪b 0, u⟫_ℝ ^ 2 + A₁ * ⟪b 1, u⟫_ℝ ^ 2 = 1 := by dsimp [A₀, A₁]; nlinarith
    refine ⟨hell, h2u, sq_pos_iff.mp ?_⟩
    by_contra! hle
    have h2z : ⟪b 2, u⟫_ℝ = 0 := sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    rw [h2z, zero_pow two_ne_zero] at h2u
    have hmin : 0 < min (lam 0) (lam 1) := lt_min h0pos h1pos
    have hcomb : min (lam 0) (lam 1) * (⟪b 0, u⟫_ℝ ^ 2 + ⟪b 1, u⟫_ℝ ^ 2) ≤
        lam 0 * ⟪b 0, u⟫_ℝ ^ 2 + lam 1 * ⟪b 1, u⟫_ℝ ^ 2 := by
      nlinarith [min_le_left (lam 0) (lam 1), min_le_right (lam 0) (lam 1),
        sq_nonneg ⟪b 0, u⟫_ℝ, sq_nonneg ⟪b 1, u⟫_ℝ]
    have hsum1 : ⟪b 0, u⟫_ℝ ^ 2 + ⟪b 1, u⟫_ℝ ^ 2 = 1 := by
      rw [h2z, zero_pow two_ne_zero] at hns; linarith
    have hzero : lam 0 * ⟪b 0, u⟫_ℝ ^ 2 + lam 1 * ⟪b 1, u⟫_ℝ ^ 2 = 0 := by
      field_simp [hq₂.ne'] at h2u; linarith
    linarith [hmin, hsum1 ▸ hcomb, hzero]
  obtain ⟨hE₁, hZ₁, hne₁⟩ := hellipse hu₁ hQ₁; obtain ⟨_, _, hne₂⟩ := hellipse hu₂ hQ₂
  let σ : ℝ := if 0 < ⟪b 2, u₁⟫_ℝ then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by by_cases h : 0 < ⟪b 2, u₁⟫_ℝ <;> simp [σ, h]
  have hσ_abs : |σ| = 1 := by by_cases h : 0 < ⟪b 2, u₁⟫_ℝ <;> simp [σ, h]
  have hσ_ne : σ ≠ 0 := by by_cases h : 0 < ⟪b 2, u₁⟫_ℝ <;> simp [σ, h]
  have hσ₁ : 0 < σ * ⟪b 2, u₁⟫_ℝ := by
    by_cases h : 0 < ⟪b 2, u₁⟫_ℝ; · simp [σ, h]
    · simp only [σ, h, ↓reduceIte, neg_mul, one_mul, neg_pos]
      exact lt_of_le_of_ne (not_lt.mp h) hne₁
  let v : E := if 0 < σ * ⟪b 2, u₂⟫_ℝ then u₂ else -u₂
  have hv_or : v = u₂ ∨ v = -u₂ := by by_cases h : 0 < σ * ⟪b 2, u₂⟫_ℝ <;> simp [v, h]
  have hv_norm : ‖v‖ = 1 := by rcases hv_or with h | h <;> simp [h, hu₂]
  have hv_Q : diagQuad3 b lam v = 0 := by
    rcases hv_or with h | h; · rw [h, hQ₂]
    · rw [h]; simp only [diagQuad3, inner_neg_right, neg_sq]; exact hQ₂
  obtain ⟨hEv, hZv, _⟩ := hellipse hv_norm hv_Q
  have hσv : 0 < σ * ⟪b 2, v⟫_ℝ := by
    by_cases h : 0 < σ * ⟪b 2, u₂⟫_ℝ; · simp [v, h]
    · simp only [v, h, ↓reduceIte, inner_neg_right, mul_neg]
      linarith [lt_of_le_of_ne (not_lt.mp h) (mul_ne_zero hσ_ne hne₂)]
  let mkPt : E → EuclideanSpace ℝ (Fin 2) := fun u ↦
    WithLp.toLp 2 ![Real.sqrt A₀ * ⟪b 0, u⟫_ℝ, Real.sqrt A₁ * ⟪b 1, u⟫_ℝ]
  have hmkPt : ∀ {u : E}, A₀ * ⟪b 0, u⟫_ℝ ^ 2 + A₁ * ⟪b 1, u⟫_ℝ ^ 2 = 1 →
      mkPt u 0 ^ 2 + mkPt u 1 ^ 2 = 1 ∧ ‖mkPt u‖ = 1 := fun {u} hE ↦ by
    have hc : mkPt u 0 ^ 2 + mkPt u 1 ^ 2 = 1 := by
      change (Real.sqrt A₀ * ⟪b 0, u⟫_ℝ) ^ 2 + (Real.sqrt A₁ * ⟪b 1, u⟫_ℝ) ^ 2 = 1
      rw [mul_pow, mul_pow, Real.sq_sqrt hA₀pos.le, Real.sq_sqrt hA₁pos.le]; exact hE
    exact ⟨hc, norm_eq_one_of_sq <| by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simpa [Real.norm_eq_abs, sq_abs] using hc⟩
  let p₁ := mkPt u₁; let p₂ := mkPt v
  obtain ⟨hp₁_coord, hp₁⟩ := hmkPt hE₁; obtain ⟨_, hp₂⟩ := hmkPt hEv
  have hq_exists : ∃ q : ℝ → EuclideanSpace ℝ (Fin 2), Continuous q ∧
      (∀ t : ℝ, q t 0 ^ 2 + q t 1 ^ 2 = 1) ∧ q 0 = p₁ ∧ q 1 = p₂ := by
    by_cases hne : p₁ + p₂ = 0
    · let q : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
        Real.cos (Real.pi * t) • p₁ + Real.sin (Real.pi * t) • WithLp.toLp 2 ![-p₁ 1, p₁ 0]
      have ha : Continuous fun t : ℝ ↦ Real.pi * t := continuous_const.mul continuous_id
      refine ⟨q, ((Real.continuous_cos.comp ha).smul continuous_const).add
        ((Real.continuous_sin.comp ha).smul continuous_const), fun t ↦ ?_,
        by simp [q], by simp [q, eq_neg_of_add_eq_zero_right hne]⟩
      simp only [q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      calc (Real.cos (Real.pi * t) * p₁ 0 + Real.sin (Real.pi * t) * -p₁ 1) ^ 2 +
            (Real.cos (Real.pi * t) * p₁ 1 + Real.sin (Real.pi * t) * p₁ 0) ^ 2
          = (Real.cos (Real.pi * t) ^ 2 + Real.sin (Real.pi * t) ^ 2) *
              (p₁ 0 ^ 2 + p₁ 1 ^ 2) := by ring
        _ = 1 := by rw [Real.cos_sq_add_sin_sq, hp₁_coord, mul_one]
    · have hp₁' : ‖p₁‖ = 1 := hp₁; have hp₂' : ‖p₂‖ = 1 := hp₂
      refine ⟨rayNormalizePath p₁ p₂, continuous_rayNormalizePath hp₁' hp₂' hne, fun t ↦ ?_,
        by simp [rayNormalizePath, Set.projIcc_left, hp₁'],
        by simp [rayNormalizePath, Set.projIcc_right, hp₂']⟩
      have h := EuclideanSpace.norm_sq_eq (rayNormalizePath p₁ p₂ t)
      rw [norm_rayNormalizePath hp₁' hp₂' hne t, one_pow, Fin.sum_univ_two] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
  obtain ⟨q, hcont_q, hqsq, hq0, hq1⟩ := hq_exists
  let x₀ : ℝ → ℝ := fun t ↦ q t 0 / Real.sqrt A₀
  let x₁ : ℝ → ℝ := fun t ↦ q t 1 / Real.sqrt A₁
  let x₂ : ℝ → ℝ := fun t ↦ σ * Real.sqrt ((lam 0 / q₂) * x₀ t ^ 2 + (lam 1 / q₂) * x₁ t ^ 2)
  let γ : ℝ → E := fun t ↦ x₀ t • b 0 + x₁ t • b 1 + x₂ t • b 2
  have hx₀c : Continuous x₀ := ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp hcont_q).div_const _
  have hx₁c : Continuous x₁ := ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).comp hcont_q).div_const _
  have hx₂c : Continuous x₂ := continuous_const.mul (Continuous.sqrt
    ((continuous_const.mul (hx₀c.pow 2)).add (continuous_const.mul (hx₁c.pow 2))))
  have h_at : ∀ t (w : E), q t = mkPt w →
      ⟪b 2, w⟫_ℝ ^ 2 = (lam 0 / q₂) * ⟪b 0, w⟫_ℝ ^ 2 + (lam 1 / q₂) * ⟪b 1, w⟫_ℝ ^ 2 →
      0 < σ * ⟪b 2, w⟫_ℝ → γ t = w := fun t w hqt hZw hσw ↦ by
    have hx₀t : x₀ t = ⟪b 0, w⟫_ℝ := by
      dsimp [x₀]; rw [hqt]; change Real.sqrt A₀ * ⟪b 0, w⟫_ℝ / Real.sqrt A₀ = ⟪b 0, w⟫_ℝ
      field_simp [(Real.sqrt_pos.mpr hA₀pos).ne']
    have hx₁t : x₁ t = ⟪b 1, w⟫_ℝ := by
      dsimp [x₁]; rw [hqt]; change Real.sqrt A₁ * ⟪b 1, w⟫_ℝ / Real.sqrt A₁ = ⟪b 1, w⟫_ℝ
      field_simp [(Real.sqrt_pos.mpr hA₁pos).ne']
    have hx₂t : x₂ t = ⟪b 2, w⟫_ℝ := by
      dsimp [x₂]; rw [hx₀t, hx₁t, ← hZw, Real.sqrt_sq_eq_abs]
      have habs : |⟪b 2, w⟫_ℝ| = σ * ⟪b 2, w⟫_ℝ := by
        rw [← abs_of_pos hσw, abs_mul, hσ_abs, one_mul]
      rw [habs, ← mul_assoc, ← sq, hσ_sq, one_mul]
    have hs := b.sum_repr' w; rw [Fin.sum_univ_three] at hs; dsimp only [γ]; rwa [hx₀t, hx₁t, hx₂t]
  refine ⟨γ, ((hx₀c.smul continuous_const).add (hx₁c.smul continuous_const)).add
    (hx₂c.smul continuous_const), fun t _ ↦ ?_, h_at 0 u₁ hq0 hZ₁ hσ₁, ?_⟩
  · have hx_ell : A₀ * x₀ t ^ 2 + A₁ * x₁ t ^ 2 = 1 := by
      dsimp [x₀, x₁]; rw [div_pow, div_pow, Real.sq_sqrt hA₀pos.le, Real.sq_sqrt hA₁pos.le]
      field_simp [hA₀pos.ne', hA₁pos.ne']; exact hqsq t
    have hx₂_sq : x₂ t ^ 2 = (lam 0 / q₂) * x₀ t ^ 2 + (lam 1 / q₂) * x₁ t ^ 2 := by
      dsimp [x₂]; rw [mul_pow, hσ_sq, one_mul, Real.sq_sqrt (by positivity)]
    have hc0 : ⟪b 0, γ t⟫_ℝ = x₀ t := by dsimp [γ]; rw [inner_basis_combo_fin3]; simp
    have hc1 : ⟪b 1, γ t⟫_ℝ = x₁ t := by dsimp [γ]; rw [inner_basis_combo_fin3]; simp
    have hc2 : ⟪b 2, γ t⟫_ℝ = x₂ t := by dsimp [γ]; rw [inner_basis_combo_fin3]; simp
    refine ⟨norm_eq_one_of_sq ?_, ?_⟩
    · have hns := norm_sq_eq_sum_inner_fin3 b (γ t)
      rw [hc0, hc1, hc2, hx₂_sq] at hns; dsimp [A₀, A₁] at hx_ell; linarith
    · simp only [diagQuad3, hc0, hc1, hc2, hx₂_sq]
      rw [show lam 2 = -q₂ by dsimp [q₂]; ring]; field_simp [hq₂.ne']; ring
  · rwa [h_at 1 v hq1 hZv hσv]

private lemma brickman_path_nonneg_mid {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis (Fin 3) ℝ E) (lam : Fin 3 → ℝ)
    (hl2 : lam 2 ≤ 0) (hl1 : 0 ≤ lam 1) (hl0 : lam 1 ≤ lam 0) (hl02 : lam 0 = 0 → lam 2 = 0)
    {u₁ u₂ : E} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (hQ₁ : diagQuad3 b lam u₁ = 0) (hQ₂ : diagQuad3 b lam u₂ = 0) :
    ∃ γ : ℝ → E, Continuous γ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ = 1 ∧ diagQuad3 b lam (γ t) = 0) ∧
      γ 0 = u₁ ∧ (γ 1 = u₂ ∨ γ 1 = -u₂) := by
  by_cases h0 : lam 0 = 0
  · exact exists_sphere_path_of_ker hu₁ hu₂ (fun x ↦ diagQuad3 b lam x = 0) hQ₁
      fun _ _ ↦ by simp [diagQuad3, h0, le_antisymm (h0 ▸ hl0) hl1, hl02 h0]
  have h0pos : 0 < lam 0 := lt_of_le_of_ne (le_trans hl1 hl0) (Ne.symm h0)
  by_cases h2 : lam 2 = 0
  · by_cases h1 : lam 1 = 0
    · have h0u : ∀ {u : E}, diagQuad3 b lam u = 0 → 1 * ⟪b 0, u⟫_ℝ + 0 * ⟪b 0, u⟫_ℝ = 0 :=
        fun hQu ↦ by
          simp only [diagQuad3, h1, h2, zero_mul, add_zero, one_mul] at hQu ⊢
          exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hQu).resolve_left h0pos.ne')
      exact exists_sphere_path_of_ker hu₁ hu₂ (fun x ↦ diagQuad3 b lam x = 0) hQ₁ fun _ t ↦ by
        have ht := rayNormalizePath_mem_ker_lin (h0u hQ₁) (h0u hQ₂) t
        simp only [one_mul, zero_mul, add_zero] at ht; simp [diagQuad3, h1, h2, ht]
    · have h1pos : 0 < lam 1 := lt_of_le_of_ne hl1 (Ne.symm h1)
      have hcoord : ∀ {u : E}, ‖u‖ = 1 → diagQuad3 b lam u = 0 → u = b 2 ∨ u = -b 2 :=
        fun {u} hu hQu ↦ by
          simp only [diagQuad3, h2, zero_mul, add_zero] at hQu
          have h0u : ⟪b 0, u⟫_ℝ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by
            nlinarith [mul_nonneg h0pos.le (sq_nonneg ⟪b 0, u⟫_ℝ),
              mul_nonneg h1pos.le (sq_nonneg ⟪b 1, u⟫_ℝ)])).resolve_left h0pos.ne')
          have h1u : ⟪b 1, u⟫_ℝ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by
            rw [h0u] at hQu; simpa using hQu)).resolve_left h1pos.ne')
          have h2u : ⟪b 2, u⟫_ℝ ^ 2 = 1 := by
            have hns := norm_sq_eq_sum_inner_fin3 b u; rw [hu, one_pow, h0u, h1u] at hns; linarith
          have hrep : u = ⟪b 2, u⟫_ℝ • b 2 := by
            have hs := b.sum_repr' u
            rw [Fin.sum_univ_three, h0u, h1u, zero_smul, zero_smul, zero_add, zero_add] at hs
            exact hs.symm
          rcases sq_eq_one_iff.mp h2u with hp2 | hn2
          · exact Or.inl (by simpa [hp2] using hrep)
          · exact Or.inr (by simpa [hn2] using hrep)
      refine ⟨fun _ ↦ u₁, continuous_const, fun _ _ ↦ ⟨hu₁, hQ₁⟩, rfl, ?_⟩
      rcases hcoord hu₁ hQ₁ with rfl | rfl <;> rcases hcoord hu₂ hQ₂ with rfl | rfl
      exacts [Or.inl rfl, Or.inr (neg_neg (b 2)).symm, Or.inr rfl, Or.inl rfl]
  · have h2neg : lam 2 < 0 := lt_of_le_of_ne hl2 h2
    by_cases h1 : lam 1 = 0
    · exact brickman_path_case_two_circles b lam h0pos h1 h2neg hu₁ hu₂ hQ₁ hQ₂
    · exact brickman_path_case_ellipse b lam h0pos (lt_of_le_of_ne hl1 (Ne.symm h1)) h2neg
        hu₁ hu₂ hQ₁ hQ₂

private lemma brickman_path_of_eigenbasis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis (Fin 3) ℝ E) (lam : Fin 3 → ℝ)
    (hl21 : lam 2 ≤ lam 1) (hl10 : lam 1 ≤ lam 0)
    {u₁ u₂ : E} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (hQ₁ : diagQuad3 b lam u₁ = 0) (hQ₂ : diagQuad3 b lam u₂ = 0) :
    ∃ γ : ℝ → E, Continuous γ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ = 1 ∧ diagQuad3 b lam (γ t) = 0) ∧
      γ 0 = u₁ ∧ (γ 1 = u₂ ∨ γ 1 = -u₂) := by
  have hsum := norm_sq_eq_sum_inner_fin3 b u₁; rw [hu₁, one_pow] at hsum
  have hl2 : lam 2 ≤ 0 := by
    by_contra! hpos
    have hge : lam 2 * (⟪b 0, u₁⟫_ℝ ^ 2 + ⟪b 1, u₁⟫_ℝ ^ 2 + ⟪b 2, u₁⟫_ℝ ^ 2) ≤
        diagQuad3 b lam u₁ := by
      dsimp [diagQuad3]
      nlinarith [sq_nonneg ⟪b 0, u₁⟫_ℝ, sq_nonneg ⟪b 1, u₁⟫_ℝ, sq_nonneg ⟪b 2, u₁⟫_ℝ, hl21, hl10]
    rw [← hsum, mul_one, hQ₁] at hge; linarith
  have hl0 : 0 ≤ lam 0 := by
    by_contra! hneg
    have hle : diagQuad3 b lam u₁ ≤
        lam 0 * (⟪b 0, u₁⟫_ℝ ^ 2 + ⟪b 1, u₁⟫_ℝ ^ 2 + ⟪b 2, u₁⟫_ℝ ^ 2) := by
      dsimp [diagQuad3]
      nlinarith [sq_nonneg ⟪b 0, u₁⟫_ℝ, sq_nonneg ⟪b 1, u₁⟫_ℝ, sq_nonneg ⟪b 2, u₁⟫_ℝ, hl21, hl10]
    rw [← hsum, mul_one, hQ₁] at hle; linarith
  by_cases hflip : lam 1 < 0 ∨ (lam 0 = 0 ∧ lam 2 < 0)
  · let b' := b.reindex (Equiv.swap 0 2)
    let lam' : Fin 3 → ℝ := fun i ↦ -lam (Equiv.swap (0 : Fin 3) 2 i)
    have hsw0 : (Equiv.swap (0 : Fin 3) 2) 0 = 2 := by decide
    have hsw1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
    have hsw2 : (Equiv.swap (0 : Fin 3) 2) 2 = 0 := by decide
    have hdiag : ∀ x : E, diagQuad3 b' lam' x = -diagQuad3 b lam x := fun x ↦ by
      simp only [diagQuad3, b', lam', OrthonormalBasis.reindex_apply, Equiv.symm_swap,
        hsw0, hsw1, hsw2]; ring
    have h02' : lam' 0 = 0 → lam' 2 = 0 := fun h0 ↦ by
      have hlam20 : lam 2 = 0 := by dsimp [lam'] at h0; rw [hsw0] at h0; linarith
      rcases hflip with _ | ⟨_, h2neg⟩; exacts [by linarith, absurd hlam20 h2neg.ne]
    obtain ⟨γ, hcont, hmem, h0, h1⟩ := brickman_path_nonneg_mid b' lam'
      (by dsimp [lam']; rw [hsw2]; linarith)
      (by rcases hflip with _ | _ <;> dsimp [lam'] <;> rw [hsw1] <;> linarith)
      (by dsimp [lam']; rw [hsw1, hsw0]; linarith) h02' hu₁ hu₂
      (by rw [hdiag, hQ₁, neg_zero]) (by rw [hdiag, hQ₂, neg_zero])
    exact ⟨γ, hcont, fun t ht ↦ ⟨(hmem t ht).1, by
      have hz := (hmem t ht).2; rwa [hdiag, neg_eq_zero] at hz⟩, h0, h1⟩
  · push Not at hflip
    exact brickman_path_nonneg_mid b lam hl2 hflip.1 hl10
      (fun h0 ↦ le_antisymm hl2 (hflip.2 h0)) hu₁ hu₂ hQ₁ hQ₂

private lemma exists_le_submodule_finrank_eq_three {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hE : 3 ≤ Module.finrank ℝ E)
    (W : Submodule ℝ E) (hW : Module.finrank ℝ W ≤ 3) :
    ∃ W' : Submodule ℝ E, W ≤ W' ∧ Module.finrank ℝ W' = 3 := by
  have haux : ∀ k : ℕ, ∀ V : Submodule ℝ E, 3 - Module.finrank ℝ V = k →
      Module.finrank ℝ V ≤ 3 → ∃ W' : Submodule ℝ E, V ≤ W' ∧ Module.finrank ℝ W' = 3 := by
    intro k; induction k with
    | zero => intro V hk _; exact ⟨V, le_rfl, by omega⟩
    | succ k ih =>
      intro V hk hV
      have hVlt : Module.finrank ℝ V < 3 := by omega
      have hVne : V ≠ ⊤ := fun htop ↦ by rw [htop, finrank_top] at hVlt; omega
      obtain ⟨z, hz⟩ : ∃ z : E, z ∉ V := by by_contra! h; exact hVne (Submodule.eq_top_iff'.mpr h)
      have hz0 : z ≠ 0 := fun h0 ↦ hz (h0 ▸ V.zero_mem)
      have hdisj : V ⊓ Submodule.span ℝ {z} = ⊥ := by
        rw [eq_bot_iff]; intro w ⟨hwV, hwS⟩
        rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hwS; obtain ⟨a, rfl⟩ := hwS
        by_cases ha : a = 0; · simp [ha]
        · exfalso; exact hz (by simpa [smul_smul, inv_mul_cancel₀ ha] using V.smul_mem a⁻¹ hwV)
      have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq V (Submodule.span ℝ {z})
      rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hz0] at hdim_sum
      obtain ⟨W', hVW', hW'⟩ := ih (V ⊔ Submodule.span ℝ {z}) (by omega) (by omega)
      exact ⟨W', le_trans le_sup_left hVW', hW'⟩
  exact haux (3 - Module.finrank ℝ W) W rfl hW

/-- **Brickman's Theorem (dimension 3)**: for symmetric `A₁, A₂ : E →L[ℝ] E` on a finite-dimensional
real inner product space `E` with `Module.finrank ℝ E = 3`, the unit-sphere joint range
`{(⟪u, A₁ u⟫_ℝ, ⟪u, A₂ u⟫_ℝ) | u ∈ Metric.sphere 0 1}` is convex in `ℝ × ℝ`. -/
theorem convex_image_sphere_inner_pair_of_finrank_eq_three {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 3)
    {A₁ A₂ : E →L[ℝ] E} (hA₁ : (A₁ : E →ₗ[ℝ] E).IsSymmetric)
    (hA₂ : (A₂ : E →ₗ[ℝ] E).IsSymmetric) :
    Convex ℝ ((fun u : E ↦ (⟪u, A₁ u⟫_ℝ, ⟪u, A₂ u⟫_ℝ)) '' Metric.sphere 0 1) := by
  rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ a b ha hb hab
  have hu₁n : ‖u₁‖ = 1 := by simpa using hu₁
  have hu₂n : ‖u₂‖ = 1 := by simpa using hu₂
  by_cases hp : (⟪u₁, A₁ u₁⟫_ℝ, ⟪u₁, A₂ u₁⟫_ℝ) = (⟪u₂, A₁ u₂⟫_ℝ, ⟪u₂, A₂ u₂⟫_ℝ)
  · exact ⟨u₁, hu₁, by dsimp only; rw [← hp, ← add_smul, hab, one_smul]⟩
  · let α := ⟪u₂, A₂ u₂⟫_ℝ - ⟪u₁, A₂ u₁⟫_ℝ; let β := ⟪u₁, A₁ u₁⟫_ℝ - ⟪u₂, A₁ u₂⟫_ℝ
    have hαβ : 0 < α ^ 2 + β ^ 2 := by
      by_contra! hle; exact hp (Prod.ext (by dsimp [β]; nlinarith [sq_nonneg α, sq_nonneg β])
        (by dsimp [α]; nlinarith [sq_nonneg α, sq_nonneg β]))
    let C := α • A₁ + β • A₂; let D := (-β) • A₁ + α • A₂; let c := ⟪u₁, C u₁⟫_ℝ
    have hc₂ : ⟪u₂, C u₂⟫_ℝ = c := by
      simp only [C, c, add_apply, smul_apply, inner_add_right, real_inner_smul_right]
      dsimp [α, β]; ring
    let T := C - c • (1 : E →L[ℝ] E)
    have hTsymm : (T : E →ₗ[ℝ] E).IsSymmetric :=
      ((hA₁.smul (star_trivial α)).add (hA₂.smul (star_trivial β))).sub
        (LinearMap.IsSymmetric.one.smul (star_trivial c))
    let eB := hTsymm.eigenvectorBasis hdim; let lam := hTsymm.eigenvalues hdim
    have hTdiag : ∀ x : E, ⟪x, T x⟫_ℝ = diagQuad3 eB lam x := fun x ↦ by
      have hrep := eB.sum_repr' x; have hbb := orthonormal_iff_ite.mp eB.orthonormal
      have hTx : T x = ∑ j : Fin 3, (lam j * ⟪eB j, x⟫_ℝ) • eB j := by
        conv_lhs => rw [← hrep]
        rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [map_smul]
        change ⟪eB j, x⟫_ℝ • (T : E →ₗ[ℝ] E) (eB j) = (lam j * ⟪eB j, x⟫_ℝ) • eB j
        rw [hTsymm.apply_eigenvectorBasis hdim j, smul_smul, mul_comm]; rfl
      calc ⟪x, T x⟫_ℝ
          = ⟪∑ i : Fin 3, ⟪eB i, x⟫_ℝ • eB i,
              ∑ j : Fin 3, (lam j * ⟪eB j, x⟫_ℝ) • eB j⟫_ℝ := by rw [hTx]; nth_rw 1 [← hrep]
        _ = diagQuad3 eB lam x := by
              rw [Fin.sum_univ_three, Fin.sum_univ_three]; simp only [inner_add_left,
                inner_add_right, real_inner_smul_left, real_inner_smul_right, hbb]
              dsimp [diagQuad3]; ring
    obtain ⟨γ, hγcont, hγmem, hγ0, hγ1⟩ := brickman_path_of_eigenbasis eB lam
      (hTsymm.eigenvalues_antitone hdim (by decide)) (hTsymm.eigenvalues_antitone hdim (by decide))
      hu₁n hu₂n (by rw [← hTdiag]; simp [T, c, inner_sub_right, real_inner_smul_right, hu₁n])
      (by rw [← hTdiag]; simp [T, hc₂, inner_sub_right, real_inner_smul_right, hu₂n])
    let g : ℝ → ℝ := fun t ↦ ⟪γ t, D (γ t)⟫_ℝ
    let target := a * ⟪u₁, D u₁⟫_ℝ + b * ⟪u₂, D u₂⟫_ℝ
    have hg0 : g 0 = ⟪u₁, D u₁⟫_ℝ := by simp [g, hγ0]
    have hg1 : g 1 = ⟪u₂, D u₂⟫_ℝ := by rcases hγ1 with h | h <;> simp [g, h]
    have htarget : target ∈ g '' Icc (0 : ℝ) 1 := by
      rw [← Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      refine intermediate_value_uIcc (hγcont.inner (D.continuous.comp hγcont)).continuousOn ?_
      change target ∈ Set.uIcc (g 0) (g 1)
      rw [hg0, hg1]; exact (convex_Icc _ _) Set.left_mem_uIcc Set.right_mem_uIcc ha hb hab
    obtain ⟨t, ht, hgt⟩ := htarget; obtain ⟨hnorm_t, hQt⟩ := hγmem t ht
    let u := γ t; have hun : ‖u‖ = 1 := hnorm_t
    have hCu : α * ⟪u, A₁ u⟫_ℝ + β * ⟪u, A₂ u⟫_ℝ = c := by
      simpa [T, C, inner_sub_right, inner_add_right, real_inner_smul_right, hun, sub_eq_zero]
        using (hTdiag u).trans hQt
    have hc1 : α * ⟪u₁, A₁ u₁⟫_ℝ + β * ⟪u₁, A₂ u₁⟫_ℝ = c := by
      simp [c, C, inner_add_right, real_inner_smul_right]
    have hc2' : α * ⟪u₂, A₁ u₂⟫_ℝ + β * ⟪u₂, A₂ u₂⟫_ℝ = c := by
      rw [← hc₂]; simp [C, inner_add_right, real_inner_smul_right]
    have hDu : -β * ⟪u, A₁ u⟫_ℝ + α * ⟪u, A₂ u⟫_ℝ =
        a * (-β * ⟪u₁, A₁ u₁⟫_ℝ + α * ⟪u₁, A₂ u₁⟫_ℝ) +
          b * (-β * ⟪u₂, A₁ u₂⟫_ℝ + α * ⟪u₂, A₂ u₂⟫_ℝ) := by
      simpa [D, g, target, inner_add_right, real_inner_smul_right] using hgt
    let x₁ := ⟪u, A₁ u⟫_ℝ - (a * ⟪u₁, A₁ u₁⟫_ℝ + b * ⟪u₂, A₁ u₂⟫_ℝ)
    let x₂ := ⟪u, A₂ u⟫_ℝ - (a * ⟪u₁, A₂ u₁⟫_ℝ + b * ⟪u₂, A₂ u₂⟫_ℝ)
    have hlin1 : α * x₁ + β * x₂ = 0 := by
      dsimp [x₁, x₂]; linear_combination hCu - a * hc1 - b * hc2' - c * hab
    have hlin2 : -β * x₁ + α * x₂ = 0 := by dsimp [x₁, x₂]; linear_combination hDu
    have hx₁ : x₁ = 0 := (mul_eq_zero.mp (by linear_combination α * hlin1 - β * hlin2 :
      (α ^ 2 + β ^ 2) * x₁ = 0)).resolve_left hαβ.ne'
    have hx₂ : x₂ = 0 := (mul_eq_zero.mp (by linear_combination β * hlin1 + α * hlin2 :
      (α ^ 2 + β ^ 2) * x₂ = 0)).resolve_left hαβ.ne'
    refine ⟨u, by simpa [u] using hun, Prod.ext ?_ ?_⟩
    · dsimp [x₁] at hx₁; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linarith
    · dsimp [x₂] at hx₂; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linarith

/-- **Brickman's Theorem (`N ≥ 3`)**: for symmetric `A₁, A₂ : E →L[ℝ] E` on a finite-dimensional
real inner product space `E` with `3 ≤ Module.finrank ℝ E`, the unit-sphere joint range is convex
in `ℝ × ℝ`. -/
theorem convex_image_sphere_inner_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : 3 ≤ Module.finrank ℝ E) {A₁ A₂ : E →L[ℝ] E}
    (hA₁ : (A₁ : E →ₗ[ℝ] E).IsSymmetric) (hA₂ : (A₂ : E →ₗ[ℝ] E).IsSymmetric) :
    Convex ℝ ((fun u : E ↦ (⟪u, A₁ u⟫_ℝ, ⟪u, A₂ u⟫_ℝ)) '' Metric.sphere 0 1) := by
  rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ a b ha hb hab
  let W₀ : Submodule ℝ E := Submodule.span ℝ {u₁} ⊔ Submodule.span ℝ {u₂}
  have hW₀_le : Module.finrank ℝ W₀ ≤ 3 := by
    have hs : ∀ v : E, Module.finrank ℝ (Submodule.span ℝ {v}) ≤ 1 := fun v ↦ by
      by_cases h : v = 0; · rw [h, Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
      · rw [finrank_span_singleton h]
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span ℝ {u₁}) (Submodule.span ℝ {u₂})
    have := hs u₁; have := hs u₂; dsimp [W₀]; omega
  obtain ⟨W, hW₀W, hWdim⟩ := exists_le_submodule_finrank_eq_three hdim W₀ hW₀_le
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  let A₁W := W.orthogonalProjectionOnto ∘L A₁ ∘L W.subtypeL
  let A₂W := W.orthogonalProjectionOnto ∘L A₂ ∘L W.subtypeL
  have hAW : ∀ {A : E →L[ℝ] E}, (A : E →ₗ[ℝ] E).IsSymmetric →
      ((W.orthogonalProjectionOnto ∘L A ∘L W.subtypeL : W →L[ℝ] W) : W →ₗ[ℝ] W).IsSymmetric :=
    fun {A} hA x y ↦ by
      change ⟪W.orthogonalProjectionOnto (A x), y⟫_ℝ = ⟪x, W.orthogonalProjectionOnto (A y)⟫_ℝ
      rw [W.inner_orthogonalProjectionOnto_eq_of_mem_right,
        W.inner_orthogonalProjectionOnto_eq_of_mem_left]; exact hA (x : E) (y : E)
  let w₁ : W := ⟨u₁, hW₀W (Submodule.mem_sup_left (Submodule.mem_span_singleton_self u₁))⟩
  let w₂ : W := ⟨u₂, hW₀W (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u₂))⟩
  have hpair : ∀ w : W, (⟪w, A₁W w⟫_ℝ, ⟪w, A₂W w⟫_ℝ) = (⟪(w : E), A₁ w⟫_ℝ, ⟪(w : E), A₂ w⟫_ℝ) :=
    fun w ↦ by simp [A₁W, A₂W]
  obtain ⟨w, hw_sph, hw_eq⟩ := (convex_image_sphere_inner_pair_of_finrank_eq_three hWdim
    (hAW hA₁) (hAW hA₂)) (mem_image_of_mem _ (show w₁ ∈ Metric.sphere (0 : W) 1 from hu₁))
    (mem_image_of_mem _ (show w₂ ∈ Metric.sphere (0 : W) 1 from hu₂)) ha hb hab
  exact ⟨(w : E), hw_sph, by dsimp only at hw_eq ⊢; rw [← hpair w, hw_eq, hpair w₁, hpair w₂]⟩

end ContinuousLinearMap

namespace Matrix

private lemma isSymmetric_toEuclideanLin_clm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) :
    (A.toEuclideanLin.toContinuousLinearMap :
      EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n).IsSymmetric :=
  isSymmetric_toEuclideanLin_iff.mpr (isHermitian_iff_isSymm.mpr hA)

/-- **Brickman's Theorem (3D matrix form)**: for real symmetric `3 × 3` matrices `A₁, A₂`, the
unit-sphere joint range `{(⟪u, A₁.toEuclideanLin u⟫_ℝ, ⟪u, A₂.toEuclideanLin u⟫_ℝ)}` on
`EuclideanSpace ℝ (Fin 3)` is convex. -/
theorem convex_image_sphere_quadFormPair_fin_three {A₁ A₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm) :
    Convex ℝ ((fun u : EuclideanSpace ℝ (Fin 3) ↦
      (⟪u, A₁.toEuclideanLin u⟫_ℝ, ⟪u, A₂.toEuclideanLin u⟫_ℝ)) '' Metric.sphere 0 1) := by
  simpa using ContinuousLinearMap.convex_image_sphere_inner_pair_of_finrank_eq_three
    finrank_euclideanSpace_fin (isSymmetric_toEuclideanLin_clm hA₁)
    (isSymmetric_toEuclideanLin_clm hA₂)

/-- **Brickman's Theorem (`N ≥ 3`, matrix form)**: for real symmetric matrices `A₁, A₂` on
`EuclideanSpace ℝ n` with `3 ≤ Fintype.card n`, the unit-sphere joint range is convex. -/
theorem convex_image_sphere_toEuclideanLin_pair {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 3 ≤ Fintype.card n) {A₁ A₂ : Matrix n n ℝ} (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm) :
    Convex ℝ ((fun u : EuclideanSpace ℝ n ↦
      (⟪u, A₁.toEuclideanLin u⟫_ℝ, ⟪u, A₂.toEuclideanLin u⟫_ℝ)) '' Metric.sphere 0 1) := by
  simpa using ContinuousLinearMap.convex_image_sphere_inner_pair
    (by simpa [finrank_euclideanSpace] using hn) (isSymmetric_toEuclideanLin_clm hA₁)
    (isSymmetric_toEuclideanLin_clm hA₂)

end Matrix

namespace Optimization

private lemma norm_eq_one_of_sq_sphere {E : Type*} [SeminormedAddCommGroup E] {x : E}
    (h : ‖x‖ ^ 2 = 1) : ‖x‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero).mp h

private lemma inner_matrix_toEuclideanLin_sphere {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (u : EuclideanSpace ℝ n) :
    ⟪u, M.toEuclideanLin u⟫_ℝ = u.ofLp ⬝ᵥ M *ᵥ u.ofLp := by
  simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.inner_apply,
    conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Positive `Fin 3` witness for Brickman's theorem: two non-commuting, indefinite real symmetric
`3 × 3` matrices whose unit-sphere joint range is convex and contains `(1, 0)`, `(-1, 0)`, and
their midpoint `(0, 0)`. -/
theorem exists_brickman_sphere_convex_fin_three :
    ∃ A₁ A₂ : Matrix (Fin 3) (Fin 3) ℝ,
      A₁.IsSymm ∧ A₂.IsSymm ∧ A₁ * A₂ ≠ A₂ * A₁ ∧ ¬ A₁.PosSemidef ∧ ¬ A₂.PosSemidef ∧
      (∀ p ∈ ({((1 : ℝ), (0 : ℝ)), (-1, 0), (0, 0)} : Set (ℝ × ℝ)),
        p ∈ ((fun u : EuclideanSpace ℝ (Fin 3) ↦
          (⟪u, A₁.toEuclideanLin u⟫_ℝ, ⟪u, A₂.toEuclideanLin u⟫_ℝ)) '' Metric.sphere 0 1)) ∧
      Convex ℝ ((fun u : EuclideanSpace ℝ (Fin 3) ↦
        (⟪u, A₁.toEuclideanLin u⟫_ℝ, ⟪u, A₂.toEuclideanLin u⟫_ℝ)) '' Metric.sphere 0 1) := by
  let A₁ := Matrix.diagonal (![1, -1, 0] : Fin 3 → ℝ)
  let A₂ := Matrix.of (![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]] : Fin 3 → Fin 3 → ℝ)
  have hA₁ : A₁.IsSymm := Matrix.isSymm_diagonal _
  have hA₂ : A₂.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A₂]
  have hnc : A₁ * A₂ ≠ A₂ * A₁ := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [A₁, A₂, Matrix.mul_apply, Fin.sum_univ_three] at h01; norm_num at h01
  have hnot1 : ¬ A₁.PosSemidef := fun h ↦ by
    have hq := h.dotProduct_mulVec_nonneg ![0, 1, 0]
    simp [A₁, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three] at hq; norm_num at hq
  have hnot2 : ¬ A₂.PosSemidef := fun h ↦ by
    have hq := h.dotProduct_mulVec_nonneg ![1, -1, 0]
    simp [A₂, dotProduct, Matrix.mulVec, Fin.sum_univ_three] at hq; norm_num at hq
  have hmem : ∀ (v : Fin 3 → ℝ) (p : ℝ × ℝ), v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 →
      v ⬝ᵥ A₁ *ᵥ v = p.1 → v ⬝ᵥ A₂ *ᵥ v = p.2 → p ∈ ((fun u : EuclideanSpace ℝ (Fin 3) ↦
        (⟪u, A₁.toEuclideanLin u⟫_ℝ, ⟪u, A₂.toEuclideanLin u⟫_ℝ)) '' Metric.sphere 0 1) :=
    fun v p hv h1 h2 ↦ ⟨WithLp.toLp 2 v, by
      simp only [Metric.mem_sphere, dist_zero_right]; exact norm_eq_one_of_sq_sphere (by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simpa [Real.norm_eq_abs, sq_abs, add_assoc] using hv),
      Prod.ext (by dsimp only; rwa [inner_matrix_toEuclideanLin_sphere])
        (by dsimp only; rwa [inner_matrix_toEuclideanLin_sphere])⟩
  refine ⟨A₁, A₂, hA₁, hA₂, hnc, hnot1, hnot2, ?_,
    Matrix.convex_image_sphere_quadFormPair_fin_three hA₁ hA₂⟩
  rintro p (rfl | rfl | rfl)
  · exact hmem ![1, 0, 0] _ (by norm_num)
      (by simp [A₁, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three])
      (by simp [A₂, dotProduct, Matrix.mulVec, Fin.sum_univ_three])
  · exact hmem ![0, 1, 0] _ (by norm_num)
      (by simp [A₁, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three])
      (by simp [A₂, dotProduct, Matrix.mulVec, Fin.sum_univ_three])
  · exact hmem ![0, 0, 1] _ (by norm_num)
      (by simp [A₁, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three])
      (by simp [A₂, dotProduct, Matrix.mulVec, Fin.sum_univ_three])

/-- `Fin 2` non-convexity witness showing `3 ≤ N` is sharp in Brickman's unit-sphere theorem. -/
theorem exists_brickman_nonconvex_fin_two :
    ∃ A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ, A₁.IsSymm ∧ A₂.IsSymm ∧
      ¬ Convex ℝ ((fun u : EuclideanSpace ℝ (Fin 2) ↦
        (⟪u, A₁.toEuclideanLin u⟫_ℝ, ⟪u, A₂.toEuclideanLin u⟫_ℝ)) '' Metric.sphere 0 1) := by
  let A₁ := Matrix.diagonal (![1, -1] : Fin 2 → ℝ)
  let A₂ := Matrix.of (![![0, 1], ![1, 0]] : Fin 2 → Fin 2 → ℝ)
  refine ⟨A₁, A₂, Matrix.isSymm_diagonal _,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [A₂], fun hconv ↦ ?_⟩
  let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let u₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hu₁ : u₁ ∈ Metric.sphere 0 1 := by
    simpa using norm_eq_one_of_sq_sphere (by simp [u₁, EuclideanSpace.norm_sq_eq])
  have hu₂ : u₂ ∈ Metric.sphere 0 1 := by
    simpa using norm_eq_one_of_sq_sphere (by simp [u₂, EuclideanSpace.norm_sq_eq])
  obtain ⟨u, hu, heq⟩ := hconv (mem_image_of_mem _ hu₁) (mem_image_of_mem _ hu₂)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
  dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  rw [inner_matrix_toEuclideanLin_sphere, inner_matrix_toEuclideanLin_sphere,
    inner_matrix_toEuclideanLin_sphere] at h1 h2
  have hq1 : u.ofLp 0 ^ 2 - u.ofLp 1 ^ 2 = 0 := by
    simp only [A₁, u₁, u₂, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h1; linarith
  have hq2 : 2 * u.ofLp 0 * u.ofLp 1 = 0 := by
    simp only [A₂, u₁, u₂, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h2; linarith
  have husq : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq u; rw [show ‖u‖ = 1 by simpa using hu, one_pow,
      Fin.sum_univ_two] at h; simpa [Real.norm_eq_abs, sq_abs] using h.symm
  rcases mul_eq_zero.mp (by linarith : u.ofLp 0 * u.ofLp 1 = 0) with h | h <;> nlinarith

end Optimization
