/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Optimization.Conic.PolyakSLemma

/-!
# All-Dimension Positive Semidefinite Two-Form $\mathcal{S}$-Lemma

Unlike general indefinite two-constraint quadratic problems over `ℝ` (where unit-sphere joint-range
convexity and the homogeneous two-multiplier $\mathcal{S}$-lemma can fail in dimension `2`),
norm-ball containment for the intersection of two positive semidefinite quadratic ellipsoids
`{x | ⟪x, A₁ x⟫_ℝ ≤ ε ^ 2 ∧ ⟪x, A₂ x⟫_ℝ ≤ η ^ 2}` with trivial common kernel and strictly positive
radii admits an exact semidefinite multiplier characterization in **every** finite dimension
`N ≥ 0` (including `N ∈ {0, 1, 2}`). All results in this module are proved under standard Lean
axioms:

1. **All-dimension PSD two-form $\mathcal{S}$-lemma (`Optimization.psd_two_quad_sLemma_iff`)**:
   combines Polyak's two-constraint $\mathcal{S}$-lemma in dimensions `N ≥ 3` (with `A₁ + A₂ ≻ 0`
   from `ker A₁ ⊓ ker A₂ = ⊥` and Slater point `0`) with direct coordinate analysis in dimensions
   `0` and `1`, and planar ellipse / boundary-ray separation in dimension `2`.
2. **Two-dimensional non-vacuity and sharpness witnesses**: an explicit `Fin 2` witness below
   Brickman's `3 ≤ N` threshold (`Optimization.exists_psd_two_quad_sLemma_witness_fin_two`), a
   common-kernel sharpness witness showing unboundedness and Loewner infeasibility when
   `ker A₁ ⊓ ker A₂ ≠ ⊥` (`Optimization.exists_psd_two_quad_sLemma_ker_sharpness_fin_two`), and a
   degenerate-radius sharpness witness showing failure of multiplier duality at `ε = 0` even when
   `ker A₁ ⊓ ker A₂ = ⊥` (`Optimization.exists_psd_two_quad_sLemma_eps_pos_sharpness_fin_two`).

## Main declarations

- `Optimization.psd_two_quad_sLemma_iff`: unconditional all-dimension (`N ≥ 0`) positive
  semidefinite two-form $\mathcal{S}$-lemma / norm-ball SDP duality equivalence.
- `Optimization.exists_psd_two_quad_sLemma_witness_fin_two`: positive `Fin 2` witness with rank-1
  positive semidefinite operators satisfying `ker A₁ ⊓ ker A₂ = ⊥`.
- `Optimization.exists_psd_two_quad_sLemma_ker_sharpness_fin_two`: `Fin 2` witness showing
  necessity of `ker A₁ ⊓ ker A₂ = ⊥` for norm-ball containment and Loewner dominance.
- `Optimization.exists_psd_two_quad_sLemma_eps_pos_sharpness_fin_two`: `Fin 2` witness showing
  necessity of strict positivity `0 < ε` for strong multiplier duality.
-/

public section
noncomputable section
open Set
open scoped InnerProductSpace Matrix

namespace Optimization

private lemma norm_eq_one_of_sq {E : Type*} [SeminormedAddCommGroup E] {x : E}
    (h : ‖x‖ ^ 2 = 1) : ‖x‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero).mp h

private lemma inner_matrix_toEuclideanLin {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (u : EuclideanSpace ℝ n) :
    ⟪u, M.toEuclideanLin u⟫_ℝ = u.ofLp ⬝ᵥ M *ᵥ u.ofLp := by
  simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.inner_apply,
    conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma inner_self_eq_zero_imp_apply_eq_zero_of_isPositive {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A : E →L[ℝ] E} (hA : A.IsPositive)
    {x : E} (hx : ⟪x, A x⟫_ℝ = 0) : A x = 0 := by
  have hAx_x : ⟪A x, x⟫_ℝ = 0 := by rwa [hA.isSymmetric.apply_clm x x]
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * ⟪A (A x), A x⟫_ℝ + 2 * t * ‖A x‖ ^ 2 := fun t ↦ by
    have h0 := hA.inner_nonneg_left (t • A x + x)
    have hsym : ⟪A x, A x⟫_ℝ = ‖A x‖ ^ 2 := real_inner_self_eq_norm_sq _
    have hcross2 : ⟪A (A x), x⟫_ℝ = ‖A x‖ ^ 2 := by rw [hA.isSymmetric.apply_clm (A x) x, hsym]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hAx_x, hsym, hcross2] at h0; linarith
  let M : ℝ := |⟪A (A x), A x⟫_ℝ| + 1; have hM : 0 < M := by positivity
  let t : ℝ := -(‖A x‖ ^ 2) / M; have hval := hquad t
  have ht2 : t ^ 2 * ⟪A (A x), A x⟫_ℝ ≤ t ^ 2 * M :=
    mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (by linarith)) (sq_nonneg t)
  have ht2M : t ^ 2 * M = ‖A x‖ ^ 4 / M := by dsimp [t]; field_simp [hM.ne']
  have h2t : 2 * t * ‖A x‖ ^ 2 = -2 * (‖A x‖ ^ 4 / M) := by dsimp [t]; field_simp [hM.ne']
  have h4 : ‖A x‖ ^ 4 = 0 := (div_eq_zero_iff.mp
    (le_antisymm (by linarith) (div_nonneg (pow_nonneg (norm_nonneg _) 4) hM.le))).resolve_right
    hM.ne'
  exact norm_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h4)

private lemma le_add_smul_of_sphere_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A₁ A₂ : E →L[ℝ] E} (hA₁ : A₁.IsPositive) (hA₂ : A₂.IsPositive) {c d : ℝ}
    (hsph : ∀ u : E, ‖u‖ = 1 → 1 ≤ c * ⟪u, A₁ u⟫_ℝ + d * ⟪u, A₂ u⟫_ℝ) :
    (1 : E →L[ℝ] E) ≤ c • A₁ + d • A₂ := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff]
  refine ⟨((hA₁.isSymmetric.smul (star_trivial c)).add
      (hA₂.isSymmetric.smul (star_trivial d))).sub LinearMap.IsSymmetric.one, fun x ↦ ?_⟩
  simp only [sub_apply, add_apply, smul_apply, one_apply_eq_self,
    inner_sub_left, inner_add_left, real_inner_smul_left, hA₁.isSymmetric.apply_clm _ _,
    hA₂.isSymmetric.apply_clm _ _, real_inner_self_eq_norm_sq]
  by_cases hx0 : x = 0; · simp [hx0]
  · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0; let u := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, hxn.ne']
    have hscale : ∀ A : E →L[ℝ] E, ⟪x, A x⟫_ℝ = ‖x‖ ^ 2 * ⟪u, A u⟫_ℝ := fun A ↦ by
      conv_lhs => rw [show x = ‖x‖ • u by simp [u, smul_smul, hxn.ne']]
      simp [map_smul, real_inner_smul_left, real_inner_smul_right, sq, mul_assoc]
    rw [hscale A₁, hscale A₂]; linarith [mul_nonneg (sub_nonneg.mpr (hsph u hu)) (sq_nonneg ‖x‖)]

private lemma le_one_smul_add_eval {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A₁ A₂ : E →L[ℝ] E} (hA₁ : A₁.IsPositive) (hA₂ : A₂.IsPositive) {c d : ℝ}
    (hle : (1 : E →L[ℝ] E) ≤ c • A₁ + d • A₂) (x : E) :
    ‖x‖ ^ 2 ≤ c * ⟪x, A₁ x⟫_ℝ + d * ⟪x, A₂ x⟫_ℝ := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff] at hle; have hx := hle.2 x
  simp only [sub_apply, add_apply, smul_apply, one_apply_eq_self, inner_sub_left,
    inner_add_left, real_inner_smul_left, hA₁.isSymmetric.apply_clm _ _,
    hA₂.isSymmetric.apply_clm _ _, real_inner_self_eq_norm_sq] at hx
  linarith

private lemma exists_unit_sq_diff_prod {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ u₀ v₀ : ℝ, u₀ ^ 2 + v₀ ^ 2 = 1 ∧ u₀ ^ 2 - v₀ ^ 2 = c ∧ 2 * u₀ * v₀ = s := by
  have hc_le : c ≤ 1 := by nlinarith [sq_nonneg s]
  have hc_ge : -1 ≤ c := by nlinarith [sq_nonneg s]
  let σ : ℝ := if 0 ≤ s then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by by_cases hs : 0 ≤ s <;> simp [σ, hs]
  let u₀ := Real.sqrt ((1 + c) / 2); let v₀ := σ * Real.sqrt ((1 - c) / 2)
  have hu₀_sq : u₀ ^ 2 = (1 + c) / 2 := Real.sq_sqrt (by linarith)
  have hv₀_sq : v₀ ^ 2 = (1 - c) / 2 := by
    dsimp [v₀]; rw [mul_pow, hσ_sq, one_mul, Real.sq_sqrt (by linarith)]
  refine ⟨u₀, v₀, by linarith, by linarith, ?_⟩
  have hprod_sq : (2 * u₀ * v₀) ^ 2 = s ^ 2 := by
    calc (2 * u₀ * v₀) ^ 2 = 4 * u₀ ^ 2 * v₀ ^ 2 := by ring
      _ = 4 * ((1 + c) / 2) * ((1 - c) / 2) := by rw [hu₀_sq, hv₀_sq]
      _ = s ^ 2 := by linarith
  have hrt := mul_nonneg (Real.sqrt_nonneg ((1 + c) / 2)) (Real.sqrt_nonneg ((1 - c) / 2))
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hprod_sq with hEq | hNeg; · exact hEq
  · by_cases hs : 0 ≤ s
    · linarith [show 0 ≤ 2 * u₀ * v₀ by
        dsimp [u₀, v₀, σ]; simp only [hs, ↓reduceIte, one_mul]; linarith]
    · push Not at hs; linarith [show 2 * u₀ * v₀ ≤ 0 by
        dsimp [u₀, v₀, σ]; simp only [not_le.mpr hs, ↓reduceIte, neg_mul, one_mul]; linarith]

private lemma sphere_exists_norm_one_add_smul {z₀ v : EuclideanSpace ℝ (Fin 2)}
    (hz₀ : ‖z₀‖ ≤ 1) (hv : v ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ z₀ + t • v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv; let T := 2 / ‖v‖
  have hTpos : 0 < T := div_pos (by norm_num) hvpos
  have hgT : 1 ≤ ‖z₀ + T • v‖ := by
    have htri : ‖T • v‖ ≤ ‖z₀ + T • v‖ + ‖z₀‖ :=
      (congrArg norm (by abel : T • v = (z₀ + T • v) - z₀)).trans_le (norm_sub_le _ _)
    have hTv : ‖T • v‖ = 2 := by
      rw [norm_smul, Real.norm_of_nonneg hTpos.le]; dsimp [T]; exact div_mul_cancel₀ 2 hvpos.ne'
    linarith
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc hTpos.le
    ((continuous_const.add (continuous_id.smul continuous_const)).norm).continuousOn
    ⟨by simpa using hz₀, hgT⟩
  exact ⟨t, ht.1, by simpa using hgt⟩

private lemma strongDual_pair_eval (f : StrongDual ℝ (ℝ × ℝ)) (x y : ℝ) :
    f (x, y) = f (1, 0) * x + f (0, 1) * y := by
  have hdec : (x, y) = x • (1, 0) + y • (0, 1) := by ext <;> simp
  conv_lhs => rw [hdec]
  simp only [map_add, map_smul, smul_eq_mul]; ring

private lemma hahn_banach_open_rect_coeffs {f : StrongDual ℝ (ℝ × ℝ)} {a b s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hfU : ∀ p : ℝ × ℝ, p.1 < a → p.2 < b → f p < s) :
    0 ≤ f (1, 0) ∧ 0 ≤ f (0, 1) ∧ 0 < s ∧ f (1, 0) * a + f (0, 1) * b ≤ s := by
  let c₀ := f (1, 0); let d₀ := f (0, 1)
  have hside : ∀ (p : ℝ → ℝ × ℝ) (u c : ℝ), (∀ δ > 0, (p δ).1 < a ∧ (p δ).2 < b) →
      (∀ δ : ℝ, f (p δ) = c * u - c * δ) → 0 ≤ c := fun p u c hp hfp ↦ by
    by_contra! hn
    have hδ : 0 < (|s| + |c * u| + 1) / (-c) := div_pos (by positivity) (by linarith)
    obtain ⟨hp1, hp2⟩ := hp _ hδ; have hlt := hfU _ hp1 hp2
    rw [hfp, show c * u - c * ((|s| + |c * u| + 1) / (-c)) = c * u + (|s| + |c * u| + 1) by
      field_simp [hn.ne]; ring] at hlt
    linarith [le_abs_self s, neg_abs_le (c * u)]
  have hc₀ : 0 ≤ c₀ := hside (fun δ ↦ (a - δ, 0)) a c₀ (fun δ hδ ↦ ⟨by linarith, hb⟩)
    fun δ ↦ by rw [strongDual_pair_eval]; dsimp [c₀]; ring
  have hd₀ : 0 ≤ d₀ := hside (fun δ ↦ (0, b - δ)) b d₀ (fun δ hδ ↦ ⟨ha, by linarith⟩)
    fun δ ↦ by rw [strongDual_pair_eval]; dsimp [d₀]; ring
  have hs : 0 < s := by
    have h0 := hfU (0, 0) ha hb; rw [strongDual_pair_eval, mul_zero, mul_zero, add_zero] at h0
    exact h0
  refine ⟨hc₀, hd₀, hs, ?_⟩
  by_contra! hgt
  let diff := c₀ * a + d₀ * b - s; let δ := diff / (2 * (c₀ + d₀ + 1))
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  have hlt := hfU (a - δ, b - δ) (by linarith) (by linarith); rw [strongDual_pair_eval] at hlt
  have hcalc : (c₀ + d₀ + 1) * δ = diff / 2 := by
    dsimp [δ]; field_simp [show c₀ + d₀ + 1 ≠ 0 by positivity]
  linarith

private lemma exists_ne_zero_lin2_ker (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ × ℝ)
    {d₁ k₁ d₂ k₂ : ℝ} (hL : ∀ z, L z = (d₁ * z 0 + k₁ * z 1, d₂ * z 0 + k₂ * z 1))
    (hdet : d₁ * k₂ - k₁ * d₂ = 0) :
    ∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧ L v = 0 := by
  by_cases h1 : d₁ = 0 ∧ k₁ = 0
  · by_cases h2' : d₂ = 0 ∧ k₂ = 0
    · refine ⟨WithLp.toLp 2 ![1, 0], fun h0 ↦ ?_,
        by rw [hL]; ext <;> simp [h1.1, h1.2, h2'.1, h2'.2]⟩
      have h00 : (1 : ℝ) = 0 := by simpa using congrFun (congrArg WithLp.ofLp h0) 0
      norm_num at h00
    · refine ⟨WithLp.toLp 2 ![-k₂, d₂], fun h0 ↦ ?_, by rw [hL]; ext <;> simp [h1.1, h1.2]; ring⟩
      have h00 : -k₂ = 0 := by simpa using congrFun (congrArg WithLp.ofLp h0) 0
      have h01 : d₂ = 0 := by simpa using congrFun (congrArg WithLp.ofLp h0) 1
      exact h2' ⟨h01, by linarith⟩
  · refine ⟨WithLp.toLp 2 ![-k₁, d₁], fun h0 ↦ ?_, ?_⟩
    · have h00 : -k₁ = 0 := by simpa using congrFun (congrArg WithLp.ofLp h0) 0
      have h01 : d₁ = 0 := by simpa using congrFun (congrArg WithLp.ofLp h0) 1
      exact h1 ⟨h01, by linarith⟩
    · rw [hL]; ext <;> simp
      · ring
      · linear_combination hdet

private lemma psd_two_quad_finrank_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (h2 : Module.finrank ℝ E = 2) {A₁ A₂ : E →L[ℝ] E}
    (hA₁ : A₁.IsPositive) (hA₂ : A₂.IsPositive)
    {ε η γ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hγ : 0 < γ)
    (himp : ∀ x : E, ⟪x, A₁ x⟫_ℝ ≤ ε ^ 2 → ⟪x, A₂ x⟫_ℝ ≤ η ^ 2 → ‖x‖ ^ 2 ≤ γ) :
    ∃ c ≥ 0, ∃ d ≥ 0, c * ε ^ 2 + d * η ^ 2 ≤ γ ∧ (1 : E →L[ℝ] E) ≤ c • A₁ + d • A₂ := by
  let b : OrthonormalBasis (Fin 2) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr h2)
  let e₀ := b 0; let e₁ := b 1; have hbb := orthonormal_iff_ite.mp b.orthonormal
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by simp [e₀, e₁, hbb]
  have he₁₀ : ⟪e₁, e₀⟫_ℝ = 0 := by rwa [real_inner_comm]
  let m₁ := (⟪e₀, A₁ e₀⟫_ℝ + ⟪e₁, A₁ e₁⟫_ℝ) / 2
  let d₁ := (⟪e₀, A₁ e₀⟫_ℝ - ⟪e₁, A₁ e₁⟫_ℝ) / 2; let k₁ := ⟪e₀, A₁ e₁⟫_ℝ
  let m₂ := (⟪e₀, A₂ e₀⟫_ℝ + ⟪e₁, A₂ e₁⟫_ℝ) / 2
  let d₂ := (⟪e₀, A₂ e₀⟫_ℝ - ⟪e₁, A₂ e₁⟫_ℝ) / 2; let k₂ := ⟪e₀, A₂ e₁⟫_ℝ
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun z ↦ (d₁ * z 0 + k₁ * z 1, d₂ * z 0 + k₂ * z 1)
      map_add' := fun _ _ ↦ by ext <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext <;> simp <;> ring }
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun z ↦ (m₁, m₂) + L z
  have hquad_eval : ∀ x₀ x₁ : ℝ, x₀ ^ 2 + x₁ ^ 2 = 1 →
      (⟪x₀ • e₀ + x₁ • e₁, A₁ (x₀ • e₀ + x₁ • e₁)⟫_ℝ,
       ⟪x₀ • e₀ + x₁ • e₁, A₂ (x₀ • e₀ + x₁ • e₁)⟫_ℝ) =
      φ (WithLp.toLp 2 ![x₀ ^ 2 - x₁ ^ 2, 2 * x₀ * x₁]) := fun x₀ x₁ hxsq ↦ by
    have h10 : ⟪e₁, A₁ e₀⟫_ℝ = k₁ := by rw [← hA₁.isSymmetric.apply_clm e₁ e₀, real_inner_comm]
    have h20 : ⟪e₁, A₂ e₀⟫_ℝ = k₂ := by rw [← hA₂.isSymmetric.apply_clm e₁ e₀, real_inner_comm]
    ext <;> simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, h10, h20]
    · change _ = m₁ + (d₁ * (x₀ ^ 2 - x₁ ^ 2) + k₁ * (2 * x₀ * x₁))
      dsimp [m₁, d₁, k₁]; linear_combination ((⟪e₀, A₁ e₀⟫_ℝ + ⟪e₁, A₁ e₁⟫_ℝ) / 2) * hxsq
    · change _ = m₂ + (d₂ * (x₀ ^ 2 - x₁ ^ 2) + k₂ * (2 * x₀ * x₁))
      dsimp [m₂, d₂, k₂]; linear_combination ((⟪e₀, A₂ e₀⟫_ℝ + ⟪e₁, A₂ e₁⟫_ℝ) / 2) * hxsq
  let U : Set (ℝ × ℝ) := (Set.Iio (ε ^ 2 / γ)) ×ˢ (Set.Iio (η ^ 2 / γ))
  have hS_miss_U : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, φ z ∉ U := by
    intro z hz hU
    have hzsq : z 0 ^ 2 + z 1 ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq z; rw [show ‖z‖ = 1 by simpa using hz, one_pow,
        Fin.sum_univ_two] at h; simpa [Real.norm_eq_abs, sq_abs] using h.symm
    obtain ⟨x₀, x₁, hxsq, hxdiff, hxprod⟩ := exists_unit_sq_diff_prod hzsq
    let u := x₀ • e₀ + x₁ • e₁
    have hun : ‖u‖ = 1 := norm_eq_one_of_sq <| by
      have h0 : ⟪e₀, e₀⟫_ℝ = 1 := by simp [e₀]
      have h1 : ⟪e₁, e₁⟫_ℝ = 1 := by simp [e₁]
      rw [← real_inner_self_eq_norm_sq]; simp only [u, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, h0, h1, he₀₁, he₁₀]; nlinarith
    have huU : ⟪u, A₁ u⟫_ℝ < ε ^ 2 / γ ∧ ⟪u, A₂ u⟫_ℝ < η ^ 2 / γ := by
      have hzeq : WithLp.toLp 2 ![x₀ ^ 2 - x₁ ^ 2, 2 * x₀ * x₁] = z := by
        ext i; fin_cases i; exacts [hxdiff, hxprod]
      change (⟪u, A₁ u⟫_ℝ, ⟪u, A₂ u⟫_ℝ) ∈ U
      rw [show (⟪u, A₁ u⟫_ℝ, ⟪u, A₂ u⟫_ℝ) = φ z from hzeq ▸ hquad_eval x₀ x₁ hxsq]; exact hU
    have hbox : ∀ {y c : ℝ}, 0 ≤ y → y < c / γ → γ < (if y = 0 then γ + 1 else c / y) ∧
        ∀ r : ℝ, r ≤ (if y = 0 then γ + 1 else c / y) → 0 ≤ r → r * y ≤ c := by
      intro y c hy hlt; by_cases hy0 : y = 0
      · simp only [hy0, ↓reduceIte, lt_add_iff_pos_right, zero_lt_one, mul_zero, true_and]
        exact fun _ _ _ ↦ ((div_pos_iff_of_pos_right hγ).mp (hy0 ▸ hlt)).le
      · have hyp : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0); simp only [hy0, ↓reduceIte]
        exact ⟨(lt_div_iff₀ hyp).mpr (by linarith [(lt_div_iff₀ hγ).mp hlt]),
          fun r hr _ ↦ (le_div_iff₀ hyp).mp hr⟩
    obtain ⟨hr1_gt, hr1_le⟩ := hbox (hA₁.inner_nonneg_right u) huU.1
    obtain ⟨hr2_gt, hr2_le⟩ := hbox (hA₂.inner_nonneg_right u) huU.2
    let r := min (if ⟪u, A₁ u⟫_ℝ = 0 then γ + 1 else ε ^ 2 / ⟪u, A₁ u⟫_ℝ)
      (if ⟪u, A₂ u⟫_ℝ = 0 then γ + 1 else η ^ 2 / ⟪u, A₂ u⟫_ℝ)
    have hr_pos : 0 < r := lt_trans hγ (lt_min hr1_gt hr2_gt)
    have himp_r := himp (Real.sqrt r • u)
      (by simpa [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
        Real.mul_self_sqrt hr_pos.le] using hr1_le r (min_le_left _ _) hr_pos.le)
      (by simpa [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
        Real.mul_self_sqrt hr_pos.le] using hr2_le r (min_le_right _ _) hr_pos.le)
    have hxnorm : ‖Real.sqrt r • u‖ ^ 2 = r := by rw [norm_smul, mul_pow,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hr_pos.le, hun, one_pow, mul_one]
    linarith [lt_min hr1_gt hr2_gt]
  let K : Set (ℝ × ℝ) := φ '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hK_conv : Convex ℝ K := by
    have hK_eq : K = (fun p : ℝ × ℝ ↦ (m₁, m₂) + p) ''
        (L '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by rw [Set.image_image]
    rw [hK_eq]
    exact ((convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).linear_image L).translate _
  have hdisj : Disjoint U K := by
    rw [Set.disjoint_left]; rintro p hpU ⟨z₀, hz₀, rfl⟩
    have hz₀n : ‖z₀‖ ≤ 1 := by simpa using hz₀
    let det := d₁ * k₂ - k₁ * d₂
    by_cases hdet : det = 0
    · obtain ⟨v, hv0, hLv⟩ := exists_ne_zero_lin2_ker L (fun _ ↦ rfl) hdet
      obtain ⟨t, _, hsph⟩ := sphere_exists_norm_one_add_smul hz₀n hv0
      exact hS_miss_U (z₀ + t • v) hsph ((show φ (z₀ + t • v) = φ z₀ by
        dsimp [φ]; rw [map_add, map_smul, hLv, smul_zero, add_zero]) ▸ hpU)
    · let v := WithLp.toLp 2 ![(k₁ - k₂) / det, (d₂ - d₁) / det]; have hdet' : det ≠ 0 := hdet
      have hrow : ∀ a b : ℝ, a * ((k₁ - k₂) / det) + b * ((d₂ - d₁) / det) =
          (a * (k₁ - k₂) + b * (d₂ - d₁)) / det := fun _ _ ↦ by ring
      have hLv : L v = (-1, -1) := by
        ext
        · change d₁ * ((k₁ - k₂) / det) + k₁ * ((d₂ - d₁) / det) = -1
          rw [hrow, show d₁ * (k₁ - k₂) + k₁ * (d₂ - d₁) = -det by dsimp [det]; ring,
            neg_div, div_self hdet']
        · change d₂ * ((k₁ - k₂) / det) + k₂ * ((d₂ - d₁) / det) = -1
          rw [hrow, show d₂ * (k₁ - k₂) + k₂ * (d₂ - d₁) = -det by dsimp [det]; ring,
            neg_div, div_self hdet']
      have hv0 : v ≠ 0 := fun h0 ↦ by
        rw [h0, map_zero] at hLv; have := congrArg Prod.fst hLv; norm_num at this
      obtain ⟨t, _, hsph⟩ := sphere_exists_norm_one_add_smul hz₀n hv0
      have hφeq : φ (z₀ + t • v) = ((φ z₀).1 - t, (φ z₀).2 - t) := by
        dsimp [φ]; rw [map_add, map_smul, hLv]; ext <;> (simp; ring)
      refine hS_miss_U (z₀ + t • v) hsph ?_; rw [hφeq]
      exact Set.mk_mem_prod (show (φ z₀).1 - t < ε ^ 2 / γ by linarith [Set.mem_Iio.mp hpU.1])
        (show (φ z₀).2 - t < η ^ 2 / γ by linarith [Set.mem_Iio.mp hpU.2])
  obtain ⟨f, s, hfU, hfK⟩ := geometric_hahn_banach_open
    ((convex_Iio (ε ^ 2 / γ)).prod (convex_Iio (η ^ 2 / γ))) (isOpen_Iio.prod isOpen_Iio)
    hK_conv hdisj
  obtain ⟨hc₀, hd₀, hs_pos, hbound⟩ := hahn_banach_open_rect_coeffs
    (div_pos (sq_pos_of_pos hε) hγ) (div_pos (sq_pos_of_pos hη) hγ) fun p hp1 hp2 ↦ hfU p ⟨hp1, hp2⟩
  let c₀ := f (1, 0); let d₀ := f (0, 1)
  have hsph_ge : ∀ u : E, ‖u‖ = 1 → 1 ≤ (c₀ / s) * ⟪u, A₁ u⟫_ℝ + (d₀ / s) * ⟪u, A₂ u⟫_ℝ :=
    fun u hun ↦ by
      let x₀ := ⟪e₀, u⟫_ℝ; let x₁ := ⟪e₁, u⟫_ℝ
      have hu_rep : u = x₀ • e₀ + x₁ • e₁ := by
        have hrep := b.sum_repr' u; rw [Fin.sum_univ_two] at hrep; exact hrep.symm
      let z := WithLp.toLp 2 ![x₀ ^ 2 - x₁ ^ 2, 2 * x₀ * x₁]
      have hxsq : x₀ ^ 2 + x₁ ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq (b.repr u)
        rw [b.repr.norm_map, hun, one_pow, Fin.sum_univ_two, OrthonormalBasis.repr_apply_apply,
          OrthonormalBasis.repr_apply_apply] at h
        simpa [x₀, x₁, e₀, e₁, Real.norm_eq_abs, sq_abs] using h.symm
      have hz_mem : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_eq_one_of_sq <| by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only
          [z, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith).le
      have hu_ev : (⟪u, A₁ u⟫_ℝ, ⟪u, A₂ u⟫_ℝ) = φ z := by
        conv_lhs => rw [hu_rep]
        exact hquad_eval x₀ x₁ hxsq
      have hge := hfK _ ⟨z, hz_mem, hu_ev.symm⟩; rw [strongDual_pair_eval] at hge
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, one_le_div hs_pos]; exact hge
  refine ⟨c₀ / s, div_nonneg hc₀ hs_pos.le, d₀ / s, div_nonneg hd₀ hs_pos.le, ?_,
    le_add_smul_of_sphere_ge hA₁ hA₂ hsph_ge⟩
  have h1 : c₀ * ε ^ 2 + d₀ * η ^ 2 ≤ s * γ := by
    have := mul_le_mul_of_nonneg_right hbound hγ.le
    have h2' : (c₀ * (ε ^ 2 / γ) + d₀ * (η ^ 2 / γ)) * γ = c₀ * ε ^ 2 + d₀ * η ^ 2 := by
      field_simp [hγ.ne']
    linarith
  calc (c₀ / s) * ε ^ 2 + (d₀ / s) * η ^ 2 = (c₀ * ε ^ 2 + d₀ * η ^ 2) / s := by ring
    _ ≤ (s * γ) / s := div_le_div_of_nonneg_right h1 hs_pos.le
    _ = γ := mul_div_cancel_left₀ γ hs_pos.ne'

/-- **Unconditional All-Dimension PSD Two-Form $\mathcal{S}$-Lemma (`N ≥ 0`)**: for any
finite-dimensional real inner product space `E`, positive semidefinite operators `A₁, A₂` with
`ker A₁ ⊓ ker A₂ = ⊥`, and radii `ε, η, γ > 0`, norm-ball containment holds if and only if
`∃ c ≥ 0, ∃ d ≥ 0, c * ε ^ 2 + d * η ^ 2 ≤ γ ∧ 1 ≤ c • A₁ + d • A₂`. -/
theorem psd_two_quad_sLemma_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A₁ A₂ : E →L[ℝ] E} (hA₁ : A₁.IsPositive) (hA₂ : A₂.IsPositive)
    (hker : LinearMap.ker (A₁ : E →ₗ[ℝ] E) ⊓ LinearMap.ker (A₂ : E →ₗ[ℝ] E) = ⊥)
    {ε η γ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hγ : 0 < γ) :
    (∀ x : E, ⟪x, A₁ x⟫_ℝ ≤ ε ^ 2 → ⟪x, A₂ x⟫_ℝ ≤ η ^ 2 → ‖x‖ ^ 2 ≤ γ) ↔
      ∃ c ≥ 0, ∃ d ≥ 0, c * ε ^ 2 + d * η ^ 2 ≤ γ ∧ (1 : E →L[ℝ] E) ≤ c • A₁ + d • A₂ := by
  constructor
  · intro himp
    by_cases h3 : 3 ≤ Module.finrank ℝ E
    · have himp' : ∀ x : E, ⟪x, A₁ x⟫_ℝ + (-ε ^ 2) ≤ 0 → ⟪x, A₂ x⟫_ℝ + (-η ^ 2) ≤ 0 →
          ⟪x, (1 : E →L[ℝ] E) x⟫_ℝ + (-γ) ≤ 0 := fun x _ _ ↦ by
        rw [one_apply_eq_self, real_inner_self_eq_norm_sq]
        linarith [himp x (by linarith) (by linarith)]
      obtain ⟨c, hc, d, hd, hdom⟩ := (polyak_sLemma_clm_iff h3 LinearMap.IsSymmetric.one
        hA₁.isSymmetric hA₂.isSymmetric
        ⟨0, by simpa using sq_pos_of_pos hε, by simpa using sq_pos_of_pos hη⟩
        ⟨1, 1, fun x hx ↦ by
          simp only [one_smul, add_apply, inner_add_right]
          have := hA₁.inner_nonneg_right x; have := hA₂.inner_nonneg_right x; by_contra! hle
          exact hx (hker ▸ ⟨inner_self_eq_zero_imp_apply_eq_zero_of_isPositive hA₁ (by linarith),
            inner_self_eq_zero_imp_apply_eq_zero_of_isPositive hA₂ (by linarith)⟩ :
            x ∈ (⊥ : Submodule ℝ E))⟩).mp himp'
      obtain ⟨hlmi, _⟩ := (polyak_sLemma_clm_lmi_iff LinearMap.IsSymmetric.one
        hA₁.isSymmetric hA₂.isSymmetric).mp hdom
      exact ⟨c, hc, d, hd, by linarith, hlmi⟩
    · push Not at h3
      rcases (by omega : Module.finrank ℝ E = 0 ∨ Module.finrank ℝ E = 1 ∨
          Module.finrank ℝ E = 2) with h0 | h1 | h2
      · have hsub : Subsingleton E := Module.finrank_zero_iff.mp h0
        refine ⟨0, le_rfl, 0, le_rfl, by simp [hγ.le], ?_⟩
        rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff]
        exact ⟨((hA₁.isSymmetric.smul (star_trivial 0)).add
            (hA₂.isSymmetric.smul (star_trivial 0))).sub LinearMap.IsSymmetric.one,
          fun x ↦ by simp [Subsingleton.elim x 0]⟩
      · let b : OrthonormalBasis (Fin 1) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr h1)
        let e := b 0; have he : ‖e‖ = 1 := b.orthonormal.1 0
        have he0 : e ≠ 0 := b.orthonormal.ne_zero 0
        let lam₁ := ⟪e, A₁ e⟫_ℝ; let lam₂ := ⟪e, A₂ e⟫_ℝ
        have hlam₁ := hA₁.inner_nonneg_right e; have hlam₂ := hA₂.inner_nonneg_right e
        have hpos_sum : 0 < lam₁ + lam₂ := by
          by_contra! hle
          exact he0 (hker ▸ ⟨inner_self_eq_zero_imp_apply_eq_zero_of_isPositive hA₁ (by linarith),
            inner_self_eq_zero_imp_apply_eq_zero_of_isPositive hA₂ (by linarith)⟩ :
            e ∈ (⊥ : Submodule ℝ E))
        have hrep : ∀ x : E, x = ⟪e, x⟫_ℝ • e := fun x ↦ by
          have hr := b.sum_repr' x; rw [Fin.sum_univ_one] at hr; exact hr.symm
        have hqr : ∀ (A : E →L[ℝ] E) (x : E), ⟪x, A x⟫_ℝ = ⟪e, x⟫_ℝ ^ 2 * ⟪e, A e⟫_ℝ := fun A x ↦ by
          conv_lhs => rw [hrep x]
          simp [map_smul, real_inner_smul_left, real_inner_smul_right, sq, mul_assoc]
        have hnr : ∀ x : E, ‖x‖ ^ 2 = ⟪e, x⟫_ℝ ^ 2 := fun x ↦ by
          conv_lhs => rw [hrep x]
          rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, he, one_pow, mul_one]
        have hside : ∀ {P₁ P₂ : E →L[ℝ] E} {r₁ r₂ : ℝ}, P₁.IsPositive → P₂.IsPositive →
            0 < r₁ → 0 < r₂ → 0 < ⟪e, P₁ e⟫_ℝ →
            (⟪e, P₂ e⟫_ℝ = 0 ∨ r₁ ^ 2 / ⟪e, P₁ e⟫_ℝ ≤ r₂ ^ 2 / ⟪e, P₂ e⟫_ℝ) →
            (∀ x : E, ⟪x, P₁ x⟫_ℝ ≤ r₁ ^ 2 → ⟪x, P₂ x⟫_ℝ ≤ r₂ ^ 2 → ‖x‖ ^ 2 ≤ γ) →
            ∃ c ≥ 0, ∃ d ≥ 0, c * r₁ ^ 2 + d * r₂ ^ 2 ≤ γ ∧ (1 : E →L[ℝ] E) ≤ c • P₁ + d • P₂ :=
          fun {P₁ P₂ r₁ r₂} hP₁ hP₂ hr₁ _ h1p hle himpP ↦ by
            let t := r₁ / Real.sqrt ⟪e, P₁ e⟫_ℝ
            have ht2 : t ^ 2 = r₁ ^ 2 / ⟪e, P₁ e⟫_ℝ := by
              dsimp [t]; rw [div_pow, Real.sq_sqrt h1p.le]
            have ht := himpP (t • e)
              (by rw [hqr P₁, real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow,
                mul_one, ht2]; exact le_of_eq (div_mul_cancel₀ _ h1p.ne'))
              (by
                rw [hqr P₂, real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow,
                  mul_one, ht2]
                rcases hle with h2z | hle'; · rw [h2z, mul_zero]; positivity
                · exact (le_div_iff₀ (lt_of_le_of_ne (hP₂.inner_nonneg_right e) fun h0 ↦ by
                    rw [← h0, div_zero] at hle'
                    linarith [div_pos (sq_pos_of_pos hr₁) h1p])).mp hle')
            rw [hnr, real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow,
              mul_one, ht2] at ht
            refine ⟨1 / ⟪e, P₁ e⟫_ℝ, div_nonneg zero_le_one h1p.le, 0, le_rfl,
              by simpa [div_eq_mul_inv, mul_comm] using ht,
              le_add_smul_of_sphere_ge hP₁ hP₂ fun u hu ↦ ?_⟩
            have h1u : ⟪e, u⟫_ℝ ^ 2 = 1 := by rw [← hnr u, hu, one_pow]
            rw [hqr P₁ u, hqr P₂ u, h1u, one_mul, one_mul, zero_mul, add_zero,
              one_div_mul_cancel h1p.ne']
        by_cases h1b : lam₁ = 0 ∨ (0 < lam₂ ∧ η ^ 2 / lam₂ ≤ ε ^ 2 / lam₁)
        · obtain ⟨h2p, hle2⟩ : 0 < lam₂ ∧ (lam₁ = 0 ∨ η ^ 2 / lam₂ ≤ ε ^ 2 / lam₁) := by
            rcases h1b with h | h; · exact ⟨by linarith, Or.inl h⟩
            · exact ⟨h.1, Or.inr h.2⟩
          obtain ⟨d, hd, c, hc, _, hle⟩ :=
            hside hA₂ hA₁ hη hε h2p hle2 fun x h2x h1x ↦ himp x h1x h2x
          exact ⟨c, hc, d, hd, by linarith, by simpa [add_comm] using hle⟩
        · push Not at h1b; have h1p : 0 < lam₁ := lt_of_le_of_ne hlam₁ (Ne.symm h1b.1)
          exact hside hA₁ hA₂ hε hη h1p (by
            by_cases h2z : lam₂ = 0; · exact Or.inl h2z
            · exact Or.inr (le_of_lt (h1b.2 (lt_of_le_of_ne hlam₂ (Ne.symm h2z))))) himp
      · exact psd_two_quad_finrank_two h2 hA₁ hA₂ hε hη hγ himp
  · rintro ⟨c, hc, d, hd, hcd, hle⟩ x hx₁ hx₂
    nlinarith [le_one_smul_add_eval hA₁ hA₂ hle x]

private def diagFirstCLM (a : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Matrix.diagonal (![a, 0] : Fin 2 → ℝ)).toEuclideanLin.toContinuousLinearMap

private def onesCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Matrix.of (![![1, 1], ![1, 1]] : Fin 2 → Fin 2 → ℝ)).toEuclideanLin.toContinuousLinearMap

private lemma diagFirstCLM_quad (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, diagFirstCLM a x⟫_ℝ = a * x 0 ^ 2 := by
  change ⟪x, (Matrix.diagonal (![a, 0] : Fin 2 → ℝ)).toEuclideanLin x⟫_ℝ = _
  rw [inner_matrix_toEuclideanLin]
  simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]; ring

private lemma onesCLM_quad (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, onesCLM x⟫_ℝ = (x 0 + x 1) ^ 2 := by
  change ⟪x, (Matrix.of (![![1, 1], ![1, 1]] : Fin 2 → Fin 2 → ℝ)).toEuclideanLin x⟫_ℝ = _
  rw [inner_matrix_toEuclideanLin]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring

private lemma isPositive_diagFirstCLM {a : ℝ} (ha : 0 ≤ a) : (diagFirstCLM a).IsPositive := by
  have hS : (diagFirstCLM a :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal _))
  exact (ContinuousLinearMap.isPositive_iff _).mpr
    ⟨hS, fun x ↦ by rw [hS.apply_clm, diagFirstCLM_quad]; positivity⟩

private lemma isPositive_onesCLM : onesCLM.IsPositive := by
  have hsymm : (Matrix.of (![![1, 1], ![1, 1]] : Fin 2 → Fin 2 → ℝ)).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hS : (onesCLM : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hsymm)
  exact (ContinuousLinearMap.isPositive_iff _).mpr
    ⟨hS, fun x ↦ by rw [hS.apply_clm, onesCLM_quad]; positivity⟩

private lemma ker_inf_diagFirstCLM_onesCLM {a : ℝ} (ha : 0 < a) :
    LinearMap.ker (diagFirstCLM a : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ⊓
      LinearMap.ker (onesCLM : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = ⊥ := by
  rw [eq_bot_iff]; intro x ⟨hx1, hx2⟩
  have h1 : ⟪x, diagFirstCLM a x⟫_ℝ = 0 := by
    rw [show diagFirstCLM a x = 0 from hx1, inner_zero_right]
  have h2 : ⟪x, onesCLM x⟫_ℝ = 0 := by rw [show onesCLM x = 0 from hx2, inner_zero_right]
  rw [diagFirstCLM_quad] at h1; rw [onesCLM_quad] at h2
  have hx0 : x 0 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left ha.ne')
  have hx1' : x 1 = 0 := by nlinarith [sq_nonneg (x 0 + x 1)]
  ext i; fin_cases i <;> simp [hx0, hx1']

/-- Positive `Fin 2` witness for the all-dimension PSD two-form $\mathcal{S}$-lemma below the
`3 ≤ N` Brickman threshold: two rank-1 positive semidefinite operators with trivial common kernel
whose sublevel intersection lies in the radius-2 ball and admits nonnegative SDP multipliers. -/
theorem exists_psd_two_quad_sLemma_witness_fin_two :
    ∃ A₁ A₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      A₁.IsPositive ∧ A₂.IsPositive ∧
      LinearMap.ker (A₁ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ⊓
        LinearMap.ker (A₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = ⊥ ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), ⟪x, A₁ x⟫_ℝ ≤ 1 → ⟪x, A₂ x⟫_ℝ ≤ 1 → ‖x‖ ^ 2 ≤ 4) ∧
      ∃ c : ℝ, 0 ≤ c ∧ ∃ d : ℝ, 0 ≤ d ∧ c * 1 ^ 2 + d * 1 ^ 2 ≤ 4 ∧
        (1 : _ →L[ℝ] _) ≤ c • A₁ + d • A₂ := by
  have hA₁ := isPositive_diagFirstCLM (by norm_num : (0 : ℝ) ≤ 2)
  have hA₂ := isPositive_onesCLM
  have hker := ker_inf_diagFirstCLM_onesCLM (by norm_num : (0 : ℝ) < 2)
  have himp : ∀ x : EuclideanSpace ℝ (Fin 2),
      ⟪x, diagFirstCLM 2 x⟫_ℝ ≤ 1 ^ 2 → ⟪x, onesCLM x⟫_ℝ ≤ 1 ^ 2 → ‖x‖ ^ 2 ≤ 4 :=
    fun x hx1 hx2 ↦ by
      rw [diagFirstCLM_quad] at hx1; rw [onesCLM_quad] at hx2
      have hns : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (2 * x 0 + x 1)]
  exact ⟨diagFirstCLM 2, onesCLM, hA₁, hA₂, hker, by simpa using himp,
    (psd_two_quad_sLemma_iff hA₁ hA₂ hker zero_lt_one zero_lt_one (by norm_num)).mp himp⟩

/-- Common-kernel sharpness witness on `Fin 2`: two distinct nonzero positive semidefinite
operators with `ker A₁ ⊓ ker A₂ ≠ ⊥`, for which neither norm-ball containment (for any `ε, η, γ >
0`) nor Loewner dominance `1 ≤ c • A₁ + d • A₂` can hold. -/
theorem exists_psd_two_quad_sLemma_ker_sharpness_fin_two :
    ∃ A₁ A₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      A₁.IsPositive ∧ A₂.IsPositive ∧ A₁ ≠ A₂ ∧
      LinearMap.ker (A₁ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ⊓
        LinearMap.ker (A₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ≠ ⊥ ∧
      (∀ {ε η γ : ℝ}, 0 < ε → 0 < η → 0 < γ →
        ¬ (∀ x : EuclideanSpace ℝ (Fin 2),
          ⟪x, A₁ x⟫_ℝ ≤ ε ^ 2 → ⟪x, A₂ x⟫_ℝ ≤ η ^ 2 → ‖x‖ ^ 2 ≤ γ)) ∧
      ¬ ∃ c d : ℝ, (1 : _ →L[ℝ] _) ≤ c • A₁ + d • A₂ := by
  have hA₁ := isPositive_diagFirstCLM zero_le_one
  have hA₂ := isPositive_diagFirstCLM (by norm_num : (0 : ℝ) ≤ 2)
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have he₁_ker : e₁ ∈
      LinearMap.ker (diagFirstCLM 1 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ⊓
        LinearMap.ker (diagFirstCLM 2 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    ⟨inner_self_eq_zero_imp_apply_eq_zero_of_isPositive hA₁ (by simp [diagFirstCLM_quad, e₁]),
     inner_self_eq_zero_imp_apply_eq_zero_of_isPositive hA₂ (by simp [diagFirstCLM_quad, e₁])⟩
  refine ⟨diagFirstCLM 1, diagFirstCLM 2, hA₁, hA₂, fun hEq ↦ ?_, fun hbot ↦ ?_,
    fun {ε η γ} hε hη hγ himp ↦ ?_, fun ⟨c, d, hle⟩ ↦ ?_⟩
  · let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have h1 := diagFirstCLM_quad 1 e₀; have h2 := diagFirstCLM_quad 2 e₀
    rw [hEq] at h1; simp [e₀] at h1 h2; linarith
  · rw [hbot] at he₁_ker
    have h01 : (1 : ℝ) = 0 := by simpa [e₁] using congrFun (congrArg WithLp.ofLp he₁_ker) 1
    norm_num at h01
  · let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, Real.sqrt (γ + 1)]
    have hw := himp w
      (by rw [diagFirstCLM_quad, show w 0 = 0 from rfl, zero_pow two_ne_zero, mul_zero]
          exact (sq_pos_of_pos hε).le)
      (by rw [diagFirstCLM_quad, show w 0 = 0 from rfl, zero_pow two_ne_zero, mul_zero]
          exact (sq_pos_of_pos hη).le)
    have hwn : ‖w‖ ^ 2 = γ + 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [w, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by linarith : 0 ≤ γ + 1)]
    linarith
  · have hx := le_one_smul_add_eval hA₁ hA₂ hle e₁
    rw [diagFirstCLM_quad, diagFirstCLM_quad] at hx
    have he₁_n : ‖e₁‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₁]
    simp [e₁, he₁_n] at hx; linarith

/-- Degenerate-radius sharpness witness on `Fin 2`: when `0 < ε` is relaxed to `ε = 0`, even with
positive semidefinite `A₁, A₂` satisfying `ker A₁ ⊓ ker A₂ = ⊥` and `0 < η`, `0 < γ`, norm-ball
containment can hold while no nonnegative multipliers `(c, d)` satisfy `c * ε ^ 2 + d * η ^ 2 ≤ γ`
and `1 ≤ c • A₁ + d • A₂`. -/
theorem exists_psd_two_quad_sLemma_eps_pos_sharpness_fin_two :
    ∃ A₁ A₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      A₁.IsPositive ∧ A₂.IsPositive ∧
      LinearMap.ker (A₁ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ⊓
        LinearMap.ker (A₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = ⊥ ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        ⟪x, A₁ x⟫_ℝ ≤ (0 : ℝ) ^ 2 → ⟪x, A₂ x⟫_ℝ ≤ (1 : ℝ) ^ 2 → ‖x‖ ^ 2 ≤ 1) ∧
      ¬ ∃ c : ℝ, 0 ≤ c ∧ ∃ d : ℝ, 0 ≤ d ∧ c * (0 : ℝ) ^ 2 + d * (1 : ℝ) ^ 2 ≤ 1 ∧
        (1 : _ →L[ℝ] _) ≤ c • A₁ + d • A₂ := by
  have hA₁ := isPositive_diagFirstCLM zero_le_one
  have hA₂ := isPositive_onesCLM
  refine ⟨diagFirstCLM 1, onesCLM, hA₁, hA₂, ker_inf_diagFirstCLM_onesCLM zero_lt_one,
    fun x hx1 hx2 ↦ ?_, fun ⟨c, hc, d, _, hcd, hle⟩ ↦ ?_⟩
  · rw [diagFirstCLM_quad, one_mul] at hx1; rw [onesCLM_quad] at hx2
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0)]
    have hns : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [hx0] at hx2 hns; nlinarith
  · have hd1 : d ≤ 1 := by linarith
    have hc1 : 0 < c + 1 := by linarith
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / (c + 1), 1]
    have hw := sub_nonneg.mpr (le_one_smul_add_eval hA₁ hA₂ hle w)
    rw [diagFirstCLM_quad, one_mul, onesCLM_quad] at hw
    have hwn : ‖w‖ ^ 2 = (-1 / (c + 1)) ^ 2 + 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [w, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow]
    have hw0 : w 0 = -1 / (c + 1) := rfl
    have hw1 : w 1 = 1 := rfl
    rw [hwn, hw0, hw1] at hw
    have hmul := mul_nonneg hw (sq_nonneg (c + 1))
    have halg : (c * (-1 / (c + 1)) ^ 2 + d * (-1 / (c + 1) + 1) ^ 2 -
        ((-1 / (c + 1)) ^ 2 + 1)) * (c + 1) ^ 2 = d * c ^ 2 - c ^ 2 - c - 2 := by
      field_simp [hc1.ne']; ring
    rw [halg] at hmul; nlinarith [sq_nonneg c]

end Optimization
