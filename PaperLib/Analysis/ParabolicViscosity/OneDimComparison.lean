/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ParabolicViscosity.OneDimViscosity

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Order

/-!
# One-Dimensional Parabolic Comparison Principle and Strong Uniqueness

Comparison principle and strong uniqueness for bounded uniformly continuous one-dimensional
parabolic viscosity solutions via `TauCeti.PDE.parabolic_min_principle_two_var`.

## Main declarations

* `TauCeti.PDE.parabolic_comparison_1D_core`: comparison core on `ℝ × (0, T]` for bounded
  semicontinuous `SmoothBoundedSubsol1D` pairs satisfying a uniform initial-layer bound.
* `TauCeti.PDE.parabolic_comparison_1D`: 1D parabolic comparison principle on `ℝ × [0, T]`.
* `TauCeti.PDE.parabolic_viscosity_uniqueness_1D`: strong uniqueness for bounded uniformly
  continuous 1D parabolic viscosity solutions on `ℝ × [0, T]`.
-/

noncomputable section

namespace TauCeti.PDE

open Filter Matrix Metric Set Topology
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

section Comparison

private lemma comparison_quad_matrix_bound (α ε : ℝ) (hα : 0 < α) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) :
    let H : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks (-(α + ε) • 1) (α • 1) (α • 1) (-(α + ε) • 1)
    H.IsSymm ∧ ‖H‖ ≤ 4 * α + 4 := by
  intro H
  refine ⟨by ext i j; rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;> simp [H], ?_⟩
  rw [← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ)]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦
    le_of_sq_le_sq ?_ (by positivity)
  have hle : (α + ε) ^ 2 ≤ (α + 1) ^ 2 := by nlinarith
  have h1 : (-(α + ε) * w (Sum.inl 0) + α * w (Sum.inr 0)) ^ 2 ≤
      2 * ((α + 1) ^ 2 * w (Sum.inl 0) ^ 2 + α ^ 2 * w (Sum.inr 0) ^ 2) := by
    nlinarith [sq_nonneg ((α + ε) * w (Sum.inl 0) + α * w (Sum.inr 0)),
      mul_le_mul_of_nonneg_right hle (sq_nonneg (w (Sum.inl 0)))]
  have h2 : (α * w (Sum.inl 0) - (α + ε) * w (Sum.inr 0)) ^ 2 ≤
      2 * (α ^ 2 * w (Sum.inl 0) ^ 2 + (α + 1) ^ 2 * w (Sum.inr 0) ^ 2) := by
    nlinarith [sq_nonneg (α * w (Sum.inl 0) + (α + ε) * w (Sum.inr 0)),
      mul_le_mul_of_nonneg_right hle (sq_nonneg (w (Sum.inr 0)))]
  rw [show ‖Matrix.toEuclideanCLM (𝕜 := ℝ) H w‖ ^ 2 =
    (-(α + ε) * w (Sum.inl 0) + α * w (Sum.inr 0)) ^ 2 +
      (α * w (Sum.inl 0) - (α + ε) * w (Sum.inr 0)) ^ 2 by
    simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, sq_abs, Matrix.mulVec, dotProduct, H]
    ring, mul_pow, show ‖w‖ ^ 2 = w (Sum.inl 0) ^ 2 + w (Sum.inr 0) ^ 2 by
    simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, sq_abs]]
  nlinarith [sq_nonneg (w (Sum.inl 0)), sq_nonneg (w (Sum.inr 0))]

private lemma comparison_loewner_extract (α ε : ℝ) (hα : 0 < α) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {X Y : Matrix (Fin 1) (Fin 1) ℝ}
    (hH_lo : Matrix.fromBlocks (-(α + ε) • 1) (α • 1) (α • 1) (-(α + ε) • 1) -
      (1 : ℝ) • (Matrix.fromBlocks (-(α + ε) • 1) (α • 1) (α • 1) (-(α + ε) • 1)) ^ 2 ≤
        Matrix.fromBlocks X 0 0 (-Y))
    (hH_hi : Matrix.fromBlocks X 0 0 (-Y) ≤
      (1 + (4 * α + 4)) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) :
    Y 0 0 - (2 * ε + 2 * ε ^ 2) ≤ X 0 0 ∧
    |X 0 0| ≤ 4 * α + 5 + 2 * (α + 1) ^ 2 ∧ |Y 0 0| ≤ 4 * α + 5 + 2 * (α + 1) ^ 2 := by
  have hmv {A B : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hAB : A ≤ B) w :
      w ⬝ᵥ (A *ᵥ w) ≤ w ⬝ᵥ (B *ᵥ w) := by
    have hp := hAB.dotProduct_mulVec_nonneg w
    rwa [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hp
  have he12 := hmv hH_lo (Sum.elim (fun _ ↦ 1) (fun _ ↦ 1))
  have he1_lo := hmv hH_lo (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0))
  have he2_lo := hmv hH_lo (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1))
  have he1_hi := hmv hH_hi (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0))
  have he2_hi := hmv hH_hi (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1))
  simp only [one_smul, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one, Matrix.mulVec,
    Matrix.sub_apply, sq, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Sum.elim_inl, Sum.elim_inr,
    smul_eq_mul, ite_true, ite_false, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, mul_one,
    mul_zero, add_zero, zero_add] at he12 he1_lo he2_lo he1_hi he2_hi
  have h1 : (α + ε) ^ 2 ≤ (α + 1) ^ 2 := by nlinarith
  have h2 : α ^ 2 ≤ (α + 1) ^ 2 := by nlinarith
  refine ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith [sq_nonneg (α + 1)]⟩,
    abs_le.mpr ⟨by linarith [sq_nonneg (α + 1)], by linarith⟩⟩

private lemma abs_le_add_one_of_sq_le {x C : ℝ} (h : x ^ 2 ≤ C) : |x| ≤ C + 1 :=
  abs_le.mpr ⟨by nlinarith [sq_nonneg (x + 1)], by nlinarith [sq_nonneg (x - 1)]⟩

private lemma mul_abs_le_of_sq_le_div {ε C z : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hz : z ^ 2 ≤ C / ε) : ε * |z| ≤ C + 1 := by
  have h2 := mul_le_mul_of_nonneg_left (abs_le_add_one_of_sq_le hz) hε.le
  rw [mul_add, mul_div_cancel₀ _ hε.ne', mul_one] at h2; linarith only [h2, hε1]

private lemma comparison_quad_eval (α ε : ℝ) (dx dy : EuclideanSpace ℝ (Fin 1)) :
    let H : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks (-(α + ε) • 1) (α • 1) (α • 1) (-(α + ε) • 1)
    Sum.elim dx.ofLp dy.ofLp ⬝ᵥ (H *ᵥ Sum.elim dx.ofLp dy.ofLp) =
      -α * (dx 0 - dy 0) ^ 2 - ε * ((dx 0) ^ 2 + (dy 0) ^ 2) := by
  intro H; simp only [H, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_one,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, Sum.elim_inl, Sum.elim_inr,
    smul_eq_mul, ite_true, mul_one]; ring

private lemma comparison_maximizer_1D {u v : ℝ → ℝ → ℝ} {T θ η M r α ε x₀ t₀ : ℝ}
    (hθ : 0 < θ) (hη : 0 < η) (hM : ∀ x, ∀ t ∈ Set.Ioc 0 T, |u x t| ≤ M ∧ |v x t| ≤ M)
    (hr : 0 < r) (hinit_bd : ∀ x y t s, t ∈ Set.Ioc 0 T → s ∈ Set.Ioc 0 T →
      |x - y| < r → t < r → s < r → u x t - v y s ≤ θ / 8)
    (hu_usc : UpperSemicontinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Ioc 0 T))
    (hv_lsc : LowerSemicontinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Ioc 0 T))
    (hα : 0 < α) (hm : 0 < min (r / 4) (t₀ / 2))
    (hαm : 4 * M < α * (min (r / 4) (t₀ / 2)) ^ 2) (hε0 : 0 < ε) (hε_x0 : ε * x₀ ^ 2 ≤ θ / 8)
    (ht₀ : t₀ ∈ Set.Ioc 0 T) (ht₀_ge : r / 2 ≤ t₀) (hηt : 2 * η * t₀ ≤ θ / 2)
    (hθ_eq : θ = u x₀ t₀ - v x₀ t₀) :
    let Φ : ℝ × ℝ × ℝ × ℝ → ℝ := fun q ↦
      u q.2.1 q.2.2.2 - v q.1 q.2.2.1 - (α / 2) * (q.1 - q.2.1) ^ 2 -
        (α / 2) * (q.2.2.1 - q.2.2.2) ^ 2 - (ε / 2) * (q.1 ^ 2 + q.2.1 ^ 2) -
        η * (q.2.2.1 + q.2.2.2)
    ∃ xM yM tM sM : ℝ, tM ∈ Set.Ioc 0 T ∧ sM ∈ Set.Ioc 0 T ∧
      |xM - yM| < r / 4 ∧ xM ^ 2 + yM ^ 2 ≤ 4 * M / ε ∧
      ∀ x y : ℝ, ∀ t ∈ Set.Ioc 0 T, ∀ s ∈ Set.Ioc 0 T, Φ (x, y, t, s) ≤ Φ (xM, yM, tM, sM) := by
  intro Φ; have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x₀ t₀ ht₀).1
  have hΦ₀ : θ / 4 < Φ (x₀, x₀, t₀, t₀) := by
    have heq : Φ (x₀, x₀, t₀, t₀) = u x₀ t₀ - v x₀ t₀ - ε * x₀ ^ 2 - 2 * η * t₀ := by
      dsimp only [Φ]; ring
    linarith
  set m := min (r / 4) (t₀ / 2); set R := |x₀| + 4 * M / ε + 2
  let K : Set (ℝ × ℝ × ℝ × ℝ) :=
    Set.Icc (-R) R ×ˢ Set.Icc (-R) R ×ˢ Set.Icc (r / 2) T ×ˢ Set.Icc (r / 2) T
  have h0_mem : (x₀, x₀, t₀, t₀) ∈ K := by
    have hxR : |x₀| ≤ R := by linarith [show 0 ≤ 4 * M / ε by positivity]
    exact ⟨abs_le.mp hxR, abs_le.mp hxR, ⟨ht₀_ge, ht₀.2⟩, ⟨ht₀_ge, ht₀.2⟩⟩
  have hK_sub : ∀ q ∈ K, q.2.2.1 ∈ Set.Ioc 0 T ∧ q.2.2.2 ∈ Set.Ioc 0 T := fun _ hq ↦
    ⟨⟨by linarith [hq.2.2.1.1], hq.2.2.1.2⟩, ⟨by linarith [hq.2.2.2.1], hq.2.2.2.2⟩⟩
  have hΦ_usc : UpperSemicontinuousOn Φ K := by
    have hdiff := uscOn_sub_cont
      ((hu_usc.comp (continuous_snd.fst.prodMk continuous_snd.snd.snd).continuousOn
          fun q hq ↦ ⟨trivial, (hK_sub q hq).2⟩).add
        (hv_lsc.neg.comp (continuous_fst.prodMk continuous_snd.snd.fst).continuousOn
          fun q hq ↦ ⟨trivial, (hK_sub q hq).1⟩))
      (by fun_prop : ContinuousOn (fun q : ℝ × ℝ × ℝ × ℝ ↦
        (α / 2) * (q.1 - q.2.1) ^ 2 + (α / 2) * (q.2.2.1 - q.2.2.2) ^ 2 +
          (ε / 2) * (q.1 ^ 2 + q.2.1 ^ 2) + η * (q.2.2.1 + q.2.2.2)) K)
    convert hdiff using 1
    ext q; dsimp only [Φ, Function.comp_def, Function.uncurry_apply_pair, Pi.neg_apply]; ring
  obtain ⟨⟨xM, yM, tM, sM⟩, hqMK, hqMmax⟩ := hΦ_usc.exists_isMaxOn ⟨_, h0_mem⟩
    (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
  have hΦM : θ / 4 < Φ (xM, yM, tM, sM) := lt_of_lt_of_le hΦ₀ (hqMmax h0_mem)
  have h_pt_bounds : ∀ x y t s, t ∈ Set.Ioc 0 T → s ∈ Set.Ioc 0 T → θ / 4 ≤ Φ (x, y, t, s) →
      |x - y| < r / 4 ∧ x ^ 2 + y ^ 2 ≤ 4 * M / ε ∧ r / 2 ≤ t ∧ r / 2 ≤ s := by
    intro x y t s ht hs hΦ_ge
    obtain ⟨hu_bd, _⟩ := hM y s hs; obtain ⟨_, hv_bd⟩ := hM x t ht; rw [abs_le] at hu_bd hv_bd
    have h1 : 0 ≤ (α / 2) * (x - y) ^ 2 := by positivity
    have h2 : 0 ≤ (α / 2) * (t - s) ^ 2 := by positivity
    have h3 : 0 ≤ (ε / 2) * (x ^ 2 + y ^ 2) := by positivity
    have h4 : 0 ≤ η * (t + s) := mul_nonneg hη.le (by linarith [ht.1, hs.1])
    have hΦ_eq : Φ (x, y, t, s) = u y s - v x t - (α / 2) * (x - y) ^ 2 -
        (α / 2) * (t - s) ^ 2 - (ε / 2) * (x ^ 2 + y ^ 2) - η * (t + s) := rfl
    have hxy_sq : (α / 2) * (x - y) ^ 2 ≤ 2 * M := by linarith
    have hts_sq : (α / 2) * (t - s) ^ 2 ≤ 2 * M := by linarith
    have hxy2 : x ^ 2 + y ^ 2 ≤ 4 * M / ε := by
      rw [le_div_iff₀ hε0]
      linarith [show (ε / 2) * (x ^ 2 + y ^ 2) ≤ 2 * M by linarith]
    have hdiff_lt {a b : ℝ} (h : (α / 2) * (a - b) ^ 2 ≤ 2 * M) : |a - b| < m := by
      by_contra! hle
      have hsq : m ^ 2 ≤ (a - b) ^ 2 := by rw [← sq_abs (a - b)]; exact pow_le_pow_left₀ hm.le hle 2
      linarith [mul_le_mul_of_nonneg_left hsq hα.le]
    have hts_r : |t - s| < r / 4 := (hdiff_lt hts_sq).trans_le (min_le_left _ _)
    have hxy_r : |x - y| < r / 4 := (hdiff_lt hxy_sq).trans_le (min_le_left _ _)
    have hyx : |y - x| < r := by rw [abs_sub_comm]; linarith
    have ht_ge : r / 2 ≤ t := by
      by_contra! htl
      have := hinit_bd y x s t hs ht hyx (by linarith [(abs_lt.mp hts_r).1]) (by linarith)
      linarith
    have hs_ge : r / 2 ≤ s := by
      by_contra! hsl
      have := hinit_bd y x s t hs ht hyx (by linarith) (by linarith [(abs_lt.mp hts_r).2])
      linarith
    exact ⟨hxy_r, hxy2, ht_ge, hs_ge⟩
  obtain ⟨hxyM, hxy2M, _, _⟩ := h_pt_bounds xM yM tM sM (hK_sub _ hqMK).1 (hK_sub _ hqMK).2 hΦM.le
  refine ⟨xM, yM, tM, sM, (hK_sub _ hqMK).1, (hK_sub _ hqMK).2, hxyM, hxy2M, fun x y t ht s hs ↦ ?_⟩
  by_cases hge : θ / 4 ≤ Φ (x, y, t, s)
  · obtain ⟨_, hxy2, ht_ge, hs_ge⟩ := h_pt_bounds x y t s ht hs hge
    have hxR' : |x| ≤ R := (abs_le_add_one_of_sq_le
      (by linarith [sq_nonneg y] : x ^ 2 ≤ 4 * M / ε)).trans (by linarith [abs_nonneg x₀])
    have hyR' : |y| ≤ R := (abs_le_add_one_of_sq_le
      (by linarith [sq_nonneg x] : y ^ 2 ≤ 4 * M / ε)).trans (by linarith [abs_nonneg x₀])
    exact hqMmax ⟨abs_le.mp hxR', abs_le.mp hyR', ⟨ht_ge, ht.2⟩, ⟨hs_ge, hs.2⟩⟩
  · exact le_trans (le_of_not_ge hge) hΦM.le

private lemma comparison_taylor_bound (α ε xM yM tM sM η : ℝ) (hα : 0 < α) :
    let φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ → ℝ := fun x y t s ↦
      -((α / 2) * ‖x - y‖ ^ 2 + (α / 2) * (t - s) ^ 2 + (ε / 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) +
        η * (t + s))
    let xM_E := toEuclidean1 xM; let yM_E := toEuclidean1 yM
    let p_x := -(α • (xM_E - yM_E) + ε • xM_E); let p_y := -(-α • (xM_E - yM_E) + ε • yM_E)
    let a_t := -α * (tM - sM) - η; let a_s := α * (tM - sM) - η
    let H : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks (-(α + ε) • 1) (α • 1) (α • 1) (-(α + ε) • 1)
    ∀ δ' > 0, ∃ δ > 0, ∀ x y t s, t ≤ tM → s ≤ sM →
      ‖x - xM_E‖ ^ 2 + ‖y - yM_E‖ ^ 2 < δ ^ 2 → (tM - t) + (sM - s) < δ →
        |φ x y t s - (φ xM_E yM_E tM sM + a_t * (t - tM) + a_s * (s - sM) +
          ⟪p_x, x - xM_E⟫ + ⟪p_y, y - yM_E⟫ +
          (1 / 2 : ℝ) * (Sum.elim (x - xM_E).ofLp (y - yM_E).ofLp ⬝ᵥ
            (H *ᵥ Sum.elim (x - xM_E).ofLp (y - yM_E).ofLp)))| ≤
          δ' * ((tM - t) + (sM - s) + ‖x - xM_E‖ ^ 2 + ‖y - yM_E‖ ^ 2) := by
  intro φ xM_E yM_E p_x p_y a_t a_s H δ' hδ'
  refine ⟨δ' / (α + 1), by positivity, fun x y t s ht hs _ hts ↦ ?_⟩
  have hrem : φ x y t s - (φ xM_E yM_E tM sM + a_t * (t - tM) + a_s * (s - sM) +
      ⟪p_x, x - xM_E⟫ + ⟪p_y, y - yM_E⟫ + (1 / 2 : ℝ) *
        (Sum.elim (x - xM_E).ofLp (y - yM_E).ofLp ⬝ᵥ
          (H *ᵥ Sum.elim (x - xM_E).ofLp (y - yM_E).ofLp))) =
      -(α / 2) * ((t - tM) - (s - sM)) ^ 2 := by
    rw [comparison_quad_eval α ε (x - xM_E) (y - yM_E)]
    simp only [φ, p_x, p_y, a_t, a_s, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one, Real.norm_eq_abs,
      sq_abs, star_trivial, PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, xM_E, yM_E, toEuclidean1_apply]
    ring
  rw [hrem, abs_mul, abs_neg, abs_of_pos (half_pos hα), abs_of_nonneg (sq_nonneg _)]
  have hts0 : 0 ≤ (tM - t) + (sM - s) := add_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hs)
  have hsq : ((t - tM) - (s - sM)) ^ 2 ≤ ((tM - t) + (sM - s)) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hs)]
  have h2 : (α / 2) * ((tM - t) + (sM - s)) ≤ δ' := by
    have := mul_le_mul_of_nonneg_left hts.le (by positivity : 0 ≤ α + 1)
    rw [mul_div_cancel₀ _ (by positivity)] at this
    nlinarith [hts0]
  calc (α / 2) * ((t - tM) - (s - sM)) ^ 2
      ≤ ((α / 2) * ((tM - t) + (sM - s))) * ((tM - t) + (sM - s)) :=
        (mul_le_mul_of_nonneg_left hsq (half_pos hα).le).trans_eq (by ring)
    _ ≤ δ' * ((tM - t) + (sM - s)) := mul_le_mul_of_nonneg_right h2 hts0
    _ ≤ δ' * ((tM - t) + (sM - s) + ‖x - xM_E‖ ^ 2 + ‖y - yM_E‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖x - xM_E‖, sq_nonneg ‖y - yM_E‖]) hδ'.le

public section

/-- Comparison core on `ℝ × (0, T]` for bounded semicontinuous `SmoothBoundedSubsol1D` pairs
satisfying a uniform initial-layer bound. -/
theorem parabolic_comparison_1D_core {u v : ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hG_deg : IsDegenerateElliptic1D G) (hG_cont : Continuous (Function.uncurry G))
    (hu_sub : SmoothBoundedSubsol1D u G T)
    (hv_sup : SmoothBoundedSubsol1D (fun x t ↦ -v x t) (dualOp1D G) T)
    (hu_usc : UpperSemicontinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Ioc 0 T))
    (hv_lsc : LowerSemicontinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Ioc 0 T))
    (hbd : ∃ M : ℝ, ∀ x, ∀ t ∈ Set.Ioc 0 T, |u x t| ≤ M ∧ |v x t| ≤ M)
    (hinit : ∀ δ > 0, ∃ r > 0, ∀ x y t s,
      t ∈ Set.Ioc 0 T → s ∈ Set.Ioc 0 T → |x - y| < r → t < r → s < r → u x t - v y s ≤ δ) :
    ∀ x, ∀ t ∈ Set.Ioc 0 T, u x t ≤ v x t := by
  intro x₀ t₀ ht₀; by_contra! hgt
  set θ := u x₀ t₀ - v x₀ t₀; have hθ : 0 < θ := sub_pos.mpr hgt
  set η := θ / (4 * T); have hη : 0 < η := div_pos hθ (by positivity)
  obtain ⟨M₀, hM₀⟩ := hbd; set M := max M₀ 1
  have hM : ∀ x, ∀ t ∈ Set.Ioc 0 T, |u x t| ≤ M ∧ |v x t| ≤ M := fun x t ht ↦
    ⟨(hM₀ x t ht).1.trans (le_max_left _ _), (hM₀ x t ht).2.trans (le_max_left _ _)⟩
  obtain ⟨r, hr, hinit_bd⟩ := hinit (θ / 8) (by positivity)
  have ht₀_ge : r / 2 ≤ t₀ := by
    by_contra! h
    linarith [hinit_bd x₀ x₀ t₀ t₀ ht₀ ht₀ (by simpa using hr) (by linarith) (by linarith)]
  set m := min (r / 4) (t₀ / 2); have hm : 0 < m := lt_min (by positivity) (half_pos ht₀.1)
  set α := (4 * M + 1) / m ^ 2; have hα : 0 < α := div_pos (by positivity) (sq_pos_of_pos hm)
  have hαm : 4 * M < α * m ^ 2 := by
    rw [show α * m ^ 2 = 4 * M + 1 by simp only [α]; field_simp [hm.ne']]; linarith
  set B := max (α * (r / 4) + 4 * M + 1) (4 * α + 5 + 2 * (α + 1) ^ 2 + 4)
  have hGunif := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Set.Icc (-B) B ×ˢ Set.Icc (-B) B)).uniformContinuousOn_of_continuous
      hG_cont.continuousOn
  obtain ⟨δG, hδG, hG_unif⟩ := Metric.uniformContinuousOn_iff.mp hGunif η hη
  set ε := min 1 (min (θ / (8 * (x₀ ^ 2 + 1))) (min (δG / 8) (δG ^ 2 / (16 * M))))
  have hε0 : 0 < ε := lt_min zero_lt_one (lt_min (div_pos hθ (by positivity))
    (lt_min (by positivity) (div_pos (sq_pos_of_pos hδG) (by positivity))))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε_x0 : ε * x₀ ^ 2 ≤ θ / 8 := by
    have h1 : ε ≤ θ / (8 * (x₀ ^ 2 + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    calc ε * x₀ ^ 2 ≤ (θ / (8 * (x₀ ^ 2 + 1))) * (x₀ ^ 2 + 1) :=
          mul_le_mul h1 (by linarith) (sq_nonneg _) (by positivity)
      _ = θ / 8 := by field_simp [show x₀ ^ 2 + 1 ≠ 0 by positivity]
  have hηt : 2 * η * t₀ ≤ θ / 2 := by
    have : η * T = θ / 4 := by simp only [η]; field_simp [hT.ne']
    nlinarith [ht₀.2]
  obtain ⟨xM, yM, tM, sM, htM, hsM, hxyM, hxy2M, hΦ_glob⟩ := comparison_maximizer_1D hθ hη hM hr
    hinit_bd hu_usc hv_lsc hα hm hαm hε0 hε_x0 ht₀ ht₀_ge hηt rfl
  let φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ → ℝ := fun x y t s ↦
    -((α / 2) * ‖x - y‖ ^ 2 + (α / 2) * (t - s) ^ 2 + (ε / 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) + η * (t + s))
  let xM_E := toEuclidean1 xM; let yM_E := toEuclidean1 yM
  let p_x := -(α • (xM_E - yM_E) + ε • xM_E); let p_y := -(-α • (xM_E - yM_E) + ε • yM_E)
  let a_t := -α * (tM - sM) - η; let a_s := α * (tM - sM) - η
  let H : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks (-(α + ε) • 1) (α • 1) (α • 1) (-(α + ε) • 1)
  obtain ⟨hH_symm, hH_norm⟩ := comparison_quad_matrix_bound α ε hα hε0 hε1
  have hmin : ∃ r' > 0, ∀ x ∈ Set.univ, ∀ y ∈ Set.univ, ∀ t ∈ Set.Ioc 0 T, ∀ s ∈ Set.Ioc 0 T,
      t ≤ tM → s ≤ sM → ‖x - xM_E‖ ^ 2 + ‖y - yM_E‖ ^ 2 < r' ^ 2 → (tM - t) + (sM - s) < r' →
        v (xM_E 0) tM - u (yM_E 0) sM - φ xM_E yM_E tM sM ≤ v (x 0) t - u (y 0) s - φ x y t s := by
    refine ⟨1, zero_lt_one, fun x _ y _ t ht s hs _ _ _ _ ↦ ?_⟩
    have hgl := hΦ_glob (x 0) (y 0) t ht s hs
    simp only [φ, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
      PiLp.sub_apply, xM_E, yM_E, toEuclidean1_apply] at hgl ⊢
    linarith
  have hLC : LocallyCompactSpace (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) :=
    isOpen_univ.locallyCompactSpace
  have hproj : Continuous fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ (q.1 0, q.2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.prodMap continuous_id
  have hv_lscE : LowerSemicontinuousOn
      (Function.uncurry fun x : EuclideanSpace ℝ (Fin 1) ↦ fun t ↦ v (x 0) t)
      (Set.univ ×ˢ Set.Ioc 0 T) :=
    hv_lsc.comp hproj.continuousOn fun (_ : EuclideanSpace ℝ (Fin 1) × ℝ) hq ↦ ⟨trivial, hq.2⟩
  have hu_uscE : UpperSemicontinuousOn
      (Function.uncurry fun x : EuclideanSpace ℝ (Fin 1) ↦ fun t ↦ u (x 0) t)
      (Set.univ ×ˢ Set.Ioc 0 T) :=
    hu_usc.comp hproj.continuousOn fun (_ : EuclideanSpace ℝ (Fin 1) × ℝ) hq ↦ ⟨trivial, hq.2⟩
  obtain ⟨X, Y, hjet_v, hjet_u, hH_lo, hH_hi⟩ := parabolic_min_principle_two_var
    (Set.mem_univ xM_E) (Set.mem_univ yM_E) htM hsM hv_lscE hu_uscE
    hH_symm hmin (comparison_taylor_bound α ε xM yM tM sM η hα) zero_lt_one
  have hH_hi' : Matrix.fromBlocks X 0 0 (-Y) ≤
      (1 + (4 * α + 4)) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) := by
    refine hH_hi.trans ?_; rw [Matrix.le_iff, ← sub_smul]
    exact Matrix.PosSemidef.smul Matrix.PosSemidef.one (by have := inv_one (G := ℝ); linarith)
  obtain ⟨hXY, _, hYbd⟩ := comparison_loewner_extract α ε hα hε0 hε1 hH_lo hH_hi'
  have hsub_ineq := le_zero_of_mem_parabolicSuperjet1Closure_of_smoothSubsol hu_sub hu_usc hG_cont
    hjet_u
  have hsup_ineq := le_zero_of_mem_parabolicSuperjet1Closure_of_smoothSubsol hv_sup hv_lsc.neg
    (continuous_dualOp1D hG_cont) (mem_parabolicSubjet1Closure_iff_neg.mp hjet_v)
  simp only [Matrix.neg_apply, dualOp1D_apply, neg_neg] at hsup_ineq
  change -a_s + G ((-p_y) 0) (Y 0 0) ≤ 0 at hsub_ineq
  change -a_t + -G (p_x 0) (X 0 0) ≤ 0 at hsup_ineq
  have hpx_bd : |p_x 0| ≤ B := by
    have h1 := mul_abs_le_of_sq_le_div hε0 hε1 (by linarith [sq_nonneg yM] : xM ^ 2 ≤ 4 * M / ε)
    have hp : |p_x 0| ≤ α * |xM - yM| + ε * |xM| := by
      simp only [p_x, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul, xM_E, yM_E, toEuclidean1_apply, abs_neg]
      exact (abs_add_le _ _).trans (by simp [abs_mul, abs_of_pos hα, abs_of_pos hε0])
    exact (hp.trans (add_le_add (mul_le_mul_of_nonneg_left hxyM.le hα.le) h1)).trans
      ((add_assoc _ _ _).symm.le.trans (le_max_left _ _))
  have hpy_bd : |(-p_y) 0| ≤ B := by
    have h1 := mul_abs_le_of_sq_le_div hε0 hε1 (by linarith [sq_nonneg xM] : yM ^ 2 ≤ 4 * M / ε)
    have hp : |(-p_y) 0| ≤ α * |xM - yM| + ε * |yM| := by
      simp only [p_y, neg_neg, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul, xM_E, yM_E, toEuclidean1_apply]
      exact (abs_add_le _ _).trans (by simp [abs_mul, abs_neg, abs_of_pos hα, abs_of_pos hε0])
    exact (hp.trans (add_le_add (mul_le_mul_of_nonneg_left hxyM.le hα.le) h1)).trans
      ((add_assoc _ _ _).symm.le.trans (le_max_left _ _))
  have hYshift_bd : |Y 0 0 - (2 * ε + 2 * ε ^ 2)| ≤ B := by
    have h1 : |2 * ε + 2 * ε ^ 2| ≤ 4 := by
      rw [abs_of_nonneg (by positivity)]; nlinarith only [hε0, hε1]
    exact ((abs_sub (Y 0 0) _).trans (add_le_add hYbd h1)).trans (le_max_right _ _)
  have hdist_G : dist (p_x 0, Y 0 0 - (2 * ε + 2 * ε ^ 2)) ((-p_y) 0, Y 0 0) < δG := by
    rw [Prod.dist_eq, max_lt_iff]; refine ⟨?_, ?_⟩
    · have hpdiff : p_x 0 - (-p_y) 0 = -(ε * (xM + yM)) := by
        simp only [p_x, p_y, PiLp.neg_apply, neg_neg, PiLp.add_apply, PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul, xM_E, yM_E, toEuclidean1_apply]; ring
      rw [Real.dist_eq, hpdiff, abs_neg]
      have hxy_mul : ε * (xM ^ 2 + yM ^ 2) ≤ 4 * M := by
        rw [mul_comm]; exact (le_div_iff₀ hε0).mp hxy2M
      have hε_sq : ε ≤ δG ^ 2 / (16 * M) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have hsq1 : (ε * (xM + yM)) ^ 2 ≤ δG ^ 2 / 2 := by
        have hM_ne : M ≠ 0 := by positivity
        calc (ε * (xM + yM)) ^ 2 = ε * (ε * (xM + yM) ^ 2) := by ring
          _ ≤ 2 * ε * (ε * (xM ^ 2 + yM ^ 2)) := by
              nlinarith [sq_nonneg (xM - yM), sq_nonneg ε]
          _ ≤ 2 * ε * (4 * M) := mul_le_mul_of_nonneg_left hxy_mul (by positivity)
          _ ≤ 8 * M * (δG ^ 2 / (16 * M)) := by
              linarith [mul_le_mul_of_nonneg_left hε_sq (by positivity : 0 ≤ 8 * M)]
          _ = δG ^ 2 / 2 := by field_simp [hM_ne]; norm_num
      exact lt_of_pow_lt_pow_left₀ 2 hδG.le (by rw [sq_abs]; linarith [sq_pos_of_pos hδG])
    · rw [Real.dist_eq, show Y 0 0 - (2 * ε + 2 * ε ^ 2) - Y 0 0 = -(2 * ε + 2 * ε ^ 2) by ring,
        abs_neg, abs_of_nonneg (by positivity)]
      have hε_d : ε ≤ δG / 8 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      nlinarith only [hε0, hε1, hε_d, hδG]
  have hG_close := hG_unif (p_x 0, Y 0 0 - (2 * ε + 2 * ε ^ 2))
    ⟨abs_le.mp hpx_bd, abs_le.mp hYshift_bd⟩ ((-p_y) 0, Y 0 0)
    ⟨abs_le.mp hpy_bd, abs_le.mp (hYbd.trans
      ((le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 4)).trans (le_max_right _ _)))⟩ hdist_G
  rw [Real.dist_eq, abs_lt] at hG_close
  have hG_mono := (isDegenerateElliptic1D_iff.mp hG_deg) (p_x 0) _ _ hXY
  have has_at : (-a_s) - a_t = 2 * η := by simp only [a_s, a_t]; ring
  dsimp only [Function.uncurry] at hG_close
  linarith only [hsub_ineq, hsup_ineq, hG_mono, hG_close.2, has_at, hη]

/-- **One-dimensional parabolic comparison principle**: if `u` and `v` are bounded uniformly
continuous viscosity sub- and supersolutions of `w_t + G(w_x, w_{xx}) = 0` on `ℝ × [0, T]` with
`G` continuous and degenerate elliptic, and `u(x, 0) ≤ v(x, 0)` for all `x : ℝ`, then
`u x t ≤ v x t` on `ℝ × [0, T]`. -/
theorem parabolic_comparison_1D {u v : ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hG_deg : IsDegenerateElliptic1D G) (hG_cont : Continuous (Function.uncurry G))
    (hu_sub : IsParabolicViscositySubsol1D u G T) (hv_sup : IsParabolicViscositySupersol1D v G T)
    (hu_uc : UniformContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Icc 0 T))
    (hv_uc : UniformContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T))
    (hbd : ∃ M : ℝ, ∀ x, ∀ t ∈ Set.Icc 0 T, |u x t| ≤ M ∧ |v x t| ≤ M)
    (hinit : ∀ x : ℝ, u x 0 ≤ v x 0) : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, u x t ≤ v x t := by
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · intro x t ht; rw [show t = 0 by linarith [ht.1, ht.2]]; exact hinit x
  · have hinit_mod : ∀ δ > 0, ∃ r > 0, ∀ x y t s,
        t ∈ Set.Ioc 0 T → s ∈ Set.Ioc 0 T → |x - y| < r → t < r → s < r → u x t - v y s ≤ δ := by
      intro δ hδ
      obtain ⟨r₁, hr₁, hu_unif⟩ := Metric.uniformContinuousOn_iff.mp hu_uc (δ / 2) (half_pos hδ)
      obtain ⟨r₂, hr₂, hv_unif⟩ := Metric.uniformContinuousOn_iff.mp hv_uc (δ / 2) (half_pos hδ)
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun x y t s ht hs hxy htr hsr ↦ ?_⟩
      have hd1 : dist (x, t) (x, (0 : ℝ)) < r₁ := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos ht.1]
        exact max_lt hr₁ (htr.trans_le (min_le_left _ _))
      have hd2 : dist (y, s) (x, (0 : ℝ)) < r₂ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hs.1, abs_sub_comm]
        exact max_lt (hxy.trans_le (min_le_right _ _)) (hsr.trans_le (min_le_right _ _))
      have hu_bd := hu_unif (x, t) ⟨trivial, ht.1.le, ht.2⟩
        (x, 0) ⟨trivial, Set.left_mem_Icc.mpr hT⟩ hd1
      have hv_bd := hv_unif (y, s) ⟨trivial, hs.1.le, hs.2⟩
        (x, 0) ⟨trivial, Set.left_mem_Icc.mpr hT⟩ hd2
      rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair,
        Real.dist_eq, abs_lt] at hu_bd hv_bd
      linarith [hinit x, hu_bd.2, hv_bd.1]
    obtain ⟨M, hM⟩ := hbd; intro x t ht
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · exact hinit x
    · exact parabolic_comparison_1D_core hTpos hG_deg hG_cont
        (smoothBoundedSubsol1D_of_subsol hu_sub)
        (smoothBoundedSubsol1D_of_subsol (isParabolicViscositySupersol1D_iff_neg.mp hv_sup))
        ((hu_uc.continuousOn.mono
          (Set.prod_mono_right Set.Ioc_subset_Icc_self)).upperSemicontinuousOn)
        ((hv_uc.continuousOn.mono
          (Set.prod_mono_right Set.Ioc_subset_Icc_self)).lowerSemicontinuousOn)
        ⟨M, fun y s hs ↦ hM y s ⟨hs.1.le, hs.2⟩⟩ hinit_mod x t ⟨htpos, ht.2⟩

/-- **Strong uniqueness for 1D parabolic viscosity solutions**: two bounded uniformly continuous
viscosity solutions of `v_t + G(v_x, v_{xx}) = 0` on `ℝ × [0, T]` with the same initial datum
`v₀` agree everywhere on `ℝ × [0, T]`. -/
theorem parabolic_viscosity_uniqueness_1D {u v : ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ} {v₀ : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hG_deg : IsDegenerateElliptic1D G) (hG_cont : Continuous (Function.uncurry G))
    (hu_sol : IsParabolicViscositySol1D u G v₀ T) (hv_sol : IsParabolicViscositySol1D v G v₀ T)
    (hu_uc : UniformContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Icc 0 T))
    (hv_uc : UniformContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T))
    (hbd : ∃ M : ℝ, ∀ x, ∀ t ∈ Set.Icc 0 T, |u x t| ≤ M ∧ |v x t| ≤ M) :
    ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, u x t = v x t := by
  have hu0 := eq_initial_of_isParabolicViscositySol1D hT hu_sol hu_uc.continuousOn
  have hv0 := eq_initial_of_isParabolicViscositySol1D hT hv_sol hv_uc.continuousOn
  have hu' := isParabolicViscositySol1D_iff.mp hu_sol
  have hv' := isParabolicViscositySol1D_iff.mp hv_sol
  obtain ⟨M, hM⟩ := hbd; intro x t ht
  exact le_antisymm
    (parabolic_comparison_1D hT hG_deg hG_cont hu'.1 hv'.2.1 hu_uc hv_uc ⟨M, hM⟩
      (fun y ↦ by rw [hu0 y, hv0 y]) x t ht)
    (parabolic_comparison_1D hT hG_deg hG_cont hv'.1 hu'.2.1 hv_uc hu_uc
      ⟨M, fun y s hs ↦ (hM y s hs).symm⟩ (fun y ↦ by rw [hv0 y, hu0 y]) x t ht)

end

end Comparison

end TauCeti.PDE
