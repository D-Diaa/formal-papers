/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.PointToMeasure
import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicBarriers
import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicInkSpots
import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Euclidean

/-!
# Krylov–Safonov Parabolic Weak Harnack Inequality

This module proves the quantitative parabolic weak Harnack inequality (measure-to-pointwise
positivity propagation) for nonnegative `C²` supersolutions of uniformly parabolic equations
`∂_t u - ∑_{i,j} a_{ij} D²_{ij} u ≥ -f₀` on convex space-time domains, together with its unit
cylinder and flat half-ball specializations.

## Main declarations

* `TauCeti.PDE.parabolic_weak_harnack_convex`: measure-to-pointwise weak Harnack inequality on a
  general open convex spatial domain `Ω` with explicit interior margin `δ_margin`.
* `TauCeti.PDE.parabolic_weak_harnack_unit`: unit cylinder weak Harnack from
  `ball 0 (1 / 2) ×ˢ Ioo (-1) (-1 / 2)` to `closedBall 0 (1 / 2) ×ˢ Icc (-1 / 4) 0`.
* `TauCeti.PDE.parabolic_weak_harnack_halfBall`: flat half-ball weak Harnack on
  `(ball 0 1 ∩ {y | 0 < y n_last}) ×ˢ Icc (-1) 0` from an interior ball to
  `(closedBall 0 (3 / 4) ∩ {y | 1 / 8 ≤ y n_last}) ×ˢ Icc (-1 / 4) 0`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Function Matrix MeasureTheory Metric Set Topology
open scoped ENNReal

variable {n : ℕ}

/-! ### Measure-to-pointwise parabolic weak Harnack inequality -/

section WeakHarnack

/-- Finite pigeonhole over a partition of `ball c_bot ρ_bot ×ˢ Ioo (-1) (-1 / 2)` into tall
parabolic stacks `D_{m, l}` of spatial side `2^k₀` and time height `N_t * 4^k₀`. -/
private lemma exists_tall_stack_density (hn : 0 < n) {c_bot : EuclideanSpace ℝ (Fin n)}
    {ρ_bot δ_margin α₀ : ℝ} (hρ : 0 < ρ_bot) (hδ : 0 < δ_margin) (hα₀ : 0 < α₀)
    {k₀ : ℤ} {N_t L_time : ℕ} (hNt : 0 < N_t) (hL : 0 < L_time)
    (hdiag : (2 : ℝ) ^ k₀ * √(n : ℝ) < δ_margin / 2)
    (hdiv : (L_time : ℝ) * ((N_t : ℝ) * (4 : ℝ) ^ k₀) = 1 / 2)
    {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hS_sub : S ⊆ ball c_bot ρ_bot ×ˢ Ioo (-1 : ℝ) (-1 / 2))
    (hS_vol : ENNReal.ofReal α₀ * volume (ball c_bot ρ_bot ×ˢ Ioo (-1 : ℝ) (-1 / 2)) ≤ volume S) :
    ∃ (m_b : Fin n → ℤ) (l_b : ℕ), l_b < L_time ∧
      eCube k₀ m_b ⊆ ball c_bot (ρ_bot + δ_margin / 2) ∧
      let t_b : ℝ := -1 + (l_b : ℝ) * ((N_t : ℝ) * (4 : ℝ) ^ k₀)
      let D_b := eCube k₀ m_b ×ˢ Ico t_b (t_b + (N_t : ℝ) * (4 : ℝ) ^ k₀)
      ENNReal.ofReal (α₀ / ((ρ_bot + δ_margin / 2) / ρ_bot) ^ n) * volume D_b ≤
        volume (S ∩ D_b) := by
  let h₀ : ℝ := (4 : ℝ) ^ k₀
  let H : ℝ := (N_t : ℝ) * h₀
  have hh₀ : 0 < h₀ := zpow_pos (by norm_num) k₀
  have hH : 0 < H := mul_pos (Nat.cast_pos.mpr hNt) hh₀
  let R_big : ℝ := ρ_bot + δ_margin / 2
  have hR_big : 0 < R_big := by positivity
  let C_cov : ℝ := (R_big / ρ_bot) ^ n
  have hC_cov : 0 < C_cov := by positivity
  classical
  let Q_bot := ball c_bot ρ_bot ×ˢ Ioo (-1 : ℝ) (-1 / 2)
  have hQ_pos : 0 < volume Q_bot := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_pos (measure_ball_pos volume c_bot hρ).ne'
      (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  -- Spatial indices `m` whose cube meets `ball c_bot ρ_bot` lie in a finite integer box.
  let B_int : ℤ := ⌈(‖c_bot‖ + ρ_bot) / (2 : ℝ) ^ k₀⌉ + 2
  let M_fin : Finset (Fin n → ℤ) :=
    (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-B_int) B_int).filter
      fun m ↦ (eCube k₀ m ∩ ball c_bot ρ_bot).Nonempty
  have hM_cov : ∀ x ∈ ball c_bot ρ_bot, dyadicIndex k₀ (WithLp.ofLp x) ∈ M_fin := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_,
      ⟨x, mem_dyadicCube_dyadicIndex k₀ _, hx⟩⟩
    have hx_norm : ‖x‖ ≤ ‖c_bot‖ + ρ_bot := by
      have h1 : ‖x - c_bot‖ < ρ_bot := by simpa [mem_ball, dist_eq_norm] using hx
      have h2 := norm_add_le (x - c_bot) c_bot
      rw [sub_add_cancel] at h2; linarith
    have hxi : |x i| ≤ ‖c_bot‖ + ρ_bot := (PiLp.norm_apply_le x i).trans hx_norm
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k₀ := zpow_pos two_pos k₀
    have hdiv_le : |x i / (2 : ℝ) ^ k₀| ≤ (‖c_bot‖ + ρ_bot) / (2 : ℝ) ^ k₀ := by
      rw [abs_div, abs_of_pos h2k]; exact div_le_div_of_nonneg_right hxi h2k.le
    have hceil : (‖c_bot‖ + ρ_bot) / (2 : ℝ) ^ k₀ ≤ (B_int : ℝ) - 2 := by
      dsimp only [B_int]; push_cast; linarith [Int.le_ceil ((‖c_bot‖ + ρ_bot) / (2 : ℝ) ^ k₀)]
    have h1 : -((B_int : ℝ)) ≤ x i / (2 : ℝ) ^ k₀ := by linarith [(abs_le.mp hdiv_le).1]
    have h2 : x i / (2 : ℝ) ^ k₀ < (B_int : ℝ) := by linarith [(abs_le.mp hdiv_le).2]
    rw [dyadicIndex_apply]
    exact ⟨Int.le_floor.mpr (by exact_mod_cast h1),
      (Int.floor_lt.mpr (by exact_mod_cast h2)).le⟩
  have hM_sub : ∀ m ∈ M_fin, eCube k₀ m ⊆ ball c_bot R_big := by
    intro m hm y hy
    obtain ⟨x, hx_c, hx_b⟩ := (Finset.mem_filter.mp hm).2
    have hd1 : dist y x < δ_margin / 2 := (dist_lt_of_mem_eCube hn hy hx_c).trans hdiag
    have hd2 : dist x c_bot < ρ_bot := mem_ball.mp hx_b
    exact mem_ball.mpr ((dist_triangle y x c_bot).trans_lt (by dsimp only [R_big]; linarith))
  let blocks : Finset ((Fin n → ℤ) × ℕ) := M_fin ×ˢ Finset.range L_time
  let D : (Fin n → ℤ) × ℕ → Set (EuclideanSpace ℝ (Fin n) × ℝ) := fun b ↦
    eCube k₀ b.1 ×ˢ Ico (-1 + (b.2 : ℝ) * H) (-1 + ((b.2 : ℝ) + 1) * H)
  have hD_cov : Q_bot ⊆ ⋃ b ∈ blocks, D b := by
    rintro ⟨x, t⟩ ⟨hx, ht0, ht1⟩
    let l_nat : ℕ := ⌊(t - (-1 : ℝ)) / H⌋.toNat
    have hquot_nn : 0 ≤ (t - (-1 : ℝ)) / H := div_nonneg (by linarith) hH.le
    have hquot_lt : (t - (-1 : ℝ)) / H < (L_time : ℝ) := by
      rw [div_lt_iff₀ hH]; linarith [hdiv]
    have hl_lt : l_nat < L_time := by
      have hfl_nn : 0 ≤ ⌊(t - (-1 : ℝ)) / H⌋ := Int.floor_nonneg.mpr hquot_nn
      have hfl_lt : ⌊(t - (-1 : ℝ)) / H⌋ < (L_time : ℤ) :=
        Int.floor_lt.mpr (by exact_mod_cast hquot_lt)
      omega
    have hl_cast : (l_nat : ℝ) = (⌊(t - (-1 : ℝ)) / H⌋ : ℝ) := by
      dsimp only [l_nat]
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hquot_nn)
    refine mem_biUnion (x := (dyadicIndex k₀ (WithLp.ofLp x), l_nat))
      (Finset.mem_product.mpr ⟨hM_cov x hx, Finset.mem_range.mpr hl_lt⟩) ?_
    refine ⟨mem_dyadicCube_dyadicIndex k₀ _, ?_, ?_⟩
    · rw [hl_cast]
      have := (le_div_iff₀ hH).mp (Int.floor_le ((t - (-1 : ℝ)) / H))
      linarith
    · rw [hl_cast]
      have := (div_lt_iff₀ hH).mp (Int.lt_floor_add_one ((t - (-1 : ℝ)) / H))
      linarith
  have hD_sub_big : (⋃ b ∈ blocks, D b) ⊆ ball c_bot R_big ×ˢ Ico (-1 : ℝ) (-1 / 2) := by
    refine iUnion₂_subset fun b hb ↦ ?_
    obtain ⟨hm, hl⟩ := Finset.mem_product.mp hb
    have hl_lt : b.2 < L_time := Finset.mem_range.mp hl
    have hl1 : ((b.2 : ℝ) + 1) ≤ (L_time : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hl_lt
    exact prod_mono (hM_sub b.1 hm) fun s hs ↦
      ⟨by nlinarith [hs.1], by nlinarith [hs.2, hdiv]⟩
  have hD_disj : (blocks : Set ((Fin n → ℤ) × ℕ)).PairwiseDisjoint D := by
    intro b₁ _ b₂ _ hne
    by_cases hm : b₁.1 = b₂.1
    · have hl : b₁.2 ≠ b₂.2 := fun h ↦ hne (Prod.ext hm h)
      refine Disjoint.set_prod_right ?_ _ _
      rw [Set.disjoint_left]
      intro t ht1 ht2
      rcases lt_or_gt_of_ne hl with h | h
      · have h1 : ((b₁.2 : ℝ) + 1) ≤ (b₂.2 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
        nlinarith [ht1.2, ht2.1]
      · have h1 : ((b₂.2 : ℝ) + 1) ≤ (b₁.2 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
        nlinarith [ht2.2, ht1.1]
    · exact Disjoint.set_prod_left (disjoint_eCube hm) _ _
  have hbig_vol : volume (ball c_bot R_big ×ˢ Ico (-1 : ℝ) (-1 / 2)) =
      ENNReal.ofReal C_cov * volume Q_bot := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod,
      Real.volume_Ico, Real.volume_Ioo,
      Measure.addHaar_ball_of_pos volume c_bot hR_big,
      Measure.addHaar_ball_of_pos volume c_bot hρ, finrank_euclideanSpace_fin]
    have hpow : ENNReal.ofReal (R_big ^ n) = ENNReal.ofReal C_cov * ENNReal.ofReal (ρ_bot ^ n) := by
      rw [← ENNReal.ofReal_mul hC_cov.le]
      congr 1; dsimp only [C_cov]; rw [div_pow]; field_simp [hρ.ne']
    rw [hpow]; ring
  -- Contradiction if every block had `volume (S ∩ D b) < (α₀ / C_cov) * volume (D b)`.
  by_contra hnone
  have hlt_all : ∀ b ∈ blocks,
      volume (S ∩ D b) < ENNReal.ofReal (α₀ / C_cov) * volume (D b) := by
    intro b hb
    obtain ⟨hm, hl⟩ := Finset.mem_product.mp hb
    have hD_eq : D b = eCube k₀ b.1 ×ˢ
        Ico (-1 + (b.2 : ℝ) * ((N_t : ℝ) * (4 : ℝ) ^ k₀))
          (-1 + (b.2 : ℝ) * ((N_t : ℝ) * (4 : ℝ) ^ k₀) + (N_t : ℝ) * (4 : ℝ) ^ k₀) := by
      dsimp only [D, H, h₀]; congr 1; congr 1; ring
    rw [hD_eq]
    exact lt_of_not_ge fun hge ↦ hnone ⟨b.1, b.2, Finset.mem_range.mp hl, hM_sub b.1 hm, hge⟩
  have hblocks_ne : blocks.Nonempty := by
    have hM_ne : M_fin.Nonempty :=
      ⟨dyadicIndex k₀ (WithLp.ofLp c_bot), hM_cov c_bot (mem_ball_self hρ)⟩
    exact hM_ne.product ⟨0, Finset.mem_range.mpr hL⟩
  have hD_ne_top : ∀ b ∈ blocks, volume (D b) ≠ ⊤ := fun b _ ↦ by
    dsimp only [D]
    rw [Measure.volume_eq_prod, Measure.prod_prod, volume_eCube, Real.volume_Ico]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hrhs_ne_top : ∀ b ∈ blocks, ENNReal.ofReal (α₀ / C_cov) * volume (D b) ≠ ⊤ := fun b hb ↦
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hD_ne_top b hb)
  have hlhs_ne_top : ∀ b ∈ blocks, volume (S ∩ D b) ≠ ⊤ := fun b hb ↦
    ne_top_of_lt (hlt_all b hb)
  have hsum_lt : ∑ b ∈ blocks, volume (S ∩ D b) <
      ∑ b ∈ blocks, ENNReal.ofReal (α₀ / C_cov) * volume (D b) := by
    rw [← ENNReal.toReal_lt_toReal (ENNReal.sum_ne_top.mpr hlhs_ne_top)
      (ENNReal.sum_ne_top.mpr hrhs_ne_top),
      ENNReal.toReal_sum hlhs_ne_top, ENNReal.toReal_sum hrhs_ne_top]
    exact Finset.sum_lt_sum_of_nonempty hblocks_ne fun b hb ↦
      (ENNReal.toReal_lt_toReal (hlhs_ne_top b hb) (hrhs_ne_top b hb)).mpr (hlt_all b hb)
  have hS_le_sum : volume S ≤ ∑ b ∈ blocks, volume (S ∩ D b) := by
    have hsub_u : S ⊆ ⋃ b ∈ blocks, S ∩ D b := by
      rw [← inter_iUnion₂]; exact subset_inter Subset.rfl (hS_sub.trans hD_cov)
    exact (measure_mono hsub_u).trans (measure_biUnion_finset_le blocks _)
  have hsum_eq : ∑ b ∈ blocks, volume (D b) = volume (⋃ b ∈ blocks, D b) :=
    (measure_biUnion_finset hD_disj fun b _ ↦
      (measurableSet_eCube k₀ b.1).prod measurableSet_Ico).symm
  have hfin_lt : volume S < ENNReal.ofReal α₀ * volume Q_bot := calc
    volume S ≤ ∑ b ∈ blocks, volume (S ∩ D b) := hS_le_sum
    _ < ∑ b ∈ blocks, ENNReal.ofReal (α₀ / C_cov) * volume (D b) := hsum_lt
    _ = ENNReal.ofReal (α₀ / C_cov) * volume (⋃ b ∈ blocks, D b) := by
        rw [← Finset.mul_sum, hsum_eq]
    _ ≤ ENNReal.ofReal (α₀ / C_cov) * volume (ball c_bot R_big ×ˢ Ico (-1 : ℝ) (-1 / 2)) :=
        mul_le_mul_of_nonneg_left (measure_mono hD_sub_big) zero_le
    _ = ENNReal.ofReal α₀ * volume Q_bot := by
        rw [hbig_vol, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; field_simp [hC_cov.ne']
  exact not_le.mpr hfin_lt hS_vol

/-- Helper: propagate `u ≥ s'` on `closedBall c₀ (2 * ℓ₀) × {t₁}` to `u x_top t_top` via
`ball_walk_propagation` followed by `forward_positivity_propagation`. -/
private lemma propagate_to_top_point {lam Lam ℓ₀ D_max : ℝ}
    (hℓ₀ : 0 < ℓ₀) (hD : 0 < D_max)
    {θ_step c_step c_p C_γ : ℝ} (hθ : 0 < θ_step) (hc_pos : 0 < c_step)
    (hc_p : 0 < c_p) (hC_γ : 0 < C_γ)
    (hwalk : ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))} {c₀ c₁ : EuclideanSpace ℝ (Fin n)}
      {r t₁ s₀ f₀ : ℝ} {K : ℕ}
      {a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
      {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
      Convex ℝ Ω → 0 < r → 0 ≤ s₀ → 0 ≤ f₀ → ‖c₁ - c₀‖ ≤ (K : ℝ) * (r / 2) →
      closedBall c₀ (2 * r) ⊆ Ω → closedBall c₁ (2 * r) ⊆ Ω →
      (∀ x ∈ Ω, ∀ t ∈ Ioo t₁ (t₁ + (K : ℝ) * (4 * θ_step * r ^ 2)),
        IsUniformlyParabolicMatrix lam Lam (a x t)) →
      ContinuousOn (uncurry u) (Ω ×ˢ Icc t₁ (t₁ + (K : ℝ) * (4 * θ_step * r ^ 2))) →
      (∀ x ∈ Ω, ∀ t ∈ Ioo t₁ (t₁ + (K : ℝ) * (4 * θ_step * r ^ 2)),
        ContDiffAt ℝ 2 (fun y ↦ u y t) x) →
      (∀ x ∈ Ω, ∀ t ∈ Ioo t₁ (t₁ + (K : ℝ) * (4 * θ_step * r ^ 2)),
        DifferentiableAt ℝ (u x) t) →
      (∀ x ∈ Ω, ∀ t ∈ Icc t₁ (t₁ + (K : ℝ) * (4 * θ_step * r ^ 2)), 0 ≤ u x t) →
      (∀ x ∈ Ω, ∀ t ∈ Ioo t₁ (t₁ + (K : ℝ) * (4 * θ_step * r ^ 2)),
        -f₀ ≤ deriv (u x) t - ∑ i, ∑ j, a x t i j * hessianMatrix (fun y ↦ u y t) x i j) →
      (∀ x ∈ closedBall c₀ r, s₀ ≤ u x t₁) →
      ∀ x ∈ closedBall c₁ r,
        c_step ^ K * s₀ - (K : ℝ) * (f₀ * (4 * θ_step * r ^ 2)) ≤
          u x (t₁ + (K : ℝ) * (4 * θ_step * r ^ 2)))
    (hfwd : ∀ {c : EuclideanSpace ℝ (Fin n)} {R t₁ t₂ s₀ f₀ : ℝ}
      {a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
      {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
      0 < R → t₁ < t₂ → 0 ≤ s₀ → 0 ≤ f₀ →
      (∀ x ∈ ball c R, ∀ t ∈ Ioo t₁ t₂, IsUniformlyParabolicMatrix lam Lam (a x t)) →
      ContinuousOn (uncurry u) (closedBall c R ×ˢ Icc t₁ t₂) →
      (∀ x ∈ ball c R, ∀ t ∈ Ioo t₁ t₂, ContDiffAt ℝ 2 (fun y ↦ u y t) x) →
      (∀ x ∈ ball c R, ∀ t ∈ Ioo t₁ t₂, DifferentiableAt ℝ (u x) t) →
      (∀ x ∈ closedBall c R, ∀ t ∈ Icc t₁ t₂, 0 ≤ u x t) →
      (∀ x ∈ ball c R, ∀ t ∈ Ioo t₁ t₂,
        -f₀ ≤ deriv (u x) t - ∑ i, ∑ j, a x t i j * hessianMatrix (fun y ↦ u y t) x i j) →
      (∀ x ∈ closedBall c R, s₀ ≤ u x t₁) →
      ∀ x ∈ closedBall c (R / 2), ∀ t ∈ Icc t₁ t₂,
        c_p * Real.exp (-(C_γ / R ^ 2) * (t - t₁)) * s₀ - f₀ * (t - t₁) ≤ u x t)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {c₀ x_top : EuclideanSpace ℝ (Fin n)}
    {t₁ t_top s' f₀ : ℝ}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (hs' : 0 < s') (hf₀ : 0 ≤ f₀)
    (hdist : ‖x_top - c₀‖ ≤ D_max)
    (hc₀_sub : closedBall c₀ (2 * ℓ₀) ⊆ Ω) (hx_sub : closedBall x_top (2 * ℓ₀) ⊆ Ω)
    (ht₁_ge : -1 ≤ t₁) (ht₁_le : t₁ ≤ -7 / 16) (ht_top_ge : -1 / 4 ≤ t_top) (ht_top_le : t_top ≤ 0)
    (hT_walk_le : (⌈2 * D_max / ℓ₀⌉₊ : ℝ) * (4 * θ_step * ℓ₀ ^ 2) ≤ 1 / 16)
    (hf_walk : f₀ * ((⌈2 * D_max / ℓ₀⌉₊ : ℝ) * (4 * θ_step * ℓ₀ ^ 2)) ≤
      (1 / 2) * c_step ^ ⌈2 * D_max / ℓ₀⌉₊ * s')
    (hf_fwd : f₀ ≤ (1 / 4) * c_p * Real.exp (-C_γ / ℓ₀ ^ 2) *
      c_step ^ ⌈2 * D_max / ℓ₀⌉₊ * s')
    (ha : ∀ x ∈ Ω, ∀ t ∈ Ioo (-1 : ℝ) 0, IsUniformlyParabolicMatrix lam Lam (a x t))
    (hu_cont : ContinuousOn (uncurry u) (Ω ×ˢ Icc (-1 : ℝ) 0))
    (hu_cd : ContDiffOn ℝ 2 (uncurry u) (Ω ×ˢ Ioo (-1 : ℝ) 0))
    (hu_nn : ∀ x ∈ Ω, ∀ t ∈ Icc (-1 : ℝ) 0, 0 ≤ u x t)
    (hu_super : ∀ x ∈ Ω, ∀ t ∈ Ioo (-1 : ℝ) 0,
      -f₀ ≤ deriv (u x) t - ∑ i, ∑ j, a x t i j * hessianMatrix (fun y ↦ u y t) x i j)
    (hinit : ∀ x ∈ closedBall c₀ ℓ₀, s' ≤ u x t₁) :
    (1 / 4) * c_p * Real.exp (-C_γ / ℓ₀ ^ 2) * c_step ^ ⌈2 * D_max / ℓ₀⌉₊ * s' ≤
      u x_top t_top := by
  let K_w : ℕ := ⌈2 * D_max / ℓ₀⌉₊
  let T_w : ℝ := (K_w : ℝ) * (4 * θ_step * ℓ₀ ^ 2)
  let t₂ : ℝ := t₁ + T_w
  have hT_w_nn : 0 ≤ T_w := by positivity
  have ht₂_lt_top : t₂ < t_top := by linarith
  have hIoo_w : Ioo t₁ t₂ ⊆ Ioo (-1 : ℝ) 0 := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hIcc_w : Icc t₁ t₂ ⊆ Icc (-1 : ℝ) 0 := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hdist_K : ‖x_top - c₀‖ ≤ (K_w : ℝ) * (ℓ₀ / 2) := by
    have hceil : 2 * D_max / ℓ₀ ≤ (K_w : ℝ) := Nat.le_ceil _
    have hmul := mul_le_mul_of_nonneg_right hceil (by positivity : 0 ≤ ℓ₀ / 2)
    have heq : 2 * D_max / ℓ₀ * (ℓ₀ / 2) = D_max := by field_simp [hℓ₀.ne']
    linarith
  have hcd_x : ∀ x ∈ Ω, ∀ t ∈ Ioo (-1 : ℝ) 0, ContDiffAt ℝ 2 (fun y ↦ u y t) x := fun x hx t ht ↦ by
    have hu_at := hu_cd.contDiffAt ((hΩ_open.prod isOpen_Ioo).mem_nhds (x := (x, t)) ⟨hx, ht⟩)
    have heq : (fun y ↦ u y t) = uncurry u ∘ fun y ↦ (y, t) := rfl
    rw [heq]; exact hu_at.comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hdiff_t : ∀ x ∈ Ω, ∀ t ∈ Ioo (-1 : ℝ) 0, DifferentiableAt ℝ (u x) t := fun x hx t ht ↦ by
    have hu_at := hu_cd.contDiffAt ((hΩ_open.prod isOpen_Ioo).mem_nhds (x := (x, t)) ⟨hx, ht⟩)
    have heq : u x = uncurry u ∘ fun s ↦ (x, s) := rfl
    rw [heq]
    exact (hu_at.comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by decide)
  have hwalk_res := hwalk hΩ_conv hℓ₀ hs'.le hf₀ hdist_K hc₀_sub hx_sub
    (fun x hx t ht ↦ ha x hx t (hIoo_w ht))
    (hu_cont.mono (prod_mono Subset.rfl hIcc_w))
    (fun x hx t ht ↦ hcd_x x hx t (hIoo_w ht))
    (fun x hx t ht ↦ hdiff_t x hx t (hIoo_w ht))
    (fun x hx t ht ↦ hu_nn x hx t (hIcc_w ht))
    (fun x hx t ht ↦ hu_super x hx t (hIoo_w ht))
    hinit
  let s₂ : ℝ := (1 / 2) * c_step ^ K_w * s'
  have hs₂_nn : 0 ≤ s₂ := by positivity
  have hinit₂ : ∀ x ∈ closedBall x_top ℓ₀, s₂ ≤ u x t₂ := fun x hx ↦ by
    have h1 := hwalk_res x hx
    have h2 : (K_w : ℝ) * (f₀ * (4 * θ_step * ℓ₀ ^ 2)) = f₀ * T_w := by dsimp only [T_w]; ring
    change f₀ * T_w ≤ s₂ at hf_walk
    dsimp only [t₂, T_w, s₂] at h1 h2 hf_walk ⊢
    linarith
  have hball_sub : closedBall x_top ℓ₀ ⊆ Ω :=
    (closedBall_subset_closedBall (by linarith)).trans hx_sub
  have hIoo_f : Ioo t₂ t_top ⊆ Ioo (-1 : ℝ) 0 :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hIcc_f : Icc t₂ t_top ⊆ Icc (-1 : ℝ) 0 :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hfwd_res := hfwd hℓ₀ ht₂_lt_top hs₂_nn hf₀
    (fun x hx t ht ↦ ha x (hball_sub (ball_subset_closedBall hx)) t (hIoo_f ht))
    (hu_cont.mono (prod_mono hball_sub hIcc_f))
    (fun x hx t ht ↦ hcd_x x (hball_sub (ball_subset_closedBall hx)) t (hIoo_f ht))
    (fun x hx t ht ↦ hdiff_t x (hball_sub (ball_subset_closedBall hx)) t (hIoo_f ht))
    (fun x hx t ht ↦ hu_nn x (hball_sub hx) t (hIcc_f ht))
    (fun x hx t ht ↦ hu_super x (hball_sub (ball_subset_closedBall hx)) t (hIoo_f ht))
    hinit₂ x_top (mem_closedBall_self (by positivity)) t_top ⟨ht₂_lt_top.le, le_rfl⟩
  have hdt_le1 : t_top - t₂ ≤ 1 := by linarith
  have hexp_ge : Real.exp (-C_γ / ℓ₀ ^ 2) ≤ Real.exp (-(C_γ / ℓ₀ ^ 2) * (t_top - t₂)) := by
    refine Real.exp_le_exp.mpr ?_
    have hpos : 0 < C_γ / ℓ₀ ^ 2 := by positivity
    have h1 : (C_γ / ℓ₀ ^ 2) * (t_top - t₂) ≤ (C_γ / ℓ₀ ^ 2) * 1 :=
      mul_le_mul_of_nonneg_left hdt_le1 hpos.le
    rw [neg_div]; linarith
  have hmul_exp : c_p * Real.exp (-C_γ / ℓ₀ ^ 2) * s₂ ≤
      c_p * Real.exp (-(C_γ / ℓ₀ ^ 2) * (t_top - t₂)) * s₂ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_ge hc_p.le) hs₂_nn
  have hf_le : f₀ * (t_top - t₂) ≤ f₀ := by
    have := mul_le_mul_of_nonneg_left hdt_le1 hf₀; linarith
  dsimp only [s₂, K_w] at hfwd_res hmul_exp
  linarith

/-- **Parabolic weak Harnack inequality on a general open convex domain `Ω`**: if `u ≥ 0` is a
`C²` supersolution (`∂_t u - ∑ a_{ij} D²_{ij} u ≥ -f₀`) on `Ω × [-1, 0]` with `f₀ ≤ ε_wh` and
`volume ({z ∈ ball c_bot ρ_bot ×ˢ Ioo (-1) (-1/2) | 1 ≤ u z.1 z.2}) ≥ α₀ * volume (...)`,
then `c_wh ≤ u x t` for every `x ∈ K_top` and `t ∈ [-1/4, 0]`. -/
theorem parabolic_weak_harnack_convex (hn : 0 < n) {lam Lam α₀ ρ_bot δ_margin D_diam : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hα₀ : 0 < α₀) (hρ : 0 < ρ_bot)
    (hδ_m : 0 < δ_margin) (hD : 0 < D_diam) :
    ∃ c_wh ε_wh : ℝ, 0 < c_wh ∧ 0 < ε_wh ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))} {c_bot : EuclideanSpace ℝ (Fin n)}
        {K_top : Set (EuclideanSpace ℝ (Fin n))} {f₀ : ℝ}
        {a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
        {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
        IsOpen Ω → Convex ℝ Ω → 0 ≤ f₀ → f₀ ≤ ε_wh →
        closedBall c_bot (ρ_bot + δ_margin) ⊆ Ω →
        (∀ x ∈ K_top, closedBall x δ_margin ⊆ Ω ∧ ‖x - c_bot‖ ≤ D_diam) →
        (∀ x ∈ Ω, ∀ t ∈ Ioo (-1 : ℝ) 0, IsUniformlyParabolicMatrix lam Lam (a x t)) →
        ContinuousOn (uncurry u) (Ω ×ˢ Icc (-1 : ℝ) 0) →
        ContDiffOn ℝ 2 (uncurry u) (Ω ×ˢ Ioo (-1 : ℝ) 0) →
        (∀ x ∈ Ω, ∀ t ∈ Icc (-1 : ℝ) 0, 0 ≤ u x t) →
        (∀ x ∈ Ω, ∀ t ∈ Ioo (-1 : ℝ) 0,
          -f₀ ≤ deriv (u x) t - ∑ i, ∑ j, a x t i j * hessianMatrix (fun y ↦ u y t) x i j) →
        ENNReal.ofReal α₀ * volume (ball c_bot ρ_bot ×ˢ Ioo (-1 : ℝ) (-1 / 2)) ≤
          volume ({z ∈ ball c_bot ρ_bot ×ˢ Ioo (-1 : ℝ) (-1 / 2) | 1 ≤ u z.1 z.2}) →
        ∀ x ∈ K_top, ∀ t ∈ Icc (-1 / 4 : ℝ) 0, c_wh ≤ u x t := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let r₁ : ℝ := 4 * √(n : ℝ)
  have hr₁ : 0 < r₁ := by positivity
  obtain ⟨R_pm, M_pm, μ_pm, ε_pm, hR_pm_gt, hM_pm_gt, hμ_pos, hμ_lt1, hε_pm, hpm⟩ :=
    point_to_measure_scaled (n := n) hn hlam hLam hr₁
  obtain ⟨θ_step, c_step, hθ_pos, _hθ100, hc_step_pos, hc_step_le1, hwalk⟩ :=
    ball_walk_propagation (n := n) hn hlam hLam
  let p_fwd : ℕ := 2 + ⌈(n : ℝ) * Lam / lam⌉₊
  let c_p : ℝ := (3 / 4 : ℝ) ^ p_fwd
  have hc_p_pos : 0 < c_p := by positivity
  have hc_p_le1 : c_p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let C_γ : ℝ := 4 * (p_fwd : ℝ) * (n : ℝ) * Lam
  have hC_γ : 0 < C_γ := by
    have hp_pos : (0 : ℝ) < p_fwd := Nat.cast_pos.mpr (by dsimp only [p_fwd]; omega)
    have hLam_pos : 0 < Lam := hlam.trans_le hLam
    positivity
  have hfwd : ∀ {c : EuclideanSpace ℝ (Fin n)} {R t₁ t₂ s₀ f₀ : ℝ}
      {a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
      {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
      0 < R → t₁ < t₂ → 0 ≤ s₀ → 0 ≤ f₀ →
      (∀ x ∈ ball c R, ∀ t ∈ Ioo t₁ t₂, IsUniformlyParabolicMatrix lam Lam (a x t)) →
      ContinuousOn (uncurry u) (closedBall c R ×ˢ Icc t₁ t₂) →
      (∀ x ∈ ball c R, ∀ t ∈ Ioo t₁ t₂, ContDiffAt ℝ 2 (fun y ↦ u y t) x) →
      (∀ x ∈ ball c R, ∀ t ∈ Ioo t₁ t₂, DifferentiableAt ℝ (u x) t) →
      (∀ x ∈ closedBall c R, ∀ t ∈ Icc t₁ t₂, 0 ≤ u x t) →
      (∀ x ∈ ball c R, ∀ t ∈ Ioo t₁ t₂,
        -f₀ ≤ deriv (u x) t - ∑ i, ∑ j, a x t i j * hessianMatrix (fun y ↦ u y t) x i j) →
      (∀ x ∈ closedBall c R, s₀ ≤ u x t₁) →
      ∀ x ∈ closedBall c (R / 2), ∀ t ∈ Icc t₁ t₂,
        c_p * Real.exp (-(C_γ / R ^ 2) * (t - t₁)) * s₀ - f₀ * (t - t₁) ≤ u x t := by
    intro c R t₁ t₂ s₀ f₀ a u hR ht hs₀ hf₀ ha hu_c hu_cd hu_d hu_nn hu_sup hinit x hx t ht_mem
    have hres := forward_positivity_propagation hR ht.le hlam hLam hs₀ hf₀ ha hu_c hu_cd hu_d
      hu_nn hu_sup hinit x hx t ht_mem
    have heq : c_p * Real.exp (-(C_γ / R ^ 2) * (t - t₁)) * s₀ =
        s₀ * (3 / 4 : ℝ) ^ p_fwd * Real.exp (-(4 * (p_fwd : ℝ) * (n : ℝ) * Lam / R ^ 2) *
          (t - t₁)) := by dsimp only [c_p, C_γ]; ring
    rw [heq]; exact hres
  -- Ball-to-cube volume fraction `c_vol = volume (ball 0 (1/2)) ∈ (0, 1]`.
  let c_vol : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2))).toReal
  have hc_vol_pos : 0 < c_vol :=
    ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num)).ne' measure_ball_lt_top.ne
  have hc_vol_le1 : c_vol ≤ 1 := by
    have hsub : ball (eCenter (n := n) 0 0) ((2 : ℝ) ^ (0 : ℤ) / 2) ⊆ eCube 0 0 :=
      ball_subset_eCube 0 0
    have hle : volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) ≤ ENNReal.ofReal 1 := by
      have h1 : volume (ball (eCenter (n := n) 0 0) (1 / 2)) ≤ volume (eCube (n := n) 0 0) :=
        measure_mono (by simpa using hsub)
      rw [Measure.addHaar_ball_center, volume_eCube] at h1
      simpa using h1
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans (by simp)
  -- Ink-spots threshold `δ`, stack height `m_st`, contraction factor `θ < 1`.
  let δ : ℝ := 1 - c_vol * μ_pm
  have hδ_pos : 0 < δ := by
    have h1 : c_vol * μ_pm < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left hμ_pos.le hc_vol_le1) hμ_lt1
    dsimp only [δ]; linarith
  have hδ_lt1 : δ < 1 := by
    have : 0 < c_vol * μ_pm := mul_pos hc_vol_pos hμ_pos
    dsimp only [δ]; linarith
  let m_st : ℕ := max 2 (⌈10 * δ / (1 - δ)⌉₊ + 1)
  have hm_st_ge2 : 2 ≤ m_st := le_max_left _ _
  have hm_st_pos : (0 : ℝ) < (m_st : ℝ) := Nat.cast_pos.mpr (by omega)
  let θ : ℝ := δ * (1 + 5 / (m_st : ℝ))
  have hθ_pos' : 0 < θ := by positivity
  have hθ_lt1 : θ < 1 := by
    have hm_gt : 10 * δ / (1 - δ) < (m_st : ℝ) := by
      have h1 : ⌈10 * δ / (1 - δ)⌉₊ + 1 ≤ m_st := le_max_right _ _
      have h2 : 10 * δ / (1 - δ) ≤ (⌈10 * δ / (1 - δ)⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : (⌈10 * δ / (1 - δ)⌉₊ : ℝ) + 1 ≤ (m_st : ℝ) := by exact_mod_cast h1
      linarith
    have h5 : 5 * δ / (m_st : ℝ) < (1 - δ) / 2 := by
      rw [div_lt_iff₀ hm_st_pos]
      have := mul_lt_mul_of_pos_right hm_gt (sub_pos.mpr hδ_lt1)
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hδ_lt1.ne')] at this
      linarith
    have hθ_eq : θ = δ + 5 * δ / (m_st : ℝ) := by dsimp only [θ]; ring
    linarith
  -- Choose iteration depth `K_iter` and stack block count `N_t = 2^M` from `α₂`.
  let C_cov : ℝ := ((ρ_bot + δ_margin / 2) / ρ_bot) ^ n
  have hC_cov : 0 < C_cov := by positivity
  let α₂ : ℝ := α₀ / C_cov
  have hα₂ : 0 < α₂ := by positivity
  obtain ⟨K_iter, hK_iter⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < α₂ / 4) hθ_lt1
  let M : ℕ := ⌈(5 + (m_st : ℝ)) / (α₂ * (1 - θ))⌉₊ + 1
  let N_t : ℕ := 2 ^ M
  have hNt_pos : 0 < N_t := Nat.two_pow_pos M
  have hCap_lt : ((5 + (m_st : ℝ)) / (4 * (N_t : ℝ))) / (1 - θ) < α₂ / 4 := by
    have h2M : (M : ℝ) < (N_t : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := M)
    have hM_gt : (5 + (m_st : ℝ)) / (α₂ * (1 - θ)) < (N_t : ℝ) := by
      have h1 : (5 + (m_st : ℝ)) / (α₂ * (1 - θ)) ≤ (⌈(5 + (m_st : ℝ)) / (α₂ * (1 - θ))⌉₊ : ℝ) :=
        Nat.le_ceil _
      have h2 : (⌈(5 + (m_st : ℝ)) / (α₂ * (1 - θ))⌉₊ : ℝ) + 1 = (M : ℝ) := by
        dsimp only [M]; push_cast; rfl
      linarith
    have h1mθ : 0 < 1 - θ := sub_pos.mpr hθ_lt1
    rw [div_lt_iff₀ h1mθ, div_lt_iff₀ (by positivity : 0 < 4 * (N_t : ℝ))]
    have := (div_lt_iff₀ (by positivity : 0 < α₂ * (1 - θ))).mp hM_gt
    linarith
  -- Choose dyadic level `k₀` small enough for all spatial margins, ball-walking time, and tiling.
  let D_max : ℝ := D_diam + ρ_bot + δ_margin
  have hD_max : 0 < D_max := by positivity
  have hR_pm_pos : 0 < R_pm :=
    lt_of_lt_of_le (by positivity) ((le_max_right r₁ 1).trans hR_pm_gt.le)
  let B_scale : ℝ := max (2 * √(n : ℝ) / δ_margin)
    (max (2 * R_pm / δ_margin)
      (max (2 / δ_margin) (max (16 * (8 * D_max + 4) * θ_step) (max 8 (M : ℝ)))))
  let K_neg : ℕ := max (M + 1) (⌈B_scale⌉₊ + 1)
  let k₀ : ℤ := -(K_neg : ℤ)
  let ℓ₀ : ℝ := (2 : ℝ) ^ k₀
  let h₀ : ℝ := (4 : ℝ) ^ k₀
  have hℓ₀_pos : 0 < ℓ₀ := zpow_pos two_pos k₀
  have hh₀_pos : 0 < h₀ := zpow_pos (by norm_num) k₀
  have hh₀_eq : h₀ = ℓ₀ ^ 2 := four_zpow_eq_two_zpow_sq k₀
  have hℓ₀_lt_inv : ℓ₀ < 1 / (K_neg : ℝ) := by
    have hpow : (K_neg : ℝ) < (2 : ℝ) ^ K_neg := by exact_mod_cast Nat.lt_two_pow_self (n := K_neg)
    have hK_pos : (0 : ℝ) < K_neg := by
      have : 1 ≤ K_neg := le_trans (by omega) (le_max_left _ _)
      exact_mod_cast this
    have hℓ_eq : ℓ₀ = ((2 : ℝ) ^ K_neg)⁻¹ := by
      dsimp only [ℓ₀, k₀]; rw [_root_.zpow_neg, zpow_natCast]
    rw [hℓ_eq, one_div]; exact inv_strictAnti₀ hK_pos hpow
  have hB_lt_K : B_scale < (K_neg : ℝ) := by
    have h1 : B_scale ≤ (⌈B_scale⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈B_scale⌉₊ : ℝ) + 1 ≤ (K_neg : ℝ) := by exact_mod_cast le_max_right (M + 1) _
    linarith
  have hℓ₀_le_invB : ∀ {v : ℝ}, 0 < v → v ≤ B_scale → ℓ₀ * v < 1 := by
    intro v hv hvB
    have hK_pos : (0 : ℝ) < K_neg := lt_trans (lt_of_lt_of_le hv hvB) hB_lt_K
    calc ℓ₀ * v < (1 / (K_neg : ℝ)) * v := mul_lt_mul_of_pos_right hℓ₀_lt_inv hv
      _ ≤ (1 / (K_neg : ℝ)) * (K_neg : ℝ) :=
          mul_le_mul_of_nonneg_left (hvB.trans hB_lt_K.le) (by positivity)
      _ = 1 := by field_simp [hK_pos.ne']
  have hdiag : ℓ₀ * √(n : ℝ) < δ_margin / 2 := by
    have h1 := hℓ₀_le_invB (by positivity : 0 < 2 * √(n : ℝ) / δ_margin) (le_max_left _ _)
    have h2 : ℓ₀ * (2 * √(n : ℝ) / δ_margin) = (ℓ₀ * √(n : ℝ)) / (δ_margin / 2) := by ring
    rw [h2, div_lt_one (by positivity)] at h1; exact h1
  have hRpm_margin : R_pm * ℓ₀ < δ_margin / 2 := by
    have h1 := hℓ₀_le_invB (by positivity : 0 < 2 * R_pm / δ_margin)
      ((le_max_left _ _).trans (le_max_right _ _))
    have h2 : ℓ₀ * (2 * R_pm / δ_margin) = (R_pm * ℓ₀) / (δ_margin / 2) := by ring
    rw [h2, div_lt_one (by positivity)] at h1; exact h1
  have h2ℓ₀_le : 2 * ℓ₀ ≤ δ_margin := by
    have h1 := hℓ₀_le_invB (by positivity : 0 < 2 / δ_margin)
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    have h2 : ℓ₀ * (2 / δ_margin) = (2 * ℓ₀) / δ_margin := by ring
    rw [h2, div_lt_one hδ_m] at h1; exact h1.le
  have hℓ₀_lt_8 : ℓ₀ < 1 / 8 := by
    have h1 := hℓ₀_le_invB (by norm_num : (0 : ℝ) < 8)
      (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans (le_max_right _ _))
    linarith
  have h3h₀_le : 3 * h₀ ≤ 1 / 16 := by
    rw [hh₀_eq]
    have hsq : ℓ₀ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hℓ₀_pos.le hℓ₀_lt_8.le 2
    linarith
  have hT_walk_le : (⌈2 * D_max / ℓ₀⌉₊ : ℝ) * (4 * θ_step * ℓ₀ ^ 2) ≤ 1 / 16 := by
    have hceil_le : (⌈2 * D_max / ℓ₀⌉₊ : ℝ) ≤ 2 * D_max / ℓ₀ + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h1 := hℓ₀_le_invB (by positivity : 0 < 16 * (8 * D_max + 4) * θ_step)
      ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _))
    have h2 : (2 * D_max / ℓ₀ + 1) * (4 * θ_step * ℓ₀ ^ 2) =
        8 * D_max * θ_step * ℓ₀ + 4 * θ_step * ℓ₀ ^ 2 := by
      field_simp [hℓ₀_pos.ne']; ring
    have hsq : ℓ₀ ^ 2 ≤ ℓ₀ := by
      rw [sq]; exact mul_le_of_le_one_right hℓ₀_pos.le (by linarith [hℓ₀_lt_8])
    have h3 : (⌈2 * D_max / ℓ₀⌉₊ : ℝ) * (4 * θ_step * ℓ₀ ^ 2) ≤
        (2 * D_max / ℓ₀ + 1) * (4 * θ_step * ℓ₀ ^ 2) :=
      mul_le_mul_of_nonneg_right hceil_le (by positivity)
    have h4 : 4 * θ_step * ℓ₀ ^ 2 ≤ 4 * θ_step * ℓ₀ :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have h5 : (8 * D_max + 4) * θ_step * ℓ₀ < 1 / 16 := by
      have h1' : 16 * ((8 * D_max + 4) * θ_step * ℓ₀) < 1 := by
        calc 16 * ((8 * D_max + 4) * θ_step * ℓ₀)
            = ℓ₀ * (16 * (8 * D_max + 4) * θ_step) := by ring
          _ < 1 := h1
      linarith
    calc (⌈2 * D_max / ℓ₀⌉₊ : ℝ) * (4 * θ_step * ℓ₀ ^ 2)
        ≤ 8 * D_max * θ_step * ℓ₀ + 4 * θ_step * ℓ₀ ^ 2 := h2 ▸ h3
      _ ≤ 8 * D_max * θ_step * ℓ₀ + 4 * θ_step * ℓ₀ := add_le_add le_rfl h4
      _ = (8 * D_max + 4) * θ_step * ℓ₀ := by ring
      _ ≤ 1 / 16 := h5.le
  -- Exact time tiling: `L_time * (N_t * h₀) = 1 / 2`.
  have hK_ge_M : M + 1 ≤ K_neg := le_max_left _ _
  let L_exp : ℕ := 2 * K_neg - M - 1
  let L_time : ℕ := 2 ^ L_exp
  have hL_pos : 0 < L_time := Nat.two_pow_pos L_exp
  have hdiv : (L_time : ℝ) * ((N_t : ℝ) * h₀) = 1 / 2 := by
    have hsum_exp : L_exp + M + 1 = 2 * K_neg := by dsimp only [L_exp]; omega
    have hh₀_2 : h₀ = ((2 : ℝ) ^ (2 * K_neg))⁻¹ := by
      rw [hh₀_eq]; dsimp only [ℓ₀, k₀]
      rw [_root_.zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm K_neg 2]
    rw [hh₀_2]
    have hpow_eq : ((L_time : ℝ) * (N_t : ℝ)) * 2 = (2 : ℝ) ^ (2 * K_neg) := by
      dsimp only [L_time, N_t]
      push_cast
      rw [← pow_add, ← pow_succ, hsum_exp]
    have h2ne : (2 : ℝ) ^ (2 * K_neg) ≠ 0 := by positivity
    calc (L_time : ℝ) * ((N_t : ℝ) * ((2 : ℝ) ^ (2 * K_neg))⁻¹)
        = ((L_time : ℝ) * (N_t : ℝ)) / (2 : ℝ) ^ (2 * K_neg) := by ring
      _ = ((L_time : ℝ) * (N_t : ℝ)) / (((L_time : ℝ) * (N_t : ℝ)) * 2) := by rw [hpow_eq]
      _ = 1 / 2 := by
          have hne : (L_time : ℝ) * (N_t : ℝ) ≠ 0 := by positivity
          field_simp [hne]
  -- Ink-spots multiplier `M_ink` and final weak Harnack constants `c_wh`, `ε_wh`.
  let c_fwd : ℝ := (1 / 4) * c_p * Real.exp (-C_γ * (m_st : ℝ) / (16 * (n : ℝ)))
  have hc_fwd_pos : 0 < c_fwd := by positivity
  have hc_fwd_lt1 : c_fwd < 1 := by
    have hnum_np : -C_γ * (m_st : ℝ) ≤ 0 := by
      rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg hC_γ.le hm_st_pos.le)
    have hexp : Real.exp (-C_γ * (m_st : ℝ) / (16 * (n : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hnum_np (by positivity))
    have hmul : c_p * Real.exp (-C_γ * (m_st : ℝ) / (16 * (n : ℝ))) ≤ 1 * 1 :=
      mul_le_mul hc_p_le1 hexp (Real.exp_pos _).le zero_le_one
    dsimp only [c_fwd]; linarith
  let M_ink : ℝ := M_pm / c_fwd
  have hM_ink_gt1 : 1 < M_ink := by
    rw [one_lt_div hc_fwd_pos]; exact hc_fwd_lt1.trans hM_pm_gt
  let s_0 : ℝ := (1 / 2) * (M_ink ^ K_iter)⁻¹
  have hs_0_pos : 0 < s_0 := by positivity
  let c_base : ℝ := (1 / 4) * c_p * Real.exp (-C_γ / ℓ₀ ^ 2) * c_step ^ ⌈2 * D_max / ℓ₀⌉₊
  have hc_base_pos : 0 < c_base := by positivity
  let c_wh : ℝ := c_base * (s_0 / M_pm)
  have hc_wh_pos : 0 < c_wh := by positivity
  let T_walk : ℝ := (⌈2 * D_max / ℓ₀⌉₊ : ℝ) * (4 * θ_step * ℓ₀ ^ 2)
  let ε_wh : ℝ := min (ε_pm * (s_0 / M_pm) / h₀)
    (min (c_fwd * s_0 / ((m_st : ℝ) * h₀))
      (min ((1 / 2) * c_step ^ ⌈2 * D_max / ℓ₀⌉₊ * (s_0 / M_pm) / (T_walk + 1)) c_wh))
  have hε_wh_pos : 0 < ε_wh := lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) hc_wh_pos))
  refine ⟨c_wh, ε_wh, hc_wh_pos, hε_wh_pos, ?_⟩
  intro Ω c_bot K_top f₀ a u hΩ_open hΩ_conv hf₀ hf₀_le hc_bot_sub hK_top ha hu_cont hu_cd
    hu_nn hu_super hmeas_bot x_top hx_top t_top ht_top
  -- Extract a single tall stack `D_b` where `{1 ≤ u}` has density `≥ α₂`.
  obtain ⟨m_b, l_b, hl_b, hm_b_sub, hD_b_dens⟩ := exists_tall_stack_density
    (S := {z ∈ ball c_bot ρ_bot ×ˢ Ioo (-1 : ℝ) (-1 / 2) | 1 ≤ u z.1 z.2})
    hn hρ hδ_m hα₀ hNt_pos hL_pos hdiag hdiv (fun _ hz ↦ hz.1) hmeas_bot
  let t_b : ℝ := -1 + (l_b : ℝ) * ((N_t : ℝ) * h₀)
  let t_end : ℝ := t_b + (N_t : ℝ) * h₀
  let D_b : Set (EuclideanSpace ℝ (Fin n) × ℝ) := eCube k₀ m_b ×ˢ Ico t_b t_end
  have ht_b_ge : -1 ≤ t_b := by
    have : (0 : ℝ) ≤ (l_b : ℝ) * ((N_t : ℝ) * h₀) := by positivity
    dsimp only [t_b]; linarith
  have ht_end_le : t_end ≤ -1 / 2 := by
    have hl1 : ((l_b : ℝ) + 1) ≤ (L_time : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hl_b
    have hmul : ((l_b : ℝ) + 1) * ((N_t : ℝ) * h₀) ≤ (L_time : ℝ) * ((N_t : ℝ) * h₀) :=
      mul_le_mul_of_nonneg_right hl1 (by positivity)
    have heq : t_end = -1 + ((l_b : ℝ) + 1) * ((N_t : ℝ) * h₀) := by dsimp only [t_end, t_b]; ring
    linarith [hdiv]
  -- Prove `c_wh ≤ u x_top t_top` by contradiction using `K_iter` ink-spots steps on `D_b`.
  by_contra hlt_top
  have hu_top_lt : u x_top t_top < c_wh := lt_of_not_ge hlt_top
  -- Common open-cylinder containment for any subcube `p` of `D_b`.
  have hcube_ball_sub : ∀ p : ℤ × (Fin n → ℤ) × ℤ, p.1 ≤ k₀ →
      pCube t_b p.1 p.2.1 p.2.2 ⊆ D_b →
      closedBall (eCenter p.1 p.2.1) (R_pm * (2 : ℝ) ^ p.1) ⊆ Ω := by
    intro p hpk hpD x hx
    have hcen_mem : eCenter p.1 p.2.1 ∈ ball c_bot (ρ_bot + δ_margin / 2) := by
      obtain ⟨s, hs⟩ := pTime_nonempty t_b p.1 p.2.2
      have hmem : (eCenter p.1 p.2.1, s) ∈ D_b := hpD ⟨eCenter_mem_eCube p.1 p.2.1, hs⟩
      exact hm_b_sub hmem.1
    have h2p_le : (2 : ℝ) ^ p.1 ≤ ℓ₀ := zpow_le_zpow_right₀ one_le_two hpk
    have hd1 : dist x (eCenter p.1 p.2.1) ≤ R_pm * ℓ₀ :=
      (mem_closedBall.mp hx).trans (mul_le_mul_of_nonneg_left h2p_le hR_pm_pos.le)
    have hd2 : dist (eCenter p.1 p.2.1) c_bot < ρ_bot + δ_margin / 2 := mem_ball.mp hcen_mem
    exact hc_bot_sub (mem_closedBall.mpr ((dist_triangle x _ c_bot).trans (by linarith)))
  -- Common `point_to_measure_scaled` contrapositive on any subcube `p ⊆ D_b`.
  have hpm_cube : ∀ (p : ℤ × (Fin n → ℤ) × ℤ) (s' : ℝ),
      p.1 ≤ k₀ → pCube t_b p.1 p.2.1 p.2.2 ⊆ D_b → s_0 / M_pm ≤ s' →
      ENNReal.ofReal δ * volume (pCube t_b p.1 p.2.1 p.2.2) <
        volume ({z ∈ D_b | M_pm * s' < u z.1 z.2} ∩ pCube t_b p.1 p.2.1 p.2.2) →
      ∀ x ∈ closedBall (eCenter p.1 p.2.1) (r₁ * (2 : ℝ) ^ p.1),
        s' < u x (t_b + ((p.2.2 : ℝ) + 2) * (4 : ℝ) ^ p.1) := by
    intro p s' hpk hpD hs'_ge hdens x hx
    have hs'_pos : 0 < s' := lt_of_lt_of_le (by positivity) hs'_ge
    let r : ℝ := (2 : ℝ) ^ p.1
    let t_q : ℝ := t_b + (p.2.2 : ℝ) * (4 : ℝ) ^ p.1
    have hr : 0 < r := zpow_pos two_pos p.1
    have hr2 : r ^ 2 = (4 : ℝ) ^ p.1 := (four_zpow_eq_two_zpow_sq p.1).symm
    have h4_le : (4 : ℝ) ^ p.1 ≤ h₀ := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hpk
    have hf_pm : f₀ * r ^ 2 ≤ ε_pm * s' := by
      have h1 : f₀ ≤ ε_pm * (s_0 / M_pm) / h₀ := hf₀_le.trans (min_le_left _ _)
      calc f₀ * r ^ 2 ≤ (ε_pm * (s_0 / M_pm) / h₀) * h₀ :=
            mul_le_mul h1 (hr2 ▸ h4_le) (by positivity) (by positivity)
        _ = ε_pm * (s_0 / M_pm) := div_mul_cancel₀ _ hh₀_pos.ne'
        _ ≤ ε_pm * s' := mul_le_mul_of_nonneg_left hs'_ge hε_pm.le
    have hball_sub := hcube_ball_sub p hpk hpD
    have ht_q_ge : -1 ≤ t_q := by
      obtain ⟨z, hz⟩ := pCube_nonempty t_b p.1 p.2.1 p.2.2
      have hzq : t_q ≤ z.2 := hz.2.1
      have h4p : (0 : ℝ) < (4 : ℝ) ^ p.1 := zpow_pos (by norm_num) p.1
      have hj_nn : 0 ≤ p.2.2 := by
        have := pTime_index_eq.mp hz.2
        exact this ▸ Int.floor_nonneg.mpr (div_nonneg (sub_nonneg.mpr (hpD hz).2.1) h4p.le)
      have hjp : (0 : ℝ) ≤ (p.2.2 : ℝ) * (4 : ℝ) ^ p.1 :=
        mul_nonneg (by exact_mod_cast hj_nn) h4p.le
      dsimp only [t_q]; linarith
    have ht_q_top : t_q + 3 * r ^ 2 < 0 := by
      obtain ⟨z, hz⟩ := pCube_nonempty t_b p.1 p.2.1 p.2.2
      have hz_lt : z.2 < t_end := (hpD hz).2.2
      have h1 : t_q ≤ z.2 := hz.2.1
      rw [hr2]; linarith
    have hIcc_sub : Icc t_q (t_q + 3 * r ^ 2) ⊆ Icc (-1 : ℝ) 0 :=
      fun t ht ↦ ⟨ht_q_ge.trans ht.1, ht.2.trans ht_q_top.le⟩
    have hIoo_sub : Ioo t_q (t_q + 3 * r ^ 2) ⊆ Ioo (-1 : ℝ) 0 :=
      fun t ht ↦ ⟨lt_of_le_of_lt ht_q_ge ht.1, lt_trans ht.2 ht_q_top⟩
    by_contra hnot
    have hu_le : u x (t_q + 2 * r ^ 2) ≤ s' := by
      have : t_q + 2 * r ^ 2 = t_b + ((p.2.2 : ℝ) + 2) * (4 : ℝ) ^ p.1 := by
        dsimp only [t_q]; rw [hr2]; ring
      rw [this]; exact not_lt.mp hnot
    have hpm_res := hpm hr hs'_pos hf₀ hf_pm
      (fun y hy t ht ↦ ha y (hball_sub (ball_subset_closedBall hy)) t (hIoo_sub ht))
      (hu_cont.mono (prod_mono hball_sub hIcc_sub))
      (hu_cd.mono (prod_mono (ball_subset_closedBall.trans hball_sub) hIoo_sub))
      (fun y hy t ht ↦ hu_nn y (hball_sub hy) t (hIcc_sub ht))
      (fun y hy t ht ↦ hu_super y (hball_sub (ball_subset_closedBall hy)) t (hIoo_sub ht))
      ⟨x, hx, hu_le⟩
    -- `Q_ball ⊆ pCube` has volume `c_vol * volume pCube`, contradicting `hdens`!
    let Q_p := pCube t_b p.1 p.2.1 p.2.2
    let Q_ball := ball (eCenter p.1 p.2.1) (r / 2) ×ˢ Ioo t_q (t_q + r ^ 2)
    have hQb_sub : Q_ball ⊆ Q_p := prod_mono (ball_subset_eCube p.1 p.2.1) fun s hs ↦ by
      refine ⟨hs.1.le, ?_⟩
      dsimp only [t_q] at hs; rw [hr2] at hs; push_cast; linarith [hs.2]
    have hQb_vol : volume Q_ball = ENNReal.ofReal c_vol * volume Q_p := by
      dsimp only [Q_ball, Q_p]
      rw [volume_pCube, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
        add_sub_cancel_left, Measure.addHaar_ball_of_pos volume _ (by positivity : 0 < r / 2),
        finrank_euclideanSpace_fin]
      have hc_eq : ENNReal.ofReal c_vol =
          ENNReal.ofReal ((1 / 2 : ℝ) ^ n) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
        dsimp only [c_vol]
        rw [ENNReal.ofReal_toReal measure_ball_lt_top.ne,
          Measure.addHaar_ball_of_pos volume _ (by norm_num : (0 : ℝ) < 1 / 2),
          finrank_euclideanSpace_fin]
      have hdiv_pow : ENNReal.ofReal ((r / 2) ^ n) = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) *
          ENNReal.ofReal (((2 : ℝ) ^ p.1) ^ n) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
        congr 2; dsimp only [r]; ring
      rw [hc_eq, hr2, ENNReal.ofReal_mul (by positivity), hdiv_pow]
      ring
    let E_good := {z ∈ D_b | M_pm * s' < u z.1 z.2} ∩ Q_p
    let E_bad := {z ∈ Q_ball | u z.1 z.2 < M_pm * s'}
    have hdisj_gb : Disjoint E_good E_bad := by
      rw [Set.disjoint_left]; intro z h1 h2; exact not_lt.mpr h1.1.2.le h2.2
    have hsub_u : E_good ∪ E_bad ⊆ Q_p := union_subset inter_subset_right
      (fun z hz ↦ hQb_sub hz.1)
    have hbad_meas : MeasurableSet E_bad := by
      have hopen_lt : IsOpen {z ∈ Ω ×ˢ Ioo (-1 : ℝ) 0 | u z.1 z.2 < M_pm * s'} := by
        have hcont_o : ContinuousOn (uncurry u) (Ω ×ˢ Ioo (-1 : ℝ) 0) :=
          hu_cont.mono (prod_mono Subset.rfl Ioo_subset_Icc_self)
        exact hcont_o.isOpen_inter_preimage (hΩ_open.prod isOpen_Ioo) isOpen_Iio
      have heq : E_bad = Q_ball ∩ {z ∈ Ω ×ˢ Ioo (-1 : ℝ) 0 | u z.1 z.2 < M_pm * s'} := by
        ext z; constructor
        · rintro ⟨hzb, hlt⟩
          refine ⟨hzb, ⟨?_, ?_⟩, hlt⟩
          · have hrad : r / 2 ≤ R_pm * r := by
              have hhalf : (1 / 2 : ℝ) ≤ R_pm := by linarith [le_max_right r₁ 1, hR_pm_gt]
              calc r / 2 = (1 / 2 : ℝ) * r := by ring
                _ ≤ R_pm * r := mul_le_mul_of_nonneg_right hhalf hr.le
            exact hball_sub (closedBall_subset_closedBall hrad (ball_subset_closedBall hzb.1))
          · have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
            exact ⟨lt_of_le_of_lt ht_q_ge hzb.2.1, lt_trans hzb.2.2 (by linarith [ht_q_top])⟩
        · rintro ⟨hzb, _, hlt⟩; exact ⟨hzb, hlt⟩
      rw [heq]; exact (isOpen_ball.prod isOpen_Ioo).measurableSet.inter hopen_lt.measurableSet
    have hadd_le : volume E_good + volume E_bad ≤ volume Q_p := by
      rw [← measure_union hdisj_gb hbad_meas]; exact measure_mono hsub_u
    have hbad_ge : ENNReal.ofReal (c_vol * μ_pm) * volume Q_p ≤ volume E_bad := by
      rw [mul_comm c_vol μ_pm, ENNReal.ofReal_mul hμ_pos.le, mul_assoc, ← hQb_vol]
      exact hpm_res
    have hsum_gt : volume Q_p < volume E_good + volume E_bad := by
      have h1 : volume Q_p = ENNReal.ofReal δ * volume Q_p +
          ENNReal.ofReal (c_vol * μ_pm) * volume Q_p := by
        rw [← add_mul, ← ENNReal.ofReal_add hδ_pos.le (by positivity)]
        dsimp only [δ]; simp
      rw [h1]
      have hfin : ENNReal.ofReal (c_vol * μ_pm) * volume Q_p ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by rw [volume_pCube]; exact ENNReal.ofReal_ne_top)
      have hlt' := ENNReal.add_lt_add_right hfin hdens
      exact lt_of_lt_of_le hlt' (add_le_add le_rfl hbad_ge)
    exact not_le.mpr hsum_gt hadd_le
  -- Openness of superlevel sets `{z ∈ Ω ×ˢ Ioo (-1) 0 | c < u z.1 z.2}` (actually on `Icc`).
  have hopen_super : ∀ c : ℝ, ∃ U : Set (EuclideanSpace ℝ (Fin n) × ℝ),
      IsOpen U ∧ U ∩ D_b = {z ∈ D_b | c < u z.1 z.2} := by
    intro c
    have hpre : IsOpen ((Ω ×ˢ Icc (-1 : ℝ) 0).domRestrict (uncurry u) ⁻¹' Ioi c) :=
      isOpen_Ioi.preimage hu_cont.domRestrict
    rw [isOpen_induced_iff] at hpre
    obtain ⟨U, hU_open, hU_eq⟩ := hpre
    refine ⟨U, hU_open, ?_⟩
    ext z
    constructor
    · rintro ⟨hzU, hzD⟩
      have hz_dom : z ∈ Ω ×ˢ Icc (-1 : ℝ) 0 :=
        ⟨hc_bot_sub (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall
          (hm_b_sub hzD.1))), ⟨ht_b_ge.trans hzD.2.1, hzD.2.2.le.trans (by linarith)⟩⟩
      have hmem : (⟨z, hz_dom⟩ : Ω ×ˢ Icc (-1 : ℝ) 0) ∈
          (Ω ×ˢ Icc (-1 : ℝ) 0).domRestrict (uncurry u) ⁻¹' Ioi c := by
        rw [← hU_eq]; exact hzU
      exact ⟨hzD, hmem⟩
    · rintro ⟨hzD, hlt⟩
      have hz_dom : z ∈ Ω ×ˢ Icc (-1 : ℝ) 0 :=
        ⟨hc_bot_sub (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall
          (hm_b_sub hzD.1))), ⟨ht_b_ge.trans hzD.2.1, hzD.2.2.le.trans (by linarith)⟩⟩
      have hmem : (⟨z, hz_dom⟩ : Ω ×ˢ Icc (-1 : ℝ) 0) ∈ Subtype.val ⁻¹' U := by
        rw [hU_eq]; exact hlt
      exact ⟨hmem, hzD⟩
  -- Define `A_k = {z ∈ D_b | M_ink ^ k * s_0 < u z.1 z.2}` for `k = 0, ..., K_iter`.
  let A_lev : ℕ → Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    fun k ↦ {z ∈ D_b | M_ink ^ k * s_0 < u z.1 z.2}
  -- Base step: on every top-level cube `pCube t_b k₀ m_b j₀` (`j₀ < N_t`), `A_lev 0` has
  -- density `≤ δ` (otherwise `hpm_cube` + `propagate_to_top_point` yields `c_wh ≤ u x_top t_top`).
  have htop_0 : ∀ j₀ : ℕ, j₀ < N_t →
      volume (A_lev 0 ∩ pCube t_b k₀ m_b j₀) ≤ ENNReal.ofReal δ * volume (pCube t_b k₀ m_b j₀) := by
    intro j₀ hj₀
    by_contra hgt
    have hgt' : ENNReal.ofReal δ * volume (pCube t_b k₀ m_b j₀) <
        volume ({z ∈ D_b | M_pm * (s_0 / M_pm) < u z.1 z.2} ∩ pCube t_b k₀ m_b j₀) := by
      have hM_ne : M_pm ≠ 0 := (zero_lt_one.trans hM_pm_gt).ne'
      have heq : M_pm * (s_0 / M_pm) = M_ink ^ 0 * s_0 := by
        rw [pow_zero, one_mul, mul_div_cancel₀ _ hM_ne]
      rw [heq]; exact lt_of_not_ge hgt
    have hp_sub : pCube t_b k₀ m_b j₀ ⊆ D_b := prod_mono Subset.rfl fun s hs ↦ by
      have h0 : (0 : ℝ) ≤ (j₀ : ℝ) * h₀ := by positivity
      have h1 : ((j₀ + 1 : ℤ) : ℝ) ≤ (N_t : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj₀
      have h2 : ((j₀ + 1 : ℤ) : ℝ) * h₀ ≤ (N_t : ℝ) * h₀ :=
        mul_le_mul_of_nonneg_right h1 hh₀_pos.le
      have hs1 : t_b + (j₀ : ℝ) * h₀ ≤ s := by simpa [h₀] using hs.1
      have hs2 : s < t_b + ((j₀ + 1 : ℤ) : ℝ) * h₀ := by simpa [h₀] using hs.2
      exact ⟨by linarith only [h0, hs1], by dsimp only [t_end]; linarith only [h2, hs2]⟩
    have hinit_r1 := hpm_cube (k₀, m_b, (j₀ : ℤ)) (s_0 / M_pm) le_rfl hp_sub le_rfl hgt'
    have hinit_ℓ : ∀ x ∈ closedBall (eCenter k₀ m_b) ℓ₀,
        s_0 / M_pm ≤ u x (t_b + ((j₀ : ℝ) + 2) * h₀) := fun x hx ↦
      (hinit_r1 x (closedBall_subset_closedBall
        (by
          have h1 : (1 : ℝ) ≤ r₁ := by
            have : (1 : ℝ) ≤ √(n : ℝ) := by
              rw [Real.one_le_sqrt]; exact_mod_cast hn
            dsimp only [r₁]; linarith
          exact mul_le_mul_of_nonneg_right h1 hℓ₀_pos.le |> fun h ↦ by linarith) hx)).le
    have hc₀_sub : closedBall (eCenter k₀ m_b) (2 * ℓ₀) ⊆ Ω := by
      have h2_le : 2 ≤ R_pm := by
        have h1 : (4 : ℝ) ≤ r₁ := by
          have : (1 : ℝ) ≤ √(n : ℝ) := by rw [Real.one_le_sqrt]; exact_mod_cast hn
          dsimp only [r₁]; linarith
        linarith [le_max_left r₁ 1]
      exact (closedBall_subset_closedBall (mul_le_mul_of_nonneg_right h2_le hℓ₀_pos.le)).trans
        (hcube_ball_sub (k₀, m_b, j₀) le_rfl hp_sub)
    have hx_sub : closedBall x_top (2 * ℓ₀) ⊆ Ω :=
      (closedBall_subset_closedBall h2ℓ₀_le).trans (hK_top x_top hx_top).1
    have hdist_top : ‖x_top - eCenter k₀ m_b‖ ≤ D_max := by
      have h1 := (hK_top x_top hx_top).2
      have h2 : ‖eCenter k₀ m_b - c_bot‖ < ρ_bot + δ_margin / 2 := by
        simpa [mem_ball, dist_eq_norm] using hm_b_sub (eCenter_mem_eCube k₀ m_b)
      have htri : ‖x_top - eCenter k₀ m_b‖ ≤ ‖x_top - c_bot‖ + ‖c_bot - eCenter k₀ m_b‖ := by
        simpa [dist_eq_norm] using dist_triangle x_top c_bot (eCenter k₀ m_b)
      rw [norm_sub_rev c_bot] at htri
      dsimp only [D_max]; linarith
    have ht1_le : t_b + ((j₀ : ℝ) + 2) * h₀ ≤ -7 / 16 := by
      have hj_le : (j₀ : ℝ) ≤ (N_t : ℝ) := by exact_mod_cast hj₀.le
      have hmul : (j₀ : ℝ) * h₀ ≤ (N_t : ℝ) * h₀ := mul_le_mul_of_nonneg_right hj_le hh₀_pos.le
      have : t_b + (j₀ : ℝ) * h₀ ≤ t_end := by dsimp only [t_end]; linarith
      linarith
    have hf_walk : f₀ * T_walk ≤ (1 / 2) * c_step ^ ⌈2 * D_max / ℓ₀⌉₊ * (s_0 / M_pm) := by
      have h1 : f₀ ≤ (1 / 2) * c_step ^ ⌈2 * D_max / ℓ₀⌉₊ * (s_0 / M_pm) / (T_walk + 1) :=
        hf₀_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hT_le : T_walk ≤ T_walk + 1 := by linarith
      calc f₀ * T_walk ≤ ((1 / 2) * c_step ^ ⌈2 * D_max / ℓ₀⌉₊ * (s_0 / M_pm) / (T_walk + 1)) *
            (T_walk + 1) := mul_le_mul h1 hT_le (by positivity) (by positivity)
        _ = (1 / 2) * c_step ^ ⌈2 * D_max / ℓ₀⌉₊ * (s_0 / M_pm) :=
            div_mul_cancel₀ _ (by positivity)
    have hf_fwd : f₀ ≤ c_wh :=
      hf₀_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have ht1_ge_m1 : -1 ≤ t_b + ((j₀ : ℝ) + 2) * h₀ := by
      have hpos : 0 ≤ ((j₀ : ℝ) + 2) * h₀ := by positivity
      linarith
    have hge := propagate_to_top_point hℓ₀_pos hD_max hθ_pos hc_step_pos
      hc_p_pos hC_γ hwalk hfwd hΩ_open hΩ_conv (by positivity) hf₀ hdist_top hc₀_sub hx_sub
      ht1_ge_m1 ht1_le ht_top.1 ht_top.2 hT_walk_le hf_walk hf_fwd ha hu_cont hu_cd hu_nn
      hu_super hinit_ℓ
    exact not_le.mpr hu_top_lt hge
  -- Inductive step `volume (A_lev (k + 1)) ≤ θ * volume (A_lev k) + c_cap * volume D_b`.
  have hstep_ink : ∀ k : ℕ,
      volume (A_lev (k + 1)) ≤
        ENNReal.ofReal θ * volume (A_lev k) +
          ENNReal.ofReal ((5 + (m_st : ℝ)) / (4 * (N_t : ℝ))) * volume D_b := by
    intro k
    obtain ⟨U_k1, hU_k1_open, hU_k1_eq⟩ := hopen_super (M_ink ^ (k + 1) * s_0)
    obtain ⟨U_k, hU_k_open, hU_k_eq⟩ := hopen_super (M_ink ^ k * s_0)
    have hAk_meas : MeasurableSet (A_lev k) := by
      rw [show A_lev k = U_k ∩ D_b from hU_k_eq.symm]
      exact hU_k_open.measurableSet.inter ((measurableSet_eCube k₀ m_b).prod measurableSet_Ico)
    have htop_k1 : ∀ j₀ : ℕ, j₀ < N_t →
        volume ((U_k1 ∩ D_b) ∩ pCube t_b k₀ m_b j₀) ≤
          ENNReal.ofReal δ * volume (pCube t_b k₀ m_b j₀) := by
      intro j₀ hj₀
      rw [hU_k1_eq]
      have hsub : A_lev (k + 1) ⊆ A_lev 0 := fun z ⟨hzD, hlt⟩ ↦ by
        refine ⟨hzD, lt_of_le_of_lt ?_ hlt⟩
        rw [pow_zero, one_mul]
        exact le_mul_of_one_le_left hs_0_pos.le (one_le_pow₀ hM_ink_gt1.le)
      exact (measure_mono (inter_subset_inter_left _ hsub)).trans (htop_0 j₀ hj₀)
    have hgrow_k : ∀ p : ℤ × (Fin n → ℤ) × ℤ, p.1 < k₀ →
        pCube t_b p.1 p.2.1 p.2.2 ⊆ D_b →
        ENNReal.ofReal δ * volume (pCube t_b p.1 p.2.1 p.2.2) <
          volume ((U_k1 ∩ D_b) ∩ pCube t_b p.1 p.2.1 p.2.2) →
        (eCube (p.1 + 1) (fun i ↦ p.2.1 i / 2) ×ˢ
          Ico (t_b + ((p.2.2 : ℝ) + 2) * (4 : ℝ) ^ p.1)
            (t_b + ((p.2.2 : ℝ) + (2 + (m_st : ℝ))) * (4 : ℝ) ^ p.1)) ∩ D_b ⊆ A_lev k := by
      intro p hpk hpD hdens
      rw [hU_k1_eq] at hdens
      let s_k : ℝ := M_ink ^ k * s_0
      let s' : ℝ := s_k / c_fwd
      have hs_k_ge : s_0 ≤ s_k := le_mul_of_one_le_left hs_0_pos.le (one_le_pow₀ hM_ink_gt1.le)
      have hs'_ge : s_0 / M_pm ≤ s' := by
        have h1 : s_0 / M_pm ≤ s_0 := div_le_self hs_0_pos.le hM_pm_gt.le
        have h2 : s_0 ≤ s_k / c_fwd := by
          rw [le_div_iff₀ hc_fwd_pos]
          exact (mul_le_of_le_one_right hs_0_pos.le hc_fwd_lt1.le).trans hs_k_ge
        exact h1.trans h2
      have hM_eq : M_pm * s' = M_ink ^ (k + 1) * s_0 := by
        dsimp only [s', s_k, M_ink]; rw [pow_succ']; field_simp [hc_fwd_pos.ne']
      rw [← hM_eq] at hdens
      have hinit_r1 := hpm_cube p s' hpk.le hpD hs'_ge hdens
      -- Propagate forward with radius `R = r₁ * 2^p.1 = 4 √n * 2^p.1` on `[t_1, t_2]`.
      let r : ℝ := (2 : ℝ) ^ p.1
      let R : ℝ := r₁ * r
      let t₁ : ℝ := t_b + ((p.2.2 : ℝ) + 2) * (4 : ℝ) ^ p.1
      let t₂ : ℝ := t_b + ((p.2.2 : ℝ) + (2 + (m_st : ℝ))) * (4 : ℝ) ^ p.1
      have hr : 0 < r := zpow_pos two_pos p.1
      have hR : 0 < R := mul_pos hr₁ hr
      have h4p : (0 : ℝ) < (4 : ℝ) ^ p.1 := zpow_pos (by norm_num) p.1
      have ht₁₂ : t₁ < t₂ := by
        have hpos : 0 < (m_st : ℝ) * (4 : ℝ) ^ p.1 := mul_pos hm_st_pos h4p
        have heq : t₂ - t₁ = (m_st : ℝ) * (4 : ℝ) ^ p.1 := by dsimp only [t₁, t₂]; ring
        linarith
      rintro ⟨x, t⟩ ⟨⟨hx_par, ht_cb⟩, hzD⟩
      -- `t ∈ Ico t₁ t₂ ∩ Ico t_b t_end` implies `Icc t₁ t ⊆ Icc (-1) 0`.
      have hx_half : x ∈ closedBall (eCenter p.1 p.2.1) (R / 2) := by
        have hx_c : eCenter p.1 p.2.1 ∈ eCube (p.1 + 1) (fun i ↦ p.2.1 i / 2) :=
          eCube_subset_parent p.1 p.2.1 (eCenter_mem_eCube p.1 p.2.1)
        have hdist := dist_lt_of_mem_eCube hn hx_par hx_c
        rw [mem_closedBall]
        have hR2 : R / 2 = (2 : ℝ) ^ (p.1 + 1) * √(n : ℝ) := by
          dsimp only [R, r₁, r]; rw [zpow_add_one₀ two_ne_zero]; ring
        exact hR2 ▸ hdist.le
      refine ⟨hzD, ?_⟩
      by_cases ht_eq : t = t₁
      · rw [ht_eq]
        have hx_R : x ∈ closedBall (eCenter p.1 p.2.1) R :=
          closedBall_subset_closedBall (by linarith) hx_half
        have hs_lt : s_k < s' := by
          dsimp only [s']; rw [lt_div_iff₀ hc_fwd_pos]
          exact mul_lt_of_lt_one_right (by positivity) hc_fwd_lt1
        exact hs_lt.trans (hinit_r1 x hx_R)
      · have ht1_lt_t : t₁ < t := lt_of_le_of_ne ht_cb.1 (Ne.symm ht_eq)
        have hball_R : closedBall (eCenter p.1 p.2.1) R ⊆ Ω :=
          (closedBall_subset_closedBall (mul_le_mul_of_nonneg_right
            ((le_max_left r₁ 1).trans hR_pm_gt.le) hr.le)).trans
            (hcube_ball_sub p hpk.le hpD)
        have ht1_ge : -1 ≤ t₁ := by
          obtain ⟨z, hz⟩ := pCube_nonempty t_b p.1 p.2.1 p.2.2
          have hj_nn : 0 ≤ p.2.2 := by
            have := pTime_index_eq.mp hz.2
            exact this ▸ Int.floor_nonneg.mpr (div_nonneg (sub_nonneg.mpr (hpD hz).2.1) h4p.le)
          have hjp : (0 : ℝ) ≤ ((p.2.2 : ℝ) + 2) * (4 : ℝ) ^ p.1 :=
            mul_nonneg (add_nonneg (by exact_mod_cast hj_nn) zero_le_two) h4p.le
          dsimp only [t₁]; linarith only [ht_b_ge, hjp]
        have ht_le0 : t ≤ 0 := hzD.2.2.le.trans (by linarith)
        have hIcc_f : Icc t₁ t ⊆ Icc (-1 : ℝ) 0 :=
          fun s hs ↦ ⟨ht1_ge.trans hs.1, hs.2.trans ht_le0⟩
        have hIoo_f : Ioo t₁ t ⊆ Ioo (-1 : ℝ) 0 :=
          fun s hs ↦ ⟨lt_of_le_of_lt ht1_ge hs.1, lt_of_lt_of_le hs.2 ht_le0⟩
        have hcd_x : ∀ y ∈ Ω, ∀ s ∈ Ioo (-1 : ℝ) 0, ContDiffAt ℝ 2 (fun z ↦ u z s) y :=
          fun y hy s hs ↦ by
            have hu_at := hu_cd.contDiffAt
              ((hΩ_open.prod isOpen_Ioo).mem_nhds (x := (y, s)) ⟨hy, hs⟩)
            have heq : (fun z ↦ u z s) = uncurry u ∘ fun z ↦ (z, s) := rfl
            rw [heq]; exact hu_at.comp y (contDiffAt_id.prodMk contDiffAt_const)
        have hdiff_t : ∀ y ∈ Ω, ∀ s ∈ Ioo (-1 : ℝ) 0, DifferentiableAt ℝ (u y) s :=
          fun y hy s hs ↦ by
            have hu_at := hu_cd.contDiffAt
              ((hΩ_open.prod isOpen_Ioo).mem_nhds (x := (y, s)) ⟨hy, hs⟩)
            have heq : u y = uncurry u ∘ fun τ ↦ (y, τ) := rfl
            rw [heq]
            exact (hu_at.comp s (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
              (by decide)
        have hfwd_res := hfwd hR ht1_lt_t (by positivity) hf₀
          (fun y hy s hs ↦ ha y (hball_R (ball_subset_closedBall hy)) s (hIoo_f hs))
          (hu_cont.mono (prod_mono hball_R hIcc_f))
          (fun y hy s hs ↦ hcd_x y (hball_R (ball_subset_closedBall hy)) s (hIoo_f hs))
          (fun y hy s hs ↦ hdiff_t y (hball_R (ball_subset_closedBall hy)) s (hIoo_f hs))
          (fun y hy s hs ↦ hu_nn y (hball_R hy) s (hIcc_f hs))
          (fun y hy s hs ↦ hu_super y (hball_R (ball_subset_closedBall hy)) s (hIoo_f hs))
          (fun y hy ↦ (hinit_r1 y hy).le) x hx_half t ⟨ht1_lt_t.le, le_rfl⟩
        have hdt_le : t - t₁ ≤ (m_st : ℝ) * (4 : ℝ) ^ p.1 := by
          have : t₂ - t₁ = (m_st : ℝ) * (4 : ℝ) ^ p.1 := by dsimp only [t₁, t₂]; ring
          linarith [ht_cb.2]
        have hR2_eq : R ^ 2 = 16 * (n : ℝ) * (4 : ℝ) ^ p.1 := by
          dsimp only [R, r₁, r]
          rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le, ← four_zpow_eq_two_zpow_sq p.1]
          ring
        have hexp_ge : Real.exp (-C_γ * (m_st : ℝ) / (16 * (n : ℝ))) ≤
            Real.exp (-(C_γ / R ^ 2) * (t - t₁)) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : (C_γ / R ^ 2) * (t - t₁) ≤ (C_γ / R ^ 2) * ((m_st : ℝ) * (4 : ℝ) ^ p.1) :=
            mul_le_mul_of_nonneg_left hdt_le (by positivity)
          have h2 : (C_γ / R ^ 2) * ((m_st : ℝ) * (4 : ℝ) ^ p.1) =
              C_γ * (m_st : ℝ) / (16 * (n : ℝ)) := by
            rw [hR2_eq]; field_simp [hn_pos.ne', h4p.ne']
          rw [neg_mul, neg_div, neg_mul]
          linarith only [h1, h2]
        have h4_le : (4 : ℝ) ^ p.1 ≤ h₀ := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hpk.le
        have hf_term : f₀ * (t - t₁) ≤ s_k := by
          have h1 : f₀ ≤ c_fwd * s_0 / ((m_st : ℝ) * h₀) :=
            hf₀_le.trans ((min_le_right _ _).trans (min_le_left _ _))
          calc f₀ * (t - t₁) ≤ (c_fwd * s_0 / ((m_st : ℝ) * h₀)) * ((m_st : ℝ) * h₀) :=
                mul_le_mul h1 (hdt_le.trans (mul_le_mul_of_nonneg_left h4_le hm_st_pos.le))
                  (by linarith only [ht1_lt_t]) (by positivity)
            _ = c_fwd * s_0 := div_mul_cancel₀ _ (by positivity)
            _ ≤ 1 * s_0 := mul_le_mul_of_nonneg_right hc_fwd_lt1.le hs_0_pos.le
            _ = s_0 := one_mul _
            _ ≤ s_k := hs_k_ge
        have hmain : 4 * s_k ≤ c_p * Real.exp (-(C_γ / R ^ 2) * (t - t₁)) * s' := by
          have h1 : 4 * c_fwd * s' = 4 * s_k := by
            dsimp only [s']; field_simp [hc_fwd_pos.ne']
          have h2 : 4 * c_fwd = c_p * Real.exp (-C_γ * (m_st : ℝ) / (16 * (n : ℝ))) := by
            dsimp only [c_fwd]; ring
          rw [← h1, h2]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_ge hc_p_pos.le)
            (by positivity)
        have hs_k_pos : 0 < s_k := by positivity
        linarith only [hfwd_res, hf_term, hmain, hs_k_pos]
    have hink := parabolic_ink_spots_step hn hNt_pos hm_st_ge2 hδ_pos hδ_lt1 hU_k1_open hAk_meas
      htop_k1 hgrow_k
    have hU_eq' : A_lev (k + 1) = U_k1 ∩ D_b := hU_k1_eq.symm
    rw [hU_eq']
    exact hink
  -- Iterate `hstep_ink` `K_iter` times: `volume (A_lev K_iter) < α₂ * volume D_b`.
  let c_cap : ℝ := (5 + (m_st : ℝ)) / (4 * (N_t : ℝ))
  have hc_cap_nn : 0 ≤ c_cap := by positivity
  have hiter : ∀ k : ℕ,
      volume (A_lev k) ≤
        ENNReal.ofReal (θ ^ k + c_cap / (1 - θ)) * volume D_b := by
    intro k
    induction k with
    | zero =>
      have h1 : (1 : ℝ) ≤ θ ^ 0 + c_cap / (1 - θ) := by
        rw [pow_zero]; linarith only [div_nonneg hc_cap_nn (sub_pos.mpr hθ_lt1).le]
      calc volume (A_lev 0) ≤ volume D_b := measure_mono (fun _ hz ↦ hz.1)
        _ = 1 * volume D_b := (one_mul _).symm
        _ ≤ ENNReal.ofReal (θ ^ 0 + c_cap / (1 - θ)) * volume D_b :=
            mul_le_mul_of_nonneg_right
              (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1) zero_le
    | succ k ih =>
      calc volume (A_lev (k + 1))
          ≤ ENNReal.ofReal θ * volume (A_lev k) + ENNReal.ofReal c_cap * volume D_b :=
            hstep_ink k
        _ ≤ ENNReal.ofReal θ * (ENNReal.ofReal (θ ^ k + c_cap / (1 - θ)) * volume D_b) +
              ENNReal.ofReal c_cap * volume D_b :=
            add_le_add (mul_le_mul_of_nonneg_left ih zero_le) le_rfl
        _ = ENNReal.ofReal (θ * (θ ^ k + c_cap / (1 - θ)) + c_cap) * volume D_b := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hθ_pos'.le, ← add_mul,
              ← ENNReal.ofReal_add (by positivity) hc_cap_nn]
        _ = ENNReal.ofReal (θ ^ (k + 1) + c_cap / (1 - θ)) * volume D_b := by
            congr 2
            have h1mθ : 1 - θ ≠ 0 := (sub_pos.mpr hθ_lt1).ne'
            rw [pow_succ']; field_simp [h1mθ]; ring
  have hsub_1 : {z ∈ ball c_bot ρ_bot ×ˢ Ioo (-1 : ℝ) (-1 / 2) | 1 ≤ u z.1 z.2} ∩ D_b ⊆
      A_lev K_iter := by
    rintro z ⟨⟨_, hu1⟩, hzD⟩
    refine ⟨hzD, ?_⟩
    have heq : M_ink ^ K_iter * s_0 = 1 / 2 := by
      dsimp only [s_0]
      have hne : M_ink ^ K_iter ≠ 0 := by positivity
      field_simp [hne]
    linarith only [hu1, heq]
  have hD_pos : 0 < volume D_b := by
    dsimp only [D_b]
    rw [Measure.volume_eq_prod, Measure.prod_prod, volume_eCube, Real.volume_Ico]
    have htdiff : 0 < t_end - t_b := by
      rw [show t_end - t_b = (N_t : ℝ) * h₀ by dsimp only [t_end]; ring]
      exact mul_pos (Nat.cast_pos.mpr hNt_pos) hh₀_pos
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (ENNReal.ofReal_pos.mpr htdiff).ne'
  have hD_fin : volume D_b ≠ ⊤ := by
    dsimp only [D_b]
    rw [Measure.volume_eq_prod, Measure.prod_prod, volume_eCube, Real.volume_Ico]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hsum_lt : θ ^ K_iter + c_cap / (1 - θ) < α₂ := by
    dsimp only [c_cap]; linarith only [hK_iter, hCap_lt, hα₂]
  have hvol_lt : volume (A_lev K_iter) < ENNReal.ofReal α₂ * volume D_b := by
    refine (hiter K_iter).trans_lt ?_
    rw [mul_comm _ (volume D_b), mul_comm (ENNReal.ofReal α₂)]
    exact ENNReal.mul_lt_mul_right hD_pos.ne' hD_fin
      ((ENNReal.ofReal_lt_ofReal_iff hα₂).mpr hsum_lt)
  exact not_le.mpr hvol_lt (hD_b_dens.trans (measure_mono hsub_1))

/-- **Unit cylinder parabolic weak Harnack inequality**: from `ball 0 (1 / 2) ×ˢ Ioo (-1) (-1 / 2)`
to `closedBall 0 (1 / 2) ×ˢ Icc (-1 / 4) 0` on `ball 0 1 ×ˢ Icc (-1) 0`. -/
theorem parabolic_weak_harnack_unit (hn : 0 < n) {lam Lam α₀ : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hα₀ : 0 < α₀) :
    ∃ c_wh ε_wh : ℝ, 0 < c_wh ∧ 0 < ε_wh ∧
      ∀ {f₀ : ℝ}
        {a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
        {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
        0 ≤ f₀ → f₀ ≤ ε_wh →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t ∈ Ioo (-1 : ℝ) 0,
          IsUniformlyParabolicMatrix lam Lam (a x t)) →
        ContinuousOn (uncurry u) (ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc (-1 : ℝ) 0) →
        ContDiffOn ℝ 2 (uncurry u) (ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Ioo (-1 : ℝ) 0) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t ∈ Icc (-1 : ℝ) 0, 0 ≤ u x t) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t ∈ Ioo (-1 : ℝ) 0,
          -f₀ ≤ deriv (u x) t - ∑ i, ∑ j, a x t i j * hessianMatrix (fun y ↦ u y t) x i j) →
        ENNReal.ofReal α₀ * volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ
            Ioo (-1 : ℝ) (-1 / 2)) ≤
          volume ({z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ Ioo (-1 : ℝ) (-1 / 2) |
            1 ≤ u z.1 z.2}) →
        ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), ∀ t ∈ Icc (-1 / 4 : ℝ) 0,
          c_wh ≤ u x t := by
  obtain ⟨c_wh, ε_wh, hc, hε, hmain⟩ := parabolic_weak_harnack_convex (n := n) hn hlam hLam hα₀
    (ρ_bot := 1 / 2) (δ_margin := 1 / 4) (D_diam := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨c_wh, ε_wh, hc, hε, fun hf₀ hf₀_le ha hu_cont hu_cd hu_nn hu_super hmeas ↦ ?_⟩
  exact hmain isOpen_ball (convex_ball 0 1) hf₀ hf₀_le
    (closedBall_subset_ball (by norm_num))
    (fun x hx ↦ ⟨fun y hy ↦ mem_ball.mpr ((dist_triangle y x 0).trans_lt
      (by have := mem_closedBall.mp hx; have := mem_closedBall.mp hy; linarith)),
      by simpa [mem_closedBall, dist_eq_norm] using hx⟩)
    ha hu_cont hu_cd hu_nn hu_super hmeas

/-- **Flat half-ball parabolic weak Harnack inequality**: on
`Ω⁺ = ball 0 1 ∩ {y | 0 < y ⟨n - 1, _⟩}`, propagates measure positivity on
`ball ((1 / 2) • e_last) (1 / 8) ×ˢ Ioo (-1) (-1 / 2)` to pointwise positivity on
`(closedBall 0 (3 / 4) ∩ {y | 1 / 8 ≤ y ⟨n - 1, _⟩}) ×ˢ Icc (-1 / 4) 0`. -/
theorem parabolic_weak_harnack_halfBall (hn : 0 < n) {lam Lam α₀ : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hα₀ : 0 < α₀) :
    let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    let c_half : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • EuclideanSpace.single i_last 1
    let Ω_half : Set (EuclideanSpace ℝ (Fin n)) := ball 0 1 ∩ {y | 0 < y i_last}
    ∃ c_wh ε_wh : ℝ, 0 < c_wh ∧ 0 < ε_wh ∧
      ∀ {f₀ : ℝ}
        {a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
        {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
        0 ≤ f₀ → f₀ ≤ ε_wh →
        (∀ x ∈ Ω_half, ∀ t ∈ Ioo (-1 : ℝ) 0, IsUniformlyParabolicMatrix lam Lam (a x t)) →
        ContinuousOn (uncurry u) (Ω_half ×ˢ Icc (-1 : ℝ) 0) →
        ContDiffOn ℝ 2 (uncurry u) (Ω_half ×ˢ Ioo (-1 : ℝ) 0) →
        (∀ x ∈ Ω_half, ∀ t ∈ Icc (-1 : ℝ) 0, 0 ≤ u x t) →
        (∀ x ∈ Ω_half, ∀ t ∈ Ioo (-1 : ℝ) 0,
          -f₀ ≤ deriv (u x) t - ∑ i, ∑ j, a x t i j * hessianMatrix (fun y ↦ u y t) x i j) →
        ENNReal.ofReal α₀ * volume (ball c_half (1 / 8) ×ˢ Ioo (-1 : ℝ) (-1 / 2)) ≤
          volume ({z ∈ ball c_half (1 / 8) ×ˢ Ioo (-1 : ℝ) (-1 / 2) | 1 ≤ u z.1 z.2}) →
        ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩ {y | 1 / 8 ≤ y i_last},
          ∀ t ∈ Icc (-1 / 4 : ℝ) 0, c_wh ≤ u x t := by
  intro i_last c_half Ω_half
  obtain ⟨c_wh, ε_wh, hc, hε, hmain⟩ := parabolic_weak_harnack_convex (n := n) hn hlam hLam hα₀
    (ρ_bot := 1 / 8) (δ_margin := 1 / 16) (D_diam := 5 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  have hΩ_open : IsOpen Ω_half :=
    isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj i_last).continuous)
  have hΩ_conv : Convex ℝ Ω_half := by
    refine (convex_ball 0 1).inter fun x hx y hy a b ha hb hab ↦ ?_
    have hx' : 0 < x i_last := hx
    have hy' : 0 < y i_last := hy
    change 0 < a * x i_last + b * y i_last
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; rw [hab, zero_mul, zero_add, one_mul]; exact hy'
    · nlinarith [hx', hy', hb]
  have hc_norm : ‖c_half‖ = 1 / 2 := by
    dsimp only [c_half]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), EuclideanSpace.norm_eq]
    simp [Finset.sum_ite_eq']
  have hc_last : c_half i_last = 1 / 2 := by simp [c_half]
  refine ⟨c_wh, ε_wh, hc, hε, fun hf₀ hf₀_le ha hu_cont hu_cd hu_nn hu_super hmeas ↦ ?_⟩
  refine hmain hΩ_open hΩ_conv hf₀ hf₀_le ?_ ?_ ha hu_cont hu_cd hu_nn hu_super hmeas
  · intro x hx
    have hdx : ‖x - c_half‖ ≤ 3 / 16 := by
      have : ‖x - c_half‖ ≤ 1 / 8 + 1 / 16 := by simpa [mem_closedBall, dist_eq_norm] using hx
      linarith
    refine ⟨mem_ball_zero_iff.mpr ?_, ?_⟩
    · have h1 := norm_add_le (x - c_half) c_half; rw [sub_add_cancel] at h1; linarith
    · change 0 < x i_last
      have h1 : |x i_last - c_half i_last| ≤ ‖x - c_half‖ := PiLp.norm_apply_le (x - c_half) i_last
      linarith [(abs_le.mp h1).1]
  · intro x ⟨hx_b, hx_l⟩
    have hx_n : ‖x‖ ≤ 3 / 4 := by simpa [mem_closedBall_zero_iff] using hx_b
    refine ⟨fun y hy ↦ ?_, ?_⟩
    · have hdy : ‖y - x‖ ≤ 1 / 16 := by simpa [mem_closedBall, dist_eq_norm] using hy
      refine ⟨mem_ball_zero_iff.mpr ?_, ?_⟩
      · have h1 := norm_add_le (y - x) x; rw [sub_add_cancel] at h1; linarith
      · change 0 < y i_last
        have h1 : |y i_last - x i_last| ≤ ‖y - x‖ := PiLp.norm_apply_le (y - x) i_last
        have hxl : (1 / 8 : ℝ) ≤ x i_last := hx_l
        linarith [(abs_le.mp h1).1]
    · have h1 := norm_sub_le x c_half; linarith

end WeakHarnack

end TauCeti.PDE

end
