module

public import PaperLib.Optimization.QuadricSeparation.PseudoinverseMin
public import PaperLib.Optimization.QuadricSeparation.SublevelPreconnected

import Mathlib.Topology.Order.IntermediateValue

/-!
# Separation Characterization of Real Quadric Sublevel Sets

This module establishes the affine pullback of real inhomogeneous quadratic forms and the
canonical hyperplane separation characterization of strict quadric sublevel sets
`{x | f x < 0}` on `Fin n → ℝ` (Nguyen and Sheu 2019, Theorem 1):

1. **Affine pullback (`Matrix.inhomogQuad_comp_affineEquiv`)**:
   composing a symmetric inhomogeneous quadratic form with an invertible real affine map produces
   another symmetric inhomogeneous quadratic form.
2. **Hyperplane separation of strict sublevel sets (`Matrix.separatesSet_lt_zero_iff_canonical`,
   Nguyen–Sheu 2019, Theorem 1)**:
   `{g = 0}` separates `{f < 0}` if and only if in a common affine coordinate system `f` has the
   single-negative-axis hyperbolic form `-y₀² + ∑_{1 ≤ i < m} yᵢ² + θ` (`1 ≤ m ≤ n`, `0 ≤ θ`),
   `g` is affine `∑_{i < m} βᵢ yᵢ + β₀` with `β₀ ≠ 0`, and `f ≥ 0` on `{g = 0}`.

## Main declarations

- `Matrix.inhomogQuad_comp_affineEquiv`: affine pullback of a symmetric inhomogeneous quadric.
- `Matrix.separatesSet_lt_zero_iff_canonical`: canonical characterization of `{g = 0}` separating
  `{f < 0}`.
-/

public section

open Set PaperLib.Optimization.QuadricSeparation
open scoped BigOperators Matrix

namespace Matrix

/-! ### Affine Pullback of Symmetric Inhomogeneous Quadrics -/

section AffinePullback

/-- Composing a symmetric inhomogeneous quadratic form with an invertible real affine map yields
another symmetric inhomogeneous quadratic form. -/
theorem inhomogQuad_comp_affineEquiv {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (b₀ : ℝ) (e : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) :
    ∃ (B' : Matrix (Fin n) (Fin n) ℝ) (b' : Fin n → ℝ) (b₀' : ℝ),
      (B.IsSymm → B'.IsSymm) ∧
      inhomogQuad B b b₀ ∘ e = inhomogQuad B' b' b₀' := by
  let M : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' e.linear.toLinearMap
  let v : Fin n → ℝ := e 0
  let B' : Matrix (Fin n) (Fin n) ℝ := Mᵀ * B * M
  let b' : Fin n → ℝ := Mᵀ *ᵥ ((1 / 2 : ℝ) • ((B + Bᵀ) *ᵥ v) + b)
  let b₀' : ℝ := v ⬝ᵥ B *ᵥ v + 2 * (b ⬝ᵥ v) + b₀
  refine ⟨B', b', b₀', fun hB ↦ ?_, funext fun y ↦ ?_⟩
  · simp only [B', Matrix.IsSymm, transpose_mul, transpose_transpose, hB.eq, Matrix.mul_assoc]
  · have hey : e y = M *ᵥ y + v := by
      have hmap : e (y +ᵥ (0 : Fin n → ℝ)) = e.linear y +ᵥ e 0 := AffineEquiv.map_vadd e 0 y
      rw [vadd_eq_add, add_zero, vadd_eq_add] at hmap
      rw [hmap]
      congr 1
      exact (LinearMap.toMatrix'_mulVec e.linear.toLinearMap y).symm
    have hquad_y : (M *ᵥ y) ⬝ᵥ B *ᵥ (M *ᵥ y) = y ⬝ᵥ B' *ᵥ y := by
      calc (M *ᵥ y) ⬝ᵥ B *ᵥ (M *ᵥ y)
        _ = (B *ᵥ (M *ᵥ y)) ⬝ᵥ (M *ᵥ y) := dotProduct_comm _ _
        _ = (Mᵀ *ᵥ (B *ᵥ (M *ᵥ y))) ⬝ᵥ y := by rw [dotProduct_mulVec, ← mulVec_transpose]
        _ = y ⬝ᵥ (Mᵀ *ᵥ (B *ᵥ (M *ᵥ y))) := dotProduct_comm _ _
        _ = y ⬝ᵥ B' *ᵥ y := by simp only [B', mulVec_mulVec, Matrix.mul_assoc]
    have hcross_yv : (M *ᵥ y) ⬝ᵥ B *ᵥ v = (Mᵀ *ᵥ (B *ᵥ v)) ⬝ᵥ y := by
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose]
    have hcross_vy : v ⬝ᵥ B *ᵥ (M *ᵥ y) = (Mᵀ *ᵥ (Bᵀ *ᵥ v)) ⬝ᵥ y := by
      calc v ⬝ᵥ B *ᵥ (M *ᵥ y)
        _ = (B *ᵥ (M *ᵥ y)) ⬝ᵥ v := dotProduct_comm _ _
        _ = (M *ᵥ y) ⬝ᵥ Bᵀ *ᵥ v := by
            rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
        _ = (Mᵀ *ᵥ (Bᵀ *ᵥ v)) ⬝ᵥ y := by
            rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose]
    have hlin_y : b ⬝ᵥ (M *ᵥ y) = (Mᵀ *ᵥ b) ⬝ᵥ y := by
      rw [dotProduct_mulVec, ← mulVec_transpose]
    have hb'_dot : b' ⬝ᵥ y =
        (1 / 2 : ℝ) * ((Mᵀ *ᵥ (B *ᵥ v)) ⬝ᵥ y + (Mᵀ *ᵥ (Bᵀ *ᵥ v)) ⬝ᵥ y) + (Mᵀ *ᵥ b) ⬝ᵥ y := by
      simp only [b', add_mulVec, mulVec_add, mulVec_smul, add_dotProduct,
        smul_dotProduct, smul_eq_mul]
    simp only [Function.comp_apply, hey, inhomogQuad_apply, mulVec_add, add_dotProduct,
      dotProduct_add, hquad_y, hcross_yv, hcross_vy, hlin_y, hb'_dot, b₀']
    ring

/-- The diagonal matrix representing the quadratic part of `signedDiagQuad k m c`. -/
private def signedDiagMatrix (n k m : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦
    if i.val < k then (-1 : ℝ) else if i.val < m then 1 else 0

private lemma isSymm_signedDiagMatrix (n k m : ℕ) : (signedDiagMatrix n k m).IsSymm :=
  isSymm_diagonal _

private lemma signedDiagQuad_eq_inhomogQuad {n k m : ℕ} (hkm : k ≤ m) (c : ℝ) :
    signedDiagQuad (n := n) k m c = inhomogQuad (signedDiagMatrix n k m) 0 c := by
  ext y
  rw [signedDiagQuad_apply, inhomogQuad_apply, zero_dotProduct, mul_zero, add_zero]
  congr 1
  simp only [signedDiagMatrix, mulVec_diagonal, dotProduct]
  have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), (y i) ^ 2) =
      ∑ i : Fin n, if i.val < k then (y i) ^ 2 else 0 := by
    rw [Finset.sum_filter]
  have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val ∧ i.val < m), (y i) ^ 2) =
      ∑ i : Fin n, if i.val < k then 0 else if i.val < m then (y i) ^ 2 else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hik : i.val < k
    · have him : i.val < m := lt_of_lt_of_le hik hkm
      simp [hik, him]
    · have hik' : k ≤ i.val := Nat.not_lt.mp hik
      simp [hik, hik']
  rw [h1, h2, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

end AffinePullback

/-! ### Convexity and Connectedness of Single-Negative-Axis Branches -/

section HyperbolicBranches

private lemma upper_hyperbolic_branch_convex {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (θ : ℝ) (hθ : 0 ≤ θ) :
    Convex ℝ {y : Fin n → ℝ | signedDiagQuad 1 m θ y < 0 ∧
      0 < y ⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_trans hm1 hmn)⟩} := by
  let i₀ : Fin n := ⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_trans hm1 hmn)⟩
  intro u hu v hv a b ha hb hab
  refine ⟨?_, ?_⟩
  · change signedDiagQuad 1 m θ (a • u + b • v) < 0
    rw [signedDiagQuad_apply]
    have hu_lt : signedDiagQuad 1 m θ u < 0 := hu.1
    have hv_lt : signedDiagQuad 1 m θ v < 0 := hv.1
    rw [signedDiagQuad_apply] at hu_lt hv_lt
    have hsum1 : ∀ z : Fin n → ℝ,
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < 1), (z i) ^ 2) = (z i₀) ^ 2 := by
      intro z
      rw [Finset.sum_eq_single i₀]
      · intro j hj hne
        exfalso
        have hj1 : j.val < 1 := (Finset.mem_filter.mp hj).2
        apply hne
        ext; simp [i₀]; omega
      · intro hnot
        exact absurd
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, show i₀.val < 1 from Nat.zero_lt_one⟩)
          hnot
    rw [hsum1] at hu_lt hv_lt ⊢
    let S_u : ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m), (u i) ^ 2
    let S_v : ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m), (v i) ^ 2
    let S_uv : ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m), u i * v i
    have hSu_nn : 0 ≤ S_u := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hSv_nn : 0 ≤ S_v := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hcs : S_uv ^ 2 ≤ S_u * S_v :=
      Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m)) u v
    have hprod_pos : θ < u i₀ * v i₀ := by
      have h1 : θ < u i₀ ^ 2 := by linarith
      have h2 : θ < v i₀ ^ 2 := by linarith
      nlinarith [hu.2, hv.2]
    have hcross : S_uv < u i₀ * v i₀ - θ := by
      have h_rhs_pos : 0 < u i₀ * v i₀ - θ := sub_pos.mpr hprod_pos
      have h_sq_lt : S_uv ^ 2 < (u i₀ * v i₀ - θ) ^ 2 := by
        have h1 : S_u < u i₀ ^ 2 - θ := by linarith
        have h2 : S_v < v i₀ ^ 2 - θ := by linarith
        have h3 : S_u * S_v ≤ (u i₀ ^ 2 - θ) * (v i₀ ^ 2 - θ) :=
          mul_le_mul h1.le h2.le hSv_nn (by linarith)
        have h4 : (u i₀ ^ 2 - θ) * (v i₀ ^ 2 - θ) ≤ (u i₀ * v i₀ - θ) ^ 2 := by
          have : 0 ≤ θ * (u i₀ - v i₀) ^ 2 := mul_nonneg hθ (sq_nonneg _)
          linarith [show (u i₀ * v i₀ - θ) ^ 2 - (u i₀ ^ 2 - θ) * (v i₀ ^ 2 - θ) =
            θ * (u i₀ - v i₀) ^ 2 by ring]
        rcases eq_or_lt_of_le hSu_nn with hSu0 | hSu_pos
        · have hcs0 : S_uv ^ 2 ≤ 0 := by simpa [← hSu0] using hcs
          have hS0 : S_uv = 0 := sq_eq_zero_iff.mp (le_antisymm hcs0 (sq_nonneg _))
          rw [hS0]; norm_num; positivity
        · have hmul_lt : S_u * S_v < (u i₀ ^ 2 - θ) * (v i₀ ^ 2 - θ) :=
            mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h1.le h2 hSv_nn (lt_of_lt_of_le hSu_pos h1.le)
          linarith
      nlinarith
    have hexpand_pos :
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m),
          ((a • u + b • v) i) ^ 2) = a ^ 2 * S_u + 2 * a * b * S_uv + b ^ 2 * S_v := by
      dsimp [S_u, S_v, S_uv]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (a * u i + b * v i) ^ 2 = a ^ 2 * u i ^ 2 + 2 * a * b * (u i * v i) + b ^ 2 * v i ^ 2
      ring
    rw [hexpand_pos]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hquad_id :
        ((a * u i₀ + b * v i₀) ^ 2 - (a ^ 2 * S_u + 2 * a * b * S_uv + b ^ 2 * S_v) - θ) =
          a ^ 2 * (u i₀ ^ 2 - S_u - θ) + 2 * a * b * (u i₀ * v i₀ - S_uv - θ) +
            b ^ 2 * (v i₀ ^ 2 - S_v - θ) := by
      have hab2 : (a + b) ^ 2 = 1 := by rw [hab]; ring
      linear_combination θ * hab2
    have hterm1 : 0 ≤ a ^ 2 * (u i₀ ^ 2 - S_u - θ) := mul_nonneg (sq_nonneg a) (by linarith)
    have hterm2 : 0 ≤ 2 * a * b * (u i₀ * v i₀ - S_uv - θ) :=
      mul_nonneg (by positivity) (by linarith)
    have hterm3 : 0 ≤ b ^ 2 * (v i₀ ^ 2 - S_v - θ) := mul_nonneg (sq_nonneg b) (by linarith)
    by_cases ha0 : a = 0
    · subst ha0; simp only [zero_add] at hab; subst hab
      simp only [zero_pow two_ne_zero, zero_mul, mul_zero, one_pow, one_mul, zero_add] at hquad_id
      linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hterm1_pos : 0 < a ^ 2 * (u i₀ ^ 2 - S_u - θ) :=
        mul_pos (sq_pos_of_pos ha_pos) (by linarith)
      linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases ha0 : a = 0
    · subst ha0; simp only [zero_add] at hab; subst hab; simpa using hv.2
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith [hu.2, hv.2]

open scoped Pointwise in
private lemma lower_hyperbolic_branch_convex {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (θ : ℝ) (hθ : 0 ≤ θ) :
    Convex ℝ {y : Fin n → ℝ | signedDiagQuad 1 m θ y < 0 ∧
      y ⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_trans hm1 hmn)⟩ < 0} := by
  let i₀ : Fin n := ⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_trans hm1 hmn)⟩
  have hneg_map :
      {y : Fin n → ℝ | signedDiagQuad 1 m θ y < 0 ∧ y i₀ < 0} =
        -{y : Fin n → ℝ | signedDiagQuad 1 m θ y < 0 ∧ 0 < y i₀} := by
    ext y
    simp only [mem_ofPred_eq, mem_neg]
    constructor
    · rintro ⟨hy_lt, hy0⟩
      refine ⟨?_, ?_⟩
      · simpa [signedDiagQuad_apply] using hy_lt
      · simpa using hy0
    · rintro ⟨hy_lt, hy0⟩
      exact ⟨by simpa [signedDiagQuad_apply] using hy_lt, by simpa using hy0⟩
  rw [hneg_map]
  exact (upper_hyperbolic_branch_convex hm1 hmn θ hθ).neg

private lemma canonical_hyperbolic_affine_separator {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {θ : ℝ} (hθ : 0 ≤ θ) {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm)
    {b : Fin n → ℝ} {b₀ : ℝ}
    (hsep : SeparatesSet (inhomogQuad B b b₀) {y : Fin n → ℝ | signedDiagQuad 1 m θ y < 0}) :
    B = 0 ∧ b ⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_trans hm1 hmn)⟩ ≠ 0 ∧
      ∀ i : Fin n, m ≤ i.val → b i = 0 := by
  let i₀ : Fin n := ⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_trans hm1 hmn)⟩
  let f : (Fin n → ℝ) → ℝ := signedDiagQuad 1 m θ
  let g : (Fin n → ℝ) → ℝ := inhomogQuad B b b₀
  let Cpos := {y : Fin n → ℝ | f y < 0 ∧ 0 < y i₀}
  let Cneg := {y : Fin n → ℝ | f y < 0 ∧ y i₀ < 0}
  have hsum1 : ∀ z : Fin n → ℝ,
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < 1), (z i) ^ 2) = (z i₀) ^ 2 := by
    intro z
    rw [Finset.sum_eq_single i₀]
    · intro j hj hne; exfalso
      have hj1 : j.val < 1 := (Finset.mem_filter.mp hj).2
      apply hne; ext; simp [i₀]; omega
    · intro hnot
      exact absurd
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, show i₀.val < 1 from Nat.zero_lt_one⟩)
        hnot
  have hunion : {y : Fin n → ℝ | f y < 0} = Cpos ∪ Cneg := by
    ext y
    simp only [mem_ofPred_eq, mem_union, Cpos, Cneg]
    constructor
    · intro hy
      have hy0_ne : y i₀ ≠ 0 := by
        intro h0
        have hy_lt : f y < 0 := hy
        dsimp [f] at hy_lt
        rw [signedDiagQuad_apply, hsum1, h0] at hy_lt
        have hpos_nn : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m),
            (y i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith
      rcases lt_or_gt_of_ne hy0_ne with hneg | hpos
      · exact Or.inr ⟨hy, hneg⟩
      · exact Or.inl ⟨hy, hpos⟩
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
  have hdisj : {y : Fin n → ℝ | f y < 0} ∩ {y : Fin n → ℝ | g y = 0} = ∅ :=
    hsep.inter_zero_eq_empty
  have hg_cont : Continuous g := continuous_inhomogQuad'
  have hno_cross_pos : ∀ u ∈ Cpos, ∀ v ∈ Cpos, 0 ≤ g u * g v := by
    intro u hu v hv
    by_contra hlt
    push Not at hlt
    let φ : ℝ → ℝ := fun t ↦ g ((1 - t) • u + t • v)
    have hφ_cont : Continuous φ :=
      hg_cont.comp (((continuous_const.sub continuous_id').smul continuous_const).add
        (continuous_id'.smul continuous_const))
    have hφ01 : φ 0 * φ 1 < 0 := by simpa [φ] using hlt
    obtain ⟨t, ht_mem, ht0⟩ : ∃ t ∈ Icc (0 : ℝ) 1, φ t = 0 := by
      rcases mul_neg_iff.mp hφ01 with ⟨h0_pos, h1_neg⟩ | ⟨h0_neg, h1_pos⟩
      · have hmem : (0 : ℝ) ∈ Icc (φ 1) (φ 0) := ⟨h1_neg.le, h0_pos.le⟩
        exact intermediate_value_Icc' zero_le_one hφ_cont.continuousOn hmem
      · have hmem : (0 : ℝ) ∈ Icc (φ 0) (φ 1) := ⟨h0_neg.le, h1_pos.le⟩
        exact intermediate_value_Icc zero_le_one hφ_cont.continuousOn hmem
    have hseg_mem : (1 - t) • u + t • v ∈ Cpos :=
      (upper_hyperbolic_branch_convex hm1 hmn θ hθ) hu hv (sub_nonneg.mpr ht_mem.2) ht_mem.1
        (sub_add_cancel 1 t)
    have hnot : (1 - t) • u + t • v ∈ {y | f y < 0} ∩ {y | g y = 0} :=
      ⟨hseg_mem.1, ht0⟩
    rw [hdisj] at hnot
    exact hnot
  have hno_cross_neg : ∀ u ∈ Cneg, ∀ v ∈ Cneg, 0 ≤ g u * g v := by
    intro u hu v hv
    by_contra hlt
    push Not at hlt
    let φ : ℝ → ℝ := fun t ↦ g ((1 - t) • u + t • v)
    have hφ_cont : Continuous φ :=
      hg_cont.comp (((continuous_const.sub continuous_id').smul continuous_const).add
        (continuous_id'.smul continuous_const))
    have hφ01 : φ 0 * φ 1 < 0 := by simpa [φ] using hlt
    obtain ⟨t, ht_mem, ht0⟩ : ∃ t ∈ Icc (0 : ℝ) 1, φ t = 0 := by
      rcases mul_neg_iff.mp hφ01 with ⟨h0_pos, h1_neg⟩ | ⟨h0_neg, h1_pos⟩
      · exact intermediate_value_Icc' zero_le_one hφ_cont.continuousOn ⟨h1_neg.le, h0_pos.le⟩
      · exact intermediate_value_Icc zero_le_one hφ_cont.continuousOn ⟨h0_neg.le, h1_pos.le⟩
    have hseg_mem : (1 - t) • u + t • v ∈ Cneg :=
      (lower_hyperbolic_branch_convex hm1 hmn θ hθ) hu hv (sub_nonneg.mpr ht_mem.2) ht_mem.1
        (sub_add_cancel 1 t)
    have hnot : (1 - t) • u + t • v ∈ {y | f y < 0} ∩ {y | g y = 0} :=
      ⟨hseg_mem.1, ht0⟩
    rw [hdisj] at hnot
    exact hnot
  have hcone_quad : ∀ d : Fin n → ℝ,
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m), (d i) ^ 2) < (d i₀) ^ 2 →
      0 < d i₀ → d ⬝ᵥ B *ᵥ d = 0 := by
    intro d hd_cone hd0
    let gap : ℝ := (d i₀) ^ 2 -
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m), (d i) ^ 2
    have hgap : 0 < gap := sub_pos.mpr hd_cone
    let T₀ : ℝ := Real.sqrt (θ / gap) + 1
    have hT₀_pos : 0 < T₀ := by positivity
    have hray_pos : ∀ t : ℝ, T₀ ≤ t → t • d ∈ Cpos := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hT₀_pos ht
      refine ⟨?_, by simp [ht_pos, hd0]⟩
      change signedDiagQuad 1 m θ (t • d) < 0
      rw [signedDiagQuad_apply, hsum1]
      have hpos_sum : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m),
          ((t • d) i) ^ 2) =
          t ^ 2 * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m), (d i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by simp; ring
      rw [hpos_sum]
      simp only [Pi.smul_apply, smul_eq_mul]
      have ht2_gt : θ / gap < t ^ 2 := by
        have h1 : Real.sqrt (θ / gap) < t := by linarith
        have h2 : Real.sqrt (θ / gap) ^ 2 < t ^ 2 :=
          sq_lt_sq.mpr (by rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos ht_pos]; exact h1)
        rwa [Real.sq_sqrt (div_nonneg hθ hgap.le)] at h2
      have hgt : θ < t ^ 2 * gap := (div_lt_iff₀ hgap).mp ht2_gt
      dsimp [gap] at hgt
      linarith [show (t * d i₀) ^ 2 - t ^ 2 *
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m), (d i) ^ 2) =
        t ^ 2 * ((d i₀) ^ 2 -
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m), (d i) ^ 2) by ring]
    have hray_neg : ∀ t : ℝ, T₀ ≤ t → (-t) • d ∈ Cneg := by
      intro t ht
      have hm : t • d ∈ Cpos := hray_pos t ht
      refine ⟨?_, ?_⟩
      · have h1 := hm.1
        change signedDiagQuad 1 m θ ((-t) • d) < 0
        change signedDiagQuad 1 m θ (t • d) < 0 at h1
        rw [signedDiagQuad_apply] at h1 ⊢
        have hsum_eq1 :
            (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < 1), ((-t) • d) i ^ 2) =
              ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < 1), (t • d) i ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; simp
        have hsum_eq2 :
            (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m),
              ((-t) • d) i ^ 2) =
              ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m),
                (t • d) i ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; simp
        rw [hsum_eq1, hsum_eq2]
        exact h1
      · have h2 := hm.2
        simp only [Pi.smul_apply, smul_eq_mul, neg_mul] at h2 ⊢
        linarith
    have hopp_sign : ∀ t : ℝ, T₀ ≤ t → g (t • d) * g ((-t) • d) < 0 := by
      intro t ht
      obtain ⟨_, w_m, hwm_mem, w_p, hwp_mem, hopp_w⟩ :=
        separatesSet_iff_exists_mul_neg.mp hsep
      have hwm_c : w_m ∈ Cpos ∪ Cneg := by rw [← hunion]; exact hwm_mem
      have hwp_c : w_p ∈ Cpos ∪ Cneg := by rw [← hunion]; exact hwp_mem
      have hT₀_opp : g (T₀ • d) * g ((-T₀) • d) < 0 := by
        have hne1 : g (T₀ • d) ≠ 0 := fun h0 ↦ by
          have hmem : T₀ • d ∈ {y | f y < 0} ∩ {y | g y = 0} := ⟨(hray_pos T₀ le_rfl).1, h0⟩
          rw [hdisj] at hmem; exact hmem
        have hne2 : g ((-T₀) • d) ≠ 0 := fun h0 ↦ by
          have hmem : (-T₀) • d ∈ {y | f y < 0} ∩ {y | g y = 0} := ⟨(hray_neg T₀ le_rfl).1, h0⟩
          rw [hdisj] at hmem; exact hmem
        rcases lt_or_gt_of_ne hne1 with h1_neg | h1_pos <;>
          rcases lt_or_gt_of_ne hne2 with h2_neg | h2_pos
        · exfalso
          have hwm_ne : g w_m ≠ 0 := fun h0 ↦ by
            have hmem : w_m ∈ {y | f y < 0} ∩ {y | g y = 0} := ⟨hwm_mem, h0⟩
            rw [hdisj] at hmem; exact hmem
          have hwp_ne : g w_p ≠ 0 := fun h0 ↦ by
            have hmem : w_p ∈ {y | f y < 0} ∩ {y | g y = 0} := ⟨hwp_mem, h0⟩
            rw [hdisj] at hmem; exact hmem
          have hwm_neg : g w_m < 0 := by
            by_contra hnot; push Not at hnot
            have hwm_pos : 0 < g w_m := lt_of_le_of_ne hnot hwm_ne.symm
            rcases hwm_c with hp | hn
            · have := hno_cross_pos (T₀ • d) (hray_pos T₀ le_rfl) w_m hp
              have := mul_neg_of_neg_of_pos h1_neg hwm_pos
              linarith
            · have := hno_cross_neg ((-T₀) • d) (hray_neg T₀ le_rfl) w_m hn
              have := mul_neg_of_neg_of_pos h2_neg hwm_pos
              linarith
          have hwp_neg : g w_p < 0 := by
            by_contra hnot; push Not at hnot
            have hwp_pos : 0 < g w_p := lt_of_le_of_ne hnot hwp_ne.symm
            rcases hwp_c with hp | hn
            · have := hno_cross_pos (T₀ • d) (hray_pos T₀ le_rfl) w_p hp
              have := mul_neg_of_neg_of_pos h1_neg hwp_pos
              linarith
            · have := hno_cross_neg ((-T₀) • d) (hray_neg T₀ le_rfl) w_p hn
              have := mul_neg_of_neg_of_pos h2_neg hwp_pos
              linarith
          have := mul_pos_of_neg_of_neg hwm_neg hwp_neg
          linarith
        · exact mul_neg_of_neg_of_pos h1_neg h2_pos
        · exact mul_neg_of_pos_of_neg h1_pos h2_neg
        · exfalso
          have hwm_ne : g w_m ≠ 0 := fun h0 ↦ by
            have hmem : w_m ∈ {y | f y < 0} ∩ {y | g y = 0} := ⟨hwm_mem, h0⟩
            rw [hdisj] at hmem; exact hmem
          have hwp_ne : g w_p ≠ 0 := fun h0 ↦ by
            have hmem : w_p ∈ {y | f y < 0} ∩ {y | g y = 0} := ⟨hwp_mem, h0⟩
            rw [hdisj] at hmem; exact hmem
          have hwm_pos : 0 < g w_m := by
            by_contra hnot; push Not at hnot
            have hwm_neg : g w_m < 0 := lt_of_le_of_ne hnot hwm_ne
            rcases hwm_c with hp | hn
            · have := hno_cross_pos (T₀ • d) (hray_pos T₀ le_rfl) w_m hp
              have := mul_neg_of_pos_of_neg h1_pos hwm_neg
              linarith
            · have := hno_cross_neg ((-T₀) • d) (hray_neg T₀ le_rfl) w_m hn
              have := mul_neg_of_pos_of_neg h2_pos hwm_neg
              linarith
          have hwp_pos : 0 < g w_p := by
            by_contra hnot; push Not at hnot
            have hwp_neg : g w_p < 0 := lt_of_le_of_ne hnot hwp_ne
            rcases hwp_c with hp | hn
            · have := hno_cross_pos (T₀ • d) (hray_pos T₀ le_rfl) w_p hp
              have := mul_neg_of_pos_of_neg h1_pos hwp_neg
              linarith
            · have := hno_cross_neg ((-T₀) • d) (hray_neg T₀ le_rfl) w_p hn
              have := mul_neg_of_pos_of_neg h2_pos hwp_neg
              linarith
          have := mul_pos hwm_pos hwp_pos
          linarith
      have hsame_pos := hno_cross_pos (t • d) (hray_pos t ht) (T₀ • d) (hray_pos T₀ le_rfl)
      have hsame_neg := hno_cross_neg ((-t) • d) (hray_neg t ht) ((-T₀) • d) (hray_neg T₀ le_rfl)
      have hne_tp : g (t • d) ≠ 0 := fun h0 ↦ by
        have hmem : t • d ∈ {y | f y < 0} ∩ {y | g y = 0} := ⟨(hray_pos t ht).1, h0⟩
        rw [hdisj] at hmem; exact hmem
      have hne_tn : g ((-t) • d) ≠ 0 := fun h0 ↦ by
        have hmem : (-t) • d ∈ {y | f y < 0} ∩ {y | g y = 0} := ⟨(hray_neg t ht).1, h0⟩
        rw [hdisj] at hmem; exact hmem
      have hne_T : B.inhomogQuad b b₀ (T₀ • d) ≠ 0 := fun h0 ↦ by
        have hmem : T₀ • d ∈ {y | f y < 0} ∩ {y | g y = 0} := ⟨(hray_pos T₀ le_rfl).1, h0⟩
        rw [hdisj] at hmem; exact hmem
      have hne_mT : B.inhomogQuad b b₀ ((-T₀) • d) ≠ 0 := fun h0 ↦ by
        have hmem : (-T₀) • d ∈ {y | f y < 0} ∩ {y | g y = 0} := ⟨(hray_neg T₀ le_rfl).1, h0⟩
        rw [hdisj] at hmem; exact hmem
      dsimp [g] at hsame_pos hsame_neg hT₀_opp hne_tn
      rcases lt_or_gt_of_ne hne_tp with hp_neg | hp_pos
      · dsimp [g] at hp_neg
        have hT_neg : B.inhomogQuad b b₀ (T₀ • d) < 0 := by
          rcases lt_or_gt_of_ne hne_T with h | h <;> [exact h; nlinarith]
        have hmT_pos : 0 < B.inhomogQuad b b₀ ((-T₀) • d) := by
          rcases lt_or_gt_of_ne hne_mT with h | h <;> [nlinarith; exact h]
        have hn_pos : 0 < B.inhomogQuad b b₀ ((-t) • d) := by
          rcases lt_or_gt_of_ne hne_tn with h | h <;> [nlinarith; exact h]
        exact mul_neg_of_neg_of_pos hp_neg hn_pos
      · dsimp [g] at hp_pos
        have hT_pos : 0 < B.inhomogQuad b b₀ (T₀ • d) := by
          rcases lt_or_gt_of_ne hne_T with h | h <;> [nlinarith; exact h]
        have hmT_neg : B.inhomogQuad b b₀ ((-T₀) • d) < 0 := by
          rcases lt_or_gt_of_ne hne_mT with h | h <;> [exact h; nlinarith]
        have hn_neg : B.inhomogQuad b b₀ ((-t) • d) < 0 := by
          rcases lt_or_gt_of_ne hne_tn with h | h <;> [exact h; nlinarith]
        exact mul_neg_of_pos_of_neg hp_pos hn_neg
    let q : ℝ := d ⬝ᵥ B *ᵥ d
    let l : ℝ := b ⬝ᵥ d
    have hray_eval : ∀ s : ℝ, g (s • d) = s ^ 2 * q + 2 * s * l + b₀ := by
      intro s
      dsimp [g, q, l]
      rw [inhomogQuad_apply, mulVec_smul, dotProduct_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    by_contra hq_ne
    rcases lt_or_gt_of_ne hq_ne with hq_neg | hq_pos
    · have hq_neg_pos : 0 < -q := neg_pos.mpr hq_neg
      let T₁ : ℝ := max T₀ ((2 * |l| + |b₀| + 1) / (-q) + 1)
      have hT₁_ge : T₀ ≤ T₁ := le_max_left _ _
      have h2_max : (2 * |l| + |b₀| + 1) / (-q) + 1 ≤ T₁ := le_max_right _ _
      have hT₁_pos : 1 ≤ T₁ := by
        have h1 : 0 ≤ (2 * |l| + |b₀| + 1) / (-q) := by positivity
        linarith
      have hT₁_gt : 2 * |l| + |b₀| + 1 < T₁ * (-q) := by
        have h3 : (2 * |l| + |b₀| + 1) / (-q) < T₁ := by linarith
        exact (div_lt_iff₀ hq_neg_pos).mp h3
      have hlt_abs_l : -T₁ * |l| ≤ T₁ * l ∧ T₁ * l ≤ T₁ * |l| :=
        ⟨by nlinarith [neg_abs_le l], by nlinarith [le_abs_self l]⟩
      have hlt_abs_b₀ : -|b₀| ≤ b₀ ∧ b₀ ≤ |b₀| := ⟨neg_abs_le b₀, le_abs_self b₀⟩
      have hp_neg : g (T₁ • d) < 0 := by
        rw [hray_eval]
        nlinarith [sq_nonneg T₁]
      have hn_neg : g ((-T₁) • d) < 0 := by
        rw [hray_eval]
        nlinarith [sq_nonneg T₁]
      have hopp := hopp_sign T₁ hT₁_ge
      nlinarith
    · let T₁ : ℝ := max T₀ ((2 * |l| + |b₀| + 1) / q + 1)
      have hT₁_ge : T₀ ≤ T₁ := le_max_left _ _
      have h2_max : (2 * |l| + |b₀| + 1) / q + 1 ≤ T₁ := le_max_right _ _
      have hT₁_pos : 1 ≤ T₁ := by
        have h1 : 0 ≤ (2 * |l| + |b₀| + 1) / q := by positivity
        linarith
      have hT₁_gt : 2 * |l| + |b₀| + 1 < T₁ * q := by
        have h3 : (2 * |l| + |b₀| + 1) / q < T₁ := by linarith
        exact (div_lt_iff₀ hq_pos).mp h3
      have hlt_abs_l : -T₁ * |l| ≤ T₁ * l ∧ T₁ * l ≤ T₁ * |l| :=
        ⟨by nlinarith [neg_abs_le l], by nlinarith [le_abs_self l]⟩
      have hlt_abs_b₀ : -|b₀| ≤ b₀ ∧ b₀ ≤ |b₀| := ⟨neg_abs_le b₀, le_abs_self b₀⟩
      have hp_pos : 0 < g (T₁ • d) := by
        rw [hray_eval]
        nlinarith [sq_nonneg T₁]
      have hn_pos : 0 < g ((-T₁) • d) := by
        rw [hray_eval]
        nlinarith [sq_nonneg T₁]
      have hopp := hopp_sign T₁ hT₁_ge
      nlinarith
  have hB_zero : B = 0 := by
    have hsym_bilin : ∀ u v : Fin n → ℝ, u ⬝ᵥ B *ᵥ v = v ⬝ᵥ B *ᵥ u := fun u v ↦ by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      have hrc : B r c = B c r := hB.apply c r
      rw [hrc]
      ring
    let d₀ : Fin n → ℝ := (n + 1 : ℝ) • Pi.single i₀ 1
    have hcone_test : ∀ v : Fin n → ℝ,
        ((n + 1 : ℝ) ≤ v i₀) → (∀ i : Fin n, i ≠ i₀ → |v i| ≤ 1 / 2) → v ⬝ᵥ B *ᵥ v = 0 := by
      intro v hv0 hvi
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      refine hcone_quad v ?_ (by linarith)
      have hterm_le : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m),
          (v i) ^ 2 ≤ (1 : ℝ) := by
        intro i hi
        have hne : i ≠ i₀ := by
          intro hEq; subst hEq; have := (Finset.mem_filter.mp hi).2.1; simp [i₀] at this
        have habs := hvi i hne
        have habs' : |(|v i|)| ≤ |(1 / 2 : ℝ)| := by
          rw [abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          exact habs
        have h1 : |v i| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := sq_le_sq.mpr habs'
        rw [sq_abs] at h1
        linarith
      have hcard_le : (Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m)).card ≤ n := by
        calc (Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m)).card
            ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
          _ = n := Fintype.card_fin n
      have hsum_le : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m),
          (v i) ^ 2) ≤ (n : ℝ) := by
        calc (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m), (v i) ^ 2)
            ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m), (1 : ℝ) :=
              Finset.sum_le_sum hterm_le
          _ = ((Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m)).card : ℝ) := by simp
          _ ≤ (n : ℝ) := Nat.cast_le.mpr hcard_le
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    have hd₀_0 : d₀ ⬝ᵥ B *ᵥ d₀ = 0 := by
      refine hcone_test d₀ (by simp [d₀]) fun i hi ↦ ?_
      simp [d₀, hi]
    have hdiag_zero : ∀ j : Fin n, j ≠ i₀ → B j j = 0 := by
      intro j hj
      let v : Fin n → ℝ := d₀ + Pi.single j (1 / 2)
      have hv0 : v ⬝ᵥ B *ᵥ v = 0 := by
        refine hcone_test v (by simp [v, d₀, hj.symm]) fun i hi ↦ ?_
        by_cases hij : i = j
        · subst hij; simp [v, d₀, hi]
        · simp [v, d₀, hi, hij]
      have hbilin : v ⬝ᵥ B *ᵥ v = d₀ ⬝ᵥ B *ᵥ d₀ +
          2 * (d₀ ⬝ᵥ B *ᵥ Pi.single j (1 / 2)) +
          Pi.single j (1 / 2) ⬝ᵥ B *ᵥ Pi.single j (1 / 2) := by
        dsimp [v]
        rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
          hsym_bilin d₀ (Pi.single j (1 / 2))]
        ring
      let w : Fin n → ℝ := d₀ + Pi.single j (-1 / 2)
      have hw0 : w ⬝ᵥ B *ᵥ w = 0 := by
        refine hcone_test w (by simp [w, d₀, hj.symm]) fun i hi ↦ ?_
        by_cases hij : i = j
        · subst hij; simp [w, d₀, hi]; norm_num
        · simp [w, d₀, hi, hij]
      have hbilin_w : w ⬝ᵥ B *ᵥ w = d₀ ⬝ᵥ B *ᵥ d₀ +
          2 * (d₀ ⬝ᵥ B *ᵥ Pi.single j (-1 / 2)) +
          Pi.single j (-1 / 2) ⬝ᵥ B *ᵥ Pi.single j (-1 / 2) := by
        dsimp [w]
        rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
          hsym_bilin d₀ (Pi.single j (-1 / 2))]
        ring
      have hneg_s : Pi.single j (-1 / 2 : ℝ) = (-1 : ℝ) • Pi.single j (1 / 2) := by
        ext i; simp [Pi.single_apply]; split_ifs <;> ring
      have hbilin_w' : w ⬝ᵥ B *ᵥ w = d₀ ⬝ᵥ B *ᵥ d₀ -
          2 * (d₀ ⬝ᵥ B *ᵥ Pi.single j (1 / 2)) +
          Pi.single j (1 / 2) ⬝ᵥ B *ᵥ Pi.single j (1 / 2) := by
        simp only [hbilin_w, hneg_s, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
      have hsingle_q : Pi.single j (1 / 2 : ℝ) ⬝ᵥ B *ᵥ Pi.single j (1 / 2) = (1 / 4) * B j j := by
        simp [dotProduct, mulVec, Pi.single_apply]; ring
      linarith
    have hBi₀i₀ : B i₀ i₀ = 0 := by
      have hd₀_eval : d₀ ⬝ᵥ B *ᵥ d₀ = (n + 1 : ℝ) ^ 2 * B i₀ i₀ := by
        simp [d₀, dotProduct, mulVec, Pi.single_apply]; ring
      rw [hd₀_eval] at hd₀_0
      have hpos : (0 : ℝ) < (n + 1 : ℝ) ^ 2 := by positivity
      exact (mul_eq_zero.mp hd₀_0).resolve_left hpos.ne'
    have hcross_i₀ : ∀ j : Fin n, j ≠ i₀ → B i₀ j = 0 := by
      intro j hj
      let v : Fin n → ℝ := d₀ + Pi.single j (1 / 2)
      have hv0 : v ⬝ᵥ B *ᵥ v = 0 := by
        refine hcone_test v (by simp [v, d₀, hj.symm]) fun i hi ↦ ?_
        by_cases hij : i = j
        · subst hij; simp [v, d₀, hi]
        · simp [v, d₀, hi, hij]
      have hbilin : v ⬝ᵥ B *ᵥ v = d₀ ⬝ᵥ B *ᵥ d₀ +
          2 * (d₀ ⬝ᵥ B *ᵥ Pi.single j (1 / 2)) +
          Pi.single j (1 / 2) ⬝ᵥ B *ᵥ Pi.single j (1 / 2) := by
        dsimp [v]
        rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
          hsym_bilin d₀ (Pi.single j (1 / 2))]
        ring
      have hsingle_q : Pi.single j (1 / 2 : ℝ) ⬝ᵥ B *ᵥ Pi.single j (1 / 2) = (1 / 4) * B j j := by
        simp [dotProduct, mulVec, Pi.single_apply]; ring
      have hsingle_c : d₀ ⬝ᵥ B *ᵥ Pi.single j (1 / 2) = ((n + 1 : ℝ) / 2) * B i₀ j := by
        simp [d₀, dotProduct, mulVec, Pi.single_apply]; ring
      rw [hdiag_zero j hj] at hsingle_q
      have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have hmul0 : (n + 1 : ℝ) * B i₀ j = 0 := by linarith
      exact (mul_eq_zero.mp hmul0).resolve_left hpos.ne'
    ext i j
    by_cases hi0 : i = i₀
    · subst hi0
      by_cases hj0 : j = i₀
      · subst hj0; exact hBi₀i₀
      · exact hcross_i₀ j hj0
    · by_cases hj0 : j = i₀
      · subst hj0
        have hsym : B i i₀ = B i₀ i := hB.apply i₀ i
        rw [hsym]; exact hcross_i₀ i hi0
      · by_cases hij : i = j
        · subst hij; exact hdiag_zero i hi0
        · let v : Fin n → ℝ := d₀ + Pi.single i (1 / 2) + Pi.single j (1 / 2)
          have hv0 : v ⬝ᵥ B *ᵥ v = 0 := by
            refine hcone_test v (by simp [v, d₀, Ne.symm hi0, Ne.symm hj0]) fun r hr ↦ ?_
            by_cases hri : r = i
            · subst hri; simp [v, d₀, hr, hij]
            · by_cases hrj : r = j
              · subst hrj; simp [v, d₀, hr, hri]
              · simp [v, d₀, hr, hri, hrj]
          have hvi : (d₀ + Pi.single i (1 / 2)) ⬝ᵥ B *ᵥ (d₀ + Pi.single i (1 / 2)) = 0 := by
            refine hcone_test _ (by simp [d₀, Ne.symm hi0]) fun r hr ↦ ?_
            by_cases hri : r = i
            · subst hri; simp [d₀, hr]
            · simp [d₀, hr, hri]
          have hvj : (d₀ + Pi.single j (1 / 2)) ⬝ᵥ B *ᵥ (d₀ + Pi.single j (1 / 2)) = 0 := by
            refine hcone_test _ (by simp [d₀, Ne.symm hj0]) fun r hr ↦ ?_
            by_cases hrj : r = j
            · subst hrj; simp [d₀, hr]
            · simp [d₀, hr, hrj]
          have hsingle_ij : Pi.single i (1 / 2 : ℝ) ⬝ᵥ B *ᵥ Pi.single j (1 / 2) =
              (1 / 4) * B i j := by
            simp [dotProduct, mulVec, Pi.single_apply]; ring
          have hexp1 : v ⬝ᵥ B *ᵥ v =
              (d₀ + Pi.single i (1 / 2)) ⬝ᵥ B *ᵥ (d₀ + Pi.single i (1 / 2)) +
              2 * (d₀ ⬝ᵥ B *ᵥ Pi.single j (1 / 2)) +
              2 * (Pi.single i (1 / 2) ⬝ᵥ B *ᵥ Pi.single j (1 / 2)) +
              Pi.single j (1 / 2) ⬝ᵥ B *ᵥ Pi.single j (1 / 2) := by
            dsimp [v]
            rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
              hsym_bilin (d₀ + Pi.single i (1 / 2)) (Pi.single j (1 / 2)), mulVec_add,
              dotProduct_add, dotProduct_add, hsym_bilin (Pi.single j (1 / 2)) d₀,
              hsym_bilin (Pi.single j (1 / 2)) (Pi.single i (1 / 2))]
            ring
          have hd₀j : d₀ ⬝ᵥ B *ᵥ Pi.single j (1 / 2) = 0 := by
            have := hcross_i₀ j hj0
            simp [d₀, dotProduct, mulVec, Pi.single_apply, this]
          have hjj : Pi.single j (1 / 2 : ℝ) ⬝ᵥ B *ᵥ Pi.single j (1 / 2) = 0 := by
            have := hdiag_zero j hj0
            simp [dotProduct, mulVec, Pi.single_apply, this]
          have hlin := hv0.symm.trans hexp1
          rw [hvi, hd₀j, hsingle_ij, hjj] at hlin
          change (0 : ℝ) = _ at hlin
          change B i j = (0 : ℝ)
          linarith
  have hg_aff : ∀ y : Fin n → ℝ, g y = 2 * (b ⬝ᵥ y) + b₀ := by
    intro y
    dsimp [g]
    rw [inhomogQuad_apply, hB_zero, zero_mulVec, dotProduct_zero, zero_add]
  have hb_tail : ∀ j : Fin n, m ≤ j.val → b j = 0 := by
    intro j hj
    have hj_ne0 : j ≠ i₀ := by intro hEq; subst hEq; simp [i₀] at hj; omega
    by_contra hbj
    let R : ℝ := Real.sqrt θ + 1
    have hR2 : θ < R ^ 2 := by
      have h1 : Real.sqrt θ < R := by linarith
      have h2 : Real.sqrt θ ^ 2 < R ^ 2 :=
        sq_lt_sq.mpr
          (by rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (by positivity)]; exact h1)
      rwa [Real.sq_sqrt hθ] at h2
    let y₀ : Fin n → ℝ := R • Pi.single i₀ 1
    have hy₀_mem : y₀ ∈ Cpos := by
      refine ⟨?_, by
        simp only [y₀, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        positivity⟩
      change signedDiagQuad 1 m θ y₀ < 0
      rw [signedDiagQuad_apply, hsum1]
      have hpos0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m),
          (y₀ i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hne : i ≠ i₀ := by
            intro hEq; subst hEq; have := (Finset.mem_filter.mp hi).2.1; simp [i₀] at this
          simp [y₀, hne]
      rw [hpos0]
      simp [y₀]
      linarith
    let s : ℝ := -(g y₀ + 1) / (2 * b j)
    let y₁ : Fin n → ℝ := y₀ + s • Pi.single j 1
    have hy₁_mem : y₁ ∈ Cpos := by
      refine ⟨?_, by
        simp only [y₁, y₀, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne hj_ne0.symm, smul_eq_mul, mul_one, mul_zero, add_zero]
        positivity⟩
      change signedDiagQuad 1 m θ y₁ < 0
      rw [signedDiagQuad_apply, hsum1]
      have hpos0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m),
          (y₁ i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hne0 : i ≠ i₀ := by
            intro hEq; subst hEq; have := (Finset.mem_filter.mp hi).2.1; simp [i₀] at this
          have hnej : i ≠ j := by
            intro hEq; subst hEq; have := (Finset.mem_filter.mp hi).2.2; omega
          simp [y₁, y₀, hne0, hnej]
      rw [hpos0]
      simp [y₁, y₀, hj_ne0.symm]
      linarith
    have hgy₁ : g y₁ = -1 := by
      rw [hg_aff]
      have hdot : b ⬝ᵥ y₁ = b ⬝ᵥ y₀ + s * b j := by
        dsimp [y₁]
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
        simp [dotProduct, Pi.single_apply]; ring
      have hy₀_aff := hg_aff y₀
      rw [hdot]
      have hs_eq : 2 * (s * b j) = -(g y₀ + 1) := by
        calc 2 * (s * b j) = s * (2 * b j) := by ring
          _ = -(g y₀ + 1) := div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hbj)
      linarith
    let s' : ℝ := -(g y₀ - 1) / (2 * b j)
    let y₂ : Fin n → ℝ := y₀ + s' • Pi.single j 1
    have hy₂_mem : y₂ ∈ Cpos := by
      refine ⟨?_, by
        simp only [y₂, y₀, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne hj_ne0.symm, smul_eq_mul, mul_one, mul_zero, add_zero]
        positivity⟩
      change signedDiagQuad 1 m θ y₂ < 0
      rw [signedDiagQuad_apply, hsum1]
      have hpos0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m),
          (y₂ i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hne0 : i ≠ i₀ := by
            intro hEq; subst hEq; have := (Finset.mem_filter.mp hi).2.1; simp [i₀] at this
          have hnej : i ≠ j := by
            intro hEq; subst hEq; have := (Finset.mem_filter.mp hi).2.2; omega
          simp [y₂, y₀, hne0, hnej]
      rw [hpos0]
      simp [y₂, y₀, hj_ne0.symm]
      linarith
    have hgy₂ : g y₂ = 1 := by
      rw [hg_aff]
      have hdot : b ⬝ᵥ y₂ = b ⬝ᵥ y₀ + s' * b j := by
        dsimp [y₂]
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
        simp [dotProduct, Pi.single_apply]; ring
      have hy₀_aff := hg_aff y₀
      rw [hdot]
      have hs'_eq : 2 * (s' * b j) = -(g y₀ - 1) := by
        calc 2 * (s' * b j) = s' * (2 * b j) := by ring
          _ = -(g y₀ - 1) := div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hbj)
      linarith
    have hcross := hno_cross_pos y₁ hy₁_mem y₂ hy₂_mem
    rw [hgy₁, hgy₂] at hcross
    linarith
  have hbi₀ : b i₀ ≠ 0 := by
    intro hb0
    let R : ℝ := Real.sqrt θ + 1
    have hR2 : θ < R ^ 2 := by
      have h1 : Real.sqrt θ < R := by linarith
      have h2 : Real.sqrt θ ^ 2 < R ^ 2 :=
        sq_lt_sq.mpr
          (by rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (by positivity)]; exact h1)
      rwa [Real.sq_sqrt hθ] at h2
    let u_p : Fin n → ℝ := R • Pi.single i₀ 1
    let u_m : Fin n → ℝ := (-R) • Pi.single i₀ 1
    have hup : u_p ∈ Cpos := by
      refine ⟨?_, by
        simp only [u_p, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        positivity⟩
      change signedDiagQuad 1 m θ u_p < 0
      rw [signedDiagQuad_apply, hsum1]
      have hpos0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m),
          (u_p i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hne : i ≠ i₀ := by
            intro hEq; subst hEq; have := (Finset.mem_filter.mp hi).2.1; simp [i₀] at this
          simp [u_p, hne]
      rw [hpos0]
      simp [u_p]
      linarith
    have hum : u_m ∈ Cneg := by
      refine ⟨?_, by
        simp only [u_m, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
          Left.neg_neg_iff]
        positivity⟩
      change signedDiagQuad 1 m θ u_m < 0
      rw [signedDiagQuad_apply, hsum1]
      have hpos0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m),
          (u_m i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hne : i ≠ i₀ := by
            intro hEq; subst hEq; have := (Finset.mem_filter.mp hi).2.1; simp [i₀] at this
          simp [u_m, hne]
      rw [hpos0]
      simp [u_m]
      linarith
    have hg_eq : g u_p = b₀ ∧ g u_m = b₀ := by
      rw [hg_aff u_p, hg_aff u_m]
      have h1 : b ⬝ᵥ u_p = 0 := by simp [u_p, dotProduct, Pi.single_apply, hb0]
      have h2 : b ⬝ᵥ u_m = 0 := by simp [u_m, dotProduct, Pi.single_apply, hb0]
      rw [h1, h2]
      exact ⟨by ring, by ring⟩
    obtain ⟨_, w_m, hwm_mem, w_p, hwp_mem, hopp_wp_wm⟩ :=
      separatesSet_iff_exists_mul_neg.mp hsep
    have hwp_c_mem : w_p ∈ Cpos ∪ Cneg := by rw [← hunion]; exact hwp_mem
    have hwm_c_mem : w_m ∈ Cpos ∪ Cneg := by rw [← hunion]; exact hwm_mem
    rcases hwp_c_mem with hwp_c | hwp_c <;> rcases hwm_c_mem with hwm_c | hwm_c
    · have := hno_cross_pos w_m hwm_c w_p hwp_c; dsimp [g] at this; nlinarith
    · have hb0_ne : b₀ ≠ 0 := fun h0 ↦ by
        have hmem : u_p ∈ {y | f y < 0} ∩ {y | g y = 0} := ⟨hup.1, hg_eq.1.trans h0⟩
        rw [hdisj] at hmem; exact hmem
      have h1 := hno_cross_pos u_p hup w_p hwp_c
      have h2 := hno_cross_neg u_m hum w_m hwm_c
      rw [hg_eq.1] at h1
      rw [hg_eq.2] at h2
      dsimp [g] at h1 h2
      nlinarith [sq_pos_of_ne_zero hb0_ne]
    · have hb0_ne : b₀ ≠ 0 := fun h0 ↦ by
        have hmem : u_p ∈ {y | f y < 0} ∩ {y | g y = 0} := ⟨hup.1, hg_eq.1.trans h0⟩
        rw [hdisj] at hmem; exact hmem
      have h1 := hno_cross_neg u_m hum w_p hwp_c
      have h2 := hno_cross_pos u_p hup w_m hwm_c
      rw [hg_eq.2] at h1
      rw [hg_eq.1] at h2
      dsimp [g] at h1 h2
      nlinarith [sq_pos_of_ne_zero hb0_ne]
    · have := hno_cross_neg w_m hwm_c w_p hwp_c; dsimp [g] at this; nlinarith
  exact ⟨hB_zero, hbi₀, hb_tail⟩

end HyperbolicBranches

/-! ### Theorem 1: Canonical Characterization of Strict Sublevel Separation -/

section SublevelSeparation

/-- **Theorem 1** (Nguyen and Sheu 2019, Theorem 1): `{g = 0}` separates `{f < 0}` if and only
if in a common affine coordinate system `f` has the single-negative-axis hyperbolic normal form
`-y₀² + ∑_{1 ≤ i < m} yᵢ² + θ` (`1 ≤ m ≤ n`, `0 ≤ θ`), `g` is affine `∑_{i < m} βᵢ yᵢ + β₀`
with `β₀ ≠ 0`, and `f ≥ 0` on `{g = 0}`. -/
theorem separatesSet_lt_zero_iff_canonical {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (a b : Fin n → ℝ) (a₀ b₀ : ℝ) :
    SeparatesSet (inhomogQuad B b b₀) {x : Fin n → ℝ | inhomogQuad A a a₀ x < 0} ↔
      ∃ (e : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (m : ℕ) (θ : ℝ) (β : Fin n → ℝ) (β₀ : ℝ),
        ∃ (hm1 : 1 ≤ m) (hmn : m ≤ n), 0 ≤ θ ∧
          inhomogQuad A a a₀ ∘ e = signedDiagQuad 1 m θ ∧
          β ⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_trans hm1 hmn)⟩ ≠ 0 ∧
          (∀ i : Fin n, m ≤ i.val → β i = 0) ∧
          (∀ y : Fin n → ℝ, (inhomogQuad B b b₀ ∘ e) y = (∑ i : Fin n, β i * y i) + β₀) ∧
          ∀ y : Fin n → ℝ, (inhomogQuad B b b₀ ∘ e) y = 0 → 0 ≤ (inhomogQuad A a a₀ ∘ e) y := by
  constructor
  · intro hsep
    obtain ⟨e, hcanon⟩ := exists_affineEquiv_inhomogQuad_canonicalForm hA a a₀
    obtain ⟨B', b', b₀', hB'_symm_imp, hg_eq⟩ := inhomogQuad_comp_affineEquiv B b b₀ e
    have hB' : B'.IsSymm := hB'_symm_imp hB
    have hsep' : SeparatesSet (inhomogQuad B' b' b₀')
        {y : Fin n → ℝ | (inhomogQuad A a a₀ ∘ e) y < 0} := by
      rw [← hg_eq]
      exact (separatesSet_affineEquiv_iff e).mpr hsep
    have hnot_pre : ¬ IsPreconnected {y : Fin n → ℝ | (inhomogQuad A a a₀ ∘ e) y < 0} :=
      hsep'.not_isPreconnected continuous_inhomogQuad'.continuousOn
    rcases hcanon with ⟨k, m, hkm, hmn, c, hf_eq⟩ | ⟨k, m, hkm, hmn, hf_eq⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk1
      · exact absurd (hf_eq ▸ isPreconnected_setOf_signedDiagQuad_lt_zero_of_psd c) hnot_pre
      · by_cases hk2 : 2 ≤ k
        · exact absurd (hf_eq ▸ isPreconnected_setOf_signedDiagQuad_lt_zero_of_two_le hk2 hkm hmn c)
            hnot_pre
        · have hk_eq : k = 1 := by omega
          subst hk_eq
          by_cases hc_nn : 0 ≤ c
          · have hm1 : 1 ≤ m := hkm
            have hsep_sd : SeparatesSet (inhomogQuad B' b' b₀')
                {y : Fin n → ℝ | signedDiagQuad 1 m c y < 0} := hf_eq ▸ hsep'
            obtain ⟨hB'_zero, hb'_0, hb'_tail⟩ :=
              canonical_hyperbolic_affine_separator hm1 hmn hc_nn hB' hsep_sd
            refine ⟨e, m, c, fun i ↦ 2 * b' i, b₀', hm1, hmn, hc_nn, hf_eq, ?_, ?_, ?_, ?_⟩
            · exact mul_ne_zero two_ne_zero hb'_0
            · intro i hi; simp [hb'_tail i hi]
            · intro y
              rw [hg_eq, inhomogQuad_apply, hB'_zero, zero_mulVec, dotProduct_zero, zero_add,
                dotProduct, Finset.mul_sum]
              refine congrArg (· + b₀') (Finset.sum_congr rfl fun i _ ↦ by ring)
            · intro y hgy0
              by_contra hlt
              push Not at hlt
              have hmem : y ∈ {y | (inhomogQuad A a a₀ ∘ e) y < 0} ∩
                  {y | inhomogQuad B' b' b₀' y = 0} := ⟨hlt, hg_eq ▸ hgy0⟩
              rw [hsep'.inter_zero_eq_empty] at hmem
              exact hmem
          · push Not at hc_nn
            exact absurd (hf_eq ▸ isPreconnected_setOf_signedDiagQuad_lt_zero_of_neg_const hkm hmn
              hc_nn) hnot_pre
    · exact absurd (hf_eq ▸ isPreconnected_setOf_signedDiagLinearQuad_lt_zero hkm hmn) hnot_pre
  · rintro ⟨e, m, θ, β, β₀, hm1, hmn, hθ, hf_eq, hβ0, _, hg_aff, hge⟩
    rw [← separatesSet_affineEquiv_iff e]
    change SeparatesSet (inhomogQuad B b b₀ ∘ e) {y : Fin n → ℝ | (inhomogQuad A a a₀ ∘ e) y < 0}
    rw [hf_eq]
    refine separatesSet_iff_inter_eq_empty.mpr ⟨?_, ?_, ?_⟩
    · ext y
      simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hlt hgy0
      have h0le := hge y hgy0
      rw [hf_eq] at h0le
      linarith
    · let i₀ : Fin n := ⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_trans hm1 hmn)⟩
      let R : ℝ := Real.sqrt θ + (|β₀| + 1) / |β i₀| + 1
      have hβ0_pos : 0 < |β i₀| := abs_pos.mpr hβ0
      have hR_pos : 0 < R := by positivity
      have hR2_gt : θ < R ^ 2 := by
        have h1 : Real.sqrt θ < R := by
          have : 0 ≤ (|β₀| + 1) / |β i₀| := by positivity
          linarith
        have h2 : Real.sqrt θ ^ 2 < R ^ 2 :=
          sq_lt_sq.mpr (by rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hR_pos]; exact h1)
        rwa [Real.sq_sqrt hθ] at h2
      let u_m : Fin n → ℝ := (-R) • Pi.single i₀ 1
      let u_p : Fin n → ℝ := R • Pi.single i₀ 1
      have hsum1 : ∀ z : Fin n → ℝ,
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < 1), (z i) ^ 2) = (z i₀) ^ 2 := by
        intro z
        rw [Finset.sum_eq_single i₀]
        · intro j hj hne; exfalso
          have hj1 : j.val < 1 := (Finset.mem_filter.mp hj).2
          apply hne; ext; simp [i₀]; omega
        · intro hnot
          exact absurd
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, show i₀.val < 1 from Nat.zero_lt_one⟩)
            hnot
      have hum_mem : signedDiagQuad 1 m θ u_m < 0 := by
        rw [signedDiagQuad_apply, hsum1]
        have hpos0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m),
            (u_m i) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have hne : i ≠ i₀ := by
              intro hEq; subst hEq; have := (Finset.mem_filter.mp hi).2.1; simp [i₀] at this
            simp [u_m, hne]
        rw [hpos0]; simp [u_m]; linarith
      have hup_mem : signedDiagQuad 1 m θ u_p < 0 := by
        rw [signedDiagQuad_apply, hsum1]
        have hpos0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m),
            (u_p i) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have hne : i ≠ i₀ := by
              intro hEq; subst hEq; have := (Finset.mem_filter.mp hi).2.1; simp [i₀] at this
            simp [u_p, hne]
        rw [hpos0]; simp [u_p]; linarith
      have hgum : (inhomogQuad B b b₀ ∘ e) u_m = -β i₀ * R + β₀ := by
        rw [hg_aff]
        have hsum : (∑ i : Fin n, β i * u_m i) = -β i₀ * R := by
          rw [Finset.sum_eq_single i₀]
          · simp [u_m]
          · intro j _ hj; simp [u_m, hj]
          · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
        rw [hsum]
      have hgup : (inhomogQuad B b b₀ ∘ e) u_p = β i₀ * R + β₀ := by
        rw [hg_aff]
        have hsum : (∑ i : Fin n, β i * u_p i) = β i₀ * R := by
          rw [Finset.sum_eq_single i₀]
          · simp [u_p]
          · intro j _ hj; simp [u_p, hj]
          · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
        rw [hsum]
      have hβR_gt : |β₀| + 1 ≤ |β i₀| * R := by
        have h1 : (|β₀| + 1) / |β i₀| ≤ R := by linarith [Real.sqrt_nonneg θ]
        have h2 := (div_le_iff₀ hβ0_pos).mp h1
        linarith [mul_comm R |β i₀|]
      have hneg_lt_pos : |β₀| < |β i₀| * R := by linarith
      rcases lt_or_gt_of_ne hβ0 with hβ_neg | hβ_pos
      · refine ⟨u_p, hup_mem, ?_⟩
        change (inhomogQuad B b b₀ ∘ e) u_p < 0
        rw [hgup, abs_of_neg hβ_neg] at *
        linarith [le_abs_self β₀]
      · refine ⟨u_m, hum_mem, ?_⟩
        change (inhomogQuad B b b₀ ∘ e) u_m < 0
        rw [hgum, abs_of_pos hβ_pos] at *
        linarith [le_abs_self β₀]
    · let i₀ : Fin n := ⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_trans hm1 hmn)⟩
      let R : ℝ := Real.sqrt θ + (|β₀| + 1) / |β i₀| + 1
      have hβ0_pos : 0 < |β i₀| := abs_pos.mpr hβ0
      have hR_pos : 0 < R := by positivity
      have hR2_gt : θ < R ^ 2 := by
        have h1 : Real.sqrt θ < R := by
          have : 0 ≤ (|β₀| + 1) / |β i₀| := by positivity
          linarith
        have h2 : Real.sqrt θ ^ 2 < R ^ 2 :=
          sq_lt_sq.mpr
            (by rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hR_pos]; exact h1)
        rwa [Real.sq_sqrt hθ] at h2
      let u_m : Fin n → ℝ := (-R) • Pi.single i₀ 1
      let u_p : Fin n → ℝ := R • Pi.single i₀ 1
      have hsum1 : ∀ z : Fin n → ℝ,
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < 1), (z i) ^ 2) = (z i₀) ^ 2 := by
        intro z
        rw [Finset.sum_eq_single i₀]
        · intro j hj hne; exfalso
          have hj1 : j.val < 1 := (Finset.mem_filter.mp hj).2
          apply hne; ext; simp [i₀]; omega
        · intro hnot
          exact absurd
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, show i₀.val < 1 from Nat.zero_lt_one⟩)
            hnot
      have hum_mem : signedDiagQuad 1 m θ u_m < 0 := by
        rw [signedDiagQuad_apply, hsum1]
        have hpos0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m),
            (u_m i) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have hne : i ≠ i₀ := by
              intro hEq; subst hEq; have := (Finset.mem_filter.mp hi).2.1; simp [i₀] at this
            simp [u_m, hne]
        rw [hpos0]; simp [u_m]; linarith
      have hup_mem : signedDiagQuad 1 m θ u_p < 0 := by
        rw [signedDiagQuad_apply, hsum1]
        have hpos0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m),
            (u_p i) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have hne : i ≠ i₀ := by
              intro hEq; subst hEq; have := (Finset.mem_filter.mp hi).2.1; simp [i₀] at this
            simp [u_p, hne]
        rw [hpos0]; simp [u_p]; linarith
      have hgum : (inhomogQuad B b b₀ ∘ e) u_m = -β i₀ * R + β₀ := by
        rw [hg_aff]
        have hsum : (∑ i : Fin n, β i * u_m i) = -β i₀ * R := by
          rw [Finset.sum_eq_single i₀]
          · simp [u_m]
          · intro j _ hj; simp [u_m, hj]
          · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
        rw [hsum]
      have hgup : (inhomogQuad B b b₀ ∘ e) u_p = β i₀ * R + β₀ := by
        rw [hg_aff]
        have hsum : (∑ i : Fin n, β i * u_p i) = β i₀ * R := by
          rw [Finset.sum_eq_single i₀]
          · simp [u_p]
          · intro j _ hj; simp [u_p, hj]
          · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
        rw [hsum]
      have hβR_gt : |β₀| + 1 ≤ |β i₀| * R := by
        have h1 : (|β₀| + 1) / |β i₀| ≤ R := by linarith [Real.sqrt_nonneg θ]
        have h2 := (div_le_iff₀ hβ0_pos).mp h1
        linarith [mul_comm R |β i₀|]
      have hneg_lt_pos : |β₀| < |β i₀| * R := by linarith
      rcases lt_or_gt_of_ne hβ0 with hβ_neg | hβ_pos
      · refine ⟨u_m, hum_mem, ?_⟩
        change 0 < (inhomogQuad B b b₀ ∘ e) u_m
        rw [hgum, abs_of_neg hβ_neg] at *
        linarith [neg_abs_le β₀]
      · refine ⟨u_p, hup_mem, ?_⟩
        change 0 < (inhomogQuad B b b₀ ∘ e) u_p
        rw [hgup, abs_of_pos hβ_pos] at *
        linarith [neg_abs_le β₀]

end SublevelSeparation

end Matrix

