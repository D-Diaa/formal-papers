module

public import PaperLib.Optimization.QuadricSeparation.ZeroSeparationSymmetry

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Order.IntermediateValue

/-!
# Joint Numerical Range Convexity and Two-Quadric $\mathcal{S}$-Procedure

For finite-dimensional real inhomogeneous quadratic forms
`Matrix.inhomogQuad A a a₀ x = x ⬝ᵥ A *ᵥ x + 2 * (a ⬝ᵥ x) + a₀` on `Fin n → ℝ`, this module
establishes:

1. **Convexity of the joint numerical range (`Matrix.convex_jointQuadRange_of_linearIndependent`,
   Flores-Bazán and Opazo 2016, Theorem 4.16; Nguyen, Chu, and Sheu 2020, Theorem 4.2)**:
   when `{A₁, A₂}` is linearly independent over `ℝ`, the planar joint range
   `Set.range fun x ↦ ![inhomogQuad A₁ a a₀ x, inhomogQuad A₂ b b₀ x]` in `Fin 2 → ℝ` is convex.
2. **Level-set separation characterization of non-convex joint range
   (`Matrix.not_convex_jointQuadRange_iff_level_separates`, Nguyen, Chu, and Sheu 2020,
   Theorem 3.1)**:
   `Set.range fun x ↦ ![inhomogQuad A₁ a a₀ x, inhomogQuad A₂ b b₀ x]` fails to be convex if and
   only if there exist `α, β : ℝ` such that `{f₂ = β}` separates `{f₁ = α}` or `{f₁ = α}`
   separates `{f₂ = β}`.
3. **$\mathcal{S}$-procedure for two linearly independent quadrics
   (`Matrix.sProcedure_two_quad_eq_iff`)**:
   when `{A₁, A₂}` is linearly independent over `ℝ`, the implication
   `f₁(x) - z₀ = 0 ∧ f₂(x) - z₁ = 0 → z₀² + z₁² - γ ≥ 0` holds for all `(x, z)` if and only if
   there exist multipliers `α, β : ℝ` such that
   `z₀² + z₁² - γ + α (f₁(x) - z₀) + β (f₂(x) - z₁) ≥ 0` for all `(x, z)`.

## Main declarations

- `Matrix.convex_jointQuadRange_of_linearIndependent`: convexity of the joint numerical range
  under linear independence of the two symmetric quadratic matrices.
- `Matrix.not_convex_jointQuadRange_iff_level_separates`: exact shifted level-set separation
  characterization of planar non-convexity of the joint numerical range.
- `Matrix.sProcedure_two_quad_eq_iff`: exact multiplier $\mathcal{S}$-procedure for two linearly
  independent quadratic equality constraints with convex Euclidean norm-squared objective.
-/

public section

open Set PaperLib.Optimization.QuadricSeparation
open scoped BigOperators Matrix

namespace Matrix

/-! ### Joint Numerical Range Convexity and Level-Set Separation -/

section JointRangeConvexity

private lemma inhomogQuad_linear_comb {n : ℕ}
    (c₁ c₂ : ℝ) (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ) (a₀ b₀ : ℝ) :
    (fun x : Fin n → ℝ ↦ c₁ * inhomogQuad A₁ a a₀ x + c₂ * inhomogQuad A₂ b b₀ x) =
      inhomogQuad (c₁ • A₁ + c₂ • A₂) (c₁ • a + c₂ • b) (c₁ * a₀ + c₂ * b₀) := by
  ext x
  simp only [inhomogQuad_apply, add_mulVec, smul_mulVec, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

private lemma exists_smul_add_eq_zero_of_not_convex_jointQuadRange {n : ℕ}
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℝ} (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    {a b : Fin n → ℝ} {a₀ b₀ : ℝ}
    (hnot : ¬ Convex ℝ
      (Set.range fun x : Fin n → ℝ ↦ ![inhomogQuad A₁ a a₀ x, inhomogQuad A₂ b b₀ x])) :
    ∃ α₀ β₀ d₁ d₂ lam c₁ c₂ : ℝ,
      d₁ ^ 2 + d₂ ^ 2 ≠ 0 ∧
      c₁ = d₁ + lam * d₂ ∧
      c₂ = d₂ - lam * d₁ ∧
      c₁ ^ 2 + c₂ ^ 2 ≠ 0 ∧
      c₁ • A₁ + c₂ • A₂ = 0 ∧
      SeparatesSet
        (fun x : Fin n → ℝ ↦
          c₁ * (inhomogQuad A₁ a a₀ x - α₀) + c₂ * (inhomogQuad A₂ b b₀ x - β₀))
        {x : Fin n → ℝ |
          -d₂ * (inhomogQuad A₁ a a₀ x - α₀) + d₁ * (inhomogQuad A₂ b b₀ x - β₀) = 0} := by
  obtain ⟨α₀, β₀, d₁, d₂, _, hd, hsep⟩ :=
    exists_rotated_separatesSet_of_not_convex_jointQuadRange hnot
  let A_f : Matrix (Fin n) (Fin n) ℝ := -d₂ • A₁ + d₁ • A₂
  let a_f : Fin n → ℝ := -d₂ • a + d₁ • b
  let c_f : ℝ := -d₂ * (a₀ - α₀) + d₁ * (b₀ - β₀)
  let A_g : Matrix (Fin n) (Fin n) ℝ := d₁ • A₁ + d₂ • A₂
  let a_g : Fin n → ℝ := d₁ • a + d₂ • b
  let c_g : ℝ := d₁ * (a₀ - α₀) + d₂ * (b₀ - β₀)
  have hA_f : A_f.IsSymm := (hA₁.smul (-d₂)).add (hA₂.smul d₁)
  have hA_g : A_g.IsSymm := (hA₁.smul d₁).add (hA₂.smul d₂)
  have hf_eq :
      (fun x : Fin n → ℝ ↦
        -d₂ * (inhomogQuad A₁ a a₀ x - α₀) + d₁ * (inhomogQuad A₂ b b₀ x - β₀)) =
        inhomogQuad A_f a_f c_f := by
    ext x
    simp only [A_f, a_f, c_f, inhomogQuad_apply, add_mulVec, smul_mulVec, dotProduct_add,
      add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  have hg_eq :
      (fun x : Fin n → ℝ ↦
        d₁ * (inhomogQuad A₁ a a₀ x - α₀) + d₂ * (inhomogQuad A₂ b b₀ x - β₀)) =
        inhomogQuad A_g a_g c_g := by
    ext x
    simp only [A_g, a_g, c_g, inhomogQuad_apply, add_mulVec, smul_mulVec, dotProduct_add,
      add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  have hset_f :
      {x : Fin n → ℝ |
        -d₂ * (inhomogQuad A₁ a a₀ x - α₀) + d₁ * (inhomogQuad A₂ b b₀ x - β₀) = 0} =
        {x : Fin n → ℝ | inhomogQuad A_f a_f c_f x = 0} := by
    ext x
    simp only [mem_ofPred_eq]
    rw [congrFun hf_eq x]
  rw [hset_f, hg_eq] at hsep
  obtain ⟨lam, hmat, hsep_aff⟩ :=
    (separatesSet_zero_iff_exists_smul_and_affine hA_f hA_g a_f a_g c_f c_g).mp hsep
  let c₁ : ℝ := d₁ + lam * d₂
  let c₂ : ℝ := d₂ - lam * d₁
  have hc_pos : 0 < c₁ ^ 2 + c₂ ^ 2 := by
    have hd_pos : 0 < d₁ ^ 2 + d₂ ^ 2 :=
      lt_of_le_of_ne (by positivity) hd.symm
    have h1 : 0 < 1 + lam ^ 2 := by positivity
    have hid : c₁ ^ 2 + c₂ ^ 2 = (1 + lam ^ 2) * (d₁ ^ 2 + d₂ ^ 2) := by
      dsimp [c₁, c₂]; ring
    rw [hid]
    exact mul_pos h1 hd_pos
  have hcomb0 : c₁ • A₁ + c₂ • A₂ = 0 := by
    ext i j
    have hij := congrFun (congrFun hmat i) j
    dsimp only [A_g, A_f] at hij
    dsimp only [c₁, c₂]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij ⊢
    linear_combination hij
  have hsep_comb :
      SeparatesSet
        (fun x : Fin n → ℝ ↦
          c₁ * (inhomogQuad A₁ a a₀ x - α₀) + c₂ * (inhomogQuad A₂ b b₀ x - β₀))
        {x : Fin n → ℝ |
          -d₂ * (inhomogQuad A₁ a a₀ x - α₀) + d₁ * (inhomogQuad A₂ b b₀ x - β₀) = 0} := by
    have hfun :
        (fun x : Fin n → ℝ ↦ inhomogQuad A_g a_g c_g x - lam * inhomogQuad A_f a_f c_f x) =
          fun x : Fin n → ℝ ↦
            c₁ * (inhomogQuad A₁ a a₀ x - α₀) + c₂ * (inhomogQuad A₂ b b₀ x - β₀) := by
      ext x
      rw [← congrFun hg_eq x, ← congrFun hf_eq x]
      dsimp [c₁, c₂]
      ring
    rwa [hfun, ← hf_eq] at hsep_aff
  exact ⟨α₀, β₀, d₁, d₂, lam, c₁, c₂, hd, rfl, rfl, hc_pos.ne', hcomb0, hsep_comb⟩

/-- **Theorem** (Flores-Bazán and Opazo 2016, Theorem 4.16; Nguyen, Chu, and Sheu 2020,
Theorem 4.2): If `{A₁, A₂}` is linearly independent over `ℝ`, then the joint numerical range
`Set.range fun x ↦ ![inhomogQuad A₁ a a₀ x, inhomogQuad A₂ b b₀ x]` is convex in `Fin 2 → ℝ`. -/
theorem convex_jointQuadRange_of_linearIndependent {n : ℕ}
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℝ} (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hli : LinearIndependent ℝ ![A₁, A₂]) (a b : Fin n → ℝ) (a₀ b₀ : ℝ) :
    Convex ℝ
      (Set.range fun x : Fin n → ℝ ↦ ![inhomogQuad A₁ a a₀ x, inhomogQuad A₂ b b₀ x]) := by
  by_contra hnot
  obtain ⟨_, _, _, _, _, c₁, c₂, _, _, _, hc_ne, hcomb0, _⟩ :=
    exists_smul_add_eq_zero_of_not_convex_jointQuadRange hA₁ hA₂ hnot
  have hsum : ∑ i : Fin 2, ![c₁, c₂] i • ![A₁, A₂] i = 0 := by
    rw [Fin.sum_univ_two]
    simpa using hcomb0
  have hzero := Fintype.linearIndependent_iff.mp hli ![c₁, c₂] hsum
  have hc₁ : c₁ = 0 := by simpa using hzero 0
  have hc₂ : c₂ = 0 := by simpa using hzero 1
  apply hc_ne
  rw [hc₁, hc₂]
  ring

private lemma not_separatesSet_affine_zero {n : ℕ}
    (a b : Fin n → ℝ) (a₀ b₀ : ℝ) :
    ¬ SeparatesSet (inhomogQuad 0 b b₀) {x : Fin n → ℝ | inhomogQuad 0 a a₀ x = 0} := by
  intro hsep
  have hconv : Convex ℝ {x : Fin n → ℝ | inhomogQuad 0 a a₀ x = 0} := by
    intro x hx y hy t₁ t₂ _ _ ht
    simp only [mem_ofPred_eq, inhomogQuad_apply, zero_mulVec, dotProduct_zero, zero_add] at hx hy ⊢
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    calc 2 * (t₁ * (a ⬝ᵥ x) + t₂ * (a ⬝ᵥ y)) + a₀
        = t₁ * (2 * (a ⬝ᵥ x) + a₀) + t₂ * (2 * (a ⬝ᵥ y) + a₀) + (1 - (t₁ + t₂)) * a₀ := by ring
      _ = 0 := by rw [hx, hy, ht]; ring
  exact hsep.not_isPreconnected continuous_inhomogQuad'.continuousOn hconv.isPreconnected

private lemma separatesSet_zero_transfer_of_affine_comb {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {a b : Fin n → ℝ} {a₀ b₀ cF cH : ℝ} (hcF : cF ≠ 0)
    (hsep : SeparatesSet (inhomogQuad 0 b b₀) {x : Fin n → ℝ | inhomogQuad A a a₀ x = 0}) :
    SeparatesSet (inhomogQuad 0 b b₀)
      {x : Fin n → ℝ | cF * inhomogQuad A a a₀ x + cH * inhomogQuad 0 b b₀ x = 0} := by
  obtain ⟨s, e, m, θ, hm1, hmn, β, β₀, hs, hθ, hβ0, _, hF_can, hH_can, hpos⟩ :=
    (separatesSet_zero_of_isAffine_iff_canonical hA a b a₀ b₀).mp hsep
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  obtain ⟨hdisj_FH, _, _, _, _, _⟩ := separatesSet_iff_exists_mul_neg.mp hsep
  rw [← separatesSet_affineEquiv_iff e]
  refine separatesSet_iff_exists_mul_neg.mpr ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    intro y hG0 hH0
    simp only [mem_preimage, mem_ofPred_eq] at hG0 hH0
    have hF0 : inhomogQuad A a a₀ (e y) = 0 := by
      simp only [Function.comp_apply] at hH0
      have hmul : cF * inhomogQuad A a a₀ (e y) = 0 := by
        rw [hH0, mul_zero, add_zero] at hG0
        exact hG0
      exact (mul_eq_zero.mp hmul).resolve_left hcF
    exact Set.disjoint_left.mp hdisj_FH hF0 hH0
  · let i₀ : Fin n := ⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_trans hm1 hmn)⟩
    let t₀ : ℝ := -β₀ / β i₀
    let y₀ : Fin n → ℝ := t₀ • Pi.single i₀ 1
    have hy₀_H : (∑ i : Fin n, β i * y₀ i) + β₀ = 0 := by
      have hsum : ∑ i : Fin n, β i * y₀ i = β i₀ * t₀ := by
        rw [Finset.sum_eq_single i₀]
        · simp [y₀]
        · intro j _ hj; simp [y₀, hj]
        · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
      rw [hsum]
      have hmul : β i₀ * t₀ = -β₀ := mul_div_cancel₀ (-β₀) hβ0
      linarith
    have heval_axis : ∀ t : ℝ,
        signedDiagQuad 1 m θ (t • Pi.single i₀ 1) = -t ^ 2 + θ := by
      intro t
      rw [signedDiagQuad_apply]
      have hs1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < 1),
          ((t • Pi.single i₀ 1) i) ^ 2 = t ^ 2 := by
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro j hj hne
          exfalso; have := (Finset.mem_filter.mp hj).2; apply hne; ext; simp [i₀]; omega
        · intro hnot
          exact absurd
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, show i₀.val < 1 from Nat.zero_lt_one⟩)
            hnot
      have hs2 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m),
          ((t • Pi.single i₀ 1) i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hne : j ≠ i₀ := by
            intro hEq; subst hEq; have := (Finset.mem_filter.mp hj).2.1; simp [i₀] at this
          simp [hne]
      rw [hs1, hs2]
      ring
    have ht₀_pos : 0 < -t₀ ^ 2 + θ := by
      have h1 := hpos y₀ hy₀_H
      dsimp [y₀] at h1
      rwa [heval_axis] at h1
    have hH_axis : ∀ t : ℝ,
        (inhomogQuad 0 b b₀ ∘ e) (t • Pi.single i₀ 1) = β i₀ * (t - t₀) := by
      intro t
      simp only [Function.comp_apply, hH_can]
      have hsum : ∑ i : Fin n, β i * (t • Pi.single i₀ 1) i = β i₀ * t := by
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro j _ hj; simp [hj]
        · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
      rw [hsum]
      have hmul : β i₀ * t₀ = -β₀ := mul_div_cancel₀ (-β₀) hβ0
      linarith [show β i₀ * (t - t₀) = β i₀ * t - β i₀ * t₀ by ring]
    let d : ℝ := s * cH * β i₀
    let ψ : ℝ → ℝ := fun t ↦ cF * (-t ^ 2 + θ) + d * (t - t₀)
    have hψ_eq : ∀ t : ℝ,
        s * (cF * inhomogQuad A a a₀ (e (t • Pi.single i₀ 1)) +
          cH * inhomogQuad 0 b b₀ (e (t • Pi.single i₀ 1))) = ψ t := by
      intro t
      have hH_t : inhomogQuad 0 b b₀ (e (t • Pi.single i₀ 1)) = β i₀ * (t - t₀) := hH_axis t
      calc s * (cF * inhomogQuad A a a₀ (e (t • Pi.single i₀ 1)) +
            cH * inhomogQuad 0 b b₀ (e (t • Pi.single i₀ 1)))
          = cF * (s * inhomogQuad A a a₀ (e (t • Pi.single i₀ 1))) +
              (s * cH) * inhomogQuad 0 b b₀ (e (t • Pi.single i₀ 1)) := by ring
        _ = cF * signedDiagQuad 1 m θ (t • Pi.single i₀ 1) +
              (s * cH) * (β i₀ * (t - t₀)) := by rw [hF_can, hH_t]
        _ = ψ t := by rw [heval_axis]; dsimp [ψ, d]; ring
    have hψ_cont : Continuous ψ := by continuity
    have hψ_t₀ : ψ t₀ = cF * (-t₀ ^ 2 + θ) := by simp [ψ]
    let R : ℝ := |t₀| + 4 * (|d| / |cF|) + 2 * Real.sqrt θ + 4
    have hq_nonneg : 0 ≤ |d| / |cF| := by positivity
    have hsqrt_nonneg : 0 ≤ Real.sqrt θ := Real.sqrt_nonneg _
    have habs_t₀_lt_R : |t₀| < R := by dsimp [R]; linarith
    have hR_gt_t₀ : t₀ < R ∧ -R < t₀ :=
      ⟨lt_of_le_of_lt (le_abs_self t₀) habs_t₀_lt_R, by linarith [neg_abs_le t₀]⟩
    have hR_sq : θ + (|d| / |cF|) * (R + |t₀|) + 1 ≤ R ^ 2 := by
      have hR_pos : 0 < R := by
        have : 0 ≤ |t₀| := abs_nonneg _; dsimp [R]; linarith
      have hsqrt_half : Real.sqrt θ ≤ R / 2 := by
        have : 0 ≤ |t₀| := abs_nonneg _; dsimp [R]; linarith
      have hθ_le : θ ≤ R ^ 2 / 2 := by
        have hsq : Real.sqrt θ ^ 2 ≤ (R / 2) ^ 2 :=
          sq_le_sq.mpr (by
            rw [abs_of_nonneg hsqrt_nonneg, abs_of_pos (half_pos hR_pos)]
            exact hsqrt_half)
        rw [Real.sq_sqrt hθ.le] at hsq
        nlinarith
      have habs_t₀_le_R : |t₀| ≤ R := le_of_lt habs_t₀_lt_R
      have h1_le_R : 1 ≤ R := by
        have : 0 ≤ |t₀| := abs_nonneg _; dsimp [R]; linarith
      have hhalf_split : 2 * (|d| / |cF|) + 1 ≤ R / 2 := by
        have : 0 ≤ |t₀| := abs_nonneg _; dsimp [R]; linarith
      have hlin_bound : (|d| / |cF|) * (R + |t₀|) + 1 ≤ R ^ 2 / 2 := by
        have h1 : (|d| / |cF|) * (R + |t₀|) + 1 ≤ R * (2 * (|d| / |cF|) + 1) := by nlinarith
        have h2 : R * (2 * (|d| / |cF|) + 1) ≤ R * (R / 2) :=
          mul_le_mul_of_nonneg_left hhalf_split hR_pos.le
        nlinarith
      linarith
    have hψ_opp_R : ψ t₀ * ψ R < 0 ∧ ψ t₀ * ψ (-R) < 0 := by
      have habs_cF : 0 < |cF| := abs_pos.mpr hcF
      have hquad_R : |d| * |R - t₀| < |cF| * (R ^ 2 - θ) := by
        have hdiff : |R - t₀| ≤ R + |t₀| := by
          calc |R - t₀| = |R + (-t₀)| := by ring_nf
            _ ≤ |R| + |-t₀| := abs_add_le _ _
            _ = R + |t₀| := by
              rw [abs_of_pos (by linarith [hR_gt_t₀.1, hR_gt_t₀.2]), abs_neg]
        calc |d| * |R - t₀| ≤ |d| * (R + |t₀|) :=
              mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
          _ = |cF| * ((|d| / |cF|) * (R + |t₀|)) := by field_simp [habs_cF.ne']
          _ < |cF| * (R ^ 2 - θ) := mul_lt_mul_of_pos_left (by linarith) habs_cF
      have hquad_negR : |d| * |-R - t₀| < |cF| * ((-R) ^ 2 - θ) := by
        have hdiff : |-R - t₀| ≤ R + |t₀| := by
          calc |-R - t₀| = |-(R + t₀)| := by ring_nf
            _ = |R + t₀| := abs_neg _
            _ ≤ |R| + |t₀| := abs_add_le _ _
            _ = R + |t₀| := by rw [abs_of_pos (by linarith [hR_gt_t₀.1, hR_gt_t₀.2])]
        calc |d| * |-R - t₀| ≤ |d| * (R + |t₀|) :=
              mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
          _ = |cF| * ((|d| / |cF|) * (R + |t₀|)) := by field_simp [habs_cF.ne']
          _ < |cF| * ((-R) ^ 2 - θ) := by
              have : (-R) ^ 2 = R ^ 2 := by ring
              rw [this]
              exact mul_lt_mul_of_pos_left (by linarith) habs_cF
      rcases lt_or_gt_of_ne hcF with hcF_neg | hcF_pos
      · have habs_eq : |cF| = -cF := abs_of_neg hcF_neg
        have hψR_pos : 0 < ψ R := by
          have hb1 : -(d * (R - t₀)) ≤ |d| * |R - t₀| := by
            calc -(d * (R - t₀)) ≤ |-(d * (R - t₀))| := le_abs_self _
              _ = |d * (R - t₀)| := abs_neg _
              _ = |d| * |R - t₀| := abs_mul _ _
          dsimp [ψ]; rw [habs_eq] at hquad_R; linarith
        have hψnR_pos : 0 < ψ (-R) := by
          have hb1 : -(d * (-R - t₀)) ≤ |d| * |-R - t₀| := by
            calc -(d * (-R - t₀)) ≤ |-(d * (-R - t₀))| := le_abs_self _
              _ = |d * (-R - t₀)| := abs_neg _
              _ = |d| * |-R - t₀| := abs_mul _ _
          dsimp [ψ]; rw [habs_eq] at hquad_negR; linarith
        have hψt₀_neg : ψ t₀ < 0 := by
          rw [hψ_t₀]; exact mul_neg_of_neg_of_pos hcF_neg ht₀_pos
        exact ⟨mul_neg_of_neg_of_pos hψt₀_neg hψR_pos,
          mul_neg_of_neg_of_pos hψt₀_neg hψnR_pos⟩
      · have habs_eq : |cF| = cF := abs_of_pos hcF_pos
        have hψR_neg : ψ R < 0 := by
          have hb1 : d * (R - t₀) ≤ |d| * |R - t₀| := by
            rw [← abs_mul]; exact le_abs_self _
          dsimp [ψ]; rw [habs_eq] at hquad_R; linarith
        have hψnR_neg : ψ (-R) < 0 := by
          have hb1 : d * (-R - t₀) ≤ |d| * |-R - t₀| := by
            rw [← abs_mul]; exact le_abs_self _
          dsimp [ψ]; rw [habs_eq] at hquad_negR; linarith
        have hψt₀_pos : 0 < ψ t₀ := by
          rw [hψ_t₀]; exact mul_pos hcF_pos ht₀_pos
        exact ⟨mul_neg_of_pos_of_neg hψt₀_pos hψR_neg,
          mul_neg_of_pos_of_neg hψt₀_pos hψnR_neg⟩
    obtain ⟨t₁, ht₁_mem, hψt₁⟩ : ∃ t₁ ∈ Icc t₀ R, ψ t₁ = 0 := by
      rcases lt_or_gt_of_ne (show ψ t₀ ≠ 0 by
        rw [hψ_t₀]; exact mul_ne_zero hcF ht₀_pos.ne') with ht₀_lt | ht₀_gt
      · have hR_gt : 0 < ψ R := by
          by_contra hle; push Not at hle
          have := mul_nonneg_of_nonpos_of_nonpos ht₀_lt.le hle
          linarith [hψ_opp_R.1]
        exact intermediate_value_Icc hR_gt_t₀.1.le hψ_cont.continuousOn ⟨ht₀_lt.le, hR_gt.le⟩
      · have hR_lt : ψ R < 0 := by
          by_contra hge; push Not at hge
          have := mul_nonneg ht₀_gt.le hge
          linarith [hψ_opp_R.1]
        exact intermediate_value_Icc' hR_gt_t₀.1.le hψ_cont.continuousOn ⟨hR_lt.le, ht₀_gt.le⟩
    obtain ⟨t₂, ht₂_mem, hψt₂⟩ : ∃ t₂ ∈ Icc (-R) t₀, ψ t₂ = 0 := by
      rcases lt_or_gt_of_ne (show ψ t₀ ≠ 0 by
        rw [hψ_t₀]; exact mul_ne_zero hcF ht₀_pos.ne') with ht₀_lt | ht₀_gt
      · have hnR_gt : 0 < ψ (-R) := by
          by_contra hle; push Not at hle
          have := mul_nonneg_of_nonpos_of_nonpos ht₀_lt.le hle
          linarith [hψ_opp_R.2]
        exact intermediate_value_Icc' hR_gt_t₀.2.le hψ_cont.continuousOn ⟨ht₀_lt.le, hnR_gt.le⟩
      · have hnR_lt : ψ (-R) < 0 := by
          by_contra hge; push Not at hge
          have := mul_nonneg ht₀_gt.le hge
          linarith [hψ_opp_R.2]
        exact intermediate_value_Icc hR_gt_t₀.2.le hψ_cont.continuousOn ⟨hnR_lt.le, ht₀_gt.le⟩
    have ht₁_ne : t₁ ≠ t₀ := fun hEq ↦ by
      rw [hEq, hψ_t₀] at hψt₁
      exact mul_ne_zero hcF ht₀_pos.ne' hψt₁
    have ht₂_ne : t₂ ≠ t₀ := fun hEq ↦ by
      rw [hEq, hψ_t₀] at hψt₂
      exact mul_ne_zero hcF ht₀_pos.ne' hψt₂
    have ht₁_gt : t₀ < t₁ := lt_of_le_of_ne ht₁_mem.1 ht₁_ne.symm
    have ht₂_lt : t₂ < t₀ := lt_of_le_of_ne ht₂_mem.2 ht₂_ne
    refine ⟨t₁ • Pi.single i₀ 1, ?_, t₂ • Pi.single i₀ 1, ?_, ?_⟩
    · simp only [mem_preimage, mem_ofPred_eq]
      have h0 := hψ_eq t₁
      rw [hψt₁, mul_eq_zero] at h0
      exact h0.resolve_left hs_ne
    · simp only [mem_preimage, mem_ofPred_eq]
      have h0 := hψ_eq t₂
      rw [hψt₂, mul_eq_zero] at h0
      exact h0.resolve_left hs_ne
    · rw [hH_axis t₁, hH_axis t₂]
      have hβ_sq_pos : 0 < β i₀ ^ 2 := sq_pos_of_ne_zero hβ0
      have hdiff_prod : (t₁ - t₀) * (t₂ - t₀) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) (by linarith)
      calc (β i₀ * (t₁ - t₀)) * (β i₀ * (t₂ - t₀))
        _ = β i₀ ^ 2 * ((t₁ - t₀) * (t₂ - t₀)) := by ring
        _ < 0 := mul_neg_of_pos_of_neg hβ_sq_pos hdiff_prod

/-- **Theorem** (Nguyen, Chu, and Sheu 2020, Theorem 3.1): The joint numerical range
`Set.range fun x ↦ ![inhomogQuad A₁ a a₀ x, inhomogQuad A₂ b b₀ x]` fails to be convex in
`Fin 2 → ℝ` if and only if there exist scalars `α, β : ℝ` such that `{f₂ = β}` separates
`{f₁ = α}` or `{f₁ = α}` separates `{f₂ = β}`. -/
theorem not_convex_jointQuadRange_iff_level_separates {n : ℕ}
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℝ} (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (a b : Fin n → ℝ) (a₀ b₀ : ℝ) :
    ¬ Convex ℝ
      (Set.range fun x : Fin n → ℝ ↦ ![inhomogQuad A₁ a a₀ x, inhomogQuad A₂ b b₀ x]) ↔
      ∃ α β : ℝ,
        SeparatesSet (fun x : Fin n → ℝ ↦ inhomogQuad A₂ b b₀ x - β)
          {x : Fin n → ℝ | inhomogQuad A₁ a a₀ x - α = 0} ∨
        SeparatesSet (fun x : Fin n → ℝ ↦ inhomogQuad A₁ a a₀ x - α)
          {x : Fin n → ℝ | inhomogQuad A₂ b b₀ x - β = 0} := by
  constructor
  · intro hnot
    obtain ⟨α, β, d₁, d₂, lam, c₁, c₂, hd, hc₁_def, hc₂_def, hc_ne, hcomb0, hsep_comb⟩ :=
      exists_smul_add_eq_zero_of_not_convex_jointQuadRange hA₁ hA₂ hnot
    refine ⟨α, β, ?_⟩
    let f₁s : (Fin n → ℝ) → ℝ := fun x ↦ inhomogQuad A₁ a a₀ x - α
    let f₂s : (Fin n → ℝ) → ℝ := fun x ↦ inhomogQuad A₂ b b₀ x - β
    have hf₁s_eq : f₁s = inhomogQuad A₁ a (a₀ - α) := by
      ext x; simp only [f₁s, inhomogQuad_apply]; ring
    have hf₂s_eq : f₂s = inhomogQuad A₂ b (b₀ - β) := by
      ext x; simp only [f₂s, inhomogQuad_apply]; ring
    by_cases hc₁ : c₁ = 0
    · have hc₂_ne : c₂ ≠ 0 := by
        intro hc₂
        apply hc_ne; rw [hc₁, hc₂]; ring
      have hA₂_zero : A₂ = 0 := by
        rw [hc₁, zero_smul, zero_add] at hcomb0
        exact (smul_eq_zero.mp hcomb0).resolve_left hc₂_ne
      have hd₁_eq : d₁ = -lam * d₂ := by linarith
      have hd₂_ne : d₂ ≠ 0 := by
        intro hd₂
        apply hd; rw [hd₁_eq, hd₂]; ring
      have hsep_f₂ :
          SeparatesSet f₂s {x : Fin n → ℝ | -d₂ * (f₁s x + lam * f₂s x) = 0} := by
        have hset :
            {x : Fin n → ℝ | -d₂ * (f₁s x + lam * f₂s x) = 0} =
              {x : Fin n → ℝ | -d₂ * f₁s x + d₁ * f₂s x = 0} := by
          ext x; simp only [mem_ofPred_eq]; rw [hd₁_eq]; constructor <;> intro h <;> linarith
        have hfun :
            (fun x : Fin n → ℝ ↦ c₁ * f₁s x + c₂ * f₂s x) = fun x ↦ c₂ * f₂s x := by
          ext x; rw [hc₁]; ring
        rw [hset]
        have h1 : SeparatesSet (fun x ↦ c₂ * f₂s x) {x | -d₂ * f₁s x + d₁ * f₂s x = 0} := by
          rwa [hfun] at hsep_comb
        exact (separatesSet_const_mul_left hc₂_ne).mp h1
      have hsep_F : SeparatesSet f₂s {x : Fin n → ℝ | f₁s x + lam * f₂s x = 0} := by
        have hset :
            {x : Fin n → ℝ | f₁s x + lam * f₂s x = 0} =
              {x : Fin n → ℝ | -d₂ * (f₁s x + lam * f₂s x) = 0} := by
          ext x; simp [mul_eq_zero, hd₂_ne]
        rwa [hset]
      have hF_quad :
          (fun x : Fin n → ℝ ↦ f₁s x + lam * f₂s x) =
            inhomogQuad A₁ (a + lam • b) ((a₀ - α) + lam * (b₀ - β)) := by
        ext x
        have hlin := congrFun (inhomogQuad_linear_comb 1 lam A₁ A₂ a b (a₀ - α) (b₀ - β)) x
        simp only [one_smul, one_mul, hA₂_zero, smul_zero, add_zero] at hlin
        rw [congrFun hf₁s_eq x, congrFun hf₂s_eq x, hA₂_zero, hlin]
      have hf₂_aff : f₂s = inhomogQuad 0 b (b₀ - β) := by
        rw [hf₂s_eq, hA₂_zero]
      have hset_F :
          {x : Fin n → ℝ | f₁s x + lam * f₂s x = 0} =
            {x : Fin n → ℝ | inhomogQuad A₁ (a + lam • b) ((a₀ - α) + lam * (b₀ - β)) x = 0} := by
        ext x
        simp only [mem_ofPred_eq]
        rw [congrFun hF_quad x]
      rw [hset_F, hf₂_aff] at hsep_F
      have htrans :=
        separatesSet_zero_transfer_of_affine_comb hA₁ (cF := 1) (cH := -lam) one_ne_zero hsep_F
      have hf₁_back :
          {x : Fin n → ℝ |
            1 * inhomogQuad A₁ (a + lam • b) ((a₀ - α) + lam * (b₀ - β)) x +
              (-lam) * inhomogQuad 0 b (b₀ - β) x = 0} =
            {x : Fin n → ℝ | f₁s x = 0} := by
        ext x
        rw [← hF_quad, ← hf₂_aff]
        simp only [mem_ofPred_eq]
        constructor <;> intro h <;> linarith
      rw [hf₁_back, ← hf₂_aff] at htrans
      exact Or.inl htrans
    · have hA₁_eq : A₁ = (-c₂ / c₁) • A₂ := by
        ext i j
        have hij := congrFun (congrFun hcomb0 i) j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij ⊢
        field_simp [hc₁]
        linarith
      by_cases hA₂_zero : A₂ = 0
      · exfalso
        have hA₁_zero : A₁ = 0 := by rw [hA₁_eq, hA₂_zero, smul_zero]
        have hcomb_aff :
            (fun x : Fin n → ℝ ↦ c₁ * f₁s x + c₂ * f₂s x) =
              inhomogQuad 0 (c₁ • a + c₂ • b) (c₁ * (a₀ - α) + c₂ * (b₀ - β)) := by
          rw [hf₁s_eq, hf₂s_eq, inhomogQuad_linear_comb c₁ c₂ A₁ A₂ a b (a₀ - α) (b₀ - β),
            hA₁_zero, hA₂_zero]
          simp only [smul_zero, add_zero]
        have hrot_aff :
            (fun x : Fin n → ℝ ↦ -d₂ * f₁s x + d₁ * f₂s x) =
              inhomogQuad 0 (-d₂ • a + d₁ • b) (-d₂ * (a₀ - α) + d₁ * (b₀ - β)) := by
          rw [hf₁s_eq, hf₂s_eq,
            inhomogQuad_linear_comb (-d₂) d₁ A₁ A₂ a b (a₀ - α) (b₀ - β),
            hA₁_zero, hA₂_zero]
          simp only [smul_zero, add_zero]
        have hset_rot :
            {x : Fin n → ℝ |
              -d₂ * (inhomogQuad A₁ a a₀ x - α) + d₁ * (inhomogQuad A₂ b b₀ x - β) = 0} =
              {x : Fin n → ℝ |
                inhomogQuad 0 (-d₂ • a + d₁ • b) (-d₂ * (a₀ - α) + d₁ * (b₀ - β)) x = 0} := by
          ext x
          simp only [mem_ofPred_eq]
          change -d₂ * f₁s x + d₁ * f₂s x = 0 ↔ _
          rw [congrFun hrot_aff x]
        rw [hcomb_aff, hset_rot] at hsep_comb
        exact not_separatesSet_affine_zero _ _ _ _ hsep_comb
      · by_cases hd₁ : d₁ = 0
        · have hd₂_ne : d₂ ≠ 0 := by
            intro hd₂; apply hd; rw [hd₁, hd₂]; ring
          have hc₂_eq : c₂ = d₂ := by rw [hc₂_def, hd₁]; ring
          have hc₂_ne : c₂ ≠ 0 := hc₂_eq ▸ hd₂_ne
          have hrot_set :
              {x : Fin n → ℝ | -d₂ * f₁s x + d₁ * f₂s x = 0} =
                {x : Fin n → ℝ | f₁s x = 0} := by
            ext x; simp [hd₁, mul_eq_zero, hd₂_ne]
          rw [hrot_set] at hsep_comb
          have hsep_f₂ : SeparatesSet f₂s {x : Fin n → ℝ | f₁s x = 0} := by
            have h1 := separatesSet_linear_comb_zero hsep_comb
              (η := -c₁) (θ := 1) (σ := 1) one_ne_zero one_ne_zero
            have hfun :
                (fun x : Fin n → ℝ ↦
                  -c₁ * f₁s x + 1 * (c₁ * f₁s x + c₂ * f₂s x)) = fun x ↦ c₂ * f₂s x := by
              ext x; ring
            have hset1 : {x : Fin n → ℝ | 1 * f₁s x = 0} = {x | f₁s x = 0} := by
              ext x; simp
            rw [hfun, hset1] at h1
            exact (separatesSet_const_mul_left hc₂_ne).mp h1
          exact Or.inl hsep_f₂
        · have hsep_f₁ :
              SeparatesSet f₁s {x : Fin n → ℝ | -d₂ * f₁s x + d₁ * f₂s x = 0} := by
            have hdet : d₁ ^ 2 + d₂ ^ 2 ≠ 0 := hd
            have hcoeff : d₁ / (d₁ ^ 2 + d₂ ^ 2) ≠ 0 := div_ne_zero hd₁ hdet
            have h1 := separatesSet_linear_comb_zero hsep_comb
              (η := -c₂ / (d₁ ^ 2 + d₂ ^ 2)) (θ := d₁ / (d₁ ^ 2 + d₂ ^ 2)) (σ := 1)
              hcoeff one_ne_zero
            have hfun :
                (fun x : Fin n → ℝ ↦
                  (-c₂ / (d₁ ^ 2 + d₂ ^ 2)) * (-d₂ * f₁s x + d₁ * f₂s x) +
                    (d₁ / (d₁ ^ 2 + d₂ ^ 2)) * (c₁ * f₁s x + c₂ * f₂s x)) = f₁s := by
              ext x
              rw [hc₁_def, hc₂_def]
              field_simp [hdet]
              ring
            have hset1 :
                {x : Fin n → ℝ | 1 * (-d₂ * f₁s x + d₁ * f₂s x) = 0} =
                  {x | -d₂ * f₁s x + d₁ * f₂s x = 0} := by
              ext x; simp
            rwa [hfun, hset1] at h1
          let A_rot : Matrix (Fin n) (Fin n) ℝ := -d₂ • A₁ + d₁ • A₂
          let a_rot : Fin n → ℝ := -d₂ • a + d₁ • b
          let c_rot : ℝ := -d₂ * (a₀ - α) + d₁ * (b₀ - β)
          have hA_rot_symm : A_rot.IsSymm := (hA₁.smul (-d₂)).add (hA₂.smul d₁)
          have hrot_quad :
              (fun x : Fin n → ℝ ↦ -d₂ * f₁s x + d₁ * f₂s x) =
                inhomogQuad A_rot a_rot c_rot := by
            rw [hf₁s_eq, hf₂s_eq]
            exact inhomogQuad_linear_comb (-d₂) d₁ A₁ A₂ a b (a₀ - α) (b₀ - β)
          have hset_rot_quad :
              {x : Fin n → ℝ | -d₂ * f₁s x + d₁ * f₂s x = 0} =
                {x : Fin n → ℝ | inhomogQuad A_rot a_rot c_rot x = 0} := by
            ext x
            simp only [mem_ofPred_eq]
            rw [congrFun hrot_quad x]
          have hA_rot_eq : A_rot = ((d₁ ^ 2 + d₂ ^ 2) / c₁) • A₂ := by
            ext i j
            have hij := congrFun (congrFun hA₁_eq i) j
            have hnum : c₁ * A_rot i j = (d₁ ^ 2 + d₂ ^ 2) * A₂ i j := by
              dsimp only [A_rot]
              simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
              have hc₁_mul : c₁ * A₁ i j = -c₂ * A₂ i j := by
                rw [hij]
                field_simp [hc₁]
              calc c₁ * (-d₂ * A₁ i j + d₁ * A₂ i j)
                  = -d₂ * (c₁ * A₁ i j) + c₁ * d₁ * A₂ i j := by ring
                _ = -d₂ * (-c₂ * A₂ i j) + c₁ * d₁ * A₂ i j := by rw [hc₁_mul]
                _ = (d₂ * c₂ + c₁ * d₁) * A₂ i j := by ring
                _ = (d₁ ^ 2 + d₂ ^ 2) * A₂ i j := by rw [hc₁_def, hc₂_def]; ring
            simp only [Matrix.smul_apply, smul_eq_mul]
            calc A_rot i j = (c₁ * A_rot i j) / c₁ := by field_simp [hc₁]
              _ = ((d₁ ^ 2 + d₂ ^ 2) * A₂ i j) / c₁ := by rw [hnum]
              _ = (d₁ ^ 2 + d₂ ^ 2) / c₁ * A₂ i j := by ring
          have hA_rot_ne : A_rot ≠ 0 := by
            rw [hA_rot_eq]
            intro h0
            rcases smul_eq_zero.mp h0 with hsc | hmat
            · exact div_ne_zero hd hc₁ hsc
            · exact hA₂_zero hmat
          by_cases hA₁_zero : A₁ = 0
          · rw [hset_rot_quad, hf₁s_eq, hA₁_zero] at hsep_f₁
            have htrans :=
              separatesSet_zero_transfer_of_affine_comb hA_rot_symm
                (cF := 1 / d₁) (cH := d₂ / d₁) (div_ne_zero one_ne_zero hd₁) hsep_f₁
            have hf₂_back :
                {x : Fin n → ℝ |
                  (1 / d₁) * inhomogQuad A_rot a_rot c_rot x +
                    (d₂ / d₁) * inhomogQuad 0 a (a₀ - α) x = 0} =
                  {x : Fin n → ℝ | f₂s x = 0} := by
              ext x
              simp only [mem_ofPred_eq]
              rw [← congrFun hrot_quad x]
              have hf₁_x : inhomogQuad 0 a (a₀ - α) x = f₁s x := by
                rw [hf₁s_eq, hA₁_zero]
              rw [hf₁_x]
              have hcomb_id :
                  (1 / d₁) * (-d₂ * f₁s x + d₁ * f₂s x) + (d₂ / d₁) * f₁s x = f₂s x := by
                field_simp [hd₁]
                ring
              rw [hcomb_id]
            rw [hf₂_back, ← hA₁_zero, ← hf₁s_eq] at htrans
            exact Or.inr htrans
          · rw [hset_rot_quad, hf₁s_eq] at hsep_f₁
            have hsymm :=
              separatesSet_zero_symm_of_ne_zero hA_rot_symm hA₁ hA₁_zero
                a_rot a c_rot (a₀ - α) hsep_f₁
            rw [← hrot_quad, ← hf₁s_eq] at hsymm
            have hsep_f₂ :=
              separatesSet_linear_comb_zero hsymm (η := d₂) (θ := 1) (σ := 1)
                one_ne_zero one_ne_zero
            have hfun :
                (fun x : Fin n → ℝ ↦ d₂ * f₁s x + 1 * (-d₂ * f₁s x + d₁ * f₂s x)) =
                  fun x ↦ d₁ * f₂s x := by
              ext x; ring
            have hset1 : {x : Fin n → ℝ | 1 * f₁s x = 0} = {x | f₁s x = 0} := by
              ext x; simp
            rw [hfun, hset1] at hsep_f₂
            exact Or.inl ((separatesSet_const_mul_left hd₁).mp hsep_f₂)
  · rintro ⟨α, β, hor⟩
    exact not_convex_jointQuadRange_of_separatesSet_or hor

/-! ### $\mathcal{S}$-Procedure for Two Linearly Independent Quadrics -/

/-- **Theorem** ($\mathcal{S}$-procedure for two linearly independent quadrics):
Suppose `{A₁, A₂}` is linearly independent over `ℝ` and `γ : ℝ`. Then
`∀ x z, f₁(x) - z₀ = 0 ∧ f₂(x) - z₁ = 0 → z₀² + z₁² - γ ≥ 0` holds if and only if there exist
multipliers `α, β : ℝ` such that
`z₀² + z₁² - γ + α (f₁(x) - z₀) + β (f₂(x) - z₁) ≥ 0` for all `(x, z) ∈ ℝⁿ × ℝ²`. -/
theorem sProcedure_two_quad_eq_iff {n : ℕ}
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℝ} (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hli : LinearIndependent ℝ ![A₁, A₂]) (a b : Fin n → ℝ) (a₀ b₀ γ : ℝ) :
    (∀ (x : Fin n → ℝ) (z : Fin 2 → ℝ),
      inhomogQuad A₁ a a₀ x - z 0 = 0 → inhomogQuad A₂ b b₀ x - z 1 = 0 →
      0 ≤ (z 0) ^ 2 + (z 1) ^ 2 - γ) ↔
      ∃ α β : ℝ, ∀ (x : Fin n → ℝ) (z : Fin 2 → ℝ),
        0 ≤ (z 0) ^ 2 + (z 1) ^ 2 - γ +
          α * (inhomogQuad A₁ a a₀ x - z 0) +
          β * (inhomogQuad A₂ b b₀ x - z 1) := by
  constructor
  · intro hG1
    by_cases hγ : γ ≤ 0
    · refine ⟨0, 0, fun x z ↦ ?_⟩
      nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    · push Not at hγ
      let R : Set (Fin 2 → ℝ) :=
        Set.range fun x : Fin n → ℝ ↦ ![inhomogQuad A₁ a a₀ x, inhomogQuad A₂ b b₀ x]
      let D : Set (Fin 2 → ℝ) :=
        {z : Fin 2 → ℝ | (z 0) ^ 2 + (z 1) ^ 2 < γ}
      have hR_conv : Convex ℝ R :=
        convex_jointQuadRange_of_linearIndependent hA₁ hA₂ hli a b a₀ b₀
      have hD_open : IsOpen D :=
        isOpen_lt (by continuity) continuous_const
      have hD_conv : Convex ℝ D := by
        intro z hz w hw t₁ t₂ ht₁ ht₂ ht
        simp only [D, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hz hw ⊢
        have hident :
            (t₁ * z 0 + t₂ * w 0) ^ 2 + (t₁ * z 1 + t₂ * w 1) ^ 2 =
              (t₁ + t₂) * (t₁ * ((z 0) ^ 2 + (z 1) ^ 2) + t₂ * ((w 0) ^ 2 + (w 1) ^ 2)) -
                t₁ * t₂ * ((z 0 - w 0) ^ 2 + (z 1 - w 1) ^ 2) := by
          ring
        have hquad_nonneg : 0 ≤ t₁ * t₂ * ((z 0 - w 0) ^ 2 + (z 1 - w 1) ^ 2) := by
          positivity
        rw [hident, ht, one_mul]
        rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
        · simp only [zero_mul, zero_add] at ht ⊢
          rw [ht, one_mul]
          linarith
        · rcases eq_or_lt_of_le ht₂ with rfl | ht₂_pos
          · simp only [mul_zero, add_zero] at ht ⊢
            rw [ht, one_mul]
            linarith
          · have h1 : t₁ * ((z 0) ^ 2 + (z 1) ^ 2) < t₁ * γ :=
              mul_lt_mul_of_pos_left hz ht₁_pos
            have h2 : t₂ * ((w 0) ^ 2 + (w 1) ^ 2) < t₂ * γ :=
              mul_lt_mul_of_pos_left hw ht₂_pos
            have hsumγ : t₁ * γ + t₂ * γ = γ := by linear_combination γ * ht
            linarith
      have hdisj : Disjoint D R := by
        rw [Set.disjoint_left]
        intro z hzD hzR
        obtain ⟨x, hxR⟩ := hzR
        have hz0 : inhomogQuad A₁ a a₀ x - z 0 = 0 := by
          have h := congrFun hxR 0
          simp only [cons_val_zero] at h
          linarith
        have hz1 : inhomogQuad A₂ b b₀ x - z 1 = 0 := by
          have h := congrFun hxR 1
          simp only [cons_val_one, cons_val_fin_one] at h
          linarith
        have hge := hG1 x z hz0 hz1
        simp only [D, mem_ofPred_eq] at hzD
        linarith
      obtain ⟨L, u, hLD, hRu⟩ := geometric_hahn_banach_open hD_conv hD_open hR_conv hdisj
      let αbar : ℝ := -L ![1, 0]
      let βbar : ℝ := -L ![0, 1]
      let γbar : ℝ := u
      have hL_apply : ∀ z : Fin 2 → ℝ, L z = -(αbar * z 0 + βbar * z 1) := by
        intro z
        have hz_eq : z = z 0 • (![1, 0] : Fin 2 → ℝ) + z 1 • (![0, 1] : Fin 2 → ℝ) := by
          ext i
          fin_cases i <;> simp
        conv_lhs => rw [hz_eq]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        dsimp [αbar, βbar]
        ring
      have h0_mem_D : (0 : Fin 2 → ℝ) ∈ D := by
        simp only [D, mem_ofPred_eq, Pi.zero_apply]
        linarith
      have hu_pos : 0 < u := by
        have h0 := hLD 0 h0_mem_D
        simpa only [map_zero] using h0
      let b_lin : Fin 2 → ℝ := (1 / 2 : ℝ) • ![αbar, βbar]
      have hlin_eval : ∀ z : Fin 2 → ℝ,
          inhomogQuad 0 b_lin γbar z = αbar * z 0 + βbar * z 1 + γbar := by
        intro z
        simp only [inhomogQuad_apply, zero_mulVec, b_lin,
          dotProduct, Fin.sum_univ_two, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
          cons_val_zero, cons_val_one, cons_val_fin_one]
        ring
      have hquad_eval : ∀ z : Fin 2 → ℝ,
          inhomogQuad (-(1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 γ z =
            -((z 0) ^ 2 + (z 1) ^ 2 - γ) := by
        intro z
        simp only [inhomogQuad_apply, neg_mulVec, one_mulVec, dotProduct, Fin.sum_univ_two,
          Pi.neg_apply, Pi.zero_apply]
        ring
      have hR0_le : αbar * inhomogQuad A₁ a a₀ 0 + βbar * inhomogQuad A₂ b b₀ 0 + γbar ≤ 0 := by
        have hux := hRu ![inhomogQuad A₁ a a₀ 0, inhomogQuad A₂ b b₀ 0] ⟨0, rfl⟩
        rw [hL_apply] at hux
        simp only [cons_val_zero, cons_val_one, cons_val_fin_one] at hux
        dsimp [γbar]
        linarith
      have hnorm_pos : 0 < αbar ^ 2 + βbar ^ 2 := by
        have hne : αbar ≠ 0 ∨ βbar ≠ 0 := by
          by_contra h0
          push Not at h0
          dsimp [γbar] at hR0_le
          rw [h0.1, h0.2] at hR0_le
          linarith
        rcases hne with h1 | h2
        · have : 0 < αbar ^ 2 := sq_pos_of_ne_zero h1
          positivity
        · have : 0 < βbar ^ 2 := sq_pos_of_ne_zero h2
          positivity
      have hSlater : ∃ z₀ : Fin 2 → ℝ, inhomogQuad 0 b_lin γbar z₀ < 0 := by
        refine ⟨((-γbar - 1) / (αbar ^ 2 + βbar ^ 2)) • ![αbar, βbar], ?_⟩
        rw [hlin_eval]
        simp only [Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one, cons_val_fin_one]
        have hmul :
            αbar * (((-γbar - 1) / (αbar ^ 2 + βbar ^ 2)) * αbar) +
              βbar * (((-γbar - 1) / (αbar ^ 2 + βbar ^ 2)) * βbar) = -γbar - 1 := by
          calc
            αbar * (((-γbar - 1) / (αbar ^ 2 + βbar ^ 2)) * αbar) +
                βbar * (((-γbar - 1) / (αbar ^ 2 + βbar ^ 2)) * βbar)
              = ((-γbar - 1) / (αbar ^ 2 + βbar ^ 2)) * (αbar ^ 2 + βbar ^ 2) := by ring
            _ = -γbar - 1 := div_mul_cancel₀ (-γbar - 1) hnorm_pos.ne'
        linarith
      have himp : ∀ z : Fin 2 → ℝ,
          inhomogQuad 0 b_lin γbar z ≤ 0 →
            inhomogQuad (-(1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 γ z ≤ 0 := by
        intro z hz_le
        rw [hlin_eval] at hz_le
        rw [hquad_eval]
        have hz_not_D : z ∉ D := by
          intro hzD
          have hlt := hLD z hzD
          rw [hL_apply] at hlt
          dsimp [γbar] at hz_le
          linarith
        simp only [D, mem_ofPred_eq, not_lt] at hz_not_D
        linarith
      obtain ⟨t, ht_nn, ht_dom⟩ :=
        (sLemma_inhomog_iff isSymm_one.neg isSymm_zero hSlater).mp himp
      refine ⟨-t * αbar, -t * βbar, fun x z ↦ ?_⟩
      have hz_ineq := ht_dom z
      rw [hquad_eval, hlin_eval] at hz_ineq
      have hx_mem_R : ![inhomogQuad A₁ a a₀ x, inhomogQuad A₂ b b₀ x] ∈ R :=
        ⟨x, rfl⟩
      have hx_le : αbar * inhomogQuad A₁ a a₀ x + βbar * inhomogQuad A₂ b b₀ x + γbar ≤ 0 := by
        have hux := hRu _ hx_mem_R
        rw [hL_apply] at hux
        simp only [cons_val_zero, cons_val_one, cons_val_fin_one] at hux
        dsimp [γbar]
        linarith
      have htx_nonpos :
          t * (αbar * inhomogQuad A₁ a a₀ x + βbar * inhomogQuad A₂ b b₀ x + γbar) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ht_nn hx_le
      have hlin_id :
          ((z 0) ^ 2 + (z 1) ^ 2 - γ +
            (-t * αbar) * (inhomogQuad A₁ a a₀ x - z 0) +
            (-t * βbar) * (inhomogQuad A₂ b b₀ x - z 1)) +
          t * (αbar * inhomogQuad A₁ a a₀ x + βbar * inhomogQuad A₂ b b₀ x + γbar) =
            ((z 0) ^ 2 + (z 1) ^ 2 - γ) +
            t * (αbar * z 0 + βbar * z 1 + γbar) := by
        ring
      linarith
  · rintro ⟨α, β, hG2⟩ x z hz₁ hz₂
    have h := hG2 x z
    rw [hz₁, hz₂] at h
    linarith

end JointRangeConvexity

end Matrix
