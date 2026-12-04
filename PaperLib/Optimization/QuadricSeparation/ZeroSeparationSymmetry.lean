module

public import PaperLib.Optimization.QuadricSeparation.AffineSeparation

import Mathlib.Topology.Order.IntermediateValue

/-!
# Canonical Affine Zero-Level Separation and Separation Symmetry

This module establishes two core structural properties of zero-level separation for real
inhomogeneous quadratic forms `Matrix.inhomogQuad A a a₀ x = x ⬝ᵥ A *ᵥ x + 2 * (a ⬝ᵥ x) + a₀`
on `Fin n → ℝ` (Nguyen and Sheu 2020, Lemma 2.5 and Theorem 2.8):

- **Canonical affine zero-level separation (`Matrix.separatesSet_zero_of_isAffine_iff_canonical`,
  Nguyen–Sheu 2020, Lemma 2.5)**:
  When `g(x) = 2 b ⬝ᵥ x + b₀` is affine, `{g = 0}` separates `{f = 0}` if and only if in a
  common affine coordinate system `s * f` (`s ∈ {1, -1}`) has the single-negative-axis normal
  form `-y₀² + ∑_{1 ≤ i < m} yᵢ² + θ` with `θ > 0`, `g` has the affine form
  `∑_{i < m} βᵢ yᵢ + β₀` with `β₀ ≠ 0` (meaning the coefficient of `y₀` is nonzero), and
  `s * f > 0` holds everywhere on `{g = 0}`.
- **Symmetry of zero-level separation (`Matrix.separatesSet_zero_symm_of_ne_zero`,
  Nguyen–Sheu 2020, Theorem 2.8)**:
  For two nonzero quadratic forms `f` and `g` (`A ≠ 0` and `B ≠ 0`), `{g = 0}` separates `{f = 0}`
  implies `{f = 0}` separates `{g = 0}`.

## Main declarations

- `Matrix.separatesSet_zero_of_isAffine_iff_canonical`: canonical affine-coordinate
  characterization for an affine hyperplane separating a quadric zero-locus.
- `Matrix.separatesSet_zero_symm_of_ne_zero`: symmetry of zero-level separation for pairs of
  nonzero quadratic forms.
-/

public section

open Set PaperLib.Optimization.QuadricSeparation
open scoped BigOperators Matrix

namespace Matrix

/-! ### Canonical Characterization of Affine Zero-Level Separation -/

section AffineZeroCanonical

private lemma separatesSet_zero_of_isAffine_implies_lt_zero {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {a b : Fin n → ℝ} {a₀ b₀ : ℝ}
    (hsep : SeparatesSet (inhomogQuad 0 b b₀) {x : Fin n → ℝ | inhomogQuad A a a₀ x = 0}) :
    SeparatesSet (inhomogQuad 0 b b₀) {x : Fin n → ℝ | inhomogQuad A a a₀ x < 0} ∨
      SeparatesSet (inhomogQuad 0 b b₀) {x : Fin n → ℝ | inhomogQuad (-A) (-a) (-a₀) x < 0} := by
  let f : (Fin n → ℝ) → ℝ := inhomogQuad A a a₀
  let g : (Fin n → ℝ) → ℝ := inhomogQuad 0 b b₀
  have hg_aff : ∀ x : Fin n → ℝ, g x = 2 * (b ⬝ᵥ x) + b₀ := fun x ↦ by
    simp only [g, inhomogQuad_apply, zero_mulVec, dotProduct_zero, zero_add]
  obtain ⟨hdisj, u, hu_mem, v, hv_mem, huv⟩ := separatesSet_iff_exists_mul_neg.mp hsep
  have hgu_ne : g u ≠ 0 := fun h0 ↦ Set.disjoint_left.mp hdisj hu_mem h0
  have hgv_ne : g v ≠ 0 := fun h0 ↦ Set.disjoint_left.mp hdisj hv_mem h0
  obtain ⟨x_neg, hx_neg_f, hx_neg_g, x_pos, hx_pos_f, hx_pos_g⟩ :
      ∃ x_neg, f x_neg = 0 ∧ g x_neg < 0 ∧ ∃ x_pos, f x_pos = 0 ∧ 0 < g x_pos := by
    rcases lt_or_gt_of_ne hgu_ne with hgu_lt | hgu_gt
    · have hgv_gt : 0 < g v := by
        by_contra hnot; push Not at hnot
        have := mul_nonneg_of_nonpos_of_nonpos hgu_lt.le hnot
        linarith
      exact ⟨u, hu_mem, hgu_lt, v, hv_mem, hgv_gt⟩
    · have hgv_lt : g v < 0 := by
        by_contra hnot; push Not at hnot
        have := mul_nonneg hgu_gt.le hnot
        linarith
      exact ⟨v, hv_mem, hgv_lt, u, hu_mem, hgu_gt⟩
  have hg_slater : HasTwoSideSlater g :=
    hasTwoSideSlater_iff.mpr ⟨⟨x_neg, hx_neg_g⟩, ⟨x_pos, hx_pos_g⟩⟩
  have hg_line : ∀ (x y : Fin n → ℝ) (t : ℝ),
      g ((1 - t) • x + t • y) = (1 - t) * g x + t * g y := by
    intro x y t
    simp only [hg_aff, dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  let t₀ : ℝ := -g x_neg / (g x_pos - g x_neg)
  let z₀ : Fin n → ℝ := (1 - t₀) • x_neg + t₀ • x_pos
  have hgz₀ : g z₀ = 0 := by
    have hden : g x_pos - g x_neg ≠ 0 := by linarith
    rw [hg_line]
    dsimp [t₀]
    field_simp
    ring
  have hfz₀_ne : f z₀ ≠ 0 := fun h0 ↦ Set.disjoint_left.mp hdisj h0 hgz₀
  have hconst_sign_on_g : ∀ z : Fin n → ℝ, g z = 0 → 0 < f z * f z₀ := by
    intro z hgz
    have hfz_ne : f z ≠ 0 := fun h0 ↦ Set.disjoint_left.mp hdisj h0 hgz
    by_contra hnot; push Not at hnot
    have hprod_neg : f z * f z₀ < 0 := lt_of_le_of_ne hnot (mul_ne_zero hfz_ne hfz₀_ne)
    let γ : ℝ → Fin n → ℝ := fun t ↦ (1 - t) • z + t • z₀
    have hγ_g : ∀ t : ℝ, g (γ t) = 0 := fun t ↦ by
      rw [hg_line, hgz, hgz₀]; ring
    have hcont : ContinuousOn (f ∘ γ) (Icc 0 1) :=
      (continuous_inhomogQuad'.comp
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))).continuousOn
    obtain ⟨t, _, hft⟩ : ∃ t ∈ Icc (0 : ℝ) 1, (f ∘ γ) t = 0 := by
      rcases lt_or_gt_of_ne hfz_ne with hfz_lt | hfz_gt
      · have hfz₀_gt : 0 < f z₀ := by
          by_contra hle; push Not at hle
          have := mul_nonneg_of_nonpos_of_nonpos hfz_lt.le hle
          linarith
        have h0_mem : (0 : ℝ) ∈ Icc ((f ∘ γ) 0) ((f ∘ γ) 1) := by
          simp only [Function.comp_apply, γ, sub_zero, zero_smul, one_smul, add_zero, sub_self,
            zero_add, mem_Icc]
          exact ⟨hfz_lt.le, hfz₀_gt.le⟩
        exact intermediate_value_Icc zero_le_one hcont h0_mem
      · have hfz₀_lt : f z₀ < 0 := by
          by_contra hge; push Not at hge
          have := mul_nonneg hfz_gt.le hge
          linarith
        have h0_mem : (0 : ℝ) ∈ Icc ((f ∘ γ) 1) ((f ∘ γ) 0) := by
          simp only [Function.comp_apply, γ, sub_zero, zero_smul, one_smul, add_zero, sub_self,
            zero_add, mem_Icc]
          exact ⟨hfz₀_lt.le, hfz_gt.le⟩
        exact intermediate_value_Icc' zero_le_one hcont h0_mem
    exact Set.disjoint_left.mp hdisj hft (hγ_g t)
  rcases lt_or_gt_of_ne hfz₀_ne with hfz₀_lt | hfz₀_gt
  · right
    refine (sLemma_equality_sep_iff hA.neg isSymm_zero hg_slater).mp ⟨?_, ?_⟩
    · intro z hgz
      have hprod := hconst_sign_on_g z hgz
      have hfz_neg : f z < 0 := by
        by_contra hge; push Not at hge
        have := mul_nonpos_of_nonneg_of_nonpos hge hfz₀_lt.le
        linarith
      dsimp [f] at hfz_neg
      simp only [inhomogQuad_apply, neg_mulVec, dotProduct_neg, neg_dotProduct] at hfz_neg ⊢
      linarith
    · rintro ⟨lam, hlam⟩
      have h1 : inhomogQuad (-A) (-a) (-a₀) x_neg + lam * g x_neg ≥ 0 := hlam x_neg
      have h2 : inhomogQuad (-A) (-a) (-a₀) x_pos + lam * g x_pos ≥ 0 := hlam x_pos
      have hx_neg_nf : inhomogQuad (-A) (-a) (-a₀) x_neg = 0 := by
        have hfx : f x_neg = 0 := hx_neg_f
        simp only [f, inhomogQuad_apply, neg_mulVec, dotProduct_neg, neg_dotProduct] at hfx ⊢
        linarith
      have hx_pos_nf : inhomogQuad (-A) (-a) (-a₀) x_pos = 0 := by
        have hfx : f x_pos = 0 := hx_pos_f
        simp only [f, inhomogQuad_apply, neg_mulVec, dotProduct_neg, neg_dotProduct] at hfx ⊢
        linarith
      rw [hx_neg_nf, zero_add] at h1
      rw [hx_pos_nf, zero_add] at h2
      have hlam0 : lam = 0 := by
        rcases lt_trichotomy lam 0 with hlt | rfl | hgt
        · have := mul_neg_of_neg_of_pos hlt hx_pos_g; linarith
        · rfl
        · have := mul_neg_of_pos_of_neg hgt hx_neg_g; linarith
      have hnf_nonneg : ∀ x : Fin n → ℝ, 0 ≤ inhomogQuad (-A) (-a) (-a₀) x := fun x ↦ by
        have := hlam x; rw [hlam0, zero_mul, add_zero] at this; exact this
      have hmin_neg : IsLocalMin (inhomogQuad (-A) (-a) (-a₀)) x_neg := by
        refine Filter.Eventually.of_forall fun x ↦ ?_
        rw [hx_neg_nf]; exact hnf_nonneg x
      have hmin_pos : IsLocalMin (inhomogQuad (-A) (-a) (-a₀)) x_pos := by
        refine Filter.Eventually.of_forall fun x ↦ ?_
        rw [hx_pos_nf]; exact hnf_nonneg x
      obtain ⟨_, hgrad_neg, _⟩ :=
        posSemidef_and_mulVec_add_eq_zero_of_isLocalMin_inhomogQuad hA.neg hmin_neg
      obtain ⟨_, hgrad_pos, _⟩ :=
        posSemidef_and_mulVec_add_eq_zero_of_isLocalMin_inhomogQuad hA.neg hmin_pos
      have hgrad_z₀ : (-A) *ᵥ z₀ + (-a) = 0 := by
        have hlin : (-A) *ᵥ z₀ + (-a) =
            (1 - t₀) • ((-A) *ᵥ x_neg + (-a)) + t₀ • ((-A) *ᵥ x_pos + (-a)) := by
          dsimp [z₀]
          rw [mulVec_add, mulVec_smul, mulVec_smul]
          ext i; simp; ring
        rw [hlin, hgrad_neg, hgrad_pos, smul_zero, smul_zero, add_zero]
      have hnf_z₀ : inhomogQuad (-A) (-a) (-a₀) z₀ = 0 := by
        have hident : inhomogQuad (-A) (-a) (-a₀) z₀ =
            inhomogQuad (-A) (-a) (-a₀) x_neg +
              (z₀ - x_neg) ⬝ᵥ ((-A) *ᵥ z₀ + (-a)) +
              (z₀ - x_neg) ⬝ᵥ ((-A) *ᵥ x_neg + (-a)) := by
          simp only [inhomogQuad_apply, neg_mulVec, sub_dotProduct, dotProduct_add, dotProduct_neg,
            neg_dotProduct]
          have hsym : z₀ ⬝ᵥ A *ᵥ x_neg = x_neg ⬝ᵥ A *ᵥ z₀ := by
            rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hA.eq]
          rw [dotProduct_comm a z₀, dotProduct_comm a x_neg, hsym]
          ring
        rw [hident, hx_neg_nf, hgrad_z₀, hgrad_neg, dotProduct_zero,
          add_zero, add_zero]
      have hfz₀ : f z₀ = 0 := by
        simp only [f, inhomogQuad_apply, neg_mulVec, dotProduct_neg, neg_dotProduct] at hnf_z₀ ⊢
        linarith
      exact hfz₀_ne hfz₀
  · left
    refine (sLemma_equality_sep_iff hA isSymm_zero hg_slater).mp ⟨?_, ?_⟩
    · intro z hgz
      have hprod := hconst_sign_on_g z hgz
      have hfz_pos : 0 < f z := by
        by_contra hle; push Not at hle
        have := mul_nonpos_of_nonpos_of_nonneg hle hfz₀_gt.le
        linarith
      exact hfz_pos.le
    · rintro ⟨lam, hlam⟩
      have h1 : f x_neg + lam * g x_neg ≥ 0 := hlam x_neg
      have h2 : f x_pos + lam * g x_pos ≥ 0 := hlam x_pos
      rw [hx_neg_f, zero_add] at h1
      rw [hx_pos_f, zero_add] at h2
      have hlam0 : lam = 0 := by
        rcases lt_trichotomy lam 0 with hlt | rfl | hgt
        · have := mul_neg_of_neg_of_pos hlt hx_pos_g; linarith
        · rfl
        · have := mul_neg_of_pos_of_neg hgt hx_neg_g; linarith
      have hf_nonneg : ∀ x : Fin n → ℝ, 0 ≤ f x := fun x ↦ by
        have := hlam x; rw [hlam0, zero_mul, add_zero] at this; exact this
      have hmin_neg : IsLocalMin f x_neg := by
        refine Filter.Eventually.of_forall fun x ↦ ?_
        rw [hx_neg_f]; exact hf_nonneg x
      have hmin_pos : IsLocalMin f x_pos := by
        refine Filter.Eventually.of_forall fun x ↦ ?_
        rw [hx_pos_f]; exact hf_nonneg x
      obtain ⟨_, hgrad_neg, _⟩ :=
        posSemidef_and_mulVec_add_eq_zero_of_isLocalMin_inhomogQuad hA hmin_neg
      obtain ⟨_, hgrad_pos, _⟩ :=
        posSemidef_and_mulVec_add_eq_zero_of_isLocalMin_inhomogQuad hA hmin_pos
      have hgrad_z₀ : A *ᵥ z₀ + a = 0 := by
        have hlin : A *ᵥ z₀ + a =
            (1 - t₀) • (A *ᵥ x_neg + a) + t₀ • (A *ᵥ x_pos + a) := by
          dsimp [z₀]
          rw [mulVec_add, mulVec_smul, mulVec_smul]
          ext i; simp; ring
        rw [hlin, hgrad_neg, hgrad_pos, smul_zero, smul_zero, add_zero]
      have hfz₀ : f z₀ = 0 := by
        have hident : f z₀ =
            f x_neg + (z₀ - x_neg) ⬝ᵥ (A *ᵥ z₀ + a) +
              (z₀ - x_neg) ⬝ᵥ (A *ᵥ x_neg + a) := by
          simp only [f, inhomogQuad_apply, sub_dotProduct, dotProduct_add]
          have hsym : z₀ ⬝ᵥ A *ᵥ x_neg = x_neg ⬝ᵥ A *ᵥ z₀ := by
            rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hA.eq]
          rw [dotProduct_comm a z₀, dotProduct_comm a x_neg, hsym]
          ring
        rw [hident, hx_neg_f, hgrad_z₀, hgrad_neg, dotProduct_zero,
          add_zero, add_zero]
      exact hfz₀_ne hfz₀

/-- **Theorem 5** (Nguyen and Sheu 2020, Lemma 2.5): When `g(x) = 2 b ⬝ᵥ x + b₀` is affine,
`{g = 0}` separates `{f = 0}` if and only if in a common affine coordinate system `s * f`
(`s ∈ {1, -1}`) has the single-negative-axis normal form `-y₀² + ∑_{1 ≤ i < m} yᵢ² + θ`
with `θ > 0`, `g` has the affine form `∑_{i < m} βᵢ yᵢ + β₀` with `β₀ ≠ 0`, and `s * f > 0`
on `{g = 0}`. -/
theorem separatesSet_zero_of_isAffine_iff_canonical {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (a b : Fin n → ℝ) (a₀ b₀ : ℝ) :
    SeparatesSet (inhomogQuad 0 b b₀) {x : Fin n → ℝ | inhomogQuad A a a₀ x = 0} ↔
      ∃ (s : ℝ) (e : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (m : ℕ) (θ : ℝ)
        (hm1 : 1 ≤ m) (hmn : m ≤ n) (β : Fin n → ℝ) (β₀ : ℝ),
        (s = 1 ∨ s = -1) ∧
        0 < θ ∧
        β ⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_trans hm1 hmn)⟩ ≠ 0 ∧
        (∀ j : Fin n, m ≤ j.val → β j = 0) ∧
        (∀ y : Fin n → ℝ, s * inhomogQuad A a a₀ (e y) = signedDiagQuad 1 m θ y) ∧
        (∀ y : Fin n → ℝ, inhomogQuad 0 b b₀ (e y) = (∑ i : Fin n, β i * y i) + β₀) ∧
        (∀ y : Fin n → ℝ, (∑ i : Fin n, β i * y i) + β₀ = 0 →
          0 < signedDiagQuad 1 m θ y) := by
  constructor
  · intro hsep
    obtain ⟨hdisj, _, _, _, _, _⟩ := separatesSet_iff_exists_mul_neg.mp hsep
    have h_or := separatesSet_zero_of_isAffine_implies_lt_zero hA hsep
    have finish_branch : ∀ (s : ℝ) (hs : s = 1 ∨ s = -1),
        (∀ x : Fin n → ℝ, inhomogQuad (s • A) (s • a) (s * a₀) x =
          s * inhomogQuad A a a₀ x) →
        SeparatesSet (inhomogQuad 0 b b₀)
          {x : Fin n → ℝ | inhomogQuad (s • A) (s • a) (s * a₀) x < 0} →
        ∃ (s' : ℝ) (e : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (m : ℕ) (θ : ℝ)
          (hm1 : 1 ≤ m) (hmn : m ≤ n) (β : Fin n → ℝ) (β₀ : ℝ),
          (s' = 1 ∨ s' = -1) ∧
          0 < θ ∧
          β ⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_trans hm1 hmn)⟩ ≠ 0 ∧
          (∀ j : Fin n, m ≤ j.val → β j = 0) ∧
          (∀ y : Fin n → ℝ, s' * inhomogQuad A a a₀ (e y) = signedDiagQuad 1 m θ y) ∧
          (∀ y : Fin n → ℝ, inhomogQuad 0 b b₀ (e y) = (∑ i : Fin n, β i * y i) + β₀) ∧
          (∀ y : Fin n → ℝ, (∑ i : Fin n, β i * y i) + β₀ = 0 →
            0 < signedDiagQuad 1 m θ y) := by
      intro s hs hsf_eq hsep_lt
      have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
      obtain ⟨e, m, θ, β, β₀, hm1, hmn, hθ_nn, hf_can, hβ0, hβ_tail, hg_can, hnonneg⟩ :=
        (separatesSet_lt_zero_iff_canonical (hA.smul s) isSymm_zero
          (s • a) b (s * a₀) b₀).mp hsep_lt
      have hpos : ∀ y : Fin n → ℝ, (∑ i : Fin n, β i * y i) + β₀ = 0 →
          0 < signedDiagQuad 1 m θ y := by
        intro y hy
        have hfy : s * inhomogQuad A a a₀ (e y) = signedDiagQuad 1 m θ y := by
          have h := congrFun hf_can y
          simp only [Function.comp_apply, hsf_eq (e y)] at h
          exact h
        have hgy : (inhomogQuad 0 b b₀ ∘ e) y = 0 := by
          rw [hg_can y, hy]
        have hge := hnonneg y hgy
        rw [congrFun hf_can y] at hge
        have hne : signedDiagQuad 1 m θ y ≠ 0 := by
          intro h0
          rw [← hfy, mul_eq_zero] at h0
          have hf0 : inhomogQuad A a a₀ (e y) = 0 := h0.resolve_left hs_ne
          have hg0 : inhomogQuad 0 b b₀ (e y) = 0 := hgy
          exact Set.disjoint_left.mp hdisj hf0 hg0
        exact lt_of_le_of_ne hge hne.symm
      let i₀ : Fin n := ⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_trans hm1 hmn)⟩
      let t_root : ℝ := -β₀ / β i₀
      let y_star : Fin n → ℝ := t_root • Pi.single i₀ 1
      have hy_star_g : (∑ i : Fin n, β i * y_star i) + β₀ = 0 := by
        have hsum : ∑ i : Fin n, β i * y_star i = β i₀ * t_root := by
          rw [Finset.sum_eq_single i₀]
          · simp [y_star]
          · intro j _ hj; simp [y_star, hj]
          · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
        rw [hsum]
        have hmul : β i₀ * t_root = -β₀ := mul_div_cancel₀ (-β₀) hβ0
        linarith
      have hθ_pos : 0 < θ := by
        have h1 := hpos y_star hy_star_g
        rw [signedDiagQuad_apply] at h1
        have hs1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < 1),
            (y_star i) ^ 2 = t_root ^ 2 := by
          rw [Finset.sum_eq_single i₀]
          · simp [y_star]
          · intro j hj hne
            exfalso; have := (Finset.mem_filter.mp hj).2; apply hne; ext; simp [i₀]; omega
          · intro hnot
            exact absurd
              (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, show i₀.val < 1 from Nat.zero_lt_one⟩)
              hnot
        have hs2 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m),
            (y_star i) ^ 2 = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hne : j ≠ i₀ := by
              intro hEq; subst hEq; have := (Finset.mem_filter.mp hj).2.1; simp [i₀] at this
            simp [y_star, hne]
        rw [hs1, hs2] at h1
        nlinarith [sq_nonneg t_root]
      exact ⟨s, e, m, θ, hm1, hmn, β, β₀, hs, hθ_pos, hβ0, hβ_tail,
        fun y ↦ by
          have h := congrFun hf_can y
          simp only [Function.comp_apply, hsf_eq (e y)] at h
          exact h, hg_can, hpos⟩
    rcases h_or with hlt1 | hlt2
    · refine finish_branch 1 (Or.inl rfl) (fun x ↦ ?_) (by simpa using hlt1)
      simp only [one_smul, one_mul]
    · refine finish_branch (-1) (Or.inr rfl) (fun x ↦ ?_) (by simpa using hlt2)
      simp only [inhomogQuad_apply, neg_smul, one_smul, neg_mulVec, dotProduct_neg,
        neg_dotProduct, neg_mul]
      ring
  · rintro ⟨s, e, m, θ, hm1, hmn, β, β₀, hs, hθ, hβ0, _, hf_can, hg_can, hpos⟩
    have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have hset_eq : {x : Fin n → ℝ | inhomogQuad A a a₀ x = 0} =
        {x : Fin n → ℝ | s * inhomogQuad A a a₀ x = 0} := by
      ext x; simp [mul_eq_zero, hs_ne]
    rw [hset_eq, ← separatesSet_affineEquiv_iff e]
    have hpre : e ⁻¹' {x : Fin n → ℝ | s * inhomogQuad A a a₀ x = 0} =
        {y : Fin n → ℝ | signedDiagQuad 1 m θ y = 0} := by
      ext y; simp only [mem_preimage, mem_ofPred_eq, hf_can y]
    rw [hpre]
    refine separatesSet_iff_exists_mul_neg.mpr ⟨?_, ?_⟩
    · rw [Set.disjoint_left]
      intro y hq hg0
      simp only [mem_ofPred_eq, Function.comp_apply, hg_can y] at hg0
      have := hpos y hg0
      simp only [mem_ofPred_eq] at hq
      linarith
    · let i₀ : Fin n := ⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_trans hm1 hmn)⟩
      let t_root : ℝ := -β₀ / β i₀
      let y_star : Fin n → ℝ := t_root • Pi.single i₀ 1
      have hy_star_g : (∑ i : Fin n, β i * y_star i) + β₀ = 0 := by
        have hsum : ∑ i : Fin n, β i * y_star i = β i₀ * t_root := by
          rw [Finset.sum_eq_single i₀]
          · simp [y_star]
          · intro j _ hj; simp [y_star, hj]
          · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
        rw [hsum]
        have hmul : β i₀ * t_root = -β₀ := mul_div_cancel₀ (-β₀) hβ0
        linarith
      have ht_sq : t_root ^ 2 < θ := by
        have h1 := hpos y_star hy_star_g
        rw [signedDiagQuad_apply] at h1
        have hs1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < 1),
            (y_star i) ^ 2 = t_root ^ 2 := by
          rw [Finset.sum_eq_single i₀]
          · simp [y_star]
          · intro j hj hne
            exfalso; have := (Finset.mem_filter.mp hj).2; apply hne; ext; simp [i₀]; omega
          · intro hnot
            exact absurd
              (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, show i₀.val < 1 from Nat.zero_lt_one⟩)
              hnot
        have hs2 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m),
            (y_star i) ^ 2 = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hne : j ≠ i₀ := by
              intro hEq; subst hEq; have := (Finset.mem_filter.mp hj).2.1; simp [i₀] at this
            simp [y_star, hne]
        rw [hs1, hs2] at h1
        linarith
      let r : ℝ := Real.sqrt θ
      have hr_sq : r ^ 2 = θ := Real.sq_sqrt hθ.le
      let u_neg : Fin n → ℝ := (-r) • Pi.single i₀ 1
      let u_pos : Fin n → ℝ := r • Pi.single i₀ 1
      have heval_axis : ∀ c : ℝ,
          signedDiagQuad 1 m θ (c • Pi.single i₀ 1) = -c ^ 2 + θ := by
        intro c
        rw [signedDiagQuad_apply]
        have hs1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < 1),
            ((c • Pi.single i₀ 1) i) ^ 2 = c ^ 2 := by
          rw [Finset.sum_eq_single i₀]
          · simp
          · intro j hj hne
            exfalso; have := (Finset.mem_filter.mp hj).2; apply hne; ext; simp [i₀]; omega
          · intro hnot
            exact absurd
              (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, show i₀.val < 1 from Nat.zero_lt_one⟩)
              hnot
        have hs2 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m),
            ((c • Pi.single i₀ 1) i) ^ 2 = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hne : j ≠ i₀ := by
              intro hEq; subst hEq; have := (Finset.mem_filter.mp hj).2.1; simp [i₀] at this
            simp [hne]
        rw [hs1, hs2]
        ring
      have hu_neg_mem : u_neg ∈ {y : Fin n → ℝ | signedDiagQuad 1 m θ y = 0} := by
        change signedDiagQuad 1 m θ ((-r) • Pi.single i₀ 1) = 0
        rw [heval_axis]; linarith [show (-r) ^ 2 = θ by nlinarith]
      have hu_pos_mem : u_pos ∈ {y : Fin n → ℝ | signedDiagQuad 1 m θ y = 0} := by
        change signedDiagQuad 1 m θ (r • Pi.single i₀ 1) = 0
        rw [heval_axis]; linarith
      have hg_axis : ∀ c : ℝ,
          (inhomogQuad 0 b b₀ ∘ e) (c • Pi.single i₀ 1) = β i₀ * (c - t_root) := by
        intro c
        simp only [Function.comp_apply, hg_can]
        have hsum : ∑ i : Fin n, β i * (c • Pi.single i₀ 1) i = β i₀ * c := by
          rw [Finset.sum_eq_single i₀]
          · simp
          · intro j _ hj; simp [hj]
          · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
        rw [hsum]
        have hmul : β i₀ * t_root = -β₀ := mul_div_cancel₀ (-β₀) hβ0
        linarith [show β i₀ * (c - t_root) = β i₀ * c - β i₀ * t_root by ring]
      refine ⟨u_neg, hu_neg_mem, u_pos, hu_pos_mem, ?_⟩
      rw [hg_axis (-r), hg_axis r]
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hθ
      have ht_bounds : -r < t_root ∧ t_root < r := by
        have habs : |t_root| < |r| := sq_lt_sq.mp (by rw [hr_sq]; exact ht_sq)
        rw [abs_of_pos hr_pos] at habs
        exact abs_lt.mp habs
      have hfactor_neg : (-r - t_root) * (r - t_root) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) (by linarith)
      have hβ_sq_pos : 0 < β i₀ ^ 2 := sq_pos_of_ne_zero hβ0
      calc (β i₀ * (-r - t_root)) * (β i₀ * (r - t_root))
        _ = β i₀ ^ 2 * ((-r - t_root) * (r - t_root)) := by ring
        _ < 0 := mul_neg_of_pos_of_neg hβ_sq_pos hfactor_neg

end AffineZeroCanonical

/-! ### Symmetry of Zero-Level Separation for Nonzero Quadrics -/

section ZeroSeparationSymmetry

/-- **Proposition** (Nguyen and Sheu 2020, Theorem 2.8): If `f` and `g` are quadratic forms with
nonzero symmetric matrices (`A ≠ 0` and `B ≠ 0`), and `{g = 0}` separates `{f = 0}`, then
`{f = 0}` separates `{g = 0}`. -/
theorem separatesSet_zero_symm_of_ne_zero {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hB_ne : B ≠ 0) (a b : Fin n → ℝ) (a₀ b₀ : ℝ)
    (hsep : SeparatesSet (inhomogQuad B b b₀) {x : Fin n → ℝ | inhomogQuad A a a₀ x = 0}) :
    SeparatesSet (inhomogQuad A a a₀) {x : Fin n → ℝ | inhomogQuad B b b₀ x = 0} := by
  obtain ⟨lam, hB_lam, hsep_aff⟩ :=
    (separatesSet_zero_iff_exists_smul_and_affine hA hB a b a₀ b₀).mp hsep
  have hlam_ne : lam ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hB_lam
    exact hB_ne hB_lam
  have hdiff_eq : (fun x : Fin n → ℝ ↦ inhomogQuad B b b₀ x - lam * inhomogQuad A a a₀ x) =
      inhomogQuad 0 (b - lam • a) (b₀ - lam * a₀) := by
    ext x
    simp only [inhomogQuad_apply, zero_mulVec, dotProduct_zero, zero_add, sub_dotProduct,
      smul_dotProduct, smul_eq_mul, hB_lam, smul_mulVec, dotProduct_smul]
    ring
  rw [hdiff_eq] at hsep_aff
  obtain ⟨s, e, m, θ, hm1, hmn, β, β₀, hs, hθ, hβ0, _, hf_can, hh_can, hpos_on_h⟩ :=
    (separatesSet_zero_of_isAffine_iff_canonical hA a (b - lam • a) a₀ (b₀ - lam * a₀)).mp
      hsep_aff
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  obtain ⟨hdisj_fg, _, _, _, _, _⟩ := separatesSet_iff_exists_mul_neg.mp hsep
  rw [← separatesSet_affineEquiv_iff e]
  refine separatesSet_iff_exists_mul_neg.mpr ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    intro y hg0 hf0
    simp only [mem_preimage, mem_ofPred_eq] at hg0 hf0
    exact Set.disjoint_left.mp hdisj_fg hf0 hg0
  · let i₀ : Fin n := ⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_trans hm1 hmn)⟩
    let t₀ : ℝ := -β₀ / β i₀
    let y₀ : Fin n → ℝ := t₀ • Pi.single i₀ 1
    have hy₀_h : (∑ i : Fin n, β i * y₀ i) + β₀ = 0 := by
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
      have h1 := hpos_on_h y₀ hy₀_h
      dsimp [y₀] at h1
      rwa [heval_axis] at h1
    have hg_axis : ∀ t : ℝ,
        (inhomogQuad B b b₀ ∘ e) (t • Pi.single i₀ 1) =
          (lam * s) * (-t ^ 2 + θ) + β i₀ * (t - t₀) := by
      intro t
      have hdecomp : inhomogQuad B b b₀ (e (t • Pi.single i₀ 1)) =
          lam * (s ^ 2 * inhomogQuad A a a₀ (e (t • Pi.single i₀ 1))) +
            inhomogQuad 0 (b - lam • a) (b₀ - lam * a₀) (e (t • Pi.single i₀ 1)) := by
        rw [hs_sq, one_mul, ← congrFun hdiff_eq (e (t • Pi.single i₀ 1))]
        ring
      have hlin : (∑ i : Fin n, β i * (t • Pi.single i₀ 1) i) + β₀ = β i₀ * (t - t₀) := by
        have hsum : ∑ i : Fin n, β i * (t • Pi.single i₀ 1) i = β i₀ * t := by
          rw [Finset.sum_eq_single i₀]
          · simp
          · intro j _ hj; simp [hj]
          · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
        rw [hsum]
        have hmul : β i₀ * t₀ = -β₀ := mul_div_cancel₀ (-β₀) hβ0
        linarith [show β i₀ * (t - t₀) = β i₀ * t - β i₀ * t₀ by ring]
      simp only [Function.comp_apply]
      rw [hdecomp, show s ^ 2 * inhomogQuad A a a₀ (e (t • Pi.single i₀ 1)) =
        s * (s * inhomogQuad A a a₀ (e (t • Pi.single i₀ 1))) by ring,
        hf_can, heval_axis, hh_can, hlin]
      ring
    let c : ℝ := lam * s
    have hc_ne : c ≠ 0 := mul_ne_zero hlam_ne hs_ne
    let ψ : ℝ → ℝ := fun t ↦ c * (-t ^ 2 + θ) + β i₀ * (t - t₀)
    have hψ_cont : Continuous ψ := by continuity
    have hψ_t₀ : ψ t₀ = c * (-t₀ ^ 2 + θ) := by simp [ψ]
    let R : ℝ := |t₀| + 4 * (|β i₀| / |c|) + 2 * Real.sqrt θ + 4
    have hq_nonneg : 0 ≤ |β i₀| / |c| := by positivity
    have hsqrt_nonneg : 0 ≤ Real.sqrt θ := Real.sqrt_nonneg _
    have habs_t₀_lt_R : |t₀| < R := by
      dsimp [R]; linarith
    have hR_gt_t₀ : t₀ < R ∧ -R < t₀ :=
      ⟨lt_of_le_of_lt (le_abs_self t₀) habs_t₀_lt_R, by linarith [neg_abs_le t₀]⟩
    have hR_sq : θ + (|β i₀| / |c|) * (R + |t₀|) + 1 ≤ R ^ 2 := by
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
      have hhalf_split : 2 * (|β i₀| / |c|) + 1 ≤ R / 2 := by
        have : 0 ≤ |t₀| := abs_nonneg _; dsimp [R]; linarith
      have hlin_bound : (|β i₀| / |c|) * (R + |t₀|) + 1 ≤ R ^ 2 / 2 := by
        have h1 : (|β i₀| / |c|) * (R + |t₀|) + 1 ≤ R * (2 * (|β i₀| / |c|) + 1) := by
          nlinarith
        have h2 : R * (2 * (|β i₀| / |c|) + 1) ≤ R * (R / 2) :=
          mul_le_mul_of_nonneg_left hhalf_split hR_pos.le
        nlinarith
      linarith
    have hψ_opp_R : ψ t₀ * ψ R < 0 ∧ ψ t₀ * ψ (-R) < 0 := by
      have habs_c : 0 < |c| := abs_pos.mpr hc_ne
      have hquad_R : |β i₀| * |R - t₀| < |c| * (R ^ 2 - θ) := by
        have hdiff : |R - t₀| ≤ R + |t₀| := by
          calc |R - t₀| = |R + (-t₀)| := by ring_nf
            _ ≤ |R| + |-t₀| := abs_add_le _ _
            _ = R + |t₀| := by
              rw [abs_of_pos (by linarith [hR_gt_t₀.1, hR_gt_t₀.2]), abs_neg]
        calc |β i₀| * |R - t₀| ≤ |β i₀| * (R + |t₀|) :=
              mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
          _ = |c| * ((|β i₀| / |c|) * (R + |t₀|)) := by
              field_simp [habs_c.ne']
          _ < |c| * (R ^ 2 - θ) :=
              mul_lt_mul_of_pos_left (by linarith) habs_c
      have hquad_negR : |β i₀| * |-R - t₀| < |c| * ((-R) ^ 2 - θ) := by
        have hdiff : |-R - t₀| ≤ R + |t₀| := by
          calc |-R - t₀| = |-(R + t₀)| := by ring_nf
            _ = |R + t₀| := abs_neg _
            _ ≤ |R| + |t₀| := abs_add_le _ _
            _ = R + |t₀| := by
              rw [abs_of_pos (by linarith [hR_gt_t₀.1, hR_gt_t₀.2])]
        calc |β i₀| * |-R - t₀| ≤ |β i₀| * (R + |t₀|) :=
              mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
          _ = |c| * ((|β i₀| / |c|) * (R + |t₀|)) := by
              field_simp [habs_c.ne']
          _ < |c| * ((-R) ^ 2 - θ) := by
              have : (-R) ^ 2 = R ^ 2 := by ring
              rw [this]
              exact mul_lt_mul_of_pos_left (by linarith) habs_c
      rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
      · have habs_ce : |c| = -c := abs_of_neg hc_neg
        rw [habs_ce] at hquad_R hquad_negR
        have hψR_pos : 0 < ψ R := by
          have hb1 : -(|β i₀| * |R - t₀|) ≤ β i₀ * (R - t₀) := by
            rw [← abs_mul]; exact neg_abs_le _
          dsimp [ψ]; linarith
        have hψnR_pos : 0 < ψ (-R) := by
          have hb1 : -(|β i₀| * |-R - t₀|) ≤ β i₀ * (-R - t₀) := by
            rw [← abs_mul]; exact neg_abs_le _
          dsimp [ψ]; linarith
        have hψt₀_neg : ψ t₀ < 0 := by
          rw [hψ_t₀]; exact mul_neg_of_neg_of_pos hc_neg ht₀_pos
        exact ⟨mul_neg_of_neg_of_pos hψt₀_neg hψR_pos,
          mul_neg_of_neg_of_pos hψt₀_neg hψnR_pos⟩
      · have habs_ce : |c| = c := abs_of_pos hc_pos
        rw [habs_ce] at hquad_R hquad_negR
        have hψR_neg : ψ R < 0 := by
          have hb1 : β i₀ * (R - t₀) ≤ |β i₀| * |R - t₀| := by
            rw [← abs_mul]; exact le_abs_self _
          dsimp [ψ]; linarith
        have hψnR_neg : ψ (-R) < 0 := by
          have hb1 : β i₀ * (-R - t₀) ≤ |β i₀| * |-R - t₀| := by
            rw [← abs_mul]; exact le_abs_self _
          dsimp [ψ]; linarith
        have hψt₀_pos : 0 < ψ t₀ := by
          rw [hψ_t₀]; exact mul_pos hc_pos ht₀_pos
        exact ⟨mul_neg_of_pos_of_neg hψt₀_pos hψR_neg,
          mul_neg_of_pos_of_neg hψt₀_pos hψnR_neg⟩
    obtain ⟨t₁, ht₁_mem, hψt₁⟩ : ∃ t₁ ∈ Icc t₀ R, ψ t₁ = 0 := by
      rcases lt_or_gt_of_ne (show ψ t₀ ≠ 0 by
        rw [hψ_t₀]; exact mul_ne_zero hc_ne ht₀_pos.ne') with ht₀_lt | ht₀_gt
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
        rw [hψ_t₀]; exact mul_ne_zero hc_ne ht₀_pos.ne') with ht₀_lt | ht₀_gt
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
      exact mul_ne_zero hc_ne ht₀_pos.ne' hψt₁
    have ht₂_ne : t₂ ≠ t₀ := fun hEq ↦ by
      rw [hEq, hψ_t₀] at hψt₂
      exact mul_ne_zero hc_ne ht₀_pos.ne' hψt₂
    have ht₁_gt : t₀ < t₁ := lt_of_le_of_ne ht₁_mem.1 ht₁_ne.symm
    have ht₂_lt : t₂ < t₀ := lt_of_le_of_ne ht₂_mem.2 ht₂_ne
    refine ⟨t₁ • Pi.single i₀ 1, ?_, t₂ • Pi.single i₀ 1, ?_, ?_⟩
    · change (inhomogQuad B b b₀ ∘ e) (t₁ • Pi.single i₀ 1) = 0
      rw [hg_axis t₁]; exact hψt₁
    · change (inhomogQuad B b b₀ ∘ e) (t₂ • Pi.single i₀ 1) = 0
      rw [hg_axis t₂]; exact hψt₂
    · simp only [Function.comp_apply]
      have hf_root : ∀ t : ℝ, ψ t = 0 →
          inhomogQuad A a a₀ (e (t • Pi.single i₀ 1)) =
            -(β i₀ / (s * c)) * (t - t₀) := by
        intro t hψt
        have h1 : s * inhomogQuad A a a₀ (e (t • Pi.single i₀ 1)) = -t ^ 2 + θ := by
          rw [hf_can, heval_axis]
        have h2 : c * (-t ^ 2 + θ) = -(β i₀ * (t - t₀)) := by
          dsimp [ψ] at hψt; linarith
        have hsc_ne : s * c ≠ 0 := mul_ne_zero hs_ne hc_ne
        calc inhomogQuad A a a₀ (e (t • Pi.single i₀ 1))
          _ = (c * (s * inhomogQuad A a a₀ (e (t • Pi.single i₀ 1)))) / (s * c) := by
              field_simp [hsc_ne]
          _ = (c * (-t ^ 2 + θ)) / (s * c) := by rw [h1]
          _ = (-(β i₀ * (t - t₀))) / (s * c) := by rw [h2]
          _ = -(β i₀ / (s * c)) * (t - t₀) := by ring
      rw [hf_root t₁ hψt₁, hf_root t₂ hψt₂]
      have hcoeff_sq : 0 < (β i₀ / (s * c)) ^ 2 :=
        sq_pos_of_ne_zero (div_ne_zero hβ0 (mul_ne_zero hs_ne hc_ne))
      have hdiff_prod : (t₁ - t₀) * (t₂ - t₀) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) (by linarith)
      calc (-(β i₀ / (s * c)) * (t₁ - t₀)) * (-(β i₀ / (s * c)) * (t₂ - t₀))
        _ = (β i₀ / (s * c)) ^ 2 * ((t₁ - t₀) * (t₂ - t₀)) := by ring
        _ < 0 := mul_neg_of_pos_of_neg hcoeff_sq hdiff_prod

end ZeroSeparationSymmetry

end Matrix
