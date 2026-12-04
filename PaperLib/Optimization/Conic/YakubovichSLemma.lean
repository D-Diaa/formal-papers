module

public import PaperLib.Optimization.Conic.SProcedure

/-!
# Dines Joint-Range Convexity and Yakubovich's $\mathcal{S}$-Lemma

For real finite-dimensional symmetric matrices `Matrix n n ℝ` (`[Fintype n]`), this module
establishes Dines's joint-range convexity theorem and the exact homogeneous and inhomogeneous
versions of Yakubovich's $\mathcal{S}$-lemma, together with block linear matrix inequality (LMI)
homogenization and concrete two-dimensional non-vacuity and Slater-sharpness witnesses:

1. **Inhomogeneous quadratic forms and homogenized block matrices**:
   `Matrix.inhomogQuad Q b c x = x ⬝ᵥ Q *ᵥ x + 2 * (b ⬝ᵥ x) + c` and its symmetric `(n ⊕ Unit)`
   homogenization `Matrix.homogQuadMatrix Q b c`, with entrywise `@[simp, grind =]` API, general
   scaling identities for `(x ⊕ᵥ fun _ ↦ t)`, and exact negative-semidefinite characterization
   `homogQuadMatrix Q b c ≤ 0 ↔ Q.IsSymm ∧ ∀ x, inhomogQuad Q b c x ≤ 0`.
2. **Dines's Theorem (1941)**:
   sum-closure (`Matrix.add_mem_range_quadFormPair`) and convexity
   (`Matrix.convex_image_quadFormPair`) of the joint range
   `Set.range fun x : n → ℝ ↦ (x ⬝ᵥ A *ᵥ x, x ⬝ᵥ B *ᵥ x)` of two real symmetric quadratic forms,
   proved purely elementarily via planar quadratic reduction.
3. **Homogeneous Yakubovich--Yuan $\mathcal{S}$-lemma**:
   under Slater strict feasibility `∃ x₀, x₀ ⬝ᵥ B *ᵥ x₀ < 0`, exact equivalence between the
   quadratic implication `∀ x, x ⬝ᵥ B *ᵥ x ≤ 0 → x ⬝ᵥ A *ᵥ x ≤ 0`, the multiplier domination
   `∃ lam ≥ 0, ∀ x, x ⬝ᵥ A *ᵥ x ≤ lam * (x ⬝ᵥ B *ᵥ x)`, the LMI `∃ lam ≥ 0, A - lam • B ≤ 0`,
   and the strict infeasibility form (`Matrix.sLemma_homog_forall_iff`, `Matrix.sLemma_homog_iff`,
   `Matrix.sLemma_homog_not_exists_lt_iff`).
4. **Inhomogeneous Yakubovich $\mathcal{S}$-lemma (1971)**:
   reduction to the homogeneous $\mathcal{S}$-lemma on `n ⊕ Unit` via Slater ray recession, giving
   exact equivalence between `∀ x, inhomogQuad B b β x ≤ 0 → inhomogQuad A a α x ≤ 0`,
   `∃ lam ≥ 0, ∀ x, inhomogQuad A a α x ≤ lam * inhomogQuad B b β x`,
   `∃ lam ≥ 0, homogQuadMatrix A a α - lam • homogQuadMatrix B b β ≤ 0`, and strict infeasibility
   (`Matrix.sLemma_inhomog_iff`, `Matrix.sLemma_inhomog_lmi_iff`,
   `Matrix.sLemma_inhomog_not_exists_lt_iff`).
5. **Non-vacuity and Slater-sharpness witnesses**:
   explicit `Fin 2` witnesses exercising both the homogeneous and inhomogeneous $\mathcal{S}$-lemmas
   and demonstrating necessity of Slater's strict feasibility condition in both settings.

## Main declarations

- `Matrix.inhomogQuad`, `Matrix.inhomogQuad_def`, `Matrix.inhomogQuad_apply`,
  `Matrix.inhomogQuad_zero`, `Matrix.inhomogQuad_homog`, `Matrix.inhomogQuad_neg`,
  `Matrix.inhomogQuad_add`, `Matrix.inhomogQuad_sub`, `Matrix.inhomogQuad_smul`,
  `Matrix.inhomogQuad_add_smul`: inhomogeneous real quadratic forms and algebraic rules.
- `Matrix.homogQuadMatrix`, `Matrix.homogQuadMatrix_def`, `Matrix.homogQuadMatrix_inl_inl`,
  `Matrix.homogQuadMatrix_inl_inr`, `Matrix.homogQuadMatrix_inr_inl`,
  `Matrix.homogQuadMatrix_inr_inr`, `Matrix.IsSymm.homogQuadMatrix`,
  `Matrix.homogQuadMatrix_isSymm_iff`, `Matrix.homogQuadMatrix_add`,
  `Matrix.homogQuadMatrix_sub`, `Matrix.homogQuadMatrix_smul`,
  `Matrix.sumElim_dotProduct_homogQuadMatrix_mulVec`,
  `Matrix.sumElim_one_dotProduct_homogQuadMatrix_mulVec`,
  `Matrix.sumElim_dotProduct_homogQuadMatrix_mulVec_eq_sq_mul`,
  `Matrix.homogQuadMatrix_le_zero_iff`: homogenized `(n ⊕ Unit)` block matrix and LMI bridge.
- `Matrix.add_mem_range_quadFormPair`, `Matrix.convex_image_quadFormPair`: Dines's joint-range
  sum-closure and convexity theorem for two real symmetric quadratic forms.
- `Matrix.sLemma_homog_forall_iff`, `Matrix.sLemma_homog_iff`,
  `Matrix.sLemma_homog_not_exists_lt_iff`: homogeneous Yakubovich--Yuan $\mathcal{S}$-lemma.
- `Matrix.sLemma_inhomog_iff`, `Matrix.sLemma_inhomog_lmi_iff`,
  `Matrix.sLemma_inhomog_not_exists_lt_iff`: inhomogeneous Yakubovich $\mathcal{S}$-lemma and
  block LMI equivalence.
- `Matrix.exists_sLemma_homog_witness_fin_two`, `Matrix.exists_sLemma_inhomog_witness_fin_two`,
  `Matrix.exists_sLemma_homog_slater_sharpness_fin_two`,
  `Matrix.exists_sLemma_inhomog_slater_sharpness_fin_two`: `Fin 2` non-vacuity and
  Slater-sharpness witnesses.
-/

public section

open Set
open scoped Matrix MatrixOrder

namespace Matrix

/-! ### Inhomogeneous Quadratic Forms and Homogenized Block Matrices -/

section InhomogQuad

variable {n : Type*}

/-- The inhomogeneous real quadratic form `x ↦ x ⬝ᵥ Q *ᵥ x + 2 * (b ⬝ᵥ x) + c` associated with
quadratic matrix `Q : Matrix n n ℝ`, linear term `b : n → ℝ`, and constant `c : ℝ`. -/
def inhomogQuad [Fintype n] (Q : Matrix n n ℝ) (b : n → ℝ) (c : ℝ) (x : n → ℝ) : ℝ :=
  x ⬝ᵥ Q *ᵥ x + 2 * (b ⬝ᵥ x) + c

/-- Definitional expansion of `Matrix.inhomogQuad`. -/
lemma inhomogQuad_def [Fintype n] (Q : Matrix n n ℝ) (b : n → ℝ) (c : ℝ) :
    inhomogQuad Q b c = fun x ↦ x ⬝ᵥ Q *ᵥ x + 2 * (b ⬝ᵥ x) + c := by
  rfl

/-- Evaluation formula for `Matrix.inhomogQuad`. -/
@[simp, grind =]
lemma inhomogQuad_apply [Fintype n] (Q : Matrix n n ℝ) (b : n → ℝ) (c : ℝ) (x : n → ℝ) :
    inhomogQuad Q b c x = x ⬝ᵥ Q *ᵥ x + 2 * (b ⬝ᵥ x) + c := by
  rfl

/-- Evaluating `Matrix.inhomogQuad` at `0` recovers its constant term `c`. -/
lemma inhomogQuad_zero [Fintype n] (Q : Matrix n n ℝ) (b : n → ℝ) (c : ℝ) :
    inhomogQuad Q b c 0 = c := by
  simp

/-- When the linear and constant terms vanish, `Matrix.inhomogQuad` reduces to the homogeneous
quadratic form `x ⬝ᵥ Q *ᵥ x`. -/
lemma inhomogQuad_homog [Fintype n] (Q : Matrix n n ℝ) (x : n → ℝ) :
    inhomogQuad Q 0 0 x = x ⬝ᵥ Q *ᵥ x := by
  simp

/-- Negation rule for `Matrix.inhomogQuad`. -/
lemma inhomogQuad_neg [Fintype n] (Q : Matrix n n ℝ) (b : n → ℝ) (c : ℝ) (x : n → ℝ) :
    inhomogQuad (-Q) (-b) (-c) x = -inhomogQuad Q b c x := by
  simp only [inhomogQuad_apply, neg_mulVec, dotProduct_neg, neg_dotProduct]
  ring

/-- Additivity of `Matrix.inhomogQuad` in its quadratic, linear, and constant coefficients. -/
lemma inhomogQuad_add [Fintype n] (Q₁ Q₂ : Matrix n n ℝ) (b₁ b₂ : n → ℝ) (c₁ c₂ : ℝ)
    (x : n → ℝ) :
    inhomogQuad (Q₁ + Q₂) (b₁ + b₂) (c₁ + c₂) x =
      inhomogQuad Q₁ b₁ c₁ x + inhomogQuad Q₂ b₂ c₂ x := by
  simp only [inhomogQuad_apply, add_mulVec, dotProduct_add, add_dotProduct]
  ring

/-- Subtraction rule for `Matrix.inhomogQuad` in its coefficients. -/
lemma inhomogQuad_sub [Fintype n] (Q₁ Q₂ : Matrix n n ℝ) (b₁ b₂ : n → ℝ) (c₁ c₂ : ℝ)
    (x : n → ℝ) :
    inhomogQuad (Q₁ - Q₂) (b₁ - b₂) (c₁ - c₂) x =
      inhomogQuad Q₁ b₁ c₁ x - inhomogQuad Q₂ b₂ c₂ x := by
  simp only [inhomogQuad_apply, sub_mulVec, dotProduct_sub, sub_dotProduct]
  ring

/-- Scalar multiplication rule for `Matrix.inhomogQuad` in its coefficients. -/
lemma inhomogQuad_smul [Fintype n] (r : ℝ) (Q : Matrix n n ℝ) (b : n → ℝ) (c : ℝ) (x : n → ℝ) :
    inhomogQuad (r • Q) (r • b) (r * c) x = r * inhomogQuad Q b c x := by
  simp only [inhomogQuad_apply, smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

private lemma dotProduct_mulVec_comm_of_isSymm [Fintype n] {Q : Matrix n n ℝ} (hQ : Q.IsSymm)
    (x y : n → ℝ) : x ⬝ᵥ Q *ᵥ y = y ⬝ᵥ Q *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hQ.eq, dotProduct_comm]

/-- Expansion of `Matrix.inhomogQuad` along an affine ray `x₀ + s • x` when `Q` is symmetric. -/
theorem inhomogQuad_add_smul [Fintype n] {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (b : n → ℝ) (c : ℝ)
    (x₀ x : n → ℝ) (s : ℝ) :
    inhomogQuad Q b c (x₀ + s • x) =
      (x ⬝ᵥ Q *ᵥ x) * s ^ 2 + 2 * (x ⬝ᵥ Q *ᵥ x₀ + b ⬝ᵥ x) * s + inhomogQuad Q b c x₀ := by
  simp only [inhomogQuad_apply, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_mulVec_comm_of_isSymm hQ x₀ x]
  ring

/-- The `(n ⊕ Unit) × (n ⊕ Unit)` homogenized block matrix associated with the inhomogeneous
quadratic form `x ↦ x ⬝ᵥ Q *ᵥ x + 2 * (b ⬝ᵥ x) + c`. -/
def homogQuadMatrix (Q : Matrix n n ℝ) (b : n → ℝ) (c : ℝ) :
    Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ :=
  fromBlocks Q (Matrix.of fun i _ ↦ b i) (Matrix.of fun _ j ↦ b j) (Matrix.of fun _ _ ↦ c)

/-- Definitional expansion of `Matrix.homogQuadMatrix`. -/
lemma homogQuadMatrix_def (Q : Matrix n n ℝ) (b : n → ℝ) (c : ℝ) :
    homogQuadMatrix Q b c =
      fromBlocks Q (Matrix.of fun i _ ↦ b i) (Matrix.of fun _ j ↦ b j)
        (Matrix.of fun _ _ ↦ c) := by
  rfl

@[simp, grind =]
lemma homogQuadMatrix_inl_inl (Q : Matrix n n ℝ) (b : n → ℝ) (c : ℝ) (i j : n) :
    homogQuadMatrix Q b c (Sum.inl i) (Sum.inl j) = Q i j := by
  rfl

@[simp, grind =]
lemma homogQuadMatrix_inl_inr (Q : Matrix n n ℝ) (b : n → ℝ) (c : ℝ) (i : n) (u : Unit) :
    homogQuadMatrix Q b c (Sum.inl i) (Sum.inr u) = b i := by
  rfl

@[simp, grind =]
lemma homogQuadMatrix_inr_inl (Q : Matrix n n ℝ) (b : n → ℝ) (c : ℝ) (u : Unit) (j : n) :
    homogQuadMatrix Q b c (Sum.inr u) (Sum.inl j) = b j := by
  rfl

@[simp, grind =]
lemma homogQuadMatrix_inr_inr (Q : Matrix n n ℝ) (b : n → ℝ) (c : ℝ) (u v : Unit) :
    homogQuadMatrix Q b c (Sum.inr u) (Sum.inr v) = c := by
  rfl

/-- If `Q` is symmetric, then its homogenized block matrix `Matrix.homogQuadMatrix Q b c` is
symmetric. -/
theorem IsSymm.homogQuadMatrix {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (b : n → ℝ) (c : ℝ) :
    (homogQuadMatrix Q b c).IsSymm := by
  ext (i | u) (j | v)
  · exact hQ.apply i j
  · rfl
  · rfl
  · rfl

/-- `Matrix.homogQuadMatrix Q b c` is symmetric if and only if `Q` is symmetric. -/
theorem homogQuadMatrix_isSymm_iff {Q : Matrix n n ℝ} {b : n → ℝ} {c : ℝ} :
    (homogQuadMatrix Q b c).IsSymm ↔ Q.IsSymm := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.homogQuadMatrix b c⟩
  ext i j
  exact h.apply (Sum.inl i) (Sum.inl j)

/-- Additivity of `Matrix.homogQuadMatrix` in its coefficients. -/
lemma homogQuadMatrix_add (Q₁ Q₂ : Matrix n n ℝ) (b₁ b₂ : n → ℝ) (c₁ c₂ : ℝ) :
    homogQuadMatrix (Q₁ + Q₂) (b₁ + b₂) (c₁ + c₂) =
      homogQuadMatrix Q₁ b₁ c₁ + homogQuadMatrix Q₂ b₂ c₂ := by
  ext (i | u) (j | v) <;> simp

/-- Subtraction rule for `Matrix.homogQuadMatrix` in its coefficients. -/
lemma homogQuadMatrix_sub (Q₁ Q₂ : Matrix n n ℝ) (b₁ b₂ : n → ℝ) (c₁ c₂ : ℝ) :
    homogQuadMatrix (Q₁ - Q₂) (b₁ - b₂) (c₁ - c₂) =
      homogQuadMatrix Q₁ b₁ c₁ - homogQuadMatrix Q₂ b₂ c₂ := by
  ext (i | u) (j | v) <;> simp

/-- Scalar multiplication rule for `Matrix.homogQuadMatrix` in its coefficients. -/
lemma homogQuadMatrix_smul (r : ℝ) (Q : Matrix n n ℝ) (b : n → ℝ) (c : ℝ) :
    homogQuadMatrix (r • Q) (r • b) (r * c) = r • homogQuadMatrix Q b c := by
  ext (i | u) (j | v) <;> simp

/-- Quadratic form identity for `Matrix.homogQuadMatrix Q b c` at a general homogenized vector
`x ⊕ᵥ fun _ : Unit ↦ t`. -/
theorem sumElim_dotProduct_homogQuadMatrix_mulVec [Fintype n] (Q : Matrix n n ℝ) (b : n → ℝ)
    (c : ℝ) (x : n → ℝ) (t : ℝ) :
    (x ⊕ᵥ fun _ : Unit ↦ t) ⬝ᵥ homogQuadMatrix Q b c *ᵥ (x ⊕ᵥ fun _ : Unit ↦ t) =
      x ⬝ᵥ Q *ᵥ x + 2 * t * (b ⬝ᵥ x) + c * t ^ 2 := by
  rw [homogQuadMatrix_def, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  have h1 : (Matrix.of fun i (_ : Unit) ↦ b i) *ᵥ (fun _ : Unit ↦ t) = t • b := by
    ext i; simp [mulVec, dotProduct, mul_comm]
  have h2 : (Matrix.of fun (_ : Unit) j ↦ b j) *ᵥ x = fun _ : Unit ↦ b ⬝ᵥ x := by
    ext u; simp [mulVec, dotProduct]
  have h3 : (Matrix.of fun (_ : Unit) (_ : Unit) ↦ c) *ᵥ (fun _ : Unit ↦ t) =
      fun _ : Unit ↦ c * t := by
    ext u; simp [mulVec, dotProduct]
  change x ⬝ᵥ (Q *ᵥ x + (Matrix.of fun i (_ : Unit) ↦ b i) *ᵥ (fun _ : Unit ↦ t)) +
      (fun _ : Unit ↦ t) ⬝ᵥ
        ((Matrix.of fun (_ : Unit) j ↦ b j) *ᵥ x +
          (Matrix.of fun (_ : Unit) (_ : Unit) ↦ c) *ᵥ (fun _ : Unit ↦ t)) = _
  rw [h1, h2, h3, dotProduct_add, dotProduct_smul, dotProduct_comm x b, smul_eq_mul]
  simp only [dotProduct, Pi.add_apply, Fintype.sum_unique]
  ring

/-- Evaluating the quadratic form of `Matrix.homogQuadMatrix Q b c` at `x ⊕ᵥ fun _ ↦ 1` recovers
`Matrix.inhomogQuad Q b c x`. -/
theorem sumElim_one_dotProduct_homogQuadMatrix_mulVec [Fintype n] (Q : Matrix n n ℝ) (b : n → ℝ)
    (c : ℝ) (x : n → ℝ) :
    (x ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ homogQuadMatrix Q b c *ᵥ (x ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)) =
      inhomogQuad Q b c x := by
  rw [sumElim_dotProduct_homogQuadMatrix_mulVec, inhomogQuad_apply]
  ring

/-- For `t ≠ 0`, the quadratic form of `Matrix.homogQuadMatrix Q b c` at `x ⊕ᵥ fun _ ↦ t` equals
`t ^ 2 * inhomogQuad Q b c (t⁻¹ • x)`. -/
theorem sumElim_dotProduct_homogQuadMatrix_mulVec_eq_sq_mul [Fintype n] (Q : Matrix n n ℝ)
    (b : n → ℝ) (c : ℝ) (x : n → ℝ) {t : ℝ} (ht : t ≠ 0) :
    (x ⊕ᵥ fun _ : Unit ↦ t) ⬝ᵥ homogQuadMatrix Q b c *ᵥ (x ⊕ᵥ fun _ : Unit ↦ t) =
      t ^ 2 * inhomogQuad Q b c (t⁻¹ • x) := by
  rw [sumElim_dotProduct_homogQuadMatrix_mulVec, inhomogQuad_apply, mulVec_smul, dotProduct_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp [ht]

private lemma nonpos_of_forall_nonneg_quad_nonpos {p q k : ℝ}
    (h : ∀ r : ℝ, 0 ≤ r → p * r ^ 2 + q * r + k ≤ 0) : p ≤ 0 := by
  by_contra! hp
  let r : ℝ := max 1 ((|q| + |k| + 1) / p)
  have hr1 : 1 ≤ r := le_max_left _ _
  have hr0 : 0 ≤ r := by linarith
  have hpr : |q| + |k| + 1 ≤ p * r := by
    have hdiv : (|q| + |k| + 1) / p ≤ r := le_max_right _ _
    linarith [(div_le_iff₀ hp).mp hdiv]
  have hq : -|q| ≤ q := neg_abs_le q
  have hk : -|k| ≤ k := neg_abs_le k
  have hval := h r hr0
  have h1 : |k| + 1 ≤ p * r + q := by linarith
  have h2 : r * (|k| + 1) ≤ r * (p * r + q) := mul_le_mul_of_nonneg_left h1 hr0
  have h3 : 1 ≤ r * (|k| + 1) - |k| := by nlinarith [abs_nonneg k]
  nlinarith

/-- The homogenized block matrix `Matrix.homogQuadMatrix Q b c` is negative semidefinite if and
only if `Q` is symmetric and `inhomogQuad Q b c x ≤ 0` for every `x : n → ℝ`. -/
theorem homogQuadMatrix_le_zero_iff [Fintype n] {Q : Matrix n n ℝ} {b : n → ℝ} {c : ℝ} :
    homogQuadMatrix Q b c ≤ 0 ↔ Q.IsSymm ∧ ∀ x : n → ℝ, inhomogQuad Q b c x ≤ 0 := by
  rw [le_zero_iff_isSymm_and_forall_dotProduct_nonpos, homogQuadMatrix_isSymm_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h z ↦ ?_⟩
  · simpa only [sumElim_one_dotProduct_homogQuadMatrix_mulVec] using h (x ⊕ᵥ fun _ : Unit ↦ 1)
  · let x : n → ℝ := z ∘ Sum.inl
    let t : ℝ := z (Sum.inr ())
    have hz : z = x ⊕ᵥ fun _ : Unit ↦ t := by ext (i | ⟨⟩) <;> rfl
    rw [hz]
    by_cases ht : t = 0
    · rw [ht, sumElim_dotProduct_homogQuadMatrix_mulVec]
      simp only [mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero]
      refine nonpos_of_forall_nonneg_quad_nonpos (q := 2 * (b ⬝ᵥ x)) (k := c) fun r _ ↦ ?_
      have hr := h (r • x)
      simp only [inhomogQuad_apply, mulVec_smul, dotProduct_smul, smul_dotProduct,
        smul_eq_mul] at hr
      linarith
    · rw [sumElim_dotProduct_homogQuadMatrix_mulVec_eq_sq_mul Q b c x ht]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (h (t⁻¹ • x))

end InhomogQuad

/-! ### Dines's Theorem: Convexity of the Joint Range of Two Real Quadratic Forms -/

section Dines

variable {n : Type*}

private lemma sqrt_smul_dotProduct_mulVec [Fintype n] (M : Matrix n n ℝ) {r : ℝ} (hr : 0 ≤ r)
    (x : n → ℝ) :
    (Real.sqrt r • x) ⬝ᵥ M *ᵥ (Real.sqrt r • x) = r * (x ⬝ᵥ M *ᵥ x) := by
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [← mul_assoc, Real.mul_self_sqrt hr]

private lemma exists_unit_sq_diff_prod {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ u₀ v₀ : ℝ, u₀ ^ 2 + v₀ ^ 2 = 1 ∧ u₀ ^ 2 - v₀ ^ 2 = c ∧ 2 * u₀ * v₀ = s := by
  have hc_le : c ≤ 1 := by nlinarith [sq_nonneg s]
  have hc_ge : -1 ≤ c := by nlinarith [sq_nonneg s]
  have h1 : 0 ≤ (1 + c) / 2 := by linarith
  have h2 : 0 ≤ (1 - c) / 2 := by linarith
  let σ : ℝ := if 0 ≤ s then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by by_cases hs : 0 ≤ s <;> simp [σ, hs]
  let u₀ : ℝ := Real.sqrt ((1 + c) / 2)
  let v₀ : ℝ := σ * Real.sqrt ((1 - c) / 2)
  have hu₀_sq : u₀ ^ 2 = (1 + c) / 2 := Real.sq_sqrt h1
  have hv₀_sq : v₀ ^ 2 = (1 - c) / 2 := by
    dsimp [v₀]; rw [mul_pow, hσ_sq, one_mul, Real.sq_sqrt h2]
  refine ⟨u₀, v₀, by linarith, by linarith, ?_⟩
  have hprod_sq : (2 * u₀ * v₀) ^ 2 = s ^ 2 := by
    calc (2 * u₀ * v₀) ^ 2
        = 4 * u₀ ^ 2 * v₀ ^ 2 := by ring
      _ = 4 * ((1 + c) / 2) * ((1 - c) / 2) := by rw [hu₀_sq, hv₀_sq]
      _ = 1 - c ^ 2 := by ring
      _ = s ^ 2 := by linarith
  have hsqrt_nonneg : 0 ≤ Real.sqrt ((1 + c) / 2) * Real.sqrt ((1 - c) / 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hprod_sq with hEq | hNeg
  · exact hEq
  · by_cases hs : 0 ≤ s
    · have hnonneg : 0 ≤ 2 * u₀ * v₀ := by
        dsimp [u₀, v₀, σ]; simp only [hs, ↓reduceIte, one_mul]; linarith
      linarith
    · push Not at hs
      have hnonpos : 2 * u₀ * v₀ ≤ 0 := by
        dsimp [u₀, v₀, σ]; simp only [not_le.mpr hs, ↓reduceIte, neg_mul, one_mul]; linarith
      linarith

private lemma exists_unit_orthogonal (C D : ℝ) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ C * c + D * s = 0 := by
  by_cases hCD : C = 0 ∧ D = 0
  · exact ⟨1, 0, by ring, by rw [hCD.1, hCD.2]; ring⟩
  · have hpos : 0 < C ^ 2 + D ^ 2 := by
      by_contra! hle
      have hC : C = 0 := by nlinarith [sq_nonneg C, sq_nonneg D]
      have hD : D = 0 := by nlinarith [sq_nonneg C, sq_nonneg D]
      exact hCD ⟨hC, hD⟩
    let r : ℝ := Real.sqrt (C ^ 2 + D ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_sq : r ^ 2 = C ^ 2 + D ^ 2 := Real.sq_sqrt (le_of_lt hpos)
    refine ⟨-D / r, C / r, ?_, ?_⟩
    · field_simp [hr_pos.ne']
      linarith
    · field_simp [hr_pos.ne']
      ring

private lemma exists_planar_quad_sum_of_ne_zero {a₁₁ a₁₂ a₂₂ b₁₁ b₁₂ b₂₂ : ℝ}
    (ha : a₁₁ + a₂₂ ≠ 0) :
    ∃ u v : ℝ,
      a₁₁ * u ^ 2 + 2 * a₁₂ * u * v + a₂₂ * v ^ 2 = a₁₁ + a₂₂ ∧
      b₁₁ * u ^ 2 + 2 * b₁₂ * u * v + b₂₂ * v ^ 2 = b₁₁ + b₂₂ := by
  let p₀ : ℝ := (a₁₁ + a₂₂) / 2
  let p₁ : ℝ := (a₁₁ - a₂₂) / 2
  let p₂ : ℝ := a₁₂
  let q₀ : ℝ := (b₁₁ + b₂₂) / 2
  let q₁ : ℝ := (b₁₁ - b₂₂) / 2
  let q₂ : ℝ := b₁₂
  have hp₀ : p₀ ≠ 0 := by
    intro h0
    apply ha
    dsimp [p₀] at h0
    linarith
  obtain ⟨c₀, s₀, hcs₀, horth₀⟩ := exists_unit_orthogonal (q₀ * p₁ - p₀ * q₁) (q₀ * p₂ - p₀ * q₂)
  have hex_sign : ∃ c s : ℝ,
      c ^ 2 + s ^ 2 = 1 ∧
      (q₀ * p₁ - p₀ * q₁) * c + (q₀ * p₂ - p₀ * q₂) * s = 0 ∧
      0 < p₀ * (p₀ + p₁ * c + p₂ * s) := by
    have hsum :
        p₀ * (p₀ + p₁ * c₀ + p₂ * s₀) + p₀ * (p₀ + p₁ * (-c₀) + p₂ * (-s₀)) = 2 * p₀ ^ 2 := by
      ring
    have hsq_pos : 0 < 2 * p₀ ^ 2 := by positivity
    by_cases hpos : 0 < p₀ * (p₀ + p₁ * c₀ + p₂ * s₀)
    · exact ⟨c₀, s₀, hcs₀, horth₀, hpos⟩
    · refine ⟨-c₀, -s₀, by linarith, by linarith, by linarith⟩
  obtain ⟨c, s, hcs, horth, hpf⟩ := hex_sign
  let f : ℝ := p₀ + p₁ * c + p₂ * s
  let g : ℝ := q₀ + q₁ * c + q₂ * s
  have hf_ne : f ≠ 0 := by
    intro hf0
    have : p₀ * f = 0 := by rw [hf0, mul_zero]
    exact hpf.ne' this
  have hcross : q₀ * f = p₀ * g := by
    dsimp [f, g]
    linarith
  let lam : ℝ := 2 * p₀ / f
  have hlam_pos : 0 < lam := by
    have hmul : lam = 2 * p₀ ^ 2 / (p₀ * f) := by
      dsimp [lam]
      field_simp [hp₀, hf_ne]
    rw [hmul]
    exact div_pos (by positivity) hpf
  obtain ⟨u₀, v₀, hsum₀, hdiff₀, hprod₀⟩ := exists_unit_sq_diff_prod hcs
  let u : ℝ := Real.sqrt lam * u₀
  let v : ℝ := Real.sqrt lam * v₀
  have hrt_sq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt (le_of_lt hlam_pos)
  have huv_sum : u ^ 2 + v ^ 2 = lam := by
    calc u ^ 2 + v ^ 2
        = Real.sqrt lam ^ 2 * (u₀ ^ 2 + v₀ ^ 2) := by dsimp [u, v]; ring
      _ = lam := by rw [hrt_sq, hsum₀, mul_one]
  have huv_diff : u ^ 2 - v ^ 2 = lam * c := by
    calc u ^ 2 - v ^ 2
        = Real.sqrt lam ^ 2 * (u₀ ^ 2 - v₀ ^ 2) := by dsimp [u, v]; ring
      _ = lam * c := by rw [hrt_sq, hdiff₀]
  have huv_prod : 2 * u * v = lam * s := by
    calc 2 * u * v
        = Real.sqrt lam ^ 2 * (2 * u₀ * v₀) := by dsimp [u, v]; ring
      _ = lam * s := by rw [hrt_sq, hprod₀]
  refine ⟨u, v, ?_, ?_⟩
  · have hident :
        a₁₁ * u ^ 2 + 2 * a₁₂ * u * v + a₂₂ * v ^ 2 =
          p₀ * (u ^ 2 + v ^ 2) + p₁ * (u ^ 2 - v ^ 2) + p₂ * (2 * u * v) := by
      dsimp [p₀, p₁, p₂]
      ring
    rw [hident, huv_sum, huv_diff, huv_prod]
    have hfac : p₀ * lam + p₁ * (lam * c) + p₂ * (lam * s) = lam * f := by
      dsimp [f]; ring
    rw [hfac]
    dsimp [lam, p₀]
    field_simp [hf_ne]
  · have hident :
        b₁₁ * u ^ 2 + 2 * b₁₂ * u * v + b₂₂ * v ^ 2 =
          q₀ * (u ^ 2 + v ^ 2) + q₁ * (u ^ 2 - v ^ 2) + q₂ * (2 * u * v) := by
      dsimp [q₀, q₁, q₂]
      ring
    rw [hident, huv_sum, huv_diff, huv_prod]
    have hfac : q₀ * lam + q₁ * (lam * c) + q₂ * (lam * s) = lam * g := by
      dsimp [g]; ring
    rw [hfac]
    have hlam_g : lam * g = 2 * q₀ := by
      dsimp [lam]
      rw [div_mul_eq_mul_div, mul_assoc, ← hcross]
      field_simp [hf_ne]
    rw [hlam_g]
    dsimp [q₀]
    ring

private lemma exists_planar_quad_sum (a₁₁ a₁₂ a₂₂ b₁₁ b₁₂ b₂₂ : ℝ) :
    ∃ u v : ℝ,
      a₁₁ * u ^ 2 + 2 * a₁₂ * u * v + a₂₂ * v ^ 2 = a₁₁ + a₂₂ ∧
      b₁₁ * u ^ 2 + 2 * b₁₂ * u * v + b₂₂ * v ^ 2 = b₁₁ + b₂₂ := by
  by_cases ha : a₁₁ + a₂₂ ≠ 0
  · exact exists_planar_quad_sum_of_ne_zero ha
  · push Not at ha
    by_cases hb : b₁₁ + b₂₂ ≠ 0
    · obtain ⟨u, v, hB, hA⟩ := exists_planar_quad_sum_of_ne_zero (a₁₁ := b₁₁) (a₁₂ := b₁₂)
        (a₂₂ := b₂₂) (b₁₁ := a₁₁) (b₁₂ := a₁₂) (b₂₂ := a₂₂) hb
      exact ⟨u, v, hA, hB⟩
    · push Not at hb
      exact ⟨0, 0, by linarith, by linarith⟩

/-- **Sum-closure of the joint range of two real symmetric quadratic forms**: for any vectors
`x y : n → ℝ`, there exists `z : n → ℝ` whose quadratic values under both `A` and `B` equal the
coordinatewise sums of the values at `x` and `y`. -/
theorem add_mem_range_quadFormPair [Fintype n] {A B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (x y : n → ℝ) :
    ∃ z : n → ℝ,
      z ⬝ᵥ A *ᵥ z = x ⬝ᵥ A *ᵥ x + y ⬝ᵥ A *ᵥ y ∧
      z ⬝ᵥ B *ᵥ z = x ⬝ᵥ B *ᵥ x + y ⬝ᵥ B *ᵥ y := by
  obtain ⟨u, v, hAu, hBu⟩ := exists_planar_quad_sum
    (x ⬝ᵥ A *ᵥ x) (x ⬝ᵥ A *ᵥ y) (y ⬝ᵥ A *ᵥ y)
    (x ⬝ᵥ B *ᵥ x) (x ⬝ᵥ B *ᵥ y) (y ⬝ᵥ B *ᵥ y)
  refine ⟨u • x + v • y, ?_, ?_⟩
  · simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    rw [dotProduct_mulVec_comm_of_isSymm hA y x]
    linarith
  · simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    rw [dotProduct_mulVec_comm_of_isSymm hB y x]
    linarith

/-- **Dines's Theorem (1941)**: the joint range
`{(x ⬝ᵥ A *ᵥ x, x ⬝ᵥ B *ᵥ x) | x : n → ℝ}` of two real symmetric quadratic forms is convex in
`ℝ × ℝ`. -/
theorem convex_image_quadFormPair [Fintype n] {A B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    Convex ℝ (Set.range fun x : n → ℝ ↦ (x ⬝ᵥ A *ᵥ x, x ⬝ᵥ B *ᵥ x)) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ a b ha hb _
  obtain ⟨z, hzA, hzB⟩ :=
    add_mem_range_quadFormPair hA hB (Real.sqrt a • x) (Real.sqrt b • y)
  refine ⟨z, Prod.ext ?_ ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rw [hzA, sqrt_smul_dotProduct_mulVec A ha, sqrt_smul_dotProduct_mulVec A hb]
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [hzB, sqrt_smul_dotProduct_mulVec B ha, sqrt_smul_dotProduct_mulVec B hb]

end Dines

/-! ### Homogeneous Yakubovich--Yuan $\mathcal{S}$-Lemma -/

section HomogSLemma

variable {n : Type*}

private lemma convex_fourthQuadrant : Convex ℝ {p : ℝ × ℝ | 0 < p.1 ∧ p.2 < 0} := by
  rintro ⟨u₁, v₁⟩ ⟨hu₁, hv₁⟩ ⟨u₂, v₂⟩ ⟨hu₂, hv₂⟩ a b ha hb hab
  refine ⟨?_, ?_⟩
  · change 0 < a * u₁ + b * u₂
    by_cases ha0 : a = 0
    · subst ha0; nlinarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith
  · change a * v₁ + b * v₂ < 0
    by_cases ha0 : a = 0
    · subst ha0; nlinarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith

private lemma isOpen_fourthQuadrant : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ p.2 < 0} :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_snd continuous_const)

/-- **Homogeneous Yakubovich--Yuan $\mathcal{S}$-lemma (quadratic-form version)**: for symmetric
real matrices `A` and `B` satisfying Slater strict feasibility `∃ x₀, x₀ ⬝ᵥ B *ᵥ x₀ < 0`, the
implication `∀ x, x ⬝ᵥ B *ᵥ x ≤ 0 → x ⬝ᵥ A *ᵥ x ≤ 0` holds if and only if there exists `lam ≥ 0`
such that `x ⬝ᵥ A *ᵥ x ≤ lam * (x ⬝ᵥ B *ᵥ x)` for all `x`. -/
theorem sLemma_homog_forall_iff [Fintype n] {A B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hSlater : ∃ x₀ : n → ℝ, x₀ ⬝ᵥ B *ᵥ x₀ < 0) :
    (∀ x : n → ℝ, x ⬝ᵥ B *ᵥ x ≤ 0 → x ⬝ᵥ A *ᵥ x ≤ 0) ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ ∀ x : n → ℝ, x ⬝ᵥ A *ᵥ x ≤ lam * (x ⬝ᵥ B *ᵥ x) := by
  refine ⟨fun himp ↦ ?_, fun ⟨lam, hlam, hle⟩ x hx ↦ ?_⟩
  · let K : Set (ℝ × ℝ) := Set.range fun x : n → ℝ ↦ (x ⬝ᵥ A *ᵥ x, x ⬝ᵥ B *ᵥ x)
    let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.2 < 0}
    have hdisj : Disjoint U K := by
      rw [Set.disjoint_left]
      rintro ⟨u, v⟩ ⟨hu, hv⟩ ⟨x, hx⟩
      have hx1 : x ⬝ᵥ A *ᵥ x = u := congrArg Prod.fst hx
      have hx2 : x ⬝ᵥ B *ᵥ x = v := congrArg Prod.snd hx
      have hAx : x ⬝ᵥ A *ᵥ x ≤ 0 := himp x (le_of_lt (hx2.symm ▸ hv))
      linarith
    obtain ⟨f, c, hfU, hfK⟩ := geometric_hahn_banach_open convex_fourthQuadrant
      isOpen_fourthQuadrant (convex_image_quadFormPair hA hB) hdisj
    have h0K : (0 : ℝ × ℝ) ∈ K := ⟨0, by simp⟩
    have hc_nonpos : c ≤ 0 := by simpa using hfK (0 : ℝ × ℝ) h0K
    let α : ℝ := f (1, 0)
    let β : ℝ := f (0, 1)
    have hf_eval : ∀ u v : ℝ, f (u, v) = α * u + β * v := fun u v ↦ by
      have hpair : (u, v) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      conv_lhs => rw [hpair]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      dsimp [α, β]; ring
    have hfU_neg : ∀ u v : ℝ, 0 < u → v < 0 → α * u + β * v < 0 := fun u v hu hv ↦ by
      have hlt : f (u, v) < c := hfU (u, v) ⟨hu, hv⟩
      rw [hf_eval u v] at hlt; linarith
    have hfK_nonneg : ∀ x : n → ℝ, 0 ≤ α * (x ⬝ᵥ A *ᵥ x) + β * (x ⬝ᵥ B *ᵥ x) := fun x ↦ by
      by_contra! hneg
      let d : ℝ := α * (x ⬝ᵥ A *ᵥ x) + β * (x ⬝ᵥ B *ᵥ x)
      let r : ℝ := (|c| + 1) / (-d)
      have hr_pos : 0 < r := div_pos (by positivity) (by linarith)
      let y : n → ℝ := Real.sqrt r • x
      have hyK : c ≤ f (y ⬝ᵥ A *ᵥ y, y ⬝ᵥ B *ᵥ y) := hfK _ ⟨y, rfl⟩
      rw [hf_eval, sqrt_smul_dotProduct_mulVec A (le_of_lt hr_pos),
        sqrt_smul_dotProduct_mulVec B (le_of_lt hr_pos)] at hyK
      have hval : α * (r * (x ⬝ᵥ A *ᵥ x)) + β * (r * (x ⬝ᵥ B *ᵥ x)) = -(|c| + 1) := by
        have hd_ne : d ≠ 0 := ne_of_lt hneg
        calc α * (r * (x ⬝ᵥ A *ᵥ x)) + β * (r * (x ⬝ᵥ B *ᵥ x))
            = r * d := by dsimp [d]; ring
          _ = -(|c| + 1) := by dsimp [r]; field_simp [hd_ne]
      linarith [neg_abs_le c]
    have hα_nonpos : α ≤ 0 := by
      by_contra! hα_pos
      have hlt := hfU_neg ((|β| + 1) / α) (-1) (div_pos (by positivity) hα_pos) (by norm_num)
      have hcancel : α * ((|β| + 1) / α) = |β| + 1 := mul_div_cancel₀ _ hα_pos.ne'
      linarith [le_abs_self β]
    have hβ_nonneg : 0 ≤ β := by
      by_contra! hβ_neg
      have hlt := hfU_neg 1 (-((|α| + 1) / (-β))) zero_lt_one
        (neg_lt_zero.mpr (div_pos (by positivity) (by linarith)))
      have hcancel : β * (-((|α| + 1) / (-β))) = |α| + 1 := by
        have hne : β ≠ 0 := ne_of_lt hβ_neg
        field_simp [hne]
      linarith [neg_abs_le α]
    have hα_neg : α < 0 := by
      refine lt_of_le_of_ne hα_nonpos fun hα0 ↦ ?_
      have h1 : α * 1 + β * (-1) < 0 := hfU_neg 1 (-1) zero_lt_one (by norm_num)
      have hβ_pos : 0 < β := by linarith
      obtain ⟨x₀, hx₀⟩ := hSlater
      have hK0 := hfK_nonneg x₀
      rw [hα0, zero_mul, zero_add] at hK0
      nlinarith
    refine ⟨β / (-α), div_nonneg hβ_nonneg (by linarith), fun x ↦ ?_⟩
    have hKx := hfK_nonneg x
    have hpos : 0 < -α := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    linarith
  · exact le_trans (hle x) (mul_nonpos_of_nonneg_of_nonpos hlam hx)

/-- **Homogeneous Yakubovich--Yuan $\mathcal{S}$-lemma (LMI version)**: for symmetric real matrices
`A` and `B` satisfying Slater strict feasibility `∃ x₀, x₀ ⬝ᵥ B *ᵥ x₀ < 0`, the implication
`∀ x, x ⬝ᵥ B *ᵥ x ≤ 0 → x ⬝ᵥ A *ᵥ x ≤ 0` holds if and only if there exists `lam ≥ 0` such that
`A - lam • B ≤ 0` in the Loewner order. -/
theorem sLemma_homog_iff [Fintype n] {A B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hSlater : ∃ x₀ : n → ℝ, x₀ ⬝ᵥ B *ᵥ x₀ < 0) :
    (∀ x : n → ℝ, x ⬝ᵥ B *ᵥ x ≤ 0 → x ⬝ᵥ A *ᵥ x ≤ 0) ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ A - lam • B ≤ 0 := by
  rw [sLemma_homog_forall_iff hA hB hSlater]
  refine exists_congr fun lam ↦ and_congr_right fun _ ↦ ?_
  rw [le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
  have hsymm : (A - lam • B).IsSymm := hA.sub (hB.smul lam)
  rw [and_iff_right hsymm]
  refine forall_congr' fun x ↦ ?_
  simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonpos]

/-- **Homogeneous Yakubovich--Yuan $\mathcal{S}$-lemma (infeasibility form)**: for symmetric real
matrices `A` and `B` satisfying Slater strict feasibility `∃ x₀, x₀ ⬝ᵥ B *ᵥ x₀ < 0`, the system
`x ⬝ᵥ A *ᵥ x < 0 ∧ x ⬝ᵥ B *ᵥ x ≤ 0` has no solution if and only if there exists `lam ≥ 0` such
that `0 ≤ x ⬝ᵥ A *ᵥ x + lam * (x ⬝ᵥ B *ᵥ x)` for all `x`. -/
theorem sLemma_homog_not_exists_lt_iff [Fintype n] {A B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hSlater : ∃ x₀ : n → ℝ, x₀ ⬝ᵥ B *ᵥ x₀ < 0) :
    (¬ ∃ x : n → ℝ, x ⬝ᵥ A *ᵥ x < 0 ∧ x ⬝ᵥ B *ᵥ x ≤ 0) ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ A *ᵥ x + lam * (x ⬝ᵥ B *ᵥ x) := by
  have hlhs :
      (¬ ∃ x : n → ℝ, x ⬝ᵥ A *ᵥ x < 0 ∧ x ⬝ᵥ B *ᵥ x ≤ 0) ↔
        ∀ x : n → ℝ, x ⬝ᵥ B *ᵥ x ≤ 0 → x ⬝ᵥ (-A) *ᵥ x ≤ 0 := by
    constructor
    · intro h x hx
      rw [neg_mulVec, dotProduct_neg, neg_nonpos]
      by_contra! hlt
      exact h ⟨x, hlt, hx⟩
    · rintro h ⟨x, hlt, hx⟩
      have hle := h x hx
      rw [neg_mulVec, dotProduct_neg, neg_nonpos] at hle
      linarith
  rw [hlhs, sLemma_homog_forall_iff hA.neg hB hSlater]
  refine exists_congr fun lam ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  simp only [neg_mulVec, dotProduct_neg]
  constructor <;> intro h <;> linarith

end HomogSLemma

/-! ### Inhomogeneous Yakubovich $\mathcal{S}$-Lemma (1971) -/

section InhomogSLemma

variable {n : Type*}

/-- **Inhomogeneous Yakubovich $\mathcal{S}$-lemma (block LMI form)**: for symmetric `A B`, vectors
`a b`, and constants `α β` satisfying Slater strict feasibility `∃ x₀, inhomogQuad B b β x₀ < 0`,
the implication `∀ x, inhomogQuad B b β x ≤ 0 → inhomogQuad A a α x ≤ 0` holds if and only if there
exists `lam ≥ 0` such that `homogQuadMatrix A a α - lam • homogQuadMatrix B b β ≤ 0`. -/
theorem sLemma_inhomog_lmi_iff [Fintype n] {A B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) {a b : n → ℝ} {α β : ℝ}
    (hSlater : ∃ x₀ : n → ℝ, inhomogQuad B b β x₀ < 0) :
    (∀ x : n → ℝ, inhomogQuad B b β x ≤ 0 → inhomogQuad A a α x ≤ 0) ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ homogQuadMatrix A a α - lam • homogQuadMatrix B b β ≤ 0 := by
  obtain ⟨x₀, hx₀⟩ := hSlater
  have hSlater_homog :
      ∃ z₀ : n ⊕ Unit → ℝ, z₀ ⬝ᵥ homogQuadMatrix B b β *ᵥ z₀ < 0 :=
    ⟨x₀ ⊕ᵥ fun _ : Unit ↦ 1, by rwa [sumElim_one_dotProduct_homogQuadMatrix_mulVec]⟩
  rw [← sLemma_homog_iff (hA.homogQuadMatrix a α) (hB.homogQuadMatrix b β) hSlater_homog]
  refine ⟨fun himp z hz ↦ ?_, fun hhom x hx ↦ ?_⟩
  · let x : n → ℝ := z ∘ Sum.inl
    let t : ℝ := z (Sum.inr ())
    have hz_eq : z = x ⊕ᵥ fun _ : Unit ↦ t := by ext (i | ⟨⟩) <;> rfl
    rw [hz_eq] at hz ⊢
    by_cases ht : t = 0
    · rw [ht, sumElim_dotProduct_homogQuadMatrix_mulVec] at hz ⊢
      simp only [mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero] at hz ⊢
      let dB : ℝ := 2 * (x ⬝ᵥ B *ᵥ x₀ + b ⬝ᵥ x)
      let σ : ℝ := if 0 ≤ dB then -1 else 1
      have hσ_sq : σ ^ 2 = 1 := by by_cases hd : 0 ≤ dB <;> simp [σ, hd]
      have hσ_dB : σ * dB ≤ 0 := by by_cases hd : 0 ≤ dB <;> simp [σ, hd]; linarith
      refine nonpos_of_forall_nonneg_quad_nonpos
        (q := 2 * (x ⬝ᵥ A *ᵥ x₀ + a ⬝ᵥ x) * σ) (k := inhomogQuad A a α x₀) fun r hr ↦ ?_
      have hBr : inhomogQuad B b β (x₀ + (σ * r) • x) ≤ 0 := by
        rw [inhomogQuad_add_smul hB b β x₀ x (σ * r)]
        have hsq : (σ * r) ^ 2 = r ^ 2 := by rw [mul_pow, hσ_sq, one_mul]
        have hlin : 2 * (x ⬝ᵥ B *ᵥ x₀ + b ⬝ᵥ x) * (σ * r) = (σ * dB) * r := by
          dsimp [dB]; ring
        rw [hsq, hlin]
        nlinarith [sq_nonneg r, mul_nonpos_of_nonpos_of_nonneg hσ_dB hr]
      have hAr := himp (x₀ + (σ * r) • x) hBr
      rw [inhomogQuad_add_smul hA a α x₀ x (σ * r)] at hAr
      have hsq : (σ * r) ^ 2 = r ^ 2 := by rw [mul_pow, hσ_sq, one_mul]
      rw [hsq] at hAr
      linarith
    · rw [sumElim_dotProduct_homogQuadMatrix_mulVec_eq_sq_mul B b β x ht] at hz
      rw [sumElim_dotProduct_homogQuadMatrix_mulVec_eq_sq_mul A a α x ht]
      have htsq : 0 < t ^ 2 := sq_pos_of_ne_zero ht
      have hBx : inhomogQuad B b β (t⁻¹ • x) ≤ 0 := nonpos_of_mul_nonpos_right hz htsq
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt htsq) (himp (t⁻¹ • x) hBx)
  · have h1 := hhom (x ⊕ᵥ fun _ : Unit ↦ 1)
    rw [sumElim_one_dotProduct_homogQuadMatrix_mulVec,
      sumElim_one_dotProduct_homogQuadMatrix_mulVec] at h1
    exact h1 hx

/-- **Inhomogeneous Yakubovich $\mathcal{S}$-lemma (1971)**: for symmetric `A B`, vectors `a b`,
and constants `α β` satisfying Slater strict feasibility `∃ x₀, inhomogQuad B b β x₀ < 0`, the
implication `∀ x, inhomogQuad B b β x ≤ 0 → inhomogQuad A a α x ≤ 0` holds if and only if there
exists `lam ≥ 0` such that `inhomogQuad A a α x ≤ lam * inhomogQuad B b β x` for all `x`. -/
theorem sLemma_inhomog_iff [Fintype n] {A B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) {a b : n → ℝ} {α β : ℝ}
    (hSlater : ∃ x₀ : n → ℝ, inhomogQuad B b β x₀ < 0) :
    (∀ x : n → ℝ, inhomogQuad B b β x ≤ 0 → inhomogQuad A a α x ≤ 0) ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ ∀ x : n → ℝ, inhomogQuad A a α x ≤ lam * inhomogQuad B b β x := by
  rw [sLemma_inhomog_lmi_iff hA hB hSlater]
  refine exists_congr fun lam ↦ and_congr_right fun _ ↦ ?_
  rw [← homogQuadMatrix_smul, ← homogQuadMatrix_sub, homogQuadMatrix_le_zero_iff,
    and_iff_right (hA.sub (hB.smul lam))]
  refine forall_congr' fun x ↦ ?_
  rw [inhomogQuad_sub, inhomogQuad_smul, sub_nonpos]

/-- **Inhomogeneous Yakubovich $\mathcal{S}$-lemma (infeasibility form)**: for symmetric `A B`,
vectors `a b`, and constants `α β` satisfying Slater strict feasibility
`∃ x₀, inhomogQuad B b β x₀ < 0`, the system `inhomogQuad A a α x < 0 ∧ inhomogQuad B b β x ≤ 0`
has no solution if and only if there exists `lam ≥ 0` such that
`0 ≤ inhomogQuad A a α x + lam * inhomogQuad B b β x` for all `x`. -/
theorem sLemma_inhomog_not_exists_lt_iff [Fintype n] {A B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) {a b : n → ℝ} {α β : ℝ}
    (hSlater : ∃ x₀ : n → ℝ, inhomogQuad B b β x₀ < 0) :
    (¬ ∃ x : n → ℝ, inhomogQuad A a α x < 0 ∧ inhomogQuad B b β x ≤ 0) ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ ∀ x : n → ℝ,
        0 ≤ inhomogQuad A a α x + lam * inhomogQuad B b β x := by
  have hlhs :
      (¬ ∃ x : n → ℝ, inhomogQuad A a α x < 0 ∧ inhomogQuad B b β x ≤ 0) ↔
        ∀ x : n → ℝ, inhomogQuad B b β x ≤ 0 → inhomogQuad (-A) (-a) (-α) x ≤ 0 := by
    constructor
    · intro h x hx
      rw [inhomogQuad_neg, neg_nonpos]
      by_contra! hlt
      exact h ⟨x, hlt, hx⟩
    · rintro h ⟨x, hlt, hx⟩
      have hle := h x hx
      rw [inhomogQuad_neg, neg_nonpos] at hle
      linarith
  rw [hlhs, sLemma_inhomog_iff hA.neg hB hSlater]
  refine exists_congr fun lam ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  rw [inhomogQuad_neg]
  constructor <;> intro h <;> linarith

end InhomogSLemma

/-! ### Non-Vacuity and Slater-Sharpness Witnesses on `Fin 2` -/

section Witnesses

/-- Nontrivial `Fin 2` witness for the homogeneous $\mathcal{S}$-lemma: for the indefinite
diagonal matrices `A = diagonal ![1, -2]` and `B = diagonal ![1, -1]`, Slater strict feasibility
holds at `![0, 1]`, `x ⬝ᵥ B *ᵥ x ≤ 0 → x ⬝ᵥ A *ᵥ x ≤ 0` holds for all `x`, and the LMI
`A - lam • B ≤ 0` holds for a nonnegative multiplier `lam ≥ 0`. -/
theorem exists_sLemma_homog_witness_fin_two :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ),
      A.IsSymm ∧ B.IsSymm ∧
      (∃ x₀ : Fin 2 → ℝ, x₀ ⬝ᵥ B *ᵥ x₀ < 0) ∧
      (∀ x : Fin 2 → ℝ, x ⬝ᵥ B *ᵥ x ≤ 0 → x ⬝ᵥ A *ᵥ x ≤ 0) ∧
      ∃ lam : ℝ, 0 ≤ lam ∧ A - lam • B ≤ 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -2]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
  have hA : A.IsSymm := isSymm_diagonal _
  have hB : B.IsSymm := isSymm_diagonal _
  have hSlater : ∃ x₀ : Fin 2 → ℝ, x₀ ⬝ᵥ B *ᵥ x₀ < 0 :=
    ⟨![0, 1], by simp [B, dotProduct, mulVec_diagonal, Fin.sum_univ_two]⟩
  have himp : ∀ x : Fin 2 → ℝ, x ⬝ᵥ B *ᵥ x ≤ 0 → x ⬝ᵥ A *ᵥ x ≤ 0 := fun x hx ↦ by
    simp only [A, B, dotProduct, mulVec_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hx ⊢
    nlinarith [sq_nonneg (x 1)]
  exact ⟨A, B, hA, hB, hSlater, himp, (sLemma_homog_iff hA hB hSlater).mp himp⟩

/-- Nontrivial `Fin 2` witness for the inhomogeneous $\mathcal{S}$-lemma: on the unit disc
`x₀² + x₁² - 1 ≤ 0` (Slater feasible at `0`), the affine linear inequality `x₀ - 1 ≤ 0` holds for
all feasible `x`, yielding a nonnegative multiplier `lam ≥ 0` certifying both the pointwise and
block LMI forms. -/
theorem exists_sLemma_inhomog_witness_fin_two :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2 → ℝ) (α β : ℝ),
      A.IsSymm ∧ B.IsSymm ∧
      (∃ x₀ : Fin 2 → ℝ, inhomogQuad B b β x₀ < 0) ∧
      (∀ x : Fin 2 → ℝ, inhomogQuad B b β x ≤ 0 → inhomogQuad A a α x ≤ 0) ∧
      ∃ lam : ℝ, 0 ≤ lam ∧ homogQuadMatrix A a α - lam • homogQuadMatrix B b β ≤ 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 0
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let a : Fin 2 → ℝ := ![1 / 2, 0]
  let b : Fin 2 → ℝ := 0
  let α : ℝ := -1
  let β : ℝ := -1
  have hA : A.IsSymm := isSymm_zero
  have hB : B.IsSymm := isSymm_one
  have hSlater : ∃ x₀ : Fin 2 → ℝ, inhomogQuad B b β x₀ < 0 := ⟨0, by simp [β]⟩
  have himp : ∀ x : Fin 2 → ℝ, inhomogQuad B b β x ≤ 0 → inhomogQuad A a α x ≤ 0 := fun x hx ↦ by
    simp only [inhomogQuad_apply, A, B, a, b, α, β, zero_mulVec, one_mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hx ⊢
    nlinarith [sq_nonneg (x 0 - 1), sq_nonneg (x 1)]
  exact ⟨A, B, a, b, α, β, hA, hB, hSlater, himp,
    (sLemma_inhomog_lmi_iff hA hB hSlater).mp himp⟩

/-- Sharpness of Slater's condition in the homogeneous $\mathcal{S}$-lemma on `Fin 2`: with
`B = diagonal ![1, 0]` (`x₀² ≥ 0`, so Slater fails) and `A = Matrix.of fun i j ↦ if i = j then 0
else 1` (`2 x₀ x₁`), the implication `x ⬝ᵥ B *ᵥ x ≤ 0 → x ⬝ᵥ A *ᵥ x ≤ 0` holds for all `x`, yet no
`lam ≥ 0` satisfies `A - lam • B ≤ 0`. -/
theorem exists_sLemma_homog_slater_sharpness_fin_two :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ),
      A.IsSymm ∧ B.IsSymm ∧
      (¬ ∃ x₀ : Fin 2 → ℝ, x₀ ⬝ᵥ B *ᵥ x₀ < 0) ∧
      (∀ x : Fin 2 → ℝ, x ⬝ᵥ B *ᵥ x ≤ 0 → x ⬝ᵥ A *ᵥ x ≤ 0) ∧
      ¬ ∃ lam : ℝ, 0 ≤ lam ∧ A - lam • B ≤ 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  have hA : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hB : B.IsSymm := isSymm_diagonal _
  have hQuadB : ∀ x : Fin 2 → ℝ, x ⬝ᵥ B *ᵥ x = x 0 ^ 2 := fun x ↦ by
    simp [B, dotProduct, mulVec_diagonal, Fin.sum_univ_two, sq]
  have hQuadA : ∀ x : Fin 2 → ℝ, x ⬝ᵥ A *ᵥ x = 2 * x 0 * x 1 := fun x ↦ by
    simp [A, dotProduct, mulVec, Fin.sum_univ_two]
    ring
  refine ⟨A, B, hA, hB, ?_, ?_, ?_⟩
  · rintro ⟨x₀, hx₀⟩
    rw [hQuadB] at hx₀
    linarith [sq_nonneg (x₀ 0)]
  · intro x hx
    rw [hQuadB] at hx
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0)]
    rw [hQuadA, hx0]
    norm_num
  · rintro ⟨lam, hlam, hLMI⟩
    have htest := dotProduct_mulVec_nonpos_of_le_zero hLMI ![1, lam + 1]
    simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hQuadA,
      hQuadB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at htest
    linarith

/-- Sharpness of Slater's condition in the inhomogeneous $\mathcal{S}$-lemma on `Fin 2`: for
`x₀² + x₁² ≤ 0 → x₀ ≤ 0`, Slater strict feasibility fails, the implication holds for every
`x : Fin 2 → ℝ`, yet no `lam ≥ 0` satisfies `inhomogQuad A a α x ≤ lam * inhomogQuad B b β x` for
all `x`. -/
theorem exists_sLemma_inhomog_slater_sharpness_fin_two :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2 → ℝ) (α β : ℝ),
      A.IsSymm ∧ B.IsSymm ∧
      (¬ ∃ x₀ : Fin 2 → ℝ, inhomogQuad B b β x₀ < 0) ∧
      (∀ x : Fin 2 → ℝ, inhomogQuad B b β x ≤ 0 → inhomogQuad A a α x ≤ 0) ∧
      ¬ ∃ lam : ℝ, 0 ≤ lam ∧
        ∀ x : Fin 2 → ℝ, inhomogQuad A a α x ≤ lam * inhomogQuad B b β x := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 0
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let a : Fin 2 → ℝ := ![1 / 2, 0]
  let b : Fin 2 → ℝ := 0
  let α : ℝ := 0
  let β : ℝ := 0
  have hQuadB : ∀ x : Fin 2 → ℝ, inhomogQuad B b β x = x 0 ^ 2 + x 1 ^ 2 := fun x ↦ by
    simp [inhomogQuad_apply, B, b, β, dotProduct, Fin.sum_univ_two, sq]
  have hQuadA : ∀ x : Fin 2 → ℝ, inhomogQuad A a α x = x 0 := fun x ↦ by
    simp [inhomogQuad_apply, A, a, α, dotProduct, Fin.sum_univ_two]
  refine ⟨A, B, a, b, α, β, isSymm_zero, isSymm_one, ?_, ?_, ?_⟩
  · rintro ⟨x₀, hx₀⟩
    rw [hQuadB] at hx₀
    linarith [sq_nonneg (x₀ 0), sq_nonneg (x₀ 1)]
  · intro x hx
    rw [hQuadB] at hx
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    rw [hQuadA, hx0]
  · rintro ⟨lam, hlam, hle⟩
    let t : ℝ := 1 / (lam + 1)
    have ht_pos : 0 < t := by positivity
    have htest := hle ![t, 0]
    rw [hQuadA, hQuadB] at htest
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at htest
    have hmul : t * (lam + 1) = 1 := by
      dsimp [t]
      field_simp [show lam + 1 ≠ 0 by linarith]
    nlinarith

end Witnesses

end Matrix
