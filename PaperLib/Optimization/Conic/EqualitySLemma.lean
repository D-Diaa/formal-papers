module

public import PaperLib.Optimization.Conic.YakubovichSLemma

import PaperLib.Optimization.Conic.Duality

/-!
# Beck's Nonnegative Quadratic LMI and the $\mathcal{S}$-Lemma with Equality

For finite-dimensional real symmetric matrices `Matrix n n ℝ` (`[Fintype n]`), this module
establishes Beck's positive-semidefinite block linear matrix inequality (LMI) characterization of
globally nonnegative inhomogeneous quadratic forms and proves the Xia--Wang--Sheu (2016)
$\mathcal{S}$-lemma with equality in full generality, together with `Fin 2` sharpness
counterexamples:

1. **Positive-semidefinite block LMI for nonnegative inhomogeneous quadratics**:
   `Matrix.homogQuadMatrix_posSemidef_iff` proves `(homogQuadMatrix Q b c).PosSemidef ↔
   Q.IsSymm ∧ ∀ x : n → ℝ, 0 ≤ inhomogQuad Q b c x` by negation reduction to
   `Matrix.homogQuadMatrix_le_zero_iff`.
2. **$\mathcal{S}$-lemma with equality (Xia--Wang--Sheu 2016)**:
   assuming `Q₁.IsSymm`, `Q₂.IsSymm`, `Q₂ ≠ 0`, and two-sided sign change of
   `h(x) = inhomogQuad Q₂ p₂ q₂ x` (`∃ x₀, 0 < h x₀` and `∃ x₁, h x₁ < 0`), the quadratic
   implication `∀ x, h x = 0 → 0 ≤ inhomogQuad Q₁ p₁ q₁ x` holds if and only if there exists an
   unconstrained scalar multiplier `lam : ℝ` such that `0 ≤ inhomogQuad Q₁ p₁ q₁ x + lam * h x`
   for all `x` (`Matrix.sLemma_equality_iff`), with equivalent strict-infeasibility and block LMI
   formulations (`Matrix.sLemma_equality_not_exists_lt_iff`, `Matrix.sLemma_equality_lmi_iff`,
   `Matrix.sLemma_equality_lmi_not_exists_lt_iff`).
3. **Sharpness counterexamples on `Fin 2`**:
   explicit counterexamples showing that both `Q₂ ≠ 0` and two-sided sign change of `h` are
   indispensable.

## Main declarations

- `Matrix.homogQuadMatrix_posSemidef_iff`: positive-semidefinite block LMI characterization of
  globally nonnegative inhomogeneous quadratic forms.
- `Matrix.sLemma_equality_iff`, `Matrix.sLemma_equality_not_exists_lt_iff`,
  `Matrix.sLemma_equality_lmi_iff`, `Matrix.sLemma_equality_lmi_not_exists_lt_iff`: exact
  equality-constrained $\mathcal{S}$-lemma in pointwise, infeasibility, and block LMI forms.
- `Matrix.exists_sLemma_equality_zero_quad_sharpness_fin_two`,
  `Matrix.exists_sLemma_equality_sign_sharpness_fin_two`: concrete `Fin 2` sharpness
  counterexamples.
-/

public section

open Set
open scoped Matrix MatrixOrder Pointwise

namespace Matrix

/-! ### Beck's Positive-Semidefinite Block LMI Characterization -/

section HomogQuadPosSemidef

variable {n : Type*}

/-- The homogenized block matrix `Matrix.homogQuadMatrix Q b c` is positive semidefinite if and
only if `Q` is symmetric and `0 ≤ inhomogQuad Q b c x` for every `x : n → ℝ`. -/
theorem homogQuadMatrix_posSemidef_iff [Fintype n] {Q : Matrix n n ℝ} {b : n → ℝ} {c : ℝ} :
    (homogQuadMatrix Q b c).PosSemidef ↔
      Q.IsSymm ∧ ∀ x : n → ℝ, 0 ≤ inhomogQuad Q b c x := by
  have hle : (homogQuadMatrix Q b c).PosSemidef ↔ homogQuadMatrix (-Q) (-b) (-c) ≤ 0 := by
    have hneg : homogQuadMatrix (-Q) (-b) (-c) = -homogQuadMatrix Q b c := by
      simpa using homogQuadMatrix_smul (-1 : ℝ) Q b c
    rw [hneg, Matrix.le_iff, zero_sub, neg_neg]
  rw [hle, homogQuadMatrix_le_zero_iff]
  refine and_congr ⟨fun h ↦ by simpa using h.neg, IsSymm.neg⟩ (forall_congr' fun x ↦ ?_)
  rw [inhomogQuad_neg, neg_nonpos]

end HomogQuadPosSemidef

/-! ### Xia–Wang–Sheu $\mathcal{S}$-Lemma with Equality -/

section EqualitySLemma

variable {n : Type*}

private lemma dotProduct_mulVec_comm_of_isSymm [Fintype n] {Q : Matrix n n ℝ} (hQ : Q.IsSymm)
    (x y : n → ℝ) : x ⬝ᵥ Q *ᵥ y = y ⬝ᵥ Q *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hQ.eq, dotProduct_comm]

private lemma nonneg_at_zero_of_forall_inv_nat_nonneg {P : ℝ → ℝ} (hP : Continuous P)
    (hnonneg : ∀ k : ℕ, 0 ≤ P (1 / ((k : ℝ) + 1))) : 0 ≤ P 0 :=
  ge_of_tendsto ((hP.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat)
    (Filter.Eventually.of_forall hnonneg)

private lemma nonneg_of_forall_quad_nonneg {a b c : ℝ}
    (h : ∀ s : ℝ, 0 ≤ a * s ^ 2 + b * s + c) : 0 ≤ a := by
  have h0 := nonneg_at_zero_of_forall_inv_nat_nonneg
    (P := fun ε ↦ a + b * ε + c * ε ^ 2) (by fun_prop) fun k ↦ by
    have hden : (k : ℝ) + 1 ≠ 0 := by positivity
    have hs := h ((k : ℝ) + 1)
    have heq : a + b * (1 / ((k : ℝ) + 1)) + c * (1 / ((k : ℝ) + 1)) ^ 2 =
        (1 / ((k : ℝ) + 1)) ^ 2 * (a * ((k : ℝ) + 1) ^ 2 + b * ((k : ℝ) + 1) + c) := by
      field_simp [hden]
    rw [heq]
    exact mul_nonneg (sq_nonneg _) hs
  simpa using h0

private lemma exists_root_inhomogQuad [Fintype n] {Q : Matrix n n ℝ} (hQ : Q.IsSymm)
    (p : n → ℝ) (q : ℝ) {x₀ x₁ : n → ℝ} (hx₀ : 0 < inhomogQuad Q p q x₀)
    (hx₁ : inhomogQuad Q p q x₁ < 0) :
    ∃ x₀' : n → ℝ, inhomogQuad Q p q x₀' = 0 := by
  let γ : ℝ → ℝ := fun s ↦ inhomogQuad Q p q (x₁ + s • (x₀ - x₁))
  have hγ_eq : γ = fun s ↦ ((x₀ - x₁) ⬝ᵥ Q *ᵥ (x₀ - x₁)) * s ^ 2 +
      2 * ((x₀ - x₁) ⬝ᵥ Q *ᵥ x₁ + p ⬝ᵥ (x₀ - x₁)) * s + inhomogQuad Q p q x₁ := by
    funext s
    exact inhomogQuad_add_smul hQ p q x₁ (x₀ - x₁) s
  have hcont : Continuous γ := by
    rw [hγ_eq]
    fun_prop
  have hγ0 : γ 0 = inhomogQuad Q p q x₁ := by
    dsimp [γ]
    rw [zero_smul, add_zero]
  have hγ1 : γ 1 = inhomogQuad Q p q x₀ := by
    dsimp [γ]
    rw [one_smul, add_sub_cancel]
  have hmem : (0 : ℝ) ∈ Icc (γ 0) (γ 1) := ⟨by linarith, by linarith⟩
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn hmem
  exact ⟨x₁ + s • (x₀ - x₁), hs⟩

private lemma exists_dotProduct_mulVec_ne_zero [Fintype n] {Q : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hQ_ne : Q ≠ 0) :
    ∃ v : n → ℝ, v ⬝ᵥ Q *ᵥ v ≠ 0 := by
  classical
  by_contra! hzero
  apply hQ_ne
  ext i j
  have hii : (Pi.single i (1 : ℝ)) ⬝ᵥ Q *ᵥ (Pi.single i 1) = 0 := hzero _
  have hjj : (Pi.single j (1 : ℝ)) ⬝ᵥ Q *ᵥ (Pi.single j 1) = 0 := hzero _
  have hij : (Pi.single i (1 : ℝ) + Pi.single j 1) ⬝ᵥ
      Q *ᵥ (Pi.single i (1 : ℝ) + Pi.single j 1) = 0 := hzero _
  have hcross : (Pi.single i (1 : ℝ)) ⬝ᵥ Q *ᵥ (Pi.single j 1) = Q i j := by
    simp [dotProduct, mulVec, Pi.single_apply]
  have hsym : (Pi.single j (1 : ℝ)) ⬝ᵥ Q *ᵥ (Pi.single i 1) = Q i j := by
    rw [dotProduct_mulVec_comm_of_isSymm hQ, hcross]
  simp only [mulVec_add, dotProduct_add, add_dotProduct, hcross, hsym, hii, hjj] at hij
  simp only [Matrix.zero_apply]
  linarith

private lemma inhomogQuad_add_smul_add_smul [Fintype n] {Q : Matrix n n ℝ} (hQ : Q.IsSymm)
    (b : n → ℝ) (c : ℝ) (x v d : n → ℝ) (r s : ℝ) :
    inhomogQuad Q b c (x + r • v + s • d) =
      (d ⬝ᵥ Q *ᵥ d) * s ^ 2 + 2 * ((d ⬝ᵥ Q *ᵥ x + b ⬝ᵥ d) + r * (d ⬝ᵥ Q *ᵥ v)) * s +
        ((v ⬝ᵥ Q *ᵥ v) * r ^ 2 + 2 * (v ⬝ᵥ Q *ᵥ x + b ⬝ᵥ v) * r + inhomogQuad Q b c x) := by
  rw [inhomogQuad_add_smul hQ b c (x + r • v) d s,
    inhomogQuad_add_smul hQ b c x v r, mulVec_add, mulVec_smul,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

private lemma nonneg_quad_of_line_zero [Fintype n] {Q₁ Q₂ : Matrix n n ℝ}
    (hQ₁ : Q₁.IsSymm) (hQ₂ : Q₂.IsSymm) {p₁ p₂ : n → ℝ} {q₁ q₂ : ℝ}
    (himp : ∀ x : n → ℝ, inhomogQuad Q₂ p₂ q₂ x = 0 → 0 ≤ inhomogQuad Q₁ p₁ q₁ x)
    {y d : n → ℝ} (hy : inhomogQuad Q₂ p₂ q₂ y = 0) (hd : d ⬝ᵥ Q₂ *ᵥ d = 0)
    (hlin : d ⬝ᵥ Q₂ *ᵥ y + p₂ ⬝ᵥ d = 0) :
    0 ≤ d ⬝ᵥ Q₁ *ᵥ d := by
  refine nonneg_of_forall_quad_nonneg (b := 2 * (d ⬝ᵥ Q₁ *ᵥ y + p₁ ⬝ᵥ d))
    (c := inhomogQuad Q₁ p₁ q₁ y) fun s ↦ ?_
  have hQ₂s : inhomogQuad Q₂ p₂ q₂ (y + s • d) = 0 := by
    rw [inhomogQuad_add_smul hQ₂ p₂ q₂ y d s, hd, hlin, hy]
    ring
  have hQ₁s := himp (y + s • d) hQ₂s
  rwa [inhomogQuad_add_smul hQ₁ p₁ q₁ y d s] at hQ₁s

private lemma recession_quad_nonneg_of_mulVec_ne_zero [Fintype n] {Q₁ Q₂ : Matrix n n ℝ}
    (hQ₁ : Q₁.IsSymm) (hQ₂ : Q₂.IsSymm) {p₁ p₂ : n → ℝ} {q₁ q₂ : ℝ}
    (himp : ∀ x : n → ℝ, inhomogQuad Q₂ p₂ q₂ x = 0 → 0 ≤ inhomogQuad Q₁ p₁ q₁ x)
    {x₀' d : n → ℝ} (hx₀' : inhomogQuad Q₂ p₂ q₂ x₀' = 0) (hd : d ⬝ᵥ Q₂ *ᵥ d = 0)
    (hw_ne : Q₂ *ᵥ d ≠ 0) :
    0 ≤ d ⬝ᵥ Q₁ *ᵥ d := by
  let w : n → ℝ := Q₂ *ᵥ d
  let κ : ℝ := d ⬝ᵥ Q₂ *ᵥ w
  have hκ_eq : κ = w ⬝ᵥ w := by
    dsimp [κ]
    rw [dotProduct_mulVec_comm_of_isSymm hQ₂ d w]
  have hκ_pos : 0 < κ := by
    rw [hκ_eq]
    by_contra! hle
    have hw0 : w = 0 := by
      ext i
      have hterm : w i * w i ≤ ∑ j : n, w j * w j :=
        Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (w j)) (Finset.mem_univ i)
      have hi : w i * w i = 0 := le_antisymm (hterm.trans hle) (mul_self_nonneg (w i))
      exact mul_self_eq_zero.mp hi
    exact hw_ne hw0
  let a : ℝ := d ⬝ᵥ Q₂ *ᵥ x₀' + p₂ ⬝ᵥ d
  by_cases ha : a = 0
  · exact nonneg_quad_of_line_zero hQ₁ hQ₂ himp hx₀' hd ha
  · let t₀ : ℝ := -a / κ
    let x₁' : n → ℝ := x₀' + t₀ • w
    have hx₁'_lin : d ⬝ᵥ Q₂ *ᵥ x₁' + p₂ ⬝ᵥ d = 0 := by
      dsimp [x₁', t₀]
      rw [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hκ_def : d ⬝ᵥ Q₂ *ᵥ w = κ := rfl
      rw [hκ_def]
      dsimp [a]
      field_simp [hκ_pos.ne']
      ring
    let c₀ : ℝ := inhomogQuad Q₂ p₂ q₂ x₁'
    by_cases hc₀ : c₀ = 0
    · exact nonneg_quad_of_line_zero hQ₁ hQ₂ himp hc₀ hd hx₁'_lin
    · let h2 : ℝ → ℝ := fun ε ↦
        (w ⬝ᵥ Q₂ *ᵥ w) * ε ^ 2 + 2 * (w ⬝ᵥ Q₂ *ᵥ x₁' + p₂ ⬝ᵥ w) * ε + c₀
      let u : ℝ → ℝ := fun ε ↦ -h2 ε / (2 * κ)
      let P : ℝ → ℝ := fun ε ↦
        (d ⬝ᵥ Q₁ *ᵥ d) * (u ε) ^ 2 +
          2 * (ε * (d ⬝ᵥ Q₁ *ᵥ x₁' + p₁ ⬝ᵥ d) + ε ^ 2 * (d ⬝ᵥ Q₁ *ᵥ w)) * (u ε) +
          ε ^ 2 * ((w ⬝ᵥ Q₁ *ᵥ w) * ε ^ 2 + 2 * (w ⬝ᵥ Q₁ *ᵥ x₁' + p₁ ⬝ᵥ w) * ε +
            inhomogQuad Q₁ p₁ q₁ x₁')
      have hP_cont : Continuous P := by
        dsimp [P, u, h2]
        fun_prop
      have hP_nonneg : ∀ k : ℕ, 0 ≤ P (1 / ((k : ℝ) + 1)) := fun k ↦ by
        let ε : ℝ := 1 / ((k : ℝ) + 1)
        have hε_ne : ε ≠ 0 := by positivity
        let s : ℝ := u ε / ε
        have hQ₂_zero : inhomogQuad Q₂ p₂ q₂ (x₁' + ε • w + s • d) = 0 := by
          rw [inhomogQuad_add_smul_add_smul hQ₂ p₂ q₂ x₁' w d ε s, hd, hx₁'_lin, zero_add]
          change 0 * s ^ 2 + 2 * (ε * κ) * s + h2 ε = 0
          dsimp [s, u]
          field_simp [hε_ne, hκ_pos.ne']
          ring
        have hQ₁_nonneg := himp (x₁' + ε • w + s • d) hQ₂_zero
        have hP_eq : P ε = ε ^ 2 * inhomogQuad Q₁ p₁ q₁ (x₁' + ε • w + s • d) := by
          rw [inhomogQuad_add_smul_add_smul hQ₁ p₁ q₁ x₁' w d ε s]
          dsimp [P, s]
          field_simp [hε_ne]
        rw [hP_eq]
        exact mul_nonneg (sq_nonneg ε) hQ₁_nonneg
      have hP0 := nonneg_at_zero_of_forall_inv_nat_nonneg hP_cont hP_nonneg
      have hP0_eq : P 0 = (d ⬝ᵥ Q₁ *ᵥ d) * (-c₀ / (2 * κ)) ^ 2 := by
        dsimp [P, u, h2]
        ring
      rw [hP0_eq] at hP0
      have hsq_pos : 0 < (-c₀ / (2 * κ)) ^ 2 := by
        apply sq_pos_of_ne_zero
        exact div_ne_zero (neg_ne_zero.mpr hc₀) (mul_ne_zero two_ne_zero hκ_pos.ne')
      exact nonneg_of_mul_nonneg_left hP0 hsq_pos

private lemma recession_quad_nonneg_of_mulVec_eq_zero [Fintype n] {Q₁ Q₂ : Matrix n n ℝ}
    (hQ₁ : Q₁.IsSymm) (hQ₂ : Q₂.IsSymm) (hQ₂_ne : Q₂ ≠ 0) {p₁ p₂ : n → ℝ} {q₁ q₂ : ℝ}
    (himp : ∀ x : n → ℝ, inhomogQuad Q₂ p₂ q₂ x = 0 → 0 ≤ inhomogQuad Q₁ p₁ q₁ x)
    {x₀' d : n → ℝ} (hx₀' : inhomogQuad Q₂ p₂ q₂ x₀' = 0) (hd_vec : Q₂ *ᵥ d = 0) :
    0 ≤ d ⬝ᵥ Q₁ *ᵥ d := by
  have hd : d ⬝ᵥ Q₂ *ᵥ d = 0 := by rw [hd_vec, dotProduct_zero]
  have hd_orth : ∀ y : n → ℝ, d ⬝ᵥ Q₂ *ᵥ y = 0 := fun y ↦ by
    rw [dotProduct_mulVec_comm_of_isSymm hQ₂ d y, hd_vec, dotProduct_zero]
  by_cases hp₂d : p₂ ⬝ᵥ d = 0
  · refine nonneg_quad_of_line_zero hQ₁ hQ₂ himp hx₀' hd ?_
    rw [hd_orth, zero_add, hp₂d]
  · obtain ⟨v, hv⟩ := exists_dotProduct_mulVec_ne_zero hQ₂ hQ₂_ne
    let α₂ : ℝ := -(v ⬝ᵥ Q₂ *ᵥ v) / (2 * (p₂ ⬝ᵥ d))
    let α₁ : ℝ := -(v ⬝ᵥ Q₂ *ᵥ x₀' + p₂ ⬝ᵥ v) / (p₂ ⬝ᵥ d)
    let P : ℝ → ℝ := fun ε ↦
      (d ⬝ᵥ Q₁ *ᵥ d) * (α₂ + α₁ * ε) ^ 2 +
        2 * (ε ^ 2 * (d ⬝ᵥ Q₁ *ᵥ x₀' + p₁ ⬝ᵥ d) + ε * (d ⬝ᵥ Q₁ *ᵥ v)) * (α₂ + α₁ * ε) +
        (ε ^ 2 * (v ⬝ᵥ Q₁ *ᵥ v) + 2 * ε ^ 3 * (v ⬝ᵥ Q₁ *ᵥ x₀' + p₁ ⬝ᵥ v) +
          ε ^ 4 * inhomogQuad Q₁ p₁ q₁ x₀')
    have hP_cont : Continuous P := by
      dsimp [P]
      fun_prop
    have hP_nonneg : ∀ k : ℕ, 0 ≤ P (1 / ((k : ℝ) + 1)) := fun k ↦ by
      let ε : ℝ := 1 / ((k : ℝ) + 1)
      have hε_ne : ε ≠ 0 := by positivity
      let r : ℝ := ε⁻¹
      let s : ℝ := α₂ * r ^ 2 + α₁ * r
      have hQ₂_zero : inhomogQuad Q₂ p₂ q₂ (x₀' + r • v + s • d) = 0 := by
        rw [inhomogQuad_add_smul_add_smul hQ₂ p₂ q₂ x₀' v d r s, hd, hd_orth x₀', hd_orth v, hx₀']
        dsimp [s, α₂, α₁]
        field_simp [hp₂d]
        ring
      have hQ₁_nonneg := himp (x₀' + r • v + s • d) hQ₂_zero
      have hP_eq : P ε = ε ^ 4 * inhomogQuad Q₁ p₁ q₁ (x₀' + r • v + s • d) := by
        rw [inhomogQuad_add_smul_add_smul hQ₁ p₁ q₁ x₀' v d r s]
        dsimp [P, s, r]
        field_simp [hε_ne]
      rw [hP_eq]
      exact mul_nonneg (pow_nonneg (by positivity) 4) hQ₁_nonneg
    have hP0 := nonneg_at_zero_of_forall_inv_nat_nonneg hP_cont hP_nonneg
    have hP0_eq : P 0 = (d ⬝ᵥ Q₁ *ᵥ d) * α₂ ^ 2 := by
      dsimp [P]
      ring
    rw [hP0_eq] at hP0
    have hα₂_sq : 0 < α₂ ^ 2 := by
      apply sq_pos_of_ne_zero
      dsimp [α₂]
      exact div_ne_zero (neg_ne_zero.mpr hv) (mul_ne_zero two_ne_zero hp₂d)
    exact nonneg_of_mul_nonneg_left hP0 hα₂_sq

private lemma recession_quad_nonneg [Fintype n] {Q₁ Q₂ : Matrix n n ℝ}
    (hQ₁ : Q₁.IsSymm) (hQ₂ : Q₂.IsSymm) (hQ₂_ne : Q₂ ≠ 0) {p₁ p₂ : n → ℝ} {q₁ q₂ : ℝ}
    (hPos : ∃ x₀ : n → ℝ, 0 < inhomogQuad Q₂ p₂ q₂ x₀)
    (hNeg : ∃ x₁ : n → ℝ, inhomogQuad Q₂ p₂ q₂ x₁ < 0)
    (himp : ∀ x : n → ℝ, inhomogQuad Q₂ p₂ q₂ x = 0 → 0 ≤ inhomogQuad Q₁ p₁ q₁ x) :
    ∀ d : n → ℝ, d ⬝ᵥ Q₂ *ᵥ d = 0 → 0 ≤ d ⬝ᵥ Q₁ *ᵥ d := by
  obtain ⟨x₀, hx₀⟩ := hPos
  obtain ⟨x₁, hx₁⟩ := hNeg
  obtain ⟨x₀', hx₀'⟩ := exists_root_inhomogQuad hQ₂ p₂ q₂ hx₀ hx₁
  intro d hd
  by_cases hw : Q₂ *ᵥ d = 0
  · exact recession_quad_nonneg_of_mulVec_eq_zero hQ₁ hQ₂ hQ₂_ne himp hx₀' hw
  · exact recession_quad_nonneg_of_mulVec_ne_zero hQ₁ hQ₂ himp hx₀' hd hw

private lemma homogQuadMatrix_eq_zero_imp_nonneg [Fintype n] {Q₁ Q₂ : Matrix n n ℝ}
    (hQ₁ : Q₁.IsSymm) (hQ₂ : Q₂.IsSymm) (hQ₂_ne : Q₂ ≠ 0) {p₁ p₂ : n → ℝ} {q₁ q₂ : ℝ}
    (hPos : ∃ x₀ : n → ℝ, 0 < inhomogQuad Q₂ p₂ q₂ x₀)
    (hNeg : ∃ x₁ : n → ℝ, inhomogQuad Q₂ p₂ q₂ x₁ < 0)
    (himp : ∀ x : n → ℝ, inhomogQuad Q₂ p₂ q₂ x = 0 → 0 ≤ inhomogQuad Q₁ p₁ q₁ x) :
    ∀ z : n ⊕ Unit → ℝ,
      z ⬝ᵥ homogQuadMatrix Q₂ p₂ q₂ *ᵥ z = 0 → 0 ≤ z ⬝ᵥ homogQuadMatrix Q₁ p₁ q₁ *ᵥ z := by
  have hrec := recession_quad_nonneg hQ₁ hQ₂ hQ₂_ne hPos hNeg himp
  intro z hz
  let x : n → ℝ := z ∘ Sum.inl
  let t : ℝ := z (Sum.inr ())
  have hz_eq : z = x ⊕ᵥ fun _ : Unit ↦ t := by ext (i | ⟨⟩) <;> rfl
  rw [hz_eq] at hz ⊢
  by_cases ht : t = 0
  · rw [ht, sumElim_dotProduct_homogQuadMatrix_mulVec] at hz ⊢
    simp only [mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero] at hz ⊢
    exact hrec x hz
  · rw [sumElim_dotProduct_homogQuadMatrix_mulVec_eq_sq_mul Q₂ p₂ q₂ x ht] at hz
    rw [sumElim_dotProduct_homogQuadMatrix_mulVec_eq_sq_mul Q₁ p₁ q₁ x ht]
    have htsq : 0 < t ^ 2 := sq_pos_of_ne_zero ht
    have hQ₂_eq : inhomogQuad Q₂ p₂ q₂ (t⁻¹ • x) = 0 :=
      (mul_eq_zero.mp hz).resolve_left htsq.ne'
    exact mul_nonneg (sq_nonneg t) (himp (t⁻¹ • x) hQ₂_eq)

/-- **Xia--Wang--Sheu $\mathcal{S}$-lemma with equality (pointwise form)**: for symmetric real
matrices `Q₁` and `Q₂` with `Q₂ ≠ 0` such that `h(x) = inhomogQuad Q₂ p₂ q₂ x` takes both strictly
positive and strictly negative values, the implication `h x = 0 → 0 ≤ inhomogQuad Q₁ p₁ q₁ x`
holds for all `x` if and only if there exists `lam : ℝ` such that
`0 ≤ inhomogQuad Q₁ p₁ q₁ x + lam * inhomogQuad Q₂ p₂ q₂ x` for all `x`. -/
theorem sLemma_equality_iff [Fintype n] {Q₁ Q₂ : Matrix n n ℝ}
    (hQ₁ : Q₁.IsSymm) (hQ₂ : Q₂.IsSymm) (hQ₂_ne : Q₂ ≠ 0)
    {p₁ p₂ : n → ℝ} {q₁ q₂ : ℝ}
    (hPos : ∃ x₀ : n → ℝ, 0 < inhomogQuad Q₂ p₂ q₂ x₀)
    (hNeg : ∃ x₁ : n → ℝ, inhomogQuad Q₂ p₂ q₂ x₁ < 0) :
    (∀ x : n → ℝ, inhomogQuad Q₂ p₂ q₂ x = 0 → 0 ≤ inhomogQuad Q₁ p₁ q₁ x) ↔
      ∃ lam : ℝ, ∀ x : n → ℝ, 0 ≤ inhomogQuad Q₁ p₁ q₁ x + lam * inhomogQuad Q₂ p₂ q₂ x := by
  refine ⟨fun himp ↦ ?_, fun ⟨lam, hle⟩ x hx ↦ ?_⟩
  · let M₁ : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ := homogQuadMatrix Q₁ p₁ q₁
    let M₂ : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ := homogQuadMatrix Q₂ p₂ q₂
    have hhom := homogQuadMatrix_eq_zero_imp_nonneg hQ₁ hQ₂ hQ₂_ne hPos hNeg himp
    let K : Set (ℝ × ℝ) := Set.range fun z : n ⊕ Unit → ℝ ↦ (z ⬝ᵥ M₁ *ᵥ z, z ⬝ᵥ M₂ *ᵥ z)
    let S : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ {(0 : ℝ)}
    let W₀ : Set (ℝ × ℝ) := K + S
    let e : (ℝ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun p := WithLp.toLp 2 ![p.1, p.2]
        map_add' p q := by ext i; fin_cases i <;> simp
        map_smul' r p := by ext i; fin_cases i <;> simp
        invFun v := (v 0, v 1)
        left_inv p := by simp
        right_inv v := by ext i; fin_cases i <;> rfl }
    let W : Set (EuclideanSpace ℝ (Fin 2)) := e '' W₀
    have hK_conv : Convex ℝ K :=
      convex_image_quadFormPair (hQ₁.homogQuadMatrix p₁ q₁) (hQ₂.homogQuadMatrix p₂ q₂)
    have hS_conv : Convex ℝ S := (convex_Ioi (0 : ℝ)).prod (convex_singleton (0 : ℝ))
    have hW_conv : Convex ℝ W := (hK_conv.add hS_conv).linear_image e.toLinearMap
    have h10_mem : ((1 : ℝ), (0 : ℝ)) ∈ W₀ :=
      ⟨(0, 0), ⟨0, by simp⟩, (1, 0), ⟨zero_lt_one, rfl⟩, by simp⟩
    have hW_ne : W.Nonempty := ⟨e (1, 0), (1, 0), h10_mem, rfl⟩
    have h0_not_W : (0 : EuclideanSpace ℝ (Fin 2)) ∉ W := by
      rintro ⟨p, ⟨_, ⟨z, rfl⟩, ⟨s, t⟩, ⟨hs : 0 < s, ht : t = 0⟩, hp⟩, he⟩
      have hp0 : p = 0 := e.injective (he.trans (map_zero e).symm)
      subst hp0
      have h1 : z ⬝ᵥ M₁ *ᵥ z + s = 0 := congrArg Prod.fst hp
      have h2 : z ⬝ᵥ M₂ *ᵥ z + t = 0 := congrArg Prod.snd hp
      rw [ht, add_zero] at h2
      have hz1 := hhom z h2
      linarith
    obtain ⟨v, hv_ne, hv_nonneg⟩ := Convex.exists_ne_zero_forall_inner_nonneg hW_conv hW_ne h0_not_W
    let α : ℝ := v 0
    let β : ℝ := v 1
    have hinner : ∀ u₁ u₂ : ℝ, inner ℝ v (e (u₁, u₂)) = α * u₁ + β * u₂ := fun u₁ u₂ ↦ by
      simp only [e, LinearEquiv.coe_mk, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_two]
      dsimp [α, β]
      ring
    have hz_pos : ∀ z : n ⊕ Unit → ℝ, ∀ s : ℝ, 0 < s →
        0 ≤ α * (z ⬝ᵥ M₁ *ᵥ z + s) + β * (z ⬝ᵥ M₂ *ᵥ z) := fun z s hs ↦ by
      have hmem : e (z ⬝ᵥ M₁ *ᵥ z + s, z ⬝ᵥ M₂ *ᵥ z) ∈ W :=
        ⟨(z ⬝ᵥ M₁ *ᵥ z + s, z ⬝ᵥ M₂ *ᵥ z),
          ⟨_, ⟨z, rfl⟩, (s, 0), ⟨hs, rfl⟩, Prod.ext rfl (add_zero _)⟩, rfl⟩
      have hle := hv_nonneg _ hmem
      rwa [hinner] at hle
    have hz_nonneg : ∀ z : n ⊕ Unit → ℝ, 0 ≤ α * (z ⬝ᵥ M₁ *ᵥ z) + β * (z ⬝ᵥ M₂ *ᵥ z) :=
      fun z ↦ by
        simpa using nonneg_at_zero_of_forall_inv_nat_nonneg
          (P := fun s ↦ α * (z ⬝ᵥ M₁ *ᵥ z + s) + β * (z ⬝ᵥ M₂ *ᵥ z)) (by fun_prop) fun k ↦
            hz_pos z (1 / ((k : ℝ) + 1)) (by positivity)
    have hα_nonneg : 0 ≤ α := by
      have h01 := hz_pos 0 1 zero_lt_one
      simpa using h01
    have hα_pos : 0 < α := by
      refine lt_of_le_of_ne hα_nonneg fun hα0 ↦ ?_
      have hα_sym : α = 0 := hα0.symm
      have hβ_ne : β ≠ 0 := by
        intro hβ0
        apply hv_ne
        ext i
        fin_cases i
        · exact hα_sym
        · exact hβ0
      obtain ⟨x₀, hx₀⟩ := hPos
      obtain ⟨x₁, hx₁⟩ := hNeg
      have h0 := hz_nonneg (x₀ ⊕ᵥ fun _ : Unit ↦ 1)
      have h1 := hz_nonneg (x₁ ⊕ᵥ fun _ : Unit ↦ 1)
      rw [hα_sym, zero_mul, zero_add, sumElim_one_dotProduct_homogQuadMatrix_mulVec] at h0 h1
      have hβ_nonneg : 0 ≤ β := nonneg_of_mul_nonneg_left h0 hx₀
      have hβ_nonpos : β ≤ 0 := by nlinarith
      exact hβ_ne (le_antisymm hβ_nonpos hβ_nonneg)
    refine ⟨β / α, fun x ↦ ?_⟩
    have hx := hz_nonneg (x ⊕ᵥ fun _ : Unit ↦ 1)
    rw [sumElim_one_dotProduct_homogQuadMatrix_mulVec,
      sumElim_one_dotProduct_homogQuadMatrix_mulVec] at hx
    have hdiv : 0 ≤ (α * inhomogQuad Q₁ p₁ q₁ x + β * inhomogQuad Q₂ p₂ q₂ x) / α :=
      div_nonneg hx hα_pos.le
    have heq : (α * inhomogQuad Q₁ p₁ q₁ x + β * inhomogQuad Q₂ p₂ q₂ x) / α =
        inhomogQuad Q₁ p₁ q₁ x + (β / α) * inhomogQuad Q₂ p₂ q₂ x := by
      field_simp [hα_pos.ne']
    rwa [heq] at hdiv
  · have h := hle x
    rw [hx, mul_zero, add_zero] at h
    exact h

private lemma not_exists_lt_and_eq_zero_iff {α : Type*} (f g : α → ℝ) :
    (¬ ∃ x, f x < 0 ∧ g x = 0) ↔ ∀ x, g x = 0 → 0 ≤ f x := by
  push Not
  exact ⟨fun h x hx ↦ not_lt.mp (fun hlt ↦ h x hlt hx),
    fun h x hlt hx ↦ absurd (h x hx) (not_le_of_gt hlt)⟩

/-- **Xia--Wang--Sheu $\mathcal{S}$-lemma with equality (infeasibility form)**: under symmetry
of `Q₁, Q₂`, `Q₂ ≠ 0`, and two-sided sign change of `h(x) = inhomogQuad Q₂ p₂ q₂ x`, the system
`inhomogQuad Q₁ p₁ q₁ x < 0 ∧ h x = 0` has no solution if and only if there exists `lam : ℝ` such
that `0 ≤ inhomogQuad Q₁ p₁ q₁ x + lam * h x` for all `x`. -/
theorem sLemma_equality_not_exists_lt_iff [Fintype n] {Q₁ Q₂ : Matrix n n ℝ}
    (hQ₁ : Q₁.IsSymm) (hQ₂ : Q₂.IsSymm) (hQ₂_ne : Q₂ ≠ 0)
    {p₁ p₂ : n → ℝ} {q₁ q₂ : ℝ}
    (hPos : ∃ x₀ : n → ℝ, 0 < inhomogQuad Q₂ p₂ q₂ x₀)
    (hNeg : ∃ x₁ : n → ℝ, inhomogQuad Q₂ p₂ q₂ x₁ < 0) :
    (¬ ∃ x : n → ℝ, inhomogQuad Q₁ p₁ q₁ x < 0 ∧ inhomogQuad Q₂ p₂ q₂ x = 0) ↔
      ∃ lam : ℝ, ∀ x : n → ℝ, 0 ≤ inhomogQuad Q₁ p₁ q₁ x + lam * inhomogQuad Q₂ p₂ q₂ x := by
  rw [not_exists_lt_and_eq_zero_iff]
  exact sLemma_equality_iff hQ₁ hQ₂ hQ₂_ne hPos hNeg

/-- **Xia--Wang--Sheu $\mathcal{S}$-lemma with equality (block LMI form)**: under symmetry of
`Q₁, Q₂`, `Q₂ ≠ 0`, and two-sided sign change of `h(x) = inhomogQuad Q₂ p₂ q₂ x`, the
implication `h x = 0 → 0 ≤ inhomogQuad Q₁ p₁ q₁ x` holds for all `x` if and only if there exists
`lam : ℝ` such that `(homogQuadMatrix Q₁ p₁ q₁ + lam • homogQuadMatrix Q₂ p₂ q₂).PosSemidef`. -/
theorem sLemma_equality_lmi_iff [Fintype n] {Q₁ Q₂ : Matrix n n ℝ}
    (hQ₁ : Q₁.IsSymm) (hQ₂ : Q₂.IsSymm) (hQ₂_ne : Q₂ ≠ 0)
    {p₁ p₂ : n → ℝ} {q₁ q₂ : ℝ}
    (hPos : ∃ x₀ : n → ℝ, 0 < inhomogQuad Q₂ p₂ q₂ x₀)
    (hNeg : ∃ x₁ : n → ℝ, inhomogQuad Q₂ p₂ q₂ x₁ < 0) :
    (∀ x : n → ℝ, inhomogQuad Q₂ p₂ q₂ x = 0 → 0 ≤ inhomogQuad Q₁ p₁ q₁ x) ↔
      ∃ lam : ℝ, (homogQuadMatrix Q₁ p₁ q₁ + lam • homogQuadMatrix Q₂ p₂ q₂).PosSemidef := by
  rw [sLemma_equality_iff hQ₁ hQ₂ hQ₂_ne hPos hNeg]
  refine exists_congr fun lam ↦ ?_
  rw [← homogQuadMatrix_smul, ← homogQuadMatrix_add, homogQuadMatrix_posSemidef_iff,
    and_iff_right (hQ₁.add (hQ₂.smul lam))]
  refine forall_congr' fun x ↦ ?_
  rw [inhomogQuad_add, inhomogQuad_smul]

/-- **Xia--Wang--Sheu $\mathcal{S}$-lemma with equality (infeasibility block LMI form)**: under
symmetry of `Q₁, Q₂`, `Q₂ ≠ 0`, and two-sided sign change of `h(x) = inhomogQuad Q₂ p₂ q₂ x`, the
system `inhomogQuad Q₁ p₁ q₁ x < 0 ∧ h x = 0` has no solution if and only if there exists `lam : ℝ`
such that `(homogQuadMatrix Q₁ p₁ q₁ + lam • homogQuadMatrix Q₂ p₂ q₂).PosSemidef`. -/
theorem sLemma_equality_lmi_not_exists_lt_iff [Fintype n] {Q₁ Q₂ : Matrix n n ℝ}
    (hQ₁ : Q₁.IsSymm) (hQ₂ : Q₂.IsSymm) (hQ₂_ne : Q₂ ≠ 0)
    {p₁ p₂ : n → ℝ} {q₁ q₂ : ℝ}
    (hPos : ∃ x₀ : n → ℝ, 0 < inhomogQuad Q₂ p₂ q₂ x₀)
    (hNeg : ∃ x₁ : n → ℝ, inhomogQuad Q₂ p₂ q₂ x₁ < 0) :
    (¬ ∃ x : n → ℝ, inhomogQuad Q₁ p₁ q₁ x < 0 ∧ inhomogQuad Q₂ p₂ q₂ x = 0) ↔
      ∃ lam : ℝ, (homogQuadMatrix Q₁ p₁ q₁ + lam • homogQuadMatrix Q₂ p₂ q₂).PosSemidef := by
  rw [not_exists_lt_and_eq_zero_iff]
  exact sLemma_equality_lmi_iff hQ₁ hQ₂ hQ₂_ne hPos hNeg

end EqualitySLemma

/-! ### Sharpness Counterexamples on `Fin 2` -/

section Sharpness

/-- Sharpness of `Q₂ ≠ 0` in the $\mathcal{S}$-lemma with equality on `Fin 2`: for the affine
equality `h(x) = x₀ = 0` (`Q₂ = 0`, taking both positive and negative values) and
`f(x) = x₁² - x₀²`, the implication `h x = 0 → 0 ≤ f x` holds for every `x`, yet no multiplier
`lam : ℝ` makes `f x + lam * h x ≥ 0` for all `x`. -/
theorem exists_sLemma_equality_zero_quad_sharpness_fin_two :
    ∃ (Q₁ Q₂ : Matrix (Fin 2) (Fin 2) ℝ) (p₁ p₂ : Fin 2 → ℝ) (q₁ q₂ : ℝ),
      Q₁.IsSymm ∧ Q₂.IsSymm ∧ Q₂ = 0 ∧
      (∃ x₀ : Fin 2 → ℝ, 0 < inhomogQuad Q₂ p₂ q₂ x₀) ∧
      (∃ x₁ : Fin 2 → ℝ, inhomogQuad Q₂ p₂ q₂ x₁ < 0) ∧
      (∀ x : Fin 2 → ℝ, inhomogQuad Q₂ p₂ q₂ x = 0 → 0 ≤ inhomogQuad Q₁ p₁ q₁ x) ∧
      ¬ ∃ lam : ℝ, ∀ x : Fin 2 → ℝ,
        0 ≤ inhomogQuad Q₁ p₁ q₁ x + lam * inhomogQuad Q₂ p₂ q₂ x := by
  let Q₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 1]
  let Q₂ : Matrix (Fin 2) (Fin 2) ℝ := 0
  let p₁ : Fin 2 → ℝ := 0
  let p₂ : Fin 2 → ℝ := ![1 / 2, 0]
  have hQuad₁ : ∀ x : Fin 2 → ℝ, inhomogQuad Q₁ p₁ 0 x = (x 1) ^ 2 - (x 0) ^ 2 := fun x ↦ by
    simp [inhomogQuad_apply, Q₁, p₁, dotProduct, mulVec_diagonal, Fin.sum_univ_two, sq]
    ring
  have hQuad₂ : ∀ x : Fin 2 → ℝ, inhomogQuad Q₂ p₂ 0 x = x 0 := fun x ↦ by
    simp [inhomogQuad_apply, Q₂, p₂, dotProduct, Fin.sum_univ_two]
  refine ⟨Q₁, Q₂, p₁, p₂, 0, 0, isSymm_diagonal _, isSymm_zero, rfl, ?_, ?_, ?_, ?_⟩
  · exact ⟨![1, 0], by rw [hQuad₂]; norm_num⟩
  · exact ⟨![-1, 0], by rw [hQuad₂]; norm_num⟩
  · intro x hx
    rw [hQuad₂] at hx
    rw [hQuad₁, hx]
    simp [sq_nonneg]
  · rintro ⟨lam, hle⟩
    have htest := hle ![|lam| + 1, 0]
    rw [hQuad₁, hQuad₂] at htest
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub] at htest
    nlinarith [le_abs_self lam, abs_nonneg lam]

/-- Sharpness of two-sided sign change in the $\mathcal{S}$-lemma with equality on `Fin 2`: for
`h(x) = x₀²` (`Q₂ = diagonal ![1, 0] ≠ 0`, taking positive values but no negative values) and
`f(x) = 2 x₀ x₁`, the implication `h x = 0 → 0 ≤ f x` holds for every `x`, yet no multiplier
`lam : ℝ` makes `f x + lam * h x ≥ 0` for all `x`. -/
theorem exists_sLemma_equality_sign_sharpness_fin_two :
    ∃ (Q₁ Q₂ : Matrix (Fin 2) (Fin 2) ℝ) (p₁ p₂ : Fin 2 → ℝ) (q₁ q₂ : ℝ),
      Q₁.IsSymm ∧ Q₂.IsSymm ∧ Q₂ ≠ 0 ∧
      (∃ x₀ : Fin 2 → ℝ, 0 < inhomogQuad Q₂ p₂ q₂ x₀) ∧
      (¬ ∃ x₁ : Fin 2 → ℝ, inhomogQuad Q₂ p₂ q₂ x₁ < 0) ∧
      (∀ x : Fin 2 → ℝ, inhomogQuad Q₂ p₂ q₂ x = 0 → 0 ≤ inhomogQuad Q₁ p₁ q₁ x) ∧
      ¬ ∃ lam : ℝ, ∀ x : Fin 2 → ℝ,
        0 ≤ inhomogQuad Q₁ p₁ q₁ x + lam * inhomogQuad Q₂ p₂ q₂ x := by
  let Q₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let Q₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  have hQ₁ : Q₁.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q₁]
  have hQ₂ : Q₂.IsSymm := isSymm_diagonal _
  have hQ₂_ne : Q₂ ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [Q₂] at h00
  have hQuad₁ : ∀ x : Fin 2 → ℝ, inhomogQuad Q₁ 0 0 x = 2 * x 0 * x 1 := fun x ↦ by
    simp [inhomogQuad_apply, Q₁, dotProduct, mulVec, Fin.sum_univ_two]
    ring
  have hQuad₂ : ∀ x : Fin 2 → ℝ, inhomogQuad Q₂ 0 0 x = (x 0) ^ 2 := fun x ↦ by
    simp [inhomogQuad_apply, Q₂, dotProduct, mulVec_diagonal, Fin.sum_univ_two, sq]
  refine ⟨Q₁, Q₂, 0, 0, 0, 0, hQ₁, hQ₂, hQ₂_ne, ?_, ?_, ?_, ?_⟩
  · exact ⟨![1, 0], by rw [hQuad₂]; norm_num⟩
  · rintro ⟨x₁, hx₁⟩
    rw [hQuad₂] at hx₁
    linarith [sq_nonneg (x₁ 0)]
  · intro x hx
    rw [hQuad₂] at hx
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0)]
    rw [hQuad₁, hx0]
    norm_num
  · rintro ⟨lam, hle⟩
    have htest := hle ![1, -(|lam| + 1)]
    rw [hQuad₁, hQuad₂] at htest
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow,
      mul_one] at htest
    linarith [le_abs_self lam, abs_nonneg lam]

end Sharpness

end Matrix
