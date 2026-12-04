module

public import PaperLib.Analysis.OperatorSpace.BipartiteSeparability
public import PaperLib.Analysis.OperatorSpace.BipartiteSchur

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Order.Bounds.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Rank-(4, 4) Bipartite PPT Separability on `Fin 2 × Fin 3`

This module establishes the common unit zero theorem for pairs of real symmetric trace-zero
`3 × 3` matrices (`Matrix.exists_unit_common_zero_of_isSymm_trace_zero`) and uses it to prove
separability of positive partial transpose (PPT) matrices on `Fin 2 × Fin 3` in the non-reducible
rank-`(4, 4)` case (`Matrix.isSeparableMatrix_of_isPPT_finTwo_finThree_rank_four_four`).

## Main declarations

* `Matrix.exists_unit_common_zero_of_isSymm_trace_zero`: any two real symmetric trace-zero
  `3 × 3` matrices admit a common unit isotropic vector `y ⬝ᵥ y = 1`.
* `Matrix.isSeparableMatrix_of_isPPT_finTwo_finThree_rank_four_four`: a PPT matrix `W` on
  `Fin 2 × Fin 3` with `W.rank = 4` and `W.partialTransposeLeft.rank = 4` is
  separable assuming separability of all PPT matrices of strictly smaller `pptRankSum`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker

namespace Matrix

open PaperLib.Matrix

/-! ### 1. Common unit zero of two real symmetric trace-zero `3×3` matrices -/

private lemma exists_zero_of_continuous_of_opp_sign {g : ℝ → ℝ} (hg : Continuous g)
    {a b : ℝ} (hab : a ≤ b) (h : (g a ≤ 0 ∧ 0 ≤ g b) ∨ (g b ≤ 0 ∧ 0 ≤ g a)) :
    ∃ t ∈ Set.Icc a b, g t = 0 := by
  rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact intermediate_value_Icc hab hg.continuousOn ⟨ha, hb⟩
  · exact intermediate_value_Icc' hab hg.continuousOn ⟨hb, ha⟩

private lemma isHermitian_real_of_transpose_eq {n : Type*}
    {Q : Matrix n n ℝ} (hQ : Qᵀ = Q) : Q.IsHermitian := by
  rw [IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hQ]

private lemma spectral_eigenbasis_real {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ = Q) :
    ∃ (v : Fin 3 → Fin 3 → ℝ) (μ : Fin 3 → ℝ),
      (∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0) ∧
      (∀ i, Q *ᵥ v i = μ i • v i) ∧
      (μ 0 + μ 1 + μ 2 = Q.trace) ∧
      ((∀ i, μ i = 0) ↔ Q = 0) ∧
      (∀ M : Matrix (Fin 3) (Fin 3) ℝ, (∑ i : Fin 3, v i ⬝ᵥ (M *ᵥ v i)) = M.trace) := by
  let hH : Q.IsHermitian := isHermitian_real_of_transpose_eq hQ
  let U := hH.eigenvectorUnitary
  let μ := hH.eigenvalues
  have hUTU : U.1ᵀ * U.1 = 1 := by
    have h1 := Unitary.coe_star_mul_self U
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h1
    exact h1
  have hUUT : U.1 * U.1ᵀ = 1 := by
    have h1 := Unitary.coe_mul_star_self U
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  have hspec : Q = U.1 * Matrix.diagonal μ * U.1ᵀ := by
    have h1 := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at h1
    exact h1
  let v : Fin 3 → Fin 3 → ℝ := fun i ↦ U.1 *ᵥ Pi.single i 1
  refine ⟨v, μ, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    have h1 : v i ⬝ᵥ v j = Pi.single i (1 : ℝ) ⬝ᵥ ((U.1ᵀ * U.1) *ᵥ Pi.single j 1) := by
      dsimp only [v]
      calc (U.1 *ᵥ Pi.single i 1) ⬝ᵥ (U.1 *ᵥ Pi.single j 1)
          = (Pi.single i 1 ᵥ* U.1ᵀ) ⬝ᵥ (U.1 *ᵥ Pi.single j 1) := by rw [Matrix.vecMul_transpose]
        _ = Pi.single i 1 ⬝ᵥ (U.1ᵀ *ᵥ (U.1 *ᵥ Pi.single j 1)) := by
            rw [← Matrix.dotProduct_mulVec]
        _ = Pi.single i 1 ⬝ᵥ ((U.1ᵀ * U.1) *ᵥ Pi.single j 1) := by rw [mulVec_mulVec]
    rw [h1, hUTU, one_mulVec]
    by_cases hij : i = j <;> simp [dotProduct, Pi.single_apply, hij, eq_comm]
  · intro i
    dsimp only [v]
    rw [hspec, mulVec_mulVec, Matrix.mul_assoc (U.1 * Matrix.diagonal μ), hUTU, Matrix.mul_one,
      ← mulVec_mulVec]
    have hdm : Matrix.diagonal μ *ᵥ Pi.single i (1 : ℝ) = μ i • Pi.single i (1 : ℝ) := by
      ext j; rw [mulVec_diagonal]; by_cases hij : j = i <;> simp [hij]
    rw [hdm, mulVec_smul]
  · have htr := hH.trace_eq_sum_eigenvalues
    simpa [μ, Fin.sum_univ_three] using htr.symm
  · simpa [funext_iff] using hH.eigenvalues_eq_zero_iff
  · intro M
    have hterm (i : Fin 3) : v i ⬝ᵥ (M *ᵥ v i) = (U.1ᵀ * M * U.1) i i := by
      have h1 : v i ⬝ᵥ (M *ᵥ v i) =
          Pi.single i (1 : ℝ) ⬝ᵥ ((U.1ᵀ * M * U.1) *ᵥ Pi.single i 1) := by
        dsimp only [v]
        calc (U.1 *ᵥ Pi.single i 1) ⬝ᵥ (M *ᵥ (U.1 *ᵥ Pi.single i 1))
            = (Pi.single i 1 ᵥ* U.1ᵀ) ⬝ᵥ (M *ᵥ (U.1 *ᵥ Pi.single i 1)) := by
              rw [Matrix.vecMul_transpose]
          _ = Pi.single i 1 ⬝ᵥ (U.1ᵀ *ᵥ (M *ᵥ (U.1 *ᵥ Pi.single i 1))) := by
              rw [← Matrix.dotProduct_mulVec]
          _ = Pi.single i 1 ⬝ᵥ ((U.1ᵀ * M * U.1) *ᵥ Pi.single i 1) := by
              simp only [mulVec_mulVec, Matrix.mul_assoc]
      rw [h1, mulVec_single_one]
      simp [dotProduct, Pi.single_apply]
    simp_rw [hterm]
    change (U.1ᵀ * M * U.1).trace = M.trace
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUUT, Matrix.one_mul]

private lemma exists_perm_of_two_nonneg {μ : Fin 3 → ℝ} (hsum : μ 0 + μ 1 + μ 2 = 0)
    (hne : ∃ i, μ i ≠ 0)
    (h2 : (0 ≤ μ 0 ∧ 0 ≤ μ 1) ∨ (0 ≤ μ 0 ∧ 0 ≤ μ 2) ∨ (0 ≤ μ 1 ∧ 0 ≤ μ 2)) :
    ∃ σ : Equiv.Perm (Fin 3),
      0 < μ (σ 0) ∧ 0 ≤ μ (σ 1) ∧ μ (σ 2) = -(μ (σ 0) + μ (σ 1)) := by
  have helper (a b c : ℝ) (habc : a + b + c = 0) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (hne' : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) : 0 < a ∨ 0 < b := by
    by_contra hcon
    push Not at hcon
    have ha0 : a = 0 := le_antisymm hcon.1 ha
    have hb0 : b = 0 := le_antisymm hcon.2 hb
    have hc0 : c = 0 := by linarith
    rcases hne' with h | h | h <;> contradiction
  have hne' : μ 0 ≠ 0 ∨ μ 1 ≠ 0 ∨ μ 2 ≠ 0 := by
    rcases hne with ⟨i, hi⟩; fin_cases i <;> tauto
  rcases h2 with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
  · rcases helper (μ 0) (μ 1) (μ 2) hsum h0 h1 hne' with h0p | h1p
    · exact ⟨1, h0p, h1, by simp; linarith⟩
    · exact ⟨Equiv.swap 0 1,
        by simpa [Equiv.swap_apply_def] using h1p,
        by simpa [Equiv.swap_apply_def] using h0,
        by simp [Equiv.swap_apply_def]; linarith⟩
  · rcases helper (μ 0) (μ 2) (μ 1) (by linarith) h0 h2 (by tauto) with h0p | h2p
    · exact ⟨Equiv.swap 1 2,
        by simpa [Equiv.swap_apply_def] using h0p,
        by simpa [Equiv.swap_apply_def] using h2,
        by simp [Equiv.swap_apply_def]; linarith⟩
    · exact ⟨Equiv.swap 1 2 * Equiv.swap 0 1,
        by simpa [Equiv.swap_apply_def] using h2p,
        by simpa [Equiv.swap_apply_def] using h0,
        by simp [Equiv.swap_apply_def]; linarith⟩
  · rcases helper (μ 1) (μ 2) (μ 0) (by linarith) h1 h2 (by tauto) with h1p | h2p
    · exact ⟨Equiv.swap 0 2 * Equiv.swap 0 1,
        by simpa [Equiv.swap_apply_def] using h1p,
        by simpa [Equiv.swap_apply_def] using h2,
        by simp [Equiv.swap_apply_def]; linarith⟩
    · exact ⟨Equiv.swap 0 2,
        by simpa [Equiv.swap_apply_def] using h2p,
        by simpa [Equiv.swap_apply_def] using h1,
        by simp [Equiv.swap_apply_def]; linarith⟩

private lemma exists_sign_perm_trace_zero {μ : Fin 3 → ℝ} (hsum : μ 0 + μ 1 + μ 2 = 0)
    (hne : ∃ i, μ i ≠ 0) :
    ∃ (s : ℝ) (σ : Equiv.Perm (Fin 3)) (a b : ℝ),
      (s = 1 ∨ s = -1) ∧ 0 < a ∧ 0 ≤ b ∧
      s * μ (σ 0) = a ∧ s * μ (σ 1) = b ∧ s * μ (σ 2) = -(a + b) := by
  by_cases h2 : (0 ≤ μ 0 ∧ 0 ≤ μ 1) ∨ (0 ≤ μ 0 ∧ 0 ≤ μ 2) ∨ (0 ≤ μ 1 ∧ 0 ≤ μ 2)
  · obtain ⟨σ, h0, h1, h2'⟩ := exists_perm_of_two_nonneg hsum hne h2
    exact ⟨1, σ, μ (σ 0), μ (σ 1), Or.inl rfl, h0, h1, by simp, by simp, by simp [h2']⟩
  · have h2neg : (0 ≤ -μ 0 ∧ 0 ≤ -μ 1) ∨ (0 ≤ -μ 0 ∧ 0 ≤ -μ 2) ∨ (0 ≤ -μ 1 ∧ 0 ≤ -μ 2) := by
      push Not at h2
      rcases h2 with ⟨h201, h202, h212⟩
      rcases lt_or_ge (μ 0) 0 with h0n | h0p
      · rcases lt_or_ge (μ 1) 0 with h1n | h1p
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inr (Or.inl ⟨by linarith, by linarith [h212 h1p]⟩)
      · exact Or.inr (Or.inr ⟨by linarith [h201 h0p], by linarith [h202 h0p]⟩)
    obtain ⟨σ, h0, h1, h2'⟩ := exists_perm_of_two_nonneg (μ := fun i ↦ -μ i)
      (by linarith)
      (by rcases hne with ⟨i, hi⟩; exact ⟨i, neg_ne_zero.mpr hi⟩) h2neg
    exact ⟨-1, σ, -μ (σ 0), -μ (σ 1), Or.inr rfl, h0, h1, by simp, by simp,
      by simp only [neg_one_mul]; linarith [h2']⟩

private lemma dotProduct_lincomb3 {u₀ u₁ u₂ : Fin 3 → ℝ}
    (h00 : u₀ ⬝ᵥ u₀ = 1) (h11 : u₁ ⬝ᵥ u₁ = 1) (h22 : u₂ ⬝ᵥ u₂ = 1)
    (h01 : u₀ ⬝ᵥ u₁ = 0) (h02 : u₀ ⬝ᵥ u₂ = 0) (h12 : u₁ ⬝ᵥ u₂ = 0)
    (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    (a₁ • u₀ + b₁ • u₁ + c₁ • u₂) ⬝ᵥ (a₂ • u₀ + b₂ • u₁ + c₂ • u₂) =
      a₁ * a₂ + b₁ * b₂ + c₁ * c₂ := by
  have h10 : u₁ ⬝ᵥ u₀ = 0 := by rw [dotProduct_comm, h01]
  have h20 : u₂ ⬝ᵥ u₀ = 0 := by rw [dotProduct_comm, h02]
  have h21 : u₂ ⬝ᵥ u₁ = 0 := by rw [dotProduct_comm, h12]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    h00, h11, h22, h01, h02, h12, h10, h20, h21]
  ring

private lemma quadForm_lincomb3_symm {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ = Q)
    (u₀ u₁ u₂ : Fin 3 → ℝ) (a b c : ℝ) :
    (a • u₀ + b • u₁ + c • u₂) ⬝ᵥ (Q *ᵥ (a • u₀ + b • u₁ + c • u₂)) =
      a ^ 2 * (u₀ ⬝ᵥ (Q *ᵥ u₀)) + b ^ 2 * (u₁ ⬝ᵥ (Q *ᵥ u₁)) + c ^ 2 * (u₂ ⬝ᵥ (Q *ᵥ u₂)) +
        2 * a * b * (u₀ ⬝ᵥ (Q *ᵥ u₁)) + 2 * a * c * (u₀ ⬝ᵥ (Q *ᵥ u₂)) +
        2 * b * c * (u₁ ⬝ᵥ (Q *ᵥ u₂)) := by
  have hsym (x y : Fin 3 → ℝ) : x ⬝ᵥ (Q *ᵥ y) = y ⬝ᵥ (Q *ᵥ x) := by
    rw [dotProduct_mulVec]
    conv_lhs => rw [← hQ, Matrix.vecMul_transpose]
    rw [dotProduct_comm]
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  rw [hsym u₁ u₀, hsym u₂ u₀, hsym u₂ u₁]
  ring

/-- Any two real symmetric trace-zero `3 × 3` matrices admit a common unit isotropic vector
`y` (`y ⬝ᵥ y = 1`, `y ⬝ᵥ (Q₁ *ᵥ y) = 0`, `y ⬝ᵥ (Q₂ *ᵥ y) = 0`). -/
theorem exists_unit_common_zero_of_isSymm_trace_zero
    (Q₁ Q₂ : Matrix (Fin 3) (Fin 3) ℝ) (hQ₁ : Q₁ᵀ = Q₁) (hQ₂ : Q₂ᵀ = Q₂)
    (htr₁ : Q₁.trace = 0) (htr₂ : Q₂.trace = 0) :
    ∃ y : Fin 3 → ℝ, y ⬝ᵥ y = 1 ∧ y ⬝ᵥ (Q₁ *ᵥ y) = 0 ∧ y ⬝ᵥ (Q₂ *ᵥ y) = 0 := by
  by_cases hQ₁_zero : Q₁ = 0
  · obtain ⟨v, μ, hv_orth, hv_eig, hμ_sum, _, _⟩ := spectral_eigenbasis_real hQ₂
    have hsum : μ 0 + μ 1 + μ 2 = 0 := hμ_sum.trans htr₂
    by_cases hz : ∃ i, μ i = 0
    · obtain ⟨i, hi⟩ := hz
      refine ⟨v i, by simpa using hv_orth i i, by simp [hQ₁_zero], ?_⟩
      rw [hv_eig i, hi, zero_smul, dotProduct_zero]
    · push Not at hz
      have hpos : ∃ i, 0 < μ i := by
        by_contra hnp; push Not at hnp
        exact hz 0 (by linarith [hsum, hnp 0, hnp 1, hnp 2])
      have hneg : ∃ j, μ j < 0 := by
        by_contra hnn; push Not at hnn
        exact hz 0 (by linarith [hsum, hnn 0, hnn 1, hnn 2])
      obtain ⟨i, hi⟩ := hpos; obtain ⟨j, hj⟩ := hneg
      have hij : i ≠ j := fun h ↦ by subst h; linarith
      let w : ℝ → Fin 3 → ℝ := fun θ ↦ Real.cos θ • v i + Real.sin θ • v j
      let g : ℝ → ℝ := fun θ ↦ w θ ⬝ᵥ (Q₂ *ᵥ w θ)
      have hg_cont : Continuous g := by
        refine continuous_iff_continuousAt.mpr fun θ ↦ ?_
        apply Continuous.continuousAt
        simp only [g, dotProduct, mulVec]
        fun_prop
      have hg0 : 0 ≤ g 0 := by
        simp [g, w, hv_eig i, dotProduct_smul, hv_orth i i, hi.le]
      have hgpi2 : g (Real.pi / 2) ≤ 0 := by
        simp [g, w, Real.cos_pi_div_two, Real.sin_pi_div_two, hv_eig j, dotProduct_smul,
          hv_orth j j, hj.le]
      obtain ⟨θ, _, hθ⟩ := exists_zero_of_continuous_of_opp_sign hg_cont
        (by positivity : (0 : ℝ) ≤ Real.pi / 2) (Or.inr ⟨hgpi2, hg0⟩)
      refine ⟨w θ, ?_, by simp [hQ₁_zero], hθ⟩
      have hv_ij : v i ⬝ᵥ v j = 0 := by simpa [hij] using hv_orth i j
      have hv_ji : v j ⬝ᵥ v i = 0 := by rw [dotProduct_comm, hv_ij]
      simp only [w, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hv_orth i i, hv_orth j j, hv_ij, hv_ji, ↓reduceIte]
      nlinarith [Real.cos_sq_add_sin_sq θ]
  · obtain ⟨v, μ, hv_orth, hv_eig, hμ_sum, hμ_zero, hv_tr⟩ := spectral_eigenbasis_real hQ₁
    have hne : ∃ i, μ i ≠ 0 := by
      by_contra hall; push Not at hall; exact hQ₁_zero (hμ_zero.mp hall)
    obtain ⟨s, σ, a, b, hs, ha_pos, hb_nn, hμ0, hμ1, hμ2⟩ :=
      exists_sign_perm_trace_zero (hμ_sum.trans htr₁) hne
    let u₀ := v (σ 0); let u₁ := v (σ 1); let u₂ := v (σ 2)
    have hu00 : u₀ ⬝ᵥ u₀ = 1 := by simpa [u₀] using hv_orth (σ 0) (σ 0)
    have hu11 : u₁ ⬝ᵥ u₁ = 1 := by simpa [u₁] using hv_orth (σ 1) (σ 1)
    have hu22 : u₂ ⬝ᵥ u₂ = 1 := by simpa [u₂] using hv_orth (σ 2) (σ 2)
    have hu01 : u₀ ⬝ᵥ u₁ = 0 := by simpa [u₀, u₁, σ.injective.eq_iff] using hv_orth (σ 0) (σ 1)
    have hu02 : u₀ ⬝ᵥ u₂ = 0 := by simpa [u₀, u₂, σ.injective.eq_iff] using hv_orth (σ 0) (σ 2)
    have hu12 : u₁ ⬝ᵥ u₂ = 0 := by simpa [u₁, u₂, σ.injective.eq_iff] using hv_orth (σ 1) (σ 2)
    have hQ₁_u0 : (s • Q₁) *ᵥ u₀ = a • u₀ := by
      rw [smul_mulVec, hv_eig (σ 0), smul_smul, hμ0]
    have hQ₁_u1 : (s • Q₁) *ᵥ u₁ = b • u₁ := by
      rw [smul_mulVec, hv_eig (σ 1), smul_smul, hμ1]
    have hQ₁_u2 : (s • Q₁) *ᵥ u₂ = (-(a + b)) • u₂ := by
      rw [smul_mulVec, hv_eig (σ 2), smul_smul, hμ2]
    have hab_pos : 0 < a + b := by linarith
    have h2ab_pos : 0 < 2 * a + b := by linarith
    have ha2b_pos : 0 < a + 2 * b := by linarith
    let c₁ : ℝ := Real.sqrt ((a + b) / (2 * a + b))
    let c₂ : ℝ := Real.sqrt ((a + b) / (a + 2 * b))
    have hc₁_sq : c₁ ^ 2 = (a + b) / (2 * a + b) := Real.sq_sqrt (by positivity)
    have hc₂_sq : c₂ ^ 2 = (a + b) / (a + 2 * b) := Real.sq_sqrt (by positivity)
    let α : ℝ → ℝ := fun θ ↦ c₁ * Real.cos θ
    let β : ℝ → ℝ := fun θ ↦ c₂ * Real.sin θ
    let γ : ℝ → ℝ := fun θ ↦ Real.sqrt ((a * (α θ) ^ 2 + b * (β θ) ^ 2) / (a + b))
    let y : ℝ → Fin 3 → ℝ := fun θ ↦ α θ • u₀ + β θ • u₁ + γ θ • u₂
    have hγ_sq (θ : ℝ) : (γ θ) ^ 2 = (a * (α θ) ^ 2 + b * (β θ) ^ 2) / (a + b) :=
      Real.sq_sqrt (div_nonneg (add_nonneg (mul_nonneg ha_pos.le (sq_nonneg _))
        (mul_nonneg hb_nn (sq_nonneg _))) hab_pos.le)
    have hy_norm (θ : ℝ) : y θ ⬝ᵥ y θ = 1 := by
      rw [dotProduct_lincomb3 hu00 hu11 hu22 hu01 hu02 hu12]
      simp only [← sq]
      rw [hγ_sq θ]
      have ha1 : (α θ) ^ 2 + a * (α θ) ^ 2 / (a + b) = (Real.cos θ) ^ 2 := by
        have h : (α θ) ^ 2 = ((a + b) / (2 * a + b)) * (Real.cos θ) ^ 2 := by
          simp only [α, mul_pow, hc₁_sq]
        rw [h]; field_simp; ring
      have hb1 : (β θ) ^ 2 + b * (β θ) ^ 2 / (a + b) = (Real.sin θ) ^ 2 := by
        have h : (β θ) ^ 2 = ((a + b) / (a + 2 * b)) * (Real.sin θ) ^ 2 := by
          simp only [β, mul_pow, hc₂_sq]
        rw [h]; field_simp; ring
      have hsplit : (α θ) ^ 2 + (β θ) ^ 2 + (a * (α θ) ^ 2 + b * (β θ) ^ 2) / (a + b) =
          ((α θ) ^ 2 + a * (α θ) ^ 2 / (a + b)) + ((β θ) ^ 2 + b * (β θ) ^ 2 / (a + b)) := by ring
      rw [hsplit, ha1, hb1, Real.cos_sq_add_sin_sq]
    have hy_Q₁ (θ : ℝ) : y θ ⬝ᵥ (Q₁ *ᵥ y θ) = 0 := by
      have hsQ₁ : y θ ⬝ᵥ ((s • Q₁) *ᵥ y θ) = 0 := by
        have hmul : (s • Q₁) *ᵥ y θ =
            (α θ * a) • u₀ + (β θ * b) • u₁ + (γ θ * -(a + b)) • u₂ := by
          simp only [y, mulVec_add, mulVec_smul, hQ₁_u0, hQ₁_u1, hQ₁_u2, smul_smul]
        rw [hmul, dotProduct_lincomb3 hu00 hu11 hu22 hu01 hu02 hu12,
          show α θ * (α θ * a) + β θ * (β θ * b) + γ θ * (γ θ * -(a + b)) =
            a * (α θ) ^ 2 + b * (β θ) ^ 2 - (a + b) * (γ θ) ^ 2 by ring, hγ_sq θ]
        field_simp [hab_pos.ne']
        ring
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul, mul_eq_zero] at hsQ₁
      refine hsQ₁.resolve_left ?_
      rcases hs with rfl | rfl <;> norm_num
    let h : ℝ → ℝ := fun θ ↦ y θ ⬝ᵥ (Q₂ *ᵥ y θ)
    have hh_cont : Continuous h := by
      refine continuous_iff_continuousAt.mpr fun θ ↦ Continuous.continuousAt ?_
      simp only [h, dotProduct, mulVec]
      fun_prop
    have htr_u : u₀ ⬝ᵥ (Q₂ *ᵥ u₀) + u₁ ⬝ᵥ (Q₂ *ᵥ u₁) + u₂ ⬝ᵥ (Q₂ *ᵥ u₂) = 0 := by
      have h1 := Equiv.sum_comp σ (fun i ↦ v i ⬝ᵥ (Q₂ *ᵥ v i))
      rw [hv_tr Q₂, htr₂, Fin.sum_univ_three] at h1
      dsimp only [u₀, u₁, u₂]
      exact h1
    have hh_sum : (2 * a + b) * (h 0 + h Real.pi) +
        (a + 2 * b) * (h (Real.pi / 2) + h (3 * Real.pi / 2)) = 0 := by
      have h0_eq : h 0 + h Real.pi = 2 * ((a + b) / (2 * a + b) * (u₀ ⬝ᵥ (Q₂ *ᵥ u₀)) +
          a / (2 * a + b) * (u₂ ⬝ᵥ (Q₂ *ᵥ u₂))) := by
        have hy0 := quadForm_lincomb3_symm hQ₂ u₀ u₁ u₂ (α 0) (β 0) (γ 0)
        have hypi := quadForm_lincomb3_symm hQ₂ u₀ u₁ u₂ (α Real.pi) (β Real.pi) (γ Real.pi)
        have hα0 : α 0 = c₁ := by simp [α]
        have hαpi : α Real.pi = -c₁ := by simp [α]
        have hβ0 : β 0 = 0 := by simp [β]
        have hβpi : β Real.pi = 0 := by simp [β]
        have hγ0 : (γ 0) ^ 2 = a / (2 * a + b) := by
          rw [hγ_sq, hα0, hβ0, hc₁_sq]; field_simp [hab_pos.ne', h2ab_pos.ne']; ring
        have hγpi : γ Real.pi = γ 0 := by simp [γ, α, β]
        change (y 0 ⬝ᵥ (Q₂ *ᵥ y 0)) + (y Real.pi ⬝ᵥ (Q₂ *ᵥ y Real.pi)) = _
        dsimp only [y]; rw [hy0, hypi, hα0, hαpi, hβ0, hβpi, hγpi]
        rw [show (-c₁) ^ 2 = c₁ ^ 2 by ring, hc₁_sq, hγ0]; ring
      have hpi2_eq : h (Real.pi / 2) + h (3 * Real.pi / 2) =
          2 * ((a + b) / (a + 2 * b) * (u₁ ⬝ᵥ (Q₂ *ᵥ u₁)) +
            b / (a + 2 * b) * (u₂ ⬝ᵥ (Q₂ *ᵥ u₂))) := by
        have hy1 := quadForm_lincomb3_symm hQ₂ u₀ u₁ u₂
          (α (Real.pi / 2)) (β (Real.pi / 2)) (γ (Real.pi / 2))
        have hy2 := quadForm_lincomb3_symm hQ₂ u₀ u₁ u₂
          (α (3 * Real.pi / 2)) (β (3 * Real.pi / 2)) (γ (3 * Real.pi / 2))
        have hcos3 : Real.cos (3 * Real.pi / 2) = 0 := by
          rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
            Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
        have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
          rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
            Real.sin_add_pi, Real.sin_pi_div_two]
        have hα1 : α (Real.pi / 2) = 0 := by simp [α, Real.cos_pi_div_two]
        have hα2 : α (3 * Real.pi / 2) = 0 := by simp [α, hcos3]
        have hβ1 : β (Real.pi / 2) = c₂ := by simp [β, Real.sin_pi_div_two]
        have hβ2 : β (3 * Real.pi / 2) = -c₂ := by simp [β, hsin3]
        have hγ1 : (γ (Real.pi / 2)) ^ 2 = b / (a + 2 * b) := by
          rw [hγ_sq, hα1, hβ1, hc₂_sq]; field_simp [hab_pos.ne', ha2b_pos.ne']; ring
        have hγ2 : γ (3 * Real.pi / 2) = γ (Real.pi / 2) := by
          simp [γ, α, β, Real.cos_pi_div_two, hcos3, Real.sin_pi_div_two, hsin3]
        change (y (Real.pi / 2) ⬝ᵥ (Q₂ *ᵥ y (Real.pi / 2))) +
          (y (3 * Real.pi / 2) ⬝ᵥ (Q₂ *ᵥ y (3 * Real.pi / 2))) = _
        dsimp only [y]; rw [hy1, hy2, hα1, hα2, hβ1, hβ2, hγ2]
        rw [show (-c₂) ^ 2 = c₂ ^ 2 by ring, hc₂_sq, hγ1]; ring
      rw [h0_eq, hpi2_eq]
      have hc1 : (2 * a + b) * (2 * ((a + b) / (2 * a + b) * (u₀ ⬝ᵥ (Q₂ *ᵥ u₀)) +
          a / (2 * a + b) * (u₂ ⬝ᵥ (Q₂ *ᵥ u₂)))) =
          2 * (a + b) * (u₀ ⬝ᵥ (Q₂ *ᵥ u₀)) + 2 * a * (u₂ ⬝ᵥ (Q₂ *ᵥ u₂)) := by
        field_simp [h2ab_pos.ne']
      have hc2 : (a + 2 * b) * (2 * ((a + b) / (a + 2 * b) * (u₁ ⬝ᵥ (Q₂ *ᵥ u₁)) +
          b / (a + 2 * b) * (u₂ ⬝ᵥ (Q₂ *ᵥ u₂)))) =
          2 * (a + b) * (u₁ ⬝ᵥ (Q₂ *ᵥ u₁)) + 2 * b * (u₂ ⬝ᵥ (Q₂ *ᵥ u₂)) := by
        field_simp [ha2b_pos.ne']
      rw [hc1, hc2]
      calc 2 * (a + b) * (u₀ ⬝ᵥ (Q₂ *ᵥ u₀)) + 2 * a * (u₂ ⬝ᵥ (Q₂ *ᵥ u₂)) +
            (2 * (a + b) * (u₁ ⬝ᵥ (Q₂ *ᵥ u₁)) + 2 * b * (u₂ ⬝ᵥ (Q₂ *ᵥ u₂)))
          = 2 * (a + b) * (u₀ ⬝ᵥ (Q₂ *ᵥ u₀) + u₁ ⬝ᵥ (Q₂ *ᵥ u₁) + u₂ ⬝ᵥ (Q₂ *ᵥ u₂)) := by ring
        _ = 0 := by rw [htr_u, mul_zero]
    let pts : Fin 4 → ℝ := ![0, Real.pi, Real.pi / 2, 3 * Real.pi / 2]
    have hle : ∃ i : Fin 4, h (pts i) ≤ 0 := by
      by_contra hall; push Not at hall
      have h0 : 0 < h 0 := hall 0
      have h1 : 0 < h Real.pi := hall 1
      have h2 : 0 < h (Real.pi / 2) := hall 2
      have h3 : 0 < h (3 * Real.pi / 2) := hall 3
      nlinarith
    have hge : ∃ j : Fin 4, 0 ≤ h (pts j) := by
      by_contra hall; push Not at hall
      have h0 : h 0 < 0 := hall 0
      have h1 : h Real.pi < 0 := hall 1
      have h2 : h (Real.pi / 2) < 0 := hall 2
      have h3 : h (3 * Real.pi / 2) < 0 := hall 3
      nlinarith
    obtain ⟨i, hi⟩ := hle; obtain ⟨j, hj⟩ := hge
    have hbetween : ∃ θ ∈ Set.Icc (min (pts i) (pts j)) (max (pts i) (pts j)), h θ = 0 := by
      rcases le_total (pts i) (pts j) with hij | hji
      · rw [min_eq_left hij, max_eq_right hij]
        exact exists_zero_of_continuous_of_opp_sign hh_cont hij (Or.inl ⟨hi, hj⟩)
      · rw [min_eq_right hji, max_eq_left hji]
        exact exists_zero_of_continuous_of_opp_sign hh_cont hji (Or.inr ⟨hi, hj⟩)
    obtain ⟨θ, _, hθ⟩ := hbetween
    exact ⟨y θ, hy_norm θ, hy_Q₁ θ, hθ⟩

/-! ### 2. Commutator normal form, phase alignment, and symmetry conjugation on `Fin 3` -/

private lemma uMul3 (U : Matrix.unitaryGroup (Fin 3) ℂ) : U.1 * U.1ᴴ = 1 :=
  Unitary.coe_mul_star_self U

private lemma conjMulU3 (U : Matrix.unitaryGroup (Fin 3) ℂ) : U.1ᴴ * U.1 = 1 :=
  Unitary.coe_star_mul_self U

private lemma mul_vecMulVec_conjTranspose3 {m n : Type*} [Fintype n]
    (M : Matrix m n ℂ) (v : n → ℂ) :
    M * vecMulVec v (star v) * Mᴴ = vecMulVec (M *ᵥ v) (star (M *ᵥ v)) := by
  ext a b
  simp only [Matrix.mul_apply, vecMulVec_apply, conjTranspose_apply, Pi.star_apply, mulVec,
    dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma vecMulVec_mulVec3 {m : Type*} [Fintype m] (v w : m → ℂ) :
    vecMulVec v (star v) *ᵥ w = (star v ⬝ᵥ w) • v := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma exists_perm_neg_zero_pos {μ : Fin 3 → ℝ} (hsum : μ 0 + μ 1 + μ 2 = 0)
    (hzero : ∃ i, μ i = 0) (hne : ∃ i, μ i ≠ 0) :
    ∃ (σ : Equiv.Perm (Fin 3)) (a : ℝ),
      0 < a ∧ μ (σ 0) = -a ∧ μ (σ 1) = 0 ∧ μ (σ 2) = a := by
  obtain ⟨i₀, hi₀⟩ := hzero
  obtain ⟨i₁, hi₁⟩ := hne
  have hi₁₀ : i₁ ≠ i₀ := fun h ↦ hi₁ (h ▸ hi₀)
  have fin3_pair (x y : Fin 3) (hxy : x ≠ y) :
      ∃ σ : Equiv.Perm (Fin 3), σ 1 = y ∧ (σ 0 = x ∨ σ 2 = x) := by
    fin_cases x <;> fin_cases y
    · exact False.elim (hxy rfl)
    · exact ⟨1, rfl, Or.inl rfl⟩
    · exact ⟨Equiv.swap 1 2, by simp, Or.inl (by simp [Equiv.swap_apply_def])⟩
    · exact ⟨Equiv.swap 0 1, by simp, Or.inl (by simp)⟩
    · exact False.elim (hxy rfl)
    · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2,
        by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def],
        Or.inl (by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def])⟩
    · exact ⟨Equiv.swap 1 2 * Equiv.swap 0 1,
        by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def],
        Or.inl (by simp [Equiv.Perm.mul_apply])⟩
    · exact ⟨Equiv.swap 0 2, by simp [Equiv.swap_apply_def], Or.inl (by simp)⟩
    · exact False.elim (hxy rfl)
  obtain ⟨τ, hτ1, hτx⟩ := fin3_pair i₁ i₀ hi₁₀
  have hsum_τ : μ (τ 0) + μ (τ 1) + μ (τ 2) = 0 := by
    have h := Equiv.sum_comp τ μ
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at h
    linarith [h, hsum]
  have hτ0_ne : μ (τ 0) ≠ 0 := by
    rcases hτx with h | h
    · simpa [h] using hi₁
    · intro h0; apply hi₁; rw [← h]; linarith [show μ (τ 1) = 0 by simpa [hτ1] using hi₀]
  rcases lt_or_gt_of_ne hτ0_ne with hneg | hpos
  · exact ⟨τ, -μ (τ 0), neg_pos.mpr hneg, by ring, by simpa [hτ1] using hi₀,
      by linarith [show μ (τ 1) = 0 by simpa [hτ1] using hi₀]⟩
  · exact ⟨τ * Equiv.swap 0 2, μ (τ 0), hpos,
      by simp; linarith [show μ (τ 1) = 0 by simpa [hτ1] using hi₀],
      by simp [Equiv.swap_apply_def, hτ1, hi₀],
      by simp⟩

private lemma exists_diag_commutator_finThree {B₁ : Matrix (Fin 3) (Fin 3) ℂ}
    {u₁ v₁ : Fin 3 → ℂ}
    (hK₁_eq : B₁ᴴ * B₁ - B₁ * B₁ᴴ = vecMulVec v₁ (star v₁) - vecMulVec u₁ (star u₁))
    (hK₁ : B₁ᴴ * B₁ - B₁ * B₁ᴴ ≠ 0) :
    ∃ (U₂ : Matrix.unitaryGroup (Fin 3) ℂ) (a : ℝ), 0 < a ∧
      B₁ᴴ * B₁ - B₁ * B₁ᴴ = U₂.1 * Matrix.diagonal ![(-a : ℂ), 0, (a : ℂ)] * U₂.1ᴴ := by
  let K₁ := B₁ᴴ * B₁ - B₁ * B₁ᴴ
  have hK₁_herm : K₁.IsHermitian :=
    (isHermitian_conjTranspose_mul_self B₁).sub (isHermitian_mul_conjTranspose_self B₁)
  let U₀ := hK₁_herm.eigenvectorUnitary
  let μ := hK₁_herm.eigenvalues
  have hK₁_spec : K₁ = U₀.1 * Matrix.diagonal (Complex.ofReal ∘ μ) * U₀.1ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
      using hK₁_herm.spectral_theorem
  have hμ_sum : μ 0 + μ 1 + μ 2 = 0 := by
    have htr := hK₁_herm.trace_eq_sum_eigenvalues
    rw [show K₁.trace = 0 by simp [K₁, Matrix.trace_sub, Matrix.trace_mul_comm B₁ᴴ B₁],
      Fin.sum_univ_three] at htr
    exact Complex.ofReal_eq_zero.mp (by simpa [μ] using htr.symm)
  have hker_dim : ∃ w : Fin 3 → ℂ, w ≠ 0 ∧ K₁ *ᵥ w = 0 := by
    let L : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
      { toFun := fun w ↦ ![star u₁ ⬝ᵥ w, star v₁ ⬝ᵥ w]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [dotProduct_add]
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [dotProduct_smul] }
    have hkr := LinearMap.finrank_range_add_finrank_ker L
    have hrng : Module.finrank ℂ (LinearMap.range L) ≤ 2 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range L)
    rw [Module.finrank_fin_fun] at hkr
    have hker_ne : LinearMap.ker L ≠ ⊥ := by
      intro hbot
      have h0 : Module.finrank ℂ (LinearMap.ker L) = 0 := by rw [hbot]; simp
      omega
    obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hwL := LinearMap.mem_ker.mp hw_mem
    have hwu : star u₁ ⬝ᵥ w = 0 := by simpa [L] using congrFun hwL 0
    have hwv : star v₁ ⬝ᵥ w = 0 := by simpa [L] using congrFun hwL 1
    refine ⟨w, hw_ne, ?_⟩
    change (B₁ᴴ * B₁ - B₁ * B₁ᴴ) *ᵥ w = 0
    rw [hK₁_eq, sub_mulVec, vecMulVec_mulVec3, vecMulVec_mulVec3, hwu, hwv]
    simp only [zero_smul, sub_self]
  have hμ_has_zero : ∃ i, μ i = 0 := by
    obtain ⟨w, hw_ne, hw_ker⟩ := hker_dim
    let z : Fin 3 → ℂ := U₀.1ᴴ *ᵥ w
    have hz_ne : z ≠ 0 := fun h0 ↦ hw_ne (by
      have := congrArg (U₀.1 *ᵥ ·) h0
      simpa [z, mulVec_mulVec, uMul3 U₀] using this)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz_ne
    have hdz : Matrix.diagonal (Complex.ofReal ∘ μ) *ᵥ z = 0 := by
      have h1 := congrArg (U₀.1ᴴ *ᵥ ·) hw_ker
      rw [mulVec_zero, hK₁_spec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        conjMulU3 U₀, Matrix.one_mul, ← mulVec_mulVec] at h1
      exact h1
    exact ⟨i, Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp (by
      simpa [mulVec_diagonal] using congrFun hdz i)).resolve_right hi)⟩
  have hμ_ne : ∃ i, μ i ≠ 0 := by
    by_contra hall; push Not at hall
    exact hK₁ (hK₁_herm.eigenvalues_eq_zero_iff.mp (funext hall))
  obtain ⟨σ, a, ha_pos, hσ0, hσ1, hσ2⟩ := exists_perm_neg_zero_pos hμ_sum hμ_has_zero hμ_ne
  let P : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦ if i = σ j then 1 else 0
  have hP_unit : P ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    constructor <;> ext i j
    · simp only [P, Matrix.mul_apply, Matrix.of_apply, mul_boole, Matrix.one_apply]
      rw [Finset.sum_eq_single (σ i) (fun k _ hk ↦ by simp [hk])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp [σ.injective.eq_iff]
    · simp only [P, Matrix.mul_apply, Matrix.of_apply, boole_mul, Matrix.one_apply]
      rw [Finset.sum_eq_single (σ.symm j) (fun k _ hk ↦ by
        simp [show j ≠ σ k from fun h ↦ hk (σ.eq_symm_apply.mpr h.symm)])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp
  have hdiag_P : Matrix.diagonal (Complex.ofReal ∘ μ) =
      P * Matrix.diagonal ![(-a : ℂ), 0, (a : ℂ)] * Pᴴ := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, conjTranspose_apply, P, Matrix.of_apply,
      apply_ite star, star_one, star_zero, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single (σ.symm j) (fun k _ hk ↦ by
        simp [show j ≠ σ k from fun h ↦ hk (σ.eq_symm_apply.mpr h.symm)])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp only [Equiv.apply_symm_apply, ↓reduceIte, mul_one, Function.comp_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, one_mul]
      have hidx : μ i = μ (σ (σ.symm i)) := by simp
      rw [hidx]
      match h' : σ.symm i with
      | 0 => simp [hσ0]
      | 1 => simp [hσ1]
      | 2 => simp [hσ2]
    · simp [hij]
  refine ⟨U₀ * ⟨P, hP_unit⟩, a, ha_pos, ?_⟩
  change K₁ = (U₀.1 * P) * Matrix.diagonal ![(-a : ℂ), 0, (a : ℂ)] * (U₀.1 * P)ᴴ
  rw [hK₁_spec, hdiag_P]
  simp only [conjTranspose_mul, Matrix.mul_assoc]

private lemma phase_align_rankOne_pair_finThree {u₂ v₂ : Fin 3 → ℂ} {a : ℝ} (ha_pos : 0 < a)
    (hK₂_eq : vecMulVec v₂ (star v₂) - vecMulVec u₂ (star u₂) =
      Matrix.diagonal ![(-a : ℂ), 0, (a : ℂ)]) :
    ∃ u₂' : Fin 3 → ℂ,
      vecMulVec u₂' (star u₂') = vecMulVec u₂ (star u₂) ∧
      u₂' = ![star (v₂ 2), 0, star (v₂ 0)] ∧
      v₂ 1 = 0 ∧ Complex.normSq (v₂ 2) - Complex.normSq (v₂ 0) = a := by
  have he01 : v₂ 0 * star (v₂ 1) = u₂ 0 * star (u₂ 1) :=
    sub_eq_zero.mp (by simpa [vecMulVec_apply] using congrFun (congrFun hK₂_eq 0) 1)
  have he02 : v₂ 0 * star (v₂ 2) = u₂ 0 * star (u₂ 2) :=
    sub_eq_zero.mp (by simpa [vecMulVec_apply] using congrFun (congrFun hK₂_eq 0) 2)
  have hnorm0 : Complex.normSq (u₂ 0) - Complex.normSq (v₂ 0) = a := by
    have h := congrArg Complex.re (congrFun (congrFun hK₂_eq 0) 0)
    simp [vecMulVec_apply, Complex.mul_conj] at h; linarith
  have hnorm1 : Complex.normSq (v₂ 1) = Complex.normSq (u₂ 1) := by
    have h := congrArg Complex.re (congrFun (congrFun hK₂_eq 1) 1)
    simp [vecMulVec_apply, Complex.mul_conj] at h; linarith
  have hnorm2 : Complex.normSq (v₂ 2) - Complex.normSq (u₂ 2) = a := by
    have h := congrArg Complex.re (congrFun (congrFun hK₂_eq 2) 2)
    simp [vecMulVec_apply, Complex.mul_conj] at h; linarith
  have hnp01 : Complex.normSq (v₂ 0) * Complex.normSq (v₂ 1) =
      Complex.normSq (u₂ 0) * Complex.normSq (u₂ 1) := by
    simpa [Complex.normSq_mul, Complex.star_def, Complex.normSq_conj] using
      congrArg Complex.normSq he01
  have hu1_zero : u₂ 1 = 0 := by
    rw [hnorm1, show Complex.normSq (u₂ 0) = Complex.normSq (v₂ 0) + a by linarith] at hnp01
    have hmul : a * Complex.normSq (u₂ 1) = 0 := by linarith
    exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha_pos.ne')
  have hv1_zero : v₂ 1 = 0 := by
    apply Complex.normSq_eq_zero.mp
    rw [hnorm1, hu1_zero, Complex.normSq_zero]
  have hnp02 : Complex.normSq (v₂ 0) * Complex.normSq (v₂ 2) =
      Complex.normSq (u₂ 0) * Complex.normSq (u₂ 2) := by
    simpa [Complex.normSq_mul, Complex.star_def, Complex.normSq_conj] using
      congrArg Complex.normSq he02
  have hsq_02 : Complex.normSq (v₂ 0) = Complex.normSq (u₂ 2) := by
    rw [show Complex.normSq (u₂ 0) = Complex.normSq (v₂ 0) + a by linarith,
      show Complex.normSq (v₂ 2) = Complex.normSq (u₂ 2) + a by linarith] at hnp02
    have hmul : (Complex.normSq (v₂ 0) - Complex.normSq (u₂ 2)) * a = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right ha_pos.ne')
  have hsq_20 : Complex.normSq (v₂ 2) = Complex.normSq (u₂ 0) := by linarith
  have hv₂2_ne : v₂ 2 ≠ 0 := fun h0 ↦ by
    simp [h0] at hnorm2; linarith [Complex.normSq_nonneg (u₂ 2)]
  let ζ : ℂ := star (u₂ 0) / v₂ 2
  have hvu : star (u₂ 0) * u₂ 0 = star (v₂ 2) * v₂ 2 := by
    simp only [Complex.star_def, mul_comm _ (u₂ 0), mul_comm _ (v₂ 2), Complex.mul_conj, hsq_20]
  have hcross : star (u₂ 0) * u₂ 2 = star (v₂ 0) * v₂ 2 := by
    simpa [star_mul, star_star, mul_comm] using (congrArg star he02).symm
  refine ⟨ζ • u₂, ?_, ?_, hv1_zero, by linarith⟩
  · have hζ_norm : ζ * star ζ = 1 := by
      have hden : star (v₂ 2) * v₂ 2 ≠ 0 := mul_ne_zero (star_ne_zero.mpr hv₂2_ne) hv₂2_ne
      rw [show ζ * star ζ = (star (u₂ 0) * u₂ 0) / (star (v₂ 2) * v₂ 2) by
        simp only [ζ, star_div₀, star_star]; ring, hvu, div_self hden]
    ext i j; simp only [vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul]
    rw [show ζ * u₂ i * (star (u₂ j) * star ζ) = (ζ * star ζ) * (u₂ i * star (u₂ j)) by ring,
      hζ_norm, one_mul]
  · ext i; fin_cases i
    · change ζ * u₂ 0 = star (v₂ 2)
      rw [div_mul_eq_mul_div, hvu, mul_div_cancel_right₀ _ hv₂2_ne]
    · simp [hu1_zero]
    · change ζ * u₂ 2 = star (v₂ 0)
      rw [div_mul_eq_mul_div, hcross, mul_div_cancel_right₀ _ hv₂2_ne]

private lemma offdiag_identities_of_commutator_diag {B₂ : Matrix (Fin 3) (Fin 3) ℂ} {a : ℝ}
    (ha_pos : 0 < a)
    (hK₂ : B₂ᴴ * B₂ - B₂ * B₂ᴴ = Matrix.diagonal ![(-a : ℂ), 0, (a : ℂ)]) :
    B₂ 0 0 = B₂ 2 2 ∧
      ∃ θ : ℂ, θ * star θ = 1 ∧ B₂ 0 1 = θ * B₂ 1 2 ∧ B₂ 2 1 = θ * B₂ 1 0 := by
  let K₂ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![(-a : ℂ), 0, (a : ℂ)]
  have hK₂' : B₂ᴴ * B₂ - B₂ * B₂ᴴ = K₂ := hK₂
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
  have hB0022 : B₂ 0 0 = B₂ 2 2 := by
    have htr : (B₂ * K₂).trace = 0 := by
      rw [← hK₂', Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc B₂ B₂ᴴ B₂,
        Matrix.trace_mul_comm (B₂ * B₂ᴴ) B₂, sub_self]
    have hcalc : (B₂ * K₂).trace = (a : ℂ) * (B₂ 2 2 - B₂ 0 0) := by
      simp [K₂, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, Matrix.mul_apply]; ring
    rw [hcalc, mul_eq_zero] at htr
    exact (sub_eq_zero.mp (htr.resolve_left ha_ne)).symm
  have hprod : B₂ 0 1 * B₂ 1 0 = B₂ 2 1 * B₂ 1 2 := by
    have htr : (B₂ * B₂ * K₂).trace = 0 := by
      rw [← hK₂', Matrix.mul_sub, Matrix.trace_sub]
      have hcyc : ((B₂ * B₂) * (B₂ᴴ * B₂)).trace = ((B₂ * B₂) * (B₂ * B₂ᴴ)).trace := by
        rw [← Matrix.mul_assoc (B₂ * B₂) B₂ᴴ B₂, Matrix.trace_mul_comm ((B₂ * B₂) * B₂ᴴ) B₂]
        simp only [Matrix.mul_assoc]
      rw [hcyc, sub_self]
    have hcalc : (B₂ * B₂ * K₂).trace = (a : ℂ) * (B₂ 2 1 * B₂ 1 2 - B₂ 0 1 * B₂ 1 0) := by
      simp only [K₂, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Fin.sum_univ_three, mul_ite, mul_zero]
      simp [hB0022]; ring
    rw [hcalc, mul_eq_zero] at htr
    exact (sub_eq_zero.mp (htr.resolve_left ha_ne)).symm
  have hconj_re (z : ℂ) : (star z * z).re = Complex.normSq z := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hmul_conj_re (z : ℂ) : (z * star z).re = Complex.normSq z := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hent11 : Complex.normSq (B₂ 0 1) + Complex.normSq (B₂ 2 1) =
      Complex.normSq (B₂ 1 0) + Complex.normSq (B₂ 1 2) := by
    have h := congrArg Complex.re (congrFun (congrFun hK₂ 1) 1)
    have hK11 : ((Matrix.diagonal ![(-a : ℂ), 0, (a : ℂ)]) 1 1).re = 0 := by simp
    rw [hK11] at h
    simp only [Matrix.sub_apply, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_three,
      Complex.sub_re, Complex.add_re] at h
    simp_rw [hconj_re, hmul_conj_re] at h
    linarith
  have htr_sq : Complex.normSq (B₂ 1 2) + Complex.normSq (B₂ 2 1) =
      Complex.normSq (B₂ 1 0) + Complex.normSq (B₂ 0 1) := by
    let X := B₂ᴴ * B₂; let Y := B₂ * B₂ᴴ
    have htr : ((X + Y) * K₂).trace = 0 := by
      rw [← hK₂']
      change ((X + Y) * (X - Y)).trace = 0
      rw [show (X + Y) * (X - Y) = X * X - X * Y + Y * X - Y * Y by noncomm_ring,
        Matrix.trace_sub, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_mul_comm X Y]
      have hXXYY : (X * X).trace = (Y * Y).trace := by
        dsimp only [X, Y]
        rw [Matrix.mul_assoc B₂ᴴ B₂ (B₂ᴴ * B₂), Matrix.trace_mul_comm B₂ᴴ (B₂ * (B₂ᴴ * B₂))]
        simp only [Matrix.mul_assoc]
      rw [hXXYY]; ring
    have hcalc : ((X + Y) * K₂).trace.re = (a : ℝ) * (Complex.normSq (B₂ 1 2) +
        Complex.normSq (B₂ 2 1) - Complex.normSq (B₂ 1 0) - Complex.normSq (B₂ 0 1)) := by
      have htr_val : ((X + Y) * K₂).trace = (a : ℂ) * ((X 2 2 + Y 2 2) - (X 0 0 + Y 0 0)) := by
        simp [K₂, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]; ring
      rw [htr_val, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hx22 : (X 2 2).re =
          Complex.normSq (B₂ 0 2) + Complex.normSq (B₂ 1 2) + Complex.normSq (B₂ 2 2) := by
        simp only [X, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_three, Complex.add_re]
        simp_rw [hconj_re]
      have hy22 : (Y 2 2).re =
          Complex.normSq (B₂ 2 0) + Complex.normSq (B₂ 2 1) + Complex.normSq (B₂ 2 2) := by
        simp only [Y, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_three, Complex.add_re]
        simp_rw [hmul_conj_re]
      have hx00 : (X 0 0).re =
          Complex.normSq (B₂ 0 0) + Complex.normSq (B₂ 1 0) + Complex.normSq (B₂ 2 0) := by
        simp only [X, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_three, Complex.add_re]
        simp_rw [hconj_re]
      have hy00 : (Y 0 0).re =
          Complex.normSq (B₂ 0 0) + Complex.normSq (B₂ 0 1) + Complex.normSq (B₂ 0 2) := by
        simp only [Y, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_three, Complex.add_re]
        simp_rw [hmul_conj_re]
      rw [Complex.sub_re, Complex.add_re, Complex.add_re, hx22, hy22, hx00, hy00, hB0022]
      ring
    have hre0 := congrArg Complex.re htr
    rw [Complex.zero_re, hcalc, mul_eq_zero] at hre0
    linarith [hre0.resolve_left ha_pos.ne']
  have hn01 : Complex.normSq (B₂ 0 1) = Complex.normSq (B₂ 1 2) := by linarith
  have hn21 : Complex.normSq (B₂ 2 1) = Complex.normSq (B₂ 1 0) := by linarith
  refine ⟨hB0022, ?_⟩
  by_cases h12 : B₂ 1 2 ≠ 0
  · refine ⟨B₂ 0 1 / B₂ 1 2, ?_, (div_mul_cancel₀ _ h12).symm, ?_⟩
    · have hden : Complex.normSq (B₂ 1 2) ≠ 0 := (Complex.normSq_pos.mpr h12).ne'
      rw [show (B₂ 0 1 / B₂ 1 2) * star (B₂ 0 1 / B₂ 1 2) =
          ((Complex.normSq (B₂ 0 1) : ℂ) / (Complex.normSq (B₂ 1 2) : ℂ)) by
        simp only [Complex.star_def, star_div₀, div_mul_div_comm, Complex.mul_conj]]
      rw [hn01, div_self (Complex.ofReal_ne_zero.mpr hden)]
    · rw [div_mul_eq_mul_div, hprod, mul_div_cancel_right₀ _ h12]
  · rw [not_not] at h12
    have h01 : B₂ 0 1 = 0 := Complex.normSq_eq_zero.mp (by rw [hn01, h12, Complex.normSq_zero])
    by_cases h10 : B₂ 1 0 ≠ 0
    · refine ⟨B₂ 2 1 / B₂ 1 0, ?_, by simp [h01, h12], (div_mul_cancel₀ _ h10).symm⟩
      have hden : Complex.normSq (B₂ 1 0) ≠ 0 := (Complex.normSq_pos.mpr h10).ne'
      rw [show (B₂ 2 1 / B₂ 1 0) * star (B₂ 2 1 / B₂ 1 0) =
          ((Complex.normSq (B₂ 2 1) : ℂ) / (Complex.normSq (B₂ 1 0) : ℂ)) by
        simp only [Complex.star_def, star_div₀, div_mul_div_comm, Complex.mul_conj]]
      rw [hn21, div_self (Complex.ofReal_ne_zero.mpr hden)]
    · rw [not_not] at h10
      have h21 : B₂ 2 1 = 0 := Complex.normSq_eq_zero.mp (by rw [hn21, h10, Complex.normSq_zero])
      exact ⟨1, by simp, by simp [h01, h12], by simp [h21, h10]⟩

private def JMat : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 0, 1, 0; 1, 0, 0]

private lemma JMat_transpose : JMatᵀ = JMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [JMat]

private lemma JMat_mul_self : JMat * JMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [JMat, Matrix.mul_apply, Fin.sum_univ_three]

private lemma JMat_map_star : JMat.map star = JMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [JMat]

private def fourierThree : Matrix (Fin 3) (Fin 3) ℂ :=
  ((Real.sqrt 2)⁻¹ : ℂ) • !![1, 0, 1; 0, (Real.sqrt 2 : ℂ), 0; Complex.I, 0, -Complex.I]

private lemma fourierThree_mul_conjTranspose : fourierThree * fourierThreeᴴ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [fourierThree, Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply,
      Complex.conj_ofReal] <;> ring_nf <;>
    simp [Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]

private lemma fourierThree_conjTranspose_mul : fourierThreeᴴ * fourierThree = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [fourierThree, Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply,
      Complex.conj_ofReal] <;> ring_nf <;>
    simp [Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt zero_le_two] <;> norm_num

private lemma fourierThree_mul_JMat : fourierThree * JMat = fourierThree.map star := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [fourierThree, JMat, Matrix.mul_apply, Fin.sum_univ_three, Complex.conj_ofReal]

private lemma JMat_mul_fourierThree_conjTranspose : JMat * fourierThreeᴴ = fourierThreeᵀ := by
  have h := congrArg Matrix.conjTranspose fourierThree_mul_JMat
  have hJ : JMatᴴ = JMat := by ext i j; fin_cases i <;> fin_cases j <;> simp [JMat]
  rw [conjTranspose_mul, hJ] at h
  have hmap : (fourierThree.map star)ᴴ = fourierThreeᵀ := by ext i j; simp
  exact h.trans hmap

private def skewVec (u : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, u 2, -u 1; -u 2, 0, u 0; u 1, -u 0, 0]

private lemma skewVec_transpose (u : Fin 3 → ℂ) : (skewVec u)ᵀ = -skewVec u := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [skewVec]

private lemma det_finThree_eq_dot_skew_mulVec (u y z : Fin 3 → ℂ) :
    Matrix.det (Matrix.of ![u, y, z]) = y ⬝ᵥ (skewVec u *ᵥ z) := by
  rw [Matrix.det_fin_three]
  simp only [dotProduct, mulVec, skewVec, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

private lemma linear_comb_of_det_zero_of_skew_star {u₄ : Fin 3 → ℂ}
    (hindep : u₄ 0 * star (u₄ 2) - u₄ 2 * star (u₄ 0) ≠ 0)
    {y : Fin 3 → ℝ} (hy_norm : y ⬝ᵥ y = 1) (M : Matrix (Fin 3) (Fin 3) ℂ)
    (hdet : Matrix.det (Matrix.of ![u₄, Complex.ofReal ∘ y, M *ᵥ (Complex.ofReal ∘ y)]) = 0) :
    ∃ lam c : ℂ, M *ᵥ (Complex.ofReal ∘ y) = lam • (Complex.ofReal ∘ y) - c • u₄ := by
  let yC : Fin 3 → ℂ := Complex.ofReal ∘ y
  let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![u₄, yC, M *ᵥ yC]
  have hdetT : Aᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hdet
  obtain ⟨w, hw_ne, hw_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  have hlin : w 0 • u₄ + w 1 • yC + w 2 • (M *ᵥ yC) = 0 := by
    ext i
    have hi := congrFun hw_mul i
    simp only [A, mulVec, dotProduct, transpose_apply, Matrix.of_apply, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Pi.zero_apply] at hi
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mulVec, dotProduct,
      Fin.sum_univ_three]
    linear_combination hi
  have hu_ne : u₄ ≠ 0 := fun h0 ↦ hindep (by simp [h0])
  have hyC_ne : yC ≠ 0 := fun h0 ↦ by
    have hy0 : y = 0 := funext fun i ↦ Complex.ofReal_eq_zero.mp (congrFun h0 i)
    rw [hy0, dotProduct_zero] at hy_norm; exact one_ne_zero hy_norm.symm
  have hw2_ne : w 2 ≠ 0 := by
    intro hw2
    rw [hw2, zero_smul, add_zero] at hlin
    by_cases hw1 : w 1 = 0
    · rw [hw1, zero_smul, add_zero] at hlin
      have hw0 : w 0 ≠ 0 := fun hw0 ↦ hw_ne (by ext i; fin_cases i <;> assumption)
      exact hu_ne ((smul_eq_zero.mp hlin).resolve_left hw0)
    · let γ : ℂ := -w 0 / w 1
      have hy_eq : yC = γ • u₄ := by
        have h1 : w 1 • yC = (-w 0) • u₄ := by
          have h0 := eq_neg_of_add_eq_zero_right hlin
          rwa [← neg_smul] at h0
        calc yC = (w 1)⁻¹ • (w 1 • yC) := by rw [smul_smul, inv_mul_cancel₀ hw1, one_smul]
          _ = (w 1)⁻¹ • ((-w 0) • u₄) := by rw [h1]
          _ = γ • u₄ := by rw [smul_smul]; congr 1; ring
      have hγ_ne : γ ≠ 0 := fun h0 ↦ hyC_ne (by simpa [h0] using hy_eq)
      have hystar : star yC = yC := by ext i; simp [yC]
      have hcomb : γ • u₄ = star γ • star u₄ := by
        calc γ • u₄ = yC := hy_eq.symm
          _ = star yC := hystar.symm
          _ = star (γ • u₄) := by rw [hy_eq]
          _ = star γ • star u₄ := star_smul γ u₄
      have hc0 := congrFun hcomb 0
      have hc2 := congrFun hcomb 2
      have hcalc : γ * (u₄ 0 * star (u₄ 2) - u₄ 2 * star (u₄ 0)) = 0 := by
        calc γ * (u₄ 0 * star (u₄ 2) - u₄ 2 * star (u₄ 0))
            = (γ * u₄ 0) * star (u₄ 2) - (γ * u₄ 2) * star (u₄ 0) := by ring
          _ = (star γ * star (u₄ 0)) * star (u₄ 2) -
                (star γ * star (u₄ 2)) * star (u₄ 0) := by
              change (γ • u₄) 0 * star (u₄ 2) - (γ • u₄) 2 * star (u₄ 0) = _
              rw [hc0, hc2]; rfl
          _ = 0 := by ring
      exact hindep ((mul_eq_zero.mp hcalc).resolve_left hγ_ne)
  refine ⟨-w 1 / w 2, w 0 / w 2, ?_⟩
  have h1 : w 2 • (M *ᵥ yC) = -(w 0 • u₄ + w 1 • yC) := eq_neg_of_add_eq_zero_right hlin
  calc M *ᵥ yC = (w 2)⁻¹ • (w 2 • (M *ᵥ yC)) := by rw [smul_smul, inv_mul_cancel₀ hw2_ne, one_smul]
    _ = (w 2)⁻¹ • (-(w 0 • u₄ + w 1 • yC)) := by rw [h1]
    _ = (-w 1 / w 2) • yC - (w 0 / w 2) • u₄ := by
        ext i; simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, Pi.add_apply, smul_eq_mul]
        ring

/-! ### 3. Rank-`(4, 4)` PPT separability on `Fin 2 × Fin 3` -/

private lemma schur_conj_lower3 {M B C D : Matrix (Fin 3) (Fin 3) ℂ}
    (hMR : Mᴴ * M = 1) (hC : C = Bᴴ * B + D) :
    M * C * Mᴴ = (M * B * Mᴴ)ᴴ * (M * B * Mᴴ) + M * D * Mᴴ := by
  rw [hC, Matrix.mul_add, Matrix.add_mul]; congr 1
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Mᴴ M, hMR, Matrix.one_mul]

private lemma schur_conj_upper3 {M B C D : Matrix (Fin 3) (Fin 3) ℂ}
    (hMR : Mᴴ * M = 1) (hC : C = B * Bᴴ + D) :
    M * C * Mᴴ = (M * B * Mᴴ) * (M * B * Mᴴ)ᴴ + M * D * Mᴴ := by
  rw [hC, Matrix.mul_add, Matrix.add_mul]; congr 1
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Mᴴ M, hMR, Matrix.one_mul]

private lemma unitary_kronecker_conj_step {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hML : M * Mᴴ = 1) (hMR : Mᴴ * M = 1)
    {W : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ} (hW : IsPPT W) (h00 : block00 W = 1)
    {u v : Fin 3 → ℂ}
    (hCu : block11 W = (block01 W)ᴴ * block01 W + vecMulVec u (star u))
    (hCv : block11 W = block01 W * (block01 W)ᴴ + vecMulVec v (star v)) :
    let W' := ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M) * W *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M)ᴴ
    IsPPT W' ∧ (W'.IsSeparableMatrix ↔ W.IsSeparableMatrix) ∧
      pptRankSum W' = pptRankSum W ∧ block00 W' = 1 ∧
      block01 W' = M * block01 W * Mᴴ ∧
      block11 W' = (block01 W')ᴴ * block01 W' + vecMulVec (M *ᵥ u) (star (M *ᵥ u)) ∧
      block11 W' = block01 W' * (block01 W')ᴴ + vecMulVec (M *ᵥ v) (star (M *ᵥ v)) := by
  have hM_unit : IsUnit M := ⟨⟨M, Mᴴ, hML, hMR⟩, rfl⟩
  refine ⟨IsPPT.conj_kronecker hW _ M,
    isSeparableMatrix_conj_kronecker_iff_of_isUnit isUnit_one hM_unit,
    pptRankSum_conj_kronecker_of_isUnit isUnit_one hM_unit W, ?_, ?_, ?_, ?_⟩
  · rw [block00_conj_kronecker_one, h00, Matrix.mul_one, hML]
  · exact block01_conj_kronecker_one M W
  · rw [block11_conj_kronecker_one, block01_conj_kronecker_one,
      ← mul_vecMulVec_conjTranspose3 M u]
    exact schur_conj_lower3 hMR hCu
  · rw [block11_conj_kronecker_one, block01_conj_kronecker_one,
      ← mul_vecMulVec_conjTranspose3 M v]
    exact schur_conj_upper3 hMR hCv

private lemma isSeparableMatrix_of_block00_one_rank_four_four
    {W₁ : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (hW₁ : IsPPT W₁) (h00₁ : block00 W₁ = 1)
    (hrk₁ : W₁.rank = 4) (hrkPT₁ : (partialTransposeLeft W₁).rank = 4)
    (hih₁ : ∀ W' : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ,
      IsPPT W' → pptRankSum W' < pptRankSum W₁ → W'.IsSeparableMatrix) :
    W₁.IsSeparableMatrix := by
  have hsc := schur_complement_of_block00_one hW₁.posSemidef.isHermitian h00₁
  obtain ⟨hD₁_psd, hD₁_rk⟩ := hsc.1 hW₁.posSemidef
  obtain ⟨hD₂_psd, hD₂_rk⟩ := hsc.2 hW₁.posSemidef_partialTransposeLeft
  obtain ⟨u₁, hu₁_ne, hD₁_eq⟩ := exists_rankOne_vecMulVec_of_posSemidef_rank_one hD₁_psd (by omega)
  obtain ⟨v₁, hv₁_ne, hD₂_eq⟩ := exists_rankOne_vecMulVec_of_posSemidef_rank_one hD₂_psd (by omega)
  let B₁ := block01 W₁; let C₁ := block11 W₁
  have hCu₁ : C₁ = B₁ᴴ * B₁ + vecMulVec u₁ (star u₁) := by rw [← hD₁_eq]; simp [C₁, B₁]
  have hCv₁ : C₁ = B₁ * B₁ᴴ + vecMulVec v₁ (star v₁) := by rw [← hD₂_eq]; simp [C₁, B₁]
  have hK₁_eq : B₁ᴴ * B₁ - B₁ * B₁ᴴ = vecMulVec v₁ (star v₁) - vecMulVec u₁ (star u₁) := by
    rw [← add_sub_cancel_right (B₁ᴴ * B₁) (vecMulVec u₁ (star u₁)), hCu₁.symm.trans hCv₁]; abel
  by_cases hK₁ : B₁ᴴ * B₁ - B₁ * B₁ᴴ = 0
  · exact isSeparableMatrix_of_block00_one_normal hW₁.posSemidef.isHermitian h00₁ hD₁_psd
      (sub_eq_zero.mp hK₁)
  obtain ⟨U₂, a, ha_pos, hK₁_diag⟩ := exists_diag_commutator_finThree hK₁_eq hK₁
  obtain ⟨hW₂_ppt, hsep₂, hrk₂, h00₂, hB₂_eq, hCu₂, hCv₂⟩ :=
    unitary_kronecker_conj_step (M := U₂.1ᴴ)
      (by rw [conjTranspose_conjTranspose]; exact conjMulU3 U₂)
      (by rw [conjTranspose_conjTranspose]; exact uMul3 U₂)
      hW₁ h00₁ hCu₁ hCv₁
  let W₂ := ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U₂.1ᴴ) * W₁ *
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U₂.1ᴴ)ᴴ
  let B₂ := block01 W₂; let u₂ := U₂.1ᴴ *ᵥ u₁; let v₂ := U₂.1ᴴ *ᵥ v₁
  have hK₂_eq : vecMulVec v₂ (star v₂) - vecMulVec u₂ (star u₂) =
      Matrix.diagonal ![(-a : ℂ), 0, (a : ℂ)] := by
    have h1 : B₂ᴴ * B₂ - B₂ * B₂ᴴ = vecMulVec v₂ (star v₂) - vecMulVec u₂ (star u₂) := by
      rw [← add_sub_cancel_right (B₂ᴴ * B₂) (vecMulVec u₂ (star u₂)), hCu₂.symm.trans hCv₂]; abel
    have h2 : B₂ᴴ * B₂ - B₂ * B₂ᴴ = U₂.1ᴴ * (B₁ᴴ * B₁ - B₁ * B₁ᴴ) * U₂.1 := by
      dsimp only [B₂, W₂]
      rw [hB₂_eq]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_sub,
        Matrix.sub_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U₂.1, uMul3 U₂, Matrix.one_mul,
        ← Matrix.mul_assoc U₂.1, uMul3 U₂, Matrix.one_mul]
    rw [← h1, h2, hK₁_diag]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U₂.1ᴴ, conjMulU3 U₂, Matrix.one_mul, Matrix.mul_one]
  have hK₂_B : B₂ᴴ * B₂ - B₂ * B₂ᴴ = Matrix.diagonal ![(-a : ℂ), 0, (a : ℂ)] := by
    rw [← hK₂_eq, ← add_sub_cancel_right (B₂ᴴ * B₂) (vecMulVec u₂ (star u₂)), hCu₂.symm.trans hCv₂]
    abel
  obtain ⟨u₂', hu₂'_outer, hu₂'_val, hv₂1, hdiff⟩ :=
    phase_align_rankOne_pair_finThree ha_pos hK₂_eq
  obtain ⟨hB₂_diag, θ, hθ_norm, hB01, hB21⟩ :=
    offdiag_identities_of_commutator_diag ha_pos hK₂_B
  let D : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![θ, 1, 1]
  have hθ_norm' : star θ * θ = 1 := by rw [mul_comm, hθ_norm]
  have hDL : Dᴴ * D = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D]
    simpa [Complex.star_def] using hθ_norm'
  have hDR : D * Dᴴ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D]
    simpa [Complex.star_def] using hθ_norm
  have hCu₂' : block11 W₂ = B₂ᴴ * B₂ + vecMulVec u₂' (star u₂') := by
    rw [hu₂'_outer]; exact hCu₂
  obtain ⟨hW₃_ppt, hsep₃, hrk₃, h00₃, hB₃_eq, hCu₃, hCv₃⟩ :=
    unitary_kronecker_conj_step (M := Dᴴ)
      (by rw [conjTranspose_conjTranspose]; exact hDL)
      (by rw [conjTranspose_conjTranspose]; exact hDR)
      hW₂_ppt h00₂ hCu₂' hCv₂
  let W₃ := ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Dᴴ) * W₂ *
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Dᴴ)ᴴ
  let B₃ := block01 W₃; let u₃ := θ • (Dᴴ *ᵥ u₂'); let v₃ := Dᴴ *ᵥ v₂
  have hCu₃' : block11 W₃ = B₃ᴴ * B₃ + vecMulVec u₃ (star u₃) := by
    have hsm : vecMulVec u₃ (star u₃) = vecMulVec (Dᴴ *ᵥ u₂') (star (Dᴴ *ᵥ u₂')) := by
      ext i j; simp only [u₃, vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul]
      rw [show θ * (Dᴴ *ᵥ u₂') i * (star ((Dᴴ *ᵥ u₂') j) * star θ) =
        (θ * star θ) * ((Dᴴ *ᵥ u₂') i * star ((Dᴴ *ᵥ u₂') j)) by ring, hθ_norm, one_mul]
    rw [hsm]; exact hCu₃
  have hB₃_eq' : B₃ = Dᴴ * B₂ * D := by
    dsimp only [B₃, W₃]
    rw [hB₃_eq, conjTranspose_conjTranspose]
  have hB₃_symm : B₃ = JMat * B₃ᵀ * JMat := by
    rw [hB₃_eq']
    have hD_tr : Dᵀ = D := by ext i j; fin_cases i <;> fin_cases j <;> simp [D]
    have hDH_tr : (Dᴴ)ᵀ = Dᴴ := by ext i j; fin_cases i <;> fin_cases j <;> simp [D]
    have hDH_eq : Dᴴ = Matrix.diagonal ![star θ, 1, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D]
    have hJ_conj (M : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
        (JMat * M * JMat) i j = M (Fin.rev i) (Fin.rev j) := by
      fin_cases i <;> fin_cases j <;>
        simp [JMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    have hL (i j : Fin 3) :
        (Dᴴ * B₂ * D) i j = ![star θ, 1, 1] i * B₂ i j * ![θ, 1, 1] j := by
      rw [Matrix.mul_assoc, hDH_eq, Matrix.diagonal_mul, Matrix.mul_diagonal]
      ring
    have hR (i j : Fin 3) :
        (D * B₂ᵀ * Dᴴ) i j = ![θ, 1, 1] i * B₂ j i * ![star θ, 1, 1] j := by
      dsimp only [D]
      rw [Matrix.mul_assoc, hDH_eq, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.transpose_apply]
      ring
    have h_mul_star : θ * star θ = 1 := hθ_norm
    have h_star_mul : star θ * θ = 1 := hθ_norm'
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hD_tr, hDH_tr, ← Matrix.mul_assoc D B₂ᵀ Dᴴ]
    ext i j
    rw [hJ_conj, hL, hR]
    fin_cases i <;> fin_cases j
    · change star θ * B₂ 0 0 * θ = 1 * B₂ 2 2 * 1
      rw [hB₂_diag]; linear_combination B₂ 2 2 * h_star_mul
    · change star θ * B₂ 0 1 * 1 = 1 * B₂ 1 2 * 1
      rw [hB01]; linear_combination B₂ 1 2 * h_star_mul
    · change star θ * B₂ 0 2 * 1 = 1 * B₂ 0 2 * star θ
      ring
    · change 1 * B₂ 1 0 * θ = 1 * B₂ 2 1 * 1
      rw [hB21]; ring
    · rfl
    · change 1 * B₂ 1 2 * 1 = 1 * B₂ 0 1 * star θ
      rw [hB01]; linear_combination -B₂ 1 2 * h_mul_star
    · change 1 * B₂ 2 0 * θ = θ * B₂ 2 0 * 1
      ring
    · change 1 * B₂ 2 1 * 1 = θ * B₂ 1 0 * 1
      rw [hB21]; ring
    · change 1 * B₂ 2 2 * 1 = θ * B₂ 0 0 * star θ
      rw [hB₂_diag]; linear_combination -B₂ 2 2 * h_mul_star
  have hu₃_0 : u₃ 0 = star (v₂ 2) := by
    have hD0 : (Dᴴ *ᵥ u₂') 0 = star θ * star (v₂ 2) := by
      simp [D, hu₂'_val, mulVec, dotProduct, Fin.sum_univ_three]
    calc u₃ 0 = θ * (Dᴴ *ᵥ u₂') 0 := rfl
      _ = (θ * star θ) * star (v₂ 2) := by rw [hD0]; ring
      _ = star (v₂ 2) := by rw [hθ_norm, one_mul]
  have hu₃_1 : u₃ 1 = 0 := by
    simp [u₃, D, hu₂'_val, mulVec, dotProduct, Fin.sum_univ_three]
  have hu₃_2 : u₃ 2 = θ * star (v₂ 0) := by
    simp [u₃, D, hu₂'_val, mulVec, dotProduct, Fin.sum_univ_three]
  have hu₃_eq : u₃ = JMat *ᵥ star v₃ := by
    have hv₃_0 : v₃ 0 = star θ * v₂ 0 := by
      simp [v₃, D, mulVec, dotProduct, Fin.sum_univ_three]
    have hv₃_1 : v₃ 1 = 0 := by
      simp [v₃, D, hv₂1, mulVec, dotProduct, Fin.sum_univ_three]
    have hv₃_2 : v₃ 2 = v₂ 2 := by
      simp [v₃, D, mulVec, dotProduct, Fin.sum_univ_three]
    ext i; fin_cases i
    · change u₃ 0 = (JMat *ᵥ star v₃) 0
      rw [hu₃_0]
      simp [JMat, mulVec, dotProduct, Fin.sum_univ_three, hv₃_2]
    · change u₃ 1 = (JMat *ᵥ star v₃) 1
      rw [hu₃_1]
      simp [JMat, mulVec, dotProduct, Fin.sum_univ_three, hv₃_1]
    · change u₃ 2 = (JMat *ᵥ star v₃) 2
      rw [hu₃_2]
      simp [JMat, mulVec, dotProduct, Fin.sum_univ_three, hv₃_0, mul_comm]
  have hu₃_diff : Complex.normSq (u₃ 0) - Complex.normSq (u₃ 2) = a := by
    have hθ_ns : Complex.normSq θ = 1 := by
      rw [← Complex.ofReal_inj, ← Complex.mul_conj]
      simpa [Complex.star_def] using hθ_norm
    rw [hu₃_0, hu₃_2, Complex.normSq_mul, hθ_ns, one_mul, Complex.star_def, Complex.normSq_conj,
      Complex.normSq_conj]
    exact hdiff
  let U := fourierThree
  obtain ⟨hW₄_ppt, hsep₄, hrk₄, h00₄, hB₄_eq, hCu₄, hCv₄⟩ :=
    unitary_kronecker_conj_step (M := U) fourierThree_mul_conjTranspose
      fourierThree_conjTranspose_mul hW₃_ppt h00₃ hCu₃' hCv₃
  let W₄ := ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U) * W₃ *
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U)ᴴ
  let B₄ := block01 W₄; let u₄ := U *ᵥ u₃; let v₄ := U *ᵥ v₃
  have hB₄_symm : B₄ᵀ = B₄ := by
    calc B₄ᵀ = (U * B₃ * Uᴴ)ᵀ := by rw [show B₄ = U * B₃ * Uᴴ from hB₄_eq]
      _ = (Uᴴ)ᵀ * (B₃ᵀ * Uᵀ) := by rw [Matrix.transpose_mul, Matrix.transpose_mul]
      _ = (U * JMat) * (B₃ᵀ * (JMat * Uᴴ)) := by
        rw [Matrix.conjTranspose_transpose, ← fourierThree_mul_JMat,
          ← JMat_mul_fourierThree_conjTranspose]
      _ = U * (JMat * B₃ᵀ * JMat) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = B₄ := by rw [← hB₃_symm, ← show B₄ = U * B₃ * Uᴴ from hB₄_eq]
  have hv₄_star : v₄ = star u₄ := by
    have hv₃_eq : v₃ = JMat *ᵥ star u₃ := by
      have h1 := congrArg star hu₃_eq
      have h2 : star u₃ = JMat *ᵥ v₃ := by
        calc star u₃ = star (JMat *ᵥ star v₃) := h1
          _ = (JMat.map star) *ᵥ star (star v₃) := by
            ext i; simp [mulVec, dotProduct, star_sum]
          _ = JMat *ᵥ v₃ := by rw [JMat_map_star, star_star]
      have h3 := congrArg (JMat *ᵥ ·) h2
      rw [mulVec_mulVec, JMat_mul_self, one_mulVec] at h3
      exact h3.symm
    calc v₄ = U *ᵥ (JMat *ᵥ star u₃) := by rw [← hv₃_eq]
      _ = (U * JMat) *ᵥ star u₃ := mulVec_mulVec _ _ _
      _ = (U.map star) *ᵥ star u₃ := by rw [fourierThree_mul_JMat]
      _ = star (U *ᵥ u₃) := by ext i; simp [mulVec, dotProduct, star_sum]
  have hindep : u₄ 0 * star (u₄ 2) - u₄ 2 * star (u₄ 0) ≠ 0 := by
    have hs2 : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]; norm_num
    have hcalc : u₄ 0 * star (u₄ 2) - u₄ 2 * star (u₄ 0) = -Complex.I * (a : ℂ) := by
      have hu40 : u₄ 0 = ((Real.sqrt 2 : ℂ)⁻¹) * (u₃ 0 + u₃ 2) := by
        simp [u₄, U, fourierThree, dotProduct, Fin.sum_univ_three]; ring
      have hu42 : u₄ 2 = ((Real.sqrt 2 : ℂ)⁻¹) * (Complex.I * u₃ 0 - Complex.I * u₃ 2) := by
        simp [u₄, U, fourierThree, dotProduct, Fin.sum_univ_three]; ring
      rw [hu40, hu42, star_mul, star_mul, star_sub, star_add, star_mul, star_mul, star_inv₀,
        Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
      have hsub : Complex.normSq (u₃ 0) - Complex.normSq (u₃ 2) = a := hu₃_diff
      have hnorm_diff : (u₃ 0 * (starRingEnd ℂ) (u₃ 0) - u₃ 2 * (starRingEnd ℂ) (u₃ 2)) =
          (a : ℂ) := by
        rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_sub, hsub]
      calc ((Real.sqrt 2 : ℂ)⁻¹ * (u₃ 0 + u₃ 2)) *
            (((starRingEnd ℂ) (u₃ 0) * -Complex.I -
              (starRingEnd ℂ) (u₃ 2) * -Complex.I) * (Real.sqrt 2 : ℂ)⁻¹) -
            ((Real.sqrt 2 : ℂ)⁻¹ * (Complex.I * u₃ 0 - Complex.I * u₃ 2)) *
              (((starRingEnd ℂ) (u₃ 0) + (starRingEnd ℂ) (u₃ 2)) * (Real.sqrt 2 : ℂ)⁻¹)
          = ((Real.sqrt 2 : ℂ) ^ 2)⁻¹ * (-Complex.I *
              (u₃ 0 * (starRingEnd ℂ) (u₃ 0) - u₃ 2 * (starRingEnd ℂ) (u₃ 2))) * 2 := by ring
        _ = (2 : ℂ)⁻¹ * (-Complex.I * (a : ℂ)) * 2 := by rw [hs2, hnorm_diff]
        _ = -Complex.I * (a : ℂ) := by ring
    rw [hcalc]
    exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr ha_pos.ne')
  let M : Matrix (Fin 3) (Fin 3) ℂ := B₄ᴴ
  have hM_symm : Mᵀ = M := by
    ext i j
    simp only [M, Matrix.transpose_apply, conjTranspose_apply]
    congr 1
    simpa [Matrix.transpose_apply] using (congrFun (congrFun hB₄_symm i) j).symm
  have hM_eq_star : M = B₄.map star := by
    ext i j
    simp only [M, conjTranspose_apply, Matrix.map_apply]
    congr 1
    simpa [Matrix.transpose_apply] using congrFun (congrFun hB₄_symm i) j
  let R : Matrix (Fin 3) (Fin 3) ℂ := skewVec u₄ * M
  have hR_tr : R.trace = 0 := by
    have htr_neg : R.trace = -R.trace := by
      calc R.trace = (Rᵀ).trace := (Matrix.trace_transpose R).symm
        _ = (Mᵀ * (skewVec u₄)ᵀ).trace := by dsimp only [R]; rw [Matrix.transpose_mul]
        _ = (M * (-skewVec u₄)).trace := by rw [hM_symm, skewVec_transpose]
        _ = -(M * skewVec u₄).trace := by rw [Matrix.mul_neg, Matrix.trace_neg]
        _ = -R.trace := by rw [Matrix.trace_mul_comm]
    have h2 : (2 : ℂ) * R.trace = 0 := by
      have := eq_neg_iff_add_eq_zero.mp htr_neg; ring_nf at this ⊢; exact this
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  let S : Matrix (Fin 3) (Fin 3) ℂ := R + Rᵀ
  have hS_symm : Sᵀ = S := by
    dsimp only [S]; rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  have hS_tr : S.trace = 0 := by
    dsimp only [S]; rw [Matrix.trace_add, Matrix.trace_transpose, hR_tr, add_zero]
  let Q₁ : Matrix (Fin 3) (Fin 3) ℝ := S.map Complex.re
  let Q₂ : Matrix (Fin 3) (Fin 3) ℝ := S.map Complex.im
  have hQ₁_symm : Q₁ᵀ = Q₁ := by
    ext i j; simpa [Q₁] using congrArg Complex.re (congrFun (congrFun hS_symm i) j)
  have hQ₂_symm : Q₂ᵀ = Q₂ := by
    ext i j; simpa [Q₂] using congrArg Complex.im (congrFun (congrFun hS_symm i) j)
  have hQ₁_tr : Q₁.trace = 0 := by
    have htr : Q₁.trace = S.trace.re := by
      simp only [Q₁, Matrix.trace, Matrix.diag_apply, Matrix.map_apply, Complex.re_sum]
    rw [htr, hS_tr, Complex.zero_re]
  have hQ₂_tr : Q₂.trace = 0 := by
    have htr : Q₂.trace = S.trace.im := by
      simp only [Q₂, Matrix.trace, Matrix.diag_apply, Matrix.map_apply, Complex.im_sum]
    rw [htr, hS_tr, Complex.zero_im]
  obtain ⟨y, hy_norm, hy_Q₁, hy_Q₂⟩ :=
    exists_unit_common_zero_of_isSymm_trace_zero Q₁ Q₂ hQ₁_symm hQ₂_symm hQ₁_tr hQ₂_tr
  let yC : Fin 3 → ℂ := Complex.ofReal ∘ y
  have hyS : yC ⬝ᵥ (S *ᵥ yC) = 0 := by
    have hre : (yC ⬝ᵥ (S *ᵥ yC)).re = y ⬝ᵥ (Q₁ *ᵥ y) := by
      simp [yC, Q₁, dotProduct, mulVec, Complex.re_sum]
    have him : (yC ⬝ᵥ (S *ᵥ yC)).im = y ⬝ᵥ (Q₂ *ᵥ y) := by
      simp [yC, Q₂, dotProduct, mulVec, Complex.im_sum]
    exact Complex.ext (hre.trans hy_Q₁) (him.trans hy_Q₂)
  have hdet : Matrix.det (Matrix.of ![u₄, yC, M *ᵥ yC]) = 0 := by
    have hS_val : yC ⬝ᵥ (S *ᵥ yC) = 2 * (yC ⬝ᵥ (R *ᵥ yC)) := by
      have hRT : yC ⬝ᵥ (Rᵀ *ᵥ yC) = yC ⬝ᵥ (R *ᵥ yC) := by
        calc yC ⬝ᵥ (Rᵀ *ᵥ yC) = (yC ᵥ* Rᵀ) ⬝ᵥ yC := dotProduct_mulVec _ _ _
          _ = (R *ᵥ yC) ⬝ᵥ yC := by
            rw [show yC ᵥ* Rᵀ = R *ᵥ yC by rw [← Matrix.vecMul_transpose]]
          _ = yC ⬝ᵥ (R *ᵥ yC) := dotProduct_comm _ _
      dsimp only [S]
      rw [Matrix.add_mulVec, dotProduct_add, hRT]; ring
    have hR_val : yC ⬝ᵥ (R *ᵥ yC) = Matrix.det (Matrix.of ![u₄, yC, M *ᵥ yC]) := by
      dsimp only [R]; rw [← mulVec_mulVec, det_finThree_eq_dot_skew_mulVec]
    rw [hS_val, hR_val, mul_eq_zero] at hyS
    exact hyS.resolve_left (by norm_num)
  obtain ⟨lam, c, hy_M⟩ := linear_comb_of_det_zero_of_skew_star hindep hy_norm M hdet
  have hu₄_ne : u₄ ≠ 0 := fun h0 ↦ hindep (by simp [h0])
  have hv₄_ne : v₄ ≠ 0 := fun h0 ↦ hu₄_ne (by simpa [hv₄_star] using congrArg star h0)
  have hmem₁ : prodVec ![1, lam] yC ∈ LinearMap.range W₄.mulVecLin :=
    prodVec_mem_range_of_block00_one hW₄_ppt.posSemidef.isHermitian h00₄ hu₄_ne hCu₄ hy_M
  have hy_B₄ : B₄ *ᵥ yC = star lam • yC - star c • v₄ := by
    have hst := congrArg star hy_M
    have hL : star (M *ᵥ yC) = B₄ *ᵥ yC := by
      ext i
      simp only [hM_eq_star, Pi.star_apply, mulVec, dotProduct, Matrix.map_apply, star_sum,
        star_mul', yC, Function.comp_apply, Complex.star_def, Complex.conj_ofReal,
        Complex.conj_conj]
    have hR : star (lam • yC - c • u₄) = star lam • yC - star c • v₄ := by
      ext i
      simp only [Pi.star_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, star_sub, star_mul,
        hv₄_star, yC, Function.comp_apply, Complex.star_def, Complex.conj_ofReal]
      ring
    exact hL.symm.trans (hst.trans hR)
  have hmem₂ :
      prodVec (star ![1, lam]) yC ∈ LinearMap.range (partialTransposeLeft W₄).mulVecLin := by
    rw [show star ![1, lam] = ![1, star lam] by ext i; fin_cases i <;> simp]
    exact prodVec_mem_range_partialTransposeLeft_of_block00_one
      hW₄_ppt.posSemidef.isHermitian h00₄ hv₄_ne hCv₄ hy_B₄
  have hprod_ne : prodVec ![1, lam] yC ≠ 0 := fun h0 ↦ by
    rcases (prodVec_eq_zero_iff ![1, lam] yC).mp h0 with hx0 | hy0
    · exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun hx0 0)
    · have hy_z : y = 0 := funext fun i ↦ Complex.ofReal_eq_zero.mp (congrFun hy0 i)
      rw [hy_z, dotProduct_zero] at hy_norm; exact one_ne_zero hy_norm.symm
  have hrk_all : pptRankSum W₄ = pptRankSum W₁ :=
    hrk₄.trans (hrk₃.trans hrk₂)
  have hW₄_sep : W₄.IsSeparableMatrix :=
    isSeparableMatrix_of_ppt_sub_prodVec hW₄_ppt ![1, lam] yC hprod_ne hmem₁ hmem₂
      fun W' hW' hlt ↦ hih₁ W' hW' (hrk_all ▸ hlt)
  exact hsep₂.mp (hsep₃.mp (hsep₄.mp hW₄_sep))

/-- Every PPT matrix `W` on `Fin 2 × Fin 3` with `W.rank = 4` and
`W.partialTransposeLeft.rank = 4` is separable, assuming separability of all PPT matrices on
`Fin 2 × Fin 3` of strictly smaller `pptRankSum`. -/
theorem isSeparableMatrix_of_isPPT_finTwo_finThree_rank_four_four
    (W : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ) (hW : IsPPT W)
    (hrank : W.rank = 4) (hrank_pt : (partialTransposeLeft W).rank = 4)
    (ih : ∀ W' : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ,
      IsPPT W' → pptRankSum W' < pptRankSum W → W'.IsSeparableMatrix) :
    W.IsSeparableMatrix := by
  by_cases hker0 : ∃ y : Fin 3 → ℂ, y ≠ 0 ∧ W *ᵥ prodVec (Pi.single 0 1) y = 0
  · obtain ⟨y, hy, hWy⟩ := hker0
    exact isSeparableMatrix_of_prodVec_mem_ker_two isSeparableMatrix_of_isPPT_finTwo_finTwo
      hW (fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h 0)) hy hWy
  push Not at hker0
  obtain ⟨W₁, hW₁, hsep₁, hrk₁, hrkPT₁, h00₁⟩ :=
    exists_schur_normalized_of_block00_posDef hW
      (block00_posDef_of_no_prodVec_ker hW.posSemidef hker0)
  have hsum₁ : pptRankSum W₁ = pptRankSum W := by simp [pptRankSum_def, hrk₁, hrkPT₁]
  exact hsep₁.mp (isSeparableMatrix_of_block00_one_rank_four_four hW₁ h00₁ (hrk₁.trans hrank)
    (hrkPT₁.trans hrank_pt) fun W' hW' hlt ↦ ih W' hW' (hsum₁ ▸ hlt))

end Matrix

end

end
