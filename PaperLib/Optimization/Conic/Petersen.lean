module

public import PaperLib.Optimization.Conic.YakubovichSLemma

import TauCeti.Analysis.Matrix.PosDef

/-!
# Petersen's Matrix Elimination Lemma

For finite-dimensional real matrices, this module develops the Petersen uncertainty ball
`Matrix.petersenBall Dbar = {D | Dᵀ * D ≤ Dbar}` and establishes both the strict and non-strict
versions of Petersen's matrix elimination lemma together with transpose-ball formulations and
concrete `Fin 2` active and sharpness witnesses:

1. **Petersen uncertainty ball**: `Matrix.petersenBall`, `Matrix.petersenBall_def`,
   `Matrix.mem_petersenBall_iff`, `Matrix.zero_mem_petersenBall`,
   `Matrix.transpose_mem_petersenBall_iff`, and `Matrix.convex_petersenBall`.
2. **Sufficiency for strict and non-strict Petersen LMIs**:
   `Matrix.add_mul_le_zero_of_petersenBall` and `Matrix.neg_add_mul_posDef_of_petersenBall`,
   together with transpose-ball versions (`D * Dᵀ ≤ Dbar`, `Dᵀ ∈ petersenBall Dbar`, and
   `D * Dᵀ ≤ Δ * Δᵀ`).
3. **Strict Petersen's Lemma**:
   `Matrix.neg_add_mul_posDef_forall_petersenBall_iff` (and transpose-ball form
   `Matrix.neg_add_mul_posDef_forall_mul_transpose_le_iff`), proved via Cholesky factorization
   of `Dbar`, rank-one test matrices in `petersenBall Dbar`, unit-sphere compactness, and the
   homogeneous Yakubovich $\mathcal{S}$-lemma (`Matrix.sLemma_homog_iff`) with block Schur
   complements (`Matrix.fromBlocks_le_zero_iff_of_posDef₂₂`).
4. **Non-strict Petersen's Lemma**:
   `Matrix.add_mul_le_zero_forall_petersenBall_iff` (and transpose-ball form
   `Matrix.add_mul_le_zero_forall_mul_transpose_le_iff`) under `M ≠ 0`, `Dbar.PosDef`, and `N ≠ 0`.
5. **Non-vacuity and sharpness witnesses on `Fin 2`**:
   `Matrix.exists_petersen_strict_witness_fin_two`,
   `Matrix.exists_petersen_nonstrict_witness_fin_two`,
   `Matrix.exists_petersen_nonstrict_sharpness_M_zero_fin_two`,
   `Matrix.exists_petersen_nonstrict_sharpness_Dbar_singular_fin_two`, and
   `Matrix.exists_petersen_nonstrict_sharpness_N_zero_fin_two`.

## Main declarations

- `Matrix.petersenBall`, `Matrix.petersenBall_def`, `Matrix.mem_petersenBall_iff`,
  `Matrix.zero_mem_petersenBall`, `Matrix.transpose_mem_petersenBall_iff`,
  `Matrix.convex_petersenBall`: Petersen matrix ball and its membership and convexity API.
- `Matrix.add_mul_le_zero_of_petersenBall`, `Matrix.neg_add_mul_posDef_of_petersenBall`,
  `Matrix.add_mul_le_zero_of_transpose_mem_petersenBall`,
  `Matrix.neg_add_mul_posDef_of_transpose_mem_petersenBall`,
  `Matrix.add_mul_le_zero_of_mul_transpose_le`,
  `Matrix.neg_add_mul_posDef_of_mul_transpose_le`: sufficiency of scaled Petersen LMIs on
  standard and transpose uncertainty balls.
- `Matrix.neg_add_mul_posDef_forall_petersenBall_iff`,
  `Matrix.neg_add_mul_posDef_forall_mul_transpose_le_iff`: strict Petersen's lemma.
- `Matrix.add_mul_le_zero_forall_petersenBall_iff`,
  `Matrix.add_mul_le_zero_forall_mul_transpose_le_iff`: non-strict Petersen's lemma.
- `Matrix.exists_petersen_strict_witness_fin_two`,
  `Matrix.exists_petersen_nonstrict_witness_fin_two`,
  `Matrix.exists_petersen_nonstrict_sharpness_M_zero_fin_two`,
  `Matrix.exists_petersen_nonstrict_sharpness_Dbar_singular_fin_two`,
  `Matrix.exists_petersen_nonstrict_sharpness_N_zero_fin_two`: nontrivial `Fin 2` witnesses and
  sharpness counterexamples.
-/

public section

open Set
open scoped Matrix MatrixOrder

namespace Matrix

/-! ### Petersen Uncertainty Ball -/

section PetersenBall

variable {p q : Type*} [Fintype p]

/-- The Petersen uncertainty ball `{D : Matrix p q ℝ | Dᵀ * D ≤ Dbar}` of real `p × q` matrices
bounded in Gram Loewner order by `Dbar : Matrix q q ℝ`. -/
def petersenBall (Dbar : Matrix q q ℝ) : Set (Matrix p q ℝ) :=
  {D | Dᵀ * D ≤ Dbar}

/-- Definitional expansion of `Matrix.petersenBall`. -/
lemma petersenBall_def (Dbar : Matrix q q ℝ) :
    (petersenBall Dbar : Set (Matrix p q ℝ)) = {D | Dᵀ * D ≤ Dbar} := by
  rfl

/-- Membership characterization for `Matrix.petersenBall`. -/
@[simp, grind =]
lemma mem_petersenBall_iff {Dbar : Matrix q q ℝ} {D : Matrix p q ℝ} :
    D ∈ petersenBall Dbar ↔ Dᵀ * D ≤ Dbar := by
  rfl

/-- The zero matrix belongs to `Matrix.petersenBall Dbar` whenever `0 ≤ Dbar`. -/
theorem zero_mem_petersenBall {Dbar : Matrix q q ℝ} (hD : 0 ≤ Dbar) :
    (0 : Matrix p q ℝ) ∈ petersenBall Dbar := by
  rw [mem_petersenBall_iff, transpose_zero, Matrix.zero_mul]
  exact hD

omit [Fintype p] in
/-- Transpose membership characterization for `Matrix.petersenBall`: `Dᵀ ∈ petersenBall Dbar` if
and only if `D * Dᵀ ≤ Dbar`. -/
theorem transpose_mem_petersenBall_iff [Fintype q] {Dbar : Matrix p p ℝ} {D : Matrix p q ℝ} :
    Dᵀ ∈ petersenBall Dbar ↔ D * Dᵀ ≤ Dbar := by
  rw [mem_petersenBall_iff, transpose_transpose]

omit [Fintype p] in
private lemma convex_combo_transpose_mul_self_le {p q : Type*} [Fintype p] [Finite q]
    (D₁ D₂ : Matrix p q ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a • D₁ + b • D₂)ᵀ * (a • D₁ + b • D₂) ≤ a • (D₁ᵀ * D₁) + b • (D₂ᵀ * D₂) := by
  cases nonempty_fintype q
  rw [Matrix.le_iff]
  have hgram : ((D₁ - D₂)ᵀ * (D₁ - D₂)).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self (D₁ - D₂)
  have hid :
      a • (D₁ᵀ * D₁) + b • (D₂ᵀ * D₂) - (a • D₁ + b • D₂)ᵀ * (a • D₁ + b • D₂) =
        (a * b) • ((D₁ - D₂)ᵀ * (D₁ - D₂)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, smul_eq_mul]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc
      a * (D₁ k i * D₁ k j) + b * (D₂ k i * D₂ k j) -
          (a * D₁ k i + b * D₂ k i) * (a * D₁ k j + b * D₂ k j)
          = a * (1 - a) * (D₁ k i * D₁ k j) + b * (1 - b) * (D₂ k i * D₂ k j) -
              a * b * (D₁ k i * D₂ k j + D₂ k i * D₁ k j) := by ring
      _ = a * b * (D₁ k i * D₁ k j) + b * a * (D₂ k i * D₂ k j) -
            a * b * (D₁ k i * D₂ k j + D₂ k i * D₁ k j) := by
            rw [show (1 : ℝ) - a = b by linarith, show (1 : ℝ) - b = a by linarith]
      _ = a * b * ((D₁ k i - D₂ k i) * (D₁ k j - D₂ k j)) := by ring
  rw [hid]
  exact hgram.smul (mul_nonneg ha hb)

/-- Every Petersen uncertainty ball `Matrix.petersenBall Dbar` is convex over `ℝ`. -/
theorem convex_petersenBall [Finite q] (Dbar : Matrix q q ℝ) :
    Convex ℝ (petersenBall (p := p) Dbar) := by
  intro D₁ hD₁ D₂ hD₂ a b ha hb hab
  rw [mem_petersenBall_iff] at hD₁ hD₂ ⊢
  have h1 := convex_combo_transpose_mul_self_le D₁ D₂ ha hb hab
  rw [Matrix.le_iff] at hD₁ hD₂ ⊢
  have h2 : (a • Dbar + b • Dbar - (a • (D₁ᵀ * D₁) + b • (D₂ᵀ * D₂))).PosSemidef := by
    have heq : a • Dbar + b • Dbar - (a • (D₁ᵀ * D₁) + b • (D₂ᵀ * D₂)) =
        a • (Dbar - D₁ᵀ * D₁) + b • (Dbar - D₂ᵀ * D₂) := by
      simp only [smul_sub]
      abel
    rw [heq]
    exact (hD₁.smul ha).add (hD₂.smul hb)
  have h3 : a • Dbar + b • Dbar = Dbar := by rw [← add_smul, hab, one_smul]
  rw [h3] at h2
  exact h1.trans (Matrix.le_iff.mpr h2)

end PetersenBall

/-! ### Sufficiency of Scaled Petersen LMIs -/

section Sufficiency

private lemma posSemidef_self_mul_transpose {m k : Type*} [Finite m] [Fintype k]
    (X : Matrix m k ℝ) : (X * Xᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
    posSemidef_conjTranspose_mul_self Xᵀ

private lemma posSemidef_mul_mul_transpose {m k : Type*} [Finite m] [Fintype k]
    {P : Matrix k k ℝ} (hP : P.PosSemidef) (B : Matrix m k ℝ) : (B * P * Bᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hP.mul_mul_conjTranspose_same B

private lemma mul_add_transpose_mul_le {n p q : Type*} [Finite n] [Fintype p] [Fintype q]
    (M : Matrix n p ℝ) {Dbar : Matrix q q ℝ} (N : Matrix n q ℝ) {D : Matrix p q ℝ}
    {μ : ℝ} (hμ : 0 < μ) (hmem : D ∈ petersenBall Dbar) :
    M * D * Nᵀ + N * Dᵀ * Mᵀ ≤ μ • (M * Mᵀ) + μ⁻¹ • (N * Dbar * Nᵀ) := by
  rw [mem_petersenBall_iff, Matrix.le_iff] at hmem
  rw [Matrix.le_iff]
  let X : Matrix n p ℝ := μ • M - N * Dᵀ
  have hident :
      (μ • (M * Mᵀ) + μ⁻¹ • (N * Dbar * Nᵀ)) - (M * D * Nᵀ + N * Dᵀ * Mᵀ) =
        μ⁻¹ • (X * Xᵀ) + μ⁻¹ • (N * (Dbar - Dᵀ * D) * Nᵀ) := by
    have hXT : Xᵀ = μ • Mᵀ - D * Nᵀ := by
      simp only [X, transpose_sub, transpose_smul, transpose_mul, transpose_transpose]
    have hXX : μ⁻¹ • (X * Xᵀ) =
        μ • (M * Mᵀ) - M * D * Nᵀ - N * Dᵀ * Mᵀ + μ⁻¹ • (N * (Dᵀ * D) * Nᵀ) := by
      rw [hXT]
      simp only [X, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        smul_sub, smul_smul, Matrix.mul_assoc]
      have hμ2 : μ⁻¹ * (μ * μ) = μ := by field_simp [hμ.ne']
      have hμ1 : μ⁻¹ * μ = 1 := inv_mul_cancel₀ hμ.ne'
      rw [hμ2, hμ1]
      simp only [one_smul]
      abel
    have hND : μ⁻¹ • (N * (Dbar - Dᵀ * D) * Nᵀ) =
        μ⁻¹ • (N * Dbar * Nᵀ) - μ⁻¹ • (N * (Dᵀ * D) * Nᵀ) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, smul_sub]
    rw [hXX, hND]
    abel
  rw [hident]
  have hinv : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ.le
  exact ((posSemidef_self_mul_transpose X).smul hinv).add
    ((posSemidef_mul_mul_transpose hmem N).smul hinv)

/-- **Sufficiency of Petersen's LMI (non-strict)**: if `μ > 0` satisfies
`C + μ • (M * Mᵀ) + μ⁻¹ • (N * Dbar * Nᵀ) ≤ 0`, then `C + M * D * Nᵀ + N * Dᵀ * Mᵀ ≤ 0` for
every `D ∈ petersenBall Dbar`. -/
theorem add_mul_le_zero_of_petersenBall {n p q : Type*} [Finite n] [Fintype p] [Fintype q]
    {C : Matrix n n ℝ} {M : Matrix n p ℝ} {Dbar : Matrix q q ℝ} {N : Matrix n q ℝ}
    {D : Matrix p q ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hLMI : C + μ • (M * Mᵀ) + μ⁻¹ • (N * Dbar * Nᵀ) ≤ 0)
    (hmem : D ∈ petersenBall Dbar) :
    C + M * D * Nᵀ + N * Dᵀ * Mᵀ ≤ 0 := by
  have hbound := mul_add_transpose_mul_le M N hμ hmem
  have hadd : C + (M * D * Nᵀ + N * Dᵀ * Mᵀ) ≤ C + (μ • (M * Mᵀ) + μ⁻¹ • (N * Dbar * Nᵀ)) :=
    add_le_add_right hbound C
  rw [← add_assoc, ← add_assoc] at hadd
  exact hadd.trans hLMI

/-- **Sufficiency of Petersen's LMI (strict)**: if `μ > 0` satisfies
`(-(C + μ • (M * Mᵀ) + μ⁻¹ • (N * Dbar * Nᵀ))).PosDef`, then
`(-(C + M * D * Nᵀ + N * Dᵀ * Mᵀ)).PosDef` for every `D ∈ petersenBall Dbar`. -/
theorem neg_add_mul_posDef_of_petersenBall {n p q : Type*} [Finite n] [Fintype p] [Fintype q]
    {C : Matrix n n ℝ} {M : Matrix n p ℝ} {Dbar : Matrix q q ℝ} {N : Matrix n q ℝ}
    {D : Matrix p q ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hLMI : (-(C + μ • (M * Mᵀ) + μ⁻¹ • (N * Dbar * Nᵀ))).PosDef)
    (hmem : D ∈ petersenBall Dbar) :
    (-(C + M * D * Nᵀ + N * Dᵀ * Mᵀ)).PosDef := by
  have hbound := mul_add_transpose_mul_le M N hμ hmem
  rw [Matrix.le_iff] at hbound
  have heq :
      -(C + M * D * Nᵀ + N * Dᵀ * Mᵀ) =
        -(C + μ • (M * Mᵀ) + μ⁻¹ • (N * Dbar * Nᵀ)) +
          ((μ • (M * Mᵀ) + μ⁻¹ • (N * Dbar * Nᵀ)) - (M * D * Nᵀ + N * Dᵀ * Mᵀ)) := by
    abel
  rw [heq]
  exact hLMI.add_posSemidef hbound

/-- **Transpose-ball sufficiency of Petersen's LMI (non-strict)**: if `μ > 0` satisfies
`C + μ • (M * Dbar * Mᵀ) + μ⁻¹ • (N * Nᵀ) ≤ 0`, then `C + M * D * Nᵀ + N * Dᵀ * Mᵀ ≤ 0` for
every `D` with `Dᵀ ∈ petersenBall Dbar`. -/
theorem add_mul_le_zero_of_transpose_mem_petersenBall {n p q : Type*} [Finite n] [Fintype p]
    [Fintype q] {C : Matrix n n ℝ} {M : Matrix n p ℝ} {Dbar : Matrix p p ℝ} {N : Matrix n q ℝ}
    {D : Matrix p q ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hLMI : C + μ • (M * Dbar * Mᵀ) + μ⁻¹ • (N * Nᵀ) ≤ 0)
    (hmem : Dᵀ ∈ petersenBall Dbar) :
    C + M * D * Nᵀ + N * Dᵀ * Mᵀ ≤ 0 := by
  have hμ' : 0 < μ⁻¹ := inv_pos.mpr hμ
  have hLMI' : C + μ⁻¹ • (N * Nᵀ) + (μ⁻¹)⁻¹ • (M * Dbar * Mᵀ) ≤ 0 := by
    rw [inv_inv]
    simpa only [add_assoc, add_comm (μ⁻¹ • (N * Nᵀ)) (μ • (M * Dbar * Mᵀ))] using hLMI
  have hres := add_mul_le_zero_of_petersenBall hμ' hLMI' hmem
  rw [transpose_transpose] at hres
  simpa only [add_assoc, add_comm (N * Dᵀ * Mᵀ) (M * D * Nᵀ)] using hres

/-- **Transpose-ball sufficiency of Petersen's LMI (strict)**: if `μ > 0` satisfies
`(-(C + μ • (M * Dbar * Mᵀ) + μ⁻¹ • (N * Nᵀ))).PosDef`, then
`(-(C + M * D * Nᵀ + N * Dᵀ * Mᵀ)).PosDef` for every `D` with `Dᵀ ∈ petersenBall Dbar`. -/
theorem neg_add_mul_posDef_of_transpose_mem_petersenBall {n p q : Type*} [Finite n] [Fintype p]
    [Fintype q] {C : Matrix n n ℝ} {M : Matrix n p ℝ} {Dbar : Matrix p p ℝ} {N : Matrix n q ℝ}
    {D : Matrix p q ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hLMI : (-(C + μ • (M * Dbar * Mᵀ) + μ⁻¹ • (N * Nᵀ))).PosDef)
    (hmem : Dᵀ ∈ petersenBall Dbar) :
    (-(C + M * D * Nᵀ + N * Dᵀ * Mᵀ)).PosDef := by
  have hμ' : 0 < μ⁻¹ := inv_pos.mpr hμ
  have hLMI' : (-(C + μ⁻¹ • (N * Nᵀ) + (μ⁻¹)⁻¹ • (M * Dbar * Mᵀ))).PosDef := by
    rw [inv_inv]
    simpa only [add_assoc, add_comm (μ⁻¹ • (N * Nᵀ)) (μ • (M * Dbar * Mᵀ))] using hLMI
  have hres := neg_add_mul_posDef_of_petersenBall hμ' hLMI' hmem
  rw [transpose_transpose] at hres
  simpa only [add_assoc, add_comm (N * Dᵀ * Mᵀ) (M * D * Nᵀ)] using hres

/-- **Factorized transpose-ball sufficiency of Petersen's LMI (non-strict)**: if `μ > 0` satisfies
`C + μ • (M * (Δ * Δᵀ) * Mᵀ) + μ⁻¹ • (N * Nᵀ) ≤ 0`, then `C + M * D * Nᵀ + N * Dᵀ * Mᵀ ≤ 0`
for every `D` satisfying `D * Dᵀ ≤ Δ * Δᵀ`. -/
theorem add_mul_le_zero_of_mul_transpose_le {n p q r : Type*} [Finite n] [Fintype p]
    [Fintype q] [Fintype r] {C : Matrix n n ℝ} {M : Matrix n p ℝ} {Δ : Matrix p r ℝ}
    {N : Matrix n q ℝ} {D : Matrix p q ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hLMI : C + μ • (M * (Δ * Δᵀ) * Mᵀ) + μ⁻¹ • (N * Nᵀ) ≤ 0)
    (hmem : D * Dᵀ ≤ Δ * Δᵀ) :
    C + M * D * Nᵀ + N * Dᵀ * Mᵀ ≤ 0 :=
  add_mul_le_zero_of_transpose_mem_petersenBall hμ hLMI (transpose_mem_petersenBall_iff.mpr hmem)

/-- **Factorized transpose-ball sufficiency of Petersen's LMI (strict)**: if `μ > 0` satisfies
`(-(C + μ • (M * (Δ * Δᵀ) * Mᵀ) + μ⁻¹ • (N * Nᵀ))).PosDef`, then
`(-(C + M * D * Nᵀ + N * Dᵀ * Mᵀ)).PosDef` for every `D` satisfying `D * Dᵀ ≤ Δ * Δᵀ`. -/
theorem neg_add_mul_posDef_of_mul_transpose_le {n p q r : Type*} [Finite n] [Fintype p]
    [Fintype q] [Fintype r] {C : Matrix n n ℝ} {M : Matrix n p ℝ} {Δ : Matrix p r ℝ}
    {N : Matrix n q ℝ} {D : Matrix p q ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hLMI : (-(C + μ • (M * (Δ * Δᵀ) * Mᵀ) + μ⁻¹ • (N * Nᵀ))).PosDef)
    (hmem : D * Dᵀ ≤ Δ * Δᵀ) :
    (-(C + M * D * Nᵀ + N * Dᵀ * Mᵀ)).PosDef :=
  neg_add_mul_posDef_of_transpose_mem_petersenBall hμ hLMI (transpose_mem_petersenBall_iff.mpr hmem)

end Sufficiency

/-! ### Necessity Helpers: Cholesky Factor, Rank-One Test, and $\mathcal{S}$-Lemma Reduction -/

section NecessityHelpers

private lemma dotProduct_self_nonneg {k : Type*} [Fintype k] (u : k → ℝ) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)

private lemma dotProduct_le_sqrt_mul_sqrt {k : Type*} [Fintype k] (u v : k → ℝ) :
    u ⬝ᵥ v ≤ Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v) := by
  have hsq : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
    simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq
    (Real.sqrt_mul (dotProduct_self_nonneg u) (v ⬝ᵥ v))

private lemma exists_transpose_mul_self_of_posSemidef {q : Type*} [Fintype q]
    {Dbar : Matrix q q ℝ} (hD : Dbar.PosSemidef) :
    ∃ E : Matrix q q ℝ, Dbar = Eᵀ * E := by
  let e : q ≃ Fin (Fintype.card q) := Fintype.equivFin q
  have hDf : (Dbar.submatrix e.symm e.symm).PosSemidef := hD.submatrix e.symm
  obtain ⟨L, -, -, hL⟩ := hDf.exists_isLowerTriangular_transpose_mul_self
  refine ⟨L.submatrix e e, ?_⟩
  have hmul : (L.submatrix e e)ᵀ * L.submatrix e e = (Lᵀ * L).submatrix e e := by
    rw [transpose_submatrix, ← submatrix_mul_equiv Lᵀ L e e e]
  rw [hmul, ← hL]
  ext i j
  simp

private lemma isSymm_transpose_mul_self_rect {m k : Type*} [Fintype m] (A : Matrix m k ℝ) :
    (Aᵀ * A).IsSymm := by
  ext i j
  simp [Matrix.mul_apply, mul_comm]

private lemma rankOne_mem_petersenBall {p q : Type*} [Fintype p] [Fintype q]
    {Dbar E : Matrix q q ℝ} (hE : Dbar = Eᵀ * E) {uhat : p → ℝ} {what : q → ℝ}
    (huhat : uhat ⬝ᵥ uhat = 1) (hwhat : what ⬝ᵥ what = 1) :
    (Matrix.of fun i j ↦ uhat i * (Eᵀ *ᵥ what) j) ∈ petersenBall Dbar := by
  let v : q → ℝ := Eᵀ *ᵥ what
  let D : Matrix p q ℝ := Matrix.of fun i j ↦ uhat i * v j
  change D ∈ petersenBall Dbar
  rw [mem_petersenBall_iff, hE, ← sub_nonpos, le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
  refine ⟨(isSymm_transpose_mul_self_rect D).sub (isSymm_transpose_mul_self_rect E), fun z ↦ ?_⟩
  have hz1 : z ⬝ᵥ (Dᵀ * D) *ᵥ z = (v ⬝ᵥ z) ^ 2 := by
    have hDz : D *ᵥ z = (v ⬝ᵥ z) • uhat := by
      ext i
      simp only [D, mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hDz, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, huhat, mul_one, sq]
  have hz2 : z ⬝ᵥ (Eᵀ * E) *ᵥ z = (E *ᵥ z) ⬝ᵥ (E *ᵥ z) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hcs : (v ⬝ᵥ z) ^ 2 ≤ (what ⬝ᵥ what) * ((E *ᵥ z) ⬝ᵥ (E *ᵥ z)) := by
    have hvz : v ⬝ᵥ z = what ⬝ᵥ (E *ᵥ z) := by
      rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    rw [hvz]
    simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ what (E *ᵥ z)
  rw [hwhat, one_mul] at hcs
  simp only [sub_mulVec, dotProduct_sub, hz1, hz2, sub_nonpos]
  exact hcs

private lemma exists_mem_petersenBall_quad_eq {n p q : Type*} [Fintype n] [Fintype p] [Fintype q]
    (M : Matrix n p ℝ) {Dbar E : Matrix q q ℝ} (hE : Dbar = Eᵀ * E) (N : Matrix n q ℝ)
    (x : n → ℝ) (hu : (Mᵀ *ᵥ x) ⬝ᵥ (Mᵀ *ᵥ x) ≠ 0)
    (hw : (E *ᵥ (Nᵀ *ᵥ x)) ⬝ᵥ (E *ᵥ (Nᵀ *ᵥ x)) ≠ 0) :
    ∃ D ∈ petersenBall Dbar,
      x ⬝ᵥ (M * D * Nᵀ + N * Dᵀ * Mᵀ) *ᵥ x =
        2 * Real.sqrt ((Mᵀ *ᵥ x) ⬝ᵥ (Mᵀ *ᵥ x)) *
          Real.sqrt ((E *ᵥ (Nᵀ *ᵥ x)) ⬝ᵥ (E *ᵥ (Nᵀ *ᵥ x))) := by
  let u : p → ℝ := Mᵀ *ᵥ x
  let w : q → ℝ := E *ᵥ (Nᵀ *ᵥ x)
  have hu_pos : 0 < u ⬝ᵥ u := lt_of_le_of_ne (dotProduct_self_nonneg u) (Ne.symm hu)
  have hw_pos : 0 < w ⬝ᵥ w := lt_of_le_of_ne (dotProduct_self_nonneg w) (Ne.symm hw)
  let nu : ℝ := Real.sqrt (u ⬝ᵥ u)
  let nw : ℝ := Real.sqrt (w ⬝ᵥ w)
  have hnu_pos : 0 < nu := Real.sqrt_pos.mpr hu_pos
  have hnw_pos : 0 < nw := Real.sqrt_pos.mpr hw_pos
  have hnu_sq : nu ^ 2 = u ⬝ᵥ u := Real.sq_sqrt hu_pos.le
  have hnw_sq : nw ^ 2 = w ⬝ᵥ w := Real.sq_sqrt hw_pos.le
  let uhat : p → ℝ := nu⁻¹ • u
  let what : q → ℝ := nw⁻¹ • w
  have huhat_norm : uhat ⬝ᵥ uhat = 1 := by
    simp only [uhat, dotProduct_smul, smul_dotProduct, smul_eq_mul, ← hnu_sq]
    field_simp [hnu_pos.ne']
  have hwhat_norm : what ⬝ᵥ what = 1 := by
    simp only [what, dotProduct_smul, smul_dotProduct, smul_eq_mul, ← hnw_sq]
    field_simp [hnw_pos.ne']
  let v : q → ℝ := Eᵀ *ᵥ what
  let D : Matrix p q ℝ := Matrix.of fun i j ↦ uhat i * v j
  refine ⟨D, rankOne_mem_petersenBall hE huhat_norm hwhat_norm, ?_⟩
  have hMDN : x ⬝ᵥ (M * D * Nᵀ) *ᵥ x = nu * nw := by
    have hvN : v ⬝ᵥ (Nᵀ *ᵥ x) = nw := by
      dsimp only [v]
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose]
      change w ⬝ᵥ what = nw
      simp only [what, dotProduct_smul, smul_eq_mul]
      rw [← hnw_sq]
      field_simp [hnw_pos.ne']
    have hDN : D *ᵥ (Nᵀ *ᵥ x) = nw • uhat := by
      ext i
      simp only [D, mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
      change (∑ j : q, uhat i * v j * (Nᵀ *ᵥ x) j) = nw * uhat i
      have hpull : (∑ j : q, uhat i * v j * (Nᵀ *ᵥ x) j) =
          uhat i * ∑ j : q, v j * (Nᵀ *ᵥ x) j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hsum : (∑ j : q, v j * (Nᵀ *ᵥ x) j) = nw := hvN
      rw [hpull, hsum, mul_comm]
    have huu : u ⬝ᵥ uhat = nu := by
      simp only [uhat, dotProduct_smul, smul_eq_mul]
      rw [← hnu_sq]
      field_simp [hnu_pos.ne']
    calc
      x ⬝ᵥ (M * D * Nᵀ) *ᵥ x
          = x ⬝ᵥ M *ᵥ (D *ᵥ (Nᵀ *ᵥ x)) := by simp only [Matrix.mul_assoc, mulVec_mulVec]
      _ = u ⬝ᵥ (D *ᵥ (Nᵀ *ᵥ x)) := by rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = u ⬝ᵥ (nw • uhat) := by rw [hDN]
      _ = nw * (u ⬝ᵥ uhat) := by rw [dotProduct_smul, smul_eq_mul]
      _ = nu * nw := by rw [huu, mul_comm]
  have hNDM : x ⬝ᵥ (N * Dᵀ * Mᵀ) *ᵥ x = nu * nw := by
    have hsym : (M * D * Nᵀ)ᵀ = N * Dᵀ * Mᵀ := by
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [← hsym, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm,
      hMDN]
  rw [add_mulVec, dotProduct_add, hMDN, hNDM]
  change nu * nw + nu * nw = 2 * nu * nw
  ring

private lemma dotProduct_mulVec_add_two_norm_mul_nonpos {n p q : Type*} [Fintype n] [Fintype p]
    [Fintype q] {C₀ : Matrix n n ℝ} {M : Matrix n p ℝ} {Dbar E : Matrix q q ℝ}
    {N : Matrix n q ℝ} (hE : Dbar = Eᵀ * E)
    (hForall : ∀ D ∈ petersenBall Dbar, C₀ + M * D * Nᵀ + N * Dᵀ * Mᵀ ≤ 0)
    (x : n → ℝ) :
    x ⬝ᵥ C₀ *ᵥ x +
        2 * Real.sqrt ((Mᵀ *ᵥ x) ⬝ᵥ (Mᵀ *ᵥ x)) *
          Real.sqrt ((E *ᵥ (Nᵀ *ᵥ x)) ⬝ᵥ (E *ᵥ (Nᵀ *ᵥ x))) ≤ 0 := by
  have h0D : (0 : Matrix p q ℝ) ∈ petersenBall Dbar := by
    rw [mem_petersenBall_iff, transpose_zero, Matrix.zero_mul, Matrix.nonneg_iff_posSemidef, hE]
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self E
  have hC₀ : C₀ ≤ 0 := by
    have h := hForall 0 h0D
    simp only [Matrix.mul_zero, Matrix.zero_mul, transpose_zero, add_zero] at h
    exact h
  by_cases hu : (Mᵀ *ᵥ x) ⬝ᵥ (Mᵀ *ᵥ x) = 0
  · rw [hu, Real.sqrt_zero, mul_zero, zero_mul, add_zero]
    exact dotProduct_mulVec_nonpos_of_le_zero hC₀ x
  · by_cases hw : (E *ᵥ (Nᵀ *ᵥ x)) ⬝ᵥ (E *ᵥ (Nᵀ *ᵥ x)) = 0
    · rw [hw, Real.sqrt_zero, mul_zero, add_zero]
      exact dotProduct_mulVec_nonpos_of_le_zero hC₀ x
    · obtain ⟨D, hD_mem, hquad_eq⟩ := exists_mem_petersenBall_quad_eq M hE N x hu hw
      have hquad := dotProduct_mulVec_nonpos_of_le_zero (hForall D hD_mem) x
      rw [add_assoc, add_mulVec, dotProduct_add, hquad_eq] at hquad
      exact hquad

private lemma exists_pos_add_mul_le_zero_of_slater {n p q : Type*} [Fintype n] [Fintype p]
    [Fintype q] {C₀ : Matrix n n ℝ} {M : Matrix n p ℝ} {Dbar : Matrix q q ℝ} {N : Matrix n q ℝ}
    (hC₀ : C₀.IsSymm) (hD : Dbar.PosSemidef) (hM : M ≠ 0)
    (hSlater : ∃ x₀ : n → ℝ, 0 < x₀ ⬝ᵥ (N * Dbar * Nᵀ) *ᵥ x₀)
    (hForall : ∀ D ∈ petersenBall Dbar, C₀ + M * D * Nᵀ + N * Dᵀ * Mᵀ ≤ 0) :
    ∃ μ > (0 : ℝ), C₀ + μ • (M * Mᵀ) + μ⁻¹ • (N * Dbar * Nᵀ) ≤ 0 := by
  classical
  obtain ⟨E, hE⟩ := exists_transpose_mul_self_of_posSemidef hD
  have hpoint := dotProduct_mulVec_add_two_norm_mul_nonpos hE hForall
  let A : Matrix (n ⊕ p) (n ⊕ p) ℝ := fromBlocks C₀ M Mᵀ 0
  let B : Matrix (n ⊕ p) (n ⊕ p) ℝ := fromBlocks (-(N * Dbar * Nᵀ)) 0 0 1
  have hA_symm : A.IsSymm := by
    ext (i | i) (j | j)
    · exact hC₀.apply i j
    · rfl
    · rfl
    · rfl
  have hB_symm : B.IsSymm := by
    have hNDN : (N * Dbar * Nᵀ).IsSymm :=
      (posSemidef_mul_mul_transpose hD N).isHermitian.isSymm
    ext (i | i) (j | j)
    · exact congrArg Neg.neg (hNDN.apply i j)
    · rfl
    · rfl
    · exact isSymm_one.apply i j
  have hA_eval : ∀ (x : n → ℝ) (y : p → ℝ),
      (x ⊕ᵥ y) ⬝ᵥ A *ᵥ (x ⊕ᵥ y) = x ⬝ᵥ C₀ *ᵥ x + 2 * (x ⬝ᵥ M *ᵥ y) := by
    intro x y
    rw [fromBlocks_mulVec, sumElim_dotProduct_sumElim, Sum.elim_comp_inl, Sum.elim_comp_inr,
      zero_mulVec, add_zero]
    have hxy : y ⬝ᵥ Mᵀ *ᵥ x = x ⬝ᵥ M *ᵥ y := by
      rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
    rw [dotProduct_add, hxy]
    ring
  have hB_eval : ∀ (x : n → ℝ) (y : p → ℝ),
      (x ⊕ᵥ y) ⬝ᵥ B *ᵥ (x ⊕ᵥ y) = y ⬝ᵥ y - x ⬝ᵥ (N * Dbar * Nᵀ) *ᵥ x := by
    intro x y
    rw [fromBlocks_mulVec, sumElim_dotProduct_sumElim, Sum.elim_comp_inl, Sum.elim_comp_inr,
      zero_mulVec, add_zero, zero_mulVec, zero_add, neg_mulVec, dotProduct_neg, one_mulVec]
    ring
  have hSlaterB : ∃ z₀ : n ⊕ p → ℝ, z₀ ⬝ᵥ B *ᵥ z₀ < 0 := by
    obtain ⟨x₀, hx₀⟩ := hSlater
    refine ⟨x₀ ⊕ᵥ 0, ?_⟩
    rw [hB_eval, dotProduct_zero, zero_sub]
    exact neg_lt_zero.mpr hx₀
  have himp : ∀ z : n ⊕ p → ℝ, z ⬝ᵥ B *ᵥ z ≤ 0 → z ⬝ᵥ A *ᵥ z ≤ 0 := by
    intro z hz
    let x : n → ℝ := z ∘ Sum.inl
    let y : p → ℝ := z ∘ Sum.inr
    have hz_eq : z = x ⊕ᵥ y := by ext (i | j) <;> rfl
    rw [hz_eq, hB_eval] at hz
    rw [hz_eq, hA_eval]
    have hy_le : y ⬝ᵥ y ≤ (E *ᵥ (Nᵀ *ᵥ x)) ⬝ᵥ (E *ᵥ (Nᵀ *ᵥ x)) := by
      have hNDN_eq : x ⬝ᵥ (N * Dbar * Nᵀ) *ᵥ x = (E *ᵥ (Nᵀ *ᵥ x)) ⬝ᵥ (E *ᵥ (Nᵀ *ᵥ x)) := by
        rw [hE]
        simp only [Matrix.mul_assoc, ← mulVec_mulVec]
        rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_mulVec, ← mulVec_transpose,
          transpose_transpose]
      linarith
    have hsqrt_y : Real.sqrt (y ⬝ᵥ y) ≤ Real.sqrt ((E *ᵥ (Nᵀ *ᵥ x)) ⬝ᵥ (E *ᵥ (Nᵀ *ᵥ x))) :=
      Real.sqrt_le_sqrt hy_le
    have hcs : x ⬝ᵥ M *ᵥ y ≤
        Real.sqrt ((Mᵀ *ᵥ x) ⬝ᵥ (Mᵀ *ᵥ x)) *
          Real.sqrt ((E *ᵥ (Nᵀ *ᵥ x)) ⬝ᵥ (E *ᵥ (Nᵀ *ᵥ x))) := by
      have h1 : x ⬝ᵥ M *ᵥ y = (Mᵀ *ᵥ x) ⬝ᵥ y := by
        rw [dotProduct_mulVec, ← mulVec_transpose]
      have h2 := dotProduct_le_sqrt_mul_sqrt (Mᵀ *ᵥ x) y
      have h3 := mul_le_mul_of_nonneg_left hsqrt_y
        (Real.sqrt_nonneg ((Mᵀ *ᵥ x) ⬝ᵥ (Mᵀ *ᵥ x)))
      exact h1 ▸ h2.trans h3
    linarith [hpoint x]
  obtain ⟨lam, hlam_nonneg, hLMI_block⟩ :=
    (sLemma_homog_iff hA_symm hB_symm hSlaterB).mp himp
  have hlam_ne : lam ≠ 0 := by
    intro hlam0
    rw [hlam0, zero_smul, sub_zero] at hLMI_block
    have hM_entry : ∃ (i : n) (j : p), M i j ≠ 0 := by
      by_contra! hzero
      apply hM
      ext i j
      exact hzero i j
    obtain ⟨i, j, hij⟩ := hM_entry
    let x : n → ℝ := Pi.single i 1
    let c : ℝ := (|x ⬝ᵥ C₀ *ᵥ x| + 1) / (2 * M i j)
    let y : p → ℝ := Pi.single j c
    have htest := dotProduct_mulVec_nonpos_of_le_zero hLMI_block (x ⊕ᵥ y)
    rw [hA_eval] at htest
    have hxy_val : 2 * (x ⬝ᵥ M *ᵥ y) = |x ⬝ᵥ C₀ *ᵥ x| + 1 := by
      have hMy : x ⬝ᵥ M *ᵥ y = M i j * c := by
        simp only [x, y, dotProduct, mulVec, Pi.single_apply, ite_mul, one_mul, zero_mul,
          Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq']
      rw [hMy]
      dsimp [c]
      field_simp [hij]
    linarith [neg_abs_le (x ⬝ᵥ C₀ *ᵥ x)]
  have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_nonneg (Ne.symm hlam_ne)
  have hblock_eq :
      A - lam • B =
        fromBlocks (C₀ + lam • (N * Dbar * Nᵀ)) M Mᵀ (-(lam • (1 : Matrix p p ℝ))) := by
    ext (i | i) (j | j) <;> simp [A, B, sub_eq_add_neg]
  rw [hblock_eq, fromBlocks_le_zero_iff_of_posDef₂₂ _ _ (PosDef.one.smul hlam_pos)] at hLMI_block
  have hinv_eq : (lam • (1 : Matrix p p ℝ))⁻¹ = lam⁻¹ • (1 : Matrix p p ℝ) := by
    let _ : Invertible lam := invertibleOfNonzero hlam_pos.ne'
    let _ : Invertible (1 : Matrix p p ℝ) := invertibleOne
    have hunit1 : IsUnit (1 : Matrix p p ℝ).det := by
      rw [Matrix.det_one]
      exact isUnit_one
    rw [Matrix.inv_smul (1 : Matrix p p ℝ) lam hunit1, inv_one, invOf_eq_inv]
  rw [hinv_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at hLMI_block
  refine ⟨lam⁻¹, inv_pos.mpr hlam_pos, ?_⟩
  rw [inv_inv]
  simpa only [add_assoc, add_comm (lam • (N * Dbar * Nᵀ)) (lam⁻¹ • (M * Mᵀ))] using hLMI_block

end NecessityHelpers

/-! ### Strict and Non-Strict Petersen's Lemmas -/

section PetersenTheorems

private lemma exists_pos_neg_add_smul_posDef {n : Type*} [Finite n] {A B : Matrix n n ℝ}
    (hA : (-A).PosDef) (hB : B.IsSymm) :
    ∃ t > (0 : ℝ), (-(A + t • B)).PosDef := by
  cases nonempty_fintype n
  have hopen : IsOpen {M : Matrix n n ℝ | ∀ x : n → ℝ, x ≠ 0 →
      0 < RCLike.re (star x ⬝ᵥ M *ᵥ x)} :=
    TauCeti.isOpen_setOfPred_re_dotProduct_pos
  have hcont : Continuous (fun t : ℝ ↦ -(A + t • B)) := by fun_prop
  have h0 : (0 : ℝ) ∈ (fun t : ℝ ↦ -(A + t • B)) ⁻¹'
      {M : Matrix n n ℝ | ∀ x : n → ℝ, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ M *ᵥ x)} := by
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, zero_smul, add_zero, RCLike.re_to_real]
    intro x hx
    exact hA.re_dotProduct_pos hx
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp (hopen.preimage hcont) 0 h0
  refine ⟨r / 2, half_pos hr_pos, ?_⟩
  have hmem : r / 2 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (half_pos hr_pos).le]
    exact half_lt_self hr_pos
  have hpos_quad := hr_ball hmem
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, RCLike.re_to_real] at hpos_quad
  have hAsymm : A.IsSymm := by
    have hnegA : (-A).IsSymm := hA.isHermitian.isSymm
    simpa only [IsSymm, transpose_neg, neg_inj] using hnegA
  have hHerm : (-(A + (r / 2) • B)).IsHermitian := by
    rw [isHermitian_iff_isSymm]
    exact (hAsymm.add (hB.smul (r / 2))).neg
  exact PosDef.of_dotProduct_mulVec_pos hHerm hpos_quad

private lemma sqrt_mulVec_smul_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (u : EuclideanSpace ℝ n) :
    Real.sqrt ((A *ᵥ (‖u‖⁻¹ • u).ofLp) ⬝ᵥ (A *ᵥ (‖u‖⁻¹ • u).ofLp)) =
      ‖u‖⁻¹ * Real.sqrt ((A *ᵥ u.ofLp) ⬝ᵥ (A *ᵥ u.ofLp)) := by
  have hcoe : (‖u‖⁻¹ • u).ofLp = ‖u‖⁻¹ • u.ofLp := rfl
  have heq : (A *ᵥ (‖u‖⁻¹ • u).ofLp) ⬝ᵥ (A *ᵥ (‖u‖⁻¹ • u).ofLp) =
      ‖u‖⁻¹ ^ 2 * ((A *ᵥ u.ofLp) ⬝ᵥ (A *ᵥ u.ofLp)) := by
    rw [hcoe]
    simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr (norm_nonneg u))]

private lemma exists_pos_add_smul_le_zero_of_strict {n p q : Type*} [Finite n] [Fintype p]
    [Fintype q] [DecidableEq n] [Nonempty n] {C : Matrix n n ℝ} {M : Matrix n p ℝ}
    {Dbar E : Matrix q q ℝ} {N : Matrix n q ℝ} (hE : Dbar = Eᵀ * E)
    (hForall : ∀ D ∈ petersenBall Dbar, (-(C + M * D * Nᵀ + N * Dᵀ * Mᵀ)).PosDef) :
    ∃ ε > (0 : ℝ), ∀ D ∈ petersenBall Dbar, (C + ε • 1) + M * D * Nᵀ + N * Dᵀ * Mᵀ ≤ 0 := by
  cases nonempty_fintype n
  have h0D : (0 : Matrix p q ℝ) ∈ petersenBall Dbar := by
    rw [mem_petersenBall_iff, transpose_zero, Matrix.zero_mul, Matrix.nonneg_iff_posSemidef, hE]
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self E
  have hCneg : (-C).PosDef := by simpa using hForall 0 h0D
  have hForall_le : ∀ D ∈ petersenBall Dbar, C + M * D * Nᵀ + N * Dᵀ * Mᵀ ≤ 0 := fun D hD ↦ by
    rw [Matrix.le_iff, zero_sub]
    exact (hForall D hD).posSemidef
  have hpoint_lt : ∀ x : n → ℝ, x ≠ 0 →
      x ⬝ᵥ C *ᵥ x +
        2 * Real.sqrt ((Mᵀ *ᵥ x) ⬝ᵥ (Mᵀ *ᵥ x)) *
          Real.sqrt ((E *ᵥ (Nᵀ *ᵥ x)) ⬝ᵥ (E *ᵥ (Nᵀ *ᵥ x))) < 0 := by
    intro x hx
    have hltC : x ⬝ᵥ C *ᵥ x < 0 := by
      have hpos : 0 < x ⬝ᵥ (-C) *ᵥ x := by
        simpa only [star_trivial, RCLike.re_to_real] using hCneg.re_dotProduct_pos hx
      rw [neg_mulVec, dotProduct_neg, neg_pos] at hpos
      exact hpos
    by_cases hu : (Mᵀ *ᵥ x) ⬝ᵥ (Mᵀ *ᵥ x) = 0
    · rw [hu, Real.sqrt_zero, mul_zero, zero_mul, add_zero]
      exact hltC
    · by_cases hw : (E *ᵥ (Nᵀ *ᵥ x)) ⬝ᵥ (E *ᵥ (Nᵀ *ᵥ x)) = 0
      · rw [hw, Real.sqrt_zero, mul_zero, add_zero]
        exact hltC
      · obtain ⟨D, hD_mem, hquad_eq⟩ := exists_mem_petersenBall_quad_eq M hE N x hu hw
        have hquad : 0 < x ⬝ᵥ (-(C + M * D * Nᵀ + N * Dᵀ * Mᵀ)) *ᵥ x := by
          simpa only [star_trivial, RCLike.re_to_real] using
            (hForall D hD_mem).re_dotProduct_pos hx
        rw [neg_mulVec, dotProduct_neg, neg_pos, add_assoc, add_mulVec, dotProduct_add,
          hquad_eq] at hquad
        exact hquad
  let φ : EuclideanSpace ℝ n → ℝ := fun u ↦
    u.ofLp ⬝ᵥ C *ᵥ u.ofLp +
      2 * Real.sqrt ((Mᵀ *ᵥ u.ofLp) ⬝ᵥ (Mᵀ *ᵥ u.ofLp)) *
        Real.sqrt ((E *ᵥ (Nᵀ *ᵥ u.ofLp)) ⬝ᵥ (E *ᵥ (Nᵀ *ᵥ u.ofLp)))
  have hφ_cont : Continuous φ := by
    have hofLp : Continuous (fun u : EuclideanSpace ℝ n ↦ u.ofLp) :=
      continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : n ↦ ℝ) i
    have h1 : Continuous (fun u : EuclideanSpace ℝ n ↦ u.ofLp ⬝ᵥ C *ᵥ u.ofLp) :=
      hofLp.dotProduct (continuous_const.matrix_mulVec hofLp)
    have h2 : Continuous (fun u : EuclideanSpace ℝ n ↦
        Real.sqrt ((Mᵀ *ᵥ u.ofLp) ⬝ᵥ (Mᵀ *ᵥ u.ofLp))) :=
      Real.continuous_sqrt.comp
        ((continuous_const.matrix_mulVec hofLp).dotProduct (continuous_const.matrix_mulVec hofLp))
    have h3 : Continuous (fun u : EuclideanSpace ℝ n ↦
        Real.sqrt ((E *ᵥ (Nᵀ *ᵥ u.ofLp)) ⬝ᵥ (E *ᵥ (Nᵀ *ᵥ u.ofLp)))) :=
      Real.continuous_sqrt.comp
        ((continuous_const.matrix_mulVec (continuous_const.matrix_mulVec hofLp)).dotProduct
          (continuous_const.matrix_mulVec (continuous_const.matrix_mulVec hofLp)))
    exact h1.add ((continuous_const.mul h2).mul h3)
  let i₀ : n := Classical.arbitrary n
  let u₀ : EuclideanSpace ℝ n := EuclideanSpace.single i₀ (1 : ℝ)
  have hu₀_mem : u₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ n) 1 := by simp [u₀]
  obtain ⟨u_max, hu_max_mem, hu_max⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ n) 1).exists_isMaxOn ⟨u₀, hu₀_mem⟩
      hφ_cont.continuousOn
  have hu_max_ne : u_max.ofLp ≠ 0 := by
    intro h0
    have hnorm1 : ‖u_max‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_max_mem
    have hnorm0 : u_max = 0 := (WithLp.equiv 2 (n → ℝ)).injective h0
    rw [hnorm0, norm_zero] at hnorm1
    exact zero_ne_one hnorm1
  have hm_neg : φ u_max < 0 := hpoint_lt u_max.ofLp hu_max_ne
  let ε : ℝ := (-φ u_max) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  refine ⟨ε, hε_pos, fun D hD ↦ ?_⟩
  have hsymm : ((C + ε • 1) + M * D * Nᵀ + N * Dᵀ * Mᵀ).IsSymm := by
    have hCsymm : C.IsSymm := by
      simpa only [IsSymm, transpose_neg, neg_inj] using hCneg.isHermitian.isSymm
    have hMDN : (M * D * Nᵀ + N * Dᵀ * Mᵀ).IsSymm := by
      have hsym : (M * D * Nᵀ)ᵀ = N * Dᵀ * Mᵀ := by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      rw [IsSymm, transpose_add, hsym, ← hsym, transpose_transpose, add_comm]
    rw [add_assoc, add_assoc]
    exact hCsymm.add ((isSymm_one.smul ε).add hMDN)
  rw [le_zero_iff_isSymm_and_forall_dotProduct_nonpos, and_iff_right hsymm]
  intro x
  have hquad_le : x ⬝ᵥ (C + M * D * Nᵀ + N * Dᵀ * Mᵀ) *ᵥ x ≤ φ (WithLp.toLp 2 x) := by
    have hle := dotProduct_mulVec_nonpos_of_le_zero (hForall_le D hD) x
    have hMDN_bound : x ⬝ᵥ (M * D * Nᵀ + N * Dᵀ * Mᵀ) *ᵥ x ≤
        2 * Real.sqrt ((Mᵀ *ᵥ x) ⬝ᵥ (Mᵀ *ᵥ x)) *
          Real.sqrt ((E *ᵥ (Nᵀ *ᵥ x)) ⬝ᵥ (E *ᵥ (Nᵀ *ᵥ x))) := by
      have hMDN_eq : x ⬝ᵥ (M * D * Nᵀ) *ᵥ x = (Mᵀ *ᵥ x) ⬝ᵥ (D *ᵥ (Nᵀ *ᵥ x)) := by
        simp only [Matrix.mul_assoc, ← mulVec_mulVec]
        rw [dotProduct_mulVec, ← mulVec_transpose]
      have hNDM_eq : x ⬝ᵥ (N * Dᵀ * Mᵀ) *ᵥ x = (Mᵀ *ᵥ x) ⬝ᵥ (D *ᵥ (Nᵀ *ᵥ x)) := by
        have hsym : (M * D * Nᵀ)ᵀ = N * Dᵀ * Mᵀ := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
        rw [← hsym, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm,
          hMDN_eq]
      have hD_norm : (D *ᵥ (Nᵀ *ᵥ x)) ⬝ᵥ (D *ᵥ (Nᵀ *ᵥ x)) ≤
          (E *ᵥ (Nᵀ *ᵥ x)) ⬝ᵥ (E *ᵥ (Nᵀ *ᵥ x)) := by
        rw [mem_petersenBall_iff, hE] at hD
        have hdiff := dotProduct_mulVec_nonpos_of_le_zero
          (show Dᵀ * D - Eᵀ * E ≤ 0 from sub_nonpos.mpr hD) (Nᵀ *ᵥ x)
        have h1 : (Nᵀ *ᵥ x) ⬝ᵥ (Dᵀ * D) *ᵥ (Nᵀ *ᵥ x) =
            (D *ᵥ (Nᵀ *ᵥ x)) ⬝ᵥ (D *ᵥ (Nᵀ *ᵥ x)) := by
          rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
        have h2 : (Nᵀ *ᵥ x) ⬝ᵥ (Eᵀ * E) *ᵥ (Nᵀ *ᵥ x) =
            (E *ᵥ (Nᵀ *ᵥ x)) ⬝ᵥ (E *ᵥ (Nᵀ *ᵥ x)) := by
          rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
        rw [sub_mulVec, dotProduct_sub, h1, h2, sub_nonpos] at hdiff
        exact hdiff
      have hcs := dotProduct_le_sqrt_mul_sqrt (Mᵀ *ᵥ x) (D *ᵥ (Nᵀ *ᵥ x))
      have hsqrt_le := Real.sqrt_le_sqrt hD_norm
      have hmul_le := mul_le_mul_of_nonneg_left hsqrt_le
        (Real.sqrt_nonneg ((Mᵀ *ᵥ x) ⬝ᵥ (Mᵀ *ᵥ x)))
      rw [add_mulVec, dotProduct_add, hMDN_eq, hNDM_eq]
      linarith
    rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add] at hle ⊢
    rw [add_mulVec, dotProduct_add] at hMDN_bound
    dsimp [φ]
    linarith
  have hφ_bound : φ (WithLp.toLp 2 x) + ε * (x ⬝ᵥ x) ≤ 0 := by
    by_cases hx0 : x = 0
    · subst hx0
      simp [φ]
    · let u : EuclideanSpace ℝ n := WithLp.toLp 2 x
      have hu_ne : u ≠ 0 := fun h ↦ hx0 (congrArg WithLp.ofLp h)
      have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
      let uhat : EuclideanSpace ℝ n := ‖u‖⁻¹ • u
      have huhat_mem : uhat ∈ Metric.sphere (0 : EuclideanSpace ℝ n) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ hu_norm_pos.ne']
      have hmax : φ uhat ≤ φ u_max := hu_max huhat_mem
      have hcoe : uhat.ofLp = ‖u‖⁻¹ • u.ofLp := rfl
      have hhom : φ uhat = ‖u‖⁻¹ ^ 2 * φ u := by
        have h1 : uhat.ofLp ⬝ᵥ C *ᵥ uhat.ofLp = ‖u‖⁻¹ ^ 2 * (u.ofLp ⬝ᵥ C *ᵥ u.ofLp) := by
          rw [hcoe]
          simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
          ring
        have h2 := sqrt_mulVec_smul_dotProduct Mᵀ u
        have h3 := sqrt_mulVec_smul_dotProduct (E * Nᵀ) u
        simp only [← mulVec_mulVec] at h3
        dsimp [φ]
        rw [h1, h2, h3]
        ring
      have hunorm_sq : ‖u‖ ^ 2 = x ⬝ᵥ x := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [u, dotProduct, sq]
      have hφ_le : φ u ≤ φ u_max * (x ⬝ᵥ x) := by
        rw [hhom] at hmax
        have hsq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hu_norm_pos
        have hmul := mul_le_mul_of_nonneg_left hmax hsq_pos.le
        have hcancel : ‖u‖ ^ 2 * (‖u‖⁻¹ ^ 2 * φ u) = φ u := by
          field_simp [hu_norm_pos.ne']
        rw [hcancel, hunorm_sq, mul_comm] at hmul
        exact hmul
      have hxx_nonneg : 0 ≤ x ⬝ᵥ x := dotProduct_self_nonneg x
      have hε_eq : φ u_max + ε = -ε := by dsimp [ε]; ring
      calc
        φ u + ε * (x ⬝ᵥ x)
            ≤ φ u_max * (x ⬝ᵥ x) + ε * (x ⬝ᵥ x) := add_le_add_left hφ_le (ε * (x ⬝ᵥ x))
        _ = (φ u_max + ε) * (x ⬝ᵥ x) := by ring
        _ = (-ε) * (x ⬝ᵥ x) := by rw [hε_eq]
        _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hxx_nonneg
  have hexp : x ⬝ᵥ ((C + ε • 1) + M * D * Nᵀ + N * Dᵀ * Mᵀ) *ᵥ x =
      x ⬝ᵥ (C + M * D * Nᵀ + N * Dᵀ * Mᵀ) *ᵥ x + ε * (x ⬝ᵥ x) := by
    simp only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  linarith

/-- **Strict Petersen's matrix elimination lemma**: for symmetric `C : Matrix n n ℝ` and
positive semidefinite `Dbar : Matrix q q ℝ`, `-(C + M * D * Nᵀ + N * Dᵀ * Mᵀ)` is positive
definite for all `D ∈ petersenBall Dbar` if and only if there exists `μ > 0` such that
`-(C + μ • (M * Mᵀ) + μ⁻¹ • (N * Dbar * Nᵀ))` is positive definite. -/
theorem neg_add_mul_posDef_forall_petersenBall_iff {n p q : Type*} [Finite n] [Fintype p]
    [Fintype q] {C : Matrix n n ℝ} {M : Matrix n p ℝ} {Dbar : Matrix q q ℝ}
    {N : Matrix n q ℝ} (hC : C.IsSymm) (hD : Dbar.PosSemidef) :
    (∀ D ∈ petersenBall Dbar, (-(C + M * D * Nᵀ + N * Dᵀ * Mᵀ)).PosDef) ↔
      ∃ μ > (0 : ℝ), (-(C + μ • (M * Mᵀ) + μ⁻¹ • (N * Dbar * Nᵀ))).PosDef := by
  cases nonempty_fintype n
  let _ : DecidableEq n := Classical.decEq n
  refine ⟨fun hForall ↦ ?_, fun ⟨μ, hμ, hLMI⟩ D hDmem ↦
    neg_add_mul_posDef_of_petersenBall hμ hLMI hDmem⟩
  have hCneg : (-C).PosDef := by
    simpa using hForall 0 (zero_mem_petersenBall hD.nonneg)
  by_cases hM : M = 0
  · have hNDN_symm : (N * Dbar * Nᵀ).IsSymm :=
      (posSemidef_mul_mul_transpose hD N).isHermitian.isSymm
    obtain ⟨t, ht_pos, ht_posDef⟩ := exists_pos_neg_add_smul_posDef hCneg hNDN_symm
    refine ⟨t⁻¹, inv_pos.mpr ht_pos, ?_⟩
    rw [hM, Matrix.zero_mul, smul_zero, add_zero, inv_inv]
    exact ht_posDef
  · have hn_ne : Nonempty n := by
      by_contra! hempty
      apply hM
      ext i
      exact (hempty.false i).elim
    by_cases hNDN : N * Dbar * Nᵀ = 0
    · have hMM_symm : (M * Mᵀ).IsSymm :=
        (posSemidef_self_mul_transpose M).isHermitian.isSymm
      obtain ⟨μ, hμ_pos, hμ_posDef⟩ := exists_pos_neg_add_smul_posDef hCneg hMM_symm
      refine ⟨μ, hμ_pos, ?_⟩
      rw [hNDN, smul_zero, add_zero]
      exact hμ_posDef
    · obtain ⟨E, hE⟩ := exists_transpose_mul_self_of_posSemidef hD
      obtain ⟨ε, hε_pos, hForall_le⟩ := exists_pos_add_smul_le_zero_of_strict hE hForall
      have hSlater : ∃ x₀ : n → ℝ, 0 < x₀ ⬝ᵥ (N * Dbar * Nᵀ) *ᵥ x₀ := by
        have hNDN_psd : (N * Dbar * Nᵀ).PosSemidef := posSemidef_mul_mul_transpose hD N
        by_contra! hnonpos
        apply hNDN
        ext i j
        have hzero : ∀ x : n → ℝ, (N * Dbar * Nᵀ) *ᵥ x = 0 := fun x ↦ by
          rw [← hNDN_psd.dotProduct_mulVec_zero_iff]
          exact le_antisymm (by simpa only [star_trivial] using hnonpos x)
            (by simpa only [star_trivial] using hNDN_psd.dotProduct_mulVec_nonneg x)
        have hj := congrFun (hzero (Pi.single j 1)) i
        calc
          (N * Dbar * Nᵀ) i j = ((N * Dbar * Nᵀ) *ᵥ Pi.single j 1) i := by
            simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          _ = 0 := hj
      have hCsymm_eps : (C + ε • (1 : Matrix n n ℝ)).IsSymm := hC.add (isSymm_one.smul ε)
      obtain ⟨μ, hμ_pos, hLMI⟩ :=
        exists_pos_add_mul_le_zero_of_slater hCsymm_eps hD hM hSlater hForall_le
      refine ⟨μ, hμ_pos, ?_⟩
      have hε_posDef : (ε • (1 : Matrix n n ℝ)).PosDef := PosDef.one.smul hε_pos
      rw [Matrix.le_iff] at hLMI
      have heq :
          -(C + μ • (M * Mᵀ) + μ⁻¹ • (N * Dbar * Nᵀ)) =
            ε • (1 : Matrix n n ℝ) +
              (0 - ((C + ε • (1 : Matrix n n ℝ)) + μ • (M * Mᵀ) + μ⁻¹ • (N * Dbar * Nᵀ))) := by
        abel
      rw [heq]
      exact hε_posDef.add_posSemidef hLMI

/-- **Strict Petersen's matrix elimination lemma (transpose-ball form)**: for symmetric
`C : Matrix n n ℝ` and `Δ : Matrix p r ℝ`, `-(C + M * D * Nᵀ + N * Dᵀ * Mᵀ)` is positive
definite for all `D : Matrix p q ℝ` satisfying `D * Dᵀ ≤ Δ * Δᵀ` if and only if there exists
`μ > 0` such that `-(C + μ • (M * (Δ * Δᵀ) * Mᵀ) + μ⁻¹ • (N * Nᵀ))` is positive definite. -/
theorem neg_add_mul_posDef_forall_mul_transpose_le_iff {n p q r : Type*} [Finite n]
    [Fintype p] [Fintype q] [Fintype r] {C : Matrix n n ℝ} {M : Matrix n p ℝ}
    {Δ : Matrix p r ℝ} {N : Matrix n q ℝ} (hC : C.IsSymm) :
    (∀ D : Matrix p q ℝ, D * Dᵀ ≤ Δ * Δᵀ →
        (-(C + M * D * Nᵀ + N * Dᵀ * Mᵀ)).PosDef) ↔
      ∃ μ > (0 : ℝ), (-(C + μ • (M * (Δ * Δᵀ) * Mᵀ) + μ⁻¹ • (N * Nᵀ))).PosDef := by
  have hΔ : (Δ * Δᵀ).PosSemidef := posSemidef_self_mul_transpose Δ
  have hiff := neg_add_mul_posDef_forall_petersenBall_iff (M := N) (N := M) hC hΔ
  constructor
  · intro hForall
    have hForall' : ∀ D' ∈ petersenBall (Δ * Δᵀ),
        (-(C + N * D' * Mᵀ + M * D'ᵀ * Nᵀ)).PosDef := by
      intro D' hD'
      rw [mem_petersenBall_iff] at hD'
      have hres := hForall D'ᵀ (by simpa only [transpose_transpose] using hD')
      rw [transpose_transpose] at hres
      simpa only [add_assoc, add_comm (M * D'ᵀ * Nᵀ) (N * D' * Mᵀ)] using hres
    obtain ⟨μ, hμ_pos, hLMI⟩ := hiff.mp hForall'
    refine ⟨μ⁻¹, inv_pos.mpr hμ_pos, ?_⟩
    rw [inv_inv]
    have hcomm : C + μ⁻¹ • (M * (Δ * Δᵀ) * Mᵀ) + μ • (N * Nᵀ) =
        C + μ • (N * Nᵀ) + μ⁻¹ • (M * (Δ * Δᵀ) * Mᵀ) := by
      abel
    rwa [hcomm]
  · rintro ⟨μ, hμ_pos, hLMI⟩ D hD
    exact neg_add_mul_posDef_of_mul_transpose_le hμ_pos hLMI hD

/-- **Non-strict Petersen's matrix elimination lemma**: for symmetric `C : Matrix n n ℝ`,
nonzero `M : Matrix n p ℝ`, positive definite `Dbar : Matrix q q ℝ`, and nonzero
`N : Matrix n q ℝ`, `C + M * D * Nᵀ + N * Dᵀ * Mᵀ ≤ 0` holds for all `D ∈ petersenBall Dbar`
if and only if there exists `μ > 0` such that `C + μ • (M * Mᵀ) + μ⁻¹ • (N * Dbar * Nᵀ) ≤ 0`. -/
theorem add_mul_le_zero_forall_petersenBall_iff {n p q : Type*} [Finite n] [Fintype p]
    [Fintype q] {C : Matrix n n ℝ} {M : Matrix n p ℝ} {Dbar : Matrix q q ℝ}
    {N : Matrix n q ℝ} (hC : C.IsSymm) (hM : M ≠ 0) (hD : Dbar.PosDef) (hN : N ≠ 0) :
    (∀ D ∈ petersenBall Dbar, C + M * D * Nᵀ + N * Dᵀ * Mᵀ ≤ 0) ↔
      ∃ μ > (0 : ℝ), C + μ • (M * Mᵀ) + μ⁻¹ • (N * Dbar * Nᵀ) ≤ 0 := by
  cases nonempty_fintype n
  let _ : DecidableEq n := Classical.decEq n
  refine ⟨fun hForall ↦ ?_, fun ⟨μ, hμ, hLMI⟩ D hDmem ↦
    add_mul_le_zero_of_petersenBall hμ hLMI hDmem⟩
  have hSlater : ∃ x₀ : n → ℝ, 0 < x₀ ⬝ᵥ (N * Dbar * Nᵀ) *ᵥ x₀ := by
    have hN_entry : ∃ (i : n) (j : q), N i j ≠ 0 := by
      by_contra! hzero
      apply hN
      ext i j
      exact hzero i j
    obtain ⟨i, j, hij⟩ := hN_entry
    let x₀ : n → ℝ := Pi.single i 1
    have hNx₀ : Nᵀ *ᵥ x₀ ≠ 0 := by
      intro h0
      have hj := congrFun h0 j
      simp only [x₀, mulVec, dotProduct, transpose_apply, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hj
      exact hij hj
    refine ⟨x₀, ?_⟩
    have hpos : 0 < (Nᵀ *ᵥ x₀) ⬝ᵥ Dbar *ᵥ (Nᵀ *ᵥ x₀) := by
      simpa only [star_trivial, RCLike.re_to_real] using hD.re_dotProduct_pos hNx₀
    have heq : x₀ ⬝ᵥ (N * Dbar * Nᵀ) *ᵥ x₀ = (Nᵀ *ᵥ x₀) ⬝ᵥ Dbar *ᵥ (Nᵀ *ᵥ x₀) := by
      simp only [Matrix.mul_assoc, ← mulVec_mulVec]
      rw [dotProduct_mulVec, ← mulVec_transpose]
    rwa [heq]
  exact exists_pos_add_mul_le_zero_of_slater hC hD.posSemidef hM hSlater hForall

/-- **Non-strict Petersen's matrix elimination lemma (transpose-ball form)**: for symmetric
`C : Matrix n n ℝ`, nonzero `M : Matrix n p ℝ`, positive definite `Dbar : Matrix p p ℝ`,
and nonzero `N : Matrix n q ℝ`, `C + M * D * Nᵀ + N * Dᵀ * Mᵀ ≤ 0` holds for all
`D : Matrix p q ℝ` with `D * Dᵀ ≤ Dbar` if and only if there exists `μ > 0` such that
`C + μ • (M * Dbar * Mᵀ) + μ⁻¹ • (N * Nᵀ) ≤ 0`. -/
theorem add_mul_le_zero_forall_mul_transpose_le_iff {n p q : Type*} [Finite n] [Fintype p]
    [Fintype q] {C : Matrix n n ℝ} {M : Matrix n p ℝ} {Dbar : Matrix p p ℝ}
    {N : Matrix n q ℝ} (hC : C.IsSymm) (hM : M ≠ 0) (hD : Dbar.PosDef) (hN : N ≠ 0) :
    (∀ D : Matrix p q ℝ, D * Dᵀ ≤ Dbar → C + M * D * Nᵀ + N * Dᵀ * Mᵀ ≤ 0) ↔
      ∃ μ > (0 : ℝ), C + μ • (M * Dbar * Mᵀ) + μ⁻¹ • (N * Nᵀ) ≤ 0 := by
  have hiff := add_mul_le_zero_forall_petersenBall_iff (M := N) (N := M) hC hN hD hM
  constructor
  · intro hForall
    have hForall' : ∀ D' ∈ petersenBall Dbar, C + N * D' * Mᵀ + M * D'ᵀ * Nᵀ ≤ 0 := by
      intro D' hD'
      rw [mem_petersenBall_iff] at hD'
      have hres := hForall D'ᵀ (by simpa only [transpose_transpose] using hD')
      rw [transpose_transpose] at hres
      simpa only [add_assoc, add_comm (M * D'ᵀ * Nᵀ) (N * D' * Mᵀ)] using hres
    obtain ⟨μ, hμ_pos, hLMI⟩ := hiff.mp hForall'
    refine ⟨μ⁻¹, inv_pos.mpr hμ_pos, ?_⟩
    rw [inv_inv]
    have hcomm : C + μ⁻¹ • (M * Dbar * Mᵀ) + μ • (N * Nᵀ) =
        C + μ • (N * Nᵀ) + μ⁻¹ • (M * Dbar * Mᵀ) := by
      abel
    rwa [hcomm]
  · rintro ⟨μ, hμ_pos, hLMI⟩ D hDmem
    exact add_mul_le_zero_of_transpose_mem_petersenBall hμ_pos hLMI
      (transpose_mem_petersenBall_iff.mpr hDmem)

end PetersenTheorems

/-! ### Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

private lemma fin_two_matrix_ne_zero {A : Matrix (Fin 2) (Fin 2) ℝ} (i j : Fin 2)
    (hij : A i j ≠ 0) : A ≠ 0 := by
  intro h0
  apply hij
  rw [h0, Matrix.zero_apply]

private lemma fin_two_not_le_zero_of_quad_pos {A : Matrix (Fin 2) (Fin 2) ℝ}
    (x : Fin 2 → ℝ) (hx : 0 < x ⬝ᵥ A *ᵥ x) : ¬ (A ≤ 0) := by
  intro hle
  have hnonpos := dotProduct_mulVec_nonpos_of_le_zero hle x
  linarith

private lemma fin_two_diag_neg_one_zero_le_zero :
    (Matrix.diagonal ![-1, 0] : Matrix (Fin 2) (Fin 2) ℝ) ≤ 0 := by
  rw [Matrix.le_iff, zero_sub]
  have heq : -(Matrix.diagonal ![-1, 0] : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [heq]
  exact PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num

/-- Nontrivial `Fin 2` witness for the strict Petersen lemma: exhibits symmetric `C`,
non-identity positive definite `Dbar`, and nonzero `M, N` satisfying both sides of
`Matrix.neg_add_mul_posDef_forall_petersenBall_iff`. -/
theorem exists_petersen_strict_witness_fin_two :
    ∃ (C M Dbar N : Matrix (Fin 2) (Fin 2) ℝ),
      C.IsSymm ∧ M ≠ 0 ∧ Dbar.PosSemidef ∧ N ≠ 0 ∧
      (∀ D ∈ petersenBall Dbar, (-(C + M * D * Nᵀ + N * Dᵀ * Mᵀ)).PosDef) ∧
      (∃ μ > (0 : ℝ), (-(C + μ • (M * Mᵀ) + μ⁻¹ • (N * Dbar * Nᵀ))).PosDef) := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-2, -3]
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Dbar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 1 / 4]
  let N : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hC : C.IsSymm := isSymm_diagonal _
  have hM : M ≠ 0 := one_ne_zero
  have hD : Dbar.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hN : N ≠ 0 := one_ne_zero
  have hLMI : ∃ μ > (0 : ℝ), (-(C + μ • (M * Mᵀ) + μ⁻¹ • (N * Dbar * Nᵀ))).PosDef := by
    refine ⟨1, zero_lt_one, ?_⟩
    have heq : -(C + (1 : ℝ) • (M * Mᵀ) + (1 : ℝ)⁻¹ • (N * Dbar * Nᵀ)) =
        Matrix.diagonal ![1 / 2, 7 / 4] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [C, M, Dbar, N] <;> norm_num
    rw [heq]
    exact PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  exact ⟨C, M, Dbar, N, hC, hM, hD, hN,
    (neg_add_mul_posDef_forall_petersenBall_iff hC hD).mpr hLMI, hLMI⟩

/-- Nontrivial `Fin 2` boundary witness for the non-strict Petersen lemma: exhibits symmetric
`C`, nonzero `M`, positive definite `Dbar`, and nonzero `N` satisfying both sides of
`Matrix.add_mul_le_zero_forall_petersenBall_iff` while failing the strict Petersen condition. -/
theorem exists_petersen_nonstrict_witness_fin_two :
    ∃ (C M Dbar N : Matrix (Fin 2) (Fin 2) ℝ),
      C.IsSymm ∧ M ≠ 0 ∧ Dbar.PosDef ∧ N ≠ 0 ∧
      (∀ D ∈ petersenBall Dbar, C + M * D * Nᵀ + N * Dᵀ * Mᵀ ≤ 0) ∧
      (∃ μ > (0 : ℝ), C + μ • (M * Mᵀ) + μ⁻¹ • (N * Dbar * Nᵀ) ≤ 0) ∧
      ¬ (∀ D ∈ petersenBall Dbar, (-(C + M * D * Nᵀ + N * Dᵀ * Mᵀ)).PosDef) := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-2, -3]
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Dbar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1 / 4]
  let N : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hC : C.IsSymm := isSymm_diagonal _
  have hM : M ≠ 0 := one_ne_zero
  have hD : Dbar.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hN : N ≠ 0 := one_ne_zero
  have hLMI : ∃ μ > (0 : ℝ), C + μ • (M * Mᵀ) + μ⁻¹ • (N * Dbar * Nᵀ) ≤ 0 := by
    refine ⟨1, zero_lt_one, ?_⟩
    have heq : -(C + (1 : ℝ) • (M * Mᵀ) + (1 : ℝ)⁻¹ • (N * Dbar * Nᵀ)) =
        Matrix.diagonal ![0, 7 / 4] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [C, M, Dbar, N] <;> norm_num
    rw [Matrix.le_iff, zero_sub, heq]
    exact PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hnot_strict : ¬ (∀ D ∈ petersenBall Dbar, (-(C + M * D * Nᵀ + N * Dᵀ * Mᵀ)).PosDef) := by
    intro hstrict
    let D₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    have hD₀_mem : D₀ ∈ petersenBall Dbar := by
      rw [mem_petersenBall_iff, Matrix.le_iff]
      have heq : Dbar - D₀ᵀ * D₀ = Matrix.diagonal ![0, 1 / 4] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Dbar, D₀]
      rw [heq]
      exact PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
    have hpos := hstrict D₀ hD₀_mem
    have heq : -(C + M * D₀ * Nᵀ + N * D₀ᵀ * Mᵀ) = Matrix.diagonal ![0, 3] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [C, M, D₀, N]
      norm_num
    rw [heq, posDef_diagonal_iff] at hpos
    exact lt_irrefl (0 : ℝ) (hpos 0)
  exact ⟨C, M, Dbar, N, hC, hM, hD, hN,
    (add_mul_le_zero_forall_petersenBall_iff hC hM hD hN).mpr hLMI, hLMI, hnot_strict⟩

/-- Sharpness of `M ≠ 0` in the non-strict Petersen lemma on `Fin 2`: exhibits symmetric
`C ≠ 0`, `M = 0`, positive definite `Dbar`, and nonzero `N` such that
`C + M * D * Nᵀ + N * Dᵀ * Mᵀ ≤ 0` for all `D ∈ petersenBall Dbar`, yet no `μ > 0`
satisfies `C + μ • (M * Mᵀ) + μ⁻¹ • (N * Dbar * Nᵀ) ≤ 0`. -/
theorem exists_petersen_nonstrict_sharpness_M_zero_fin_two :
    ∃ (C M Dbar N : Matrix (Fin 2) (Fin 2) ℝ),
      C.IsSymm ∧ C ≠ 0 ∧ M = 0 ∧ Dbar.PosDef ∧ N ≠ 0 ∧
      (∀ D ∈ petersenBall Dbar, C + M * D * Nᵀ + N * Dᵀ * Mᵀ ≤ 0) ∧
      ¬ ∃ μ > (0 : ℝ), C + μ • (M * Mᵀ) + μ⁻¹ • (N * Dbar * Nᵀ) ≤ 0 := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 0]
  let M : Matrix (Fin 2) (Fin 2) ℝ := 0
  let Dbar : Matrix (Fin 2) (Fin 2) ℝ := 1
  let N : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hC : C.IsSymm := isSymm_diagonal _
  have hC_ne : C ≠ 0 := fin_two_matrix_ne_zero 0 0 (by simp [C])
  have hD : Dbar.PosDef := PosDef.one
  have hN : N ≠ 0 := one_ne_zero
  refine ⟨C, M, Dbar, N, hC, hC_ne, rfl, hD, hN, ?_, ?_⟩
  · intro D _
    simpa [M] using fin_two_diag_neg_one_zero_le_zero
  · rintro ⟨μ, hμ, hLMI⟩
    refine fin_two_not_le_zero_of_quad_pos ![0, 1] ?_ hLMI
    simp [C, M, Dbar, N, dotProduct, mulVec, Fin.sum_univ_two, inv_pos.mpr hμ]

/-- Sharpness of `Dbar.PosDef` in the non-strict Petersen lemma on `Fin 2`: exhibits
symmetric `C ≠ 0`, nonzero `M`, singular positive semidefinite `Dbar` (`¬ Dbar.PosDef`),
and nonzero `N` such that `C + M * D * Nᵀ + N * Dᵀ * Mᵀ ≤ 0` for all
`D ∈ petersenBall Dbar`, yet no `μ > 0` satisfies
`C + μ • (M * Mᵀ) + μ⁻¹ • (N * Dbar * Nᵀ) ≤ 0`. -/
theorem exists_petersen_nonstrict_sharpness_Dbar_singular_fin_two :
    ∃ (C M Dbar N : Matrix (Fin 2) (Fin 2) ℝ),
      C.IsSymm ∧ C ≠ 0 ∧ M ≠ 0 ∧ Dbar.PosSemidef ∧ ¬ Dbar.PosDef ∧ N ≠ 0 ∧
      (∀ D ∈ petersenBall Dbar, C + M * D * Nᵀ + N * Dᵀ * Mᵀ ≤ 0) ∧
      ¬ ∃ μ > (0 : ℝ), C + μ • (M * Mᵀ) + μ⁻¹ • (N * Dbar * Nᵀ) ≤ 0 := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 0]
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Dbar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
  have hC : C.IsSymm := isSymm_diagonal _
  have hC_ne : C ≠ 0 := fin_two_matrix_ne_zero 0 0 (by simp [C])
  have hM : M ≠ 0 := one_ne_zero
  have hD_psd : Dbar.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hD_not_pd : ¬ Dbar.PosDef := by
    rw [posDef_diagonal_iff]
    intro h
    exact lt_irrefl (0 : ℝ) (h 1)
  have hN : N ≠ 0 := fin_two_matrix_ne_zero 1 1 (by simp [N])
  refine ⟨C, M, Dbar, N, hC, hC_ne, hM, hD_psd, hD_not_pd, hN, ?_, ?_⟩
  · intro D hDmem
    rw [mem_petersenBall_iff, Matrix.le_iff] at hDmem
    have hdiag : 0 ≤ (Dbar - Dᵀ * D) 1 1 := hDmem.diag_nonneg
    simp only [Dbar, Matrix.sub_apply, diagonal_apply_eq, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hdiag
    have hD01 : D 0 1 = 0 := by nlinarith [sq_nonneg (D 0 1), sq_nonneg (D 1 1)]
    have hD11 : D 1 1 = 0 := by nlinarith [sq_nonneg (D 0 1), sq_nonneg (D 1 1)]
    have hDN : D * Nᵀ = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply, Fin.sum_univ_two, hD01, hD11]
    have hND : N * Dᵀ = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply, Fin.sum_univ_two, hD01, hD11]
    have heq : C + M * D * Nᵀ + N * Dᵀ * Mᵀ = C := by
      simp [M, hDN, hND]
    rw [heq]
    exact fin_two_diag_neg_one_zero_le_zero
  · rintro ⟨μ, hμ, hLMI⟩
    refine fin_two_not_le_zero_of_quad_pos ![0, 1] ?_ hLMI
    simp [C, M, Dbar, N, dotProduct, mulVec, Fin.sum_univ_two, hμ]

/-- Sharpness of `N ≠ 0` in the non-strict Petersen lemma on `Fin 2`: exhibits symmetric
`C ≠ 0`, nonzero `M`, positive definite `Dbar`, and `N = 0` such that
`C + M * D * Nᵀ + N * Dᵀ * Mᵀ ≤ 0` for all `D ∈ petersenBall Dbar`, yet no `μ > 0`
satisfies `C + μ • (M * Mᵀ) + μ⁻¹ • (N * Dbar * Nᵀ) ≤ 0`. -/
theorem exists_petersen_nonstrict_sharpness_N_zero_fin_two :
    ∃ (C M Dbar N : Matrix (Fin 2) (Fin 2) ℝ),
      C.IsSymm ∧ C ≠ 0 ∧ M ≠ 0 ∧ Dbar.PosDef ∧ N = 0 ∧
      (∀ D ∈ petersenBall Dbar, C + M * D * Nᵀ + N * Dᵀ * Mᵀ ≤ 0) ∧
      ¬ ∃ μ > (0 : ℝ), C + μ • (M * Mᵀ) + μ⁻¹ • (N * Dbar * Nᵀ) ≤ 0 := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 0]
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Dbar : Matrix (Fin 2) (Fin 2) ℝ := 1
  let N : Matrix (Fin 2) (Fin 2) ℝ := 0
  have hC : C.IsSymm := isSymm_diagonal _
  have hC_ne : C ≠ 0 := fin_two_matrix_ne_zero 0 0 (by simp [C])
  have hM : M ≠ 0 := one_ne_zero
  have hD : Dbar.PosDef := PosDef.one
  refine ⟨C, M, Dbar, N, hC, hC_ne, hM, hD, rfl, ?_, ?_⟩
  · intro D _
    simpa [N] using fin_two_diag_neg_one_zero_le_zero
  · rintro ⟨μ, hμ, hLMI⟩
    refine fin_two_not_le_zero_of_quad_pos ![0, 1] ?_ hLMI
    simp [C, M, Dbar, N, dotProduct, mulVec, Fin.sum_univ_two, hμ]

end Witnesses

end Matrix

