module

public import PaperLib.Analysis.BanachLocalTheory.RademacherChaos
public import PaperLib.Probability.Concentration.HansonWright.Basic

/-!
# Homogeneous Degree-Two Rademacher Chaos and Hahn--Banach Decoupling

This module develops the exact moment theory, sharp fourth-moment hypercontractivity, one-sided
quartic Paley--Zygmund lower tail bounds, and real normed space Hahn--Banach sign decoupling for
homogeneous degree-two off-diagonal Rademacher chaoses
`homogQuadChaos B η = ∑ i, ∑ j, B.offDiagPart i j * (η i : ℝ) * (η j : ℝ)` averaged uniformly over
the finite sign cube `η : ι → ℤˣ`.

Unlike decoupled bilinear chaoses (where Bonami hypercontractivity holds with constant `9`),
coupled homogeneous degree-two Rademacher chaoses have sharp universal fourth-to-second moment ratio
`15`: the complete-graph adjacency matrix `K₈` on `8` vertices yields `𝔼 X^2 = 112` and
`𝔼 X^4 = 117376 = (131 / 14) * 112^2 > 9 * 112^2`, refuting the erroneous `9` / `1 / 9` constant
of Chrétien--Darses while the exact `tr(A^4)` identity gives `𝔼 X^4 ≤ 15 * (𝔼 X^2)^2`
unconditionally for every real square matrix `B`. Combining this with a quartic polynomial minorant
yields the unconditional one-sided tail `4 / 135 ≤ 𝔼 η, 1_{0 ≤ homogQuadChaos B η}` (strictly
stronger than `1 / 36`) and, via Hahn--Banach, unconditional sign decoupling in arbitrary real
normed spaces.

## Main definitions

- `PaperLib.RademacherChaos.homogQuadChaos`: homogeneous degree-two off-diagonal Rademacher chaos
  `∑ i, ∑ j, B.offDiagPart i j * (η i : ℝ) * (η j : ℝ)`.

## Main results

- `PaperLib.RademacherChaos.homogQuadChaos_def`, `homogQuadChaos_zero`, `homogQuadChaos_add`,
  `homogQuadChaos_neg`, `homogQuadChaos_sub`, `homogQuadChaos_smul`, `homogQuadChaos_transpose`,
  `homogQuadChaos_offDiagPart`, `homogQuadChaos_symmetrize`, `homogQuadChaos_eq_sum_ite`,
  `homogQuadChaos_eq_sum_filter_ne`, `homogQuadChaos_eq_sum_of_diag_eq_zero`,
  `homogQuadChaos_eq_rademacherBilinearChaos`, `homogQuadChaos_comp_equiv`: algebraic API for
  homogeneous degree-two Rademacher chaos.
- `PaperLib.RademacherChaos.expect_homogQuadChaos_eq_zero`: exact centering
  `𝔼 η, homogQuadChaos B η = 0`.
- `PaperLib.RademacherChaos.expect_homogQuadChaos_sq_of_isSymm`,
  `PaperLib.RademacherChaos.expect_homogQuadChaos_sq_eq_two_mul_trace_of_isSymm`,
  `PaperLib.RademacherChaos.expect_homogQuadChaos_sq`,
  `PaperLib.RademacherChaos.expect_homogQuadChaos_sq_le`: exact second-moment formulas
  `2 * ∑ i, ∑ j, A i j ^ 2 = 2 * (A * A).trace`, general symmetrized formula, and Frobenius upper
  bound.
- `PaperLib.RademacherChaos.expect_homogQuadChaos_pow_four_eq`: exact fourth-moment formula
  `12 * (A * A).trace ^ 2 + 48 * (A * A * A * A).trace - 96 * ∑ i, (A * A) i i ^ 2 +
  32 * ∑ i, ∑ j, A i j ^ 4` for symmetric zero-diagonal matrices `A`.
- `PaperLib.RademacherChaos.trace_pow_four_le_trace_sq_sq_of_isSymm`,
  `PaperLib.RademacherChaos.sum_pow_four_le_sum_mul_self_diag_sq_of_isSymm`,
  `PaperLib.RademacherChaos.expect_homogQuadChaos_pow_four_le_of_isSymm`,
  `PaperLib.RademacherChaos.expect_homogQuadChaos_pow_four_le`: entrywise Cauchy--Schwarz trace
  bound and universal sharp fourth-moment hypercontractivity
  `𝔼 η, homogQuadChaos B η ^ 4 ≤ 15 * (𝔼 η, ... ^ 2) ^ 2`.
- `PaperLib.RademacherChaos.expect_homogQuadChaos_K8_moments`: exact `O(1)` counterexample on `K₈`
  with `𝔼 X^2 = 112`, `𝔼 X^4 = 117376`, and `𝔼 X^4 = (131 / 14) * (𝔼 X^2)^2 > 9 * (𝔼 X^2)^2`.
- `PaperLib.RademacherChaos.expect_indicator_pos_ge_of_centered_pow_four_le`,
  `PaperLib.RademacherChaos.expect_indicator_nonneg_ge_of_centered_pow_four_le`,
  `PaperLib.RademacherChaos.expect_indicator_nonneg_homogQuadChaos_ge`,
  `PaperLib.RademacherChaos.expect_indicator_nonneg_homogQuadChaos_ge_one_div_thirtySix`,
  `PaperLib.RademacherChaos.expect_indicator_abs_homogQuadChaos_gt_ge`: one-sided quartic
  Paley--Zygmund lower tail bounds (`4 / 135 > 1 / 36`) and two-sided Paley--Zygmund lower tail
  bound.
- `PaperLib.RademacherChaos.expect_norm_sub_homogQuad_ge`,
  `PaperLib.RademacherChaos.expect_norm_sub_homogQuad_ge_four_div_135`: unconditional real normed
  space Hahn--Banach sign decoupling with constants `1 / 36` and `4 / 135`.
- `PaperLib.RademacherChaos.homogQuadChaos_fin_two_moments`: exact `Fin 2` moments and sign
  probability for the off-diagonal all-ones matrix `J₂`.

## References

- A. Bonami, *Étude des coefficients de Fourier des fonctions de $L^p(G)$*, Ann. Inst. Fourier
  **20** (1970), no. 2, 335–402, doi:10.5802/aif.357.
- V. H. de la Peña and S. J. Montgomery-Smith, *Decoupling inequalities for the tail probabilities
  of multivariate U-statistics*, Ann. Probab. **23** (1995), no. 2, 806–816,
  doi:10.1214/aop/1176988291.
- M. Ledoux and M. Talagrand, *Probability in Banach Spaces*, Springer, Berlin, 1991,
  doi:10.1007/978-3-642-20212-4.
- T. Hytönen, J. van Neerven, M. Veraar, and L. Weis, *Analysis in Banach Spaces*, Springer,
  Cham, 2016, doi:10.1007/978-3-319-48520-1.

## Tags

Rademacher chaos, hypercontractivity, Paley-Zygmund inequality, Hahn-Banach decoupling
-/

public section

noncomputable section

open Finset
open scoped BigOperators Matrix

namespace PaperLib.RademacherChaos

open TauCeti

/-! ### Section 1: Homogeneous degree-two off-diagonal Rademacher chaos -/

section HomogQuadChaosDef

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The homogeneous degree-two off-diagonal Rademacher chaos associated with a real matrix
`B : Matrix ι ι ℝ` and a sign vector `η : ι → ℤˣ`, defined by
`∑ i, ∑ j, B.offDiagPart i j * (η i : ℝ) * (η j : ℝ)`. -/
def homogQuadChaos (B : Matrix ι ι ℝ) (η : ι → ℤˣ) : ℝ :=
  ∑ i, ∑ j, B.offDiagPart i j * ((η i : ℤ) : ℝ) * ((η j : ℤ) : ℝ)

/-- Defining formula for `homogQuadChaos`. -/
theorem homogQuadChaos_def (B : Matrix ι ι ℝ) (η : ι → ℤˣ) :
    homogQuadChaos B η = ∑ i, ∑ j, B.offDiagPart i j * ((η i : ℤ) : ℝ) * ((η j : ℤ) : ℝ) := by
  rfl

/-- The homogeneous quadratic Rademacher chaos of the zero matrix vanishes identically. -/
@[simp, grind =]
theorem homogQuadChaos_zero (η : ι → ℤˣ) :
    homogQuadChaos (0 : Matrix ι ι ℝ) η = 0 := by
  rw [homogQuadChaos_def]
  refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ ?_
  by_cases hij : i = j <;> simp [hij]

/-- The homogeneous quadratic Rademacher chaos is additive in the coefficient matrix. -/
@[simp]
theorem homogQuadChaos_add (B C : Matrix ι ι ℝ) (η : ι → ℤˣ) :
    homogQuadChaos (B + C) η = homogQuadChaos B η + homogQuadChaos C η := by
  simp only [homogQuadChaos_def, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j <;> simp [hij, add_mul]

/-- Negating the coefficient matrix negates the homogeneous quadratic Rademacher chaos. -/
@[simp]
theorem homogQuadChaos_neg (B : Matrix ι ι ℝ) (η : ι → ℤˣ) :
    homogQuadChaos (-B) η = -homogQuadChaos B η := by
  simp only [homogQuadChaos_def, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j <;> simp [hij]

/-- The homogeneous quadratic Rademacher chaos preserves subtraction of coefficient matrices. -/
@[simp]
theorem homogQuadChaos_sub (B C : Matrix ι ι ℝ) (η : ι → ℤˣ) :
    homogQuadChaos (B - C) η = homogQuadChaos B η - homogQuadChaos C η := by
  simp only [homogQuadChaos_def, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j <;> simp [hij, sub_mul]

/-- Scalar multiplication on the coefficient matrix scales the homogeneous quadratic chaos. -/
@[simp]
theorem homogQuadChaos_smul (c : ℝ) (B : Matrix ι ι ℝ) (η : ι → ℤˣ) :
    homogQuadChaos (c • B) η = c * homogQuadChaos B η := by
  simp only [homogQuadChaos_def, mul_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j <;> simp [hij, mul_assoc]

/-- Transposing the coefficient matrix leaves the homogeneous quadratic Rademacher chaos unchanged.
-/
@[simp]
theorem homogQuadChaos_transpose (B : Matrix ι ι ℝ) (η : ι → ℤˣ) :
    homogQuadChaos Bᵀ η = homogQuadChaos B η := by
  rw [homogQuadChaos_def, homogQuadChaos_def, sum_comm]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]; ring

/-- Taking `Matrix.offDiagPart` of the coefficient matrix leaves `homogQuadChaos` unchanged. -/
@[simp]
theorem homogQuadChaos_offDiagPart (B : Matrix ι ι ℝ) (η : ι → ℤˣ) :
    homogQuadChaos B.offDiagPart η = homogQuadChaos B η := by
  rw [homogQuadChaos_def, homogQuadChaos_def, Matrix.offDiagPart_offDiagPart]

/-- Symmetrizing the coefficient matrix to `(2 : ℝ)⁻¹ • (B + Bᵀ)` preserves `homogQuadChaos`. -/
theorem homogQuadChaos_symmetrize (B : Matrix ι ι ℝ) (η : ι → ℤˣ) :
    homogQuadChaos ((2 : ℝ)⁻¹ • (B + Bᵀ)) η = homogQuadChaos B η := by
  rw [homogQuadChaos_smul, homogQuadChaos_add, homogQuadChaos_transpose]
  ring

/-- Conditional-sum expansion of `homogQuadChaos` with diagonal entries zeroed explicitly. -/
theorem homogQuadChaos_eq_sum_ite (B : Matrix ι ι ℝ) (η : ι → ℤˣ) :
    homogQuadChaos B η =
      ∑ i, ∑ j, if i = j then 0 else B i j * ((η i : ℤ) : ℝ) * ((η j : ℤ) : ℝ) := by
  rw [homogQuadChaos_def]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j <;> simp [hij]

/-- Off-diagonal filtered sum expansion of `homogQuadChaos`. -/
theorem homogQuadChaos_eq_sum_filter_ne (B : Matrix ι ι ℝ) (η : ι → ℤˣ) :
    homogQuadChaos B η =
      ∑ i, ∑ j ∈ univ.filter (fun j ↦ i ≠ j),
        B i j * ((η i : ℤ) : ℝ) * ((η j : ℤ) : ℝ) := by
  rw [homogQuadChaos_eq_sum_ite]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_filter]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j <;> simp [hij]

/-- For a zero-diagonal matrix `A`, `homogQuadChaos A η` equals the full quadratic sum
`∑ i, ∑ j, A i j * (η i : ℝ) * (η j : ℝ)`. -/
theorem homogQuadChaos_eq_sum_of_diag_eq_zero {A : Matrix ι ι ℝ} (hDiag : ∀ i, A i i = 0)
    (η : ι → ℤˣ) :
    homogQuadChaos A η = ∑ i, ∑ j, A i j * ((η i : ℤ) : ℝ) * ((η j : ℤ) : ℝ) := by
  rw [homogQuadChaos_eq_sum_ite]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp [hDiag i]
  · simp [hij]

/-- Relating `homogQuadChaos` to the diagonal coupling `η = ε = δ` of
`TauCeti.rademacherBilinearChaos` applied to `B.offDiagPart`. -/
theorem homogQuadChaos_eq_rademacherBilinearChaos (B : Matrix ι ι ℝ) (η : ι → ℤˣ) :
    homogQuadChaos B η = rademacherBilinearChaos B.offDiagPart η η := by
  rw [homogQuadChaos_def, rademacherBilinearChaos_def (fun i j ↦ B.offDiagPart i j)]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  ring

/-- Reindexing along an equivalence `e : κ ≃ ι` preserves `homogQuadChaos`. -/
theorem homogQuadChaos_comp_equiv (e : κ ≃ ι) (B : Matrix ι ι ℝ) (η : ι → ℤˣ) :
    homogQuadChaos (B.submatrix e e) (η ∘ e) = homogQuadChaos B η := by
  rw [homogQuadChaos_def, homogQuadChaos_def]
  refine Fintype.sum_equiv e _ _ fun i ↦ Fintype.sum_equiv e _ _ fun j ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, e.injective.ne hij]

end HomogQuadChaosDef

/-! ### Section 2: Exact first, second, and fourth moments -/

section ExactMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma unit_int_cast_sq (u : ℤˣ) : ((u : ℤ) : ℝ) ^ 2 = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

private lemma unit_int_cast_mul_self (u : ℤˣ) : ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := by
  rw [← sq, unit_int_cast_sq]

/-- **Exact centering of `homogQuadChaos`.** For every matrix `B : Matrix ι ι ℝ`,
`𝔼 η, homogQuadChaos B η = 0`. -/
theorem expect_homogQuadChaos_eq_zero (B : Matrix ι ι ℝ) :
    (𝔼 η : ι → ℤˣ, homogQuadChaos B η) = 0 := by
  simp_rw [homogQuadChaos_def, mul_assoc]
  rw [expect_sum_comm]
  refine sum_eq_zero fun i _ ↦ ?_
  rw [expect_sum_comm]
  refine sum_eq_zero fun j _ ↦ ?_
  rw [← mul_expect, expect_units_apply_mul_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

omit [Fintype ι] in
private lemma isSymm_symmetrize_offDiagPart (B : Matrix ι ι ℝ) :
    ((2 : ℝ)⁻¹ • (B + Bᵀ)).offDiagPart.IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij, add_comm]

private lemma expect_homogQuadChaos_comp_equiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : κ ≃ ι) (B : Matrix ι ι ℝ) (Φ : ℝ → ℝ) :
    (𝔼 η : κ → ℤˣ, Φ (homogQuadChaos (B.submatrix e e) η)) =
      𝔼 η : ι → ℤˣ, Φ (homogQuadChaos B η) := by
  refine Fintype.expect_equiv (e.arrowCongr (Equiv.refl ℤˣ)) _ _ fun δ ↦ ?_
  change Φ (homogQuadChaos (B.submatrix e e) δ) =
    Φ (homogQuadChaos B (fun x : ι ↦ δ (e.symm x)))
  have hcomp : (fun x : ι ↦ δ (e.symm x)) ∘ e = δ := by
    ext k; simp
  have heq := homogQuadChaos_comp_equiv e B (fun x : ι ↦ δ (e.symm x))
  rw [hcomp] at heq
  rw [heq]

private lemma homogQuadChaos_fin_cons {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hSymm : A.IsSymm) (hDiag : ∀ i, A i i = 0) (ε₀ : ℤˣ) (ε : Fin n → ℤˣ) :
    homogQuadChaos A (Fin.cons ε₀ ε) =
      homogQuadChaos (A.submatrix Fin.succ Fin.succ) ε +
        ((ε₀ : ℤ) : ℝ) * (2 * ∑ j : Fin n, A 0 j.succ * ((ε j : ℤ) : ℝ)) := by
  have hDiag' : ∀ i : Fin n, (A.submatrix Fin.succ Fin.succ) i i = 0 := fun i ↦ hDiag i.succ
  rw [homogQuadChaos_eq_sum_of_diag_eq_zero hDiag, homogQuadChaos_eq_sum_of_diag_eq_zero hDiag']
  rw [Fin.sum_univ_succ]
  simp_rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [hDiag 0, zero_mul, zero_mul, zero_add]
  have hsym (i : Fin n) : A i.succ 0 = A 0 i.succ := hSymm.apply 0 i.succ
  simp_rw [hsym, sum_add_distrib, Matrix.submatrix_apply]
  have hcross1 :
      (∑ j : Fin n, A 0 j.succ * ((ε₀ : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) =
        ((ε₀ : ℤ) : ℝ) * ∑ j : Fin n, A 0 j.succ * ((ε j : ℤ) : ℝ) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ by ring
  have hcross2 :
      (∑ i : Fin n, A 0 i.succ * ((ε i : ℤ) : ℝ) * ((ε₀ : ℤ) : ℝ)) =
        ((ε₀ : ℤ) : ℝ) * ∑ i : Fin n, A 0 i.succ * ((ε i : ℤ) : ℝ) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ by ring
  rw [hcross1, hcross2]
  ring

omit [DecidableEq ι] in
private lemma trace_mul_self_eq_sum_sq_of_isSymm {A : Matrix ι ι ℝ} (hSymm : A.IsSymm) :
    (A * A).trace = ∑ i, ∑ j, A i j ^ 2 := by
  rw [Matrix.trace]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [hSymm.apply i j, sq]

private lemma expect_homogQuadChaos_sq_fin :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      A.IsSymm → (∀ i, A i i = 0) →
      (𝔼 η : Fin n → ℤˣ, homogQuadChaos A η ^ 2) = 2 * ∑ i, ∑ j, A i j ^ 2
  | 0, A, _, _ => by
    simp [homogQuadChaos_def]
  | n + 1, A, hSymm, hDiag => by
    let A' : Matrix (Fin n) (Fin n) ℝ := A.submatrix Fin.succ Fin.succ
    let b : Fin n → ℝ := fun j ↦ A 0 j.succ
    let X : (Fin n → ℤˣ) → ℝ := fun ε ↦ homogQuadChaos A' ε
    let L : (Fin n → ℤˣ) → ℝ := fun ε ↦ 2 * ∑ j : Fin n, b j * ((ε j : ℤ) : ℝ)
    have hcons (ε₀ : ℤˣ) (ε : Fin n → ℤˣ) :
        homogQuadChaos A (Fin.cons ε₀ ε) = X ε + ((ε₀ : ℤ) : ℝ) * L ε :=
      homogQuadChaos_fin_cons A hSymm hDiag ε₀ ε
    rw [expect_fin_cons]
    have havg (ε : Fin n → ℤˣ) :
        (homogQuadChaos A (Fin.cons 1 ε) ^ 2 + homogQuadChaos A (Fin.cons (-1) ε) ^ 2) / 2 =
          X ε ^ 2 + L ε ^ 2 := by
      rw [hcons 1 ε, hcons (-1) ε]
      norm_num; ring
    rw [expect_congr rfl fun ε _ ↦ havg ε, expect_add_distrib]
    have hX : (𝔼 ε : Fin n → ℤˣ, X ε ^ 2) = 2 * ∑ i, ∑ j, A' i j ^ 2 :=
      expect_homogQuadChaos_sq_fin n A' (hSymm.submatrix Fin.succ) (fun i ↦ hDiag i.succ)
    have hL : (𝔼 ε : Fin n → ℤˣ, L ε ^ 2) = 4 * ∑ j, b j ^ 2 := by
      have hsq : (𝔼 ε : Fin n → ℤˣ, (∑ j : Fin n, b j * ((ε j : ℤ) : ℝ)) ^ 2) = ∑ j, b j ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs, Units.smul_def, zsmul_eq_mul, mul_comm] using
          expect_norm_sum_units_smul_sq ℝ b
      have hLsq (ε : Fin n → ℤˣ) :
          L ε ^ 2 = 4 * (∑ j : Fin n, b j * ((ε j : ℤ) : ℝ)) ^ 2 := by
        dsimp [L]; ring
      simp_rw [hLsq, ← mul_expect, hsq]
    rw [hX, hL]
    have hsum :
        (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), A i j ^ 2) =
          2 * (∑ j : Fin n, b j ^ 2) + ∑ i : Fin n, ∑ j : Fin n, A' i j ^ 2 := by
      rw [Fin.sum_univ_succ]
      simp_rw [Fin.sum_univ_succ]
      rw [hDiag 0, zero_pow two_ne_zero, zero_add]
      have hsym (i : Fin n) : A i.succ 0 = b i := hSymm.apply 0 i.succ
      simp_rw [hsym, sum_add_distrib]
      dsimp [A', b]
      ring
    rw [hsum]
    ring

/-- **Exact second moment for symmetric zero-diagonal matrices.** If `A : Matrix ι ι ℝ` satisfies
`A.IsSymm` and `∀ i, A i i = 0`, then `𝔼 η, homogQuadChaos A η ^ 2 = 2 * ∑ i, ∑ j, A i j ^ 2`.
-/
theorem expect_homogQuadChaos_sq_of_isSymm {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (hDiag : ∀ i, A i i = 0) :
    (𝔼 η : ι → ℤˣ, homogQuadChaos A η ^ 2) = 2 * ∑ i, ∑ j, A i j ^ 2 := by
  let e := Fintype.equivFin ι
  rw [← expect_homogQuadChaos_comp_equiv e.symm A (fun x ↦ x ^ 2)]
  rw [expect_homogQuadChaos_sq_fin (Fintype.card ι) (A.submatrix e.symm e.symm)
    (hSymm.submatrix e.symm) (fun i ↦ hDiag (e.symm i))]
  congr 1
  exact Fintype.sum_equiv e.symm _ _ fun i ↦ Fintype.sum_equiv e.symm _ _ fun j ↦ rfl

/-- **Trace form of the exact second moment for symmetric zero-diagonal matrices.** -/
theorem expect_homogQuadChaos_sq_eq_two_mul_trace_of_isSymm {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (hDiag : ∀ i, A i i = 0) :
    (𝔼 η : ι → ℤˣ, homogQuadChaos A η ^ 2) = 2 * (A * A).trace := by
  rw [expect_homogQuadChaos_sq_of_isSymm hSymm hDiag, trace_mul_self_eq_sum_sq_of_isSymm hSymm]

/-- **Exact second moment for arbitrary matrices via symmetrization.** For every matrix
`B : Matrix ι ι ℝ`,
`𝔼 η, homogQuadChaos B η ^ 2 = 2 * ∑ i, ∑ j, (((2 : ℝ)⁻¹ • (B + Bᵀ)).offDiagPart i j) ^ 2`. -/
theorem expect_homogQuadChaos_sq (B : Matrix ι ι ℝ) :
    (𝔼 η : ι → ℤˣ, homogQuadChaos B η ^ 2) =
      2 * ∑ i, ∑ j, (((2 : ℝ)⁻¹ • (B + Bᵀ)).offDiagPart i j) ^ 2 := by
  let S : Matrix ι ι ℝ := ((2 : ℝ)⁻¹ • (B + Bᵀ)).offDiagPart
  have hS_eq (η : ι → ℤˣ) : homogQuadChaos S η = homogQuadChaos B η := by
    dsimp [S]
    rw [homogQuadChaos_offDiagPart, homogQuadChaos_symmetrize]
  simp_rw [← hS_eq]
  exact expect_homogQuadChaos_sq_of_isSymm (isSymm_symmetrize_offDiagPart B)
    (fun i ↦ Matrix.offDiagPart_apply_diag _ i)

/-- **Upper bound on the second moment by the off-diagonal Frobenius norm squared.** -/
theorem expect_homogQuadChaos_sq_le (B : Matrix ι ι ℝ) :
    (𝔼 η : ι → ℤˣ, homogQuadChaos B η ^ 2) ≤ 2 * ∑ i, ∑ j, B.offDiagPart i j ^ 2 := by
  rw [expect_homogQuadChaos_sq]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hpoint (i j : ι) :
      (((2 : ℝ)⁻¹ • (B + Bᵀ)).offDiagPart i j) ^ 2 ≤
        (B.offDiagPart i j ^ 2 + B.offDiagPart j i ^ 2) / 2 := by
    by_cases hij : i = j
    · subst hij; simp
    · have htri : ((B i j + B j i) / 2) ^ 2 ≤ (B i j ^ 2 + B j i ^ 2) / 2 := by
        nlinarith [sq_nonneg (B i j - B j i)]
      calc (((2 : ℝ)⁻¹ • (B + Bᵀ)).offDiagPart i j) ^ 2
          = ((B i j + B j i) / 2) ^ 2 := by simp [hij]; ring
        _ ≤ (B i j ^ 2 + B j i ^ 2) / 2 := htri
        _ = (B.offDiagPart i j ^ 2 + B.offDiagPart j i ^ 2) / 2 := by
            simp [hij, Ne.symm hij]
  calc ∑ i, ∑ j, (((2 : ℝ)⁻¹ • (B + Bᵀ)).offDiagPart i j) ^ 2
      ≤ ∑ i, ∑ j, (B.offDiagPart i j ^ 2 + B.offDiagPart j i ^ 2) / 2 :=
        sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ hpoint i j
    _ = ∑ i, ∑ j, B.offDiagPart i j ^ 2 := by
        simp_rw [add_div, sum_add_distrib, ← sum_div]
        have hcomm :
            (∑ i : ι, ∑ j : ι, B.offDiagPart j i ^ 2) =
              ∑ i : ι, ∑ j : ι, B.offDiagPart i j ^ 2 := sum_comm
        rw [hcomm]
        ring

private lemma expect_flip_eq_zero (m : ι) (g : (ι → ℤˣ) → ℝ)
    (hg : ∀ ε : ι → ℤˣ, g ((Equiv.mulLeft (Pi.mulSingle m (-1))) ε) = -g ε) :
    (𝔼 ε : ι → ℤˣ, g ε) = 0 := by
  have h := Fintype.expect_equiv (Equiv.mulLeft (Pi.mulSingle m (-1)))
    (fun ε ↦ -g ε) g fun ε ↦ (hg ε).symm
  rw [expect_neg_distrib] at h
  linarith

private lemma sum_quad_split_at {C : Matrix ι ι ℝ} (hSymm : C.IsSymm) (hDiag : ∀ i, C i i = 0)
    (m : ι) (ε : ι → ℤˣ) :
    (∑ i, ∑ j, C i j * ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) =
      ((ε m : ℤ) : ℝ) * (2 * ∑ j, C m j * ((ε j : ℤ) : ℝ)) +
        ∑ i, ∑ j, (if i = m ∨ j = m then 0 else C i j) *
          ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ) := by
  have hterm (i j : ι) :
      C i j * ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ) =
        (if i = m then C m j * ((ε m : ℤ) : ℝ) * ((ε j : ℤ) : ℝ) else 0) +
          (if j = m then C m i * ((ε m : ℤ) : ℝ) * ((ε i : ℤ) : ℝ) else 0) +
          (if i = m ∨ j = m then 0 else C i j) * ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ) := by
    by_cases him : i = m <;> by_cases hjm : j = m
    · rw [him, hjm, hDiag m]; simp
    · rw [him]; simp [hjm]
    · rw [hjm]; simp [him, hSymm.apply m i]; ring
    · simp [him, hjm]
  rw [sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ hterm i j]
  simp_rw [sum_add_distrib]
  have h1 :
      (∑ i, ∑ j, if i = m then C m j * ((ε m : ℤ) : ℝ) * ((ε j : ℤ) : ℝ) else 0) =
        ((ε m : ℤ) : ℝ) * ∑ j, C m j * ((ε j : ℤ) : ℝ) := by
    rw [sum_comm]
    simp_rw [Fintype.sum_ite_eq', mul_sum]
    refine sum_congr rfl fun j _ ↦ by ring
  have h2 :
      (∑ i, ∑ j, if j = m then C m i * ((ε m : ℤ) : ℝ) * ((ε i : ℤ) : ℝ) else 0) =
        ((ε m : ℤ) : ℝ) * ∑ i, C m i * ((ε i : ℤ) : ℝ) := by
    simp_rw [Fintype.sum_ite_eq', mul_sum]
    refine sum_congr rfl fun i _ ↦ by ring
  rw [h1, h2]
  ring

private lemma expect_sum_units_mul_sum_units (a c : ι → ℝ) :
    (𝔼 ε : ι → ℤˣ, (∑ i, a i * ((ε i : ℤ) : ℝ)) * (∑ j, c j * ((ε j : ℤ) : ℝ))) =
      ∑ i, a i * c i := by
  have hexp (ε : ι → ℤˣ) :
      (∑ i, a i * ((ε i : ℤ) : ℝ)) * (∑ j, c j * ((ε j : ℤ) : ℝ)) =
        ∑ i, ∑ j, (a i * c j) * (((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) := by
    rw [sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexp]
  rw [expect_sum_comm]
  calc ∑ i, 𝔼 ε : ι → ℤˣ, ∑ j, (a i * c j) * (((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ))
      = ∑ i, ∑ j, (a i * c j) * (𝔼 ε : ι → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) := by
        refine sum_congr rfl fun i _ ↦ ?_
        rw [expect_sum_comm]
        refine sum_congr rfl fun j _ ↦ by rw [← mul_expect]
    _ = ∑ i, a i * c i := by
        refine sum_congr rfl fun i _ ↦ ?_
        simp_rw [expect_units_apply_mul_apply, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq]

private lemma expect_mul_homogQuadChaos_sq_first_split {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (hDiag : ∀ i, A i i = 0) {k l : ι} (hkl : k ≠ l) :
    let U : (ι → ℤˣ) → ℝ := fun ε ↦ 2 * ∑ j, A k j * ((ε j : ℤ) : ℝ)
    let V : (ι → ℤˣ) → ℝ := fun ε ↦
      ∑ i, ∑ j, (if i = k ∨ j = k then 0 else A i j) * ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)
    (𝔼 ε : ι → ℤˣ, ((ε k : ℤ) : ℝ) * ((ε l : ℤ) : ℝ) * homogQuadChaos A ε ^ 2) =
      2 * 𝔼 ε : ι → ℤˣ, ((ε l : ℤ) : ℝ) * U ε * V ε := by
  intro U V
  have hsplit_k (ε : ι → ℤˣ) : homogQuadChaos A ε = ((ε k : ℤ) : ℝ) * U ε + V ε := by
    rw [homogQuadChaos_eq_sum_of_diag_eq_zero hDiag]
    exact sum_quad_split_at hSymm hDiag k ε
  have hU_flip (ε : ι → ℤˣ) : U ((Equiv.mulLeft (Pi.mulSingle k (-1))) ε) = U ε := by
    dsimp [U]; congr 1
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : j = k
    · rw [hjk, hDiag k]; simp
    · simp [hjk]
  have hV_flip (ε : ι → ℤˣ) : V ((Equiv.mulLeft (Pi.mulSingle k (-1))) ε) = V ε := by
    dsimp [V]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = k ∨ j = k
    · simp [hij]
    · rcases not_or.1 hij with ⟨hik, hjk⟩; simp [hik, hjk]
  have hrew (ε : ι → ℤˣ) :
      ((ε k : ℤ) : ℝ) * ((ε l : ℤ) : ℝ) * homogQuadChaos A ε ^ 2 =
        ((ε k : ℤ) : ℝ) * ((ε l : ℤ) : ℝ) * (U ε ^ 2 + V ε ^ 2) +
          2 * (((ε l : ℤ) : ℝ) * U ε * V ε) := by
    rw [hsplit_k ε]
    have hsq : ((ε k : ℤ) : ℝ) ^ 2 = 1 := unit_int_cast_sq (ε k)
    linear_combination (2 * ((ε l : ℤ) : ℝ) * U ε * V ε +
      ((ε l : ℤ) : ℝ) * U ε ^ 2 * ((ε k : ℤ) : ℝ)) * hsq
  simp_rw [hrew, expect_add_distrib, ← mul_expect]
  have hzero :
      (𝔼 ε : ι → ℤˣ, ((ε k : ℤ) : ℝ) * ((ε l : ℤ) : ℝ) * (U ε ^ 2 + V ε ^ 2)) = 0 := by
    refine expect_flip_eq_zero k _ fun ε ↦ ?_
    rw [hU_flip ε, hV_flip ε]
    simp [hkl.symm]
  rw [hzero, zero_add]

private lemma expect_mul_homogQuadChaos_sq_of_isSymm {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (hDiag : ∀ i, A i i = 0) {k l : ι} (hkl : k ≠ l) :
    (𝔼 ε : ι → ℤˣ, ((ε k : ℤ) : ℝ) * ((ε l : ℤ) : ℝ) * homogQuadChaos A ε ^ 2) =
      8 * (A * A) k l := by
  rw [expect_mul_homogQuadChaos_sq_first_split hSymm hDiag hkl]
  let U : (ι → ℤˣ) → ℝ := fun ε ↦ 2 * ∑ j, A k j * ((ε j : ℤ) : ℝ)
  let V : (ι → ℤˣ) → ℝ := fun ε ↦
    ∑ i, ∑ j, (if i = k ∨ j = k then 0 else A i j) * ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)
  let U₀ : (ι → ℤˣ) → ℝ := fun ε ↦ 2 * ∑ j, (if j = l then 0 else A k j) * ((ε j : ℤ) : ℝ)
  let W : (ι → ℤˣ) → ℝ := fun ε ↦ 2 * ∑ j, (if j = k then 0 else A l j) * ((ε j : ℤ) : ℝ)
  let V₀ : (ι → ℤˣ) → ℝ := fun ε ↦
    ∑ i, ∑ j, (if i = k ∨ j = k ∨ i = l ∨ j = l then 0 else A i j) *
      ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)
  have hU_split (ε : ι → ℤˣ) : U ε = 2 * A k l * ((ε l : ℤ) : ℝ) + U₀ ε := by
    dsimp [U, U₀]
    have hterm (j : ι) :
        A k j * ((ε j : ℤ) : ℝ) =
          (if j = l then A k l * ((ε l : ℤ) : ℝ) else 0) +
            (if j = l then 0 else A k j) * ((ε j : ℤ) : ℝ) := by
      by_cases hjl : j = l
      · rw [hjl]; simp
      · simp [hjl]
    rw [sum_congr rfl fun j _ ↦ hterm j, sum_add_distrib, Fintype.sum_ite_eq']
    ring
  have hV_split (ε : ι → ℤˣ) : V ε = ((ε l : ℤ) : ℝ) * W ε + V₀ ε := by
    let C : Matrix ι ι ℝ := Matrix.of fun i j ↦ if i = k ∨ j = k then 0 else A i j
    have hCSymm : C.IsSymm := by
      ext i j
      by_cases hij : i = k ∨ j = k
      · simp [C, hij, Or.symm hij]
      · have hji : ¬(j = k ∨ i = k) := fun h ↦ hij (Or.symm h)
        simp [C, hij, hji, hSymm.apply i j]
    have hCDiag (i : ι) : C i i = 0 := by
      by_cases hik : i = k <;> simp [C, hik, hDiag i]
    have hC_l (j : ι) : C l j = if j = k then 0 else A l j := by simp [C, hkl.symm]
    have hC_rem (i j : ι) :
        (if i = l ∨ j = l then 0 else C i j) =
          if i = k ∨ j = k ∨ i = l ∨ j = l then 0 else A i j := by
      by_cases hil : i = l ∨ j = l <;> by_cases hik : i = k ∨ j = k <;> simp [hil, hik, C]
    have h := sum_quad_split_at hCSymm hCDiag l ε
    dsimp [V, W, V₀]
    simp_rw [← hC_l, ← hC_rem]
    exact h
  have hU₀_flip (ε : ι → ℤˣ) : U₀ ((Equiv.mulLeft (Pi.mulSingle l (-1))) ε) = U₀ ε := by
    dsimp [U₀]; congr 1
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hjl : j = l <;> simp [hjl]
  have hW_flip (ε : ι → ℤˣ) : W ((Equiv.mulLeft (Pi.mulSingle l (-1))) ε) = W ε := by
    dsimp [W]; congr 1
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : j = k
    · simp [hjk]
    · by_cases hjl : j = l
      · rw [hjl, hDiag l]; simp
      · simp [hjk, hjl]
  have hV₀_flip (ε : ι → ℤˣ) : V₀ ((Equiv.mulLeft (Pi.mulSingle l (-1))) ε) = V₀ ε := by
    dsimp [V₀]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    by_cases hil : i = l ∨ j = l
    · rcases hil with rfl | rfl <;> simp
    · rcases not_or.1 hil with ⟨hil', hjl'⟩; simp [hil', hjl']
  have hEV₀ : (𝔼 ε : ι → ℤˣ, V₀ ε) = 0 := by
    dsimp [V₀]; simp_rw [mul_assoc]; rw [expect_sum_comm]
    refine sum_eq_zero fun i _ ↦ ?_; rw [expect_sum_comm]
    refine sum_eq_zero fun j _ ↦ ?_
    rw [← mul_expect, expect_units_apply_mul_apply]
    by_cases hij : i = j
    · rw [hij, hDiag j]; simp
    · simp [hij]
  have hEUW : (𝔼 ε : ι → ℤˣ, U₀ ε * W ε) = 4 * (A * A) k l := by
    have hmul (ε : ι → ℤˣ) :
        U₀ ε * W ε =
          4 * ((∑ i, (if i = l then 0 else A k i) * ((ε i : ℤ) : ℝ)) *
            (∑ j, (if j = k then 0 else A l j) * ((ε j : ℤ) : ℝ))) := by
      dsimp [U₀, W]; ring
    simp_rw [hmul, ← mul_expect, expect_sum_units_mul_sum_units]
    congr 1
    rw [Matrix.mul_apply]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hil : i = l
    · rw [hil, hDiag l]; simp
    · by_cases hik : i = k
      · rw [hik, hDiag k]; simp
      · simp [hil, hik, hSymm.apply l i]
  have hrew (ε : ι → ℤˣ) :
      ((ε l : ℤ) : ℝ) * U ε * V ε =
        2 * A k l * V₀ ε + U₀ ε * W ε +
          ((ε l : ℤ) : ℝ) * (2 * A k l * W ε + U₀ ε * V₀ ε) := by
    rw [hU_split ε, hV_split ε]
    have hsq : ((ε l : ℤ) : ℝ) ^ 2 = 1 := unit_int_cast_sq (ε l)
    linear_combination (2 * A k l * V₀ ε + 2 * A k l * W ε * ((ε l : ℤ) : ℝ) + U₀ ε * W ε) * hsq
  have hstep2 : (𝔼 ε : ι → ℤˣ, ((ε l : ℤ) : ℝ) * U ε * V ε) = 4 * (A * A) k l := by
    simp_rw [hrew, expect_add_distrib, ← mul_expect]
    have hzero :
        (𝔼 ε : ι → ℤˣ, ((ε l : ℤ) : ℝ) * (2 * A k l * W ε + U₀ ε * V₀ ε)) = 0 := by
      refine expect_flip_eq_zero l _ fun ε ↦ ?_
      rw [hW_flip ε, hU₀_flip ε, hV₀_flip ε]
      simp
    rw [hEV₀, mul_zero, zero_add, hEUW, hzero, add_zero]
  rw [hstep2]
  ring

private lemma trace_mul_self_fin_succ {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hSymm : A.IsSymm) (hDiag : ∀ i, A i i = 0) :
    let A' := A.submatrix Fin.succ Fin.succ
    let b : Fin n → ℝ := fun j ↦ A 0 j.succ
    (A * A).trace = 2 * (∑ k : Fin n, b k ^ 2) + (A' * A').trace := by
  intro A' b
  rw [trace_mul_self_eq_sum_sq_of_isSymm hSymm,
    trace_mul_self_eq_sum_sq_of_isSymm (hSymm.submatrix Fin.succ)]
  rw [Fin.sum_univ_succ]
  simp_rw [Fin.sum_univ_succ]
  rw [hDiag 0, zero_pow two_ne_zero, zero_add]
  have hsym (i : Fin n) : A i.succ 0 = b i := hSymm.apply 0 i.succ
  simp_rw [hsym, sum_add_distrib]
  dsimp [A', b]
  ring

private lemma mul_self_diag_fin_succ {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hSymm : A.IsSymm) (hDiag : ∀ i, A i i = 0) :
    let A' := A.submatrix Fin.succ Fin.succ
    let b : Fin n → ℝ := fun j ↦ A 0 j.succ
    (A * A) 0 0 = ∑ k : Fin n, b k ^ 2 ∧
      ∀ i : Fin n, (A * A) i.succ i.succ = b i ^ 2 + (A' * A') i i := by
  intro A' b
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [Matrix.mul_apply, Fin.sum_univ_succ, hDiag 0, zero_mul, zero_add]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [hSymm.apply 0 k.succ, sq]
  · rw [Matrix.mul_apply, Fin.sum_univ_succ]
    have h0 : A i.succ 0 * A 0 i.succ = b i ^ 2 := by
      rw [hSymm.apply 0 i.succ, sq]
    rw [h0]
    rfl

omit [DecidableEq ι] in
private lemma trace_pow_four_eq_sum_sq_mul_self {A : Matrix ι ι ℝ} (hSymm : A.IsSymm) :
    (A * A * A * A).trace = ∑ i, ∑ j, (A * A) i j ^ 2 := by
  have hM : (A * A).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, hSymm.eq]
  rw [show A * A * A * A = (A * A) * (A * A) by simp [Matrix.mul_assoc]]
  exact trace_mul_self_eq_sum_sq_of_isSymm hM

private lemma trace_pow_four_fin_succ {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hSymm : A.IsSymm) (hDiag : ∀ i, A i i = 0) :
    let A' := A.submatrix Fin.succ Fin.succ
    let b : Fin n → ℝ := fun j ↦ A 0 j.succ
    (A * A * A * A).trace =
      2 * (∑ k : Fin n, b k ^ 2) ^ 2 +
        4 * (∑ k : Fin n, ∑ l : Fin n, b k * b l * (A' * A') k l) +
        (A' * A' * A' * A').trace := by
  intro A' b
  have hSymm' : A'.IsSymm := hSymm.submatrix Fin.succ
  rw [trace_pow_four_eq_sum_sq_mul_self hSymm, trace_pow_four_eq_sum_sq_mul_self hSymm']
  have h00 : (A * A) 0 0 = ∑ k : Fin n, b k ^ 2 := (mul_self_diag_fin_succ A hSymm hDiag).1
  have h0j (j : Fin n) : (A * A) 0 j.succ = ∑ k : Fin n, b k * A' k j := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ, hDiag 0, zero_mul, zero_add]
    rfl
  have hi0 (i : Fin n) : (A * A) i.succ 0 = (A * A) 0 i.succ := by
    have hM : (A * A).IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_mul, hSymm.eq]
    exact hM.apply 0 i.succ
  have hij (i j : Fin n) : (A * A) i.succ j.succ = b i * b j + (A' * A') i j := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ, hSymm.apply 0 i.succ]
    rfl
  rw [Fin.sum_univ_succ]
  simp_rw [Fin.sum_univ_succ, h00, h0j, hi0, hij]
  have hcross :
      (∑ j : Fin n, (∑ k : Fin n, b k * A' k j) ^ 2) =
        ∑ k : Fin n, ∑ l : Fin n, b k * b l * (A' * A') k l := by
    simp_rw [sq, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.mul_apply, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [hSymm'.apply l j]
    ring
  have hblock :
      (∑ i : Fin n, ∑ j : Fin n, (b i * b j + (A' * A') i j) ^ 2) =
        (∑ k : Fin n, b k ^ 2) ^ 2 +
          2 * (∑ k : Fin n, ∑ l : Fin n, b k * b l * (A' * A') k l) +
          ∑ i : Fin n, ∑ j : Fin n, (A' * A') i j ^ 2 := by
    have hsq_exp (i j : Fin n) :
        (b i * b j + (A' * A') i j) ^ 2 =
          b i ^ 2 * b j ^ 2 + 2 * (b i * b j * (A' * A') i j) + (A' * A') i j ^ 2 := by
      ring
    simp_rw [hsq_exp, sum_add_distrib]
    have hbb : (∑ i : Fin n, ∑ j : Fin n, b i ^ 2 * b j ^ 2) = (∑ k : Fin n, b k ^ 2) ^ 2 := by
      rw [sq, sum_mul]
      refine sum_congr rfl fun i _ ↦ (mul_sum _ _ _).symm
    have h2 :
        (∑ i : Fin n, ∑ j : Fin n, 2 * (b i * b j * (A' * A') i j)) =
          2 * ∑ k : Fin n, ∑ l : Fin n, b k * b l * (A' * A') k l := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ ↦ (mul_sum _ _ _).symm
    rw [hbb, h2]
  have hi0_eq :
      (∑ i : Fin n, (A * A) 0 i.succ ^ 2) = ∑ j : Fin n, (∑ k : Fin n, b k * A' k j) ^ 2 := by
    refine sum_congr rfl fun i _ ↦ ?_
    rw [h0j i]
  rw [sum_add_distrib]
  change (∑ k : Fin n, b k ^ 2) ^ 2 + (∑ j : Fin n, (∑ k : Fin n, b k * A' k j) ^ 2) +
      ((∑ i : Fin n, (A * A) 0 i.succ ^ 2) +
        ∑ i : Fin n, ∑ j : Fin n, (b i * b j + (A' * A') i j) ^ 2) =
    2 * (∑ k : Fin n, b k ^ 2) ^ 2 +
      4 * (∑ k : Fin n, ∑ l : Fin n, b k * b l * (A' * A') k l) +
      ∑ i : Fin n, ∑ j : Fin n, (A' * A') i j ^ 2
  rw [hi0_eq, hcross, hblock]
  ring

private lemma expect_homogQuadChaos_sq_mul_linear_sq {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (hDiag : ∀ i, A i i = 0) (b : ι → ℝ) :
    (𝔼 ε : ι → ℤˣ, homogQuadChaos A ε ^ 2 * (2 * ∑ j, b j * ((ε j : ℤ) : ℝ)) ^ 2) =
      8 * (∑ k, b k ^ 2) * (A * A).trace +
        32 * (∑ k, ∑ l, b k * b l * (A * A) k l) -
        32 * (∑ k, b k ^ 2 * (A * A) k k) := by
  let L : (ι → ℤˣ) → ℝ := fun ε ↦ 2 * ∑ j, b j * ((ε j : ℤ) : ℝ)
  have hLsq (ε : ι → ℤˣ) :
      L ε ^ 2 =
        4 * (∑ k, b k ^ 2) +
          4 * ∑ k, ∑ l,
            if k = l then 0 else b k * b l * ((ε k : ℤ) : ℝ) * ((ε l : ℤ) : ℝ) := by
    have hdiag_split :
        (∑ k, b k * ((ε k : ℤ) : ℝ)) ^ 2 =
          ∑ k, b k ^ 2 +
            ∑ k, ∑ l, if k = l then 0 else b k * b l * ((ε k : ℤ) : ℝ) * ((ε l : ℤ) : ℝ) := by
      rw [sq, sum_mul]
      have hrow (k : ι) :
          (b k * ((ε k : ℤ) : ℝ)) * (∑ l, b l * ((ε l : ℤ) : ℝ)) =
            b k ^ 2 + ∑ l, if k = l then 0 else b k * b l * ((ε k : ℤ) : ℝ) * ((ε l : ℤ) : ℝ) := by
        rw [mul_sum]
        have hterm (l : ι) :
            b k * ((ε k : ℤ) : ℝ) * (b l * ((ε l : ℤ) : ℝ)) =
              (if l = k then b k ^ 2 else 0) +
                if k = l then 0 else b k * b l * ((ε k : ℤ) : ℝ) * ((ε l : ℤ) : ℝ) := by
          by_cases hkl : k = l
          · rw [hkl]
            have hsq := unit_int_cast_mul_self (ε l)
            simp only [↓reduceIte, add_zero]
            linear_combination b l ^ 2 * hsq
          · simp [hkl, Ne.symm hkl]; ring
        rw [sum_congr rfl fun l _ ↦ hterm l, sum_add_distrib, Fintype.sum_ite_eq']
      simp_rw [hrow, sum_add_distrib]
    dsimp [L]
    rw [mul_pow, hdiag_split]
    ring
  have hprod (ε : ι → ℤˣ) :
      homogQuadChaos A ε ^ 2 * L ε ^ 2 =
        4 * (∑ k, b k ^ 2) * homogQuadChaos A ε ^ 2 +
          4 * ∑ k, ∑ l,
            if k = l then 0 else
              b k * b l * (((ε k : ℤ) : ℝ) * ((ε l : ℤ) : ℝ) * homogQuadChaos A ε ^ 2) := by
    rw [hLsq ε, mul_add]
    congr 1
    · ring
    · rw [mul_left_comm (homogQuadChaos A ε ^ 2) 4 _, mul_sum]
      congr 1
      refine sum_congr rfl fun k _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun l _ ↦ ?_
      by_cases hkl : k = l <;> simp [hkl]; ring
  change (𝔼 ε : ι → ℤˣ, homogQuadChaos A ε ^ 2 * L ε ^ 2) = _
  simp_rw [hprod, expect_add_distrib, ← mul_expect]
  have hX2 : (𝔼 ε : ι → ℤˣ, homogQuadChaos A ε ^ 2) = 2 * (A * A).trace :=
    expect_homogQuadChaos_sq_eq_two_mul_trace_of_isSymm hSymm hDiag
  have hcross :
      (𝔼 ε : ι → ℤˣ, ∑ k, ∑ l,
        if k = l then 0 else
          b k * b l * (((ε k : ℤ) : ℝ) * ((ε l : ℤ) : ℝ) * homogQuadChaos A ε ^ 2)) =
        8 * ((∑ k, ∑ l, b k * b l * (A * A) k l) - ∑ k, b k ^ 2 * (A * A) k k) := by
    rw [expect_sum_comm]
    calc ∑ k, 𝔼 ε : ι → ℤˣ, ∑ l,
          (if k = l then 0 else
            b k * b l * (((ε k : ℤ) : ℝ) * ((ε l : ℤ) : ℝ) * homogQuadChaos A ε ^ 2))
        = ∑ k, ∑ l, if k = l then 0 else b k * b l * (8 * (A * A) k l) := by
          refine sum_congr rfl fun k _ ↦ ?_
          rw [expect_sum_comm]
          refine sum_congr rfl fun l _ ↦ ?_
          by_cases hkl : k = l
          · simp [hkl]
          · simp only [hkl, ↓reduceIte, ← mul_expect]
            rw [expect_mul_homogQuadChaos_sq_of_isSymm hSymm hDiag hkl]
      _ = 8 * ((∑ k, ∑ l, b k * b l * (A * A) k l) - ∑ k, b k ^ 2 * (A * A) k k) := by
          have hsub (k l : ι) :
              (if k = l then 0 else b k * b l * (8 * (A * A) k l)) =
                b k * b l * (8 * (A * A) k l) -
                  if l = k then b k ^ 2 * (8 * (A * A) k k) else 0 := by
            by_cases hkl : k = l
            · rw [hkl]; simp; ring
            · simp [hkl, Ne.symm hkl]
          rw [sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ hsub k l]
          simp_rw [sum_sub_distrib, Fintype.sum_ite_eq']
          rw [mul_sub, mul_sum]
          congr 1
          · refine sum_congr rfl fun k _ ↦ ?_
            rw [mul_sum]
            refine sum_congr rfl fun l _ ↦ by ring
          · rw [mul_sum]
            refine sum_congr rfl fun k _ ↦ by ring
  rw [hX2, hcross]
  ring

private lemma expect_homogQuadChaos_pow_four_fin :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      A.IsSymm → (∀ i, A i i = 0) →
      (𝔼 η : Fin n → ℤˣ, homogQuadChaos A η ^ 4) =
        12 * (A * A).trace ^ 2 + 48 * (A * A * A * A).trace -
          96 * (∑ i, (A * A) i i ^ 2) + 32 * ∑ i, ∑ j, A i j ^ 4
  | 0, A, _, _ => by
    simp [homogQuadChaos_def]
  | n + 1, A, hSymm, hDiag => by
    let A' : Matrix (Fin n) (Fin n) ℝ := A.submatrix Fin.succ Fin.succ
    have hSymm' : A'.IsSymm := hSymm.submatrix Fin.succ
    have hDiag' : ∀ i : Fin n, A' i i = 0 := fun i ↦ hDiag i.succ
    let b : Fin n → ℝ := fun j ↦ A 0 j.succ
    let X : (Fin n → ℤˣ) → ℝ := fun ε ↦ homogQuadChaos A' ε
    let L : (Fin n → ℤˣ) → ℝ := fun ε ↦ 2 * ∑ j : Fin n, b j * ((ε j : ℤ) : ℝ)
    have hcons (ε₀ : ℤˣ) (ε : Fin n → ℤˣ) :
        homogQuadChaos A (Fin.cons ε₀ ε) = X ε + ((ε₀ : ℤ) : ℝ) * L ε :=
      homogQuadChaos_fin_cons A hSymm hDiag ε₀ ε
    rw [expect_fin_cons]
    have havg (ε : Fin n → ℤˣ) :
        (homogQuadChaos A (Fin.cons 1 ε) ^ 4 + homogQuadChaos A (Fin.cons (-1) ε) ^ 4) / 2 =
          X ε ^ 4 + 6 * (X ε ^ 2 * L ε ^ 2) + L ε ^ 4 := by
      rw [hcons 1 ε, hcons (-1) ε]
      norm_num; ring
    rw [expect_congr rfl fun ε _ ↦ havg ε, expect_add_distrib, expect_add_distrib, ← mul_expect]
    have hX4 :
        (𝔼 ε : Fin n → ℤˣ, X ε ^ 4) =
          12 * (A' * A').trace ^ 2 + 48 * (A' * A' * A' * A').trace -
            96 * (∑ i, (A' * A') i i ^ 2) + 32 * ∑ i, ∑ j, A' i j ^ 4 :=
      expect_homogQuadChaos_pow_four_fin n A' hSymm' hDiag'
    have hL4 :
        (𝔼 ε : Fin n → ℤˣ, L ε ^ 4) =
          48 * (∑ k : Fin n, b k ^ 2) ^ 2 - 32 * ∑ k : Fin n, b k ^ 4 := by
      have h4' :
          (𝔼 ε : Fin n → ℤˣ, (∑ j : Fin n, b j * ((ε j : ℤ) : ℝ)) ^ 4) =
            3 * (∑ k : Fin n, b k ^ 2) ^ 2 - 2 * ∑ k : Fin n, b k ^ 4 := by
        simpa [mul_comm] using expect_sum_units_smul_pow_four b
      have hLpow (ε : Fin n → ℤˣ) :
          L ε ^ 4 = 16 * (∑ j : Fin n, b j * ((ε j : ℤ) : ℝ)) ^ 4 := by
        dsimp [L]; ring
      simp_rw [hLpow, ← mul_expect, h4']
      ring
    have hXL := expect_homogQuadChaos_sq_mul_linear_sq hSymm' hDiag' b
    have htr2 : (A * A).trace = 2 * (∑ k : Fin n, b k ^ 2) + (A' * A').trace :=
      trace_mul_self_fin_succ A hSymm hDiag
    have hdiag_sq :
        (∑ i : Fin (n + 1), (A * A) i i ^ 2) =
          (∑ k : Fin n, b k ^ 2) ^ 2 + (∑ k : Fin n, b k ^ 4) +
            2 * (∑ k : Fin n, b k ^ 2 * (A' * A') k k) + ∑ i : Fin n, (A' * A') i i ^ 2 := by
      have hm := mul_self_diag_fin_succ A hSymm hDiag
      rw [Fin.sum_univ_succ, hm.1]
      have hstep (i : Fin n) :
          (A * A) i.succ i.succ ^ 2 =
            b i ^ 4 + 2 * (b i ^ 2 * (A' * A') i i) + (A' * A') i i ^ 2 := by
        rw [hm.2 i]; ring
      rw [sum_congr rfl fun i _ ↦ hstep i]
      simp_rw [sum_add_distrib, ← mul_sum]
      dsimp only [b]
      ring
    have htr4 := trace_pow_four_fin_succ A hSymm hDiag
    have h4sum :
        (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), A i j ^ 4) =
          2 * (∑ k : Fin n, b k ^ 4) + ∑ i : Fin n, ∑ j : Fin n, A' i j ^ 4 := by
      rw [Fin.sum_univ_succ]
      simp_rw [Fin.sum_univ_succ]
      rw [hDiag 0, zero_pow (by norm_num : 4 ≠ 0), zero_add]
      have hsym (i : Fin n) : A i.succ 0 = b i := hSymm.apply 0 i.succ
      simp_rw [hsym, sum_add_distrib]
      dsimp [A', b]
      ring
    change (𝔼 ε : Fin n → ℤˣ, X ε ^ 4) +
        6 * 𝔼 ε : Fin n → ℤˣ, homogQuadChaos A' ε ^ 2 *
          (2 * ∑ j : Fin n, b j * ((ε j : ℤ) : ℝ)) ^ 2 +
        𝔼 ε : Fin n → ℤˣ, L ε ^ 4 = _
    rw [hX4, hXL, hL4, htr2, hdiag_sq, htr4, h4sum]
    ring

/-- **Exact fourth-moment identity for symmetric zero-diagonal matrices.** If `A : Matrix ι ι ℝ`
satisfies `A.IsSymm` and `∀ i, A i i = 0`, then
`𝔼 η, homogQuadChaos A η ^ 4 = 12 * (A * A).trace ^ 2 + 48 * (A * A * A * A).trace -
96 * ∑ i, (A * A) i i ^ 2 + 32 * ∑ i, ∑ j, A i j ^ 4`. -/
theorem expect_homogQuadChaos_pow_four_eq {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (hDiag : ∀ i, A i i = 0) :
    (𝔼 η : ι → ℤˣ, homogQuadChaos A η ^ 4) =
      12 * (A * A).trace ^ 2 + 48 * (A * A * A * A).trace -
        96 * (∑ i, (A * A) i i ^ 2) + 32 * ∑ i, ∑ j, A i j ^ 4 := by
  let e := Fintype.equivFin ι
  let B : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ := A.submatrix e.symm e.symm
  rw [← expect_homogQuadChaos_comp_equiv e.symm A (fun x ↦ x ^ 4)]
  rw [expect_homogQuadChaos_pow_four_fin (Fintype.card ι) B (hSymm.submatrix e.symm)
    (fun i ↦ hDiag (e.symm i))]
  have hmul (i j : Fin (Fintype.card ι)) : (B * B) i j = (A * A) (e.symm i) (e.symm j) := by
    simp only [B, Matrix.mul_apply, Matrix.submatrix_apply]
    exact e.symm.sum_comp fun k ↦ A (e.symm i) k * A k (e.symm j)
  have hmul4 (i j : Fin (Fintype.card ι)) :
      (B * B * B * B) i j = (A * A * A * A) (e.symm i) (e.symm j) := by
    have h2 : B * B = (A * A).submatrix e.symm e.symm := by ext r s; exact hmul r s
    rw [show B * B * B * B = (B * B) * (B * B) by simp [Matrix.mul_assoc],
      show A * A * A * A = (A * A) * (A * A) by simp [Matrix.mul_assoc], h2]
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    exact e.symm.sum_comp fun k ↦ (A * A) (e.symm i) k * (A * A) k (e.symm j)
  have htr2 : (B * B).trace = (A * A).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, hmul]
    exact e.symm.sum_comp fun i ↦ (A * A) i i
  have htr4 : (B * B * B * B).trace = (A * A * A * A).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, hmul4]
    exact e.symm.sum_comp fun i ↦ (A * A * A * A) i i
  have hdiag_sq : (∑ i, (B * B) i i ^ 2) = ∑ i, (A * A) i i ^ 2 := by
    simp_rw [hmul]
    exact e.symm.sum_comp fun i ↦ (A * A) i i ^ 2
  have h4sum : (∑ i, ∑ j, B i j ^ 4) = ∑ i, ∑ j, A i j ^ 4 :=
    Fintype.sum_equiv e.symm _ _ fun i ↦ Fintype.sum_equiv e.symm _ _ fun j ↦ rfl
  rw [htr2, htr4, hdiag_sq, h4sum]

end ExactMoments

/-! ### Section 3: Sharp fourth-moment hypercontractivity and the `K₈` counterexample -/

section FourthMomentBound

section MatrixTraceBounds

variable {ι : Type*} [Fintype ι]

/-- Entrywise Cauchy--Schwarz trace bound: for every symmetric matrix `A : Matrix ι ι ℝ`,
`(A * A * A * A).trace ≤ (A * A).trace ^ 2`. -/
theorem trace_pow_four_le_trace_sq_sq_of_isSymm {A : Matrix ι ι ℝ} (hSymm : A.IsSymm) :
    (A * A * A * A).trace ≤ (A * A).trace ^ 2 := by
  rw [trace_pow_four_eq_sum_sq_mul_self hSymm]
  have hcs (i j : ι) : (A * A) i j ^ 2 ≤ (A * A) i i * (A * A) j j := by
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset ι) (fun k ↦ A i k) (fun k ↦ A k j)
    have hleft : (∑ k : ι, A i k * A k j) ^ 2 = (A * A) i j ^ 2 := by
      rw [Matrix.mul_apply]
    have h1 : (∑ k : ι, A i k ^ 2) = (A * A) i i := by
      rw [Matrix.mul_apply]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [hSymm.apply i k, sq]
    have h2 : (∑ k : ι, A k j ^ 2) = (A * A) j j := by
      rw [Matrix.mul_apply]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [hSymm.apply j k, sq]
    rwa [hleft, h1, h2] at h
  calc ∑ i, ∑ j, (A * A) i j ^ 2
      ≤ ∑ i, ∑ j, (A * A) i i * (A * A) j j :=
        sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ hcs i j
    _ = (A * A).trace ^ 2 := by
        rw [Matrix.trace, sq, sum_mul]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.diag_apply, mul_sum]
        rfl

/-- Row-wise `ℓ⁴ ≤ ℓ²²` bound: for every symmetric matrix `A : Matrix ι ι ℝ`,
`∑ i, ∑ j, A i j ^ 4 ≤ ∑ i, (A * A) i i ^ 2`. -/
theorem sum_pow_four_le_sum_mul_self_diag_sq_of_isSymm {A : Matrix ι ι ℝ} (hSymm : A.IsSymm) :
    ∑ i, ∑ j, A i j ^ 4 ≤ ∑ i, (A * A) i i ^ 2 := by
  refine sum_le_sum fun i _ ↦ ?_
  have hdiag : (A * A) i i = ∑ j : ι, A i j ^ 2 := by
    rw [Matrix.mul_apply]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [hSymm.apply i j, sq]
  rw [hdiag, sq, sum_mul]
  refine sum_le_sum fun j _ ↦ ?_
  calc A i j ^ 4 = A i j ^ 2 * A i j ^ 2 := by ring
    _ ≤ A i j ^ 2 * ∑ k : ι, A i k ^ 2 :=
        mul_le_mul_of_nonneg_left
          (single_le_sum (fun k _ ↦ sq_nonneg (A i k)) (mem_univ j)) (sq_nonneg _)

end MatrixTraceBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Symmetric fourth-moment hypercontractivity for `homogQuadChaos`.** If `A : Matrix ι ι ℝ` is
symmetric and zero-diagonal, then `𝔼 η, homogQuadChaos A η ^ 4 ≤ 60 * (A * A).trace ^ 2`. -/
theorem expect_homogQuadChaos_pow_four_le_of_isSymm {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (hDiag : ∀ i, A i i = 0) :
    (𝔼 η : ι → ℤˣ, homogQuadChaos A η ^ 4) ≤ 60 * (A * A).trace ^ 2 := by
  rw [expect_homogQuadChaos_pow_four_eq hSymm hDiag]
  have htr4 := trace_pow_four_le_trace_sq_sq_of_isSymm hSymm
  have h4sum := sum_pow_four_le_sum_mul_self_diag_sq_of_isSymm hSymm
  have hnn : 0 ≤ ∑ i : ι, (A * A) i i ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- **Sharp universal fourth-moment hypercontractivity for `homogQuadChaos`.** For EVERY matrix
`B : Matrix ι ι ℝ`,
`𝔼 η, homogQuadChaos B η ^ 4 ≤ 15 * (𝔼 η, homogQuadChaos B η ^ 2) ^ 2`. -/
theorem expect_homogQuadChaos_pow_four_le (B : Matrix ι ι ℝ) :
    (𝔼 η : ι → ℤˣ, homogQuadChaos B η ^ 4) ≤
      15 * (𝔼 η : ι → ℤˣ, homogQuadChaos B η ^ 2) ^ 2 := by
  let S : Matrix ι ι ℝ := ((2 : ℝ)⁻¹ • (B + Bᵀ)).offDiagPart
  have hS_eq (η : ι → ℤˣ) : homogQuadChaos S η = homogQuadChaos B η := by
    dsimp [S]
    rw [homogQuadChaos_offDiagPart, homogQuadChaos_symmetrize]
  have hS_symm : S.IsSymm := isSymm_symmetrize_offDiagPart B
  have hS_diag (i : ι) : S i i = 0 := Matrix.offDiagPart_apply_diag _ i
  simp_rw [← hS_eq]
  rw [expect_homogQuadChaos_sq_eq_two_mul_trace_of_isSymm hS_symm hS_diag]
  calc (𝔼 η : ι → ℤˣ, homogQuadChaos S η ^ 4)
      ≤ 60 * (S * S).trace ^ 2 := expect_homogQuadChaos_pow_four_le_of_isSymm hS_symm hS_diag
    _ = 15 * (2 * (S * S).trace) ^ 2 := by ring

/-- **`K₈` counterexample refuting Chrétien--Darses `9` / `1 / 9`.** Evaluating the `8 × 8`
complete-graph adjacency matrix `K₈` via the exact `tr(A^4)` formula in `O(1)` arithmetic yields
`𝔼 X^2 = 112`, `𝔼 X^4 = 117376`, ratio `131 / 14 > 9`, and `9 * (𝔼 X^2)^2 < 𝔼 X^4`. -/
theorem expect_homogQuadChaos_K8_moments :
    let K₈ : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    (𝔼 η : Fin 8 → ℤˣ, homogQuadChaos K₈ η ^ 2) = 112 ∧
      (𝔼 η : Fin 8 → ℤˣ, homogQuadChaos K₈ η ^ 4) = 117376 ∧
      (𝔼 η : Fin 8 → ℤˣ, homogQuadChaos K₈ η ^ 4) =
        (131 / 14 : ℝ) * (𝔼 η : Fin 8 → ℤˣ, homogQuadChaos K₈ η ^ 2) ^ 2 ∧
      9 * (𝔼 η : Fin 8 → ℤˣ, homogQuadChaos K₈ η ^ 2) ^ 2 <
        𝔼 η : Fin 8 → ℤˣ, homogQuadChaos K₈ η ^ 4 := by
  intro K₈
  have hSymm : K₈.IsSymm := by
    ext i j
    simp [K₈, eq_comm]
  have hDiag (i : Fin 8) : K₈ i i = 0 := by simp [K₈]
  have hsq_entry (i j : Fin 8) :
      (K₈ * K₈) i j = if i = j then 7 else 6 := by
    rw [Matrix.mul_apply]
    by_cases hij : i = j
    · subst hij
      have hterm (k : Fin 8) : K₈ i k * K₈ k i = 1 - if k = i then (1 : ℝ) else 0 := by
        by_cases hki : k = i <;> simp [K₈, hki, Ne.symm]
      simp_rw [hterm, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, Fintype.sum_ite_eq']
      norm_num
    · have hterm (k : Fin 8) :
          K₈ i k * K₈ k j =
            1 - (if k = i then (1 : ℝ) else 0) - if k = j then (1 : ℝ) else 0 := by
        by_cases hki : k = i
        · rw [hki]; simp [K₈, hij]
        · by_cases hkj : k = j
          · rw [hkj]; simp [K₈, hij, Ne.symm hij]
          · simp [K₈, hki, hkj, Ne.symm hki]
      simp_rw [hterm, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, Fintype.sum_ite_eq']
      simp only [hij, ↓reduceIte]
      norm_num
  have htr2 : (K₈ * K₈).trace = 56 := by
    simp [Matrix.trace, hsq_entry]
    norm_num
  have hdiag_sq : (∑ i : Fin 8, (K₈ * K₈) i i ^ 2) = 392 := by
    simp [hsq_entry]
    norm_num
  have htr4 : (K₈ * K₈ * K₈ * K₈).trace = 2408 := by
    rw [trace_pow_four_eq_sum_sq_mul_self hSymm]
    have hrow (i : Fin 8) : (∑ j : Fin 8, (K₈ * K₈) i j ^ 2) = 301 := by
      have hterm (j : Fin 8) :
          (K₈ * K₈) i j ^ 2 = 36 + if j = i then (13 : ℝ) else 0 := by
        by_cases hji : j = i
        · subst hji; simp [hsq_entry]; norm_num
        · simp [hsq_entry, hji, Ne.symm hji]; norm_num
      simp_rw [hterm, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        Fintype.sum_ite_eq']
      norm_num
    simp_rw [hrow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have h4sum : (∑ i : Fin 8, ∑ j : Fin 8, K₈ i j ^ 4) = 56 := by
    have hrow (i : Fin 8) : (∑ j : Fin 8, K₈ i j ^ 4) = 7 := by
      have hterm (j : Fin 8) : K₈ i j ^ 4 = 1 - if j = i then (1 : ℝ) else 0 := by
        by_cases hji : j = i
        · rw [hji]; simp [K₈]
        · simp [K₈, hji, Ne.symm hji]
      simp_rw [hterm, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, Fintype.sum_ite_eq']
      norm_num
    simp_rw [hrow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hE2 : (𝔼 η : Fin 8 → ℤˣ, homogQuadChaos K₈ η ^ 2) = 112 := by
    rw [expect_homogQuadChaos_sq_eq_two_mul_trace_of_isSymm hSymm hDiag, htr2]
    norm_num
  have hE4 : (𝔼 η : Fin 8 → ℤˣ, homogQuadChaos K₈ η ^ 4) = 117376 := by
    rw [expect_homogQuadChaos_pow_four_eq hSymm hDiag, htr2, htr4, hdiag_sq, h4sum]
    norm_num
  refine ⟨hE2, hE4, ?_, ?_⟩ <;> rw [hE2, hE4] <;> norm_num

end FourthMomentBound

/-! ### Section 4: One-sided quartic Paley--Zygmund tail and Hahn--Banach decoupling -/

section OneSidedPaleyZygmund

private lemma quarticMinorant_nonpos_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    (2 / 15 : ℝ) * x + (1 / 15 : ℝ) * x ^ 2 - (1 / 405 : ℝ) * x ^ 4 ≤ 0 := by
  let y : ℝ := -x
  have hy : 0 ≤ y := neg_nonneg.2 hx
  have hid :
      (2 / 15 : ℝ) * x + (1 / 15 : ℝ) * x ^ 2 - (1 / 405 : ℝ) * x ^ 4 =
        -(y / 405 * (y - 3) ^ 2 * (y + 6)) := by
    dsimp [y]; ring
  rw [hid]
  have hprod : 0 ≤ y / 405 * (y - 3) ^ 2 * (y + 6) := by positivity
  linarith

private lemma quarticMinorant_le_one (x : ℝ) :
    (2 / 15 : ℝ) * x + (1 / 15 : ℝ) * x ^ 2 - (1 / 405 : ℝ) * x ^ 4 ≤ 1 := by
  have hid :
      1 - ((2 / 15 : ℝ) * x + (1 / 15 : ℝ) * x ^ 2 - (1 / 405 : ℝ) * x ^ 4) =
        (1 / 5 : ℝ) *
          (((x / 3) ^ 2 - 11 / 6) ^ 2 + (2 / 3 : ℝ) * (x / 3 - 3 / 2) ^ 2 + 5 / 36) := by
    ring
  rw [← sub_nonneg, hid]
  positivity

private lemma quarticMinorant_le_indicator_pos (x : ℝ) :
    (2 / 15 : ℝ) * x + (1 / 15 : ℝ) * x ^ 2 - (1 / 405 : ℝ) * x ^ 4 ≤
      if 0 < x then (1 : ℝ) else 0 := by
  split_ifs with hx
  · exact quarticMinorant_le_one x
  · exact quarticMinorant_nonpos_of_nonpos (not_lt.1 hx)

/-- **One-sided quartic Paley--Zygmund lower tail bound (strict positivity, positive variance).**
If `X : Ω → ℝ` on a finite type satisfies `𝔼 X = 0`, `0 < 𝔼 X ^ 2`, and
`𝔼 X ^ 4 ≤ 15 * (𝔼 X ^ 2) ^ 2`, then `4 / 135 ≤ 𝔼 ω, if 0 < X ω then 1 else 0`. -/
theorem expect_indicator_pos_ge_of_centered_pow_four_le {Ω : Type*} [Fintype Ω]
    (X : Ω → ℝ) (hmean : (𝔼 ω, X ω) = 0) (hpos : 0 < 𝔼 ω, X ω ^ 2)
    (hL4 : (𝔼 ω, X ω ^ 4) ≤ 15 * (𝔼 ω, X ω ^ 2) ^ 2) :
    (4 : ℝ) / 135 ≤ 𝔼 ω, if 0 < X ω then (1 : ℝ) else 0 := by
  let σ : ℝ := Real.sqrt (𝔼 ω, X ω ^ 2)
  have hσ_pos : 0 < σ := Real.sqrt_pos.2 hpos
  have hσ_sq : σ ^ 2 = 𝔼 ω, X ω ^ 2 := Real.sq_sqrt hpos.le
  have hσ_pow4 : σ ^ 4 = (𝔼 ω, X ω ^ 2) ^ 2 := by rw [← hσ_sq]; ring
  let Y : Ω → ℝ := fun ω ↦ X ω / σ
  have hY1 : (𝔼 ω, Y ω) = 0 := by
    simp only [Y, div_eq_inv_mul, ← mul_expect, hmean, mul_zero]
  have hY2 : (𝔼 ω, Y ω ^ 2) = 1 := by
    have hsq (ω : Ω) : Y ω ^ 2 = (𝔼 ω', X ω' ^ 2)⁻¹ * X ω ^ 2 := by
      dsimp [Y]; rw [div_pow, hσ_sq, div_eq_inv_mul]
    simp_rw [hsq, ← mul_expect]
    exact inv_mul_cancel₀ hpos.ne'
  have hY4 : (𝔼 ω, Y ω ^ 4) ≤ 15 := by
    have h4 (ω : Ω) : Y ω ^ 4 = ((𝔼 ω', X ω' ^ 2) ^ 2)⁻¹ * X ω ^ 4 := by
      dsimp [Y]; rw [div_pow, hσ_pow4, div_eq_inv_mul]
    have heq : (𝔼 ω, Y ω ^ 4) = (𝔼 ω, X ω ^ 4) / (𝔼 ω, X ω ^ 2) ^ 2 := by
      simp_rw [h4, ← mul_expect, div_eq_inv_mul]
    rw [heq, div_le_iff₀ (sq_pos_of_pos hpos)]
    exact hL4
  have hpoint (ω : Ω) :
      (2 / 15 : ℝ) * Y ω + (1 / 15 : ℝ) * Y ω ^ 2 - (1 / 405 : ℝ) * Y ω ^ 4 ≤
        if 0 < X ω then (1 : ℝ) else 0 := by
    have hiff : 0 < Y ω ↔ 0 < X ω := div_pos_iff_of_pos_right hσ_pos
    simpa only [hiff] using quarticMinorant_le_indicator_pos (Y ω)
  have hexp := expect_le_expect (s := (univ : Finset Ω)) fun ω _ ↦ hpoint ω
  rw [expect_sub_distrib, expect_add_distrib, ← mul_expect, ← mul_expect, ← mul_expect,
    hY1, hY2] at hexp
  linarith

/-- **One-sided quartic Paley--Zygmund lower tail bound (nonnegativity, arbitrary variance).**
If `X : Ω → ℝ` on a nonempty finite type satisfies `𝔼 X = 0` and `𝔼 X ^ 4 ≤ 15 * (𝔼 X ^ 2) ^ 2`,
then `4 / 135 ≤ 𝔼 ω, if 0 ≤ X ω then 1 else 0`. -/
theorem expect_indicator_nonneg_ge_of_centered_pow_four_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (X : Ω → ℝ) (hmean : (𝔼 ω, X ω) = 0)
    (hL4 : (𝔼 ω, X ω ^ 4) ≤ 15 * (𝔼 ω, X ω ^ 2) ^ 2) :
    (4 : ℝ) / 135 ≤ 𝔼 ω, if 0 ≤ X ω then (1 : ℝ) else 0 := by
  have hnn : 0 ≤ 𝔼 ω, X ω ^ 2 := expect_nonneg fun _ _ ↦ sq_nonneg _
  rcases hnn.eq_or_lt with hzero | hpos
  · have hsum0 : ∑ ω : Ω, X ω ^ 2 = 0 := by
      have hcard_ne : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      have h := hzero.symm
      rw [Fintype.expect_eq_sum_div_card, div_eq_zero_iff] at h
      exact h.resolve_right hcard_ne
    have hX0 (ω : Ω) : X ω = 0 := by
      have hsq : X ω ^ 2 = 0 :=
        (sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).1 hsum0 ω (mem_univ ω)
      exact sq_eq_zero_iff.1 hsq
    have hind : (𝔼 ω, if 0 ≤ X ω then (1 : ℝ) else 0) = 1 := by
      have hconst (ω : Ω) : (if 0 ≤ X ω then (1 : ℝ) else 0) = (1 : ℝ) := by simp [hX0 ω]
      simp_rw [hconst, expect_const univ_nonempty]
    linarith
  · have hstrict := expect_indicator_pos_ge_of_centered_pow_four_le X hmean hpos hL4
    have hmono :
        (𝔼 ω, if 0 < X ω then (1 : ℝ) else 0) ≤ 𝔼 ω, if 0 ≤ X ω then (1 : ℝ) else 0 := by
      refine expect_le_expect fun ω _ ↦ ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd h1.le h2
      · norm_num
      · exact le_rfl
    exact hstrict.trans hmono

/-- **Unconditional one-sided lower tail bound (`4 / 135`) for `homogQuadChaos`.** For every matrix
`B : Matrix ι ι ℝ`, `4 / 135 ≤ 𝔼 η, if 0 ≤ homogQuadChaos B η then 1 else 0`. -/
theorem expect_indicator_nonneg_homogQuadChaos_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) :
    (4 : ℝ) / 135 ≤
      𝔼 η : ι → ℤˣ, if 0 ≤ homogQuadChaos B η then (1 : ℝ) else 0 :=
  expect_indicator_nonneg_ge_of_centered_pow_four_le (homogQuadChaos B)
    (expect_homogQuadChaos_eq_zero B) (expect_homogQuadChaos_pow_four_le B)

/-- **Unconditional `1 / 36` one-sided lower tail bound for `homogQuadChaos`.** -/
theorem expect_indicator_nonneg_homogQuadChaos_ge_one_div_thirtySix {ι : Type*} [Fintype ι]
    [DecidableEq ι] (B : Matrix ι ι ℝ) :
    (1 : ℝ) / 36 ≤
      𝔼 η : ι → ℤˣ, if 0 ≤ homogQuadChaos B η then (1 : ℝ) else 0 :=
  (by norm_num : (1 : ℝ) / 36 ≤ 4 / 135).trans (expect_indicator_nonneg_homogQuadChaos_ge B)

/-- **Two-sided quartic Paley--Zygmund lower tail bound for `homogQuadChaos`.** If `0 < c₀`,
`θ ∈ [0, 1)`, and `c₀ ^ 2 ≤ 𝔼 η, homogQuadChaos B η ^ 2`, then
`(1 - θ ^ 2) ^ 2 / 15 ≤ 𝔼 η, if θ * c₀ < |homogQuadChaos B η| then 1 else 0`. -/
theorem expect_indicator_abs_homogQuadChaos_gt_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) {c₀ θ : ℝ} (hc₀ : 0 < c₀) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hL2 : c₀ ^ 2 ≤ 𝔼 η : ι → ℤˣ, homogQuadChaos B η ^ 2) :
    (1 - θ ^ 2) ^ 2 / 15 ≤
      𝔼 η : ι → ℤˣ, if θ * c₀ < |homogQuadChaos B η| then (1 : ℝ) else 0 :=
  expect_indicator_abs_gt_ge_of_expect_pow_four_le (homogQuadChaos B) hc₀
    (by norm_num : (0 : ℝ) < 15) hθ₀ hθ₁ hL2 (expect_homogQuadChaos_pow_four_le B)

/-- **Sharp (`4 / 135`) Hahn--Banach sign decoupling for homogeneous degree-two sums in real
normed spaces.** For any real seminormed space `E`, finite index type `ι`, and family
`v : ι → ι → E`, setting `M := ∑ i, ∑ j, if i = j then 0 else v i j` and
`Z η := ∑ i, ∑ j, if i = j then 0 else (1 - (η i : ℝ) * (η j : ℝ)) • v i j`, one has
unconditionally `4 / 135 ≤ 𝔼 η, if ‖M‖ ≤ ‖Z η‖ then 1 else 0`. -/
theorem expect_norm_sub_homogQuad_ge_four_div_135 {E ι : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι] (v : ι → ι → E) :
    (4 : ℝ) / 135 ≤
      𝔼 η : ι → ℤˣ,
        if ‖∑ i, ∑ j, if i = j then (0 : E) else v i j‖ ≤
            ‖∑ i, ∑ j, if i = j then (0 : E) else
              (1 - ((η i : ℤ) : ℝ) * ((η j : ℤ) : ℝ)) • v i j‖ then
          (1 : ℝ)
        else 0 := by
  let M : E := ∑ i, ∑ j, if i = j then (0 : E) else v i j
  let Z : (ι → ℤˣ) → E :=
    fun η ↦ ∑ i, ∑ j, if i = j then (0 : E) else
      (1 - ((η i : ℤ) : ℝ) * ((η j : ℤ) : ℝ)) • v i j
  obtain ⟨φ, hφ_norm, hφ_eval⟩ := exists_dual_vector'' ℝ M
  have hφM : φ M = ‖M‖ := by simpa using hφ_eval
  let B : Matrix ι ι ℝ := Matrix.of fun i j ↦ φ (v i j)
  have hφZ (η : ι → ℤˣ) : φ (Z η) = ‖M‖ + homogQuadChaos (-B) η := by
    have hZ_eq :
        φ (Z η) = ∑ i, ∑ j, if i = j then (0 : ℝ) else
          φ (v i j) - φ (v i j) * ((η i : ℤ) : ℝ) * ((η j : ℤ) : ℝ) := by
      dsimp [Z]
      rw [map_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceIte, map_smul, smul_eq_mul]
        ring
    have hM_eq : ‖M‖ = ∑ i, ∑ j, if i = j then (0 : ℝ) else φ (v i j) := by
      rw [← hφM]
      dsimp [M]
      rw [map_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j <;> simp [hij]
    have hchaos :
        homogQuadChaos (-B) η =
          ∑ i, ∑ j, if i = j then (0 : ℝ) else
            -(φ (v i j) * ((η i : ℤ) : ℝ) * ((η j : ℤ) : ℝ)) := by
      rw [homogQuadChaos_neg, homogQuadChaos_eq_sum_ite, ← sum_neg_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j <;> simp [hij, B]
    rw [hZ_eq, hM_eq, hchaos, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j <;> simp [hij]; ring
  have hmono :
      (𝔼 η : ι → ℤˣ, if 0 ≤ homogQuadChaos (-B) η then (1 : ℝ) else 0) ≤
        𝔼 η : ι → ℤˣ, if ‖M‖ ≤ ‖Z η‖ then (1 : ℝ) else 0 := by
    refine expect_le_expect fun η _ ↦ ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      apply h2
      have hle : ‖M‖ ≤ φ (Z η) := by
        rw [hφZ η]
        linarith
      have hdual : φ (Z η) ≤ ‖Z η‖ := by
        calc φ (Z η) ≤ |φ (Z η)| := le_abs_self _
          _ = ‖φ (Z η)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖φ‖ * ‖Z η‖ := φ.le_opNorm (Z η)
          _ ≤ 1 * ‖Z η‖ := mul_le_mul_of_nonneg_right hφ_norm (norm_nonneg _)
          _ = ‖Z η‖ := one_mul _
      exact hle.trans hdual
    · norm_num
    · exact le_rfl
  exact (expect_indicator_nonneg_homogQuadChaos_ge (-B)).trans hmono

/-- **Hahn--Banach sign decoupling (`1 / 36`) for homogeneous degree-two sums in real normed
spaces.** For any real seminormed space `E`, finite index type `ι`, and family `v : ι → ι → E`,
setting `M := ∑ i, ∑ j, if i = j then 0 else v i j` and
`Z η := ∑ i, ∑ j, if i = j then 0 else (1 - (η i : ℝ) * (η j : ℝ)) • v i j`, one has
unconditionally `(1 : ℝ) / 36 ≤ 𝔼 η, if ‖M‖ ≤ ‖Z η‖ then 1 else 0`. -/
theorem expect_norm_sub_homogQuad_ge {E ι : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] (v : ι → ι → E) :
    (1 : ℝ) / 36 ≤
      𝔼 η : ι → ℤˣ,
        if ‖∑ i, ∑ j, if i = j then (0 : E) else v i j‖ ≤
            ‖∑ i, ∑ j, if i = j then (0 : E) else
              (1 - ((η i : ℤ) : ℝ) * ((η j : ℤ) : ℝ)) • v i j‖ then
          (1 : ℝ)
        else 0 :=
  (by norm_num : (1 : ℝ) / 36 ≤ 4 / 135).trans (expect_norm_sub_homogQuad_ge_four_div_135 v)

end OneSidedPaleyZygmund

/-! ### Section 5: Concrete `Fin 2` non-vacuity and sharpness witnesses -/

section Witnesses

private lemma expect_fin_two_units (f : (Fin 2 → ℤˣ) → ℝ) :
    (𝔼 η : Fin 2 → ℤˣ, f η) =
      (f ![1, 1] + f ![1, -1] + f ![-1, 1] + f ![-1, -1]) / 4 := by
  rw [expect_fin_cons]
  have hstep (x : ℤˣ) :
      (𝔼 ε : Fin 1 → ℤˣ, f (Fin.cons x ε)) =
        (f (Fin.cons x (Fin.cons 1 Fin.elim0)) +
          f (Fin.cons x (Fin.cons (-1) Fin.elim0))) / 2 := by
    rw [expect_fin_cons]
    have huniq : (univ : Finset (Fin 0 → ℤˣ)) = {Fin.elim0} := by
      ext ε
      simp only [mem_univ, mem_singleton, true_iff]
      funext m
      exact m.elim0
    rw [huniq, Finset.expect_singleton]
  have h1 : ∀ a b : ℤˣ, Fin.cons a (Fin.cons b Fin.elim0) = ![a, b] := by
    intro a b; ext i; fin_cases i <;> rfl
  simp_rw [div_eq_mul_inv, ← expect_mul, expect_add_distrib, hstep, h1]
  ring

/-- **Concrete `Fin 2` non-vacuity witness for `homogQuadChaos`.** On `Fin 2`, the off-diagonal
all-ones matrix `J₂` satisfies `𝔼 X = 0`, `𝔼 X^2 = 4`, `𝔼 X^4 = 16` (strictly below `15 * 4^2`),
and exact sign probability `𝔼 1_{0 ≤ X} = 1 / 2 ≥ 4 / 135 ≥ 1 / 36`. -/
theorem homogQuadChaos_fin_two_moments :
    let J₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    (𝔼 η : Fin 2 → ℤˣ, homogQuadChaos J₂ η) = 0 ∧
      (𝔼 η : Fin 2 → ℤˣ, homogQuadChaos J₂ η ^ 2) = 4 ∧
      (𝔼 η : Fin 2 → ℤˣ, homogQuadChaos J₂ η ^ 4) = 16 ∧
      (𝔼 η : Fin 2 → ℤˣ, if 0 ≤ homogQuadChaos J₂ η then (1 : ℝ) else 0) = 1 / 2 := by
  intro J₂
  have hval (η : Fin 2 → ℤˣ) :
      homogQuadChaos J₂ η = 2 * ((η 0 : ℤ) : ℝ) * ((η 1 : ℤ) : ℝ) := by
    rw [homogQuadChaos_eq_sum_ite, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [J₂]; ring
  refine ⟨expect_homogQuadChaos_eq_zero J₂, ?_, ?_, ?_⟩
  · simp_rw [hval, expect_fin_two_units]
    norm_num
  · simp_rw [hval, expect_fin_two_units]
    norm_num
  · simp_rw [hval, expect_fin_two_units]
    norm_num

/-- **Asymmetric nonzero-diagonal `Fin 2` witness for `homogQuadChaos`.** For the upper-triangular
matrix `B = [[5, 1], [0, -3]]`, `homogQuadChaos B η = (η 0 : ℝ) * (η 1 : ℝ)` ignores diagonal
entries and averages off-diagonal transposes, giving `𝔼 X^2 = 1` and `𝔼 X^4 = 1`. -/
private theorem homogQuadChaos_fin_two_asym_witness :
    let B : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 1 then 1 else if i = j then (if i = 0 then 5 else -3) else 0
    (∀ η : Fin 2 → ℤˣ, homogQuadChaos B η = ((η 0 : ℤ) : ℝ) * ((η 1 : ℤ) : ℝ)) ∧
      (𝔼 η : Fin 2 → ℤˣ, homogQuadChaos B η ^ 2) = 1 ∧
      (𝔼 η : Fin 2 → ℤˣ, homogQuadChaos B η ^ 4) = 1 := by
  intro B
  have hval (η : Fin 2 → ℤˣ) :
      homogQuadChaos B η = ((η 0 : ℤ) : ℝ) * ((η 1 : ℤ) : ℝ) := by
    rw [homogQuadChaos_eq_sum_ite, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [B]
  refine ⟨hval, ?_, ?_⟩
  · simp_rw [hval, expect_fin_two_units]
    norm_num
  · simp_rw [hval, expect_fin_two_units]
    norm_num

/-- **Concrete `Fin 2` non-vacuity and degenerate-boundary witness for Hahn--Banach decoupling.**
In the nontrivial real normed space `ℝ`, the constant family `v _ _ = 1` gives `‖M‖ = 2 > 0` and
exact probability `1 / 2 ≥ 4 / 135 ≥ 1 / 36`, while the skew-symmetric family gives `M = 0` and
exact probability `1 ≥ 4 / 135`. -/
private theorem norm_sub_homogQuad_fin_two_witness :
    let v₁ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let v₀ : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 0 ∧ j = 1 then 1 else -1
    (‖∑ i : Fin 2, ∑ j : Fin 2, if i = j then (0 : ℝ) else v₁ i j‖ = 2 ∧
      (𝔼 η : Fin 2 → ℤˣ,
        if ‖∑ i : Fin 2, ∑ j : Fin 2, if i = j then (0 : ℝ) else v₁ i j‖ ≤
            ‖∑ i : Fin 2, ∑ j : Fin 2, if i = j then (0 : ℝ) else
              (1 - ((η i : ℤ) : ℝ) * ((η j : ℤ) : ℝ)) • v₁ i j‖ then
          (1 : ℝ)
        else 0) = 1 / 2) ∧
    (‖∑ i : Fin 2, ∑ j : Fin 2, if i = j then (0 : ℝ) else v₀ i j‖ = 0 ∧
      (𝔼 η : Fin 2 → ℤˣ,
        if ‖∑ i : Fin 2, ∑ j : Fin 2, if i = j then (0 : ℝ) else v₀ i j‖ ≤
            ‖∑ i : Fin 2, ∑ j : Fin 2, if i = j then (0 : ℝ) else
              (1 - ((η i : ℤ) : ℝ) * ((η j : ℤ) : ℝ)) • v₀ i j‖ then
          (1 : ℝ)
        else 0) = 1) := by
  intro v₁ v₀
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp [v₁, Fin.sum_univ_two]
    norm_num
  · rw [expect_fin_two_units]
    simp [v₁, Fin.sum_univ_two]
    norm_num
  · simp [v₀, Fin.sum_univ_two]
  · rw [expect_fin_two_units]
    simp [v₀, Fin.sum_univ_two]
    norm_num

end Witnesses

end PaperLib.RademacherChaos

end
