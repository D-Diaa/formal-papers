module

public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
public import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic

/-!
# Weight-10 Modular Forms, Bordered Lattice Discriminants, and Dual Weil Operators

Under standard Lean axioms, algebraic foundations for level-$1$ weight-$10$ modular forms,
bordered Noether–Lefschetz
lattice discriminants, and dual Weil operators on canonical `Mathlib` and `TauCeti` carriers:

1. **Level-1 weight-10 modular form $E_4 E_6 = E_{10}$**: `e4MulE6ModularForm`, its
   $q$-expansion coefficients $1, -264, -264\,\sigma_9(n)$, and the rank-$1$ structure of
   $M_{10}(\mathrm{SL}_2(\mathbb{Z}))$.
2. **Bordered lattice discriminants**: `latticePolarizedDiscriminant`, `borderedNLMatrix`,
   `borderedNLDiscriminant` with its general adjugate expansion and hyperbolic-plane formula
   $2(1 - h + d_0 d_1)$, and `k3OrthogonalSignature`.
3. **Dual Weil operators**: `dualWeilRepT` and `dualWeilRepS` via `TauCeti.expCircle` on
   `AddCircle (1 : ℚ)` with subsingleton triviality and sharpness witnesses.

## Main declarations

* `AlgebraicGeometry.e4MulE6ModularForm`,
  `AlgebraicGeometry.e4MulE6ModularForm_qExpansion_coeff_zero`,
  `AlgebraicGeometry.constantCoeff_qExpansion_e4MulE6ModularForm`,
  `AlgebraicGeometry.e4MulE6ModularForm_qExpansion_coeff_one`,
  `AlgebraicGeometry.e4MulE6ModularForm_eq_E_ten`,
  `AlgebraicGeometry.e4MulE6ModularForm_qExpansion_coeff_pos`,
  `AlgebraicGeometry.levelOne_weight_ten_rank_one`,
  `AlgebraicGeometry.exists_smul_e4MulE6ModularForm`,
  `AlgebraicGeometry.eq_coeff_zero_smul_e4MulE6ModularForm`.
* `AlgebraicGeometry.latticePolarizedDiscriminant`, `AlgebraicGeometry.borderedNLMatrix`,
  `AlgebraicGeometry.borderedNLDiscriminant`,
  `AlgebraicGeometry.borderedNLDiscriminant_eq_adjugate`,
  `AlgebraicGeometry.hyperbolicPlaneGram`,
  `AlgebraicGeometry.borderedNLDiscriminant_hyperbolicPlaneGram`,
  `AlgebraicGeometry.k3OrthogonalSignature`, `AlgebraicGeometry.dualWeilRepT`,
  `AlgebraicGeometry.dualWeilRepS`, `AlgebraicGeometry.dualWeilRepT_eq_id_of_subsingleton`,
  `AlgebraicGeometry.dualWeilRepS_eq_id_of_subsingleton`,
  `AlgebraicGeometry.dualWeilRepT_zmodTwo_ne_id`,
  `AlgebraicGeometry.dualWeilRepS_unit_four_ne_id`,
  `AlgebraicGeometry.dualWeilRepS_zmodTwo_ne_id`.
-/

@[expose] public section

namespace AlgebraicGeometry

/-! ### 1. Weight-10 modular form $E_4 E_6 = E_{10}$, lattice discriminants, and Weil operators -/

section WeightTenModularForm

open UpperHalfPlane ModularForm EisensteinSeries
open scoped MatrixGroups

/-- Level-$1$, weight-$10$ modular form $E_4 E_6 \in M_{10}(\mathrm{SL}_2(\mathbb{Z}))$. -/
noncomputable def e4MulE6ModularForm : ModularForm 𝒮ℒ 10 :=
  ModularForm.mcast (by decide) (E₄.mul E₆)

/-- Definitional characterization of `e4MulE6ModularForm` as the weight-cast product `E₄.mul E₆`. -/
theorem e4MulE6ModularForm_def :
    e4MulE6ModularForm = ModularForm.mcast (by decide) (E₄.mul E₆) := rfl

/-- Pointwise evaluation of `e4MulE6ModularForm` on the upper half-plane. -/
@[simp, grind =]
theorem e4MulE6ModularForm_apply (τ : ℍ) : e4MulE6ModularForm τ = E₄ τ * E₆ τ := rfl

/-- The $q$-expansion of $E_4 E_6$ equals the product of the $q$-expansions of $E_4$ and $E_6$. -/
theorem e4MulE6ModularForm_qExpansion_eq :
    qExpansion 1 e4MulE6ModularForm = qExpansion 1 E₄ * qExpansion 1 E₆ := by
  simpa [e4MulE6ModularForm] using
    ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL E₄ E₆

/-- Constant $q^0$-coefficient of $E_4(q) E_6(q)$ equals $1$. -/
@[grind =]
theorem e4MulE6ModularForm_qExpansion_coeff_zero :
    (qExpansion 1 e4MulE6ModularForm).coeff 0 = 1 := by
  rw [e4MulE6ModularForm_qExpansion_eq]
  simp [PowerSeries.coeff_mul, -PowerSeries.coeff_zero_eq_constantCoeff,
    E_qExpansion_coeff_zero _ ⟨2, rfl⟩, E_qExpansion_coeff_zero _ ⟨3, rfl⟩]

/-- Constant term (`PowerSeries.constantCoeff`) of the $q$-expansion of $E_4 E_6$ equals $1$. -/
@[simp, grind =]
theorem constantCoeff_qExpansion_e4MulE6ModularForm :
    PowerSeries.constantCoeff (qExpansion 1 e4MulE6ModularForm) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, e4MulE6ModularForm_qExpansion_coeff_zero]

/-- Linear $q^1$-coefficient of $E_4(q) E_6(q)$ equals $-264$. -/
@[simp, grind =]
theorem e4MulE6ModularForm_qExpansion_coeff_one :
    (qExpansion 1 e4MulE6ModularForm).coeff 1 = -264 := by
  rw [e4MulE6ModularForm_qExpansion_eq]
  norm_num [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, E₄_qExpansion_coeff_one,
    E₆_qExpansion_coeff_one, E_qExpansion_coeff_zero _ ⟨2, rfl⟩,
    E_qExpansion_coeff_zero _ ⟨3, rfl⟩]

/-- The modular form $E_4 E_6$ is nonzero in $M_{10}(\mathrm{SL}_2(\mathbb{Z}))$. -/
theorem e4MulE6ModularForm_ne_zero : e4MulE6ModularForm ≠ 0 := fun h0 ↦ by
  have hq := e4MulE6ModularForm_qExpansion_coeff_zero
  rw [h0, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero, map_zero] at hq
  exact zero_ne_one hq

/-- Equality $E_4 E_6 = E_{10}$ in $M_{10}(\mathrm{SL}_2(\mathbb{Z}))$ via the Sturm bound. -/
theorem e4MulE6ModularForm_eq_E_ten : e4MulE6ModularForm = E (by decide : 3 ≤ 10) := by
  apply sub_eq_zero.mp
  apply ModularForm.sturm_bound_levelOne_nat (k := 10)
  have hk10 : (3 : ℕ) ≤ 10 := by decide
  have h0 : (qExpansion 1 ⇑(e4MulE6ModularForm - E hk10)).coeff 0 = 0 := by
    simp [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      -PowerSeries.coeff_zero_eq_constantCoeff, e4MulE6ModularForm_qExpansion_coeff_zero,
      E_qExpansion_coeff_zero hk10 ⟨5, rfl⟩]
  have hle : (1 : ℕ∞) ≤ (qExpansion 1 ⇑(e4MulE6ModularForm - E hk10)).order :=
    PowerSeries.le_order _ 1 fun i hi ↦ by
      have hi' : i < 1 := by exact_mod_cast hi
      obtain rfl : i = 0 := by omega
      exact h0
  exact lt_of_lt_of_le (by norm_num : (((10 : ℕ) / 12 : ℕ) : ℕ∞) < 1) hle

/-- For every $n > 0$, the $q^n$-coefficient of $E_4(q) E_6(q)$ equals $-264\,\sigma_9(n)$. -/
theorem e4MulE6ModularForm_qExpansion_coeff_pos {n : ℕ} (hn : 0 < n) :
    (qExpansion 1 e4MulE6ModularForm).coeff n = -264 * (ArithmeticFunction.sigma 9 n : ℂ) := by
  rw [e4MulE6ModularForm_eq_E_ten]
  norm_num [E_qExpansion_coeff (by decide : 3 ≤ 10) ⟨5, rfl⟩ n, hn.ne',
    show bernoulli 10 = 5 / 66 by decide +kernel]

/-- The complex vector space $M_{10}(\mathrm{SL}_2(\mathbb{Z}))$ has rank $1$. -/
theorem levelOne_weight_ten_rank_one : Module.rank ℂ (ModularForm 𝒮ℒ 10) = 1 := by
  simpa [Nat.ModEq] using ModularForm.dimension_level_one 10 ⟨5, rfl⟩

/-- Every level-$1$ modular form of weight $10$ is a scalar multiple of $E_4 E_6$. -/
theorem exists_smul_e4MulE6ModularForm (F : ModularForm 𝒮ℒ 10) :
    ∃ c : ℂ, c • e4MulE6ModularForm = F :=
  (finrank_eq_one_iff_of_ne_zero' e4MulE6ModularForm e4MulE6ModularForm_ne_zero).mp
    (Module.rank_eq_one_iff_finrank_eq_one.mp levelOne_weight_ten_rank_one) F

/-- Every level-$1$ modular form $F$ of weight $10$ equals its constant term times $E_4 E_6$. -/
theorem eq_coeff_zero_smul_e4MulE6ModularForm (F : ModularForm 𝒮ℒ 10) :
    F = (qExpansion 1 F).coeff 0 • e4MulE6ModularForm := by
  obtain ⟨c, rfl⟩ := exists_smul_e4MulE6ModularForm F
  have hc : (qExpansion 1 ⇑(c • e4MulE6ModularForm)).coeff 0 = c := by
    rw [FunLike.coe_smul,
      ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c e4MulE6ModularForm,
      PowerSeries.coeff_smul, e4MulE6ModularForm_qExpansion_coeff_zero, smul_eq_mul, mul_one]
  rw [hc]

end WeightTenModularForm

section LatticeDiscriminants

variable {ι : Type*}

/-- Signed discriminant $(-1)^{|\iota| - 1} \det G \in \mathbb{Z}$ of an integral Gram matrix. -/
def latticePolarizedDiscriminant [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℤ) : ℤ :=
  (-1) ^ (Fintype.card ι - 1) * G.det

/-- Definitional formula for `latticePolarizedDiscriminant`. -/
theorem latticePolarizedDiscriminant_def [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℤ) :
    latticePolarizedDiscriminant G = (-1) ^ (Fintype.card ι - 1) * G.det := rfl

/-- `AlgebraicGeometry.latticePolarizedDiscriminant` is nonzero iff $\det G \ne 0$. -/
theorem latticePolarizedDiscriminant_ne_zero_iff [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℤ) : latticePolarizedDiscriminant G ≠ 0 ↔ G.det ≠ 0 := by
  rw [latticePolarizedDiscriminant_def, mul_ne_zero_iff]
  exact and_iff_right (pow_ne_zero _ (by decide))

/-- The bordered Noether–Lefschetz matrix $\begin{pmatrix} G & d \\ d^T & 2h - 2 \end{pmatrix}$
over $\mathbb{Z}$ indexed by $\iota \oplus \mathrm{Unit}$. -/
def borderedNLMatrix (G : Matrix ι ι ℤ) (h : ℤ) (d : ι → ℤ) :
    Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℤ :=
  Matrix.fromBlocks G (Matrix.of fun i _ ↦ d i) (Matrix.of fun _ j ↦ d j)
    (Matrix.of fun _ _ ↦ 2 * h - 2)

/-- Definitional block-matrix formula for `borderedNLMatrix`. -/
theorem borderedNLMatrix_def (G : Matrix ι ι ℤ) (h : ℤ) (d : ι → ℤ) :
    borderedNLMatrix G h d =
      Matrix.fromBlocks G (Matrix.of fun i _ ↦ d i) (Matrix.of fun _ j ↦ d j)
        (Matrix.of fun _ _ ↦ 2 * h - 2) := rfl

/-- Upper-left block entry of `borderedNLMatrix G h d` equals `G i j`. -/
@[simp, grind =]
theorem borderedNLMatrix_inl_inl (G : Matrix ι ι ℤ) (h : ℤ) (d : ι → ℤ) (i j : ι) :
    borderedNLMatrix G h d (Sum.inl i) (Sum.inl j) = G i j := rfl

/-- Upper-right border column entry of `borderedNLMatrix G h d` equals `d i`. -/
@[simp, grind =]
theorem borderedNLMatrix_inl_inr (G : Matrix ι ι ℤ) (h : ℤ) (d : ι → ℤ) (i : ι) :
    borderedNLMatrix G h d (Sum.inl i) (Sum.inr ()) = d i := rfl

/-- Lower-left border row entry of `borderedNLMatrix G h d` equals `d j`. -/
@[simp, grind =]
theorem borderedNLMatrix_inr_inl (G : Matrix ι ι ℤ) (h : ℤ) (d : ι → ℤ) (j : ι) :
    borderedNLMatrix G h d (Sum.inr ()) (Sum.inl j) = d j := rfl

/-- Lower-right corner entry of `borderedNLMatrix G h d` equals `2 * h - 2`. -/
@[simp, grind =]
theorem borderedNLMatrix_inr_inr (G : Matrix ι ι ℤ) (h : ℤ) (d : ι → ℤ) :
    borderedNLMatrix G h d (Sum.inr ()) (Sum.inr ()) = 2 * h - 2 := rfl

/-- Bordered Noether–Lefschetz discriminant
$\Delta_G(h, d) = (-1)^{|\iota|} \det\begin{pmatrix} G & d \\ d^T & 2h - 2 \end{pmatrix}$. -/
def borderedNLDiscriminant [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℤ) (h : ℤ) (d : ι → ℤ) : ℤ :=
  (-1) ^ Fintype.card ι * (borderedNLMatrix G h d).det

/-- Definitional formula for `borderedNLDiscriminant`. -/
theorem borderedNLDiscriminant_def [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℤ) (h : ℤ) (d : ι → ℤ) :
    borderedNLDiscriminant G h d = (-1) ^ Fintype.card ι * (borderedNLMatrix G h d).det := rfl

private lemma det_fromBlocks_row_single [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℤ) (d : ι → ℤ) (j : ι) :
    (Matrix.fromBlocks G (Matrix.of fun i (_ : Unit) ↦ d i)
      (Matrix.of fun (_ : Unit) k ↦ Pi.single (M := fun _ ↦ ℤ) j 1 k)
      (0 : Matrix Unit Unit ℤ)).det = -(G.adjugate.mulVec d) j := by
  let M : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℤ :=
    Matrix.fromBlocks G (Matrix.of fun i _ ↦ d i)
      (Matrix.of fun _ k ↦ Pi.single (M := fun _ ↦ ℤ) j 1 k) 0
  let τ : Equiv.Perm (ι ⊕ Unit) := Equiv.swap (Sum.inl j) (Sum.inr ())
  have hswap : M.submatrix id τ =
      Matrix.fromBlocks (G.updateCol j d) (Matrix.of fun i (_ : Unit) ↦ G i j)
        (0 : Matrix Unit ι ℤ) (1 : Matrix Unit Unit ℤ) := by
    ext a b
    rcases a with i | ⟨⟩ <;> rcases b with k | ⟨⟩
    · simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₁₁,
        Matrix.updateCol_apply]
      by_cases hkj : k = j
      · subst hkj; simp [τ, M, Equiv.swap_apply_left]
      · have hne : Sum.inl k ≠ (Sum.inl j : ι ⊕ Unit) := by simp [hkj]
        have hne' : Sum.inl k ≠ (Sum.inr () : ι ⊕ Unit) := by simp
        simp [τ, M, Equiv.swap_apply_of_ne_of_ne hne hne', hkj]
    · simp [τ, M, Equiv.swap_apply_right]
    · simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      by_cases hkj : k = j
      · subst hkj; simp [τ, M, Equiv.swap_apply_left]
      · have hne : Sum.inl k ≠ (Sum.inl j : ι ⊕ Unit) := by simp [hkj]
        have hne' : Sum.inl k ≠ (Sum.inr () : ι ⊕ Unit) := by simp
        simp [τ, M, Equiv.swap_apply_of_ne_of_ne hne hne', Pi.single_eq_of_ne hkj]
    · simp [τ, M, Equiv.swap_apply_right]
  have hne_swap : (Sum.inl j : ι ⊕ Unit) ≠ Sum.inr () := by simp
  have hdet_perm : (M.submatrix id τ).det = -M.det := by
    rw [Matrix.det_permute', Equiv.Perm.sign_swap hne_swap]; simp
  have hdet_swap : (M.submatrix id τ).det = (G.updateCol j d).det := by
    rw [hswap, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  have hcramer : (G.updateCol j d).det = (G.adjugate.mulVec d) j := by
    rw [← Matrix.cramer_eq_adjugate_mulVec]; rfl
  linarith

private lemma det_borderedNLMatrix_eq_adjugate [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℤ) (h : ℤ) (d : ι → ℤ) :
    (borderedNLMatrix G h d).det = (2 * h - 2) * G.det - dotProduct d (G.adjugate.mulVec d) := by
  let M0 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℤ :=
    Matrix.fromBlocks G (Matrix.of fun i _ ↦ d i) 0 (Matrix.of fun _ _ ↦ 2 * h - 2)
  let rowD : ι ⊕ Unit → ℤ := Sum.elim d (fun _ ↦ 0)
  let rowC : ι ⊕ Unit → ℤ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 2 * h - 2)
  have hM_eq : borderedNLMatrix G h d = M0.updateRow (Sum.inr ()) (rowC + rowD) := by
    ext a b
    rcases a with i | u <;> rcases b with j | v
    · simp [M0, rowC, rowD]
    · cases v; simp [M0, rowC, rowD]
    · cases u; simp [M0, rowC, rowD]
    · cases u; cases v; simp [M0, rowC, rowD]
  have hC_eq : M0.updateRow (Sum.inr ()) rowC = M0 := by
    ext a b
    rcases a with i | u <;> rcases b with j | v
    · simp [M0, rowC]
    · cases v; simp [M0, rowC]
    · cases u; simp [M0, rowC]
    · cases u; cases v; simp [M0, rowC]
  have hdet_M0 : M0.det = (2 * h - 2) * G.det := by
    rw [Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_unique (Matrix.of fun (_ _ : Unit) ↦ 2 * h - 2)]
    simp [mul_comm]
  have hrowD_sum : rowD = ∑ j : ι, d j • Pi.single (M := fun _ ↦ ℤ) (Sum.inl j) 1 := by
    ext b; rcases b with k | ⟨⟩ <;> simp [rowD, Pi.single_apply]
  have hdet_rowD : (M0.updateRow (Sum.inr ()) rowD).det =
      -dotProduct d (G.adjugate.mulVec d) := by
    rw [hrowD_sum]
    have hsum : (M0.updateRow (Sum.inr ())
        (∑ j : ι, d j • Pi.single (M := fun _ ↦ ℤ) (Sum.inl j) 1)).det =
        ∑ j : ι, (M0.updateRow (Sum.inr ())
          (d j • Pi.single (M := fun _ ↦ ℤ) (Sum.inl j) 1)).det :=
      (Matrix.detRowAlternating : (ι ⊕ Unit → ℤ) [⋀^ι ⊕ Unit]→ₗ[ℤ] ℤ).map_update_sum
        Finset.univ (Sum.inr ()) (fun j ↦ d j • Pi.single (M := fun _ ↦ ℤ) (Sum.inl j) 1) M0
    rw [hsum]
    have hterm : ∀ j : ι,
        (M0.updateRow (Sum.inr ()) (d j • Pi.single (M := fun _ ↦ ℤ) (Sum.inl j) 1)).det =
          -(d j * (G.adjugate.mulVec d) j) := fun j ↦ by
      rw [Matrix.det_updateRow_smul]
      have hupd : M0.updateRow (Sum.inr ()) (Pi.single (M := fun _ ↦ ℤ) (Sum.inl j) 1) =
          Matrix.fromBlocks G (Matrix.of fun i (_ : Unit) ↦ d i)
            (Matrix.of fun (_ : Unit) k ↦ Pi.single (M := fun _ ↦ ℤ) j 1 k)
            (0 : Matrix Unit Unit ℤ) := by
        ext a b
        rcases a with i | u <;> rcases b with k | v
        · simp [M0, Pi.single_apply]
        · cases v; simp [M0, Pi.single_apply]
        · cases u; simp [M0, Pi.single_apply]
        · cases u; cases v; simp [M0, Pi.single_apply]
      rw [hupd, det_fromBlocks_row_single, mul_neg]
    simp only [dotProduct, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hterm j
  rw [hM_eq, Matrix.det_updateRow_add, hC_eq, hdet_M0, hdet_rowD]; ring

/-- General adjugate expansion of `AlgebraicGeometry.borderedNLDiscriminant` over any nonempty
finite index type:
$\Delta_G(h, d) = (-1)^{|\iota| - 1} d^T \mathrm{adj}(G)\,d - (2h - 2)\,\Delta(G)$. -/
theorem borderedNLDiscriminant_eq_adjugate [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (G : Matrix ι ι ℤ) (h : ℤ) (d : ι → ℤ) :
    borderedNLDiscriminant G h d =
      (-1) ^ (Fintype.card ι - 1) * dotProduct d (G.adjugate.mulVec d) -
        (2 * h - 2) * latticePolarizedDiscriminant G := by
  have hpow : (-1 : ℤ) ^ Fintype.card ι = -((-1 : ℤ) ^ (Fintype.card ι - 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel Fintype.card_pos, pow_succ]
    ring
  rw [borderedNLDiscriminant_def, det_borderedNLMatrix_eq_adjugate,
    latticePolarizedDiscriminant_def, hpow]
  ring

/-- Standard integral Gram matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ of $U$. -/
def hyperbolicPlaneGram : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Definitional formula for `hyperbolicPlaneGram`. -/
theorem hyperbolicPlaneGram_def :
    hyperbolicPlaneGram = Matrix.of (fun i j : Fin 2 ↦ if i = j then (0 : ℤ) else 1) := rfl

/-- Entrywise evaluation of `hyperbolicPlaneGram`: $0$ on the diagonal and $1$ off the diagonal. -/
@[simp, grind =]
theorem hyperbolicPlaneGram_apply (i j : Fin 2) :
    hyperbolicPlaneGram i j = if i = j then 0 else 1 := rfl

/-- The signed discriminant of the hyperbolic plane $U$ equals $1$. -/
@[simp, grind =]
theorem latticePolarizedDiscriminant_hyperbolicPlaneGram :
    latticePolarizedDiscriminant hyperbolicPlaneGram = 1 := by
  rw [latticePolarizedDiscriminant_def, Fintype.card_fin, Matrix.det_fin_two]; decide

/-- On $U$, the bordered Noether–Lefschetz discriminant equals $2(1 - h + d_0 d_1)$. -/
@[simp, grind =]
theorem borderedNLDiscriminant_hyperbolicPlaneGram (h : ℤ) (d : Fin 2 → ℤ) :
    borderedNLDiscriminant hyperbolicPlaneGram h d = 2 * (1 - h + d 0 * d 1) := by
  rw [borderedNLDiscriminant_eq_adjugate, latticePolarizedDiscriminant_hyperbolicPlaneGram,
    Fintype.card_fin]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.adjugate_fin_two,
    hyperbolicPlaneGram_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero]
  ring

/-- Signature $(2, 20 - r) \in \mathbb{Z} \times \mathbb{Z}$ of the transcendental orthogonal
complement $\Lambda^\perp \subset \Lambda_{\mathrm{K3}}$ of a rank-$r$ polarization lattice. -/
def k3OrthogonalSignature (r : ℕ) : ℤ × ℤ := (2, 20 - (r : ℤ))

/-- Definitional pair formula for `k3OrthogonalSignature`. -/
theorem k3OrthogonalSignature_def (r : ℕ) : k3OrthogonalSignature r = (2, 20 - (r : ℤ)) := rfl

/-- Positive signature entry $b_+ = 2$ of `k3OrthogonalSignature r`. -/
@[simp, grind =]
theorem k3OrthogonalSignature_fst (r : ℕ) : (k3OrthogonalSignature r).1 = 2 := rfl

/-- Negative signature entry $b_- = 20 - r$ of `k3OrthogonalSignature r`. -/
@[simp, grind =]
theorem k3OrthogonalSignature_snd (r : ℕ) : (k3OrthogonalSignature r).2 = 20 - (r : ℤ) := rfl

/-- The net signature $b_+ - b_-$ of `k3OrthogonalSignature r` equals $r - 18$. -/
theorem k3OrthogonalSignature_diff (r : ℕ) :
    (k3OrthogonalSignature r).1 - (k3OrthogonalSignature r).2 = (r : ℤ) - 18 := by
  rw [k3OrthogonalSignature_fst, k3OrthogonalSignature_snd]; ring

/-- At rank $r = 2$, the K3 orthogonal net signature $-16$ is divisible by $8$. -/
theorem eight_dvd_k3OrthogonalSignature_diff_two :
    (8 : ℤ) ∣ (k3OrthogonalSignature 2).1 - (k3OrthogonalSignature 2).2 := by
  rw [k3OrthogonalSignature_diff]; decide

end LatticeDiscriminants

section DualWeilOperators

/-- Canonical dual Weil operator $\rho^*(T)$ on $\mathbb{C}[A] = (A \to \mathbb{C})$ associated
to $q : A \to \mathbb{Q}/\mathbb{Z}$, acting by
$(\rho^*(T) w)(\gamma) = e(-q(\gamma))\,w(\gamma)$. -/
noncomputable def dualWeilRepT {A : Type*} (q : A → AddCircle (1 : ℚ)) :
    (A → ℂ) →ₗ[ℂ] (A → ℂ) where
  toFun w γ := TauCeti.expCircle (-q γ) * w γ
  map_add' _ _ := by ext γ; simp [mul_add]
  map_smul' c w := by ext γ; simp; ring

/-- Definitional pointwise evaluation formula for `dualWeilRepT`. -/
theorem dualWeilRepT_def {A : Type*} (q : A → AddCircle (1 : ℚ)) (w : A → ℂ) (γ : A) :
    dualWeilRepT q w γ = TauCeti.expCircle (-q γ) * w γ := rfl

/-- Pointwise action $(\rho^*(T) w)(\gamma) = e(-q(\gamma))\,w(\gamma)$ of `dualWeilRepT`. -/
@[simp, grind =]
theorem dualWeilRepT_apply {A : Type*} (q : A → AddCircle (1 : ℚ)) (w : A → ℂ) (γ : A) :
    dualWeilRepT q w γ = TauCeti.expCircle (-q γ) * w γ := rfl

/-- Composing `dualWeilRepT` for $-q$ and $q$ yields the identity operator. -/
theorem dualWeilRepT_neg_comp_self {A : Type*} (q : A → AddCircle (1 : ℚ)) :
    (dualWeilRepT (-q)).comp (dualWeilRepT q) = LinearMap.id := by
  refine LinearMap.ext fun w ↦ funext fun γ ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, dualWeilRepT_apply, Pi.neg_apply, neg_neg,
    ← mul_assoc, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, one_mul]

/-- If $q$ vanishes identically on $A$, then `dualWeilRepT q` is the identity. -/
theorem dualWeilRepT_eq_id_of_forall_zero {A : Type*} {q : A → AddCircle (1 : ℚ)}
    (hq : ∀ γ, q γ = 0) : dualWeilRepT q = LinearMap.id := by
  refine LinearMap.ext fun w ↦ funext fun γ ↦ ?_; simp [hq γ]

/-- On a subsingleton discriminant group with $q(0) = 0$, `dualWeilRepT q` is the identity. -/
theorem dualWeilRepT_eq_id_of_subsingleton {A : Type*} [Zero A] [Subsingleton A]
    {q : A → AddCircle (1 : ℚ)} (hq : q 0 = 0) : dualWeilRepT q = LinearMap.id :=
  dualWeilRepT_eq_id_of_forall_zero fun γ ↦ by rw [Subsingleton.elim γ 0, hq]

/-- Canonical dual Weil operator $\rho^*(S)$ on $\mathbb{C}[A] = (A \to \mathbb{C})$ for a finite
discriminant group $A$, bilinear pairing $b : A \to A \to \mathbb{Q}/\mathbb{Z}$, and net
signature $\mathrm{sig} \in \mathbb{Z}$, acting by
$(\rho^*(S) w)(\gamma') = \frac{e(\mathrm{sig}/8)}{\sqrt{|A|}} \sum_{\gamma \in A}
e(b(\gamma, \gamma'))\,w(\gamma)$. -/
noncomputable def dualWeilRepS {A : Type*} [Fintype A]
    (b : A → A → AddCircle (1 : ℚ)) (sig : ℤ) : (A → ℂ) →ₗ[ℂ] (A → ℂ) where
  toFun w γ' :=
    (TauCeti.expCircle (((sig : ℚ) / 8 : ℚ) : AddCircle (1 : ℚ)) /
        ((Real.sqrt (Fintype.card A) : ℝ) : ℂ)) *
      ∑ γ : A, TauCeti.expCircle (b γ γ') * w γ
  map_add' _ _ := by ext γ'; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c w := by
    ext γ'
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hsum : (∑ γ : A, TauCeti.expCircle (b γ γ') * (c * w γ)) =
        c * ∑ γ : A, TauCeti.expCircle (b γ γ') * w γ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun γ _ ↦ by ring
    rw [hsum]; ring

/-- Definitional pointwise evaluation formula for `dualWeilRepS`. -/
theorem dualWeilRepS_def {A : Type*} [Fintype A]
    (b : A → A → AddCircle (1 : ℚ)) (sig : ℤ) (w : A → ℂ) (γ' : A) :
    dualWeilRepS b sig w γ' =
      (TauCeti.expCircle (((sig : ℚ) / 8 : ℚ) : AddCircle (1 : ℚ)) /
          ((Real.sqrt (Fintype.card A) : ℝ) : ℂ)) *
        ∑ γ : A, TauCeti.expCircle (b γ γ') * w γ := rfl

/-- Pointwise action of `dualWeilRepS b sig` on `w : A → ℂ` at `γ' : A`. -/
@[simp, grind =]
theorem dualWeilRepS_apply {A : Type*} [Fintype A]
    (b : A → A → AddCircle (1 : ℚ)) (sig : ℤ) (w : A → ℂ) (γ' : A) :
    dualWeilRepS b sig w γ' =
      (TauCeti.expCircle (((sig : ℚ) / 8 : ℚ) : AddCircle (1 : ℚ)) /
          ((Real.sqrt (Fintype.card A) : ℝ) : ℂ)) *
        ∑ γ : A, TauCeti.expCircle (b γ γ') * w γ := rfl

private lemma expCircle_div_eight_eq_one_of_eight_dvd {sig : ℤ} (hsig : (8 : ℤ) ∣ sig) :
    TauCeti.expCircle (((sig : ℚ) / 8 : ℚ) : AddCircle (1 : ℚ)) = 1 := by
  obtain ⟨k, rfl⟩ := hsig
  have hq : (((8 * k : ℤ) : ℚ) / 8 : ℚ) = (k : ℚ) := by push_cast; ring
  have hzero : ((k : ℚ) : AddCircle (1 : ℚ)) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℚ)).mpr ⟨k, by simp⟩
  rw [hq, hzero, AddChar.map_zero_eq_one]

/-- On a subsingleton finite discriminant group with $b(0, 0) = 0$ and $8 \mid \mathrm{sig}$,
`dualWeilRepS b sig` is the identity operator. -/
theorem dualWeilRepS_eq_id_of_subsingleton {A : Type*} [Fintype A] [Zero A] [Subsingleton A]
    {b : A → A → AddCircle (1 : ℚ)} {sig : ℤ} (hb : b 0 0 = 0) (hsig : (8 : ℤ) ∣ sig) :
    dualWeilRepS b sig = LinearMap.id := by
  refine LinearMap.ext fun w ↦ funext fun γ' ↦ ?_
  have hγ' : γ' = 0 := Subsingleton.elim γ' 0
  have huniv : (Finset.univ : Finset A) = {0} := by ext x; simp [Subsingleton.elim x 0]
  have hcard : Fintype.card A = 1 := by rw [Fintype.card, huniv, Finset.card_singleton]
  rw [dualWeilRepS_apply, LinearMap.id_apply, expCircle_div_eight_eq_one_of_eight_dvd hsig, hcard,
    Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, div_one, one_mul, huniv, Finset.sum_singleton,
    hγ', hb, AddChar.map_zero_eq_one, one_mul]

/-- Nontrivial witness: on $\mathrm{ZMod}\,2$ with $q(1) = 1/2$, `dualWeilRepT q ≠ id`. -/
theorem dualWeilRepT_zmodTwo_ne_id :
    dualWeilRepT (fun x : ZMod 2 ↦ if x = 0 then 0 else ((1 / 2 : ℚ) : AddCircle (1 : ℚ))) ≠
      LinearMap.id := by
  intro h
  have h1 := congrFun (congrArg (fun L ↦ L (fun _ : ZMod 2 ↦ (1 : ℂ))) h) 1
  simp only [dualWeilRepT_apply, LinearMap.id_apply, one_ne_zero, ↓reduceIte, mul_one,
    TauCeti.expCircle_neg, TauCeti.expCircle_one_div_two, map_neg, map_one] at h1
  norm_num at h1

/-- Sharpness witness for $8 \mid \mathrm{sig}$: at $\mathrm{sig} = 4$, `dualWeilRepS 0 4 ≠ id`. -/
theorem dualWeilRepS_unit_four_ne_id :
    dualWeilRepS (fun _ _ : Unit ↦ (0 : AddCircle (1 : ℚ))) 4 ≠ LinearMap.id := by
  intro h
  have h1 := congrFun (congrArg (fun L ↦ L (fun _ : Unit ↦ (1 : ℂ))) h) ()
  have hhalf : (((4 : ℤ) : ℚ) / 8 : ℚ) = (1 / 2 : ℚ) := by norm_num
  simp only [dualWeilRepS_apply, LinearMap.id_apply, hhalf, TauCeti.expCircle_one_div_two,
    Fintype.card_unit, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, div_one,
    Finset.univ_unique, Finset.sum_singleton, AddChar.map_zero_eq_one, mul_one] at h1
  norm_num at h1

/-- Nontrivial witness on `[Nontrivial (ZMod 2)]` (also proving sharpness of `[Subsingleton A]` in
`dualWeilRepS_eq_id_of_subsingleton`): with the $A_1$-discriminant pairing
$b(1, 1) = 1/2 \pmod{1}$ and $\mathrm{sig} = 0$, `dualWeilRepS b 0 ≠ id`. -/
theorem dualWeilRepS_zmodTwo_ne_id :
    dualWeilRepS
        (fun x y : ZMod 2 ↦ if x = 1 ∧ y = 1 then ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) else 0) 0 ≠
      LinearMap.id := by
  intro h
  let w : ZMod 2 → ℂ := fun x ↦ if x = 0 then 1 else 0
  have h1 := congrFun (congrArg (fun L ↦ L w) h) 1
  have hsum : (∑ γ : ZMod 2,
      TauCeti.expCircle (if γ = 1 ∧ (1 : ZMod 2) = 1 then ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) else 0)
        * w γ) = 1 := by
    rw [Finset.sum_eq_single (0 : ZMod 2)]
    · simp [w]
    · intro γ _ hγ; simp [w, hγ]
    · exact fun h0 ↦ False.elim (h0 (Finset.mem_univ 0))
  have hsqrt : ((Real.sqrt (2 : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  rw [dualWeilRepS_apply, LinearMap.id_apply, hsum] at h1
  simp only [ZMod.card, Nat.cast_ofNat, Int.cast_zero, zero_div, AddCircle.coe_zero,
    AddChar.map_zero_eq_one, mul_one, w, one_ne_zero, ↓reduceIte] at h1
  exact (div_ne_zero one_ne_zero hsqrt) h1

end DualWeilOperators

end AlgebraicGeometry
