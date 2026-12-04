module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.SymplecticGroup

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.Positivity

/-!
# First Fundamental Theorem of Invariant Theory for `Sp(2m, ℝ)`

This module proves Weyl's First Fundamental Theorem of Invariant Theory for the real symplectic
group $\mathrm{Sp}(2m, \mathbb{R})$ acting by left multiplication on rectangular $2m \times d$
real matrices, in algebraic form, full Gram-entry functional form, and strict upper-triangular
functional form, under standard Lean axioms. It also establishes a two-dimensional sharpness
witness showing that the Euclidean inner product of matrix columns is not invariant under
$\mathrm{Sp}(2, \mathbb{R})$ and cannot be written as a polynomial in the symplectic Gram matrix.

## Main declarations

- `Matrix.symplecticGramPoly`, `Matrix.symplecticGramSubalgebra`,
  `Matrix.symplecticGramPoly_swap`, `Matrix.symplecticGramPoly_self`,
  `Matrix.symplecticGramSubalgebra_eq_adjoin_lt`: generic symplectic Gram polynomials, their
  skew-symmetry, and strict upper-triangular generation of the symplectic invariant subalgebra.
- `Matrix.mem_symplecticGramSubalgebra_iff_symplecticGroup_invariant`,
  `Matrix.exists_mvPolynomial_symplecticGram_iff`,
  `Matrix.exists_mvPolynomial_symplecticGram_lt_iff`: algebraic, functional, and strict
  upper-triangular forms of the First Fundamental Theorem for $\mathrm{Sp}(2m, \mathbb{R})$.
- `Matrix.exists_euclidean_gram_not_symplecticGroup_invariant`: explicit sharpness witness showing
  that the Euclidean column inner product on $2 \times 2$ matrices is not
  $\mathrm{Sp}(2, \mathbb{R})$-invariant.
-/

public section

noncomputable section

open scoped Matrix

namespace Matrix

section SymplecticFFT

/-- The `(i, j)`-entry of the generic symplectic Gram matrix `Xᵀ * Matrix.J (Fin m) ℝ * X` as a
polynomial in the entries of a `2m × d` real matrix. -/
def symplecticGramPoly (m d : ℕ) (i j : Fin d) :
    MvPolynomial ((Fin m ⊕ Fin m) × Fin d) ℝ :=
  ∑ a : Fin m ⊕ Fin m, ∑ b : Fin m ⊕ Fin m,
    MvPolynomial.C (Matrix.J (Fin m) ℝ a b) * MvPolynomial.X (a, i) * MvPolynomial.X (b, j)

/-- Definitional expansion of `Matrix.symplecticGramPoly`. -/
theorem symplecticGramPoly_def (m d : ℕ) (i j : Fin d) :
    symplecticGramPoly m d i j =
      ∑ a : Fin m ⊕ Fin m, ∑ b : Fin m ⊕ Fin m,
        MvPolynomial.C (Matrix.J (Fin m) ℝ a b) * MvPolynomial.X (a, i) *
          MvPolynomial.X (b, j) := by rfl

/-- Evaluating `Matrix.symplecticGramPoly m d i j` at the entries of `X` yields
`(Xᵀ * Matrix.J (Fin m) ℝ * X) i j`. -/
@[simp]
theorem eval_symplecticGramPoly (m d : ℕ) (i j : Fin d)
    (X : Matrix (Fin m ⊕ Fin m) (Fin d) ℝ) :
    MvPolynomial.eval (fun p : (Fin m ⊕ Fin m) × Fin d ↦ X p.1 p.2)
        (symplecticGramPoly m d i j) =
      (Xᵀ * Matrix.J (Fin m) ℝ * X) i j := by
  simp only [symplecticGramPoly_def, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma symplecticGramPoly_eq_sum (m d : ℕ) (i j : Fin d) :
    symplecticGramPoly m d i j =
      ∑ a : Fin m,
        (MvPolynomial.X (Sum.inr a, i) * MvPolynomial.X (Sum.inl a, j) -
          MvPolynomial.X (Sum.inl a, i) * MvPolynomial.X (Sum.inr a, j)) := by
  simp only [symplecticGramPoly_def, Fintype.sum_sum_type, Matrix.J, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, map_zero, zero_mul,
    Finset.sum_const_zero, zero_add, add_zero]
  have h1 : ∀ a : Fin m, (∑ b : Fin m,
      MvPolynomial.C (-(if a = b then (1 : ℝ) else 0)) *
        MvPolynomial.X (Sum.inl a, i) * MvPolynomial.X (Sum.inr b, j)) =
      -(MvPolynomial.X (Sum.inl a, i) * MvPolynomial.X (Sum.inr a, j)) := fun a ↦ by
    rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [hba.symm]) (by simp)]
    simp
  have h2 : ∀ a : Fin m, (∑ b : Fin m,
      MvPolynomial.C (if a = b then (1 : ℝ) else 0) *
        MvPolynomial.X (Sum.inr a, i) * MvPolynomial.X (Sum.inl b, j)) =
      MvPolynomial.X (Sum.inr a, i) * MvPolynomial.X (Sum.inl a, j) := fun a ↦ by
    rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [hba.symm]) (by simp)]
    simp
  simp_rw [h1, h2, ← Finset.sum_add_distrib, sub_eq_add_neg, add_comm]

/-- Skew-symmetry of `Matrix.symplecticGramPoly` in the column indices. -/
theorem symplecticGramPoly_swap (m d : ℕ) (i j : Fin d) :
    symplecticGramPoly m d j i = -symplecticGramPoly m d i j := by
  simp_rw [symplecticGramPoly_eq_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Every diagonal symplectic Gram polynomial vanishes identically. -/
@[simp]
theorem symplecticGramPoly_self (m d : ℕ) (i : Fin d) :
    symplecticGramPoly m d i i = 0 := by
  simp [symplecticGramPoly_eq_sum, mul_comm]

/-- The `ℝ`-subalgebra of `MvPolynomial ((Fin m ⊕ Fin m) × Fin d) ℝ` generated by the generic
symplectic Gram entries `(Xᵀ * Matrix.J (Fin m) ℝ * X) i j`. -/
def symplecticGramSubalgebra (m d : ℕ) :
    Subalgebra ℝ (MvPolynomial ((Fin m ⊕ Fin m) × Fin d) ℝ) :=
  Algebra.adjoin ℝ (Set.range fun p : Fin d × Fin d ↦ symplecticGramPoly m d p.1 p.2)

/-- Definitional expansion of `Matrix.symplecticGramSubalgebra`. -/
theorem symplecticGramSubalgebra_def (m d : ℕ) :
    symplecticGramSubalgebra m d =
      Algebra.adjoin ℝ (Set.range fun p : Fin d × Fin d ↦ symplecticGramPoly m d p.1 p.2) := by rfl

/-- Every generic symplectic Gram entry belongs to `Matrix.symplecticGramSubalgebra m d`. -/
@[simp]
theorem symplecticGramPoly_mem_symplecticGramSubalgebra (m d : ℕ) (i j : Fin d) :
    symplecticGramPoly m d i j ∈ symplecticGramSubalgebra m d := by
  exact Algebra.subset_adjoin ⟨(i, j), rfl⟩

/-- The symplectic Gram subalgebra is generated already by the strict upper-triangular entries
`i < j`. -/
theorem symplecticGramSubalgebra_eq_adjoin_lt (m d : ℕ) :
    symplecticGramSubalgebra m d =
      Algebra.adjoin ℝ { q | ∃ i j : Fin d, i < j ∧ q = symplecticGramPoly m d i j } := by
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono ?_)
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    dsimp only
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact Algebra.subset_adjoin ⟨i, j, hij, rfl⟩
    · simp
    · rw [symplecticGramPoly_swap]
      exact Subalgebra.neg_mem _ (Algebra.subset_adjoin ⟨j, i, hji, rfl⟩)
  · rintro _ ⟨i, j, _, rfl⟩
    exact ⟨(i, j), rfl⟩

private lemma transpose_mul_J_mul_symplectic {m d : ℕ}
    (g : Matrix.symplecticGroup (Fin m) ℝ) (X : Matrix (Fin m ⊕ Fin m) (Fin d) ℝ) :
    ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) * X)ᵀ * Matrix.J (Fin m) ℝ *
        ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) * X) =
      Xᵀ * Matrix.J (Fin m) ℝ * X := by
  calc ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) * X)ᵀ * Matrix.J (Fin m) ℝ *
        ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) * X)
      = Xᵀ * (g.1ᵀ * Matrix.J (Fin m) ℝ * g.1) * X := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Xᵀ * Matrix.J (Fin m) ℝ * X := by rw [SymplecticGroup.mem_iff'.mp g.2]

private lemma eval_symplecticGroup_of_mem_symplecticGramSubalgebra {m d : ℕ}
    {P : MvPolynomial ((Fin m ⊕ Fin m) × Fin d) ℝ} (hP : P ∈ symplecticGramSubalgebra m d)
    (g : Matrix.symplecticGroup (Fin m) ℝ) (X : Matrix (Fin m ⊕ Fin m) (Fin d) ℝ) :
    MvPolynomial.eval
        (fun p ↦ ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) * X) p.1 p.2) P =
      MvPolynomial.eval (fun p ↦ X p.1 p.2) P := by
  refine Algebra.adjoin_induction ?_ (fun _ ↦ by simp)
    (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) hP
  rintro _ ⟨⟨i, j⟩, rfl⟩
  rw [eval_symplecticGramPoly, eval_symplecticGramPoly, transpose_mul_J_mul_symplectic]

private def liftBlock {m : ℕ} (t : ℝ) (M : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun a b ↦
    Fin.lastCases (Fin.lastCases t (fun _ ↦ 0) b)
      (fun i ↦ Fin.lastCases 0 (fun j ↦ M i j) b) a

private lemma liftBlock_transpose {m : ℕ} (t : ℝ) (M : Matrix (Fin m) (Fin m) ℝ) :
    (liftBlock t M)ᵀ = liftBlock t Mᵀ := by
  ext a b
  exact Fin.lastCases (Fin.lastCases (by simp [liftBlock]) (fun _ ↦ by simp [liftBlock]) b)
    (fun _ ↦ Fin.lastCases (by simp [liftBlock]) (fun _ ↦ by simp [liftBlock]) b) a

private lemma liftBlock_mul {m : ℕ} (t₁ t₂ : ℝ) (M₁ M₂ : Matrix (Fin m) (Fin m) ℝ) :
    liftBlock t₁ M₁ * liftBlock t₂ M₂ = liftBlock (t₁ * t₂) (M₁ * M₂) := by
  ext a b
  refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b <;>
    simp [liftBlock, Matrix.mul_apply, Fin.sum_univ_castSucc]

private lemma liftBlock_one_one {m : ℕ} :
    liftBlock (1 : ℝ) (1 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  ext a b
  refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b
  · simp [liftBlock]
  · simp [liftBlock, Matrix.one_apply_ne (Fin.castSucc_ne_last j).symm]
  · simp [liftBlock, Matrix.one_apply_ne (Fin.castSucc_ne_last i)]
  · simp [liftBlock, Matrix.one_apply]

private def liftSymp {m : ℕ} (g₀ : Matrix.symplecticGroup (Fin m) ℝ) :
    Matrix.symplecticGroup (Fin (m + 1)) ℝ :=
  ⟨Matrix.fromBlocks
      (liftBlock 1 g₀.1.toBlocks₁₁)
      (liftBlock 0 g₀.1.toBlocks₁₂)
      (liftBlock 0 g₀.1.toBlocks₂₁)
      (liftBlock 1 g₀.1.toBlocks₂₂), by
    have hg := SymplecticGroup.fromBlocks_mem_iff.mp (g₀.1.fromBlocks_toBlocks ▸ g₀.2)
    rw [SymplecticGroup.fromBlocks_mem_iff]
    simp only [liftBlock_transpose, liftBlock_mul, mul_zero, zero_mul]
    refine ⟨by rw [hg.1], by rw [hg.2.1], ?_⟩
    rw [← liftBlock_one_one, ← hg.2.2, mul_one]
    ext a b
    refine Fin.lastCases ?_ (fun _ ↦ ?_) a <;> refine Fin.lastCases ?_ (fun _ ↦ ?_) b <;>
      simp [liftBlock]⟩

private def hyperbolicScale (m : ℕ) (t : ℝˣ) : Matrix.symplecticGroup (Fin (m + 1)) ℝ :=
  ⟨Matrix.fromBlocks (liftBlock (t : ℝ) 1) 0 0 (liftBlock ((t⁻¹ : ℝˣ) : ℝ) 1), by
    rw [SymplecticGroup.fromBlocks_mem_iff]
    simp [liftBlock_transpose, liftBlock_mul, liftBlock_one_one]⟩

private lemma dotProduct_J_mulVec_swap {m : ℕ} (x z : (Fin m ⊕ Fin m) → ℝ) :
    dotProduct z (Matrix.J (Fin m) ℝ *ᵥ x) = -dotProduct x (Matrix.J (Fin m) ℝ *ᵥ z) := by
  calc dotProduct z (Matrix.J (Fin m) ℝ *ᵥ x)
      = dotProduct (Matrix.J (Fin m) ℝ *ᵥ x) z := dotProduct_comm _ _
    _ = dotProduct x ((Matrix.J (Fin m) ℝ)ᵀ *ᵥ z) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = -dotProduct x (Matrix.J (Fin m) ℝ *ᵥ z) := by
        rw [Matrix.J_transpose, Matrix.neg_mulVec, dotProduct_neg]

private lemma dotProduct_J_mulVec_self {m : ℕ} (u : (Fin m ⊕ Fin m) → ℝ) :
    dotProduct u (Matrix.J (Fin m) ℝ *ᵥ u) = 0 := by
  linarith [dotProduct_J_mulVec_swap u u]

private lemma J_mulVec_J_mulVec {m : ℕ} (u : (Fin m ⊕ Fin m) → ℝ) :
    Matrix.J (Fin m) ℝ *ᵥ (Matrix.J (Fin m) ℝ *ᵥ u) = -u := by
  rw [Matrix.mulVec_mulVec, Matrix.J_squared, Matrix.neg_mulVec, Matrix.one_mulVec]

private lemma dotProduct_J_mulVec_symplectic {m : ℕ} (h : Matrix.symplecticGroup (Fin m) ℝ)
    (x z : (Fin m ⊕ Fin m) → ℝ) :
    dotProduct (h.1 *ᵥ x) (Matrix.J (Fin m) ℝ *ᵥ (h.1 *ᵥ z)) =
      dotProduct x (Matrix.J (Fin m) ℝ *ᵥ z) := by
  calc dotProduct (h.1 *ᵥ x) (Matrix.J (Fin m) ℝ *ᵥ (h.1 *ᵥ z))
      = dotProduct x (h.1ᵀ *ᵥ (Matrix.J (Fin m) ℝ *ᵥ (h.1 *ᵥ z))) := by
        rw [Matrix.dotProduct_mulVec x h.1ᵀ, Matrix.vecMul_transpose]
    _ = dotProduct x ((h.1ᵀ * Matrix.J (Fin m) ℝ * h.1) *ᵥ z) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = dotProduct x (Matrix.J (Fin m) ℝ *ᵥ z) := by
        rw [SymplecticGroup.mem_iff'.mp h.2]

private lemma add_rankOne_J_mulVec {m : ℕ} (u z : (Fin m ⊕ Fin m) → ℝ) (c : ℝ) :
    (1 + Matrix.of fun r₁ r₂ ↦ c * u r₁ * (Matrix.J (Fin m) ℝ *ᵥ u) r₂) *ᵥ z =
      z - (c * dotProduct u (Matrix.J (Fin m) ℝ *ᵥ z)) • u := by
  have hof : ∀ (v : (Fin m ⊕ Fin m) → ℝ),
      (Matrix.of fun r₁ r₂ ↦ c * u r₁ * v r₂) *ᵥ z = (c * dotProduct z v) • u := fun v ↦ by
    ext r₁
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ x, c * u r₁ * v x * z x
        = (c * u r₁) * ∑ x, z x * v x := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = c * (∑ x, z x * v x) * u r₁ := by ring
  rw [Matrix.add_mulVec, Matrix.one_mulVec, hof, dotProduct_J_mulVec_swap z u, mul_neg,
    neg_smul, sub_neg_eq_add]

private def sympTransvection {m : ℕ} (u : (Fin m ⊕ Fin m) → ℝ) (c : ℝ) :
    Matrix.symplecticGroup (Fin m) ℝ :=
  ⟨1 + Matrix.of fun r₁ r₂ ↦ c * u r₁ * (Matrix.J (Fin m) ℝ *ᵥ u) r₂, by
    let T : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
      1 + Matrix.of fun r₁ r₂ ↦ c * u r₁ * (Matrix.J (Fin m) ℝ *ᵥ u) r₂
    rw [SymplecticGroup.mem_iff']
    ext i j
    have hpair : ∀ (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ),
        M i j = dotProduct (Pi.single i 1) (M *ᵥ Pi.single j 1) := fun M ↦ by simp
    change (Tᵀ * Matrix.J (Fin m) ℝ * T) i j = Matrix.J (Fin m) ℝ i j
    rw [hpair (Tᵀ * Matrix.J (Fin m) ℝ * T), hpair (Matrix.J (Fin m) ℝ),
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec (Pi.single i 1) Tᵀ, Matrix.vecMul_transpose,
      add_rankOne_J_mulVec, add_rankOne_J_mulVec]
    simp only [sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub, smul_dotProduct,
      Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, dotProduct_J_mulVec_self]
    rw [dotProduct_J_mulVec_swap u (Pi.single i 1)]
    ring⟩

private lemma sympTransvection_mulVec {m : ℕ} (u z : (Fin m ⊕ Fin m) → ℝ) (c : ℝ) :
    (sympTransvection u c).1 *ᵥ z =
      z - (c * dotProduct u (Matrix.J (Fin m) ℝ *ᵥ z)) • u :=
  add_rankOne_J_mulVec u z c

private lemma exists_symp_mulVec_eq_of_omega_ne {m : ℕ} {u v : (Fin m ⊕ Fin m) → ℝ}
    (huv : dotProduct u (Matrix.J (Fin m) ℝ *ᵥ v) ≠ 0) :
    ∃ h : Matrix.symplecticGroup (Fin m) ℝ, h.1 *ᵥ u = v := by
  refine ⟨sympTransvection (u - v) (dotProduct u (Matrix.J (Fin m) ℝ *ᵥ v))⁻¹, ?_⟩
  rw [sympTransvection_mulVec, sub_dotProduct, dotProduct_J_mulVec_self, zero_sub,
    dotProduct_J_mulVec_swap u v, neg_neg, inv_mul_cancel₀ huv, one_smul, sub_sub_cancel]

private lemma exists_symp_mulVec_eq {m : ℕ} {u v : (Fin m ⊕ Fin m) → ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ h : Matrix.symplecticGroup (Fin m) ℝ, h.1 *ᵥ u = v := by
  by_cases huv : dotProduct u (Matrix.J (Fin m) ℝ *ᵥ v) ≠ 0
  · exact exists_symp_mulVec_eq_of_omega_ne huv
  · push Not at huv
    obtain ⟨a₁, ha₁⟩ := Function.ne_iff.mp hu
    obtain ⟨a₂, ha₂⟩ := Function.ne_iff.mp hv
    have huu : dotProduct u u ≠ 0 := (Finset.sum_pos' (fun c _ ↦ mul_self_nonneg (u c))
      ⟨a₁, Finset.mem_univ a₁, mul_self_pos.mpr ha₁⟩).ne'
    have hvv : dotProduct v v ≠ 0 := (Finset.sum_pos' (fun c _ ↦ mul_self_nonneg (v c))
      ⟨a₂, Finset.mem_univ a₂, mul_self_pos.mpr ha₂⟩).ne'
    let x₁ := -(Matrix.J (Fin m) ℝ *ᵥ u)
    let x₂ := Matrix.J (Fin m) ℝ *ᵥ v
    have hx₁ : dotProduct u (Matrix.J (Fin m) ℝ *ᵥ x₁) = dotProduct u u := by
      rw [Matrix.mulVec_neg, J_mulVec_J_mulVec, neg_neg]
    have hx₂ : dotProduct x₂ (Matrix.J (Fin m) ℝ *ᵥ v) = dotProduct v v := by
      change dotProduct (Matrix.J (Fin m) ℝ *ᵥ v) (Matrix.J (Fin m) ℝ *ᵥ v) = _
      rw [dotProduct_J_mulVec_swap, J_mulVec_J_mulVec, dotProduct_neg, neg_neg]
    have hw₀ : ∃ w₀ : (Fin m ⊕ Fin m) → ℝ,
        dotProduct u (Matrix.J (Fin m) ℝ *ᵥ w₀) ≠ 0 ∧
        dotProduct w₀ (Matrix.J (Fin m) ℝ *ᵥ v) ≠ 0 := by
      by_cases h1 : dotProduct x₁ (Matrix.J (Fin m) ℝ *ᵥ v) ≠ 0
      · exact ⟨x₁, hx₁.symm ▸ huu, h1⟩
      · by_cases h2 : dotProduct u (Matrix.J (Fin m) ℝ *ᵥ x₂) ≠ 0
        · exact ⟨x₂, h2, hx₂.symm ▸ hvv⟩
        · push Not at h1 h2
          refine ⟨x₁ + x₂, ?_, ?_⟩
          · rw [Matrix.mulVec_add, dotProduct_add, hx₁, h2, add_zero]; exact huu
          · rw [add_dotProduct, h1, hx₂, zero_add]; exact hvv
    obtain ⟨w₀, hw₁, hw₂⟩ := hw₀
    obtain ⟨h₁, hh₁⟩ := exists_symp_mulVec_eq_of_omega_ne hw₁
    obtain ⟨h₂, hh₂⟩ := exists_symp_mulVec_eq_of_omega_ne hw₂
    exact ⟨h₂ * h₁, by rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hh₁, hh₂]⟩

private lemma exists_symplecticGroup_last_rows {m : ℕ}
    {y w : (Fin (m + 1) ⊕ Fin (m + 1)) → ℝ} (hdot : dotProduct y w ≠ 0) :
    ∃ g : Matrix.symplecticGroup (Fin (m + 1)) ℝ,
      (∀ c, g.1 (Sum.inl (Fin.last m)) c =
        (Matrix.J (Fin (m + 1)) ℝ *ᵥ y) c) ∧
      (∀ c, g.1 (Sum.inr (Fin.last m)) c = -(dotProduct y w)⁻¹ * w c) := by
  let J₀ := Matrix.J (Fin (m + 1)) ℝ
  let s := dotProduct y w
  let u₁ := J₀ *ᵥ y
  let u₂ := -s⁻¹ • w
  let e₁ : (Fin (m + 1) ⊕ Fin (m + 1)) → ℝ := Pi.single (Sum.inl (Fin.last m)) 1
  let e₂ : (Fin (m + 1) ⊕ Fin (m + 1)) → ℝ := Pi.single (Sum.inr (Fin.last m)) 1
  have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ hdot <| by
    have hy : y = 0 := by
      have h := congrArg (J₀ *ᵥ ·) h0
      rw [J_mulVec_J_mulVec, Matrix.mulVec_zero, neg_eq_zero] at h; exact h
    simp [hy]
  have he₁_ne : e₁ ≠ 0 := fun h0 ↦ by simpa [e₁] using congrFun h0 (Sum.inl (Fin.last m))
  have hJe₂ : J₀ *ᵥ e₂ = -e₁ := by
    ext r; rcases r with a | a <;>
      simp [J₀, e₁, e₂, Matrix.J, Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply,
        eq_comm]
  have he₁₂ : dotProduct e₁ (J₀ *ᵥ e₂) = -1 := by simp [hJe₂, e₁]
  have hu₁₂ : dotProduct u₁ (J₀ *ᵥ u₂) = -1 := by
    change dotProduct (J₀ *ᵥ y) (J₀ *ᵥ (-s⁻¹ • w)) = -1
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
      dotProduct_J_mulVec_swap, J_mulVec_J_mulVec, dotProduct_neg, neg_neg,
      dotProduct_comm w y, neg_mul, inv_mul_cancel₀ hdot]
  obtain ⟨h₁, hh₁⟩ := exists_symp_mulVec_eq hu₁_ne he₁_ne
  let w' := h₁.1 *ᵥ u₂
  have he₁w' : dotProduct e₁ (J₀ *ᵥ w') = -1 := by
    rw [← hh₁, dotProduct_J_mulVec_symplectic, hu₁₂]
  have hh₂_ex : ∃ h₂ : Matrix.symplecticGroup (Fin (m + 1)) ℝ,
      h₂.1 *ᵥ e₁ = e₁ ∧ h₂.1 *ᵥ w' = e₂ := by
    by_cases hw' : dotProduct w' (J₀ *ᵥ e₂) ≠ 0
    · refine ⟨sympTransvection (w' - e₂) (dotProduct w' (J₀ *ᵥ e₂))⁻¹, ?_, ?_⟩
      · rw [sympTransvection_mulVec]
        have hzero : dotProduct (w' - e₂) (J₀ *ᵥ e₁) = 0 := by
          rw [sub_dotProduct, dotProduct_J_mulVec_swap e₁ w', dotProduct_J_mulVec_swap e₁ e₂,
            he₁w', he₁₂]; ring
        rw [show Matrix.J (Fin (m + 1)) ℝ = J₀ from rfl, hzero, mul_zero, zero_smul, sub_zero]
      · rw [sympTransvection_mulVec, sub_dotProduct, dotProduct_J_mulVec_self, zero_sub,
          dotProduct_J_mulVec_swap w' e₂, neg_neg, inv_mul_cancel₀ hw', one_smul, sub_sub_cancel]
    · push Not at hw'
      let S := sympTransvection e₁ (-1)
      let w'' := S.1 *ᵥ w'
      have hSe₁ : S.1 *ᵥ e₁ = e₁ := by
        simp [S, sympTransvection_mulVec, dotProduct_J_mulVec_self]
      have hw''_eq : w'' = w' - e₁ := by
        rw [show w'' = S.1 *ᵥ w' from rfl, sympTransvection_mulVec,
          show Matrix.J (Fin (m + 1)) ℝ = J₀ from rfl, he₁w']
        simp [sub_eq_add_neg]
      have hw''_e₂ : dotProduct w'' (J₀ *ᵥ e₂) = 1 := by
        rw [hw''_eq, sub_dotProduct, hw', he₁₂]; ring
      let T₂ := sympTransvection (w'' - e₂) 1
      refine ⟨T₂ * S, ?_, ?_⟩
      · rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hSe₁]
        simp only [T₂, sympTransvection_mulVec, sub_dotProduct, hw''_eq,
          dotProduct_J_mulVec_self]
        rw [show Matrix.J (Fin (m + 1)) ℝ = J₀ from rfl,
          dotProduct_J_mulVec_swap e₁ w', dotProduct_J_mulVec_swap e₁ e₂, he₁w', he₁₂]
        simp
      · rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
        change T₂.1 *ᵥ w'' = e₂
        rw [sympTransvection_mulVec, sub_dotProduct, dotProduct_J_mulVec_self, zero_sub,
          dotProduct_J_mulVec_swap w'' e₂, show Matrix.J (Fin (m + 1)) ℝ = J₀ from rfl, hw''_e₂]
        simp [sub_sub_cancel]
  obtain ⟨h₂, hh₂_e₁, hh₂_w'⟩ := hh₂_ex
  let H := h₂ * h₁
  have hH₁ : H.1 *ᵥ u₁ = e₁ := by
    rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hh₁, hh₂_e₁]
  have hH₂ : H.1 *ᵥ u₂ = e₂ := by
    rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]; exact hh₂_w'
  have hinvH : (H⁻¹).1 * H.1 = 1 :=
    congrArg Subtype.val (inv_mul_cancel H)
  refine ⟨⟨(H⁻¹).1ᵀ, SymplecticGroup.transpose_mem (H⁻¹).2⟩, fun c ↦ ?_, fun c ↦ ?_⟩
  · have hcol : (H⁻¹).1 *ᵥ e₁ = u₁ := by
      rw [← hH₁, Matrix.mulVec_mulVec, hinvH, Matrix.one_mulVec]
    simpa [e₁, u₁, J₀, Matrix.mulVec] using congrFun hcol c
  · have hcol : (H⁻¹).1 *ᵥ e₂ = u₂ := by
      rw [← hH₂, Matrix.mulVec_mulVec, hinvH, Matrix.one_mulVec]
    simpa [e₂, u₂, s, Matrix.mulVec] using congrFun hcol c

private def formalBilinearLaplacian {S : Type*} [CommRing S] (α : Type*) [Fintype α] :
    MvPolynomial (α ⊕ α) S →ₗ[S] MvPolynomial (α ⊕ α) S :=
  ∑ c : α, (MvPolynomial.pderiv (Sum.inl c)).toLinearMap.comp
    (MvPolynomial.pderiv (Sum.inr c)).toLinearMap

private lemma formalBilinearLaplacian_mul {S : Type*} [CommRing S] (α : Type*) [Fintype α]
    (f g : MvPolynomial (α ⊕ α) S) :
    formalBilinearLaplacian α (f * g) =
      formalBilinearLaplacian α f * g +
        (∑ c : α, MvPolynomial.pderiv (Sum.inl c) f * MvPolynomial.pderiv (Sum.inr c) g) +
        (∑ c : α, MvPolynomial.pderiv (Sum.inr c) f * MvPolynomial.pderiv (Sum.inl c) g) +
        f * formalBilinearLaplacian α g := by
  simp only [formalBilinearLaplacian, LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_comp,
    Function.comp_apply, Derivation.coeFn_coe, MvPolynomial.pderiv_mul, map_add, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma pderiv_inl_bilinearForm {S : Type*} [CommRing S] {α : Type*} [Fintype α]
    (c : α) :
    MvPolynomial.pderiv (Sum.inl c)
        (∑ a : α, (MvPolynomial.X (Sum.inl a) : MvPolynomial (α ⊕ α) S) *
          MvPolynomial.X (Sum.inr a)) =
      MvPolynomial.X (Sum.inr c) := by
  classical
  rw [map_sum, Finset.sum_eq_single c (fun a _ hac ↦ by
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (Sum.inl_injective.ne hac),
      MvPolynomial.pderiv_X_of_ne Sum.inr_ne_inl, zero_mul, mul_zero, add_zero]) (by simp)]
  rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self,
    MvPolynomial.pderiv_X_of_ne Sum.inr_ne_inl, one_mul, mul_zero, add_zero]

private lemma pderiv_inr_bilinearForm {S : Type*} [CommRing S] {α : Type*} [Fintype α]
    (c : α) :
    MvPolynomial.pderiv (Sum.inr c)
        (∑ a : α, (MvPolynomial.X (Sum.inl a) : MvPolynomial (α ⊕ α) S) *
          MvPolynomial.X (Sum.inr a)) =
      MvPolynomial.X (Sum.inl c) := by
  classical
  rw [map_sum, Finset.sum_eq_single c (fun a _ hac ↦ by
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne Sum.inl_ne_inr,
      MvPolynomial.pderiv_X_of_ne (Sum.inr_injective.ne hac), zero_mul, mul_zero, add_zero])
    (by simp)]
  rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne Sum.inl_ne_inr,
    MvPolynomial.pderiv_X_self, zero_mul, mul_one, zero_add]

private lemma formalBilinearLaplacian_pow {S : Type*} [CommRing S] (α : Type*) [Fintype α] :
    ∀ k : ℕ,
      formalBilinearLaplacian α
          ((∑ a : α, (MvPolynomial.X (Sum.inl a) : MvPolynomial (α ⊕ α) S) *
            MvPolynomial.X (Sum.inr a)) ^ (k + 1)) =
        (((k + 1) * (k + Fintype.card α) : ℕ) : S) •
          (∑ a : α, (MvPolynomial.X (Sum.inl a) : MvPolynomial (α ⊕ α) S) *
            MvPolynomial.X (Sum.inr a)) ^ k
  | 0 => by
    rw [pow_one, pow_zero]
    simp only [formalBilinearLaplacian, LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_comp,
      Function.comp_apply, Derivation.coeFn_coe, pderiv_inr_bilinearForm,
      MvPolynomial.pderiv_X_self, Finset.sum_const, Finset.card_univ, one_mul, zero_add,
      Nat.cast_smul_eq_nsmul]
  | k + 1 => by
    let q : MvPolynomial (α ⊕ α) S :=
      ∑ a : α, MvPolynomial.X (Sum.inl a) * MvPolynomial.X (Sum.inr a)
    change formalBilinearLaplacian α (q ^ (k + 2)) = _
    rw [pow_succ, formalBilinearLaplacian_mul]
    have hq1 : formalBilinearLaplacian α q = (Fintype.card α : S) • 1 := by
      simpa only [pow_one, pow_zero, one_mul, zero_add] using
        formalBilinearLaplacian_pow (S := S) α 0
    have hc1 : ∑ c : α, MvPolynomial.pderiv (Sum.inl c) (q ^ (k + 1)) *
        MvPolynomial.pderiv (Sum.inr c) q = ((k + 1 : ℕ) : S) • q ^ (k + 1) := by
      have ht : ∀ c : α, MvPolynomial.pderiv (Sum.inl c) (q ^ (k + 1)) *
          MvPolynomial.pderiv (Sum.inr c) q =
          ((k + 1 : ℕ) : S) • (q ^ k * (MvPolynomial.X (Sum.inl c) * MvPolynomial.X (Sum.inr c))) :=
        fun c ↦ by
          rw [MvPolynomial.pderiv_pow, pderiv_inl_bilinearForm, pderiv_inr_bilinearForm,
            Nat.cast_smul_eq_nsmul, nsmul_eq_mul]; push_cast; ring
      simp_rw [ht, ← Finset.smul_sum, ← Finset.mul_sum]; rw [pow_succ]
    have hc2 : ∑ c : α, MvPolynomial.pderiv (Sum.inr c) (q ^ (k + 1)) *
        MvPolynomial.pderiv (Sum.inl c) q = ((k + 1 : ℕ) : S) • q ^ (k + 1) := by
      have ht : ∀ c : α, MvPolynomial.pderiv (Sum.inr c) (q ^ (k + 1)) *
          MvPolynomial.pderiv (Sum.inl c) q =
          ((k + 1 : ℕ) : S) • (q ^ k * (MvPolynomial.X (Sum.inl c) * MvPolynomial.X (Sum.inr c))) :=
        fun c ↦ by
          rw [MvPolynomial.pderiv_pow, pderiv_inl_bilinearForm, pderiv_inr_bilinearForm,
            Nat.cast_smul_eq_nsmul, nsmul_eq_mul]; push_cast; ring
      simp_rw [ht, ← Finset.smul_sum, ← Finset.mul_sum]; rw [pow_succ]
    rw [formalBilinearLaplacian_pow α k, hq1, hc1, hc2, smul_mul_assoc, ← pow_succ,
      mul_smul_comm, mul_one]
    simp only [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]; push_cast; ring

private lemma formalBilinearLaplacian_iter_pow {S : Type*} [CommRing S] (α : Type*) [Fintype α] :
    ∀ N : ℕ,
      (formalBilinearLaplacian α)^[N]
          ((∑ a : α, (MvPolynomial.X (Sum.inl a) : MvPolynomial (α ⊕ α) S) *
            MvPolynomial.X (Sum.inr a)) ^ N) =
        ((∏ k ∈ Finset.range N, ((k + 1) * (k + Fintype.card α)) : ℕ) : S) • 1
  | 0 => by simp
  | N + 1 => by
    have hsmul : ∀ (r : S) (f : MvPolynomial (α ⊕ α) S),
        (formalBilinearLaplacian α)^[N] (r • f) =
          r • (formalBilinearLaplacian α)^[N] f := fun r f ↦ by
      induction N with
      | zero => rfl
      | succ _ ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]
    rw [Function.iterate_succ_apply, formalBilinearLaplacian_pow, hsmul,
      formalBilinearLaplacian_iter_pow α N, Finset.prod_range_succ, smul_smul]
    congr 1; push_cast; ring

private def sympLinForm₁ (m d : ℕ) (i : Fin d) :
    MvPolynomial ((Fin (m + 1) ⊕ Fin (m + 1)) ⊕ (Fin (m + 1) ⊕ Fin (m + 1)))
      (MvPolynomial ((Fin (m + 1) ⊕ Fin (m + 1)) × Fin d) ℝ) :=
  ∑ b : Fin (m + 1) ⊕ Fin (m + 1),
    MvPolynomial.C (∑ a : Fin (m + 1) ⊕ Fin (m + 1),
      MvPolynomial.C (Matrix.J (Fin (m + 1)) ℝ a b) * MvPolynomial.X (a, i)) *
    MvPolynomial.X (Sum.inl b)

private def sympLinForm₂ (m d : ℕ) (j : Fin d) :
    MvPolynomial ((Fin (m + 1) ⊕ Fin (m + 1)) ⊕ (Fin (m + 1) ⊕ Fin (m + 1)))
      (MvPolynomial ((Fin (m + 1) ⊕ Fin (m + 1)) × Fin d) ℝ) :=
  ∑ b : Fin (m + 1) ⊕ Fin (m + 1),
    MvPolynomial.C (-MvPolynomial.X (b, j)) * MvPolynomial.X (Sum.inr b)

private lemma pderiv_inl_sympLinForm₁ (m d : ℕ) (c : Fin (m + 1) ⊕ Fin (m + 1)) (i : Fin d) :
    MvPolynomial.pderiv (Sum.inl c) (sympLinForm₁ m d i) =
      MvPolynomial.C (∑ a : Fin (m + 1) ⊕ Fin (m + 1),
        MvPolynomial.C (Matrix.J (Fin (m + 1)) ℝ a c) * MvPolynomial.X (a, i)) := by
  rw [sympLinForm₁, map_sum, Finset.sum_eq_single c (fun b _ hbc ↦ by
    rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_of_ne (Sum.inl_injective.ne hbc),
      mul_zero]) (by simp)]
  rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_self, mul_one]

private lemma pderiv_inr_sympLinForm₁ (m d : ℕ) (c : Fin (m + 1) ⊕ Fin (m + 1)) (i : Fin d) :
    MvPolynomial.pderiv (Sum.inr c) (sympLinForm₁ m d i) = 0 := by
  rw [sympLinForm₁, map_sum]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_of_ne Sum.inl_ne_inr, mul_zero]

private lemma pderiv_inr_sympLinForm₂ (m d : ℕ) (c : Fin (m + 1) ⊕ Fin (m + 1)) (j : Fin d) :
    MvPolynomial.pderiv (Sum.inr c) (sympLinForm₂ m d j) =
      MvPolynomial.C (-MvPolynomial.X (c, j)) := by
  rw [sympLinForm₂, map_sum, Finset.sum_eq_single c (fun b _ hbc ↦ by
    rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_of_ne (Sum.inr_injective.ne hbc),
      mul_zero]) (by simp)]
  rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_self, mul_one]

private lemma pderiv_inl_sympLinForm₂ (m d : ℕ) (c : Fin (m + 1) ⊕ Fin (m + 1)) (j : Fin d) :
    MvPolynomial.pderiv (Sum.inl c) (sympLinForm₂ m d j) = 0 := by
  rw [sympLinForm₂, map_sum]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_of_ne Sum.inr_ne_inl, mul_zero]

private lemma pderiv_inr_prod_sympLinForm₁ (m d : ℕ) (c : Fin (m + 1) ⊕ Fin (m + 1))
    (l₁ : List (Fin d)) :
    MvPolynomial.pderiv (Sum.inr c) (l₁.map (sympLinForm₁ m d)).prod = 0 := by
  induction l₁ with
  | nil => simp
  | cons i ls ih => simp [pderiv_inr_sympLinForm₁, ih]

private lemma pderiv_inl_prod_sympLinForm₂ (m d : ℕ) (c : Fin (m + 1) ⊕ Fin (m + 1))
    (l₂ : List (Fin d)) :
    MvPolynomial.pderiv (Sum.inl c) (l₂.map (sympLinForm₂ m d)).prod = 0 := by
  induction l₂ with
  | nil => simp
  | cons j ls ih => simp [pderiv_inl_sympLinForm₂, ih]

private lemma euler_sympLinForm₁ (m d : ℕ) (l₁ : List (Fin d)) :
    ∑ c : Fin (m + 1) ⊕ Fin (m + 1),
        MvPolynomial.X (Sum.inl c) *
          MvPolynomial.pderiv (Sum.inl c) (l₁.map (sympLinForm₁ m d)).prod =
      (l₁.length : MvPolynomial ((Fin (m + 1) ⊕ Fin (m + 1)) × Fin d) ℝ) •
        (l₁.map (sympLinForm₁ m d)).prod := by
  induction l₁ with
  | nil => simp
  | cons i ls ih =>
    simp only [List.map_cons, List.prod_cons, MvPolynomial.pderiv_mul, mul_add,
      Finset.sum_add_distrib, List.length_cons, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    have h1 : ∑ c : Fin (m + 1) ⊕ Fin (m + 1), MvPolynomial.X (Sum.inl c) *
        (MvPolynomial.pderiv (Sum.inl c) (sympLinForm₁ m d i) *
          (ls.map (sympLinForm₁ m d)).prod) =
        sympLinForm₁ m d i * (ls.map (sympLinForm₁ m d)).prod := by
      simp_rw [← mul_assoc, ← Finset.sum_mul, pderiv_inl_sympLinForm₁,
        mul_comm (MvPolynomial.X _)]; rfl
    have h2 : ∑ c : Fin (m + 1) ⊕ Fin (m + 1), MvPolynomial.X (Sum.inl c) *
        (sympLinForm₁ m d i * MvPolynomial.pderiv (Sum.inl c) (ls.map (sympLinForm₁ m d)).prod) =
        (ls.length : MvPolynomial ((Fin (m + 1) ⊕ Fin (m + 1)) × Fin d) ℝ) •
          (sympLinForm₁ m d i * (ls.map (sympLinForm₁ m d)).prod) := by
      simp_rw [mul_left_comm (MvPolynomial.X _) (sympLinForm₁ m d i), ← Finset.mul_sum, ih,
        Algebra.mul_smul_comm]
    rw [h1, h2]; exact add_comm _ _

private lemma euler_sympLinForm₂ (m d : ℕ) (l₂ : List (Fin d)) :
    ∑ c : Fin (m + 1) ⊕ Fin (m + 1),
        MvPolynomial.X (Sum.inr c) *
          MvPolynomial.pderiv (Sum.inr c) (l₂.map (sympLinForm₂ m d)).prod =
      (l₂.length : MvPolynomial ((Fin (m + 1) ⊕ Fin (m + 1)) × Fin d) ℝ) •
        (l₂.map (sympLinForm₂ m d)).prod := by
  induction l₂ with
  | nil => simp
  | cons j ls ih =>
    simp only [List.map_cons, List.prod_cons, MvPolynomial.pderiv_mul, mul_add,
      Finset.sum_add_distrib, List.length_cons, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    have h1 : ∑ c : Fin (m + 1) ⊕ Fin (m + 1), MvPolynomial.X (Sum.inr c) *
        (MvPolynomial.pderiv (Sum.inr c) (sympLinForm₂ m d j) *
          (ls.map (sympLinForm₂ m d)).prod) =
        sympLinForm₂ m d j * (ls.map (sympLinForm₂ m d)).prod := by
      simp_rw [← mul_assoc, ← Finset.sum_mul, pderiv_inr_sympLinForm₂,
        mul_comm (MvPolynomial.X _)]; rfl
    have h2 : ∑ c : Fin (m + 1) ⊕ Fin (m + 1), MvPolynomial.X (Sum.inr c) *
        (sympLinForm₂ m d j * MvPolynomial.pderiv (Sum.inr c) (ls.map (sympLinForm₂ m d)).prod) =
        (ls.length : MvPolynomial ((Fin (m + 1) ⊕ Fin (m + 1)) × Fin d) ℝ) •
          (sympLinForm₂ m d j * (ls.map (sympLinForm₂ m d)).prod) := by
      simp_rw [mul_left_comm (MvPolynomial.X _) (sympLinForm₂ m d j), ← Finset.mul_sum, ih,
        Algebra.mul_smul_comm]
    rw [h1, h2]; exact add_comm _ _

private lemma formalBilinearLaplacian_prod_sympLinForms (m d : ℕ) (l₁ l₂ : List (Fin d)) :
    formalBilinearLaplacian (Fin (m + 1) ⊕ Fin (m + 1))
        ((l₁.map (sympLinForm₁ m d)).prod * (l₂.map (sympLinForm₂ m d)).prod) ∈
      Submodule.span ℝ
        { f : MvPolynomial ((Fin (m + 1) ⊕ Fin (m + 1)) ⊕ (Fin (m + 1) ⊕ Fin (m + 1)))
            (MvPolynomial ((Fin (m + 1) ⊕ Fin (m + 1)) × Fin d) ℝ) |
          ∃ (b : MvPolynomial ((Fin (m + 1) ⊕ Fin (m + 1)) × Fin d) ℝ)
            (l₁' l₂' : List (Fin d)),
            b ∈ symplecticGramSubalgebra (m + 1) d ∧
            l₁'.length = l₁.length - 1 ∧ l₂'.length = l₂.length - 1 ∧
            f = MvPolynomial.C b * (l₁'.map (sympLinForm₁ m d)).prod *
              (l₂'.map (sympLinForm₂ m d)).prod } := by
  let α := Fin (m + 1) ⊕ Fin (m + 1)
  let R := MvPolynomial (α × Fin d) ℝ
  let W (r₁ r₂ : ℕ) := Submodule.span ℝ { f : MvPolynomial (α ⊕ α) R |
    ∃ (b : R) (l₁' l₂' : List (Fin d)),
      b ∈ symplecticGramSubalgebra (m + 1) d ∧ l₁'.length = r₁ ∧ l₂'.length = r₂ ∧
      f = MvPolynomial.C b * (l₁'.map (sympLinForm₁ m d)).prod *
        (l₂'.map (sympLinForm₂ m d)).prod }
  have hW_mul₁ : ∀ {r₁ r₂ : ℕ} {f} (i : Fin d), f ∈ W r₁ r₂ →
      sympLinForm₁ m d i * f ∈ W (r₁ + 1) r₂ := fun i hf ↦
    Submodule.span_induction (fun _ ⟨b, l₁', l₂', hb, hl₁, hl₂, hfeq⟩ ↦ hfeq ▸ Submodule.subset_span
        ⟨b, i :: l₁', l₂', hb, by simp [hl₁], hl₂, by simp; ring⟩)
      (by simp) (fun _ _ _ _ hx hy ↦ by rw [mul_add]; exact Submodule.add_mem _ hx hy)
      (fun _ _ _ hx ↦ by rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ _ hx) hf
  have hW_mul₂ : ∀ {r₁ r₂ : ℕ} {f} (j : Fin d), f ∈ W r₁ r₂ →
      sympLinForm₂ m d j * f ∈ W r₁ (r₂ + 1) := fun j hf ↦
    Submodule.span_induction (fun _ ⟨b, l₁', l₂', hb, hl₁, hl₂, hfeq⟩ ↦ hfeq ▸ Submodule.subset_span
        ⟨b, l₁', j :: l₂', hb, hl₁, by simp [hl₂], by simp; ring⟩)
      (by simp) (fun _ _ _ _ hx hy ↦ by rw [mul_add]; exact Submodule.add_mem _ hx hy)
      (fun _ _ _ hx ↦ by rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ _ hx) hf
  have hW_mul₁_list : ∀ (ls : List (Fin d)) {r₂ : ℕ} {f}, f ∈ W 0 r₂ →
      f * (ls.map (sympLinForm₁ m d)).prod ∈ W ls.length r₂ := by
    intro ls; induction ls with
    | nil => intro _ _ hf; simpa using hf
    | cons i ls ih =>
      intro _ f hf
      rw [List.map_cons, List.prod_cons, ← mul_assoc, mul_comm f (sympLinForm₁ m d i), mul_assoc,
        List.length_cons]
      exact Submodule.span_induction
        (fun _ ⟨b, l₁', l₂', hb, hl₁, hl₂, hfeq⟩ ↦ hfeq ▸ Submodule.subset_span
          ⟨b, i :: l₁', l₂', hb, by simp [hl₁], hl₂, by simp; ring⟩)
        (by simp) (fun _ _ _ _ hx hy ↦ by rw [mul_add]; exact Submodule.add_mem _ hx hy)
        (fun _ _ _ hx ↦ by rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ _ hx) (ih hf)
  have hdot₁ : ∀ (i : Fin d) (ls₂ : List (Fin d)),
      ∑ c : α, MvPolynomial.pderiv (Sum.inl c) (sympLinForm₁ m d i) *
        MvPolynomial.pderiv (Sum.inr c) (ls₂.map (sympLinForm₂ m d)).prod ∈
      W 0 (ls₂.length - 1) := fun i ls₂ ↦ by
    induction ls₂ with
    | nil => simp
    | cons j ls ih =>
      simp only [List.map_cons, List.prod_cons, MvPolynomial.pderiv_mul, mul_add,
        Finset.sum_add_distrib, List.length_cons, Nat.add_sub_cancel]
      refine Submodule.add_mem _ ?_ ?_
      · have hhead : ∑ c : α, MvPolynomial.pderiv (Sum.inl c) (sympLinForm₁ m d i) *
            (MvPolynomial.pderiv (Sum.inr c) (sympLinForm₂ m d j) *
              (ls.map (sympLinForm₂ m d)).prod) =
            MvPolynomial.C (-symplecticGramPoly (m + 1) d i j) *
              (ls.map (sympLinForm₂ m d)).prod := by
          trans (∑ c : Fin (m + 1) ⊕ Fin (m + 1),
              MvPolynomial.pderiv (Sum.inl c) (sympLinForm₁ m d i) *
                MvPolynomial.pderiv (Sum.inr c) (sympLinForm₂ m d j)) *
              (ls.map (sympLinForm₂ m d)).prod
          · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
          · congr 1
            simp_rw [pderiv_inl_sympLinForm₁, pderiv_inr_sympLinForm₂, ← map_mul, ← map_sum]
            congr 1; simp only [symplecticGramPoly_def, Finset.sum_mul, mul_neg,
              Finset.sum_neg_distrib]; rw [Finset.sum_comm]
        rw [hhead]
        exact Submodule.subset_span ⟨-symplecticGramPoly (m + 1) d i j, [], ls,
          Subalgebra.neg_mem _ (symplecticGramPoly_mem_symplecticGramSubalgebra (m + 1) d i j),
          rfl, rfl, by simp⟩
      · cases ls with
        | nil => simp
        | cons j' ls' =>
          simp_rw [mul_left_comm (MvPolynomial.pderiv _ (sympLinForm₁ m d i))
            (sympLinForm₂ m d j), ← Finset.mul_sum]
          rw [show (j' :: ls').length = (j' :: ls').length - 1 + 1 by simp]
          exact hW_mul₂ j ih
  have hlap_zero₁ : ∀ ls₁ : List (Fin d),
      formalBilinearLaplacian α (ls₁.map (sympLinForm₁ m d)).prod = 0 := fun ls₁ ↦ by
    simp only [formalBilinearLaplacian, LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_comp,
      Function.comp_apply, Derivation.coeFn_coe]
    exact Finset.sum_eq_zero fun c _ ↦ by rw [pderiv_inr_prod_sympLinForm₁ m d c, map_zero]
  have hlap_zero₂ : ∀ ls₂ : List (Fin d),
      formalBilinearLaplacian α (ls₂.map (sympLinForm₂ m d)).prod = 0 := fun ls₂ ↦ by
    simp only [formalBilinearLaplacian, LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_comp,
      Function.comp_apply, Derivation.coeFn_coe]
    exact Finset.sum_eq_zero fun c _ ↦ by
      rw [MvPolynomial.pderiv_comm, pderiv_inl_prod_sympLinForm₂ m d c, map_zero]
  rw [formalBilinearLaplacian_mul, hlap_zero₁, hlap_zero₂, zero_mul, mul_zero, zero_add, add_zero,
    show (∑ c : α, MvPolynomial.pderiv (Sum.inr c) (l₁.map (sympLinForm₁ m d)).prod *
        MvPolynomial.pderiv (Sum.inl c) (l₂.map (sympLinForm₂ m d)).prod) = 0 from
      Finset.sum_eq_zero fun c _ ↦ by rw [pderiv_inr_prod_sympLinForm₁ m d c, zero_mul], add_zero]
  change ∑ c : α, MvPolynomial.pderiv (Sum.inl c) (l₁.map (sympLinForm₁ m d)).prod *
    MvPolynomial.pderiv (Sum.inr c) (l₂.map (sympLinForm₂ m d)).prod ∈
    W (l₁.length - 1) (l₂.length - 1)
  induction l₁ with
  | nil => simp
  | cons i ls₁ ih =>
    cases l₂ with
    | nil => simp
    | cons j ls₂ =>
      rw [show ((i :: ls₁).map (sympLinForm₁ m d)).prod =
          sympLinForm₁ m d i * (ls₁.map (sympLinForm₁ m d)).prod by simp]
      simp only [MvPolynomial.pderiv_mul, add_mul, Finset.sum_add_distrib,
        List.length_cons, Nat.add_sub_cancel]
      refine Submodule.add_mem _ ?_ ?_
      · have h1 : ∑ c : α, MvPolynomial.pderiv (Sum.inl c) (sympLinForm₁ m d i) *
            (ls₁.map (sympLinForm₁ m d)).prod *
            MvPolynomial.pderiv (Sum.inr c) (((j :: ls₂).map (sympLinForm₂ m d)).prod) =
            (∑ c : α, MvPolynomial.pderiv (Sum.inl c) (sympLinForm₁ m d i) *
              MvPolynomial.pderiv (Sum.inr c) (((j :: ls₂).map (sympLinForm₂ m d)).prod)) *
              (ls₁.map (sympLinForm₁ m d)).prod := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [h1]; simpa using hW_mul₁_list ls₁ (hdot₁ i (j :: ls₂))
      · cases ls₁ with
        | nil => simp
        | cons i' ls₁' =>
          have h2 : ∑ c : α, sympLinForm₁ m d i *
              MvPolynomial.pderiv (Sum.inl c) (((i' :: ls₁').map (sympLinForm₁ m d)).prod) *
              MvPolynomial.pderiv (Sum.inr c) (((j :: ls₂).map (sympLinForm₂ m d)).prod) =
              sympLinForm₁ m d i * ∑ c : α,
                MvPolynomial.pderiv (Sum.inl c) (((i' :: ls₁').map (sympLinForm₁ m d)).prod) *
                MvPolynomial.pderiv (Sum.inr c) (((j :: ls₂).map (sympLinForm₂ m d)).prod) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [h2, show (i' :: ls₁').length = (i' :: ls₁').length - 1 + 1 by simp]
          exact hW_mul₁ i (by simpa using ih)

private lemma formalBilinearLaplacian_step {m d K : ℕ}
    {P : MvPolynomial ((Fin (m + 1) ⊕ Fin (m + 1)) × Fin d) ℝ}
    {N : ℕ} {a : Fin K → MvPolynomial ((Fin (m + 1) ⊕ Fin (m + 1)) × Fin d) ℝ}
    {p : Fin K → ℕ} {l₁ l₂ : Fin K → List (Fin d)}
    (hT : ∀ t : Fin K, a t ∈ symplecticGramSubalgebra (m + 1) d ∧
      (l₁ t).length = p t ∧ (l₂ t).length = p t ∧ p t ≤ N)
    (hEq : MvPolynomial.C P * (∑ c : Fin (m + 1) ⊕ Fin (m + 1),
        MvPolynomial.X (Sum.inl c) * MvPolynomial.X (Sum.inr c)) ^ N =
      ∑ t : Fin K, MvPolynomial.C (a t) * (∑ c : Fin (m + 1) ⊕ Fin (m + 1),
        MvPolynomial.X (Sum.inl c) * MvPolynomial.X (Sum.inr c)) ^ (N - p t) *
        ((l₁ t).map (sympLinForm₁ m d)).prod * ((l₂ t).map (sympLinForm₂ m d)).prod) :
    P ∈ symplecticGramSubalgebra (m + 1) d := by
  classical
  let α := Fin (m + 1) ⊕ Fin (m + 1)
  let R := MvPolynomial (α × Fin d) ℝ
  let A := symplecticGramSubalgebra (m + 1) d
  let q : MvPolynomial (α ⊕ α) R := ∑ c : α, MvPolynomial.X (Sum.inl c) * MvPolynomial.X (Sum.inr c)
  let V (M : ℕ) : Submodule ℝ (MvPolynomial (α ⊕ α) R) :=
    Submodule.span ℝ { f | ∃ (b : R) (k r : ℕ) (s₁ s₂ : List (Fin d)),
      b ∈ A ∧ s₁.length = r ∧ s₂.length = r ∧ k + r = M ∧
      f = MvPolynomial.C b * q ^ k *
        (s₁.map (sympLinForm₁ m d)).prod * (s₂.map (sympLinForm₂ m d)).prod }
  have hlap_V : ∀ {M : ℕ} {f}, f ∈ V (M + 1) → formalBilinearLaplacian α f ∈ V M := by
    intro M f hf
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun _ _ _ hx ↦ by rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ _ hx) hf
    rintro _ ⟨b, k, r, s₁, s₂, hb, hs₁, hs₂, hkr, rfl⟩
    rw [show MvPolynomial.C b * q ^ k * (s₁.map (sympLinForm₁ m d)).prod *
          (s₂.map (sympLinForm₂ m d)).prod =
        b • (q ^ k * ((s₁.map (sympLinForm₁ m d)).prod *
          (s₂.map (sympLinForm₂ m d)).prod)) by rw [MvPolynomial.smul_eq_C_mul]; ring,
      map_smul, MvPolynomial.smul_eq_C_mul, formalBilinearLaplacian_mul, mul_add, mul_add, mul_add]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · cases k with
      | zero => simp [formalBilinearLaplacian]
      | succ k' =>
        rw [formalBilinearLaplacian_pow, smul_mul_assoc, Algebra.mul_smul_comm,
          Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, k', r, s₁, s₂, hb, hs₁, hs₂,
          by omega, by ring⟩)
    · cases k with
      | zero =>
        rw [pow_zero]; simp [show ∀ c : α, MvPolynomial.pderiv (Sum.inl c)
          (1 : MvPolynomial (α ⊕ α) R) = 0 from fun c ↦ by
            rw [← map_one MvPolynomial.C, MvPolynomial.pderiv_C]]
      | succ k' =>
        have hcross : ∑ c : α, MvPolynomial.pderiv (Sum.inl c) (q ^ (k' + 1)) *
            MvPolynomial.pderiv (Sum.inr c)
              ((s₁.map (sympLinForm₁ m d)).prod * (s₂.map (sympLinForm₂ m d)).prod) =
            (((k' + 1) * s₂.length : ℕ) : R) • (q ^ k' * ((s₁.map (sympLinForm₁ m d)).prod *
              (s₂.map (sympLinForm₂ m d)).prod)) := by
          have ht : ∀ c : α, MvPolynomial.pderiv (Sum.inl c) (q ^ (k' + 1)) *
              MvPolynomial.pderiv (Sum.inr c)
                ((s₁.map (sympLinForm₁ m d)).prod * (s₂.map (sympLinForm₂ m d)).prod) =
              ((k' + 1 : ℕ) : R) • (q ^ k' * (s₁.map (sympLinForm₁ m d)).prod *
                (MvPolynomial.X (Sum.inr c) *
                  MvPolynomial.pderiv (Sum.inr c) (s₂.map (sympLinForm₂ m d)).prod)) := fun c ↦ by
            rw [MvPolynomial.pderiv_pow, pderiv_inl_bilinearForm, MvPolynomial.pderiv_mul,
              pderiv_inr_prod_sympLinForm₁, zero_mul, zero_add, Nat.cast_smul_eq_nsmul,
              nsmul_eq_mul]; push_cast; ring
          simp_rw [ht, ← Finset.smul_sum, ← Finset.mul_sum]
          rw [euler_sympLinForm₂, Algebra.mul_smul_comm, smul_smul, ← Nat.cast_mul, mul_assoc]
        rw [hcross, show MvPolynomial.C b * ((((k' + 1) * s₂.length : ℕ) : R) •
            (q ^ k' * ((s₁.map (sympLinForm₁ m d)).prod * (s₂.map (sympLinForm₂ m d)).prod))) =
            (((k' + 1) * s₂.length : ℕ) : ℝ) • (MvPolynomial.C b * q ^ k' *
              (s₁.map (sympLinForm₁ m d)).prod * (s₂.map (sympLinForm₂ m d)).prod) by
          rw [mul_smul_comm, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul,
            nsmul_eq_mul]; ring]
        exact Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨b, k', r, s₁, s₂, hb, hs₁, hs₂, by omega, rfl⟩)
    · cases k with
      | zero =>
        rw [pow_zero]; simp [show ∀ c : α, MvPolynomial.pderiv (Sum.inr c)
          (1 : MvPolynomial (α ⊕ α) R) = 0 from fun c ↦ by
            rw [← map_one MvPolynomial.C, MvPolynomial.pderiv_C]]
      | succ k' =>
        have hcross : ∑ c : α, MvPolynomial.pderiv (Sum.inr c) (q ^ (k' + 1)) *
            MvPolynomial.pderiv (Sum.inl c)
              ((s₁.map (sympLinForm₁ m d)).prod * (s₂.map (sympLinForm₂ m d)).prod) =
            (((k' + 1) * s₁.length : ℕ) : R) • (q ^ k' * ((s₁.map (sympLinForm₁ m d)).prod *
              (s₂.map (sympLinForm₂ m d)).prod)) := by
          have ht : ∀ c : α, MvPolynomial.pderiv (Sum.inr c) (q ^ (k' + 1)) *
              MvPolynomial.pderiv (Sum.inl c)
                ((s₁.map (sympLinForm₁ m d)).prod * (s₂.map (sympLinForm₂ m d)).prod) =
              ((k' + 1 : ℕ) : R) • (q ^ k' * (s₂.map (sympLinForm₂ m d)).prod *
                (MvPolynomial.X (Sum.inl c) *
                  MvPolynomial.pderiv (Sum.inl c) (s₁.map (sympLinForm₁ m d)).prod)) := fun c ↦ by
            rw [MvPolynomial.pderiv_pow, pderiv_inr_bilinearForm, MvPolynomial.pderiv_mul,
              pderiv_inl_prod_sympLinForm₂, mul_zero, add_zero, Nat.cast_smul_eq_nsmul,
              nsmul_eq_mul]; push_cast; ring
          simp_rw [ht, ← Finset.smul_sum, ← Finset.mul_sum]
          rw [euler_sympLinForm₁, Algebra.mul_smul_comm, smul_smul, ← Nat.cast_mul]; congr 1; ring
        rw [hcross, show MvPolynomial.C b * ((((k' + 1) * s₁.length : ℕ) : R) •
            (q ^ k' * ((s₁.map (sympLinForm₁ m d)).prod * (s₂.map (sympLinForm₂ m d)).prod))) =
            (((k' + 1) * s₁.length : ℕ) : ℝ) • (MvPolynomial.C b * q ^ k' *
              (s₁.map (sympLinForm₁ m d)).prod * (s₂.map (sympLinForm₂ m d)).prod) by
          rw [mul_smul_comm, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul,
            nsmul_eq_mul]; ring]
        exact Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨b, k', r, s₁, s₂, hb, hs₁, hs₂, by omega, rfl⟩)
    · cases r with
      | zero =>
        obtain rfl := List.eq_nil_of_length_eq_zero hs₁
        obtain rfl := List.eq_nil_of_length_eq_zero hs₂; simp [formalBilinearLaplacian]
      | succ r' =>
        rw [← mul_assoc]
        exact Submodule.span_induction
          (fun _ ⟨b', s₁', s₂', hb', hl₁', hl₂', hfeq⟩ ↦ hfeq ▸ Submodule.subset_span
            ⟨b * b', k, r', s₁', s₂', A.mul_mem hb hb', by omega, by omega, by omega,
              by rw [map_mul]; ring⟩)
          (by simp) (fun _ _ _ _ hx hy ↦ by rw [mul_add]; exact Submodule.add_mem _ hx hy)
          (fun _ _ _ hx ↦ by rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ _ hx)
          (formalBilinearLaplacian_prod_sympLinForms m d s₁ s₂)
  have hlap_iter : ∀ {n : ℕ} {f}, f ∈ V n → (formalBilinearLaplacian α)^[n] f ∈ V 0 := fun {n} ↦ by
    induction n with
    | zero => exact id
    | succ n ih => exact fun hf ↦ by rw [Function.iterate_succ_apply]; exact ih (hlap_V hf)
  have hV0_const : ∀ {f}, f ∈ V 0 → MvPolynomial.constantCoeff f ∈ A := fun hf ↦
    Submodule.span_induction
      (by rintro _ ⟨b, k, r, s₁, s₂, hb, hs₁, hs₂, hkr, rfl⟩
          obtain ⟨rfl, rfl⟩ : k = 0 ∧ r = 0 := by omega
          obtain rfl := List.eq_nil_of_length_eq_zero hs₁
          obtain rfl := List.eq_nil_of_length_eq_zero hs₂; simpa using hb)
      (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact A.add_mem hx hy)
      (fun c _ _ hx ↦ by
        rw [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply ℝ R,
          MvPolynomial.algebraMap_eq, MvPolynomial.constantCoeff_C, ← Algebra.smul_def]
        exact A.smul_mem hx c) hf
  have hiter_C : ∀ n : ℕ, (formalBilinearLaplacian α)^[n] (MvPolynomial.C P * q ^ N) =
      MvPolynomial.C P * (formalBilinearLaplacian α)^[n] (q ^ N) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ _ ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        ← MvPolynomial.smul_eq_C_mul, map_smul, MvPolynomial.smul_eq_C_mul]
  have hLHS : (formalBilinearLaplacian α)^[N] (MvPolynomial.C P * q ^ N) ∈ V 0 := by
    rw [hEq]
    exact hlap_iter (Submodule.sum_mem _ fun t _ ↦
      Submodule.subset_span ⟨a t, N - p t, p t, l₁ t, l₂ t, (hT t).1, (hT t).2.1, (hT t).2.2.1,
        Nat.sub_add_cancel (hT t).2.2.2, rfl⟩)
  rw [hiter_C N, formalBilinearLaplacian_iter_pow] at hLHS
  let cNat : ℕ := ∏ k ∈ Finset.range N, ((k + 1) * (k + Fintype.card α))
  have hc_ne : (cNat : ℝ) ≠ 0 := by
    have hcard : 0 < Fintype.card α := by simp [α]
    exact Nat.cast_ne_zero.mpr (Finset.prod_pos fun k _ ↦ by positivity).ne'
  have hconst : (cNat : ℝ) • P ∈ A := by
    have hval := hV0_const hLHS
    rw [mul_smul_comm, mul_one, MvPolynomial.smul_eq_C_mul, map_mul,
      MvPolynomial.constantCoeff_C, MvPolynomial.constantCoeff_C] at hval
    simpa only [cNat, Nat.cast_smul_eq_nsmul, nsmul_eq_mul] using hval
  rw [← inv_smul_smul₀ hc_ne P]; exact A.smul_mem hconst _

private def splitSympEquiv (m d : ℕ) :
    ((Fin (m + 1) ⊕ Fin (m + 1)) × Fin d) ≃ (Fin d ⊕ Fin d) ⊕ ((Fin m ⊕ Fin m) × Fin d) where
  toFun
    | (Sum.inl a, i) => Fin.lastCases (Sum.inl (Sum.inl i)) (fun a₀ ↦ Sum.inr (Sum.inl a₀, i)) a
    | (Sum.inr a, i) => Fin.lastCases (Sum.inl (Sum.inr i)) (fun a₀ ↦ Sum.inr (Sum.inr a₀, i)) a
  invFun
    | Sum.inl (Sum.inl i) => (Sum.inl (Fin.last m), i)
    | Sum.inl (Sum.inr i) => (Sum.inr (Fin.last m), i)
    | Sum.inr (Sum.inl a₀, i) => (Sum.inl (Fin.castSucc a₀), i)
    | Sum.inr (Sum.inr a₀, i) => (Sum.inr (Fin.castSucc a₀), i)
  left_inv
    | (Sum.inl a, _) => Fin.lastCases (by simp) (fun _ ↦ by simp) a
    | (Sum.inr a, _) => Fin.lastCases (by simp) (fun _ ↦ by simp) a
  right_inv x := by rcases x with (i | j) | ⟨a | a, i⟩ <;> simp

private lemma coeff_aeval_scale {σ : Type*} [Fintype σ] (s : σ → ℝ)
    (q : MvPolynomial σ ℝ) (β : σ →₀ ℕ) :
    (MvPolynomial.aeval (fun i : σ ↦ s i • (MvPolynomial.X i : MvPolynomial σ ℝ)) q).coeff β =
      (∏ i : σ, s i ^ (β i)) * q.coeff β := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum q]
  rw [map_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ γ : σ →₀ ℕ,
      (MvPolynomial.aeval (fun i : σ ↦ s i • (MvPolynomial.X i : MvPolynomial σ ℝ))
        (MvPolynomial.monomial γ (q.coeff γ))).coeff β =
        if γ = β then (∏ i : σ, s i ^ (β i)) * q.coeff β else 0 := fun γ ↦ by
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    have hprod : (γ.prod fun i k ↦ (s i • (MvPolynomial.X i : MvPolynomial σ ℝ)) ^ k) =
        MvPolynomial.C (∏ i : σ, s i ^ (γ i)) * MvPolynomial.monomial γ (1 : ℝ) := by
      rw [Finsupp.prod, Finset.prod_congr rfl fun i _ ↦ show
        (s i • (MvPolynomial.X i : MvPolynomial σ ℝ)) ^ (γ i) =
          MvPolynomial.C (s i ^ (γ i)) * (MvPolynomial.X i) ^ (γ i) by
        rw [MvPolynomial.smul_eq_C_mul, mul_pow, ← map_pow],
        Finset.prod_mul_distrib, ← map_prod, Finset.prod_subset (Finset.subset_univ _)
          (fun i _ hi ↦ by rw [Finsupp.notMem_support_iff.mp hi, pow_zero]),
        MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
    rw [hprod, ← mul_assoc, ← map_mul, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial]
    by_cases hγβ : γ = β <;> simp [hγβ, mul_comm]
  simp_rw [hterm]
  by_cases hβ : β ∈ q.support
  · simp [hβ]
  · rw [Finset.sum_ite_eq', ite_eq_right_iff.mpr (fun h ↦ absurd h hβ),
      MvPolynomial.notMem_support_iff.mp hβ, mul_zero]

private lemma exists_list_pair_monomial {m d : ℕ} {β : (Fin d ⊕ Fin d) →₀ ℕ}
    (hdeg : (∑ i : Fin d, β (Sum.inl i)) = ∑ j : Fin d, β (Sum.inr j)) :
    ∃ (p : ℕ) (l₁ l₂ : List (Fin d)), l₁.length = p ∧ l₂.length = p ∧
      MvPolynomial.aeval
          (Sum.elim
            (fun i : Fin d ↦ (MvPolynomial.X (Sum.inl (Fin.last m), i) :
              MvPolynomial ((Fin (m + 1) ⊕ Fin (m + 1)) × Fin d) ℝ))
            (fun j : Fin d ↦ MvPolynomial.X (Sum.inr (Fin.last m), j)))
          (MvPolynomial.monomial β (1 : ℝ)) =
        (l₁.map fun i ↦ MvPolynomial.X (Sum.inl (Fin.last m), i)).prod *
          (l₂.map fun j ↦ MvPolynomial.X (Sum.inr (Fin.last m), j)).prod := by
  classical
  have hgen : ∀ (v : Fin d → ((Fin (m + 1) ⊕ Fin (m + 1)) × Fin d)) (f : Fin d → ℕ)
      (s : Finset (Fin d)), ∃ l : List (Fin d), l.length = ∑ i ∈ s, f i ∧
        ∏ i ∈ s, (MvPolynomial.X (v i) :
            MvPolynomial ((Fin (m + 1) ⊕ Fin (m + 1)) × Fin d) ℝ) ^ (f i) =
          (l.map fun i ↦ MvPolynomial.X (v i)).prod := fun v f s ↦ by
    induction s using Finset.induction_on with
    | empty => exact ⟨[], by simp, by simp⟩
    | insert a s ha ih =>
      obtain ⟨l, hlen, hprod⟩ := ih
      exact ⟨List.replicate (f a) a ++ l, by simp [Finset.sum_insert ha, hlen],
        by simp [Finset.prod_insert ha, List.map_append, List.prod_append, List.map_replicate,
          List.prod_replicate, hprod]⟩
  obtain ⟨l₁, hl₁, hp₁⟩ :=
    hgen (fun i ↦ (Sum.inl (Fin.last m), i)) (fun i ↦ β (Sum.inl i)) Finset.univ
  obtain ⟨l₂, hl₂, hp₂⟩ :=
    hgen (fun j ↦ (Sum.inr (Fin.last m), j)) (fun j ↦ β (Sum.inr j)) Finset.univ
  refine ⟨∑ i : Fin d, β (Sum.inl i), l₁, l₂, hl₁, hl₂.trans hdeg.symm, ?_⟩
  rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod,
    Finset.prod_subset (Finset.subset_univ _)
      (fun x _ hx ↦ by rw [Finsupp.notMem_support_iff.mp hx, pow_zero]), Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, hp₁, hp₂]

private lemma mem_balancedSpan_of_ih {m d : ℕ}
    (ih : ∀ Q : MvPolynomial ((Fin m ⊕ Fin m) × Fin d) ℝ,
      (∀ (g : Matrix.symplecticGroup (Fin m) ℝ) (Y : Matrix (Fin m ⊕ Fin m) (Fin d) ℝ),
        MvPolynomial.eval (fun p ↦ (g.1 * Y) p.1 p.2) Q =
          MvPolynomial.eval (fun p ↦ Y p.1 p.2) Q) → Q ∈ symplecticGramSubalgebra m d)
    {P : MvPolynomial ((Fin (m + 1) ⊕ Fin (m + 1)) × Fin d) ℝ}
    (hinv : ∀ (g : Matrix.symplecticGroup (Fin (m + 1)) ℝ)
        (X : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin d) ℝ),
      MvPolynomial.eval (fun p ↦ (g.1 * X) p.1 p.2) P =
        MvPolynomial.eval (fun p ↦ X p.1 p.2) P) :
    P ∈ Submodule.span ℝ
      { f : MvPolynomial ((Fin (m + 1) ⊕ Fin (m + 1)) × Fin d) ℝ |
        ∃ (a : MvPolynomial ((Fin (m + 1) ⊕ Fin (m + 1)) × Fin d) ℝ)
          (p : ℕ) (l₁ l₂ : List (Fin d)),
          a ∈ symplecticGramSubalgebra (m + 1) d ∧ l₁.length = p ∧ l₂.length = p ∧
          f = a * (l₁.map fun i ↦ MvPolynomial.X (Sum.inl (Fin.last m), i)).prod *
            (l₂.map fun j ↦ MvPolynomial.X (Sum.inr (Fin.last m), j)).prod } := by
  classical
  let e : MvPolynomial ((Fin (m + 1) ⊕ Fin (m + 1)) × Fin d) ℝ ≃ₐ[ℝ]
      MvPolynomial (Fin d ⊕ Fin d) (MvPolynomial ((Fin m ⊕ Fin m) × Fin d) ℝ) :=
    (MvPolynomial.renameEquiv ℝ (splitSympEquiv m d)).trans
      (MvPolynomial.sumAlgEquiv ℝ (Fin d ⊕ Fin d) ((Fin m ⊕ Fin m) × Fin d))
  let joinMat (Y : Matrix (Fin m ⊕ Fin m) (Fin d) ℝ) (r : Fin d ⊕ Fin d → ℝ) :
      Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin d) ℝ :=
    Matrix.of fun row col ↦ Sum.casesOn row
      (fun a ↦ Fin.lastCases (r (Sum.inl col)) (fun a₀ ↦ Y (Sum.inl a₀) col) a)
      (fun a ↦ Fin.lastCases (r (Sum.inr col)) (fun a₀ ↦ Y (Sum.inr a₀) col) a)
  have he_eval : ∀ Y r Q, MvPolynomial.eval (fun p ↦ joinMat Y r p.1 p.2) Q =
      MvPolynomial.eval r (MvPolynomial.map (MvPolynomial.eval fun p ↦ Y p.1 p.2) (e Q)) := by
    intro Y r Q
    have hφ : MvPolynomial.aeval (fun p ↦ joinMat Y r p.1 p.2) = (MvPolynomial.aeval r).comp
        ((MvPolynomial.mapAlgHom (MvPolynomial.aeval fun p ↦ Y p.1 p.2)).comp e.toAlgHom) := by
      apply MvPolynomial.algHom_ext; rintro ⟨a | a, i⟩ <;>
        exact Fin.lastCases (by simp [e, splitSympEquiv, joinMat])
          (fun _ ↦ by simp [e, splitSympEquiv, joinMat]) a
    simpa [MvPolynomial.aeval_def] using AlgHom.congr_fun hφ Q
  have hbal : ∀ β ∈ (e P).support,
      (∑ i : Fin d, β (Sum.inl i)) = ∑ j : Fin d, β (Sum.inr j) := fun β hβ ↦ by
    by_contra hne
    refine (MvPolynomial.mem_support_iff.mp hβ) (MvPolynomial.funext fun y ↦ ?_)
    let Y : Matrix (Fin m ⊕ Fin m) (Fin d) ℝ := Matrix.of fun a i ↦ y (a, i)
    let t₂ : ℝˣ := Units.mk0 2 two_ne_zero
    let sc : Fin d ⊕ Fin d → ℝ := Sum.elim (fun _ ↦ (2 : ℝ)) (fun _ ↦ (2⁻¹ : ℝ))
    have hpoly : MvPolynomial.aeval
          (fun i : Fin d ⊕ Fin d ↦ sc i • (MvPolynomial.X i : MvPolynomial (Fin d ⊕ Fin d) ℝ))
          (MvPolynomial.map (MvPolynomial.eval fun p ↦ Y p.1 p.2) (e P)) =
        MvPolynomial.map (MvPolynomial.eval fun p ↦ Y p.1 p.2) (e P) := by
      apply MvPolynomial.funext; intro r
      have hscale : (hyperbolicScale m t₂).1 * joinMat Y r = joinMat Y (fun i ↦ sc i * r i) := by
        ext row col
        rcases row with a | a <;> refine Fin.lastCases ?_ (fun a₀ ↦ ?_) a <;>
          simp [hyperbolicScale, joinMat, liftBlock, t₂, sc, Matrix.mul_apply, Matrix.one_apply,
            Fintype.sum_sum_type, Fin.sum_univ_castSucc]
      have h1 := hinv (hyperbolicScale m t₂) (joinMat Y r)
      rw [hscale, he_eval Y (fun i ↦ sc i * r i) P, he_eval Y r P] at h1
      have hc : (MvPolynomial.aeval r).comp (MvPolynomial.aeval fun i : Fin d ⊕ Fin d ↦
          sc i • (MvPolynomial.X i : MvPolynomial (Fin d ⊕ Fin d) ℝ)) =
          MvPolynomial.aeval (fun i ↦ sc i * r i) := by
        apply MvPolynomial.algHom_ext; intro i; simp
      change MvPolynomial.aeval r _ = _; rw [← AlgHom.comp_apply, hc]
      simpa [MvPolynomial.aeval_def] using h1
    have hEq := congrArg (fun q : MvPolynomial (Fin d ⊕ Fin d) ℝ ↦ q.coeff β) hpoly
    rw [coeff_aeval_scale, MvPolynomial.coeff_map,
      show (fun p : (Fin m ⊕ Fin m) × Fin d ↦ Y p.1 p.2) = y from rfl,
      Fintype.prod_sum_type] at hEq
    simp only [sc, Sum.elim_inl, Sum.elim_inr, Finset.prod_pow_eq_pow_sum] at hEq
    rw [map_zero]; by_contra hval
    have hmul1 : (2 : ℝ) ^ (∑ i, β (Sum.inl i)) * (2⁻¹ : ℝ) ^ (∑ j, β (Sum.inr j)) = 1 :=
      mul_right_cancel₀ hval (hEq.trans (one_mul _).symm)
    have hpow_eq : (2 : ℝ) ^ (∑ i, β (Sum.inl i)) = (2 : ℝ) ^ (∑ j, β (Sum.inr j)) := by
      calc (2 : ℝ) ^ (∑ i, β (Sum.inl i))
          = (2 : ℝ) ^ (∑ i, β (Sum.inl i)) *
              ((2⁻¹ : ℝ) ^ (∑ j, β (Sum.inr j)) * (2 : ℝ) ^ (∑ j, β (Sum.inr j))) := by
            rw [← mul_pow]; norm_num
        _ = (2 : ℝ) ^ (∑ j, β (Sum.inr j)) := by rw [← mul_assoc, hmul1, one_mul]
    rcases lt_trichotomy (∑ i, β (Sum.inl i)) (∑ j, β (Sum.inr j)) with hlt | heq | hgt
    · linarith [pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hlt]
    · exact hne heq
    · linarith [pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hgt]
  have hcoeff_mem : ∀ β ∈ (e P).support, (e P).coeff β ∈ symplecticGramSubalgebra m d :=
    fun β _ ↦ ih ((e P).coeff β) fun g₀ Y ↦ by
      have hpoly : MvPolynomial.map (MvPolynomial.eval fun p ↦ (g₀.1 * Y) p.1 p.2) (e P) =
          MvPolynomial.map (MvPolynomial.eval fun p ↦ Y p.1 p.2) (e P) := by
        apply MvPolynomial.funext; intro r
        have hlift : (liftSymp g₀).1 * joinMat Y r = joinMat (g₀.1 * Y) r := by
          ext row col; rcases row with a | a <;> refine Fin.lastCases ?_ (fun a₀ ↦ ?_) a
          · simp [liftSymp, joinMat, liftBlock, Matrix.mul_apply, Fintype.sum_sum_type,
              Fin.sum_univ_castSucc]
          · simp [liftSymp, joinMat, liftBlock, Matrix.mul_apply, Fintype.sum_sum_type,
              Fin.sum_univ_castSucc, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂]
          · simp [liftSymp, joinMat, liftBlock, Matrix.mul_apply, Fintype.sum_sum_type,
              Fin.sum_univ_castSucc]
          · simp [liftSymp, joinMat, liftBlock, Matrix.mul_apply, Fintype.sum_sum_type,
              Fin.sum_univ_castSucc, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]
        have h1 := hinv (liftSymp g₀) (joinMat Y r)
        rwa [hlift, he_eval (g₀.1 * Y) r P, he_eval Y r P] at h1
      simpa only [MvPolynomial.coeff_map] using
        congrArg (fun q : MvPolynomial (Fin d ⊕ Fin d) ℝ ↦ q.coeff β) hpoly
  let liftTop : MvPolynomial ((Fin m ⊕ Fin m) × Fin d) ℝ →ₐ[ℝ]
      MvPolynomial ((Fin (m + 1) ⊕ Fin (m + 1)) × Fin d) ℝ :=
    MvPolynomial.rename fun p ↦ (Sum.map Fin.castSucc Fin.castSucc p.1, p.2)
  have he_symm_C : ∀ Q, e.symm (MvPolynomial.C Q) = liftTop Q := fun Q ↦
    e.symm_apply_eq.mpr <| by
      have hhom : e.toAlgHom.comp liftTop =
          IsScalarTower.toAlgHom ℝ (MvPolynomial ((Fin m ⊕ Fin m) × Fin d) ℝ)
            (MvPolynomial (Fin d ⊕ Fin d) (MvPolynomial ((Fin m ⊕ Fin m) × Fin d) ℝ)) := by
        apply MvPolynomial.algHom_ext; rintro ⟨a | a, i⟩ <;>
          simp [e, liftTop, splitSympEquiv, MvPolynomial.algebraMap_eq]
      simpa [MvPolynomial.algebraMap_eq] using (AlgHom.congr_fun hhom Q).symm
  let balSpan := Submodule.span ℝ
    { f : MvPolynomial ((Fin (m + 1) ⊕ Fin (m + 1)) × Fin d) ℝ |
      ∃ (a : MvPolynomial ((Fin (m + 1) ⊕ Fin (m + 1)) × Fin d) ℝ)
        (p : ℕ) (l₁ l₂ : List (Fin d)),
        a ∈ symplecticGramSubalgebra (m + 1) d ∧ l₁.length = p ∧ l₂.length = p ∧
        f = a * (l₁.map fun i ↦ MvPolynomial.X (Sum.inl (Fin.last m), i)).prod *
          (l₂.map fun j ↦ MvPolynomial.X (Sum.inr (Fin.last m), j)).prod }
  have hbal_mul : ∀ {f g}, f ∈ balSpan → g ∈ balSpan → f * g ∈ balSpan := fun hf hg ↦
    Submodule.span_induction
      (by rintro _ ⟨a₁, p₁, l₁, l₂, ha₁, hl₁, hl₂, rfl⟩
          exact Submodule.span_induction
            (by rintro _ ⟨a₂, p₂, l₁', l₂', ha₂, hl₁', hl₂', rfl⟩
                exact Submodule.subset_span ⟨a₁ * a₂, p₁ + p₂, l₁ ++ l₁', l₂ ++ l₂',
                  (symplecticGramSubalgebra (m + 1) d).mul_mem ha₁ ha₂,
                  by simp [hl₁, hl₁'], by simp [hl₂, hl₂'],
                  by simp only [List.map_append, List.prod_append]; ring⟩)
            (by simp) (fun _ _ _ _ hx hy ↦ by rw [mul_add]; exact Submodule.add_mem _ hx hy)
            (fun _ _ _ hx ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx) hg)
      (by simp) (fun _ _ _ _ hx hy ↦ by rw [add_mul]; exact Submodule.add_mem _ hx hy)
      (fun _ _ _ hx ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx) hf
  have hlift_bal : ∀ {Q}, Q ∈ symplecticGramSubalgebra m d → liftTop Q ∈ balSpan := fun hQ ↦
    Algebra.adjoin_induction
      (by rintro _ ⟨⟨i, j⟩, rfl⟩
          rw [show liftTop (symplecticGramPoly m d i j) = symplecticGramPoly (m + 1) d i j +
              (-1) * MvPolynomial.X (Sum.inl (Fin.last m), j) *
                MvPolynomial.X (Sum.inr (Fin.last m), i) +
              1 * MvPolynomial.X (Sum.inl (Fin.last m), i) *
                MvPolynomial.X (Sum.inr (Fin.last m), j) by
            simp only [liftTop, symplecticGramPoly_eq_sum, map_sum, map_sub, map_mul,
              MvPolynomial.rename_X, Sum.map_inl, Sum.map_inr]
            rw [Fin.sum_univ_castSucc]; ring]
          refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
          · exact Submodule.subset_span ⟨symplecticGramPoly (m + 1) d i j, 0, [], [],
              symplecticGramPoly_mem_symplecticGramSubalgebra (m + 1) d i j, rfl, rfl, by simp⟩
          · exact Submodule.subset_span ⟨-1, 1, [j], [i],
              Subalgebra.neg_mem _ (symplecticGramSubalgebra (m + 1) d).one_mem,
              by simp, by simp, by simp⟩
          · exact Submodule.subset_span ⟨1, 1, [i], [j],
              (symplecticGramSubalgebra (m + 1) d).one_mem, by simp, by simp, by simp⟩)
      (fun r ↦ by
        rw [AlgHom.commutes]
        exact Submodule.subset_span ⟨algebraMap ℝ _ r, 0, [], [],
          (symplecticGramSubalgebra (m + 1) d).algebraMap_mem r, rfl, rfl, by simp⟩)
      (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun _ _ _ _ hx hy ↦ by rw [map_mul]; exact hbal_mul hx hy) hQ
  have hsum : P = ∑ β ∈ (e P).support, liftTop ((e P).coeff β) * MvPolynomial.aeval
      (Sum.elim (fun i : Fin d ↦ (MvPolynomial.X (Sum.inl (Fin.last m), i) :
          MvPolynomial ((Fin (m + 1) ⊕ Fin (m + 1)) × Fin d) ℝ))
        (fun j : Fin d ↦ MvPolynomial.X (Sum.inr (Fin.last m), j)))
      (MvPolynomial.monomial β (1 : ℝ)) := by
    conv_lhs => rw [← e.symm_apply_apply P, MvPolynomial.as_sum (e P), map_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [show MvPolynomial.monomial β ((e P).coeff β) =
        MvPolynomial.C ((e P).coeff β) * MvPolynomial.monomial β 1 by
      rw [MvPolynomial.C_mul_monomial, mul_one], map_mul, he_symm_C]
    congr 1
    have haeval : e.symm.toAlgHom.comp (MvPolynomial.mapAlgHom (Algebra.ofId ℝ _)) =
        MvPolynomial.aeval (Sum.elim (fun i : Fin d ↦ (MvPolynomial.X (Sum.inl (Fin.last m), i) :
            MvPolynomial ((Fin (m + 1) ⊕ Fin (m + 1)) × Fin d) ℝ))
          (fun j : Fin d ↦ MvPolynomial.X (Sum.inr (Fin.last m), j))) := by
      apply MvPolynomial.algHom_ext; rintro (i | j)
      · simp [show e.symm (MvPolynomial.X (Sum.inl i)) =
          MvPolynomial.X (Sum.inl (Fin.last m), i) from e.injective (by simp [e, splitSympEquiv])]
      · simp [show e.symm (MvPolynomial.X (Sum.inr j)) =
          MvPolynomial.X (Sum.inr (Fin.last m), j) from e.injective (by simp [e, splitSympEquiv])]
    simpa using AlgHom.congr_fun haeval (MvPolynomial.monomial β (1 : ℝ))
  rw [hsum]
  refine Submodule.sum_mem _ fun β hβ ↦ hbal_mul (hlift_bal (hcoeff_mem β hβ)) ?_
  obtain ⟨p, l₁, l₂, hl₁, hl₂, hprod⟩ := exists_list_pair_monomial (m := m) (hbal β hβ)
  rw [hprod]
  exact Submodule.subset_span ⟨1, p, l₁, l₂, (symplecticGramSubalgebra (m + 1) d).one_mem,
    hl₁, hl₂, by simp⟩

private lemma mem_symplecticGramSubalgebra_of_symplecticGroup_invariant (m d : ℕ) :
    ∀ P : MvPolynomial ((Fin m ⊕ Fin m) × Fin d) ℝ,
      (∀ (g : Matrix.symplecticGroup (Fin m) ℝ) (X : Matrix (Fin m ⊕ Fin m) (Fin d) ℝ),
        MvPolynomial.eval (fun p ↦ (g.1 * X) p.1 p.2) P =
          MvPolynomial.eval (fun p ↦ X p.1 p.2) P) →
      P ∈ symplecticGramSubalgebra m d := by
  induction m with
  | zero =>
    intro P _
    have hP : P = MvPolynomial.C (P.coeff 0) := by
      conv_lhs => rw [MvPolynomial.as_sum P]
      by_cases h0 : (0 : ((Fin 0 ⊕ Fin 0) × Fin d) →₀ ℕ) ∈ P.support
      · rw [Finset.sum_eq_single 0 (fun b _ hb ↦ absurd (Subsingleton.elim b 0) hb)
          (fun h ↦ absurd h0 h)]; simp [MvPolynomial.monomial_zero']
      · rw [MvPolynomial.notMem_support_iff.mp h0, map_zero]
        exact Finset.sum_eq_zero fun b hb ↦ absurd (Subsingleton.elim b 0 ▸ hb) h0
    rw [hP, ← MvPolynomial.algebraMap_eq]
    exact (symplecticGramSubalgebra 0 d).algebraMap_mem _
  | succ m ih =>
    classical
    intro P hinv
    obtain ⟨K, c, g, hg⟩ := Submodule.mem_span_set'.mp (mem_balancedSpan_of_ih ih hinv)
    choose a0 p l₁ l₂ ha0 hl₁ hl₂ hgeq using fun t : Fin K ↦ (g t).2
    let a : Fin K → MvPolynomial ((Fin (m + 1) ⊕ Fin (m + 1)) × Fin d) ℝ := fun t ↦ c t • a0 t
    have hP_repr : P = ∑ t : Fin K, a t *
        ((l₁ t).map fun i ↦ MvPolynomial.X (Sum.inl (Fin.last m), i)).prod *
        ((l₂ t).map fun j ↦ MvPolynomial.X (Sum.inr (Fin.last m), j)).prod := by
      rw [← hg]; exact Finset.sum_congr rfl fun t _ ↦ by simp only [a, hgeq, smul_mul_assoc]
    have ha : ∀ t : Fin K, a t ∈ symplecticGramSubalgebra (m + 1) d :=
      fun t ↦ (symplecticGramSubalgebra (m + 1) d).smul_mem (ha0 t) _
    let N : ℕ := Finset.univ.sup p
    refine formalBilinearLaplacian_step (a := a) (p := p) (l₁ := l₁) (l₂ := l₂) (N := N)
      (fun t ↦ ⟨ha t, hl₁ t, hl₂ t, Finset.le_sup (f := p) (Finset.mem_univ t)⟩) ?_
    let α := Fin (m + 1) ⊕ Fin (m + 1)
    apply MvPolynomial.ext; intro β; apply MvPolynomial.funext; intro x
    let X : Matrix α (Fin d) ℝ := Matrix.of fun row col ↦ x (row, col)
    let evX : MvPolynomial (α × Fin d) ℝ →+* ℝ := MvPolynomial.eval fun q ↦ X q.1 q.2
    let q₀ : MvPolynomial (α ⊕ α) ℝ :=
      ∑ c : α, MvPolynomial.X (Sum.inl c) * MvPolynomial.X (Sum.inr c)
    let fL : MvPolynomial (α ⊕ α) ℝ := MvPolynomial.map evX
      (MvPolynomial.C P * (∑ c : α, MvPolynomial.X (Sum.inl c) * MvPolynomial.X (Sum.inr c)) ^ N)
    let fR : MvPolynomial (α ⊕ α) ℝ := MvPolynomial.map evX (∑ t : Fin K, MvPolynomial.C (a t) *
      (∑ c : α, MvPolynomial.X (Sum.inl c) * MvPolynomial.X (Sum.inr c)) ^ (N - p t) *
      ((l₁ t).map (sympLinForm₁ m d)).prod * ((l₂ t).map (sympLinForm₂ m d)).prod)
    have hpoly_yw : fL = fR := by
      have hmul_zero : (fL - fR) * q₀ = 0 := by
        apply MvPolynomial.funext; intro z
        let y : α → ℝ := fun c ↦ z (Sum.inl c)
        let w : α → ℝ := fun c ↦ z (Sum.inr c)
        have hz : Sum.elim y w = z := by ext (c | c) <;> rfl
        have hq₀ : MvPolynomial.eval z q₀ = dotProduct y w := by simp [q₀, y, w, dotProduct]
        rw [map_mul, map_sub, hq₀, map_zero]
        by_cases hs : dotProduct y w = 0
        · simp [hs]
        · suffices MvPolynomial.eval (Sum.elim y w) fL = MvPolynomial.eval (Sum.elim y w) fR by
            rw [← hz, this, sub_self, zero_mul]
          obtain ⟨gₛ, hg₁, hg₂⟩ := exists_symplecticGroup_last_rows hs
          have hev₁ : ∀ ls : List (Fin d), MvPolynomial.eval (Sum.elim y w)
              (MvPolynomial.map evX (ls.map (sympLinForm₁ m d)).prod) =
              MvPolynomial.eval (fun q ↦ (gₛ.1 * X) q.1 q.2)
                (ls.map fun i ↦ MvPolynomial.X (Sum.inl (Fin.last m), i)).prod := fun ls ↦ by
            induction ls with
            | nil => simp
            | cons i ls ih =>
              rw [List.map_cons, List.prod_cons, map_mul, map_mul, ih, List.map_cons,
                List.prod_cons, map_mul, MvPolynomial.eval_X]; congr 1
              simp only [sympLinForm₁, evX, map_sum, map_mul, MvPolynomial.map_C,
                MvPolynomial.map_X, MvPolynomial.eval_C, MvPolynomial.eval_X, Sum.elim_inl,
                Matrix.mul_apply, hg₁, Matrix.mulVec, dotProduct, Finset.sum_mul]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
          have hev₂ : ∀ ls : List (Fin d),
              ((dotProduct y w)⁻¹) ^ ls.length * MvPolynomial.eval (Sum.elim y w)
                (MvPolynomial.map evX (ls.map (sympLinForm₂ m d)).prod) =
              MvPolynomial.eval (fun q ↦ (gₛ.1 * X) q.1 q.2)
                (ls.map fun j ↦ MvPolynomial.X (Sum.inr (Fin.last m), j)).prod := fun ls ↦ by
            induction ls with
            | nil => simp
            | cons j ls ih =>
              rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ', map_mul, map_mul,
                List.map_cons, List.prod_cons, map_mul, MvPolynomial.eval_X, ← ih]
              have hj : (dotProduct y w)⁻¹ * MvPolynomial.eval (Sum.elim y w)
                  (MvPolynomial.map evX (sympLinForm₂ m d j)) =
                  (gₛ.1 * X) (Sum.inr (Fin.last m)) j := by
                simp only [sympLinForm₂, evX, map_sum, map_mul, map_neg, MvPolynomial.map_C,
                  MvPolynomial.map_X, MvPolynomial.eval_C, MvPolynomial.eval_X, Sum.elim_inr,
                  Matrix.mul_apply, hg₂, Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring
              calc (dotProduct y w)⁻¹ * ((dotProduct y w)⁻¹) ^ ls.length *
                    (MvPolynomial.eval (Sum.elim y w) (MvPolynomial.map evX (sympLinForm₂ m d j)) *
                      MvPolynomial.eval (Sum.elim y w)
                        (MvPolynomial.map evX (ls.map (sympLinForm₂ m d)).prod))
                  = ((dotProduct y w)⁻¹ * MvPolynomial.eval (Sum.elim y w)
                      (MvPolynomial.map evX (sympLinForm₂ m d j))) *
                    (((dotProduct y w)⁻¹) ^ ls.length * MvPolynomial.eval (Sum.elim y w)
                      (MvPolynomial.map evX (ls.map (sympLinForm₂ m d)).prod)) := by ring
                _ = _ := by rw [hj]
          simp only [fL, fR, map_mul, map_pow, map_sum, MvPolynomial.map_C, MvPolynomial.eval_C,
            MvPolynomial.map_X, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr,
            show ∑ x : α, y x * w x = dotProduct y w from rfl]
          rw [show evX P = MvPolynomial.eval (fun q ↦ (gₛ.1 * X) q.1 q.2) P from
              (hinv gₛ X).symm, hP_repr, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [map_mul, map_mul,
            eval_symplecticGroup_of_mem_symplecticGramSubalgebra (ha t) gₛ X, ← hev₁ (l₁ t),
            ← hev₂ (l₂ t), hl₂ t]
          dsimp only [evX]
          have hle : p t ≤ N := Finset.le_sup (f := p) (Finset.mem_univ t)
          have hspow : ((dotProduct y w)⁻¹) ^ p t * (dotProduct y w) ^ N =
              (dotProduct y w) ^ (N - p t) := by
            conv_lhs => rw [(Nat.add_sub_cancel' hle).symm]
            rw [pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hs, one_pow, one_mul]
          calc evX (a t) * MvPolynomial.eval (Sum.elim y w)
                (MvPolynomial.map evX ((l₁ t).map (sympLinForm₁ m d)).prod) *
                (((dotProduct y w)⁻¹) ^ p t * MvPolynomial.eval (Sum.elim y w)
                  (MvPolynomial.map evX ((l₂ t).map (sympLinForm₂ m d)).prod)) *
                (dotProduct y w) ^ N
              = evX (a t) * (((dotProduct y w)⁻¹) ^ p t * (dotProduct y w) ^ N) *
                MvPolynomial.eval (Sum.elim y w)
                  (MvPolynomial.map evX ((l₁ t).map (sympLinForm₁ m d)).prod) *
                MvPolynomial.eval (Sum.elim y w)
                  (MvPolynomial.map evX ((l₂ t).map (sympLinForm₂ m d)).prod) := by ring
            _ = _ := by rw [hspow]
      have hq₀_ne : q₀ ≠ 0 := by
        intro h0
        have hev := congrArg (MvPolynomial.eval fun _ : α ⊕ α ↦ (1 : ℝ)) h0
        simp only [q₀, map_sum, map_mul, MvPolynomial.eval_X, mul_one, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, map_zero] at hev
        have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := by
          exact_mod_cast (show 0 < Fintype.card α by simp [α])
        linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul_zero).resolve_right hq₀_ne)
    simpa only [fL, fR, MvPolynomial.coeff_map, evX,
      show (fun q : α × Fin d ↦ X q.1 q.2) = x from rfl] using
      congrArg (fun q : MvPolynomial (α ⊕ α) ℝ ↦ q.coeff β) hpoly_yw

/-- **First Fundamental Theorem of Invariant Theory for `Sp(2m, ℝ)` (algebraic form)**:
a polynomial `P` in the entries of a `2m × d` real matrix belongs to
`Matrix.symplecticGramSubalgebra m d` if and only if its evaluation is invariant under left
multiplication by `Matrix.symplecticGroup (Fin m) ℝ`. -/
theorem mem_symplecticGramSubalgebra_iff_symplecticGroup_invariant (m d : ℕ)
    (P : MvPolynomial ((Fin m ⊕ Fin m) × Fin d) ℝ) :
    P ∈ symplecticGramSubalgebra m d ↔
      ∀ (g : Matrix.symplecticGroup (Fin m) ℝ) (X : Matrix (Fin m ⊕ Fin m) (Fin d) ℝ),
        MvPolynomial.eval (fun p ↦
            ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) * X) p.1 p.2) P =
          MvPolynomial.eval (fun p ↦ X p.1 p.2) P := by
  exact ⟨fun hP g X ↦ eval_symplecticGroup_of_mem_symplecticGramSubalgebra hP g X,
    mem_symplecticGramSubalgebra_of_symplecticGroup_invariant m d P⟩

/-- **First Fundamental Theorem of Invariant Theory for `Sp(2m, ℝ)` (function form)**:
a real-valued function `F` on `Matrix (Fin m ⊕ Fin m) (Fin d) ℝ` is a polynomial in the entries
of `Xᵀ * Matrix.J (Fin m) ℝ * X` if and only if it is a polynomial function invariant under left
multiplication by `Matrix.symplecticGroup (Fin m) ℝ`. -/
theorem exists_mvPolynomial_symplecticGram_iff (m d : ℕ)
    (F : Matrix (Fin m ⊕ Fin m) (Fin d) ℝ → ℝ) :
    (∃ Q : MvPolynomial (Fin d × Fin d) ℝ,
      ∀ X : Matrix (Fin m ⊕ Fin m) (Fin d) ℝ,
        F X = MvPolynomial.eval
          (fun p : Fin d × Fin d ↦ (Xᵀ * Matrix.J (Fin m) ℝ * X) p.1 p.2) Q) ↔
    (∃ P : MvPolynomial ((Fin m ⊕ Fin m) × Fin d) ℝ,
      ∀ X : Matrix (Fin m ⊕ Fin m) (Fin d) ℝ,
        F X = MvPolynomial.eval (fun p ↦ X p.1 p.2) P) ∧
    (∀ (g : Matrix.symplecticGroup (Fin m) ℝ) (X : Matrix (Fin m ⊕ Fin m) (Fin d) ℝ),
      F ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) * X) = F X) := by
  have heval_comp (X : Matrix (Fin m ⊕ Fin m) (Fin d) ℝ) (Q : MvPolynomial (Fin d × Fin d) ℝ) :
      MvPolynomial.eval (fun p ↦ X p.1 p.2)
          (MvPolynomial.aeval (fun p : Fin d × Fin d ↦ symplecticGramPoly m d p.1 p.2) Q) =
        MvPolynomial.eval (fun p : Fin d × Fin d ↦ (Xᵀ * Matrix.J (Fin m) ℝ * X) p.1 p.2) Q := by
    have hcomp : (MvPolynomial.aeval (fun p ↦ X p.1 p.2)).comp
        (MvPolynomial.aeval (fun p : Fin d × Fin d ↦ symplecticGramPoly m d p.1 p.2)) =
        MvPolynomial.aeval (fun p : Fin d × Fin d ↦ (Xᵀ * Matrix.J (Fin m) ℝ * X) p.1 p.2) := by
      apply MvPolynomial.algHom_ext; rintro ⟨i, j⟩; simp [MvPolynomial.aeval_def]
    simpa [MvPolynomial.aeval_def] using AlgHom.congr_fun hcomp Q
  refine ⟨fun ⟨Q, hQ⟩ ↦ ⟨⟨_, fun X ↦ (hQ X).trans (heval_comp X Q).symm⟩, fun g X ↦ ?_⟩, ?_⟩
  · rw [hQ, hQ, transpose_mul_J_mul_symplectic]
  · rintro ⟨⟨P, hP⟩, hinv⟩
    have hP_mem : P ∈ symplecticGramSubalgebra m d :=
      (mem_symplecticGramSubalgebra_iff_symplecticGroup_invariant m d P).mpr fun g X ↦ by
        rw [← hP, ← hP, hinv]
    rw [symplecticGramSubalgebra_def, Algebra.adjoin_range_eq_range_aeval] at hP_mem
    rcases hP_mem with ⟨Q, hQ⟩
    exact ⟨Q, fun X ↦ by rw [hP X, ← hQ]; exact heval_comp X Q⟩

/-- **Strict upper-triangular function form of the symplectic First Fundamental Theorem**:
`Sp(2m, ℝ)`-invariant polynomial functions on `Matrix (Fin m ⊕ Fin m) (Fin d) ℝ` are polynomials
in the strict upper-triangular symplectic Gram entries `{ p : Fin d × Fin d // p.1 < p.2 }`. -/
theorem exists_mvPolynomial_symplecticGram_lt_iff (m d : ℕ)
    (F : Matrix (Fin m ⊕ Fin m) (Fin d) ℝ → ℝ) :
    (∃ Q : MvPolynomial { p : Fin d × Fin d // p.1 < p.2 } ℝ,
      ∀ X : Matrix (Fin m ⊕ Fin m) (Fin d) ℝ,
        F X = MvPolynomial.eval
          (fun p : { p : Fin d × Fin d // p.1 < p.2 } ↦
            (Xᵀ * Matrix.J (Fin m) ℝ * X) p.1.1 p.1.2) Q) ↔
    (∃ P : MvPolynomial ((Fin m ⊕ Fin m) × Fin d) ℝ,
      ∀ X : Matrix (Fin m ⊕ Fin m) (Fin d) ℝ,
        F X = MvPolynomial.eval (fun p ↦ X p.1 p.2) P) ∧
    (∀ (g : Matrix.symplecticGroup (Fin m) ℝ) (X : Matrix (Fin m ⊕ Fin m) (Fin d) ℝ),
      F ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) * X) = F X) := by
  have heval_comp (X : Matrix (Fin m ⊕ Fin m) (Fin d) ℝ)
      (Q : MvPolynomial { p : Fin d × Fin d // p.1 < p.2 } ℝ) :
      MvPolynomial.eval (fun p ↦ X p.1 p.2) (MvPolynomial.aeval
          (fun p : { p : Fin d × Fin d // p.1 < p.2 } ↦ symplecticGramPoly m d p.1.1 p.1.2) Q) =
        MvPolynomial.eval (fun p : { p : Fin d × Fin d // p.1 < p.2 } ↦
          (Xᵀ * Matrix.J (Fin m) ℝ * X) p.1.1 p.1.2) Q := by
    have hcomp : (MvPolynomial.aeval (fun p ↦ X p.1 p.2)).comp (MvPolynomial.aeval
        (fun p : { p : Fin d × Fin d // p.1 < p.2 } ↦ symplecticGramPoly m d p.1.1 p.1.2)) =
        MvPolynomial.aeval (fun p : { p : Fin d × Fin d // p.1 < p.2 } ↦
          (Xᵀ * Matrix.J (Fin m) ℝ * X) p.1.1 p.1.2) := by
      apply MvPolynomial.algHom_ext; rintro ⟨⟨i, j⟩, _⟩; simp [MvPolynomial.aeval_def]
    simpa [MvPolynomial.aeval_def] using AlgHom.congr_fun hcomp Q
  refine ⟨fun ⟨Q, hQ⟩ ↦ ⟨⟨_, fun X ↦ (hQ X).trans (heval_comp X Q).symm⟩, fun g X ↦ ?_⟩, ?_⟩
  · rw [hQ, hQ, transpose_mul_J_mul_symplectic]
  · rintro ⟨⟨P, hP⟩, hinv⟩
    have hP_mem : P ∈ symplecticGramSubalgebra m d :=
      (mem_symplecticGramSubalgebra_iff_symplecticGroup_invariant m d P).mpr fun g X ↦ by
        rw [← hP, ← hP, hinv]
    have hrange : { q | ∃ i j : Fin d, i < j ∧ q = symplecticGramPoly m d i j } =
        Set.range (fun p : { p : Fin d × Fin d // p.1 < p.2 } ↦
          symplecticGramPoly m d p.1.1 p.1.2) := by
      ext q; exact ⟨fun ⟨i, j, h, hq⟩ ↦ ⟨⟨(i, j), h⟩, hq.symm⟩,
        fun ⟨⟨⟨i, j⟩, h⟩, hq⟩ ↦ ⟨i, j, h, hq.symm⟩⟩
    rw [symplecticGramSubalgebra_eq_adjoin_lt, hrange, Algebra.adjoin_range_eq_range_aeval]
      at hP_mem
    rcases hP_mem with ⟨Q, hQ⟩
    exact ⟨Q, fun X ↦ by rw [hP X, ← hQ]; exact heval_comp X Q⟩

/-- **Sharpness witness (Euclidean vs. symplectic Gram invariants)**: the Euclidean inner-product
polynomial `X ↦ ∑ a, X a 0 * X a 1` on `Matrix (Fin 1 ⊕ Fin 1) (Fin 2) ℝ` is a polynomial in the
matrix entries that is not invariant under `Matrix.symplecticGroup (Fin 1) ℝ` and cannot be
expressed as a polynomial in the symplectic Gram matrix `Xᵀ * Matrix.J (Fin 1) ℝ * X`. -/
theorem exists_euclidean_gram_not_symplecticGroup_invariant :
    ∃ F : Matrix (Fin 1 ⊕ Fin 1) (Fin 2) ℝ → ℝ,
      (∀ X : Matrix (Fin 1 ⊕ Fin 1) (Fin 2) ℝ,
        F X = ∑ a : Fin 1 ⊕ Fin 1, X a 0 * X a 1) ∧
      (∃ P : MvPolynomial ((Fin 1 ⊕ Fin 1) × Fin 2) ℝ,
        ∀ X : Matrix (Fin 1 ⊕ Fin 1) (Fin 2) ℝ,
          F X = MvPolynomial.eval (fun p ↦ X p.1 p.2) P) ∧
      ¬ (∀ (g : Matrix.symplecticGroup (Fin 1) ℝ) (X : Matrix (Fin 1 ⊕ Fin 1) (Fin 2) ℝ),
        F ((g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) * X) = F X) ∧
      ¬ (∃ Q : MvPolynomial (Fin 2 × Fin 2) ℝ,
        ∀ X : Matrix (Fin 1 ⊕ Fin 1) (Fin 2) ℝ,
          F X = MvPolynomial.eval
            (fun p : Fin 2 × Fin 2 ↦ (Xᵀ * Matrix.J (Fin 1) ℝ * X) p.1 p.2) Q) := by
  let F : Matrix (Fin 1 ⊕ Fin 1) (Fin 2) ℝ → ℝ := fun X ↦ ∑ a : Fin 1 ⊕ Fin 1, X a 0 * X a 1
  have hnot_inv : ¬ ∀ (g : Matrix.symplecticGroup (Fin 1) ℝ)
      (X : Matrix (Fin 1 ⊕ Fin 1) (Fin 2) ℝ),
      F ((g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) * X) = F X := by
    intro hinv
    let g : Matrix.symplecticGroup (Fin 1) ℝ :=
      ⟨Matrix.fromBlocks ((2 : ℝ) • 1) 0 0 ((2⁻¹ : ℝ) • 1), by
        rw [SymplecticGroup.fromBlocks_mem_iff]; simp⟩
    let X₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 2) ℝ :=
      Matrix.of fun a _ ↦ Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0) a
    have h := hinv g X₀
    simp [F, g, X₀, Fintype.sum_sum_type, Matrix.mul_apply] at h
    norm_num at h
  refine ⟨F, fun _ ↦ rfl,
    ⟨∑ a : Fin 1 ⊕ Fin 1, MvPolynomial.X (a, 0) * MvPolynomial.X (a, 1), fun X ↦ by simp [F]⟩,
    hnot_inv, fun hQ ↦ hnot_inv ((exists_mvPolynomial_symplecticGram_iff 1 2 F).mp hQ).2⟩

end SymplecticFFT

end Matrix
