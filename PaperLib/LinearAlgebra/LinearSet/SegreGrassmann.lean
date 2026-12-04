module

public import PaperLib.LinearAlgebra.Projectivization.ZeroLocus
public import Mathlib.FieldTheory.Finite.GaloisField

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Multilinear Segre–Grassmann Minor Systems and Bounded-Degree Vanishing

This module develops the multilinear Segre–Grassmann minor system associated with an $m \times (rn)$
matrix $B$ over a field $E$, its partial derivative evaluation formulas, Giuzzi–Pepe's
linear-section characterization on the $n$-fold coordinate Segre variety
$\Sigma_{r, n} \subset \mathbb{P}_E(E^{\mathrm{Fin}\,n \to \mathrm{Fin}\,r})$, and the folklore
bounded-degree homogeneous polynomial vanishing lemma over finite subfields.

## Main declarations

* `Projectivization.segreCoordMap`, `Projectivization.segreVariety`, and their `_def` / `_apply` /
  `_iff` / multilinearity API (`segreCoordMap_ne_zero`, `segreCoordMap_update_add`,
  `segreCoordMap_update_smul`, `mem_segreVariety_iff`, `mk_segreCoordMap_mem_segreVariety`).
* `Projectivization.coordBlockVec`, `Projectivization.coordSpan`,
  `Projectivization.augmentedBlockMatrix`, `Projectivization.formalAugmentedMatrix`,
  `Projectivization.minorPoly`: block-augmented matrices and $(m + n)$-minor polynomials.
* `Projectivization.eval_minorPoly`, `Projectivization.isHomogeneous_minorPoly`,
  `Projectivization.eval_minorPoly_update_add`, `Projectivization.eval_minorPoly_update_smul`,
  `Projectivization.minorLinearForm`,
  `Projectivization.eval_minorPoly_eq_minorLinearForm_segreCoordMap`,
  `Projectivization.mem_zeroLocus_minorPoly_iff_minorLinearForm`,
  `Projectivization.minorHyperplaneForm`,
  `Projectivization.forall_eval_minorPoly_eq_zero_iff_minorHyperplaneForm`,
  `Projectivization.forall_eval_minorPoly_eq_zero_iff`: Giuzzi–Pepe linear-section factorization,
  maximal-rank hyperplane section, and exact intersection criterion.
* `Projectivization.eval_pderiv_minorPoly`,
  `Projectivization.forall_eval_pderiv_minorPoly_eq_zero_iff`,
  `Projectivization.forall_eval_pderiv_minorPoly_pair_eq_zero_iff`: partial derivative evaluation
  formulas and block-vanishing equivalences.
* `Projectivization.eval_eq_zero_of_isHomogeneous_of_deg_le_card`,
  `Projectivization.eval_eq_zero_of_isHomogeneous_of_deg_le_card_of_ne_zero`: bounded-degree
  homogeneous vanishing lemma for $\mathbb{F}_q$-subspaces $U$ with
  $\dim_E \langle U \rangle_E = \dim_F U$.
* `Projectivization.exists_nontrivial_segre_minor_witness_gf4`,
  `Projectivization.exists_nontrivial_vanishing_witness_gf4`: concrete witnesses over `ZMod 2` and
  `GaloisField 2 2`.
-/

@[expose] public section

open MvPolynomial Finset
open scoped LinearAlgebra.Projectivization

namespace Projectivization

/-! ### 1. Multilinear coordinate Segre map and variety -/

section SegreCoord

variable {E : Type*} [Field E] {n r : ℕ}

/-- The $n$-fold multilinear coordinate Segre map sending a tuple `v : Fin n → (Fin r → E)` to
the coordinate tensor `f ↦ ∏ i : Fin n, v i (f i)`. -/
def segreCoordMap (v : Fin n → Fin r → E) : (Fin n → Fin r) → E :=
  fun f ↦ ∏ i : Fin n, v i (f i)

/-- Unfolding equation for `Projectivization.segreCoordMap`. -/
theorem segreCoordMap_def (v : Fin n → Fin r → E) :
    segreCoordMap v = fun f ↦ ∏ i : Fin n, v i (f i) := rfl

/-- Coordinatewise evaluation of `Projectivization.segreCoordMap`. -/
@[simp, grind =]
theorem segreCoordMap_apply (v : Fin n → Fin r → E) (f : Fin n → Fin r) :
    segreCoordMap v f = ∏ i : Fin n, v i (f i) := rfl

/-- The coordinate Segre image of a tuple of nonzero vectors over a field is nonzero. -/
theorem segreCoordMap_ne_zero {v : Fin n → Fin r → E} (hv : ∀ i, v i ≠ 0) :
    segreCoordMap v ≠ 0 := by
  choose f hf using fun i : Fin n ↦ Function.ne_iff.mp (hv i)
  exact Function.ne_iff.mpr ⟨f, Finset.prod_ne_zero_iff.mpr fun i _ ↦ hf i⟩

/-- Additivity of `Projectivization.segreCoordMap` in the `i`-th factor. -/
theorem segreCoordMap_update_add (v : Fin n → Fin r → E) (i : Fin n) (w₁ w₂ : Fin r → E) :
    segreCoordMap (Function.update v i (w₁ + w₂)) =
      segreCoordMap (Function.update v i w₁) + segreCoordMap (Function.update v i w₂) := by
  ext f
  simp only [segreCoordMap_apply, Pi.add_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    Function.update_self, Function.update_self, Function.update_self, Pi.add_apply, add_mul]
  congr 1 <;>
    · congr 1; exact Finset.prod_congr rfl fun k hk ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk),
          Function.update_of_ne (Finset.ne_of_mem_erase hk)]

/-- Scalar homogeneity of `Projectivization.segreCoordMap` in the `i`-th factor. -/
theorem segreCoordMap_update_smul (v : Fin n → Fin r → E) (i : Fin n) (c : E) (w : Fin r → E) :
    segreCoordMap (Function.update v i (c • w)) = c • segreCoordMap (Function.update v i w) := by
  ext f
  simp only [segreCoordMap_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    Function.update_self, Function.update_self, Pi.smul_apply, smul_eq_mul, mul_assoc]
  congr 2; exact Finset.prod_congr rfl fun k hk ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk),
      Function.update_of_ne (Finset.ne_of_mem_erase hk)]

variable (E n r) in
/-- The $n$-fold coordinate Segre variety
$\Sigma_{r, n} \subset \mathbb{P}_E(E^{\mathrm{Fin}\,n \to \mathrm{Fin}\,r})$
defined as the set of projective classes `[segreCoordMap v]` with every factor `v i ≠ 0`. -/
def segreVariety : Set (ℙ E ((Fin n → Fin r) → E)) :=
  {P | ∃ (v : Fin n → Fin r → E) (hv : ∀ i, v i ≠ 0),
    mk E (segreCoordMap v) (segreCoordMap_ne_zero hv) = P}

/-- Unfolding equation for `Projectivization.segreVariety`. -/
theorem segreVariety_def :
    segreVariety E n r =
      {P | ∃ (v : Fin n → Fin r → E) (hv : ∀ i, v i ≠ 0),
        mk E (segreCoordMap v) (segreCoordMap_ne_zero hv) = P} := rfl

/-- Membership characterization for `Projectivization.segreVariety`. -/
@[simp, grind =]
theorem mem_segreVariety_iff {P : ℙ E ((Fin n → Fin r) → E)} :
    P ∈ segreVariety E n r ↔
      ∃ (v : Fin n → Fin r → E) (hv : ∀ i, v i ≠ 0),
        mk E (segreCoordMap v) (segreCoordMap_ne_zero hv) = P := Iff.rfl

/-- Every tuple of nonzero vectors defines a point of `Projectivization.segreVariety`. -/
theorem mk_segreCoordMap_mem_segreVariety {v : Fin n → Fin r → E} (hv : ∀ i, v i ≠ 0) :
    mk E (segreCoordMap v) (segreCoordMap_ne_zero hv) ∈ segreVariety E n r := ⟨v, hv, rfl⟩

end SegreCoord

/-! ### 2. Block-augmented matrices, multilinear minors, and Giuzzi–Pepe linear sections -/

section SegreGrassmannMinors

variable {E : Type*} [Field E] {m n r : ℕ}

/-- Embeds a vector `w : Fin r → E` into the `i`-th coordinate block of `Fin n × Fin r → E`,
setting all other blocks to `0`. -/
def coordBlockVec (i : Fin n) (w : Fin r → E) : Fin n × Fin r → E :=
  fun p ↦ if p.1 = i then w p.2 else 0

/-- Unfolding equation for `Projectivization.coordBlockVec`. -/
theorem coordBlockVec_def (i : Fin n) (w : Fin r → E) :
    coordBlockVec i w = fun p ↦ if p.1 = i then w p.2 else 0 := rfl

/-- Entrywise evaluation of `Projectivization.coordBlockVec`. -/
@[simp, grind =]
theorem coordBlockVec_apply (i : Fin n) (w : Fin r → E) (p : Fin n × Fin r) :
    coordBlockVec i w p = if p.1 = i then w p.2 else 0 := rfl

/-- The `E`-linear span of the `n` block-diagonal vectors `coordBlockVec i (v i)`. -/
def coordSpan (v : Fin n → Fin r → E) : Submodule E (Fin n × Fin r → E) :=
  Submodule.span E (Set.range fun i : Fin n ↦ coordBlockVec i (v i))

/-- Unfolding equation for `Projectivization.coordSpan`. -/
theorem coordSpan_def (v : Fin n → Fin r → E) :
    coordSpan v = Submodule.span E (Set.range fun i : Fin n ↦ coordBlockVec i (v i)) := rfl

/-- The $(m + n) \times (rn)$ block-augmented matrix stacking `B` above the `n` block rows
`coordBlockVec i (v i)`. -/
def augmentedBlockMatrix (B : Matrix (Fin m) (Fin n × Fin r) E)
    (v : Fin n → Fin r → E) : Matrix (Fin m ⊕ Fin n) (Fin n × Fin r) E :=
  Matrix.of fun row p ↦ match row with | Sum.inl a => B a p | Sum.inr i => coordBlockVec i (v i) p

/-- Unfolding equation for `Projectivization.augmentedBlockMatrix`. -/
theorem augmentedBlockMatrix_def (B : Matrix (Fin m) (Fin n × Fin r) E) (v : Fin n → Fin r → E) :
    augmentedBlockMatrix B v =
      Matrix.of fun row p ↦
        match row with | Sum.inl a => B a p | Sum.inr i => coordBlockVec i (v i) p := rfl

/-- Top-block entry formula for `Projectivization.augmentedBlockMatrix`. -/
@[simp, grind =]
theorem augmentedBlockMatrix_inl (B : Matrix (Fin m) (Fin n × Fin r) E)
    (v : Fin n → Fin r → E) (a : Fin m) (p : Fin n × Fin r) :
    augmentedBlockMatrix B v (Sum.inl a) p = B a p := rfl

/-- Bottom-block entry formula for `Projectivization.augmentedBlockMatrix`. -/
@[simp, grind =]
theorem augmentedBlockMatrix_inr (B : Matrix (Fin m) (Fin n × Fin r) E)
    (v : Fin n → Fin r → E) (i : Fin n) (p : Fin n × Fin r) :
    augmentedBlockMatrix B v (Sum.inr i) p = if p.1 = i then v i p.2 else 0 := rfl

/-- The formal polynomial $(m + n) \times (rn)$ block-augmented matrix stacking `C (B a p)` above
the `n` formal block rows `if p.1 = i then X p else 0`. -/
noncomputable def formalAugmentedMatrix (B : Matrix (Fin m) (Fin n × Fin r) E) :
    Matrix (Fin m ⊕ Fin n) (Fin n × Fin r) (MvPolynomial (Fin n × Fin r) E) :=
  Matrix.of fun row p ↦ match row with
    | Sum.inl a => MvPolynomial.C (B a p)
    | Sum.inr i => if p.1 = i then MvPolynomial.X p else 0

/-- Unfolding equation for `Projectivization.formalAugmentedMatrix`. -/
theorem formalAugmentedMatrix_def (B : Matrix (Fin m) (Fin n × Fin r) E) :
    formalAugmentedMatrix B = Matrix.of fun row p ↦ match row with
      | Sum.inl a => MvPolynomial.C (B a p)
      | Sum.inr i => if p.1 = i then MvPolynomial.X p else 0 := rfl

/-- Top-block entry formula for `Projectivization.formalAugmentedMatrix`. -/
@[simp, grind =]
theorem formalAugmentedMatrix_inl (B : Matrix (Fin m) (Fin n × Fin r) E)
    (a : Fin m) (p : Fin n × Fin r) :
    formalAugmentedMatrix B (Sum.inl a) p = MvPolynomial.C (B a p) := rfl

/-- Bottom-block entry formula for `Projectivization.formalAugmentedMatrix`. -/
@[simp, grind =]
theorem formalAugmentedMatrix_inr (B : Matrix (Fin m) (Fin n × Fin r) E)
    (i : Fin n) (p : Fin n × Fin r) :
    formalAugmentedMatrix B (Sum.inr i) p = if p.1 = i then MvPolynomial.X p else 0 := rfl

/-- The multilinear $(m + n)$-minor polynomial associated with a matrix `B` and column selection
`cols : Fin m ⊕ Fin n → Fin n × Fin r`. -/
noncomputable def minorPoly (B : Matrix (Fin m) (Fin n × Fin r) E)
    (cols : Fin m ⊕ Fin n → Fin n × Fin r) : MvPolynomial (Fin n × Fin r) E :=
  ((formalAugmentedMatrix B).submatrix id cols).det

/-- Unfolding equation for `Projectivization.minorPoly`. -/
theorem minorPoly_def (B : Matrix (Fin m) (Fin n × Fin r) E)
    (cols : Fin m ⊕ Fin n → Fin n × Fin r) :
    minorPoly B cols = ((formalAugmentedMatrix B).submatrix id cols).det := rfl

/-- Evaluating `minorPoly B cols` at `Function.uncurry v` equals the corresponding $(m + n)$-minor
of `augmentedBlockMatrix B v`. -/
@[simp, grind =]
theorem eval_minorPoly (B : Matrix (Fin m) (Fin n × Fin r) E)
    (cols : Fin m ⊕ Fin n → Fin n × Fin r) (v : Fin n → Fin r → E) :
    MvPolynomial.eval (Function.uncurry v) (minorPoly B cols) =
      ((augmentedBlockMatrix B v).submatrix id cols).det := by
  rw [minorPoly_def, RingHom.map_det]
  congr 1; ext row col
  cases row with
  | inl a => simp
  | inr i =>
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq,
      formalAugmentedMatrix_inr, augmentedBlockMatrix_inr]
    split_ifs with h
    · rw [eval_X, Function.uncurry_apply_pair, h]
    · simp

/-- Every minor polynomial `minorPoly B cols` is homogeneous of degree `n`. -/
theorem isHomogeneous_minorPoly (B : Matrix (Fin m) (Fin n × Fin r) E)
    (cols : Fin m ⊕ Fin n → Fin n × Fin r) :
    (minorPoly B cols).IsHomogeneous n := by
  rw [minorPoly_def, Matrix.det_apply]
  refine IsHomogeneous.sum _ _ _ fun σ _ ↦ ?_
  let deg : Fin m ⊕ Fin n → ℕ := fun row ↦ match row with | Sum.inl _ => 0 | Sum.inr _ => 1
  have hprod := IsHomogeneous.prod Finset.univ
    (fun row ↦ ((formalAugmentedMatrix B).submatrix id cols) (σ row) row)
    (fun row ↦ deg (σ row)) fun row _ ↦ by
      cases h : σ row with
      | inl a => simpa [Matrix.submatrix_apply, deg] using
          isHomogeneous_C (Fin n × Fin r) (B a (cols row))
      | inr i =>
        simp only [Matrix.submatrix_apply, id_eq, formalAugmentedMatrix_inr, deg]
        split_ifs
        · exact isHomogeneous_X E (cols row)
        · exact isHomogeneous_zero (Fin n × Fin r) E 1
  have hsum : ∑ row : Fin m ⊕ Fin n, deg (σ row) = n := by
    rw [Equiv.sum_comp σ deg]; simp [deg, Fintype.sum_sum_type]
  rw [hsum] at hprod
  rw [Units.smul_def, zsmul_eq_mul,
    show (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n × Fin r) E)) =
      MvPolynomial.C (((Equiv.Perm.sign σ : ℤ) : E)) by rw [map_intCast]]
  exact hprod.C_mul _

private lemma augmentedBlockMatrix_submatrix_update_row
    (B : Matrix (Fin m) (Fin n × Fin r) E) (cols : Fin m ⊕ Fin n → Fin n × Fin r)
    (v : Fin n → Fin r → E) (i : Fin n) (w : Fin r → E) :
    (augmentedBlockMatrix B (Function.update v i w)).submatrix id cols =
      ((augmentedBlockMatrix B v).submatrix id cols).updateRow (Sum.inr i)
        (fun col ↦ if (cols col).1 = i then w (cols col).2 else 0) := by
  ext row col
  cases row with
  | inl a => simp
  | inr k => by_cases hk : k = i <;> simp [hk]

/-- `minorPoly B cols` is additive in the `i`-th coordinate vector `v i`. -/
theorem eval_minorPoly_update_add (B : Matrix (Fin m) (Fin n × Fin r) E)
    (cols : Fin m ⊕ Fin n → Fin n × Fin r) (v : Fin n → Fin r → E)
    (i : Fin n) (w₁ w₂ : Fin r → E) :
    MvPolynomial.eval (Function.uncurry (Function.update v i (w₁ + w₂))) (minorPoly B cols) =
      MvPolynomial.eval (Function.uncurry (Function.update v i w₁)) (minorPoly B cols) +
        MvPolynomial.eval (Function.uncurry (Function.update v i w₂)) (minorPoly B cols) := by
  rw [eval_minorPoly, eval_minorPoly, eval_minorPoly,
    augmentedBlockMatrix_submatrix_update_row, augmentedBlockMatrix_submatrix_update_row,
    augmentedBlockMatrix_submatrix_update_row]
  have hrow : (fun col ↦ if (cols col).1 = i then (w₁ + w₂) (cols col).2 else 0) =
      (fun col ↦ if (cols col).1 = i then w₁ (cols col).2 else 0) +
        (fun col ↦ if (cols col).1 = i then w₂ (cols col).2 else 0) := by
    ext col; by_cases h : (cols col).1 = i <;> simp [h]
  rw [hrow, Matrix.det_updateRow_add]

/-- `minorPoly B cols` is scalar-homogeneous in the `i`-th coordinate vector `v i`. -/
theorem eval_minorPoly_update_smul (B : Matrix (Fin m) (Fin n × Fin r) E)
    (cols : Fin m ⊕ Fin n → Fin n × Fin r) (v : Fin n → Fin r → E)
    (i : Fin n) (c : E) (w : Fin r → E) :
    MvPolynomial.eval (Function.uncurry (Function.update v i (c • w))) (minorPoly B cols) =
      c * MvPolynomial.eval (Function.uncurry (Function.update v i w)) (minorPoly B cols) := by
  rw [eval_minorPoly, eval_minorPoly, augmentedBlockMatrix_submatrix_update_row,
    augmentedBlockMatrix_submatrix_update_row]
  have hrow : (fun col ↦ if (cols col).1 = i then (c • w) (cols col).2 else 0) =
      c • (fun col ↦ if (cols col).1 = i then w (cols col).2 else 0) := by
    ext col; by_cases h : (cols col).1 = i <;> simp [h]
  rw [hrow, Matrix.det_updateRow_smul]

/-- Explicit linear form on the ambient Segre space `((Fin n → Fin r) → E)` representing the
multilinear minor `minorPoly B cols` as a linear section of the Segre variety. -/
noncomputable def minorLinearForm (B : Matrix (Fin m) (Fin n × Fin r) E)
    (cols : Fin m ⊕ Fin n → Fin n × Fin r) : ((Fin n → Fin r) → E) →ₗ[E] E where
  toFun z := ∑ σ : Equiv.Perm (Fin m ⊕ Fin n),
    if ∀ i : Fin n, (cols (σ.symm (Sum.inr i))).1 = i then
      ((Equiv.Perm.sign σ : ℤ) : E) * (∏ a : Fin m, B a (cols (σ.symm (Sum.inl a)))) *
        z (fun i : Fin n ↦ (cols (σ.symm (Sum.inr i))).2)
    else 0
  map_add' z₁ z₂ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ ↦ by split_ifs <;> simp [mul_add]
  map_smul' c z := by
    rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul]; ring
    · simp

/-- Unfolding equation for `Projectivization.minorLinearForm`. -/
theorem minorLinearForm_def (B : Matrix (Fin m) (Fin n × Fin r) E)
    (cols : Fin m ⊕ Fin n → Fin n × Fin r) (z : (Fin n → Fin r) → E) :
    minorLinearForm B cols z = ∑ σ : Equiv.Perm (Fin m ⊕ Fin n),
      if ∀ i : Fin n, (cols (σ.symm (Sum.inr i))).1 = i then
        ((Equiv.Perm.sign σ : ℤ) : E) * (∏ a : Fin m, B a (cols (σ.symm (Sum.inl a)))) *
          z (fun i : Fin n ↦ (cols (σ.symm (Sum.inr i))).2)
      else 0 := rfl

/-- **Giuzzi–Pepe linear-section factorization**: evaluating the multilinear $(m + n)$-minor
`minorPoly B cols` at `v` agrees with applying the explicit linear form `minorLinearForm B cols`
to the Segre image `segreCoordMap v`. -/
theorem eval_minorPoly_eq_minorLinearForm_segreCoordMap
    (B : Matrix (Fin m) (Fin n × Fin r) E) (cols : Fin m ⊕ Fin n → Fin n × Fin r)
    (v : Fin n → Fin r → E) :
    MvPolynomial.eval (Function.uncurry v) (minorPoly B cols) =
      minorLinearForm B cols (segreCoordMap v) := by
  rw [eval_minorPoly, Matrix.det_apply', minorLinearForm_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hprod :
      ∏ col : Fin m ⊕ Fin n, ((augmentedBlockMatrix B v).submatrix id cols) (σ col) col =
        (∏ a : Fin m, B a (cols (σ.symm (Sum.inl a)))) *
          ∏ i : Fin n, if (cols (σ.symm (Sum.inr i))).1 = i then
            v i (cols (σ.symm (Sum.inr i))).2 else 0 := by
    rw [← Equiv.prod_comp σ.symm (fun col ↦
      ((augmentedBlockMatrix B v).submatrix id cols) (σ col) col)]
    simp only [Equiv.apply_symm_apply, Matrix.submatrix_apply, id_eq, Fintype.prod_sum_type,
      augmentedBlockMatrix_inl, augmentedBlockMatrix_inr]
  rw [hprod]
  split_ifs with h
  · rw [mul_assoc, segreCoordMap_apply]
    congr 2; exact Finset.prod_congr rfl fun i _ ↦ by simp [h i]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero, mul_zero]

/-- On the Segre variety, the projective zero locus of the minor polynomials `minorPoly B` agrees
with the linear section cut out by the linear forms `minorLinearForm B`. -/
theorem mem_zeroLocus_minorPoly_iff_minorLinearForm
    (B : Matrix (Fin m) (Fin n × Fin r) E) (v : Fin n → Fin r → E) :
    (∀ cols : Fin m ⊕ Fin n → Fin n × Fin r,
      MvPolynomial.eval (Function.uncurry v) (minorPoly B cols) = 0) ↔
      ∀ cols : Fin m ⊕ Fin n → Fin n × Fin r,
        minorLinearForm B cols (segreCoordMap v) = 0 := by
  simp only [eval_minorPoly_eq_minorLinearForm_segreCoordMap]

/-- At maximal rank (`m + n = r * n`), any bijection `e : Fin m ⊕ Fin n ≃ Fin n × Fin r`
produces a single linear form `minorHyperplaneForm B e` cutting out the locus as a hyperplane
section of `segreVariety E n r`. -/
noncomputable def minorHyperplaneForm (B : Matrix (Fin m) (Fin n × Fin r) E)
    (e : Fin m ⊕ Fin n ≃ Fin n × Fin r) : ((Fin n → Fin r) → E) →ₗ[E] E :=
  minorLinearForm B e

/-- Unfolding equation for `Projectivization.minorHyperplaneForm`. -/
theorem minorHyperplaneForm_def (B : Matrix (Fin m) (Fin n × Fin r) E)
    (e : Fin m ⊕ Fin n ≃ Fin n × Fin r) :
    minorHyperplaneForm B e = minorLinearForm B e := rfl

/-- At maximal rank (`e : Fin m ⊕ Fin n ≃ Fin n × Fin r`), vanishing of all $(m + n)$-minors is
equivalent to vanishing of the single hyperplane linear form `minorHyperplaneForm B e` at
`segreCoordMap v`. -/
theorem forall_eval_minorPoly_eq_zero_iff_minorHyperplaneForm
    (B : Matrix (Fin m) (Fin n × Fin r) E) (e : Fin m ⊕ Fin n ≃ Fin n × Fin r)
    (v : Fin n → Fin r → E) :
    (∀ cols : Fin m ⊕ Fin n → Fin n × Fin r,
      MvPolynomial.eval (Function.uncurry v) (minorPoly B cols) = 0) ↔
      minorHyperplaneForm B e (segreCoordMap v) = 0 := by
  constructor
  · intro h
    rw [minorHyperplaneForm_def, ← eval_minorPoly_eq_minorLinearForm_segreCoordMap]
    exact h e
  · intro h cols
    rw [eval_minorPoly]
    rw [minorHyperplaneForm_def, ← eval_minorPoly_eq_minorLinearForm_segreCoordMap,
      eval_minorPoly] at h
    by_cases hbij : Function.Bijective cols
    · let e' : Fin m ⊕ Fin n ≃ Fin n × Fin r := Equiv.ofBijective cols hbij
      let σ : Equiv.Perm (Fin m ⊕ Fin n) := e'.trans e.symm
      have hcols : cols = fun x ↦ e (σ x) := by ext x <;> simp [σ, e']
      have hsub : (augmentedBlockMatrix B v).submatrix id cols =
          ((augmentedBlockMatrix B v).submatrix id e).submatrix id σ := by
        ext row col; simp [hcols]
      rw [hsub, Matrix.det_permute', h, mul_zero]
    · have hnotinj : ¬ Function.Injective cols := fun hinj ↦
        hbij ⟨hinj, ((Fintype.bijective_iff_injective_and_card cols).mpr
          ⟨hinj, Fintype.card_congr e⟩).2⟩
      unfold Function.Injective at hnotinj
      push Not at hnotinj
      obtain ⟨c₁, c₂, hceq, hcne⟩ := hnotinj
      exact Matrix.det_zero_of_column_eq hcne fun row ↦ by simp [hceq]

private lemma linearIndependent_coordBlockVec {v : Fin n → Fin r → E} (hv : ∀ i, v i ≠ 0) :
    LinearIndependent E (fun i : Fin n ↦ coordBlockVec i (v i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  obtain ⟨j, hj⟩ := Function.ne_iff.mp (hv i)
  have hval := congrFun hg (i, j)
  simp only [Finset.sum_apply, Pi.smul_apply, coordBlockVec_apply, smul_eq_mul,
    Pi.zero_apply] at hval
  rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [Ne.symm hki]) (by simp)] at hval
  exact (mul_eq_zero.mp (by simpa using hval)).resolve_right hj

/-- **Exact intersection criterion.** Suppose the rows of `B` are `E`-linearly independent and
`v i ≠ 0` for all `i : Fin n`. Then every $(m + n)$-minor `minorPoly B cols` vanishes at `v` if
and only if `coordSpan v ⊓ Submodule.span E (Set.range B) ≠ ⊥`. -/
theorem forall_eval_minorPoly_eq_zero_iff
    {B : Matrix (Fin m) (Fin n × Fin r) E} (hB : LinearIndependent E B)
    {v : Fin n → Fin r → E} (hv : ∀ i, v i ≠ 0) :
    (∀ cols : Fin m ⊕ Fin n → Fin n × Fin r,
      MvPolynomial.eval (Function.uncurry v) (minorPoly B cols) = 0) ↔
      coordSpan v ⊓ Submodule.span E (Set.range B) ≠ ⊥ := by
  have hrow_eq : (augmentedBlockMatrix B v).row =
      Sum.elim B (fun i : Fin n ↦ coordBlockVec i (v i)) := by ext row p; cases row <;> rfl
  have hli_iff : LinearIndependent E (augmentedBlockMatrix B v).row ↔
      ∃ cols : Fin m ⊕ Fin n → Fin n × Fin r,
        MvPolynomial.eval (Function.uncurry v) (minorPoly B cols) ≠ 0 := by
    rw [Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero]
    refine ⟨fun ⟨e, he⟩ ↦ ⟨e, by rwa [eval_minorPoly]⟩, fun ⟨cols, hcols⟩ ↦ ?_⟩
    rw [eval_minorPoly] at hcols
    refine ⟨⟨cols, fun c₁ c₂ heq ↦ by
      by_contra hne; exact hcols (Matrix.det_zero_of_column_eq hne fun row ↦ by simp [heq])⟩, hcols⟩
  have hsum_li : LinearIndependent E (augmentedBlockMatrix B v).row ↔
      coordSpan v ⊓ Submodule.span E (Set.range B) = ⊥ := by
    rw [hrow_eq, linearIndependent_sum, disjoint_iff, inf_comm, coordSpan_def]
    exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hB, linearIndependent_coordBlockVec hv, h⟩⟩
  rw [← not_iff_not]; push Not; exact hli_iff.symm.trans hsum_li

/-! ### 3. Partial derivatives of multilinear minor polynomials -/

/-- Partial derivative evaluation formula for `Projectivization.minorPoly`: differentiating
`minorPoly B cols` with respect to `(i, j)` and evaluating at `v` replaces the `i`-th block `v i`
by the standard basis vector `Pi.single j 1`. -/
theorem eval_pderiv_minorPoly (B : Matrix (Fin m) (Fin n × Fin r) E)
    (cols : Fin m ⊕ Fin n → Fin n × Fin r) (v : Fin n → Fin r → E)
    (i : Fin n) (j : Fin r) :
    MvPolynomial.eval (Function.uncurry v) (MvPolynomial.pderiv (i, j) (minorPoly B cols)) =
      MvPolynomial.eval (Function.uncurry (Function.update v i (Pi.single j 1)))
        (minorPoly B cols) := by
  have hleib : ∀ (s : Finset (Fin m ⊕ Fin n))
      (f : Fin m ⊕ Fin n → MvPolynomial (Fin n × Fin r) E),
      MvPolynomial.pderiv (i, j) (∏ k ∈ s, f k) =
        ∑ k ∈ s, MvPolynomial.pderiv (i, j) (f k) * ∏ l ∈ s.erase k, f l := fun s f ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s has ih =>
      rw [Finset.prod_cons, MvPolynomial.pderiv_mul, ih, Finset.sum_cons,
        Finset.erase_cons, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.erase_cons_of_ne has (fun h ↦ has (h ▸ hk)), Finset.prod_cons]; ring
  rw [eval_minorPoly, minorPoly_def, Matrix.det_apply', Matrix.det_apply', map_sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hcast : MvPolynomial.pderiv (i, j)
      (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n × Fin r) E) *
        ∏ col : Fin m ⊕ Fin n, ((formalAugmentedMatrix B).submatrix id cols) (σ col) col) =
      ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n × Fin r) E) *
        MvPolynomial.pderiv (i, j)
          (∏ col : Fin m ⊕ Fin n, ((formalAugmentedMatrix B).submatrix id cols) (σ col) col) := by
    rw [show (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n × Fin r) E)) =
        MvPolynomial.C (((Equiv.Perm.sign σ : ℤ) : E)) by rw [map_intCast],
      MvPolynomial.pderiv_C_mul]
  rw [hcast, map_mul, map_intCast, hleib, map_sum]
  congr 1
  have hterm : ∀ col : Fin m ⊕ Fin n, col ≠ σ.symm (Sum.inr i) →
      MvPolynomial.pderiv (i, j)
        (((formalAugmentedMatrix B).submatrix id cols) (σ col) col) = 0 := fun col hcol ↦ by
    have hσne : σ col ≠ Sum.inr i := fun h ↦ hcol (σ.symm_apply_eq.mpr h.symm).symm
    cases hσ : σ col with
    | inl a => simp [Matrix.submatrix_apply]
    | inr k =>
      have hki : k ≠ i := fun hk ↦ hσne (by rw [hσ, hk])
      simp only [Matrix.submatrix_apply, id_eq, formalAugmentedMatrix_inr]
      split_ifs with h1
      · exact MvPolynomial.pderiv_X_of_ne fun hpair ↦
          hki (by simpa [h1] using congrArg Prod.fst hpair)
      · exact map_zero _
  rw [Finset.sum_eq_single (σ.symm (Sum.inr i))
      (fun col _ hne ↦ by rw [hterm col hne, zero_mul, map_zero]) (by simp),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (σ.symm (Sum.inr i))),
    map_mul, map_prod]
  congr 1
  · simp only [Matrix.submatrix_apply, id_eq, Equiv.apply_symm_apply, formalAugmentedMatrix_inr,
      augmentedBlockMatrix_inr, Function.update_self]
    split_ifs with h1
    · rw [MvPolynomial.pderiv_X]
      by_cases h2 : (cols (σ.symm (Sum.inr i))).2 = j
      · have hp : cols (σ.symm (Sum.inr i)) = (i, j) := Prod.ext h1 h2
        rw [hp, Pi.single_eq_same, map_one, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne (fun h ↦ h2 (congrArg Prod.snd h)), map_zero, Pi.single_eq_of_ne h2]
    · simp
  · refine Finset.prod_congr rfl fun col hcol ↦ ?_
    have hσne : σ col ≠ Sum.inr i := fun h ↦
      Finset.ne_of_mem_erase hcol (σ.symm_apply_eq.mpr h.symm).symm
    cases hσ : σ col with
    | inl a => simp [Matrix.submatrix_apply]
    | inr k =>
      have hki : k ≠ i := fun hk ↦ hσne (by rw [hσ, hk])
      simp only [Matrix.submatrix_apply, id_eq, formalAugmentedMatrix_inr,
        augmentedBlockMatrix_inr, Function.update_of_ne hki]
      split_ifs with h1
      · rw [eval_X, Function.uncurry_apply_pair, h1]
      · simp

/-- Vanishing of all partial derivatives of `minorPoly B cols` in the `i`-th coordinate block is
equivalent to vanishing of `minorPoly B cols` whenever the `i`-th factor is replaced by an
arbitrary vector `w : Fin r → E`. -/
theorem forall_eval_pderiv_minorPoly_eq_zero_iff
    (B : Matrix (Fin m) (Fin n × Fin r) E) (cols : Fin m ⊕ Fin n → Fin n × Fin r)
    (v : Fin n → Fin r → E) (i : Fin n) :
    (∀ j : Fin r,
      MvPolynomial.eval (Function.uncurry v) (MvPolynomial.pderiv (i, j) (minorPoly B cols)) = 0) ↔
      ∀ w : Fin r → E,
        MvPolynomial.eval (Function.uncurry (Function.update v i w)) (minorPoly B cols) = 0 := by
  refine ⟨fun h w ↦ ?_, fun h j ↦ by rw [eval_pderiv_minorPoly]; exact h (Pi.single j 1)⟩
  have hw : w = ∑ j : Fin r, w j • Pi.single j (1 : E) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hsum : ∀ s : Finset (Fin r),
      MvPolynomial.eval (Function.uncurry (Function.update v i
        (∑ j ∈ s, w j • Pi.single j (1 : E)))) (minorPoly B cols) =
      ∑ j ∈ s, w j *
        MvPolynomial.eval (Function.uncurry (Function.update v i (Pi.single j 1)))
          (minorPoly B cols) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      simpa using eval_minorPoly_update_smul B cols v i 0 0
    | cons j s _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons, eval_minorPoly_update_add,
        eval_minorPoly_update_smul, ih]
  rw [hw, hsum]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [← eval_pderiv_minorPoly, h j, mul_zero]

/-- Vanishing of every partial derivative of `minorPoly B cols` at `v` is equivalent to vanishing
of `minorPoly B cols` upon replacing any single factor `v i` by any `w : Fin r → E`. -/
theorem forall_eval_pderiv_minorPoly_pair_eq_zero_iff
    (B : Matrix (Fin m) (Fin n × Fin r) E) (cols : Fin m ⊕ Fin n → Fin n × Fin r)
    (v : Fin n → Fin r → E) :
    (∀ p : Fin n × Fin r,
      MvPolynomial.eval (Function.uncurry v) (MvPolynomial.pderiv p (minorPoly B cols)) = 0) ↔
      ∀ (i : Fin n) (w : Fin r → E),
        MvPolynomial.eval (Function.uncurry (Function.update v i w)) (minorPoly B cols) = 0 := by
  rw [Prod.forall]
  exact forall_congr' fun i ↦ forall_eval_pderiv_minorPoly_eq_zero_iff B cols v i

end SegreGrassmannMinors

/-! ### 4. Bounded-degree homogeneous polynomial vanishing lemma -/

section BoundedDegreeVanishing

private lemma polynomial_eval_eq_zero_of_natDegree_lt_card
    {F E : Type*} [Field F] [Field E] [Algebra F E] [Fintype F]
    {f : Polynomial E} (hdeg : f.natDegree < Fintype.card F)
    (hvan : ∀ a : F, f.eval (algebraMap F E a) = 0) : f = 0 := by
  classical
  by_contra hf
  have hsub : (Finset.univ.image (algebraMap F E)).val ⊆ f.roots := by
    intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hx)
    exact (Polynomial.mem_roots hf).mpr (hvan a)
  have hle : (Finset.univ.image (algebraMap F E)).card ≤ f.roots.card :=
    Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
  rw [Finset.card_image_of_injective _ (algebraMap F E).injective, Finset.card_univ] at hle
  exact absurd (hle.trans (Polynomial.card_roots' f)) (not_le.mpr hdeg)

private lemma polynomial_eq_C_mul_X_pow_sub_X_of_natDegree_le_card
    {F E : Type*} [Field F] [Field E] [Algebra F E] [Fintype F]
    {f : Polynomial E} (hdeg : f.natDegree ≤ Fintype.card F)
    (hvan : ∀ a : F, f.eval (algebraMap F E a) = 0) :
    f = Polynomial.C (f.coeff (Fintype.card F)) *
      (Polynomial.X ^ Fintype.card F - Polynomial.X) := by
  set q := Fintype.card F
  set g : Polynomial E := f - Polynomial.C (f.coeff q) * (Polynomial.X ^ q - Polynomial.X)
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hg_van : ∀ a : F, g.eval (algebraMap F E a) = 0 := fun a ↦ by
    have hpow : (algebraMap F E a) ^ q = algebraMap F E a := by
      rw [← map_pow, FiniteField.pow_card]
    simp [g, hvan a, hpow]
  have hg_deg : g.natDegree < q := by
    by_cases hg0 : g = 0
    · rw [hg0, Polynomial.natDegree_zero]; omega
    · by_contra hge
      push Not at hge
      have hlc : ∀ k : ℕ, q ≤ k → g.coeff k = 0 := fun k hk ↦ by
        rcases eq_or_lt_of_le hk with rfl | hlt
        · have hne : (1 : ℕ) ≠ q := by omega
          simp [g, Polynomial.coeff_X, hne]
        · have hf0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hlt)
          have hne1 : k ≠ q := ne_of_gt hlt
          have hne2 : 1 ≠ k := by omega
          simp [g, hf0, Polynomial.coeff_X, hne1, hne2]
      exact Polynomial.leadingCoeff_ne_zero.mpr hg0 (hlc g.natDegree hge)
  exact sub_eq_zero.mp (polynomial_eval_eq_zero_of_natDegree_lt_card hg_deg hg_van)

private lemma finsupp_degree_cons {m : ℕ} (k : ℕ) (s : Fin m →₀ ℕ) :
    (s.cons k).degree = k + s.degree := by
  classical
  change (s.cons k).sum (fun _ n ↦ n) = k + s.sum (fun _ n ↦ n)
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
    Fin.sum_univ_succ]
  simp

private lemma isHomogeneous_coeff_finSuccEquiv
    {E : Type*} [Field E] {m d : ℕ} {Q : MvPolynomial (Fin (m + 1)) E}
    (hQ : Q.IsHomogeneous d) (k : ℕ) (hk : k ≤ d) :
    ((MvPolynomial.finSuccEquiv E m Q).coeff k).IsHomogeneous (d - k) := by
  intro s hs
  have hmem := (MvPolynomial.mem_support_coeff_finSuccEquiv (f := Q) (i := k) (m := s)).mp
    (MvPolynomial.mem_support_iff.mpr hs)
  have hdeg : (s.cons k).degree = d := by
    simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using hQ (MvPolynomial.mem_support_iff.mp hmem)
  have hcons := finsupp_degree_cons k s
  have hsd : s.degree = d - k := by omega
  simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using hsd

private lemma coeff_finSuccEquiv_eq_zero_of_gt
    {E : Type*} [Field E] {m d : ℕ} {Q : MvPolynomial (Fin (m + 1)) E}
    (hQ : Q.IsHomogeneous d) {k : ℕ} (hk : d < k) :
    (MvPolynomial.finSuccEquiv E m Q).coeff k = 0 := by
  ext s
  rw [MvPolynomial.finSuccEquiv_coeff_coeff, AddMonoidAlgebra.coeff_zero]
  have hcons := finsupp_degree_cons k s
  exact hQ.coeff_eq_zero (by omega)

private lemma mvPolynomial_eq_zero_of_isHomogeneous_of_deg_le_card
    {F E : Type*} [Field F] [Field E] [Algebra F E] [Fintype F] :
    ∀ {m d : ℕ} (Q : MvPolynomial (Fin m) E),
      Q.IsHomogeneous d → d ≤ Fintype.card F →
      (∀ a : Fin m → F, MvPolynomial.eval (fun i ↦ algebraMap F E (a i)) Q = 0) →
      Q = 0 := by
  intro m
  induction m with
  | zero =>
    intro d Q _ _ hvan
    have h0 := hvan Fin.elim0
    rw [MvPolynomial.eq_C_of_isEmpty Q] at h0 ⊢
    rw [MvPolynomial.eval_C] at h0; rw [h0, map_zero]
  | succ m ih =>
    intro d Q hQ hd hvan
    set P : Polynomial (MvPolynomial (Fin m) E) := MvPolynomial.finSuccEquiv E m Q
    have hP_deg : ∀ s : Fin m → E, (P.map (MvPolynomial.eval s)).natDegree ≤ d := fun s ↦
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
        rw [Polynomial.coeff_map, coeff_finSuccEquiv_eq_zero_of_gt hQ hk, map_zero]
    have hP_eval : ∀ (b : F) (a : Fin m → F),
        (P.map (MvPolynomial.eval (fun i ↦ algebraMap F E (a i)))).eval
          (algebraMap F E b) = 0 := fun b a ↦ by
      rw [← MvPolynomial.eval_eq_eval_mv_eval']
      have hcons : Fin.cons (algebraMap F E b) (fun i ↦ algebraMap F E (a i)) =
          fun i ↦ algebraMap F E (Fin.cons (α := fun _ ↦ F) b a i) := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp
      rw [hcons]; exact hvan (Fin.cons (α := fun _ ↦ F) b a)
    have hP_map_zero : ∀ a : Fin m → F,
        P.map (MvPolynomial.eval (fun i ↦ algebraMap F E (a i))) = 0 := by
      rcases lt_or_eq_of_le hd with hlt | rfl
      · exact fun a ↦ polynomial_eval_eq_zero_of_natDegree_lt_card
          (lt_of_le_of_lt (hP_deg _) hlt) (fun b ↦ hP_eval b a)
      · set q := Fintype.card F
        have hq2 : 2 ≤ q := Fintype.one_lt_card
        have hcoeff_q : P.coeff q = 0 := by
          have hdeg0 : (P.coeff q).IsHomogeneous 0 := by
            simpa using isHomogeneous_coeff_finSuccEquiv hQ q le_rfl
          have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
            ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin m)).mpr hdeg0)
          have h1_eval0 : MvPolynomial.eval (0 : Fin m → E) (P.coeff 1) = 0 := by
            have hsmul := (isHomogeneous_coeff_finSuccEquiv hQ 1 (by omega)).eval_smul
              (0 : E) (0 : Fin m → E)
            simpa [zero_pow (by omega : q - 1 ≠ 0)] using hsmul
          have hcoeff1 := congrArg (fun f ↦ f.coeff 1)
            (polynomial_eq_C_mul_X_pow_sub_X_of_natDegree_le_card
              (hP_deg (fun _ ↦ algebraMap F E (0 : F))) (fun b ↦ hP_eval b 0))
          have hne : (1 : ℕ) ≠ Fintype.card F := by omega
          simp only [Polynomial.coeff_map, map_zero, Polynomial.coeff_C_mul,
            Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X_one, hne,
            ↓reduceIte, zero_sub, mul_neg, mul_one] at hcoeff1
          have h0fun : (fun _ : Fin m ↦ (0 : E)) = 0 := rfl
          rw [h0fun, h1_eval0] at hcoeff1
          have hval0 : MvPolynomial.eval (0 : Fin m → E) (P.coeff q) = 0 :=
            neg_eq_zero.mp hcoeff1.symm
          rw [hC, MvPolynomial.eval_C] at hval0
          rw [hC, hval0, map_zero]
        intro a
        have hpoly := polynomial_eq_C_mul_X_pow_sub_X_of_natDegree_le_card
          (hP_deg (fun i ↦ algebraMap F E (a i))) (fun b ↦ hP_eval b a)
        rw [Polynomial.coeff_map, hcoeff_q, map_zero, map_zero, zero_mul] at hpoly
        exact hpoly
    have hP_zero : P = 0 := by
      ext k : 2
      rw [Polynomial.coeff_zero]
      by_cases hk : k ≤ d
      · exact ih (P.coeff k) (isHomogeneous_coeff_finSuccEquiv hQ k hk) (by omega) fun a ↦ by
          simpa using congrArg (fun f ↦ f.coeff k) (hP_map_zero a)
      · exact coeff_finSuccEquiv_eq_zero_of_gt hQ (Nat.lt_of_not_ge hk)
    exact (MvPolynomial.finSuccEquiv E m).injective (by simpa [P] using hP_zero)

private lemma isHomogeneous_aeval_linear
    {E : Type*} [Field E] {m t d : ℕ} (bVec : Fin m → Fin t → E)
    {p : MvPolynomial (Fin t) E} (hp : p.IsHomogeneous d) :
    (MvPolynomial.aeval
      (fun j : Fin t ↦ ∑ i : Fin m, MvPolynomial.C (bVec i j) * MvPolynomial.X i) p).IsHomogeneous
      d := by
  have hlin : ∀ j : Fin t,
      (∑ i : Fin m, MvPolynomial.C (bVec i j) * MvPolynomial.X i).IsHomogeneous 1 := fun j ↦
    IsHomogeneous.sum _ _ _ fun i _ ↦ MvPolynomial.isHomogeneous_C_mul_X _ _
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simpa using MvPolynomial.isHomogeneous_zero (Fin m) E d
  | add p₁ p₂ _ _ ih₁ ih₂ => simpa [map_add] using ih₁.add ih₂
  | monomial s r hs =>
    simp only [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    rw [Finsupp.prod]
    have hprod := IsHomogeneous.prod s.support
      (fun j ↦ (∑ i : Fin m, MvPolynomial.C (bVec i j) * MvPolynomial.X i) ^ s j)
      (fun j ↦ 1 * s j) (fun j _ ↦ (hlin j).pow (s j))
    have hsum : ∑ j ∈ s.support, 1 * s j = d := by
      have hdeg : s.degree = d := by simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using hs
      simpa [Finsupp.degree_apply] using hdeg
    rw [hsum] at hprod; exact hprod.C_mul r

/-- **Bounded-degree homogeneous polynomial vanishing lemma.** Let `F` be a finite subfield of `E`
and let `U` be an `F`-subspace of `Fin t → E` whose `E`-span has the same dimension over `E` as
`U` has over `F`. If a homogeneous polynomial `p : MvPolynomial (Fin t) E` of degree
`d ≤ Nat.card F` vanishes on every vector of `U`, then `p` vanishes on the entire `E`-span
`Submodule.span E (U : Set (Fin t → E))`. -/
theorem eval_eq_zero_of_isHomogeneous_of_deg_le_card
    {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite F] {t d : ℕ}
    {U : Submodule F (Fin t → E)}
    (hdim : Module.finrank E (Submodule.span E (U : Set (Fin t → E))) = Module.finrank F U)
    {p : MvPolynomial (Fin t) E} (hp : p.IsHomogeneous d) (hd : d ≤ Nat.card F)
    (hvan : ∀ u ∈ U, MvPolynomial.eval u p = 0) :
    ∀ v ∈ Submodule.span E (U : Set (Fin t → E)), MvPolynomial.eval v p = 0 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  by_cases hfinU : Module.Finite F U
  · set m := Module.finrank F U
    let b : Module.Basis (Fin m) F U := Module.finBasis F U
    let bVec : Fin m → (Fin t → E) := fun i ↦ (b i : Fin t → E)
    have hbSpan : Submodule.span E (Set.range bVec) = Submodule.span E (U : Set (Fin t → E)) := by
      refine le_antisymm (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ Submodule.subset_span (b i).2)
        (Submodule.span_le.mpr fun u hu ↦ ?_)
      have hval := congrArg Subtype.val (b.sum_repr ⟨u, hu⟩)
      simp only [Submodule.coe_sum, SetLike.val_smul] at hval
      have hu_eq : u = ∑ i : Fin m, (algebraMap F E (b.repr ⟨u, hu⟩ i)) • bVec i :=
        hval.symm.trans (Finset.sum_congr rfl fun i _ ↦
          (algebraMap_smul E (b.repr ⟨u, hu⟩ i) (bVec i)).symm)
      rw [hu_eq]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    let φ : (Fin m → E) →ₗ[E] (Fin t → E) := Fintype.linearCombination E bVec
    let Q : MvPolynomial (Fin m) E := MvPolynomial.aeval
      (fun j : Fin t ↦ ∑ i : Fin m, MvPolynomial.C (bVec i j) * MvPolynomial.X i) p
    have hQ_eval : ∀ c : Fin m → E, MvPolynomial.eval c Q = MvPolynomial.eval (φ c) p := fun c ↦ by
      have hcomp := MvPolynomial.comp_aeval_apply
        (fun j : Fin t ↦ ∑ i : Fin m, MvPolynomial.C (bVec i j) * MvPolynomial.X i)
        (MvPolynomial.aeval c) p
      simp only [MvPolynomial.aeval_eq_eval] at hcomp
      change MvPolynomial.eval c _ = _
      rw [hcomp]
      have harg : (fun j : Fin t ↦ MvPolynomial.eval c
          (∑ i : Fin m, MvPolynomial.C (bVec i j) * MvPolynomial.X i)) = φ c := by
        ext j; simp [φ, Fintype.linearCombination_apply, mul_comm]
      rw [harg]
    have hQ0 : Q = 0 :=
      mvPolynomial_eq_zero_of_isHomogeneous_of_deg_le_card Q (isHomogeneous_aeval_linear bVec hp)
        (by rwa [Nat.card_eq_fintype_card] at hd) fun a ↦ by
          rw [hQ_eval]
          have hmem : (∑ i : Fin m, a i • b i : U).1 = φ (fun i ↦ algebraMap F E (a i)) := by
            simp [φ, Fintype.linearCombination_apply, bVec, algebraMap_smul]
          exact hmem ▸ hvan _ (∑ i : Fin m, a i • b i : U).2
    intro v hv
    rw [← hbSpan, Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨c, rfl⟩ := hv
    have hvc : (∑ i : Fin m, c i • bVec i) = φ c := by simp [φ, Fintype.linearCombination_apply]
    rw [hvc, ← hQ_eval, hQ0, map_zero]
  · rw [Module.finrank_of_not_finite hfinU] at hdim
    intro v hv
    rw [Submodule.finrank_eq_zero.mp hdim, Submodule.mem_bot] at hv
    exact hv ▸ hvan 0 (Submodule.zero_mem U)

/-- Projective / punctured-subspace corollary of
`Projectivization.eval_eq_zero_of_isHomogeneous_of_deg_le_card`: for positive degree `d ≠ 0`
with `d ≤ Nat.card F`, vanishing of a degree-`d` homogeneous polynomial `p` on all nonzero vectors
of `U` (equivalently on the `F`-linear set induced by `U` in `ℙ E (Fin t → E)`) forces `p` to
vanish on all of `Submodule.span E (U : Set (Fin t → E))`. -/
theorem eval_eq_zero_of_isHomogeneous_of_deg_le_card_of_ne_zero
    {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite F] {t d : ℕ}
    {U : Submodule F (Fin t → E)}
    (hdim : Module.finrank E (Submodule.span E (U : Set (Fin t → E))) = Module.finrank F U)
    {p : MvPolynomial (Fin t) E} (hp : p.IsHomogeneous d) (hd0 : d ≠ 0) (hd : d ≤ Nat.card F)
    (hvan : ∀ u ∈ U, u ≠ 0 → MvPolynomial.eval u p = 0) :
    ∀ v ∈ Submodule.span E (U : Set (Fin t → E)), MvPolynomial.eval v p = 0 := by
  refine eval_eq_zero_of_isHomogeneous_of_deg_le_card hdim hp hd fun u hu ↦ ?_
  by_cases hu0 : u = 0
  · subst hu0; simpa [zero_pow hd0] using hp.eval_smul (0 : E) (0 : Fin t → E)
  · exact hvan u hu hu0

end BoundedDegreeVanishing

/-! ### 5. Concrete non-vacuity and separation witnesses over finite fields -/

section FiniteFieldWitnesses

/-- Concrete positive and negative non-vacuity witness for `Projectivization.segreVariety`,
`Projectivization.minorPoly`, `Projectivization.minorLinearForm`, and
`Projectivization.eval_pderiv_minorPoly` on `Fin 2 → GaloisField 2 2`. -/
theorem exists_nontrivial_segre_minor_witness_gf4 :
    let E := GaloisField 2 2
    ∃ (B : Matrix (Fin 2) (Fin 2 × Fin 2) E) (e : Fin 2 ⊕ Fin 2 ≃ Fin 2 × Fin 2)
      (v₁ v₂ : Fin 2 → Fin 2 → E) (hv₁ : ∀ i, v₁ i ≠ 0) (hv₂ : ∀ i, v₂ i ≠ 0),
      LinearIndependent E B ∧
      mk E (segreCoordMap v₁) (segreCoordMap_ne_zero hv₁) ∈ segreVariety E 2 2 ∧
      mk E (segreCoordMap v₂) (segreCoordMap_ne_zero hv₂) ∈ segreVariety E 2 2 ∧
      minorHyperplaneForm B e (segreCoordMap v₁) = 0 ∧
      minorHyperplaneForm B e (segreCoordMap v₂) ≠ 0 ∧
      coordSpan v₁ ⊓ Submodule.span E (Set.range B) ≠ ⊥ ∧
      coordSpan v₂ ⊓ Submodule.span E (Set.range B) = ⊥ := by
  let E := GaloisField 2 2
  let B : Matrix (Fin 2) (Fin 2 × Fin 2) E := Matrix.of fun a p ↦
    if a = 0 then (if p = (0, 0) then 1 else 0) else (if p = (1, 0) then 1 else 0)
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 2 × Fin 2 :=
    { toFun := fun x ↦ match x with
        | Sum.inl 0 => (0, 0) | Sum.inl 1 => (1, 0)
        | Sum.inr 0 => (0, 1) | Sum.inr 1 => (1, 1)
      invFun := fun p ↦ match p with
        | (0, 0) => Sum.inl 0 | (1, 0) => Sum.inl 1
        | (0, 1) => Sum.inr 0 | (1, 1) => Sum.inr 1
      left_inv := fun x ↦ by rcases x with a | i <;> (try fin_cases a) <;> (try fin_cases i) <;> rfl
      right_inv := fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> rfl }
  let v₁ : Fin 2 → Fin 2 → E := fun _ j ↦ if j = 0 then 1 else 0
  let v₂ : Fin 2 → Fin 2 → E := fun _ j ↦ if j = 1 then 1 else 0
  have hv₁ : ∀ i, v₁ i ≠ 0 := fun i h ↦
    one_ne_zero (α := E) (by simpa [v₁] using congrFun h (0 : Fin 2))
  have hv₂ : ∀ i, v₂ i ≠ 0 := fun i h ↦
    one_ne_zero (α := E) (by simpa [v₂] using congrFun h (1 : Fin 2))
  have hB : LinearIndependent E (B : Fin 2 → Fin 2 × Fin 2 → E) :=
    Fintype.linearIndependent_iff.mpr fun g hg a ↦ by
      fin_cases a
      · simpa [B, Fin.sum_univ_two] using congrFun hg ((0 : Fin 2), (0 : Fin 2))
      · simpa [B, Fin.sum_univ_two] using congrFun hg ((1 : Fin 2), (0 : Fin 2))
  have hdet₁ : ((augmentedBlockMatrix B v₁).submatrix id e).det = 0 :=
    Matrix.det_zero_of_column_eq (i := Sum.inr (0 : Fin 2)) (j := Sum.inr (1 : Fin 2))
      (by decide) fun row ↦ by
        rcases row with a | i
        · fin_cases a <;> simp [B, v₁, e]
        · fin_cases i <;> simp [B, v₁, e]
  have hdet₂ : ((augmentedBlockMatrix B v₂).submatrix id e).det ≠ 0 := by
    have hId : (augmentedBlockMatrix B v₂).submatrix id e = 1 := by
      ext row col
      rcases row with a | i <;> rcases col with b | j
      · fin_cases a <;> fin_cases b <;> simp [B, v₂, e]
      · fin_cases a <;> fin_cases j <;> simp [B, v₂, e]
      · fin_cases i <;> fin_cases b <;> simp [B, v₂, e]
      · fin_cases i <;> fin_cases j <;> simp [B, v₂, e]
    rw [hId, Matrix.det_one]; exact one_ne_zero
  have hform₁ : minorHyperplaneForm B e (segreCoordMap v₁) = 0 := by
    rw [minorHyperplaneForm_def, ← eval_minorPoly_eq_minorLinearForm_segreCoordMap,
      eval_minorPoly, hdet₁]
  have hform₂ : minorHyperplaneForm B e (segreCoordMap v₂) ≠ 0 := by
    rw [minorHyperplaneForm_def, ← eval_minorPoly_eq_minorLinearForm_segreCoordMap, eval_minorPoly]
    exact hdet₂
  refine ⟨B, e, v₁, v₂, hv₁, hv₂, hB,
    mk_segreCoordMap_mem_segreVariety hv₁, mk_segreCoordMap_mem_segreVariety hv₂,
    hform₁, hform₂,
    (forall_eval_minorPoly_eq_zero_iff hB hv₁).mp
      ((forall_eval_minorPoly_eq_zero_iff_minorHyperplaneForm B e v₁).mpr hform₁), ?_⟩
  by_contra hne
  exact hform₂ ((forall_eval_minorPoly_eq_zero_iff_minorHyperplaneForm B e v₂).mp
    ((forall_eval_minorPoly_eq_zero_iff hB hv₂).mpr hne))

/-- Concrete positive and negative non-vacuity witness for
`Projectivization.eval_eq_zero_of_isHomogeneous_of_deg_le_card` on
`Fin 2 → GaloisField 2 2` over `ZMod 2`: the degree-`2` homogeneous polynomial
`X 0 ^ 2 - X 0 * X 1` vanishes on the `ZMod 2`-line `U = span (1, 1)` and hence on its
`GaloisField 2 2`-span, whereas the degree-`3` homogeneous polynomial
`X 0 ^ 2 * X 1 - X 0 * X 1 ^ 2` vanishes on `(ZMod 2)^2` without vanishing on all of
`(GaloisField 2 2)^2` (sharpness of `d ≤ Nat.card F`). -/
theorem exists_nontrivial_vanishing_witness_gf4 :
    let F := ZMod 2
    let E := GaloisField 2 2
    ∃ (U : Submodule F (Fin 2 → E)) (p q : MvPolynomial (Fin 2) E) (v₀ : Fin 2 → E),
      Module.finrank E (Submodule.span E (U : Set (Fin 2 → E))) = Module.finrank F U ∧
      p.IsHomogeneous 2 ∧
      (∀ u ∈ U, MvPolynomial.eval u p = 0) ∧
      (∀ v ∈ Submodule.span E (U : Set (Fin 2 → E)), MvPolynomial.eval v p = 0) ∧
      q.IsHomogeneous 3 ∧
      (∀ a : Fin 2 → F, MvPolynomial.eval (fun i ↦ algebraMap F E (a i)) q = 0) ∧
      MvPolynomial.eval v₀ q ≠ 0 := by
  let F := ZMod 2
  let E := GaloisField 2 2
  let w : Fin 2 → E := fun _ ↦ 1
  have hw0 : w ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  let U : Submodule F (Fin 2 → E) := Submodule.span F ({w} : Set (Fin 2 → E))
  have hspanE :
      Submodule.span E (U : Set (Fin 2 → E)) = Submodule.span E ({w} : Set (Fin 2 → E)) := by
    refine le_antisymm (Submodule.span_le.mpr fun u hu ↦ ?_)
      (Submodule.span_mono (Set.singleton_subset_iff.mpr (Submodule.subset_span rfl)))
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    exact Submodule.mem_span_singleton.mpr ⟨algebraMap F E c, algebraMap_smul E c w⟩
  have hdim : Module.finrank E (Submodule.span E (U : Set (Fin 2 → E))) = Module.finrank F U := by
    rw [hspanE, finrank_span_singleton hw0, finrank_span_singleton hw0]
  let p : MvPolynomial (Fin 2) E := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 1
  have hp : p.IsHomogeneous 2 := by
    have h1 : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) E).IsHomogeneous 2 := by
      simpa using (MvPolynomial.isHomogeneous_X E (0 : Fin 2)).pow 2
    have h2 : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) E).IsHomogeneous 2 := by
      simpa using (MvPolynomial.isHomogeneous_X E (0 : Fin 2)).mul
        (MvPolynomial.isHomogeneous_X E (1 : Fin 2))
    exact h1.sub h2
  have hp_van : ∀ u ∈ U, MvPolynomial.eval u p = 0 := fun u hu ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    simp [p, w, sq]
  let q : MvPolynomial (Fin 2) E :=
    MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2
  have hq : q.IsHomogeneous 3 := by
    have h1 : (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 : MvPolynomial (Fin 2) E).IsHomogeneous 3 :=
      by simpa using ((MvPolynomial.isHomogeneous_X E (0 : Fin 2)).pow 2).mul
          (MvPolynomial.isHomogeneous_X E (1 : Fin 2))
    have h2 : (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) E).IsHomogeneous 3 :=
      by simpa using (MvPolynomial.isHomogeneous_X E (0 : Fin 2)).mul
          ((MvPolynomial.isHomogeneous_X E (1 : Fin 2)).pow 2)
    exact h1.sub h2
  have hq_van : ∀ a : Fin 2 → F,
      MvPolynomial.eval (fun i ↦ algebraMap F E (a i)) q = 0 := fun a ↦ by
    have hpow : ∀ x : F, x ^ 2 = x := fun x ↦ by
      have hcard : Fintype.card F = 2 := ZMod.card 2
      simpa [hcard] using FiniteField.pow_card x
    simp only [q, map_sub, map_mul, map_pow, MvPolynomial.eval_X]
    rw [← map_pow, hpow, ← map_pow, hpow, sub_self]
  have hcardE : Nat.card E = 4 := by simpa using GaloisField.card 2 2 (by decide)
  have hfinE : Finite E := Nat.finite_of_card_ne_zero (by omega)
  have hexE : ∃ α : E, α ≠ 0 ∧ α ≠ 1 := by
    classical
    let _ : Fintype E := Fintype.ofFinite E
    by_contra! h
    have hsub : (Finset.univ : Finset E) ⊆ ({0, 1} : Finset E) := fun x _ ↦ by
      by_cases hx0 : x = 0 <;> simp [hx0, h x]
    have hle : Fintype.card E ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
    rw [Nat.card_eq_fintype_card] at hcardE; omega
  obtain ⟨α, hα0, hα1⟩ := hexE
  have hq_ne : MvPolynomial.eval (![α, 1] : Fin 2 → E) q ≠ 0 := by
    simp only [q, map_sub, map_mul, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_pow, mul_one, sub_ne_zero]
    intro hsq
    rcases mul_eq_zero.mp (show α * (α - 1) = 0 by rw [mul_sub, mul_one, ← sq, hsq, sub_self]) with
      rfl | hsub0
    · exact hα0 rfl
    · exact hα1 (sub_eq_zero.mp hsub0)
  exact ⟨U, p, q, ![α, 1], hdim, hp, hp_van,
    eval_eq_zero_of_isHomogeneous_of_deg_le_card hdim hp
      (by rw [Nat.card_eq_fintype_card, ZMod.card]) hp_van,
    hq, hq_van, hq_ne⟩

end FiniteFieldWitnesses

end Projectivization
