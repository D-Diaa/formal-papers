module

public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Standard Symplectic Forms, Hyperbolic Pair Counting, and Darboux Bases

Constructs the concrete symplectic matrix subgroup $\mathrm{Sp}_{2n}(F)$ inside
$\mathrm{GL}(F^n \oplus F^n)$ and $\mathrm{GL}_{2n}(F)$, establishes alternating, nondegeneracy,
determinant, and transvection properties over arbitrary commutative rings, counts the hyperbolic
pair locus $\mathcal{H}_n(\mathbb{F}_q)$ over finite fields, and proves hyperbolic orthogonal
decomposition and the symplectic Darboux basis theorem over arbitrary fields.

## Main declarations

- `NumberTheory.HermitianLattices.stdSymplecticMatrix`,
  `NumberTheory.HermitianLattices.stdSymplecticForm`,
  `NumberTheory.HermitianLattices.finiteSymplecticSubgroup`,
  `NumberTheory.HermitianLattices.finiteSymplecticSubgroupFin2n`:
  standard alternating form and concrete symplectic subgroups on `Fin n ⊕ Fin n` and `Fin (2 * n)`.
- `NumberTheory.HermitianLattices.symplecticTransvectionLinearEquiv`,
  `NumberTheory.HermitianLattices.symplecticTransvection`,
  `NumberTheory.HermitianLattices.symplecticTransvection_mem`:
  symplectic transvections over any commutative ring.
- `NumberTheory.HermitianLattices.hyperbolicPairSet`,
  `NumberTheory.HermitianLattices.stdHyperbolicPair`,
  `NumberTheory.HermitianLattices.card_hyperbolicPairSet`:
  hyperbolic pairs and exact finite-field cardinality $q^{2n - 1}(q^{2n} - 1)$.
- `NumberTheory.HermitianLattices.hyperbolicPlaneIsometryEquiv`,
  `NumberTheory.HermitianLattices.stdSymplecticSuccIsometryEquiv`,
  `NumberTheory.HermitianLattices.darboux_isometryEquiv_of_basis`,
  `NumberTheory.HermitianLattices.orthogonal_hyperbolicPair_isometryEquiv`:
  hyperbolic orthogonal decomposition and symplectic Darboux basis theorem.
-/

@[expose] public section

open Finset Matrix

namespace NumberTheory.HermitianLattices

/-! ### 1. Standard alternating bilinear form and concrete symplectic subgroup -/

/-- The canonical $2n \times 2n$ block symplectic matrix $\begin{pmatrix} 0 & I_n \\ -I_n & 0
\end{pmatrix}$ on `Fin n ⊕ Fin n` over a commutative ring `F` (\label{def:hl-std-symplectic}). -/
def stdSymplecticMatrix (F : Type*) [CommRing F] (n : ℕ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- Relation between `stdSymplecticMatrix` and `Matrix.J` (\label{prop:hl-std-symplectic-props}). -/
theorem stdSymplecticMatrix_eq_neg_J (F : Type*) [CommRing F] (n : ℕ) :
    stdSymplecticMatrix F n = -Matrix.J (Fin n) F := by
  ext i j
  rcases i with i | i
  · rcases j with j | j
    · simp [stdSymplecticMatrix, Matrix.J]
    · simp [stdSymplecticMatrix, Matrix.J]
  · rcases j with j | j
    · simp [stdSymplecticMatrix, Matrix.J]
    · simp [stdSymplecticMatrix, Matrix.J]

/-- Skew-symmetry $J_n^{\mathsf{T}} = -J_n$ of `stdSymplecticMatrix`
(\label{prop:hl-std-symplectic-props}). -/
@[scoped simp]
theorem stdSymplecticMatrix_transpose (F : Type*) [CommRing F] (n : ℕ) :
    (stdSymplecticMatrix F n)ᵀ = -stdSymplecticMatrix F n := by
  rw [stdSymplecticMatrix_eq_neg_J, Matrix.transpose_neg, Matrix.J_transpose, neg_neg]

/-- Complex-structure identity $J_n^2 = -I_{2n}$ (\label{prop:hl-std-symplectic-props}). -/
@[scoped simp]
theorem stdSymplecticMatrix_mul_self (F : Type*) [CommRing F] (n : ℕ) :
    stdSymplecticMatrix F n * stdSymplecticMatrix F n = -1 := by
  rw [stdSymplecticMatrix_eq_neg_J, neg_mul_neg, Matrix.J_squared]

/-- Orthogonality identity $J_n^{\mathsf{T}} J_n = I_{2n}$
(\label{prop:hl-std-symplectic-props}). -/
theorem stdSymplecticMatrix_transpose_mul_self (F : Type*) [CommRing F] (n : ℕ) :
    (stdSymplecticMatrix F n)ᵀ * stdSymplecticMatrix F n = 1 := by
  rw [stdSymplecticMatrix_transpose, Matrix.neg_mul, stdSymplecticMatrix_mul_self, neg_neg]

/-- The standard alternating bilinear form
$\omega_n(u, v) = \sum_{i=1}^n (u_{1,i} v_{2,i} - u_{2,i} v_{1,i})$ on `Fin n ⊕ Fin n → F`
(\label{def:hl-std-symplectic}). -/
def stdSymplecticForm {F : Type*} [CommRing F] {n : ℕ} :
    LinearMap.BilinForm F (Fin n ⊕ Fin n → F) where
  toFun u :=
    { toFun := fun v ↦ ∑ i : Fin n, (u (.inl i) * v (.inr i) - u (.inr i) * v (.inl i))
      map_add' := fun v w ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Pi.add_apply]
        ring
      map_smul' := fun c v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ by
    change (∑ i : Fin n, ((u₁ (.inl i) + u₂ (.inl i)) * v (.inr i) -
        (u₁ (.inr i) + u₂ (.inr i)) * v (.inl i))) =
      (∑ i : Fin n, (u₁ (.inl i) * v (.inr i) - u₁ (.inr i) * v (.inl i))) +
        ∑ i : Fin n, (u₂ (.inl i) * v (.inr i) - u₂ (.inr i) * v (.inl i))
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  map_smul' c u := LinearMap.ext fun v ↦ by
    change (∑ i : Fin n, ((c * u (.inl i)) * v (.inr i) - (c * u (.inr i)) * v (.inl i))) =
      c * ∑ i : Fin n, (u (.inl i) * v (.inr i) - u (.inr i) * v (.inl i))
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Explicit coordinate formula for `stdSymplecticForm` (\label{def:hl-std-symplectic}). -/
theorem stdSymplecticForm_apply {F : Type*} [CommRing F] {n : ℕ}
    (u v : Fin n ⊕ Fin n → F) :
    stdSymplecticForm u v =
      ∑ i : Fin n, (u (.inl i) * v (.inr i) - u (.inr i) * v (.inl i)) :=
  rfl

/-- Matrix representation $\omega_n(u, v) = u \cdot (J_n v)$ of `stdSymplecticForm`
(\label{prop:hl-std-symplectic-props}). -/
theorem stdSymplecticForm_eq_dotProduct_mulVec {F : Type*} [CommRing F] {n : ℕ}
    (u v : Fin n ⊕ Fin n → F) :
    stdSymplecticForm u v = dotProduct u (stdSymplecticMatrix F n *ᵥ v) := by
  have hv : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) :=
    funext fun x ↦ Sum.casesOn x (fun _ ↦ rfl) (fun _ ↦ rfl)
  conv_rhs => rw [hv]
  rw [stdSymplecticMatrix, Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec, zero_add, add_zero,
    dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
    Pi.neg_apply, mul_neg, ← Finset.sum_add_distrib, stdSymplecticForm_apply, sub_eq_add_neg]

/-- `stdSymplecticForm` is alternating in every characteristic, including $\mathrm{char}(F) = 2$
(\label{prop:hl-std-symplectic-props}). -/
theorem isAlt_stdSymplecticForm {F : Type*} [CommRing F] {n : ℕ} :
    (stdSymplecticForm (F := F) (n := n)).IsAlt := fun u ↦ by
  rw [stdSymplecticForm_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by ring

/-- Vanishing of `stdSymplecticForm` on identical vectors (\label{prop:hl-std-symplectic-props}). -/
@[scoped simp]
theorem stdSymplecticForm_self {F : Type*} [CommRing F] {n : ℕ} (u : Fin n ⊕ Fin n → F) :
    stdSymplecticForm u u = 0 :=
  isAlt_stdSymplecticForm u

/-- Skew-symmetry $\omega_n(u, v) = -\omega_n(v, u)$ of `stdSymplecticForm`
(\label{prop:hl-std-symplectic-props}). -/
theorem stdSymplecticForm_skew {F : Type*} [CommRing F] {n : ℕ} (u v : Fin n ⊕ Fin n → F) :
    stdSymplecticForm u v = -stdSymplecticForm v u := by
  rw [stdSymplecticForm_apply, stdSymplecticForm_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Evaluation of `stdSymplecticForm` against `Pi.single (.inr i) 1` extracts `u (.inl i)`
(\label{prop:hl-std-symplectic-props}). -/
@[scoped simp]
theorem stdSymplecticForm_right_single_inr {F : Type*} [CommRing F] {n : ℕ}
    (u : Fin n ⊕ Fin n → F) (i : Fin n) :
    stdSymplecticForm u (Pi.single (.inr i) (1 : F)) = u (.inl i) := by
  rw [stdSymplecticForm_apply, Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    have hne : (Sum.inr k : Fin n ⊕ Fin n) ≠ Sum.inr i := fun h ↦ hki (Sum.inr.inj h)
    simp [Pi.single_eq_of_ne hne]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Evaluation of `stdSymplecticForm` against `Pi.single (.inl i) 1` extracts `-u (.inr i)`
(\label{prop:hl-std-symplectic-props}). -/
@[scoped simp]
theorem stdSymplecticForm_right_single_inl {F : Type*} [CommRing F] {n : ℕ}
    (u : Fin n ⊕ Fin n → F) (i : Fin n) :
    stdSymplecticForm u (Pi.single (.inl i) (1 : F)) = -u (.inr i) := by
  rw [stdSymplecticForm_apply, Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    have hne : (Sum.inl k : Fin n ⊕ Fin n) ≠ Sum.inl i := fun h ↦ hki (Sum.inl.inj h)
    simp [Pi.single_eq_of_ne hne]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Pairing of standard basis vectors `Pi.single (.inl i) 1` and `Pi.single (.inr j) 1`
(\label{prop:hl-std-symplectic-props}). -/
theorem stdSymplecticForm_single_inl_inr {F : Type*} [CommRing F] {n : ℕ} (i j : Fin n) :
    stdSymplecticForm (Pi.single (.inl i) (1 : F)) (Pi.single (.inr j) (1 : F)) =
      if i = j then 1 else 0 := by
  rw [stdSymplecticForm_right_single_inr]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- `stdSymplecticForm` is nondegenerate over every commutative ring `F`
(\label{prop:hl-std-symplectic-props}). -/
theorem nondegenerate_stdSymplecticForm (F : Type*) [CommRing F] (n : ℕ) :
    (stdSymplecticForm (F := F) (n := n)).Nondegenerate := by
  constructor
  · intro u hu
    ext x
    rcases x with i | i
    · have h0 := hu (Pi.single (.inr i) (1 : F))
      rwa [stdSymplecticForm_right_single_inr] at h0
    · have h0 := hu (Pi.single (.inl i) (1 : F))
      rw [stdSymplecticForm_right_single_inl, neg_eq_zero] at h0
      exact h0
  · intro v hv
    ext x
    rcases x with i | i
    · have h0 := hv (Pi.single (.inr i) (1 : F))
      rw [stdSymplecticForm_skew, stdSymplecticForm_right_single_inr, neg_eq_zero] at h0
      exact h0
    · have h0 := hv (Pi.single (.inl i) (1 : F))
      rw [stdSymplecticForm_skew, stdSymplecticForm_right_single_inl, neg_neg] at h0
      exact h0

/-- The concrete symplectic subgroup $\mathrm{Sp}_{2n}(F) \le \mathrm{GL}(F^n \oplus F^n)$
preserving `stdSymplecticForm` (\label{def:hl-std-symplectic}). -/
def finiteSymplecticSubgroup (F : Type*) [CommRing F] (n : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) F) where
  carrier :=
    {g | ∀ u v : Fin n ⊕ Fin n → F, stdSymplecticForm (g.1 *ᵥ u) (g.1 *ᵥ v) = stdSymplecticForm u v}
  one_mem' := fun u v ↦ by
    rw [Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec, Matrix.one_mulVec]
  mul_mem' {g h} hg hh := fun u v ↦ by
    rw [Matrix.GeneralLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hg (h.1 *ᵥ u) (h.1 *ᵥ v), hh u v]
  inv_mem' {g} hg := fun u v ↦ by
    have h1 := hg (g⁻¹.1 *ᵥ u) (g⁻¹.1 *ᵥ v)
    have hinv : ∀ w : Fin n ⊕ Fin n → F, g.1 *ᵥ (g⁻¹.1 *ᵥ w) = w := fun w ↦ by
      rw [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec]
    rw [hinv u, hinv v] at h1
    exact h1.symm

/-- Membership criterion for `finiteSymplecticSubgroup` (\label{def:hl-std-symplectic}). -/
@[scoped simp]
theorem mem_finiteSymplecticSubgroup_iff {F : Type*} [CommRing F] {n : ℕ}
    {g : Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) F} :
    g ∈ finiteSymplecticSubgroup F n ↔
      ∀ u v : Fin n ⊕ Fin n → F,
        stdSymplecticForm (g.1 *ᵥ u) (g.1 *ᵥ v) = stdSymplecticForm u v :=
  Iff.rfl

private lemma dotProduct_mulVec_stdSymplectic {F : Type*} [CommRing F] {n : ℕ}
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) (u v : Fin n ⊕ Fin n → F) :
    dotProduct (M *ᵥ u) (stdSymplecticMatrix F n *ᵥ (M *ᵥ v)) =
      dotProduct u ((Mᵀ * stdSymplecticMatrix F n * M) *ᵥ v) := by
  calc
    dotProduct (M *ᵥ u) (stdSymplecticMatrix F n *ᵥ (M *ᵥ v))
      = dotProduct (vecMul u Mᵀ) (stdSymplecticMatrix F n *ᵥ (M *ᵥ v)) := by
          rw [Matrix.vecMul_transpose]
    _ = dotProduct u (Mᵀ *ᵥ (stdSymplecticMatrix F n *ᵥ (M *ᵥ v))) := by
          rw [← Matrix.dotProduct_mulVec]
    _ = dotProduct u ((Mᵀ * stdSymplecticMatrix F n * M) *ᵥ v) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Matrix equation $g^{\mathsf{T}} J_n g = J_n$ characterizing `finiteSymplecticSubgroup`
(\label{prop:hl-std-symplectic-props}). -/
theorem mem_finiteSymplecticSubgroup_iff_matrix {F : Type*} [CommRing F] {n : ℕ}
    {g : Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) F} :
    g ∈ finiteSymplecticSubgroup F n ↔
      g.1ᵀ * stdSymplecticMatrix F n * g.1 = stdSymplecticMatrix F n := by
  constructor
  · intro hg
    ext i j
    have h := hg (Pi.single i 1) (Pi.single j 1)
    rw [stdSymplecticForm_eq_dotProduct_mulVec, stdSymplecticForm_eq_dotProduct_mulVec,
      dotProduct_mulVec_stdSymplectic] at h
    simpa using h
  · intro hmat u v
    rw [stdSymplecticForm_eq_dotProduct_mulVec, stdSymplecticForm_eq_dotProduct_mulVec,
      dotProduct_mulVec_stdSymplectic, hmat]

/-- Agreement of `finiteSymplecticSubgroup` with Mathlib's `Matrix.symplecticGroup`
(\label{prop:hl-std-symplectic-props}). -/
theorem mem_finiteSymplecticSubgroup_iff_symplecticGroup {F : Type*} [CommRing F] {n : ℕ}
    {g : Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) F} :
    g ∈ finiteSymplecticSubgroup F n ↔ g.1 ∈ Matrix.symplecticGroup (Fin n) F := by
  rw [mem_finiteSymplecticSubgroup_iff_matrix, SymplecticGroup.mem_iff',
    stdSymplecticMatrix_eq_neg_J]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_inj]

/-- Every symplectic matrix over any commutative ring has determinant `1`
(\label{prop:hl-std-symplectic-props}). -/
theorem det_eq_one_of_mem_finiteSymplecticSubgroup {F : Type*} [CommRing F] {n : ℕ}
    {g : Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) F}
    (hg : g ∈ finiteSymplecticSubgroup F n) :
    g.1.det = 1 :=
  SymplecticGroup.det_eq_one (mem_finiteSymplecticSubgroup_iff_symplecticGroup.mp hg)

/-- Canonical index equivalence `Fin n ⊕ Fin n ≃ Fin (2 * n)` via `finSumFinEquiv`
(\label{def:hl-std-symplectic}). -/
def finSumEquivFinTwoMul (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (Nat.two_mul n).symm)

/-- Reindexing group isomorphism $\mathrm{GL}(F^n \oplus F^n) \cong \mathrm{GL}_{2n}(F)$
(\label{def:hl-std-symplectic}). -/
def glSumMulEquivFinTwoMul (F : Type*) [CommRing F] (n : ℕ) :
    Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) F ≃* Matrix.GeneralLinearGroup (Fin (2 * n)) F :=
  Units.mapEquiv (Matrix.reindexAlgEquiv F F (finSumEquivFinTwoMul n)).toMulEquiv

@[scoped simp]
theorem glSumMulEquivFinTwoMul_val {F : Type*} [CommRing F] {n : ℕ}
    (h : Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) F) :
    (glSumMulEquivFinTwoMul F n h).1 =
      Matrix.reindex (finSumEquivFinTwoMul n) (finSumEquivFinTwoMul n) h.1 := rfl

@[scoped simp]
theorem glSumMulEquivFinTwoMul_symm_val {F : Type*} [CommRing F] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin (2 * n)) F) :
    ((glSumMulEquivFinTwoMul F n).symm g).1 =
      (Matrix.reindex (finSumEquivFinTwoMul n) (finSumEquivFinTwoMul n)).symm g.1 := rfl

/-- The standard alternating bilinear form transported to `Fin (2 * n) → F`
(\label{def:hl-std-symplectic}). -/
def stdSymplecticFormFin2n {F : Type*} [CommRing F] {n : ℕ} :
    LinearMap.BilinForm F (Fin (2 * n) → F) :=
  stdSymplecticForm.comp
    (LinearEquiv.funCongrLeft F F (finSumEquivFinTwoMul n)).toLinearMap
    (LinearEquiv.funCongrLeft F F (finSumEquivFinTwoMul n)).toLinearMap

/-- Evaluation formula for `stdSymplecticFormFin2n` (\label{def:hl-std-symplectic}). -/
@[scoped simp]
theorem stdSymplecticFormFin2n_apply {F : Type*} [CommRing F] {n : ℕ}
    (u v : Fin (2 * n) → F) :
    stdSymplecticFormFin2n u v =
      stdSymplecticForm (u ∘ finSumEquivFinTwoMul n) (v ∘ finSumEquivFinTwoMul n) :=
  rfl

/-- Concrete symplectic subgroup $\mathrm{Sp}_{2n}^{\mathrm{flat}}(F) \le \mathrm{GL}_{2n}(F)$
on `Fin (2 * n)` (\label{def:hl-std-symplectic}). -/
def finiteSymplecticSubgroupFin2n (F : Type*) [CommRing F] (n : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin (2 * n)) F) :=
  (finiteSymplecticSubgroup F n).map (glSumMulEquivFinTwoMul F n).toMonoidHom

/-- Canonical group isomorphism $\mathrm{Sp}_{2n}(F) \cong \mathrm{Sp}_{2n}^{\mathrm{flat}}(F)$
between the `Fin n ⊕ Fin n` and `Fin (2 * n)` models (\label{def:hl-std-symplectic}). -/
noncomputable def finiteSymplecticSubgroupMulEquivFin2n (F : Type*) [CommRing F] (n : ℕ) :
    finiteSymplecticSubgroup F n ≃* finiteSymplecticSubgroupFin2n F n :=
  Subgroup.equivMapOfInjective (finiteSymplecticSubgroup F n)
    (glSumMulEquivFinTwoMul F n).toMonoidHom (glSumMulEquivFinTwoMul F n).injective

/-- Membership in `finiteSymplecticSubgroupFin2n` is equivalent to preserving
`stdSymplecticFormFin2n` (\label{def:hl-std-symplectic}). -/
theorem mem_finiteSymplecticSubgroupFin2n_iff {F : Type*} [CommRing F] {n : ℕ}
    {g : Matrix.GeneralLinearGroup (Fin (2 * n)) F} :
    g ∈ finiteSymplecticSubgroupFin2n F n ↔
      ∀ u v : Fin (2 * n) → F,
        stdSymplecticFormFin2n (g.1 *ᵥ u) (g.1 *ᵥ v) = stdSymplecticFormFin2n u v := by
  let e := finSumEquivFinTwoMul n
  constructor
  · rintro ⟨h, hh, rfl⟩ u v
    have hmul : ∀ w : Fin (2 * n) → F, ((glSumMulEquivFinTwoMul F n h).1 *ᵥ w) ∘ e =
        h.1 *ᵥ (w ∘ e) := fun w ↦ by
      ext x
      change dotProduct (fun j ↦ h.1 (e.symm (e x)) (e.symm j)) w = dotProduct (h.1 x) (w ∘ e)
      simp only [Equiv.symm_apply_apply, dotProduct, Function.comp_apply]
      exact (e.sum_comp fun j ↦ h.1 x (e.symm j) * w j).symm.trans
        (Finset.sum_congr rfl fun y _ ↦ by simp)
    change stdSymplecticForm (((glSumMulEquivFinTwoMul F n h).1 *ᵥ u) ∘ e)
        (((glSumMulEquivFinTwoMul F n h).1 *ᵥ v) ∘ e) =
      stdSymplecticForm (u ∘ e) (v ∘ e)
    rw [hmul u, hmul v]
    exact hh (u ∘ e) (v ∘ e)
  · intro hg
    refine ⟨(glSumMulEquivFinTwoMul F n).symm g, ?_,
      (glSumMulEquivFinTwoMul F n).apply_symm_apply g⟩
    intro u v
    have h1 := hg (u ∘ e.symm) (v ∘ e.symm)
    have hcomp : ∀ w : Fin n ⊕ Fin n → F, (w ∘ e.symm) ∘ e = w := fun w ↦ funext fun _ ↦ by simp
    have hmul : ∀ w : Fin n ⊕ Fin n → F,
        (g.1 *ᵥ (w ∘ e.symm)) ∘ e = ((glSumMulEquivFinTwoMul F n).symm g).1 *ᵥ w := fun w ↦ by
      ext x
      change dotProduct (g.1 (e x)) (w ∘ e.symm) = dotProduct (fun y ↦ g.1 (e x) (e y)) w
      simp only [dotProduct, Function.comp_apply]
      exact (e.sum_comp fun j ↦ g.1 (e x) j * w (e.symm j)).symm.trans
        (Finset.sum_congr rfl fun y _ ↦ by simp)
    change stdSymplecticForm ((g.1 *ᵥ (u ∘ e.symm)) ∘ e) ((g.1 *ᵥ (v ∘ e.symm)) ∘ e) =
      stdSymplecticForm ((u ∘ e.symm) ∘ e) ((v ∘ e.symm) ∘ e) at h1
    rwa [hcomp u, hcomp v, hmul u, hmul v] at h1

/-! ### 2. Symplectic linear equivalences and transvections -/

/-- Group isomorphism between `GL (Fin n ⊕ Fin n) F` and linear automorphisms of
`Fin n ⊕ Fin n → F`. -/
def glToLinearEquiv (F : Type*) [CommRing F] (n : ℕ) :
    Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) F ≃*
      ((Fin n ⊕ Fin n → F) ≃ₗ[F] (Fin n ⊕ Fin n → F)) :=
  Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv F (Fin n ⊕ Fin n → F))

@[scoped simp]
theorem glToLinearEquiv_apply {F : Type*} [CommRing F] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) F) (v : Fin n ⊕ Fin n → F) :
    glToLinearEquiv F n g v = g.1 *ᵥ v :=
  rfl

@[scoped simp]
theorem glToLinearEquiv_symm_mulVec {F : Type*} [CommRing F] {n : ℕ}
    (e : (Fin n ⊕ Fin n → F) ≃ₗ[F] (Fin n ⊕ Fin n → F)) (v : Fin n ⊕ Fin n → F) :
    ((glToLinearEquiv F n).symm e).1 *ᵥ v = e v := by
  change glToLinearEquiv F n ((glToLinearEquiv F n).symm e) v = e v
  rw [MulEquiv.apply_symm_apply]

/-- Converts a symplectic self-isometry of `stdSymplecticForm` into an element of
`finiteSymplecticSubgroup F n`. -/
def symplecticGroupOfIsometryEquiv {F : Type*} [CommRing F] {n : ℕ}
    (φ : (stdSymplecticForm (F := F) (n := n)).IsometryEquiv
      (stdSymplecticForm (F := F) (n := n))) :
    finiteSymplecticSubgroup F n :=
  ⟨(glToLinearEquiv F n).symm φ.toLinearEquiv, fun u v ↦ by
    rw [glToLinearEquiv_symm_mulVec, glToLinearEquiv_symm_mulVec]
    exact φ.map_app v u⟩

@[scoped simp]
theorem symplecticGroupOfIsometryEquiv_mulVec {F : Type*} [CommRing F] {n : ℕ}
    (φ : (stdSymplecticForm (F := F) (n := n)).IsometryEquiv
      (stdSymplecticForm (F := F) (n := n)))
    (v : Fin n ⊕ Fin n → F) :
    (symplecticGroupOfIsometryEquiv φ).1.1 *ᵥ v = φ v :=
  glToLinearEquiv_symm_mulVec φ.toLinearEquiv v

/-- Symplectic transvection $T_{u, c}(x) = x + c \omega_n(x, u) u$ as a linear automorphism over
any commutative ring (\label{prop:hl-std-symplectic-props}). -/
def symplecticTransvectionLinearEquiv {F : Type*} [CommRing F] {n : ℕ}
    (u : Fin n ⊕ Fin n → F) (c : F) :
    (Fin n ⊕ Fin n → F) ≃ₗ[F] (Fin n ⊕ Fin n → F) where
  toFun x := x + (c * stdSymplecticForm x u) • u
  map_add' x y := by
    simp only [map_add, LinearMap.add_apply, mul_add, add_smul]
    abel
  map_smul' r x := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
    congr 2
    ring
  invFun x := x + (-c * stdSymplecticForm x u) • u
  left_inv x := by
    dsimp only []
    have hxu : stdSymplecticForm (x + (c * stdSymplecticForm x u) • u) u = stdSymplecticForm x u :=
      by rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          stdSymplecticForm_self, mul_zero, add_zero]
    rw [hxu, neg_mul, neg_smul, add_neg_cancel_right]
  right_inv x := by
    dsimp only []
    have hxu : stdSymplecticForm (x + (-c * stdSymplecticForm x u) • u) u = stdSymplecticForm x u :=
      by rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          stdSymplecticForm_self, mul_zero, add_zero]
    rw [hxu, neg_mul, neg_smul, neg_add_cancel_right]

/-- Matrix element in `GL (Fin n ⊕ Fin n) F` representing the symplectic transvection $T_{u, c}$
(\label{prop:hl-std-symplectic-props}). -/
def symplecticTransvection {F : Type*} [CommRing F] {n : ℕ}
    (u : Fin n ⊕ Fin n → F) (c : F) :
    Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) F :=
  (glToLinearEquiv F n).symm (symplecticTransvectionLinearEquiv u c)

/-- Every symplectic transvection $T_{u, c}$ belongs to `finiteSymplecticSubgroup F n`
(\label{prop:hl-std-symplectic-props}). -/
theorem symplecticTransvection_mem {F : Type*} [CommRing F] {n : ℕ}
    (u : Fin n ⊕ Fin n → F) (c : F) :
    symplecticTransvection u c ∈ finiteSymplecticSubgroup F n := by
  rw [mem_finiteSymplecticSubgroup_iff]
  intro x y
  simp only [symplecticTransvection, glToLinearEquiv_symm_mulVec, symplecticTransvectionLinearEquiv,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul, stdSymplecticForm_self, mul_zero, add_zero]
  rw [stdSymplecticForm_skew u y]
  ring

/-! ### 3. Hyperbolic pairs and exact finite-field counting -/

/-- The locus $\mathcal{H}_n(F) = \{(e, f) : \omega_n(e, f) = 1\}$ of hyperbolic pairs in
`(Fin n ⊕ Fin n → F) × (Fin n ⊕ Fin n → F)` (\label{def:hl-hyperbolic-pairs}). -/
def hyperbolicPairSet (F : Type*) [CommRing F] (n : ℕ) :
    Set ((Fin n ⊕ Fin n → F) × (Fin n ⊕ Fin n → F)) :=
  {p | stdSymplecticForm p.1 p.2 = 1}

@[scoped simp]
theorem mem_hyperbolicPairSet_iff {F : Type*} [CommRing F] {n : ℕ}
    {p : (Fin n ⊕ Fin n → F) × (Fin n ⊕ Fin n → F)} :
    p ∈ hyperbolicPairSet F n ↔ stdSymplecticForm p.1 p.2 = 1 :=
  Iff.rfl

/-- The first vector of a hyperbolic pair over a nontrivial ring is nonzero
(\label{def:hl-hyperbolic-pairs}). -/
theorem fst_ne_zero_of_mem_hyperbolicPairSet {F : Type*} [CommRing F] [Nontrivial F] {n : ℕ}
    {p : (Fin n ⊕ Fin n → F) × (Fin n ⊕ Fin n → F)} (hp : p ∈ hyperbolicPairSet F n) :
    p.1 ≠ 0 := fun h0 ↦ by
  have h1 : stdSymplecticForm p.1 p.2 = 1 := hp
  rw [h0, map_zero, LinearMap.zero_apply] at h1
  exact zero_ne_one h1

/-- The second vector of a hyperbolic pair over a nontrivial ring is nonzero
(\label{def:hl-hyperbolic-pairs}). -/
theorem snd_ne_zero_of_mem_hyperbolicPairSet {F : Type*} [CommRing F] [Nontrivial F] {n : ℕ}
    {p : (Fin n ⊕ Fin n → F) × (Fin n ⊕ Fin n → F)} (hp : p ∈ hyperbolicPairSet F n) :
    p.2 ≠ 0 := fun h0 ↦ by
  have h1 : stdSymplecticForm p.1 p.2 = 1 := hp
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

/-- Any hyperbolic pair `(e, f)` over a commutative ring is linearly independent
(\label{def:hl-hyperbolic-pairs}). -/
theorem linearIndependent_of_mem_hyperbolicPairSet {F : Type*} [CommRing F] {n : ℕ}
    {p : (Fin n ⊕ Fin n → F) × (Fin n ⊕ Fin n → F)} (hp : p ∈ hyperbolicPairSet F n) :
    LinearIndependent F ![p.1, p.2] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  rw [Fin.sum_univ_two] at hc
  have hp1 : stdSymplecticForm p.1 p.2 = 1 := hp
  fin_cases i
  · have hpair := congrArg (fun v ↦ stdSymplecticForm v p.2) hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, stdSymplecticForm_self,
      mul_zero, add_zero, map_zero, LinearMap.zero_apply, hp1, mul_one] at hpair
    exact hpair
  · have hpair := congrArg (fun v ↦ stdSymplecticForm p.1 v) hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
      smul_eq_mul, stdSymplecticForm_self, mul_zero, zero_add, map_zero, hp1, mul_one] at hpair
    exact hpair

/-- The standard hyperbolic pair $(e_0, f_0)$ in dimension $2(m + 1)$
(\label{def:hl-hyperbolic-pairs}). -/
def stdHyperbolicPair (F : Type*) [CommRing F] (m : ℕ) :
    hyperbolicPairSet F (m + 1) :=
  ⟨(Pi.single (.inl 0) 1, Pi.single (.inr 0) 1), by
    rw [mem_hyperbolicPairSet_iff]
    exact stdSymplecticForm_single_inl_inr 0 0⟩

@[scoped simp]
theorem stdHyperbolicPair_fst {F : Type*} [CommRing F] {m : ℕ} :
    (stdHyperbolicPair F m).1.1 = Pi.single (.inl 0) 1 := rfl

@[scoped simp]
theorem stdHyperbolicPair_snd {F : Type*} [CommRing F] {m : ℕ} :
    (stdHyperbolicPair F m).1.2 = Pi.single (.inr 0) 1 := rfl

/-- Componentwise left action of `finiteSymplecticSubgroup F n` on `hyperbolicPairSet F n`
(\label{def:hl-hyperbolic-pairs}). -/
@[instance_reducible]
def instMulActionFiniteSymplecticSubgroupHyperbolicPairSet
    (F : Type*) [CommRing F] (n : ℕ) :
    MulAction (finiteSymplecticSubgroup F n) (hyperbolicPairSet F n) where
  smul g p := ⟨(g.1.1 *ᵥ p.1.1, g.1.1 *ᵥ p.1.2), by
    rw [mem_hyperbolicPairSet_iff, g.2 p.1.1 p.1.2]
    exact p.2⟩
  one_smul p := Subtype.ext (Prod.ext (Matrix.one_mulVec p.1.1) (Matrix.one_mulVec p.1.2))
  mul_smul g h p := Subtype.ext (Prod.ext
    (Matrix.mulVec_mulVec p.1.1 g.1.1 h.1.1).symm
    (Matrix.mulVec_mulVec p.1.2 g.1.1 h.1.1).symm)

attribute [local instance] instMulActionFiniteSymplecticSubgroupHyperbolicPairSet

@[scoped simp]
theorem smul_hyperbolicPairSet_fst {F : Type*} [CommRing F] {n : ℕ}
    (g : finiteSymplecticSubgroup F n) (p : hyperbolicPairSet F n) :
    (g • p).1.1 = g.1.1 *ᵥ p.1.1 := rfl

@[scoped simp]
theorem smul_hyperbolicPairSet_snd {F : Type*} [CommRing F] {n : ℕ}
    (g : finiteSymplecticSubgroup F n) (p : hyperbolicPairSet F n) :
    (g • p).1.2 = g.1.1 *ᵥ p.1.2 := rfl

/-- In dimension `0`, no hyperbolic pair exists over a nontrivial ring
(\label{prop:hl-hyperbolic-pair-count}). -/
theorem card_hyperbolicPairSet_zero (F : Type*) [CommRing F] [Nontrivial F] :
    Nat.card (hyperbolicPairSet F 0) = 0 := by
  have hempty : IsEmpty (hyperbolicPairSet F 0) := ⟨fun p ↦ by
    have hp : stdSymplecticForm p.1.1 p.1.2 = 1 := p.2
    rw [stdSymplecticForm_apply] at hp
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hp
    exact zero_ne_one hp⟩
  exact @Nat.card_of_isEmpty _ hempty

/-- Over any field, every nonzero vector `e` defines a surjective linear functional
`stdSymplecticForm e` (\label{prop:hl-hyperbolic-pair-count}). -/
theorem surjective_stdSymplecticForm_left {F : Type*} [Field F] {n : ℕ}
    {e : Fin n ⊕ Fin n → F} (he : e ≠ 0) :
    Function.Surjective (stdSymplecticForm e) := by
  have hex : ∃ v₀ : Fin n ⊕ Fin n → F, stdSymplecticForm e v₀ ≠ 0 := by
    by_contra hno
    exact he ((nondegenerate_stdSymplecticForm F n).1 e fun v ↦
      Classical.not_not.mp fun hv ↦ hno ⟨v, hv⟩)
  obtain ⟨v₀, hv₀⟩ := hex
  intro c
  refine ⟨(c * (stdSymplecticForm e v₀)⁻¹) • v₀, ?_⟩
  rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv₀, mul_one]

/-- Exact kernel cardinality $q^{2n - 1}$ of `stdSymplecticForm e` for `e ≠ 0` over a finite field
(\label{prop:hl-hyperbolic-pair-count}). -/
theorem card_ker_stdSymplecticForm_left {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hn : 1 ≤ n) {e : Fin n ⊕ Fin n → F} (he : e ≠ 0) :
    Nat.card (LinearMap.ker (stdSymplecticForm e)) = Fintype.card F ^ (2 * n - 1) := by
  obtain ⟨f₀, hf₀⟩ := surjective_stdSymplecticForm_left he 1
  let splitEquiv : LinearMap.ker (stdSymplecticForm e) × F ≃ (Fin n ⊕ Fin n → F) :=
    { toFun := fun p ↦ p.1.1 + p.2 • f₀
      invFun := fun v ↦
        (⟨v - stdSymplecticForm e v • f₀, by
          rw [LinearMap.mem_ker, map_sub, map_smul, hf₀, smul_eq_mul, mul_one, sub_self]⟩,
         stdSymplecticForm e v)
      left_inv := fun p ↦ by
        have hp0 : stdSymplecticForm e p.1.1 = 0 := p.1.2
        have heval : stdSymplecticForm e (p.1.1 + p.2 • f₀) = p.2 := by
          rw [map_add, hp0, zero_add, map_smul, hf₀, smul_eq_mul, mul_one]
        exact Prod.ext (Subtype.ext (by
          change p.1.1 + p.2 • f₀ - stdSymplecticForm e (p.1.1 + p.2 • f₀) • f₀ = p.1.1
          rw [heval, add_sub_cancel_right])) heval
      right_inv := fun v ↦ sub_add_cancel v (stdSymplecticForm e v • f₀) }
  have hmul : Nat.card (LinearMap.ker (stdSymplecticForm e)) * Fintype.card F =
      Fintype.card F ^ (2 * n) := by
    calc
      Nat.card (LinearMap.ker (stdSymplecticForm e)) * Fintype.card F
        = Nat.card (LinearMap.ker (stdSymplecticForm e)) * Nat.card F :=
            congrArg _ (Nat.card_eq_fintype_card (α := F)).symm
      _ = Nat.card (LinearMap.ker (stdSymplecticForm e) × F) := (Nat.card_prod _ _).symm
      _ = Nat.card (Fin n ⊕ Fin n → F) := Nat.card_congr splitEquiv
      _ = Fintype.card (Fin n ⊕ Fin n → F) := Nat.card_eq_fintype_card
      _ = Fintype.card F ^ (2 * n) := by
            rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Nat.two_mul]
  have hpow : Fintype.card F ^ (2 * n) = Fintype.card F ^ (2 * n - 1) * Fintype.card F := by
    rw [← pow_succ]
    exact congrArg _ (by omega)
  rw [hpow] at hmul
  exact Nat.mul_right_cancel Fintype.card_pos hmul

/-- Each fiber $\{f : \omega_n(e, f) = 1\}$ over `e ≠ 0` has exact cardinality $q^{2n - 1}$
(\label{prop:hl-hyperbolic-pair-count}). -/
theorem card_hyperbolicFiber {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hn : 1 ≤ n) {e : Fin n ⊕ Fin n → F} (he : e ≠ 0) :
    Nat.card {f : Fin n ⊕ Fin n → F // stdSymplecticForm e f = 1} =
      Fintype.card F ^ (2 * n - 1) := by
  obtain ⟨f₀, hf₀⟩ := surjective_stdSymplecticForm_left he 1
  let fiberEquiv : LinearMap.ker (stdSymplecticForm e) ≃
      {f : Fin n ⊕ Fin n → F // stdSymplecticForm e f = 1} :=
    { toFun := fun w ↦ ⟨f₀ + w.1, by
        have hw : stdSymplecticForm e w.1 = 0 := w.2
        rw [map_add, hf₀, hw, add_zero]⟩
      invFun := fun f ↦ ⟨f.1 - f₀, by rw [LinearMap.mem_ker, map_sub, f.2, hf₀, sub_self]⟩
      left_inv := fun w ↦ Subtype.ext (add_sub_cancel_left f₀ w.1)
      right_inv := fun f ↦ Subtype.ext (add_sub_cancel f₀ f.1) }
  rw [← Nat.card_congr fiberEquiv]
  exact card_ker_stdSymplecticForm_left hn he

/-- Exact cardinality $q^{2n - 1}(q^{2n} - 1)$ of `hyperbolicPairSet F n` for `1 ≤ n` over any
finite field (\label{prop:hl-hyperbolic-pair-count}). -/
theorem card_hyperbolicPairSet (F : Type*) [Field F] [Fintype F] {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (hyperbolicPairSet F n) =
      Fintype.card F ^ (2 * n - 1) * (Fintype.card F ^ (2 * n) - 1) := by
  let sigmaEquiv : hyperbolicPairSet F n ≃
      Σ e : {v : Fin n ⊕ Fin n → F // v ≠ 0},
        {f : Fin n ⊕ Fin n → F // stdSymplecticForm e.1 f = 1} :=
    { toFun := fun p ↦ ⟨⟨p.1.1, fst_ne_zero_of_mem_hyperbolicPairSet p.2⟩, ⟨p.1.2, p.2⟩⟩
      invFun := fun s ↦ ⟨(s.1.1, s.2.1), s.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  have hcard_vec : Fintype.card (Fin n ⊕ Fin n → F) = Fintype.card F ^ (2 * n) := by
    rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Nat.two_mul]
  have hfin_nz : Fintype {v : Fin n ⊕ Fin n → F // v ≠ 0} := Fintype.ofFinite _
  have hcard_ne_zero :
      Fintype.card {v : Fin n ⊕ Fin n → F // v ≠ 0} = Fintype.card F ^ (2 * n) - 1 := by
    let optEquiv : Option {v : Fin n ⊕ Fin n → F // v ≠ 0} ≃ (Fin n ⊕ Fin n → F) :=
      { toFun := fun o ↦ Option.casesOn o 0 Subtype.val
        invFun := fun v ↦
          let _ := Classical.propDecidable (v = 0)
          if hv : v = 0 then none else some ⟨v, hv⟩
        left_inv := fun o ↦ Option.casesOn o (by simp) fun v ↦ by simp [v.2]
        right_inv := fun v ↦ by
          by_cases hv : v = 0
          · subst hv
            simp
          · simp [hv] }
    have hopt : Fintype.card {v : Fin n ⊕ Fin n → F // v ≠ 0} + 1 = Fintype.card F ^ (2 * n) := by
      rw [← Fintype.card_option, Fintype.card_congr optEquiv, hcard_vec]
    omega
  rw [Nat.card_congr sigmaEquiv]
  have hfin_fib : ∀ e : {v : Fin n ⊕ Fin n → F // v ≠ 0},
      Fintype {f : Fin n ⊕ Fin n → F // stdSymplecticForm e.1 f = 1} := fun _ ↦ Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hconst : ∀ e : {v : Fin n ⊕ Fin n → F // v ≠ 0},
      Fintype.card {f : Fin n ⊕ Fin n → F // stdSymplecticForm e.1 f = 1} =
        Fintype.card F ^ (2 * n - 1) := fun e ↦ by
    rw [← Nat.card_eq_fintype_card]
    exact card_hyperbolicFiber hn e.2
  simp only [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [hcard_ne_zero, mul_comm]

/-! ### 4. Hyperbolic orthogonal decomposition and Darboux basis theorem -/

private lemma isAlt_skew {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    {B : LinearMap.BilinForm F V} (hAlt : B.IsAlt) (x y : V) :
    B x y = -B y x :=
  (hAlt.neg_eq y x).symm

/-- Orthogonal direct sum of two bilinear forms on `M₁ × M₂` (\label{thm:hl-darboux-basis}). -/
def orthSumBilin {F M₁ M₂ : Type*} [CommRing F] [AddCommGroup M₁] [Module F M₁]
    [AddCommGroup M₂] [Module F M₂]
    (B₁ : LinearMap.BilinForm F M₁) (B₂ : LinearMap.BilinForm F M₂) :
    LinearMap.BilinForm F (M₁ × M₂) :=
  B₁.comp (LinearMap.fst F M₁ M₂) (LinearMap.fst F M₁ M₂) +
    B₂.comp (LinearMap.snd F M₁ M₂) (LinearMap.snd F M₁ M₂)

@[scoped simp]
theorem orthSumBilin_apply {F M₁ M₂ : Type*} [CommRing F] [AddCommGroup M₁] [Module F M₁]
    [AddCommGroup M₂] [Module F M₂]
    (B₁ : LinearMap.BilinForm F M₁) (B₂ : LinearMap.BilinForm F M₂) (x y : M₁ × M₂) :
    orthSumBilin B₁ B₂ x y = B₁ x.1 y.1 + B₂ x.2 y.2 :=
  rfl

/-- Product of two bilinear isometry equivalences (\label{thm:hl-darboux-basis}). -/
def orthSumIsometryCongr {F M₁ M₂ N₁ N₂ : Type*} [CommRing F]
    [AddCommGroup M₁] [Module F M₁] [AddCommGroup M₂] [Module F M₂]
    [AddCommGroup N₁] [Module F N₁] [AddCommGroup N₂] [Module F N₂]
    {B₁ : LinearMap.BilinForm F M₁} {B₂ : LinearMap.BilinForm F M₂}
    {C₁ : LinearMap.BilinForm F N₁} {C₂ : LinearMap.BilinForm F N₂}
    (e₁ : B₁.IsometryEquiv C₁) (e₂ : B₂.IsometryEquiv C₂) :
    (orthSumBilin B₁ B₂).IsometryEquiv (orthSumBilin C₁ C₂) :=
  { e₁.toLinearEquiv.prodCongr e₂.toLinearEquiv with
    map_app' := fun x y ↦ by
      change C₁ (e₁ x.1) (e₁ y.1) + C₂ (e₂ x.2) (e₂ y.2) = B₁ x.1 y.1 + B₂ x.2 y.2
      rw [e₁.map_app y.1 x.1, e₂.map_app y.2 x.2] }

@[scoped simp]
theorem orthSumIsometryCongr_apply {F M₁ M₂ N₁ N₂ : Type*} [CommRing F]
    [AddCommGroup M₁] [Module F M₁] [AddCommGroup M₂] [Module F M₂]
    [AddCommGroup N₁] [Module F N₁] [AddCommGroup N₂] [Module F N₂]
    {B₁ : LinearMap.BilinForm F M₁} {B₂ : LinearMap.BilinForm F M₂}
    {C₁ : LinearMap.BilinForm F N₁} {C₂ : LinearMap.BilinForm F N₂}
    (e₁ : B₁.IsometryEquiv C₁) (e₂ : B₂.IsometryEquiv C₂) (x : M₁ × M₂) :
    orthSumIsometryCongr e₁ e₂ x = (e₁ x.1, e₂ x.2) := rfl

/-- Projection onto the orthogonal complement of a hyperbolic pair `(e, f)` satisfying `B e f = 1`
(\label{thm:hl-darboux-basis}). -/
def hyperbolicOrthogonalProj {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    (B : LinearMap.BilinForm F V) (e f v : V) : V :=
  v - (B v f • e - B v e • f)

/-- `hyperbolicOrthogonalProj B e f v` lies in `(span {e, f})⊥` (\label{thm:hl-darboux-basis}). -/
theorem mem_orthogonal_span_hyperbolic {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    {B : LinearMap.BilinForm F V} {e f : V} (hAlt : B.IsAlt) (hef : B e f = 1) (v : V) :
    hyperbolicOrthogonalProj B e f v ∈ B.orthogonal (Submodule.span F ({e, f} : Set V)) := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro n hn
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hn
  have hfe : B f e = -1 := by rw [isAlt_skew hAlt f e, hef]
  have hew : B e (hyperbolicOrthogonalProj B e f v) = 0 := by
    rw [hyperbolicOrthogonalProj, map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      hAlt.self_eq_zero e, hef, isAlt_skew hAlt v e]
    ring
  have hfw : B f (hyperbolicOrthogonalProj B e f v) = 0 := by
    rw [hyperbolicOrthogonalProj, map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      hAlt.self_eq_zero f, hfe, isAlt_skew hAlt v f]
    ring
  rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hew, hfw, mul_zero, mul_zero, add_zero]

/-- Canonical decomposition `v = (B v f • e - B v e • f) + w` with `w ∈ (span {e, f})⊥`
(\label{thm:hl-darboux-basis}). -/
theorem eq_hyperbolic_add_orthogonal {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    (B : LinearMap.BilinForm F V) (e f v : V) :
    v = (B v f • e - B v e • f) + hyperbolicOrthogonalProj B e f v := by
  rw [hyperbolicOrthogonalProj]
  abel

/-- Uniqueness of the hyperbolic orthogonal decomposition (\label{thm:hl-darboux-basis}). -/
theorem unique_hyperbolic_add_orthogonal {F V : Type*} [CommRing F]
    [AddCommGroup V] [Module F V] {B : LinearMap.BilinForm F V} {e f v w : V} {a b : F}
    (hAlt : B.IsAlt) (hef : B e f = 1)
    (hw : w ∈ B.orthogonal (Submodule.span F ({e, f} : Set V)))
    (hv : v = (a • e + b • f) + w) :
    a = B v f ∧ b = -B v e ∧ w = hyperbolicOrthogonalProj B e f v := by
  have hwe : B w e = 0 := by
    rw [isAlt_skew hAlt w e, hw e (Submodule.subset_span (by simp)), neg_zero]
  have hwf : B w f = 0 := by
    rw [isAlt_skew hAlt w f, hw f (Submodule.subset_span (by simp)), neg_zero]
  have hfe : B f e = -1 := by rw [isAlt_skew hAlt f e, hef]
  have ha : a = B v f := by
    symm
    rw [hv, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      hef, hAlt.self_eq_zero f, hwf]
    ring
  have hb : b = -B v e := by
    have hve : B v e = -b := by
      rw [hv, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, map_smul,
        LinearMap.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
        hAlt.self_eq_zero e, hfe, hwe]
      ring
    rw [hve, neg_neg]
  refine ⟨ha, hb, ?_⟩
  have hw_eq : w = v - (a • e + b • f) := eq_sub_of_add_eq' hv.symm
  rw [hw_eq, ha, hb, neg_smul, ← sub_eq_add_neg]
  rfl

/-- Complementary decomposition $V = \mathrm{span}\{e, f\} \oplus \mathrm{span}\{e, f\}^\perp$
over any commutative ring (\label{thm:hl-darboux-basis}). -/
theorem isCompl_span_hyperbolic_orthogonal {F V : Type*} [CommRing F]
    [AddCommGroup V] [Module F V] {B : LinearMap.BilinForm F V} {e f : V}
    (hAlt : B.IsAlt) (hef : B e f = 1) :
    IsCompl (Submodule.span F ({e, f} : Set V))
      (B.orthogonal (Submodule.span F ({e, f} : Set V))) := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hx_span hx_orth
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hx_span
    have h1 := unique_hyperbolic_add_orthogonal hAlt hef (B.orthogonal _).zero_mem
      (show x = (a • e + b • f) + 0 by rw [hab, add_zero])
    have h2 := unique_hyperbolic_add_orthogonal hAlt hef hx_orth
      (show x = ((0 : F) • e + (0 : F) • f) + x by simp)
    rw [← hab, h1.1.trans h2.1.symm, h1.2.1.trans h2.2.1.symm, zero_smul, zero_smul, add_zero]
  · rw [codisjoint_iff_le_sup]
    intro v _
    rw [eq_hyperbolic_add_orthogonal B e f v]
    refine Submodule.add_mem_sup ?_ (mem_orthogonal_span_hyperbolic hAlt hef v)
    exact Submodule.sub_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- The restriction of a nondegenerate alternating form to `(span {e, f})⊥` remains nondegenerate
(\label{thm:hl-darboux-basis}). -/
theorem nondegenerate_restrict_hyperbolic_orthogonal {F V : Type*} [CommRing F]
    [AddCommGroup V] [Module F V] {B : LinearMap.BilinForm F V} {e f : V}
    (hAlt : B.IsAlt) (hef : B e f = 1) (hNondegen : B.Nondegenerate) :
    (B.restrict (B.orthogonal (Submodule.span F ({e, f} : Set V)))).Nondegenerate := by
  let W := B.orthogonal (Submodule.span F ({e, f} : Set V))
  have hall : ∀ w : W, (∀ w' : W, B w.1 w'.1 = 0) → w = 0 := fun w hw ↦ by
    ext
    refine hNondegen.1 w.1 fun v ↦ ?_
    have hew : B w.1 e = 0 := by
      rw [isAlt_skew hAlt w.1 e, w.2 e (Submodule.subset_span (by simp)), neg_zero]
    have hfw : B w.1 f = 0 := by
      rw [isAlt_skew hAlt w.1 f, w.2 f (Submodule.subset_span (by simp)), neg_zero]
    rw [eq_hyperbolic_add_orthogonal B e f v, map_add, map_sub, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, hew, hfw, mul_zero, mul_zero, sub_zero, zero_add]
    exact hw ⟨hyperbolicOrthogonalProj B e f v, mem_orthogonal_span_hyperbolic hAlt hef v⟩
  refine ⟨hall, fun w hw ↦ hall w fun w' ↦ ?_⟩
  rw [isAlt_skew hAlt w.1 w'.1, show B w'.1 w.1 = 0 from hw w', neg_zero]

/-- Symplectic isometry decomposing `(V, B)` along a hyperbolic pair `(e, f)` into the standard
hyperbolic plane and `(span {e, f})⊥` (\label{thm:hl-darboux-basis}). -/
def hyperbolicPlaneIsometryEquiv {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    {B : LinearMap.BilinForm F V} {e f : V} (hAlt : B.IsAlt) (hef : B e f = 1) :
    B.IsometryEquiv
      (orthSumBilin (stdSymplecticForm (F := F) (n := 1))
        (B.restrict (B.orthogonal (Submodule.span F ({e, f} : Set V))))) where
  toFun v :=
    (fun x ↦ Sum.casesOn x (fun _ ↦ B v f) (fun _ ↦ -B v e),
     ⟨hyperbolicOrthogonalProj B e f v, mem_orthogonal_span_hyperbolic hAlt hef v⟩)
  map_add' u v := Prod.ext
    (funext fun x ↦ Sum.casesOn x (fun _ ↦ by simp [map_add]) (fun _ ↦ by
      change -B (u + v) e = -B u e + -B v e
      rw [map_add, LinearMap.add_apply, neg_add]))
    (Subtype.ext (by
      change hyperbolicOrthogonalProj B e f (u + v) =
        hyperbolicOrthogonalProj B e f u + hyperbolicOrthogonalProj B e f v
      simp only [hyperbolicOrthogonalProj, map_add, LinearMap.add_apply, add_smul]
      abel))
  map_smul' c v := Prod.ext
    (funext fun x ↦ Sum.casesOn x (fun _ ↦ by simp [map_smul, smul_eq_mul])
      (fun _ ↦ by simp [map_smul, smul_eq_mul]))
    (Subtype.ext (by
      change hyperbolicOrthogonalProj B e f (c • v) = c • hyperbolicOrthogonalProj B e f v
      simp only [hyperbolicOrthogonalProj, map_smul, LinearMap.smul_apply, smul_eq_mul,
        smul_sub, mul_smul]))
  invFun p := (p.1 (.inl 0) • e + p.1 (.inr 0) • f) + p.2.1
  left_inv v := by
    dsimp only []
    rw [neg_smul, ← sub_eq_add_neg, ← eq_hyperbolic_add_orthogonal B e f v]
  right_inv p := by
    dsimp only []
    set x := (p.1 (.inl 0) • e + p.1 (.inr 0) • f) + p.2.1
    have huniq := unique_hyperbolic_add_orthogonal hAlt hef p.2.2 (rfl : x = _)
    refine Prod.ext (funext fun k ↦ ?_) (Subtype.ext huniq.2.2.symm)
    rcases k with i | i
    · rw [Fin.eq_zero i]
      exact huniq.1.symm
    · rw [Fin.eq_zero i]
      exact huniq.2.1.symm
  map_app' u v := by
    dsimp only [orthSumBilin_apply]
    rw [stdSymplecticForm_apply, Fin.sum_univ_one]
    change B u f * -B v e - -B u e * B v f +
      B (hyperbolicOrthogonalProj B e f u) (hyperbolicOrthogonalProj B e f v) = B u v
    set wu := hyperbolicOrthogonalProj B e f u
    set wv := hyperbolicOrthogonalProj B e f v
    have hwu := mem_orthogonal_span_hyperbolic hAlt hef u
    have hwv := mem_orthogonal_span_hyperbolic hAlt hef v
    have he_wv : B e wv = 0 := hwv e (Submodule.subset_span (by simp))
    have hf_wv : B f wv = 0 := hwv f (Submodule.subset_span (by simp))
    have hwu_e : B wu e = 0 := by
      rw [isAlt_skew hAlt wu e, hwu e (Submodule.subset_span (by simp)), neg_zero]
    have hwu_f : B wu f = 0 := by
      rw [isAlt_skew hAlt wu f, hwu f (Submodule.subset_span (by simp)), neg_zero]
    have hfe : B f e = -1 := by rw [isAlt_skew hAlt f e, hef]
    conv_rhs => rw [eq_hyperbolic_add_orthogonal B e f u, eq_hyperbolic_add_orthogonal B e f v]
    simp only [wu, wv, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, hAlt.self_eq_zero e, hAlt.self_eq_zero f,
      hef, hfe, he_wv, hf_wv, hwu_e, hwu_f]
    ring

@[scoped simp]
theorem hyperbolicPlaneIsometryEquiv_symm_apply {F V : Type*} [CommRing F]
    [AddCommGroup V] [Module F V] {B : LinearMap.BilinForm F V} {e f : V}
    (hAlt : B.IsAlt) (hef : B e f = 1)
    (p : (Fin 1 ⊕ Fin 1 → F) × ↥(B.orthogonal (Submodule.span F ({e, f} : Set V)))) :
    (hyperbolicPlaneIsometryEquiv hAlt hef).symm p =
      (p.1 (.inl 0) • e + p.1 (.inr 0) • f) + p.2.1 := rfl

/-- Recursive splitting isometry
`(F^1 ⊕ F^1, ω_1) ⊕ (F^m ⊕ F^m, ω_m) ≃ (F^{m+1} ⊕ F^{m+1}, ω_{m+1})`
(\label{thm:hl-darboux-basis}). -/
def stdSymplecticSuccIsometryEquiv (F : Type*) [CommRing F] (m : ℕ) :
    (orthSumBilin (stdSymplecticForm (F := F) (n := 1))
      (stdSymplecticForm (F := F) (n := m))).IsometryEquiv
      (stdSymplecticForm (F := F) (n := m + 1)) where
  toFun p x :=
    match x with
    | .inl j => Fin.cases (p.1 (.inl 0)) (fun i ↦ p.2 (.inl i)) j
    | .inr j => Fin.cases (p.1 (.inr 0)) (fun i ↦ p.2 (.inr i)) j
  map_add' _ _ := funext fun x ↦ Sum.casesOn x
    (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j)
  map_smul' _ _ := funext fun x ↦ Sum.casesOn x
    (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j)
  invFun u :=
    (fun x ↦ Sum.casesOn x (fun _ ↦ u (.inl 0)) (fun _ ↦ u (.inr 0)),
     fun y ↦ Sum.casesOn y (fun i ↦ u (.inl i.succ)) (fun i ↦ u (.inr i.succ)))
  left_inv p := Prod.ext
    (funext fun x ↦ Sum.casesOn x (fun i ↦ Fin.eq_zero i ▸ rfl) (fun i ↦ Fin.eq_zero i ▸ rfl))
    (funext fun y ↦ Sum.casesOn y (fun _ ↦ rfl) (fun _ ↦ rfl))
  right_inv _ := funext fun x ↦ Sum.casesOn x
    (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j)
  map_app' _ _ := by
    rw [stdSymplecticForm_apply, Fin.sum_univ_succ, orthSumBilin_apply,
      stdSymplecticForm_apply, Fin.sum_univ_one, stdSymplecticForm_apply]
    rfl

@[scoped simp]
theorem stdSymplecticSuccIsometryEquiv_inl_zero {F : Type*} [CommRing F] {m : ℕ}
    (p : (Fin 1 ⊕ Fin 1 → F) × (Fin m ⊕ Fin m → F)) :
    stdSymplecticSuccIsometryEquiv F m p (.inl 0) = p.1 (.inl 0) := rfl

@[scoped simp]
theorem stdSymplecticSuccIsometryEquiv_inl_succ {F : Type*} [CommRing F] {m : ℕ}
    (p : (Fin 1 ⊕ Fin 1 → F) × (Fin m ⊕ Fin m → F)) (i : Fin m) :
    stdSymplecticSuccIsometryEquiv F m p (.inl i.succ) = p.2 (.inl i) := rfl

@[scoped simp]
theorem stdSymplecticSuccIsometryEquiv_inr_zero {F : Type*} [CommRing F] {m : ℕ}
    (p : (Fin 1 ⊕ Fin 1 → F) × (Fin m ⊕ Fin m → F)) :
    stdSymplecticSuccIsometryEquiv F m p (.inr 0) = p.1 (.inr 0) := rfl

@[scoped simp]
theorem stdSymplecticSuccIsometryEquiv_inr_succ {F : Type*} [CommRing F] {m : ℕ}
    (p : (Fin 1 ⊕ Fin 1 → F) × (Fin m ⊕ Fin m → F)) (i : Fin m) :
    stdSymplecticSuccIsometryEquiv F m p (.inr i.succ) = p.2 (.inr i) := rfl

@[scoped simp]
theorem stdSymplecticSuccIsometryEquiv_symm_fst_inl {F : Type*} [CommRing F] {m : ℕ}
    (u : Fin (m + 1) ⊕ Fin (m + 1) → F) (i : Fin 1) :
    ((stdSymplecticSuccIsometryEquiv F m).symm u).1 (.inl i) = u (.inl 0) := rfl

@[scoped simp]
theorem stdSymplecticSuccIsometryEquiv_symm_fst_inr {F : Type*} [CommRing F] {m : ℕ}
    (u : Fin (m + 1) ⊕ Fin (m + 1) → F) (i : Fin 1) :
    ((stdSymplecticSuccIsometryEquiv F m).symm u).1 (.inr i) = u (.inr 0) := rfl

@[scoped simp]
theorem stdSymplecticSuccIsometryEquiv_symm_snd_inl {F : Type*} [CommRing F] {m : ℕ}
    (u : Fin (m + 1) ⊕ Fin (m + 1) → F) (i : Fin m) :
    ((stdSymplecticSuccIsometryEquiv F m).symm u).2 (.inl i) = u (.inl i.succ) := rfl

@[scoped simp]
theorem stdSymplecticSuccIsometryEquiv_symm_snd_inr {F : Type*} [CommRing F] {m : ℕ}
    (u : Fin (m + 1) ⊕ Fin (m + 1) → F) (i : Fin m) :
    ((stdSymplecticSuccIsometryEquiv F m).symm u).2 (.inr i) = u (.inr i.succ) := rfl

/-- Symplectic Darboux basis theorem: every nondegenerate alternating bilinear space `(V, B)` of
dimension `2 * n` over any field `F` is symplectically isometric to `(Fin n ⊕ Fin n → F, ω_n)`
(\label{thm:hl-darboux-basis}). -/
theorem darboux_isometryEquiv_of_basis {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} (b : Module.Basis (Fin (2 * n)) F V) (B : LinearMap.BilinForm F V)
    (hAlt : B.IsAlt) (hNondegen : B.Nondegenerate) :
    Nonempty (B.IsometryEquiv (stdSymplecticForm (F := F) (n := n))) := by
  induction n generalizing V with
  | zero =>
    have hzero : ∀ v : V, v = 0 := fun v ↦ by
      rw [← b.sum_repr v]
      simp
    refine ⟨{
      toFun := fun _ ↦ 0
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp
      invFun := fun _ ↦ 0
      left_inv := fun v ↦ (hzero v).symm
      right_inv := fun _ ↦ funext fun x ↦ Fin.elim0 (Sum.casesOn x id id)
      map_app' := fun u v ↦ by
        rw [stdSymplecticForm_self, hzero u, LinearMap.BilinForm.zero_left] }⟩
  | succ m ih =>
    let i0 : Fin (2 * (m + 1)) := ⟨0, by omega⟩
    have hex : ∃ v₀ : V, B (b i0) v₀ ≠ 0 := by
      by_contra hno
      exact b.ne_zero i0 (hNondegen.1 (b i0) fun v ↦ Classical.not_not.mp fun hv ↦ hno ⟨v, hv⟩)
    obtain ⟨v₀, hv₀⟩ := hex
    let f : V := (B (b i0) v₀)⁻¹ • v₀
    have hef : B (b i0) f = 1 := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv₀]
    set W := B.orthogonal (Submodule.span F ({b i0, f} : Set V))
    let φ₁ := hyperbolicPlaneIsometryEquiv hAlt hef
    have : Module.Finite F V := Module.Finite.of_basis b
    have : Module.Finite F ((Fin 1 ⊕ Fin 1 → F) × W) := Module.Finite.equiv φ₁.toLinearEquiv
    have : Module.Finite F W :=
      Module.Finite.of_surjective (LinearMap.snd F (Fin 1 ⊕ Fin 1 → F) W) Prod.snd_surjective
    have hrankEq : Module.finrank F V =
        Module.finrank F (Fin 1 ⊕ Fin 1 → F) + Module.finrank F W :=
      (LinearEquiv.finrank_eq φ₁.toLinearEquiv).trans (Module.finrank_prod (M := _) (M' := W))
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin,
      Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at hrankEq
    let bW : Module.Basis (Fin (2 * m)) F W := Module.finBasisOfFinrankEq F W (by omega)
    obtain ⟨φ₂⟩ := ih bW (B.restrict W) (fun w ↦ hAlt w.1)
      (nondegenerate_restrict_hyperbolic_orthogonal hAlt hef hNondegen)
    exact ⟨φ₁.trans ((orthSumIsometryCongr
      (LinearMap.BilinForm.IsometryEquiv.refl (stdSymplecticForm (F := F) (n := 1))) φ₂).trans
      (stdSymplecticSuccIsometryEquiv F m))⟩

/-- For any hyperbolic pair `p ∈ hyperbolicPairSet F n` (`1 ≤ n`) over a field, `(span {e, f})⊥`
is symplectically isometric to `(Fin (n - 1) ⊕ Fin (n - 1) → F, stdSymplecticForm)`
(\label{thm:hl-darboux-basis}). -/
theorem orthogonal_hyperbolicPair_isometryEquiv {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n)
    {p : (Fin n ⊕ Fin n → F) × (Fin n ⊕ Fin n → F)} (hp : p ∈ hyperbolicPairSet F n) :
    Nonempty
      ((stdSymplecticForm.restrict
          (stdSymplecticForm.orthogonal (Submodule.span F ({p.1, p.2} : Set _)))).IsometryEquiv
        (stdSymplecticForm (F := F) (n := n - 1))) := by
  set W := stdSymplecticForm.orthogonal (Submodule.span F ({p.1, p.2} : Set _))
  let φ₁ := hyperbolicPlaneIsometryEquiv (B := stdSymplecticForm (F := F) (n := n))
    isAlt_stdSymplecticForm hp
  have : Module.Finite F ((Fin 1 ⊕ Fin 1 → F) × W) := Module.Finite.equiv φ₁.toLinearEquiv
  have : Module.Finite F W :=
    Module.Finite.of_surjective (LinearMap.snd F (Fin 1 ⊕ Fin 1 → F) W) Prod.snd_surjective
  have hrankEq : Module.finrank F (Fin n ⊕ Fin n → F) =
      Module.finrank F (Fin 1 ⊕ Fin 1 → F) + Module.finrank F W :=
    (LinearEquiv.finrank_eq φ₁.toLinearEquiv).trans (Module.finrank_prod (M := _) (M' := W))
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at hrankEq
  let bW : Module.Basis (Fin (2 * (n - 1))) F W := Module.finBasisOfFinrankEq F W (by omega)
  exact darboux_isometryEquiv_of_basis bW (stdSymplecticForm.restrict W)
    (fun w ↦ isAlt_stdSymplecticForm w.1)
    (nondegenerate_restrict_hyperbolic_orthogonal isAlt_stdSymplecticForm hp
      (nondegenerate_stdSymplecticForm F n))

end NumberTheory.HermitianLattices
