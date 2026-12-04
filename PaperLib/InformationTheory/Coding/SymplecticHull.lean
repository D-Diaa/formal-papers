module

public import PaperLib.InformationTheory.Coding.Hull
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.InformationTheory.Coding.Equivalence
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Algebra.CharP.Two

/-!
# Symplectic Hulls, Gram-Matrix Rank Formulas, and Symplectic Permutation Invariance

This module develops the symplectic dual and symplectic hull theory for linear subspaces
`S ≤ (ι → F) × (ι → F)` of the `2 |ι|`-dimensional symplectic phase space, extending the
phase-space primitives (`TauCeti.symplecticForm`, `TauCeti.symplecticWeight`,
`TauCeti.symplecticDual`, and `TauCeti.symplecticHull`) from
`PaperLib.InformationTheory.Coding.Hull`.

1. **Phase-space block equivalence and canonical symplectic matrix** (`CodingTheory.sumProdEquiv`):
   identifies `(ι → R) × (ι → R)` with `ι ⊕ ι → R`, expresses `TauCeti.symplecticForm u v` as
   `sumProdEquiv F ι u ⬝ᵥ ((Matrix.J ι F)ᵀ *ᵥ sumProdEquiv F ι v)`, and records the
   characteristic-`2` block identity `(Matrix.J ι R)ᵀ = Matrix.fromBlocks 0 1 1 0`.
2. **Symplectic dual, symplectic hull, and LCD / self-orthogonal / self-dual predicates**:
   order-theoretic, lattice, dimension, and cardinality laws for `TauCeti.symplecticDual` and
   `TauCeti.symplecticHull`, together with `CodingTheory.IsSymplecticLCD`,
   `CodingTheory.IsSymplecticSelfOrthogonal`, and `CodingTheory.IsSymplecticSelfDual`.
3. **Symplectic Gram-matrix rank formula** (Li and Zhu 2024): relates the rank of the symplectic
   Gram matrix `G * (Matrix.J ι F)ᵀ * Gᵀ` of any generator matrix `G : Matrix κ (ι ⊕ ι) F` to
   the hull dimension `Module.finrank F (TauCeti.symplecticHull S)`, including characteristic-`2`
   and full-row-rank specializations as well as Gram characterizations of symplectic
   self-orthogonality and the symplectic LCD property.
4. **Symplectic minimum distance** (`CodingTheory.symplecticMinDist`): minimum nonzero
   `TauCeti.symplecticWeight` in a phase-space submodule, identified with the Hamming minimum
   distance of the bundled word image in `ι → F × F`.
5. **Symplectic permutation invariance** (`CodingTheory.sympPermEquiv`): characterizes
   coordinate permutations of `ι ⊕ ι` preserving `TauCeti.symplecticForm` via the matrix
   equation `P * (Matrix.J ι F)ᵀ * Pᵀ = (Matrix.J ι F)ᵀ` (equivalently
   `P ∈ Matrix.symplecticGroup ι F`), and proves invariance of `TauCeti.symplecticDual`,
   `TauCeti.symplecticHull`, and symplectic hull dimension.

## Main declarations

* `CodingTheory.sumProdEquiv`, `CodingTheory.sumProdEquiv_def`, `CodingTheory.sumProdEquiv_apply`,
  `CodingTheory.sumProdEquiv_symm_apply`, `CodingTheory.sumProdEquiv_dotProduct`,
  `CodingTheory.symplecticForm_eq_dotProduct_mulVec`,
  `CodingTheory.J_transpose_eq_fromBlocks_of_charTwo`, `CodingTheory.J_eq_J_transpose_of_charTwo`.
* `CodingTheory.symplecticDual_antitone`, `CodingTheory.le_symplecticDual_comm`,
  `CodingTheory.symplecticDual_le_symplecticDual_iff`, `CodingTheory.symplecticDual_injective`,
  `CodingTheory.symplecticDual_bot`, `CodingTheory.symplecticDual_top`,
  `CodingTheory.symplecticDual_sup`, `CodingTheory.symplecticDual_inf`,
  `CodingTheory.finrank_add_finrank_symplecticDual`,
  `CodingTheory.natCard_mul_natCard_symplecticDual`, `CodingTheory.symplecticHull_symplecticDual`,
  `CodingTheory.finrank_symplecticHull_symplecticDual`.
* `CodingTheory.IsSymplecticLCD`, `CodingTheory.IsSymplecticSelfOrthogonal`,
  `CodingTheory.IsSymplecticSelfDual` and their API lemmas.
* `CodingTheory.symplecticGramRank_add_finrank_symplecticHull`,
  `CodingTheory.finrank_symplecticHull_eq_finrank_sub_rank`,
  `CodingTheory.finrank_symplecticHull_eq_card_sub_rank` and their characteristic-`2` forms.
* `CodingTheory.symplecticMinDist`, `CodingTheory.symplecticMinDist_eq_hammingMinDist` and API.
* `CodingTheory.sympPermEquiv`, `CodingTheory.symplecticForm_sympPermEquiv_iff_permMatrix`,
  `CodingTheory.permMatrix_mem_symplecticGroup_iff`,
  `CodingTheory.symplecticDual_map_sympPermEquiv`,
  `CodingTheory.symplecticHull_map_sympPermEquiv`,
  `CodingTheory.finrank_symplecticHull_map_sympPermEquiv`.

## References

* Y. Li and S. Zhu, *On symplectic hulls of linear codes and related applications*,
  J. Appl. Math. Comput. 70(3) (2024), 2603–2622.
-/

public section

noncomputable section

open scoped Matrix

namespace CodingTheory

open TauCeti

/-! ### 1. Phase-space block equivalence and canonical symplectic matrix -/

section SumProdEquiv

variable {R F ι : Type*}

/-- Canonical linear equivalence identifying pairs `(u₁, u₂) : (ι → R) × (ι → R)` with block
vectors `ι ⊕ ι → R`. -/
def sumProdEquiv (R ι : Type*) [Semiring R] : ((ι → R) × (ι → R)) ≃ₗ[R] (ι ⊕ ι → R) :=
  (LinearEquiv.sumArrowLequivProdArrow ι ι R R).symm

/-- Definitional characterization of `CodingTheory.sumProdEquiv`. -/
theorem sumProdEquiv_def (R ι : Type*) [Semiring R] :
    sumProdEquiv R ι = (LinearEquiv.sumArrowLequivProdArrow ι ι R R).symm := by
  rfl

/-- Evaluation of `CodingTheory.sumProdEquiv` as `Sum.elim`. -/
@[simp, grind =]
theorem sumProdEquiv_apply [Semiring R] (u : (ι → R) × (ι → R)) :
    sumProdEquiv R ι u = Sum.elim u.1 u.2 := by
  ext (i | i) <;> rfl

/-- Evaluation of the inverse `(sumProdEquiv R ι).symm` by restriction to the two summands. -/
@[simp, grind =]
theorem sumProdEquiv_symm_apply [Semiring R] (w : ι ⊕ ι → R) :
    (sumProdEquiv R ι).symm w = (w ∘ Sum.inl, w ∘ Sum.inr) := by
  ext i <;> rfl

/-- Dot product of block vectors decomposes into the sum of the dot products of their halves. -/
theorem sumProdEquiv_dotProduct [Semiring R] [Fintype ι] (u v : (ι → R) × (ι → R)) :
    sumProdEquiv R ι u ⬝ᵥ sumProdEquiv R ι v = u.1 ⬝ᵥ v.1 + u.2 ⬝ᵥ v.2 := by
  rw [sumProdEquiv_apply, sumProdEquiv_apply, sumElim_dotProduct_sumElim]

/-- Matrix representation of the standard symplectic form via `(Matrix.J ι F)ᵀ`. -/
theorem symplecticForm_eq_dotProduct_mulVec [Field F] [Fintype ι] [DecidableEq ι]
    (u v : (ι → F) × (ι → F)) :
    TauCeti.symplecticForm u v = sumProdEquiv F ι u ⬝ᵥ ((Matrix.J ι F)ᵀ *ᵥ sumProdEquiv F ι v) := by
  rw [TauCeti.symplecticForm_apply, sumProdEquiv_apply, sumProdEquiv_apply, Matrix.J_transpose,
    Matrix.J, Matrix.fromBlocks_neg, neg_zero, neg_neg, Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec, zero_add, add_zero,
    Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dotProduct_sumElim, dotProduct_neg,
    sub_eq_add_neg]

/-- In characteristic `2`, `(Matrix.J ι R)ᵀ` equals the symmetric swap block matrix
`Matrix.fromBlocks 0 1 1 0`. -/
theorem J_transpose_eq_fromBlocks_of_charTwo [CommRing R] [DecidableEq ι] [CharP R 2] :
    (Matrix.J ι R)ᵀ = Matrix.fromBlocks (0 : Matrix ι ι R) 1 1 0 := by
  have h1 : -(1 : Matrix ι ι R) = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h, CharTwo.neg_eq]
  rw [Matrix.J_transpose, Matrix.J, Matrix.fromBlocks_neg, neg_zero, neg_neg, h1]

/-- In characteristic `2`, `Matrix.J ι R` is symmetric: `Matrix.J ι R = (Matrix.J ι R)ᵀ`. -/
theorem J_eq_J_transpose_of_charTwo [CommRing R] [DecidableEq ι] [CharP R 2] :
    Matrix.J ι R = (Matrix.J ι R)ᵀ := by
  rw [Matrix.J_transpose, ← neg_one_smul R (Matrix.J ι R), CharTwo.neg_one_eq_one, one_smul]

end SumProdEquiv

/-! ### 2. Symplectic dual, symplectic hull, and LCD / isotropic / Lagrangian predicates -/

section SymplecticDualAPI

variable {F ι : Type*} [Field F] [Fintype ι]

private lemma symplecticDual_eq_orthogonalBilin (S : Submodule F ((ι → F) × (ι → F))) :
    TauCeti.symplecticDual S = S.orthogonalBilin TauCeti.symplecticForm := by
  ext v
  simp only [TauCeti.mem_symplecticDual, Submodule.mem_orthogonalBilin]

/-- Symplectic duality reverses inclusion. -/
theorem symplecticDual_antitone :
    Antitone (TauCeti.symplecticDual (F := F) (ι := ι)) := by
  intro S T hST v hv
  rw [TauCeti.mem_symplecticDual] at hv ⊢
  exact fun u hu ↦ hv u (hST hu)

/-- Symplectic orthogonality between two phase-space submodules is symmetric. -/
theorem le_symplecticDual_comm {S T : Submodule F ((ι → F) × (ι → F))} :
    S ≤ TauCeti.symplecticDual T ↔ T ≤ TauCeti.symplecticDual S := by
  simp only [IsConcreteLE.le_iff, TauCeti.mem_symplecticDual]
  constructor <;> intro h u hu v hv
  · exact (TauCeti.isRefl_symplecticForm u v) (h hv u hu)
  · exact (TauCeti.isRefl_symplecticForm u v) (h hv u hu)

/-- Inclusion of symplectic duals reverses inclusion of the underlying submodules. -/
theorem symplecticDual_le_symplecticDual_iff {S T : Submodule F ((ι → F) × (ι → F))} :
    TauCeti.symplecticDual S ≤ TauCeti.symplecticDual T ↔ T ≤ S :=
  ⟨fun h ↦ by simpa only [TauCeti.symplecticDual_symplecticDual] using symplecticDual_antitone h,
    fun h ↦ symplecticDual_antitone h⟩

/-- Symplectic duality is injective on phase-space submodules. -/
theorem symplecticDual_injective :
    Function.Injective (TauCeti.symplecticDual (F := F) (ι := ι)) := by
  intro S T h
  simpa only [TauCeti.symplecticDual_symplecticDual] using congrArg TauCeti.symplecticDual h

/-- The symplectic dual of the zero submodule is the entire phase space. -/
@[simp]
theorem symplecticDual_bot :
    TauCeti.symplecticDual (⊥ : Submodule F ((ι → F) × (ι → F))) = ⊤ := by
  rw [symplecticDual_eq_orthogonalBilin, Submodule.orthogonalBilin_bot]

/-- The symplectic dual of the entire phase space is the zero submodule. -/
@[simp]
theorem symplecticDual_top :
    TauCeti.symplecticDual (⊤ : Submodule F ((ι → F) × (ι → F))) = ⊥ := by
  rw [symplecticDual_eq_orthogonalBilin]
  exact LinearMap.BilinForm.orthogonal_top_eq_bot TauCeti.nondegenerate_symplecticForm

/-- The symplectic dual of a sum is the intersection of the symplectic duals. -/
@[simp]
theorem symplecticDual_sup (S T : Submodule F ((ι → F) × (ι → F))) :
    TauCeti.symplecticDual (S ⊔ T) = TauCeti.symplecticDual S ⊓ TauCeti.symplecticDual T := by
  simp only [symplecticDual_eq_orthogonalBilin, Submodule.orthogonalBilin_sup]

/-- The symplectic dual of an intersection is the sum of the symplectic duals. -/
@[simp]
theorem symplecticDual_inf (S T : Submodule F ((ι → F) × (ι → F))) :
    TauCeti.symplecticDual (S ⊓ T) = TauCeti.symplecticDual S ⊔ TauCeti.symplecticDual T := by
  apply symplecticDual_injective
  simp only [TauCeti.symplecticDual_symplecticDual, symplecticDual_sup]

/-- The dimensions of a phase-space submodule and its symplectic dual sum to `2 * |ι|`. -/
theorem finrank_add_finrank_symplecticDual (S : Submodule F ((ι → F) × (ι → F))) :
    Module.finrank F S + Module.finrank F (TauCeti.symplecticDual S) = 2 * Fintype.card ι := by
  have horth :=
    LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := TauCeti.symplecticForm) S
  have hker : (TauCeti.symplecticForm (F := F) (ι := ι)).ker = ⊥ :=
    TauCeti.nondegenerate_symplecticForm.ker_eq_bot
  rw [hker, inf_bot_eq, finrank_bot, add_zero, Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card, ← two_mul] at horth
  change Module.finrank F S +
      Module.finrank F (S.orthogonalBilin TauCeti.symplecticForm) = 2 * Fintype.card ι at horth
  rwa [symplecticDual_eq_orthogonalBilin]

/-- The cardinalities of a phase-space submodule and its symplectic dual multiply to
`Nat.card F ^ (2 * |ι|)`. -/
theorem natCard_mul_natCard_symplecticDual (S : Submodule F ((ι → F) × (ι → F))) :
    Nat.card S * Nat.card (TauCeti.symplecticDual S) = Nat.card F ^ (2 * Fintype.card ι) := by
  calc
    Nat.card S * Nat.card (TauCeti.symplecticDual S)
        = Nat.card F ^ Module.finrank F S *
            Nat.card F ^ Module.finrank F (TauCeti.symplecticDual S) := by
          rw [Module.natCard_eq_pow_finrank (K := F) (V := S),
            Module.natCard_eq_pow_finrank (K := F) (V := TauCeti.symplecticDual S)]
    _ = Nat.card F ^ (2 * Fintype.card ι) := by
          rw [← pow_add, finrank_add_finrank_symplecticDual]

/-- The symplectic hull of `S` is contained in `S`. -/
theorem symplecticHull_le_self (S : Submodule F ((ι → F) × (ι → F))) :
    TauCeti.symplecticHull S ≤ S := by
  rw [TauCeti.symplecticHull_def]
  exact inf_le_left

/-- The symplectic hull of `S` is contained in `TauCeti.symplecticDual S`. -/
theorem symplecticHull_le_symplecticDual (S : Submodule F ((ι → F) × (ι → F))) :
    TauCeti.symplecticHull S ≤ TauCeti.symplecticDual S := by
  rw [TauCeti.symplecticHull_def]
  exact inf_le_right

/-- The symplectic hull of the zero submodule is `⊥`. -/
@[simp]
theorem symplecticHull_bot :
    TauCeti.symplecticHull (⊥ : Submodule F ((ι → F) × (ι → F))) = ⊥ := by
  rw [TauCeti.symplecticHull_def, bot_inf_eq]

/-- The symplectic hull of the full phase space is `⊥`. -/
@[simp]
theorem symplecticHull_top :
    TauCeti.symplecticHull (⊤ : Submodule F ((ι → F) × (ι → F))) = ⊥ := by
  rw [TauCeti.symplecticHull_def, symplecticDual_top, top_inf_eq]

/-- A phase-space submodule and its symplectic dual share the same symplectic hull. -/
@[simp]
theorem symplecticHull_symplecticDual (S : Submodule F ((ι → F) × (ι → F))) :
    TauCeti.symplecticHull (TauCeti.symplecticDual S) = TauCeti.symplecticHull S := by
  rw [TauCeti.symplecticHull_def, TauCeti.symplecticHull_def,
    TauCeti.symplecticDual_symplecticDual, inf_comm]

/-- A phase-space submodule and its symplectic dual have the same symplectic hull dimension. -/
@[simp]
theorem finrank_symplecticHull_symplecticDual (S : Submodule F ((ι → F) × (ι → F))) :
    Module.finrank F (TauCeti.symplecticHull (TauCeti.symplecticDual S)) =
      Module.finrank F (TauCeti.symplecticHull S) := by
  rw [symplecticHull_symplecticDual]

/-- A phase-space submodule `S` is *symplectic linear complementary dual* (*symplectic LCD*) when
it is disjoint from its symplectic dual `TauCeti.symplecticDual S`. -/
def IsSymplecticLCD (S : Submodule F ((ι → F) × (ι → F))) : Prop :=
  Disjoint S (TauCeti.symplecticDual S)

/-- Definitional unfolding of `CodingTheory.IsSymplecticLCD`. -/
theorem isSymplecticLCD_def (S : Submodule F ((ι → F) × (ι → F))) :
    IsSymplecticLCD S ↔ Disjoint S (TauCeti.symplecticDual S) :=
  Iff.rfl

/-- `S` is symplectic LCD if and only if its symplectic hull is `⊥`. -/
theorem isSymplecticLCD_iff_symplecticHull_eq_bot (S : Submodule F ((ι → F) × (ι → F))) :
    IsSymplecticLCD S ↔ TauCeti.symplecticHull S = ⊥ := by
  rw [isSymplecticLCD_def, disjoint_iff, TauCeti.symplecticHull_def]

/-- `S` is symplectic LCD if and only if its symplectic hull has dimension `0`. -/
theorem isSymplecticLCD_iff_finrank_symplecticHull_eq_zero
    (S : Submodule F ((ι → F) × (ι → F))) :
    IsSymplecticLCD S ↔ Module.finrank F (TauCeti.symplecticHull S) = 0 := by
  rw [isSymplecticLCD_iff_symplecticHull_eq_bot, Submodule.finrank_eq_zero]

/-- `TauCeti.symplecticDual S` is symplectic LCD if and only if `S` is symplectic LCD. -/
@[simp]
theorem isSymplecticLCD_symplecticDual_iff (S : Submodule F ((ι → F) × (ι → F))) :
    IsSymplecticLCD (TauCeti.symplecticDual S) ↔ IsSymplecticLCD S := by
  rw [isSymplecticLCD_def, isSymplecticLCD_def, TauCeti.symplecticDual_symplecticDual,
    disjoint_comm]

/-- The zero submodule is symplectic LCD. -/
@[simp]
theorem isSymplecticLCD_bot :
    IsSymplecticLCD (⊥ : Submodule F ((ι → F) × (ι → F))) :=
  (isSymplecticLCD_def _).mpr disjoint_bot_left

/-- The full phase space is symplectic LCD. -/
@[simp]
theorem isSymplecticLCD_top :
    IsSymplecticLCD (⊤ : Submodule F ((ι → F) × (ι → F))) := by
  rw [isSymplecticLCD_def, symplecticDual_top]
  exact disjoint_bot_right

/-- `S` is symplectic LCD if and only if `S` and `TauCeti.symplecticDual S` span the phase
space. -/
theorem isSymplecticLCD_iff_sup_symplecticDual_eq_top (S : Submodule F ((ι → F) × (ι → F))) :
    IsSymplecticLCD S ↔ S ⊔ TauCeti.symplecticDual S = ⊤ := by
  have hsum :
      Module.finrank F ↥(S ⊔ TauCeti.symplecticDual S) +
          Module.finrank F ↥(S ⊓ TauCeti.symplecticDual S) = 2 * Fintype.card ι :=
    (Submodule.finrank_sup_add_finrank_inf_eq S (TauCeti.symplecticDual S)).trans
      (finrank_add_finrank_symplecticDual S)
  have htop : Module.finrank F ((ι → F) × (ι → F)) = 2 * Fintype.card ι := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, two_mul]
  rw [isSymplecticLCD_iff_symplecticHull_eq_bot, TauCeti.symplecticHull_def]
  constructor
  · intro hinf
    rw [hinf, finrank_bot, add_zero] at hsum
    exact Submodule.eq_top_of_finrank_eq (hsum.trans htop.symm)
  · intro hsup
    rw [hsup, finrank_top, htop] at hsum
    have hzero : Module.finrank F ↥(S ⊓ TauCeti.symplecticDual S) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp hzero

/-- `S` is symplectic LCD if and only if `S` and `TauCeti.symplecticDual S` are lattice
complements. -/
theorem isSymplecticLCD_iff_isCompl (S : Submodule F ((ι → F) × (ι → F))) :
    IsSymplecticLCD S ↔ IsCompl S (TauCeti.symplecticDual S) := by
  rw [isCompl_iff, codisjoint_iff, ← isSymplecticLCD_def,
    ← isSymplecticLCD_iff_sup_symplecticDual_eq_top, and_self]

/-- A phase-space submodule `S` is *symplectic self-orthogonal* (isotropic) when
`S ≤ TauCeti.symplecticDual S`. -/
def IsSymplecticSelfOrthogonal (S : Submodule F ((ι → F) × (ι → F))) : Prop :=
  S ≤ TauCeti.symplecticDual S

/-- A phase-space submodule `S` is *symplectic self-dual* (Lagrangian) when
`S = TauCeti.symplecticDual S`. -/
def IsSymplecticSelfDual (S : Submodule F ((ι → F) × (ι → F))) : Prop :=
  S = TauCeti.symplecticDual S

/-- Definitional unfolding of `CodingTheory.IsSymplecticSelfOrthogonal`. -/
theorem isSymplecticSelfOrthogonal_def (S : Submodule F ((ι → F) × (ι → F))) :
    IsSymplecticSelfOrthogonal S ↔ S ≤ TauCeti.symplecticDual S :=
  Iff.rfl

/-- `S` is symplectic self-orthogonal if and only if `TauCeti.symplecticForm` vanishes identically
on `S`. -/
theorem isSymplecticSelfOrthogonal_iff (S : Submodule F ((ι → F) × (ι → F))) :
    IsSymplecticSelfOrthogonal S ↔ ∀ u ∈ S, ∀ v ∈ S, TauCeti.symplecticForm u v = 0 := by
  rw [isSymplecticSelfOrthogonal_def]
  exact ⟨fun h u hu v hv ↦ (TauCeti.mem_symplecticDual.mp (h hv)) u hu,
    fun h v hv ↦ TauCeti.mem_symplecticDual.mpr fun u hu ↦ h u hu v hv⟩

/-- `S` is symplectic self-orthogonal if and only if `TauCeti.symplecticHull S = S`. -/
theorem isSymplecticSelfOrthogonal_iff_symplecticHull_eq_self
    (S : Submodule F ((ι → F) × (ι → F))) :
    IsSymplecticSelfOrthogonal S ↔ TauCeti.symplecticHull S = S := by
  rw [isSymplecticSelfOrthogonal_def, TauCeti.symplecticHull_def, inf_eq_left]

/-- `S` is symplectic self-orthogonal if and only if its symplectic hull has the same dimension as
`S`. -/
theorem isSymplecticSelfOrthogonal_iff_finrank_symplecticHull_eq
    (S : Submodule F ((ι → F) × (ι → F))) :
    IsSymplecticSelfOrthogonal S ↔
      Module.finrank F (TauCeti.symplecticHull S) = Module.finrank F S := by
  rw [isSymplecticSelfOrthogonal_iff_symplecticHull_eq_self]
  exact ⟨fun h ↦ by rw [h],
    fun h ↦ Submodule.eq_of_le_of_finrank_eq (symplecticHull_le_self S) h⟩

/-- A symplectic self-orthogonal submodule has dimension at most `Fintype.card ι`. -/
theorem IsSymplecticSelfOrthogonal.finrank_le_card {S : Submodule F ((ι → F) × (ι → F))}
    (hS : IsSymplecticSelfOrthogonal S) :
    Module.finrank F S ≤ Fintype.card ι := by
  have hle := Submodule.finrank_mono (isSymplecticSelfOrthogonal_def S |>.mp hS)
  have hsum := finrank_add_finrank_symplecticDual S
  omega

/-- The zero submodule is symplectic self-orthogonal. -/
@[simp]
theorem isSymplecticSelfOrthogonal_bot :
    IsSymplecticSelfOrthogonal (⊥ : Submodule F ((ι → F) × (ι → F))) :=
  bot_le

/-- Symplectic self-orthogonality passes to submodules. -/
theorem IsSymplecticSelfOrthogonal.mono {S T : Submodule F ((ι → F) × (ι → F))}
    (hT : IsSymplecticSelfOrthogonal T) (hST : S ≤ T) :
    IsSymplecticSelfOrthogonal S :=
  hST.trans (hT.trans (symplecticDual_antitone hST))

/-- The symplectic hull of any phase-space submodule is symplectic self-orthogonal. -/
theorem isSymplecticSelfOrthogonal_symplecticHull (S : Submodule F ((ι → F) × (ι → F))) :
    IsSymplecticSelfOrthogonal (TauCeti.symplecticHull S) :=
  (symplecticHull_le_symplecticDual S).trans
    (symplecticDual_antitone (symplecticHull_le_self S))

/-- Any submodule that is both symplectic LCD and symplectic self-orthogonal is `⊥`. -/
theorem IsSymplecticLCD.eq_bot_of_isSymplecticSelfOrthogonal
    {S : Submodule F ((ι → F) × (ι → F))} (hL : IsSymplecticLCD S)
    (hSO : IsSymplecticSelfOrthogonal S) : S = ⊥ :=
  le_bot_iff.mp (hL le_rfl hSO)

/-- Definitional unfolding of `CodingTheory.IsSymplecticSelfDual`. -/
theorem isSymplecticSelfDual_def (S : Submodule F ((ι → F) × (ι → F))) :
    IsSymplecticSelfDual S ↔ S = TauCeti.symplecticDual S :=
  Iff.rfl

/-- The symplectic dual of a symplectic self-dual submodule is the submodule itself. -/
theorem IsSymplecticSelfDual.symplecticDual_eq {S : Submodule F ((ι → F) × (ι → F))}
    (hS : IsSymplecticSelfDual S) : TauCeti.symplecticDual S = S :=
  hS.symm

/-- Every symplectic self-dual submodule is symplectic self-orthogonal. -/
theorem IsSymplecticSelfDual.isSymplecticSelfOrthogonal {S : Submodule F ((ι → F) × (ι → F))}
    (hS : IsSymplecticSelfDual S) : IsSymplecticSelfOrthogonal S :=
  hS.le

/-- A symplectic self-dual submodule has dimension `Fintype.card ι`. -/
theorem IsSymplecticSelfDual.finrank_eq_card {S : Submodule F ((ι → F) × (ι → F))}
    (hS : IsSymplecticSelfDual S) : Module.finrank F S = Fintype.card ι := by
  have hsum := finrank_add_finrank_symplecticDual S
  rw [hS.symplecticDual_eq] at hsum
  omega

/-- A symplectic self-orthogonal submodule of dimension at least `Fintype.card ι` is symplectic
self-dual. -/
theorem IsSymplecticSelfOrthogonal.isSymplecticSelfDual_of_card_le_finrank
    {S : Submodule F ((ι → F) × (ι → F))} (hS : IsSymplecticSelfOrthogonal S)
    (hdim : Fintype.card ι ≤ Module.finrank F S) : IsSymplecticSelfDual S := by
  apply Submodule.eq_of_le_of_finrank_le hS
  have hsum := finrank_add_finrank_symplecticDual S
  omega

/-- A phase-space submodule is symplectic self-dual if and only if it is symplectic
self-orthogonal and has dimension `Fintype.card ι`. -/
theorem isSymplecticSelfDual_iff_isSymplecticSelfOrthogonal_and_finrank_eq_card
    (S : Submodule F ((ι → F) × (ι → F))) :
    IsSymplecticSelfDual S ↔ IsSymplecticSelfOrthogonal S ∧ Module.finrank F S = Fintype.card ι :=
  ⟨fun h ↦ ⟨h.isSymplecticSelfOrthogonal, h.finrank_eq_card⟩,
    fun ⟨hSO, hdim⟩ ↦ hSO.isSymplecticSelfDual_of_card_le_finrank hdim.symm.le⟩

end SymplecticDualAPI

/-! ### 3. Symplectic Gram-matrix rank formula (Li and Zhu 2024) -/

section SymplecticGram

variable {F ι κ : Type*} [Field F] [Fintype ι] [DecidableEq ι] [Fintype κ]

omit [Fintype ι] [DecidableEq ι] in
private lemma map_sumProdEquiv_eq_generatedBy_iff {S : Submodule F ((ι → F) × (ι → F))}
    {G : Matrix κ (ι ⊕ ι) F} :
    S.map (sumProdEquiv F ι).toLinearMap = G.generatedBy ↔
      S = G.generatedBy.comap (sumProdEquiv F ι).toLinearMap := by
  constructor <;> intro h
  · rw [← h, Submodule.comap_map_eq_of_injective (sumProdEquiv F ι).injective]
  · rw [h, Submodule.map_comap_eq_of_surjective (sumProdEquiv F ι).surjective]

private lemma mem_ker_symplecticGram_iff {S : Submodule F ((ι → F) × (ι → F))}
    {G : Matrix κ (ι ⊕ ι) F} (hG : S.map (sumProdEquiv F ι).toLinearMap = G.generatedBy)
    (a : κ → F) :
    (G * (Matrix.J ι F)ᵀ * Gᵀ) *ᵥ a = 0 ↔
      (sumProdEquiv F ι).symm (a ᵥ* G) ∈ TauCeti.symplecticDual S := by
  rw [← dotProduct_eq_zero_iff, TauCeti.mem_symplecticDual]
  have hS : ∀ v : (ι → F) × (ι → F), v ∈ S ↔ ∃ b : κ → F, b ᵥ* G = sumProdEquiv F ι v := by
    intro v
    rw [map_sumProdEquiv_eq_generatedBy_iff.mp hG, Submodule.mem_comap,
      LinearEquiv.coe_coe, Matrix.mem_generatedBy_iff]
  have hcalc (x y : κ → F) :
      (x ᵥ* G) ⬝ᵥ ((Matrix.J ι F)ᵀ *ᵥ (y ᵥ* G)) =
        ((G * (Matrix.J ι F)ᵀ * Gᵀ) *ᵥ y) ⬝ᵥ x := by
    rw [← Matrix.mulVec_transpose G y, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, dotProduct_comm]
  constructor
  · intro h v hv
    obtain ⟨b, hb⟩ := (hS v).mp hv
    rw [symplecticForm_eq_dotProduct_mulVec, ← hb, LinearEquiv.apply_symm_apply, hcalc]
    exact h b
  · intro h b
    have hbmem : (sumProdEquiv F ι).symm (b ᵥ* G) ∈ S :=
      (hS _).mpr ⟨b, (LinearEquiv.apply_symm_apply _ _).symm⟩
    have hform := h _ hbmem
    rwa [symplecticForm_eq_dotProduct_mulVec, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, hcalc] at hform

/-- **Li and Zhu's symplectic Gram-matrix rank formula**: for any generator matrix
`G : Matrix κ (ι ⊕ ι) F` representing a phase-space submodule `S` via
`S.map (sumProdEquiv F ι).toLinearMap = G.generatedBy`, the rank of the symplectic Gram matrix
`G * (Matrix.J ι F)ᵀ * Gᵀ` plus the symplectic hull dimension equals `Module.finrank F S`. -/
theorem symplecticGramRank_add_finrank_symplecticHull_of_map
    {S : Submodule F ((ι → F) × (ι → F))} {G : Matrix κ (ι ⊕ ι) F}
    (hG : S.map (sumProdEquiv F ι).toLinearMap = G.generatedBy) :
    (G * (Matrix.J ι F)ᵀ * Gᵀ).rank + Module.finrank F (TauCeti.symplecticHull S) =
      Module.finrank F S := by
  let φ : (κ → F) →ₗ[F] ((ι → F) × (ι → F)) :=
    (sumProdEquiv F ι).symm.toLinearMap.comp G.vecMulLinear
  let M : Matrix κ κ F := G * (Matrix.J ι F)ᵀ * Gᵀ
  have hrange_φ : LinearMap.range φ = S := by
    ext v
    rw [LinearMap.mem_range]
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.vecMulLinear_apply]
    rw [map_sumProdEquiv_eq_generatedBy_iff.mp hG, Submodule.mem_comap,
      LinearEquiv.coe_coe, Matrix.mem_generatedBy_iff]
    exact exists_congr fun a ↦ LinearEquiv.symm_apply_eq (sumProdEquiv F ι)
  have hker_le : LinearMap.ker φ ≤ LinearMap.ker M.mulVecLin := by
    intro a ha
    rw [LinearMap.mem_ker] at ha ⊢
    have hvec : a ᵥ* G = 0 := by
      have ha' := congrArg (sumProdEquiv F ι) ha
      simpa only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.vecMulLinear_apply,
        LinearEquiv.apply_symm_apply, map_zero] using ha'
    rw [Matrix.mulVecLin_apply]
    change (G * (Matrix.J ι F)ᵀ * Gᵀ) *ᵥ a = 0
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_transpose G a, hvec, Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hrange_dom :
      LinearMap.range (φ.domRestrict (LinearMap.ker M.mulVecLin)) = TauCeti.symplecticHull S := by
    ext v
    rw [LinearMap.mem_range, TauCeti.mem_symplecticHull]
    constructor
    · rintro ⟨⟨a, ha⟩, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at ha
      refine ⟨hrange_φ ▸ ⟨a, rfl⟩, ?_⟩
      exact (mem_ker_symplecticGram_iff hG a).mp ha
    · rintro ⟨hvS, hvD⟩
      have hv_range : v ∈ LinearMap.range φ := hrange_φ.symm ▸ hvS
      obtain ⟨a, rfl⟩ := hv_range
      have ha_ker : a ∈ LinearMap.ker M.mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        exact (mem_ker_symplecticGram_iff hG a).mpr hvD
      exact ⟨⟨a, ha_ker⟩, rfl⟩
  have hker_dom :
      Module.finrank F (LinearMap.ker (φ.domRestrict (LinearMap.ker M.mulVecLin))) =
        Module.finrank F (LinearMap.ker φ) := by
    have hmap :
        (LinearMap.ker (φ.domRestrict (LinearMap.ker M.mulVecLin))).map
            (LinearMap.ker M.mulVecLin).subtype =
          LinearMap.ker φ := by
      ext a
      simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
        Submodule.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, ha⟩ ↦ ha, fun ha ↦ ⟨hker_le ha, ha⟩⟩
    rw [← hmap, Submodule.finrank_map_subtype_eq]
  have h1 := φ.finrank_range_add_finrank_ker
  have h2 := (φ.domRestrict (LinearMap.ker M.mulVecLin)).finrank_range_add_finrank_ker
  have h3 := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at h1 h3
  rw [hrange_φ] at h1
  rw [hrange_dom, hker_dom] at h2
  change (G * (Matrix.J ι F)ᵀ * Gᵀ).rank + Module.finrank F (LinearMap.ker M.mulVecLin) =
      Fintype.card κ at h3
  omega

/-- **Li and Zhu's symplectic Gram-matrix rank formula**: for any matrix
`G : Matrix κ (ι ⊕ ι) F` and `S := G.generatedBy.comap (sumProdEquiv F ι).toLinearMap`,
`(G * (Matrix.J ι F)ᵀ * Gᵀ).rank + Module.finrank F (TauCeti.symplecticHull S) =
Module.finrank F S`. -/
theorem symplecticGramRank_add_finrank_symplecticHull (G : Matrix κ (ι ⊕ ι) F) :
    (G * (Matrix.J ι F)ᵀ * Gᵀ).rank +
        Module.finrank F
          (TauCeti.symplecticHull (G.generatedBy.comap (sumProdEquiv F ι).toLinearMap)) =
      Module.finrank F (G.generatedBy.comap (sumProdEquiv F ι).toLinearMap) :=
  symplecticGramRank_add_finrank_symplecticHull_of_map
    (Submodule.map_comap_eq_of_surjective (sumProdEquiv F ι).surjective G.generatedBy)

/-- **Li and Zhu's symplectic hull dimension formula (subspace-dimension form)**: if
`S.map (sumProdEquiv F ι).toLinearMap = G.generatedBy`, then
`Module.finrank F (TauCeti.symplecticHull S) = Module.finrank F S -
(G * (Matrix.J ι F)ᵀ * Gᵀ).rank`. -/
theorem finrank_symplecticHull_eq_finrank_sub_rank
    {S : Submodule F ((ι → F) × (ι → F))} {G : Matrix κ (ι ⊕ ι) F}
    (hG : S.map (sumProdEquiv F ι).toLinearMap = G.generatedBy) :
    Module.finrank F (TauCeti.symplecticHull S) =
      Module.finrank F S - (G * (Matrix.J ι F)ᵀ * Gᵀ).rank := by
  have h := symplecticGramRank_add_finrank_symplecticHull_of_map hG
  omega

/-- **Li and Zhu's symplectic hull dimension formula (full-row-rank form)**: if `G` has linearly
independent rows and `S.map (sumProdEquiv F ι).toLinearMap = G.generatedBy`, then
`Module.finrank F (TauCeti.symplecticHull S) = Fintype.card κ -
(G * (Matrix.J ι F)ᵀ * Gᵀ).rank`. -/
theorem finrank_symplecticHull_eq_card_sub_rank
    {S : Submodule F ((ι → F) × (ι → F))} {G : Matrix κ (ι ⊕ ι) F}
    (hG : S.map (sumProdEquiv F ι).toLinearMap = G.generatedBy)
    (hli : LinearIndependent F G.row) :
    Module.finrank F (TauCeti.symplecticHull S) =
      Fintype.card κ - (G * (Matrix.J ι F)ᵀ * Gᵀ).rank := by
  have hdim : Module.finrank F S = Fintype.card κ := by
    have heq := LinearEquiv.finrank_map_eq (sumProdEquiv F ι) S
    change Module.finrank F (S.map (sumProdEquiv F ι).toLinearMap) = Module.finrank F S at heq
    rw [hG, Matrix.finrank_generatedBy, hli.rank_matrix] at heq
    exact heq.symm
  rw [finrank_symplecticHull_eq_finrank_sub_rank hG, hdim]

/-- Characteristic-`2` form of the symplectic Gram-matrix rank formula using
`Matrix.fromBlocks 0 1 1 0`. -/
theorem symplecticGramRank_add_finrank_symplecticHull_of_charTwo [CharP F 2]
    (G : Matrix κ (ι ⊕ ι) F) :
    (G * Matrix.fromBlocks (0 : Matrix ι ι F) 1 1 0 * Gᵀ).rank +
        Module.finrank F
          (TauCeti.symplecticHull (G.generatedBy.comap (sumProdEquiv F ι).toLinearMap)) =
      Module.finrank F (G.generatedBy.comap (sumProdEquiv F ι).toLinearMap) := by
  rw [← J_transpose_eq_fromBlocks_of_charTwo]
  exact symplecticGramRank_add_finrank_symplecticHull G

/-- Characteristic-`2` form of `finrank_symplecticHull_eq_finrank_sub_rank` using
`Matrix.fromBlocks 0 1 1 0`. -/
theorem finrank_symplecticHull_eq_finrank_sub_rank_of_charTwo [CharP F 2]
    {S : Submodule F ((ι → F) × (ι → F))} {G : Matrix κ (ι ⊕ ι) F}
    (hG : S.map (sumProdEquiv F ι).toLinearMap = G.generatedBy) :
    Module.finrank F (TauCeti.symplecticHull S) =
      Module.finrank F S - (G * Matrix.fromBlocks (0 : Matrix ι ι F) 1 1 0 * Gᵀ).rank := by
  rw [← J_transpose_eq_fromBlocks_of_charTwo]
  exact finrank_symplecticHull_eq_finrank_sub_rank hG

/-- Characteristic-`2` form of `finrank_symplecticHull_eq_card_sub_rank` using
`Matrix.fromBlocks 0 1 1 0`. -/
theorem finrank_symplecticHull_eq_card_sub_rank_of_charTwo [CharP F 2]
    {S : Submodule F ((ι → F) × (ι → F))} {G : Matrix κ (ι ⊕ ι) F}
    (hG : S.map (sumProdEquiv F ι).toLinearMap = G.generatedBy)
    (hli : LinearIndependent F G.row) :
    Module.finrank F (TauCeti.symplecticHull S) =
      Fintype.card κ - (G * Matrix.fromBlocks (0 : Matrix ι ι F) 1 1 0 * Gᵀ).rank := by
  rw [← J_transpose_eq_fromBlocks_of_charTwo]
  exact finrank_symplecticHull_eq_card_sub_rank hG hli

/-- A phase-space submodule generated by `G` is symplectic self-orthogonal if and only if
`G * (Matrix.J ι F)ᵀ * Gᵀ = 0`. -/
theorem isSymplecticSelfOrthogonal_iff_symplecticGram_eq_zero
    {S : Submodule F ((ι → F) × (ι → F))} {G : Matrix κ (ι ⊕ ι) F}
    (hG : S.map (sumProdEquiv F ι).toLinearMap = G.generatedBy) :
    IsSymplecticSelfOrthogonal S ↔ G * (Matrix.J ι F)ᵀ * Gᵀ = 0 := by
  classical
  have hrank : (G * (Matrix.J ι F)ᵀ * Gᵀ).rank = 0 ↔ G * (Matrix.J ι F)ᵀ * Gᵀ = 0 := by
    rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot, ← Matrix.toLin'_apply',
      ← Matrix.toLin'.map_zero, Matrix.toLin'.injective.eq_iff]
  have hgram := symplecticGramRank_add_finrank_symplecticHull_of_map hG
  rw [isSymplecticSelfOrthogonal_iff_finrank_symplecticHull_eq, ← hrank]
  omega

/-- A phase-space submodule with a full-row-rank generator matrix `G` is symplectic LCD if and
only if its symplectic Gram matrix `G * (Matrix.J ι F)ᵀ * Gᵀ` is a unit. -/
theorem isSymplecticLCD_iff_isUnit_symplecticGram [DecidableEq κ]
    {S : Submodule F ((ι → F) × (ι → F))} {G : Matrix κ (ι ⊕ ι) F}
    (hG : S.map (sumProdEquiv F ι).toLinearMap = G.generatedBy)
    (hli : LinearIndependent F G.row) :
    IsSymplecticLCD S ↔ IsUnit (G * (Matrix.J ι F)ᵀ * Gᵀ) := by
  have hfin : Module.finrank F (TauCeti.symplecticHull S) = 0 ↔
      (G * (Matrix.J ι F)ᵀ * Gᵀ).rank = Fintype.card κ := by
    have hcard := finrank_symplecticHull_eq_card_sub_rank hG hli
    have hle : (G * (Matrix.J ι F)ᵀ * Gᵀ).rank ≤ Fintype.card κ := Matrix.rank_le_card_width _
    omega
  rw [isSymplecticLCD_iff_finrank_symplecticHull_eq_zero, hfin,
    ← Matrix.mulVec_surjective_iff_rank_eq_card, Matrix.mulVec_surjective_iff_isUnit]

/-- A phase-space submodule with a full-row-rank generator matrix `G` is symplectic LCD if and
only if its symplectic Gram matrix has nonzero determinant. -/
theorem isSymplecticLCD_iff_det_symplecticGram_ne_zero [DecidableEq κ]
    {S : Submodule F ((ι → F) × (ι → F))} {G : Matrix κ (ι ⊕ ι) F}
    (hG : S.map (sumProdEquiv F ι).toLinearMap = G.generatedBy)
    (hli : LinearIndependent F G.row) :
    IsSymplecticLCD S ↔ (G * (Matrix.J ι F)ᵀ * Gᵀ).det ≠ 0 := by
  rw [isSymplecticLCD_iff_isUnit_symplecticGram hG hli, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero]

end SymplecticGram

/-! ### 4. Symplectic minimum distance -/

section SymplecticMinDist

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]

/-- The *symplectic minimum distance* of a phase-space submodule `S ≤ (ι → F) × (ι → F)`,
defined as the least `TauCeti.symplecticWeight` of a nonzero element of `S` (or `0` when
`S = ⊥`). -/
noncomputable def symplecticMinDist (S : Submodule F ((ι → F) × (ι → F))) : ℕ :=
  sInf {d | ∃ u ∈ S, u ≠ 0 ∧ TauCeti.symplecticWeight u = d}

/-- Definitional characterization of `CodingTheory.symplecticMinDist`. -/
theorem symplecticMinDist_def (S : Submodule F ((ι → F) × (ι → F))) :
    symplecticMinDist S = sInf {d | ∃ u ∈ S, u ≠ 0 ∧ TauCeti.symplecticWeight u = d} := by
  rfl

/-- `CodingTheory.symplecticMinDist S` coincides with `Set.hammingMinDist` of the bundled image
of `S` inside `ι → F × F`. -/
theorem symplecticMinDist_eq_hammingMinDist (S : Submodule F ((ι → F) × (ι → F))) :
    symplecticMinDist S =
      ((fun u : (ι → F) × (ι → F) ↦ fun i ↦ (u.1 i, u.2 i)) ''
        (S : Set ((ι → F) × (ι → F)))).hammingMinDist := by
  let φ : ((ι → F) × (ι → F)) →+ (ι → F × F) :=
    { toFun := fun u i ↦ (u.1 i, u.2 i)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hφ_inj : Function.Injective φ := by
    intro u v huv
    ext i
    · exact congrArg Prod.fst (congrFun huv i)
    · exact congrArg Prod.snd (congrFun huv i)
  let E : AddSubgroup (ι → F × F) := S.toAddSubgroup.map φ
  have hE_coe : (E : Set (ι → F × F)) =
      (fun u : (ι → F) × (ι → F) ↦ fun i ↦ (u.1 i, u.2 i)) '' (S : Set ((ι → F) × (ι → F))) :=
    rfl
  rw [← hE_coe, Set.hammingMinDist_eq_sInf_hammingNorm, symplecticMinDist_def]
  congr 1
  ext d
  constructor
  · rintro ⟨u, hu, hu0, rfl⟩
    refine ⟨φ u, ⟨u, hu, rfl⟩, fun h ↦ hu0 (hφ_inj (h.trans φ.map_zero.symm)), ?_⟩
    exact (TauCeti.symplecticWeight_def u).symm
  · rintro ⟨y, ⟨u, hu, rfl⟩, hy0, rfl⟩
    refine ⟨u, hu, fun h ↦ hy0 (by rw [h, map_zero]), ?_⟩
    exact TauCeti.symplecticWeight_def u

/-- The zero phase-space submodule has symplectic minimum distance `0`. -/
@[simp]
theorem symplecticMinDist_bot :
    symplecticMinDist (⊥ : Submodule F ((ι → F) × (ι → F))) = 0 := by
  rw [symplecticMinDist_def]
  exact Nat.sInf_eq_zero.mpr <| .inr <| Set.eq_empty_of_forall_notMem fun _ ⟨_, hu, hu0, _⟩ ↦
    hu0 ((Submodule.mem_bot F).mp hu)

/-- The symplectic minimum distance is positive if and only if the submodule is nonzero. -/
@[simp]
theorem symplecticMinDist_pos_iff {S : Submodule F ((ι → F) × (ι → F))} :
    0 < symplecticMinDist S ↔ S ≠ ⊥ := by
  constructor
  · intro h hbot
    subst hbot
    simp at h
  · intro hne
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hmem : TauCeti.symplecticWeight u ∈
        {d | ∃ v ∈ S, v ≠ 0 ∧ TauCeti.symplecticWeight v = d} :=
      ⟨u, hu, hu0, rfl⟩
    obtain ⟨v, _, hv0, hvd⟩ := Nat.sInf_mem ⟨_, hmem⟩
    rw [symplecticMinDist_def, ← hvd, Nat.pos_iff_ne_zero, ne_eq,
      TauCeti.symplecticWeight_eq_zero_iff]
    exact hv0

/-- The symplectic minimum distance is `0` if and only if the submodule is `⊥`. -/
@[simp]
theorem symplecticMinDist_eq_zero_iff {S : Submodule F ((ι → F) × (ι → F))} :
    symplecticMinDist S = 0 ↔ S = ⊥ := by
  simpa only [Nat.pos_iff_ne_zero, not_not] using
    not_congr (symplecticMinDist_pos_iff (S := S))

/-- Every nonzero phase-space submodule attains its symplectic minimum distance at a nonzero
vector. -/
theorem exists_symplecticWeight_eq_symplecticMinDist {S : Submodule F ((ι → F) × (ι → F))}
    (hS : S ≠ ⊥) :
    ∃ u ∈ S, u ≠ 0 ∧ TauCeti.symplecticWeight u = symplecticMinDist S := by
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
  rw [symplecticMinDist_def]
  exact Nat.sInf_mem (s := {d | ∃ v ∈ S, v ≠ 0 ∧ TauCeti.symplecticWeight v = d})
    ⟨_, u, hu, hu0, rfl⟩

/-- The symplectic minimum distance bounds the symplectic weight of every nonzero vector in `S`. -/
theorem symplecticMinDist_le {S : Submodule F ((ι → F) × (ι → F))} {u : (ι → F) × (ι → F)}
    (hu : u ∈ S) (hu0 : u ≠ 0) :
    symplecticMinDist S ≤ TauCeti.symplecticWeight u := by
  rw [symplecticMinDist_def]
  exact Nat.sInf_le ⟨u, hu, hu0, rfl⟩

/-- Lower bounds on the symplectic minimum distance of a nonzero submodule are lower bounds on the
symplectic weights of all nonzero vectors. -/
theorem le_symplecticMinDist_iff {S : Submodule F ((ι → F) × (ι → F))} (hS : S ≠ ⊥) {d : ℕ} :
    d ≤ symplecticMinDist S ↔ ∀ u ∈ S, u ≠ 0 → d ≤ TauCeti.symplecticWeight u := by
  refine ⟨fun hd u hu hu0 ↦ hd.trans (symplecticMinDist_le hu hu0), fun hd ↦ ?_⟩
  obtain ⟨u, hu, hu0, hud⟩ := exists_symplecticWeight_eq_symplecticMinDist hS
  exact hud ▸ hd u hu hu0

/-- The symplectic minimum distance never exceeds `Fintype.card ι`. -/
theorem symplecticMinDist_le_card (S : Submodule F ((ι → F) × (ι → F))) :
    symplecticMinDist S ≤ Fintype.card ι := by
  rw [symplecticMinDist_eq_hammingMinDist]
  exact Set.hammingMinDist_le_card

end SymplecticMinDist

/-! ### 5. Symplectic permutation invariance -/

section SymplecticPerm

variable {R F ι : Type*}

/-- Linear automorphism of the phase space `(ι → R) × (ι → R)` induced by a permutation
`e : (ι ⊕ ι) ≃ (ι ⊕ ι)` of the `2 |ι|`-element block coordinate index set. -/
def sympPermEquiv (R : Type*) [Semiring R] {ι : Type*} (e : (ι ⊕ ι) ≃ (ι ⊕ ι)) :
    ((ι → R) × (ι → R)) ≃ₗ[R] ((ι → R) × (ι → R)) :=
  (sumProdEquiv R ι).trans ((LinearEquiv.funCongrLeft R R e.symm).trans (sumProdEquiv R ι).symm)

/-- Definitional unfolding of `CodingTheory.sympPermEquiv`. -/
theorem sympPermEquiv_def (R : Type*) [Semiring R] {ι : Type*} (e : (ι ⊕ ι) ≃ (ι ⊕ ι)) :
    sympPermEquiv R e =
      (sumProdEquiv R ι).trans
        ((LinearEquiv.funCongrLeft R R e.symm).trans (sumProdEquiv R ι).symm) := by
  rfl

/-- Evaluation of `CodingTheory.sympPermEquiv` in block coordinates. -/
@[simp, grind =]
theorem sympPermEquiv_apply [Semiring R] (e : (ι ⊕ ι) ≃ (ι ⊕ ι)) (u : (ι → R) × (ι → R)) :
    sympPermEquiv R e u =
      (fun i ↦ Sum.elim u.1 u.2 (e.symm (.inl i)),
        fun i ↦ Sum.elim u.1 u.2 (e.symm (.inr i))) := by
  rfl

/-- Transporting `CodingTheory.sympPermEquiv R e u` under `CodingTheory.sumProdEquiv R ι`
relables coordinates by `e.symm`. -/
theorem sumProdEquiv_sympPermEquiv [Semiring R] (e : (ι ⊕ ι) ≃ (ι ⊕ ι))
    (u : (ι → R) × (ι → R)) :
    sumProdEquiv R ι (sympPermEquiv R e u) = sumProdEquiv R ι u ∘ e.symm := by
  ext (i | i) <;> rfl

/-- The identity permutation induces the identity automorphism on phase space. -/
@[simp]
theorem sympPermEquiv_refl (R ι : Type*) [Semiring R] :
    sympPermEquiv R (Equiv.refl (ι ⊕ ι)) = LinearEquiv.refl R ((ι → R) × (ι → R)) := by
  ext u i <;> rfl

/-- The inverse of `CodingTheory.sympPermEquiv R e` is `CodingTheory.sympPermEquiv R e.symm`. -/
@[simp]
theorem sympPermEquiv_symm [Semiring R] (e : (ι ⊕ ι) ≃ (ι ⊕ ι)) :
    (sympPermEquiv R e).symm = sympPermEquiv R e.symm := by
  ext u i <;> rfl

/-- Composition of symplectic coordinate permutations. -/
theorem sympPermEquiv_trans [Semiring R] (e₁ e₂ : (ι ⊕ ι) ≃ (ι ⊕ ι)) :
    (sympPermEquiv R e₁).trans (sympPermEquiv R e₂) = sympPermEquiv R (e₁.trans e₂) := by
  apply LinearEquiv.ext fun u ↦ (sumProdEquiv R ι).injective ?_
  rw [LinearEquiv.trans_apply, sumProdEquiv_sympPermEquiv, sumProdEquiv_sympPermEquiv,
    sumProdEquiv_sympPermEquiv]
  rfl

/-- A coordinate permutation `e : Equiv.Perm (ι ⊕ ι)` preserves `TauCeti.symplecticForm` if and
only if its permutation matrix `P := e.permMatrix F` satisfies
`P * (Matrix.J ι F)ᵀ * Pᵀ = (Matrix.J ι F)ᵀ`. -/
theorem symplecticForm_sympPermEquiv_iff_permMatrix [Field F] [Fintype ι] [DecidableEq ι]
    (e : Equiv.Perm (ι ⊕ ι)) :
    (∀ u v : (ι → F) × (ι → F),
        TauCeti.symplecticForm (sympPermEquiv F e u) (sympPermEquiv F e v) =
          TauCeti.symplecticForm u v) ↔
      e.permMatrix F * (Matrix.J ι F)ᵀ * (e.permMatrix F)ᵀ = (Matrix.J ι F)ᵀ := by
  have hpair (u v : (ι → F) × (ι → F)) :
      TauCeti.symplecticForm (sympPermEquiv F e u) (sympPermEquiv F e v) =
        sumProdEquiv F ι u ⬝ᵥ
          ((e.permMatrix F * (Matrix.J ι F)ᵀ * (e.permMatrix F)ᵀ) *ᵥ sumProdEquiv F ι v) := by
    have hinv : (e.symm : ι ⊕ ι → ι ⊕ ι) = ⇑(e⁻¹) := rfl
    rw [symplecticForm_eq_dotProduct_mulVec, sumProdEquiv_sympPermEquiv,
      sumProdEquiv_sympPermEquiv, ← Matrix.vecMul_permMatrix, hinv,
      ← Matrix.permMatrix_mulVec (σ := e⁻¹), ← Matrix.transpose_permMatrix,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  constructor
  · intro h
    refine Matrix.ext_of_mulVec_single fun j ↦ ?_
    rw [← sub_eq_zero, ← Matrix.sub_mulVec, ← dotProduct_eq_zero_iff]
    intro x
    have hxy := h ((sumProdEquiv F ι).symm x) ((sumProdEquiv F ι).symm (Pi.single j 1))
    rw [hpair, symplecticForm_eq_dotProduct_mulVec, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, ← sub_eq_zero, ← dotProduct_sub,
      ← Matrix.sub_mulVec] at hxy
    rwa [dotProduct_comm]
  · intro h u v
    rw [hpair, h, ← symplecticForm_eq_dotProduct_mulVec]

/-- The permutation matrix `e.permMatrix R` belongs to `Matrix.symplecticGroup ι R` if and only if
`e.permMatrix R * (Matrix.J ι R)ᵀ * (e.permMatrix R)ᵀ = (Matrix.J ι R)ᵀ`. -/
theorem permMatrix_mem_symplecticGroup_iff [CommRing R] [Fintype ι] [DecidableEq ι]
    (e : Equiv.Perm (ι ⊕ ι)) :
    e.permMatrix R ∈ Matrix.symplecticGroup ι R ↔
      e.permMatrix R * (Matrix.J ι R)ᵀ * (e.permMatrix R)ᵀ = (Matrix.J ι R)ᵀ := by
  rw [SymplecticGroup.mem_iff, Matrix.J_transpose, Matrix.mul_neg, Matrix.neg_mul, neg_inj]

/-- A symplectic-form-preserving permutation `e` commutes with `TauCeti.symplecticDual`. -/
theorem symplecticDual_map_sympPermEquiv [Field F] [Fintype ι] {e : (ι ⊕ ι) ≃ (ι ⊕ ι)}
    (he : ∀ u v : (ι → F) × (ι → F),
      TauCeti.symplecticForm (sympPermEquiv F e u) (sympPermEquiv F e v) =
        TauCeti.symplecticForm u v)
    (S : Submodule F ((ι → F) × (ι → F))) :
    TauCeti.symplecticDual (S.map (sympPermEquiv F e).toLinearMap) =
      (TauCeti.symplecticDual S).map (sympPermEquiv F e).toLinearMap := by
  ext v
  obtain ⟨w, rfl⟩ := (sympPermEquiv F e).surjective v
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, TauCeti.mem_symplecticDual,
    TauCeti.mem_symplecticDual]
  constructor
  · intro h u hu
    rw [← he u w]
    exact h _ (Submodule.mem_map_of_mem hu)
  · rintro h _ ⟨u, hu, rfl⟩
    rw [LinearEquiv.coe_coe, he u w]
    exact h u hu

/-- A symplectic-form-preserving permutation `e` commutes with `TauCeti.symplecticHull`. -/
theorem symplecticHull_map_sympPermEquiv [Field F] [Fintype ι] {e : (ι ⊕ ι) ≃ (ι ⊕ ι)}
    (he : ∀ u v : (ι → F) × (ι → F),
      TauCeti.symplecticForm (sympPermEquiv F e u) (sympPermEquiv F e v) =
        TauCeti.symplecticForm u v)
    (S : Submodule F ((ι → F) × (ι → F))) :
    TauCeti.symplecticHull (S.map (sympPermEquiv F e).toLinearMap) =
      (TauCeti.symplecticHull S).map (sympPermEquiv F e).toLinearMap := by
  rw [TauCeti.symplecticHull_def, TauCeti.symplecticHull_def,
    Submodule.map_inf _ (sympPermEquiv F e).injective, symplecticDual_map_sympPermEquiv he S]

/-- A symplectic-form-preserving permutation `e` preserves the symplectic hull dimension. -/
theorem finrank_symplecticHull_map_sympPermEquiv [Field F] [Fintype ι]
    {e : (ι ⊕ ι) ≃ (ι ⊕ ι)}
    (he : ∀ u v : (ι → F) × (ι → F),
      TauCeti.symplecticForm (sympPermEquiv F e u) (sympPermEquiv F e v) =
        TauCeti.symplecticForm u v)
    (S : Submodule F ((ι → F) × (ι → F))) :
    Module.finrank F (TauCeti.symplecticHull (S.map (sympPermEquiv F e).toLinearMap)) =
      Module.finrank F (TauCeti.symplecticHull S) := by
  rw [symplecticHull_map_sympPermEquiv he S, LinearEquiv.finrank_map_eq]

/-- Matrix-condition form of `CodingTheory.symplecticDual_map_sympPermEquiv`. -/
theorem symplecticDual_map_sympPermEquiv_of_permMatrix [Field F] [Fintype ι] [DecidableEq ι]
    {e : Equiv.Perm (ι ⊕ ι)}
    (hP : e.permMatrix F * (Matrix.J ι F)ᵀ * (e.permMatrix F)ᵀ = (Matrix.J ι F)ᵀ)
    (S : Submodule F ((ι → F) × (ι → F))) :
    TauCeti.symplecticDual (S.map (sympPermEquiv F e).toLinearMap) =
      (TauCeti.symplecticDual S).map (sympPermEquiv F e).toLinearMap :=
  symplecticDual_map_sympPermEquiv ((symplecticForm_sympPermEquiv_iff_permMatrix e).mpr hP) S

/-- Matrix-condition form of `CodingTheory.symplecticHull_map_sympPermEquiv`. -/
theorem symplecticHull_map_sympPermEquiv_of_permMatrix [Field F] [Fintype ι] [DecidableEq ι]
    {e : Equiv.Perm (ι ⊕ ι)}
    (hP : e.permMatrix F * (Matrix.J ι F)ᵀ * (e.permMatrix F)ᵀ = (Matrix.J ι F)ᵀ)
    (S : Submodule F ((ι → F) × (ι → F))) :
    TauCeti.symplecticHull (S.map (sympPermEquiv F e).toLinearMap) =
      (TauCeti.symplecticHull S).map (sympPermEquiv F e).toLinearMap :=
  symplecticHull_map_sympPermEquiv ((symplecticForm_sympPermEquiv_iff_permMatrix e).mpr hP) S

/-- Matrix-condition form of `CodingTheory.finrank_symplecticHull_map_sympPermEquiv`. -/
theorem finrank_symplecticHull_map_sympPermEquiv_of_permMatrix [Field F] [Fintype ι]
    [DecidableEq ι] {e : Equiv.Perm (ι ⊕ ι)}
    (hP : e.permMatrix F * (Matrix.J ι F)ᵀ * (e.permMatrix F)ᵀ = (Matrix.J ι F)ᵀ)
    (S : Submodule F ((ι → F) × (ι → F))) :
    Module.finrank F (TauCeti.symplecticHull (S.map (sympPermEquiv F e).toLinearMap)) =
      Module.finrank F (TauCeti.symplecticHull S) :=
  finrank_symplecticHull_map_sympPermEquiv
    ((symplecticForm_sympPermEquiv_iff_permMatrix e).mpr hP) S

end SymplecticPerm

end CodingTheory
