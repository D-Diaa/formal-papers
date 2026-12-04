module

public import PaperLib.RingTheory.Groebner.MatrixMonomial
public import PaperLib.RingTheory.Groebner.MatrixPolynomial

/-!
# Canonical Monomial Basis, Monomial Submodules, and Monomial Support

This module formalizes the matrix monomial realization $\iota_R(m) = E_{i, j} \otimes w$
(`MatrixMonomial.toMatrixPoly`) of indices $m = (i, j, w) \in \mathcal{M}^{\nu \times \ell}$
(`NCMonomial ν ℓ g`) inside $R^{\nu \times \ell}\langle x, x^* \rangle$ (`MatrixNCPoly R ν ℓ g`)
over an arbitrary semiring $R$, the set of basis matrix monomials (`MatrixMonomial.monomialSet`)
and canonical free $R$-module basis (`MatrixMonomial.basis`), monomial characterizations of
homogeneity and disjointness of rank-one monomial spans, monomial submodules
(`MatrixNCPoly.IsMonomialSubspace`), and scalar monomial coefficients (`MatrixNCPoly.monomialCoeff`,
`MatrixNCPoly.monomialCoeffLinearMap`) together with finite monomial supports
(`MatrixNCPoly.monomialSupport`), basis coordinate representations, and monomial-span membership.

## Main declarations

- `PaperLib.MatrixMonomial.toMatrixPoly`, `PaperLib.MatrixMonomial.monomialSet`,
  `PaperLib.MatrixMonomial.basis`: matrix monomial realization $\iota_R(m) = E_{i, j} \otimes w$,
  the set $\mathcal{M}_R^{\nu \times \ell}$ of basis matrix monomials, and the canonical free
  $R$-module basis of `MatrixNCPoly R ν ℓ g`.
- `PaperLib.MatrixNCPoly.degree_toMatrixPoly`, `PaperLib.MatrixNCPoly.natDegree_toMatrixPoly`,
  `PaperLib.MatrixNCPoly.isHomogeneousOfDegree_iff_monomial`,
  `PaperLib.MatrixNCPoly.isHomogeneous_iff_monomial`,
  `PaperLib.MatrixNCPoly.disjoint_iff_coe_inter_eq_singleton_zero`,
  `PaperLib.MatrixNCPoly.span_singleton_toMatrixPoly_ne_bot`,
  `PaperLib.MatrixNCPoly.disjoint_span_singleton_toMatrixPoly_of_ne`: degrees of basis monomials,
  homogeneity via monomials, and disjointness of distinct monomial spans.
- `PaperLib.MatrixNCPoly.IsMonomialSubspace`,
  `PaperLib.MatrixNCPoly.isMonomialSubspace_iff_coeff_ne_zero`,
  `PaperLib.MatrixNCPoly.isMonomialSubspace_span_image`,
  `PaperLib.MatrixNCPoly.IsMonomialSubspace.eq_iff_toMatrixPoly_mem`,
  `PaperLib.MatrixNCPoly.isMonomialSubspace_bot`, `PaperLib.MatrixNCPoly.isMonomialSubspace_top`,
  `PaperLib.MatrixNCPoly.isMonomialSubspace_degreeLESubmodule`: monomial submodules, coefficient and
  extensionality characterizations, standard examples, and nontrivial positive/negative witnesses.
- `PaperLib.MatrixNCPoly.monomialCoeff`, `PaperLib.MatrixNCPoly.monomialCoeffLinearMap`,
  `PaperLib.MatrixNCPoly.monomialSupport`, `PaperLib.MatrixNCPoly.sum_monomialSupport`,
  `PaperLib.MatrixNCPoly.basis_repr_apply`, `PaperLib.MatrixNCPoly.basis_repr_support`,
  `PaperLib.MatrixNCPoly.degree_eq_sup_monomialSupport`,
  `PaperLib.MatrixNCPoly.natDegree_eq_sup_monomialSupport`,
  `PaperLib.MatrixNCPoly.mem_span_toMatrixPoly_iff`: monomial coefficient functionals, finite
  monomial support, canonical support expansion, basis coordinates, degree formulas, and monomial
  spans.
-/

public section

open scoped PaperLib.MonoidAlgebra PaperLib.FreeMonoid

namespace PaperLib

namespace MatrixMonomial

section Embedding

variable (R : Type*) [Semiring R] {ν ℓ g : ℕ}

/-- Matrix monomial realization $\iota_R(m) := E_{i, j} \otimes w \in
R^{\nu \times \ell}\langle x, x^* \rangle$ over a semiring $R$ of an index
$m = (i, j, w) \in \mathcal{M}^{\nu \times \ell}$. -/
noncomputable def toMatrixPoly (m : NCMonomial ν ℓ g) : MatrixNCPoly R ν ℓ g :=
  MatrixNCPoly.monomialMatrix (Matrix.single m.row m.col 1) m.word

/-- Definitional unfolding of `MatrixMonomial.toMatrixPoly`. -/
lemma toMatrixPoly_def (m : NCMonomial ν ℓ g) :
    m.toMatrixPoly R = MatrixNCPoly.monomialMatrix (Matrix.single m.row m.col 1) m.word := by rfl

/-- `m.toMatrixPoly R` is the single-entry matrix with `FreeStarPoly.monomial m.word 1` at
`(m.row, m.col)` and `0` elsewhere. -/
lemma toMatrixPoly_eq_single (m : NCMonomial ν ℓ g) :
    m.toMatrixPoly R = Matrix.single m.row m.col (FreeStarPoly.monomial m.word 1) := by
  ext i j
  simp only [toMatrixPoly_def, MatrixNCPoly.monomialMatrix_apply, Matrix.single_apply]
  by_cases h : m.row = i ∧ m.col = j <;> simp [h]

/-- The `(m.row, m.col)` entry of `m.toMatrixPoly R` is `FreeStarPoly.monomial m.word 1`. -/
@[simp, grind =] lemma toMatrixPoly_apply_self (m : NCMonomial ν ℓ g) :
    m.toMatrixPoly R m.row m.col = FreeStarPoly.monomial m.word 1 := by
  simp [toMatrixPoly_eq_single]

/-- Over a nontrivial semiring $R$, every basis matrix monomial $\iota_R(m)$ is nonzero. -/
lemma toMatrixPoly_ne_zero [Nontrivial R] (m : NCMonomial ν ℓ g) : m.toMatrixPoly R ≠ 0 := by
  intro h
  have h0 : m.toMatrixPoly R m.row m.col = 0 := congr_fun (congr_fun h m.row) m.col
  rw [toMatrixPoly_apply_self, FreeStarPoly.monomial_eq_zero_iff] at h0
  exact one_ne_zero h0

/-- Over any semiring $R$, the coefficient of $u$ at entry $(r, c)$ of `m.toMatrixPoly R` is $1$
if $m = (r, c, u)$ and $0$ otherwise. -/
lemma coeff_toMatrixPoly_apply (m : NCMonomial ν ℓ g) (r : Fin ν) (c : Fin ℓ)
    (u : FreeMonoid (FreeStarGen g)) :
    (m.toMatrixPoly R r c).coeff u = if m = ⟨r, c, u⟩ then 1 else 0 := by
  rw [toMatrixPoly_eq_single, Matrix.single_apply]
  by_cases hrc : m.row = r ∧ m.col = c
  · rcases hrc with ⟨hrow, hcol⟩
    simp [MatrixMonomial.ext_iff, hrow, hcol, FreeStarPoly.coeff_monomial]
  · have hne : m ≠ ⟨r, c, u⟩ := fun h ↦ hrc ⟨congr_arg row h, congr_arg col h⟩
    simp [hrc, hne]

/-- Over any semiring $R$, the coefficient of `m.word` at entry `(m.row, m.col)` of
`m.toMatrixPoly R` is $1$. -/
@[grind =] lemma coeff_toMatrixPoly_self (m : NCMonomial ν ℓ g) :
    (m.toMatrixPoly R m.row m.col).coeff m.word = 1 := by simp

/-- Over any semiring $R$, for $m \neq m'$, the coefficient of `m'.word` at entry
`(m'.row, m'.col)` of `m.toMatrixPoly R` is $0$. -/
lemma coeff_toMatrixPoly_of_ne {m m' : NCMonomial ν ℓ g} (h : m ≠ m') :
    (m.toMatrixPoly R m'.row m'.col).coeff m'.word = 0 := by
  simp [coeff_toMatrixPoly_apply, h]

/-- Over a nontrivial semiring $R$, `MatrixMonomial.toMatrixPoly R` is injective. -/
lemma toMatrixPoly_injective [Nontrivial R] :
    Function.Injective (toMatrixPoly R (ν := ν) (ℓ := ℓ) (g := g)) := by
  intro m₁ m₂ h
  by_contra hne
  have h1 : (m₁.toMatrixPoly R m₁.row m₁.col).coeff m₁.word =
      (m₂.toMatrixPoly R m₁.row m₁.col).coeff m₁.word := by rw [h]
  rw [coeff_toMatrixPoly_self, coeff_toMatrixPoly_of_ne R (Ne.symm hne)] at h1
  exact one_ne_zero h1

/-- Over a nontrivial semiring $R$, `m₁.toMatrixPoly R = m₂.toMatrixPoly R` iff `m₁ = m₂`. -/
@[simp, grind =] lemma toMatrixPoly_inj [Nontrivial R] {m₁ m₂ : NCMonomial ν ℓ g} :
    m₁.toMatrixPoly R = m₂.toMatrixPoly R ↔ m₁ = m₂ := (toMatrixPoly_injective R).eq_iff

/-- Left-action equivariance: $\iota_R(w \cdot m) = (1 \cdot w) \cdot \iota_R(m)$ for all
$w \in \langle x, x^* \rangle$ and $m \in \mathcal{M}^{\nu \times \ell}$. -/
lemma toMatrixPoly_smul (w : FreeMonoid (FreeStarGen g)) (m : NCMonomial ν ℓ g) :
    (w • m).toMatrixPoly R = FreeStarPoly.monomial w (1 : R) • m.toMatrixPoly R := by
  ext r s
  rw [MatrixNCPoly.ncPoly_smul_apply, toMatrixPoly_eq_single, toMatrixPoly_eq_single]
  simp only [row_smul, col_smul, word_smul, Matrix.single_apply]
  split_ifs <;> simp

end Embedding

section Basis

/-- The set $\mathcal{M}_R^{\nu \times \ell} := \iota_R(\mathcal{M}^{\nu \times \ell})$ of all
basis matrix monomials in $R^{\nu \times \ell}\langle x, x^* \rangle$. -/
noncomputable def monomialSet (R : Type*) [Semiring R] (ν ℓ g : ℕ) : Set (MatrixNCPoly R ν ℓ g) :=
  Set.range (toMatrixPoly R (ν := ν) (ℓ := ℓ) (g := g))

/-- `monomialSet R ν ℓ g` equals the range of `MatrixMonomial.toMatrixPoly R`. -/
lemma monomialSet_eq_range (R : Type*) [Semiring R] (ν ℓ g : ℕ) :
    monomialSet R ν ℓ g = Set.range (toMatrixPoly R (ν := ν) (ℓ := ℓ) (g := g)) := by rfl

/-- Membership in `monomialSet R ν ℓ g` holds iff the polynomial equals `m.toMatrixPoly R` for
some $m \in \mathcal{M}^{\nu \times \ell}$. -/
@[grind =] lemma mem_monomialSet_iff {R : Type*} [Semiring R] {ν ℓ g : ℕ}
    {p : MatrixNCPoly R ν ℓ g} :
    p ∈ monomialSet R ν ℓ g ↔ ∃ m : NCMonomial ν ℓ g, m.toMatrixPoly R = p := Iff.rfl

/-- Canonical free $R$-module basis of $R^{\nu \times \ell}\langle x, x^* \rangle$ indexed by
`NCMonomial ν ℓ g`, obtained by reindexing the matrix basis built from the word basis of
$R\langle x, x^* \rangle$ along `MatrixMonomial.equivProd`. -/
noncomputable def basis (R : Type*) [Semiring R] (ν ℓ g : ℕ) :
    Module.Basis (NCMonomial ν ℓ g) R (MatrixNCPoly R ν ℓ g) :=
  ((_root_.MonoidAlgebra.basis (FreeMonoid (FreeStarGen g)) R).matrix (Fin ν) (Fin ℓ)).reindex
    equivProd.symm

/-- Definitional unfolding of `MatrixMonomial.basis`. -/
lemma basis_def (R : Type*) [Semiring R] (ν ℓ g : ℕ) :
    basis R ν ℓ g =
      ((_root_.MonoidAlgebra.basis (FreeMonoid (FreeStarGen g)) R).matrix
        (Fin ν) (Fin ℓ)).reindex equivProd.symm := by rfl

/-- Applying `MatrixMonomial.basis R ν ℓ g` to $m$ yields `m.toMatrixPoly R`. -/
@[simp, grind =] lemma basis_apply (R : Type*) [Semiring R] {ν ℓ g : ℕ} (m : NCMonomial ν ℓ g) :
    basis R ν ℓ g m = m.toMatrixPoly R := by
  rw [basis_def, Module.Basis.reindex_apply, Equiv.symm_symm, equivProd_apply,
    Module.Basis.matrix_apply, _root_.MonoidAlgebra.basis_apply, toMatrixPoly_eq_single,
    FreeStarPoly.monomial_eq_single]

/-- The range of `MatrixMonomial.basis R ν ℓ g` is `MatrixMonomial.monomialSet R ν ℓ g`. -/
@[simp, grind =] lemma range_basis (R : Type*) [Semiring R] (ν ℓ g : ℕ) :
    Set.range (basis R ν ℓ g) = monomialSet R ν ℓ g := by ext p; simp [mem_monomialSet_iff]

end Basis

end MatrixMonomial

namespace MatrixNCPoly

section HomogeneityAndDisjointSpans

section General

variable {R : Type*} [Semiring R] {ν ℓ g : ℕ}

variable (R) in
/-- Over a nontrivial semiring $R$, $\deg(\iota_R(m)) = \deg(m)$. -/
@[simp, grind =] lemma degree_toMatrixPoly [Nontrivial R] (m : NCMonomial ν ℓ g) :
    (m.toMatrixPoly R).degree = m.degree := by
  rw [MatrixMonomial.toMatrixPoly_def, degree_monomialMatrix_single_one,
    MatrixMonomial.degree_eq_length]

variable (R) in
/-- Over a nontrivial semiring $R$, $\deg_{\mathbb{N}}(\iota_R(m)) = \deg(m)$. -/
@[simp, grind =] lemma natDegree_toMatrixPoly [Nontrivial R] (m : NCMonomial ν ℓ g) :
    (m.toMatrixPoly R).natDegree = m.degree := by
  rw [MatrixMonomial.toMatrixPoly_def, natDegree_monomialMatrix_single_one,
    MatrixMonomial.degree_eq_length]

/-- A matrix polynomial $p$ is homogeneous of degree $d \in \mathbb{N}$ if and only if every
$m = (i, j, w) \in \mathcal{M}^{\nu \times \ell}$ with $(p_{i, j})_w \neq 0$ satisfies
$\deg(m) = d$. -/
lemma isHomogeneousOfDegree_iff_monomial {p : MatrixNCPoly R ν ℓ g} {d : ℕ} :
    p.IsHomogeneousOfDegree d ↔
      ∀ m : NCMonomial ν ℓ g, (p m.row m.col).coeff m.word ≠ 0 → m.degree = d := by
  rw [isHomogeneousOfDegree_iff]
  refine ⟨fun h m hm ↦ ?_, fun h w hw ↦ ?_⟩
  · rw [MatrixMonomial.degree_eq_length]
    exact h m.word (mem_support_iff.mpr ⟨m.row, m.col, hm⟩)
  · rcases mem_support_iff.mp hw with ⟨i, j, hij⟩; simpa using h ⟨i, j, w⟩ hij

variable (R) in
/-- Every basis matrix monomial $\iota_R(m)$ is homogeneous of degree $\deg(m)$. -/
lemma isHomogeneousOfDegree_toMatrixPoly (m : NCMonomial ν ℓ g) :
    (m.toMatrixPoly R).IsHomogeneousOfDegree m.degree := by
  rw [MatrixMonomial.toMatrixPoly_def, MatrixMonomial.degree_eq_length]
  exact isHomogeneousOfDegree_monomialMatrix (Matrix.single m.row m.col 1) m.word

/-- A matrix polynomial $p$ is homogeneous if and only if all monomial indices appearing with
nonzero coefficient in $p$ have equal degree. -/
lemma isHomogeneous_iff_monomial {p : MatrixNCPoly R ν ℓ g} :
    p.IsHomogeneous ↔
      ∀ m₁ m₂ : NCMonomial ν ℓ g,
        (p m₁.row m₁.col).coeff m₁.word ≠ 0 →
        (p m₂.row m₂.col).coeff m₂.word ≠ 0 →
        m₁.degree = m₂.degree := by
  rw [isHomogeneous_iff]
  refine ⟨fun h m₁ m₂ hm₁ hm₂ ↦ ?_, fun h w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  · rw [MatrixMonomial.degree_eq_length, MatrixMonomial.degree_eq_length]
    exact h m₁.word (mem_support_iff.mpr ⟨m₁.row, m₁.col, hm₁⟩)
      m₂.word (mem_support_iff.mpr ⟨m₂.row, m₂.col, hm₂⟩)
  · rcases mem_support_iff.mp hw₁ with ⟨i₁, j₁, h₁⟩
    rcases mem_support_iff.mp hw₂ with ⟨i₂, j₂, h₂⟩
    simpa using h ⟨i₁, j₁, w₁⟩ ⟨i₂, j₂, w₂⟩ h₁ h₂

variable (R) in
/-- Every basis matrix monomial $\iota_R(m)$ is homogeneous. -/
lemma isHomogeneous_toMatrixPoly (m : NCMonomial ν ℓ g) :
    (m.toMatrixPoly R).IsHomogeneous := by
  rw [MatrixMonomial.toMatrixPoly_def]
  exact isHomogeneous_monomialMatrix (Matrix.single m.row m.col 1) m.word

/-- Submodules $U, V \subseteq R^{\nu \times \ell}\langle x, x^* \rangle$ are disjoint in the
submodule lattice ($U \sqcap V = \bot$) if and only if $U \cap V = \{0\}$. -/
lemma disjoint_iff_coe_inter_eq_singleton_zero (U V : Submodule R (MatrixNCPoly R ν ℓ g)) :
    Disjoint U V ↔
      (U : Set (MatrixNCPoly R ν ℓ g)) ∩ (V : Set (MatrixNCPoly R ν ℓ g)) = {0} := by
  rw [Submodule.disjoint_def, Set.ext_iff]
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
  refine ⟨fun h x ↦ ⟨fun ⟨hxU, hxV⟩ ↦ h x hxU hxV, ?_⟩, fun h x hxU hxV ↦ (h x).mp ⟨hxU, hxV⟩⟩
  rintro rfl; exact ⟨U.zero_mem, V.zero_mem⟩

variable (R) in
/-- Over a nontrivial semiring $R$, $\mathrm{Span}_R\{\iota_R(m)\} \neq \bot$ for every
$m \in \mathcal{M}^{\nu \times \ell}$. -/
lemma span_singleton_toMatrixPoly_ne_bot [Nontrivial R] (m : NCMonomial ν ℓ g) :
    Submodule.span R {m.toMatrixPoly R} ≠ ⊥ := by
  intro h
  have hm : m.toMatrixPoly R ∈ (⊥ : Submodule R (MatrixNCPoly R ν ℓ g)) :=
    h ▸ Submodule.subset_span (Set.mem_singleton _)
  rw [Submodule.mem_bot] at hm; exact m.toMatrixPoly_ne_zero R hm

variable (R) in
/-- Over any semiring $R$, distinct monomial indices $m_1 \neq m_2$ span disjoint $R$-submodules. -/
lemma disjoint_span_singleton_toMatrixPoly_of_ne {m₁ m₂ : NCMonomial ν ℓ g} (h : m₁ ≠ m₂) :
    Disjoint (Submodule.span R {m₁.toMatrixPoly R}) (Submodule.span R {m₂.toMatrixPoly R}) := by
  rw [Submodule.disjoint_def]
  intro p hp₁ hp₂
  rw [Submodule.mem_span_singleton] at hp₁ hp₂
  rcases hp₁ with ⟨c₁, rfl⟩
  rcases hp₂ with ⟨c₂, heq⟩
  have hrepr := congr_arg (fun q ↦ (MatrixMonomial.basis R ν ℓ g).repr q m₁) heq
  simp only [map_smul, ← MatrixMonomial.basis_apply, Module.Basis.repr_self, smul_eq_mul,
    Finsupp.smul_single, mul_one, Finsupp.single_eq_same] at hrepr
  rw [Finsupp.single_apply, ite_eq_right_iff.mpr fun hm ↦ absurd hm.symm h] at hrepr
  rw [← hrepr, zero_smul]

end General

section DisjointWitnesses

variable (R : Type*) [Semiring R]

/-- Over any semiring $R$, the off-diagonal monomial spans of $E_{0, 1} \otimes x_0$ and
$E_{1, 0} \otimes x_1$ in $R^{2 \times 2}\langle x, x^* \rangle$ ($g = 2$) are disjoint. -/
lemma disjoint_span_offDiag_monomials :
    Disjoint
      (Submodule.span R {(⟨0, 1, FreeStarGen.wordX 0⟩ : NCMonomial 2 2 2).toMatrixPoly R})
      (Submodule.span R {(⟨1, 0, FreeStarGen.wordX 1⟩ : NCMonomial 2 2 2).toMatrixPoly R}) := by
  refine disjoint_span_singleton_toMatrixPoly_of_ne R fun h ↦ ?_
  have hrow := congr_arg MatrixMonomial.row h; simp at hrow

/-- Over a nontrivial semiring $R$, the full module `⊤` of `MatrixNCPoly R 2 2 2` is not disjoint
from itself. -/
lemma not_disjoint_top_self [Nontrivial R] :
    ¬ Disjoint (⊤ : Submodule R (MatrixNCPoly R 2 2 2)) ⊤ := by
  rw [disjoint_self]
  intro h
  have hmem : (1 : MatrixNCPoly R 2 2 2) ∈ (⊤ : Submodule R (MatrixNCPoly R 2 2 2)) := trivial
  rw [h, Submodule.mem_bot] at hmem; exact one_ne_zero hmem

end DisjointWitnesses

/-- Concrete witness over $\mathbb{Z}$: the off-diagonal monomial spans of $E_{0, 1} \otimes x_0$
and $E_{1, 0} \otimes x_1$ in `MatrixNCPoly ℤ 2 2 2` are disjoint. -/
lemma disjoint_span_int_offDiag_monomials :
    Disjoint
      (Submodule.span ℤ {(⟨0, 1, FreeStarGen.wordX 0⟩ : NCMonomial 2 2 2).toMatrixPoly ℤ})
      (Submodule.span ℤ {(⟨1, 0, FreeStarGen.wordX 1⟩ : NCMonomial 2 2 2).toMatrixPoly ℤ}) :=
  disjoint_span_offDiag_monomials ℤ

/-- Concrete witness over $\mathbb{Z}$: `⊤ : Submodule ℤ (MatrixNCPoly ℤ 2 2 2)` is not disjoint
from itself. -/
lemma not_disjoint_int_top_self : ¬ Disjoint (⊤ : Submodule ℤ (MatrixNCPoly ℤ 2 2 2)) ⊤ :=
  not_disjoint_top_self ℤ

end HomogeneityAndDisjointSpans

section MonomialSubspaces

section General

variable {R : Type*} [Semiring R] {ν ℓ g : ℕ}

/-- Entrywise-word expansion of $p \in R^{\nu \times \ell}\langle x, x^* \rangle$:
$p = \sum_{w \in \mathrm{supp}(p)} \sum_{i \in I_\nu} \sum_{j \in I_\ell}
(p_{i, j})_w \, (E_{i, j} \otimes w)$. -/
lemma sum_support_sum_toMatrixPoly (p : MatrixNCPoly R ν ℓ g) :
    (∑ w ∈ p.support, ∑ i : Fin ν, ∑ j : Fin ℓ,
      (p i j).coeff w • (⟨i, j, w⟩ : NCMonomial ν ℓ g).toMatrixPoly R) = p := by
  conv_rhs => rw [← sum_support_monomialMatrix_coeffMatrix p]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  ext r s
  simp only [Matrix.sum_apply, Matrix.smul_apply, MatrixMonomial.toMatrixPoly_eq_single,
    Matrix.single_apply, monomialMatrix_apply, coeffMatrix_apply]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single s]
    · simp
    · intro j _ hjs; simp [hjs]
    · intro hs; exact (hs (Finset.mem_univ s)).elim
  · intro i _ hir; exact Finset.sum_eq_zero fun j _ ↦ by simp [hir]
  · intro hr; exact (hr (Finset.mem_univ r)).elim

/-- An $R$-submodule $\mathfrak{C} \subseteq R^{\nu \times \ell}\langle x, x^* \rangle$ is a
*monomial submodule* (or *monomial subspace*) if
$\mathrm{Span}_R(\mathfrak{C} \cap \mathcal{M}_R^{\nu \times \ell}) = \mathfrak{C}$. -/
def IsMonomialSubspace (C : Submodule R (MatrixNCPoly R ν ℓ g)) : Prop :=
  Submodule.span R ((C : Set (MatrixNCPoly R ν ℓ g)) ∩ MatrixMonomial.monomialSet R ν ℓ g) = C

/-- Definitional unfolding of `MatrixNCPoly.IsMonomialSubspace`. -/
lemma isMonomialSubspace_def (C : Submodule R (MatrixNCPoly R ν ℓ g)) :
    IsMonomialSubspace C =
      (Submodule.span R
        ((C : Set (MatrixNCPoly R ν ℓ g)) ∩ MatrixMonomial.monomialSet R ν ℓ g) = C) := by rfl

/-- Logical characterization of `MatrixNCPoly.IsMonomialSubspace`. -/
@[grind =] lemma isMonomialSubspace_iff {C : Submodule R (MatrixNCPoly R ν ℓ g)} :
    IsMonomialSubspace C ↔
      Submodule.span R ((C : Set (MatrixNCPoly R ν ℓ g)) ∩ MatrixMonomial.monomialSet R ν ℓ g) =
        C := Iff.rfl

/-- For any $S \subseteq \mathcal{M}^{\nu \times \ell}$, if $p \in \mathrm{Span}_R(\iota_R(S))$
satisfies $(p_{i, j})_w \neq 0$ at $m = (i, j, w)$, then $m \in S$. -/
lemma mem_of_mem_span_image_toMatrixPoly {S : Set (NCMonomial ν ℓ g)}
    {p : MatrixNCPoly R ν ℓ g} (hp : p ∈ Submodule.span R (MatrixMonomial.toMatrixPoly R '' S))
    {m : NCMonomial ν ℓ g} (hm : (p m.row m.col).coeff m.word ≠ 0) : m ∈ S := by
  refine Submodule.span_induction (p := fun q _ ↦
    ∀ m : NCMonomial ν ℓ g, (q m.row m.col).coeff m.word ≠ 0 → m ∈ S) ?_ ?_ ?_ ?_ hp m hm
  · rintro _ ⟨m₀, hm₀, rfl⟩ m' hm'
    by_cases h : m₀ = m'
    · exact h ▸ hm₀
    · exact (hm' (MatrixMonomial.coeff_toMatrixPoly_of_ne R h)).elim
  · intro m' hm'; simp at hm'
  · intro x y _ _ hx hy m' hm'
    rw [Matrix.add_apply, _root_.MonoidAlgebra.coeff_add, Finsupp.add_apply] at hm'
    by_cases hxm : (x m'.row m'.col).coeff m'.word = 0
    · exact hy m' (by rwa [hxm, zero_add] at hm')
    · exact hx m' hxm
  · intro r x _ hx m' hm'
    rw [Matrix.smul_apply, _root_.MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at hm'
    exact hx m' (right_ne_zero_of_mul hm')

/-- Coefficient criterion for monomial submodules: $\mathfrak{C}$ is a monomial submodule iff for
every $p \in \mathfrak{C}$ and $m = (i, j, w) \in \mathcal{M}^{\nu \times \ell}$,
$(p_{i, j})_w \neq 0 \implies \iota_R(m) \in \mathfrak{C}$. -/
lemma isMonomialSubspace_iff_coeff_ne_zero {C : Submodule R (MatrixNCPoly R ν ℓ g)} :
    IsMonomialSubspace C ↔
      ∀ p ∈ C, ∀ m : NCMonomial ν ℓ g,
        (p m.row m.col).coeff m.word ≠ 0 → m.toMatrixPoly R ∈ C := by
  have hSet : (C : Set (MatrixNCPoly R ν ℓ g)) ∩ MatrixMonomial.monomialSet R ν ℓ g =
      MatrixMonomial.toMatrixPoly R '' {m : NCMonomial ν ℓ g | m.toMatrixPoly R ∈ C} := by
    ext q
    simp only [Set.mem_inter_iff, SetLike.mem_coe, MatrixMonomial.mem_monomialSet_iff,
      Set.mem_image]
    exact ⟨by rintro ⟨hq, m, rfl⟩; exact ⟨m, hq, rfl⟩,
      by rintro ⟨m, hm, rfl⟩; exact ⟨hm, m, rfl⟩⟩
  refine ⟨fun hC p hp m hm ↦ ?_, fun h ↦ ?_⟩
  · rw [← hC, hSet] at hp; exact mem_of_mem_span_image_toMatrixPoly hp hm
  · refine le_antisymm (Submodule.span_le.mpr Set.inter_subset_left) fun p hp ↦ ?_
    rw [← sum_support_sum_toMatrixPoly p]
    refine Submodule.sum_mem _ fun w _ ↦ Submodule.sum_mem _ fun i _ ↦
      Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hcoeff : (p i j).coeff w = 0
    · simp [hcoeff]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨h p hp ⟨i, j, w⟩ hcoeff, MatrixMonomial.mem_monomialSet_iff.mpr ⟨⟨i, j, w⟩, rfl⟩⟩)

/-- In a monomial submodule $\mathfrak{C}$, every monomial index with nonzero coefficient in
$p \in \mathfrak{C}$ has realization $\iota_R(m) \in \mathfrak{C}$. -/
lemma IsMonomialSubspace.toMatrixPoly_mem_of_coeff_ne_zero
    {C : Submodule R (MatrixNCPoly R ν ℓ g)} (hC : IsMonomialSubspace C)
    {p : MatrixNCPoly R ν ℓ g} (hp : p ∈ C) {m : NCMonomial ν ℓ g}
    (hm : (p m.row m.col).coeff m.word ≠ 0) : m.toMatrixPoly R ∈ C :=
  isMonomialSubspace_iff_coeff_ne_zero.mp hC p hp m hm

variable (R) in
/-- Over a nontrivial semiring $R$, $\iota_R(m) \in \mathrm{Span}_R(\iota_R(S))$ iff $m \in S$. -/
@[simp, grind =] lemma toMatrixPoly_mem_span_image_iff [Nontrivial R]
    {S : Set (NCMonomial ν ℓ g)} {m : NCMonomial ν ℓ g} :
    m.toMatrixPoly R ∈ Submodule.span R (MatrixMonomial.toMatrixPoly R '' S) ↔ m ∈ S :=
  ⟨fun hm ↦ mem_of_mem_span_image_toMatrixPoly hm (by simp),
    fun hm ↦ Submodule.subset_span ⟨m, hm, rfl⟩⟩

variable (R) in
/-- Over any semiring $R$, $\mathrm{Span}_R(\iota_R(S))$ is a monomial submodule for every
$S \subseteq \mathcal{M}^{\nu \times \ell}$. -/
lemma isMonomialSubspace_span_image (S : Set (NCMonomial ν ℓ g)) :
    IsMonomialSubspace (Submodule.span R (MatrixMonomial.toMatrixPoly R '' S)) :=
  isMonomialSubspace_iff_coeff_ne_zero.mpr fun _ hp m hm ↦
    Submodule.subset_span ⟨m, mem_of_mem_span_image_toMatrixPoly hp hm, rfl⟩

/-- Two monomial submodules over any semiring $R$ are equal if and only if they contain the same
basis matrix monomials $\iota_R(m)$. -/
lemma IsMonomialSubspace.eq_iff_toMatrixPoly_mem
    {C₁ C₂ : Submodule R (MatrixNCPoly R ν ℓ g)}
    (h₁ : IsMonomialSubspace C₁) (h₂ : IsMonomialSubspace C₂) :
    C₁ = C₂ ↔ ∀ m : NCMonomial ν ℓ g, m.toMatrixPoly R ∈ C₁ ↔ m.toMatrixPoly R ∈ C₂ := by
  refine ⟨fun h m ↦ by rw [h], fun h ↦ ?_⟩
  rw [← h₁, ← h₂]; congr 1; ext p
  simp only [Set.mem_inter_iff, SetLike.mem_coe, MatrixMonomial.mem_monomialSet_iff]
  exact ⟨by rintro ⟨hp, m, rfl⟩; exact ⟨(h m).mp hp, m, rfl⟩,
    by rintro ⟨hp, m, rfl⟩; exact ⟨(h m).mpr hp, m, rfl⟩⟩

variable (R ν ℓ g) in
/-- The zero submodule `⊥` is a monomial submodule. -/
lemma isMonomialSubspace_bot :
    IsMonomialSubspace (⊥ : Submodule R (MatrixNCPoly R ν ℓ g)) := by
  rw [isMonomialSubspace_iff_coeff_ne_zero]
  intro p hp m hm; rw [Submodule.mem_bot] at hp; simp [hp] at hm

variable (R ν ℓ g) in
/-- The full module `⊤` is a monomial submodule. -/
lemma isMonomialSubspace_top :
    IsMonomialSubspace (⊤ : Submodule R (MatrixNCPoly R ν ℓ g)) :=
  isMonomialSubspace_iff_coeff_ne_zero.mpr fun _ _ _ _ ↦ trivial

variable (R ν ℓ g) in
/-- For every $d \in \mathbb{N}$, the degree-bounded submodule `degreeLESubmodule R ν ℓ g d` is a
monomial submodule. -/
lemma isMonomialSubspace_degreeLESubmodule (d : ℕ) :
    IsMonomialSubspace (degreeLESubmodule R ν ℓ g d) := by
  rw [isMonomialSubspace_iff_coeff_ne_zero]
  intro p hp m hm
  rw [mem_degreeLESubmodule, degree_le_iff] at hp ⊢
  have hmd : m.word.toList.length ≤ d := hp m.word (mem_support_iff.mpr ⟨m.row, m.col, hm⟩)
  intro u hu; rw [MatrixMonomial.toMatrixPoly_def] at hu
  by_cases hE : Matrix.single m.row m.col (1 : R) = 0
  · rw [hE, monomialMatrix_zero_left, support_zero] at hu; exact (Finset.notMem_empty u hu).elim
  · rw [support_monomialMatrix_of_ne_zero hE, Finset.mem_singleton] at hu; exact hu ▸ hmd

end General

section SubspaceWitnesses

variable (R : Type*) [Semiring R]

/-- Over a nontrivial semiring $R$, $R^{2 \times 2}\langle x, x^* \rangle_{\le 1}$ ($g = 2$) is
nonzero. -/
lemma degreeLESubmodule_one_ne_bot [Nontrivial R] :
    degreeLESubmodule R 2 2 2 1 ≠ ⊥ := by
  intro h
  have hmem : (⟨0, 1, FreeStarGen.wordX 0⟩ : NCMonomial 2 2 2).toMatrixPoly R ∈
      degreeLESubmodule R 2 2 2 1 := by simp
  rw [h, Submodule.mem_bot] at hmem
  exact MatrixMonomial.toMatrixPoly_ne_zero R _ hmem

/-- Over a nontrivial semiring $R$, $R^{2 \times 2}\langle x, x^* \rangle_{\le 1}$ ($g = 2$) is
proper. -/
lemma degreeLESubmodule_one_ne_top [Nontrivial R] :
    degreeLESubmodule R 2 2 2 1 ≠ ⊤ := by
  intro h
  have hmem :
      (⟨0, 1, FreeStarGen.wordX 0 * FreeStarGen.wordX 1⟩ : NCMonomial 2 2 2).toMatrixPoly R ∈
        (⊤ : Submodule R (MatrixNCPoly R 2 2 2)) := trivial
  rw [← h, mem_degreeLESubmodule, degree_toMatrixPoly, Nat.cast_le] at hmem; simp at hmem

/-- Non-vacuity witness: $R^{2 \times 2}\langle x, x^* \rangle_{\le 1}$ ($g = 2$) is a monomial
submodule over any semiring $R$. -/
lemma isMonomialSubspace_degreeLESubmodule_two_one :
    IsMonomialSubspace (degreeLESubmodule R 2 2 2 1) :=
  isMonomialSubspace_degreeLESubmodule R 2 2 2 1

/-- Non-tautology witness: over a nontrivial semiring $R$,
$\mathrm{Span}_R\{E_{0, 1} \otimes x_0 + E_{1, 0} \otimes x_1\}$ in
$R^{2 \times 2}\langle x, x^* \rangle$ ($g = 2$) is not a monomial submodule. -/
lemma not_isMonomialSubspace_span_offDiag_add [Nontrivial R] :
    ¬ IsMonomialSubspace (Submodule.span R
      {(⟨0, 1, FreeStarGen.wordX 0⟩ : NCMonomial 2 2 2).toMatrixPoly R +
        (⟨1, 0, FreeStarGen.wordX 1⟩ : NCMonomial 2 2 2).toMatrixPoly R}) := by
  let m₀ : NCMonomial 2 2 2 := ⟨0, 1, FreeStarGen.wordX 0⟩
  let m₁ : NCMonomial 2 2 2 := ⟨1, 0, FreeStarGen.wordX 1⟩
  let p : MatrixNCPoly R 2 2 2 := m₀.toMatrixPoly R + m₁.toMatrixPoly R
  rw [isMonomialSubspace_iff_coeff_ne_zero]
  intro h
  have hp_mem : p ∈ Submodule.span R {p} := Submodule.subset_span (Set.mem_singleton p)
  have hne : m₀ ≠ m₁ := fun hEq ↦ by
    have hr := congr_arg MatrixMonomial.row hEq; simp [m₀, m₁] at hr
  have hcoeff₀ : (p m₀.row m₀.col).coeff m₀.word ≠ 0 := by
    simp [p, Matrix.add_apply, MatrixMonomial.coeff_toMatrixPoly_of_ne R hne.symm]
  rcases Submodule.mem_span_singleton.mp (h p hp_mem m₀ hcoeff₀) with ⟨r, hr⟩
  have h1 : ((r • p) m₁.row m₁.col).coeff m₁.word =
      (m₀.toMatrixPoly R m₁.row m₁.col).coeff m₁.word := by rw [hr]
  have h0 : ((r • p) m₀.row m₀.col).coeff m₀.word =
      (m₀.toMatrixPoly R m₀.row m₀.col).coeff m₀.word := by rw [hr]
  simp only [p, Matrix.smul_apply, Matrix.add_apply, _root_.MonoidAlgebra.coeff_smul,
    _root_.MonoidAlgebra.coeff_add, Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul,
    MatrixMonomial.coeff_toMatrixPoly_self, MatrixMonomial.coeff_toMatrixPoly_of_ne R hne,
    MatrixMonomial.coeff_toMatrixPoly_of_ne R hne.symm, add_zero, zero_add, mul_one] at h1 h0
  exact one_ne_zero (h0.symm.trans h1)

/-- Over a nontrivial semiring $R$, there exists an $R$-submodule of `MatrixNCPoly R 2 2 2` that
is not a monomial submodule. -/
lemma exists_not_isMonomialSubspace [Nontrivial R] :
    ∃ C : Submodule R (MatrixNCPoly R 2 2 2), ¬ IsMonomialSubspace C :=
  ⟨_, not_isMonomialSubspace_span_offDiag_add R⟩

end SubspaceWitnesses

/-- Concrete witness over $\mathbb{Z}$: `degreeLESubmodule ℤ 2 2 2 1` is nonzero. -/
lemma int_degreeLESubmodule_one_ne_bot : degreeLESubmodule ℤ 2 2 2 1 ≠ ⊥ :=
  degreeLESubmodule_one_ne_bot ℤ

/-- Concrete witness over $\mathbb{Z}$: `degreeLESubmodule ℤ 2 2 2 1` is proper. -/
lemma int_degreeLESubmodule_one_ne_top : degreeLESubmodule ℤ 2 2 2 1 ≠ ⊤ :=
  degreeLESubmodule_one_ne_top ℤ

/-- Concrete witness over $\mathbb{Z}$: `degreeLESubmodule ℤ 2 2 2 1` is a monomial submodule. -/
lemma isMonomialSubspace_int_degreeLESubmodule_two_one :
    IsMonomialSubspace (degreeLESubmodule ℤ 2 2 2 1) :=
  isMonomialSubspace_degreeLESubmodule_two_one ℤ

/-- Concrete witness over $\mathbb{Z}$: the cyclic $\mathbb{Z}$-submodule spanned by
$E_{0, 1} \otimes x_0 + E_{1, 0} \otimes x_1$ in `MatrixNCPoly ℤ 2 2 2` is not a monomial
submodule. -/
lemma not_isMonomialSubspace_int_span_offDiag_add :
    ¬ IsMonomialSubspace (Submodule.span ℤ
      {(⟨0, 1, FreeStarGen.wordX 0⟩ : NCMonomial 2 2 2).toMatrixPoly ℤ +
        (⟨1, 0, FreeStarGen.wordX 1⟩ : NCMonomial 2 2 2).toMatrixPoly ℤ}) :=
  not_isMonomialSubspace_span_offDiag_add ℤ

/-- Concrete witness over $\mathbb{Z}$: there exists a $\mathbb{Z}$-submodule of
`MatrixNCPoly ℤ 2 2 2` that is not a monomial submodule. -/
lemma exists_int_not_isMonomialSubspace :
    ∃ C : Submodule ℤ (MatrixNCPoly ℤ 2 2 2), ¬ IsMonomialSubspace C :=
  exists_not_isMonomialSubspace ℤ

end MonomialSubspaces

section MonomialSupport

section Semiring

variable {R : Type*} [Semiring R] {ν ℓ g : ℕ}

/-- The monomial coefficient $p_m := (p_{i, j})_w \in R$ of $m = (i, j, w) \in
\mathcal{M}^{\nu \times \ell}$ in $p \in R^{\nu \times \ell}\langle x, x^* \rangle$. -/
def monomialCoeff (p : MatrixNCPoly R ν ℓ g) (m : NCMonomial ν ℓ g) : R :=
  (p m.row m.col).coeff m.word

/-- Evaluation of `MatrixNCPoly.monomialCoeff` at $m = (i, j, w)$. -/
@[grind =] lemma monomialCoeff_apply (p : MatrixNCPoly R ν ℓ g) (m : NCMonomial ν ℓ g) :
    p.monomialCoeff m = (p m.row m.col).coeff m.word := by rfl

/-- Every monomial coefficient of $0$ is $0$. -/
@[simp, grind =] lemma monomialCoeff_zero (m : NCMonomial ν ℓ g) :
    (0 : MatrixNCPoly R ν ℓ g).monomialCoeff m = 0 := by simp [monomialCoeff_apply]

/-- `monomialCoeff` is additive in the polynomial argument. -/
@[simp, grind =] lemma monomialCoeff_add (p q : MatrixNCPoly R ν ℓ g) (m : NCMonomial ν ℓ g) :
    (p + q).monomialCoeff m = p.monomialCoeff m + q.monomialCoeff m := by
  simp [monomialCoeff_apply]

/-- `monomialCoeff` commutes with left $R$-scalar multiplication. -/
@[simp, grind =] lemma monomialCoeff_smul (c : R) (p : MatrixNCPoly R ν ℓ g)
    (m : NCMonomial ν ℓ g) : (c • p).monomialCoeff m = c * p.monomialCoeff m := by
  simp [monomialCoeff_apply]

/-- `monomialCoeff` preserves finite sums. -/
@[grind =] lemma monomialCoeff_sum {ι : Type*} (s : Finset ι) (f : ι → MatrixNCPoly R ν ℓ g)
    (m : NCMonomial ν ℓ g) :
    (∑ i ∈ s, f i).monomialCoeff m = ∑ i ∈ s, (f i).monomialCoeff m := by
  simp [monomialCoeff_apply, Matrix.sum_apply, _root_.MonoidAlgebra.coeff_sum]

variable (R) in
/-- Monomial-coefficient extraction $p \mapsto p_m$ bundled as an $R$-linear functional
$R^{\nu \times \ell}\langle x, x^* \rangle \to R$. -/
def monomialCoeffLinearMap (m : NCMonomial ν ℓ g) : MatrixNCPoly R ν ℓ g →ₗ[R] R where
  toFun p := p.monomialCoeff m
  map_add' p q := monomialCoeff_add p q m
  map_smul' c p := monomialCoeff_smul c p m

variable (R) in
/-- Definitional unfolding of `MatrixNCPoly.monomialCoeffLinearMap`. -/
lemma monomialCoeffLinearMap_def (m : NCMonomial ν ℓ g) :
    monomialCoeffLinearMap R m =
      { toFun := fun p ↦ p.monomialCoeff m
        map_add' := fun p q ↦ monomialCoeff_add p q m
        map_smul' := fun c p ↦ monomialCoeff_smul c p m } := by rfl

/-- Applying `monomialCoeffLinearMap R m` to $p$ yields `p.monomialCoeff m`. -/
@[simp, grind =] lemma monomialCoeffLinearMap_apply (m : NCMonomial ν ℓ g)
    (p : MatrixNCPoly R ν ℓ g) : monomialCoeffLinearMap R m p = p.monomialCoeff m := by rfl

/-- Two matrix polynomials are equal when all their monomial coefficients coincide. -/
lemma ext_monomialCoeff {p q : MatrixNCPoly R ν ℓ g}
    (h : ∀ m : NCMonomial ν ℓ g, p.monomialCoeff m = q.monomialCoeff m) : p = q := by
  ext i j w; exact h ⟨i, j, w⟩

/-- Extensionality equivalence: $p = q$ iff $p_m = q_m$ for every
$m \in \mathcal{M}^{\nu \times \ell}$. -/
lemma ext_monomialCoeff_iff {p q : MatrixNCPoly R ν ℓ g} :
    p = q ↔ ∀ m : NCMonomial ν ℓ g, p.monomialCoeff m = q.monomialCoeff m :=
  ⟨fun h m ↦ by rw [h], ext_monomialCoeff⟩

variable (R) in
/-- Kronecker delta formula: $(\iota_R(m))_{m'} = 1$ if $m = m'$ and $0$ otherwise. -/
lemma monomialCoeff_toMatrixPoly (m m' : NCMonomial ν ℓ g) :
    (m.toMatrixPoly R).monomialCoeff m' = if m = m' then 1 else 0 :=
  MatrixMonomial.coeff_toMatrixPoly_apply R m m'.row m'.col m'.word

variable (R) in
/-- For every $m \in \mathcal{M}^{\nu \times \ell}$, $(\iota_R(m))_m = 1$. -/
@[grind =] lemma monomialCoeff_toMatrixPoly_self (m : NCMonomial ν ℓ g) :
    (m.toMatrixPoly R).monomialCoeff m = 1 := MatrixMonomial.coeff_toMatrixPoly_self R m

variable (R) in
/-- For distinct $m \neq m'$ in $\mathcal{M}^{\nu \times \ell}$, $(\iota_R(m))_{m'} = 0$. -/
lemma monomialCoeff_toMatrixPoly_of_ne {m m' : NCMonomial ν ℓ g} (h : m ≠ m') :
    (m.toMatrixPoly R).monomialCoeff m' = 0 := MatrixMonomial.coeff_toMatrixPoly_of_ne R h

/-- The finite monomial support $\mathrm{supp}_{\mathcal{M}}(p) \subseteq
\mathcal{M}^{\nu \times \ell}$ of $p \in R^{\nu \times \ell}\langle x, x^* \rangle$, defined as
the disjoint union over $(i, j) \in I_\nu \times I_\ell$ of $\{(i, j, w) \mid w \in
\mathrm{supp}(p_{i, j})\}$. -/
def monomialSupport (p : MatrixNCPoly R ν ℓ g) : Finset (NCMonomial ν ℓ g) :=
  Finset.univ.biUnion fun i : Fin ν ↦
    Finset.univ.biUnion fun j : Fin ℓ ↦
      (p i j).coeff.support.map ⟨fun w ↦ ⟨i, j, w⟩, fun _ _ h ↦ by injection h⟩

/-- Definitional unfolding of `MatrixNCPoly.monomialSupport`. -/
lemma monomialSupport_def (p : MatrixNCPoly R ν ℓ g) :
    p.monomialSupport =
      Finset.univ.biUnion fun i : Fin ν ↦
        Finset.univ.biUnion fun j : Fin ℓ ↦
          (p i j).coeff.support.map ⟨fun w ↦ ⟨i, j, w⟩, fun _ _ h ↦ by injection h⟩ := by rfl

/-- Membership in `p.monomialSupport` holds iff `(p m.row m.col).coeff m.word ≠ 0`. -/
@[simp, grind =] lemma mem_monomialSupport_iff {p : MatrixNCPoly R ν ℓ g}
    {m : NCMonomial ν ℓ g} :
    m ∈ p.monomialSupport ↔ (p m.row m.col).coeff m.word ≠ 0 := by
  rcases m with ⟨i, j, w⟩
  simp only [monomialSupport_def, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
    Finsupp.mem_support_iff]
  exact ⟨fun ⟨_, _, _, hu, h⟩ ↦ by cases h; exact hu, fun hw ↦ ⟨i, j, w, hw, rfl⟩⟩

/-- Membership in `p.monomialSupport` holds iff `p.monomialCoeff m ≠ 0`. -/
lemma mem_monomialSupport_iff_monomialCoeff {p : MatrixNCPoly R ν ℓ g} {m : NCMonomial ν ℓ g} :
    m ∈ p.monomialSupport ↔ p.monomialCoeff m ≠ 0 := mem_monomialSupport_iff

/-- The monomial support of $0$ is empty. -/
@[simp, grind =] lemma monomialSupport_zero :
    (0 : MatrixNCPoly R ν ℓ g).monomialSupport = ∅ := by ext m; simp

/-- The monomial support of $p$ is empty if and only if $p = 0$. -/
@[simp, grind =] lemma monomialSupport_eq_empty_iff {p : MatrixNCPoly R ν ℓ g} :
    p.monomialSupport = ∅ ↔ p = 0 := by
  rw [Finset.eq_empty_iff_forall_notMem]
  simp_rw [mem_monomialSupport_iff_monomialCoeff, not_not]
  exact ⟨fun h ↦ ext_monomialCoeff fun m ↦ by rw [h m, monomialCoeff_zero], fun h m ↦ by simp [h]⟩

/-- The monomial support of $p$ is nonempty if and only if $p \neq 0$. -/
@[simp, grind =] lemma monomialSupport_nonempty_iff {p : MatrixNCPoly R ν ℓ g} :
    p.monomialSupport.Nonempty ↔ p ≠ 0 := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, monomialSupport_eq_empty_iff]

variable (R) in
/-- Over a nontrivial semiring $R$, $\mathrm{supp}_{\mathcal{M}}(\iota_R(m)) = \{m\}$. -/
@[simp, grind =] lemma monomialSupport_toMatrixPoly [Nontrivial R] (m : NCMonomial ν ℓ g) :
    (m.toMatrixPoly R).monomialSupport = {m} := by
  ext m'
  rw [mem_monomialSupport_iff_monomialCoeff, monomialCoeff_toMatrixPoly, Finset.mem_singleton]
  split_ifs with h
  · simp [h.symm]
  · simp [Ne.symm h]

/-- $\mathrm{supp}_{\mathcal{M}}(p + q) \subseteq \mathrm{supp}_{\mathcal{M}}(p) \cup
\mathrm{supp}_{\mathcal{M}}(q)$. -/
lemma monomialSupport_add_subset (p q : MatrixNCPoly R ν ℓ g) :
    (p + q).monomialSupport ⊆ p.monomialSupport ∪ q.monomialSupport := by
  intro m hm
  rw [Finset.mem_union, mem_monomialSupport_iff_monomialCoeff,
    mem_monomialSupport_iff_monomialCoeff]
  rw [mem_monomialSupport_iff_monomialCoeff, monomialCoeff_add] at hm
  by_contra! h; exact hm (by rw [h.1, h.2, add_zero])

/-- $\mathrm{supp}_{\mathcal{M}}(c \cdot p) \subseteq \mathrm{supp}_{\mathcal{M}}(p)$ for all
$c \in R$. -/
lemma monomialSupport_smul_subset (c : R) (p : MatrixNCPoly R ν ℓ g) :
    (c • p).monomialSupport ⊆ p.monomialSupport := by
  intro m hm
  rw [mem_monomialSupport_iff_monomialCoeff, monomialCoeff_smul] at hm
  exact mem_monomialSupport_iff_monomialCoeff.mpr (right_ne_zero_of_mul hm)

/-- Over a semiring without zero divisors, $\mathrm{supp}_{\mathcal{M}}(c \cdot p) =
\mathrm{supp}_{\mathcal{M}}(p)$ whenever $c \neq 0$. -/
lemma monomialSupport_smul_of_ne_zero [NoZeroDivisors R] {c : R} (hc : c ≠ 0)
    (p : MatrixNCPoly R ν ℓ g) :
    (c • p).monomialSupport = p.monomialSupport := by ext m; simp [hc]

/-- The monomial support of a finite sum is contained in the union of the summands' monomial
supports. -/
lemma monomialSupport_sum_subset {ι : Type*} (s : Finset ι) (f : ι → MatrixNCPoly R ν ℓ g) :
    (∑ i ∈ s, f i).monomialSupport ⊆ s.biUnion fun i ↦ (f i).monomialSupport := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    intro m hm
    rw [Finset.sum_cons] at hm
    rcases Finset.mem_union.mp (monomialSupport_add_subset _ _ hm) with hma | hms
    · exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_cons_self a s, hma⟩
    · rcases Finset.mem_biUnion.mp (ih hms) with ⟨i, his, hmi⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_cons_of_mem his, hmi⟩

private lemma sum_monomialSupport_ite_eq (p : MatrixNCPoly R ν ℓ g) (m : NCMonomial ν ℓ g) :
    (∑ b ∈ p.monomialSupport, if b = m then p.monomialCoeff b else 0) = p.monomialCoeff m := by
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [mem_monomialSupport_iff_monomialCoeff, not_not] at hm; exact hm.symm

/-- Canonical monomial-support expansion:
$\sum_{m \in \mathrm{supp}_{\mathcal{M}}(p)} p_m \, \iota_R(m) = p$. -/
lemma sum_monomialSupport (p : MatrixNCPoly R ν ℓ g) :
    ∑ m ∈ p.monomialSupport, p.monomialCoeff m • m.toMatrixPoly R = p := by
  apply ext_monomialCoeff; intro m
  rw [monomialCoeff_sum]
  simp only [monomialCoeff_smul, monomialCoeff_toMatrixPoly, mul_ite, mul_one, mul_zero]
  exact sum_monomialSupport_ite_eq p m

/-- The $m$-coordinate of $p$ in `MatrixMonomial.basis R ν ℓ g` equals `p.monomialCoeff m`. -/
@[simp, grind =] lemma basis_repr_apply (p : MatrixNCPoly R ν ℓ g) (m : NCMonomial ν ℓ g) :
    (MatrixMonomial.basis R ν ℓ g).repr p m = p.monomialCoeff m := by
  conv_lhs => rw [← sum_monomialSupport p, map_sum]
  rw [Finsupp.finsetSum_apply]
  simp_rw [map_smul, ← MatrixMonomial.basis_apply, Module.Basis.repr_self, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  exact sum_monomialSupport_ite_eq p m

/-- The support of `(MatrixMonomial.basis R ν ℓ g).repr p` equals `p.monomialSupport`. -/
@[simp, grind =] lemma basis_repr_support (p : MatrixNCPoly R ν ℓ g) :
    ((MatrixMonomial.basis R ν ℓ g).repr p).support = p.monomialSupport := by
  ext m; rw [Finsupp.mem_support_iff, basis_repr_apply, mem_monomialSupport_iff_monomialCoeff]

/-- Projecting `p.monomialSupport` along `MatrixMonomial.word` recovers `p.support`. -/
lemma image_word_monomialSupport (p : MatrixNCPoly R ν ℓ g) :
    p.monomialSupport.image MatrixMonomial.word = p.support := by
  ext w
  simp only [Finset.mem_image, mem_monomialSupport_iff, mem_support_iff]
  exact ⟨fun ⟨m, hm, hw⟩ ↦ hw ▸ ⟨m.row, m.col, hm⟩, fun ⟨i, j, hij⟩ ↦ ⟨⟨i, j, w⟩, hij, rfl⟩⟩

/-- $\deg(p) = \sup_{m \in \mathrm{supp}_{\mathcal{M}}(p)} \deg(m)$ in `WithBot ℕ`. -/
lemma degree_eq_sup_monomialSupport (p : MatrixNCPoly R ν ℓ g) :
    p.degree = p.monomialSupport.sup fun m ↦ (m.degree : WithBot ℕ) := by
  rw [degree_eq_sup_support, ← image_word_monomialSupport, Finset.sup_image]
  simp only [Function.comp_def, MatrixMonomial.degree_eq_length]

/-- $\deg_{\mathbb{N}}(p) = \sup_{m \in \mathrm{supp}_{\mathcal{M}}(p)} \deg(m)$ in `ℕ`. -/
lemma natDegree_eq_sup_monomialSupport (p : MatrixNCPoly R ν ℓ g) :
    p.natDegree = p.monomialSupport.sup MatrixMonomial.degree := by
  rw [natDegree_eq_sup_support, ← image_word_monomialSupport, Finset.sup_image]
  exact Finset.sup_congr rfl fun m _ ↦ (MatrixMonomial.degree_eq_length m).symm

/-- If $p \in \mathrm{Span}_R(\iota_R(M))$, then $\mathrm{supp}_{\mathcal{M}}(p) \subseteq M$. -/
lemma monomialSupport_subset_of_mem_span_toMatrixPoly {M : Set (NCMonomial ν ℓ g)}
    {p : MatrixNCPoly R ν ℓ g} (hp : p ∈ Submodule.span R (MatrixMonomial.toMatrixPoly R '' M)) :
    (p.monomialSupport : Set (NCMonomial ν ℓ g)) ⊆ M :=
  fun _ hm ↦ mem_of_mem_span_image_toMatrixPoly hp (mem_monomialSupport_iff.mp hm)

/-- Monomial span membership: $p \in \mathrm{Span}_R(\iota_R(M))$ if and only if
$\mathrm{supp}_{\mathcal{M}}(p) \subseteq M$. -/
lemma mem_span_toMatrixPoly_iff {M : Set (NCMonomial ν ℓ g)} {p : MatrixNCPoly R ν ℓ g} :
    p ∈ Submodule.span R (MatrixMonomial.toMatrixPoly R '' M) ↔
      (p.monomialSupport : Set (NCMonomial ν ℓ g)) ⊆ M := by
  refine ⟨monomialSupport_subset_of_mem_span_toMatrixPoly, fun hsupp ↦ ?_⟩
  rw [← sum_monomialSupport p]
  exact Submodule.sum_mem _ fun m hm ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hsupp hm, rfl⟩)

end Semiring

section Ring

variable {R : Type*} [Ring R] {ν ℓ g : ℕ}

/-- Over a ring $R$, $(p - q)_m = p_m - q_m$. -/
@[simp, grind =] lemma monomialCoeff_sub (p q : MatrixNCPoly R ν ℓ g) (m : NCMonomial ν ℓ g) :
    (p - q).monomialCoeff m = p.monomialCoeff m - q.monomialCoeff m := by
  simp [monomialCoeff_apply]

/-- Over a ring $R$, $(-p)_m = -p_m$. -/
@[simp, grind =] lemma monomialCoeff_neg (p : MatrixNCPoly R ν ℓ g) (m : NCMonomial ν ℓ g) :
    (-p).monomialCoeff m = -p.monomialCoeff m := by simp [monomialCoeff_apply]

/-- Over a ring $R$, $\mathrm{supp}_{\mathcal{M}}(-p) = \mathrm{supp}_{\mathcal{M}}(p)$. -/
@[simp, grind =] lemma monomialSupport_neg (p : MatrixNCPoly R ν ℓ g) :
    (-p).monomialSupport = p.monomialSupport := by ext m; simp

/-- Over a ring $R$, $\mathrm{supp}_{\mathcal{M}}(p - q) \subseteq
\mathrm{supp}_{\mathcal{M}}(p) \cup \mathrm{supp}_{\mathcal{M}}(q)$. -/
lemma monomialSupport_sub_subset (p q : MatrixNCPoly R ν ℓ g) :
    (p - q).monomialSupport ⊆ p.monomialSupport ∪ q.monomialSupport := by
  simpa only [sub_eq_add_neg, monomialSupport_neg] using monomialSupport_add_subset p (-q)

end Ring

end MonomialSupport

end MatrixNCPoly

end PaperLib
