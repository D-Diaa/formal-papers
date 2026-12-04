/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.Cellular.Graded
public import PaperLib.Combinatorics.Enumerative.CartanFactorization
public import PaperLib.RepresentationTheory.ArtinAlgebra.RadicalSeriesBlockCartan.ArtinBlockCartan

import PaperLib.Order.Extension.LinearExtension
import TauCeti.Algebra.Cellular.Simple
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.Algebra.Module.ProjectiveCover.Existence
import TauCeti.Algebra.Module.ProjectiveCover.Multiplicity
import TauCeti.RingTheory.Idempotents.Hom
import TauCeti.RingTheory.Idempotents.Module

/-!
# Quasi-Hereditary Cellular Algebras and BGG Cartan Factorization

This module establishes the decomposition matrix, Bernstein–Gelfand–Gelfand (BGG) Cartan matrix
factorization, and projective-cover realization for quasi-hereditary cellular algebras over a field,
all proved under standard Lean axioms.

## Main definitions

* `PaperLib.RepresentationTheory.ArtinAlgebra.cellularDecompositionMatrix`: the cellular
  decomposition matrix `D λ μ = [Δ(λ) : L(μ)] : ℤ` recording Jordan–Hölder multiplicities of
  simple radical quotients `L(μ) = Δ(μ) / rad(Δ(μ))` in cell modules `Δ(λ)`.

## Main results

Inside `PaperLib.RepresentationTheory.ArtinAlgebra`:

* `cellularDecompositionMatrix_apply`, `cellularDecompositionMatrix_nonneg`,
  `cellularDecompositionMatrix_eq_zero_of_not_le`, `cellularDecompositionMatrix_self`,
  `cellularDecompositionMatrix_det_eq_one`, `cellularDecompositionMatrix_isPosetUpperUnitriangular`:
  entrywise evaluation, nonnegativity, poset upper unitriangularity (`D λ μ = 0` unless `λ ≤ μ`,
  `D λ λ = 1`), and unimodularity `D.det = 1` for quasi-hereditary cellular algebras.
* `blockCartan_cellular_pairwise_noniso_simple`, `blockCartan_cellular_isExhaustiveSimpleFamily`:
  pairwise non-isomorphism and exhaustiveness of any simple family realizing `L(μ) ≃ₗ[A] S μ`.
* `blockCartan_cellular_cartanMatrix_eq_decompTransposeMul`:
  the BGG Cartan factorization `C = Dᵀ * D`, Cartan symmetry `Cᵀ = C`, dual-order BGG symmetry,
  and Cartan unimodularity `C.det = 1`.
* `blockCartan_cellular_exists_projectiveCover_cartanFactorization`: existence of a canonical
  simple family and projective covers realizing the BGG Cartan factorization.

## References

* J. J. Graham and G. I. Lehrer, *Cellular algebras* (1996), Inventiones Mathematicae 123, 1-34,
  Sections 2-3, doi:10.1007/bf01232365.
* M. Auslander, I. Reiten, and S. O. Smalø, *Representation Theory of Artin Algebras* (1995),
  Cambridge Studies in Advanced Mathematics 36, Chapters II-V, ISBN 978-0-521-41134-9.
* I. Assem, D. Simson, and A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras, Vol. 1: Techniques of Representation Theory* (2006), London Mathematical Society Student
  Texts 65, Chapters I and III, ISBN 978-0-521-58423-4.

## Tags

cellular algebra, quasi-hereditary algebra, decomposition matrix, Cartan matrix, BGG reciprocity
-/

public section

open CategoryTheory TauCeti RepresentationTheory.AzumayaCartanCoxeter
open Module (finrank)
open scoped Matrix Pointwise

namespace PaperLib.RepresentationTheory.ArtinAlgebra

universe w u v

private lemma isNoetherian_and_isArtinian_of_tower (R A M : Type*) [Semiring R] [Ring A] [SMul R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [IsNoetherian R M] [IsArtinian R M] :
    IsNoetherian A M ∧ IsArtinian A M :=
  ⟨isNoetherian_of_tower R inferInstance, isArtinian_of_tower R inferInstance⟩

/-! ### Section 1: Cellular Decomposition Matrix and Poset Upper Unitriangularity -/

/-- **Cellular decomposition matrix.** For a cellular `k`-algebra with poset `Λ`, the `(λ, μ)`
entry is the Jordan–Hölder multiplicity `[Δ(λ) : L(μ)] : ℤ`. -/
noncomputable def cellularDecompositionMatrix {k A Λ : Type*} {M : Λ → Type*}
    [Field k] [Ring A] [Algebra k A] [PartialOrder Λ]
    [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]
    (d : TauCeti.CellularBasis k A M) : Matrix Λ Λ ℤ :=
  Matrix.of fun lam mu ↦ (@TauCeti.jordanHolderMultiplicity A _ (d.CellModule lam) _ _
    (isNoetherian_of_tower k (inferInstance : IsNoetherian k (d.CellModule lam)))
    (isArtinian_of_tower k (inferInstance : IsArtinian k (d.CellModule lam)))
    (d.CellModule mu ⧸ d.cellRadical mu) _ _ : ℤ)

/-- Entrywise formula for `cellularDecompositionMatrix d`: `(lam, mu)` is the Jordan–Hölder
multiplicity `[Δ(lam) : L(mu)] : ℤ`. -/
@[grind =]
theorem cellularDecompositionMatrix_apply {k A Λ : Type*} {M : Λ → Type*}
    [Field k] [Ring A] [Algebra k A] [PartialOrder Λ]
    [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]
    (d : TauCeti.CellularBasis k A M) (lam mu : Λ) :
    cellularDecompositionMatrix d lam mu =
      (@TauCeti.jordanHolderMultiplicity A _ (d.CellModule lam) _ _
        (isNoetherian_of_tower k (inferInstance : IsNoetherian k (d.CellModule lam)))
        (isArtinian_of_tower k (inferInstance : IsArtinian k (d.CellModule lam)))
        (d.CellModule mu ⧸ d.cellRadical mu) _ _ : ℤ) := by
  rw [cellularDecompositionMatrix, Matrix.of_apply]

/-- Every entry of the cellular decomposition matrix is nonnegative. -/
theorem cellularDecompositionMatrix_nonneg {k A Λ : Type*} {M : Λ → Type*}
    [Field k] [Ring A] [Algebra k A] [PartialOrder Λ]
    [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]
    (d : TauCeti.CellularBasis k A M) (lam mu : Λ) :
    0 ≤ cellularDecompositionMatrix d lam mu := by
  rw [cellularDecompositionMatrix_apply]
  exact Int.natCast_nonneg _

private lemma jordanHolderMultiplicity_eq_zero_of_annihilates {A M S : Type*} [Ring A]
    [AddCommGroup M] [Module A M] [IsNoetherian A M] [IsArtinian A M]
    [AddCommGroup S] [Module A S] (a : A)
    (hM : ∀ x : M, a • x = 0) (hS : ∃ y : S, a • y ≠ 0) :
    jordanHolderMultiplicity A M S = 0 :=
  by_contra fun hne ↦ by
    obtain ⟨cs, hbot, htop⟩ := exists_compositionSeries_of_isNoetherian_isArtinian A M
    obtain ⟨t, ht⟩ :=
      (jordanHolderMultiplicity_ne_zero_iff (R := A) (M := M) cs hbot htop S).mp hne
    obtain ⟨e⟩ := isCompositionFactorAt_iff.mp ht
    obtain ⟨y, hy⟩ := hS
    obtain ⟨⟨z, hz⟩, hze⟩ := Submodule.mkQ_surjective _ (e.symm y)
    exact hy <| by
      rw [← e.apply_symm_apply y, ← hze, ← map_smul, ← map_smul,
        (Subtype.ext (hM z) : a • (⟨z, hz⟩ : cs t.succ) = 0), map_zero, map_zero]

section CellularHelpers

variable {k A Λ : Type*} {M : Λ → Type*} [Field k] [Ring A] [Algebra k A] [PartialOrder Λ]
  [∀ μ, Fintype (M μ)] (d : CellularBasis k A M)

private lemma exists_basis_smul_ne_zero [∀ μ, DecidableEq (M μ)] {mu : Λ} (hf : d.cellForm mu ≠ 0) :
    ∃ s₀ t₀ : M mu, ∃ x : d.CellModule mu ⧸ d.cellRadical mu, d.basis ⟨mu, s₀, t₀⟩ • x ≠ 0 := by
  obtain ⟨t₀, s₀, hne⟩ := d.exists_gramMatrix_ne_zero hf
  refine ⟨s₀, t₀, (d.cellRadical mu).mkQ (d.cellBasis mu s₀), fun h0 ↦ ?_⟩
  have hz := (d.mem_cellRadical mu _).mp ((Submodule.Quotient.mk_eq_zero _).mp h0)
    (d.cellBasis mu t₀)
  dsimp only at hz
  rw [d.basis_smul, d.cellForm_cellBasis, map_smul, LinearMap.smul_apply, smul_eq_mul,
    d.cellForm_cellBasis, (d.isSymm_gramMatrix mu).apply t₀ s₀] at hz
  exact mul_ne_zero hne hne hz

private lemma isPrimitiveIdempotent_unop_antiInvolution {e : A} (he : IsPrimitiveIdempotent e) :
    IsPrimitiveIdempotent (d.antiInvolution e).unop := by
  let ι x : A := (d.antiInvolution x).unop
  have hm x y : ι (x * y) = ι y * ι x := by simp [ι]
  have hi x : ι (ι x) = x := d.unop_antiInvolution_unop_antiInvolution x
  have hz : ι 0 = 0 := by simp [ι]
  refine ⟨by change ι e * ι e = ι e; rw [← hm, he.isIdempotentElem.eq],
    fun h0 ↦ he.ne_zero (by rw [← hi e, show ι e = 0 from h0, hz]),
    fun {c₁ c₂} h1 h2 ho1 ho2 hs ↦ (he.eq_zero_or_eq_zero_of_add
      (by change ι c₁ * ι c₁ = ι c₁; rw [← hm, h1.eq])
      (by change ι c₂ * ι c₂ = ι c₂; rw [← hm, h2.eq]) (by rw [← hm, ho2, hz])
      (by rw [← hm, ho1, hz]) (by rw [← (by simp [ι] : ι (c₁ + c₂) = ι c₁ + ι c₂), hs, hi])).imp
      (fun h0 ↦ by rw [← hi c₁, h0, hz]) (fun h0 ↦ by rw [← hi c₂, h0, hz])⟩

private noncomputable def cellQuotientForm [∀ μ, DecidableEq (M μ)] (mu : Λ) :
    (d.CellModule mu ⧸ d.cellRadical mu) →ₗ[k]
      (d.CellModule mu ⧸ d.cellRadical mu) →ₗ[k] k :=
  ((d.cellRadical mu).restrictScalars k).liftQ
    { toFun := fun x ↦ ((d.cellRadical mu).restrictScalars k).liftQ (d.cellForm mu x) fun y hy ↦
        ((d.isSymm_cellForm mu).eq x y).trans ((d.mem_cellRadical mu y).mp hy x),
      map_add' := fun _ _ ↦ LinearMap.ext fun qy ↦ by
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ qy
        change d.cellForm mu (_ + _) y = d.cellForm mu _ y + d.cellForm mu _ y
        simp [map_add],
      map_smul' := fun c _ ↦ LinearMap.ext fun qy ↦ by
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ qy
        change d.cellForm mu (c • _) y = c • d.cellForm mu _ y
        simp [map_smul] }
    fun x hx ↦ LinearMap.ext fun qy ↦ by
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ qy
      exact (d.mem_cellRadical mu x).mp hx y

private lemma cellQuotientForm_mkQ [∀ μ, DecidableEq (M μ)] (mu : Λ) (x y : d.CellModule mu) :
    cellQuotientForm d mu ((d.cellRadical mu).mkQ x) ((d.cellRadical mu).mkQ y) =
      d.cellForm mu x y :=
  rfl

private noncomputable def cellTopElem (lam : Λ) (X : Matrix (M lam) (M lam) k) : A :=
  ∑ s : M lam, ∑ t : M lam, X s t • d.basis ⟨lam, s, t⟩

private lemma repr_cellTopElem (lam : Λ) (X : Matrix (M lam) (M lam) k) (γ : Λ) (s t : M γ) :
    d.basis.repr (cellTopElem d lam X) ⟨γ, s, t⟩ =
      ∑ s', ∑ t', X s' t' * d.basis.repr (d.basis ⟨lam, s', t'⟩) ⟨γ, s, t⟩ := by
  change d.basis.coord ⟨γ, s, t⟩ (∑ s', ∑ t', X s' t' • d.basis ⟨lam, s', t'⟩) = _
  simp_rw [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]

private lemma repr_cellTopElem_self (lam : Λ) (X : Matrix (M lam) (M lam) k) (s t : M lam) :
    d.basis.repr (cellTopElem d lam X) ⟨lam, s, t⟩ = X s t := by
  classical
  rw [repr_cellTopElem]
  simp_rw [d.basis.repr_self]
  rw [Finset.sum_eq_single s (fun _ _ hs ↦ Finset.sum_eq_zero fun _ _ ↦ by
    rw [Finsupp.single_eq_of_ne (fun h ↦ by cases h; exact hs rfl), mul_zero])
    (fun h ↦ (h (Finset.mem_univ s)).elim), Finset.sum_eq_single t (fun _ _ ht ↦ by
    rw [Finsupp.single_eq_of_ne (fun h ↦ by cases h; exact ht rfl), mul_zero])
    (fun h ↦ (h (Finset.mem_univ t)).elim)]
  simp

private lemma repr_cellTopElem_ne (lam : Λ) (X : Matrix (M lam) (M lam) k) {γ : Λ} (hne : γ ≠ lam)
    (s t : M γ) : d.basis.repr (cellTopElem d lam X) ⟨γ, s, t⟩ = 0 := by
  classical
  rw [repr_cellTopElem]
  simp_rw [d.basis.repr_self]
  exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
    rw [Finsupp.single_eq_of_ne (fun h ↦ by cases h; exact hne rfl), mul_zero]

variable [Fintype Λ] (ord : Fin (Fintype.card Λ) ≃ Λ)

private def cellOrderFilt (step : ℕ) : Submodule k A where
  carrier := {x : A | ∀ (μ : Λ) (s t : M μ),
    step ≤ (ord.symm μ : ℕ) → d.basis.repr x ⟨μ, s, t⟩ = 0}
  zero_mem' _ _ _ _ := by simp
  add_mem' hx hy μ s t hμ := by simp [hx μ s t hμ, hy μ s t hμ]
  smul_mem' _ _ hx μ s t hμ := by simp [hx μ s t hμ]

private lemma cellOrderFilt_mono {m n : ℕ} (hmn : m ≤ n) :
    cellOrderFilt d ord m ≤ cellOrderFilt d ord n :=
  fun _ hx μ s t hμ ↦ hx μ s t (hmn.trans hμ)

private lemma basis_mem_cellOrderFilt {step : ℕ} {μ : Λ} (hμ : (ord.symm μ : ℕ) < step)
    (s t : M μ) : d.basis ⟨μ, s, t⟩ ∈ cellOrderFilt d ord step := fun ν s' t' hν ↦ by
  classical
  rw [d.basis.repr_self]
  by_cases h : (⟨μ, s, t⟩ : Σ μ, M μ × M μ) = ⟨ν, s', t'⟩
  · cases h; omega
  · exact Finsupp.single_eq_of_ne (Ne.symm h)

private lemma lowerSpan_le_cellOrderFilt (hord : ord.IsLinearExtension)
    (j : Fin (Fintype.card Λ)) :
    d.lowerSpan (ord j) ≤ cellOrderFilt d ord j.1 := fun _ hx μ _ _ hμ ↦
  (d.mem_lowerSpan_iff.mp hx) ⟨μ, _, _⟩ fun hlt ↦ Nat.not_lt.mpr hμ <| by
    simpa [Equiv.symm_apply_apply] using hord.symm_lt_of_lt (show μ < ord j from hlt)

private lemma eq_sum_cellOrderFilt (step : ℕ) {x : A} (hx : x ∈ cellOrderFilt d ord step) :
    x = ∑ i ∈ Finset.univ.filter (fun i : Σ μ, M μ × M μ ↦ (ord.symm i.1 : ℕ) < step),
      d.basis.repr x i • d.basis i := by
  classical
  conv_lhs => rw [← d.basis.sum_repr x]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
  rw [Finset.mem_filter, not_and, not_lt] at hi
  rw [hx i.1 i.2.1 i.2.2 (hi (Finset.mem_univ i)), zero_smul]

private lemma unop_antiInvolution_mem_cellOrderFilt (step : ℕ) {x : A}
    (hx : x ∈ cellOrderFilt d ord step) :
    (d.antiInvolution x).unop ∈ cellOrderFilt d ord step := by
  classical
  rw [eq_sum_cellOrderFilt d ord step hx, map_sum, Finset.unop_sum]
  refine Submodule.sum_mem _ fun ⟨μ, s, t⟩ hi ↦ ?_
  rw [map_smul, MulOpposite.unop_smul, d.unop_antiInvolution_basis]
  exact Submodule.smul_mem _ _ (basis_mem_cellOrderFilt d ord (Finset.mem_filter.mp hi).2 t s)

private lemma mul_mem_cellOrderFilt (hord : ord.IsLinearExtension) (step : ℕ) (a : A) {x : A}
    (hx : x ∈ cellOrderFilt d ord step) : a * x ∈ cellOrderFilt d ord step := by
  classical
  rw [eq_sum_cellOrderFilt d ord step hx, Finset.mul_sum]
  refine Submodule.sum_mem _ fun ⟨μ, s, t⟩ hi ↦ ?_
  have hμ := (Finset.mem_filter.mp hi).2
  have hlow := cellOrderFilt_mono d ord hμ.le (lowerSpan_le_cellOrderFilt d ord hord (ord.symm μ)
    (by simpa only [Equiv.apply_symm_apply] using d.mul_basis_sub_sum_mem a μ s t))
  have hsum : ∑ u, d.cellRep μ a u s • d.basis ⟨μ, u, t⟩ ∈ cellOrderFilt d ord step :=
    Submodule.sum_mem _ fun u _ ↦
      Submodule.smul_mem _ _ (basis_mem_cellOrderFilt d ord hμ u t)
  rw [mul_smul_comm]
  exact Submodule.smul_mem _ _ (by simpa using Submodule.add_mem _ hlow hsum)

private lemma mem_cellOrderFilt_mul (hord : ord.IsLinearExtension) (step : ℕ) (a : A) {x : A}
    (hx : x ∈ cellOrderFilt d ord step) : x * a ∈ cellOrderFilt d ord step := by
  simpa only [map_mul, MulOpposite.unop_mul, d.unop_antiInvolution_unop_antiInvolution] using
    unop_antiInvolution_mem_cellOrderFilt d ord step
      (mul_mem_cellOrderFilt d ord hord step (d.antiInvolution a).unop
        (unop_antiInvolution_mem_cellOrderFilt d ord step hx))

private lemma mul_cellTopElem_sub_mem [∀ μ, DecidableEq (M μ)] (hord : ord.IsLinearExtension)
    (j : Fin (Fintype.card Λ)) (a : A) (X : Matrix (M (ord j)) (M (ord j)) k) :
    a * cellTopElem d (ord j) X - cellTopElem d (ord j) (d.cellRep (ord j) a * X) ∈
      cellOrderFilt d ord j.1 := by
  have hsum : cellTopElem d (ord j) (d.cellRep (ord j) a * X) =
      ∑ s', ∑ t', X s' t' • ∑ u, d.cellRep (ord j) a u s' • d.basis ⟨ord j, u, t'⟩ := by
    simp only [cellTopElem, Matrix.mul_apply, Finset.sum_smul, smul_smul, Finset.smul_sum]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t' _ ↦ Finset.sum_comm.trans <|
      Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun u _ ↦ by rw [mul_comm]
  rw [hsum, cellTopElem, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun s' _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun t' _ ↦ ?_
  rw [mul_smul_comm, ← smul_sub]
  exact Submodule.smul_mem _ _
    (lowerSpan_le_cellOrderFilt d ord hord j (d.mul_basis_sub_sum_mem a (ord j) s' t'))

private lemma cellTopElem_mul_sub_mem [∀ μ, DecidableEq (M μ)] (hord : ord.IsLinearExtension)
    (j : Fin (Fintype.card Λ)) (b : A) (X : Matrix (M (ord j)) (M (ord j)) k) :
    cellTopElem d (ord j) X * (d.antiInvolution b).unop -
        cellTopElem d (ord j) (X * (d.cellRep (ord j) b)ᵀ) ∈
      cellOrderFilt d ord j.1 := by
  have ha (Y : Matrix (M (ord j)) (M (ord j)) k) :
      (d.antiInvolution (cellTopElem d (ord j) Y)).unop = cellTopElem d (ord j) Yᵀ := by
    simp only [cellTopElem, map_sum, Finset.unop_sum, map_smul, MulOpposite.unop_smul,
      d.unop_antiInvolution_basis, Matrix.transpose_apply]
    exact Finset.sum_comm
  simpa only [map_sub, MulOpposite.unop_sub, map_mul, MulOpposite.unop_mul, ha,
    Matrix.transpose_transpose, Matrix.transpose_mul] using
    unop_antiInvolution_mem_cellOrderFilt d ord j.1 (mul_cellTopElem_sub_mem d ord hord j b Xᵀ)

end CellularHelpers

/-- **Poset upper unitriangularity of the cellular decomposition matrix.** For a quasi-hereditary
cellular `k`-algebra, `D λ μ = [Δ(λ) : L(μ)]` satisfies `D λ μ = 0` unless `λ ≤ μ`, and
`D λ λ = 1`. -/
theorem cellularDecompositionMatrix_isPosetUpperUnitriangular {k A Λ : Type*} {M : Λ → Type*}
    [Field k] [Ring A] [Algebra k A] [PartialOrder Λ]
    [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]
    (d : TauCeti.CellularBasis k A M) (hdqh : d.IsQuasiHereditary) :
    PaperLib.Matrix.IsPosetUpperUnitriangular (cellularDecompositionMatrix d) := by
  have hform := d.isQuasiHereditary_iff.mp hdqh
  refine PaperLib.Matrix.isPosetUpperUnitriangular_iff.mpr
      ⟨PaperLib.Matrix.isPosetUpperTriangular_iff.mpr fun lam mu hnot ↦ ?_, fun lam ↦ ?_⟩
  · obtain ⟨_, _⟩ := isNoetherian_and_isArtinian_of_tower k A (d.CellModule lam)
    have := (d.isSimpleModule_cellModule_quotient_iff mu).mpr (hform mu)
    obtain ⟨s₀, t₀, x, hx⟩ := exists_basis_smul_ne_zero d (hform mu)
    rw [cellularDecompositionMatrix_apply,
      jordanHolderMultiplicity_eq_zero_of_annihilates (d.basis ⟨mu, s₀, t₀⟩)
        (d.basis_smul_eq_zero_of_not_le hnot s₀ t₀) ⟨x, hx⟩, Nat.cast_zero]
  · have : FiniteDimensional k (d.cellRadical lam) :=
      Module.Finite.of_injective ((d.cellRadical lam).restrictScalars k).subtype
        Subtype.val_injective
    have : FiniteDimensional k (d.CellModule lam ⧸ d.cellRadical lam) :=
      Module.Finite.quotient k ((d.cellRadical lam).restrictScalars k)
    obtain ⟨_, _⟩ := isNoetherian_and_isArtinian_of_tower k A (d.CellModule lam)
    obtain ⟨_, _⟩ := isNoetherian_and_isArtinian_of_tower k A (d.cellRadical lam)
    obtain ⟨_, _⟩ :=
      isNoetherian_and_isArtinian_of_tower k A (d.CellModule lam ⧸ d.cellRadical lam)
    have := (d.isSimpleModule_cellModule_quotient_iff lam).mpr (hform lam)
    obtain ⟨s₀, t₀, x, hx⟩ := exists_basis_smul_ne_zero d (hform lam)
    have hr0 : jordanHolderMultiplicity A (d.cellRadical lam)
        (d.CellModule lam ⧸ d.cellRadical lam) = 0 :=
      jordanHolderMultiplicity_eq_zero_of_annihilates (d.basis ⟨lam, s₀, t₀⟩) (fun y ↦
        Subtype.ext <| by
          change d.basis ⟨lam, s₀, t₀⟩ • y.1 = 0
          rw [d.basis_smul, (d.isSymm_cellForm lam).eq (d.cellBasis lam t₀) y.1,
            (d.mem_cellRadical lam y.1).mp y.2 (d.cellBasis lam t₀), zero_smul]) ⟨x, hx⟩
    rw [cellularDecompositionMatrix_apply,
      jordanHolderMultiplicity_eq_submodule_add_quotient (d.cellRadical lam), hr0,
      jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _ (LinearEquiv.refl A _),
      zero_add, Nat.cast_one]

/-- Off-diagonal vanishing of the cellular decomposition matrix for quasi-hereditary cellular
algebras: `[Δ(λ) : L(μ)] = 0` whenever `¬ λ ≤ μ`. -/
theorem cellularDecompositionMatrix_eq_zero_of_not_le {k A Λ : Type*} {M : Λ → Type*}
    [Field k] [Ring A] [Algebra k A] [PartialOrder Λ]
    [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]
    (d : TauCeti.CellularBasis k A M) (hdqh : d.IsQuasiHereditary)
    {lam mu : Λ} (hnot : ¬ lam ≤ mu) :
    cellularDecompositionMatrix d lam mu = 0 :=
  PaperLib.Matrix.isPosetUpperTriangular_iff.mp
    (PaperLib.Matrix.isPosetUpperUnitriangular_iff.mp
      (cellularDecompositionMatrix_isPosetUpperUnitriangular d hdqh)).1 hnot

/-- Diagonal normalization of the cellular decomposition matrix for quasi-hereditary cellular
algebras: `[Δ(λ) : L(λ)] = 1` for every `λ : Λ`. -/
theorem cellularDecompositionMatrix_self {k A Λ : Type*} {M : Λ → Type*}
    [Field k] [Ring A] [Algebra k A] [PartialOrder Λ]
    [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]
    (d : TauCeti.CellularBasis k A M) (hdqh : d.IsQuasiHereditary) (lam : Λ) :
    cellularDecompositionMatrix d lam lam = 1 :=
  (PaperLib.Matrix.isPosetUpperUnitriangular_iff.mp
    (cellularDecompositionMatrix_isPosetUpperUnitriangular d hdqh)).2 lam

/-- Unimodularity of the cellular decomposition matrix for quasi-hereditary cellular algebras
over a finite poset: `D.det = 1`. -/
theorem cellularDecompositionMatrix_det_eq_one {k A Λ : Type*} {M : Λ → Type*}
    [Field k] [Ring A] [Algebra k A] [PartialOrder Λ] [Fintype Λ] [DecidableEq Λ]
    [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]
    (d : TauCeti.CellularBasis k A M) (hdqh : d.IsQuasiHereditary) :
    (cellularDecompositionMatrix d).det = 1 :=
  (cellularDecompositionMatrix_isPosetUpperUnitriangular d hdqh).det_eq_one

/-! ### Section 2: BGG Cartan Factorization and Projective-Cover Existence -/

private lemma finrank_hom_antiInvolution_eq {k A Λ : Type*} {M : Λ → Type*}
    [Field k] [Ring A] [Algebra k A] [PartialOrder Λ]
    [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]
    (d : CellularBasis k A M) {e : A} (he : IsIdempotentElem e) (mu : Λ) :
    finrank k ((Ideal.span {e} : Ideal A) →ₗ[A] (d.CellModule mu ⧸ d.cellRadical mu)) =
      finrank k ((Ideal.span {(d.antiInvolution e).unop} : Ideal A) →ₗ[A]
        (d.CellModule mu ⧸ d.cellRadical mu)) := by
  let L := d.CellModule mu ⧸ d.cellRadical mu
  let e' := (d.antiInvolution e).unop
  have he' : IsIdempotentElem e' := by
    change (d.antiInvolution e).unop * (d.antiInvolution e).unop = _
    rw [← MulOpposite.unop_mul, ← map_mul, he.eq]
  let B : ↥(e • (⊤ : Submodule k L)) →ₗ[k] ↥(e' • (⊤ : Submodule k L)) →ₗ[k] k :=
    LinearMap.mk₂ k (fun x y ↦ cellQuotientForm d mu x.1 y.1)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  have hB_smul (a : A) (p q : L) : cellQuotientForm d mu (a • p) q =
      cellQuotientForm d mu p ((d.antiInvolution a).unop • q) := by
    obtain ⟨x, rfl⟩ := (d.cellRadical mu).mkQ_surjective p
    obtain ⟨y, rfl⟩ := (d.cellRadical mu).mkQ_surjective q
    simp only [← map_smul, cellQuotientForm_mkQ, d.cellForm_smul]
  have hnondeg (u : L) (hu : ∀ v : L, cellQuotientForm d mu u v = 0) : u = 0 := by
    obtain ⟨x, rfl⟩ := (d.cellRadical mu).mkQ_surjective u
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, d.mem_cellRadical]
    exact fun y ↦ hu ((d.cellRadical mu).mkQ y)
  have hsymm (u v : L) : cellQuotientForm d mu u v = cellQuotientForm d mu v u := by
    obtain ⟨x, rfl⟩ := (d.cellRadical mu).mkQ_surjective u
    obtain ⟨y, rfl⟩ := (d.cellRadical mu).mkQ_surjective v
    exact (d.isSymm_cellForm mu).eq x y
  have hz {u v : A} (hu : IsIdempotentElem u) (huv : ∀ p q : L, cellQuotientForm d mu (u • p) q =
      cellQuotientForm d mu p (v • q)) (z : ↥(u • (⊤ : Submodule k L)))
      (hz : ∀ w : ↥(v • (⊤ : Submodule k L)), cellQuotientForm d mu z.1 w.1 = 0) : z = 0 :=
    Subtype.ext <| hnondeg z.1 fun q ↦ by
      have hq := hz ⟨v • q, Submodule.smul_mem_pointwise_smul q v ⊤ Submodule.mem_top⟩
      dsimp only at hq
      rwa [← huv, hu.smul_eq_self_of_mem_smul_top z.2] at hq
  have : FiniteDimensional k (d.CellModule mu) := inferInstance
  have : FiniteDimensional k L := Module.Finite.quotient k _
  have : FiniteDimensional k ↥(e • (⊤ : Submodule k L)) := inferInstance
  have hB_perf : B.IsPerfPair := LinearMap.IsPerfPair.of_injective
    (fun x₁ x₂ hx ↦ sub_eq_zero.mp (hz he (hB_smul e) (x₁ - x₂) fun w ↦ by
      rw [Submodule.coe_sub, map_sub, LinearMap.sub_apply, sub_eq_zero]
      exact LinearMap.congr_fun hx w))
    (fun y₁ y₂ hy ↦ sub_eq_zero.mp (hz he' (fun p q ↦ by
      rw [hB_smul e', d.unop_antiInvolution_unop_antiInvolution]) (y₁ - y₂) fun w ↦ by
      have h := LinearMap.congr_fun hy w
      dsimp only [B, LinearMap.flip_apply] at h
      rw [Submodule.coe_sub, map_sub, LinearMap.sub_apply, sub_eq_zero, hsymm y₁.1 w.1,
        hsymm y₂.1 w.1]
      exact h))
  rw [(he.spanSingletonHomEquivSMulTop (k := k) (M := L)).finrank_eq,
    (he'.spanSingletonHomEquivSMulTop (k := k) (M := L)).finrank_eq]
  exact Module.finrank_of_isPerfPair B

private def matrixCornerFix (k n : Type*) [Field k] [Fintype n] (P Q : Matrix n n k) :
    Submodule k (Matrix n n k) where
  carrier := {X : Matrix n n k | P * X = X ∧ X * Qᵀ = X}
  zero_mem' := ⟨Matrix.mul_zero _, Matrix.zero_mul _⟩
  add_mem' hX hY := ⟨by rw [Matrix.mul_add, hX.1, hY.1], by rw [Matrix.add_mul, hX.2, hY.2]⟩
  smul_mem' _ _ hX := ⟨by rw [Matrix.mul_smul, hX.1], by rw [Matrix.smul_mul, hX.2]⟩

private def vecFix (k n : Type*) [Field k] [Fintype n] (P : Matrix n n k) :
    Submodule k (n → k) where
  carrier := {v : n → k | P *ᵥ v = v}
  zero_mem' := Matrix.mulVec_zero P
  add_mem' hu hv := by change P *ᵥ (_ + _) = _ + _; rw [Matrix.mulVec_add, hu, hv]
  smul_mem' _ _ hv := by change P *ᵥ (_ • _) = _ • _; rw [Matrix.mulVec_smul, hv]

private lemma finrank_vecFix_transpose {k n : Type*} [Field k] [Fintype n] {Q : Matrix n n k}
    (hQ : Q * Q = Q) : finrank k (vecFix k n Q) = finrank k (vecFix k n Qᵀ) := by
  classical
  have hQT : Qᵀ * Qᵀ = Qᵀ := by rw [← Matrix.transpose_mul, hQ]
  let B : vecFix k n Q →ₗ[k] vecFix k n Qᵀ →ₗ[k] k := LinearMap.mk₂ k (fun u v ↦ u.1 ⬝ᵥ v.1)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  have hh {M : Matrix n n k} (hM : M * M = M) (u₁ u₂ : vecFix k n M)
      (hu : ∀ v : vecFix k n Mᵀ, u₁.1 ⬝ᵥ v.1 = u₂.1 ⬝ᵥ v.1) : u₁ = u₂ :=
    Subtype.ext <| funext fun i ↦ by
      have h0 := hu ⟨Mᵀ *ᵥ Pi.single i 1, by
        change Mᵀ *ᵥ (Mᵀ *ᵥ Pi.single i 1) = _
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hM]⟩
      rw [← sub_eq_zero, ← sub_dotProduct, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        show M *ᵥ (u₁.1 - u₂.1) = u₁.1 - u₂.1 from by rw [Matrix.mulVec_sub, u₁.2, u₂.2]] at h0
      exact sub_eq_zero.mp (by simpa using h0)
  have hB_perf : B.IsPerfPair := LinearMap.IsPerfPair.of_injective
    (fun u₁ u₂ hu ↦ hh hQ u₁ u₂ fun v ↦ LinearMap.congr_fun hu v)
    (fun v₁ v₂ hv ↦ hh hQT v₁ v₂ fun u ↦ by
      simpa only [B, LinearMap.flip_apply, LinearMap.mk₂_apply, dotProduct_comm] using
        LinearMap.congr_fun hv ⟨u.1, by simpa [Matrix.transpose_transpose] using u.2⟩)
  exact Module.finrank_of_isPerfPair B

private noncomputable def matrixCornerFixEquiv {k n : Type*} [Field k] [Fintype n]
    {P Q : Matrix n n k} (hQ : Q * Q = Q) :
    matrixCornerFix k n P Q ≃ₗ[k] (vecFix k n Qᵀ →ₗ[k] vecFix k n P) := by
  classical
  have hQT : Qᵀ * Qᵀ = Qᵀ := by rw [← Matrix.transpose_mul, hQ]
  let qt (r : n) : vecFix k n Qᵀ := ⟨Qᵀ *ᵥ Pi.single r 1, by
    change Qᵀ *ᵥ (Qᵀ *ᵥ Pi.single r 1) = _; rw [Matrix.mulVec_mulVec, hQT]⟩
  have hv_sum (v : vecFix k n Qᵀ) : v = ∑ t : n, v.1 t • qt t := Subtype.ext <| by
    have hv : v.1 = ∑ t : n, v.1 t • Pi.single t (1 : k) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [Submodule.coe_sum]; simp_rw [SetLike.val_smul]
    change v.1 = ∑ t : n, v.1 t • (Qᵀ *ᵥ Pi.single t 1)
    conv_lhs => rw [← v.2, hv, Matrix.mulVec_sum]; simp only [Matrix.mulVec_smul]
  exact
    { toFun := fun X ↦
        { toFun := fun v ↦ ⟨X.1 *ᵥ v.1, by
            change P *ᵥ (X.1 *ᵥ v.1) = _; rw [Matrix.mulVec_mulVec, X.2.1]⟩,
          map_add' := fun u v ↦ Subtype.ext (Matrix.mulVec_add X.1 u.1 v.1),
          map_smul' := fun c v ↦ Subtype.ext (Matrix.mulVec_smul X.1 c v.1) },
      invFun := fun T ↦ ⟨Matrix.of fun s t ↦ (T (qt t)).1 s,
        ⟨by ext s t; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using
            congr_fun (T (qt t)).2 s,
         by ext s t
            have hq : ∑ t' : n, Qᵀ t' t • qt t' = qt t := by
              simpa [qt, Matrix.mulVec, dotProduct, Pi.single_apply] using (hv_sum (qt t)).symm
            rw [show (Matrix.of (fun s t' ↦ (T (qt t')).1 s) * Qᵀ) s t =
                (T (∑ t', Qᵀ t' t • qt t')).1 s by
              simp [Matrix.mul_apply, mul_comm, map_sum, map_smul, Finset.sum_apply,
                SetLike.val_smul], hq]
            rfl⟩⟩,
      left_inv := fun X ↦ Subtype.ext <| by
        ext s t; change (X.1 *ᵥ (Qᵀ *ᵥ Pi.single t 1)) s = X.1 s t
        rw [Matrix.mulVec_mulVec, X.2.2]; simp [Matrix.mulVec, dotProduct, Pi.single_apply],
      right_inv := fun T ↦ LinearMap.ext fun v ↦ Subtype.ext <| funext fun s ↦ by
        change (Matrix.of (fun s t ↦ (T (qt t)).1 s) *ᵥ v.1) s = (T v).1 s
        conv_rhs => rw [hv_sum v, map_sum]
        simp [Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply],
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (Matrix.add_mulVec _ _ _),
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (Matrix.smul_mulVec _ _ _) }

private lemma finrank_vecFix_eq_decompEntry {k : Type w} {A : Type u} {Λ : Type*} {M : Λ → Type*}
    [Field k] [Ring A] [Algebra k A] [PartialOrder Λ]
    [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]
    (d : CellularBasis k A M) (hdqh : d.IsQuasiHereditary)
    (P : Λ → (finiteProjectiveModules A).FullSubcategory) (S : Λ → FGModuleCat.{u} A)
    (hS_iso : ∀ μ, Nonempty ((d.CellModule μ ⧸ d.cellRadical μ) ≃ₗ[A] (S μ).obj))
    (f : ∀ μ, (P μ).obj →ₗ[A] (S μ).obj) (hf : ∀ μ, IsProjectiveCover (f μ)) {e_id : Λ → A}
    (he_idem : ∀ μ, IsIdempotentElem (e_id μ))
    (he_iso : ∀ μ, Nonempty ((Ideal.span {e_id μ} : Ideal A) ≃ₗ[A] (P μ).obj)) (lam ι : Λ) :
    (finrank k (vecFix k (M lam) (d.cellRep lam (e_id ι))) : ℤ) =
      cellularDecompositionMatrix d lam ι := by
  have hform := d.isQuasiHereditary_iff.mp hdqh
  let _ : Module k (P ι).obj := Module.compHom _ (algebraMap k A)
  let _ : IsScalarTower k A (P ι).obj := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let ec := d.cellModuleEquiv lam
  have hVe : vecFix k (M lam) (d.cellRep lam (e_id ι)) ≃ₗ[k]
      ↥((e_id ι) • (⊤ : Submodule k (d.CellModule lam))) :=
    { toFun := fun v ↦ ⟨ec.symm v.1, by
        have hfix : e_id ι • ec.symm v.1 = ec.symm v.1 := by
          apply ec.injective
          rw [d.cellModuleEquiv_smul, ec.apply_symm_apply]
          exact v.2
        rw [← hfix]
        exact Submodule.smul_mem_pointwise_smul _ _ ⊤ Submodule.mem_top⟩,
      invFun := fun w ↦ ⟨ec w.1, by
        change d.cellRep lam _ *ᵥ _ = _
        rw [← d.cellModuleEquiv_smul,
          (he_idem ι).smul_eq_self_of_mem_smul_top w.2]⟩,
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _),
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _),
      left_inv := fun _ ↦ Subtype.ext (ec.apply_symm_apply _),
      right_inv := fun _ ↦ Subtype.ext (ec.symm_apply_apply _) }
  have hcc : IsProjectiveCover ((hS_iso ι).some.symm.toLinearMap.comp (f ι)) :=
    (hf ι).comp (hS_iso ι).some.symm.surjective
      (by rw [LinearEquiv.ker]; exact isSuperfluous_bot)
  have : FiniteDimensional k (d.CellModule lam) := inferInstance
  obtain ⟨_, _⟩ := isNoetherian_and_isArtinian_of_tower k A (d.CellModule lam)
  have := (d.isSimpleModule_cellModule_quotient_iff ι).mpr (hform ι)
  rw [hVe.finrank_eq, ← ((he_idem ι).spanSingletonHomEquivSMulTop (k := k)).finrank_eq,
    ((he_iso ι).some.congrLeft _ k).finrank_eq,
    hcc.finrank_linearMap_eq_jordanHolderMultiplicity (d.finrank_end_cellModule_quotient
      (hform ι)) (d.CellModule lam)]
  exact (cellularDecompositionMatrix_apply d lam ι).symm

private lemma finrank_cornerSubmodule_antiInvolution_eq_sum {k : Type w} {A : Type u} {Λ : Type*}
    {M : Λ → Type*} [Field k] [Ring A] [Algebra k A] [PartialOrder Λ] [Fintype Λ]
    [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]
    (d : CellularBasis k A M) (hdqh : d.IsQuasiHereditary)
    (P : Λ → (finiteProjectiveModules A).FullSubcategory) (S : Λ → FGModuleCat.{u} A)
    (hS_iso : ∀ μ, Nonempty ((d.CellModule μ ⧸ d.cellRadical μ) ≃ₗ[A] (S μ).obj))
    (f : ∀ μ, (P μ).obj →ₗ[A] (S μ).obj) (hf : ∀ μ, IsProjectiveCover (f μ)) {e_id : Λ → A}
    (he_idem : ∀ μ, IsIdempotentElem (e_id μ))
    (he_iso : ∀ μ, Nonempty ((Ideal.span {e_id μ} : Ideal A) ≃ₗ[A] (P μ).obj)) (mu nu : Λ) :
    (finrank k (cornerSubmodule k (e_id mu) (d.antiInvolution (e_id nu)).unop) : ℤ) =
      ∑ lam : Λ, cellularDecompositionMatrix d lam mu *
        cellularDecompositionMatrix d lam nu := by
  classical
  -- Step 1: Choose a linear extension of `Λ` and filter `e_mu A ι(e_nu)`.
  let D := cellularDecompositionMatrix d
  obtain ⟨ord, hord⟩ := Equiv.exists_isLinearExtension Λ
  let N := Fintype.card Λ
  let e_nu' := (d.antiInvolution (e_id nu)).unop
  let Csub := cornerSubmodule k (e_id mu) e_nu'
  let F : ℕ → Submodule k Csub := fun step ↦ (cellOrderFilt d ord step).comap Csub.subtype
  have hF0 : F 0 = ⊥ := eq_bot_iff.mpr fun x hx ↦ Subtype.ext <| d.basis.ext_elem fun ⟨l, s, t⟩ ↦
    by change d.basis.repr x.1 _ = d.basis.repr (0 : A) _; rw [map_zero]; exact hx l s t (by omega)
  have hFN : F N = ⊤ := eq_top_iff.mpr fun _ _ lam _ _ h ↦
    absurd h (not_le.mpr (ord.symm lam).isLt)
  -- Step 2: Identify each filtration quotient `F (step + 1) / F step` with `matrixCornerFix`.
  have hF_step (step : ℕ) (hstep : step < N) :
      (finrank k (F (step + 1)) : ℤ) = (finrank k (F step) : ℤ) +
        D (ord ⟨step, hstep⟩) mu * D (ord ⟨step, hstep⟩) nu := by
    let j : Fin N := ⟨step, hstep⟩
    let lam := ord j
    have hlam : (ord.symm lam : ℕ) = step := by simp [lam, j]
    have hFle : F step ≤ F (step + 1) :=
      Submodule.comap_mono (cellOrderFilt_mono d ord (Nat.le_succ step))
    let Fsub : Submodule k (F (step + 1)) := (F step).comap (F (step + 1)).subtype
    have : FiniteDimensional k A := Module.Finite.of_basis d.basis
    have : FiniteDimensional k (F (step + 1)) := inferInstance
    have hadd_rank := Submodule.finrank_quotient_add_finrank Fsub
    have hFsub_rank : finrank k Fsub = finrank k (F step) := LinearEquiv.finrank_eq
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩, invFun := fun x ↦ ⟨⟨x.1, hFle x.2⟩, x.2⟩,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    let Pm := d.cellRep lam (e_id mu)
    let Qm := d.cellRep lam (e_id nu)
    have hQm : Qm * Qm = Qm := by dsimp only [Qm]; rw [← map_mul, (he_idem nu).eq]
    let π : F (step + 1) →ₗ[k] matrixCornerFix k (M lam) Pm Qm :=
      { toFun := fun x ↦ ⟨Matrix.of fun s t ↦ d.basis.repr x.1.1 ⟨lam, s, t⟩, by
          let X : Matrix (M lam) (M lam) k := Matrix.of fun s t ↦ d.basis.repr x.1.1 ⟨lam, s, t⟩
          have hdec : x.1.1 - cellTopElem d lam X ∈ cellOrderFilt d ord step := fun γ s' t' hγ ↦ by
            rw [map_sub, Finsupp.coe_sub, Pi.sub_apply, sub_eq_zero]
            by_cases hγe : γ = lam
            · subst hγe; exact (repr_cellTopElem_self d lam X s' t').symm
            · have hne : ord.symm γ ≠ j := fun h ↦ hγe (by dsimp [lam]; rw [← h]; simp)
              have : (ord.symm γ : ℕ) ≠ step := fun h ↦ hne (Fin.ext h)
              have hx' : d.basis.repr x.1.1 ⟨γ, s', t'⟩ = 0 := x.2 γ s' t' (by omega)
              rw [hx', repr_cellTopElem_ne d lam X hγe]
          have hextr (Y : Matrix (M lam) (M lam) k)
              (hs : x.1.1 - cellTopElem d lam Y ∈ cellOrderFilt d ord step) : Y = X := by
            ext s t
            have hz := hs lam s t (le_of_eq hlam.symm)
            rw [map_sub, Finsupp.coe_sub, Pi.sub_apply, sub_eq_zero,
              repr_cellTopElem_self] at hz
            exact hz.symm
          refine ⟨hextr (Pm * X) ?_, hextr (X * Qmᵀ) ?_⟩
          · have := Submodule.add_mem _ (mul_mem_cellOrderFilt d ord hord step (e_id mu) hdec)
              (mul_cellTopElem_sub_mem d ord hord j (e_id mu) X)
            rwa [mul_sub, sub_add_sub_cancel,
              mul_eq_self_of_mem_cornerSubmodule (he_idem mu) x.1.2] at this
          · have hi : IsIdempotentElem e_nu' := by
              change (d.antiInvolution (e_id nu)).unop * (d.antiInvolution (e_id nu)).unop = _
              rw [← MulOpposite.unop_mul, ← map_mul, (he_idem nu).eq]
            have := Submodule.add_mem _ (mem_cellOrderFilt_mul d ord hord step e_nu' hdec)
              (cellTopElem_mul_sub_mem d ord hord j (e_id nu) X)
            rwa [sub_mul, sub_add_sub_cancel, mul_eq_self_of_mem_cornerSubmodule_right hi x.1.2]
              at this⟩,
        map_add' := fun _ _ ↦ Subtype.ext <| by ext s t; simp,
        map_smul' := fun _ _ ↦ Subtype.ext <| by ext s t; simp }
    have hker : LinearMap.ker π = Fsub := by
      ext x
      rw [LinearMap.mem_ker, Subtype.ext_iff]
      refine ⟨fun h0 γ s t hγ ↦ ?_, fun hx ↦ by ext s t; exact hx lam s t (le_of_eq hlam.symm)⟩
      rcases eq_or_lt_of_le hγ with heq | hlt
      · have hγe : γ = lam := by
          rw [← Equiv.apply_symm_apply ord γ]; congr 1; exact Fin.ext heq.symm
        subst hγe
        exact congr_fun (congr_fun h0 s) t
      · exact x.2 γ s t hlt
    have hsurj : Function.Surjective π := fun X ↦ by
      let x₀ := cellTopElem d lam X.1
      let yA := e_id mu * x₀ * e_nu'
      refine ⟨⟨⟨yA, mul_mul_mem_cornerSubmodule (k := k) (e_id mu) e_nu' x₀⟩,
        mem_cellOrderFilt_mul d ord hord (step + 1) e_nu'
          (mul_mem_cellOrderFilt d ord hord (step + 1) (e_id mu)
            fun γ s' t' _ ↦ repr_cellTopElem_ne d lam X.1 (fun h ↦ by subst h; omega) s' t')⟩,
        Subtype.ext ?_⟩
      have hleft := mul_cellTopElem_sub_mem d ord hord j (e_id mu) X.1
      have hright := cellTopElem_mul_sub_mem d ord hord j (e_id nu) X.1
      change e_id mu * x₀ - cellTopElem d lam (Pm * X.1) ∈ cellOrderFilt d ord step at hleft
      change x₀ * e_nu' - cellTopElem d lam (X.1 * Qmᵀ) ∈ cellOrderFilt d ord step at hright
      rw [X.2.1] at hleft
      rw [X.2.2] at hright
      have hsub : yA - x₀ ∈ cellOrderFilt d ord step := by
        simpa [yA, x₀, sub_mul, sub_add_sub_cancel] using
          Submodule.add_mem _ (mem_cellOrderFilt_mul d ord hord step e_nu' hleft) hright
      ext s t
      have hz := hsub lam s t (le_of_eq hlam.symm)
      rw [map_sub, Finsupp.coe_sub, Pi.sub_apply, sub_eq_zero, repr_cellTopElem_self] at hz
      exact hz
    have hquot := (Submodule.quotEquivOfEq _ _ hker.symm).trans (π.quotKerEquivOfSurjective hsurj)
    have : FiniteDimensional k (vecFix k (M lam) Qmᵀ) := inferInstance
    have hq_rank : finrank k (F (step + 1) ⧸ Fsub) =
        finrank k (vecFix k (M lam) Pm) * finrank k (vecFix k (M lam) Qm) := by
      rw [hquot.finrank_eq, (matrixCornerFixEquiv (P := Pm) hQm).finrank_eq,
        Module.finrank_linearMap, finrank_vecFix_transpose hQm, mul_comm]
    have hVmu := finrank_vecFix_eq_decompEntry d hdqh P S hS_iso f hf he_idem he_iso lam mu
    have hVnu := finrank_vecFix_eq_decompEntry d hdqh P S hS_iso f hf he_idem he_iso lam nu
    dsimp only [D]
    rw [show (finrank k (F (step + 1)) : ℤ) = (finrank k (F step) : ℤ) +
        (finrank k (vecFix k (M lam) Pm) : ℤ) * (finrank k (vecFix k (M lam) Qm) : ℤ) by omega,
      hVmu, hVnu]
  -- Step 3: Telescope filtration ranks across `0..N` and reindex along `ord`.
  have htele := Finset.sum_range_sub (fun s ↦ (finrank k (F s) : ℤ)) N
  rw [hFN, hF0, finrank_top, finrank_bot, Nat.cast_zero, sub_zero] at htele
  have hsum : ∑ s ∈ Finset.range N, ((finrank k (F (s + 1)) : ℤ) - (finrank k (F s) : ℤ)) =
      ∑ j : Fin N, D (ord j) mu * D (ord j) nu := by
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs' := Finset.mem_range.mp hs
    rw [dite_eq_left hs', sub_eq_of_eq_add' (hF_step s hs')]
  rw [← htele, hsum]
  exact Fintype.sum_equiv ord _ _ fun _ ↦ rfl

private lemma antiInvolution_span_nonempty_linearEquiv {k : Type w} {A : Type u} {Λ : Type*}
    {M : Λ → Type*} [Field k] [Ring A] [Algebra k A] [PartialOrder Λ] [Finite Λ]
    [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]
    (d : CellularBasis k A M) (hdqh : d.IsQuasiHereditary)
    (P : Λ → (finiteProjectiveModules A).FullSubcategory) (S : Λ → FGModuleCat.{u} A)
    (hS_iso : ∀ μ, Nonempty ((d.CellModule μ ⧸ d.cellRadical μ) ≃ₗ[A] (S μ).obj))
    (f : ∀ μ, (P μ).obj →ₗ[A] (S μ).obj) (hf : ∀ μ, IsProjectiveCover (f μ))
    (hPe : IsExhaustiveIndecomposableProjectiveFamily P) {ν : Λ} {e : A}
    (he_idem : IsIdempotentElem e) (he_prim : IsPrimitiveIdempotent e)
    (hP_iso : Nonempty ((Ideal.span {e} : Ideal A) ≃ₗ[A] (P ν).obj)) :
    let _ : FiniteDimensional k A := Module.Finite.of_basis d.basis
    let _ : IsArtinianRing A := IsArtinianRing.of_finite k A
    Nonempty ((Ideal.span {(d.antiInvolution e).unop} : Ideal A) ≃ₗ[A] (P ν).obj) := by
  let _ : FiniteDimensional k A := Module.Finite.of_basis d.basis
  let _ : IsArtinianRing A := IsArtinianRing.of_finite k A
  let _ : Module k (P ν).obj := Module.compHom _ (algebraMap k A)
  let _ : IsScalarTower k A (P ν).obj := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have hform := d.isQuasiHereditary_iff.mp hdqh
  let e' := (d.antiInvolution e).unop
  have hprim' := isPrimitiveIdempotent_unop_antiInvolution d he_prim
  have : Module.Finite A (Ideal.span {e'} : Ideal A) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton _)
  have : Module.Projective A (Ideal.span {e'} : Ideal A) :=
    hprim'.isIdempotentElem.projective_span_singleton
  obtain ⟨μ', ⟨ψ'⟩⟩ := (isExhaustiveIndecomposableProjectiveFamily_iff P).mp hPe
    ⟨ModuleCat.of A (Ideal.span {e'} : Ideal A),
      finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩⟩
    hprim'.isIndecomposableModule
  have : FiniteDimensional k (d.CellModule ν ⧸ d.cellRadical ν) := Module.Finite.quotient k _
  obtain ⟨_, _⟩ := isNoetherian_and_isArtinian_of_tower k A (d.CellModule ν ⧸ d.cellRadical ν)
  have := (d.isSimpleModule_cellModule_quotient_iff ν).mpr (hform ν)
  have hcov (μ : Λ) := (hf μ).comp (hS_iso μ).some.symm.surjective
    (by rw [LinearEquiv.ker]; exact isSuperfluous_bot)
  have h2 := finrank_hom_antiInvolution_eq d he_idem ν
  rw [(hP_iso.some.congrLeft _ k).finrank_eq,
    (hcov ν).finrank_linearMap_eq_jordanHolderMultiplicity (d.finrank_end_cellModule_quotient
      (hform ν)), jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _
      (LinearEquiv.refl A _)] at h2
  have hμ'_eq : μ' = ν := by_contra fun hne ↦ by
    have := (d.isSimpleModule_cellModule_quotient_iff μ').mpr (hform μ')
    have h0 := (hcov μ').finrank_linearMap_eq_jordanHolderMultiplicity
      (d.finrank_end_cellModule_quotient (hform μ')) (d.CellModule ν ⧸ d.cellRadical ν)
    rw [jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule _
      (d.isEmpty_cellModule_quotient_linearEquiv_of_ne (hform ν) (Ne.symm hne)),
      ← (ψ'.congrLeft _ k).finrank_eq] at h0
    rw [h0] at h2
    omega
  subst hμ'_eq
  exact ⟨ψ'⟩

/-- **Pairwise non-isomorphism of simple quotients for quasi-hereditary cellular algebras.** Any
family `{S μ}` realizing `Δ(μ) / rad(Δ(μ)) ≃ₗ[A] S μ` is pairwise non-isomorphic. -/
theorem blockCartan_cellular_pairwise_noniso_simple {k : Type w} {A : Type u} {Λ : Type v}
    {M : Λ → Type*} [Field k] [Ring A] [Algebra k A] [PartialOrder Λ] [∀ μ, Fintype (M μ)]
    [∀ μ, DecidableEq (M μ)] (d : TauCeti.CellularBasis k A M) (hdqh : d.IsQuasiHereditary)
    (S : Λ → FGModuleCat.{u} A)
    (hS_iso : ∀ μ, Nonempty ((d.CellModule μ ⧸ d.cellRadical μ) ≃ₗ[A] (S μ).obj)) :
    Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[A] S j) := fun i j hij ↦
  ⟨fun e ↦ (d.isEmpty_cellModule_quotient_linearEquiv_of_ne
    ((d.isQuasiHereditary_iff.mp hdqh) i) hij).false
    (((hS_iso i).some.trans e).trans (hS_iso j).some.symm)⟩

/-- **Exhaustiveness of simple quotients for cellular algebras.** Over a finite cell poset `Λ`,
any family `{S μ}` realizing `Δ(μ) / rad(Δ(μ)) ≃ₗ[A] S μ` is an exhaustive simple family. -/
theorem blockCartan_cellular_isExhaustiveSimpleFamily {k : Type w} {A : Type u} {Λ : Type v}
    {M : Λ → Type*} [Field k] [Ring A] [Algebra k A] [PartialOrder Λ] [Finite Λ]
    [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)] (d : TauCeti.CellularBasis k A M)
    (S : Λ → FGModuleCat.{u} A)
    (hS_iso : ∀ μ, Nonempty ((d.CellModule μ ⧸ d.cellRadical μ) ≃ₗ[A] (S μ).obj)) :
    TauCeti.IsExhaustiveSimpleFamily S :=
  (isExhaustiveSimpleFamily_iff S).mpr fun T _ ↦
    let ⟨mu, _, ⟨e⟩⟩ := d.exists_cellForm_ne_zero_and_nonempty_linearEquiv T.obj
    ⟨mu, ⟨e.symm.trans (hS_iso mu).some⟩⟩

/-- **Quasi-hereditary cellular BGG factorization theorem.** For a quasi-hereditary cellular
`k`-algebra with poset `Λ`, decomposition matrix `D`, and Cartan matrix `C`, `D` is poset upper
unitriangular, `C = Dᵀ * D`, `Cᵀ = C`, `(C.reindex OrderDual.toDual OrderDual.toDual)` is BGG
symmetric (`PaperLib.Matrix.IsBGGSymmetricCartan`), and `C.det = 1`. -/
theorem blockCartan_cellular_cartanMatrix_eq_decompTransposeMul {k : Type w} {A : Type u}
    {Λ : Type v} {M : Λ → Type*} [Field k] [Ring A] [Algebra k A] [PartialOrder Λ]
    [Fintype Λ] [DecidableEq Λ] [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]
    (d : TauCeti.CellularBasis k A M) (hdqh : d.IsQuasiHereditary)
    (P : Λ → (TauCeti.finiteProjectiveModules A).FullSubcategory)
    (S : Λ → FGModuleCat.{u} A) [∀ μ, IsSimpleModule A (S μ)]
    (hS_iso : ∀ μ, Nonempty ((d.CellModule μ ⧸ d.cellRadical μ) ≃ₗ[A] (S μ).obj))
    (f : ∀ μ, (P μ).obj →ₗ[A] (S μ).obj) (hf : ∀ μ, TauCeti.IsProjectiveCover (f μ)) :
    let _ : FiniteDimensional k A := Module.Finite.of_basis d.basis
    let _ : IsArtinianRing A := IsArtinianRing.of_finite k A
    let hSn := blockCartan_cellular_pairwise_noniso_simple d hdqh S hS_iso
    let hSe := blockCartan_cellular_isExhaustiveSimpleFamily d S hS_iso
    let C := TauCeti.cartanMatrix P S
      (blockCartan_isIndecomposable_of_isProjectiveCover P S f hf)
      (blockCartan_pairwise_noniso_projective_of_isProjectiveCover P S hSn f hf)
      (blockCartan_isExhaustiveProjective_of_isProjectiveCover P S hSe f hf) hSn hSe
    let D := cellularDecompositionMatrix d
    PaperLib.Matrix.IsPosetUpperUnitriangular D ∧ C = Dᵀ * D ∧ Cᵀ = C ∧
      PaperLib.Matrix.IsBGGSymmetricCartan (C.reindex OrderDual.toDual OrderDual.toDual) ∧
      C.det = 1 := by
  let _ : FiniteDimensional k A := Module.Finite.of_basis d.basis
  let _ : IsArtinianRing A := IsArtinianRing.of_finite k A
  let _ : ∀ μ, Module k (P μ).obj := fun _ ↦ Module.compHom _ (algebraMap k A)
  let _ : ∀ μ, IsScalarTower k A (P μ).obj := fun _ ↦
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  -- Step 1: Assemble projective-cover family invariants and primitive idempotent representatives.
  have hform := d.isQuasiHereditary_iff.mp hdqh
  have hSn := blockCartan_cellular_pairwise_noniso_simple d hdqh S hS_iso
  have hSe := blockCartan_cellular_isExhaustiveSimpleFamily d S hS_iso
  have hind := blockCartan_isIndecomposable_of_isProjectiveCover P S f hf
  have hPn := blockCartan_pairwise_noniso_projective_of_isProjectiveCover P S hSn f hf
  have hPe := blockCartan_isExhaustiveProjective_of_isProjectiveCover P S hSe f hf
  let C := cartanMatrix P S hind hPn hPe hSn hSe
  let D := cellularDecompositionMatrix d
  have hcov (μ : Λ) := (hf μ).comp (hS_iso μ).some.symm.surjective
    (by rw [LinearEquiv.ker]; exact isSuperfluous_bot)
  obtain ⟨m, e, he, hprim⟩ := exists_completeOrthogonalIdempotents_isPrimitiveIdempotent A
  choose idx hidx using fun μ : Λ ↦
    have := (finiteProjectiveModules_iff.mp (P μ).property).1
    let ⟨a, ⟨ψ⟩⟩ := he.exists_nonempty_linearEquiv_span_singleton hprim (P μ).obj (hind μ)
    (⟨a, ⟨ψ.symm⟩⟩ : ∃ a : Fin m, Nonempty ((Ideal.span {e a} : Ideal A) ≃ₗ[A] (P μ).obj))
  let e_id : Λ → A := fun μ ↦ e (idx μ)
  have he_i (μ : Λ) : IsIdempotentElem (e_id μ) := he.idem (idx μ)
  -- Step 2: Identify `A ι(e_ν) ≃ P_ν` and compute `C = Dᵀ * D` via corner filtration ranks.
  have he_anti (ν : Λ) :
      Nonempty ((Ideal.span {(d.antiInvolution (e_id ν)).unop} : Ideal A) ≃ₗ[A] (P ν).obj) :=
    antiInvolution_span_nonempty_linearEquiv d hdqh P S hS_iso f hf hPe (he_i ν)
      (hprim (idx ν)) (hidx ν)
  have hD := cellularDecompositionMatrix_isPosetUpperUnitriangular d hdqh
  have hC_eq : C = Dᵀ * D := by
    ext μ ν
    dsimp only [C]
    rw [cartanMatrix_apply]
    have := (finiteProjectiveModules_iff.mp (P ν).property).1
    have : FiniteDimensional k (P ν).obj := Module.Finite.trans A (P ν).obj
    obtain ⟨_, _⟩ := isNoetherian_and_isArtinian_of_tower A A (P ν).obj
    have := (d.isSimpleModule_cellModule_quotient_iff μ).mpr (hform μ)
    have hHc : ((P μ).obj →ₗ[A] (P ν).obj) ≃ₗ[k]
        cornerSubmodule k (e_id μ) (d.antiInvolution (e_id ν)).unop :=
      (((hidx μ).some.symm.congrLeft (P ν).obj k).trans
        (LinearEquiv.homCongrRight k (he_anti ν).some.symm)).trans
          (spanSingletonHomEquivCorner (k := k) (he_i μ))
    change (jordanHolderMultiplicity A (P ν).obj (S μ).obj : ℤ) = _
    rw [jordanHolderMultiplicity_congr (hS_iso μ).some.symm,
      ← (hcov μ).finrank_linearMap_eq_jordanHolderMultiplicity (d.finrank_end_cellModule_quotient
        (hform μ)) (P ν).obj, hHc.finrank_eq,
      finrank_cornerSubmodule_antiInvolution_eq_sum d hdqh P S hS_iso f hf he_i hidx μ ν]
    simp [D, Matrix.mul_apply, Matrix.transpose_apply]
  -- Step 3: Deduce Cartan symmetry, dual-order BGG symmetry, and unimodularity.
  have hBGG :
      PaperLib.Matrix.IsBGGSymmetricCartan (C.reindex OrderDual.toDual OrderDual.toDual) :=
    PaperLib.Matrix.isBGGSymmetricCartan_iff.mpr
      ⟨Dᵀ.reindex OrderDual.toDual OrderDual.toDual,
        PaperLib.Matrix.isPosetLowerUnitriangular_iff_orderDual.mp
        (PaperLib.Matrix.isPosetLowerUnitriangular_transpose_iff.mpr hD), by
        ext a b
        rw [Matrix.mul_apply, Matrix.reindex_apply, hC_eq]
        simp only [Matrix.submatrix_apply, Matrix.transpose_apply]
        exact Fintype.sum_equiv OrderDual.ofDual _ _ fun _ ↦ rfl⟩
  change PaperLib.Matrix.IsPosetUpperUnitriangular D ∧ C = Dᵀ * D ∧ Cᵀ = C ∧
    PaperLib.Matrix.IsBGGSymmetricCartan (C.reindex OrderDual.toDual OrderDual.toDual) ∧
    C.det = 1
  exact ⟨hD, hC_eq, by rw [hC_eq, Matrix.transpose_mul, Matrix.transpose_transpose], hBGG,
    by rw [hC_eq, Matrix.det_mul, Matrix.det_transpose, hD.det_eq_one, one_mul]⟩

private lemma exists_small_isSimpleModule {A : Type u} [Ring A] (T : Type*) [AddCommGroup T]
    [Module A T] [IsSimpleModule A T] :
    ∃ (S_obj : Type u) (_ : AddCommGroup S_obj) (_ : Module A S_obj)
      (_ : Module.Finite A S_obj), Nonempty (T ≃ₗ[A] S_obj) := by
  have := IsSimpleModule.nontrivial A T
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : T)
  let φ : A →ₗ[A] T := LinearMap.toSpanSingleton A T x₀
  exact ⟨A ⧸ LinearMap.ker φ, inferInstance, inferInstance, inferInstance,
    ⟨(φ.quotKerEquivOfSurjective (IsSimpleModule.toSpanSingleton_surjective A hx₀)).symm⟩⟩

/-- **Existence of projective covers and BGG factorization for quasi-hereditary cellular
algebras.** Every quasi-hereditary cellular `k`-algebra admits a canonical simple family,
projective covers `P μ → L μ`, and BGG Cartan factorization `C = Dᵀ * D`. -/
theorem blockCartan_cellular_exists_projectiveCover_cartanFactorization {k : Type w} {A : Type u}
    {Λ : Type v} {M : Λ → Type*} [Field k] [Ring A] [Algebra k A] [PartialOrder Λ] [Fintype Λ]
    [DecidableEq Λ] [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)] (d : TauCeti.CellularBasis k A M)
    (hdqh : d.IsQuasiHereditary) :
    let _ : FiniteDimensional k A := Module.Finite.of_basis d.basis
    let _ : IsArtinianRing A := IsArtinianRing.of_finite k A
    ∃ (S : Λ → FGModuleCat.{u} A) (_hS : ∀ μ, IsSimpleModule A (S μ))
      (_hS_iso : ∀ μ, Nonempty ((d.CellModule μ ⧸ d.cellRadical μ) ≃ₗ[A] (S μ).obj))
      (P : Λ → (TauCeti.finiteProjectiveModules A).FullSubcategory)
      (f : ∀ μ, (P μ).obj →ₗ[A] (S μ).obj) (_hf : ∀ μ, TauCeti.IsProjectiveCover (f μ))
      (hind : ∀ μ, TauCeti.IsIndecomposableModule A (P μ).obj)
      (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[A] ↥(P j).obj))
      (hPexh : TauCeti.IsExhaustiveIndecomposableProjectiveFamily P)
      (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[A] S j))
      (hSexh : TauCeti.IsExhaustiveSimpleFamily S),
      let C := TauCeti.cartanMatrix P S hind hPnoniso hPexh hSnoniso hSexh
      let D := cellularDecompositionMatrix d
      PaperLib.Matrix.IsPosetUpperUnitriangular D ∧ C = Dᵀ * D ∧ Cᵀ = C ∧
        PaperLib.Matrix.IsBGGSymmetricCartan (C.reindex OrderDual.toDual OrderDual.toDual) ∧
        C.det = 1 := by
  let _ : FiniteDimensional k A := Module.Finite.of_basis d.basis
  let _ : IsArtinianRing A := IsArtinianRing.of_finite k A
  have hform := d.isQuasiHereditary_iff.mp hdqh
  choose S_obj _ _ hS_fin hS_iso using fun μ : Λ ↦
    @exists_small_isSimpleModule A _ (d.CellModule μ ⧸ d.cellRadical μ) _ _
      ((d.isSimpleModule_cellModule_quotient_iff μ).mpr (hform μ))
  have hS_simple (μ : Λ) : IsSimpleModule A (S_obj μ) :=
    have := (d.isSimpleModule_cellModule_quotient_iff μ).mpr (hform μ)
    IsSimpleModule.congr (hS_iso μ).some.symm
  let S : Λ → FGModuleCat.{u} A :=
    fun μ ↦ ⟨ModuleCat.of A (S_obj μ), (ModuleCat.isFG_iff _).mpr (hS_fin μ)⟩
  choose P_sub hf using fun μ ↦ exists_isProjectiveCover_of_finite k A (S μ).obj
  let f : ∀ μ, (ModuleCat.of A (P_sub μ) : ModuleCat.{u} A) →ₗ[A] (S μ).obj :=
    fun μ ↦ Finsupp.linearCombination A id ∘ₗ (P_sub μ).subtype
  let P : Λ → (finiteProjectiveModules A).FullSubcategory := fun μ ↦
    ⟨ModuleCat.of A (P_sub μ), finiteProjectiveModules_iff.mpr ⟨(hf μ).finite, (hf μ).projective⟩⟩
  have hSn := blockCartan_cellular_pairwise_noniso_simple d hdqh S hS_iso
  have hSe := blockCartan_cellular_isExhaustiveSimpleFamily d S hS_iso
  exact ⟨S, hS_simple, hS_iso, P, f, hf,
    blockCartan_isIndecomposable_of_isProjectiveCover P S f hf,
    blockCartan_pairwise_noniso_projective_of_isProjectiveCover P S hSn f hf,
    blockCartan_isExhaustiveProjective_of_isProjectiveCover P S hSe f hf, hSn, hSe,
    blockCartan_cellular_cartanMatrix_eq_decompTransposeMul d hdqh P S hS_iso f hf⟩

/-! ### Section 3: Non-Vacuity Witness -/

section Witnesses

private theorem blockCartan_matrixFinTwo_cellular_witness (k : Type u) [Field k] :
    let d := (TauCeti.GradedCellularBasis.matrix k (Fin 2)).toCellularBasis
    d.IsQuasiHereditary ∧
    ∃ (S : Unit → FGModuleCat.{u} (Matrix (Fin 2) (Fin 2) k))
      (_ : ∀ μ, IsSimpleModule (Matrix (Fin 2) (Fin 2) k) (S μ))
      (P : Unit → (TauCeti.finiteProjectiveModules (Matrix (Fin 2) (Fin 2) k)).FullSubcategory)
      (f : ∀ μ, (P μ).obj →ₗ[Matrix (Fin 2) (Fin 2) k] (S μ).obj)
      (_ : ∀ μ, TauCeti.IsProjectiveCover (f μ))
      (hind : ∀ μ, TauCeti.IsIndecomposableModule (Matrix (Fin 2) (Fin 2) k) (P μ).obj)
      (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[Matrix (Fin 2) (Fin 2) k] ↥(P j).obj))
      (hPexh : TauCeti.IsExhaustiveIndecomposableProjectiveFamily P)
      (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[Matrix (Fin 2) (Fin 2) k] S j))
      (hSexh : TauCeti.IsExhaustiveSimpleFamily S),
      let _ : IsArtinianRing (Matrix (Fin 2) (Fin 2) k) := IsArtinianRing.of_finite k _
      let C := TauCeti.cartanMatrix P S hind hPnoniso hPexh hSnoniso hSexh
      cellularDecompositionMatrix d = 1 ∧ C = 1 ∧ C.det = 1 := by
  let d := (GradedCellularBasis.matrix k (Fin 2)).toCellularBasis
  have hdqh : d.IsQuasiHereditary := GradedCellularBasis.isQuasiHereditary_matrix k (Fin 2)
  obtain ⟨S, hS, _, P, f, hf, hind, hPnoniso, hPexh, hSnoniso, hSexh, hD, hC, _, _, hdet⟩ :=
    blockCartan_cellular_exists_projectiveCover_cartanFactorization d hdqh
  have hD1 : cellularDecompositionMatrix d = 1 := by
    ext ⟨⟩ ⟨⟩
    simpa using (PaperLib.Matrix.isPosetUpperUnitriangular_iff.mp hD).2 ()
  exact ⟨hdqh, S, hS, P, f, hf, hind, hPnoniso, hPexh, hSnoniso, hSexh, hD1,
    by rw [hC, hD1, Matrix.transpose_one, Matrix.mul_one], hdet⟩

end Witnesses

end PaperLib.RepresentationTheory.ArtinAlgebra
