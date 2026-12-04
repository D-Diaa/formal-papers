/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Data.Fintype.Pi

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Edge Signings, Signed Adjacency Spectra, Switching Equivalence, and Signing Conjectures

This module develops the foundational theory of `±1` edge signings `SimpleGraph.EdgeSigning` on
undirected simple graphs:

1. **Edge signings as an abelian `2`-group (`SimpleGraph.EdgeSigning`)**:
   functions `σ : Sym2 V → ℤ` taking values in `{-1, 1}` on `G.edgeSet` and `0` elsewhere, with
   pointwise `CommGroup` structure (`σ * σ = 1`), constant signings `1` and `negOne`, finite
   enumeration `Fintype.card G.EdgeSigning = 2 ^ #G.edgeFinset`, and isomorphism pushforward
   `SimpleGraph.Iso.mapEdgeSigning`.
2. **Signed adjacency matrices and Hadamard identities (`SimpleGraph.signingAdjMatrix`)**:
   symmetry, real Hermiticity, recovery of `±A(G)` at `1` and `negOne`, the Hadamard identity
   `G.signingAdjMatrix (σ₁ * σ₂) R = G.signingAdjMatrix σ₁ R ⊙ G.signingAdjMatrix σ₂ R`, ring
   homomorphism covariance, and isomorphism reindexing.
3. **Switching equivalence and signed spectral radius**:
   `SimpleGraph.AreSwitchingEquivalent`, its equivalence-relation and diagonal `±1` conjugation
   characterizations, characteristic polynomial and `SimpleGraph.signedSpectralRadius` invariance,
   and bipartite signed spectral symmetry (`minEigenvalue = -maxEigenvalue`, `ρ = λ_max`).
4. **Good signings and canonical open conjectures**:
   `SimpleGraph.IsGoodSigning` (`1 ≤ G.maxDegree` and `ρ(G^σ) ≤ 2 √(Δ(G) - 1)`), automatic bound
   `2 ≤ G.maxDegree`, regular specialization, switching/isomorphism invariance, the canonical
   `Prop` definitions `SimpleGraph.BiluLinialConjecture` (2006) and
   `SimpleGraph.GregorySigningConjecture` (2012) with universe-polymorphic equivalences and the
   implication `GregorySigningConjecture → BiluLinialConjecture`, plus concrete witnesses on
   `completeGraph (Fin 2)` and `completeGraph (Fin 3)`.

## Main declarations

- `SimpleGraph.EdgeSigning`, `SimpleGraph.EdgeSigning.negOne`,
  `SimpleGraph.EdgeSigning.edgeSigningEquivFunBool`, `SimpleGraph.card_edgeSigning`,
  `SimpleGraph.Iso.mapEdgeSigning`.
- `SimpleGraph.signingAdjMatrix`, `SimpleGraph.isSymm_signingAdjMatrix`,
  `SimpleGraph.isHermitian_signingAdjMatrix_real`, `SimpleGraph.signingAdjMatrix_one`,
  `SimpleGraph.signingAdjMatrix_negOne`, `SimpleGraph.signingAdjMatrix_mul`,
  `SimpleGraph.signingAdjMatrix_hadamard_self`, `SimpleGraph.Iso.reindex_signingAdjMatrix`.
- `SimpleGraph.AreSwitchingEquivalent`,
  `SimpleGraph.areSwitchingEquivalent_iff_exists_diagonal_conj`,
  `SimpleGraph.AreSwitchingEquivalent.charpoly_signingAdjMatrix_eq`,
  `SimpleGraph.signedSpectralRadius`, `SimpleGraph.AreSwitchingEquivalent.signedSpectralRadius_eq`,
  `SimpleGraph.Iso.signedSpectralRadius_eq`.
- `SimpleGraph.IsBipartite.exists_diagonal_conj_signingAdjMatrix_eq_neg`,
  `SimpleGraph.IsBipartite.minEigenvalue_signingAdjMatrix_eq_neg_maxEigenvalue`,
  `SimpleGraph.IsBipartite.signedSpectralRadius_eq_maxEigenvalue`.
- `SimpleGraph.IsGoodSigning`, `SimpleGraph.IsGoodSigning.two_le_maxDegree`,
  `SimpleGraph.IsRegularOfDegree.isGoodSigning_iff`, `SimpleGraph.BiluLinialConjecture`,
  `SimpleGraph.GregorySigningConjecture`, `SimpleGraph.biluLinialConjecture_iff_forall_fintype`,
  `SimpleGraph.gregorySigningConjecture_iff_forall_fintype`,
  `SimpleGraph.biluLinialConjecture_of_gregorySigningConjecture`.
- `SimpleGraph.signedSpectralRadius_completeGraph_fin_two`,
  `SimpleGraph.not_isGoodSigning_completeGraph_fin_two`,
  `SimpleGraph.isGoodSigning_one_completeGraph_fin_three`,
  `SimpleGraph.not_areSwitchingEquivalent_one_negOne_completeGraph_fin_three`.
-/

@[expose] public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. Edge Signings as an Abelian 2-Group -/

/-- A `±1` edge signing of a simple graph `G`, represented as a function `Sym2 V → ℤ` taking
values in `{-1, 1}` on `G.edgeSet` and `0` elsewhere. -/
@[ext]
structure EdgeSigning {V : Type*} (G : SimpleGraph V) where
  /-- Underlying `{-1, 0, 1}`-valued function on unordered vertex pairs. -/
  toFun : Sym2 V → ℤ
  /-- Every edge of `G` receives sign `1` or `-1`. -/
  mem_pm_one : ∀ ⦃e : Sym2 V⦄, e ∈ G.edgeSet → toFun e = 1 ∨ toFun e = -1
  /-- Every non-edge pair receives value `0`. -/
  eq_zero_of_notMem : ∀ ⦃e : Sym2 V⦄, e ∉ G.edgeSet → toFun e = 0

namespace EdgeSigning

section Basic

variable {V : Type*} {G : SimpleGraph V}

/-- `EdgeSigning G` embeds into `DFunLike` as a function `Sym2 V → ℤ`. -/
instance : DFunLike (EdgeSigning G) (Sym2 V) (fun _ ↦ ℤ) where
  coe := EdgeSigning.toFun
  coe_injective := fun σ₁ σ₂ h ↦ by cases σ₁; cases σ₂; congr

/-- Extensionality on `G.edgeSet`: two edge signings of `G` coincide if they agree on all edges of
`G`. -/
theorem ext_edgeSet {σ₁ σ₂ : EdgeSigning G} (h : ∀ e ∈ G.edgeSet, σ₁ e = σ₂ e) : σ₁ = σ₂ := by
  ext e
  by_cases he : e ∈ G.edgeSet
  · exact h e he
  · rw [σ₁.eq_zero_of_notMem he, σ₂.eq_zero_of_notMem he]

/-- On any edge `e ∈ G.edgeSet`, an edge signing takes value `1` or `-1`. -/
theorem apply_mem_pm_one (σ : EdgeSigning G) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    σ e = 1 ∨ σ e = -1 :=
  σ.mem_pm_one he

/-- On any pair `e ∉ G.edgeSet`, an edge signing takes value `0`. -/
@[simp]
theorem apply_of_notMem (σ : EdgeSigning G) {e : Sym2 V} (he : e ∉ G.edgeSet) : σ e = 0 :=
  σ.eq_zero_of_notMem he

/-- On adjacent vertices `u` and `v`, an edge signing takes value `1` or `-1`. -/
theorem apply_adj_pm_one (σ : EdgeSigning G) {u v : V} (h : G.Adj u v) :
    σ s(u, v) = 1 ∨ σ s(u, v) = -1 :=
  σ.mem_pm_one (G.mem_edgeSet.mpr h)

/-- On non-adjacent vertices `u` and `v`, an edge signing takes value `0`. -/
theorem apply_of_not_adj (σ : EdgeSigning G) {u v : V} (h : ¬ G.Adj u v) : σ s(u, v) = 0 :=
  σ.eq_zero_of_notMem (mt G.mem_edgeSet.mp h)

/-- On any diagonal pair `s(u, u)`, an edge signing takes value `0`. -/
theorem apply_self (σ : EdgeSigning G) (u : V) : σ s(u, u) = 0 :=
  σ.apply_of_not_adj G.irrefl

/-- The square of `σ e` on any edge `e ∈ G.edgeSet` equals `1`. -/
@[simp]
theorem sq_of_mem_edgeSet (σ : EdgeSigning G) {e : Sym2 V} (he : e ∈ G.edgeSet) : σ e ^ 2 = 1 := by
  rcases σ.apply_mem_pm_one he with h | h <;> simp [h]

/-- On any edge `e ∈ G.edgeSet`, `σ e * σ e = 1`. -/
@[simp]
theorem mul_self_of_mem_edgeSet (σ : EdgeSigning G) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    σ e * σ e = 1 := by
  rcases σ.apply_mem_pm_one he with h | h <;> simp [h]

/-- On any adjacent pair `u, v`, `σ s(u, v) ^ 2 = 1`. -/
theorem sq_of_adj (σ : EdgeSigning G) {u v : V} (h : G.Adj u v) : σ s(u, v) ^ 2 = 1 :=
  σ.sq_of_mem_edgeSet (G.mem_edgeSet.mpr h)

/-- On any edge `e ∈ G.edgeSet`, `σ e ≠ 0`. -/
theorem ne_zero_of_mem_edgeSet (σ : EdgeSigning G) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    σ e ≠ 0 := by
  rcases σ.apply_mem_pm_one he with h | h <;> simp [h]

/-- The trivial all-ones edge signing `1` assigning `1` to every edge of `G`. -/
noncomputable instance instOne : One (EdgeSigning G) where
  one :=
    { toFun := fun e ↦ @ite _ (e ∈ G.edgeSet) (Classical.propDecidable _) 1 0
      mem_pm_one := fun e he ↦ Or.inl (by simp [he])
      eq_zero_of_notMem := fun e he ↦ by simp [he] }

/-- Evaluation of the trivial all-ones signing `1` on an edge `e ∈ G.edgeSet`. -/
@[simp]
theorem one_apply_of_mem {e : Sym2 V} (he : e ∈ G.edgeSet) : (1 : EdgeSigning G) e = 1 := by
  change @ite _ (e ∈ G.edgeSet) (Classical.propDecidable _) 1 0 = 1
  simp [he]

/-- Evaluation of the trivial all-ones signing `1` on an adjacent pair. -/
theorem one_apply_adj {u v : V} (h : G.Adj u v) : (1 : EdgeSigning G) s(u, v) = 1 :=
  one_apply_of_mem (G.mem_edgeSet.mpr h)

/-- Pointwise multiplication of edge signings on `G`. -/
instance instMul : Mul (EdgeSigning G) where
  mul σ₁ σ₂ :=
    { toFun := fun e ↦ σ₁ e * σ₂ e
      mem_pm_one := fun e he ↦ by
        rcases σ₁.apply_mem_pm_one he with h₁ | h₁ <;>
          rcases σ₂.apply_mem_pm_one he with h₂ | h₂ <;> simp [h₁, h₂]
      eq_zero_of_notMem := fun e he ↦ by rw [σ₁.apply_of_notMem he, zero_mul] }

/-- Pointwise evaluation of the product `σ₁ * σ₂` of two edge signings. -/
@[simp, grind =]
theorem mul_apply (σ₁ σ₂ : EdgeSigning G) (e : Sym2 V) : (σ₁ * σ₂) e = σ₁ e * σ₂ e :=
  rfl

/-- Multiplicative inverse on `EdgeSigning G` (identity map since `σ * σ = 1`). -/
instance instInv : Inv (EdgeSigning G) where
  inv σ := σ

/-- Every edge signing is its own inverse (`σ⁻¹ = σ`). -/
@[simp]
theorem inv_eq_self (σ : EdgeSigning G) : σ⁻¹ = σ :=
  rfl

/-- Commutative `2`-group structure on `EdgeSigning G` under pointwise multiplication. -/
noncomputable instance instCommGroup : CommGroup (EdgeSigning G) where
  mul_assoc σ₁ σ₂ σ₃ := by ext e; exact Int.mul_assoc (σ₁ e) (σ₂ e) (σ₃ e)
  one_mul σ := ext_edgeSet fun e he ↦ by simp [one_apply_of_mem he]
  mul_one σ := ext_edgeSet fun e he ↦ by simp [one_apply_of_mem he]
  inv_mul_cancel σ := ext_edgeSet fun e he ↦ by
    simp [one_apply_of_mem he, σ.mul_self_of_mem_edgeSet he]
  mul_comm σ₁ σ₂ := by ext e; exact Int.mul_comm (σ₁ e) (σ₂ e)

/-- Squaring any edge signing yields the all-ones signing `1`. -/
@[simp]
theorem mul_self_eq_one (σ : EdgeSigning G) : σ * σ = 1 :=
  ext_edgeSet fun e he ↦ by simp [one_apply_of_mem he, σ.mul_self_of_mem_edgeSet he]

/-- The constant `-1` edge signing of `G`. -/
noncomputable def negOne (G : SimpleGraph V) : EdgeSigning G where
  toFun := fun e ↦ @ite _ (e ∈ G.edgeSet) (Classical.propDecidable _) (-1) 0
  mem_pm_one := fun _ he ↦ Or.inr (by simp [he])
  eq_zero_of_notMem := fun _ he ↦ by simp [he]

/-- Definitional unfolding of `SimpleGraph.EdgeSigning.negOne`. -/
theorem negOne_def (G : SimpleGraph V) (e : Sym2 V) :
    negOne G e = @ite _ (e ∈ G.edgeSet) (Classical.propDecidable _) (-1) 0 :=
  rfl

/-- Evaluation of `negOne G` on an edge `e ∈ G.edgeSet`. -/
@[simp]
theorem negOne_apply_of_mem {e : Sym2 V} (he : e ∈ G.edgeSet) : negOne G e = -1 := by
  change @ite _ (e ∈ G.edgeSet) (Classical.propDecidable _) (-1) 0 = -1
  simp [he]

/-- Evaluation of `negOne G` on an adjacent pair. -/
theorem negOne_apply_adj {u v : V} (h : G.Adj u v) : negOne G s(u, v) = -1 :=
  negOne_apply_of_mem (G.mem_edgeSet.mpr h)

/-- Multiplying `negOne G` by itself yields `1`. -/
theorem negOne_mul_negOne (G : SimpleGraph V) : negOne G * negOne G = 1 :=
  mul_self_eq_one (negOne G)

/-- Canonical equivalence between `G.EdgeSigning` and Boolean functions `G.edgeSet → Bool`
recording whether each edge has sign `+1`. -/
noncomputable def edgeSigningEquivFunBool (G : SimpleGraph V) :
    EdgeSigning G ≃ (G.edgeSet → Bool) where
  toFun σ e := @decide (σ e.1 = 1) (Classical.propDecidable _)
  invFun f :=
    { toFun := fun e ↦ @dite _ (e ∈ G.edgeSet) (Classical.propDecidable _)
        (fun h ↦ if f ⟨e, h⟩ then 1 else -1) (fun _ ↦ 0)
      mem_pm_one := fun e he ↦ by
        simp only [he, ↓reduceDIte]
        cases f ⟨e, he⟩ <;> simp
      eq_zero_of_notMem := fun e he ↦ by simp [he] }
  left_inv σ := ext_edgeSet fun e he ↦ by
    change (@dite _ (e ∈ G.edgeSet) (Classical.propDecidable _)
      (fun h ↦ if @decide (σ e = 1) (Classical.propDecidable _) then 1 else -1) (fun _ ↦ 0)) = σ e
    simp only [he, ↓reduceDIte]
    rcases σ.apply_mem_pm_one he with h | h <;> simp [h]
  right_inv f := funext fun ⟨e, he⟩ ↦ by
    change @decide
      ((@dite _ (e ∈ G.edgeSet) (Classical.propDecidable _)
        (fun h ↦ if f ⟨e, h⟩ then 1 else -1) (fun _ ↦ 0)) = 1)
      (Classical.propDecidable _) = f ⟨e, he⟩
    simp only [he, ↓reduceDIte]
    cases hf : f ⟨e, he⟩ <;> simp

/-- Forward evaluation of `edgeSigningEquivFunBool`. -/
@[simp]
theorem edgeSigningEquivFunBool_apply (σ : EdgeSigning G) (e : G.edgeSet) :
    edgeSigningEquivFunBool G σ e = @decide (σ e.1 = 1) (Classical.propDecidable _) :=
  rfl

/-- `EdgeSigning G` is finite whenever `G.edgeSet` is finite. -/
noncomputable instance instFintype [Fintype G.edgeSet] : Fintype (EdgeSigning G) := by
  classical
  exact Fintype.ofEquiv (G.edgeSet → Bool) (edgeSigningEquivFunBool G).symm

end Basic

end EdgeSigning

/-- On a finite simple graph, the number of edge signings equals `2 ^ #G.edgeFinset`. -/
theorem card_edgeSigning {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet] :
    Fintype.card (EdgeSigning G) = 2 ^ Finset.card G.edgeFinset := by
  classical
  rw [Fintype.card_congr (EdgeSigning.edgeSigningEquivFunBool G), Fintype.card_fun,
    Fintype.card_bool, SimpleGraph.card_edgeSet]

/-- A graph isomorphism `e : G ≃g H` induces a multiplicative group isomorphism between edge
signings of `G` and `H`. -/
def Iso.mapEdgeSigning {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    EdgeSigning G ≃* EdgeSigning H where
  toFun σ :=
    { toFun := fun x ↦ σ (x.map e.symm)
      mem_pm_one := fun _ hx ↦ σ.apply_mem_pm_one (e.symm.map_mem_edgeSet_iff.mpr hx)
      eq_zero_of_notMem := fun _ hx ↦
        σ.apply_of_notMem (mt e.symm.map_mem_edgeSet_iff.mp hx) }
  invFun τ :=
    { toFun := fun x ↦ τ (x.map e)
      mem_pm_one := fun _ hx ↦ τ.apply_mem_pm_one (e.map_mem_edgeSet_iff.mpr hx)
      eq_zero_of_notMem := fun _ hx ↦
        τ.apply_of_notMem (mt e.map_mem_edgeSet_iff.mp hx) }
  left_inv σ := EdgeSigning.ext_edgeSet fun x _ ↦ by
    change σ ((x.map e).map e.symm) = σ x
    rw [Sym2.map_map]
    simp [RelIso.symm_apply_apply]
  right_inv τ := EdgeSigning.ext_edgeSet fun x _ ↦ by
    change τ ((x.map e.symm).map e) = τ x
    rw [Sym2.map_map]
    simp [RelIso.apply_symm_apply]
  map_mul' σ₁ σ₂ := by ext x; rfl

/-- Evaluation of `Iso.mapEdgeSigning e σ` on `x : Sym2 W`. -/
@[simp, grind =]
theorem Iso.mapEdgeSigning_apply {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (σ : EdgeSigning G) (x : Sym2 W) :
    e.mapEdgeSigning σ x = σ (x.map e.symm) :=
  rfl

/-- Evaluation of `(Iso.mapEdgeSigning e).symm τ` on `x : Sym2 V`. -/
@[simp, grind =]
theorem Iso.mapEdgeSigning_symm_apply {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (τ : EdgeSigning H) (x : Sym2 V) :
    e.mapEdgeSigning.symm τ x = τ (x.map e) :=
  rfl

/-- Evaluation of `Iso.mapEdgeSigning e σ` at mapped vertices `s(e u, e v)`. -/
theorem Iso.mapEdgeSigning_apply_mk {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (σ : EdgeSigning G) (u v : V) :
    e.mapEdgeSigning σ s(e u, e v) = σ s(u, v) := by
  simp

/-! ### 2. Signed Adjacency Matrices and Hadamard Product Identities -/

section SigningAdjMatrix

variable {V : Type*}

/-- The signed adjacency matrix `A(G^σ)` over `R`, with `(u, v)`-entry `(σ s(u, v) : R)`. -/
def signingAdjMatrix (G : SimpleGraph V) (σ : EdgeSigning G) (R : Type*) [AddGroupWithOne R] :
    Matrix V V R :=
  Matrix.of fun u v ↦ (σ s(u, v) : R)

/-- Definitional unfolding of `SimpleGraph.signingAdjMatrix`. -/
theorem signingAdjMatrix_def (G : SimpleGraph V) (σ : EdgeSigning G) (R : Type*)
    [AddGroupWithOne R] :
    G.signingAdjMatrix σ R = Matrix.of fun u v ↦ (σ s(u, v) : R) :=
  rfl

/-- Entrywise evaluation of `SimpleGraph.signingAdjMatrix`. -/
@[simp, grind =]
theorem signingAdjMatrix_apply (G : SimpleGraph V) (σ : EdgeSigning G) (R : Type*)
    [AddGroupWithOne R] (u v : V) :
    G.signingAdjMatrix σ R u v = (σ s(u, v) : R) :=
  rfl

/-- Diagonal entries of `SimpleGraph.signingAdjMatrix` vanish. -/
theorem signingAdjMatrix_apply_self (G : SimpleGraph V) (σ : EdgeSigning G) (R : Type*)
    [AddGroupWithOne R] (u : V) :
    G.signingAdjMatrix σ R u u = 0 := by
  simp

/-- The transpose of `G.signingAdjMatrix σ R` equals `G.signingAdjMatrix σ R`. -/
@[simp]
theorem transpose_signingAdjMatrix (G : SimpleGraph V) (σ : EdgeSigning G) (R : Type*)
    [AddGroupWithOne R] :
    (G.signingAdjMatrix σ R)ᵀ = G.signingAdjMatrix σ R := by
  ext u v
  simp [Sym2.eq_swap]

/-- `G.signingAdjMatrix σ R` is symmetric. -/
@[simp]
theorem isSymm_signingAdjMatrix (G : SimpleGraph V) (σ : EdgeSigning G) (R : Type*)
    [AddGroupWithOne R] :
    (G.signingAdjMatrix σ R).IsSymm :=
  transpose_signingAdjMatrix G σ R

/-- The real signed adjacency matrix `G.signingAdjMatrix σ ℝ` is Hermitian. -/
theorem isHermitian_signingAdjMatrix_real (G : SimpleGraph V) (σ : EdgeSigning G) :
    (G.signingAdjMatrix σ ℝ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, transpose_signingAdjMatrix]

/-- For the trivial signing `1`, `G.signingAdjMatrix 1 R` equals `G.adjMatrix R`. -/
@[simp]
theorem signingAdjMatrix_one (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [Ring R] :
    G.signingAdjMatrix 1 R = G.adjMatrix R := by
  ext u v
  by_cases huv : G.Adj u v
  · simp [huv]
  · simp [huv]

/-- For the all-`-1` signing `negOne G`, `G.signingAdjMatrix (negOne G) R` equals
`-G.adjMatrix R`. -/
@[simp]
theorem signingAdjMatrix_negOne (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [Ring R] :
    G.signingAdjMatrix (EdgeSigning.negOne G) R = -G.adjMatrix R := by
  ext u v
  by_cases huv : G.Adj u v
  · simp [huv]
  · simp [huv]

/-- On the edgeless graph `⊥`, every signed adjacency matrix is `0`. -/
@[simp]
theorem signingAdjMatrix_bot (σ : EdgeSigning (⊥ : SimpleGraph V)) (R : Type*)
    [AddGroupWithOne R] :
    (⊥ : SimpleGraph V).signingAdjMatrix σ R = 0 := by
  ext u v
  simp

/-- The signed adjacency matrix of `σ₁ * σ₂` is the Hadamard product of the signed adjacency
matrices of `σ₁` and `σ₂`. -/
theorem signingAdjMatrix_mul (G : SimpleGraph V) (σ₁ σ₂ : EdgeSigning G) (R : Type*) [Ring R] :
    G.signingAdjMatrix (σ₁ * σ₂) R = G.signingAdjMatrix σ₁ R ⊙ G.signingAdjMatrix σ₂ R := by
  ext u v
  simp [Int.cast_mul]

/-- The Hadamard square of any signed adjacency matrix equals `G.adjMatrix R`. -/
@[simp]
theorem signingAdjMatrix_hadamard_self (G : SimpleGraph V) [DecidableRel G.Adj] (σ : EdgeSigning G)
    (R : Type*) [Ring R] :
    G.signingAdjMatrix σ R ⊙ G.signingAdjMatrix σ R = G.adjMatrix R := by
  rw [← signingAdjMatrix_mul, σ.mul_self_eq_one, signingAdjMatrix_one]

/-- Applying a ring homomorphism `f : R →+* S` entrywise to `G.signingAdjMatrix σ R` yields
`G.signingAdjMatrix σ S`. -/
theorem map_signingAdjMatrix (G : SimpleGraph V) (σ : EdgeSigning G) {R S : Type*} [Ring R]
    [Ring S] (f : R →+* S) :
    (G.signingAdjMatrix σ R).map f = G.signingAdjMatrix σ S := by
  ext u v
  simp

/-- Reindexing `G.signingAdjMatrix σ R` along a graph isomorphism `e : G ≃g H` yields
`H.signingAdjMatrix (e.mapEdgeSigning σ) R`. -/
theorem Iso.reindex_signingAdjMatrix {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (σ : EdgeSigning G) (R : Type*) [AddGroupWithOne R] :
    Matrix.reindex e.toEquiv e.toEquiv (G.signingAdjMatrix σ R) =
      H.signingAdjMatrix (e.mapEdgeSigning σ) R := by
  ext u v
  rfl

end SigningAdjMatrix

/-! ### 3. Switching Equivalence and Signed Spectral Radius -/

section SwitchingAndSpectralRadius

variable {V : Type*}

/-- Two edge signings `σ₁, σ₂` of `G` are **switching-equivalent** if there exists a vertex sign
function `s : V → ℤ` with values in `{-1, 1}` such that `σ₂ s(u, v) = s u * σ₁ s(u, v) * s v`
for every edge `G.Adj u v`. -/
def AreSwitchingEquivalent (G : SimpleGraph V) (σ₁ σ₂ : EdgeSigning G) : Prop :=
  ∃ s : V → ℤ, (∀ v, s v = 1 ∨ s v = -1) ∧
    ∀ ⦃u v : V⦄, G.Adj u v → σ₂ s(u, v) = s u * σ₁ s(u, v) * s v

/-- Definitional unfolding of `SimpleGraph.AreSwitchingEquivalent`. -/
theorem areSwitchingEquivalent_def (G : SimpleGraph V) (σ₁ σ₂ : EdgeSigning G) :
    G.AreSwitchingEquivalent σ₁ σ₂ =
      (∃ s : V → ℤ, (∀ v, s v = 1 ∨ s v = -1) ∧
        ∀ ⦃u v : V⦄, G.Adj u v → σ₂ s(u, v) = s u * σ₁ s(u, v) * s v) :=
  rfl

/-- Characterization of `SimpleGraph.AreSwitchingEquivalent`. -/
@[simp, grind =]
theorem areSwitchingEquivalent_iff {G : SimpleGraph V} {σ₁ σ₂ : EdgeSigning G} :
    G.AreSwitchingEquivalent σ₁ σ₂ ↔
      ∃ s : V → ℤ, (∀ v, s v = 1 ∨ s v = -1) ∧
        ∀ ⦃u v : V⦄, G.Adj u v → σ₂ s(u, v) = s u * σ₁ s(u, v) * s v :=
  Iff.rfl

/-- Switching equivalence is reflexive. -/
theorem AreSwitchingEquivalent.refl {G : SimpleGraph V} (σ : EdgeSigning G) :
    G.AreSwitchingEquivalent σ σ :=
  ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, fun _ _ _ ↦ by ring⟩

/-- Switching equivalence is symmetric. -/
theorem AreSwitchingEquivalent.symm {G : SimpleGraph V} {σ₁ σ₂ : EdgeSigning G}
    (h : G.AreSwitchingEquivalent σ₁ σ₂) :
    G.AreSwitchingEquivalent σ₂ σ₁ := by
  obtain ⟨s, hs, heq⟩ := h
  refine ⟨s, hs, fun u v huv ↦ ?_⟩
  have hsu : s u * s u = 1 := by rcases hs u with hu | hu <;> simp [hu]
  have hsv : s v * s v = 1 := by rcases hs v with hv | hv <;> simp [hv]
  calc
    σ₁ s(u, v) = (s u * s u) * σ₁ s(u, v) * (s v * s v) := by rw [hsu, hsv, one_mul, mul_one]
    _ = s u * (s u * σ₁ s(u, v) * s v) * s v := by ring
    _ = s u * σ₂ s(u, v) * s v := by rw [heq huv]

/-- Switching equivalence is transitive. -/
theorem AreSwitchingEquivalent.trans {G : SimpleGraph V} {σ₁ σ₂ σ₃ : EdgeSigning G}
    (h₁₂ : G.AreSwitchingEquivalent σ₁ σ₂) (h₂₃ : G.AreSwitchingEquivalent σ₂ σ₃) :
    G.AreSwitchingEquivalent σ₁ σ₃ := by
  obtain ⟨s, hs, heq₁₂⟩ := h₁₂
  obtain ⟨t, ht, heq₂₃⟩ := h₂₃
  refine ⟨fun v ↦ t v * s v, fun v ↦ ?_, fun u v huv ↦ ?_⟩
  · rcases ht v with htv | htv <;> rcases hs v with hsv | hsv <;> simp [htv, hsv]
  · rw [heq₂₃ huv, heq₁₂ huv]
    ring

/-- Switching equivalence is an equivalence relation on `EdgeSigning G`. -/
theorem equivalence_areSwitchingEquivalent (G : SimpleGraph V) :
    Equivalence G.AreSwitchingEquivalent :=
  ⟨AreSwitchingEquivalent.refl, AreSwitchingEquivalent.symm, AreSwitchingEquivalent.trans⟩

/-- Switching equivalence conjugates `G.signingAdjMatrix σ₁ R` to `G.signingAdjMatrix σ₂ R` by
a `±1` diagonal matrix over any commutative ring `R`. -/
theorem AreSwitchingEquivalent.diagonal_conj_signingAdjMatrix [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {σ₁ σ₂ : EdgeSigning G} (h : G.AreSwitchingEquivalent σ₁ σ₂)
    (R : Type*) [CommRing R] :
    ∃ d : V → R, (∀ v, d v = 1 ∨ d v = -1) ∧
      Matrix.diagonal d * G.signingAdjMatrix σ₁ R * Matrix.diagonal d =
        G.signingAdjMatrix σ₂ R := by
  obtain ⟨s, hs, heq⟩ := h
  refine ⟨fun v ↦ (s v : R), fun v ↦ ?_, ?_⟩
  · rcases hs v with hv | hv <;> simp [hv]
  · ext u v
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [signingAdjMatrix_apply]
    by_cases huv : G.Adj u v
    · rw [heq huv]
      push_cast
      ring
    · simp [huv]

/-- Over `ℝ` on a finite vertex type, two edge signings are switching-equivalent if and only if
their signed adjacency matrices are conjugate by a `±1` diagonal matrix. -/
theorem areSwitchingEquivalent_iff_exists_diagonal_conj [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {σ₁ σ₂ : EdgeSigning G} :
    G.AreSwitchingEquivalent σ₁ σ₂ ↔
      ∃ d : V → ℝ, (∀ v, d v = 1 ∨ d v = -1) ∧
        Matrix.diagonal d * G.signingAdjMatrix σ₁ ℝ * Matrix.diagonal d =
          G.signingAdjMatrix σ₂ ℝ := by
  refine ⟨fun h ↦ h.diagonal_conj_signingAdjMatrix ℝ, fun ⟨d, hd, hconj⟩ ↦ ?_⟩
  refine ⟨fun v ↦ if d v = 1 then 1 else -1, fun v ↦ by dsimp only; split_ifs <;> simp,
    fun u v huv ↦ ?_⟩
  have hij := congrArg (fun M : Matrix V V ℝ ↦ M u v) hconj
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
  simp only [signingAdjMatrix_apply] at hij
  have hcast : ∀ w : V, ((if d w = 1 then (1 : ℤ) else -1 : ℤ) : ℝ) = d w := fun w ↦ by
    rcases hd w with hw | hw
    · simp [hw]
    · simp [hw, show (-1 : ℝ) ≠ 1 by norm_num]
  have hreal : (σ₂ s(u, v) : ℝ) =
      ((if d u = 1 then (1 : ℤ) else -1 : ℤ) : ℝ) * (σ₁ s(u, v) : ℝ) *
        ((if d v = 1 then (1 : ℤ) else -1 : ℤ) : ℝ) := by
    rw [hcast u, hcast v]
    exact hij.symm
  exact Int.cast_injective (α := ℝ) (by simpa [Int.cast_mul] using hreal)

private lemma diagonal_sq_eq_one {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {d : n → R} (hd : ∀ v, d v = 1 ∨ d v = -1) :
    Matrix.diagonal d * Matrix.diagonal d = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext v
  rcases hd v with hv | hv <;> simp [hv]

/-- Switching-equivalent edge signings have equal characteristic polynomials over every commutative
ring `R`. -/
theorem AreSwitchingEquivalent.charpoly_signingAdjMatrix_eq [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {σ₁ σ₂ : EdgeSigning G} (h : G.AreSwitchingEquivalent σ₁ σ₂)
    (R : Type*) [CommRing R] :
    (G.signingAdjMatrix σ₁ R).charpoly = (G.signingAdjMatrix σ₂ R).charpoly := by
  obtain ⟨d, hd, hconj⟩ := h.diagonal_conj_signingAdjMatrix R
  rw [← hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, diagonal_sq_eq_one hd, Matrix.one_mul]

/-- The real spectral radius `ρ(G^σ)` of the signed adjacency matrix `G.signingAdjMatrix σ ℝ`. -/
noncomputable def signedSpectralRadius [Fintype V] (G : SimpleGraph V) (σ : EdgeSigning G) : ℝ :=
  (G.signingAdjMatrix σ ℝ).realSpectralRadius

/-- Definitional unfolding of `SimpleGraph.signedSpectralRadius`. -/
theorem signedSpectralRadius_def [Fintype V] (G : SimpleGraph V) (σ : EdgeSigning G) :
    G.signedSpectralRadius σ = (G.signingAdjMatrix σ ℝ).realSpectralRadius :=
  rfl

/-- Nonnegativity of `SimpleGraph.signedSpectralRadius`. -/
theorem signedSpectralRadius_nonneg [Fintype V] (G : SimpleGraph V) (σ : EdgeSigning G) :
    0 ≤ G.signedSpectralRadius σ :=
  (G.signingAdjMatrix σ ℝ).realSpectralRadius_nonneg

/-- On an empty vertex type, `G.signedSpectralRadius σ = 0`. -/
@[simp]
theorem signedSpectralRadius_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V)
    (σ : EdgeSigning G) :
    G.signedSpectralRadius σ = 0 :=
  (G.signingAdjMatrix σ ℝ).realSpectralRadius_isEmpty

/-- On the edgeless graph `⊥`, `signedSpectralRadius` is `0`. -/
@[simp]
theorem signedSpectralRadius_bot [Fintype V] (σ : EdgeSigning (⊥ : SimpleGraph V)) :
    (⊥ : SimpleGraph V).signedSpectralRadius σ = 0 := by
  rw [signedSpectralRadius_def, signingAdjMatrix_bot, Matrix.realSpectralRadius_zero]

/-- For the trivial signing `1`, `G.signedSpectralRadius 1 = G.adjSpectralRadius`. -/
@[simp]
theorem signedSpectralRadius_one [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.signedSpectralRadius 1 = G.adjSpectralRadius := by
  rw [signedSpectralRadius_def, signingAdjMatrix_one, adjSpectralRadius_def]

open scoped Pointwise in
/-- For the all-`-1` signing `negOne G`, `G.signedSpectralRadius (negOne G) = G.adjSpectralRadius`.
-/
@[simp]
theorem signedSpectralRadius_negOne [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.signedSpectralRadius (EdgeSigning.negOne G) = G.adjSpectralRadius := by
  classical
  rw [signedSpectralRadius_def, signingAdjMatrix_negOne, adjSpectralRadius_def,
    Matrix.realSpectralRadius_def, Matrix.realSpectralRadius_def,
    spectralRadius_eq_of_unital, spectralRadius_eq_of_unital]
  have hmap :
      ((-G.adjMatrix ℝ).map Complex.ofRealHom : Matrix V V ℂ) =
        -((G.adjMatrix ℝ).map Complex.ofRealHom : Matrix V V ℂ) := by
    ext i j
    simp [map_neg]
  have hspec :
      spectrum ℂ ((-G.adjMatrix ℝ).map Complex.ofRealHom : Matrix V V ℂ) =
        -spectrum ℂ ((G.adjMatrix ℝ).map Complex.ofRealHom : Matrix V V ℂ) := by
    rw [hmap, spectrum.neg_eq]
  rw [hspec]
  congr 1
  refine le_antisymm (iSup₂_le fun z hz ↦ ?_) (iSup₂_le fun z hz ↦ ?_)
  · exact le_iSup₂_of_le (-z) (by simpa using hz) (by simp)
  · exact le_iSup₂_of_le (-z) (by simpa using hz) (by simp)

/-- On a nonempty finite vertex type, `G.signedSpectralRadius σ` equals
`max λ_max(A(G^σ)) (-λ_min(A(G^σ)))`. -/
theorem signedSpectralRadius_eq_max_maxEigenvalue_neg_minEigenvalue [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (σ : EdgeSigning G) :
    G.signedSpectralRadius σ =
      max (G.isSymm_signingAdjMatrix σ ℝ).maxEigenvalue
        (-(G.isSymm_signingAdjMatrix σ ℝ).minEigenvalue) := by
  rw [signedSpectralRadius_def]
  exact (G.isSymm_signingAdjMatrix σ ℝ).realSpectralRadius_eq_max_maxEigenvalue_neg_minEigenvalue

/-- Switching-equivalent edge signings have equal signed spectral radii. -/
theorem AreSwitchingEquivalent.signedSpectralRadius_eq [Fintype V] {G : SimpleGraph V}
    {σ₁ σ₂ : EdgeSigning G} (h : G.AreSwitchingEquivalent σ₁ σ₂) :
    G.signedSpectralRadius σ₁ = G.signedSpectralRadius σ₂ := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [signedSpectralRadius_isEmpty, signedSpectralRadius_isEmpty]
  · have hcp := h.charpoly_signingAdjMatrix_eq ℝ
    let hH₁ := G.isHermitian_signingAdjMatrix_real σ₁
    let hH₂ := G.isHermitian_signingAdjMatrix_real σ₂
    have heig : hH₁.eigenvalues = hH₂.eigenvalues :=
      (hH₁.eigenvalues_eq_eigenvalues_iff hH₂).mpr hcp
    rw [signedSpectralRadius_def, signedSpectralRadius_def,
      (G.isSymm_signingAdjMatrix σ₁ ℝ).realSpectralRadius_eq_max_abs_eigenvalues,
      (G.isSymm_signingAdjMatrix σ₂ ℝ).realSpectralRadius_eq_max_abs_eigenvalues]
    exact Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ by
      change |hH₁.eigenvalues i| = |hH₂.eigenvalues i|
      rw [heig]

/-- Graph isomorphisms preserve the signed adjacency spectral radius. -/
theorem Iso.signedSpectralRadius_eq {W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (σ : EdgeSigning G) :
    G.signedSpectralRadius σ = H.signedSpectralRadius (e.mapEdgeSigning σ) := by
  classical
  rw [signedSpectralRadius_def, signedSpectralRadius_def,
    Matrix.realSpectralRadius_def, Matrix.realSpectralRadius_def]
  have hreidx :
      ((H.signingAdjMatrix (e.mapEdgeSigning σ) ℝ).map Complex.ofRealHom : Matrix W W ℂ) =
        Matrix.reindex e.toEquiv e.toEquiv
          ((G.signingAdjMatrix σ ℝ).map Complex.ofRealHom : Matrix V V ℂ) := by
    rw [← e.reindex_signingAdjMatrix σ ℝ]
    ext u v
    simp
  have hspec :
      spectrum ℂ
          ((H.signingAdjMatrix (e.mapEdgeSigning σ) ℝ).map Complex.ofRealHom : Matrix W W ℂ) =
        spectrum ℂ
          ((G.signingAdjMatrix σ ℝ).map Complex.ofRealHom : Matrix V V ℂ) := by
    rw [hreidx]
    exact AlgEquiv.spectrum_eq (Matrix.reindexAlgEquiv ℂ ℂ e.toEquiv) _
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, hspec]

end SwitchingAndSpectralRadius

/-! ### 4. Bipartite Signed Spectral Symmetry -/

section BipartiteSymmetry

variable {V : Type*}

/-- For any finite bipartite simple graph `G` and any edge signing `σ`, conjugating
`G.signingAdjMatrix σ ℝ` by a `±1` diagonal matrix of a proper `2`-coloring negates it. -/
theorem IsBipartite.exists_diagonal_conj_signingAdjMatrix_eq_neg [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsBipartite) (σ : EdgeSigning G) :
    ∃ d : V → ℝ, (∀ v, d v = 1 ∨ d v = -1) ∧
      Matrix.diagonal d * G.signingAdjMatrix σ ℝ * Matrix.diagonal d =
        -G.signingAdjMatrix σ ℝ := by
  obtain ⟨c⟩ := hG
  let d : V → ℝ := fun v ↦ if c v = 0 then 1 else -1
  refine ⟨d, fun v ↦ by dsimp [d]; split_ifs <;> simp, ?_⟩
  ext u v
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.neg_apply, signingAdjMatrix_apply]
  by_cases huv : G.Adj u v
  · have hne : c u ≠ c v := c.valid huv
    have hmul : d u * d v = -1 := by
      dsimp [d]
      rcases eq_or_ne (c u) 0 with hu | hu <;> rcases eq_or_ne (c v) 0 with hv | hv
      · exact absurd (hu.trans hv.symm) hne
      · simp [hu, hv]
      · simp [hu, hv]
      · exact absurd (by omega : c u = c v) hne
    calc
      d u * (σ s(u, v) : ℝ) * d v = (d u * d v) * (σ s(u, v) : ℝ) := by ring
      _ = -(σ s(u, v) : ℝ) := by rw [hmul]; ring
  · simp [huv]

/-- For any nonempty finite bipartite simple graph `G` and any edge signing `σ`,
`λ_min(A(G^σ)) = -λ_max(A(G^σ))`. -/
theorem IsBipartite.minEigenvalue_signingAdjMatrix_eq_neg_maxEigenvalue [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.IsBipartite) (σ : EdgeSigning G) :
    (G.isSymm_signingAdjMatrix σ ℝ).minEigenvalue =
      -(G.isSymm_signingAdjMatrix σ ℝ).maxEigenvalue := by
  classical
  obtain ⟨d, hd, hconj⟩ := hG.exists_diagonal_conj_signingAdjMatrix_eq_neg σ
  let A : Matrix V V ℝ := G.signingAdjMatrix σ ℝ
  let D : Matrix V V ℝ := Matrix.diagonal d
  have hDD : D * D = 1 := diagonal_sq_eq_one hd
  have hAD : A * D = D * (-A) := by
    calc
      A * D = 1 * (A * D) := (Matrix.one_mul _).symm
      _ = D * (D * A * D) := by rw [← hDD, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = D * (-A) := by rw [hconj]
  have hsym := G.isSymm_signingAdjMatrix σ ℝ
  have conj_eig : ∀ {μ : ℝ} {v : V → ℝ}, v ⬝ᵥ v = 1 → A *ᵥ v = μ • v →
      -μ ∈ Set.Icc hsym.minEigenvalue hsym.maxEigenvalue := by
    intro μ v hv1 heig
    let w : V → ℝ := D *ᵥ v
    have hw1 : w ⬝ᵥ w = 1 := by
      have hDT : Dᵀ = D := Matrix.diagonal_transpose d
      calc
        (D *ᵥ v) ⬝ᵥ (D *ᵥ v) = (v ᵥ* Dᵀ) ⬝ᵥ (D *ᵥ v) := by
              rw [← Matrix.vecMul_transpose]
        _ = v ⬝ᵥ (Dᵀ *ᵥ (D *ᵥ v)) := by rw [← Matrix.dotProduct_mulVec]
        _ = v ⬝ᵥ (D *ᵥ (D *ᵥ v)) := by rw [hDT]
        _ = v ⬝ᵥ ((D * D) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = v ⬝ᵥ v := by rw [hDD, Matrix.one_mulVec]
        _ = 1 := hv1
    have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw1
    have hAw : A *ᵥ w = (-μ) • w := by
      calc
        A *ᵥ (D *ᵥ v) = (A * D) *ᵥ v := by rw [Matrix.mulVec_mulVec]
        _ = (D * -A) *ᵥ v := by rw [hAD]
        _ = D *ᵥ ((-A) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = D *ᵥ (-(A *ᵥ v)) := by rw [Matrix.neg_mulVec]
        _ = D *ᵥ ((-μ) • v) := by rw [heig, neg_smul]
        _ = (-μ) • (D *ᵥ v) := by rw [Matrix.mulVec_smul]
    exact hsym.eigenvalue_mem_Icc_of_mulVec_eq_smul hw_ne hAw
  obtain ⟨vmax, hvmax1, hmax⟩ := hsym.exists_unit_eigenvector_maxEigenvalue
  obtain ⟨vmin, hvmin1, hmin⟩ := hsym.exists_unit_eigenvector_minEigenvalue
  have h1 := (conj_eig hvmax1 hmax).1
  have h2 := (conj_eig hvmin1 hmin).2
  linarith

/-- For any nonempty finite bipartite simple graph `G` and any edge signing `σ`,
`G.signedSpectralRadius σ = (G.isSymm_signingAdjMatrix σ ℝ).maxEigenvalue`. -/
theorem IsBipartite.signedSpectralRadius_eq_maxEigenvalue [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.IsBipartite) (σ : EdgeSigning G) :
    G.signedSpectralRadius σ = (G.isSymm_signingAdjMatrix σ ℝ).maxEigenvalue := by
  have hsym := G.isSymm_signingAdjMatrix σ ℝ
  rw [G.signedSpectralRadius_eq_max_maxEigenvalue_neg_minEigenvalue σ,
    hG.minEigenvalue_signingAdjMatrix_eq_neg_maxEigenvalue σ, neg_neg, max_self]

end BipartiteSymmetry

/-! ### 5. Good Signings and the Bilu–Linial and Gregory Conjectures -/

section GoodSigningAndConjectures

/-- An edge signing `σ` of a finite simple graph `G` is a **good signing** if `1 ≤ G.maxDegree`
and `G.signedSpectralRadius σ ≤ 2 * Real.sqrt ((G.maxDegree : ℝ) - 1)`. -/
def IsGoodSigning {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : EdgeSigning G) : Prop :=
  1 ≤ G.maxDegree ∧ G.signedSpectralRadius σ ≤ 2 * Real.sqrt ((G.maxDegree : ℝ) - 1)

/-- Definitional unfolding of `SimpleGraph.IsGoodSigning`. -/
theorem isGoodSigning_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : EdgeSigning G) :
    G.IsGoodSigning σ =
      (1 ≤ G.maxDegree ∧ G.signedSpectralRadius σ ≤ 2 * Real.sqrt ((G.maxDegree : ℝ) - 1)) :=
  rfl

/-- Characterization of `SimpleGraph.IsGoodSigning`. -/
@[simp, grind =]
theorem isGoodSigning_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {σ : EdgeSigning G} :
    G.IsGoodSigning σ ↔
      1 ≤ G.maxDegree ∧ G.signedSpectralRadius σ ≤ 2 * Real.sqrt ((G.maxDegree : ℝ) - 1) :=
  Iff.rfl

/-- Every graph admitting a good signing has nonempty vertex type. -/
theorem IsGoodSigning.nonempty {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {σ : EdgeSigning G} (h : G.IsGoodSigning σ) : Nonempty V := by
  have hpos : 1 ≤ G.maxDegree := h.1
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  have h0 : G.maxDegree = 0 := G.maxDegree_of_subsingleton
  omega

/-- Every graph admitting a good signing has `2 ≤ G.maxDegree` (as `Δ = 1` forces `ρ(G^σ) ≥ 1 > 0`).
-/
theorem IsGoodSigning.two_le_maxDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {σ : EdgeSigning G} (h : G.IsGoodSigning σ) :
    2 ≤ G.maxDegree := by
  classical
  have hne : Nonempty V := h.nonempty
  have hpos : 1 ≤ G.maxDegree := h.1
  by_contra hlt
  have h1 : G.maxDegree = 1 := by omega
  have hρ0 : G.signedSpectralRadius σ = 0 := by
    have hle := h.2
    rw [h1] at hle
    norm_num at hle
    exact le_antisymm hle (G.signedSpectralRadius_nonneg σ)
  have hH := G.isHermitian_signingAdjMatrix_real σ
  have heig0 : hH.eigenvalues = 0 := by
    ext i
    have habs : |hH.eigenvalues i| ≤ G.signedSpectralRadius σ :=
      (G.isSymm_signingAdjMatrix σ ℝ).abs_eigenvalue_le_realSpectralRadius i
    rw [hρ0] at habs
    exact abs_nonpos_iff.mp habs
  have hA0 : G.signingAdjMatrix σ ℝ = 0 := hH.eigenvalues_eq_zero_iff.mp heig0
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  have hdeg : 0 < G.degree v := by omega
  obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v).mp hdeg
  have hentry := congrArg (fun M : Matrix V V ℝ ↦ M v w) hA0
  simp only [signingAdjMatrix_apply, Matrix.zero_apply] at hentry
  have hnz : (σ s(v, w) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (σ.ne_zero_of_mem_edgeSet hvw)
  exact hnz hentry

/-- For a nonempty `d`-regular finite simple graph, `G.IsGoodSigning σ` is equivalent to
`1 ≤ d ∧ G.signedSpectralRadius σ ≤ 2 * Real.sqrt ((d : ℝ) - 1)`. -/
theorem IsRegularOfDegree.isGoodSigning_iff {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d)
    (σ : EdgeSigning G) :
    G.IsGoodSigning σ ↔ 1 ≤ d ∧ G.signedSpectralRadius σ ≤ 2 * Real.sqrt ((d : ℝ) - 1) := by
  rw [SimpleGraph.isGoodSigning_iff, hd.maxDegree_eq]

/-- Good signings are preserved under switching equivalence. -/
theorem IsGoodSigning.of_areSwitchingEquivalent {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {σ₁ σ₂ : EdgeSigning G} (heq : G.AreSwitchingEquivalent σ₁ σ₂)
    (h₁ : G.IsGoodSigning σ₁) :
    G.IsGoodSigning σ₂ :=
  ⟨h₁.1, heq.signedSpectralRadius_eq.symm.trans_le h₁.2⟩

/-- Graph isomorphisms preserve and reflect good signings. -/
theorem Iso.isGoodSigning_map_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (σ : EdgeSigning G) :
    H.IsGoodSigning (e.mapEdgeSigning σ) ↔ G.IsGoodSigning σ := by
  rw [isGoodSigning_iff, isGoodSigning_iff, ← e.maxDegree_eq, ← e.signedSpectralRadius_eq σ]

/-- **The Bilu–Linial Conjecture** (Bilu–Linial 2006, open problem; stated as a `Prop`
predicate): every finite `d`-regular simple graph with `d > 1` admits an edge signing `σ` with
`G.signedSpectralRadius σ ≤ 2 * Real.sqrt ((d : ℝ) - 1)`. -/
def BiluLinialConjecture : Prop :=
  ∀ (n d : ℕ), 1 < d → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsRegularOfDegree d →
      ∃ σ : EdgeSigning G, G.signedSpectralRadius σ ≤ 2 * Real.sqrt ((d : ℝ) - 1)

/-- Definitional unfolding of `SimpleGraph.BiluLinialConjecture`. -/
theorem biluLinialConjecture_def :
    BiluLinialConjecture =
      (∀ (n d : ℕ), 1 < d → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.IsRegularOfDegree d →
          ∃ σ : EdgeSigning G, G.signedSpectralRadius σ ≤ 2 * Real.sqrt ((d : ℝ) - 1)) :=
  rfl

/-- **Gregory's Maximum-Degree Signing Conjecture** (Gregory 2012, open problem; stated as a `Prop`
predicate): every finite simple graph `G` with `G.maxDegree > 1` admits a good signing. -/
def GregorySigningConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    1 < G.maxDegree → ∃ σ : EdgeSigning G, G.IsGoodSigning σ

/-- Definitional unfolding of `SimpleGraph.GregorySigningConjecture`. -/
theorem gregorySigningConjecture_def :
    GregorySigningConjecture =
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        1 < G.maxDegree → ∃ σ : EdgeSigning G, G.IsGoodSigning σ) :=
  rfl

/-- Universe-polymorphic characterization of `SimpleGraph.BiluLinialConjecture` over arbitrary
finite vertex types. -/
theorem biluLinialConjecture_iff_forall_fintype :
    BiluLinialConjecture ↔
      ∀ ⦃V : Type*⦄ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
        1 < d → G.IsRegularOfDegree d →
          ∃ σ : EdgeSigning G, G.signedSpectralRadius σ ≤ 2 * Real.sqrt ((d : ℝ) - 1) := by
  refine ⟨fun hBL V _ G _ d hd hreg ↦ ?_, fun h n d hd G _ hreg ↦ ?_⟩
  · classical
    obtain ⟨eV⟩ := Fintype.truncEquivFin V
    let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap eV.symm
    let iso : G ≃g G' := (Iso.comap eV.symm G).symm
    have hreg' : G'.IsRegularOfDegree d := fun w ↦ by
      rw [← hreg.degree_eq (iso.symm w)]
      simp
    obtain ⟨σ', hσ'⟩ := hBL (Fintype.card V) d hd G' hreg'
    refine ⟨iso.mapEdgeSigning.symm σ', ?_⟩
    have heq :
        G.signedSpectralRadius (iso.mapEdgeSigning.symm σ') = G'.signedSpectralRadius σ' := by
      rw [iso.signedSpectralRadius_eq, MulEquiv.apply_symm_apply]
    exact heq ▸ hσ'
  · classical
    let G' : SimpleGraph (ULift (Fin n)) := G.comap ULift.down
    let iso : G' ≃g G := Iso.comap Equiv.ulift G
    have hreg' : G'.IsRegularOfDegree d := fun w ↦ by
      rw [← hreg.degree_eq (iso w)]
      exact (iso.degree_eq w).symm
    obtain ⟨σ', hσ'⟩ := h G' d hd hreg'
    refine ⟨iso.mapEdgeSigning σ', ?_⟩
    rwa [← iso.signedSpectralRadius_eq]

/-- Universe-polymorphic characterization of `SimpleGraph.GregorySigningConjecture` over arbitrary
finite vertex types. -/
theorem gregorySigningConjecture_iff_forall_fintype :
    GregorySigningConjecture ↔
      ∀ ⦃V : Type*⦄ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        1 < G.maxDegree → ∃ σ : EdgeSigning G, G.IsGoodSigning σ := by
  refine ⟨fun hG V _ G _ hmax ↦ ?_, fun h n G _ hmax ↦ ?_⟩
  · classical
    obtain ⟨eV⟩ := Fintype.truncEquivFin V
    let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap eV.symm
    let iso : G ≃g G' := (Iso.comap eV.symm G).symm
    have hmax' : 1 < G'.maxDegree := iso.maxDegree_eq ▸ hmax
    obtain ⟨σ', hσ'⟩ := hG (Fintype.card V) G' hmax'
    refine ⟨iso.mapEdgeSigning.symm σ', ?_⟩
    rw [← iso.isGoodSigning_map_iff, MulEquiv.apply_symm_apply]
    exact hσ'
  · classical
    let G' : SimpleGraph (ULift (Fin n)) := G.comap ULift.down
    let iso : G' ≃g G := Iso.comap Equiv.ulift G
    have hmax' : 1 < G'.maxDegree := iso.maxDegree_eq.symm ▸ hmax
    obtain ⟨σ', hσ'⟩ := h G' hmax'
    exact ⟨iso.mapEdgeSigning σ', (iso.isGoodSigning_map_iff σ').mpr hσ'⟩

/-- Gregory's maximum-degree signing conjecture implies the Bilu–Linial conjecture. -/
theorem biluLinialConjecture_of_gregorySigningConjecture (h : GregorySigningConjecture) :
    BiluLinialConjecture := by
  intro n d hd G _ hreg
  rcases isEmpty_or_nonempty (Fin n) with hE | hNE
  · refine ⟨1, ?_⟩
    rw [G.signedSpectralRadius_isEmpty]
    positivity
  · have hmax : 1 < G.maxDegree := by rwa [hreg.maxDegree_eq]
    obtain ⟨σ, hσ⟩ := h n G hmax
    exact ⟨σ, ((hreg.isGoodSigning_iff σ).mp hσ).2⟩

end GoodSigningAndConjectures

/-! ### 6. Concrete `[Nontrivial]` and Sharpness Witnesses -/

section Witnesses

/-- On `K₂ = completeGraph (Fin 2)`, every edge signing has signed spectral radius `1`. -/
theorem signedSpectralRadius_completeGraph_fin_two
    (σ : EdgeSigning (completeGraph (Fin 2))) :
    (completeGraph (Fin 2)).signedSpectralRadius σ = 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := (completeGraph (Fin 2)).signingAdjMatrix σ ℝ
  let s : ℝ := (σ s(0, 1) : ℝ)
  have hs : s = 1 ∨ s = -1 := by
    rcases σ.apply_adj_pm_one (by decide : (completeGraph (Fin 2)).Adj 0 1) with h | h <;>
      simp [s, h]
  have hs_sq : s * s = 1 := by rcases hs with h | h <;> simp [h]
  have hA_apply : ∀ i j : Fin 2, A i j = if i = j then 0 else s := fun i j ↦ by
    fin_cases i <;> fin_cases j
    · simp [A]
    · simp [A, s]
    · simp [A, s, Sym2.eq_swap]
    · simp [A]
  have hge : 1 ≤ (completeGraph (Fin 2)).signedSpectralRadius σ := by
    let v : Fin 2 → ℝ := ![1, s]
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      have hv0 := congrFun h0 0
      norm_num [v] at hv0
    have hAv : A *ᵥ v = (1 : ℝ) • v := by
      ext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA_apply, v, hs_sq]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA_apply, v]
    simpa [signedSpectralRadius_def] using
      Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul hv_ne hAv
  have hle : (completeGraph (Fin 2)).signedSpectralRadius σ ≤ 1 := by
    have hsym := (completeGraph (Fin 2)).isSymm_signingAdjMatrix σ ℝ
    rw [signedSpectralRadius_def, hsym.realSpectralRadius_eq_max_maxEigenvalue_neg_minEigenvalue]
    have hmax_le : hsym.maxEigenvalue ≤ 1 := by
      refine hsym.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
      have hq : c ⬝ᵥ (A *ᵥ c) = 2 * s * c 0 * c 1 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hA_apply]
        ring
      have hcc : c ⬝ᵥ c = c 0 ^ 2 + c 1 ^ 2 := by simp [dotProduct, Fin.sum_univ_two, sq]
      rw [hq, hcc, one_mul]
      rcases hs with h | h <;> rw [h] <;> nlinarith [sq_nonneg (c 0 - c 1), sq_nonneg (c 0 + c 1)]
    have hmin_ge : -1 ≤ hsym.minEigenvalue := by
      refine hsym.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
      have hq : c ⬝ᵥ (A *ᵥ c) = 2 * s * c 0 * c 1 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hA_apply]
        ring
      have hcc : c ⬝ᵥ c = c 0 ^ 2 + c 1 ^ 2 := by simp [dotProduct, Fin.sum_univ_two, sq]
      rw [hq, hcc]
      rcases hs with h | h <;> rw [h] <;> nlinarith [sq_nonneg (c 0 - c 1), sq_nonneg (c 0 + c 1)]
    exact max_le hmax_le (neg_le.mp hmin_ge)
  exact le_antisymm hle hge

/-- Sharpness of `d > 1` (`maxDegree > 1`) in the Bilu–Linial and Gregory conjectures:
`K₂ = completeGraph (Fin 2)` has `maxDegree = 1` and admits no good signing. -/
theorem not_isGoodSigning_completeGraph_fin_two
    (σ : EdgeSigning (completeGraph (Fin 2))) :
    ¬ (completeGraph (Fin 2)).IsGoodSigning σ := by
  intro h
  have hle := h.2
  rw [maxDegree_top, Fintype.card_fin, signedSpectralRadius_completeGraph_fin_two σ] at hle
  norm_num at hle

/-- Positive witness on `K₃ = completeGraph (Fin 3)` (`d = 2`): the all-ones signing `1` is a
good signing. -/
theorem isGoodSigning_one_completeGraph_fin_three :
    (completeGraph (Fin 3)).IsGoodSigning 1 := by
  rw [isGoodSigning_iff, maxDegree_top, Fintype.card_fin, signedSpectralRadius_one,
    adjSpectralRadius_completeGraph_fin_three]
  norm_num

/-- Switching-inequivalence witness on `K₃ = completeGraph (Fin 3)`: `1` and `negOne` are not
switching-equivalent. -/
theorem not_areSwitchingEquivalent_one_negOne_completeGraph_fin_three :
    ¬ (completeGraph (Fin 3)).AreSwitchingEquivalent 1
      (EdgeSigning.negOne (completeGraph (Fin 3))) := by
  rintro ⟨s, hs, heq⟩
  have h01 : s 0 * 1 * s 1 = (-1 : ℤ) := by
    simpa using (heq (by decide : (completeGraph (Fin 3)).Adj 0 1)).symm
  have h12 : s 1 * 1 * s 2 = (-1 : ℤ) := by
    simpa using (heq (by decide : (completeGraph (Fin 3)).Adj 1 2)).symm
  have h20 : s 2 * 1 * s 0 = (-1 : ℤ) := by
    simpa using (heq (by decide : (completeGraph (Fin 3)).Adj 2 0)).symm
  rcases hs 0 with h0 | h0 <;> rcases hs 1 with h1 | h1 <;> rcases hs 2 with h2 | h2
  all_goals simp [h0, h1, h2] at h01 h12 h20

end Witnesses

end SimpleGraph
