module

public import PaperLib.Combinatorics.SignedPermutation.Basic
public import PaperLib.RepresentationTheory.Algebra.GardenAlgebra.Basic
public import PaperLib.RepresentationTheory.WreathProduct.Hyperoctahedral.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Matrix.Block
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Tactic.FinCases

/-!
# Signed Permutation Matrices and Adinkra Graphs

Foundations of signed permutation matrices, the hyperoctahedral matrix representation,
chromatically $\mathcal{N}$-regular bipartite leveled signed graphs (Adinkras), their
equivalence with signed-permutation Garden algebras, and block-diagonal direct sums:

1. **Signed permutation matrices & hyperoctahedral realization**:
   `PaperLib.GardenAlgebra.signedPermToMatrix` realizes `SignedPerm d` as a group homomorphism
   into $d \times d$ matrices over any ring `R`, proving orthogonality
   (`PaperLib.GardenAlgebra.signedPermToMatrix_inv_eq_transpose`,
   `PaperLib.GardenAlgebra.signedPermToMatrix_mul_transpose`,
   `PaperLib.GardenAlgebra.signedPermToMatrix_transpose_mul`), faithfulness when `(2 : R) ≠ 0`
   (`PaperLib.GardenAlgebra.signedPermToMatrix_injective`), and
   `Fintype.card (Set.range (signedPermToMatrix ℝ (d := 4))) = 384`
   (`PaperLib.GardenAlgebra.card_range_signedPermToMatrix_four`).
   `PaperLib.GardenAlgebra.hyperoctahedralToMatrix` composes this embedding with
   `Hyperoctahedral.equivSignedPerm` and proves injectivity
   (`PaperLib.GardenAlgebra.hyperoctahedralToMatrix_injective`).
2. **Pre-Adinkra and Adinkra graphs on `SimpleGraph (Fin d ⊕ Fin d)`**:
   `PaperLib.GardenAlgebra.Adinkra` packages a *pre-Adinkra*: a bipartite simple graph on
   `Fin d ⊕ Fin d` with a symmetric chromatically `N`-regular edge-coloring, symmetric edge-dash
   assignment (both represented as total functions whose values on non-edges are unconstrained),
   and integer height grading differing by `±1` along edges.
   `PaperLib.GardenAlgebra.Adinkra.IsOddDash` formalizes the odd-dash $4$-cycle rule requiring
   every alternating $2$-colored $3$-step walk to close into a $4$-cycle with an odd number of
   dashed edges; a full Adinkra is a pre-Adinkra satisfying `IsOddDash`.
3. **Equivalence between Adinkras and signed-permutation Garden algebras**:
   `PaperLib.GardenAlgebra.Adinkra.toSignedPerm`, `PaperLib.GardenAlgebra.Adinkra.toLeftMatrix`,
   and `PaperLib.GardenAlgebra.Adinkra.toRightMatrix` extract the signed permutation matrices of
   an Adinkra, and `PaperLib.GardenAlgebra.Adinkra.isGardenAlgebra_iff_isOddDash` (with
   `PaperLib.GardenAlgebra.Adinkra.isGardenAlgebra`) proves `(A.toLeftMatrix, A.toRightMatrix)`
   is a Garden algebra iff `A.IsOddDash`. Conversely,
   `PaperLib.GardenAlgebra.Adinkra.ofSignedPerm` builds an Adinkra satisfying `IsOddDash` from
   any real signed-permutation Garden algebra and compatible height grading, recovering the input
   matrices (`PaperLib.GardenAlgebra.Adinkra.toLeftMatrix_ofSignedPerm`).
4. **Block-diagonal direct sums, disconnectedness, and $(4, 4)$ witnesses**:
   `PaperLib.GardenAlgebra.Adinkra.directSum` forms the disjoint union of two Adinkras via
   `Fin.addCases`, preserving `IsOddDash` (`PaperLib.GardenAlgebra.Adinkra.isOddDash_directSum`),
   realizing block-diagonal matrices (`PaperLib.GardenAlgebra.Adinkra.toLeftMatrix_directSum`),
   and yielding disconnected graphs when both summands have positive dimension
   (`PaperLib.GardenAlgebra.Adinkra.not_connected_directSum`). Connected $(4, 4)$ chiral
   supermultiplet and disconnected $(4, 8)$ witnesses certify non-vacuity.

## Main declarations

- `PaperLib.GardenAlgebra.signedPermToMatrix`, `PaperLib.GardenAlgebra.signedPermToMatrix_apply`,
  `PaperLib.GardenAlgebra.signedPermToMatrix_inv_eq_transpose`,
  `PaperLib.GardenAlgebra.signedPermToMatrix_mul_transpose`,
  `PaperLib.GardenAlgebra.signedPermToMatrix_transpose_mul`,
  `PaperLib.GardenAlgebra.signedPermToMatrix_inv`,
  `PaperLib.GardenAlgebra.signedPermToMatrix_injective`,
  `PaperLib.GardenAlgebra.card_range_signedPermToMatrix`,
  `PaperLib.GardenAlgebra.card_range_signedPermToMatrix_four`.
- `PaperLib.GardenAlgebra.hyperoctahedralToMatrix`,
  `PaperLib.GardenAlgebra.hyperoctahedralToMatrix_apply`,
  `PaperLib.GardenAlgebra.hyperoctahedralToMatrix_injective`.
- `PaperLib.GardenAlgebra.Adinkra`, `PaperLib.GardenAlgebra.Adinkra.IsOddDash`,
  `PaperLib.GardenAlgebra.Adinkra.isOddDash_iff`,
  `PaperLib.GardenAlgebra.Adinkra.isOddDash_iff_bosonFermion`.
- `PaperLib.GardenAlgebra.Adinkra.toSignedPerm`,
  `PaperLib.GardenAlgebra.Adinkra.toLeftMatrix`,
  `PaperLib.GardenAlgebra.Adinkra.toLeftMatrix_apply`,
  `PaperLib.GardenAlgebra.Adinkra.toRightMatrix`,
  `PaperLib.GardenAlgebra.Adinkra.toRightMatrix_apply`,
  `PaperLib.GardenAlgebra.Adinkra.isGardenAlgebra_iff_isOddDash`,
  `PaperLib.GardenAlgebra.Adinkra.isGardenAlgebra`,
  `PaperLib.GardenAlgebra.Adinkra.ofSignedPerm`,
  `PaperLib.GardenAlgebra.Adinkra.toSignedPerm_ofSignedPerm`,
  `PaperLib.GardenAlgebra.Adinkra.toLeftMatrix_ofSignedPerm`,
  `PaperLib.GardenAlgebra.Adinkra.isOddDash_ofSignedPerm`.
- `PaperLib.GardenAlgebra.Adinkra.directSum`,
  `PaperLib.GardenAlgebra.Adinkra.isOddDash_directSum`,
  `PaperLib.GardenAlgebra.Adinkra.toLeftMatrix_directSum`,
  `PaperLib.GardenAlgebra.Adinkra.not_connected_directSum`.
- `PaperLib.GardenAlgebra.chiralMultipletSignedPerm`,
  `PaperLib.GardenAlgebra.chiralMultipletSignedPerm_isGardenAlgebra`,
  `PaperLib.GardenAlgebra.chiralMultipletAdinkra`,
  `PaperLib.GardenAlgebra.chiralMultipletAdinkra_isOddDash`,
  `PaperLib.GardenAlgebra.chiralMultipletAdinkra_connected`,
  `PaperLib.GardenAlgebra.not_connected_chiralMultipletAdinkra_directSum`.

## References

- M. Faux and S. J. Gates, Jr., *Adinkras: A graphical technology for supersymmetric
  representation theory*, Physical Review D 71 (2005), 065002.
  DOI 10.1103/physrevd.71.065002.
- C. F. Doran, M. G. Faux, S. J. Gates, Jr., T. Hübsch, K. M. Iga, and G. D. Landweber,
  *Relating Doubly-Even Error-Correcting Codes, Graphs, and Irreducible Representations of
  N-Extended Supersymmetry*, Discrete and Computational Mathematics (2008).
  DOI 10.48550/arxiv.0806.0051.
- H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989.
  ISBN 0-691-08542-0.
- J.-P. Serre, *Linear Representations of Finite Groups*, Springer, 1977.
  DOI 10.1007/978-1-4684-9458-7.
-/

public section

namespace PaperLib.GardenAlgebra

open Matrix

/-! ### 1. Signed Permutation Matrices and Hyperoctahedral Realization -/

/-- The $d \times d$ signed permutation matrix over `R` associated to `w : SignedPerm d`,
having `(i, j)` entry `(if w.sign j then (-1 : R) else 1) * (if w.perm j = i then 1 else 0)`
so that multiplication in `SignedPerm d` matches matrix multiplication. -/
def signedPermToMatrix (R : Type*) [Ring R] {d : ℕ} :
    SignedPerm d →* Matrix (Fin d) (Fin d) R where
  toFun w := Matrix.of fun i j ↦
    (if w.sign j then (-1 : R) else 1) * (if w.perm j = i then 1 else 0)
  map_one' := by
    ext i j
    simp only [Matrix.of_apply, SignedPerm.one_sign, Bool.false_eq_true, ↓reduceIte,
      SignedPerm.one_perm, Equiv.Perm.one_apply, one_mul, Matrix.one_apply, eq_comm]
  map_mul' a b := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, SignedPerm.mul_perm, Equiv.Perm.mul_apply,
      SignedPerm.mul_sign]
    rw [Finset.sum_eq_single (b.perm j)]
    · simp only [↓reduceIte, mul_one]
      by_cases hp : a.perm (b.perm j) = i
      · by_cases ha : a.sign (b.perm j) = true <;> by_cases hb : b.sign j = true <;>
          simp [hp, ha, hb]
      · simp [hp]
    · intro k _ hk
      simp [hk.symm]
    · intro hb
      exact False.elim (hb (Finset.mem_univ (b.perm j)))

/-- Entry formula for `PaperLib.GardenAlgebra.signedPermToMatrix`. -/
theorem signedPermToMatrix_apply (R : Type*) [Ring R] {d : ℕ} (w : SignedPerm d)
    (i j : Fin d) :
    signedPermToMatrix R w i j =
      (if w.sign j then (-1 : R) else 1) * (if w.perm j = i then 1 else 0) := by
  rfl

/-- Inversion in `SignedPerm d` corresponds to matrix transposition under `signedPermToMatrix`. -/
theorem signedPermToMatrix_inv_eq_transpose (R : Type*) [Ring R] {d : ℕ} (w : SignedPerm d) :
    signedPermToMatrix R w⁻¹ = (signedPermToMatrix R w)ᵀ := by
  ext i j
  simp only [signedPermToMatrix_apply, SignedPerm.inv_sign, SignedPerm.inv_perm,
    Matrix.transpose_apply]
  by_cases hij : w.perm⁻¹ j = i
  · have hij' : w.perm i = j := (Equiv.Perm.inv_eq_iff_eq.mp hij).symm
    simp [hij, hij']
  · have hij' : w.perm i ≠ j := fun h ↦ hij (Equiv.Perm.inv_eq_iff_eq.mpr h.symm)
    simp only [hij, ↓reduceIte, mul_zero, hij']

/-- Every signed permutation matrix satisfies $M M^{\mathsf{T}} = I_d$. -/
theorem signedPermToMatrix_mul_transpose (R : Type*) [Ring R] {d : ℕ} (w : SignedPerm d) :
    signedPermToMatrix R w * (signedPermToMatrix R w)ᵀ = 1 := by
  rw [← signedPermToMatrix_inv_eq_transpose, ← map_mul, mul_inv_cancel, map_one]

/-- Every signed permutation matrix satisfies $M^{\mathsf{T}} M = I_d$. -/
theorem signedPermToMatrix_transpose_mul (R : Type*) [Ring R] {d : ℕ} (w : SignedPerm d) :
    (signedPermToMatrix R w)ᵀ * signedPermToMatrix R w = 1 := by
  rw [← signedPermToMatrix_inv_eq_transpose, ← map_mul, inv_mul_cancel, map_one]

/-- Inversion in `SignedPerm d` corresponds to matrix inverse under `signedPermToMatrix`
over a commutative ring. -/
theorem signedPermToMatrix_inv (R : Type*) [CommRing R] {d : ℕ} (w : SignedPerm d) :
    (signedPermToMatrix R w)⁻¹ = signedPermToMatrix R w⁻¹ := by
  have h : signedPermToMatrix R w * signedPermToMatrix R w⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  exact Matrix.inv_eq_right_inv h

/-- Faithfulness of `signedPermToMatrix R` over any ring `R` with `(2 : R) ≠ 0`. -/
theorem signedPermToMatrix_injective (R : Type*) [Ring R] {d : ℕ} (h2 : (2 : R) ≠ 0) :
    Function.Injective (signedPermToMatrix R (d := d)) := by
  intro a b hab
  have h10 : (1 : R) ≠ 0 := fun h1 ↦ h2 (by rw [← one_add_one_eq_two, h1, add_zero])
  have hn11 : (-1 : R) ≠ (1 : R) := fun hn1 ↦ h2 (by
    rw [← one_add_one_eq_two]
    calc (1 : R) + 1 = -1 + 1 := by rw [hn1]
      _ = 0 := neg_add_cancel 1)
  have hperm : a.perm = b.perm := by
    refine Equiv.Perm.ext fun j ↦ ?_
    have hj := congrArg (fun M : Matrix (Fin d) (Fin d) R ↦ M (a.perm j) j) hab
    simp only [signedPermToMatrix_apply, ↓reduceIte, mul_one] at hj
    by_cases hba : b.perm j = a.perm j
    · exact hba.symm
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hba, mul_zero] at hj
      cases ha : a.sign j
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hj
        exact absurd hj h10
      · simp only [ha, ↓reduceIte, neg_eq_zero] at hj
        exact absurd hj h10
  refine SignedPerm.ext hperm (funext fun j ↦ ?_)
  have hj := congrArg (fun M : Matrix (Fin d) (Fin d) R ↦ M (a.perm j) j) hab
  simp only [signedPermToMatrix_apply, hperm, ↓reduceIte, mul_one] at hj
  cases ha : a.sign j <;> cases hb : b.sign j
  · rfl
  · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at hj
    exact absurd hj.symm hn11
  · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at hj
    exact absurd hj hn11
  · rfl

/-- Cardinality of the group of real $d \times d$ signed permutation matrices is $2^d d!$. -/
theorem card_range_signedPermToMatrix (d : ℕ) :
    Fintype.card (Set.range (signedPermToMatrix ℝ (d := d))) = 2 ^ d * d.factorial := by
  classical
  rw [← Fintype.card_congr
    (Equiv.ofInjective (signedPermToMatrix ℝ (d := d))
      (signedPermToMatrix_injective ℝ two_ne_zero)),
    SignedPerm.card_eq]

/-- Cardinality of the group of real $4 \times 4$ signed permutation matrices is $384$. -/
theorem card_range_signedPermToMatrix_four :
    Fintype.card (Set.range (signedPermToMatrix ℝ (d := 4))) = 384 := by
  rw [card_range_signedPermToMatrix]
  norm_num

/-- Realization of the hyperoctahedral group `Hyperoctahedral d` as $d \times d$ signed
permutation matrices over `R`. -/
def hyperoctahedralToMatrix (R : Type*) [Ring R] {d : ℕ} :
    Hyperoctahedral d →* Matrix (Fin d) (Fin d) R :=
  (signedPermToMatrix R).comp (Hyperoctahedral.equivSignedPerm d).toMonoidHom

/-- Entry formula for `PaperLib.GardenAlgebra.hyperoctahedralToMatrix`. -/
theorem hyperoctahedralToMatrix_apply (R : Type*) [Ring R] {d : ℕ} (g : Hyperoctahedral d)
    (i j : Fin d) :
    hyperoctahedralToMatrix R g i j =
      (if g.left i false then (-1 : R) else 1) * (if g.right j = i then 1 else 0) := by
  change signedPermToMatrix R (Hyperoctahedral.equivSignedPerm d g) i j = _
  rw [signedPermToMatrix_apply, Hyperoctahedral.equivSignedPerm_sign,
    Hyperoctahedral.equivSignedPerm_perm]
  by_cases hij : g.right j = i
  · rw [hij]
  · simp [hij]

/-- Faithfulness of `hyperoctahedralToMatrix R` over any ring `R` with `(2 : R) ≠ 0`. -/
theorem hyperoctahedralToMatrix_injective (R : Type*) [Ring R] {d : ℕ} (h2 : (2 : R) ≠ 0) :
    Function.Injective (hyperoctahedralToMatrix R (d := d)) := by
  intro g₁ g₂ h
  exact (Hyperoctahedral.equivSignedPerm d).injective
    (signedPermToMatrix_injective R h2 h)

/-! ### 2. Adinkra Graphs on `SimpleGraph (Fin d ⊕ Fin d)` -/

/-- An `N`-colored, `d`-dimensional *pre-Adinkra*: a chromatically regular bipartite leveled
signed graph on `Fin d ⊕ Fin d`, with bosonic vertices `Sum.inl b` and fermionic vertices
`Sum.inr f`. Full Adinkras additionally satisfy the odd-dash $4$-cycle rule `Adinkra.IsOddDash`.

Note that `color` and `dash` are represented as total symmetric functions on all vertex pairs
whose values on non-edges are unconstrained; accordingly, extensionality (`Adinkra.ext`) compares
all vertex pairs and `Adinkra 0 d` is inhabited only when `d = 0`. -/
@[ext]
structure Adinkra (N d : ℕ) where
  /-- Underlying simple graph on `Fin d ⊕ Fin d`. -/
  graph : SimpleGraph (Fin d ⊕ Fin d)
  /-- Bipartition: every edge joins a boson `Sum.inl b` and a fermion `Sum.inr f`. -/
  bipartite : ∀ u v, graph.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)
  /-- Total symmetric edge-coloring in `Fin N` (unconstrained on non-edges). -/
  color : Fin d ⊕ Fin d → Fin d ⊕ Fin d → Fin N
  /-- Symmetry of `color`. -/
  color_symm : ∀ u v, color u v = color v u
  /-- Chromatic regularity at bosons: each boson has a unique neighbor of each color. -/
  color_unique_boson : ∀ (b : Fin d) (c : Fin N),
    ∃! f : Fin d, graph.Adj (Sum.inl b) (Sum.inr f) ∧ color (Sum.inl b) (Sum.inr f) = c
  /-- Chromatic regularity at fermions: each fermion has a unique neighbor of each color. -/
  color_unique_fermion : ∀ (f : Fin d) (c : Fin N),
    ∃! b : Fin d, graph.Adj (Sum.inl b) (Sum.inr f) ∧ color (Sum.inl b) (Sum.inr f) = c
  /-- Total symmetric edge-dash assignment (`true` for dashed, `false` for solid;
  unconstrained on non-edges). -/
  dash : Fin d ⊕ Fin d → Fin d ⊕ Fin d → Bool
  /-- Symmetry of `dash`. -/
  dash_symm : ∀ u v, dash u v = dash v u
  /-- Integer height grading on vertices. -/
  height : Fin d ⊕ Fin d → ℤ
  /-- Adjacent vertices differ in height by `±1`. -/
  height_adj : ∀ u v, graph.Adj u v → height u - height v = 1 ∨ height v - height u = 1

namespace Adinkra

/-- No two bosonic vertices are adjacent in an Adinkra. -/
theorem not_adj_inl_inl {N d : ℕ} (A : Adinkra N d) (b₁ b₂ : Fin d) :
    ¬ A.graph.Adj (Sum.inl b₁) (Sum.inl b₂) := by
  intro hadj
  rcases A.bipartite (Sum.inl b₁) (Sum.inl b₂) hadj with ⟨_, hr⟩ | ⟨hr, _⟩ <;> simp at hr

/-- No two fermionic vertices are adjacent in an Adinkra. -/
theorem not_adj_inr_inr {N d : ℕ} (A : Adinkra N d) (f₁ f₂ : Fin d) :
    ¬ A.graph.Adj (Sum.inr f₁) (Sum.inr f₂) := by
  intro hadj
  rcases A.bipartite (Sum.inr f₁) (Sum.inr f₂) hadj with ⟨hl, _⟩ | ⟨_, hl⟩ <;> simp at hl

/-- The **odd-dash $4$-cycle rule** for `A : Adinkra N d`: for every pair of distinct colors
`c₁ ≠ c₂` and every alternating `(c₁, c₂)`-walk `(Sum.inl b₁, Sum.inr f₁, Sum.inl b₂, Sum.inr f₂)`
of length `3`, the walk closes via a `c₂`-colored edge `(Sum.inr f₂, Sum.inl b₁)` into a $4$-cycle
having an odd number of dashed edges (`xor` of the four edge dashes equals `true`). -/
def IsOddDash {N d : ℕ} (A : Adinkra N d) : Prop :=
  ∀ (b₁ b₂ f₁ f₂ : Fin d) (c₁ c₂ : Fin N),
    c₁ ≠ c₂ →
    A.graph.Adj (Sum.inl b₁) (Sum.inr f₁) →
    A.color (Sum.inl b₁) (Sum.inr f₁) = c₁ →
    A.graph.Adj (Sum.inr f₁) (Sum.inl b₂) →
    A.color (Sum.inr f₁) (Sum.inl b₂) = c₂ →
    A.graph.Adj (Sum.inl b₂) (Sum.inr f₂) →
    A.color (Sum.inl b₂) (Sum.inr f₂) = c₁ →
    A.graph.Adj (Sum.inr f₂) (Sum.inl b₁) ∧
    A.color (Sum.inr f₂) (Sum.inl b₁) = c₂ ∧
    xor (xor (A.dash (Sum.inl b₁) (Sum.inr f₁)) (A.dash (Sum.inr f₁) (Sum.inl b₂)))
      (xor (A.dash (Sum.inl b₂) (Sum.inr f₂)) (A.dash (Sum.inr f₂) (Sum.inl b₁))) = true

/-- Characterization of `PaperLib.GardenAlgebra.Adinkra.IsOddDash`. -/
theorem isOddDash_iff {N d : ℕ} (A : Adinkra N d) :
    A.IsOddDash ↔
      ∀ (b₁ b₂ f₁ f₂ : Fin d) (c₁ c₂ : Fin N),
        c₁ ≠ c₂ →
        A.graph.Adj (Sum.inl b₁) (Sum.inr f₁) →
        A.color (Sum.inl b₁) (Sum.inr f₁) = c₁ →
        A.graph.Adj (Sum.inr f₁) (Sum.inl b₂) →
        A.color (Sum.inr f₁) (Sum.inl b₂) = c₂ →
        A.graph.Adj (Sum.inl b₂) (Sum.inr f₂) →
        A.color (Sum.inl b₂) (Sum.inr f₂) = c₁ →
        A.graph.Adj (Sum.inr f₂) (Sum.inl b₁) ∧
        A.color (Sum.inr f₂) (Sum.inl b₁) = c₂ ∧
        xor (xor (A.dash (Sum.inl b₁) (Sum.inr f₁)) (A.dash (Sum.inr f₁) (Sum.inl b₂)))
          (xor (A.dash (Sum.inl b₂) (Sum.inr f₂)) (A.dash (Sum.inr f₂) (Sum.inl b₁))) = true := by
  rfl

/-- Canonical `(Sum.inl b, Sum.inr f)`-oriented characterization of `Adinkra.IsOddDash`. -/
theorem isOddDash_iff_bosonFermion {N d : ℕ} (A : Adinkra N d) :
    A.IsOddDash ↔
      ∀ (b₁ b₂ f₁ f₂ : Fin d) (c₁ c₂ : Fin N),
        c₁ ≠ c₂ →
        A.graph.Adj (Sum.inl b₁) (Sum.inr f₁) →
        A.color (Sum.inl b₁) (Sum.inr f₁) = c₁ →
        A.graph.Adj (Sum.inl b₂) (Sum.inr f₁) →
        A.color (Sum.inl b₂) (Sum.inr f₁) = c₂ →
        A.graph.Adj (Sum.inl b₂) (Sum.inr f₂) →
        A.color (Sum.inl b₂) (Sum.inr f₂) = c₁ →
        A.graph.Adj (Sum.inl b₁) (Sum.inr f₂) ∧
        A.color (Sum.inl b₁) (Sum.inr f₂) = c₂ ∧
        xor (xor (A.dash (Sum.inl b₁) (Sum.inr f₁)) (A.dash (Sum.inl b₂) (Sum.inr f₁)))
          (xor (A.dash (Sum.inl b₂) (Sum.inr f₂)) (A.dash (Sum.inl b₁) (Sum.inr f₂))) =
            true := by
  simp only [isOddDash_iff, A.graph.adj_comm (Sum.inr _), A.color_symm (Sum.inr _),
    A.dash_symm (Sum.inr _)]

/-! ### 3. Equivalence Between Adinkras and Signed-Permutation Garden Algebras -/

/-- The signed permutation `SignedPerm d` extracted from color `c : Fin N` of an Adinkra `A`. -/
noncomputable def toSignedPerm {N d : ℕ} (A : Adinkra N d) (c : Fin N) : SignedPerm d where
  perm :=
    { toFun := fun b ↦ (A.color_unique_boson b c).exists.choose
      invFun := fun f ↦ (A.color_unique_fermion f c).exists.choose
      left_inv := fun b ↦ (A.color_unique_fermion _ c).unique
        (A.color_unique_fermion _ c).exists.choose_spec
        (A.color_unique_boson b c).exists.choose_spec
      right_inv := fun f ↦ (A.color_unique_boson _ c).unique
        (A.color_unique_boson _ c).exists.choose_spec
        (A.color_unique_fermion f c).exists.choose_spec }
  sign b := A.dash (Sum.inl b) (Sum.inr (A.color_unique_boson b c).exists.choose)

/-- Adjacency of `Sum.inl b` and `Sum.inr ((A.toSignedPerm c).perm b)`. -/
theorem toSignedPerm_adj {N d : ℕ} (A : Adinkra N d) (c : Fin N) (b : Fin d) :
    A.graph.Adj (Sum.inl b) (Sum.inr ((A.toSignedPerm c).perm b)) := by
  exact (A.color_unique_boson b c).exists.choose_spec.1

/-- Color of the edge `(Sum.inl b, Sum.inr ((A.toSignedPerm c).perm b))` is `c`. -/
theorem toSignedPerm_color {N d : ℕ} (A : Adinkra N d) (c : Fin N) (b : Fin d) :
    A.color (Sum.inl b) (Sum.inr ((A.toSignedPerm c).perm b)) = c := by
  exact (A.color_unique_boson b c).exists.choose_spec.2

/-- Sign of `A.toSignedPerm c` at boson `b`. -/
@[simp, grind =]
theorem toSignedPerm_sign {N d : ℕ} (A : Adinkra N d) (c : Fin N) (b : Fin d) :
    (A.toSignedPerm c).sign b =
      A.dash (Sum.inl b) (Sum.inr ((A.toSignedPerm c).perm b)) := by
  rfl

/-- Characterization of `(A.toSignedPerm c).perm b = f` as adjacency with color `c`. -/
theorem toSignedPerm_perm_eq_iff {N d : ℕ} (A : Adinkra N d) (c : Fin N) (b f : Fin d) :
    (A.toSignedPerm c).perm b = f ↔
      A.graph.Adj (Sum.inl b) (Sum.inr f) ∧ A.color (Sum.inl b) (Sum.inr f) = c := by
  constructor
  · rintro rfl
    exact ⟨A.toSignedPerm_adj c b, A.toSignedPerm_color c b⟩
  · intro h
    exact (A.color_unique_boson b c).unique (A.color_unique_boson b c).exists.choose_spec h

/-- Characterization of `(A.toSignedPerm c).perm⁻¹ f = b` as adjacency with color `c`. -/
theorem toSignedPerm_symm_perm_eq_iff {N d : ℕ} (A : Adinkra N d) (c : Fin N) (b f : Fin d) :
    (A.toSignedPerm c).perm⁻¹ f = b ↔
      A.graph.Adj (Sum.inl b) (Sum.inr f) ∧ A.color (Sum.inl b) (Sum.inr f) = c := by
  rw [Equiv.Perm.inv_eq_iff_eq, eq_comm, toSignedPerm_perm_eq_iff]

/-- The real $d \times d$ left matrix $L_c$ associated to color `c` of an Adinkra `A`. -/
noncomputable def toLeftMatrix {N d : ℕ} (A : Adinkra N d) (c : Fin N) :
    Matrix (Fin d) (Fin d) ℝ :=
  signedPermToMatrix ℝ (A.toSignedPerm c)

/-- The real $d \times d$ right matrix $R_c = L_c^{\mathsf{T}}$ associated to color `c` of `A`. -/
noncomputable def toRightMatrix {N d : ℕ} (A : Adinkra N d) (c : Fin N) :
    Matrix (Fin d) (Fin d) ℝ :=
  (A.toLeftMatrix c)ᵀ

/-- Entry formula for `PaperLib.GardenAlgebra.Adinkra.toLeftMatrix`. -/
theorem toLeftMatrix_apply {N d : ℕ} (A : Adinkra N d) (c : Fin N) (f b : Fin d) :
    A.toLeftMatrix c f b =
      if (A.toSignedPerm c).perm b = f then
        (if A.dash (Sum.inl b) (Sum.inr f) then (-1 : ℝ) else 1)
      else 0 := by
  unfold toLeftMatrix
  rw [signedPermToMatrix_apply, toSignedPerm_sign]
  by_cases h : (A.toSignedPerm c).perm b = f <;> simp [h]

/-- Entry formula for `PaperLib.GardenAlgebra.Adinkra.toRightMatrix`. -/
theorem toRightMatrix_apply {N d : ℕ} (A : Adinkra N d) (c : Fin N) (b f : Fin d) :
    A.toRightMatrix c b f =
      if (A.toSignedPerm c).perm b = f then
        (if A.dash (Sum.inl b) (Sum.inr f) then (-1 : ℝ) else 1)
      else 0 := by
  unfold toRightMatrix
  rw [Matrix.transpose_apply, toLeftMatrix_apply]

private lemma bool_xor4_eq_true_iff_real_mul_add_eq_zero (p₁ p₂ p₃ p₄ : Bool) :
    xor (xor p₁ p₂) (xor p₃ p₄) = true ↔
      (if p₁ then (-1 : ℝ) else 1) * (if p₄ then (-1 : ℝ) else 1) +
        (if p₂ then (-1 : ℝ) else 1) * (if p₃ then (-1 : ℝ) else 1) = 0 := by
  cases p₁ <;> cases p₂ <;> cases p₃ <;> cases p₄ <;> norm_num

private lemma toLeftMatrix_mul_toRightMatrix_apply {N d : ℕ} (A : Adinkra N d)
    (c₁ c₂ : Fin N) (f₁ f₂ : Fin d) :
    (A.toLeftMatrix c₁ * A.toRightMatrix c₂) f₁ f₂ =
      let b₁ := (A.toSignedPerm c₁).perm⁻¹ f₁
      if (A.toSignedPerm c₂).perm b₁ = f₂ then
        (if (A.toSignedPerm c₁).sign b₁ then (-1 : ℝ) else 1) *
          (if (A.toSignedPerm c₂).sign b₁ then (-1 : ℝ) else 1)
      else 0 := by
  dsimp only
  set b₁ := (A.toSignedPerm c₁).perm⁻¹ f₁
  rw [Matrix.mul_apply, Finset.sum_eq_single b₁]
  · simp only [toLeftMatrix, toRightMatrix, Matrix.transpose_apply, signedPermToMatrix_apply]
    have hb₁ : (A.toSignedPerm c₁).perm b₁ = f₁ :=
      (A.toSignedPerm c₁).perm.apply_symm_apply f₁
    simp only [hb₁, ↓reduceIte, mul_one]
    by_cases h : (A.toSignedPerm c₂).perm b₁ = f₂ <;> simp [h]
  · intro b _ hb
    have hne : (A.toSignedPerm c₁).perm b ≠ f₁ := fun heq ↦
      hb ((A.toSignedPerm c₁).perm.injective
        (heq.trans ((A.toSignedPerm c₁).perm.apply_symm_apply f₁).symm))
    simp [toLeftMatrix_apply, hne]
  · intro hb₁_mem
    exact False.elim (hb₁_mem (Finset.mem_univ b₁))

/-- **Adinkra--Garden algebra equivalence**: for any pre-Adinkra `A : Adinkra N d`, the pair
`(A.toLeftMatrix, A.toRightMatrix)` satisfies `IsGardenAlgebra N d` if and only if `A.IsOddDash`
holds. -/
theorem isGardenAlgebra_iff_isOddDash {N d : ℕ} (A : Adinkra N d) :
    IsGardenAlgebra N d A.toLeftMatrix A.toRightMatrix ↔ A.IsOddDash := by
  rw [isGardenAlgebra_iff_left_mul_right two_ne_zero N d A.toLeftMatrix A.toRightMatrix,
    isOddDash_iff_bosonFermion]
  constructor
  · intro hG b₁ b₂ f₁ f₂ c₁ c₂ hc hadj₁ hcol₁ hadj₂ hcol₂ hadj₃ hcol₃
    have hw₁b₁ : (A.toSignedPerm c₁).perm b₁ = f₁ :=
      (A.toSignedPerm_perm_eq_iff c₁ b₁ f₁).mpr ⟨hadj₁, hcol₁⟩
    have hw₂b₂ : (A.toSignedPerm c₂).perm b₂ = f₁ :=
      (A.toSignedPerm_perm_eq_iff c₂ b₂ f₁).mpr ⟨hadj₂, hcol₂⟩
    have hw₁b₂ : (A.toSignedPerm c₁).perm b₂ = f₂ :=
      (A.toSignedPerm_perm_eq_iff c₁ b₂ f₂).mpr ⟨hadj₃, hcol₃⟩
    have hb₁_eq : (A.toSignedPerm c₁).perm⁻¹ f₁ = b₁ :=
      (A.toSignedPerm_symm_perm_eq_iff c₁ b₁ f₁).mpr ⟨hadj₁, hcol₁⟩
    have hb₂_eq : (A.toSignedPerm c₂).perm⁻¹ f₁ = b₂ :=
      (A.toSignedPerm_symm_perm_eq_iff c₂ b₂ f₁).mpr ⟨hadj₂, hcol₂⟩
    have hentry := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M f₁ f₂) (hG c₁ c₂)
    simp only [hc, ↓reduceIte, zero_smul, Matrix.add_apply, Matrix.zero_apply] at hentry
    rw [toLeftMatrix_mul_toRightMatrix_apply, toLeftMatrix_mul_toRightMatrix_apply] at hentry
    dsimp only at hentry
    rw [hb₁_eq, hb₂_eq, hw₁b₂] at hentry
    simp only [↓reduceIte] at hentry
    have hw₂b₁ : (A.toSignedPerm c₂).perm b₁ = f₂ := by
      by_contra hne
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_add] at hentry
      cases hs₂ : (A.toSignedPerm c₂).sign b₂ <;>
        cases hs₁ : (A.toSignedPerm c₁).sign b₂ <;>
        simp [hs₂, hs₁, -toSignedPerm_sign] at hentry
    obtain ⟨hadj₄, hcol₄⟩ := (A.toSignedPerm_perm_eq_iff c₂ b₁ f₂).mp hw₂b₁
    refine ⟨hadj₄, hcol₄, ?_⟩
    simp only [hw₂b₁, ↓reduceIte] at hentry
    have hs₁b₁ : A.dash (Sum.inl b₁) (Sum.inr f₁) = (A.toSignedPerm c₁).sign b₁ := by
      rw [toSignedPerm_sign, hw₁b₁]
    have hs₂b₂ : A.dash (Sum.inl b₂) (Sum.inr f₁) = (A.toSignedPerm c₂).sign b₂ := by
      rw [toSignedPerm_sign, hw₂b₂]
    have hs₁b₂ : A.dash (Sum.inl b₂) (Sum.inr f₂) = (A.toSignedPerm c₁).sign b₂ := by
      rw [toSignedPerm_sign, hw₁b₂]
    have hs₂b₁ : A.dash (Sum.inl b₁) (Sum.inr f₂) = (A.toSignedPerm c₂).sign b₁ := by
      rw [toSignedPerm_sign, hw₂b₁]
    rw [hs₁b₁, hs₂b₂, hs₁b₂, hs₂b₁, bool_xor4_eq_true_iff_real_mul_add_eq_zero]
    linarith
  · intro hodd c₁ c₂
    by_cases hc : c₁ = c₂
    · subst hc
      simp only [↓reduceIte, two_smul]
      unfold toRightMatrix toLeftMatrix
      rw [signedPermToMatrix_mul_transpose]
    · simp only [hc, ↓reduceIte, zero_smul]
      ext f₁ f₂
      simp only [Matrix.add_apply, Matrix.zero_apply]
      rw [toLeftMatrix_mul_toRightMatrix_apply, toLeftMatrix_mul_toRightMatrix_apply]
      dsimp only
      set b₁ := (A.toSignedPerm c₁).perm⁻¹ f₁
      set b₂ := (A.toSignedPerm c₂).perm⁻¹ f₁
      have hb₁ : (A.toSignedPerm c₁).perm b₁ = f₁ :=
        (A.toSignedPerm c₁).perm.apply_symm_apply f₁
      have hb₂ : (A.toSignedPerm c₂).perm b₂ = f₁ :=
        (A.toSignedPerm c₂).perm.apply_symm_apply f₁
      obtain ⟨hadj₁, hcol₁⟩ := (A.toSignedPerm_perm_eq_iff c₁ b₁ f₁).mp hb₁
      obtain ⟨hadj₂, hcol₂⟩ := (A.toSignedPerm_perm_eq_iff c₂ b₂ f₁).mp hb₂
      set f₂' := (A.toSignedPerm c₁).perm b₂
      obtain ⟨hadj₃, hcol₃⟩ := (A.toSignedPerm_perm_eq_iff c₁ b₂ f₂').mp rfl
      obtain ⟨hadj₄, hcol₄, hxor⟩ := hodd b₁ b₂ f₁ f₂' c₁ c₂ hc hadj₁ hcol₁ hadj₂ hcol₂ hadj₃ hcol₃
      have hw₂b₁ : (A.toSignedPerm c₂).perm b₁ = f₂' :=
        (A.toSignedPerm_perm_eq_iff c₂ b₁ f₂').mpr ⟨hadj₄, hcol₄⟩
      rw [hw₂b₁]
      by_cases hf₂ : f₂' = f₂
      · subst hf₂
        simp only [↓reduceIte]
        have hs₁b₁ : (A.toSignedPerm c₁).sign b₁ = A.dash (Sum.inl b₁) (Sum.inr f₁) := by
          rw [toSignedPerm_sign, hb₁]
        have hs₂b₂ : (A.toSignedPerm c₂).sign b₂ = A.dash (Sum.inl b₂) (Sum.inr f₁) := by
          rw [toSignedPerm_sign, hb₂]
        have hs₁b₂ : (A.toSignedPerm c₁).sign b₂ = A.dash (Sum.inl b₂) (Sum.inr f₂') := by
          rw [toSignedPerm_sign]
        have hs₂b₁ : (A.toSignedPerm c₂).sign b₁ = A.dash (Sum.inl b₁) (Sum.inr f₂') := by
          rw [toSignedPerm_sign, hw₂b₁]
        rw [hs₁b₁, hs₂b₂, hs₁b₂, hs₂b₁]
        have hreal := (bool_xor4_eq_true_iff_real_mul_add_eq_zero _ _ _ _).mp hxor
        linarith
      · simp [hf₂]

/-- Every Adinkra `A : Adinkra N d` satisfying `A.IsOddDash` yields a real $(N, d)$ Garden
algebra `(A.toLeftMatrix, A.toRightMatrix)`. -/
theorem isGardenAlgebra {N d : ℕ} (A : Adinkra N d) (hodd : A.IsOddDash) :
    IsGardenAlgebra N d A.toLeftMatrix A.toRightMatrix :=
  (isGardenAlgebra_iff_isOddDash A).mpr hodd

/-- For `2 ≤ N`, every `N`-colored Adinkra satisfying `IsOddDash` has even dimension `2 ∣ d`. -/
theorem even_dim {N d : ℕ} (A : Adinkra N d) (hN : 2 ≤ N) (hodd : A.IsOddDash) : 2 ∣ d :=
  even_dim_of_isGardenAlgebra hN (A.isGardenAlgebra hodd)

/-- For `3 ≤ N`, every `N`-colored Adinkra satisfying `IsOddDash` satisfies `4 ∣ d`. -/
theorem four_dvd_dim {N d : ℕ} (A : Adinkra N d) (hN : 3 ≤ N) (hodd : A.IsOddDash) : 4 ∣ d :=
  four_dvd_dim_of_isGardenAlgebra hN (A.isGardenAlgebra hodd)

private lemma perm_ne_of_isGardenAlgebra {N d : ℕ} (L : Fin N → SignedPerm d)
    (hG : IsGardenAlgebra N d (fun c ↦ signedPermToMatrix ℝ (L c))
      (fun c ↦ (signedPermToMatrix ℝ (L c))ᵀ))
    {c₁ c₂ : Fin N} (hc : c₁ ≠ c₂) (b : Fin d) :
    (L c₁).perm b ≠ (L c₂).perm b := by
  intro heq
  set f := (L c₁).perm b
  have hentry := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M f f)
    (hG.left_mul_right_anticomm hc)
  have mul_diag : ∀ x y : Fin N, (L x).perm b = f → (L y).perm b = f →
      (signedPermToMatrix ℝ (L x) * (signedPermToMatrix ℝ (L y))ᵀ) f f =
        (if (L x).sign b then (-1 : ℝ) else 1) * (if (L y).sign b then (-1 : ℝ) else 1) := by
    intro x y hx hy
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · simp only [Matrix.transpose_apply, signedPermToMatrix_apply, hx, hy, ↓reduceIte, mul_one]
    · intro k _ hk
      have hkx : (L x).perm k ≠ f := fun h ↦ hk ((L x).perm.injective (h.trans hx.symm))
      simp [signedPermToMatrix_apply, hkx]
    · intro hb_mem
      exact False.elim (hb_mem (Finset.mem_univ b))
  simp only [Matrix.add_apply, Matrix.zero_apply,
    mul_diag c₁ c₂ rfl heq.symm, mul_diag c₂ c₁ heq.symm rfl] at hentry
  by_cases hs₁ : (L c₁).sign b = true <;> by_cases hs₂ : (L c₂).sign b = true <;>
    simp [hs₁, hs₂] at hentry

/-- **Converse Adinkra construction**: given `hN : 0 < N` (used as a fallback color on non-edges),
`L : Fin N → SignedPerm d` whose matrices
`(signedPermToMatrix ℝ (L c), (signedPermToMatrix ℝ (L c))ᵀ)` form a Garden algebra, and a
compatible height grading `hgt : Fin d ⊕ Fin d → ℤ`, constructs a pre-Adinkra `Adinkra N d`
recovering `L` and satisfying `IsOddDash`. -/
noncomputable def ofSignedPerm {N d : ℕ} (hN : 0 < N) (L : Fin N → SignedPerm d)
    (hG : IsGardenAlgebra N d (fun c ↦ signedPermToMatrix ℝ (L c))
      (fun c ↦ (signedPermToMatrix ℝ (L c))ᵀ))
    (hgt : Fin d ⊕ Fin d → ℤ)
    (hhgt : ∀ (c : Fin N) (b : Fin d),
      hgt (Sum.inl b) - hgt (Sum.inr ((L c).perm b)) = 1 ∨
      hgt (Sum.inr ((L c).perm b)) - hgt (Sum.inl b) = 1) :
    Adinkra N d where
  graph :=
    { Adj := fun u v ↦ match u, v with
        | Sum.inl b, Sum.inr f => ∃ c : Fin N, (L c).perm b = f
        | Sum.inr f, Sum.inl b => ∃ c : Fin N, (L c).perm b = f
        | _, _ => False
      symm := ⟨fun u v huv ↦ by
        rcases u with b | f <;> rcases v with b' | f' <;> exact huv⟩
      loopless := ⟨fun u hu ↦ by
        rcases u with b | f <;> exact hu⟩ }
  bipartite := by
    intro u v huv
    rcases u with b | f <;> rcases v with b' | f'
    · exact False.elim huv
    · simp
    · simp
    · exact False.elim huv
  color u v := by
    classical
    exact match u, v with
    | Sum.inl b, Sum.inr f =>
        if h : ∃ c : Fin N, (L c).perm b = f then Classical.choose h else ⟨0, hN⟩
    | Sum.inr f, Sum.inl b =>
        if h : ∃ c : Fin N, (L c).perm b = f then Classical.choose h else ⟨0, hN⟩
    | _, _ => ⟨0, hN⟩
  color_symm u v := by
    rcases u with b | f <;> rcases v with b' | f' <;> rfl
  color_unique_boson := by
    intro b c
    classical
    have hself : ∀ (c' : Fin N) (b' : Fin d),
        (if h : ∃ k : Fin N, (L k).perm b' = (L c').perm b' then Classical.choose h else ⟨0, hN⟩) =
          c' := by
      intro c' b'
      have hex : ∃ k : Fin N, (L k).perm b' = (L c').perm b' := ⟨c', rfl⟩
      rw [dite_eq_left hex]
      by_contra hne
      exact perm_ne_of_isGardenAlgebra L hG hne b' (Classical.choose_spec hex)
    refine ⟨(L c).perm b, ⟨⟨c, rfl⟩, hself c b⟩, ?_⟩
    rintro f' ⟨⟨c', hc'⟩, hcol⟩
    subst hc'
    dsimp only at hcol
    rw [hself c' b] at hcol
    rw [hcol]
  color_unique_fermion := by
    intro f c
    classical
    have hself : ∀ (c' : Fin N) (b' : Fin d),
        (if h : ∃ k : Fin N, (L k).perm b' = (L c').perm b' then Classical.choose h else ⟨0, hN⟩) =
          c' := by
      intro c' b'
      have hex : ∃ k : Fin N, (L k).perm b' = (L c').perm b' := ⟨c', rfl⟩
      rw [dite_eq_left hex]
      by_contra hne
      exact perm_ne_of_isGardenAlgebra L hG hne b' (Classical.choose_spec hex)
    refine ⟨(L c).perm⁻¹ f, ⟨⟨c, (L c).perm.apply_symm_apply f⟩, ?_⟩, ?_⟩
    · nth_rw 2 [← (L c).perm.apply_symm_apply f]
      exact hself c ((L c).perm⁻¹ f)
    · rintro b' ⟨⟨c', hc'⟩, hcol⟩
      dsimp only at hcol
      have hcol' : (if h : ∃ k : Fin N, (L k).perm b' = (L c').perm b'
          then Classical.choose h else ⟨0, hN⟩) = c := by
        simpa [hc'] using hcol
      rw [hself c' b'] at hcol'
      subst hcol'
      exact ((L c').perm.eq_symm_apply).mpr hc'
  dash u v := by
    classical
    exact match u, v with
    | Sum.inl b, Sum.inr f =>
        if h : ∃ c : Fin N, (L c).perm b = f then (L (Classical.choose h)).sign b else false
    | Sum.inr f, Sum.inl b =>
        if h : ∃ c : Fin N, (L c).perm b = f then (L (Classical.choose h)).sign b else false
    | _, _ => false
  dash_symm u v := by
    rcases u with b | f <;> rcases v with b' | f' <;> rfl
  height := hgt
  height_adj := by
    intro u v huv
    rcases u with b | f <;> rcases v with b' | f'
    · exact False.elim huv
    · obtain ⟨c, rfl⟩ := huv
      exact hhgt c b
    · obtain ⟨c, rfl⟩ := huv
      exact (hhgt c b').symm
    · exact False.elim huv

/-- Adjacency characterization for `Adinkra.ofSignedPerm`. -/
theorem ofSignedPerm_adj_inl_inr {N d : ℕ} (hN : 0 < N) (L : Fin N → SignedPerm d)
    (hG : IsGardenAlgebra N d (fun c ↦ signedPermToMatrix ℝ (L c))
      (fun c ↦ (signedPermToMatrix ℝ (L c))ᵀ))
    (hgt : Fin d ⊕ Fin d → ℤ)
    (hhgt : ∀ c b, hgt (Sum.inl b) - hgt (Sum.inr ((L c).perm b)) = 1 ∨
      hgt (Sum.inr ((L c).perm b)) - hgt (Sum.inl b) = 1) (b f : Fin d) :
    (ofSignedPerm hN L hG hgt hhgt).graph.Adj (Sum.inl b) (Sum.inr f) ↔
      ∃ c : Fin N, (L c).perm b = f := by
  rfl

/-- Height function of `Adinkra.ofSignedPerm`. -/
@[simp, grind =]
theorem height_ofSignedPerm {N d : ℕ} (hN : 0 < N) (L : Fin N → SignedPerm d)
    (hG : IsGardenAlgebra N d (fun c ↦ signedPermToMatrix ℝ (L c))
      (fun c ↦ (signedPermToMatrix ℝ (L c))ᵀ))
    (hgt : Fin d ⊕ Fin d → ℤ)
    (hhgt : ∀ c b, hgt (Sum.inl b) - hgt (Sum.inr ((L c).perm b)) = 1 ∨
      hgt (Sum.inr ((L c).perm b)) - hgt (Sum.inl b) = 1) :
    (ofSignedPerm hN L hG hgt hhgt).height = hgt := by
  rfl

/-- Recovering the signed permutation `L c` from `Adinkra.ofSignedPerm`. -/
@[simp, grind =]
theorem toSignedPerm_ofSignedPerm {N d : ℕ} (hN : 0 < N) (L : Fin N → SignedPerm d)
    (hG : IsGardenAlgebra N d (fun c ↦ signedPermToMatrix ℝ (L c))
      (fun c ↦ (signedPermToMatrix ℝ (L c))ᵀ))
    (hgt : Fin d ⊕ Fin d → ℤ)
    (hhgt : ∀ c b, hgt (Sum.inl b) - hgt (Sum.inr ((L c).perm b)) = 1 ∨
      hgt (Sum.inr ((L c).perm b)) - hgt (Sum.inl b) = 1) (c : Fin N) :
    (ofSignedPerm hN L hG hgt hhgt).toSignedPerm c = L c := by
  classical
  have hcol : ∀ b : Fin d,
      (ofSignedPerm hN L hG hgt hhgt).color (Sum.inl b) (Sum.inr ((L c).perm b)) = c := by
    intro b
    have hex : ∃ k : Fin N, (L k).perm b = (L c).perm b := ⟨c, rfl⟩
    change (if h : ∃ k : Fin N, (L k).perm b = (L c).perm b
      then Classical.choose h else ⟨0, hN⟩) = c
    rw [dite_eq_left hex]
    by_contra hne
    exact perm_ne_of_isGardenAlgebra L hG hne b (Classical.choose_spec hex)
  have hperm : ((ofSignedPerm hN L hG hgt hhgt).toSignedPerm c).perm = (L c).perm := by
    refine Equiv.Perm.ext fun b ↦ ?_
    rw [toSignedPerm_perm_eq_iff]
    exact ⟨⟨c, rfl⟩, hcol b⟩
  refine SignedPerm.ext hperm (funext fun b ↦ ?_)
  have hb : ((ofSignedPerm hN L hG hgt hhgt).toSignedPerm c).perm b = (L c).perm b := by
    rw [hperm]
  rw [toSignedPerm_sign, hb]
  have hex : ∃ k : Fin N, (L k).perm b = (L c).perm b := ⟨c, rfl⟩
  change (if h : ∃ k : Fin N, (L k).perm b = (L c).perm b
    then (L (Classical.choose h)).sign b else false) = (L c).sign b
  rw [dite_eq_left hex]
  have hceq : Classical.choose hex = c := by
    by_contra hne
    exact perm_ne_of_isGardenAlgebra L hG hne b (Classical.choose_spec hex)
  rw [hceq]

/-- Recovering `fun c ↦ signedPermToMatrix ℝ (L c)` as `toLeftMatrix` of `Adinkra.ofSignedPerm`. -/
@[simp, grind =]
theorem toLeftMatrix_ofSignedPerm {N d : ℕ} (hN : 0 < N) (L : Fin N → SignedPerm d)
    (hG : IsGardenAlgebra N d (fun c ↦ signedPermToMatrix ℝ (L c))
      (fun c ↦ (signedPermToMatrix ℝ (L c))ᵀ))
    (hgt : Fin d ⊕ Fin d → ℤ)
    (hhgt : ∀ c b, hgt (Sum.inl b) - hgt (Sum.inr ((L c).perm b)) = 1 ∨
      hgt (Sum.inr ((L c).perm b)) - hgt (Sum.inl b) = 1) :
    (ofSignedPerm hN L hG hgt hhgt).toLeftMatrix = fun c ↦ signedPermToMatrix ℝ (L c) := by
  ext c f b
  unfold toLeftMatrix
  rw [toSignedPerm_ofSignedPerm]

/-- Recovering `fun c ↦ (signedPermToMatrix ℝ (L c))ᵀ` as `toRightMatrix` of
`Adinkra.ofSignedPerm`. -/
@[simp, grind =]
theorem toRightMatrix_ofSignedPerm {N d : ℕ} (hN : 0 < N) (L : Fin N → SignedPerm d)
    (hG : IsGardenAlgebra N d (fun c ↦ signedPermToMatrix ℝ (L c))
      (fun c ↦ (signedPermToMatrix ℝ (L c))ᵀ))
    (hgt : Fin d ⊕ Fin d → ℤ)
    (hhgt : ∀ c b, hgt (Sum.inl b) - hgt (Sum.inr ((L c).perm b)) = 1 ∨
      hgt (Sum.inr ((L c).perm b)) - hgt (Sum.inl b) = 1) :
    (ofSignedPerm hN L hG hgt hhgt).toRightMatrix = fun c ↦ (signedPermToMatrix ℝ (L c))ᵀ := by
  ext c b f
  unfold toRightMatrix
  rw [toLeftMatrix_ofSignedPerm]

/-- The Adinkra constructed by `Adinkra.ofSignedPerm` satisfies `IsOddDash`. -/
theorem isOddDash_ofSignedPerm {N d : ℕ} (hN : 0 < N) (L : Fin N → SignedPerm d)
    (hG : IsGardenAlgebra N d (fun c ↦ signedPermToMatrix ℝ (L c))
      (fun c ↦ (signedPermToMatrix ℝ (L c))ᵀ))
    (hgt : Fin d ⊕ Fin d → ℤ)
    (hhgt : ∀ c b, hgt (Sum.inl b) - hgt (Sum.inr ((L c).perm b)) = 1 ∨
      hgt (Sum.inr ((L c).perm b)) - hgt (Sum.inl b) = 1) :
    (ofSignedPerm hN L hG hgt hhgt).IsOddDash := by
  rw [← isGardenAlgebra_iff_isOddDash, toLeftMatrix_ofSignedPerm, toRightMatrix_ofSignedPerm]
  exact hG

/-- Canonical valise height grading on `Fin d ⊕ Fin d`, assigning `0` to bosons and `1` to
fermions. -/
def valiseHeight (d : ℕ) : Fin d ⊕ Fin d → ℤ :=
  Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)

@[simp, grind =]
theorem valiseHeight_inl (d : ℕ) (b : Fin d) : valiseHeight d (Sum.inl b) = 0 := by rfl

@[simp, grind =]
theorem valiseHeight_inr (d : ℕ) (f : Fin d) : valiseHeight d (Sum.inr f) = 1 := by rfl

/-- Valise Adinkra constructed from a real signed-permutation Garden algebra with `0 < N`. -/
noncomputable def ofSignedPermValise {N d : ℕ} (hN : 0 < N) (L : Fin N → SignedPerm d)
    (hG : IsGardenAlgebra N d (fun c ↦ signedPermToMatrix ℝ (L c))
      (fun c ↦ (signedPermToMatrix ℝ (L c))ᵀ)) :
    Adinkra N d :=
  ofSignedPerm hN L hG (valiseHeight d) fun _ _ ↦
    Or.inr (by simp only [valiseHeight_inr, valiseHeight_inl, sub_zero])

/-- The valise Adinkra `Adinkra.ofSignedPermValise` satisfies `IsOddDash`. -/
theorem isOddDash_ofSignedPermValise {N d : ℕ} (hN : 0 < N) (L : Fin N → SignedPerm d)
    (hG : IsGardenAlgebra N d (fun c ↦ signedPermToMatrix ℝ (L c))
      (fun c ↦ (signedPermToMatrix ℝ (L c))ᵀ)) :
    (ofSignedPermValise hN L hG).IsOddDash := by
  unfold ofSignedPermValise
  exact isOddDash_ofSignedPerm hN L hG (valiseHeight d) fun _ _ ↦
    Or.inr (by simp only [valiseHeight_inr, valiseHeight_inl, sub_zero])

/-! ### 4. Block-Diagonal Direct Sum and Disconnectedness -/

/-- Canonical equivalence `(Fin d₁ ⊕ Fin d₁) ⊕ (Fin d₂ ⊕ Fin d₂) ≃ Fin (d₁ + d₂) ⊕ Fin (d₁ + d₂)`
splitting bosons and fermions of a direct-sum Adinkra into its two summands. -/
def directSumVertexEquiv (d₁ d₂ : ℕ) :
    (Fin d₁ ⊕ Fin d₁) ⊕ (Fin d₂ ⊕ Fin d₂) ≃ Fin (d₁ + d₂) ⊕ Fin (d₁ + d₂) :=
  (Equiv.sumSumSumComm (Fin d₁) (Fin d₁) (Fin d₂) (Fin d₂)).trans
    (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)

@[simp, grind =]
theorem directSumVertexEquiv_symm_inl_castAdd {d₁ d₂ : ℕ} (b : Fin d₁) :
    (directSumVertexEquiv d₁ d₂).symm (Sum.inl (Fin.castAdd d₂ b)) = Sum.inl (Sum.inl b) := by
  simp [directSumVertexEquiv]

@[simp, grind =]
theorem directSumVertexEquiv_symm_inl_natAdd {d₁ d₂ : ℕ} (b : Fin d₂) :
    (directSumVertexEquiv d₁ d₂).symm (Sum.inl (Fin.natAdd d₁ b)) = Sum.inr (Sum.inl b) := by
  simp [directSumVertexEquiv]

@[simp, grind =]
theorem directSumVertexEquiv_symm_inr_castAdd {d₁ d₂ : ℕ} (f : Fin d₁) :
    (directSumVertexEquiv d₁ d₂).symm (Sum.inr (Fin.castAdd d₂ f)) = Sum.inl (Sum.inr f) := by
  simp [directSumVertexEquiv]

@[simp, grind =]
theorem directSumVertexEquiv_symm_inr_natAdd {d₁ d₂ : ℕ} (f : Fin d₂) :
    (directSumVertexEquiv d₁ d₂).symm (Sum.inr (Fin.natAdd d₁ f)) = Sum.inr (Sum.inr f) := by
  simp [directSumVertexEquiv]

/-- Direct sum (disjoint union) `A₁.directSum A₂ : Adinkra N (d₁ + d₂)` of two `N`-colored
Adinkras `A₁ : Adinkra N d₁` and `A₂ : Adinkra N d₂`. -/
def directSum {N d₁ d₂ : ℕ} (A₁ : Adinkra N d₁) (A₂ : Adinkra N d₂) :
    Adinkra N (d₁ + d₂) where
  graph :=
    { Adj := fun u v ↦
        match (directSumVertexEquiv d₁ d₂).symm u, (directSumVertexEquiv d₁ d₂).symm v with
        | Sum.inl u₁, Sum.inl v₁ => A₁.graph.Adj u₁ v₁
        | Sum.inr u₂, Sum.inr v₂ => A₂.graph.Adj u₂ v₂
        | _, _ => False
      symm := ⟨fun u v huv ↦ by
        generalize (directSumVertexEquiv d₁ d₂).symm u = xu at huv ⊢
        generalize (directSumVertexEquiv d₁ d₂).symm v = xv at huv ⊢
        rcases xu with u₁ | u₂ <;> rcases xv with v₁ | v₂
        · exact SimpleGraph.Adj.symm huv
        · exact False.elim huv
        · exact False.elim huv
        · exact SimpleGraph.Adj.symm huv⟩
      loopless := ⟨fun u hu ↦ by
        generalize (directSumVertexEquiv d₁ d₂).symm u = xu at hu
        rcases xu with u₁ | u₂
        · exact A₁.graph.loopless.irrefl u₁ hu
        · exact A₂.graph.loopless.irrefl u₂ hu⟩ }
  bipartite := by
    intro u v huv
    dsimp only at huv
    rcases u with b | f <;> rcases v with b' | f'
    · induction b using Fin.addCases <;> induction b' using Fin.addCases <;>
        simp only [directSumVertexEquiv_symm_inl_castAdd,
          directSumVertexEquiv_symm_inl_natAdd] at huv
      · exact absurd huv (A₁.not_adj_inl_inl _ _)
      · exact absurd huv (A₂.not_adj_inl_inl _ _)
    · simp
    · simp
    · induction f using Fin.addCases <;> induction f' using Fin.addCases <;>
        simp only [directSumVertexEquiv_symm_inr_castAdd,
          directSumVertexEquiv_symm_inr_natAdd] at huv
      · exact absurd huv (A₁.not_adj_inr_inr _ _)
      · exact absurd huv (A₂.not_adj_inr_inr _ _)
  color u v :=
    match (directSumVertexEquiv d₁ d₂).symm u, (directSumVertexEquiv d₁ d₂).symm v with
    | Sum.inl u₁, Sum.inl v₁ => A₁.color u₁ v₁
    | Sum.inr u₂, Sum.inr v₂ => A₂.color u₂ v₂
    | Sum.inl u₁, Sum.inr _ => A₁.color u₁ u₁
    | Sum.inr _, Sum.inl v₁ => A₁.color v₁ v₁
  color_symm := by
    intro u v
    cases (directSumVertexEquiv d₁ d₂).symm u <;>
      cases (directSumVertexEquiv d₁ d₂).symm v
    · exact A₁.color_symm _ _
    · rfl
    · rfl
    · exact A₂.color_symm _ _
  color_unique_boson := by
    intro b c
    induction b using Fin.addCases with
    | left b₁ =>
      obtain ⟨f₁, hf₁, huniq₁⟩ := A₁.color_unique_boson b₁ c
      refine ⟨Fin.castAdd d₂ f₁, by simpa using hf₁, fun f' hf' ↦ ?_⟩
      dsimp only at hf'
      induction f' using Fin.addCases with
      | left f₁' =>
        simp only [directSumVertexEquiv_symm_inl_castAdd,
          directSumVertexEquiv_symm_inr_castAdd] at hf'
        exact congrArg (Fin.castAdd d₂) (huniq₁ f₁' hf')
      | right f₂' =>
        simp only [directSumVertexEquiv_symm_inl_castAdd,
          directSumVertexEquiv_symm_inr_natAdd, false_and] at hf'
    | right b₂ =>
      obtain ⟨f₂, hf₂, huniq₂⟩ := A₂.color_unique_boson b₂ c
      refine ⟨Fin.natAdd d₁ f₂, by simpa using hf₂, fun f' hf' ↦ ?_⟩
      dsimp only at hf'
      induction f' using Fin.addCases with
      | left f₁' =>
        simp only [directSumVertexEquiv_symm_inl_natAdd,
          directSumVertexEquiv_symm_inr_castAdd, false_and] at hf'
      | right f₂' =>
        simp only [directSumVertexEquiv_symm_inl_natAdd,
          directSumVertexEquiv_symm_inr_natAdd] at hf'
        exact congrArg (Fin.natAdd d₁) (huniq₂ f₂' hf')
  color_unique_fermion := by
    intro f c
    induction f using Fin.addCases with
    | left f₁ =>
      obtain ⟨b₁, hb₁, huniq₁⟩ := A₁.color_unique_fermion f₁ c
      refine ⟨Fin.castAdd d₂ b₁, by simpa using hb₁, fun b' hb' ↦ ?_⟩
      dsimp only at hb'
      induction b' using Fin.addCases with
      | left b₁' =>
        simp only [directSumVertexEquiv_symm_inl_castAdd,
          directSumVertexEquiv_symm_inr_castAdd] at hb'
        exact congrArg (Fin.castAdd d₂) (huniq₁ b₁' hb')
      | right b₂' =>
        simp only [directSumVertexEquiv_symm_inl_natAdd,
          directSumVertexEquiv_symm_inr_castAdd, false_and] at hb'
    | right f₂ =>
      obtain ⟨b₂, hb₂, huniq₂⟩ := A₂.color_unique_fermion f₂ c
      refine ⟨Fin.natAdd d₁ b₂, by simpa using hb₂, fun b' hb' ↦ ?_⟩
      dsimp only at hb'
      induction b' using Fin.addCases with
      | left b₁' =>
        simp only [directSumVertexEquiv_symm_inl_castAdd,
          directSumVertexEquiv_symm_inr_natAdd, false_and] at hb'
      | right b₂' =>
        simp only [directSumVertexEquiv_symm_inl_natAdd,
          directSumVertexEquiv_symm_inr_natAdd] at hb'
        exact congrArg (Fin.natAdd d₁) (huniq₂ b₂' hb')
  dash u v :=
    match (directSumVertexEquiv d₁ d₂).symm u, (directSumVertexEquiv d₁ d₂).symm v with
    | Sum.inl u₁, Sum.inl v₁ => A₁.dash u₁ v₁
    | Sum.inr u₂, Sum.inr v₂ => A₂.dash u₂ v₂
    | _, _ => false
  dash_symm := by
    intro u v
    cases (directSumVertexEquiv d₁ d₂).symm u <;>
      cases (directSumVertexEquiv d₁ d₂).symm v
    · exact A₁.dash_symm _ _
    · rfl
    · rfl
    · exact A₂.dash_symm _ _
  height u :=
    match (directSumVertexEquiv d₁ d₂).symm u with
    | Sum.inl u₁ => A₁.height u₁
    | Sum.inr u₂ => A₂.height u₂
  height_adj := by
    intro u v huv
    dsimp only at huv ⊢
    generalize (directSumVertexEquiv d₁ d₂).symm u = xu at huv ⊢
    generalize (directSumVertexEquiv d₁ d₂).symm v = xv at huv ⊢
    rcases xu with u₁ | u₂ <;> rcases xv with v₁ | v₂
    · exact A₁.height_adj _ _ huv
    · exact False.elim huv
    · exact False.elim huv
    · exact A₂.height_adj _ _ huv

@[simp, grind =]
theorem directSum_adj_inl_castAdd_inr_castAdd {N d₁ d₂ : ℕ}
    (A₁ : Adinkra N d₁) (A₂ : Adinkra N d₂) (b₁ f₁ : Fin d₁) :
    (A₁.directSum A₂).graph.Adj (Sum.inl (Fin.castAdd d₂ b₁)) (Sum.inr (Fin.castAdd d₂ f₁)) ↔
      A₁.graph.Adj (Sum.inl b₁) (Sum.inr f₁) := by
  simp [directSum]

@[simp, grind =]
theorem directSum_adj_inl_natAdd_inr_natAdd {N d₁ d₂ : ℕ}
    (A₁ : Adinkra N d₁) (A₂ : Adinkra N d₂) (b₂ f₂ : Fin d₂) :
    (A₁.directSum A₂).graph.Adj (Sum.inl (Fin.natAdd d₁ b₂)) (Sum.inr (Fin.natAdd d₁ f₂)) ↔
      A₂.graph.Adj (Sum.inl b₂) (Sum.inr f₂) := by
  simp [directSum]

@[simp, grind =]
theorem directSum_adj_inl_castAdd_inr_natAdd_iff {N d₁ d₂ : ℕ}
    (A₁ : Adinkra N d₁) (A₂ : Adinkra N d₂) (b₁ : Fin d₁) (f₂ : Fin d₂) :
    (A₁.directSum A₂).graph.Adj (Sum.inl (Fin.castAdd d₂ b₁)) (Sum.inr (Fin.natAdd d₁ f₂)) ↔
      False := by
  simp [directSum]

@[simp, grind =]
theorem directSum_adj_inl_natAdd_inr_castAdd_iff {N d₁ d₂ : ℕ}
    (A₁ : Adinkra N d₁) (A₂ : Adinkra N d₂) (b₂ : Fin d₂) (f₁ : Fin d₁) :
    (A₁.directSum A₂).graph.Adj (Sum.inl (Fin.natAdd d₁ b₂)) (Sum.inr (Fin.castAdd d₂ f₁)) ↔
      False := by
  simp [directSum]

@[simp, grind =]
theorem directSum_color_inl_castAdd_inr_castAdd {N d₁ d₂ : ℕ}
    (A₁ : Adinkra N d₁) (A₂ : Adinkra N d₂) (b₁ f₁ : Fin d₁) :
    (A₁.directSum A₂).color (Sum.inl (Fin.castAdd d₂ b₁)) (Sum.inr (Fin.castAdd d₂ f₁)) =
      A₁.color (Sum.inl b₁) (Sum.inr f₁) := by
  simp [directSum]

@[simp, grind =]
theorem directSum_color_inl_natAdd_inr_natAdd {N d₁ d₂ : ℕ}
    (A₁ : Adinkra N d₁) (A₂ : Adinkra N d₂) (b₂ f₂ : Fin d₂) :
    (A₁.directSum A₂).color (Sum.inl (Fin.natAdd d₁ b₂)) (Sum.inr (Fin.natAdd d₁ f₂)) =
      A₂.color (Sum.inl b₂) (Sum.inr f₂) := by
  simp [directSum]

@[simp, grind =]
theorem directSum_dash_inl_castAdd_inr_castAdd {N d₁ d₂ : ℕ}
    (A₁ : Adinkra N d₁) (A₂ : Adinkra N d₂) (b₁ f₁ : Fin d₁) :
    (A₁.directSum A₂).dash (Sum.inl (Fin.castAdd d₂ b₁)) (Sum.inr (Fin.castAdd d₂ f₁)) =
      A₁.dash (Sum.inl b₁) (Sum.inr f₁) := by
  simp [directSum]

@[simp, grind =]
theorem directSum_dash_inl_natAdd_inr_natAdd {N d₁ d₂ : ℕ}
    (A₁ : Adinkra N d₁) (A₂ : Adinkra N d₂) (b₂ f₂ : Fin d₂) :
    (A₁.directSum A₂).dash (Sum.inl (Fin.natAdd d₁ b₂)) (Sum.inr (Fin.natAdd d₁ f₂)) =
      A₂.dash (Sum.inl b₂) (Sum.inr f₂) := by
  simp [directSum]

@[simp, grind =]
theorem directSum_height_inl_castAdd {N d₁ d₂ : ℕ}
    (A₁ : Adinkra N d₁) (A₂ : Adinkra N d₂) (b₁ : Fin d₁) :
    (A₁.directSum A₂).height (Sum.inl (Fin.castAdd d₂ b₁)) = A₁.height (Sum.inl b₁) := by
  simp [directSum]

@[simp, grind =]
theorem directSum_height_inl_natAdd {N d₁ d₂ : ℕ}
    (A₁ : Adinkra N d₁) (A₂ : Adinkra N d₂) (b₂ : Fin d₂) :
    (A₁.directSum A₂).height (Sum.inl (Fin.natAdd d₁ b₂)) = A₂.height (Sum.inl b₂) := by
  simp [directSum]

@[simp, grind =]
theorem directSum_height_inr_castAdd {N d₁ d₂ : ℕ}
    (A₁ : Adinkra N d₁) (A₂ : Adinkra N d₂) (f₁ : Fin d₁) :
    (A₁.directSum A₂).height (Sum.inr (Fin.castAdd d₂ f₁)) = A₁.height (Sum.inr f₁) := by
  simp [directSum]

@[simp, grind =]
theorem directSum_height_inr_natAdd {N d₁ d₂ : ℕ}
    (A₁ : Adinkra N d₁) (A₂ : Adinkra N d₂) (f₂ : Fin d₂) :
    (A₁.directSum A₂).height (Sum.inr (Fin.natAdd d₁ f₂)) = A₂.height (Sum.inr f₂) := by
  simp [directSum]

/-- The direct sum `A₁.directSum A₂` preserves the odd-dash $4$-cycle rule `IsOddDash`. -/
theorem isOddDash_directSum {N d₁ d₂ : ℕ} {A₁ : Adinkra N d₁} {A₂ : Adinkra N d₂}
    (h₁ : A₁.IsOddDash) (h₂ : A₂.IsOddDash) :
    (A₁.directSum A₂).IsOddDash := by
  rw [isOddDash_iff_bosonFermion] at h₁ h₂ ⊢
  intro b₁ b₂ f₁ f₂ c₁ c₂ hc hadj₁ hcol₁ hadj₂ hcol₂ hadj₃ hcol₃
  induction b₁ using Fin.addCases with
  | left b₁' =>
    induction f₁ using Fin.addCases with
    | right f₁'' => simp at hadj₁
    | left f₁' =>
      induction b₂ using Fin.addCases with
      | right b₂'' => simp at hadj₂
      | left b₂' =>
        induction f₂ using Fin.addCases with
        | right f₂'' => simp at hadj₃
        | left f₂' =>
          simp only [directSum_adj_inl_castAdd_inr_castAdd,
            directSum_color_inl_castAdd_inr_castAdd,
            directSum_dash_inl_castAdd_inr_castAdd] at hadj₁ hcol₁ hadj₂ hcol₂ hadj₃ hcol₃ ⊢
          exact h₁ b₁' b₂' f₁' f₂' c₁ c₂ hc hadj₁ hcol₁ hadj₂ hcol₂ hadj₃ hcol₃
  | right b₁'' =>
    induction f₁ using Fin.addCases with
    | left f₁' => simp at hadj₁
    | right f₁'' =>
      induction b₂ using Fin.addCases with
      | left b₂' => simp at hadj₂
      | right b₂'' =>
        induction f₂ using Fin.addCases with
        | left f₂' => simp at hadj₃
        | right f₂'' =>
          simp only [directSum_adj_inl_natAdd_inr_natAdd,
            directSum_color_inl_natAdd_inr_natAdd,
            directSum_dash_inl_natAdd_inr_natAdd] at hadj₁ hcol₁ hadj₂ hcol₂ hadj₃ hcol₃ ⊢
          exact h₂ b₁'' b₂'' f₁'' f₂'' c₁ c₂ hc hadj₁ hcol₁ hadj₂ hcol₂ hadj₃ hcol₃

/-- Signed permutation of `A₁.directSum A₂` at color `c` acts blockwise via
`Equiv.Perm.finSumPerm` and `Fin.addCases`. -/
theorem toSignedPerm_directSum {N d₁ d₂ : ℕ} (A₁ : Adinkra N d₁) (A₂ : Adinkra N d₂)
    (c : Fin N) :
    (A₁.directSum A₂).toSignedPerm c =
      ⟨Equiv.Perm.finSumPerm (A₁.toSignedPerm c).perm (A₂.toSignedPerm c).perm,
        Fin.addCases (A₁.toSignedPerm c).sign (A₂.toSignedPerm c).sign⟩ := by
  have hperm : ((A₁.directSum A₂).toSignedPerm c).perm =
      Equiv.Perm.finSumPerm (A₁.toSignedPerm c).perm (A₂.toSignedPerm c).perm := by
    refine Equiv.Perm.ext fun b ↦ ?_
    induction b using Fin.addCases with
    | left b₁ =>
      rw [toSignedPerm_perm_eq_iff]
      simp [A₁.toSignedPerm_adj c b₁, A₁.toSignedPerm_color c b₁]
    | right b₂ =>
      rw [toSignedPerm_perm_eq_iff]
      simp [A₂.toSignedPerm_adj c b₂, A₂.toSignedPerm_color c b₂]
  refine SignedPerm.ext hperm (funext fun b ↦ ?_)
  induction b using Fin.addCases with
  | left b₁ =>
    have hb : ((A₁.directSum A₂).toSignedPerm c).perm (Fin.castAdd d₂ b₁) =
        Fin.castAdd d₂ ((A₁.toSignedPerm c).perm b₁) := by
      rw [hperm]; simp
    rw [toSignedPerm_sign, hb, directSum_dash_inl_castAdd_inr_castAdd]
    simp
  | right b₂ =>
    have hb : ((A₁.directSum A₂).toSignedPerm c).perm (Fin.natAdd d₁ b₂) =
        Fin.natAdd d₁ ((A₂.toSignedPerm c).perm b₂) := by
      rw [hperm]; simp
    rw [toSignedPerm_sign, hb, directSum_dash_inl_natAdd_inr_natAdd]
    simp

/-- Block-diagonal decomposition of `(A₁.directSum A₂).toLeftMatrix c` under `finSumFinEquiv`. -/
theorem toLeftMatrix_directSum {N d₁ d₂ : ℕ} (A₁ : Adinkra N d₁) (A₂ : Adinkra N d₂)
    (c : Fin N) :
    ((A₁.directSum A₂).toLeftMatrix c).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (A₁.toLeftMatrix c) 0 0 (A₂.toLeftMatrix c) := by
  ext r c'
  rcases r with f₁ | f₂ <;> rcases c' with b₁ | b₂
  · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, Matrix.fromBlocks_apply₁₁,
      toLeftMatrix_apply, toSignedPerm_directSum, Equiv.Perm.finSumPerm_apply_castAdd,
      Fin.castAdd_inj, directSum_dash_inl_castAdd_inr_castAdd]
  · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, toLeftMatrix_apply, toSignedPerm_directSum,
      Equiv.Perm.finSumPerm_apply_natAdd]
    rw [ite_eq_right_iff]
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
    omega
  · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, toLeftMatrix_apply, toSignedPerm_directSum,
      Equiv.Perm.finSumPerm_apply_castAdd]
    rw [ite_eq_right_iff]
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_right, Matrix.fromBlocks_apply₂₂,
      toLeftMatrix_apply, toSignedPerm_directSum, Equiv.Perm.finSumPerm_apply_natAdd,
      Fin.natAdd_inj, directSum_dash_inl_natAdd_inr_natAdd]

/-- The direct sum of two Adinkras satisfying `IsOddDash` yields a Garden algebra. -/
theorem isGardenAlgebra_directSum {N d₁ d₂ : ℕ} {A₁ : Adinkra N d₁} {A₂ : Adinkra N d₂}
    (h₁ : A₁.IsOddDash) (h₂ : A₂.IsOddDash) :
    IsGardenAlgebra N (d₁ + d₂) (A₁.directSum A₂).toLeftMatrix
      (A₁.directSum A₂).toRightMatrix :=
  (A₁.directSum A₂).isGardenAlgebra (isOddDash_directSum h₁ h₂)

private lemma reachable_map_eq_of_adj {V : Type*} (G : SimpleGraph V) (f : V → Bool)
    (hf : ∀ x y, G.Adj x y → f x = f y) {u v : V} (h : G.Reachable u v) :
    f u = f v := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (hf _ _ hadj).trans ih

/-- Whenever both summands have positive dimension (`0 < d₁` and `0 < d₂`), the direct sum
`A₁.directSum A₂` is disconnected (`¬ (A₁.directSum A₂).graph.Connected`). -/
theorem not_connected_directSum {N d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (A₁ : Adinkra N d₁) (A₂ : Adinkra N d₂) :
    ¬ (A₁.directSum A₂).graph.Connected := by
  intro hconn
  have hinv := reachable_map_eq_of_adj (A₁.directSum A₂).graph
    (fun x ↦ ((directSumVertexEquiv d₁ d₂).symm x).isLeft)
    (fun x y hadj ↦ by
      dsimp only [directSum] at hadj
      generalize (directSumVertexEquiv d₁ d₂).symm x = xx at hadj ⊢
      generalize (directSumVertexEquiv d₁ d₂).symm y = xy at hadj ⊢
      rcases xx with x₁ | x₂ <;> rcases xy with y₁ | y₂
      · rfl
      · exact False.elim hadj
      · exact False.elim hadj
      · rfl)
    (hconn.preconnected (Sum.inl (Fin.castAdd d₂ ⟨0, hd₁⟩)) (Sum.inl (Fin.natAdd d₁ ⟨0, hd₂⟩)))
  rw [directSumVertexEquiv_symm_inl_castAdd, directSumVertexEquiv_symm_inl_natAdd] at hinv
  simp at hinv

end Adinkra

/-! ### 5. Concrete (4, 4) Chiral Supermultiplet Witness and Separation -/

/-- The four signed permutations `SignedPerm 4` of the valise four-dimensional $\mathcal{N} = 1$
chiral supermultiplet. -/
@[expose] def chiralMultipletSignedPerm : Fin 4 → SignedPerm 4
  | 0 => ⟨⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩, ![false, false, false, false]⟩
  | 1 => ⟨⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩, ![false, true, true, false]⟩
  | 2 => ⟨⟨![2, 1, 3, 0], ![3, 1, 0, 2], by decide, by decide⟩, ![false, false, true, true]⟩
  | 3 => ⟨⟨![3, 0, 2, 1], ![1, 3, 2, 0], by decide, by decide⟩, ![false, true, false, true]⟩

/-- The four chiral supermultiplet signed permutation matrices form a $(4, 4)$ Garden algebra
over `ℝ`. -/
theorem chiralMultipletSignedPerm_isGardenAlgebra :
    IsGardenAlgebra 4 4 (fun c ↦ signedPermToMatrix ℝ (chiralMultipletSignedPerm c))
      (fun c ↦ (signedPermToMatrix ℝ (chiralMultipletSignedPerm c))ᵀ) := by
  rw [isGardenAlgebra_iff_left_mul_right two_ne_zero 4 4]
  intro i j
  fin_cases i <;> fin_cases j <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [chiralMultipletSignedPerm, signedPermToMatrix_apply, Matrix.mul_apply,
      Fin.sum_univ_four] <;> norm_num

/-- The valise $(4, 4)$ Adinkra of the four-dimensional $\mathcal{N} = 1$ chiral supermultiplet. -/
noncomputable def chiralMultipletAdinkra : Adinkra 4 4 :=
  Adinkra.ofSignedPermValise (by decide) chiralMultipletSignedPerm
    chiralMultipletSignedPerm_isGardenAlgebra

/-- The chiral supermultiplet Adinkra satisfies the odd-dash $4$-cycle rule `IsOddDash`. -/
theorem chiralMultipletAdinkra_isOddDash : chiralMultipletAdinkra.IsOddDash := by
  unfold chiralMultipletAdinkra
  exact Adinkra.isOddDash_ofSignedPermValise (by decide) chiralMultipletSignedPerm
    chiralMultipletSignedPerm_isGardenAlgebra

/-- The chiral supermultiplet Adinkra is connected (`chiralMultipletAdinkra.graph.Connected`). -/
theorem chiralMultipletAdinkra_connected : chiralMultipletAdinkra.graph.Connected := by
  have hadj : ∀ (c b : Fin 4),
      chiralMultipletAdinkra.graph.Adj (Sum.inl b)
        (Sum.inr ((chiralMultipletSignedPerm c).perm b)) := fun c b ↦ by
    unfold chiralMultipletAdinkra Adinkra.ofSignedPermValise
    rw [Adinkra.ofSignedPerm_adj_inl_inr]
    exact ⟨c, rfl⟩
  have h0f : ∀ f : Fin 4, chiralMultipletAdinkra.graph.Reachable (Sum.inl 0) (Sum.inr f) := by
    intro f
    fin_cases f
    · exact (hadj 0 0).reachable
    · exact (hadj 1 0).reachable
    · exact (hadj 2 0).reachable
    · exact (hadj 3 0).reachable
  have h0b : ∀ b : Fin 4, chiralMultipletAdinkra.graph.Reachable (Sum.inl 0) (Sum.inl b) := by
    intro b
    fin_cases b
    · exact SimpleGraph.Reachable.rfl
    · exact (h0f 3).trans (hadj 0 1).reachable.symm
    · exact (h0f 1).trans (hadj 0 2).reachable.symm
    · exact (h0f 2).trans (hadj 0 3).reachable.symm
  have h0v : ∀ v : Fin 4 ⊕ Fin 4, chiralMultipletAdinkra.graph.Reachable (Sum.inl 0) v := by
    rintro (b | f)
    · exact h0b b
    · exact h0f f
  exact { preconnected := fun u v ↦ (h0v u).symm.trans (h0v v), nonempty := ⟨Sum.inl 0⟩ }

/-- The direct sum of two copies of `chiralMultipletAdinkra` is disconnected. -/
theorem not_connected_chiralMultipletAdinkra_directSum :
    ¬ (chiralMultipletAdinkra.directSum chiralMultipletAdinkra).graph.Connected :=
  Adinkra.not_connected_directSum (by decide) (by decide)
    chiralMultipletAdinkra chiralMultipletAdinkra

end PaperLib.GardenAlgebra
