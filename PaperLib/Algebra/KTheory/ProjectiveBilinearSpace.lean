module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Ring

/-!
# Projective Symmetric and Alternating Bilinear Spaces and Commutative-Ring Grothendieck–Witt Rings

This module constructs universe-polymorphic matrix presentations of unimodular symmetric and
alternating bilinear spaces on finitely generated projective `R`-modules (`R : Type u`,
`[CommRing R]`), defines the commutative Grothendieck–Witt ring `ringGW0 R` and Witt ring
`ringWittGroup R` together with their symplectic ($\varepsilon = -1$) counterparts `symplecticGW0 R`
and `symplecticWittGroup R`, proves explicit metabolic-to-hyperbolic splitting when $2 \in R^\times$
(`metabolic_iso_hyperbolic_of_isUnit_two`), and establishes the canonical field comparison ring
isomorphisms `ringGW0FieldEquiv : ringGW0 K ≃+* TauCeti.WittGrothendieckRing K` and
`ringWittGroupFieldEquiv : ringWittGroup K ≃+* TauCeti.WittRing K` when `[Invertible (2 : K)]`.
Projection API: `hyperbolic_proj`, `stdPlane_proj`.
-/

@[expose] public section

noncomputable section

open Matrix QuadraticMap
open scoped Kronecker

namespace HermitianKTheory

/-! ### 1. Projective Symmetric Spaces, $\mathrm{GW}_0(R)$, and $W(R)$ -/

section CommRingGW

universe u

/-- Finite index trees in `Type 0` closed under empty, singleton, `Fin n`, disjoint union, and
Cartesian product. -/
inductive IdxTree : Type
  | empty : IdxTree
  | unit : IdxTree
  | fin (n : ℕ) : IdxTree
  | sum (I J : IdxTree) : IdxTree
  | prod (I J : IdxTree) : IdxTree

/-- Underlying finite type in `Type 0` of an `IdxTree`. -/
@[reducible] def IdxTree.toType : IdxTree → Type
  | .empty => PEmpty
  | .unit => Unit
  | .fin n => Fin n
  | .sum I J => I.toType ⊕ J.toType
  | .prod I J => I.toType × J.toType

instance instFintypeIdxTree : ∀ I : IdxTree, Fintype I.toType
  | .empty => inferInstanceAs (Fintype PEmpty)
  | .unit => inferInstanceAs (Fintype Unit)
  | .fin n => inferInstanceAs (Fintype (Fin n))
  | .sum I J => @instFintypeSum I.toType J.toType (instFintypeIdxTree I) (instFintypeIdxTree J)
  | .prod I J => @instFintypeProd I.toType J.toType (instFintypeIdxTree I) (instFintypeIdxTree J)

instance instDecidableEqIdxTree : ∀ I : IdxTree, DecidableEq I.toType
  | .empty => inferInstanceAs (DecidableEq PEmpty)
  | .unit => inferInstanceAs (DecidableEq Unit)
  | .fin n => inferInstanceAs (DecidableEq (Fin n))
  | .sum I J => @instDecidableEqSum I.toType J.toType
      (instDecidableEqIdxTree I) (instDecidableEqIdxTree J)
  | .prod I J => @instDecidableEqProd I.toType J.toType
      (instDecidableEqIdxTree I) (instDecidableEqIdxTree J)

/-- Idempotent matrix presentation of a finitely generated projective `R`-module in `Type u`. -/
structure IdemProj (R : Type u) [CommRing R] : Type u where
  /-- Index tree for the ambient free module. -/
  idx : IdxTree
  /-- Idempotent matrix `P * P = P`. -/
  proj : Matrix idx.toType idx.toType R
  /-- Idempotency witness. -/
  isIdem : proj * proj = proj

/-- Projective unimodular symmetric bilinear space `(P, B)` over a commutative ring `R : Type u`. -/
structure ProjSymmSpace (R : Type u) [CommRing R] : Type u extends IdemProj R where
  /-- Symmetric Gram matrix restricted to `im(proj)`. -/
  gram : Matrix idx.toType idx.toType R
  /-- Left support `Pᵀ * B = B`. -/
  proj_transpose_mul_gram : proj.transpose * gram = gram
  /-- Right support `B * P = B`. -/
  gram_mul_proj : gram * proj = gram
  /-- Symmetry `Bᵀ = B`. -/
  gram_transpose : gram.transpose = gram
  /-- Unimodularity on `im(proj)`: existence of inverse `B'` between `im(projᵀ)` and `im(proj)`. -/
  unimodular : ∃ invGram : Matrix idx.toType idx.toType R,
    proj * invGram = invGram ∧ invGram * proj.transpose = invGram ∧
    invGram * gram = proj ∧ gram * invGram = proj.transpose

namespace ProjSymmSpace

variable {R : Type u} [CommRing R]

/-- Matrix isometry between two projective symmetric bilinear presentations. -/
structure Isometry (S₁ S₂ : ProjSymmSpace R) : Type u where
  /-- Forward module isomorphism matrix `U : im(P₁) → im(P₂)`. -/
  hom : Matrix S₂.idx.toType S₁.idx.toType R
  /-- Inverse module isomorphism matrix `V : im(P₂) → im(P₁)`. -/
  inv : Matrix S₁.idx.toType S₂.idx.toType R
  proj_mul_hom : S₂.proj * hom = hom
  hom_mul_proj : hom * S₁.proj = hom
  proj_mul_inv : S₁.proj * inv = inv
  inv_mul_proj : inv * S₂.proj = inv
  inv_mul_hom : inv * hom = S₁.proj
  hom_mul_inv : hom * inv = S₂.proj
  preserve_gram : hom.transpose * S₂.gram * hom = S₁.gram

/-- Identity isometry on `S : ProjSymmSpace R`. -/
def Isometry.refl (S : ProjSymmSpace R) : Isometry S S :=
  ⟨S.proj, S.proj, S.isIdem, S.isIdem, S.isIdem, S.isIdem, S.isIdem, S.isIdem,
    by rw [S.proj_transpose_mul_gram, S.gram_mul_proj]⟩

/-- Inverse isometry `S₂ ≅ S₁` of `e : Isometry S₁ S₂`. -/
def Isometry.symm {S₁ S₂ : ProjSymmSpace R} (e : Isometry S₁ S₂) : Isometry S₂ S₁ :=
  ⟨e.inv, e.hom, e.proj_mul_inv, e.inv_mul_proj, e.proj_mul_hom, e.hom_mul_proj,
    e.hom_mul_inv, e.inv_mul_hom, by
      calc e.inv.transpose * S₁.gram * e.inv
        _ = (e.hom * e.inv).transpose * S₂.gram * (e.hom * e.inv) := by
            rw [← e.preserve_gram]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = S₂.gram := by rw [e.hom_mul_inv, S₂.proj_transpose_mul_gram, S₂.gram_mul_proj]⟩

/-- Composite isometry `S₁ ≅ S₃` of `e₁ : Isometry S₁ S₂` and `e₂ : Isometry S₂ S₃`. -/
def Isometry.trans {S₁ S₂ S₃ : ProjSymmSpace R} (e₁ : Isometry S₁ S₂) (e₂ : Isometry S₂ S₃) :
    Isometry S₁ S₃ :=
  ⟨e₂.hom * e₁.hom, e₁.inv * e₂.inv, by rw [← Matrix.mul_assoc, e₂.proj_mul_hom],
    by rw [Matrix.mul_assoc, e₁.hom_mul_proj], by rw [← Matrix.mul_assoc, e₁.proj_mul_inv],
    by rw [Matrix.mul_assoc, e₂.inv_mul_proj],
    by rw [Matrix.mul_assoc, ← Matrix.mul_assoc e₂.inv, e₂.inv_mul_hom, e₁.proj_mul_hom,
         e₁.inv_mul_hom],
    by rw [Matrix.mul_assoc, ← Matrix.mul_assoc e₁.hom, e₁.hom_mul_inv, e₂.proj_mul_inv,
         e₂.hom_mul_inv],
    by calc (e₂.hom * e₁.hom).transpose * S₃.gram * (e₂.hom * e₁.hom)
         _ = e₁.hom.transpose * (e₂.hom.transpose * S₃.gram * e₂.hom) * e₁.hom := by
             simp only [Matrix.transpose_mul, Matrix.mul_assoc]
         _ = S₁.gram := by rw [e₂.preserve_gram, e₁.preserve_gram]⟩

/-- Reindexing `S : ProjSymmSpace R` along an equivalence `e : S.idx.toType ≃ idx'.toType`. -/
@[reducible] def reindex (S : ProjSymmSpace R) {idx' : IdxTree} (e : S.idx.toType ≃ idx'.toType) :
    ProjSymmSpace R where
  idx := idx'
  proj := S.proj.submatrix e.symm e.symm
  isIdem := by rw [Matrix.submatrix_mul_equiv, S.isIdem]
  gram := S.gram.submatrix e.symm e.symm
  proj_transpose_mul_gram := by
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, S.proj_transpose_mul_gram]
  gram_mul_proj := by rw [Matrix.submatrix_mul_equiv, S.gram_mul_proj]
  gram_transpose := by rw [Matrix.transpose_submatrix, S.gram_transpose]
  unimodular := by
    obtain ⟨B', h1, h2, h3, h4⟩ := S.unimodular
    exact ⟨B'.submatrix e.symm e.symm,
      by rw [Matrix.submatrix_mul_equiv, h1],
      by rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, h2],
      by rw [Matrix.submatrix_mul_equiv, h3],
      by rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, h4]⟩

/-- Canonical matrix isometry `S ≅ S.reindex e`. -/
def reindexIsometry (S : ProjSymmSpace R) {idx' : IdxTree} (e : S.idx.toType ≃ idx'.toType) :
    Isometry S (S.reindex e) where
  hom := S.proj.submatrix e.symm id
  inv := S.proj.submatrix id e.symm
  proj_mul_hom := by rw [Matrix.submatrix_mul_equiv, S.isIdem]
  hom_mul_proj := by
    have h := Matrix.submatrix_mul_equiv S.proj S.proj e.symm (Equiv.refl _) id
    simpa [S.isIdem] using h
  proj_mul_inv := by
    have h := Matrix.submatrix_mul_equiv S.proj S.proj id (Equiv.refl _) e.symm
    simpa [S.isIdem] using h
  inv_mul_proj := by rw [Matrix.submatrix_mul_equiv, S.isIdem]
  inv_mul_hom := by rw [Matrix.submatrix_mul_equiv, S.isIdem]; rfl
  hom_mul_inv := by
    have h := Matrix.submatrix_mul_equiv S.proj S.proj e.symm (Equiv.refl _) e.symm
    simpa [S.isIdem] using h
  preserve_gram := by
    have h1 : (S.proj.submatrix e.symm id).transpose * S.gram.submatrix e.symm e.symm =
        (S.proj.transpose * S.gram).submatrix id e.symm := by
      rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]
    rw [h1, S.proj_transpose_mul_gram, Matrix.submatrix_mul_equiv, S.gram_mul_proj]; rfl

/-- Zero space `(0, 0)`. -/
@[reducible] def zero (S : Type u) [CommRing S] : ProjSymmSpace S :=
  ⟨⟨.empty, 0, by simp⟩, 0, by simp, by simp, by simp, ⟨0, by simp⟩⟩

/-- Unit space `⟨1⟩` on `S`. -/
@[reducible] def one (S : Type u) [CommRing S] : ProjSymmSpace S :=
  ⟨⟨.unit, 1, by simp⟩, 1, by simp, by simp, by simp, ⟨1, by simp⟩⟩

/-- Orthogonal sum `S₁ ⊥ S₂` via `Matrix.fromBlocks`. -/
@[reducible] def orthSum (S₁ S₂ : ProjSymmSpace R) : ProjSymmSpace R where
  idx := .sum S₁.idx S₂.idx
  proj := Matrix.fromBlocks S₁.proj 0 0 S₂.proj
  isIdem := by simp [Matrix.fromBlocks_multiply, S₁.isIdem, S₂.isIdem]
  gram := Matrix.fromBlocks S₁.gram 0 0 S₂.gram
  proj_transpose_mul_gram := by
    simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      S₁.proj_transpose_mul_gram, S₂.proj_transpose_mul_gram]
  gram_mul_proj := by simp [Matrix.fromBlocks_multiply, S₁.gram_mul_proj, S₂.gram_mul_proj]
  gram_transpose := by simp [Matrix.fromBlocks_transpose, S₁.gram_transpose, S₂.gram_transpose]
  unimodular := by
    obtain ⟨B₁, h11, h12, h13, h14⟩ := S₁.unimodular
    obtain ⟨B₂, h21, h22, h23, h24⟩ := S₂.unimodular
    exact ⟨Matrix.fromBlocks B₁ 0 0 B₂,
      by simp [Matrix.fromBlocks_multiply, h11, h21],
      by simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, h12, h22],
      by simp [Matrix.fromBlocks_multiply, h13, h23],
      by simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, h14, h24]⟩

/-- Tensor product `S₁ ⊗ S₂` via Kronecker product `⊗ₖ`. -/
@[reducible] def tmul (S₁ S₂ : ProjSymmSpace R) : ProjSymmSpace R where
  idx := .prod S₁.idx S₂.idx
  proj := S₁.proj ⊗ₖ S₂.proj
  isIdem := by rw [← Matrix.mul_kronecker_mul, S₁.isIdem, S₂.isIdem]
  gram := S₁.gram ⊗ₖ S₂.gram
  proj_transpose_mul_gram := by
    have htr : (S₁.proj ⊗ₖ S₂.proj).transpose = S₁.proj.transpose ⊗ₖ S₂.proj.transpose := by
      ext; simp
    rw [htr, ← Matrix.mul_kronecker_mul, S₁.proj_transpose_mul_gram, S₂.proj_transpose_mul_gram]
  gram_mul_proj := by rw [← Matrix.mul_kronecker_mul, S₁.gram_mul_proj, S₂.gram_mul_proj]
  gram_transpose := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    change S₁.gram j₁ i₁ * S₂.gram j₂ i₂ = S₁.gram i₁ j₁ * S₂.gram i₂ j₂
    rw [← Matrix.transpose_apply S₁.gram, S₁.gram_transpose,
      ← Matrix.transpose_apply S₂.gram, S₂.gram_transpose]
  unimodular := by
    obtain ⟨B₁, h11, h12, h13, h14⟩ := S₁.unimodular
    obtain ⟨B₂, h21, h22, h23, h24⟩ := S₂.unimodular
    have htr : (S₁.proj ⊗ₖ S₂.proj).transpose = S₁.proj.transpose ⊗ₖ S₂.proj.transpose := by
      ext; simp
    exact ⟨B₁ ⊗ₖ B₂,
      by rw [← Matrix.mul_kronecker_mul, h11, h21],
      by rw [htr, ← Matrix.mul_kronecker_mul, h12, h22],
      by rw [← Matrix.mul_kronecker_mul, h13, h23],
      by rw [htr, ← Matrix.mul_kronecker_mul, h14, h24]⟩

/-- Split metabolic space on `Q ⊕ Q*` with diagonal block `α` (`Q * α = α`, `α * Qᵀ = α`,
`αᵀ = α`). -/
@[reducible] def metabolic (Q : IdemProj R) (α : Matrix Q.idx.toType Q.idx.toType R)
    (hQα : Q.proj * α = α) (hαQ : α * Q.proj.transpose = α) (hαs : α.transpose = α) :
    ProjSymmSpace R where
  idx := .sum Q.idx Q.idx
  proj := Matrix.fromBlocks Q.proj 0 0 Q.proj.transpose
  isIdem := by
    have hQt : Q.proj.transpose * Q.proj.transpose = Q.proj.transpose := by
      rw [← Matrix.transpose_mul, Q.isIdem]
    simp [Matrix.fromBlocks_multiply, Q.isIdem, hQt]
  gram := Matrix.fromBlocks 0 Q.proj.transpose Q.proj α
  proj_transpose_mul_gram := by
    have hQt : Q.proj.transpose * Q.proj.transpose = Q.proj.transpose := by
      rw [← Matrix.transpose_mul, Q.isIdem]
    simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Q.isIdem, hQt, hQα]
  gram_mul_proj := by
    have hQt : Q.proj.transpose * Q.proj.transpose = Q.proj.transpose := by
      rw [← Matrix.transpose_mul, Q.isIdem]
    simp [Matrix.fromBlocks_multiply, Q.isIdem, hQt, hαQ]
  gram_transpose := by simp [Matrix.fromBlocks_transpose, hαs]
  unimodular := by
    have hQt : Q.proj.transpose * Q.proj.transpose = Q.proj.transpose := by
      rw [← Matrix.transpose_mul, Q.isIdem]
    refine ⟨Matrix.fromBlocks (-α) Q.proj Q.proj.transpose 0, ?_, ?_, ?_, ?_⟩
    · simp [Matrix.fromBlocks_multiply, Q.isIdem, hQt, hQα]
    · simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Q.isIdem, hQt, hαQ]
    · simp [Matrix.fromBlocks_multiply, Q.isIdem, hQt, hQα, hαQ]
    · simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Q.isIdem, hQt, hQα, hαQ]

/-- Hyperbolic space $\mathbb{H}(Q)$ (`α = 0`) on a projective presentation `Q`. -/
@[reducible] def hyperbolic (Q : IdemProj R) : ProjSymmSpace R :=
  metabolic Q 0 (by simp) (by simp) (by simp)

end ProjSymmSpace

/-- **Half-Invertible Metabolic Splitting**: when `2 ∈ Rˣ`, every split metabolic projective
symmetric space `(Q ⊕ Q*, [0, Qᵀ; Q, α])` is isometric to the hyperbolic space $\mathbb{H}(Q)$. -/
theorem metabolic_iso_hyperbolic_of_isUnit_two {R : Type u} [CommRing R] (h2 : IsUnit (2 : R))
    (Q : IdemProj R) (α : Matrix Q.idx.toType Q.idx.toType R)
    (hQα : Q.proj * α = α) (hαQ : α * Q.proj.transpose = α) (hαs : α.transpose = α) :
    Nonempty ((ProjSymmSpace.hyperbolic Q).Isometry
      (ProjSymmSpace.metabolic Q α hQα hαQ hαs)) := by
  let half : R := ↑h2.unit⁻¹
  have h2half : (2 : R) * half = 1 := h2.mul_val_inv
  have hQt : Q.proj.transpose * Q.proj.transpose = Q.proj.transpose := by
    rw [← Matrix.transpose_mul, Q.isIdem]
  refine ⟨⟨Matrix.fromBlocks Q.proj (-(half • α)) 0 Q.proj.transpose,
    Matrix.fromBlocks Q.proj (half • α) 0 Q.proj.transpose,
    by simp [Matrix.fromBlocks_multiply, Q.isIdem, hQt, hQα],
    by simp [Matrix.fromBlocks_multiply, Q.isIdem, hQt, hαQ],
    by simp [Matrix.fromBlocks_multiply, Q.isIdem, hQt, hQα],
    by simp [Matrix.fromBlocks_multiply, Q.isIdem, hQt, hαQ],
    by simp [Matrix.fromBlocks_multiply, Q.isIdem, hQt, hQα, hαQ],
    by simp [Matrix.fromBlocks_multiply, Q.isIdem, hQt, hQα, hαQ],
    by rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
       have h22 : -(half • α) + (-(half • α) + α) = 0 := by
         rw [← add_assoc, ← neg_add, ← add_smul, ← two_mul, h2half, one_smul, neg_add_cancel]
       simp [Matrix.transpose_neg, Matrix.transpose_smul, hαs, Q.isIdem, hQt,
         hQα, hαQ, Matrix.add_mul, h22]⟩⟩

/-- Isometry setoid on `ProjSymmSpace R`. -/
def projSymmSetoid (R : Type u) [CommRing R] : Setoid (ProjSymmSpace R) where
  r S₁ S₂ := Nonempty (S₁.Isometry S₂)
  iseqv :=
    { refl := fun S ↦ ⟨.refl S⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- Commutative semiring of isometry classes of projective unimodular symmetric spaces over `R`. -/
def ProjSymmClass (R : Type u) [CommRing R] : Type u :=
  Quotient (projSymmSetoid R)

namespace ProjSymmClass

variable {R : Type u} [CommRing R]

/-- Isometry class `[S]` in `ProjSymmClass R`. -/
@[reducible] def mk (S : ProjSymmSpace R) : ProjSymmClass R := Quotient.mk (projSymmSetoid R) S

theorem orthSum_congr {A₁ A₂ B₁ B₂ : ProjSymmSpace R}
    (eA : A₁.Isometry A₂) (eB : B₁.Isometry B₂) :
    Nonempty ((A₁.orthSum B₁).Isometry (A₂.orthSum B₂)) :=
  ⟨⟨Matrix.fromBlocks eA.hom 0 0 eB.hom, Matrix.fromBlocks eA.inv 0 0 eB.inv,
    by simp [Matrix.fromBlocks_multiply, eA.proj_mul_hom, eB.proj_mul_hom],
    by simp [Matrix.fromBlocks_multiply, eA.hom_mul_proj, eB.hom_mul_proj],
    by simp [Matrix.fromBlocks_multiply, eA.proj_mul_inv, eB.proj_mul_inv],
    by simp [Matrix.fromBlocks_multiply, eA.inv_mul_proj, eB.inv_mul_proj],
    by simp [Matrix.fromBlocks_multiply, eA.inv_mul_hom, eB.inv_mul_hom],
    by simp [Matrix.fromBlocks_multiply, eA.hom_mul_inv, eB.hom_mul_inv],
    by simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
         eA.preserve_gram, eB.preserve_gram]⟩⟩

theorem tmul_congr {A₁ A₂ B₁ B₂ : ProjSymmSpace R}
    (eA : A₁.Isometry A₂) (eB : B₁.Isometry B₂) :
    Nonempty ((A₁.tmul B₁).Isometry (A₂.tmul B₂)) :=
  ⟨⟨eA.hom ⊗ₖ eB.hom, eA.inv ⊗ₖ eB.inv,
    by rw [← Matrix.mul_kronecker_mul, eA.proj_mul_hom, eB.proj_mul_hom],
    by rw [← Matrix.mul_kronecker_mul, eA.hom_mul_proj, eB.hom_mul_proj],
    by rw [← Matrix.mul_kronecker_mul, eA.proj_mul_inv, eB.proj_mul_inv],
    by rw [← Matrix.mul_kronecker_mul, eA.inv_mul_proj, eB.inv_mul_proj],
    by rw [← Matrix.mul_kronecker_mul, eA.inv_mul_hom, eB.inv_mul_hom],
    by rw [← Matrix.mul_kronecker_mul, eA.hom_mul_inv, eB.hom_mul_inv],
    by have htr : (eA.hom ⊗ₖ eB.hom).transpose = eA.hom.transpose ⊗ₖ eB.hom.transpose := by
         ext; simp
       rw [htr, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
         eA.preserve_gram, eB.preserve_gram]⟩⟩

theorem reindex_eq_iff {S₁ S₂ : ProjSymmSpace R} {idx' : IdxTree} (e : S₁.idx.toType ≃ idx'.toType)
    (hidx : S₂.idx = idx') (hP : S₁.proj.submatrix e.symm e.symm = hidx ▸ S₂.proj)
    (hG : S₁.gram.submatrix e.symm e.symm = hidx ▸ S₂.gram) :
    mk S₁ = mk S₂ := by
  cases S₂ with
  | mk base₂ gram₂ hp₂ hg₂ hgt₂ hun₂ =>
    cases base₂ with
    | mk idx₂ proj₂ hid₂ =>
      dsimp at hidx; subst hidx; dsimp at hP hG
      have hre : S₁.reindex e = ⟨⟨idx₂, proj₂, hid₂⟩, gram₂, hp₂, hg₂, hgt₂, hun₂⟩ := by
        dsimp [ProjSymmSpace.reindex]; subst hP; subst hG; rfl
      rw [← hre]; exact Quotient.sound ⟨S₁.reindexIsometry e⟩

@[reducible] instance instZero : Zero (ProjSymmClass R) := ⟨mk (ProjSymmSpace.zero R)⟩
@[reducible] instance instOne : One (ProjSymmClass R) := ⟨mk (ProjSymmSpace.one R)⟩
@[reducible] instance instAdd : Add (ProjSymmClass R) :=
  ⟨Quotient.map₂ ProjSymmSpace.orthSum fun _ _ ⟨e₁⟩ _ _ ⟨e₂⟩ ↦ orthSum_congr e₁ e₂⟩
@[reducible] instance instMul : Mul (ProjSymmClass R) :=
  ⟨Quotient.map₂ ProjSymmSpace.tmul fun _ _ ⟨e₁⟩ _ _ ⟨e₂⟩ ↦ tmul_congr e₁ e₂⟩

instance instCommSemiring : CommSemiring (ProjSymmClass R) where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  add_assoc a b c := Quotient.inductionOn₃ a b c fun S₁ S₂ S₃ ↦
    reindex_eq_iff (idx' := .sum S₁.idx (.sum S₂.idx S₃.idx)) (Equiv.sumAssoc _ _ _) rfl
      (by ext (i | (j | k)) (i' | (j' | k')) <;> rfl)
      (by ext (i | (j | k)) (i' | (j' | k')) <;> rfl)
  zero_add a := Quotient.inductionOn a fun S ↦
    reindex_eq_iff (idx' := S.idx) (Equiv.emptySum PEmpty S.idx.toType) rfl
      (by ext i j; rfl) (by ext i j; rfl)
  add_zero a := Quotient.inductionOn a fun S ↦
    reindex_eq_iff (idx' := S.idx) (Equiv.sumEmpty S.idx.toType PEmpty) rfl
      (by ext i j; rfl) (by ext i j; rfl)
  add_comm a b := Quotient.inductionOn₂ a b fun S₁ S₂ ↦
    reindex_eq_iff (idx' := .sum S₂.idx S₁.idx) (Equiv.sumComm _ _) rfl
      (by ext (i | j) (i' | j') <;> rfl) (by ext (i | j) (i' | j') <;> rfl)
  nsmul := nsmulRec
  nsmul_zero := fun _ ↦ rfl
  nsmul_succ := fun _ _ ↦ rfl
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun S₁ S₂ S₃ ↦
    reindex_eq_iff (idx' := .prod S₁.idx (.prod S₂.idx S₃.idx)) (Equiv.prodAssoc _ _ _) rfl
      (by ext ⟨i, j, k⟩ ⟨i', j', k'⟩; exact mul_assoc _ _ _)
      (by ext ⟨i, j, k⟩ ⟨i', j', k'⟩; exact mul_assoc _ _ _)
  one_mul a := Quotient.inductionOn a fun S ↦
    reindex_eq_iff (idx' := S.idx) (Equiv.punitProd _) rfl
      (by ext i j; exact one_mul _) (by ext i j; exact one_mul _)
  mul_one a := Quotient.inductionOn a fun S ↦
    reindex_eq_iff (idx' := S.idx) (Equiv.prodPUnit _) rfl
      (by ext i j; exact mul_one _) (by ext i j; exact mul_one _)
  mul_comm a b := Quotient.inductionOn₂ a b fun S₁ S₂ ↦
    reindex_eq_iff (idx' := .prod S₂.idx S₁.idx) (Equiv.prodComm _ _) rfl
      (by ext ⟨i, j⟩ ⟨i', j'⟩; exact mul_comm _ _)
      (by ext ⟨i, j⟩ ⟨i', j'⟩; exact mul_comm _ _)
  zero_mul a := Quotient.inductionOn a fun S ↦
    reindex_eq_iff (idx' := .empty)
      { toFun := fun x ↦ x.1, invFun := PEmpty.elim,
        left_inv := fun x ↦ x.1.elim, right_inv := fun x ↦ x.elim } rfl
      (by ext ⟨⟩) (by ext ⟨⟩)
  mul_zero a := Quotient.inductionOn a fun S ↦
    reindex_eq_iff (idx' := .empty)
      { toFun := fun x ↦ x.2, invFun := PEmpty.elim,
        left_inv := fun x ↦ x.2.elim, right_inv := fun x ↦ x.elim } rfl
      (by ext ⟨⟩) (by ext ⟨⟩)
  left_distrib a b c := Quotient.inductionOn₃ a b c fun S₁ S₂ S₃ ↦
    reindex_eq_iff (idx' := .sum (.prod S₁.idx S₂.idx) (.prod S₁.idx S₃.idx))
      (Equiv.prodSumDistrib _ _ _) rfl
      (by ext (⟨i, j⟩ | ⟨i, k⟩) (⟨i', j'⟩ | ⟨i', k'⟩) <;>
            simp [ProjSymmSpace.orthSum, ProjSymmSpace.tmul])
      (by ext (⟨i, j⟩ | ⟨i, k⟩) (⟨i', j'⟩ | ⟨i', k'⟩) <;>
            simp [ProjSymmSpace.orthSum, ProjSymmSpace.tmul])
  right_distrib a b c := Quotient.inductionOn₃ a b c fun S₁ S₂ S₃ ↦
    reindex_eq_iff (idx' := .sum (.prod S₁.idx S₃.idx) (.prod S₂.idx S₃.idx))
      (Equiv.sumProdDistrib _ _ _) rfl
      (by ext (⟨i, k⟩ | ⟨j, k⟩) (⟨i', k'⟩ | ⟨j', k'⟩) <;>
            simp [ProjSymmSpace.orthSum, ProjSymmSpace.tmul])
      (by ext (⟨i, k⟩ | ⟨j, k⟩) (⟨i', k'⟩ | ⟨j', k'⟩) <;>
            simp [ProjSymmSpace.orthSum, ProjSymmSpace.tmul])

end ProjSymmClass

/-- Ideal generated by split metabolic relations `[metabolic(Q, α)] - [hyperbolic(Q)]`. -/
def metabolicIdeal (R : Type u) [CommRing R] :
    Ideal (Algebra.GrothendieckAddGroup (ProjSymmClass R)) :=
  Ideal.span
    {z | ∃ (Q : IdemProj R) (α : Matrix Q.idx.toType Q.idx.toType R)
      (hQα : Q.proj * α = α) (hαQ : α * Q.proj.transpose = α) (hαs : α.transpose = α),
      z = Algebra.GrothendieckAddGroup.of
            (ProjSymmClass.mk (ProjSymmSpace.metabolic Q α hQα hαQ hαs)) -
          Algebra.GrothendieckAddGroup.of (ProjSymmClass.mk (ProjSymmSpace.hyperbolic Q))}

/-- **Commutative-ring Grothendieck–Witt ring** $\mathrm{GW}_0(R)$ of unimodular symmetric bilinear
forms on finitely generated projective `R`-modules (`R : Type u`). -/
def ringGW0 (R : Type u) [CommRing R] : Type u :=
  Algebra.GrothendieckAddGroup (ProjSymmClass R) ⧸ metabolicIdeal R

instance instCommRingRingGW0 (R : Type u) [CommRing R] : CommRing (ringGW0 R) :=
  Ideal.Quotient.commRing (metabolicIdeal R)

/-- Class of a projective symmetric bilinear space in `ringGW0 R`. -/
def ringGW0Of {R : Type u} [CommRing R] (S : ProjSymmSpace R) : ringGW0 R :=
  Ideal.Quotient.mk (metabolicIdeal R) (Algebra.GrothendieckAddGroup.of (ProjSymmClass.mk S))

/-- Hyperbolic ideal in `ringGW0 R` generated by $[\mathbb{H}(Q)]$ for projective modules `Q`. -/
def ringHyperbolicIdeal (R : Type u) [CommRing R] : Ideal (ringGW0 R) :=
  Ideal.span (Set.range fun Q : IdemProj R ↦ ringGW0Of (ProjSymmSpace.hyperbolic Q))

/-- **Commutative-ring Witt ring** $W(R) = \mathrm{GW}_0(R) / \langle [\mathbb{H}(Q)] \rangle$
(`R : Type u`). -/
def ringWittGroup (R : Type u) [CommRing R] : Type u :=
  ringGW0 R ⧸ ringHyperbolicIdeal R

instance instCommRingRingWittGroup (R : Type u) [CommRing R] : CommRing (ringWittGroup R) :=
  Ideal.Quotient.commRing (ringHyperbolicIdeal R)

/-! ### 2. Symplectic ($\varepsilon = -1$) Projective Forms, $\mathrm{GW}_0^{-1}(R)$, $W^{-1}(R)$ -/

/-- Projective unimodular alternating/symplectic bilinear space over a commutative ring `R`. -/
structure ProjAltSpace (R : Type u) [CommRing R] : Type u extends IdemProj R where
  /-- Alternating Gram matrix `B` restricted to `im(proj)`. -/
  gram : Matrix idx.toType idx.toType R
  proj_transpose_mul_gram : proj.transpose * gram = gram
  gram_mul_proj : gram * proj = gram
  /-- Alternating condition `v ⬝ᵥ B v = 0` for all `v` (implies `Bᵀ = -B`). -/
  gram_alt : ∀ v : idx.toType → R, dotProduct v (gram.mulVec v) = 0
  unimodular : ∃ invGram : Matrix idx.toType idx.toType R,
    proj * invGram = invGram ∧ invGram * proj.transpose = invGram ∧
    invGram * gram = proj ∧ gram * invGram = proj.transpose

namespace ProjAltSpace

variable {R : Type u} [CommRing R]

theorem gram_transpose (S : ProjAltSpace R) : S.gram.transpose = -S.gram := by
  have hsingle (a b : S.idx.toType) :
      dotProduct (Pi.single a 1) (S.gram.mulVec (Pi.single b 1)) = S.gram a b := by
    simp [single_dotProduct]
  ext i j
  by_cases hij : i = j
  · subst hij
    have h0 := S.gram_alt (Pi.single i 1)
    rw [hsingle] at h0; simp [Matrix.transpose_apply, h0]
  · have hsum := S.gram_alt (Pi.single i 1 + Pi.single j 1)
    have hi := S.gram_alt (Pi.single i 1)
    have hj := S.gram_alt (Pi.single j 1)
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      hi, hj, hsingle i j, hsingle j i, zero_add, add_zero] at hsum
    rw [Matrix.transpose_apply, Matrix.neg_apply]
    exact eq_neg_of_add_eq_zero_left (by rwa [add_comm] at hsum)

/-- An **isometry** `S₁ ≅ S₂` of projective unimodular alternating spaces. -/
structure Isometry (S₁ S₂ : ProjAltSpace R) : Type u where
  /-- Forward module isomorphism matrix `U : im(P₁) → im(P₂)`. -/
  hom : Matrix S₂.idx.toType S₁.idx.toType R
  /-- Inverse module isomorphism matrix `V : im(P₂) → im(P₁)`. -/
  inv : Matrix S₁.idx.toType S₂.idx.toType R
  proj_mul_hom : S₂.proj * hom = hom
  hom_mul_proj : hom * S₁.proj = hom
  proj_mul_inv : S₁.proj * inv = inv
  inv_mul_proj : inv * S₂.proj = inv
  inv_mul_hom : inv * hom = S₁.proj
  hom_mul_inv : hom * inv = S₂.proj
  preserve_gram : hom.transpose * S₂.gram * hom = S₁.gram

/-- Identity isometry on `S : ProjAltSpace R`. -/
def Isometry.refl (S : ProjAltSpace R) : Isometry S S :=
  ⟨S.proj, S.proj, S.isIdem, S.isIdem, S.isIdem, S.isIdem, S.isIdem, S.isIdem,
    by rw [S.proj_transpose_mul_gram, S.gram_mul_proj]⟩

@[simp] theorem Isometry.refl_hom (S : ProjAltSpace R) : (Isometry.refl S).hom = S.proj := rfl

/-- Inverse isometry `S₂ ≅ S₁` of `e : Isometry S₁ S₂`. -/
def Isometry.symm {S₁ S₂ : ProjAltSpace R} (e : Isometry S₁ S₂) : Isometry S₂ S₁ :=
  ⟨e.inv, e.hom, e.proj_mul_inv, e.inv_mul_proj, e.proj_mul_hom, e.hom_mul_proj,
    e.hom_mul_inv, e.inv_mul_hom, by
      calc e.inv.transpose * S₁.gram * e.inv
        _ = (e.hom * e.inv).transpose * S₂.gram * (e.hom * e.inv) := by
            rw [← e.preserve_gram]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = S₂.gram := by rw [e.hom_mul_inv, S₂.proj_transpose_mul_gram, S₂.gram_mul_proj]⟩

/-- Composite isometry `S₁ ≅ S₃` of `e₁ : Isometry S₁ S₂` and `e₂ : Isometry S₂ S₃`. -/
def Isometry.trans {S₁ S₂ S₃ : ProjAltSpace R} (e₁ : Isometry S₁ S₂) (e₂ : Isometry S₂ S₃) :
    Isometry S₁ S₃ :=
  ⟨e₂.hom * e₁.hom, e₁.inv * e₂.inv, by rw [← Matrix.mul_assoc, e₂.proj_mul_hom],
    by rw [Matrix.mul_assoc, e₁.hom_mul_proj], by rw [← Matrix.mul_assoc, e₁.proj_mul_inv],
    by rw [Matrix.mul_assoc, e₂.inv_mul_proj],
    by rw [Matrix.mul_assoc, ← Matrix.mul_assoc e₂.inv, e₂.inv_mul_hom, e₁.proj_mul_hom,
         e₁.inv_mul_hom],
    by rw [Matrix.mul_assoc, ← Matrix.mul_assoc e₁.hom, e₁.hom_mul_inv, e₂.proj_mul_inv,
         e₂.hom_mul_inv],
    by calc (e₂.hom * e₁.hom).transpose * S₃.gram * (e₂.hom * e₁.hom)
         _ = e₁.hom.transpose * (e₂.hom.transpose * S₃.gram * e₂.hom) * e₁.hom := by
             simp only [Matrix.transpose_mul, Matrix.mul_assoc]
         _ = S₁.gram := by rw [e₂.preserve_gram, e₁.preserve_gram]⟩

/-- Zero projective alternating space on `PEmpty`. -/
@[reducible] def zero (S : Type u) [CommRing S] : ProjAltSpace S :=
  ⟨⟨.empty, 0, by simp⟩, 0, by simp, by simp, fun _ ↦ by simp, ⟨0, by simp⟩⟩

/-- Orthogonal direct sum `S₁ ⊥ S₂` of projective unimodular alternating spaces. -/
@[reducible] def orthSum (S₁ S₂ : ProjAltSpace R) : ProjAltSpace R where
  idx := .sum S₁.idx S₂.idx
  proj := Matrix.fromBlocks S₁.proj 0 0 S₂.proj
  isIdem := by simp [Matrix.fromBlocks_multiply, S₁.isIdem, S₂.isIdem]
  gram := Matrix.fromBlocks S₁.gram 0 0 S₂.gram
  proj_transpose_mul_gram := by
    simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      S₁.proj_transpose_mul_gram, S₂.proj_transpose_mul_gram]
  gram_mul_proj := by simp [Matrix.fromBlocks_multiply, S₁.gram_mul_proj, S₂.gram_mul_proj]
  gram_alt v := by
    let v₁ : S₁.idx.toType → R := v ∘ Sum.inl
    let v₂ : S₂.idx.toType → R := v ∘ Sum.inr
    have hv : v = Sum.elim v₁ v₂ := by ext (i | j) <;> rfl
    have hsum : dotProduct (Sum.elim v₁ v₂)
        ((Matrix.fromBlocks S₁.gram 0 0 S₂.gram).mulVec (Sum.elim v₁ v₂)) =
        dotProduct v₁ (S₁.gram.mulVec v₁) + dotProduct v₂ (S₂.gram.mulVec v₂) := by
      rw [Matrix.fromBlocks_mulVec]; simp [dotProduct, Fintype.sum_sum_type]
    change dotProduct v ((Matrix.fromBlocks S₁.gram 0 0 S₂.gram).mulVec v) = 0
    rw [hv, hsum, S₁.gram_alt v₁, S₂.gram_alt v₂, add_zero]
  unimodular := by
    obtain ⟨B₁, h11, h12, h13, h14⟩ := S₁.unimodular
    obtain ⟨B₂, h21, h22, h23, h24⟩ := S₂.unimodular
    exact ⟨Matrix.fromBlocks B₁ 0 0 B₂,
      by simp [Matrix.fromBlocks_multiply, h11, h21],
      by simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, h12, h22],
      by simp [Matrix.fromBlocks_multiply, h13, h23],
      by simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, h14, h24]⟩

/-- Split metabolic alternating space `(Q ⊕ Q*, [0, -Qᵀ; Q, α])` on `Q` with alternating `α`. -/
@[reducible] def metabolic (Q : IdemProj R) (α : Matrix Q.idx.toType Q.idx.toType R)
    (hQα : Q.proj * α = α) (hαQ : α * Q.proj.transpose = α)
    (hαa : ∀ v : Q.idx.toType → R, dotProduct v (α.mulVec v) = 0) : ProjAltSpace R where
  idx := .sum Q.idx Q.idx
  proj := Matrix.fromBlocks Q.proj 0 0 Q.proj.transpose
  isIdem := by
    have hQt : Q.proj.transpose * Q.proj.transpose = Q.proj.transpose := by
      rw [← Matrix.transpose_mul, Q.isIdem]
    simp [Matrix.fromBlocks_multiply, Q.isIdem, hQt]
  gram := Matrix.fromBlocks 0 (-Q.proj.transpose) Q.proj α
  proj_transpose_mul_gram := by
    have hQt : Q.proj.transpose * Q.proj.transpose = Q.proj.transpose := by
      rw [← Matrix.transpose_mul, Q.isIdem]
    simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Q.isIdem, hQt, hQα]
  gram_mul_proj := by
    have hQt : Q.proj.transpose * Q.proj.transpose = Q.proj.transpose := by
      rw [← Matrix.transpose_mul, Q.isIdem]
    simp [Matrix.fromBlocks_multiply, Q.isIdem, hQt, hαQ]
  gram_alt v := by
    let v₁ : Q.idx.toType → R := v ∘ Sum.inl
    let v₂ : Q.idx.toType → R := v ∘ Sum.inr
    have hv : v = Sum.elim v₁ v₂ := by ext (i | j) <;> rfl
    have hsum : dotProduct (Sum.elim v₁ v₂)
        ((Matrix.fromBlocks 0 (-Q.proj.transpose) Q.proj α).mulVec (Sum.elim v₁ v₂)) =
        dotProduct v₁ ((-Q.proj.transpose).mulVec v₂) +
          dotProduct v₂ (Q.proj.mulVec v₁ + α.mulVec v₂) := by
      rw [Matrix.fromBlocks_mulVec]; simp [dotProduct, Fintype.sum_sum_type]
    change dotProduct v ((Matrix.fromBlocks 0 (-Q.proj.transpose) Q.proj α).mulVec v) = 0
    rw [hv, hsum, dotProduct_add, hαa v₂, add_zero, Matrix.neg_mulVec, dotProduct_neg,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      dotProduct_comm (Q.proj.mulVec v₁) v₂, neg_add_cancel]
  unimodular := by
    have hQt : Q.proj.transpose * Q.proj.transpose = Q.proj.transpose := by
      rw [← Matrix.transpose_mul, Q.isIdem]
    exact ⟨Matrix.fromBlocks α Q.proj (-Q.proj.transpose) 0,
      by simp [Matrix.fromBlocks_multiply, Q.isIdem, hQt, hQα],
      by simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Q.isIdem, hQt, hαQ],
      by simp [Matrix.fromBlocks_multiply, Q.isIdem, hQt, hQα, hαQ],
      by simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Q.isIdem, hQt, hQα, hαQ]⟩

/-- Standard symplectic hyperbolic space $\mathbb{H}^{-1}(Q)$ (`α = 0`). -/
@[reducible] def hyperbolic (Q : IdemProj R) : ProjAltSpace R :=
  metabolic Q 0 (by simp) (by simp) (fun _ ↦ by simp)
theorem hyperbolic_proj (Q : IdemProj R) :
    (hyperbolic Q).proj = Matrix.fromBlocks Q.proj 0 0 Q.proj.transpose := rfl
/-- Standard symplectic plane (`m = 1` hyperbolic plane). -/
@[reducible] def stdPlane (S : Type u) [CommRing S] : ProjAltSpace S :=
  hyperbolic ⟨.fin 1, 1, by simp⟩
theorem stdPlane_proj (S : Type u) [CommRing S] : (stdPlane S).proj =
    Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) S) 0 0 (1 : Matrix (Fin 1) (Fin 1) S).transpose :=
  rfl
end ProjAltSpace

/-- Defining relation inductive for `symplecticGW0 R`. -/
inductive AltGWRel {R : Type u} [CommRing R] : FreeAbelianGroup (ProjAltSpace R) → Prop
  | orthSum (S₁ S₂ : ProjAltSpace R) :
      AltGWRel (FreeAbelianGroup.of (S₁.orthSum S₂) - FreeAbelianGroup.of S₁ -
        FreeAbelianGroup.of S₂)
  | isometry {S₁ S₂ : ProjAltSpace R} (e : S₁.Isometry S₂) :
      AltGWRel (FreeAbelianGroup.of S₁ - FreeAbelianGroup.of S₂)
  | metabolic (Q : IdemProj R) (α : Matrix Q.idx.toType Q.idx.toType R)
      (hQα : Q.proj * α = α) (hαQ : α * Q.proj.transpose = α)
      (hαa : ∀ v, dotProduct v (α.mulVec v) = 0) :
      AltGWRel (FreeAbelianGroup.of (ProjAltSpace.metabolic Q α hQα hαQ hαa) -
        FreeAbelianGroup.of (ProjAltSpace.hyperbolic Q))
/-- Relation subgroup inside `FreeAbelianGroup (ProjAltSpace R)` defining `symplecticGW0 R`. -/
def altGWRelSubgroup (R : Type u) [CommRing R] : AddSubgroup (FreeAbelianGroup (ProjAltSpace R)) :=
  AddSubgroup.closure {x | AltGWRel x}
/-- **Symplectic Grothendieck–Witt group** $\mathrm{GW}_0^{-1}(R)$ (`R : Type u`). -/
def symplecticGW0 (R : Type u) [CommRing R] : Type u :=
  FreeAbelianGroup (ProjAltSpace R) ⧸ altGWRelSubgroup R
instance instAddCommGroupSymplecticGW0 (R : Type u) [CommRing R] :
    AddCommGroup (symplecticGW0 R) :=
  QuotientAddGroup.Quotient.addCommGroup (altGWRelSubgroup R)

/-- Class `[S]` of a projective unimodular alternating space in `symplecticGW0 R`. -/
def symplecticGW0Of {R : Type u} [CommRing R] (S : ProjAltSpace R) : symplecticGW0 R :=
  QuotientAddGroup.mk' (altGWRelSubgroup R) (FreeAbelianGroup.of S)

/-- **Symplectic Witt group** $W^{-1}(R) = \mathrm{GW}_0^{-1}(R) / \langle [\mathbb{H}^{-1}(Q)]
\rangle$ (`R : Type u`). -/
def symplecticWittGroup (R : Type u) [CommRing R] : Type u :=
  symplecticGW0 R ⧸
    AddSubgroup.closure (Set.range fun Q : IdemProj R ↦ symplecticGW0Of (ProjAltSpace.hyperbolic Q))

instance instAddCommGroupSymplecticWittGroup (R : Type u) [CommRing R] :
    AddCommGroup (symplecticWittGroup R) :=
  QuotientAddGroup.Quotient.addCommGroup _

end CommRingGW

/-! ### 3. Field Comparison Isomorphisms `ringGW0 K ≃+* WittGrothendieckRing K` -/

section FieldComparison

universe u

/-- Diagonal projective symmetric space associated to `p : TauCeti.RegularFormPresentation K`. -/
@[reducible] def diagProjSymm {K : Type u} [Field K] (p : TauCeti.RegularFormPresentation K) :
    ProjSymmSpace K where
  idx := .fin p.1
  proj := 1
  isIdem := by simp
  gram := Matrix.diagonal fun i ↦ (p.2 i : K)
  proj_transpose_mul_gram := by simp
  gram_mul_proj := by simp
  gram_transpose := Matrix.diagonal_transpose _
  unimodular :=
    ⟨Matrix.diagonal fun i ↦ ((p.2 i)⁻¹ : K), by simp, by simp,
      by simp [Matrix.diagonal_mul_diagonal], by simp [Matrix.diagonal_mul_diagonal]⟩

theorem symmetric_matrix_eq_of_dotProduct_mulVec_eq {K : Type u} [Field K] [Invertible (2 : K)]
    {ι : Type*} [Fintype ι] {A B : Matrix ι ι K}
    (hA : A.transpose = A) (hB : B.transpose = B)
    (hq : ∀ x : ι → K, dotProduct x (A.mulVec x) = dotProduct x (B.mulVec x)) :
    A = B := by
  classical
  have h2 : (2 : K) ≠ 0 := (isUnit_of_invertible (2 : K)).ne_zero
  have hsA (a b : ι) : dotProduct (Pi.single a 1) (A.mulVec (Pi.single b 1)) = A a b := by
    simp [single_dotProduct]
  have hsB (a b : ι) : dotProduct (Pi.single a 1) (B.mulVec (Pi.single b 1)) = B a b := by
    simp [single_dotProduct]
  ext i j
  have hdiag (k : ι) : A k k = B k k := by
    have hk := hq (Pi.single k 1); rwa [hsA, hsB] at hk
  by_cases hij : i = j
  · subst hij; exact hdiag i
  · have hsum := hq (Pi.single i 1 + Pi.single j 1)
    rw [Matrix.mulVec_add, Matrix.mulVec_add, add_dotProduct, add_dotProduct,
      dotProduct_add, dotProduct_add, dotProduct_add, dotProduct_add,
      hsA, hsA, hsA, hsA, hsB, hsB, hsB, hsB] at hsum
    have hAs : A j i = A i j := by rw [← Matrix.transpose_apply A, hA]
    have hBs : B j i = B i j := by rw [← Matrix.transpose_apply B, hB]
    rw [hdiag i, hdiag j, hAs, hBs] at hsum
    exact mul_left_cancel₀ h2 (by linear_combination hsum : (2 : K) * A i j = 2 * B i j)

theorem dotProduct_diagProjSymm_eq_presentedForm {K : Type u} [Field K]
    (p : TauCeti.RegularFormPresentation K) (x : Fin p.1 → K) :
    dotProduct x ((diagProjSymm p).gram.mulVec x) = TauCeti.presentedForm p x := by
  change dotProduct x ((Matrix.diagonal fun i ↦ (p.2 i : K)).mulVec x) = _
  simp only [dotProduct, Matrix.mulVec_diagonal, TauCeti.presentedForm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

theorem dotProduct_conj_mulVec {R : Type*} [CommRing R] {m n : Type*} [Fintype m] [Fintype n]
    (U : Matrix m n R) (G : Matrix m m R) (x : n → R) :
    dotProduct x ((U.transpose * G * U).mulVec x) =
      dotProduct (U.mulVec x) (G.mulVec (U.mulVec x)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

private theorem tmul_presentation_eq {K : Type u} [Field K]
    (p q : TauCeti.RegularFormPresentation K) :
    p.tmul q =
      ⟨p.1 * q.1, fun k ↦ p.2 (finProdFinEquiv.symm k).1 * q.2 (finProdFinEquiv.symm k).2⟩ := by
  symm
  refine TauCeti.RegularFormPresentation.ext (TauCeti.RegularFormPresentation.fst_tmul p q).symm
    fun k ↦ ?_
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  simp [TauCeti.RegularFormPresentation.tmul_apply]

/-- Bijective semiring homomorphism `TauCeti.RegularFormClass K →+* ProjSymmClass K` when
`[Invertible (2 : K)]`. -/
def regularToProjSymmHom (K : Type u) [Field K] [Invertible (2 : K)] :
    TauCeti.RegularFormClass K →+* ProjSymmClass K where
  toFun := Quotient.lift (fun p ↦ ProjSymmClass.mk (diagProjSymm p)) fun p q ⟨e⟩ ↦
    Quotient.sound ⟨{
      hom := LinearMap.toMatrix' e.toLinearEquiv.toLinearMap
      inv := LinearMap.toMatrix' e.symm.toLinearEquiv.toLinearMap
      proj_mul_hom := Matrix.one_mul _
      hom_mul_proj := Matrix.mul_one _
      proj_mul_inv := Matrix.one_mul _
      inv_mul_proj := Matrix.mul_one _
      inv_mul_hom := by
        rw [← LinearMap.toMatrix'_comp]
        have h : e.symm.toLinearEquiv.toLinearMap.comp e.toLinearEquiv.toLinearMap = LinearMap.id :=
          LinearMap.ext fun x ↦ e.symm_apply_apply x
        rw [h, LinearMap.toMatrix'_id]
      hom_mul_inv := by
        rw [← LinearMap.toMatrix'_comp]
        have h : e.toLinearEquiv.toLinearMap.comp e.symm.toLinearEquiv.toLinearMap = LinearMap.id :=
          LinearMap.ext fun x ↦ e.apply_symm_apply x
        rw [h, LinearMap.toMatrix'_id]
      preserve_gram := by
        let U := LinearMap.toMatrix' e.toLinearEquiv.toLinearMap
        refine symmetric_matrix_eq_of_dotProduct_mulVec_eq
          (by simp [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc])
          (Matrix.diagonal_transpose _) fun x ↦ ?_
        have hUx : U.mulVec x = e x := LinearMap.toMatrix'_mulVec _ x
        rw [dotProduct_conj_mulVec, hUx, dotProduct_diagProjSymm_eq_presentedForm q,
          dotProduct_diagProjSymm_eq_presentedForm p, e.map_app] }⟩
  map_zero' := by
    rw [TauCeti.RegularFormClass.zero_def]
    exact Quotient.sound ⟨(diagProjSymm ⟨0, Fin.elim0⟩).reindexIsometry
      (idx' := .empty)
      { toFun := Fin.elim0, invFun := PEmpty.elim,
        left_inv := fun x ↦ x.elim0, right_inv := fun (x : PEmpty) ↦ x.elim } |>.trans
      { hom := 0, inv := 0, proj_mul_hom := by ext ⟨⟩, hom_mul_proj := by ext ⟨⟩,
        proj_mul_inv := by ext ⟨⟩, inv_mul_proj := by ext ⟨⟩, inv_mul_hom := by ext ⟨⟩,
        hom_mul_inv := by ext ⟨⟩, preserve_gram := by ext ⟨⟩ }⟩
  map_one' := by
    rw [← TauCeti.RegularFormClass.mk_rankOne_one]
    change ProjSymmClass.mk (diagProjSymm ⟨1, fun _ ↦ 1⟩) = ProjSymmClass.mk (ProjSymmSpace.one K)
    refine Quotient.sound ⟨(diagProjSymm ⟨1, fun _ ↦ 1⟩).reindexIsometry (idx' := .unit)
      { toFun := fun _ ↦ (), invFun := fun _ ↦ 0,
        left_inv := fun i ↦ Subsingleton.elim _ _, right_inv := fun _ ↦ rfl } |>.trans ?_⟩
    refine ⟨1, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext ⟨⟩ ⟨⟩; simp [ProjSymmSpace.one]
    · ext ⟨⟩ ⟨⟩; simp [ProjSymmSpace.reindex, diagProjSymm]
    · ext ⟨⟩ ⟨⟩; simp [ProjSymmSpace.reindex, diagProjSymm]
    · ext ⟨⟩ ⟨⟩; simp [ProjSymmSpace.one]
    · ext ⟨⟩ ⟨⟩; simp [ProjSymmSpace.reindex, diagProjSymm]
    · ext ⟨⟩ ⟨⟩; simp [ProjSymmSpace.one]
    · ext ⟨⟩ ⟨⟩; simp [ProjSymmSpace.one, ProjSymmSpace.reindex, diagProjSymm]
  map_add' a b := Quotient.inductionOn₂ a b fun p q ↦ by
    rw [TauCeti.RegularFormClass.mk_add_mk, TauCeti.RegularFormPresentation.append_def]
    change ProjSymmClass.mk (diagProjSymm ⟨p.1 + q.1, Fin.append p.2 q.2⟩) =
      ProjSymmClass.mk ((diagProjSymm p).orthSum (diagProjSymm q))
    refine (ProjSymmClass.reindex_eq_iff (idx' := .fin (p.1 + q.1)) finSumFinEquiv rfl ?_ ?_).symm
    · dsimp [ProjSymmSpace.orthSum, diagProjSymm]
      ext i j
      obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
      obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective j
      simp only [Matrix.submatrix_apply, finSumFinEquiv.symm_apply_apply,
        Matrix.one_apply, finSumFinEquiv.injective.eq_iff]
      rcases a with a | a <;> rcases b with b | b <;> simp [Matrix.one_apply]
    · dsimp [ProjSymmSpace.orthSum, diagProjSymm]
      ext i j
      obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
      obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective j
      simp only [Matrix.submatrix_apply, finSumFinEquiv.symm_apply_apply,
        Matrix.diagonal_apply, finSumFinEquiv.injective.eq_iff]
      rcases a with a | a <;> rcases b with b | b <;>
        simp [Matrix.diagonal_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  map_mul' a b := Quotient.inductionOn₂ a b fun p q ↦ by
    rw [TauCeti.RegularFormClass.mk_mul_mk, tmul_presentation_eq]
    change ProjSymmClass.mk
        (diagProjSymm ⟨p.1 * q.1, fun k ↦ p.2 (finProdFinEquiv.symm k).1 *
          q.2 (finProdFinEquiv.symm k).2⟩) =
      ProjSymmClass.mk ((diagProjSymm p).tmul (diagProjSymm q))
    refine (ProjSymmClass.reindex_eq_iff (idx' := .fin (p.1 * q.1)) finProdFinEquiv rfl ?_ ?_).symm
    · dsimp [ProjSymmSpace.tmul, diagProjSymm]
      ext i j
      obtain ⟨⟨a₁, a₂⟩, rfl⟩ := finProdFinEquiv.surjective i
      obtain ⟨⟨b₁, b₂⟩, rfl⟩ := finProdFinEquiv.surjective j
      simp only [Matrix.submatrix_apply, finProdFinEquiv.symm_apply_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply, finProdFinEquiv.injective.eq_iff,
        Prod.mk.injEq]
      by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂ <;> simp [h1, h2]
    · dsimp [ProjSymmSpace.tmul, diagProjSymm]
      ext i j
      obtain ⟨⟨a₁, a₂⟩, rfl⟩ := finProdFinEquiv.surjective i
      obtain ⟨⟨b₁, b₂⟩, rfl⟩ := finProdFinEquiv.surjective j
      simp only [Matrix.submatrix_apply, finProdFinEquiv.symm_apply_apply,
        Matrix.kroneckerMap_apply, Matrix.diagonal_apply, finProdFinEquiv.injective.eq_iff,
        Prod.mk.injEq]
      by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂ <;> simp [h1, h2]

theorem regularToProjSymmHom_bijective (K : Type u) [Field K] [Invertible (2 : K)] :
    Function.Bijective (regularToProjSymmHom K) := by
  have h2 : (2 : K) ≠ 0 := (isUnit_of_invertible (2 : K)).ne_zero
  refine ⟨fun x y hxy ↦ ?_, fun s ↦ ?_⟩
  · refine Quotient.inductionOn₂ x y (fun p q hpq ↦ ?_) hxy
    change ProjSymmClass.mk (diagProjSymm p) = ProjSymmClass.mk (diagProjSymm q) at hpq
    obtain ⟨e⟩ := Quotient.exact hpq
    let linHom : (Fin p.1 → K) →ₗ[K] (Fin q.1 → K) := e.hom.mulVecLin
    let linDec : (Fin q.1 → K) →ₗ[K] (Fin p.1 → K) := e.inv.mulVecLin
    have hLI : linDec.comp linHom = LinearMap.id := by
      rw [← Matrix.mulVecLin_mul]; change Matrix.mulVecLin (e.inv * e.hom) = _
      rw [e.inv_mul_hom]; exact Matrix.mulVecLin_one
    have hIL : linHom.comp linDec = LinearMap.id := by
      rw [← Matrix.mulVecLin_mul]; change Matrix.mulVecLin (e.hom * e.inv) = _
      rw [e.hom_mul_inv]; exact Matrix.mulVecLin_one
    refine TauCeti.RegularFormClass.mk_eq_mk_iff.mpr
      ⟨{ toLinearEquiv := LinearEquiv.ofLinearMap linHom linDec hIL hLI
         map_app' := fun v ↦ by
           change TauCeti.presentedForm q (e.hom.mulVec v) = TauCeti.presentedForm p v
           rw [← dotProduct_diagProjSymm_eq_presentedForm q,
             ← dotProduct_diagProjSymm_eq_presentedForm p]
           dsimp [diagProjSymm]
           have hpG : e.hom.transpose * Matrix.diagonal (fun i ↦ (q.2 i : K)) * e.hom =
               Matrix.diagonal (fun i ↦ (p.2 i : K)) := e.preserve_gram
           exact (dotProduct_conj_mulVec e.hom
             (Matrix.diagonal fun i ↦ (q.2 i : K)) v).symm.trans (by rw [hpG]) }⟩
  · refine Quotient.inductionOn s fun S ↦ ?_
    let V : Submodule K (S.idx.toType → K) := LinearMap.range S.proj.mulVecLin
    let B : LinearMap.BilinForm K (S.idx.toType → K) := S.gram.toBilin'
    let Q : QuadraticForm K V := (B.restrict V).toQuadraticMap
    have hmem_proj (v : V) : S.proj.mulVec v.1 = v.1 := by
      obtain ⟨u, hu⟩ := v.2; rw [← hu]
      change S.proj.mulVec (S.proj.mulVec u) = S.proj.mulVec u
      rw [Matrix.mulVec_mulVec, S.isIdem]
    have hQ_apply (v : V) : Q v = dotProduct v.1 (S.gram.mulVec v.1) := by
      simp [Q, B, LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply']
    have hQ_polar (v w : V) : polar Q v w = (2 : K) * dotProduct v.1 (S.gram.mulVec w.1) := by
      have hsym : dotProduct w.1 (S.gram.mulVec v.1) = dotProduct v.1 (S.gram.mulVec w.1) := by
        rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.vecMul_transpose, S.gram_transpose]
      change Q (v + w) - Q v - Q w = _
      rw [hQ_apply, hQ_apply, hQ_apply, Submodule.coe_add, Matrix.mulVec_add,
        add_dotProduct, dotProduct_add, dotProduct_add, hsym]
      ring
    have hQ_nd : Q.Nondegenerate := by
      rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, Submodule.eq_bot_iff]
      obtain ⟨B', hB'1, _, _, hB'4⟩ := S.unimodular
      intro v hv
      obtain ⟨hv0, hv_pol⟩ := QuadraticMap.mem_radical_iff'.mp hv
      ext i; simp only [Submodule.coe_zero, Pi.zero_apply]
      let wvec : S.idx.toType → K := B'.mulVec (Pi.single i 1)
      have hw_mem : wvec ∈ V :=
        ⟨wvec, by change S.proj.mulVec (B'.mulVec _) = _; rw [Matrix.mulVec_mulVec, hB'1]⟩
      have hp0 : polar Q v ⟨wvec, hw_mem⟩ = 0 := by simp [polar, hv0, hv_pol ⟨wvec, hw_mem⟩]
      rw [hQ_polar] at hp0
      have hval : dotProduct v.1 (S.gram.mulVec wvec) = v.1 i := by
        dsimp [wvec]
        rw [Matrix.mulVec_mulVec, hB'4, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
          hmem_proj v, dotProduct_single, mul_one]
      rw [hval] at hp0
      exact (mul_eq_zero.mp hp0).resolve_left h2
    obtain ⟨p, ⟨e⟩⟩ := TauCeti.exists_presentedForm_equivalent Q hQ_nd
    refine ⟨Quotient.mk (TauCeti.regularFormSetoid K) p, ?_⟩
    change ProjSymmClass.mk (diagProjSymm p) = ProjSymmClass.mk S
    refine Quotient.sound ⟨?_⟩
    let U : Matrix S.idx.toType (Fin p.1) K := fun j k ↦ (e.symm (Pi.single k 1)).1 j
    let W : Matrix (Fin p.1) S.idx.toType K := fun k j ↦
      e ⟨S.proj.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ k
    have hU_mulVec (x : Fin p.1 → K) : U.mulVec x = (e.symm x).1 := by
      have hx : x = ∑ k, x k • Pi.single k 1 := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      have h1 : (e.symm x).1 = ∑ k, x k • (e.symm (Pi.single k 1)).1 := by
        conv_lhs => rw [hx]
        rw [map_sum, Submodule.coe_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul]; rfl
      ext j
      rw [h1, Finset.sum_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [U, Pi.smul_apply, smul_eq_mul]
      exact mul_comm _ _
    have hW_mulVec (v : V) : W.mulVec v.1 = e v := by
      have hv_eq : v = ∑ j, v.1 j • ⟨S.proj.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ := by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        calc v.1 = S.proj.mulVec v.1 := (hmem_proj v).symm
          _ = S.proj.mulVec (∑ j, v.1 j • Pi.single j 1) := by
              congr 1; ext i; simp [Finset.sum_apply, Pi.single_apply]
          _ = ∑ j, v.1 j • S.proj.mulVec (Pi.single j 1) := by
              rw [Matrix.mulVec_sum]; exact Finset.sum_congr rfl fun j _ ↦ Matrix.mulVec_smul _ _ _
      have h1 : e v = ∑ j, v.1 j • e ⟨S.proj.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ := by
        conv_lhs => rw [hv_eq, map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
      ext k
      rw [h1, Finset.sum_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [W, Pi.smul_apply, smul_eq_mul]
      exact mul_comm _ _
    refine
      { hom := U
        inv := W
        proj_mul_hom := by
          apply Matrix.ext_of_mulVec_single fun k ↦ ?_
          rw [← Matrix.mulVec_mulVec, hU_mulVec, hmem_proj]
        hom_mul_proj := by change U * 1 = U; exact Matrix.mul_one U
        proj_mul_inv := by change 1 * W = W; exact Matrix.one_mul W
        inv_mul_proj := by
          apply Matrix.ext_of_mulVec_single fun j ↦ ?_
          rw [← Matrix.mulVec_mulVec]
          have h1 : (S.proj.mulVec (Pi.single j 1)) =
              (⟨S.proj.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ : V).1 := rfl
          rw [h1, hW_mulVec]
          ext k; rw [Matrix.mulVec, dotProduct_single, mul_one]
        inv_mul_hom := by
          change W * U = 1
          apply Matrix.ext_of_mulVec_single fun k ↦ ?_
          rw [← Matrix.mulVec_mulVec, hU_mulVec, hW_mulVec, e.apply_symm_apply, Matrix.one_mulVec]
        hom_mul_inv := by
          apply Matrix.ext_of_mulVec_single fun j ↦ ?_
          rw [← Matrix.mulVec_mulVec]
          let vj : V := ⟨S.proj.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩
          have hW_single : W.mulVec (Pi.single j 1) = e vj := by
            ext k; rw [Matrix.mulVec, dotProduct_single, mul_one]
          rw [hW_single, hU_mulVec, e.symm_apply_apply]
        preserve_gram := by
          change U.transpose * S.gram * U = Matrix.diagonal (fun i ↦ (p.2 i : K))
          refine symmetric_matrix_eq_of_dotProduct_mulVec_eq
            (by simp [Matrix.transpose_mul, S.gram_transpose, Matrix.mul_assoc])
            (Matrix.diagonal_transpose _) fun x ↦ ?_
          rw [dotProduct_conj_mulVec, hU_mulVec, ← hQ_apply, e.symm.map_app,
            ← dotProduct_diagProjSymm_eq_presentedForm p] }

/-- Semiring isomorphism `TauCeti.RegularFormClass K ≃+* ProjSymmClass K` over a field `K` with
`2` invertible. -/
def regularFormClassEquivProjSymm (K : Type u) [Field K] [Invertible (2 : K)] :
    TauCeti.RegularFormClass K ≃+* ProjSymmClass K :=
  RingEquiv.ofBijective (regularToProjSymmHom K) (regularToProjSymmHom_bijective K)

theorem metabolicIdeal_eq_bot (K : Type u) [Field K] [Invertible (2 : K)] :
    metabolicIdeal K = ⊥ := by
  rw [metabolicIdeal, Ideal.span_eq_bot]
  rintro z ⟨Q, α, hQα, hαQ, hαs, rfl⟩
  obtain ⟨e⟩ := metabolic_iso_hyperbolic_of_isUnit_two (isUnit_of_invertible (2 : K))
    Q α hQα hαQ hαs
  have heq : ProjSymmClass.mk (ProjSymmSpace.metabolic Q α hQα hαQ hαs) =
      ProjSymmClass.mk (ProjSymmSpace.hyperbolic Q) := Quotient.sound ⟨e.symm⟩
  rw [heq, sub_self]

/-- **Field Grothendieck–Witt Ring Isomorphism**: `ringGW0 K ≃+* TauCeti.WittGrothendieckRing K`
for every field `K` with `[Invertible (2 : K)]`. -/
def ringGW0FieldEquiv (K : Type u) [Field K] [Invertible (2 : K)] :
    ringGW0 K ≃+* TauCeti.WittGrothendieckRing K := by
  let eSemi := (regularFormClassEquivProjSymm K).symm
  let fArg := Algebra.GrothendieckAddGroup.ofRingHom.comp eSemi.toRingHom
  let gArg := Algebra.GrothendieckAddGroup.ofRingHom.comp eSemi.symm.toRingHom
  let f1 := Algebra.GrothendieckAddGroup.liftRingHom fArg
  let g1 := Algebra.GrothendieckAddGroup.liftRingHom gArg
  have hfArg (b : ProjSymmClass K) : fArg b = Algebra.GrothendieckAddGroup.of (eSemi b) :=
    Algebra.GrothendieckAddGroup.ofRingHom_apply (eSemi b)
  have hgArg (a : TauCeti.RegularFormClass K) :
      gArg a = Algebra.GrothendieckAddGroup.of (eSemi.symm a) :=
    Algebra.GrothendieckAddGroup.ofRingHom_apply (eSemi.symm a)
  have hfg : f1.comp g1 = RingHom.id _ :=
    Algebra.GrothendieckAddGroup.ringHom_ext fun a ↦ by
      change f1 (g1 (Algebra.GrothendieckAddGroup.of a)) = Algebra.GrothendieckAddGroup.of a
      rw [Algebra.GrothendieckAddGroup.liftRingHom_apply_of gArg a, hgArg a,
        Algebra.GrothendieckAddGroup.liftRingHom_apply_of fArg (eSemi.symm a),
        hfArg (eSemi.symm a), eSemi.apply_symm_apply]
  have hgf : g1.comp f1 = RingHom.id _ :=
    Algebra.GrothendieckAddGroup.ringHom_ext fun a ↦ by
      change g1 (f1 (Algebra.GrothendieckAddGroup.of a)) = Algebra.GrothendieckAddGroup.of a
      rw [Algebra.GrothendieckAddGroup.liftRingHom_apply_of fArg a, hfArg a,
        Algebra.GrothendieckAddGroup.liftRingHom_apply_of gArg (eSemi a),
        hgArg (eSemi a), eSemi.symm_apply_apply]
  let eGroth : Algebra.GrothendieckAddGroup (ProjSymmClass K) ≃+*
      Algebra.GrothendieckAddGroup (TauCeti.RegularFormClass K) :=
    RingEquiv.ofRingHom f1 g1 hfg hgf
  exact ((Ideal.quotEquivOfEq (metabolicIdeal_eq_bot K)).trans
    (RingEquiv.quotientBot _)).trans (eGroth.trans
      (TauCeti.WittGrothendieckRing.equivGrothendieck (K := K)).symm)

theorem ringGW0FieldEquiv_diagProjSymm {K : Type u} [Field K] [Invertible (2 : K)]
    (p : TauCeti.RegularFormPresentation K) :
    ringGW0FieldEquiv K (ringGW0Of (diagProjSymm p)) =
      TauCeti.toWittGrothendieck (Quotient.mk (TauCeti.regularFormSetoid K) p) := by
  apply (TauCeti.WittGrothendieckRing.equivGrothendieck (K := K)).injective
  rw [TauCeti.toWittGrothendieck_apply]
  let eSemi := (regularFormClassEquivProjSymm K).symm
  let fArg := Algebra.GrothendieckAddGroup.ofRingHom.comp eSemi.toRingHom
  have hfArg (b : ProjSymmClass K) : fArg b = Algebra.GrothendieckAddGroup.of (eSemi b) :=
    Algebra.GrothendieckAddGroup.ofRingHom_apply (eSemi b)
  change (TauCeti.WittGrothendieckRing.equivGrothendieck (K := K))
    ((TauCeti.WittGrothendieckRing.equivGrothendieck (K := K)).symm
      (Algebra.GrothendieckAddGroup.liftRingHom fArg
        ((RingEquiv.quotientBot _) ((Ideal.quotEquivOfEq (metabolicIdeal_eq_bot K))
          (Ideal.Quotient.mk (metabolicIdeal K)
            (Algebra.GrothendieckAddGroup.of (ProjSymmClass.mk (diagProjSymm p)))))))) = _
  rw [RingEquiv.apply_symm_apply]
  have hbot : (RingEquiv.quotientBot (Algebra.GrothendieckAddGroup (ProjSymmClass K)))
      ((Ideal.quotEquivOfEq (metabolicIdeal_eq_bot K))
        (Ideal.Quotient.mk (metabolicIdeal K)
          (Algebra.GrothendieckAddGroup.of (ProjSymmClass.mk (diagProjSymm p))))) =
      Algebra.GrothendieckAddGroup.of (ProjSymmClass.mk (diagProjSymm p)) := rfl
  rw [hbot, Algebra.GrothendieckAddGroup.liftRingHom_apply_of fArg, hfArg]
  have hsymm : eSemi (ProjSymmClass.mk (diagProjSymm p)) =
      Quotient.mk (TauCeti.regularFormSetoid K) p :=
    (regularFormClassEquivProjSymm K).symm_apply_eq.mpr rfl
  rw [hsymm]

theorem hyperbolic_fin_one_eq_diag {K : Type u} [Field K] [Invertible (2 : K)] :
    ProjSymmClass.mk (ProjSymmSpace.hyperbolic (R := K) ⟨.fin 1, 1, by simp⟩) =
      ProjSymmClass.mk (diagProjSymm ⟨2, ![1, -1]⟩) := by
  let H1 : ProjSymmSpace K := ProjSymmSpace.hyperbolic ⟨.fin 1, 1, by simp⟩
  have _ : (2 : K) ≠ 0 := (isUnit_of_invertible (2 : K)).ne_zero
  let half : K := 2⁻¹
  let U : Matrix (Fin 1 ⊕ Fin 1) (Fin 2) K := fun i j ↦
    match i, j with
    | Sum.inl _, 0 => 1 | Sum.inl _, 1 => 1
    | Sum.inr _, 0 => half | Sum.inr _, 1 => -half
  let V : Matrix (Fin 2) (Fin 1 ⊕ Fin 1) K := fun i j ↦
    match i, j with
    | 0, Sum.inl _ => half | 0, Sum.inr _ => 1
    | 1, Sum.inl _ => half | 1, Sum.inr _ => -1
  have e : (diagProjSymm ⟨2, ![1, -1]⟩).Isometry H1 :=
    { hom := U, inv := V,
      proj_mul_hom := by
        ext (i | i) j <;> fin_cases i <;> fin_cases j <;>
          simp [H1, ProjSymmSpace.hyperbolic, ProjSymmSpace.metabolic, Matrix.mul_apply],
      hom_mul_proj := Matrix.mul_one U,
      proj_mul_inv := Matrix.one_mul V,
      inv_mul_proj := by
        ext i (j | j) <;> fin_cases i <;> fin_cases j <;>
          simp [H1, ProjSymmSpace.hyperbolic, ProjSymmSpace.metabolic, Matrix.mul_apply],
      inv_mul_hom := by
        ext i j; rw [Matrix.mul_apply, Fintype.sum_sum_type]
        fin_cases i <;> fin_cases j <;>
          simp [U, V, half] <;> field_simp <;> ring,
      hom_mul_inv := by
        ext (i | i) (j | j) <;> rw [Matrix.mul_apply, Fin.sum_univ_two] <;>
          fin_cases i <;> fin_cases j <;>
          simp [H1, U, V, half] <;> field_simp <;> ring,
      preserve_gram := by
        let Ut : Matrix (Fin 2) (Fin 1 ⊕ Fin 1) K := fun i k ↦ U k i
        have hUt : U.transpose = Ut := rfl
        let UG : Matrix (Fin 2) (Fin 1 ⊕ Fin 1) K := fun i k ↦
          match i, k with
          | 0, Sum.inl _ => half | 0, Sum.inr _ => 1
          | 1, Sum.inl _ => -half | 1, Sum.inr _ => 1
        have hUG : Ut * H1.gram = UG := by
          ext i (k | k) <;> rw [Matrix.mul_apply, Fintype.sum_sum_type] <;>
            fin_cases i <;> fin_cases k <;> simp [H1, Ut, U, UG, half]
        rw [hUt, hUG]
        ext i j; rw [Matrix.mul_apply, Fintype.sum_sum_type]
        fin_cases i <;> fin_cases j <;>
          simp [UG, U, half] <;> field_simp <;> ring }
  exact (@Quotient.sound _ (projSymmSetoid K) _ _ ⟨e⟩).symm

private def finSuccSumSplitEquiv (m : ℕ) :
    (Fin (m + 1) ⊕ Fin (m + 1)) ≃ ((Fin 1 ⊕ Fin 1) ⊕ (Fin m ⊕ Fin m)) where
  toFun
    | Sum.inl x => Fin.cases (Sum.inl (Sum.inl 0)) (fun a ↦ Sum.inr (Sum.inl a)) x
    | Sum.inr x => Fin.cases (Sum.inl (Sum.inr 0)) (fun a ↦ Sum.inr (Sum.inr a)) x
  invFun
    | Sum.inl (Sum.inl _) => Sum.inl 0
    | Sum.inl (Sum.inr _) => Sum.inr 0
    | Sum.inr (Sum.inl a) => Sum.inl a.succ
    | Sum.inr (Sum.inr a) => Sum.inr a.succ
  left_inv x := by rcases x with x | x <;> cases x using Fin.cases <;> rfl
  right_inv y := by
    rcases y with (x | x) | (_ | _)
    · fin_cases x; rfl
    · fin_cases x; rfl
    · rfl
    · rfl

theorem ringGW0FieldEquiv_hyperbolic {K : Type u} [Field K] [Invertible (2 : K)]
    (Q : IdemProj K) :
    ringGW0FieldEquiv K (ringGW0Of (ProjSymmSpace.hyperbolic Q)) ∈
      TauCeti.hyperbolicIdeal K := by
  let V : Submodule K (Q.idx.toType → K) := LinearMap.range Q.proj.mulVecLin
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = Module.finrank K V := ⟨_, rfl⟩
  obtain ⟨b⟩ : Nonempty (Module.Basis (Fin d) K V) := hd ▸ ⟨Module.finBasis K V⟩
  have hmem (v : V) : Q.proj.mulVec v.1 = v.1 := by
    obtain ⟨u, hu⟩ := v.2; rw [← hu]
    change Q.proj.mulVec (Q.proj.mulVec u) = Q.proj.mulVec u
    rw [Matrix.mulVec_mulVec, Q.isIdem]
  let A : Matrix Q.idx.toType (Fin d) K := fun j k ↦ (b k).1 j
  let B : Matrix (Fin d) Q.idx.toType K := fun k j ↦
    b.repr ⟨Q.proj.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ k
  have hPA : Q.proj * A = A := by
    apply Matrix.ext_of_mulVec_single fun k ↦ ?_
    have hAk : A.mulVec (Pi.single k 1) = (b k).1 := by
      ext j; simp [A, Matrix.mulVec, dotProduct_single]
    rw [← Matrix.mulVec_mulVec, hAk, hmem]
  have hBP : B * Q.proj = B := by
    ext k j
    let rk : V →ₗ[K] K := (Finsupp.lapply k).comp b.repr.toLinearMap
    have hcol : Q.proj.mulVec (Pi.single j 1) = ∑ m, Q.proj m j • Pi.single m 1 := by
      ext i; simp [Matrix.mulVec, dotProduct_single, Finset.sum_apply, Pi.single_apply]
    have hsub : (⟨Q.proj.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ : V) =
        ∑ m, Q.proj m j • ⟨Q.proj.mulVec (Pi.single m 1), ⟨Pi.single m 1, rfl⟩⟩ := by
      apply Subtype.ext; rw [Submodule.coe_sum]
      calc Q.proj.mulVec (Pi.single j 1)
        _ = Q.proj.mulVec (Q.proj.mulVec (Pi.single j 1)) := by
            rw [Matrix.mulVec_mulVec, Q.isIdem]
        _ = Q.proj.mulVec (∑ m, Q.proj m j • Pi.single m 1) := by rw [hcol]
        _ = ∑ m, Q.proj m j • Q.proj.mulVec (Pi.single m 1) := by
            rw [Matrix.mulVec_sum]; exact Finset.sum_congr rfl fun m _ ↦ Matrix.mulVec_smul _ _ _
    have h1 := congrArg rk hsub
    rw [map_sum] at h1
    rw [Matrix.mul_apply]
    change ∑ m, rk _ * Q.proj m j = rk _
    rw [h1]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hBA : B * A = 1 := by
    ext k l
    let rk : V →ₗ[K] K := (Finsupp.lapply k).comp b.repr.toLinearMap
    have hbk : (b l) = ∑ j, (b l).1 j • ⟨Q.proj.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ := by
      apply Subtype.ext; rw [Submodule.coe_sum]
      calc (b l).1 = Q.proj.mulVec (b l).1 := (hmem (b l)).symm
        _ = Q.proj.mulVec (∑ j, (b l).1 j • Pi.single j 1) := by
            congr 1; ext i; simp [Finset.sum_apply, Pi.single_apply]
        _ = ∑ j, (b l).1 j • Q.proj.mulVec (Pi.single j 1) := by
            rw [Matrix.mulVec_sum]; exact Finset.sum_congr rfl fun j _ ↦ Matrix.mulVec_smul _ _ _
    rw [Matrix.mul_apply, Matrix.one_apply]
    change ∑ j, rk ⟨Q.proj.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ * (b l).1 j =
      if k = l then 1 else 0
    have hrepr := congrArg rk hbk
    have hrk_bl : rk (b l) = if k = l then 1 else 0 := by
      change b.repr (b l) k = _; simp only [b.repr_self, Finsupp.single_apply, eq_comm]
    rw [hrk_bl, map_sum] at hrepr
    rw [hrepr]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hAB : A * B = Q.proj := by
    apply Matrix.ext_of_mulVec_single fun j ↦ ?_
    rw [← Matrix.mulVec_mulVec]
    let vj : V := ⟨Q.proj.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩
    have hBv : B.mulVec (Pi.single j 1) = fun k ↦ b.repr vj k := by
      ext k; simp [B, vj, Matrix.mulVec, dotProduct_single]
    rw [hBv]; ext i
    have hi := congrArg (fun v : V ↦ v.1 i) (b.sum_repr vj)
    rw [Submodule.coe_sum, Finset.sum_apply] at hi
    rw [Matrix.mulVec, dotProduct]
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hi
    dsimp only [A, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  let freeIdem : IdemProj K := ⟨.fin d, 1, by simp⟩
  have hABt : A.transpose * B.transpose = 1 := by
    rw [← Matrix.transpose_mul, hBA, Matrix.transpose_one]
  have hBAt : B.transpose * A.transpose = Q.proj.transpose := by
    rw [← Matrix.transpose_mul, hAB]
  have hQBAt : Q.proj.transpose * B.transpose = B.transpose := by rw [← Matrix.transpose_mul, hBP]
  have hAPAt : A.transpose * Q.proj.transpose = A.transpose := by rw [← Matrix.transpose_mul, hPA]
  have hisoFree : Nonempty ((ProjSymmSpace.hyperbolic freeIdem).Isometry
      (ProjSymmSpace.hyperbolic Q)) :=
    ⟨{ hom := Matrix.fromBlocks A 0 0 B.transpose
       inv := Matrix.fromBlocks B 0 0 A.transpose
       proj_mul_hom := by
         change Matrix.fromBlocks Q.proj 0 0 Q.proj.transpose *
           Matrix.fromBlocks A 0 0 B.transpose = Matrix.fromBlocks A 0 0 B.transpose
         rw [Matrix.fromBlocks_multiply]; simp [hPA, hQBAt]
       hom_mul_proj := by
         change Matrix.fromBlocks A 0 0 B.transpose *
           Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) K) 0 0 (1 : Matrix (Fin d) (Fin d) K)ᵀ =
           Matrix.fromBlocks A 0 0 B.transpose
         rw [Matrix.fromBlocks_multiply]; simp
       proj_mul_inv := by
         change Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) K) 0 0 (1 : Matrix (Fin d) (Fin d) K)ᵀ
           * Matrix.fromBlocks B 0 0 A.transpose = Matrix.fromBlocks B 0 0 A.transpose
         rw [Matrix.fromBlocks_multiply]; simp
       inv_mul_proj := by
         change Matrix.fromBlocks B 0 0 A.transpose *
           Matrix.fromBlocks Q.proj 0 0 Q.proj.transpose = Matrix.fromBlocks B 0 0 A.transpose
         rw [Matrix.fromBlocks_multiply]; simp [hBP, hAPAt]
       inv_mul_hom := by
         change Matrix.fromBlocks B 0 0 A.transpose * Matrix.fromBlocks A 0 0 B.transpose =
           Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) K) 0 0 (1 : Matrix (Fin d) (Fin d) K)ᵀ
         rw [Matrix.fromBlocks_multiply]; simp [hBA, hABt]
       hom_mul_inv := by
         change Matrix.fromBlocks A 0 0 B.transpose * Matrix.fromBlocks B 0 0 A.transpose =
           Matrix.fromBlocks Q.proj 0 0 Q.proj.transpose
         rw [Matrix.fromBlocks_multiply]; simp [hAB, hBAt]
       preserve_gram := by
         change (Matrix.fromBlocks A 0 0 B.transpose).transpose *
           Matrix.fromBlocks 0 Q.proj.transpose Q.proj 0 * Matrix.fromBlocks A 0 0 B.transpose =
           Matrix.fromBlocks 0 (1 : Matrix (Fin d) (Fin d) K)ᵀ (1 : Matrix (Fin d) (Fin d) K) 0
         rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
         simp [hAPAt, hBP, hBA, hABt] }⟩
  obtain ⟨eF⟩ := hisoFree
  have heqGW : ringGW0Of (ProjSymmSpace.hyperbolic Q) =
      ringGW0Of (ProjSymmSpace.hyperbolic freeIdem) :=
    congrArg (fun c ↦ Ideal.Quotient.mk (metabolicIdeal K) (Algebra.GrothendieckAddGroup.of c))
      (@Quotient.sound _ (projSymmSetoid K) _ _ ⟨eF.symm⟩)
  rw [heqGW]
  suffices ∀ m : ℕ,
      ringGW0FieldEquiv K (ringGW0Of (ProjSymmSpace.hyperbolic ⟨.fin m, 1, by simp⟩)) ∈
        TauCeti.hyperbolicIdeal K from this d
  intro m; induction m with
  | zero =>
    let e0 : (ProjSymmSpace.hyperbolic (R := K) ⟨.fin 0, 1, by simp⟩).Isometry
        (ProjSymmSpace.zero K) :=
      ((ProjSymmSpace.hyperbolic (R := K) ⟨.fin 0, 1, by simp⟩).reindexIsometry
        (idx' := .empty)
        { toFun := fun x ↦ x.elim Fin.elim0 Fin.elim0, invFun := PEmpty.elim,
          left_inv := fun x ↦ x.elim Fin.elim0 Fin.elim0,
          right_inv := fun (x : PEmpty) ↦ x.elim }).trans
        { hom := 0, inv := 0, proj_mul_hom := by ext ⟨⟩, hom_mul_proj := by ext ⟨⟩,
          proj_mul_inv := by ext ⟨⟩, inv_mul_proj := by ext ⟨⟩, inv_mul_hom := by ext ⟨⟩,
          hom_mul_inv := by ext ⟨⟩, preserve_gram := by ext ⟨⟩ }
    have hz : ProjSymmClass.mk (ProjSymmSpace.hyperbolic (R := K) ⟨.fin 0, 1, by simp⟩) = 0 :=
      @Quotient.sound _ (projSymmSetoid K) _ _ ⟨e0⟩
    have h0 : ringGW0Of (ProjSymmSpace.hyperbolic (R := K) ⟨.fin 0, 1, by simp⟩) = 0 := by
      dsimp [ringGW0Of]; rw [hz, map_zero, map_zero]; rfl
    rw [h0, map_zero]; exact Ideal.zero_mem _
  | succ m ihm =>
    let H1 : ProjSymmSpace K := ProjSymmSpace.hyperbolic ⟨.fin 1, 1, by simp⟩
    let Hm : ProjSymmSpace K := ProjSymmSpace.hyperbolic ⟨.fin m, 1, by simp⟩
    let eIdx := finSuccSumSplitEquiv m
    have hsplit : ProjSymmClass.mk
        (ProjSymmSpace.hyperbolic (R := K) ⟨.fin (m + 1), 1, by simp⟩) =
        ProjSymmClass.mk H1 + ProjSymmClass.mk Hm := by
      change ProjSymmClass.mk _ = ProjSymmClass.mk (H1.orthSum Hm)
      have h0s (a : Fin m) : (0 : Fin (m + 1)) ≠ a.succ := (Fin.succ_ne_zero a).symm
      have hxy (x y : Fin 1) : (x = y) ↔ True := ⟨fun _ ↦ trivial, fun _ ↦ Subsingleton.elim x y⟩
      refine ProjSymmClass.reindex_eq_iff
        (idx' := .sum (.sum (.fin 1) (.fin 1)) (.sum (.fin m) (.fin m))) eIdx rfl ?_ ?_
      · dsimp [ProjSymmSpace.orthSum, H1, Hm, ProjSymmSpace.hyperbolic, ProjSymmSpace.metabolic]
        ext ((x | x) | (a | a)) ((y | y) | (b | b)) <;>
          simp [eIdx, finSuccSumSplitEquiv, Matrix.one_apply, Fin.succ_ne_zero, h0s, hxy]
      · dsimp [ProjSymmSpace.orthSum, H1, Hm, ProjSymmSpace.hyperbolic, ProjSymmSpace.metabolic]
        ext ((x | x) | (a | a)) ((y | y) | (b | b)) <;>
          simp [eIdx, finSuccSumSplitEquiv, Matrix.one_apply, Fin.succ_ne_zero, h0s, hxy]
    have hgw_add : ringGW0Of (ProjSymmSpace.hyperbolic (R := K) ⟨.fin (m + 1), 1, by simp⟩) =
        ringGW0Of H1 + ringGW0Of Hm := by
      dsimp [ringGW0Of]; rw [hsplit, map_add, map_add]; rfl
    have hH1_mem : ringGW0FieldEquiv K (ringGW0Of H1) ∈ TauCeti.hyperbolicIdeal K := by
      have h1 : ringGW0Of H1 = ringGW0Of (diagProjSymm ⟨2, ![1, -1]⟩) := by
        dsimp [ringGW0Of, H1]; rw [hyperbolic_fin_one_eq_diag]
      rw [h1, ringGW0FieldEquiv_diagProjSymm, ← TauCeti.hyperbolicClass_def,
        TauCeti.mem_hyperbolicIdeal_iff]
      exact ⟨1, (one_zsmul _).symm⟩
    rw [hgw_add, map_add]
    exact Ideal.add_mem _ hH1_mem ihm

/-- **Field Witt Ring Isomorphism**: `ringWittGroup K ≃+* TauCeti.WittRing K` for every field `K`
with `[Invertible (2 : K)]`. -/
def ringWittGroupFieldEquiv (K : Type u) [Field K] [Invertible (2 : K)] :
    ringWittGroup K ≃+* TauCeti.WittRing K := by
  have hmap_ideal : Ideal.map (ringGW0FieldEquiv K) (ringHyperbolicIdeal K) =
      TauCeti.hyperbolicIdeal K := by
    refine le_antisymm ?_ ?_
    · rw [ringHyperbolicIdeal, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨Q, rfl⟩, rfl⟩
      exact ringGW0FieldEquiv_hyperbolic Q
    · intro z hz
      obtain ⟨m, rfl⟩ := TauCeti.mem_hyperbolicIdeal_iff.mp hz
      let H1 : ProjSymmSpace K := ProjSymmSpace.hyperbolic ⟨.fin 1, 1, by simp⟩
      have himg : ringGW0FieldEquiv K (ringGW0Of H1) =
          TauCeti.toWittGrothendieck (TauCeti.hyperbolicClass K) := by
        have h1 : ringGW0Of H1 = ringGW0Of (diagProjSymm ⟨2, ![1, -1]⟩) := by
          dsimp [ringGW0Of, H1]; rw [hyperbolic_fin_one_eq_diag]
        rw [h1, ringGW0FieldEquiv_diagProjSymm, ← TauCeti.hyperbolicClass_def]
      rw [← himg, ← map_zsmul]
      exact Ideal.mem_map_of_mem _
        (zsmul_mem (Ideal.subset_span ⟨⟨.fin 1, 1, by simp⟩, rfl⟩ :
          ringGW0Of H1 ∈ ringHyperbolicIdeal K) m)
  exact (Ideal.quotientEquiv (ringHyperbolicIdeal K) (TauCeti.hyperbolicIdeal K)
    (ringGW0FieldEquiv K) hmap_ideal.symm).trans (TauCeti.WittRing.equivQuotient (K := K)).symm

/-- Half-dimension homomorphism $\mathrm{GW}_0^{-1}(K) \to_+ \mathbb{Z}$ over an arbitrary field
`K`. -/
def symplecticHalfRankHom (K : Type u) [Field K] : symplecticGW0 K →+ ℤ := by
  have heven_space (S : ProjAltSpace K) :
      Even (Module.finrank K (LinearMap.range S.proj.mulVecLin)) := by
    let V := LinearMap.range S.proj.mulVecLin
    let B := (S.gram.toBilin').restrict V
    have hAlt : LinearMap.BilinForm.IsAlt B :=
      fun v ↦ by simpa [B, Matrix.toBilin'_apply'] using S.gram_alt v.1
    have hmem (v : V) : S.proj.mulVec v.1 = v.1 := by
      obtain ⟨u, hu⟩ := v.2; rw [← hu]
      change S.proj.mulVec (S.proj.mulVec u) = S.proj.mulVec u
      rw [Matrix.mulVec_mulVec, S.isIdem]
    have hnd : B.Nondegenerate :=
      (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hAlt.isRefl).mpr fun v hv ↦ by
        obtain ⟨B', hB'1, _, _, hB'4⟩ := S.unimodular
        ext i; simp only [Submodule.coe_zero, Pi.zero_apply]
        let w : S.idx.toType → K := B'.mulVec (Pi.single i 1)
        have hw : w ∈ V :=
          ⟨w, by change S.proj.mulVec (B'.mulVec _) = _; rw [Matrix.mulVec_mulVec, hB'1]⟩
        have h0 : dotProduct v.1 (S.gram.mulVec w) = 0 := by
          simpa [B, Matrix.toBilin'_apply'] using hv ⟨w, hw⟩
        dsimp [w] at h0
        rw [Matrix.mulVec_mulVec, hB'4, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
          hmem v, dotProduct_single, mul_one] at h0
        exact h0
    exact LinearMap.BilinForm.IsAlt.even_finrank hAlt hnd
  let hrk (S : ProjAltSpace K) : ℤ :=
    ((Module.finrank K (LinearMap.range S.proj.mulVecLin) / 2 : ℕ) : ℤ)
  have htwo_hrk (S : ProjAltSpace K) :
      2 * hrk S = (Module.finrank K (LinearMap.range S.proj.mulVecLin) : ℤ) := by
    obtain ⟨m, hm⟩ := heven_space S
    dsimp only [hrk]; rw [hm]; omega
  have hfin_eq_of_idem {I₁ I₂ : Type} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
      (P₁ : Matrix I₁ I₁ K) (hP₁ : P₁ * P₁ = P₁) (P₂ : Matrix I₂ I₂ K) (hP₂ : P₂ * P₂ = P₂)
      (U : Matrix I₂ I₁ K) (V : Matrix I₁ I₂ K) (hP₂U : P₂ * U = U) (hP₁V : P₁ * V = V)
      (hVU : V * U = P₁) (hUV : U * V = P₂) :
      Module.finrank K (LinearMap.range P₁.mulVecLin) =
        Module.finrank K (LinearMap.range P₂.mulVecLin) := by
    let e : LinearMap.range P₁.mulVecLin ≃ₗ[K] LinearMap.range P₂.mulVecLin :=
      { toFun := fun v ↦ ⟨U.mulVec v.1, ⟨U.mulVec v.1, by
          change P₂.mulVec (U.mulVec v.1) = U.mulVec v.1; rw [Matrix.mulVec_mulVec, hP₂U]⟩⟩
        invFun := fun w ↦ ⟨V.mulVec w.1, ⟨V.mulVec w.1, by
          change P₁.mulVec (V.mulVec w.1) = V.mulVec w.1; rw [Matrix.mulVec_mulVec, hP₁V]⟩⟩
        map_add' := fun x y ↦ Subtype.ext (Matrix.mulVec_add U x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (Matrix.mulVec_smul U c x.1)
        left_inv := fun v ↦ Subtype.ext <| by
          dsimp only
          obtain ⟨u, hu⟩ := v.2; rw [← hu, Matrix.mulVecLin_apply,
            Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hVU, hP₁]
        right_inv := fun w ↦ Subtype.ext <| by
          dsimp only
          obtain ⟨u, hu⟩ := w.2; rw [← hu, Matrix.mulVecLin_apply,
            Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hUV, hP₂] }
    exact e.finrank_eq
  have hfin_fromBlocks {I₁ I₂ : Type} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
      (P₁ : Matrix I₁ I₁ K) (P₂ : Matrix I₂ I₂ K) :
      Module.finrank K (LinearMap.range (Matrix.fromBlocks P₁ 0 0 P₂).mulVecLin) =
        Module.finrank K (LinearMap.range P₁.mulVecLin) +
          Module.finrank K (LinearMap.range P₂.mulVecLin) := by
    let e : LinearMap.range (Matrix.fromBlocks P₁ 0 0 P₂).mulVecLin ≃ₗ[K]
        LinearMap.range P₁.mulVecLin × LinearMap.range P₂.mulVecLin :=
      { toFun := fun v ↦
          (⟨v.1 ∘ Sum.inl, by
              obtain ⟨u, hu⟩ := v.2; refine ⟨u ∘ Sum.inl, ?_⟩
              have hu' : Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) = u := by ext (i | j) <;> rfl
              have hfb := congrArg (· ∘ Sum.inl) hu
              change ((Matrix.fromBlocks P₁ 0 0 P₂).mulVec u) ∘ Sum.inl = _ at hfb
              rw [← hu', Matrix.fromBlocks_mulVec, Sum.elim_comp_inl] at hfb
              simpa using hfb⟩,
           ⟨v.1 ∘ Sum.inr, by
              obtain ⟨u, hu⟩ := v.2; refine ⟨u ∘ Sum.inr, ?_⟩
              have hu' : Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) = u := by ext (i | j) <;> rfl
              have hfb := congrArg (· ∘ Sum.inr) hu
              change ((Matrix.fromBlocks P₁ 0 0 P₂).mulVec u) ∘ Sum.inr = _ at hfb
              rw [← hu', Matrix.fromBlocks_mulVec, Sum.elim_comp_inr] at hfb
              simpa using hfb⟩)
        invFun := fun ⟨v₁, v₂⟩ ↦
          ⟨Sum.elim v₁.1 v₂.1, by
            obtain ⟨u₁, hu₁⟩ := v₁.2; obtain ⟨u₂, hu₂⟩ := v₂.2; refine ⟨Sum.elim u₁ u₂, ?_⟩
            change (Matrix.fromBlocks P₁ 0 0 P₂).mulVec (Sum.elim u₁ u₂) = _
            rw [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero,
              zero_add]
            change Sum.elim (P₁.mulVecLin u₁) (P₂.mulVecLin u₂) = _
            rw [hu₁, hu₂]⟩
        map_add' := fun _ _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
        map_smul' := fun _ _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
        left_inv := fun v ↦ Subtype.ext (by ext (i | j) <;> rfl)
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
    rw [e.finrank_eq, Module.finrank_prod]
  exact QuotientAddGroup.lift (altGWRelSubgroup K) (FreeAbelianGroup.lift hrk) fun x hx ↦ by
    refine AddSubgroup.closure_induction (p := fun y _ ↦ FreeAbelianGroup.lift hrk y = 0)
      (fun y hy ↦ ?_) (map_zero _)
      (fun _ _ _ _ h1 h2 ↦ by rw [map_add, h1, h2, add_zero])
      (fun _ _ h1 ↦ by rw [map_neg, h1, neg_zero]) hx
    cases hy with
    | orthSum S₁ S₂ =>
      simp only [map_sub, FreeAbelianGroup.lift_apply_of]
      have h2eq : 2 * hrk (S₁.orthSum S₂) = 2 * (hrk S₁ + hrk S₂) := by
        rw [mul_add, htwo_hrk, htwo_hrk, htwo_hrk]
        exact congrArg Nat.cast (hfin_fromBlocks S₁.proj S₂.proj)
      omega
    | @isometry S₁ S₂ e =>
      simp only [map_sub, FreeAbelianGroup.lift_apply_of]
      have h2eq : 2 * hrk S₁ = 2 * hrk S₂ := by
        rw [htwo_hrk, htwo_hrk]
        exact congrArg Nat.cast (hfin_eq_of_idem _ S₁.isIdem _ S₂.isIdem e.hom e.inv
          e.proj_mul_hom e.proj_mul_inv e.inv_mul_hom e.hom_mul_inv)
      omega
    | metabolic Q α hQα hαQ hαa =>
      simp only [map_sub, FreeAbelianGroup.lift_apply_of]
      exact sub_self _

private def altOrthSumIsometry {R : Type u} [CommRing R] {A₁ A₂ B₁ B₂ : ProjAltSpace R}
    (eA : A₁.Isometry A₂) (eB : B₁.Isometry B₂) :
    (A₁.orthSum B₁).Isometry (A₂.orthSum B₂) :=
  ⟨Matrix.fromBlocks eA.hom 0 0 eB.hom, Matrix.fromBlocks eA.inv 0 0 eB.inv,
    by simp [Matrix.fromBlocks_multiply, eA.proj_mul_hom, eB.proj_mul_hom],
    by simp [Matrix.fromBlocks_multiply, eA.hom_mul_proj, eB.hom_mul_proj],
    by simp [Matrix.fromBlocks_multiply, eA.proj_mul_inv, eB.proj_mul_inv],
    by simp [Matrix.fromBlocks_multiply, eA.inv_mul_proj, eB.inv_mul_proj],
    by simp [Matrix.fromBlocks_multiply, eA.inv_mul_hom, eB.inv_mul_hom],
    by simp [Matrix.fromBlocks_multiply, eA.hom_mul_inv, eB.hom_mul_inv],
    by simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
         eA.preserve_gram, eB.preserve_gram]⟩

/-- Standard symplectic hyperbolic space of half-rank `m` splits into `m` orthogonal copies of
`ProjAltSpace.stdPlane K`. -/
theorem symplecticHyperbolic_iso_iterStdPlane (K : Type u) [Field K] (m : ℕ) :
    Nonempty ((ProjAltSpace.hyperbolic (R := K) ⟨.fin m, 1, by simp⟩).Isometry
      (Nat.rec (ProjAltSpace.zero K) (fun _ acc ↦ (ProjAltSpace.stdPlane K).orthSum acc) m)) := by
  induction m with
  | zero =>
    exact ⟨⟨0, 0, by ext ⟨⟩, by ext ⟨⟩, by ext (i | i) <;> exact i.elim0,
      by ext (i | i) ⟨⟩, by ext (i | i) <;> exact i.elim0, by ext ⟨⟩,
      by ext (i | i) <;> exact i.elim0⟩⟩
  | succ m ihm =>
    obtain ⟨em⟩ := ihm
    let eIdx := finSuccSumSplitEquiv m
    let H1 := ProjAltSpace.stdPlane K
    let Hm : ProjAltSpace K := ProjAltSpace.hyperbolic ⟨.fin m, 1, by simp⟩
    let M1 : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) K := 1
    let U1 : Matrix ((Fin 1 ⊕ Fin 1) ⊕ (Fin m ⊕ Fin m)) (Fin (m + 1) ⊕ Fin (m + 1)) K :=
      M1.submatrix eIdx.symm id
    let V1 : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) ((Fin 1 ⊕ Fin 1) ⊕ (Fin m ⊕ Fin m)) K :=
      M1.submatrix id eIdx.symm
    let Pm1 : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) K :=
      (ProjAltSpace.hyperbolic (R := K) ⟨.fin (m + 1), 1, by simp⟩).proj
    have hid_m1 : Pm1 = 1 := by
      dsimp [Pm1, ProjAltSpace.hyperbolic, ProjAltSpace.metabolic]
      ext (i | i) (j | j) <;> simp [Matrix.one_apply]
    let P1m : Matrix ((Fin 1 ⊕ Fin 1) ⊕ (Fin m ⊕ Fin m))
        ((Fin 1 ⊕ Fin 1) ⊕ (Fin m ⊕ Fin m)) K := Matrix.fromBlocks H1.proj 0 0 Hm.proj
    have hid_1m : P1m = 1 := by
      dsimp [P1m, H1, Hm, ProjAltSpace.stdPlane, ProjAltSpace.hyperbolic, ProjAltSpace.metabolic]
      ext ((i | i) | (a | a)) ((j | j) | (b | b)) <;> simp [Matrix.one_apply]
    let G1m : Matrix ((Fin 1 ⊕ Fin 1) ⊕ (Fin m ⊕ Fin m))
        ((Fin 1 ⊕ Fin 1) ⊕ (Fin m ⊕ Fin m)) K := Matrix.fromBlocks H1.gram 0 0 Hm.gram
    let Gm1 : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) K :=
      (ProjAltSpace.hyperbolic (R := K) ⟨.fin (m + 1), 1, by simp⟩).gram
    have eStep : (ProjAltSpace.hyperbolic (R := K) ⟨.fin (m + 1), 1, by simp⟩).Isometry
        (H1.orthSum Hm) :=
      { hom := U1, inv := V1,
        proj_mul_hom := by change P1m * U1 = U1; rw [hid_1m, Matrix.one_mul],
        hom_mul_proj := by change U1 * Pm1 = U1; rw [hid_m1, Matrix.mul_one],
        proj_mul_inv := by change Pm1 * V1 = V1; rw [hid_m1, Matrix.one_mul],
        inv_mul_proj := by change V1 * P1m = V1; rw [hid_1m, Matrix.mul_one],
        inv_mul_hom := by
          change V1 * U1 = Pm1; dsimp [U1, V1, M1]
          rw [Matrix.submatrix_mul_equiv, Matrix.mul_one, hid_m1]; rfl,
        hom_mul_inv := by
          change U1 * V1 = P1m; dsimp [U1, V1, M1]
          have h := Matrix.submatrix_mul_equiv M1 M1 eIdx.symm (Equiv.refl _) eIdx.symm
          dsimp [M1] at h; rw [Matrix.mul_one] at h; rw [h, hid_1m]
          ext i j; simp [Matrix.one_apply, eIdx.symm.injective.eq_iff],
        preserve_gram := by
          change U1.transpose * G1m * U1 = Gm1
          have hU1t : U1.transpose = M1.submatrix id eIdx.symm := by
            dsimp [U1, M1]; rw [Matrix.transpose_submatrix, Matrix.transpose_one]
          have hG : G1m = (G1m.submatrix eIdx eIdx).submatrix eIdx.symm eIdx.symm := by
            ext a b; simp
          have h1 : U1.transpose * G1m * U1 = G1m.submatrix eIdx eIdx := by
            conv_lhs => rw [hU1t, hG]
            rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
            dsimp [M1]; rw [Matrix.one_mul, Matrix.mul_one]; rfl
          have h0s (a : Fin m) : (0 : Fin (m + 1)) ≠ a.succ := (Fin.succ_ne_zero a).symm
          rw [h1]; dsimp [G1m, Gm1, H1, Hm, ProjAltSpace.stdPlane, ProjAltSpace.hyperbolic,
            ProjAltSpace.metabolic]
          ext (x | x) (y | y) <;> cases x using Fin.cases <;> cases y using Fin.cases <;>
            simp [eIdx, finSuccSumSplitEquiv, Matrix.one_apply, Fin.succ_ne_zero, h0s] }
    exact ⟨eStep.trans (altOrthSumIsometry (.refl (ProjAltSpace.stdPlane K)) em)⟩

end FieldComparison

end HermitianKTheory
