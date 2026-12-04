module

public import PaperLib.RepresentationTheory.ArchimedeanDoublingHoweKType.IndefiniteUnitaryGroup
public import PaperLib.RepresentationTheory.ArchimedeanDoublingHoweKType.ArchimedeanDoublingGamma
public import PaperLib.Geometry.BoundedSymmetricDomain.UnitBall
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Gaussian Siegel Sections and Archimedean Doubling Embedding

This file constructs the local archimedean doubling infrastructure for $\mathrm{U}(p, q)$:

1. **Doubling embedding** `ArchimedeanDoubling.doublingEmbedding`: the canonical group
   monomorphism $\iota_{p,q} : \mathrm{U}(p, q) \times \mathrm{U}(p, q) \hookrightarrow
   \mathrm{U}(p + q, p + q)$, realizing the orthogonal direct sum
   $(\mathbb{C}^{p+q}, \Sigma_{p,q}) \oplus (\mathbb{C}^{p+q}, -\Sigma_{p,q})$ inside the
   split-signature space $(\mathbb{C}^{2(p+q)}, \Sigma_{p+q, p+q})$. We prove that
   $\iota_{p,q}$ preserves the maximal compact subgroup and maps the diagonal
   $(g, g)$ into the Siegel Levi subgroup (`toBlocks₂₁ = 0`, `toBlocks₁₂ = 0`) under the Cayley
   isomorphism `UnitaryHoweDuality.indefiniteUnitaryEquivHyperbolicUnitary`.
2. **Complex matrix Gaussian integral** `ArchimedeanDoubling.integral_cexp_neg_trace_posDef`:
   for every positive definite $p \times p$ Hermitian matrix $H$,
   $$\int_{\mathbb{C}^{p \times n}} \exp\bigl(-\mathrm{tr}(W^* H W)\bigr)\,dW
   = \pi^{pn} (\det H)^{-n}.$$
3. **Gaussian Siegel section** `ArchimedeanDoubling.siegelScalarSection`: evaluation on the
   contractive matrix domain $\{Z \in \mathrm{Mat}_{p \times q}(\mathbb{C}) : 1 - Z Z^* > 0\}$
   in terms of $\det(1 - Z Z^*)$ and specialization to `Complex.unitBallGenericNorm` in rank one.
4. **Local spherical doubling / Hua integral** `ArchimedeanDoubling.integral_unitBall_genericNorm`:
   on the rank-one complex unit ball `Metric.ball (0 : EuclideanSpace ℂ (Fin q)) 1`, the
   generic-norm zeta integral equals $2^{-q} \cdot \mathrm{huaGammaRatio}\ 1\ q\ s$, yielding
   also the exact Euclidean volume $\pi^q / q!$.
-/

namespace ArchimedeanDoubling

open scoped Matrix ComplexConjugate ComplexOrder ENNReal
open MeasureTheory Metric Set

open UnitaryHoweDuality

public section

/-! ### 1. Doubling Embedding $\mathrm{U}(p,q)^2 \hookrightarrow \mathrm{U}(p+q, p+q)$ -/

section DoublingEmbedding

private def doublingPerm (p q : ℕ) :
    (Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q) → Fin (p + q) ⊕ Fin (p + q)
  | .inl (.inl i) => .inl (finSumFinEquiv (.inl i))
  | .inl (.inr j) => .inr (finSumFinEquiv (.inr j))
  | .inr (.inl i) => .inr (finSumFinEquiv (.inl i))
  | .inr (.inr j) => .inl (finSumFinEquiv (.inr j))

private def doublingPermInv (p q : ℕ) :
    Fin (p + q) ⊕ Fin (p + q) → (Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)
  | .inl x => match finSumFinEquiv.symm x with
    | .inl i => .inl (.inl i)
    | .inr j => .inr (.inr j)
  | .inr y => match finSumFinEquiv.symm y with
    | .inl i => .inr (.inl i)
    | .inr j => .inl (.inr j)

/-- Signature-preserving index equivalence identifying
$(\mathrm{Fin}\ p \oplus \mathrm{Fin}\ q) \oplus (\mathrm{Fin}\ p \oplus \mathrm{Fin}\ q)$ with
$\mathrm{Fin}\ (p + q) \oplus \mathrm{Fin}\ (p + q)$ by pairing the positive eigenspace of the
first copy with the negative eigenspace of the second copy. -/
def doublingIndexEquiv (p q : ℕ) :
    (Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q) ≃ Fin (p + q) ⊕ Fin (p + q) where
  toFun := doublingPerm p q
  invFun := doublingPermInv p q
  left_inv x := by
    rcases x with (i | j) | (i | j) <;>
      simp [doublingPerm, doublingPermInv]
  right_inv y := by
    rcases y with x | y
    · dsimp [doublingPermInv]
      cases hx : finSumFinEquiv.symm x with
      | inl i =>
        have hx' : x = finSumFinEquiv (.inl i) := (Equiv.symm_apply_eq _).mp hx
        simp [doublingPerm, hx']
      | inr j =>
        have hx' : x = finSumFinEquiv (.inr j) := (Equiv.symm_apply_eq _).mp hx
        simp [doublingPerm, hx']
    · dsimp [doublingPermInv]
      cases hy : finSumFinEquiv.symm y with
      | inl i =>
        have hy' : y = finSumFinEquiv (.inl i) := (Equiv.symm_apply_eq _).mp hy
        simp [doublingPerm, hy']
      | inr j =>
        have hy' : y = finSumFinEquiv (.inr j) := (Equiv.symm_apply_eq _).mp hy
        simp [doublingPerm, hy']

@[simp]
theorem doublingIndexEquiv_inl_inl (p q : ℕ) (i : Fin p) :
    doublingIndexEquiv p q (.inl (.inl i)) = .inl (finSumFinEquiv (.inl i)) := by rfl

@[simp]
theorem doublingIndexEquiv_inl_inr (p q : ℕ) (j : Fin q) :
    doublingIndexEquiv p q (.inl (.inr j)) = .inr (finSumFinEquiv (.inr j)) := by rfl

@[simp]
theorem doublingIndexEquiv_inr_inl (p q : ℕ) (i : Fin p) :
    doublingIndexEquiv p q (.inr (.inl i)) = .inr (finSumFinEquiv (.inl i)) := by rfl

@[simp]
theorem doublingIndexEquiv_inr_inr (p q : ℕ) (j : Fin q) :
    doublingIndexEquiv p q (.inr (.inr j)) = .inl (finSumFinEquiv (.inr j)) := by rfl

theorem doublingIndexEquiv_swap (p q : ℕ) (x : (Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) :
    doublingIndexEquiv p q x.swap = (doublingIndexEquiv p q x).swap := by
  rcases x with (i | j) | (i | j) <;> simp

private lemma reindex_one_eq {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    Matrix.reindex e e (1 : Matrix α α ℂ) = 1 := by
  ext a b
  obtain ⟨u, rfl⟩ := e.surjective a
  obtain ⟨v, rfl⟩ := e.surjective b
  simp [Matrix.reindex_apply, Matrix.one_apply]

private lemma reindex_mul_eq {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (A B : Matrix α α ℂ) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := by
  simp [Matrix.reindex_apply]

private lemma reindex_sigMatrix_block_eq (p q : ℕ) :
    Matrix.reindex (doublingIndexEquiv p q) (doublingIndexEquiv p q)
        (Matrix.fromBlocks (sigMatrix p q) 0 0 (-sigMatrix p q)) =
      sigMatrix (p + q) (p + q) := by
  have hcn (i : Fin p) (j : Fin q) : Fin.castAdd q i ≠ Fin.natAdd p j := fun h ↦ by
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  have hnc (j : Fin q) (i : Fin p) : Fin.natAdd p j ≠ Fin.castAdd q i := (hcn i j).symm
  have hneg1 {P : Prop} [Decidable P] : -(if P then (1 : ℂ) else 0) = if P then -1 else 0 := by
    split_ifs <;> ring
  have hnegm1 {P : Prop} [Decidable P] : -(if P then (-1 : ℂ) else 0) = if P then 1 else 0 := by
    split_ifs <;> ring
  ext a b
  obtain ⟨x, rfl⟩ := (doublingIndexEquiv p q).surjective a
  obtain ⟨y, rfl⟩ := (doublingIndexEquiv p q).surjective b
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  rcases x with (i₁ | j₁) | (i₁ | j₁) <;> rcases y with (i₂ | j₂) | (i₂ | j₂) <;>
    simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, sigMatrix_apply,
      hcn, hnc, hneg1, hnegm1]

private lemma doubling_mem_indefiniteUnitaryGroup (p q : ℕ)
    (g₁ g₂ : indefiniteUnitaryGroup p q) :
    Matrix.reindex (doublingIndexEquiv p q) (doublingIndexEquiv p q)
        (Matrix.fromBlocks (g₁ : Matrix _ _ ℂ) 0 0 (g₂ : Matrix _ _ ℂ)) ∈
      indefiniteUnitaryGroup (p + q) (p + q) := by
  rw [mem_indefiniteUnitaryGroup_iff]
  let e := doublingIndexEquiv p q
  let M : Matrix ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) ℂ :=
    Matrix.fromBlocks (g₁ : Matrix _ _ ℂ) 0 0 (g₂ : Matrix _ _ ℂ)
  let S : Matrix ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) ℂ :=
    Matrix.fromBlocks (sigMatrix p q) 0 0 (-sigMatrix p q)
  have hM : Mᴴ * S * M = S := by
    have h1 := mem_indefiniteUnitaryGroup_iff.mp g₁.2
    have h2 := mem_indefiniteUnitaryGroup_iff.mp g₂.2
    dsimp only [M, S]
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_neg, Matrix.neg_mul, neg_zero, h1, h2]
  rw [← reindex_sigMatrix_block_eq p q]
  change (Matrix.reindex e e M)ᴴ * Matrix.reindex e e S * Matrix.reindex e e M =
    Matrix.reindex e e S
  rw [Matrix.conjTranspose_reindex, ← reindex_mul_eq, ← reindex_mul_eq, hM]

/-- Canonical doubling monomorphism
$\iota_{p,q} : \mathrm{U}(p, q) \times \mathrm{U}(p, q) \hookrightarrow
\mathrm{U}(p + q, p + q)$. -/
def doublingEmbedding (p q : ℕ) :
    indefiniteUnitaryGroup p q × indefiniteUnitaryGroup p q →*
      indefiniteUnitaryGroup (p + q) (p + q) where
  toFun g :=
    ⟨Matrix.reindex (doublingIndexEquiv p q) (doublingIndexEquiv p q)
        (Matrix.fromBlocks (g.1 : Matrix _ _ ℂ) 0 0 (g.2 : Matrix _ _ ℂ)),
      doubling_mem_indefiniteUnitaryGroup p q g.1 g.2⟩
  map_one' := by
    apply indefiniteUnitaryGroup_ext
    intro i j
    change (Matrix.reindex (doublingIndexEquiv p q) (doublingIndexEquiv p q)
      (Matrix.fromBlocks ((1 : indefiniteUnitaryGroup p q) : Matrix _ _ ℂ) 0 0
        ((1 : indefiniteUnitaryGroup p q) : Matrix _ _ ℂ))) i j =
      ((1 : indefiniteUnitaryGroup (p + q) (p + q)) : Matrix _ _ ℂ) i j
    rw [coe_indefiniteUnitaryGroup_one, coe_indefiniteUnitaryGroup_one, Matrix.fromBlocks_one,
      reindex_one_eq]
  map_mul' g h := by
    apply indefiniteUnitaryGroup_ext
    intro i j
    change (Matrix.reindex (doublingIndexEquiv p q) (doublingIndexEquiv p q)
      (Matrix.fromBlocks (((g.1 * h.1 : indefiniteUnitaryGroup p q) : Matrix _ _ ℂ)) 0 0
        (((g.2 * h.2 : indefiniteUnitaryGroup p q) : Matrix _ _ ℂ)))) i j =
      (((⟨Matrix.reindex (doublingIndexEquiv p q) (doublingIndexEquiv p q)
          (Matrix.fromBlocks (g.1 : Matrix _ _ ℂ) 0 0 (g.2 : Matrix _ _ ℂ)),
        doubling_mem_indefiniteUnitaryGroup p q g.1 g.2⟩ *
        ⟨Matrix.reindex (doublingIndexEquiv p q) (doublingIndexEquiv p q)
          (Matrix.fromBlocks (h.1 : Matrix _ _ ℂ) 0 0 (h.2 : Matrix _ _ ℂ)),
        doubling_mem_indefiniteUnitaryGroup p q h.1 h.2⟩ :
          indefiniteUnitaryGroup (p + q) (p + q)) : Matrix _ _ ℂ)) i j
    rw [coe_indefiniteUnitaryGroup_mul, coe_indefiniteUnitaryGroup_mul,
      coe_indefiniteUnitaryGroup_mul]
    dsimp only
    rw [← reindex_mul_eq, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

@[simp]
theorem doublingEmbedding_apply (p q : ℕ)
    (g : indefiniteUnitaryGroup p q × indefiniteUnitaryGroup p q) :
    (doublingEmbedding p q g :
        Matrix (Fin (p + q) ⊕ Fin (p + q)) (Fin (p + q) ⊕ Fin (p + q)) ℂ) =
      Matrix.reindex (doublingIndexEquiv p q) (doublingIndexEquiv p q)
        (Matrix.fromBlocks (g.1 : Matrix _ _ ℂ) 0 0 (g.2 : Matrix _ _ ℂ)) := by rfl

theorem doublingEmbedding_injective (p q : ℕ) : Function.Injective (doublingEmbedding p q) := by
  intro g h hgh
  ext a b
  · have hij := congrArg
      (fun x : indefiniteUnitaryGroup (p + q) (p + q) ↦
        (x : Matrix _ _ ℂ) (doublingIndexEquiv p q (.inl a)) (doublingIndexEquiv p q (.inl b)))
      hgh
    rw [doublingEmbedding_apply, doublingEmbedding_apply] at hij
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁] using hij
  · have hij := congrArg
      (fun x : indefiniteUnitaryGroup (p + q) (p + q) ↦
        (x : Matrix _ _ ℂ) (doublingIndexEquiv p q (.inr a)) (doublingIndexEquiv p q (.inr b)))
      hgh
    rw [doublingEmbedding_apply, doublingEmbedding_apply] at hij
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂] using hij

theorem doublingEmbedding_mem_maximalCompactSubgroup_iff (p q : ℕ)
    (g₁ g₂ : indefiniteUnitaryGroup p q) :
    doublingEmbedding p q (g₁, g₂) ∈ maximalCompactSubgroup (p + q) (p + q) ↔
      g₁ ∈ maximalCompactSubgroup p q ∧ g₂ ∈ maximalCompactSubgroup p q := by
  rw [mem_maximalCompactSubgroup_iff, mem_maximalCompactSubgroup_iff,
    mem_maximalCompactSubgroup_iff, Matrix.mem_unitaryGroup_iff,
    Matrix.mem_unitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  let M₁ : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ := g₁
  let M₂ : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ := g₂
  change Matrix.reindex (doublingIndexEquiv p q) (doublingIndexEquiv p q)
      (Matrix.fromBlocks M₁ 0 0 M₂) *
    (Matrix.reindex (doublingIndexEquiv p q) (doublingIndexEquiv p q)
      (Matrix.fromBlocks M₁ 0 0 M₂))ᴴ = 1 ↔ M₁ * M₁ᴴ = 1 ∧ M₂ * M₂ᴴ = 1
  rw [Matrix.conjTranspose_reindex, ← reindex_mul_eq, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have h1 : Matrix.reindex (doublingIndexEquiv p q) (doublingIndexEquiv p q)
      (Matrix.fromBlocks (M₁ * M₁ᴴ) 0 0 (M₂ * M₂ᴴ)) = 1 ↔
      Matrix.fromBlocks (M₁ * M₁ᴴ) 0 0 (M₂ * M₂ᴴ) = 1 := by
    rw [← reindex_one_eq (doublingIndexEquiv p q)]
    exact (Matrix.reindex (doublingIndexEquiv p q) (doublingIndexEquiv p q)).apply_eq_iff_eq
  rw [h1, ← Matrix.fromBlocks_one]
  constructor
  · intro heq
    refine ⟨?_, ?_⟩
    · ext a b; simpa [Matrix.fromBlocks_apply₁₁] using
        congrArg (fun M : Matrix _ _ ℂ ↦ M (.inl a) (.inl b)) heq
    · ext a b; simpa [Matrix.fromBlocks_apply₂₂] using
        congrArg (fun M : Matrix _ _ ℂ ↦ M (.inr a) (.inr b)) heq
  · rintro ⟨h11, h22⟩
    rw [h11, h22]

/-- Restriction of `doublingEmbedding p q` to the maximal compact subgroups
$K_{p,q} \times K_{p,q} \hookrightarrow K_{p+q, p+q}$. -/
def doublingCompactEmbedding (p q : ℕ) :
    maximalCompactSubgroup p q × maximalCompactSubgroup p q →*
      maximalCompactSubgroup (p + q) (p + q) where
  toFun k :=
    ⟨doublingEmbedding p q (k.1.1, k.2.1),
      (doublingEmbedding_mem_maximalCompactSubgroup_iff p q k.1.1 k.2.1).mpr ⟨k.1.2, k.2.2⟩⟩
  map_one' := Subtype.ext (map_one (doublingEmbedding p q))
  map_mul' k₁ k₂ := Subtype.ext ((doublingEmbedding p q).map_mul (k₁.1.1, k₁.2.1) (k₂.1.1, k₂.2.1))

@[simp]
theorem coe_doublingCompactEmbedding (p q : ℕ)
    (k : maximalCompactSubgroup p q × maximalCompactSubgroup p q) :
    ((doublingCompactEmbedding p q k : maximalCompactSubgroup (p + q) (p + q)) :
      indefiniteUnitaryGroup (p + q) (p + q)) = doublingEmbedding p q (k.1.1, k.2.1) := by rfl

/-- Under the Cayley isomorphism `indefiniteUnitaryEquivHyperbolicUnitary`, the diagonal image
`doublingEmbedding p q (g, g)` lands in the Siegel Levi subgroup (`toBlocks₂₁ = 0` and
`toBlocks₁₂ = 0`), with top-left block equal to `g` reindexed by `finSumFinEquiv`. -/
theorem indefiniteUnitaryEquivHyperbolicUnitary_doublingEmbedding_diag (p q : ℕ)
    (g : indefiniteUnitaryGroup p q) :
    ((indefiniteUnitaryEquivHyperbolicUnitary (p + q) (doublingEmbedding p q (g, g)) :
        Matrix (Fin (p + q) ⊕ Fin (p + q)) (Fin (p + q) ⊕ Fin (p + q)) ℂ)).toBlocks₂₁ = 0 ∧
    ((indefiniteUnitaryEquivHyperbolicUnitary (p + q) (doublingEmbedding p q (g, g)) :
        Matrix (Fin (p + q) ⊕ Fin (p + q)) (Fin (p + q) ⊕ Fin (p + q)) ℂ)).toBlocks₁₂ = 0 ∧
    ((indefiniteUnitaryEquivHyperbolicUnitary (p + q) (doublingEmbedding p q (g, g)) :
        Matrix (Fin (p + q) ⊕ Fin (p + q)) (Fin (p + q) ⊕ Fin (p + q)) ℂ)).toBlocks₁₁ =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (g : Matrix _ _ ℂ) := by
  let M : Matrix (Fin (p + q) ⊕ Fin (p + q)) (Fin (p + q) ⊕ Fin (p + q)) ℂ :=
    (doublingEmbedding p q (g, g) : Matrix _ _ ℂ)
  have hswap : ∀ a b : Fin (p + q) ⊕ Fin (p + q), M a.swap b.swap = M a b := by
    intro a b
    obtain ⟨x, rfl⟩ := (doublingIndexEquiv p q).surjective a
    obtain ⟨y, rfl⟩ := (doublingIndexEquiv p q).surjective b
    rw [← doublingIndexEquiv_swap, ← doublingIndexEquiv_swap]
    dsimp only [M]
    rw [doublingEmbedding_apply]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rcases x with (i₁ | j₁) | (i₁ | j₁) <;> rcases y with (i₂ | j₂) | (i₂ | j₂) <;>
      simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  have hM22 : M.toBlocks₂₂ = M.toBlocks₁₁ := by
    ext x y
    exact hswap (.inl x) (.inl y)
  have hM21 : M.toBlocks₂₁ = M.toBlocks₁₂ := by
    ext x y
    exact hswap (.inl x) (.inr y)
  have hMsum : M.toBlocks₁₁ + M.toBlocks₁₂ =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (g : Matrix _ _ ℂ) := by
    ext x y
    obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective x
    obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective y
    dsimp only [M]
    rw [Matrix.add_apply, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.of_apply,
      doublingEmbedding_apply]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rcases u with i₁ | j₁ <;> rcases v with i₂ | j₂
    · rw [show (doublingIndexEquiv p q).symm (.inl (finSumFinEquiv (.inl i₁))) = .inl (.inl i₁) from
          (Equiv.symm_apply_eq _).mpr rfl,
        show (doublingIndexEquiv p q).symm (.inl (finSumFinEquiv (.inl i₂))) = .inl (.inl i₂) from
          (Equiv.symm_apply_eq _).mpr rfl,
        show (doublingIndexEquiv p q).symm (.inr (finSumFinEquiv (.inl i₂))) = .inr (.inl i₂) from
          (Equiv.symm_apply_eq _).mpr rfl]
      simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]
    · rw [show (doublingIndexEquiv p q).symm (.inl (finSumFinEquiv (.inl i₁))) = .inl (.inl i₁) from
          (Equiv.symm_apply_eq _).mpr rfl,
        show (doublingIndexEquiv p q).symm (.inl (finSumFinEquiv (.inr j₂))) = .inr (.inr j₂) from
          (Equiv.symm_apply_eq _).mpr rfl,
        show (doublingIndexEquiv p q).symm (.inr (finSumFinEquiv (.inr j₂))) = .inl (.inr j₂) from
          (Equiv.symm_apply_eq _).mpr rfl]
      simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]
    · rw [show (doublingIndexEquiv p q).symm (.inl (finSumFinEquiv (.inr j₁))) = .inr (.inr j₁) from
          (Equiv.symm_apply_eq _).mpr rfl,
        show (doublingIndexEquiv p q).symm (.inl (finSumFinEquiv (.inl i₂))) = .inl (.inl i₂) from
          (Equiv.symm_apply_eq _).mpr rfl,
        show (doublingIndexEquiv p q).symm (.inr (finSumFinEquiv (.inl i₂))) = .inr (.inl i₂) from
          (Equiv.symm_apply_eq _).mpr rfl]
      simp [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    · rw [show (doublingIndexEquiv p q).symm (.inl (finSumFinEquiv (.inr j₁))) = .inr (.inr j₁) from
          (Equiv.symm_apply_eq _).mpr rfl,
        show (doublingIndexEquiv p q).symm (.inl (finSumFinEquiv (.inr j₂))) = .inr (.inr j₂) from
          (Equiv.symm_apply_eq _).mpr rfl,
        show (doublingIndexEquiv p q).symm (.inr (finSumFinEquiv (.inr j₂))) = .inl (.inr j₂) from
          (Equiv.symm_apply_eq _).mpr rfl]
      simp [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  have hblocks :
      (indefiniteUnitaryEquivHyperbolicUnitary (p + q) (doublingEmbedding p q (g, g)) :
          Matrix _ _ ℂ) =
        Matrix.fromBlocks (M.toBlocks₁₁ + M.toBlocks₁₂) 0 0 (M.toBlocks₁₁ - M.toBlocks₁₂) := by
    rw [indefiniteUnitaryEquivHyperbolicUnitary_def, cayleySigMatrix_def]
    have hMblocks : (doublingEmbedding p q (g, g) : Matrix _ _ ℂ) =
        Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ :=
      (Matrix.fromBlocks_toBlocks M).symm
    rw [hMblocks, hM22, hM21]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.fromBlocks_multiply]
    have hhalf : ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_ofNat]
      field_simp
      rw [sq, hs]
    rw [hhalf]
    ext (_ | _) (_ | _) <;> simp <;> ring
  refine ⟨?_, ?_, ?_⟩
  · ext i j; rw [hblocks]; simp [Matrix.toBlocks₂₁, Matrix.fromBlocks_apply₂₁]
  · ext i j; rw [hblocks]; simp [Matrix.toBlocks₁₂, Matrix.fromBlocks_apply₁₂]
  · ext i j; rw [hblocks, ← hMsum]; simp [Matrix.toBlocks₁₁, Matrix.fromBlocks_apply₁₁]

end DoublingEmbedding

/-! ### 2. Complex Matrix Gaussian Integral -/

section MatrixGaussian

private noncomputable def frobEquiv (p n : ℕ) :
    EuclideanSpace ℂ (Fin p × Fin n) ≃ₗ[ℂ] Matrix (Fin p) (Fin n) ℂ where
  toFun Z := Matrix.of fun i j ↦ Z.ofLp (i, j)
  invFun M := WithLp.toLp 2 fun x ↦ M x.1 x.2
  map_add' _ _ := by ext i j; simp
  map_smul' _ _ := by ext i j; simp
  left_inv _ := by ext ⟨i, j⟩; simp
  right_inv _ := by ext i j; simp

private lemma frobEquiv_apply (p n : ℕ) (Z : EuclideanSpace ℂ (Fin p × Fin n))
    (i : Fin p) (j : Fin n) : frobEquiv p n Z i j = Z.ofLp (i, j) := by rfl

private lemma trace_conjTranspose_frobEquiv_self (p n : ℕ)
    (Z : EuclideanSpace ℂ (Fin p × Fin n)) :
    ((frobEquiv p n Z)ᴴ * frobEquiv p n Z).trace = ((‖Z‖ ^ 2 : ℝ) : ℂ) := by
  rw [PiLp.norm_sq_eq_of_L2, Complex.ofReal_sum, Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    frobEquiv_apply, Complex.star_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma finrank_real_euclideanSpace (ι : Type*) [Fintype ι] :
    Module.finrank ℝ (EuclideanSpace ℂ ι) = 2 * Fintype.card ι := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ ι), Complex.finrank_real_complex,
    finrank_euclideanSpace]

private lemma trace_conjTranspose_diagonal_mul {p n : ℕ} (d : Fin p → ℂ)
    (Y : EuclideanSpace ℂ (Fin p × Fin n)) :
    ((frobEquiv p n Y)ᴴ * Matrix.diagonal d * frobEquiv p n Y).trace =
      ∑ i : Fin p, d i * ∑ j : Fin n, ((‖Y.ofLp (i, j)‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.conjTranspose_apply, frobEquiv_apply, Complex.star_def, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc (starRingEnd ℂ (Y.ofLp (i, j))) * d i * Y.ofLp (i, j)
      = d i * (Y.ofLp (i, j) * starRingEnd ℂ (Y.ofLp (i, j))) := by ring
    _ = d i * ((‖Y.ofLp (i, j)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private noncomputable def unitaryLeftLieEquiv (p n : ℕ) (U : Matrix.unitaryGroup (Fin p) ℂ) :
    EuclideanSpace ℂ (Fin p × Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin p × Fin n) where
  toLinearEquiv :=
    { toFun := fun Z ↦ (frobEquiv p n).symm (U.1ᴴ * frobEquiv p n Z)
      invFun := fun Z ↦ (frobEquiv p n).symm (U.1 * frobEquiv p n Z)
      map_add' := fun A B ↦ by simp [Matrix.mul_add]
      map_smul' := fun c A ↦ by
        simp only [RingHom.id_apply, ← Complex.coe_smul, map_smul, Matrix.mul_smul]
      left_inv := fun Z ↦ by
        simp only [LinearEquiv.apply_symm_apply, ← Matrix.mul_assoc]
        have hU : U.1 * U.1ᴴ = 1 := by
          rw [← Matrix.star_eq_conjTranspose U.1]
          exact Matrix.mem_unitaryGroup_iff.mp U.2
        rw [hU, Matrix.one_mul, LinearEquiv.symm_apply_apply]
      right_inv := fun Z ↦ by
        simp only [LinearEquiv.apply_symm_apply, ← Matrix.mul_assoc]
        have hU : U.1ᴴ * U.1 = 1 := by
          rw [← Matrix.star_eq_conjTranspose U.1]
          exact Matrix.mem_unitaryGroup_iff'.mp U.2
        rw [hU, Matrix.one_mul, LinearEquiv.symm_apply_apply] }
  norm_map' Z := by
    have hsq : ((‖(frobEquiv p n).symm (U.1ᴴ * frobEquiv p n Z)‖ ^ 2 : ℝ) : ℂ) =
        ((‖Z‖ ^ 2 : ℝ) : ℂ) := by
      rw [← trace_conjTranspose_frobEquiv_self, ← trace_conjTranspose_frobEquiv_self]
      simp only [LinearEquiv.apply_symm_apply, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      have hU : U.1 * U.1ᴴ = 1 := by
        rw [← Matrix.star_eq_conjTranspose U.1]
        exact Matrix.mem_unitaryGroup_iff.mp U.2
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc U.1 U.1ᴴ, hU, Matrix.one_mul]
    have hsqR : ‖(frobEquiv p n).symm (U.1ᴴ * frobEquiv p n Z)‖ ^ 2 =
        ‖Z‖ ^ 2 := Complex.ofReal_injective hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsqR

private noncomputable def prodToPiLpEquiv (p n : ℕ) :
    EuclideanSpace ℂ (Fin p × Fin n) ≃ₗᵢ[ℝ] PiLp 2 (fun _ : Fin p ↦ EuclideanSpace ℂ (Fin n)) where
  toLinearEquiv :=
    { toFun := fun Y ↦ WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ Y.ofLp (i, j)
      invFun := fun v ↦ WithLp.toLp 2 fun ij ↦ (v.ofLp ij.1).ofLp ij.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun Y ↦ by ext ⟨i, j⟩; rfl
      right_inv := fun v ↦ by ext i j; rfl }
  norm_map' Y := by
    have hsq : ‖WithLp.toLp 2 (fun i : Fin p ↦ WithLp.toLp 2 fun j : Fin n ↦ Y.ofLp (i, j))‖ ^ 2 =
        ‖Y‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PiLp.norm_sq_eq_of_L2]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem posDef_det_im_eq_zero_and_re_pos {p : ℕ} {H : Matrix (Fin p) (Fin p) ℂ}
    (hH : H.PosDef) : H.det.im = 0 ∧ 0 < H.det.re := by
  have hdet : H.det = ∏ i : Fin p, ((hH.1.eigenvalues i : ℝ) : ℂ) := by
    simpa using hH.1.det_eq_prod_eigenvalues
  have hreal : H.det = ((∏ i : Fin p, hH.1.eigenvalues i : ℝ) : ℂ) := by
    rw [hdet, Complex.ofReal_prod]
  rw [hreal, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, Finset.prod_pos fun i _ ↦ hH.eigenvalues_pos i⟩

/-- **Complex matrix Gaussian integral**: for any positive definite $p \times p$ Hermitian matrix
$H$ and any $n \in \mathbb{N}$,
$$\int_{\mathbb{C}^{p \times n}} \exp\bigl(-\mathrm{tr}(Z^* H Z)\bigr)\,dZ
= \pi^{p n} (\det H)^{-n}.$$ -/
theorem integral_cexp_neg_trace_posDef {p : ℕ} (n : ℕ) {H : Matrix (Fin p) (Fin p) ℂ}
    (hH : H.PosDef) :
    ∫ Z : EuclideanSpace ℂ (Fin p × Fin n),
      Complex.exp (-((Matrix.of fun i j ↦ Z.ofLp (i, j))ᴴ * H *
        (Matrix.of fun i j ↦ Z.ofLp (i, j))).trace) =
      (Real.pi : ℂ) ^ (p * n) * (H.det.re : ℂ) ^ (-(n : ℂ)) := by
  let U := hH.1.eigenvectorUnitary
  let lam := hH.1.eigenvalues
  let d : Fin p → ℂ := fun i ↦ (lam i : ℂ)
  have hspec : H = U.1 * Matrix.diagonal d * U.1ᴴ := by
    have hs := hH.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose U.1,
      RCLike.ofReal_eq_complex_ofReal] at hs
    exact hs
  let rot := unitaryLeftLieEquiv p n U
  have hrot_eq : ∀ Z : EuclideanSpace ℂ (Fin p × Fin n),
      Complex.exp (-((Matrix.of fun i j ↦ Z.ofLp (i, j))ᴴ * H *
        (Matrix.of fun i j ↦ Z.ofLp (i, j))).trace) =
        Complex.exp (-((frobEquiv p n (rot Z))ᴴ * Matrix.diagonal d *
          frobEquiv p n (rot Z)).trace) := fun Z ↦ by
    congr 2
    have hM : frobEquiv p n (rot Z) = U.1ᴴ * frobEquiv p n Z := by
      dsimp only [rot, unitaryLeftLieEquiv]; simp
    change ((frobEquiv p n Z)ᴴ * H * frobEquiv p n Z).trace = _
    rw [hM, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hspec]
    simp only [Matrix.mul_assoc]
  simp_rw [hrot_eq]
  have hrot_int := rot.measurePreserving.integral_comp rot.toHomeomorph.measurableEmbedding
    (fun Y : EuclideanSpace ℂ (Fin p × Fin n) ↦
      Complex.exp (-((frobEquiv p n Y)ᴴ * Matrix.diagonal d * frobEquiv p n Y).trace))
  rw [hrot_int]
  let F : (Fin p → EuclideanSpace ℂ (Fin n)) → ℂ :=
    fun w ↦ ∏ i : Fin p, Complex.exp (-d i * ((‖w i‖ ^ 2 : ℝ) : ℂ))
  have hsplit : ∀ Y : EuclideanSpace ℂ (Fin p × Fin n),
      Complex.exp (-((frobEquiv p n Y)ᴴ * Matrix.diagonal d * frobEquiv p n Y).trace) =
        F ((MeasurableEquiv.toLp 2 (Fin p → EuclideanSpace ℂ (Fin n))).symm
          (prodToPiLpEquiv p n Y)) := fun Y ↦ by
    rw [trace_conjTranspose_diagonal_mul, ← Finset.sum_neg_distrib, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1
    have hnorm : ((‖((MeasurableEquiv.toLp 2 (Fin p → EuclideanSpace ℂ (Fin n))).symm
        (prodToPiLpEquiv p n Y) i)‖ ^ 2 : ℝ) : ℂ) =
        ∑ j : Fin n, ((‖Y.ofLp (i, j)‖ ^ 2 : ℝ) : ℂ) := by
      have hsq : ‖((MeasurableEquiv.toLp 2 (Fin p → EuclideanSpace ℂ (Fin n))).symm
          (prodToPiLpEquiv p n Y) i)‖ ^ 2 = ∑ j : Fin n, ‖Y.ofLp (i, j)‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; rfl
      rw [hsq, Complex.ofReal_sum]
    rw [hnorm, neg_mul]
  simp_rw [hsplit]
  have hprod_int := (prodToPiLpEquiv p n).measurePreserving.integral_comp
    (prodToPiLpEquiv p n).toHomeomorph.measurableEmbedding
    (fun y : PiLp 2 (fun _ : Fin p ↦ EuclideanSpace ℂ (Fin n)) ↦
      F ((MeasurableEquiv.toLp 2 (Fin p → EuclideanSpace ℂ (Fin n))).symm y))
  have hlp_int := (PiLp.volume_preserving_symm_measurableEquiv_toLp
    (F := fun _ : Fin p ↦ EuclideanSpace ℂ (Fin n))).integral_comp' (g := F)
  rw [hprod_int, hlp_int]
  dsimp only [F]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
    (E := fun _ : Fin p ↦ EuclideanSpace ℂ (Fin n))
    (fun i u ↦ Complex.exp (-d i * ((‖u‖ ^ 2 : ℝ) : ℂ)))]
  have hfac : ∀ i : Fin p,
      ∫ u : EuclideanSpace ℂ (Fin n), Complex.exp (-d i * ((‖u‖ ^ 2 : ℝ) : ℂ)) =
        (Real.pi : ℂ) ^ n * (lam i : ℂ) ^ (-(n : ℂ)) := fun i ↦ by
    have hi : 0 < (d i).re := hH.eigenvalues_pos i
    have hg := GaussianFourier.integral_cexp_neg_mul_sq_norm (V := EuclideanSpace ℂ (Fin n)) hi
    rw [finrank_real_euclideanSpace] at hg
    have hexp : (((2 * Fintype.card (Fin n) : ℕ) : ℂ) / 2) = (n : ℂ) := by
      simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
      ring
    simp only [Complex.ofReal_pow]
    rw [hg, hexp, Complex.cpow_natCast, div_pow, Complex.cpow_neg, Complex.cpow_natCast,
      div_eq_mul_inv]
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul]
  rw [mul_comm n p]
  congr 1
  have hprod : ∏ i : Fin p, (lam i : ℂ) ^ (-(n : ℂ)) =
      ((∏ i : Fin p, lam i : ℝ) : ℂ) ^ (-(n : ℂ)) := by
    simp only [Complex.cpow_neg, Complex.cpow_natCast, ← Finset.prod_inv_distrib,
      ← Finset.prod_pow, Complex.ofReal_prod]
  rw [hprod]
  congr 1
  have hdet : H.det = ((∏ i : Fin p, lam i : ℝ) : ℂ) := by
    have := hH.1.det_eq_prod_eigenvalues
    simpa [lam, Complex.ofReal_prod] using this
  rw [hdet, Complex.ofReal_re]

theorem integral_cexp_neg_trace_posDef_eq_inv_pow {p : ℕ} (n : ℕ)
    {H : Matrix (Fin p) (Fin p) ℂ} (hH : H.PosDef) :
    ∫ Z : EuclideanSpace ℂ (Fin p × Fin n),
      Complex.exp (-((Matrix.of fun i j ↦ Z.ofLp (i, j))ᴴ * H *
        (Matrix.of fun i j ↦ Z.ofLp (i, j))).trace) =
      (Real.pi : ℂ) ^ (p * n) * (H.det ^ n)⁻¹ := by
  have ⟨him, _⟩ := posDef_det_im_eq_zero_and_re_pos hH
  have hre_eq : (H.det.re : ℂ) = H.det := Complex.ext (by simp) him.symm
  rw [integral_cexp_neg_trace_posDef n hH, hre_eq, Complex.cpow_neg, Complex.cpow_natCast]

end MatrixGaussian

/-! ### 3. Gaussian Siegel Section on Bounded Symmetric Domains -/

section SiegelSection

/-- **Gaussian Siegel section** on `Matrix (Fin p) (Fin q) ℂ` at degree $n$:
the matrix Gaussian integral of $\exp(-\mathrm{tr}(W^* (1 - Z Z^*) W))$ over
$W \in \mathbb{C}^{p \times n}$. -/
noncomputable def siegelScalarSection (p q n : ℕ) (Z : Matrix (Fin p) (Fin q) ℂ) : ℂ :=
  ∫ W : EuclideanSpace ℂ (Fin p × Fin n),
    Complex.exp (-((Matrix.of fun i j ↦ W.ofLp (i, j))ᴴ * (1 - Z * Zᴴ) *
      (Matrix.of fun i j ↦ W.ofLp (i, j))).trace)

theorem siegelScalarSection_def (p q n : ℕ) (Z : Matrix (Fin p) (Fin q) ℂ) :
    siegelScalarSection p q n Z =
      ∫ W : EuclideanSpace ℂ (Fin p × Fin n),
        Complex.exp (-((Matrix.of fun i j ↦ W.ofLp (i, j))ᴴ * (1 - Z * Zᴴ) *
          (Matrix.of fun i j ↦ W.ofLp (i, j))).trace) := by rfl

theorem siegelScalarSection_eq_det_inv_cpow {p q : ℕ} (n : ℕ) {Z : Matrix (Fin p) (Fin q) ℂ}
    (hZ : (1 - Z * Zᴴ).PosDef) :
    siegelScalarSection p q n Z =
      (Real.pi : ℂ) ^ (p * n) * (1 - Z * Zᴴ).det ^ (-(n : ℂ)) := by
  have ⟨him, _⟩ := posDef_det_im_eq_zero_and_re_pos hZ
  rw [siegelScalarSection_def, integral_cexp_neg_trace_posDef n hZ]
  congr 2
  exact Complex.ext rfl him.symm

theorem siegelScalarSection_eq_det_inv_pow {p q : ℕ} (n : ℕ) {Z : Matrix (Fin p) (Fin q) ℂ}
    (hZ : (1 - Z * Zᴴ).PosDef) :
    siegelScalarSection p q n Z =
      (Real.pi : ℂ) ^ (p * n) * ((1 - Z * Zᴴ).det ^ n)⁻¹ := by
  rw [siegelScalarSection_eq_det_inv_cpow n hZ, Complex.cpow_neg, Complex.cpow_natCast]

@[simp]
theorem siegelScalarSection_zero (p q n : ℕ) :
    siegelScalarSection p q n 0 = (Real.pi : ℂ) ^ (p * n) := by
  have hpos : ((1 : Matrix (Fin p) (Fin p) ℂ) -
      (0 : Matrix (Fin p) (Fin q) ℂ) * 0ᴴ).PosDef := by
    simpa using Matrix.PosDef.one
  rw [siegelScalarSection_eq_det_inv_pow n hpos]
  simp

end SiegelSection

/-! ### 4. Hua Generic-Norm Doubling Integral on the Complex Unit Ball -/

section RankOneBallIntegral

@[simp]
theorem unitBallGenericNorm_self_eq (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Z : E) :
    Complex.unitBallGenericNorm Z Z = 1 - ((‖Z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.unitBallGenericNorm_def, inner_self_eq_norm_sq_to_K]
  push_cast; rfl

theorem rowMatrix_posDef_iff_mem_ball {q : ℕ} (Z : EuclideanSpace ℂ (Fin q)) :
    (1 - (Matrix.of fun (_ : Fin 1) j ↦ Z.ofLp j) *
        (Matrix.of fun (_ : Fin 1) j ↦ Z.ofLp j)ᴴ).PosDef ↔
      Z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin q)) 1 := by
  rw [Metric.mem_ball, dist_zero_right]
  let R : Matrix (Fin 1) (Fin q) ℂ := Matrix.of fun _ j ↦ Z.ofLp j
  let M : Matrix (Fin 1) (Fin 1) ℂ := 1 - R * Rᴴ
  have hM00 : M 0 0 = 1 - ((‖Z‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm : ((‖Z‖ ^ 2 : ℝ) : ℂ) = ∑ j : Fin q, Z.ofLp j * starRingEnd ℂ (Z.ofLp j) := by
      rw [PiLp.norm_sq_eq_of_L2, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [M, R, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def, hnorm]
  have hM_herm : M.IsHermitian := by
    change Mᴴ = M
    simp [M, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpos⟩
    have h1 := @hpos (fun _ ↦ (1 : ℂ)) (fun h ↦ one_ne_zero (congrFun h 0))
    have hdot : star (fun _ : Fin 1 ↦ (1 : ℂ)) ⬝ᵥ M.mulVec (fun _ : Fin 1 ↦ (1 : ℂ)) =
        ((1 - ‖Z‖ ^ 2 : ℝ) : ℂ) := by
      simp [dotProduct, Matrix.mulVec, hM00]
    change 0 < star (fun _ : Fin 1 ↦ (1 : ℂ)) ⬝ᵥ M.mulVec (fun _ : Fin 1 ↦ (1 : ℂ)) at h1
    rw [hdot, Complex.zero_lt_real] at h1
    nlinarith [norm_nonneg Z]
  · intro hlt
    refine ⟨hM_herm, fun x hx ↦ ?_⟩
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
    have hnorm : 0 < ‖x 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
    have hdot : star x ⬝ᵥ M.mulVec x = ((‖x 0‖ ^ 2 * (1 - ‖Z‖ ^ 2) : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.star_apply, Complex.star_def, hM00]
      rw [mul_comm (1 - ((‖Z‖ ^ 2 : ℝ) : ℂ)) (x 0), ← mul_assoc,
        mul_comm (starRingEnd ℂ (x 0)) (x 0), Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    change 0 < star x ⬝ᵥ M.mulVec x
    rw [hdot, Complex.zero_lt_real]
    exact mul_pos hnorm (by nlinarith [norm_nonneg Z])

theorem siegelScalarSection_rowMatrix_eq_unitBallGenericNorm {q : ℕ} (n : ℕ)
    {Z : EuclideanSpace ℂ (Fin q)} (hZ : Z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin q)) 1) :
    siegelScalarSection 1 q n (Matrix.of fun _ j ↦ Z.ofLp j) =
      (Real.pi : ℂ) ^ n * (Complex.unitBallGenericNorm Z Z) ^ (-(n : ℂ)) := by
  have hpos := (rowMatrix_posDef_iff_mem_ball Z).mpr hZ
  have hdet : (1 - (Matrix.of fun (_ : Fin 1) j ↦ Z.ofLp j) *
      (Matrix.of fun (_ : Fin 1) j ↦ Z.ofLp j)ᴴ).det = Complex.unitBallGenericNorm Z Z := by
    rw [Matrix.det_unique]
    have hnorm : ((‖Z‖ ^ 2 : ℝ) : ℂ) = ∑ j : Fin q, Z.ofLp j * starRingEnd ℂ (Z.ofLp j) := by
      rw [PiLp.norm_sq_eq_of_L2, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Fin.default_eq_zero, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def, unitBallGenericNorm_self_eq,
      hnorm]
  rw [siegelScalarSection_eq_det_inv_cpow n hpos, hdet, one_mul]

theorem integrableOn_unitBall_genericNorm {q : ℕ} [NeZero q] {s : ℂ} (hs : (q : ℝ) < s.re) :
    IntegrableOn (fun Z : EuclideanSpace ℂ (Fin q) ↦
        (Complex.unitBallGenericNorm Z Z) ^ (s - (q : ℂ) - 1))
      (Metric.ball (0 : EuclideanSpace ℂ (Fin q)) 1) volume := by
  let E := EuclideanSpace ℂ (Fin q)
  have heq : EqOn
      (fun Z : E ↦ (Complex.unitBallGenericNorm Z Z) ^ (s - (q : ℂ) - 1))
      (fun Z : E ↦ ((1 - ‖Z - 0‖ ^ 2 : ℝ) : ℂ) ^ (s - (q : ℂ) - 1))
      (Metric.ball 0 1) := fun Z _ ↦ by
    dsimp only
    rw [unitBallGenericNorm_self_eq, sub_zero]
    push_cast; rfl
  refine IntegrableOn.congr_fun ?_ heq.symm measurableSet_ball
  refine (TauCeti.integrableOn_fun_norm_sub_addHaar (μ := volume) (c := (0 : E)) (r := 1)
    (f := fun y : ℝ ↦ ((1 - y ^ 2 : ℝ) : ℂ) ^ (s - (q : ℂ) - 1))).mpr ?_
  rw [finrank_real_euclideanSpace]
  simp only [Fintype.card_fin]
  let a : ℝ := s.re - (q : ℝ) - 1
  let C : ℝ := max 1 ((2 : ℝ) ^ a)
  have hint_real : IntegrableOn (fun y : ℝ ↦ C * (y ^ ((1 : ℝ) - 1) * (1 - y) ^ a)) (Ioo 0 1) := by
    have h0 := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := (1 : ℝ)) (b := s.re - q)).mpr
      ⟨by norm_num, sub_pos.mpr hs⟩
    simpa [a, IntegrableOn] using h0.const_mul C
  have hcont : ContinuousOn
      (fun y : ℝ ↦ y ^ (2 * q - 1) • ((1 - y ^ 2 : ℝ) : ℂ) ^ (s - (q : ℂ) - 1)) (Ioo 0 1) := by
    intro y hy
    have hy1 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    refine ContinuousAt.continuousWithinAt ?_
    refine (continuousAt_id.pow (2 * q - 1)).smul (ContinuousAt.cpow ?_ continuousAt_const ?_)
    · exact Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_const.sub (continuousAt_id.pow 2))
    · exact Complex.ofReal_mem_slitPlane.mpr hy1
  refine hint_real.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  have hy0 : 0 < y := hy.1
  have hy1 : y < 1 := hy.2
  have h1y2 : 0 < 1 - y ^ 2 := by nlinarith
  have h1y : 0 < 1 - y := sub_pos.mpr hy1
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hy0.le _),
    Complex.norm_cpow_eq_rpow_re_of_pos h1y2]
  have hre : (s - (q : ℂ) - 1).re = a := by simp [a]
  have hpow_le : y ^ (2 * q - 1) ≤ 1 := pow_le_one₀ hy0.le hy1.le
  have hrpow_le : (1 - y ^ 2) ^ a ≤ C * (1 - y) ^ a := by
    by_cases ha : 0 ≤ a
    · calc (1 - y ^ 2) ^ a
          = ((1 - y) * (1 + y)) ^ a := by ring_nf
        _ ≤ ((1 - y) * 2) ^ a := Real.rpow_le_rpow (by positivity)
            (mul_le_mul_of_nonneg_left (by linarith) h1y.le) ha
        _ = (2 : ℝ) ^ a * (1 - y) ^ a := by rw [mul_comm, Real.mul_rpow (by norm_num) h1y.le]
        _ ≤ C * (1 - y) ^ a := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    · have hle : 1 - y ≤ 1 - y ^ 2 := by nlinarith
      calc (1 - y ^ 2) ^ a ≤ (1 - y) ^ a :=
            Real.rpow_le_rpow_of_nonpos h1y hle (le_of_not_ge ha)
        _ = 1 * (1 - y) ^ a := (one_mul _).symm
        _ ≤ C * (1 - y) ^ a := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  rw [hre]
  calc y ^ (2 * q - 1) * (1 - y ^ 2) ^ a
      ≤ 1 * (C * (1 - y) ^ a) := mul_le_mul hpow_le hrpow_le (by positivity) zero_le_one
    _ = C * (y ^ ((1 : ℝ) - 1) * (1 - y) ^ a) := by simp

private lemma integral_Ioo_rpow_one_sub_sq {q : ℕ} [NeZero q] {s : ℂ} :
    ∫ r in Ioo (0 : ℝ) 1,
        (r ^ (2 * q - 1) : ℝ) • ((1 - r ^ 2 : ℝ) : ℂ) ^ (s - (q : ℂ) - 1) =
      (2 : ℂ)⁻¹ * Complex.betaIntegral (q : ℂ) (s - (q : ℂ)) := by
  have hq : 0 < q := NeZero.pos q
  have h2q : 1 ≤ 2 * q := by omega
  let g : ℝ → ℂ := fun u ↦ (u : ℂ) ^ ((q : ℂ) - 1) * (1 - (u : ℂ)) ^ (s - (q : ℂ) - 1)
  have hderiv : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * r) (Ioo 0 1) r := fun r _ ↦ by
    have hd : HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (((2 : ℕ) : ℝ) * id r ^ (2 - 1) * 1)
        (Ioo 0 1) r := (hasDerivWithinAt_id r (Ioo 0 1)).pow 2
    rwa [show ((2 : ℕ) : ℝ) * id r ^ (2 - 1) * 1 = 2 * r by simp] at hd
  have himg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (f := fun r : ℝ ↦ r ^ 2) (f' := fun r : ℝ ↦ 2 * r) measurableSet_Ioo hderiv
    (fun x hx y hy hxy ↦ by dsimp only at hxy; nlinarith [hx.1, hy.1]) g
  have him_set : (fun r : ℝ ↦ r ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext u
    refine ⟨?_, fun hu ↦ ⟨Real.sqrt u, ⟨Real.sqrt_pos.mpr hu.1,
      (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hu.2)⟩, Real.sq_sqrt hu.1.le⟩⟩
    rintro ⟨r, hr, rfl⟩
    exact ⟨sq_pos_of_pos hr.1, by nlinarith [hr.1, hr.2]⟩
  rw [him_set] at himg
  have hcongr : ∫ r in Ioo (0 : ℝ) 1, |2 * r| • g (r ^ 2) =
      (2 : ℂ) * ∫ r in Ioo (0 : ℝ) 1,
        (r ^ (2 * q - 1) : ℝ) • ((1 - r ^ 2 : ℝ) : ℂ) ^ (s - (q : ℂ) - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hr0 : 0 < r := hr.1
    rw [abs_of_pos (mul_pos (by norm_num) hr0), Complex.real_smul, Complex.real_smul]
    dsimp only [g]
    have hc1 : ((r ^ 2 : ℝ) : ℂ) ^ ((q : ℂ) - 1) = ((r ^ (2 * q - 2) : ℝ) : ℂ) := by
      have hrexp : (r ^ 2) ^ ((q : ℝ) - 1) = r ^ (2 * q - 2) := by
        have hex : ((2 : ℕ) : ℝ) * ((q : ℝ) - 1) = ((2 * q - 2 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 2 ≤ 2 * q), Nat.cast_mul]; push_cast; ring
        calc (r ^ 2) ^ ((q : ℝ) - 1)
            = (r ^ ((2 : ℕ) : ℝ)) ^ ((q : ℝ) - 1) := by rw [Real.rpow_natCast]
          _ = r ^ (((2 : ℕ) : ℝ) * ((q : ℝ) - 1)) := (Real.rpow_mul hr0.le _ _).symm
          _ = r ^ ((2 * q - 2 : ℕ) : ℝ) := by rw [hex]
          _ = r ^ (2 * q - 2) := Real.rpow_natCast r _
      rw [show ((q : ℂ) - 1) = (((q : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (sq_nonneg r), hrexp]
    have hpow_r : r * r ^ (2 * q - 2) = r ^ (2 * q - 1) := by
      rw [← pow_succ', show 2 * q - 2 + 1 = 2 * q - 1 by omega]
    rw [hc1]
    calc ((2 * r : ℝ) : ℂ) * (((r ^ (2 * q - 2) : ℝ) : ℂ) *
          (1 - ((r ^ 2 : ℝ) : ℂ)) ^ (s - (q : ℂ) - 1))
        = (2 : ℂ) * (((r * r ^ (2 * q - 2) : ℝ) : ℂ) *
            ((1 - r ^ 2 : ℝ) : ℂ) ^ (s - (q : ℂ) - 1)) := by push_cast; ring
      _ = (2 : ℂ) * (((r ^ (2 * q - 1) : ℝ) : ℂ) *
            ((1 - r ^ 2 : ℝ) : ℂ) ^ (s - (q : ℂ) - 1)) := by rw [hpow_r]
  have hbeta : ∫ u in Ioo (0 : ℝ) 1, g u = Complex.betaIntegral (q : ℂ) (s - (q : ℂ)) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    rfl
  rw [hbeta, hcongr] at himg
  rw [himg, ← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul]

/-- **Local Hua generic-norm integral on the complex unit ball**:
for $q \ge 1$ and $\mathrm{Re}(s) > q$,
$$\int_{\|Z\| < 1} (1 - \|Z\|^2)^{s - q - 1}\,dZ = 2^{-q}\,\mathrm{huaGammaRatio}\ 1\ q\ s.$$ -/
theorem integral_unitBall_genericNorm {q : ℕ} [NeZero q] {s : ℂ} (hs : (q : ℝ) < s.re) :
    ∫ Z in Metric.ball (0 : EuclideanSpace ℂ (Fin q)) 1,
        (Complex.unitBallGenericNorm Z Z) ^ (s - (q : ℂ) - 1) =
      (2 : ℂ) ^ (-(q : ℂ)) * huaGammaRatio 1 q s := by
  let E := EuclideanSpace ℂ (Fin q)
  have hint := integrableOn_unitBall_genericNorm (q := q) hs
  have hcongr :
      ∫ Z in Metric.ball (0 : E) 1, (Complex.unitBallGenericNorm Z Z) ^ (s - (q : ℂ) - 1) =
        ∫ Z in Metric.ball (0 : E) 1, ((1 - ‖Z‖ ^ 2 : ℝ) : ℂ) ^ (s - (q : ℂ) - 1) :=
    setIntegral_congr_fun measurableSet_ball fun Z _ ↦ by
      rw [unitBallGenericNorm_self_eq]; push_cast; rfl
  rw [hcongr]
  have hint' : IntegrableOn (fun Z : E ↦ ((1 - ‖Z‖ ^ 2 : ℝ) : ℂ) ^ (s - (q : ℂ) - 1))
      (Metric.ball 0 1) volume :=
    hint.congr_fun (fun Z _ ↦ by dsimp only; rw [unitBallGenericNorm_self_eq]; push_cast; rfl)
      measurableSet_ball
  rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint', finrank_real_euclideanSpace]
  simp only [Fintype.card_fin]
  have hradial :
      ∫ r in Ioo (0 : ℝ) 1,
        r ^ (2 * q - 1) • ∫ θ : sphere (0 : E) 1,
          ((1 - ‖r • (θ : E)‖ ^ 2 : ℝ) : ℂ) ^ (s - (q : ℂ) - 1) ∂volume.toSphere =
      ((volume : Measure E).toSphere.real Set.univ : ℂ) *
        ∫ r in Ioo (0 : ℝ) 1,
          (r ^ (2 * q - 1) : ℝ) • ((1 - r ^ 2 : ℝ) : ℂ) ^ (s - (q : ℂ) - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hinner : ∫ θ : sphere (0 : E) 1,
          ((1 - ‖r • (θ : E)‖ ^ 2 : ℝ) : ℂ) ^ (s - (q : ℂ) - 1) ∂volume.toSphere =
        ((volume : Measure E).toSphere.real Set.univ : ℂ) *
          ((1 - r ^ 2 : ℝ) : ℂ) ^ (s - (q : ℂ) - 1) := by
      have hθ : ∀ θ : sphere (0 : E) 1, ‖r • (θ : E)‖ = r := fun θ ↦ by
        rw [norm_smul, Real.norm_of_nonneg hr.1.le, mem_sphere_zero_iff_norm.mp θ.2, mul_one]
      simp_rw [hθ]
      rw [integral_const, Complex.real_smul]
    rw [hinner, Complex.real_smul, Complex.real_smul]
    ring
  rw [hradial, integral_Ioo_rpow_one_sub_sq]
  have hsphere : ((volume : Measure E).toSphere.real Set.univ : ℂ) =
      2 * (Real.pi : ℂ) ^ q / Complex.Gamma (q : ℂ) := by
    have hvol := TauCeti.toSphere_volume_apply_univ (E := E)
    rw [finrank_real_euclideanSpace] at hvol
    simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at hvol
    have hdiv : (2 * (q : ℝ)) / 2 = (q : ℝ) := by ring
    rw [hdiv] at hvol
    have hpos : 0 ≤ 2 * Real.pi ^ (q : ℝ) / Real.Gamma (q : ℝ) := by
      have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
      exact div_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg Real.pi_pos.le _))
        (Real.Gamma_pos_of_pos hqpos).le
    have hreal : (volume : Measure E).toSphere.real Set.univ =
        2 * Real.pi ^ q / Real.Gamma (q : ℝ) := by
      rw [Measure.real, hvol, ENNReal.toReal_ofReal hpos, Real.rpow_natCast]
    have hGamma : (Real.Gamma (q : ℝ) : ℂ) = Complex.Gamma (q : ℂ) := by
      simpa using (Complex.Gamma_ofReal (q : ℝ)).symm
    rw [hreal]
    push_cast
    rw [hGamma]
  have hq_re : 0 < ((q : ℂ)).re := by simpa using NeZero.pos q
  have hsq_re : 0 < (s - (q : ℂ)).re := by simpa using sub_pos.mpr hs
  have hGamma_q_ne : Complex.Gamma (q : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hq_re
  have hGamma_s_ne : Complex.Gamma s ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (lt_trans (Nat.cast_pos.mpr (NeZero.pos q)) hs)
  rw [hsphere, Complex.betaIntegral_eq_Gamma_mul_div (q : ℂ) (s - (q : ℂ)) hq_re hsq_re,
    add_sub_cancel, huaGammaRatio_one_right_eq_gamma hGamma_s_ne]
  field_simp [hGamma_q_ne, hGamma_s_ne]

theorem integral_unitBall_genericNorm_selfDual {q : ℕ} [NeZero q] {s : ℂ}
    (hs : (q : ℝ) < s.re) :
    ∫ Z in Metric.ball (0 : EuclideanSpace ℂ (Fin q)) 1,
        (Complex.unitBallGenericNorm Z Z) ^ (s - (q : ℂ) - 1)
        ∂(((2 : ℝ≥0∞) ^ q) • volume) =
      huaGammaRatio 1 q s := by
  rw [Measure.restrict_smul, integral_smul_measure, integral_unitBall_genericNorm hs,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  have hpow : (((2 : ℝ) ^ q : ℝ) : ℂ) * (2 : ℂ) ^ (-(q : ℂ)) = 1 := by
    rw [Complex.cpow_neg, Complex.cpow_natCast]
    push_cast
    exact mul_inv_cancel₀ (pow_ne_zero q (by norm_num : (2 : ℂ) ≠ 0))
  rw [Complex.real_smul, ← mul_assoc, hpow, one_mul]

/-- Exact Euclidean volume of the unit ball in $\mathbb{C}^q$:
$\mathrm{vol}(B^q_{\mathbb{C}}) = \pi^q / q!$. -/
theorem volumeReal_unitBall_euclideanSpace (q : ℕ) [NeZero q] :
    volume.real (Metric.ball (0 : EuclideanSpace ℂ (Fin q)) 1) =
      Real.pi ^ q / (Nat.factorial q : ℝ) := by
  have hs : (q : ℝ) < ((q + 1 : ℕ) : ℂ).re := by simp
  have hint := integral_unitBall_genericNorm (q := q) hs
  have hzero :
      (fun Z : EuclideanSpace ℂ (Fin q) ↦
        (Complex.unitBallGenericNorm Z Z) ^ (((q + 1 : ℕ) : ℂ) - (q : ℂ) - 1)) =
      fun _ ↦ 1 := funext fun Z ↦ by
    rw [show ((q + 1 : ℕ) : ℂ) - (q : ℂ) - 1 = 0 by push_cast; ring, Complex.cpow_zero]
  have h1 : (∫ Z in Metric.ball (0 : EuclideanSpace ℂ (Fin q)) 1,
        (Complex.unitBallGenericNorm Z Z) ^ (((q + 1 : ℕ) : ℂ) - (q : ℂ) - 1)) =
      (volume.real (Metric.ball (0 : EuclideanSpace ℂ (Fin q)) 1) : ℂ) := by
    rw [hzero, setIntegral_const, Complex.real_smul, mul_one]
  have hden : Complex.Gamma ((q + 1 : ℕ) : ℂ) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp [Nat.cast_add_one_pos])
  rw [h1, huaGammaRatio_one_right_eq_gamma hden] at hint
  have hnum : ((q + 1 : ℕ) : ℂ) - (q : ℂ) = 1 := by push_cast; ring
  rw [hnum, Complex.Gamma_one, mul_one, Nat.cast_add, Nat.cast_one,
    Complex.Gamma_nat_eq_factorial] at hint
  exact Complex.ofReal_injective (by push_cast; exact hint)

end RankOneBallIntegral

/-! ### 5. Non-Vacuity Witnesses -/

section Witness

/-- Concrete witness of `doublingEmbedding 1 1`: checks compact preservation on $K_{1,1}$,
injectivity, and that a non-compact hyperbolic boost $(g, g)$ lands in the Siegel Levi subgroup
(`toBlocks₂₁ = 0`, `toBlocks₁₂ = 0`). -/
theorem witness_doubling_embedding_u11 :
    ∃ g : indefiniteUnitaryGroup 1 1,
      g ∉ maximalCompactSubgroup 1 1 ∧
      ((indefiniteUnitaryEquivHyperbolicUnitary 2 (doublingEmbedding 1 1 (g, g)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).toBlocks₂₁ = 0 ∧
      ((indefiniteUnitaryEquivHyperbolicUnitary 2 (doublingEmbedding 1 1 (g, g)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).toBlocks₁₂ = 0 ∧
      doublingEmbedding 1 1 (1, 1) ∈ maximalCompactSubgroup 2 2 := by
  let a : ℂ := ((5 / 4 : ℝ) : ℂ)
  let b : ℂ := ((3 / 4 : ℝ) : ℂ)
  let G : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
    Matrix.fromBlocks (a • (1 : Matrix (Fin 1) (Fin 1) ℂ)) (b • 1) (b • 1) (a • 1)
  have hG : G ∈ indefiniteUnitaryGroup 1 1 := by
    rw [mem_indefiniteUnitaryGroup_iff, sigMatrix_eq_fromBlocks]
    dsimp only [G]
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    ext (_ | _) (_ | _) <;> simp [a, b, Fin.eq_zero] <;> norm_num
  let g : indefiniteUnitaryGroup 1 1 := ⟨G, hG⟩
  refine ⟨g, ?_, (indefiniteUnitaryEquivHyperbolicUnitary_doublingEmbedding_diag 1 1 g).1,
    (indefiniteUnitaryEquivHyperbolicUnitary_doublingEmbedding_diag 1 1 g).2.1, ?_⟩
  · intro hK
    rw [mem_maximalCompactSubgroup_iff, Matrix.mem_unitaryGroup_iff] at hK
    have h11 := congrArg (fun M : Matrix _ _ ℂ ↦ (M (.inl 0) (.inl 0)).re) hK
    simp only [g, G, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
      Matrix.star_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.star_def,
      a, b, Complex.conj_ofReal] at h11
    norm_num at h11
  · change doublingEmbedding 1 1 1 ∈ maximalCompactSubgroup 2 2
    rw [map_one]; exact Subgroup.one_mem _

/-- Concrete end-to-end witness combining the Gaussian Siegel section (`p = q = 1, n = 2`),
exact unit ball volume, and the Hua integral at `s = 3`. -/
theorem witness_siegel_section_and_unitBall_integral :
    ∃ Z : EuclideanSpace ℂ (Fin 1),
      Z ≠ 0 ∧
      Z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1 ∧
      volume.real (Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1) = Real.pi ∧
      siegelScalarSection 1 1 2 (Matrix.of fun _ j ↦ Z.ofLp j) =
        (Real.pi : ℂ) ^ 2 * (Complex.unitBallGenericNorm Z Z) ^ (-(2 : ℂ)) ∧
      ∫ W in Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1,
          (Complex.unitBallGenericNorm W W) ^ ((3 : ℂ) - 1 - 1) =
        (Real.pi : ℂ) / 2 := by
  let Z : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 fun _ ↦ ((1 / 2 : ℝ) : ℂ)
  have hnorm : ‖Z‖ ^ 2 = 1 / 4 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_one, Z, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hZ : Z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    nlinarith [norm_nonneg Z]
  have hZne : Z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero, sq, mul_zero] at hnorm; norm_num at hnorm
  have hvol : volume.real (Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1) = Real.pi := by
    rw [volumeReal_unitBall_euclideanSpace]; simp
  have hsec := siegelScalarSection_rowMatrix_eq_unitBallGenericNorm 2 hZ
  have hs3 : ((1 : ℕ) : ℝ) < (3 : ℂ).re := by norm_num
  have hint := integral_unitBall_genericNorm (q := 1) hs3
  have hgamma : huaGammaRatio 1 1 3 = 2 * (Real.pi : ℂ) / 2 := by
    simpa [show (3 : ℂ) - 1 = 2 by norm_num] using
      huaGammaRatio_one_one (s := 3) (fun n heq ↦ by
        have hre := congrArg Complex.re heq
        norm_num at hre
        linarith [Nat.cast_nonneg (α := ℝ) n])
  refine ⟨Z, hZne, hZ, hvol, ?_, ?_⟩
  · simpa using hsec
  · rw [show ((3 : ℂ) - 1 - 1) = (3 : ℂ) - ((1 : ℕ) : ℂ) - 1 by norm_num, hint, hgamma,
      show (2 : ℂ) ^ (-((1 : ℕ) : ℂ)) = (2 : ℂ)⁻¹ by simp [Complex.cpow_neg_one]]
    ring

end Witness

end

end ArchimedeanDoubling
